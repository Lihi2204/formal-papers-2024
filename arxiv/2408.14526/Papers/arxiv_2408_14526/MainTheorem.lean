module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. C. Dorlas, "A Determinantal Identity",
   arXiv:2408.14526, https://arxiv.org/abs/2408.14526. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2408_14526.Defs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Papers.arxiv_2408_14526.Section2
import Papers.arxiv_2408_14526.ZeroSum

/-!
# Main Determinantal Identity and Section 1 Induction

This module formalizes the Section 1 telescoping reduction, the inductive proof of the
`stepSumMatrix` identity, its universal cleared-denominator polynomial transfer over any commutative
ring, the main determinantal identity over arbitrary fields and over `ℂ`, non-vacuity checks, and
compiling counterexamples for three literal print typos in T. C. Dorlas, *A Determinantal Identity*
(`arXiv:2408.14526`, `main.tex`, lines 71--214, 224, 229, and 644):

1. **`stepSumMatrix` vanishing and telescoping**: vanishing of `(stepSumMatrix a x).det` when
   `x 0 = 0` or `Monotone x` fails `StrictMono x`, equality between the monotone and strictly
   monotone `stepSumMatrix` determinant sums, and the first-index telescoping reduction of
   `∑ x, (powMatrix a x).det` to `∑ x, (stepSumMatrix a x).det`.
2. **Base case and Section 1 induction**: direct `n = 2` verification over any commutative ring
   and inductive proof over fields assuming `a i * a j ≠ 1` for `i ≠ j`, via last-column Laplace
   expansion, `det_vandermondeLastCol_sub_one_mul_prod`, `geom_sum_mul`, and
   `sum_nonempty_nu_subsetGamma_eq`.
3. **Polynomial transfer and main determinantal identity**: specialization to
   `FractionRing (MvPolynomial (Fin n) ℤ)`, pullback along `IsFractionRing.injective`, pushforward
   via `MvPolynomial.aeval` to arbitrary commutative rings (`sum_det_powMatrix_mul_denom_eq`), and
   field / complex specializations (`sum_det_powMatrix_eq_field`, `sum_det_powMatrix_eq_complex`).
4. **Non-vacuity and source discrepancies**: nonzero witness on `n = 3, N = 4` over `ℂ`, and
compiling
   counterexamples for the three literal print typos in `main.tex` (lines 110, 224/229, and 644).

## Main declarations

* `Papers.arxiv_2408_14526.det_stepSumMatrix_eq_zero_of_zero`
* `Papers.arxiv_2408_14526.det_stepSumMatrix_eq_zero_of_not_strictMono`
* `Papers.arxiv_2408_14526.sum_monotone_det_stepSumMatrix_eq_sum_strictMono`
* `Papers.arxiv_2408_14526.sum_monotone_det_stepSumMatrix_eq_sum_strictMono_Icc`
* `Papers.arxiv_2408_14526.prod_sub_one_mul_sum_powMatrix_eq_sum_stepSumMatrix`
* `Papers.arxiv_2408_14526.pairProd_mul_sum_monotone_det_stepSumMatrix_two`
* `Papers.arxiv_2408_14526.sum_monotone_det_stepSumMatrix_field`
* `Papers.arxiv_2408_14526.sum_strictMono_det_stepSumMatrix_field`
* `Papers.arxiv_2408_14526.pairProd_mul_sum_monotone_det_stepSumMatrix`
* `Papers.arxiv_2408_14526.pairProd_mul_sum_strictMono_det_stepSumMatrix`
* `Papers.arxiv_2408_14526.sum_det_powMatrix_mul_denom_eq`
* `Papers.arxiv_2408_14526.sum_det_powMatrix_eq_field`
* `Papers.arxiv_2408_14526.sum_det_powMatrix_eq_complex`
* `Papers.arxiv_2408_14526.sum_det_powMatrix_complex_three_four_witness`
* `Papers.arxiv_2408_14526.erratum_firstsum_row1_col_last_counterexample`
* `Papers.arxiv_2408_14526.erratum_Kprod_upper_bound_counterexample`
* `Papers.arxiv_2408_14526.erratum_L4_last_row_sum_counterexample`

## Source correspondence

* Source sections of `arXiv:2408.14526` (`main.tex`,
  lines 71--214, 224, 229, and 644):
  - Theorem 1 (`main.tex`, lines 71--84) -> `sum_det_powMatrix_mul_denom_eq`,
    `sum_det_powMatrix_eq_field`, `sum_det_powMatrix_eq_complex`
  - First-variable telescoping (`main.tex`, lines 89--97) ->
    `prod_sub_one_mul_sum_powMatrix_eq_sum_stepSumMatrix`
  - Base case `n = 2` (`main.tex`, lines 99--106) ->
    `pairProd_mul_sum_monotone_det_stepSumMatrix_two`
  - Intermediate `stepSumMatrix` identity (`main.tex`, lines 107--122) ->
    `det_stepSumMatrix_eq_zero_of_zero`, `det_stepSumMatrix_eq_zero_of_not_strictMono`,
    `sum_monotone_det_stepSumMatrix_eq_sum_strictMono`, `sum_strictMono_det_stepSumMatrix_field`,
    `sum_monotone_det_stepSumMatrix_field`, `pairProd_mul_sum_monotone_det_stepSumMatrix`,
    `pairProd_mul_sum_strictMono_det_stepSumMatrix`

## Formalization Notes

* In `arXiv:2408.14526` (`main.tex`, line 110), the last entry of
  the second row of the `stepSumMatrix` identity prints `a_2^{x_n}(a_1 - 1)` in place of
  `a_2^{x_n}(a_2 - 1)` (`erratum_firstsum_row1_col_last_counterexample`).
* In `arXiv:2408.14526` (`main.tex`, lines 224 and 229), the
  partition index bound in the decomposition of `∑ K, ∏ e ∈ K, a e.1 * a e.2` prints upper limit
  `k` (`m = 0, ..., k`) in place of `n - k` (`m = 0, ..., n - k`)
  (`erratum_Kprod_upper_bound_counterexample`).
* In `arXiv:2408.14526` (`main.tex`, line 644), the last row of the
  product last-column Vandermonde identity prints `(a_n - 1) ∑_{j=1}^{n-1} (a_j a_n - 1)` in
  place of `(a_n - 1) ∏_{j=1}^{n-1} (a_j a_n - 1)` (`erratum_L4_last_row_sum_counterexample`).
-/

public section

namespace Papers.arxiv_2408_14526

open Finset

/-! ### 1. `stepSumMatrix` vanishing and telescoping -/

section StepSumTelescoping

/-- If `2 ≤ n` and `x 0 = 0`, column `0` of `stepSumMatrix a x` vanishes, so its determinant is
`0`. -/
theorem det_stepSumMatrix_eq_zero_of_zero {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    (a : Fin n → R) (x : Fin (n - 1) → ℕ) (hx : x ⟨0, by omega⟩ = 0) :
    (stepSumMatrix a x).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨0, by omega⟩ fun i ↦ ?_
  rw [stepSumMatrix_apply_zero (by omega) a x i rfl, hx, pow_zero, sub_self]

/-- If `2 ≤ n`, `Monotone x`, and `¬ StrictMono x`, then `(stepSumMatrix a x).det = 0`. -/
theorem det_stepSumMatrix_eq_zero_of_not_strictMono {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    (a : Fin n → R) (x : Fin (n - 1) → ℕ) (hmono : Monotone x) (hnot : ¬ StrictMono x) :
    (stepSumMatrix a x).det = 0 := by
  have hex : ∃ r₁ r₂ : Fin (n - 1), r₁ < r₂ ∧ x r₁ = x r₂ := by
    by_contra h; push Not at h
    exact hnot fun r₁ r₂ hr ↦ lt_of_le_of_ne (hmono hr.le) (h r₁ r₂ hr)
  obtain ⟨r₁, r₂, hr₁₂, hxeq⟩ := hex
  have hr₁_lt : r₁.1 + 1 < n - 1 := by have h1 : r₁.1 < r₂.1 := hr₁₂; have h2 := r₂.2; omega
  let r' : Fin (n - 1) := ⟨r₁.1 + 1, hr₁_lt⟩
  have hxeq_adj : x r₁ = x r' := by
    have hle1 : x r₁ ≤ x r' := hmono (Fin.mk_le_mk.2 (Nat.le_succ r₁.1))
    have hle2 : x r' ≤ x r₂ := hmono (Fin.mk_le_mk.2 (show r₁.1 + 1 ≤ r₂.1 from hr₁₂))
    omega
  by_cases hr0 : r₁.1 = 0
  · have hx01 : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
      have h0 : r₁ = ⟨0, by omega⟩ := Fin.ext hr0
      have h1 : r' = ⟨1, by omega⟩ := Fin.ext (by dsimp only [r']; omega)
      rwa [h0, h1] at hxeq_adj
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    let j2 : Fin n := ⟨2, by omega⟩
    have h20 : j2 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp only [j0, j2] at this; omega
    have h12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp only [j1, j2] at this; omega
    let M := stepSumMatrix a x
    change M.det = 0
    rw [← Matrix.det_updateCol_add_self M h20]
    refine Matrix.det_zero_of_column_eq h12 fun i ↦ ?_
    rw [Matrix.updateCol_ne h12, Matrix.updateCol_self]
    dsimp only [M]
    rw [stepSumMatrix_apply_one (by omega) a x i (j := j1) rfl,
      stepSumMatrix_apply_ge_two (by omega) a x i (j := j2) (by dsimp only [j2]; omega),
      stepSumMatrix_apply_zero (by omega) a x i (j := j0) rfl]
    have hidx : (⟨j2.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp [j2])
    rw [hidx, ← hx01, pow_succ]; ring
  · let j1 : Fin n := ⟨r₁.1 + 1, by omega⟩
    let j2 : Fin n := ⟨r₁.1 + 2, by omega⟩
    have hj12 : j1 ≠ j2 := by
      intro h; have := congrArg Fin.val h; dsimp only [j1, j2] at this; omega
    refine Matrix.det_zero_of_column_eq hj12 fun i ↦ ?_
    rw [stepSumMatrix_apply_ge_two (by omega) a x i (j := j1) (by dsimp only [j1]; omega),
      stepSumMatrix_apply_ge_two (by omega) a x i (j := j2) (by dsimp only [j2]; omega)]
    have hi1 : (⟨j1.1 - 1, by omega⟩ : Fin (n - 1)) = r₁ := by ext; dsimp only [j1]; omega
    have hi2 : (⟨j2.1 - 1, by omega⟩ : Fin (n - 1)) = r' := by ext; dsimp only [j2, r']; omega
    rw [hi1, hi2, hxeq_adj]

/-- For `2 ≤ n`, summing `(stepSumMatrix a x).det` over monotone `x : Fin (n - 1) → range N`
coincides with summing over strictly monotone `x : Fin (n - 1) → Ico 1 N`. -/
theorem sum_monotone_det_stepSumMatrix_eq_sum_strictMono {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (N : ℕ) (a : Fin n → R) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range N).filter Monotone,
        (stepSumMatrix a x).det =
      ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.Ico 1 N).filter StrictMono,
        (stepSumMatrix a x).det := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_range] at hx ⊢
    exact ⟨fun r ↦ (hx.1 r).2, hx.2.monotone⟩
  · intro x hx hnot
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Ico] at hx hnot
    by_cases hsm : StrictMono x
    · have h0 : x ⟨0, by omega⟩ = 0 := by
        by_contra hne; apply hnot
        refine ⟨fun r ↦ ⟨?_, hx.1 r⟩, hsm⟩
        have hle : x ⟨0, by omega⟩ ≤ x r := hx.2 (Fin.mk_le_mk.2 (Nat.zero_le r.1))
        omega
      exact det_stepSumMatrix_eq_zero_of_zero hn a x h0
    · exact det_stepSumMatrix_eq_zero_of_not_strictMono hn a x hx.2 hsm

/-- Variant of `sum_monotone_det_stepSumMatrix_eq_sum_strictMono` over `Finset.Icc 1 (N - 1)`. -/
theorem sum_monotone_det_stepSumMatrix_eq_sum_strictMono_Icc {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (N : ℕ) (a : Fin n → R) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range N).filter Monotone,
        (stepSumMatrix a x).det =
      ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.Icc 1 (N - 1)).filter StrictMono,
        (stepSumMatrix a x).det := by
  have hico : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [sum_monotone_det_stepSumMatrix_eq_sum_strictMono hn N a, hico]

private theorem det_updateCol_sum {n : ℕ} {ι R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (j₀ : Fin n) (s : Finset ι) (f : ι → Fin n → R) :
    ∑ y ∈ s, (M.updateCol j₀ (f y)).det = (M.updateCol j₀ (∑ y ∈ s, f y)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact (Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ by simp).symm
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, ih, ← Matrix.det_updateCol_add]

/-- First-index telescoping identity reducing `∑ x, (powMatrix a x).det` (`1 ≤ x 0 < ... ≤ N`)
to `∑ z, (stepSumMatrix a z).det` (`1 ≤ z 0 < ... ≤ N - 1`) over any commutative ring `R`. -/
theorem prod_sub_one_mul_sum_powMatrix_eq_sum_stepSumMatrix {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (N : ℕ) (a : Fin n → R) :
    (∏ k : Fin n, (a k - 1)) *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 N).filter StrictMono,
          (powMatrix a x).det =
      (∏ k : Fin n, a k) *
        ∑ z ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.Icc 1 (N - 1)).filter StrictMono,
          (stepSumMatrix a z).det := by
  have hico : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [← hico]
  let S := (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 N).filter StrictMono
  let T := (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.Ico 1 N).filter StrictMono
  let toZ : (Fin n → ℕ) → Fin (n - 1) → ℕ := fun x r ↦ x ⟨r.1 + 1, by omega⟩ - 1
  let toY : (Fin n → ℕ) → ℕ := fun x ↦ x ⟨0, by omega⟩ - 1
  let mkX : (Fin (n - 1) → ℕ) → ℕ → Fin n → ℕ := fun z y₀ i ↦
    if hi : i.1 = 0 then y₀ + 1 else z ⟨i.1 - 1, by omega⟩ + 1
  have hsum_split :
      (∑ x ∈ S, (powMatrix a x).det) =
        ∑ p ∈ T.sigma (fun z ↦ Finset.range (z ⟨0, by omega⟩)),
          (powMatrix a (mkX p.1 p.2)).det := by
    refine Finset.sum_bij (fun x _ ↦ ⟨toZ x, toY x⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      simp only [Finset.mem_sigma, T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
        Finset.mem_range]
      have h01 : x ⟨0, by omega⟩ < x ⟨1, by omega⟩ := hx.2 (Fin.mk_lt_mk.2 (by omega))
      have hx0 : 1 ≤ x ⟨0, by omega⟩ := (hx.1 ⟨0, by omega⟩).1
      refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩, ?_⟩
      · have h0r : x ⟨0, by omega⟩ < x ⟨r.1 + 1, by omega⟩ := hx.2 (Fin.mk_lt_mk.2 (by omega))
        have hN := (hx.1 ⟨r.1 + 1, by omega⟩).2
        dsimp only [toZ]; omega
      · have h0r₁ : x ⟨0, by omega⟩ < x ⟨r₁.1 + 1, by omega⟩ := hx.2 (Fin.mk_lt_mk.2 (by omega))
        have hlt : x ⟨r₁.1 + 1, by omega⟩ < x ⟨r₂.1 + 1, by omega⟩ :=
          hx.2 (Fin.mk_lt_mk.2 (Nat.succ_lt_succ hr))
        dsimp only [toZ]; omega
      · have h1eq : (⟨(⟨0, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
          rfl
        dsimp only [toY, toZ]; rw [h1eq]; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx₁ hx₂
      have hz := congrArg Sigma.fst heq
      have hy : toY x₁ = toY x₂ := eq_of_heq (Sigma.ext_iff.1 heq).2
      ext i
      by_cases hi0 : i.1 = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h1 := (hx₁.1 ⟨0, by omega⟩).1; have h2 := (hx₂.1 ⟨0, by omega⟩).1
        dsimp only [toY] at hy; rw [hieq]; omega
      · have hz' := congrFun hz ⟨i.1 - 1, by omega⟩
        have hieq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        have h1 := (hx₁.1 i).1; have h2 := (hx₂.1 i).1
        dsimp only [toZ] at hz'; rw [hieq] at hz'; omega
    · rintro ⟨z, y₀⟩ hp
      simp only [Finset.mem_sigma, T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
        Finset.mem_range] at hp
      refine ⟨mkX z y₀, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · dsimp only [mkX]; split_ifs
          · have h0 := hp.1.1 ⟨0, by omega⟩; have hy := hp.2; omega
          · have hr := hp.1.1 ⟨i.1 - 1, by omega⟩; omega
        · dsimp only [mkX]; split_ifs with hi hj hj
          · have hi' : i.1 < j.1 := hij; omega
          · have hle : z ⟨0, by omega⟩ ≤ z ⟨j.1 - 1, by omega⟩ :=
              hp.1.2.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
            have hy := hp.2; omega
          · have hi' : i.1 < j.1 := hij; omega
          · have hij' : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) < ⟨j.1 - 1, by omega⟩ := by
              have : i.1 < j.1 := hij; exact Fin.mk_lt_mk.2 (by omega)
            have hlt := hp.1.2 hij'; omega
      · refine Sigma.ext (funext fun r ↦ ?_) (heq_of_eq ?_)
        · dsimp only [toZ, mkX]; have hne : r.1 + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          have hreq : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = r := Fin.ext (by dsimp only; omega)
          rw [hreq]; omega
        · dsimp only [toY, mkX]; simp only [↓reduceDIte]; omega
    · intro x hx
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      refine congrArg (fun u ↦ (powMatrix a u).det) (funext fun i ↦ ?_)
      dsimp only [mkX, toZ, toY]; split_ifs with hi
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        have h1 := (hx.1 ⟨0, by omega⟩).1; rw [hieq]; omega
      · have hieq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        have h1 := (hx.1 i).1; rw [hieq]; omega
  rw [hsum_split, Finset.sum_sigma, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let mkX' : ℕ → Fin n → ℕ := fun y₀ i ↦ if i.1 = 0 then y₀ else z ⟨i.1 - 1, by omega⟩
  have hdet_y : ∀ y₀ : ℕ,
      (∏ k : Fin n, (a k - 1)) * (powMatrix a (mkX z y₀)).det =
        (∏ k : Fin n, a k) *
          ((Matrix.of fun i (j : Fin n) ↦
              a i ^ z ⟨j.1 - 1, by omega⟩ * (a i - 1)).updateCol ⟨0, by omega⟩
            (fun i ↦ (a i - 1) * a i ^ y₀)).det := fun y₀ ↦ by
    have hpow :
        powMatrix a (mkX z y₀) = Matrix.of fun i j ↦ a i * (powMatrix a (mkX' y₀)) i j := by
      ext i j; rw [powMatrix_apply, Matrix.of_apply, powMatrix_apply]
      dsimp only [mkX, mkX']; split_ifs <;> rw [pow_succ']
    have hsub :
        (Matrix.of fun i j ↦ (a i - 1) * (powMatrix a (mkX' y₀)) i j) =
          (Matrix.of fun i (j : Fin n) ↦
              a i ^ z ⟨j.1 - 1, by omega⟩ * (a i - 1)).updateCol ⟨0, by omega⟩
            (fun i ↦ (a i - 1) * a i ^ y₀) := by
      ext i j; rw [Matrix.of_apply, powMatrix_apply]
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; rw [Matrix.updateCol_self]; dsimp only [mkX']; simp
      · have hjne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [Matrix.updateCol_ne hj, Matrix.of_apply]; dsimp only [mkX']
        simp only [hjne, ↓reduceIte, mul_comm]
    rw [hpow, Matrix.det_mul_column, mul_left_comm, ← Matrix.det_mul_column, hsub]
  rw [Finset.mul_sum]
  simp_rw [hdet_y, ← Finset.mul_sum]
  congr 1; rw [det_updateCol_sum]
  have hcol0 :
      (∑ y₀ ∈ Finset.range (z ⟨0, by omega⟩), fun i : Fin n ↦ (a i - 1) * a i ^ y₀) =
        fun i ↦ a i ^ z ⟨0, by omega⟩ - 1 := by
    ext i; rw [Finset.sum_apply, ← Finset.mul_sum, mul_geom_sum]
  rw [hcol0]
  let M0 := (Matrix.of fun i (j : Fin n) ↦
      a i ^ z ⟨j.1 - 1, by omega⟩ * (a i - 1)).updateCol ⟨0, by omega⟩
    (fun i ↦ a i ^ z ⟨0, by omega⟩ - 1)
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
  change M0.det = (stepSumMatrix a z).det
  rw [← Matrix.det_updateCol_add_self M0 h10]
  congr 1; ext i j; rw [stepSumMatrix_apply, dite_eq_left (by omega)]
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0; rw [Matrix.updateCol_ne h10.symm]; simp [M0]
  · by_cases hj1 : j = ⟨1, by omega⟩
    · subst hj1; rw [Matrix.updateCol_self]
      have h0eq : M0 i ⟨0, by omega⟩ = a i ^ z ⟨0, by omega⟩ - 1 := by simp [M0]
      have h1eq : M0 i ⟨1, by omega⟩ = a i ^ z ⟨0, by omega⟩ * (a i - 1) := by
        dsimp only [M0]; rw [Matrix.updateCol_ne h10, Matrix.of_apply]; rfl
      rw [h1eq, h0eq, pow_succ]; simp only [Nat.reduceEqDiff, ↓reduceIte]; ring
    · have hjne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hjne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      rw [Matrix.updateCol_ne hj1]; dsimp only [M0]
      rw [Matrix.updateCol_ne hj0, Matrix.of_apply]; simp [hjne0, hjne1]

end StepSumTelescoping

/-! ### 2. Base case and Section 1 induction -/

section SectionOneInduction

/-- Base case `n = 2` of the `stepSumMatrix` identity in cleared-denominator form over any
commutative ring `R`. -/
theorem pairProd_mul_sum_monotone_det_stepSumMatrix_two {R : Type*} [CommRing R] (N : ℕ)
    (a : Fin 2 → R) :
    pairProd a Finset.univ *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (2 - 1) ↦ Finset.range N).filter Monotone,
          (stepSumMatrix a x).det =
      ∑ J : Finset (Fin 2),
        (-1 : R) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
          (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N := by
  have hdom :
      (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range N).filter Monotone =
        (Finset.range N).image (fun k (_ : Fin 1) ↦ k) := by
    ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ⟨hx, _⟩; exact ⟨x 0, hx 0, funext fun i ↦ by rw [Fin.eq_zero i]⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩
  have hsum :
      (∑ x ∈ (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range N).filter Monotone,
          (stepSumMatrix a x).det) =
        ∑ k ∈ Finset.range N,
          ((a 1 - a 0) * (a 0 * a 1) ^ k +
            ((a 0 ^ (k + 1) - a 0 ^ k) - (a 1 ^ (k + 1) - a 1 ^ k))) := by
    rw [hdom, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.det_fin_two,
        stepSumMatrix_apply_zero (by omega) a _ 0 rfl,
        stepSumMatrix_apply_one (by omega) a _ 1 rfl,
        stepSumMatrix_apply_one (by omega) a _ 0 rfl,
        stepSumMatrix_apply_zero (by omega) a _ 1 rfl]
      simp only [pow_succ, mul_pow]; ring
    · intro k₁ _ k₂ _ h; exact congrFun h 0
  have hlhs_eval :
      (∑ k ∈ Finset.range N,
          ((a 1 - a 0) * (a 0 * a 1) ^ k +
            ((a 0 ^ (k + 1) - a 0 ^ k) - (a 1 ^ (k + 1) - a 1 ^ k)))) =
        (a 1 - a 0) * (∑ k ∈ Finset.range N, (a 0 * a 1) ^ k) + (a 0 ^ N - a 1 ^ N) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ a 0 ^ k),
      Finset.sum_range_sub (fun k ↦ a 1 ^ k), pow_zero]
    ring
  have hpp : pairProd a (Finset.univ : Finset (Fin 2)) = a 0 * a 1 - 1 := by
    rw [pairProd_def, Fin.prod_univ_two]
    have h0 : (Finset.univ.filter fun j : Fin 2 ↦ 0 < j) = {1} := by decide
    have h1 : (Finset.univ.filter fun j : Fin 2 ↦ 1 < j) = ∅ := by decide
    rw [h0, h1]; simp
  have hlhs :
      pairProd a Finset.univ *
          ∑ x ∈ (Fintype.piFinset fun _ : Fin (2 - 1) ↦ Finset.range N).filter Monotone,
            (stepSumMatrix a x).det =
        (a 1 - a 0) * ((a 0 * a 1) ^ N - 1) + (a 0 * a 1 - 1) * (a 0 ^ N - a 1 ^ N) := by
    change pairProd a Finset.univ *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range N).filter Monotone,
          (stepSumMatrix a x).det = _
    rw [hsum, hlhs_eval, hpp, mul_add, mul_left_comm (a 0 * a 1 - 1) (a 1 - a 0), mul_geom_sum]
  have hrhs_subsets :
      (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
    ext J; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  have hrhs :
      (∑ J : Finset (Fin 2),
          (-1 : R) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
            (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N) =
        (a 1 - a 0) * ((a 0 * a 1) ^ N - 1) + (a 0 * a 1 - 1) * (a 0 ^ N - a 1 ^ N) := by
    have hv : subsetVandermonde a (Finset.univ : Finset (Fin 2)) = a 1 - a 0 := by
      rw [subsetVandermonde_univ, Matrix.det_fin_two]; simp [Matrix.vandermonde_apply]
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by ext i; fin_cases i <;> decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by ext i; fin_cases i <;> decide
    have hnu : nu (Finset.univ : Finset (Fin 2)) = 3 := by
      rw [nu_def, Fin.sum_univ_two]; simp
    rw [hrhs_subsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      compl_empty, compl_univ, hc0, hc1, hnu]
    simp only [nu_empty, nu_singleton, subsetVandermonde_empty, subsetVandermonde_singleton, hv,
      Finset.prod_empty, Finset.prod_singleton, Finset.prod_const_one, mul_one, one_mul, pow_zero,
      Fin.val_zero, Fin.val_one]
    rw [Fin.prod_univ_two (fun j ↦ a j ^ N)]; ring
  rw [hlhs, hrhs]

private theorem pairProd_eq_mul_pairProd_erase {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) {J : Finset (Fin n)} {k : Fin n} (hk : k ∈ J) :
    pairProd a J = (∏ j ∈ J.erase k, (a k * a j - 1)) * pairProd a (J.erase k) := by
  rw [pairProd_def, pairProd_def, ← Finset.mul_prod_erase J _ hk]
  have hhk :
      (∏ j ∈ J with k < j, (a k * a j - 1)) =
        ∏ j ∈ J.erase k with k < j, (a k * a j - 1) := by
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hj, hkj⟩ ↦ ⟨⟨hkj.ne', hj⟩, hkj⟩, fun ⟨⟨_, hj⟩, hkj⟩ ↦ ⟨hj, hkj⟩⟩
  have hother :
      (∏ i ∈ J.erase k, ∏ j ∈ J with i < j, (a i * a j - 1)) =
        (∏ i ∈ J.erase k with i < k, (a k * a i - 1)) *
          ∏ i ∈ J.erase k, ∏ j ∈ J.erase k with i < j, (a i * a j - 1) := by
    have hterm : ∀ i ∈ J.erase k,
        (∏ j ∈ J with i < j, (a i * a j - 1)) =
          (if i < k then a k * a i - 1 else 1) *
            ∏ j ∈ J.erase k with i < j, (a i * a j - 1) := fun i _ ↦ by
      by_cases hik : i < k
      · rw [ite_eq_left hik, mul_comm (a k)]
        have hmem : k ∈ J.filter (i < ·) := Finset.mem_filter.2 ⟨hk, hik⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨hne, hj, hij⟩ ↦ ⟨⟨hne, hj⟩, hij⟩, fun ⟨⟨hne, hj⟩, hij⟩ ↦ ⟨hne, hj, hij⟩⟩
      · rw [ite_eq_right hik, one_mul]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hj, hij⟩ ↦ ⟨⟨fun h ↦ hik (h ▸ hij), hj⟩, hij⟩, fun ⟨⟨_, hj⟩, hij⟩ ↦ ⟨hj, hij⟩⟩
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (J.erase k) (· < k)]
    have hones : (∏ i ∈ (J.erase k).filter (fun i ↦ ¬ i < k), (1 : R)) = 1 :=
      Finset.prod_const_one
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.1 hi).2,
      Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.1 hi).2, hones, mul_one]
  rw [hhk, hother]
  have hsplit :
      (∏ j ∈ J.erase k with k < j, (a k * a j - 1)) *
          (∏ i ∈ J.erase k with i < k, (a k * a i - 1)) =
        ∏ j ∈ J.erase k, (a k * a j - 1) := by
    have hlt : (J.erase k).filter (k < ·) = (J.erase k).filter (fun j ↦ ¬ j < k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, not_lt]
      exact ⟨fun ⟨⟨hne, hj⟩, hkj⟩ ↦ ⟨⟨hne, hj⟩, hkj.le⟩,
        fun ⟨⟨hne, hj⟩, hjk⟩ ↦ ⟨⟨hne, hj⟩, lt_of_le_of_ne hjk hne.symm⟩⟩
    rw [hlt, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  calc
    (∏ j ∈ J.erase k with k < j, (a k * a j - 1)) *
        ((∏ i ∈ J.erase k with i < k, (a k * a i - 1)) *
          ∏ i ∈ J.erase k, ∏ j ∈ J.erase k with i < j, (a i * a j - 1))
        = ((∏ j ∈ J.erase k with k < j, (a k * a j - 1)) *
            (∏ i ∈ J.erase k with i < k, (a k * a i - 1))) *
            ∏ i ∈ J.erase k, ∏ j ∈ J.erase k with i < j, (a i * a j - 1) := by ring
    _ = (∏ j ∈ J.erase k, (a k * a j - 1)) *
          ∏ i ∈ J.erase k, ∏ j ∈ J.erase k with i < j, (a i * a j - 1) := by rw [hsplit]

private theorem sum_signed_sub_one_mul_subsetGamma_erase {n : ℕ} {K : Type*} [Field K]
    (a : Fin n → K) (ha : ∀ {i j : Fin n}, i ≠ j → a i * a j ≠ 1)
    {J' : Finset (Fin n)} (hJne : J'.Nonempty) :
    ∑ k ∈ J', (-1 : K) ^ (J'.filter fun i ↦ k < i).card * (a k - 1) *
        subsetGamma a (J'.erase k) =
      (∏ j ∈ J', a j - 1) * subsetGamma a J' := by
  classical
  obtain ⟨m', hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hJne).ne'
  let e := J'.orderEmbOfFin hm
  have he_mem : ∀ r : Fin (m' + 1), e r ∈ J' := fun r ↦ Finset.orderEmbOfFin_mem J' hm r
  have hpJ : pairProd a J' ≠ 0 := pairProd_ne_zero fun _ _ hij ↦ ha hij
  refine mul_left_cancel₀ hpJ ?_
  rw [Finset.mul_sum]
  have hreindex :
      (∑ k ∈ J', pairProd a J' *
          ((-1 : K) ^ (J'.filter fun i ↦ k < i).card * (a k - 1) *
            subsetGamma a (J'.erase k))) =
        ∑ r₀ : Fin (m' + 1),
          (-1 : K) ^ (r₀.1 + m') *
            ((a (e r₀) - 1) * ∏ s ∈ Finset.univ.erase r₀, (a (e r₀) * a (e s) - 1)) *
            ((vandermondeLastCol (a ∘ e) (fun r ↦ (a (e r) - 1) *
              ∏ s ∈ Finset.univ.erase r, (a (e r) * a (e s) - 1))).submatrix
              r₀.succAbove (Fin.last m').succAbove).det := by
    refine (Finset.sum_bij (fun r₀ _ ↦ e r₀) (fun r₀ _ ↦ he_mem r₀)
      (fun _ _ _ _ h ↦ e.injective h) ?_ fun r₀ _ ↦ ?_).symm
    · intro k hk
      rw [← Finset.image_orderEmbOfFin_univ J' hm] at hk
      obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.1 hk; exact ⟨r₀, Finset.mem_univ r₀, hr₀⟩
    · have hp_erase : pairProd a (J'.erase (e r₀)) ≠ 0 :=
        pairProd_ne_zero fun _ _ hij ↦ ha hij
      have hclear : pairProd a J' * subsetGamma a (J'.erase (e r₀)) =
          (∏ j ∈ J'.erase (e r₀), (a (e r₀) * a j - 1)) *
            subsetVandermonde a (J'.erase (e r₀)) := by
        rw [subsetGamma_def, pairProd_eq_mul_pairProd_erase a (he_mem r₀)]; field_simp
      have hprod_erase :
          (∏ s ∈ Finset.univ.erase r₀, (a (e r₀) * a (e s) - 1)) =
            ∏ j ∈ J'.erase (e r₀), (a (e r₀) * a j - 1) := by
        have him : (Finset.univ.erase r₀).image e = J'.erase (e r₀) := by
          ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨s, hs, rfl⟩; exact ⟨fun h ↦ hs (e.injective h), he_mem s⟩
          · rintro ⟨hxne, hx⟩
            rw [← Finset.image_orderEmbOfFin_univ J' hm] at hx
            obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
            exact ⟨s, fun h ↦ hxne (congrArg e h), rfl⟩
        rw [← him, Finset.prod_image fun _ _ _ _ h ↦ e.injective h]
      have hsign :
          (-1 : K) ^ (J'.filter fun i ↦ e r₀ < i).card = (-1 : K) ^ (r₀.1 + m') := by
        have him : (Finset.univ.filter fun s : Fin (m' + 1) ↦ r₀ < s).image e =
            J'.filter fun i ↦ e r₀ < i := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs, rfl⟩; exact ⟨he_mem s, e.strictMono hs⟩
          · rintro ⟨hx, hlt⟩
            rw [← Finset.image_orderEmbOfFin_univ J' hm] at hx
            obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
            exact ⟨s, e.lt_iff_lt.1 hlt, rfl⟩
        have him_val :
            ((Finset.univ.filter fun s : Fin (m' + 1) ↦ r₀ < s).image Fin.val) =
              Finset.Ico (r₀.1 + 1) (m' + 1) := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          exact ⟨fun ⟨s, hs, hx⟩ ↦ hx ▸ ⟨hs, s.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
        have hcard : (J'.filter fun i ↦ e r₀ < i).card = m' - r₀.1 := by
          rw [← him, Finset.card_image_of_injective _ e.injective,
            ← Finset.card_image_of_injective _ Fin.val_injective, him_val, Nat.card_Ico]; omega
        have hrle : r₀.1 ≤ m' := Nat.lt_succ_iff.1 r₀.2
        have hexp : r₀.1 + m' = (m' - r₀.1) + 2 * r₀.1 := by omega
        rw [hcard, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      have hsubm :
          ((vandermondeLastCol (a ∘ e) (fun r ↦ (a (e r) - 1) *
              ∏ s ∈ Finset.univ.erase r, (a (e r) * a (e s) - 1))).submatrix
              r₀.succAbove (Fin.last m').succAbove).det =
            subsetVandermonde a (J'.erase (e r₀)) := by
        have hJ_erase : (J'.erase (e r₀)).card = m' := by
          rw [Finset.card_erase_of_mem (he_mem r₀), hm, Nat.succ_sub_one]
        let g : Fin m' ↪o Fin n :=
          OrderEmbedding.ofStrictMono (fun i ↦ e (r₀.succAbove i))
            (e.strictMono.comp (Fin.strictMono_succAbove r₀))
        have hg_eq : g = (J'.erase (e r₀)).orderEmbOfFin hJ_erase :=
          Finset.orderEmbOfFin_unique' hJ_erase fun i ↦
            Finset.mem_erase.2 ⟨e.injective.ne (Fin.succAbove_ne r₀ i),
              he_mem (r₀.succAbove i)⟩
        rw [subsetVandermonde_eq_subsetVandermondePow a (J'.erase (e r₀)) hJ_erase,
          subsetVandermondePow_def]
        congr 1; ext i c
        rw [Matrix.submatrix_apply, Fin.succAbove_last, vandermondeLastCol_apply_lt _ _ _
          (by simp only [Fin.val_castSucc]; exact Nat.succ_lt_succ c.2), Function.comp_apply,
          Matrix.of_apply, ← hg_eq]
        rfl
      refine (calc
        pairProd a J' * ((-1 : K) ^ (J'.filter fun i ↦ e r₀ < i).card * (a (e r₀) - 1) *
            subsetGamma a (J'.erase (e r₀)))
            = (-1 : K) ^ (J'.filter fun i ↦ e r₀ < i).card * (a (e r₀) - 1) *
                (pairProd a J' * subsetGamma a (J'.erase (e r₀))) := by ring
        _ = (-1 : K) ^ (r₀.1 + m') * (a (e r₀) - 1) *
              ((∏ s ∈ Finset.univ.erase r₀, (a (e r₀) * a (e s) - 1)) *
                subsetVandermonde a (J'.erase (e r₀))) := by rw [hsign, hclear, hprod_erase]
        _ = (-1 : K) ^ (r₀.1 + m') *
              ((a (e r₀) - 1) * ∏ s ∈ Finset.univ.erase r₀, (a (e r₀) * a (e s) - 1)) *
              ((vandermondeLastCol (a ∘ e) (fun r ↦ (a (e r) - 1) *
                ∏ s ∈ Finset.univ.erase r, (a (e r) * a (e s) - 1))).submatrix
                r₀.succAbove (Fin.last m').succAbove).det := by rw [hsubm]; ring).symm
  rw [hreindex]
  have hcol_det :
      (∑ r₀ : Fin (m' + 1),
          (-1 : K) ^ (r₀.1 + m') *
            ((a (e r₀) - 1) * ∏ s ∈ Finset.univ.erase r₀, (a (e r₀) * a (e s) - 1)) *
            ((vandermondeLastCol (a ∘ e) (fun r ↦ (a (e r) - 1) *
              ∏ s ∈ Finset.univ.erase r, (a (e r) * a (e s) - 1))).submatrix
              r₀.succAbove (Fin.last m').succAbove).det) =
        (vandermondeLastCol (a ∘ e) (fun r ↦ (a (e r) - 1) *
          ∏ s ∈ Finset.univ.erase r, (a (e r) * a (e s) - 1))).det := by
    rw [Matrix.det_succ_column _ (Fin.last m')]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [vandermondeLastCol_apply_last _ _ r₀ (by simp)]; simp only [Fin.val_last]
  rw [hcol_det]
  change (vandermondeLastCol (a ∘ e)
      (fun i ↦ ((a ∘ e) i - 1) * ∏ j ∈ Finset.univ.erase i, ((a ∘ e) i * (a ∘ e) j - 1))).det = _
  rw [det_vandermondeLastCol_sub_one_mul_prod (by omega) (a ∘ e)]
  have hprod_eq : (∏ r : Fin (m' + 1), (a ∘ e) r) = ∏ j ∈ J', a j := by
    rw [← Finset.image_orderEmbOfFin_univ J' hm]
    exact (Finset.prod_image fun _ _ _ _ h ↦ e.injective h).symm
  have hv_eq : subsetVandermonde (a ∘ e) Finset.univ = subsetVandermonde a J' := by
    rw [subsetVandermonde_eq_subsetVandermondePow a J' hm, subsetVandermondePow_def,
      subsetVandermonde_univ]
    congr 1
  have hrhs_eq :
      pairProd a J' * ((∏ j ∈ J', a j - 1) * subsetGamma a J') =
        (∏ j ∈ J', a j - 1) * subsetVandermonde a J' := by
    rw [subsetGamma_def]; field_simp
  rw [hprod_eq, hv_eq, hrhs_eq]

private theorem sum_monotone_det_stepSumMatrix_snoc {d : ℕ} {R : Type*} [CommRing R]
    (N : ℕ) (a : Fin (d + 3) → R) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (d + 2) ↦ Finset.range N).filter Monotone,
        (stepSumMatrix a x).det =
      ∑ x_last ∈ Finset.range N,
        ∑ x' ∈ (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range x_last).filter Monotone,
          (stepSumMatrix a (Fin.snoc (α := fun _ ↦ ℕ) x' x_last)).det := by
  let S := (Fintype.piFinset fun _ : Fin (d + 2) ↦ Finset.range N).filter Monotone
  have hfilt :
      (∑ x ∈ S, (stepSumMatrix a x).det) =
        ∑ x ∈ S.filter (fun x ↦ x (Fin.last d).castSucc < x (Fin.last (d + 1))),
          (stepSumMatrix a x).det := by
    refine (Finset.sum_filter_of_ne fun x hx hne ↦ ?_).symm
    by_contra hnot; rw [Finset.mem_filter] at hx
    have hlt_idx : (Fin.last d).castSucc < Fin.last (d + 1) := Fin.mk_lt_mk.2 (by simp)
    have heq : x (Fin.last d).castSucc = x (Fin.last (d + 1)) :=
      le_antisymm (hx.2 hlt_idx.le) (not_lt.1 hnot)
    exact hne (det_stepSumMatrix_eq_zero_of_not_strictMono (by omega) a x hx.2
      fun hsm ↦ (hsm hlt_idx).ne heq)
  rw [hfilt]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x (Fin.last (d + 1)), Fin.init x⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨hx.1.1 (Fin.last (d + 1)), fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
    · exact lt_of_le_of_lt (hx.1.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last r))) hx.2
    · exact hx.1.2 (Fin.castSucc_le_castSucc_iff.2 hr)
  · intro x₁ _ x₂ _ heq
    have hlast : x₁ (Fin.last (d + 1)) = x₂ (Fin.last (d + 1)) := congrArg Sigma.fst heq
    have hinit : Fin.init x₁ = Fin.init x₂ := eq_of_heq (Sigma.ext_iff.1 heq).2
    rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, hinit, hlast]
  · rintro ⟨x_last, x'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset] at hp
    refine ⟨Fin.snoc (α := fun _ ↦ ℕ) x' x_last, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
      · refine Fin.lastCases (by rw [Fin.snoc_last]; exact hp.1)
          (fun r ↦ by rw [Fin.snoc_castSucc]; exact lt_trans (hp.2.1 r) hp.1) i
      · by_cases hi : i = Fin.last (d + 1) <;> by_cases hj : j = Fin.last (d + 1)
        · subst hi; subst hj; exact le_rfl
        · exfalso; have hlt : j < i := hi ▸ Fin.lt_last_iff_ne_last.2 hj; exact (not_le.2 hlt) hij
        · subst hj
          rw [← Fin.castSucc_castLT i (Fin.lt_last_iff_ne_last.2 hi), Fin.snoc_castSucc,
            Fin.snoc_last]
          exact (hp.2.1 _).le
        · have hi' := Fin.lt_last_iff_ne_last.2 hi
          have hj' := Fin.lt_last_iff_ne_last.2 hj
          rw [← Fin.castSucc_castLT i hi', ← Fin.castSucc_castLT j hj', Fin.snoc_castSucc,
            Fin.snoc_castSucc]
          exact hp.2.2 (Fin.castSucc_le_castSucc_iff.1
            (by rwa [Fin.castSucc_castLT, Fin.castSucc_castLT]))
      · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hp.2.1 (Fin.last d)
    · exact Sigma.ext (by simp) (heq_of_eq (by simp))
  · intro x _; rw [Fin.snoc_init_self]

private theorem det_stepSumMatrix_snoc {d : ℕ} {R : Type*} [CommRing R]
    (a : Fin (d + 3) → R) (x' : Fin (d + 1) → ℕ) (x_last : ℕ) :
    (stepSumMatrix a (Fin.snoc (α := fun _ ↦ ℕ) x' x_last)).det =
      ∑ k : Fin (d + 3),
        (-1 : R) ^ (d + 2 - k.1) * (a k - 1) * a k ^ x_last *
          (stepSumMatrix (a ∘ k.succAbove) x').det := by
  rw [Matrix.det_succ_column (stepSumMatrix a (Fin.snoc (α := fun _ ↦ ℕ) x' x_last))
    (Fin.last (d + 2))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsign : (-1 : R) ^ (k.1 + (Fin.last (d + 2) : ℕ)) = (-1 : R) ^ (d + 2 - k.1) := by
    have hk : k.1 ≤ d + 2 := Nat.lt_succ_iff.1 k.2
    have hexp : k.1 + (Fin.last (d + 2) : ℕ) = (d + 2 - k.1) + 2 * k.1 := by
      simp only [Fin.val_last]; omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hentry :
      stepSumMatrix a (Fin.snoc (α := fun _ ↦ ℕ) x' x_last) k (Fin.last (d + 2)) =
        a k ^ x_last * (a k - 1) := by
    rw [stepSumMatrix_apply_ge_two (by omega) a _ k (by simp)]
    have hlast : (⟨(Fin.last (d + 2) : ℕ) - 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := by
      ext; simp
    rw [hlast, Fin.snoc_last]
  have hsubm :
      (stepSumMatrix a (Fin.snoc (α := fun _ ↦ ℕ) x' x_last)).submatrix
          k.succAbove (Fin.last (d + 2)).succAbove =
        stepSumMatrix (a ∘ k.succAbove) x' := by
    ext i c
    rw [Matrix.submatrix_apply, Fin.succAbove_last, stepSumMatrix_apply, stepSumMatrix_apply,
      dite_eq_left (by omega), dite_eq_left (by omega)]
    have h0eq : Fin.snoc (α := fun _ ↦ ℕ) x' x_last ⟨0, by omega⟩ = x' ⟨0, by omega⟩ := by
      have hc : (⟨0, by omega⟩ : Fin (d + 2)) = (⟨0, by omega⟩ : Fin (d + 1)).castSucc := rfl
      rw [hc, Fin.snoc_castSucc]
    by_cases hc0 : c.1 = 0
    · simp only [Fin.val_castSucc, hc0, ↓reduceIte, h0eq, Function.comp_apply]
    · by_cases hc1 : c.1 = 1
      · simp only [Fin.val_castSucc, hc1, ↓reduceIte, h0eq, Function.comp_apply]
      · have hceq :
            (⟨c.1 - 1, by omega⟩ : Fin (d + 2)) = (⟨c.1 - 1, by omega⟩ : Fin (d + 1)).castSucc :=
          rfl
        simp only [Fin.val_castSucc, hc0, hc1, ↓reduceIte, hceq, Fin.snoc_castSucc,
          Function.comp_apply]
  rw [hsign, hentry, hsubm]; ring

private theorem sum_monotone_det_stepSumMatrix_field_succ {d : ℕ} {K : Type*} [Field K]
    (ih : ∀ (N : ℕ) (b : Fin (d + 2) → K),
      (∀ {i j : Fin (d + 2)}, i ≠ j → b i * b j ≠ 1) →
      ∑ x ∈ (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range N).filter Monotone,
          (stepSumMatrix b x).det =
        ∑ J : Finset (Fin (d + 2)),
          (-1 : K) ^ nu Jᶜ * subsetGamma b J * subsetGamma b Jᶜ * ∏ j ∈ J, b j ^ N)
    (N : ℕ) (a : Fin (d + 3) → K)
    (ha : ∀ {i j : Fin (d + 3)}, i ≠ j → a i * a j ≠ 1) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (d + 2) ↦ Finset.range N).filter Monotone,
        (stepSumMatrix a x).det =
      ∑ J : Finset (Fin (d + 3)),
        (-1 : K) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ N := by
  rw [sum_monotone_det_stepSumMatrix_snoc N a]
  simp_rw [det_stepSumMatrix_snoc]
  have hstep1 :
      (∑ x_last ∈ Finset.range N,
          ∑ x' ∈ (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range x_last).filter Monotone,
            ∑ k : Fin (d + 3),
              (-1 : K) ^ (d + 2 - k.1) * (a k - 1) * a k ^ x_last *
                (stepSumMatrix (a ∘ k.succAbove) x').det) =
        ∑ k : Fin (d + 3), ∑ S : Finset (Fin (d + 2)),
          (-1 : K) ^ (d + 2 - k.1) * (a k - 1) * (-1 : K) ^ nu Sᶜ *
            subsetGamma (a ∘ k.succAbove) S * subsetGamma (a ∘ k.succAbove) Sᶜ *
            ∑ x_last ∈ Finset.range N, (a k * ∏ j ∈ S, a (k.succAbove j)) ^ x_last := by
    conv_lhs => enter [2, x_last]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hak : ∀ {i j : Fin (d + 2)}, i ≠ j → (a ∘ k.succAbove) i * (a ∘ k.succAbove) j ≠ 1 :=
      fun hij ↦ ha (Fin.succAbove_right_injective.ne hij)
    have hinner : ∀ x_last ∈ Finset.range N,
        (∑ x' ∈ (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range x_last).filter Monotone,
            (-1 : K) ^ (d + 2 - k.1) * (a k - 1) * a k ^ x_last *
              (stepSumMatrix (a ∘ k.succAbove) x').det) =
          ∑ S : Finset (Fin (d + 2)),
            (-1 : K) ^ (d + 2 - k.1) * (a k - 1) * a k ^ x_last *
              ((-1 : K) ^ nu Sᶜ * subsetGamma (a ∘ k.succAbove) S *
                subsetGamma (a ∘ k.succAbove) Sᶜ * ∏ j ∈ S, a (k.succAbove j) ^ x_last) := by
      intro x_last _
      rw [← Finset.mul_sum, ih x_last (a ∘ k.succAbove) hak, Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x_last _ ↦ ?_
    rw [mul_pow, ← Finset.prod_pow]; ring
  rw [hstep1]
  let P := (Finset.univ : Finset (Finset (Fin (d + 3)))).filter Finset.Nonempty
  have hreindex :
      (∑ k : Fin (d + 3), ∑ S : Finset (Fin (d + 2)),
          (-1 : K) ^ (d + 2 - k.1) * (a k - 1) * (-1 : K) ^ nu Sᶜ *
            subsetGamma (a ∘ k.succAbove) S * subsetGamma (a ∘ k.succAbove) Sᶜ *
            ∑ x_last ∈ Finset.range N, (a k * ∏ j ∈ S, a (k.succAbove j)) ^ x_last) =
        ∑ J' ∈ P, ∑ k ∈ J',
          (-1 : K) ^ nu J'ᶜ * subsetGamma a J'ᶜ *
            ((-1 : K) ^ (J'.filter fun i ↦ k < i).card * (a k - 1) *
              subsetGamma a (J'.erase k)) *
            ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last := by
    rw [← Finset.sum_product', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨insert p.1 (p.2.image p.1.succAbove), p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, S⟩ _
      simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.insert_nonempty _ _, Finset.mem_insert_self _ _⟩
    · rintro ⟨k₁, S₁⟩ _ ⟨k₂, S₂⟩ _ heq
      have hk : k₁ = k₂ := eq_of_heq (Sigma.ext_iff.1 heq).2
      subst hk
      have hJ : insert k₁ (S₁.image k₁.succAbove) = insert k₁ (S₂.image k₁.succAbove) :=
        congrArg Sigma.fst heq
      have hnot₁ : k₁ ∉ S₁.image k₁.succAbove := by
        simp only [Finset.mem_image]; rintro ⟨s, _, hs⟩; exact Fin.succAbove_ne k₁ s hs
      have hnot₂ : k₁ ∉ S₂.image k₁.succAbove := by
        simp only [Finset.mem_image]; rintro ⟨s, _, hs⟩; exact Fin.succAbove_ne k₁ s hs
      have him : S₁.image k₁.succAbove = S₂.image k₁.succAbove := by
        have he := congrArg (fun T ↦ T.erase k₁) hJ
        rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at he
      have hS : S₁ = S₂ := by
        ext s; have hs := congrArg (fun T ↦ k₁.succAbove s ∈ T) him
        simp only [Finset.mem_image, Fin.succAbove_right_injective.eq_iff, exists_eq_right] at hs
        exact eq_iff_iff.1 hs
      exact Prod.ext rfl hS
    · rintro ⟨J', k⟩ hp
      simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let S := (J'.erase k).preimage k.succAbove Fin.succAbove_right_injective.injOn
      refine ⟨(k, S), Finset.mem_univ _, Sigma.ext ?_ (heq_of_eq rfl)⟩
      have him : S.image k.succAbove = J'.erase k := by
        ext x; simp only [Finset.mem_image, Finset.mem_preimage, S, Finset.mem_erase]
        constructor
        · rintro ⟨s, hs, rfl⟩; exact hs
        · rintro ⟨hxk, hx⟩; obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hxk
          exact ⟨s, ⟨hxk, hx⟩, rfl⟩
      dsimp only; rw [him, Finset.insert_erase hp.2]
    · rintro ⟨k, S⟩ _; dsimp only
      let J' := insert k (S.image k.succAbove)
      have hnot : k ∉ S.image k.succAbove := by
        simp only [Finset.mem_image]; rintro ⟨s, _, hs⟩; exact Fin.succAbove_ne k s hs
      have hJer : J'.erase k = S.image k.succAbove := Finset.erase_insert hnot
      have hJc : J'ᶜ = Sᶜ.image k.succAbove := by
        ext x; simp only [J', Finset.mem_compl, Finset.mem_insert, Finset.mem_image, not_or]
        constructor
        · rintro ⟨hxk, hx⟩; obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hxk
          exact ⟨s, fun hs ↦ hx ⟨s, hs, rfl⟩, rfl⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨Fin.succAbove_ne k s, fun ⟨t, ht, hst⟩ ↦
            hs (Fin.succAbove_right_injective hst ▸ ht)⟩
      have hgam1 : subsetGamma (a ∘ k.succAbove) S = subsetGamma a (J'.erase k) := by
        rw [hJer, subsetGamma_image_succAbove]
      have hgam2 : subsetGamma (a ∘ k.succAbove) Sᶜ = subsetGamma a J'ᶜ := by
        rw [hJc, subsetGamma_image_succAbove]
      have hprod : a k * (∏ j ∈ S, a (k.succAbove j)) = ∏ j ∈ J', a j := by
        rw [← Finset.prod_image (f := a) fun _ _ _ _ h ↦ Fin.succAbove_right_injective h,
          ← hJer, Finset.mul_prod_erase J' a (Finset.mem_insert_self k _)]
      have hnu_skip : nu Sᶜ = nuSkip k J'ᶜ := by rw [hJc, nuSkip_image_succAbove]
      have hk_not_mem : k ∉ J'ᶜ := by
        simp only [Finset.mem_compl, not_not, J']; exact Finset.mem_insert_self k _
      have hnu_add : nuSkip k J'ᶜ + (J'ᶜ.filter fun i ↦ k < i).card = nu J'ᶜ := by
        convert nuSkip_add_card_filter_lt hk_not_mem
      have hpart :
          (J'.filter fun i ↦ k < i).card + (J'ᶜ.filter fun i ↦ k < i).card = d + 2 - k.1 := by
        have hunion :
            (Finset.univ.filter fun i : Fin (d + 3) ↦ k < i).card =
              (J'.filter fun i ↦ k < i).card + (J'ᶜ.filter fun i ↦ k < i).card := by
          rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (k < ·)) (· ∈ J')]
          congr 1 <;> [congr 1; congr 1] <;> · ext i; simp [Finset.mem_filter, and_comm]
        have him_val :
            ((Finset.univ.filter fun i : Fin (d + 3) ↦ k < i).image Fin.val) =
              Finset.Ico (k.1 + 1) (d + 3) := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          exact ⟨fun ⟨s, hs, hx⟩ ↦ hx ▸ ⟨hs, s.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
        have huniv : (Finset.univ.filter fun i : Fin (d + 3) ↦ k < i).card = d + 2 - k.1 := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective, him_val, Nat.card_Ico]; omega
        omega
      have hexp : d + 2 - k.1 + nu Sᶜ = nu J'ᶜ + (J'.filter fun i ↦ k < i).card := by
        rw [hnu_skip]; omega
      have hsign :
          (-1 : K) ^ (d + 2 - k.1) * (-1 : K) ^ nu Sᶜ =
            (-1 : K) ^ nu J'ᶜ * (-1 : K) ^ (J'.filter fun i ↦ k < i).card := by
        rw [← pow_add, ← pow_add, hexp]
      rw [hgam1, hgam2, hprod]
      calc
        (-1 : K) ^ (d + 2 - k.1) * (a k - 1) * (-1 : K) ^ nu Sᶜ *
            subsetGamma a (J'.erase k) * subsetGamma a J'ᶜ *
            ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last
            = ((-1 : K) ^ (d + 2 - k.1) * (-1 : K) ^ nu Sᶜ) * (a k - 1) *
                subsetGamma a (J'.erase k) * subsetGamma a J'ᶜ *
                ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last := by ring
        _ = (-1 : K) ^ nu J'ᶜ * subsetGamma a J'ᶜ *
              ((-1 : K) ^ (J'.filter fun i ↦ k < i).card * (a k - 1) *
                subsetGamma a (J'.erase k)) *
              ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last := by rw [hsign]; ring
  rw [hreindex]
  have hstep2 :
      (∑ J' ∈ P, ∑ k ∈ J',
          (-1 : K) ^ nu J'ᶜ * subsetGamma a J'ᶜ *
            ((-1 : K) ^ (J'.filter fun i ↦ k < i).card * (a k - 1) *
              subsetGamma a (J'.erase k)) *
            ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last) =
        (∑ J' ∈ P, (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ *
            ∏ j ∈ J', a j ^ N) -
          ∑ J' ∈ P, (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
    have hJne : J'.Nonempty := (Finset.mem_filter.1 hJ').2
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      sum_signed_sub_one_mul_subsetGamma_erase a ha hJne]
    have hgeom :
        (∏ j ∈ J', a j - 1) * ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last =
          (∏ j ∈ J', a j ^ N) - 1 := by
      rw [mul_geom_sum, Finset.prod_pow]
    calc
      (-1 : K) ^ nu J'ᶜ * subsetGamma a J'ᶜ * ((∏ j ∈ J', a j - 1) * subsetGamma a J') *
          ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last
          = (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ *
              ((∏ j ∈ J', a j - 1) * ∑ x_last ∈ Finset.range N, (∏ j ∈ J', a j) ^ x_last) := by
            ring
      _ = (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ *
            ((∏ j ∈ J', a j ^ N) - 1) := by rw [hgeom]
      _ = (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ * ∏ j ∈ J', a j ^ N -
            (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ := by ring
  rw [hstep2, sub_eq_add_neg, sum_nonempty_nu_subsetGamma_eq (by omega) a ha]
  conv_rhs =>
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (d + 3))))
      Finset.Nonempty]
  have hnot :
      (Finset.univ : Finset (Finset (Fin (d + 3)))).filter (fun J' ↦ ¬ J'.Nonempty) = {∅} := by
    ext J'; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hnot, Finset.sum_singleton, compl_empty, subsetGamma_empty, Finset.prod_empty, mul_one,
    mul_one]

private theorem pairProd_mul_sum_nu_subsetGamma {n : ℕ} {K : Type*} [Field K] (N : ℕ)
    (a : Fin n → K) (ha : ∀ {i j : Fin n}, i ≠ j → a i * a j ≠ 1) :
    pairProd a Finset.univ *
        (∑ J : Finset (Fin n),
          (-1 : K) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ N) =
      ∑ J : Finset (Fin n),
        (-1 : K) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
          (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  calc
    pairProd a Finset.univ *
        ((-1 : K) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ N)
        = (-1 : K) ^ nu Jᶜ * (pairProd a Finset.univ *
            (subsetGamma a J * subsetGamma a Jᶜ)) * ∏ j ∈ J, a j ^ N := by ring
    _ = (-1 : K) ^ nu Jᶜ * ((∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
          (subsetVandermonde a J * subsetVandermonde a Jᶜ)) * ∏ j ∈ J, a j ^ N := by
          rw [pairProd_univ_mul_subsetGamma_mul_subsetGamma_compl a J ha]
    _ = (-1 : K) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
          (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N := by ring

/-- Section 1 `stepSumMatrix` identity over an arbitrary field `K` for `2 ≤ n`, assuming
`a i * a j ≠ 1` for `i ≠ j`. -/
theorem sum_monotone_det_stepSumMatrix_field {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n)
    (N : ℕ) (a : Fin n → K) (ha : ∀ {i j : Fin n}, i ≠ j → a i * a j ≠ 1) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range N).filter Monotone,
        (stepSumMatrix a x).det =
      ∑ J : Finset (Fin n),
        (-1 : K) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ N := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction d generalizing N with
  | zero =>
    refine mul_left_cancel₀ (pairProd_ne_zero (J := Finset.univ) fun _ _ hij ↦ ha hij) ?_
    rw [pairProd_mul_sum_monotone_det_stepSumMatrix_two N a, pairProd_mul_sum_nu_subsetGamma N a ha]
  | succ d ih =>
    exact sum_monotone_det_stepSumMatrix_field_succ ih N a ha

/-- Strictly monotone `Finset.Icc 1 (N - 1)` variant of `sum_monotone_det_stepSumMatrix_field`. -/
theorem sum_strictMono_det_stepSumMatrix_field {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n)
    (N : ℕ) (a : Fin n → K) (ha : ∀ {i j : Fin n}, i ≠ j → a i * a j ≠ 1) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.Icc 1 (N - 1)).filter StrictMono,
        (stepSumMatrix a x).det =
      ∑ J : Finset (Fin n),
        (-1 : K) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ N := by
  rw [← sum_monotone_det_stepSumMatrix_eq_sum_strictMono_Icc hn N a]
  exact sum_monotone_det_stepSumMatrix_field hn N a ha

end SectionOneInduction

/-! ### 3. Polynomial transfer and main determinantal identity -/

section PolynomialTransferAndMainTheorem

private theorem mvPolynomial_X_mul_ne_one {n : ℕ} (i j : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) * MvPolynomial.X j ≠ 1 := by
  intro h; have hev := congrArg (MvPolynomial.eval (0 : Fin n → ℤ)) h; simp at hev

private theorem map_stepSumMatrix_lhs {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N : ℕ) (a : Fin n → R) :
    f (pairProd a Finset.univ *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range N).filter Monotone,
          (stepSumMatrix a x).det) =
      pairProd (fun i ↦ f (a i)) Finset.univ *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range N).filter Monotone,
          (stepSumMatrix (fun i ↦ f (a i)) x).det := by
  rw [map_mul, map_pairProd, map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [f.map_det]; change ((stepSumMatrix a x).map f).det = _; rw [map_stepSumMatrix]

private theorem map_stepSumMatrix_rhs {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N : ℕ) (a : Fin n → R) :
    f (∑ J : Finset (Fin n),
        (-1 : R) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
          (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N) =
      ∑ J : Finset (Fin n),
        (-1 : S) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (f (a i) * f (a j) - 1)) *
          (subsetVandermonde (fun i ↦ f (a i)) J *
            subsetVandermonde (fun i ↦ f (a i)) Jᶜ) *
          ∏ j ∈ J, f (a j) ^ N := by
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_prod, map_sub,
    map_subsetVandermonde]

/-- Universal cleared-denominator `stepSumMatrix` identity over any commutative ring `R` for
`2 ≤ n`. -/
theorem pairProd_mul_sum_monotone_det_stepSumMatrix {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (N : ℕ) (a : Fin n → R) :
    pairProd a Finset.univ *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range N).filter Monotone,
          (stepSumMatrix a x).det =
      ∑ J : Finset (Fin n),
        (-1 : R) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
          (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N := by
  let P := MvPolynomial (Fin n) ℤ
  let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  let xP : Fin n → P := MvPolynomial.X
  let xK : Fin n → K := fun i ↦ ι (xP i)
  have hxK : ∀ {i j : Fin n}, i ≠ j → xK i * xK j ≠ 1 := fun {i j} _ h ↦ by
    apply mvPolynomial_X_mul_ne_one i j
    refine IsFractionRing.injective P K ?_
    simpa only [xK, xP, map_mul, map_one] using h
  have hK := congrArg (pairProd xK Finset.univ * ·)
    (sum_monotone_det_stepSumMatrix_field hn N xK hxK)
  rw [pairProd_mul_sum_nu_subsetGamma N xK hxK] at hK
  have hP :
      pairProd xP Finset.univ *
          ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range N).filter Monotone,
            (stepSumMatrix xP x).det =
        ∑ J : Finset (Fin n),
          (-1 : P) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (xP i * xP j - 1)) *
            (subsetVandermonde xP J * subsetVandermonde xP Jᶜ) * ∏ j ∈ J, xP j ^ N := by
    refine IsFractionRing.injective P K ?_
    change ι _ = ι _
    rw [map_stepSumMatrix_lhs ι N xP, map_stepSumMatrix_rhs ι N xP]
    exact hK
  let φ : P →+* R := (MvPolynomial.aeval a).toRingHom
  have hφ : ∀ i : Fin n, φ (xP i) = a i := fun i ↦ MvPolynomial.aeval_X a i
  have hres := congrArg φ hP
  rw [map_stepSumMatrix_lhs φ N xP, map_stepSumMatrix_rhs φ N xP] at hres
  simpa only [hφ] using hres

/-- Universal cleared-denominator `stepSumMatrix` identity over `Finset.Icc 1 (N - 1)`. -/
theorem pairProd_mul_sum_strictMono_det_stepSumMatrix {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (N : ℕ) (a : Fin n → R) :
    pairProd a Finset.univ *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.Icc 1 (N - 1)).filter StrictMono,
          (stepSumMatrix a x).det =
      ∑ J : Finset (Fin n),
        (-1 : R) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
          (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N := by
  rw [← sum_monotone_det_stepSumMatrix_eq_sum_strictMono_Icc hn N a]
  exact pairProd_mul_sum_monotone_det_stepSumMatrix hn N a

/-- Universal cleared-denominator determinantal identity over any commutative ring `R` and all
`n, N : ℕ`. -/
theorem sum_det_powMatrix_mul_denom_eq {n : ℕ} {R : Type*} [CommRing R] (N : ℕ) (a : Fin n → R) :
    pairProd a Finset.univ * (∏ k : Fin n, (a k - 1)) *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 N).filter StrictMono,
          (powMatrix a x).det =
      (∏ k : Fin n, a k) *
        ∑ J : Finset (Fin n),
          (-1 : R) ^ nu Jᶜ * (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
            (subsetVandermonde a J * subsetVandermonde a Jᶜ) * ∏ j ∈ J, a j ^ N := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hne : n = 0 := by omega
    subst hne
    have hfilt :
        ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 N).filter StrictMono) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0,
        by rintro rfl; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
    have huniv0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext J; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim0
    have hp0 : pairProd a (Finset.univ : Finset (Fin 0)) = 1 := by
      rw [show (Finset.univ : Finset (Fin 0)) = ∅ by ext i; exact i.elim0, pairProd_empty]
    rw [hfilt, Finset.sum_singleton, Matrix.det_isEmpty, Fin.prod_univ_zero, Fin.prod_univ_zero,
      huniv0, Finset.sum_singleton, hp0]; simp
  · have hp1 : pairProd a (Finset.univ : Finset (Fin 1)) = 1 := by
      rw [show (Finset.univ : Finset (Fin 1)) = {0} by ext i; simp [Fin.eq_zero i],
        pairProd_singleton]
    have hsum1 :
        (∑ x ∈ (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc 1 N).filter StrictMono,
            (powMatrix a x).det) = ∑ k ∈ Finset.Ico 1 (N + 1), a 0 ^ k := by
      have hico : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hico]; refine Finset.sum_bij (fun x _ ↦ x 0) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx; exact hx.1 0
      · intro x₁ _ x₂ _ h; ext i; rw [Fin.eq_zero i]; exact h
      · intro k hk; refine ⟨fun _ ↦ k, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ ↦ hk,
          fun i j hij ↦ absurd hij (by rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl _)⟩, rfl⟩
      · intro x _; rw [Matrix.det_unique, powMatrix_apply]; rfl
    have huniv1 : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext J; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ J
      · right; ext i; rw [Fin.eq_zero i]; simp [h0]
      · left; ext i; rw [Fin.eq_zero i]; simp [h0]
    have hc0 : ({0} : Finset (Fin 1))ᶜ = ∅ := by ext i; rw [Fin.eq_zero i]; simp
    have hce : (∅ : Finset (Fin 1))ᶜ = {0} := by ext i; rw [Fin.eq_zero i]; simp
    rw [hp1, one_mul, Fin.prod_univ_one, Fin.prod_univ_one, hsum1, mul_comm (a 0 - 1),
      geom_sum_Ico_mul (a 0) (by omega), huniv1, Finset.sum_insert (by decide),
      Finset.sum_singleton, hc0, hce]
    simp only [nu_empty, nu_singleton, subsetVandermonde_empty, subsetVandermonde_singleton,
      Finset.prod_empty, Finset.prod_singleton, pow_zero, pow_one, mul_one, one_mul, Fin.val_zero]
    ring
  · rw [mul_assoc, prod_sub_one_mul_sum_powMatrix_eq_sum_stepSumMatrix hn2 N a, mul_left_comm,
      pairProd_mul_sum_strictMono_det_stepSumMatrix hn2 N a]

/-- Main determinantal identity over any field `K`, assuming `a k ≠ 1` and `a i * a j ≠ 1` for
`i ≠ j`. -/
theorem sum_det_powMatrix_eq_field {n : ℕ} {K : Type*} [Field K] (N : ℕ) (a : Fin n → K)
    (ha1 : ∀ k : Fin n, a k ≠ 1) (ha2 : ∀ {i j : Fin n}, i ≠ j → a i * a j ≠ 1) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 N).filter StrictMono,
        (powMatrix a x).det =
      (∏ k : Fin n, a k / (a k - 1)) *
        ∑ J : Finset (Fin n),
          (-1 : K) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ N := by
  have hp : pairProd a (Finset.univ : Finset (Fin n)) ≠ 0 :=
    pairProd_ne_zero fun _ _ hij ↦ ha2 hij
  have hsub : (∏ k : Fin n, (a k - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ sub_ne_zero.2 (ha1 k)
  refine mul_left_cancel₀ (mul_ne_zero hp hsub) ?_
  rw [sum_det_powMatrix_mul_denom_eq N a]
  have hprod_div :
      (∏ k : Fin n, (a k - 1)) * (∏ k : Fin n, a k / (a k - 1)) = ∏ k : Fin n, a k := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ mul_div_cancel₀ (a k) (sub_ne_zero.2 (ha1 k))
  rw [← hprod_div, ← pairProd_mul_sum_nu_subsetGamma N a ha2]; ring

/-- Complex specialization of the main determinantal identity for `a : Fin n → ℂ` with `a k ≠ 1`
and `a i * a j ≠ 1` for `i ≠ j`. -/
theorem sum_det_powMatrix_eq_complex {n : ℕ} (N : ℕ) (a : Fin n → ℂ)
    (ha1 : ∀ k : Fin n, a k ≠ 1) (ha2 : ∀ {i j : Fin n}, i ≠ j → a i * a j ≠ 1) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 N).filter StrictMono,
        (powMatrix a x).det =
      (∏ k : Fin n, a k / (a k - 1)) *
        ∑ J : Finset (Fin n),
          (-1 : ℂ) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ N :=
  sum_det_powMatrix_eq_field N a ha1 ha2

end PolynomialTransferAndMainTheorem

/-! ### 4. Non-vacuity benchmark and source discrepancy counterexamples -/

section NonVacuityAndErrata

/-- Non-vacuity benchmark on `n = 3, N = 4` with `a = ![2, 3, 5] : Fin 3 → ℂ`, verifying
`ha1`, `ha2`, equality of both sides, and nonvanishing of the determinant sum. -/
theorem sum_det_powMatrix_complex_three_four_witness :
    let a : Fin 3 → ℂ := ![2, 3, 5]
    (∀ k : Fin 3, a k ≠ 1) ∧ (∀ {i j : Fin 3}, i ≠ j → a i * a j ≠ 1) ∧
      (∑ x ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc 1 4).filter StrictMono,
          (powMatrix a x).det) =
        (∏ k : Fin 3, a k / (a k - 1)) *
          ∑ J : Finset (Fin 3),
            (-1 : ℂ) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ 4 ∧
      (∑ x ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc 1 4).filter StrictMono,
          (powMatrix a x).det) ≠ 0 := by
  intro a
  have ha1 : ∀ k : Fin 3, a k ≠ 1 := by intro k; fin_cases k <;> simp [a]
  have ha2 : ∀ {i j : Fin 3}, i ≠ j → a i * a j ≠ 1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a, Complex.ext_iff] <;> norm_num
  refine ⟨ha1, ha2, sum_det_powMatrix_eq_complex 4 a ha1 ha2, ?_⟩
  let aZ : Fin 3 → ℤ := ![2, 3, 5]
  have ha_eq : a = fun i ↦ (Int.castRingHom ℂ) (aZ i) := by
    ext i; fin_cases i <;> simp [a, aZ]
  have hS :
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc 1 4).filter StrictMono =
        {![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]} := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hsm⟩
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      have h01 : x 0 < x 1 := hsm (by decide); have h12 : x 1 < x 2 := hsm (by decide)
      rcases (by omega :
          (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 3) ∨ (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 4) ∨
          (x 0 = 1 ∧ x 1 = 3 ∧ x 2 = 4) ∨ (x 0 = 2 ∧ x 1 = 3 ∧ x 2 = 4)) with
        ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · left; ext i; fin_cases i <;> simp [e0, e1, e2]
      · right; left; ext i; fin_cases i <;> simp [e0, e1, e2]
      · right; right; left; ext i; fin_cases i <;> simp [e0, e1, e2]
      · right; right; right; ext i; fin_cases i <;> simp [e0, e1, e2]
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨fun i ↦ by fin_cases i <;> decide,
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hcast_sum :
      (∑ x ∈ {![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]},
          (powMatrix (fun i ↦ (Int.castRingHom ℂ) (aZ i)) x).det) =
        ((Int.castRingHom ℂ)
          (∑ x ∈ {![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]}, (powMatrix aZ x).det)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RingHom.map_det]
    change _ = ((powMatrix aZ x).map (Int.castRingHom ℂ)).det
    rw [map_powMatrix]
  have hval :
      (∑ x ∈ ({![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]} : Finset (Fin 3 → ℕ)),
          (powMatrix aZ x).det) ≠ 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [powMatrix_def, Matrix.det_fin_three, Matrix.of_apply]
    decide
  rw [hS, ha_eq, hcast_sum, Int.coe_castRingHom]
  exact Int.cast_ne_zero.2 hval

/-- Erratum counterexample for the literal printed matrix in the `stepSumMatrix` identity,
where entry `(1, 2)` prints `a_2^{x_n}(a_1 - 1)` instead of `a_2^{x_n}(a_2 - 1)`: at
`n = 3, N = 3, a = ![2, 3, 5] : Fin 3 → ℚ`, all nondegeneracy hypotheses hold, yet the literal
matrix determinant sum disagrees with the right-hand side. -/
theorem erratum_firstsum_row1_col_last_counterexample :
    let a : Fin 3 → ℚ := ![2, 3, 5]
    let M : (Fin 2 → ℕ) → Matrix (Fin 3) (Fin 3) ℚ := fun x ↦
      Matrix.of fun i j ↦
        if i = 1 ∧ j = 2 then a 1 ^ x 1 * (a 0 - 1) else stepSumMatrix a x i j
    (∀ k : Fin 3, a k ≠ 1) ∧ (∀ {i j : Fin 3}, i ≠ j → a i * a j ≠ 1) ∧
      (∑ x ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc 1 (3 - 1)).filter StrictMono,
          (M x).det) ≠
        ∑ J : Finset (Fin 3),
          (-1 : ℚ) ^ nu Jᶜ * subsetGamma a J * subsetGamma a Jᶜ * ∏ j ∈ J, a j ^ 3 := by
  intro a M
  have ha1 : ∀ k : Fin 3, a k ≠ 1 := by intro k; fin_cases k <;> decide
  have ha2 : ∀ {i j : Fin 3}, i ≠ j → a i * a j ≠ 1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a] <;> norm_num
  refine ⟨ha1, ha2, ?_⟩
  rw [← sum_strictMono_det_stepSumMatrix_field (by omega) 3 a ha2]
  have hS :
      (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc 1 (3 - 1)).filter StrictMono = {![1, 2]} := by
    ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hsm⟩
      have h0 := hx 0; have h1 := hx 1; have h01 : x 0 < x 1 := hsm (by decide)
      ext i; fin_cases i <;> simp <;> omega
    · rintro rfl
      exact ⟨fun i ↦ by fin_cases i <;> decide,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [hS, Finset.sum_singleton, Finset.sum_singleton]
  simp only [M, stepSumMatrix_apply, dite_eq_left (by omega : 0 < 3 - 1),
    Matrix.det_fin_three, Matrix.of_apply]
  dsimp only [a]; norm_num

/-- Erratum counterexample for the literal upper bound `k` in the partition expansion, which prints
`m = 0, ..., k` instead of `m = 0, ..., n - k`: at `n = 7, k = 3, p = 12, I = {0, 1, 2}` and
`a = ![2, 3, 5, 7, 11, 13, 17]`, using upper bound `k = 3` makes the partition sum vanish (`= 0`)
while `∑ K ∈ (I ×ˢ Iᶜ).powersetCard 12, ... ≠ 0`, and
`orderedPartitionPoly a I 3 ![0, 2, 4] = 0 ≠ orderedPartitionPoly a I 4 ![0, 2, 4]`. -/
theorem erratum_Kprod_upper_bound_counterexample :
    let I : Finset (Fin 7) := {0, 1, 2}
    let a : Fin 7 → ℤ := ![2, 3, 5, 7, 11, 13, 17]
    (∑ u ∈ (boxSeqs 3 (7 - 3)).filter (fun u ↦ ∑ r : Fin 3, u r = 12),
        orderedPartitionPoly a I 3 u *
          ∏ r : Fin 3, ∑ J ∈ (Iᶜ).powersetCard (u r), ∏ j ∈ J, a j) = 0 ∧
      (∑ K ∈ (I ×ˢ Iᶜ).powersetCard 12, ∏ e ∈ K, a e.1 * a e.2) ≠ 0 ∧
      orderedPartitionPoly a I 3 (![0, 2, 4]) = 0 ∧
      orderedPartitionPoly a I 3 (![0, 2, 4]) ≠ orderedPartitionPoly a I 4 (![0, 2, 4]) := by
  intro I a
  have hI0 : (0 : Fin 7) ∈ I := by simp [I]
  have hz12 :
      (∑ u ∈ (boxSeqs 3 (7 - 3)).filter (fun u ↦ ∑ r : Fin 3, u r = 12),
          orderedPartitionPoly a I 3 u *
            ∏ r : Fin 3, ∑ J ∈ (Iᶜ).powersetCard (u r), ∏ j ∈ J, a j) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_filter, mem_boxSeqs] at hu
    have hub := hu.1.2; have hsum := hu.2; rw [Fin.sum_univ_three] at hsum
    have h0 : u 0 = 4 := by have := hub 0; have := hub 1; have := hub 2; omega
    have h1 : u 1 = 4 := by have := hub 0; have := hub 1; have := hub 2; omega
    have h2 : u 2 = 4 := by have := hub 0; have := hub 1; have := hub 2; omega
    have hur : ∀ r : Fin 3, u r = 4 := fun r ↦ by fin_cases r <;> [exact h0; exact h1; exact h2]
    have hop : orderedPartitionPoly a I 3 u = 0 := by
      rw [orderedPartitionPoly_def, Finset.sum_eq_zero]
      intro d hd; rw [Finset.mem_filter, Fintype.mem_piFinset] at hd
      have hdt := hd.2 (d ⟨0, hI0⟩) (Nat.lt_succ_iff.1 (Finset.mem_range.1 (hd.1 ⟨0, hI0⟩)))
      have hpos : 0 < (Finset.univ.filter fun i : I ↦ d i = d ⟨0, hI0⟩).card :=
        Finset.card_pos.2 ⟨⟨0, hI0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      have hzero : (Finset.univ.filter fun r : Fin 3 ↦ u r = d ⟨0, hI0⟩).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        have hlt : d ⟨0, hI0⟩ ≤ 3 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hd.1 ⟨0, hI0⟩))
        rw [hur r]; omega
      omega
    rw [hop, zero_mul]
  have hne12 : (∑ K ∈ (I ×ˢ Iᶜ).powersetCard 12, ∏ e ∈ K, a e.1 * a e.2) ≠ 0 := by
    have hcard : (I ×ˢ Iᶜ).card = 12 := by decide
    rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
    refine ne_of_gt (Finset.prod_pos fun e _ ↦ ?_)
    have ha_pos : ∀ i : Fin 7, 0 < a i := fun i ↦ by fin_cases i <;> decide
    exact mul_pos (ha_pos e.1) (ha_pos e.2)
  have hop024_zero : orderedPartitionPoly a I 3 (![0, 2, 4]) = 0 := by
    rw [orderedPartitionPoly_def, Finset.sum_eq_zero]
    intro d hd; rw [Finset.mem_filter, Fintype.mem_piFinset] at hd
    have hsum_d :
        (∑ t ∈ Finset.range 4, (Finset.univ.filter fun i : I ↦ d i = t).card) = 3 := by
      have hmaps : ∀ i ∈ (Finset.univ : Finset I), d i ∈ Finset.range 4 := fun i _ ↦ hd.1 i
      rw [← Finset.card_eq_sum_card_fiberwise hmaps]; decide
    have hsum_u :
        (∑ t ∈ Finset.range 4,
            (Finset.univ.filter fun r : Fin 3 ↦ (![0, 2, 4] : Fin 3 → ℕ) r = t).card) = 2 := by
      decide
    have hcongr :
        (∑ t ∈ Finset.range 4, (Finset.univ.filter fun i : I ↦ d i = t).card) =
          ∑ t ∈ Finset.range 4,
            (Finset.univ.filter fun r : Fin 3 ↦ (![0, 2, 4] : Fin 3 → ℕ) r = t).card :=
      Finset.sum_congr rfl fun t ht ↦ hd.2 t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
    omega
  have hop024_pos : 0 < orderedPartitionPoly a I 4 (![0, 2, 4]) := by
    rw [orderedPartitionPoly_def]
    let d₀ : I → ℕ := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 2 else 4
    have ha_pos : ∀ i : Fin 7, 0 < a i := fun i ↦ by fin_cases i <;> decide
    have hI_lt : ∀ x ∈ I, x.1 < 3 := fun x hx ↦ by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    have hd₀_eq : ∀ i : I, d₀ i = (![0, 2, 4] : Fin 3 → ℕ) ⟨i.1.1, hI_lt i.1 i.2⟩ := fun i ↦ by
      have hi3 := hI_lt i.1 i.2
      have h012 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by
        have := i.2
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at this; exact this
      rcases h012 with h | h | h <;> simp [d₀, h]
    refine Finset.sum_pos' (fun (d : I → ℕ) _ ↦ Finset.prod_nonneg fun (i : I) _ ↦
      (pow_pos (ha_pos i.1) _).le) ?_
    have hmem3 : ∀ r : Fin 3, (⟨r.1, by omega⟩ : Fin 7) ∈ I := fun r ↦ by
      fin_cases r <;> decide
    refine ⟨d₀, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, fun t _ ↦ ?_⟩,
      Finset.prod_pos fun (i : I) _ ↦ pow_pos (ha_pos i.1) _⟩
    · rw [Finset.mem_range, hd₀_eq i]
      exact (by decide : ∀ r : Fin 3, (![0, 2, 4] : Fin 3 → ℕ) r < 5) ⟨i.1.1, hI_lt i.1 i.2⟩
    · refine (Finset.card_bij (fun (r : Fin 3) _ ↦ (⟨⟨r.1, by omega⟩, hmem3 r⟩ : I))
        ?_ ?_ ?_).symm
      · intro r hr; rw [Finset.mem_filter] at hr ⊢
        exact ⟨Finset.mem_univ _, by rw [hd₀_eq]; exact hr.2⟩
      · intro r₁ _ r₂ _ h
        exact Fin.ext (congrArg (fun (i : I) ↦ i.1.1) h)
      · intro i hi; rw [Finset.mem_filter] at hi
        refine ⟨⟨i.1.1, hI_lt i.1 i.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Subtype.ext (Fin.ext rfl)⟩
        rw [← hd₀_eq i]; exact hi.2
  exact ⟨hz12, hne12, hop024_zero, hop024_zero ▸ hop024_pos.ne⟩

/-- Erratum counterexample for the literal printed last row of the product last-column Vandermonde
identity, which prints a summation `(a_n - 1) ∑_{j=1}^{n-1} (a_j a_n - 1)` instead of the product
`(a_n - 1) ∏_{j=1}^{n-1} (a_j a_n - 1)`: at `n = 3` and `a = ![2, 3, 5] : Fin 3 → ℤ`, the literal
determinant equals `-238 ≠ 174`. -/
theorem erratum_L4_last_row_sum_counterexample :
    let a : Fin 3 → ℤ := ![2, 3, 5]
    (vandermondeLastCol a (fun i ↦
      if i.1 = 2 then (a i - 1) * ∑ j ∈ Finset.univ.erase i, (a j * a i - 1)
      else (a i - 1) * ∏ j ∈ Finset.univ.erase i, (a i * a j - 1))).det ≠
      (∏ i : Fin 3, a i - 1) * subsetVandermonde a Finset.univ := by
  intro a
  rw [vandermondeLastCol_def, subsetVandermonde_univ, Matrix.det_fin_three, Matrix.det_fin_three]
  decide

end NonVacuityAndErrata

end Papers.arxiv_2408_14526

end
