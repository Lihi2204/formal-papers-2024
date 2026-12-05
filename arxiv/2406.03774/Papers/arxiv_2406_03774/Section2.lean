module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Almost-Riordan Arrays", arXiv:2406.03774 (v1),
   https://arxiv.org/abs/2406.03774, DOI: https://doi.org/10.1007/s00373-025-02979-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03774.Defs

import PaperLib.Analysis.TotalPositivity.JacobiTridiagonal
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Section 2: Total Positivity of Certain Almost-Riordan Arrays

This module formalizes Section 2 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Almost-Riordan Arrays* (`arXiv:2406.03774v1`), establishing necessary and
sufficient conditions for total positivity of almost-Riordan arrays `(d | g, f)`, sufficient
families `d = t g + α` and `d = d₀ + d₁ t`, the semidirect factorization `(d | g, f) = [d, t g](1 |
1, f)` and its Pólya frequency corollary, the Pólya frequency counterexample `((1 + t)^2 | 1 / (1 -
t), t)`, and the rational geometric family `((1 - β t) / (1 - α t) | 1 / (1 - α t), f(t))`. All
results are proved under standard Lean axioms.

## Main declarations

- **Propositions 2.1 & 2.2**: `Papers.arxiv_2406_03774.isTotallyNonneg_riordan_of_almostRiordan`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_one_iff`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_one_of_isPolyaFreq`.
- **Example 2.3 & bidiagonal quasi-Riordan example**:
  `Papers.arxiv_2406_03774.example_polyaFreq_almostRiordan_not_tp`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_quasiRiordan_linear_quadratic`.
- **Theorems 2.4 & 2.5**:
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_X_mul_add_const`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_X_mul_add_const_of_nonneg`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_linear`.
- **Proposition 2.6, Corollary 2.7 & Example 2.8**:
  `Papers.arxiv_2406_03774.almostRiordan_semidirect_factorization`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_isPolyaFreq_and_quasiRiordan`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_unitQuasiProductionMatrix_iff`,
  `Papers.arxiv_2406_03774.geomSeries`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_geom_ratio`,
  `Papers.arxiv_2406_03774.unitQuasiProduction_const_g_characterization`.

## Source correspondence

- `main.tex`, Section 2 (`\label{Sec2}`, `arXiv:2406.03774v1`):
  - `\label{pro:2.0}` (L238–240): `isTotallyNonneg_riordan_of_almostRiordan`.
  - `\label{pro:2.2}` and L254 (L250–255): `isTotallyNonneg_almostRiordan_one_iff`,
    `isTotallyNonneg_almostRiordan_one_of_isPolyaFreq`.
  - `\label{ex:gf_not_TP}` and L290–300 (L258–301): `example_polyaFreq_almostRiordan_not_tp`,
    `isTotallyNonneg_quasiRiordan_linear_quadratic`.
  - First `\label{thm:2.4}` (L308–349): `isTotallyNonneg_almostRiordan_X_mul_add_const`,
    `isTotallyNonneg_almostRiordan_X_mul_add_const_of_nonneg`.
  - Second `\label{thm:2.4}` (L354–398): `isTotallyNonneg_almostRiordan_linear`.
  - `\label{thm:2.5}`, Eqs. `\eqref{eq:R_factoriz-1}`–`\eqref{eq:R_factoriz}` (L407–432):
    `almostRiordan_semidirect_factorization`.
  - Unlabelled Corollary (L438–441):
    `isTotallyNonneg_almostRiordan_of_isPolyaFreq_and_quasiRiordan`.
  - Unlabelled Example & L489–490 (L445–490): `isTotallyNonneg_unitQuasiProductionMatrix_iff`,
    `geomSeries`, `isTotallyNonneg_almostRiordan_geom_ratio`,
    `unitQuasiProduction_const_g_characterization`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2406_03774

open Combinatorics
open PaperLib (IsPolyaFreq)
open scoped PowerSeries Polynomial Matrix BigOperators

/-! ### 1. Propositions 2.1 and 2.2 -/

/-- **Proposition 2.1.** If the almost-Riordan matrix `(d | g, f)` over `ℝ` is
totally nonnegative, then the Riordan matrix `(g, f)` is totally nonnegative. -/
theorem isTotallyNonneg_riordan_of_almostRiordan {d g f : ℝ⟦X⟧}
    (h : (almostRiordanMatrix d g f).IsTotallyNonneg) :
    (riordanMatrix g f).IsTotallyNonneg := by
  have hsub : riordanMatrix g f = (almostRiordanMatrix d g f).submatrix Nat.succ Nat.succ := by
    ext i j
    exact (almostRiordanMatrix_succ_succ d g f i j).symm
  rw [hsub]
  have hrect : (almostRiordanMatrix d g f).IsTotallyNonnegRect := h
  have hsm : StrictMono Nat.succ := fun _ _ hab ↦ Nat.add_lt_add_right hab 1
  exact hrect.submatrix hsm hsm

/-- **Proposition 2.2.** The almost-Riordan matrix `(1 | g, f)` over `ℝ` is
totally nonnegative if and only if the Riordan matrix `(g, f)` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_one_iff (g f : ℝ⟦X⟧) :
    (almostRiordanMatrix 1 g f).IsTotallyNonneg ↔ (riordanMatrix g f).IsTotallyNonneg := by
  refine ⟨isTotallyNonneg_riordan_of_almostRiordan, fun h ↦ ?_⟩
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at h ⊢
  intro n
  cases n with
  | zero =>
    have h0 : (almostRiordanMatrix 1 g f).leadPrincipal 0 = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.leadPrincipal_apply]
    rw [h0]
    exact Matrix.IsTotallyNonneg.one
  | succ m =>
    have hblk := Matrix.IsTotallyNonneg.blockOne (h m)
    convert hblk using 1
    ext i j
    rw [Matrix.leadPrincipal_apply, Matrix.of_apply, almostRiordanMatrix_one_left]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj; simp
    · subst hi
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hj)
      simp [hj, hj']
    · subst hj
      obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hi)
      simp [hi, hi']
    · have hnot : ¬ (i = 0 ∨ j = 0) := not_or.mpr ⟨hi, hj⟩
      obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hi)
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hj)
      split_ifs with hand
      · exact absurd hand.1 hi
      · simp [hi', hj', Matrix.leadPrincipal_apply]

/-- Chen–Wang Pólya frequency specialization (`Section 2, L254`): if `D = (g, f)` is a proper
Riordan array over `ℝ` whose generating series `g` and `f` are both Pólya frequency, then
`(1 | g, f)` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_one_of_isPolyaFreq (D : RiordanArray ℝ)
    (hg : IsPolyaFreqSeries D.g) (hf : IsPolyaFreqSeries D.f) :
    (almostRiordanMatrix 1 D.g D.f).IsTotallyNonneg := by
  rw [isTotallyNonneg_almostRiordan_one_iff, riordanMatrix_eq_toMatrix]
  exact D.isTotallyNonneg_of_isPolyaFreq (isPolyaFreqSeries_iff.mp hg)
    (isPolyaFreqSeries_iff.mp hf)

/-! ### 2. Theorems 2.4 and 2.5: Sufficient Choices of `d` -/

/-- General `α ≥ 0` form of **Theorem 2.4 (`\label{thm:2.4}`, first)**: if `(g, f)` is totally
nonnegative and `0 ≤ α`, then `(t * g + α | g, f)` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_X_mul_add_const_of_nonneg {g f : ℝ⟦X⟧} {α : ℝ}
    (hα : 0 ≤ α) (hgf : (riordanMatrix g f).IsTotallyNonneg) :
    (almostRiordanMatrix (PowerSeries.X * g + PowerSeries.C α) g f).IsTotallyNonneg := by
  let R := almostRiordanMatrix (PowerSeries.X * g + PowerSeries.C α) g f
  intro k rows cols hr hc
  cases k with
  | zero => simp [zero_le_one]
  | succ r =>
    let S := R.submatrix rows cols
    change 0 ≤ S.det
    by_cases hc0 : cols 0 = 0
    · by_cases hr0 : rows 0 = 0
      · rw [Matrix.det_succ_row_zero S, Finset.sum_eq_single 0]
        · have hS00 : S 0 0 = α := by
            simp [S, R, hr0, hc0]
          let rows' : Fin r → ℕ := fun a ↦ rows a.succ - 1
          let cols' : Fin r → ℕ := fun b ↦ cols b.succ - 1
          have hr_pos : ∀ a : Fin r, 1 ≤ rows a.succ := fun a ↦ by
            have := hr (Fin.succ_pos a)
            omega
          have hc_pos : ∀ b : Fin r, 1 ≤ cols b.succ := fun b ↦ by
            have := hc (Fin.succ_pos b)
            omega
          have hr' : StrictMono rows' := fun a b hab ↦ by
            have hlt := hr (Fin.succ_lt_succ_iff.mpr hab)
            have := hr_pos a
            dsimp [rows']
            omega
          have hc' : StrictMono cols' := fun a b hab ↦ by
            have hlt := hc (Fin.succ_lt_succ_iff.mpr hab)
            have := hc_pos a
            dsimp [cols']
            omega
          have hsub : S.submatrix Fin.succ ((0 : Fin (r + 1)).succAbove) =
              (riordanMatrix g f).submatrix rows' cols' := by
            ext a b
            have hra : rows a.succ = rows' a + 1 := by have := hr_pos a; dsimp [rows']; omega
            have hcb : cols b.succ = cols' b + 1 := by have := hc_pos b; dsimp [cols']; omega
            simp only [S, R, Fin.zero_succAbove, Matrix.submatrix_apply, hra, hcb,
              almostRiordanMatrix_succ_succ]
          rw [Fin.val_zero, pow_zero, one_mul, hS00, hsub]
          exact mul_nonneg hα (hgf hr' hc')
        · intro j _ hj
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
            (show cols j ≠ 0 by
              have hlt := hc (Fin.pos_of_ne_zero hj)
              omega)
          simp [S, R, hr0, hm]
        · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
      · have hr_pos : ∀ a : Fin (r + 1), 1 ≤ rows a := fun a ↦ by
          have h0 : 1 ≤ rows 0 := Nat.one_le_iff_ne_zero.mpr hr0
          exact le_trans h0 (hr.monotone (Fin.zero_le a))
        let rows' : Fin (r + 1) → ℕ := fun a ↦ rows a - 1
        have hr' : StrictMono rows' := fun a b hab ↦ by
          have hlt := hr hab
          have := hr_pos a
          dsimp [rows']
          omega
        cases r with
        | zero =>
          rw [Matrix.det_fin_one]
          have hra : rows 0 = rows' 0 + 1 := by have := hr_pos 0; dsimp [rows']; omega
          have hentry : S 0 0 = riordanMatrix g f (rows' 0) 0 := by
            simp [S, R, hra, hc0, riordanMatrix_apply]
          rw [hentry]
          have hrect : (riordanMatrix g f).IsTotallyNonnegRect := hgf
          exact hrect.entry_nonneg (rows' 0) 0
        | succ r' =>
          by_cases hc1 : cols 1 = 1
          · refine le_of_eq (Matrix.det_zero_of_column_eq (i := 0) (j := 1)
              Fin.zero_ne_one fun a ↦ ?_).symm
            have hra : rows a = rows' a + 1 := by have := hr_pos a; dsimp [rows']; omega
            simp [S, R, hra, hc0, hc1]
          · have hc1_ge : 2 ≤ cols 1 := by
              have hlt : cols 0 < cols 1 := hc (show (0 : Fin (r' + 2)) < 1 by simp)
              omega
            let cols' : Fin (r' + 2) → ℕ :=
              Fin.cases 0 (fun b ↦ cols b.succ - 1)
            have hc_ge : ∀ b : Fin (r' + 1), 2 ≤ cols b.succ := fun b ↦
              le_trans hc1_ge (hc.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le b)))
            have hc' : StrictMono cols' := by
              intro a b hab
              rcases a with ⟨_ | a', ha⟩ <;> rcases b with ⟨_ | b', hb⟩
              · exact absurd (Fin.lt_def.mp hab) (lt_irrefl 0)
              · change 0 < cols ⟨b' + 1, hb⟩ - 1
                have hb' := hc_ge ⟨b', Nat.lt_of_succ_lt_succ hb⟩
                change 2 ≤ cols ⟨b' + 1, hb⟩ at hb'
                omega
              · exact absurd (Fin.lt_def.mp hab) (Nat.not_lt_zero _)
              · change cols ⟨a' + 1, ha⟩ - 1 < cols ⟨b' + 1, hb⟩ - 1
                have hlt : cols ⟨a' + 1, ha⟩ < cols ⟨b' + 1, hb⟩ := hc hab
                have ha' := hc_ge ⟨a', Nat.lt_of_succ_lt_succ ha⟩
                change 2 ≤ cols ⟨a' + 1, ha⟩ at ha'
                omega
            have hsub : S = (riordanMatrix g f).submatrix rows' cols' := by
              ext a b
              have hra : rows a = rows' a + 1 := by have := hr_pos a; dsimp [rows']; omega
              refine Fin.cases ?_ (fun b' ↦ ?_) b
              · simp [S, R, hra, hc0, cols', riordanMatrix_apply]
              · have hcb : cols b'.succ = cols' b'.succ + 1 := by
                  have := hc_ge b'
                  dsimp [cols']
                  omega
                simp only [S, R, Matrix.submatrix_apply, hra, hcb, almostRiordanMatrix_succ_succ]
            rw [hsub]
            exact hgf hr' hc'
    · by_cases hr0 : rows 0 = 0
      · have hzero : S.det = 0 := by
          refine Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ ?_
          have hcb : 1 ≤ cols b :=
            le_trans (Nat.one_le_iff_ne_zero.mpr hc0) (hc.monotone (Fin.zero_le b))
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cols b ≠ 0)
          simp [S, R, hr0, hm]
        rw [hzero]
      · have hr_pos : ∀ a : Fin (r + 1), 1 ≤ rows a := fun a ↦
          le_trans (Nat.one_le_iff_ne_zero.mpr hr0) (hr.monotone (Fin.zero_le a))
        have hc_pos : ∀ b : Fin (r + 1), 1 ≤ cols b := fun b ↦
          le_trans (Nat.one_le_iff_ne_zero.mpr hc0) (hc.monotone (Fin.zero_le b))
        let rows' : Fin (r + 1) → ℕ := fun a ↦ rows a - 1
        let cols' : Fin (r + 1) → ℕ := fun b ↦ cols b - 1
        have hr' : StrictMono rows' := fun a b hab ↦ by
          have hlt := hr hab; have := hr_pos a; dsimp [rows']; omega
        have hc' : StrictMono cols' := fun a b hab ↦ by
          have hlt := hc hab; have := hc_pos a; dsimp [cols']; omega
        have hsub : S = (riordanMatrix g f).submatrix rows' cols' := by
          ext a b
          have hra : rows a = rows' a + 1 := by have := hr_pos a; dsimp [rows']; omega
          have hcb : cols b = cols' b + 1 := by have := hc_pos b; dsimp [cols']; omega
          simp only [S, R, Matrix.submatrix_apply, hra, hcb, almostRiordanMatrix_succ_succ]
        rw [hsub]
        exact hgf hr' hc'

/-- **Theorem 2.4 (`\label{thm:2.4}`, first, L308–310).** Suppose `g ∈ ℱ₀`, `f ∈ ℱ₁` such that
`(g, f)` is totally nonnegative. Then `(t * g + α | g, f)` is totally nonnegative for `α > 0`. -/
theorem isTotallyNonneg_almostRiordan_X_mul_add_const {g f : ℝ⟦X⟧} (_hg : MemFormalOrder 0 g)
    (_hf : MemFormalOrder 1 f) (hgf : (riordanMatrix g f).IsTotallyNonneg) {α : ℝ} (hα : 0 < α) :
    (almostRiordanMatrix (PowerSeries.X * g + PowerSeries.C α) g f).IsTotallyNonneg :=
  isTotallyNonneg_almostRiordan_X_mul_add_const_of_nonneg hα.le hgf

/-- **Theorem 2.5 (`\label{thm:2.4}`, second, L354–356).** If `(g, f)` is totally nonnegative and
`0 ≤ d₀`, `0 ≤ d₁`, then `(d₀ + d₁ t | g, f)` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_linear {g f : ℝ⟦X⟧} {d₀ d₁ : ℝ}
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hgf : (riordanMatrix g f).IsTotallyNonneg) :
    (almostRiordanMatrix
      (PowerSeries.C d₀ + PowerSeries.C d₁ * PowerSeries.X) g f).IsTotallyNonneg := by
  let R := almostRiordanMatrix (PowerSeries.C d₀ + PowerSeries.C d₁ * PowerSeries.X) g f
  have hcol0_gt : ∀ n : ℕ, 2 ≤ n → R n 0 = 0 := by
    intro n hn
    simp only [R, almostRiordanMatrix_apply_zero, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [h0, h1]
  intro k rows cols hr hc
  cases k with
  | zero => simp [zero_le_one]
  | succ r =>
    let S := R.submatrix rows cols
    change 0 ≤ S.det
    by_cases hc0 : cols 0 = 0
    · by_cases hr0 : rows 0 = 0
      · rw [Matrix.det_succ_row_zero S, Finset.sum_eq_single 0]
        · have hS00 : S 0 0 = d₀ := by simp [S, R, hr0, hc0]
          let rows' : Fin r → ℕ := fun a ↦ rows a.succ - 1
          let cols' : Fin r → ℕ := fun b ↦ cols b.succ - 1
          have hr_pos : ∀ a : Fin r, 1 ≤ rows a.succ := fun a ↦ by
            have := hr (Fin.succ_pos a); omega
          have hc_pos : ∀ b : Fin r, 1 ≤ cols b.succ := fun b ↦ by
            have := hc (Fin.succ_pos b); omega
          have hr' : StrictMono rows' := fun a b hab ↦ by
            have hlt := hr (Fin.succ_lt_succ_iff.mpr hab); have := hr_pos a; dsimp [rows']; omega
          have hc' : StrictMono cols' := fun a b hab ↦ by
            have hlt := hc (Fin.succ_lt_succ_iff.mpr hab); have := hc_pos a; dsimp [cols']; omega
          have hsub : S.submatrix Fin.succ ((0 : Fin (r + 1)).succAbove) =
              (riordanMatrix g f).submatrix rows' cols' := by
            ext a b
            have hra : rows a.succ = rows' a + 1 := by have := hr_pos a; dsimp [rows']; omega
            have hcb : cols b.succ = cols' b + 1 := by have := hc_pos b; dsimp [cols']; omega
            simp only [S, R, Fin.zero_succAbove, Matrix.submatrix_apply, hra, hcb,
              almostRiordanMatrix_succ_succ]
          rw [Fin.val_zero, pow_zero, one_mul, hS00, hsub]
          exact mul_nonneg hd₀ (hgf hr' hc')
        · intro j _ hj
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
            (show cols j ≠ 0 by have := hc (Fin.pos_of_ne_zero hj); omega)
          simp [S, R, hr0, hm]
        · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
      · by_cases hr1 : rows 0 = 1
        · rw [Matrix.det_succ_column_zero S, Finset.sum_eq_single 0]
          · have hS00 : S 0 0 = d₁ := by simp [S, R, hr1, hc0]
            let rows' : Fin r → ℕ := fun a ↦ rows a.succ - 1
            let cols' : Fin r → ℕ := fun b ↦ cols b.succ - 1
            have hr_pos : ∀ a : Fin r, 2 ≤ rows a.succ := fun a ↦ by
              have := hr (Fin.succ_pos a); omega
            have hc_pos : ∀ b : Fin r, 1 ≤ cols b.succ := fun b ↦ by
              have := hc (Fin.succ_pos b); omega
            have hr' : StrictMono rows' := fun a b hab ↦ by
              have hlt := hr (Fin.succ_lt_succ_iff.mpr hab); have := hr_pos a; dsimp [rows']; omega
            have hc' : StrictMono cols' := fun a b hab ↦ by
              have hlt := hc (Fin.succ_lt_succ_iff.mpr hab); have := hc_pos a; dsimp [cols']; omega
            have hsub : S.submatrix ((0 : Fin (r + 1)).succAbove) Fin.succ =
                (riordanMatrix g f).submatrix rows' cols' := by
              ext a b
              have hra : rows a.succ = rows' a + 1 := by have := hr_pos a; dsimp [rows']; omega
              have hcb : cols b.succ = cols' b + 1 := by have := hc_pos b; dsimp [cols']; omega
              simp only [S, R, Fin.zero_succAbove, Matrix.submatrix_apply, hra, hcb,
                almostRiordanMatrix_succ_succ]
            rw [Fin.val_zero, pow_zero, one_mul, hS00, hsub]
            exact mul_nonneg hd₁ (hgf hr' hc')
          · intro i _ hi
            have hri : 2 ≤ rows i := by
              have hlt := hr (Fin.pos_of_ne_zero hi)
              omega
            have hzero := hcol0_gt (rows i) hri
            simp [S, hc0, hzero]
          · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
        · have hzero : S.det = 0 := by
            refine Matrix.det_eq_zero_of_column_eq_zero 0 fun a ↦ ?_
            have hra : 2 ≤ rows a := by
              have h0 : 2 ≤ rows 0 := by omega
              exact le_trans h0 (hr.monotone (Fin.zero_le a))
            simp [S, hc0, hcol0_gt (rows a) hra]
          rw [hzero]
    · by_cases hr0 : rows 0 = 0
      · have hzero : S.det = 0 := by
          refine Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ ?_
          have hcb : 1 ≤ cols b :=
            le_trans (Nat.one_le_iff_ne_zero.mpr hc0) (hc.monotone (Fin.zero_le b))
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cols b ≠ 0)
          simp [S, R, hr0, hm]
        rw [hzero]
      · have hr_pos : ∀ a : Fin (r + 1), 1 ≤ rows a := fun a ↦
          le_trans (Nat.one_le_iff_ne_zero.mpr hr0) (hr.monotone (Fin.zero_le a))
        have hc_pos : ∀ b : Fin (r + 1), 1 ≤ cols b := fun b ↦
          le_trans (Nat.one_le_iff_ne_zero.mpr hc0) (hc.monotone (Fin.zero_le b))
        let rows' : Fin (r + 1) → ℕ := fun a ↦ rows a - 1
        let cols' : Fin (r + 1) → ℕ := fun b ↦ cols b - 1
        have hr' : StrictMono rows' := fun a b hab ↦ by
          have hlt := hr hab; have := hr_pos a; dsimp [rows']; omega
        have hc' : StrictMono cols' := fun a b hab ↦ by
          have hlt := hc hab; have := hc_pos a; dsimp [cols']; omega
        have hsub : S = (riordanMatrix g f).submatrix rows' cols' := by
          ext a b
          have hra : rows a = rows' a + 1 := by have := hr_pos a; dsimp [rows']; omega
          have hcb : cols b = cols' b + 1 := by have := hc_pos b; dsimp [cols']; omega
          simp only [S, R, Matrix.submatrix_apply, hra, hcb, almostRiordanMatrix_succ_succ]
        rw [hsub]
        exact hgf hr' hc'

/-! ### 3. Example 2.3 and Bidiagonal Quasi-Riordan Family -/

private theorem isPolyaFreq_coeff_poly_mul {p q : ℝ[X]}
    (hp : IsPolyaFreq p.coeff) (hq : IsPolyaFreq q.coeff) :
    IsPolyaFreq (p * q).coeff := by
  intro r row col hrow hcol
  let N : ℕ := max (Finset.univ.sup row) (Finset.univ.sup col) + 1
  let rowF : Fin r → Fin N := fun i ↦ ⟨row i, lt_of_le_of_lt
    ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)) (Nat.lt_succ_self _)⟩
  let colF : Fin r → Fin N := fun j ↦ ⟨col j, lt_of_le_of_lt
    ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)) (Nat.lt_succ_self _)⟩
  have hsub_eq {k : ℕ} (a : ℕ → ℝ) (rf cf : Fin k → Fin N) :
      (PaperLib.Matrix.finSeqToeplitz N a).submatrix rf cf =
        (PaperLib.Matrix.seqToeplitz a).submatrix (fun i ↦ (rf i).1) (fun j ↦ (cf j).1) := by
    ext i j
    by_cases h : rf i ≤ cf j
    · simp [PaperLib.Matrix.finSeqToeplitz_apply, PaperLib.Matrix.seqToeplitz_apply,
        h, Fin.le_def.mp h]
    · simp [PaperLib.Matrix.finSeqToeplitz_apply, PaperLib.Matrix.seqToeplitz_apply, h,
        show ¬ (rf i).1 ≤ (cf j).1 from fun h' ↦ h (Fin.le_def.mpr h')]
  have hpN : (PaperLib.Matrix.finSeqToeplitz N p.coeff).IsTotallyNonneg := by
    intro k rf cf hrf hcf
    rw [hsub_eq]
    exact hp k _ _ (fun _ _ hij ↦ Fin.lt_def.mp (hrf hij))
      (fun _ _ hij ↦ Fin.lt_def.mp (hcf hij))
  have hqN : (PaperLib.Matrix.finSeqToeplitz N q.coeff).IsTotallyNonneg := by
    intro k rf cf hrf hcf
    rw [hsub_eq]
    exact hq k _ _ (fun _ _ hij ↦ Fin.lt_def.mp (hrf hij))
      (fun _ _ hij ↦ Fin.lt_def.mp (hcf hij))
  rw [show (PaperLib.Matrix.seqToeplitz (p * q).coeff).submatrix row col =
        (PaperLib.Matrix.finSeqToeplitz N (p * q).coeff).submatrix rowF colF from
      (hsub_eq (p * q).coeff rowF colF).symm,
    PaperLib.Matrix.finSeqToeplitz_coeff_mul]
  exact (hpN.mul hqN) (fun _ _ hij ↦ Fin.lt_def.mpr (hrow hij))
    (fun _ _ hij ↦ Fin.lt_def.mpr (hcol hij))

private theorem isPolyaFreq_linear {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    IsPolyaFreqSeries (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X) := by
  rw [isPolyaFreqSeries_iff_lowerToeplitz]
  let L : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦
    if j ≤ i then
      PowerSeries.coeff (i - j) (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X)
    else 0
  have hcoeff_gt : ∀ m : ℕ, 2 ≤ m →
      PowerSeries.coeff m (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X) = 0 := by
    intro m hm
    rcases m with _ | _ | k
    · omega
    · omega
    · simp
  have htri : L.IsInfTridiagonal := by
    rw [Matrix.isInfTridiagonal_iff]
    intro i j hij
    dsimp [L]
    rcases hij with hij | hij
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]
      exact hcoeff_gt (i - j) (by omega)
  have hentry : ∀ i j : ℕ, 0 ≤ L i j := by
    intro i j
    dsimp [L]
    split_ifs with hji
    · rcases eq_or_lt_of_le hji with rfl | hlt
      · simp [hc₀]
      · by_cases h1 : i - j = 1
        · rw [h1]; simp [hc₁]
        · rw [hcoeff_gt (i - j) (by omega)]
    · exact le_rfl
  have hprin : ∀ i₀ k : ℕ, 0 ≤ (L.infContiguousPrincipalSubmatrix i₀ k).det := by
    intro i₀ k
    let S := L.infContiguousPrincipalSubmatrix i₀ k
    have hlow : S.BlockTriangular OrderDual.toDual := by
      intro a b hab
      have hlt : a.1 < b.1 := OrderDual.toDual_lt_toDual.mp hab
      dsimp [S]
      rw [Matrix.infContiguousPrincipalSubmatrix_apply]
      dsimp [L]
      exact ite_eq_right (not_le.mpr (Nat.add_lt_add_left hlt i₀))
    rw [Matrix.det_of_isLowerTriangular S hlow]
    have hdiag : ∀ a : Fin k, S a a = c₀ := by
      intro a
      dsimp [S, Matrix.infContiguousPrincipalSubmatrix_apply, L]
      simp
    simp_rw [hdiag]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_nonneg hc₀ k
  exact Matrix.IsInfTridiagonal.isTotallyNonneg_of_contiguousPrincipal htri hentry hprin

/-- **Example 2.3 (`\label{ex:gf_not_TP}`, L258–288).** Let `d(t) = (1 + t)^2`,
`g(t) = 1 / (1 - t)`, and `f(t) = t`. Then `d`, `g`, and `f` are Pólya frequency formal power
series and `(g, f)` is totally nonnegative, yet `(d | g, f)` has `3 × 3` minor
`M^{1, 2, 3}_{0, 1, 2} = -1 < 0` and is therefore not totally nonnegative. -/
theorem example_polyaFreq_almostRiordan_not_tp :
    let d : ℝ⟦X⟧ := (1 + PowerSeries.X) ^ 2
    let g : ℝ⟦X⟧ := invOneSubX ℝ
    let f : ℝ⟦X⟧ := PowerSeries.X
    IsPolyaFreqSeries d ∧
    IsPolyaFreqSeries g ∧
    IsPolyaFreqSeries f ∧
    (riordanMatrix g f).IsTotallyNonneg ∧
    ((almostRiordanMatrix d g f).submatrix ![1, 2, 3] ![0, 1, 2]).det = -1 ∧
    ¬ (almostRiordanMatrix d g f).IsTotallyNonneg := by
  let d : ℝ⟦X⟧ := (1 + PowerSeries.X) ^ 2
  let g : ℝ⟦X⟧ := invOneSubX ℝ
  let f : ℝ⟦X⟧ := PowerSeries.X
  have hd : IsPolyaFreqSeries d := by
    rw [isPolyaFreqSeries_iff]
    have h1x : IsPolyaFreq (Polynomial.X + 1 : ℝ[X]).coeff := by
      have hlin := isPolyaFreq_linear (c₀ := 1) (c₁ := 1) zero_le_one zero_le_one
      rw [isPolyaFreqSeries_iff] at hlin
      convert hlin using 1
      ext n
      rcases n with _ | _ | m <;>
        simp [Polynomial.coeff_X, Polynomial.coeff_one, PowerSeries.coeff_X]
    have hmul := isPolyaFreq_coeff_poly_mul h1x h1x
    convert hmul using 1
    ext n
    have hp : (1 + PowerSeries.X : ℝ⟦X⟧) ^ 2 = 1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 := by ring
    have hq : (Polynomial.X + 1 : ℝ[X]) * (Polynomial.X + 1) =
        Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by ring
    rw [show d = (1 + PowerSeries.X : ℝ⟦X⟧) ^ 2 from rfl, hp, hq]
    rcases n with _ | _ | _ | m <;>
      simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]
  have hg : IsPolyaFreqSeries g := by
    rw [isPolyaFreqSeries_iff]
    simpa [g] using isPolyaFreq_const_one
  have hf : IsPolyaFreqSeries f := by
    have hlin := isPolyaFreq_linear (c₀ := 0) (c₁ := 1) le_rfl zero_le_one
    convert hlin using 1
    simp [f]
  have hgf : (riordanMatrix g f).IsTotallyNonneg := by
    let D : RiordanArray ℝ :=
      { g := g
        f := f
        isUnit_constantCoeff_g := by simp [g]
        constantCoeff_f := PowerSeries.constantCoeff_X
        isUnit_coeff_one_f := by simp [f] }
    rw [show g = D.g from rfl, show f = D.f from rfl, riordanMatrix_eq_toMatrix]
    exact D.isTotallyNonneg_of_isPolyaFreq (isPolyaFreqSeries_iff.mp hg)
      (isPolyaFreqSeries_iff.mp hf)
  have hmin : ((almostRiordanMatrix d g f).submatrix ![1, 2, 3] ![0, 1, 2]).det = -1 := by
    rw [Matrix.det_fin_three]
    have hd_eq : d = 1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 := by dsimp [d]; ring
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Nat.succ_eq_add_one, almostRiordanMatrix_apply_zero,
      almostRiordanMatrix_succ_succ, riordanMatrix_apply, hd_eq, g, f]
    norm_num [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, pow_zero, pow_one,
      PowerSeries.coeff_X_pow_mul']
  have hnot : ¬ (almostRiordanMatrix d g f).IsTotallyNonneg := by
    intro hTP
    have hr : StrictMono (![1, 2, 3] : Fin 3 → ℕ) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hc : StrictMono (![0, 1, 2] : Fin 3 → ℕ) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hge := hTP hr hc
    linarith [hmin]
  exact ⟨hd, hg, hf, hgf, hmin, hnot⟩


/-- Inline bidiagonal quasi-Riordan example (`Section 2, L290–300`): for `d₁, f₁, f₂ ≥ 0`, the
quasi-Riordan array `[1 + d₁ t, f₁ t + f₂ t^2] = (1 + d₁ t | f₁ + f₂ t, t)` is totally
nonnegative. -/
theorem isTotallyNonneg_quasiRiordan_linear_quadratic {d₁ f₁ f₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    (quasiRiordanMatrix (1 + PowerSeries.C d₁ * PowerSeries.X)
      (PowerSeries.C f₁ * PowerSeries.X +
        PowerSeries.C f₂ * PowerSeries.X ^ 2)).IsTotallyNonneg := by
  let g : ℝ⟦X⟧ := PowerSeries.C f₁ + PowerSeries.C f₂ * PowerSeries.X
  have hf_eq : PowerSeries.C f₁ * PowerSeries.X + PowerSeries.C f₂ * PowerSeries.X ^ 2 =
      PowerSeries.X * g := by
    dsimp [g]; ring
  rw [hf_eq, ← almostRiordanMatrix_eq_quasiRiordanMatrix_X, ← map_one PowerSeries.C]
  refine isTotallyNonneg_almostRiordan_linear zero_le_one hd₁ ?_
  have hpf : IsPolyaFreqSeries g := isPolyaFreq_linear hf₁ hf₂
  rw [isPolyaFreqSeries_iff_lowerToeplitz] at hpf
  convert hpf using 1
  ext i j
  rw [riordanMatrix_apply, Matrix.of_apply]
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji, mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left hji]
  · rw [ite_eq_right hji, mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right hji]

/-! ### 4. Proposition 2.6, Corollary 2.7, and Example 2.8 -/

/-- **Proposition 2.6 (`\label{thm:2.5}`, Eqs. `(eq:R_factoriz-1)`–`(eq:R_factoriz)`).** Every
almost-Riordan matrix `(d | g, f)` factors as `[d, t g].ltMul (1 | 1, f)`, and on leading principal
submatrices `(d | g, f)_n = [d, t g]_n * ([1] ⊕ (1, f))_n`. -/
theorem almostRiordan_semidirect_factorization {R : Type*} [CommRing R] (d g f : R⟦X⟧) :
    almostRiordanMatrix d g f =
      (quasiRiordanMatrix d (PowerSeries.X * g)).ltMul (almostRiordanMatrix 1 1 f) ∧
    almostRiordanMatrix 1 1 f = blockOneMatrix (riordanMatrix 1 f) ∧
    ∀ n : ℕ,
      (almostRiordanMatrix d g f).leadPrincipal n =
        (quasiRiordanMatrix d (PowerSeries.X * g)).leadPrincipal n *
          (blockOneMatrix (riordanMatrix 1 f)).leadPrincipal n := by
  refine ⟨almostRiordanMatrix_eq_quasiRiordanMatrix_ltMul_one d g f,
    almostRiordanMatrix_one_left 1 f, fun n ↦ ?_⟩
  rw [← almostRiordanMatrix_one_left 1 f]
  exact leadPrincipal_almostRiordanMatrix_eq_mul d g f n

/-- **Corollary 2.7 (`Section 2, L438–441`).** Let `d, g ∈ ℱ₀` and `f ∈ ℱ₁` over `ℝ`. If `f` is a
Pólya frequency formal power series and the quasi-Riordan matrix `[d, t g]` is totally nonnegative,
then the almost-Riordan matrix `(d | g, f)` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_of_isPolyaFreq_and_quasiRiordan {d g f : ℝ⟦X⟧}
    (_hd : MemFormalOrder 0 d) (_hg : MemFormalOrder 0 g) (hf_ord : MemFormalOrder 1 f)
    (hf_pf : IsPolyaFreqSeries f)
    (hq : (quasiRiordanMatrix d (PowerSeries.X * g)).IsTotallyNonneg) :
    (almostRiordanMatrix d g f).IsTotallyNonneg := by
  rcases memFormalOrder_one_iff.mp hf_ord with ⟨hf0, hf1⟩
  have hlag : (riordanMatrix 1 f).IsTotallyNonneg := by
    let L := RiordanArray.lagrangeOf f hf0 hf1
    have hL := RiordanArray.isTotallyNonneg_lagrangeOf_of_isPolyaFreq hf0 hf1
      (isPolyaFreqSeries_iff.mp hf_pf)
    rw [show (1 : ℝ⟦X⟧) = L.g by simp [L], show f = L.f by simp [L], riordanMatrix_eq_toMatrix]
    exact hL
  have hone : (almostRiordanMatrix 1 1 f).IsTotallyNonneg :=
    (isTotallyNonneg_almostRiordan_one_iff 1 f).mpr hlag
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at hq hone ⊢
  intro n
  rw [leadPrincipal_almostRiordanMatrix_eq_mul d g f n]
  exact (hq n).mul (hone n)

/-- **Unit-subdiagonal quasi-Riordan production-matrix criterion (`Section 2, L459`).** For
`w, z : ℕ → ℝ`, the production matrix `J = quasiRiordanProductionMatrix w z δ₀` (`δ₀ 0 = 1`,
`δ₀ (k + 1) = 0`) is totally nonnegative if and only if `w` and `z` vanish at indices `≥ 2`,
`w₀, w₁, z₀, z₁ ≥ 0`, and `w₀ * z₁ - w₁ * z₀ ≥ 0`. -/
theorem isTotallyNonneg_unitQuasiProductionMatrix_iff (w z : ℕ → ℝ) :
    (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then (1 : ℝ) else 0)).IsTotallyNonneg ↔
      (∀ k : ℕ, 2 ≤ k → w k = 0) ∧
      (∀ k : ℕ, 2 ≤ k → z k = 0) ∧
      0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧
      0 ≤ w 0 * z 1 - w 1 * z 0 := by
  let δ₀ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let J := quasiRiordanProductionMatrix w z δ₀
  refine ⟨fun hJ ↦ ?_, fun ⟨hw_gt, hz_gt, hw0, hw1, hz0, hz1, hdet⟩ ↦ ?_⟩
  · have hrect : J.IsTotallyNonnegRect := hJ
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by simpa [J] using hrect.entry_nonneg i 0
    have hz_nonneg : ∀ i, 0 ≤ z i := fun i ↦ by simpa [J] using hrect.entry_nonneg i 1
    have hw_zero : ∀ k : ℕ, 2 ≤ k → w k = 0 := by
      intro k hk
      have hr : StrictMono (![1, k] : Fin 2 → ℕ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; omega
      have hc : StrictMono (![0, 2] : Fin 2 → ℕ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      have h2 := hJ hr hc
      rw [Matrix.det_fin_two] at h2
      have hJ12 : J 1 2 = 1 := by simp [J, δ₀]
      have hJk2 : J k 2 = 0 := by
        have hk1 : 1 ≤ k := by omega
        have hk_ne : k - 1 ≠ 0 := by omega
        simp [J, δ₀, hk1, hk_ne]
      have hJ10 : J 1 0 = w 1 := by simp [J]
      have hJk0 : J k 0 = w k := by simp [J]
      dsimp only [J, δ₀] at hJ12 hJk2 hJ10 hJk0
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hJ10, hJ12, hJk0, hJk2] at h2
      linarith [hw_nonneg k]
    have hz_zero : ∀ k : ℕ, 2 ≤ k → z k = 0 := by
      intro k hk
      have hr : StrictMono (![1, k] : Fin 2 → ℕ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; omega
      have hc : StrictMono (![1, 2] : Fin 2 → ℕ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      have h2 := hJ hr hc
      rw [Matrix.det_fin_two] at h2
      have hJ12 : J 1 2 = 1 := by simp [J, δ₀]
      have hJk2 : J k 2 = 0 := by
        have hk1 : 1 ≤ k := by omega
        have hk_ne : k - 1 ≠ 0 := by omega
        simp [J, δ₀, hk1, hk_ne]
      have hJ11 : J 1 1 = z 1 := by simp [J]
      have hJk1 : J k 1 = z k := by simp [J]
      dsimp only [J, δ₀] at hJ12 hJk2 hJ11 hJk1
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hJ11, hJ12, hJk1, hJk2] at h2
      linarith [hz_nonneg k]
    have hdet2 : 0 ≤ w 0 * z 1 - w 1 * z 0 := by
      have hr : StrictMono (![0, 1] : Fin 2 → ℕ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      have h2 := hJ hr hr
      rw [Matrix.det_fin_two] at h2
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        quasiRiordanProductionMatrix_apply_zero, quasiRiordanProductionMatrix_apply_one] at h2
      linarith
    exact ⟨hw_zero, hz_zero, hw_nonneg 0, hw_nonneg 1, hz_nonneg 0, hz_nonneg 1, hdet2⟩
  · intro k
    induction k with
    | zero => intro _ _ _ _; simp [zero_le_one]
    | succ r ih =>
      intro rows cols hr hc
      let S := J.submatrix rows cols
      change 0 ≤ S.det
      by_cases hlast : 2 ≤ rows (Fin.last r)
      · let m := rows (Fin.last r)
        have hrow_m : ∀ c : ℕ, J m c = if c = m + 1 then 1 else 0 := by
          intro c
          rcases c with _ | _ | k'
          · rw [show J m 0 = w m by simp [J], hw_gt m hlast, ite_eq_right (by omega)]
          · rw [show J m 1 = z m by simp [J], hz_gt m hlast, ite_eq_right (by omega)]
          · dsimp [J]
            rw [quasiRiordanProductionMatrix_apply_add_two]
            dsimp [δ₀]
            by_cases hle : k' + 1 ≤ m
            · rw [ite_eq_left hle]
              by_cases heq : m - (k' + 1) = 0
              · have hc_eq : k' + 2 = m + 1 := by omega
                simp [heq, hc_eq]
              · have hc_ne : k' + 2 ≠ m + 1 := by omega
                rw [ite_eq_right heq, ite_eq_right hc_ne]
            · have hc_ne : k' + 2 ≠ m + 1 := by omega
              rw [ite_eq_right hle, ite_eq_right hc_ne]
        by_cases hcol_match : cols (Fin.last r) = m + 1
        · rw [Matrix.det_succ_row S (Fin.last r), Finset.sum_eq_single (Fin.last r)]
          · have hsign : (-1 : ℝ) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
              simp [Fin.val_last, ← two_mul, pow_mul]
            have hSlast : S (Fin.last r) (Fin.last r) = 1 := by
              dsimp [S]
              rw [hrow_m, ite_eq_left hcol_match]
            have hsub : S.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
                J.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) := by
              ext a b; simp [S, Fin.succAbove_last]
            rw [hsign, one_mul, hSlast, one_mul, hsub]
            exact ih (hr.comp Fin.strictMono_castSucc) (hc.comp Fin.strictMono_castSucc)
          · intro b _ hb
            have hlt : cols b < m + 1 := by
              rw [← hcol_match]
              exact hc (lt_of_le_of_ne (Fin.le_last b) hb)
            have hS0 : S (Fin.last r) b = 0 := by
              dsimp [S]
              rw [hrow_m, ite_eq_right (ne_of_lt hlt)]
            rw [hS0, mul_zero, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ (Fin.last r))).elim
        · by_cases hcol_gt : m + 1 < cols (Fin.last r)
          · refine le_of_eq (Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun a ↦ ?_).symm
            have hra : rows a ≤ m := hr.monotone (Fin.le_last a)
            obtain ⟨k', hk'⟩ : ∃ k', cols (Fin.last r) = k' + 2 :=
              ⟨cols (Fin.last r) - 2, by omega⟩
            dsimp [S, J]
            rw [hk', quasiRiordanProductionMatrix_apply_add_two]
            exact ite_eq_right (by omega)
          · refine le_of_eq (Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun b ↦ ?_).symm
            have hcb : cols b ≤ cols (Fin.last r) := hc.monotone (Fin.le_last b)
            have hne : cols b ≠ m + 1 := by omega
            dsimp [S]
            rw [hrow_m, ite_eq_right hne]
      · have hr_le : ∀ a : Fin (r + 1), rows a ≤ 1 := fun a ↦
          le_trans (hr.monotone (Fin.le_last a)) (by omega)
        by_cases hcol3 : 3 ≤ cols (Fin.last r)
        · refine le_of_eq (Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun a ↦ ?_).symm
          have hra := hr_le a
          obtain ⟨k', hk'⟩ : ∃ k', cols (Fin.last r) = k' + 2 :=
            ⟨cols (Fin.last r) - 2, by omega⟩
          dsimp [S, J]
          rw [hk', quasiRiordanProductionMatrix_apply_add_two]
          exact ite_eq_right (by omega)
        · have hc_le : ∀ b : Fin (r + 1), cols b ≤ 2 := fun b ↦
            le_trans (hc.monotone (Fin.le_last b)) (by omega)
          rcases r with _ | _ | r''
          · rw [Matrix.det_fin_one]
            have hr0 := hr_le 0
            have hc0 := hc_le 0
            have h1 : rows 0 = 0 ∨ rows 0 = 1 := by omega
            have h2 : cols 0 = 0 ∨ cols 0 = 1 ∨ cols 0 = 2 := by omega
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
              simp [S, J, δ₀, h1, h2, hw0, hw1, hz0, hz1]
          · have hr01 : rows 0 = 0 ∧ rows 1 = 1 := by
              have hlt : rows 0 < rows 1 := hr (by decide)
              have h1 := hr_le 1
              omega
            have hc_cases : (cols 0 = 0 ∧ cols 1 = 1) ∨ (cols 0 = 0 ∧ cols 1 = 2) ∨
                (cols 0 = 1 ∧ cols 1 = 2) := by
              have hlt : cols 0 < cols 1 := hc (by decide)
              have h1 := hc_le 1
              omega
            rw [Matrix.det_fin_two]
            rcases hc_cases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
            · simp only [S, J, Matrix.submatrix_apply, hr01.1, hr01.2, hc0, hc1,
                quasiRiordanProductionMatrix_apply_zero, quasiRiordanProductionMatrix_apply_one]
              linarith
            · simp [S, J, δ₀, hr01.1, hr01.2, hc0, hc1, hw0]
            · simp [S, J, δ₀, hr01.1, hr01.2, hc0, hc1, hz0]
          · exfalso
            have h01 : rows (⟨0, by omega⟩ : Fin (r'' + 3)) < rows ⟨1, by omega⟩ :=
              hr (Fin.lt_def.mpr (show 0 < 1 by omega))
            have h12 : rows (⟨1, by omega⟩ : Fin (r'' + 3)) < rows ⟨2, by omega⟩ :=
              hr (Fin.lt_def.mpr (show 1 < 2 by omega))
            have h2 := hr_le ⟨2, by omega⟩
            omega

/-- Geometric formal power series `1 / (1 - α t) = ∑_{n ≥ 0} α^n t^n ∈ ℝ⟦X⟧`. -/
noncomputable def geomSeries (α : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ α ^ n

theorem geomSeries_def (α : ℝ) : geomSeries α = PowerSeries.mk fun n ↦ α ^ n := by
  rfl

@[simp, grind =]
theorem coeff_geomSeries (α : ℝ) (n : ℕ) : PowerSeries.coeff n (geomSeries α) = α ^ n := by
  simp [geomSeries]

@[simp, grind =]
theorem constantCoeff_geomSeries (α : ℝ) : PowerSeries.constantCoeff (geomSeries α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomSeries, pow_zero]

theorem one_sub_smul_X_mul_geomSeries (α : ℝ) :
    (1 - PowerSeries.C α * PowerSeries.X) * geomSeries α = 1 := by
  ext n
  cases n with
  | zero => simp [map_mul]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, coeff_geomSeries,
      show PowerSeries.C α * PowerSeries.X * geomSeries α =
        PowerSeries.X * (PowerSeries.C α * geomSeries α) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_geomSeries,
      pow_succ', sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]

/-- **Example 2.8 (`Section 2, L445–487`).** For `0 ≤ α`, `0 ≤ β ≤ α`, and any `f ∈ ℱ₁` that is a
Pólya frequency formal power series, `d(t) = (1 - β t) / (1 - α t)` and `g(t) = 1 / (1 - α t)` have
quasi-Riordan `[d, t g]` production sequences `Z(t) = 1 + β t` and `W(t) = (α - β) + β(α - β) t`
with `w₀ z₁ - w₁ z₀ = 0`, and the almost-Riordan matrix `((1 - β t) / (1 - α t) | 1 / (1 - α t),
f(t))` is totally nonnegative. -/
theorem isTotallyNonneg_almostRiordan_geom_ratio {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α)
    {f : ℝ⟦X⟧} (hf_ord : MemFormalOrder 1 f) (hf_pf : IsPolyaFreqSeries f) :
    let g := geomSeries α
    let d := (1 - PowerSeries.C β * PowerSeries.X) * g
    let w := twoTermSeq (α - β) (β * (α - β))
    let z := twoTermSeq 1 β
    w 0 * z 1 - w 1 * z 0 = 0 ∧
    (quasiRiordanMatrix d (PowerSeries.X * g)).ltMul
      (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)) =
        shiftRowMatrix (quasiRiordanMatrix d (PowerSeries.X * g)) ∧
    (almostRiordanMatrix d g f).IsTotallyNonneg := by
  let g := geomSeries α
  let d := (1 - PowerSeries.C β * PowerSeries.X) * g
  let w := twoTermSeq (α - β) (β * (α - β))
  let z := twoTermSeq 1 β
  have hdet0 : w 0 * z 1 - w 1 * z 0 = 0 := by simp [w, z]; ring
  have hshift_w : PowerSeries.shift (PowerSeries.mk w) = PowerSeries.C (β * (α - β)) := by
    ext n
    cases n with
    | zero => simp [w]
    | succ m => simp [w]
  have hshift_z : PowerSeries.shift (PowerSeries.mk z) = PowerSeries.C β := by
    ext n
    cases n with
    | zero => simp [z]
    | succ m => simp [z]
  have hinv_g : (1 - PowerSeries.C α * PowerSeries.X) * g = 1 := one_sub_smul_X_mul_geomSeries α
  have hprod : (quasiRiordanMatrix d (PowerSeries.X * g)).ltMul
      (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)) =
      shiftRowMatrix (quasiRiordanMatrix d (PowerSeries.X * g)) := by
    refine quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow (by simp) ?_ ?_
    · rw [hshift_w, show w 0 = α - β by simp [w], Algebra.smul_def]
      calc
        PowerSeries.X * (PowerSeries.C (β * (α - β)) * (PowerSeries.X * g)) =
            ((1 - PowerSeries.C (α - β) * PowerSeries.X) *
              (1 - PowerSeries.C β * PowerSeries.X) -
              (1 - PowerSeries.C α * PowerSeries.X)) * g := by
          rw [map_mul, map_sub]
          ring
        _ = (1 - PowerSeries.C (α - β) * PowerSeries.X) * d - 1 := by
          rw [sub_mul, mul_assoc, hinv_g]
    · rw [hshift_z, show z 0 = (1 : ℝ) by simp [z], one_smul]
      dsimp [d]
      ring
  have hd_mem : MemFormalOrder 0 d := by
    rw [memFormalOrder_zero_iff]
    simp [d, g, map_mul]
  have hg_mem : MemFormalOrder 0 g := by
    rw [memFormalOrder_zero_iff]
    simp [g]
  have hq_tp : (quasiRiordanMatrix d (PowerSeries.X * g)).IsTotallyNonneg := by
    -- Prove `[d, X * g]` is TP from `J` TP by leadPrincipal induction:
    have hJ_tp : (quasiRiordanProductionMatrix w z
        (fun k ↦ if k = 0 then (1 : ℝ) else 0)).IsTotallyNonneg := by
      rw [isTotallyNonneg_unitQuasiProductionMatrix_iff]
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; simp [w]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; simp [z]
      · simp [w, sub_nonneg.mpr hβα]
      · simp [w, mul_nonneg hβ0 (sub_nonneg.mpr hβα)]
      · simp [z]
      · simp [z, hβ0]
      · exact le_of_eq hdet0.symm
    rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal]
    intro n
    induction n with
    | zero =>
      have h0 : (quasiRiordanMatrix d (PowerSeries.X * g)).leadPrincipal 0 = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.leadPrincipal_apply, d, g, map_mul]
      rw [h0]
      exact Matrix.IsTotallyNonneg.one
    | succ m ih =>
      let Qmat := quasiRiordanMatrix d (PowerSeries.X * g)
      let Jmat := quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then (1 : ℝ) else 0)
      have hJ_m : (Jmat.leadPrincipal m).IsTotallyNonneg :=
        (Matrix.isTotallyNonneg_iff_forall_leadPrincipal Jmat).mp hJ_tp m
      have hshift_eq : (shiftRowMatrix Qmat).leadPrincipal m =
          Qmat.leadPrincipal m * Jmat.leadPrincipal m := by
        rw [← (isLowerTriangular_quasiRiordanMatrix d (by simp)).leadPrincipal_ltMul m, hprod]
      have hB : ((shiftRowMatrix Qmat).leadPrincipal m).IsTotallyNonnegRect := by
        rw [Matrix.isTotallyNonnegRect_iff_isTotallyNonneg, hshift_eq]
        exact ih.mul hJ_m
      have hcol_last := Matrix.IsTotallyNonneg.appendBottomCol hB (c := 1) zero_le_one
      have hfull := Matrix.IsTotallyNonneg.prependUnitRow hcol_last
      rw [← Matrix.isTotallyNonnegRect_iff_isTotallyNonneg]
      convert hfull using 1
      ext i j
      rw [Matrix.leadPrincipal_apply, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [d, g, map_mul]
        · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hj)
          simp [hj']
      · rw [dite_eq_right_of_eq_false (eq_false hi), Matrix.of_apply]
        have hi_pos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
        by_cases hj_lt : j.1 < m + 1
        · rw [dite_eq_left_of_eq_true (eq_true hj_lt)]
          rw [Matrix.leadPrincipal_apply, shiftRowMatrix_apply]
          change Qmat i.1 j.1 = Qmat ((i.1 - 1) + 1) j.1
          congr 1; omega
        · rw [dite_eq_right_of_eq_false (eq_false hj_lt)]
          have hj_eq : j.1 = m + 1 := by have := j.2; omega
          by_cases hi_last : i.1 - 1 = m
          · have hi_eq : i.1 = m + 1 := by omega
            rw [ite_eq_left hi_last, hi_eq, hj_eq]
            simp only [quasiRiordanMatrix_apply_succ,
              show PowerSeries.X ^ m * (PowerSeries.X * g) = PowerSeries.X ^ (m + 1) * g by ring]
            rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
            simp [g]
          · rw [ite_eq_right hi_last]
            exact quasiRiordanMatrix_eq_zero_of_lt (by simp) (by have := i.2; omega)
  exact ⟨hdet0, hprod,
    isTotallyNonneg_almostRiordan_of_isPolyaFreq_and_quasiRiordan hd_mem hg_mem hf_ord hf_pf hq_tp⟩

/-- Constant-`g` remark (`Section 2, L489–490`): when `g(t) = α` (`α ≠ 0`) and `d(0) = 1` in
`[d, t * α]` with two-term production sequences `Z = z₀ + z₁ t` and `W = w₀ + w₁ t` (`z₀ = 1`),
total nonnegativity of `J` forces `w₀ = z₁ = w₁ = 0`, `α = 1`, and `d = 1`. -/
theorem unitQuasiProduction_const_g_characterization {α w₀ w₁ z₁ : ℝ} {d : ℝ⟦X⟧}
    (hd0 : PowerSeries.constantCoeff d = 1)
    (hJ : (quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq 1 z₁)
      (fun k ↦ if k = 0 then (1 : ℝ) else 0)).IsTotallyNonneg)
    (hprod : (quasiRiordanMatrix d (PowerSeries.X * PowerSeries.C α)).ltMul
      (quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq 1 z₁)
        (fun k ↦ if k = 0 then (1 : ℝ) else 0)) =
      shiftRowMatrix (quasiRiordanMatrix d (PowerSeries.X * PowerSeries.C α))) :
    w₀ = 0 ∧ z₁ = 0 ∧ w₁ = 0 ∧ α = 1 ∧ d = 1 := by
  have hiff := (isTotallyNonneg_unitQuasiProductionMatrix_iff
    (twoTermSeq w₀ w₁) (twoTermSeq 1 z₁)).mp hJ
  rcases hiff with ⟨_, _, hw0_ge, hw1_ge, _, hz1_ge, hdet_ge⟩
  simp only [twoTermSeq_zero, twoTermSeq_one] at hw0_ge hw1_ge hz1_ge hdet_ge
  have hcol1 : ∀ i : ℕ,
      ((quasiRiordanMatrix d (PowerSeries.X * PowerSeries.C α)).ltMul
        (quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq 1 z₁)
          (fun k ↦ if k = 0 then (1 : ℝ) else 0))) i 1 =
      shiftRowMatrix (quasiRiordanMatrix d (PowerSeries.X * PowerSeries.C α)) i 1 :=
    fun i ↦ congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M i 1) hprod
  have hcol0 : ∀ i : ℕ,
      ((quasiRiordanMatrix d (PowerSeries.X * PowerSeries.C α)).ltMul
        (quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq 1 z₁)
          (fun k ↦ if k = 0 then (1 : ℝ) else 0))) i 0 =
      shiftRowMatrix (quasiRiordanMatrix d (PowerSeries.X * PowerSeries.C α)) i 0 :=
    fun i ↦ congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M i 0) hprod
  have hα : α = 1 := by
    have h0 := hcol1 0
    simp only [Matrix.ltMul_apply, Finset.sum_range_one, quasiRiordanMatrix_apply_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, hd0, quasiRiordanProductionMatrix_apply_one,
      twoTermSeq_zero, mul_one, shiftRowMatrix_apply, zero_add,
      quasiRiordanMatrix_apply_succ, pow_zero, one_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.constantCoeff_C] at h0
    exact h0.symm
  have hd1 : PowerSeries.coeff 1 d = w₀ := by
    have h0 := hcol0 0
    simp only [Matrix.ltMul_apply, Finset.sum_range_one, quasiRiordanMatrix_apply_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, hd0, quasiRiordanProductionMatrix_apply_zero,
      twoTermSeq_zero, one_mul, shiftRowMatrix_apply, zero_add] at h0
    exact h0.symm
  have hwz0 : w₀ + z₁ = 0 := by
    have h1 := hcol1 1
    rw [Matrix.ltMul_apply, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [quasiRiordanMatrix_apply_zero, hd1, quasiRiordanProductionMatrix_apply_one,
      twoTermSeq_zero, twoTermSeq_one, mul_one, quasiRiordanMatrix_apply_succ, pow_zero,
      one_mul, PowerSeries.coeff_succ_X_mul, hα, shiftRowMatrix_apply, Nat.reduceAdd,
      PowerSeries.coeff_C, ite_eq_right Nat.one_ne_zero, ite_true] at h1
    linarith
  have hw0 : w₀ = 0 := by linarith
  have hz1 : z₁ = 0 := by linarith
  have hw1 : w₁ = 0 := by
    have : 0 ≤ 0 * 0 - w₁ * 1 := by simpa [hw0, hz1] using hdet_ge
    linarith
  have hd_eq : d = 1 := by
    ext n
    cases n with
    | zero => simpa using hd0
    | succ m =>
      have hm := hcol0 m
      rw [shiftRowMatrix_apply, quasiRiordanMatrix_apply_zero] at hm
      rw [← hm, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), Matrix.ltMul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [quasiRiordanProductionMatrix_apply_zero]
      rcases j with _ | _ | j'
      · simp [hw0]
      · simp [hw1]
      · simp
  exact ⟨hw0, hz1, hw1, hα, hd_eq⟩

end Papers.arxiv_2406_03774
