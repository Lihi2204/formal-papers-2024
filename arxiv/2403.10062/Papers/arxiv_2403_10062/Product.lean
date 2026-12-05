module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Bensliman, Ameur Yagoub, Kamel
   Toumache, "Product of rectangular Toeplitz (Hankel) matrices", arXiv:2403.10062 (v1),
   https://arxiv.org/abs/2403.10062. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10062.Displacement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products of Rectangular Asymmetric Toeplitz and Hankel Matrices

This module formalizes Section 3 (`Product of rectangular asymmetric Toeplitz matrices`,
lines 417–695) of Bensliman, Yagoub, and Toumache (`arXiv:2403.10062v1`):

- **Theorem 3.1**: Necessary and sufficient conditions for `A B ∈ T(n, l)`
  when `max(n, l) ≤ m` (`product_isAsymToeplitz_of_max_le`), together with the explicit matrix
  forms (3.1)–(3.5) (`eq_explicit_forms_of_max_le`).
- **Example 3.2**: Parametric `4 × 5` and `5 × 3` asymmetric Toeplitz matrices whose product lies
  in `T(4, 3)` (`example_3_2_isAsymToeplitz`).
- **Theorem 3.3 (`\label{coro 3.4}`, repaired)**: Necessary and sufficient conditions for
  `A B ∈ T(n, l)` when `m < min(n, l)` (`product_isAsymToeplitz_of_lt_min`), including the
  boundary cases `λ = 0` and `λ = ∞` derived in the proof alongside the periodic block recurrences
  (3.6)–(3.7) (`eq_periodic_block_forms_of_lt_min`), plus the counterexample showing that the
  `λ ∈ ℂˣ` forms alone omit `λ = 0` and `λ = ∞` (`theorem_3_3_source_counterexample`).
- **Theorem 3.4**: Characterization when `n ≤ m < l`
  (`product_isAsymToeplitz_of_le_lt`).
- **Theorem 3.5**: Characterization when `l ≤ m < n`
  (`product_isAsymToeplitz_of_lt_le`).
- **Corollaries 3.6 and 3.7**: Products of two asymmetric Hankel matrices (`H₁ H₂ ∈ T(n, l)`)
  and of an asymmetric Hankel matrix with an asymmetric Toeplitz matrix (`H B ∈ H(n, l)`).

## Main declarations

- `Papers.arxiv_2403_10062.product_isAsymToeplitz_of_max_le` (Theorem 3.1),
  `Papers.arxiv_2403_10062.eq_explicit_forms_of_max_le`.
- `Papers.arxiv_2403_10062.example_3_2_A`, `Papers.arxiv_2403_10062.example_3_2_B`,
  `Papers.arxiv_2403_10062.example_3_2_isAsymToeplitz` (Example 3.2).
- `Papers.arxiv_2403_10062.product_isAsymToeplitz_of_lt_min` (Theorem 3.3, repaired),
  `Papers.arxiv_2403_10062.eq_periodic_block_forms_of_lt_min`,
  `Papers.arxiv_2403_10062.theorem_3_3_source_counterexample`.
- `Papers.arxiv_2403_10062.product_isAsymToeplitz_of_le_lt` (Theorem 3.4).
- `Papers.arxiv_2403_10062.product_isAsymToeplitz_of_lt_le` (Theorem 3.5).
- `Papers.arxiv_2403_10062.hankel_mul_hankel_isAsymToeplitz_iff` (Corollary 3.6),
  `Papers.arxiv_2403_10062.hankel_mul_toeplitz_isAsymHankel_iff` (Corollary 3.7).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.10062v1`), Section 3
(lines 417–695).

## Formalization Notes

In `arXiv:2403.10062v1`, Theorem 3.3 (`\label{coro 3.4}`, lines 531–558) states its necessity and
sufficiency exclusively in terms of the two matrix forms (3.6) and (3.7), which divide by `λ` and
therefore require `λ ∈ ℂˣ`, omitting the boundary cases `λ = 0` (equation (3.8)) and `λ = ∞`
(equation (3.9)) derived in lines 569–591 of its own proof. Similarly, Theorems 3.4 and 3.5 state
their second branch via formulas dividing by `λ` for `λ ∈ ℂ̂`. Here
`product_isAsymToeplitz_of_lt_min` and `theorem_3_3_source_counterexample` formalize the complete
`ℂ̂ = Option ℂ` characterization and witness the omitted boundary regime.
-/

@[expose] public section

namespace Papers.arxiv_2403_10062

open Matrix Complex

/-! ### 1. Structural Helper Lemmas for Displacement-Based Product Analysis -/

/-- When `n ≤ m`, `hatVec m n α a` depends only on `α`. -/
private lemma hatVec_eq_of_le {m n : ℕ} (hnm : n ≤ m) (α : Fin m → ℂ) (a a' : Fin n → ℂ) :
    hatVec m n α a = hatVec m n α a' := by
  ext i
  have hin : i.1 < n := i.2
  by_cases hi0 : i.1 = 0
  · simp [hatVec_def, hi0]
  · simp [hatVec_def, hi0, show i.1 < m by omega]

/-- `asymToeplitz a₀ a α = 0` iff `a₀ = 0`, `a = 0`, and `α = 0` (given `a 0 = 0` and `α 0 = 0`). -/
theorem asymToeplitz_eq_zero_iff {n m : ℕ} [NeZero n] [NeZero m]
    {a₀ : ℂ} {a : Fin n → ℂ} {α : Fin m → ℂ} (ha0 : a 0 = 0) (hα0 : α 0 = 0) :
    asymToeplitz a₀ a α = 0 ↔ a₀ = 0 ∧ a = 0 ∧ α = 0 := by
  constructor
  · intro h
    have ha0_eq : a₀ = 0 := by
      have h00 := congrFun (congrFun h 0) 0
      rw [asymToeplitz_apply_diag a₀ a α rfl] at h00
      exact h00
    have ha_eq : a = 0 := by
      ext i
      by_cases hi : i.1 = 0
      · have hieq : i = 0 := Fin.ext hi
        simp [hieq, ha0]
      · have hi0 := congrFun (congrFun h i) 0
        rw [asymToeplitz_apply_lower a₀ a α (Nat.pos_of_ne_zero hi)] at hi0
        simpa using hi0
    have hα_eq : α = 0 := by
      ext j
      by_cases hj : j.1 = 0
      · have hjeq : j = 0 := Fin.ext hj
        simp [hjeq, hα0]
      · have h0j := congrFun (congrFun h 0) j
        rw [asymToeplitz_apply_upper a₀ a α (Nat.pos_of_ne_zero hj)] at h0j
        simpa using h0j
    exact ⟨ha0_eq, ha_eq, hα_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i j
    by_cases hlt : j.1 < i.1
    · simp [asymToeplitz_apply_lower _ _ _ hlt]
    · by_cases hgt : i.1 < j.1
      · simp [asymToeplitz_apply_upper _ _ _ hgt]
      · simp [asymToeplitz_apply_diag _ _ _ (by omega : i.1 = j.1)]

/-- Unconditional border-plus-interior rank-one splitting: when `u 0 = u' 0 = 0` and
`v 0 = v' 0 = 0`, `u ⊗ v - u' ⊗ v' + w₁ ⊗ ε₀ + e₀ ⊗ w₂ = 0` implies `u ⊗ v = u' ⊗ v'`. -/
private lemma rankOne_sub_eq_of_add_border_eq_zero {n l : ℕ} [NeZero n] [NeZero l]
    {u u' w₁ : Fin n → ℂ} {v v' w₂ : Fin l → ℂ}
    (hu : u 0 = 0) (hv : v 0 = 0) (hu' : u' 0 = 0) (hv' : v' 0 = 0)
    (h : rankOne u v - rankOne u' v' +
      rankOne w₁ (stdBasis l 0) + rankOne (stdBasis n 0) w₂ = 0) :
    rankOne u v = rankOne u' v' := by
  let w₁' : Fin n → ℂ := fun i ↦ if i.1 = 0 then 0 else w₁ i
  let w₂' : Fin l → ℂ := fun j ↦ if j.1 = 0 then w₂ 0 + star (w₁ 0) else w₂ j
  have hborder : rankOne w₁ (stdBasis l 0) + rankOne (stdBasis n 0) w₂ =
      rankOne w₁' (stdBasis l 0) + rankOne (stdBasis n 0) w₂' := by
    ext i j
    simp only [Matrix.add_apply, rankOne_apply, stdBasis_apply, Fin.ext_iff, w₁', w₂']
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hieq : i = 0 := Fin.ext hi
      have hjeq : j = 0 := Fin.ext hj
      simp [hieq, hjeq, star_add, add_comm]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have h' : rankOne u v - rankOne u' v' +
      rankOne w₁' (stdBasis l 0) + rankOne (stdBasis n 0) w₂' = 0 := by
    rw [add_assoc (rankOne u v - rankOne u' v'), ← hborder, ← add_assoc]
    exact h
  exact (rankOne_sub_add_border_eq_zero_iff hu hv hu' hv' (by simp [w₁'])).mp h' |>.1

/-- Characterization of `IsAsymToeplitz M` whenever `Δ M` has the form
`u ⊗ v - u' ⊗ v' + w₁ ⊗ ε₀ + e₀ ⊗ w₂` with `u 0 = v 0 = u' 0 = v' 0 = 0`. -/
private theorem isAsymToeplitz_iff_rankOne_eq_of_displacement {n l : ℕ} [NeZero n] [NeZero l]
    {M : Matrix (Fin n) (Fin l) ℂ} {u u' w₁ : Fin n → ℂ} {v v' w₂ : Fin l → ℂ}
    (hu : u 0 = 0) (hv : v 0 = 0) (hu' : u' 0 = 0) (hv' : v' 0 = 0)
    (hdisp : displacement M = rankOne u v - rankOne u' v' +
      rankOne w₁ (stdBasis l 0) + rankOne (stdBasis n 0) w₂) :
    IsAsymToeplitz M ↔ rankOne u v = rankOne u' v' := by
  rw [isAsymToeplitz_iff_displacement]
  constructor
  · rintro ⟨p, q, hpq⟩
    have hzero : rankOne u v - rankOne u' v' +
        rankOne (w₁ - p) (stdBasis l 0) + rankOne (stdBasis n 0) (w₂ - q) = 0 := by
      ext i j
      have hij := congrFun (congrFun (hdisp.symm.trans hpq) i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, rankOne_apply,
        Pi.sub_apply, star_sub] at hij ⊢
      linear_combination hij
    exact rankOne_sub_eq_of_add_border_eq_zero hu hv hu' hv' hzero
  · intro huv
    refine ⟨w₁, w₂, ?_⟩
    rw [hdisp, huv, sub_self, zero_add]

/-- When `m < n`, `a = 0` and `α̂_{(m, n)} + a₀ e_m = 0` imply `asymToeplitz a₀ a α = 0`. -/
private lemma asymToeplitz_eq_zero_of_hatVec_add_basis_eq_zero {n m : ℕ} [NeZero n] [NeZero m]
    (hmn : m < n) {a₀ : ℂ} {a : Fin n → ℂ} {α : Fin m → ℂ} (ha0 : a 0 = 0) (hα0 : α 0 = 0)
    (ha : a = 0) (hhat : hatVec m n α a + a₀ • stdBasis n ⟨m, hmn⟩ = 0) :
    asymToeplitz a₀ a α = 0 := by
  rw [asymToeplitz_eq_zero_iff ha0 hα0]
  refine ⟨?_, ha, ?_⟩
  · have hm_eval := congrFun hhat ⟨m, hmn⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      hatVec_apply_of_eq α a (i := ⟨m, hmn⟩) rfl,
      stdBasis_apply, ↓reduceIte, smul_eq_mul, mul_one, zero_add] at hm_eval
    exact hm_eval
  · ext j
    have hjm : j.1 < m := j.2
    by_cases hj0 : j.1 = 0
    · have hjeq : j = 0 := Fin.ext hj0
      simp [hjeq, hα0]
    · have heval := congrFun hhat ⟨m - j.1, by omega⟩
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        hatVec_apply_of_lt α a (i := ⟨m - j.1, by omega⟩) (by dsimp; omega) (by dsimp; omega),
        stdBasis_apply, Fin.ext_iff, show m - j.1 ≠ m by omega, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero] at heval
      have hidx : (⟨m - (m - j.1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      simp only [hidx, star_eq_zero] at heval
      exact heval

/-- Symmetric zero criterion for `B ∈ T(m, l)` when `m < l`. -/
private lemma asymToeplitz_eq_zero_of_hatVec_add_star_basis_eq_zero {m l : ℕ} [NeZero m] [NeZero l]
    (hml : m < l) {b₀ : ℂ} {b : Fin m → ℂ} {β : Fin l → ℂ} (hb0 : b 0 = 0) (hβ0 : β 0 = 0)
    (hβ : β = 0) (hhat : hatVec m l b β + star b₀ • stdBasis l ⟨m, hml⟩ = 0) :
    asymToeplitz b₀ b β = 0 := by
  rw [asymToeplitz_eq_zero_iff hb0 hβ0]
  refine ⟨?_, ?_, hβ⟩
  · have hm_eval := congrFun hhat ⟨m, hml⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      hatVec_apply_of_eq b β (i := ⟨m, hml⟩) rfl,
      stdBasis_apply, ↓reduceIte, smul_eq_mul, mul_one, zero_add, star_eq_zero] at hm_eval
    exact hm_eval
  · ext i
    have him : i.1 < m := i.2
    by_cases hi0 : i.1 = 0
    · have hieq : i = 0 := Fin.ext hi0
      simp [hieq, hb0]
    · have heval := congrFun hhat ⟨m - i.1, by omega⟩
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        hatVec_apply_of_lt b β (i := ⟨m - i.1, by omega⟩) (by dsimp; omega) (by dsimp; omega),
        stdBasis_apply, Fin.ext_iff, show m - i.1 ≠ m by omega, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero] at heval
      have hidx : (⟨m - (m - i.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simp only [hidx, star_eq_zero] at heval
      exact heval

/-! ### 2. Theorem 3.1 and Example 3.2 (`max(n, l) ≤ m`) -/

/-- Shared displacement-to-rank-one reduction for `A * B ∈ T(n, l)` across all dimension
regimes of Theorems 3.1, 3.3, 3.4, and 3.5. -/
private lemma isAsymToeplitz_mul_iff_rankOne_eq_of_parts {n m l : ℕ}
    [NeZero n] [NeZero m] [NeZero l]
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin l) ℂ}
    (hA : IsAsymToeplitz A) (hB : IsAsymToeplitz B)
    {u : Fin n → ℂ} {w : Fin l → ℂ} (hu0 : u 0 = 0) (hw0 : w 0 = 0)
    (hparts :
      colVec A 0 = 0 → rowVec A 0 = 0 → colVec B 0 = 0 → rowVec B 0 = 0 →
      (diagEntry A * diagEntry B) • displacement (rectEye n m * rectEye m l) +
          diagEntry B • displacement (asymToeplitz0 (colVec A) (rowVec A) * rectEye m l) +
          diagEntry A • displacement (rectEye n m * asymToeplitz0 (colVec B) (rowVec B)) =
        rankOne (hatVec m n (rowVec A) (colVec A)) (hatVec m l (colVec B) (rowVec B)) -
          rankOne u w +
          rankOne (diagEntry A • sharpVec m n (colVec B) + diagEntry B • colVec A +
            (diagEntry A * diagEntry B) • stdBasis n 0) (stdBasis l 0) +
          rankOne (stdBasis n 0) (star (diagEntry A) • rowVec B +
            star (diagEntry B) • sharpVec m l (rowVec A))) :
    IsAsymToeplitz (A * B) ↔ rankOne (colVec A) (rowVec B) = rankOne u w := by
  have ha0 : colVec A 0 = 0 := colVec_zero A
  have hα0 : rowVec A 0 = 0 := rowVec_zero A
  have hb0 : colVec B 0 = 0 := colVec_zero B
  have hβ0 : rowVec B 0 = 0 := rowVec_zero B
  have hdisp : displacement (A * B) =
      rankOne (colVec A) (rowVec B) - rankOne u w +
        rankOne (asymToeplitz0 (colVec A) (rowVec A) *ᵥ colVec B +
          diagEntry A • sharpVec m n (colVec B) + diagEntry B • colVec A +
          (diagEntry A * diagEntry B) • stdBasis n 0) (stdBasis l 0) +
        rankOne (stdBasis n 0)
          (lowerShift l *ᵥ ((asymToeplitz0 (colVec B) (rowVec B))ᴴ *ᵥ
              ((lowerShift m)ᴴ *ᵥ rowVec A)) +
            star (diagEntry A) • rowVec B + star (diagEntry B) • sharpVec m l (rowVec A)) := by
    conv_lhs => rw [hA.eq_asymToeplitz, hB.eq_asymToeplitz]
    rw [displacement_mul (diagEntry A) (diagEntry B) ha0 hα0 hb0 hβ0,
      add_assoc _ ((diagEntry A * diagEntry B) • displacement (rectEye n m * rectEye m l)),
      add_assoc _ (((diagEntry A * diagEntry B) • displacement (rectEye n m * rectEye m l)) + _),
      hparts ha0 hα0 hb0 hβ0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, rankOne_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, star_add, star_mul', star_star]
    ring
  exact isAsymToeplitz_iff_rankOne_eq_of_displacement ha0 hβ0 hu0 hw0 hdisp

/-- **Theorem 3.1**: Let `A ∈ T(n, m)` (`A ≠ 0`) and `B ∈ T(m, l)` (`B ≠ 0`)
with `max(n, l) ≤ m`. Writing `a₀ = A_{0,0}`, `a = colVec A`, `α = rowVec A` and `b₀ = B_{0,0}`,
`b = colVec B`, `β = rowVec B`, we have `A B ∈ T(n, l)` if and only if either:
1. `a = 0 ∧ α̂_{(m, n)} = 0` (matrix form (3.1)), or `β = 0 ∧ b̂_{(m, l)} = 0` (matrix form (3.2));
2. or there exists `λ ∈ ℂ̂` (`Option ℂ`) such that `α̂_{(m, n)} = λ a` and
   `β = star λ • b̂_{(m, l)}` (for `λ = none` representing `∞`, `a = 0` and `b̂_{(m, l)} = 0`). -/
theorem product_isAsymToeplitz_of_max_le {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hnm : n ≤ m) (hlm : l ≤ m)
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin l) ℂ}
    (hA : IsAsymToeplitz A) (hB : IsAsymToeplitz B) :
    IsAsymToeplitz (A * B) ↔
      ((colVec A = 0 ∧ hatVec m n (rowVec A) (colVec A) = 0) ∨
        (rowVec B = 0 ∧ hatVec m l (colVec B) (rowVec B) = 0)) ∨
      ∃ lam : Option ℂ,
        match lam with
        | some c =>
            hatVec m n (rowVec A) (colVec A) = c • colVec A ∧
              rowVec B = star c • hatVec m l (colVec B) (rowVec B)
        | none =>
            colVec A = 0 ∧ hatVec m l (colVec B) (rowVec B) = 0 := by
  rw [isAsymToeplitz_mul_iff_rankOne_eq_of_parts hA hB
      (hatVec_apply_zero m n (rowVec A) (colVec A)) (hatVec_apply_zero m l (colVec B) (rowVec B))
      (fun ha0 hα0 hb0 hβ0 ↦ by
        rw [rectEye_mul_rectEye_of_le_or_le (Or.inl hnm), displacement_rectEye,
          displacement_asymToeplitz0_mul_rectEye_of_le hlm ha0 hα0,
          displacement_rectEye_mul_asymToeplitz0_of_le hnm hb0 hβ0]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          rankOne_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', star_star]
        ring),
    rankOne_eq_rankOne_iff_extended]
  set a := colVec A
  set α := rowVec A
  set b := colVec B
  set β := rowVec B
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_ | c, hlam⟩)
    · rcases h1 with ha | hβ
      · rcases h2 with hhat_a | hhat_b
        · exact Or.inl (Or.inl ⟨ha, hhat_a⟩)
        · exact Or.inr ⟨none, ⟨ha, hhat_b⟩⟩
      · rcases h2 with hhat_a | hhat_b
        · exact Or.inr ⟨some 0, ⟨by simp [hhat_a], by simp [hβ]⟩⟩
        · exact Or.inl (Or.inr ⟨hβ, hhat_b⟩)
    · exact Or.inr ⟨some 0, ⟨by simp [hlam.1], by simp [hlam.2]⟩⟩
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, star_zero] at hlam
        exact Or.inr ⟨none, ⟨hlam.1, hlam.2.symm⟩⟩
      · refine Or.inr ⟨some c⁻¹, ?_, ?_⟩
        · rw [hlam.1, hatVec_eq_of_le hnm α _ a, smul_smul, inv_mul_cancel₀ hc, one_smul]
        · rw [← hlam.2, smul_smul, ← star_mul', inv_mul_cancel₀ hc, star_one, one_smul]
  · rintro ((⟨ha, hhat_a⟩ | ⟨hβ, hhat_b⟩) | ⟨_ | c, hlam⟩)
    · exact Or.inl ⟨Or.inl ha, Or.inl hhat_a⟩
    · exact Or.inl ⟨Or.inr hβ, Or.inr hhat_b⟩
    · exact Or.inr ⟨some 0, ⟨by simp [hlam.1], by simp [hlam.2]⟩⟩
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, star_zero] at hlam
        exact Or.inr ⟨none, ⟨hlam.1, hlam.2⟩⟩
      · refine Or.inr ⟨some c⁻¹, ?_, ?_⟩
        · rw [hlam.1, smul_smul, inv_mul_cancel₀ hc, one_smul]
        · rw [hlam.2, hatVec_eq_of_le hlm b _ β, smul_smul, ← star_mul',
            inv_mul_cancel₀ hc, star_one, one_smul]
          exact hatVec_eq_of_le hlm b β (star c • hatVec m l b β)

/-- Explicit matrix forms (3.1)–(3.5) of Theorem 3.1 when `max(n, l) ≤ m`:
- `hatVec m n α a = 0` means the trailing entries `A_{0, j}` (`m - n < j < m`) vanish (form (3.5),
  and form (3.1) when `a = 0`).
- `hatVec m l b β = 0` means the trailing entries `B_{i, 0}` (`m - l < i < m`) vanish (form (3.2)).
- `hatVec m n α a = c • a` and `β = star c • hatVec m l b β` give the exact entries
  `A_{0, j} = c * a_{m - j}` (`m - n < j < m`) and `B_{0, j} = c * b_{m - j}` (`0 < j < l`). -/
theorem eq_explicit_forms_of_max_le {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hnm : n ≤ m) (hlm : l ≤ m)
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) (c : ℂ) :
    (hatVec m n (rowVec A) (colVec A) = c • colVec A ∧
      rowVec B = star c • hatVec m l (colVec B) (rowVec B)) ↔
      (∀ (j : Fin m) (hj : m - n < j.1),
        A 0 j = c * colVec A ⟨m - j.1, by have := j.2; omega⟩) ∧
      (∀ (j : Fin l) (hj : 0 < j.1),
        B 0 j = c * colVec B ⟨m - j.1, by have := j.2; omega⟩) := by
  constructor
  · rintro ⟨hA_eq, hB_eq⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hjm : j.1 < m := j.2
      have hpos : 0 < m - j.1 := by omega
      have hlt : m - j.1 < m := by omega
      have hlt_n : m - j.1 < n := by omega
      have heval := congrFun hA_eq ⟨m - j.1, hlt_n⟩
      simp only [hatVec_apply_of_lt (rowVec A) (colVec A)
          (i := ⟨m - j.1, hlt_n⟩) hpos hlt,
        Pi.smul_apply, smul_eq_mul] at heval
      have hm_sub : (⟨m - (m - j.1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      simp only [hm_sub] at heval
      simp only [rowVec_def, colVec_def, show j.1 ≠ 0 by omega, show m - j.1 ≠ 0 by omega,
        ↓reduceIte, star_star] at heval ⊢
      exact heval
    · have hjl : j.1 < l := j.2
      have heval := congrFun hB_eq j
      simp only [Pi.smul_apply, smul_eq_mul] at heval
      rw [hatVec_apply_of_lt (colVec B) (rowVec B) hj (by omega)] at heval
      simp only [rowVec_def, colVec_def, show j.1 ≠ 0 by omega,
        show m - j.1 ≠ 0 by omega, ↓reduceIte] at heval ⊢
      have hstar := congrArg star heval
      simp only [star_star, star_mul'] at hstar
      exact hstar
  · rintro ⟨hA_form, hB_form⟩
    refine ⟨?_, ?_⟩
    · ext i
      have hin : i.1 < n := i.2
      by_cases hi0 : i.1 = 0
      · have hieq : i = 0 := Fin.ext hi0
        simp [hieq]
      · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hatVec_apply_of_lt (rowVec A) (colVec A) hipos (by omega)]
        simp only [rowVec_def, show m - i.1 ≠ 0 by omega, ↓reduceIte, star_star]
        have heq := hA_form ⟨m - i.1, by omega⟩ (by dsimp; omega)
        have hsub : (⟨m - (m - i.1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simp only [hsub] at heq
        simp only [colVec_def, show i.1 ≠ 0 by omega, ↓reduceIte] at heq ⊢
        exact heq
    · ext j
      have hjl : j.1 < l := j.2
      by_cases hj0 : j.1 = 0
      · have hjeq : j = 0 := Fin.ext hj0
        simp [hjeq]
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hatVec_apply_of_lt (colVec B) (rowVec B) hjpos (by omega)]
        simp only [rowVec_def, show j.1 ≠ 0 by omega, ↓reduceIte]
        have heq := hB_form j hjpos
        have hstar := congrArg star heq
        simp only [star_mul', colVec_def, show m - j.1 ≠ 0 by omega, ↓reduceIte] at hstar ⊢
        exact hstar

/-- **Example 3.2** (matrix `A ∈ T(4, 5)`): the `4 × 5` asymmetric Toeplitz matrix constructed
from `a, b, lam : ℂ` as in Section 3 (lines 505–510). -/
def example_3_2_A (a b lam : ℂ) : Matrix (Fin 4) (Fin 5) ℂ :=
  asymToeplitz a ![0, 3, 2, 1] ![0, star b, star lam, star (2 * lam), star (3 * lam)]

/-- **Example 3.2** (matrix `B ∈ T(5, 3)`): the `5 × 3` asymmetric Toeplitz matrix constructed
from `c, d, e, lam : ℂ` as in Section 3 (lines 511–517). -/
def example_3_2_B (c d e lam : ℂ) : Matrix (Fin 5) (Fin 3) ℂ :=
  asymToeplitz c ![0, d, e, 4, 5] ![0, star (5 * lam), star (4 * lam)]

/-- **Example 3.2**: `A ∈ T(4, 5)`, `B ∈ T(5, 3)`, and `A * B ∈ T(4, 3)` for all
`a, b, c, d, e, lam : ℂ`. -/
theorem example_3_2_isAsymToeplitz (a b c d e lam : ℂ) :
    IsAsymToeplitz (example_3_2_A a b lam) ∧
      IsAsymToeplitz (example_3_2_B c d e lam) ∧
      IsAsymToeplitz (example_3_2_A a b lam * example_3_2_B c d e lam) := by
  refine ⟨isAsymToeplitz_asymToeplitz _ _ _, isAsymToeplitz_asymToeplitz _ _ _, ?_⟩
  simp only [example_3_2_A, example_3_2_B]
  rw [product_isAsymToeplitz_of_max_le (by omega) (by omega)
    (isAsymToeplitz_asymToeplitz _ _ _) (isAsymToeplitz_asymToeplitz _ _ _)]
  right
  refine ⟨some lam, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [hatVec_def, colVec_def, rowVec_def, asymToeplitz_apply_lower,
        asymToeplitz_apply_upper] <;> ring
  · ext j
    fin_cases j <;>
      simp [hatVec_def, colVec_def, rowVec_def, asymToeplitz_apply_lower,
        asymToeplitz_apply_upper, star_mul', map_ofNat] <;> ring

/-! ### 3. Theorem 3.3 (`\label{coro 3.4}`, Repaired) and Theorems 3.4–3.5 -/

/-- **Theorem 3.3 (`\label{coro 3.4}`, repaired)**: Let `A ∈ T(n, m)` (`A ≠ 0`) and `B ∈ T(m, l)`
(`B ≠ 0`) with `m < min(n, l)`. Then `A B ∈ T(n, l)` if and only if there exists `λ ∈ ℂ̂`
(`Option ℂ`) such that:
- for `λ = some c` (`c ∈ ℂ`), `a = c • (α̂_{(m, n)} + a₀ e_m)` and
  `b̂_{(m, l)} + star b₀ • ζ_m = star c • β` (yielding the periodic block forms (3.6)–(3.7) when
  `c ≠ 0` and the boundary form (3.8) when `c = 0`);
- for `λ = none` (`∞`), `α̂_{(m, n)} + a₀ e_m = 0` and `β = 0` (yielding form (3.9)). -/
theorem product_isAsymToeplitz_of_lt_min {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hmn : m < n) (hml : m < l)
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin l) ℂ}
    (hA : IsAsymToeplitz A) (hB : IsAsymToeplitz B) (hA_ne : A ≠ 0) (hB_ne : B ≠ 0) :
    IsAsymToeplitz (A * B) ↔
      ∃ lam : Option ℂ,
        match lam with
        | some c =>
            colVec A = c • (hatVec m n (rowVec A) (colVec A) +
              diagEntry A • stdBasis n ⟨m, hmn⟩) ∧
            hatVec m l (colVec B) (rowVec B) +
              star (diagEntry B) • stdBasis l ⟨m, hml⟩ = star c • rowVec B
        | none =>
            hatVec m n (rowVec A) (colVec A) + diagEntry A • stdBasis n ⟨m, hmn⟩ = 0 ∧
              rowVec B = 0 := by
  have h0m : (0 : ℕ) ≠ m := Ne.symm (NeZero.ne m)
  set u' := hatVec m n (rowVec A) (colVec A) + diagEntry A • stdBasis n ⟨m, hmn⟩
  set v' := hatVec m l (colVec B) (rowVec B) + star (diagEntry B) • stdBasis l ⟨m, hml⟩
  have hu'0 : u' 0 = 0 := by
    simp [u', hatVec_apply_zero, stdBasis_apply, Fin.ext_iff, h0m]
  have hv'0 : v' 0 = 0 := by
    simp [v', hatVec_apply_zero, stdBasis_apply, Fin.ext_iff, h0m]
  rw [isAsymToeplitz_mul_iff_rankOne_eq_of_parts hA hB hu'0 hv'0
      (fun ha0 hα0 hb0 hβ0 ↦ by
        rw [displacement_rectEye_mul_rectEye_of_lt_min hmn hml,
          displacement_asymToeplitz0_mul_rectEye_of_lt hml ha0 hα0,
          displacement_rectEye_mul_asymToeplitz0_of_lt hmn hb0 hβ0]
        ext i j
        simp only [u', v', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          rankOne_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', star_star]
        ring),
    rankOne_eq_rankOne_iff_extended]
  have hnotA : ¬ (colVec A = 0 ∧ u' = 0) := by
    rintro ⟨ha, hu'⟩
    apply hA_ne
    rw [hA.eq_asymToeplitz]
    exact asymToeplitz_eq_zero_of_hatVec_add_basis_eq_zero hmn
      (colVec_zero A) (rowVec_zero A) ha hu'
  have hnotB : ¬ (rowVec B = 0 ∧ v' = 0) := by
    rintro ⟨hβ, hv'⟩
    apply hB_ne
    rw [hB.eq_asymToeplitz]
    exact asymToeplitz_eq_zero_of_hatVec_add_star_basis_eq_zero hml
      (colVec_zero B) (rowVec_zero B) hβ hv'
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_ | c, hlam⟩)
    · rcases h1 with ha | hβ
      · rcases h2 with hu' | hv'
        · exact False.elim (hnotA ⟨ha, hu'⟩)
        · exact ⟨some 0, by simp [ha], by simp [hv']⟩
      · rcases h2 with hu' | hv'
        · exact ⟨none, hu', hβ⟩
        · exact False.elim (hnotB ⟨hβ, hv'⟩)
    · exact ⟨none, hlam⟩
    · exact ⟨some c, hlam.1, hlam.2.symm⟩
  · rintro ⟨_ | c, hlam⟩
    · exact Or.inr ⟨none, hlam⟩
    · exact Or.inr ⟨some c, hlam.1, hlam.2.symm⟩

/-- Periodic block structure (equations (3.6)–(3.7) of Theorem 3.3) when `m < min(n, l)` and
`c ≠ 0`:
- `A_{0, j} = c⁻¹ * A_{m - j, 0}` (`0 < j < m`), `A_{m, 0} = c * A_{0, 0}`, and
  `A_{i, 0} = c * A_{i - m, 0}` (`m < i < n`), so `A_{q m + r, 0} = c^q A_{r, 0}` for `r < m`;
- `B_{i, 0} = c * B_{0, m - i}` (`0 < i < m`), `B_{0, m} = c⁻¹ * B_{0, 0}`, and
  `B_{0, j} = c⁻¹ * B_{0, j - m}` (`m < j < l`), so
  `B_{0, q m + r} = (c⁻¹)^q B_{0, r}` for `r < m`. -/
theorem eq_periodic_block_forms_of_lt_min {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hmn : m < n) (hml : m < l)
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) {c : ℂ} (hc : c ≠ 0) :
    (colVec A = c • (hatVec m n (rowVec A) (colVec A) + diagEntry A • stdBasis n ⟨m, hmn⟩) ∧
      hatVec m l (colVec B) (rowVec B) + star (diagEntry B) • stdBasis l ⟨m, hml⟩ =
        star c • rowVec B) ↔
      ((∀ j : Fin m, 0 < j.1 → A 0 j = c⁻¹ * A ⟨m - j.1, by omega⟩ 0) ∧
        A ⟨m, hmn⟩ 0 = c * A 0 0 ∧
        (∀ i : Fin n, m < i.1 → A i 0 = c * A ⟨i.1 - m, by omega⟩ 0)) ∧
      ((∀ i : Fin m, 0 < i.1 → B i 0 = c * B 0 ⟨m - i.1, by omega⟩) ∧
        B 0 ⟨m, hml⟩ = c⁻¹ * B 0 0 ∧
        (∀ j : Fin l, m < j.1 → B 0 j = c⁻¹ * B 0 ⟨j.1 - m, by omega⟩)) := by
  have hm_ne0 : m ≠ 0 := NeZero.ne m
  have h0m : (0 : ℕ) ≠ m := Ne.symm hm_ne0
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  constructor
  · rintro ⟨hA_eq, hB_eq⟩
    refine ⟨⟨fun j hj ↦ ?_, ?_, fun i hi ↦ ?_⟩, ⟨fun i hi ↦ ?_, ?_, fun j hj ↦ ?_⟩⟩
    · have hjm : j.1 < m := j.2
      have heval := congrFun hA_eq ⟨m - j.1, by omega⟩
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hatVec_apply_of_lt (rowVec A) (colVec A)
          (i := ⟨m - j.1, by omega⟩) (by dsimp; omega) (by dsimp; omega),
        stdBasis_apply, Fin.ext_iff, show m - j.1 ≠ m by omega, ↓reduceIte,
        mul_zero, add_zero] at heval
      have hm_sub : (⟨m - (m - j.1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      simp only [hm_sub] at heval
      simp only [colVec_def, rowVec_def, show m - j.1 ≠ 0 by omega, show j.1 ≠ 0 by omega,
        ↓reduceIte, star_star] at heval
      rw [heval]
      field_simp [hc]
    · have heval := congrFun hA_eq ⟨m, hmn⟩
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hatVec_apply_of_eq (rowVec A) (colVec A) (i := ⟨m, hmn⟩) rfl,
        stdBasis_apply, ↓reduceIte, mul_one, zero_add] at heval
      simpa [colVec_def, diagEntry_def, hm_ne0] using heval
    · have heval := congrFun hA_eq i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hatVec_apply_of_gt (rowVec A) (colVec A) hi, stdBasis_apply, Fin.ext_iff,
        show i.1 ≠ m by omega, ↓reduceIte, mul_zero, add_zero] at heval
      simpa [colVec_def, show i.1 ≠ 0 by omega, show i.1 - m ≠ 0 by omega] using heval
    · have him : i.1 < m := i.2
      have heval := congrFun hB_eq ⟨m - i.1, by omega⟩
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hatVec_apply_of_lt (colVec B) (rowVec B)
          (i := ⟨m - i.1, by omega⟩) (by dsimp; omega) (by dsimp; omega),
        stdBasis_apply, Fin.ext_iff, show m - i.1 ≠ m by omega, ↓reduceIte,
        mul_zero, add_zero] at heval
      have hm_sub : (⟨m - (m - i.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simp only [hm_sub] at heval
      simp only [colVec_def, rowVec_def, show m - i.1 ≠ 0 by omega, show i.1 ≠ 0 by omega,
        ↓reduceIte] at heval
      have hstar := congrArg star heval
      simp only [star_star, star_mul'] at hstar
      exact hstar
    · have heval := congrFun hB_eq ⟨m, hml⟩
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hatVec_apply_of_eq (colVec B) (rowVec B) (i := ⟨m, hml⟩) rfl,
        stdBasis_apply, ↓reduceIte, mul_one, zero_add] at heval
      have hstar := congrArg star heval
      simp only [star_star, star_mul', rowVec_def, diagEntry_def, hm_ne0, ↓reduceIte] at hstar
      rw [hstar]
      field_simp [hc]
    · have heval := congrFun hB_eq j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hatVec_apply_of_gt (colVec B) (rowVec B) hj, stdBasis_apply, Fin.ext_iff,
        show j.1 ≠ m by omega, ↓reduceIte, mul_zero, add_zero] at heval
      have hstar := congrArg star heval
      simp only [star_mul', star_star, rowVec_def, show j.1 ≠ 0 by omega,
        show j.1 - m ≠ 0 by omega, ↓reduceIte] at hstar
      rw [hstar]
      field_simp [hc]
  · rintro ⟨⟨hA1, hA2, hA3⟩, ⟨hB1, hB2, hB3⟩⟩
    refine ⟨?_, ?_⟩
    · ext i
      by_cases hi0 : i.1 = 0
      · have hieq : i = 0 := Fin.ext hi0
        simp [hieq, stdBasis_apply, Fin.ext_iff, h0m]
      · by_cases him_lt : i.1 < m
        · have heq := hA1 ⟨m - i.1, by omega⟩ (by dsimp; omega)
          have hsub : (⟨m - (m - i.1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          simp only [hsub] at heq
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [hatVec_apply_of_lt (rowVec A) (colVec A) (Nat.pos_of_ne_zero hi0) him_lt,
            stdBasis_apply]
          simp only [Fin.ext_iff, show i.1 ≠ m by omega, ↓reduceIte, mul_zero, add_zero,
            colVec_def, hi0, rowVec_def, show m - i.1 ≠ 0 by omega, star_star]
          rw [heq]
          field_simp [hc]
        · by_cases him : i.1 = m
          · have hieq : i = ⟨m, hmn⟩ := Fin.ext him
            subst hieq
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            rw [hatVec_apply_of_eq (rowVec A) (colVec A) (i := ⟨m, hmn⟩) rfl, stdBasis_apply]
            simpa [colVec_def, diagEntry_def, hm_ne0] using hA2
          · have higt : m < i.1 := by omega
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            rw [hatVec_apply_of_gt (rowVec A) (colVec A) higt, stdBasis_apply]
            simpa [colVec_def, hi0, show i.1 - m ≠ 0 by omega, Fin.ext_iff, him] using hA3 i higt
    · ext j
      by_cases hj0 : j.1 = 0
      · have hjeq : j = 0 := Fin.ext hj0
        simp [hjeq, stdBasis_apply, Fin.ext_iff, h0m]
      · by_cases hjm_lt : j.1 < m
        · have heq := hB1 ⟨m - j.1, by omega⟩ (by dsimp; omega)
          have hsub : (⟨m - (m - j.1), by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
          simp only [hsub] at heq
          have hstar := congrArg star heq
          simp only [star_mul'] at hstar
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hatVec_apply_of_lt (colVec B) (rowVec B) (Nat.pos_of_ne_zero hj0) hjm_lt,
            stdBasis_apply]
          simpa [Fin.ext_iff, show j.1 ≠ m by omega, colVec_def,
            show m - j.1 ≠ 0 by omega, rowVec_def, hj0] using hstar
        · by_cases hjm : j.1 = m
          · have hjeq : j = ⟨m, hml⟩ := Fin.ext hjm
            subst hjeq
            have hstar := congrArg star hB2
            simp only [star_mul', star_inv₀] at hstar
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [hatVec_apply_of_eq (colVec B) (rowVec B) (i := ⟨m, hml⟩) rfl, stdBasis_apply]
            simp only [↓reduceIte, mul_one, zero_add, diagEntry_def, rowVec_def, hm_ne0]
            rw [hstar]
            field_simp [hsc]
          · have hjgt : m < j.1 := by omega
            have hstar := congrArg star (hB3 j hjgt)
            simp only [star_mul', star_inv₀] at hstar
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [hatVec_apply_of_gt (colVec B) (rowVec B) hjgt, stdBasis_apply]
            simp only [Fin.ext_iff, hjm, ↓reduceIte, mul_zero, add_zero, rowVec_def, hj0,
              show j.1 - m ≠ 0 by omega]
            rw [hstar]
            field_simp [hsc]

/-- **Counterexample to the unamended statement of Theorem 3.3**:
Take `n = 2`, `m = 1`, `l = 2` (`m < min(n, l)`), `A = I_{2 × 1} = [1; 0] ∈ T(2, 1)` (`A ≠ 0`),
and `B = [0, 1] ∈ T(1, 2)` (`B ≠ 0`). Then `A * B = [[0, 1], [0, 0]] ∈ T(2, 2)` (the `λ = 0`
boundary case of Theorem 3.3), whereas for every `c ∈ ℂˣ` the periodic block equations (3.6)–(3.7)
fail because `A_{1, 0} = 0 ≠ c * A_{0, 0} = c`. -/
theorem theorem_3_3_source_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℂ := rectEye 2 1
    let B : Matrix (Fin 1) (Fin 2) ℂ := asymToeplitz 0 0 ![0, 1]
    IsAsymToeplitz A ∧ IsAsymToeplitz B ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsAsymToeplitz (A * B) ∧
      ¬ ∃ c : ℂ, c ≠ 0 ∧
        colVec A = c • (hatVec 1 2 (rowVec A) (colVec A) + diagEntry A • stdBasis 2 ⟨1, by omega⟩) ∧
        hatVec 1 2 (colVec B) (rowVec B) + star (diagEntry B) • stdBasis 2 ⟨1, by omega⟩ =
          star c • rowVec B := by
  dsimp only
  refine ⟨isAsymToeplitz_rectEye 2 1, isAsymToeplitz_asymToeplitz _ _ _, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [rectEye_apply] at h00
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [asymToeplitz_apply_upper] at h01
  · intro i i' j j' hij
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      simp_all [Matrix.mul_apply, rectEye_apply, asymToeplitz_apply_diag,
        asymToeplitz_apply_upper]
  · rintro ⟨c, hc, hA_eq, _⟩
    have h1 := congrFun hA_eq 1
    simp [colVec_def, hatVec_def, diagEntry_def, rectEye_apply, stdBasis_apply] at h1
    exact hc h1.symm

/-- **Theorem 3.4**: Let `A ∈ T(n, m)` (`A ≠ 0`) and `B ∈ T(m, l)` (`B ≠ 0`)
with `n ≤ m < l`. Then `A B ∈ T(n, l)` if and only if either:
1. `a = 0 ∧ α̂_{(m, n)} = 0` (matrix form (3.10)); or
2. there exists `λ ∈ ℂ̂` (`Option ℂ`) such that `a = λ α̂_{(m, n)}` and
   `b̂_{(m, l)} + star b₀ • ζ_m = star λ • β` (for `λ = none` representing `∞`, `α̂_{(m, n)} = 0`
   and `β = 0`). -/
theorem product_isAsymToeplitz_of_le_lt {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hnm : n ≤ m) (hml : m < l)
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin l) ℂ}
    (hA : IsAsymToeplitz A) (hB : IsAsymToeplitz B) (hB_ne : B ≠ 0) :
    IsAsymToeplitz (A * B) ↔
      (colVec A = 0 ∧ hatVec m n (rowVec A) (colVec A) = 0) ∨
      ∃ lam : Option ℂ,
        match lam with
        | some c =>
            colVec A = c • hatVec m n (rowVec A) (colVec A) ∧
              hatVec m l (colVec B) (rowVec B) +
                star (diagEntry B) • stdBasis l ⟨m, hml⟩ = star c • rowVec B
        | none =>
            hatVec m n (rowVec A) (colVec A) = 0 ∧ rowVec B = 0 := by
  have h0m : (0 : ℕ) ≠ m := Ne.symm (NeZero.ne m)
  set v' := hatVec m l (colVec B) (rowVec B) + star (diagEntry B) • stdBasis l ⟨m, hml⟩
  have hv'0 : v' 0 = 0 := by
    simp [v', hatVec_apply_zero, stdBasis_apply, Fin.ext_iff, h0m]
  rw [isAsymToeplitz_mul_iff_rankOne_eq_of_parts hA hB
      (hatVec_apply_zero m n (rowVec A) (colVec A)) hv'0
      (fun ha0 hα0 hb0 hβ0 ↦ by
        rw [rectEye_mul_rectEye_of_le_or_le (Or.inl hnm), displacement_rectEye,
          displacement_asymToeplitz0_mul_rectEye_of_lt hml ha0 hα0,
          displacement_rectEye_mul_asymToeplitz0_of_le hnm hb0 hβ0]
        ext i j
        simp only [v', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          rankOne_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', star_star]
        ring),
    rankOne_eq_rankOne_iff_extended]
  have hnotB : ¬ (rowVec B = 0 ∧ v' = 0) := by
    rintro ⟨hβ, hv'⟩
    apply hB_ne
    rw [hB.eq_asymToeplitz]
    exact asymToeplitz_eq_zero_of_hatVec_add_star_basis_eq_zero hml
      (colVec_zero B) (rowVec_zero B) hβ hv'
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_ | c, hlam⟩)
    · rcases h1 with ha | hβ
      · rcases h2 with hhat_a | hv'
        · exact Or.inl ⟨ha, hhat_a⟩
        · exact Or.inr ⟨some 0, by simp [ha], by simp [hv']⟩
      · rcases h2 with hhat_a | hv'
        · exact Or.inr ⟨none, hhat_a, hβ⟩
        · exact False.elim (hnotB ⟨hβ, hv'⟩)
    · exact Or.inr ⟨none, hlam⟩
    · exact Or.inr ⟨some c, hlam.1, hlam.2.symm⟩
  · rintro (⟨ha, hhat_a⟩ | ⟨_ | c, hlam⟩)
    · exact Or.inl ⟨Or.inl ha, Or.inl hhat_a⟩
    · exact Or.inr ⟨none, hlam⟩
    · exact Or.inr ⟨some c, hlam.1, hlam.2.symm⟩

/-- **Theorem 3.5**: Let `A ∈ T(n, m)` (`A ≠ 0`) and `B ∈ T(m, l)` (`B ≠ 0`)
with `l ≤ m < n`. Then `A B ∈ T(n, l)` if and only if either:
1. `β = 0 ∧ b̂_{(m, l)} = 0` (matrix form (3.11)); or
2. there exists `λ ∈ ℂ̂` (`Option ℂ`) such that `a = λ (α̂_{(m, n)} + a₀ e_m)` and
   `b̂_{(m, l)} = star λ • β` (for `λ = none` representing `∞`, `α̂_{(m, n)} + a₀ e_m = 0`
   and `β = 0`). -/
theorem product_isAsymToeplitz_of_lt_le {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hlm : l ≤ m) (hmn : m < n)
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin l) ℂ}
    (hA : IsAsymToeplitz A) (hB : IsAsymToeplitz B) (hA_ne : A ≠ 0) :
    IsAsymToeplitz (A * B) ↔
      (rowVec B = 0 ∧ hatVec m l (colVec B) (rowVec B) = 0) ∨
      ∃ lam : Option ℂ,
        match lam with
        | some c =>
            colVec A = c • (hatVec m n (rowVec A) (colVec A) +
              diagEntry A • stdBasis n ⟨m, hmn⟩) ∧
            hatVec m l (colVec B) (rowVec B) = star c • rowVec B
        | none =>
            hatVec m n (rowVec A) (colVec A) + diagEntry A • stdBasis n ⟨m, hmn⟩ = 0 ∧
              rowVec B = 0 := by
  have h0m : (0 : ℕ) ≠ m := Ne.symm (NeZero.ne m)
  set u' := hatVec m n (rowVec A) (colVec A) + diagEntry A • stdBasis n ⟨m, hmn⟩
  have hu'0 : u' 0 = 0 := by
    simp [u', hatVec_apply_zero, stdBasis_apply, Fin.ext_iff, h0m]
  rw [isAsymToeplitz_mul_iff_rankOne_eq_of_parts hA hB hu'0
      (hatVec_apply_zero m l (colVec B) (rowVec B))
      (fun ha0 hα0 hb0 hβ0 ↦ by
        rw [rectEye_mul_rectEye_of_le_or_le (Or.inr hlm), displacement_rectEye,
          displacement_asymToeplitz0_mul_rectEye_of_le hlm ha0 hα0,
          displacement_rectEye_mul_asymToeplitz0_of_lt hmn hb0 hβ0]
        ext i j
        simp only [u', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          rankOne_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', star_star]
        ring),
    rankOne_eq_rankOne_iff_extended]
  have hnotA : ¬ (colVec A = 0 ∧ u' = 0) := by
    rintro ⟨ha, hu'⟩
    apply hA_ne
    rw [hA.eq_asymToeplitz]
    exact asymToeplitz_eq_zero_of_hatVec_add_basis_eq_zero hmn
      (colVec_zero A) (rowVec_zero A) ha hu'
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_ | c, hlam⟩)
    · rcases h1 with ha | hβ
      · rcases h2 with hu' | hhat_b
        · exact False.elim (hnotA ⟨ha, hu'⟩)
        · exact Or.inr ⟨some 0, by simp [ha], by simp [hhat_b]⟩
      · rcases h2 with hu' | hhat_b
        · exact Or.inr ⟨none, hu', hβ⟩
        · exact Or.inl ⟨hβ, hhat_b⟩
    · exact Or.inr ⟨none, hlam⟩
    · exact Or.inr ⟨some c, hlam.1, hlam.2.symm⟩
  · rintro (⟨hβ, hhat_b⟩ | ⟨_ | c, hlam⟩)
    · exact Or.inl ⟨Or.inr hβ, Or.inr hhat_b⟩
    · exact Or.inr ⟨none, hlam⟩
    · exact Or.inr ⟨some c, hlam.1, hlam.2.symm⟩

/-! ### 4. Hankel-Hankel and Hankel-Toeplitz Products (Corollaries 3.6 and 3.7) -/

/-- Left multiplication by the exchange matrix `P_n` sends `T(n, m)` bijectively to `H(n, m)`. -/
theorem isAsymHankel_exchangeMat_mul_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    IsAsymHankel (exchangeMat n * M) ↔ IsAsymToeplitz M := by
  have hentry : ∀ (X : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m),
      (exchangeMat n * X) i j = X i.rev j := by
    intro X i j
    simp only [Matrix.mul_apply, exchangeMat_apply]
    rw [Finset.sum_eq_single i.rev]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  constructor
  · intro hH i i' j j' hij
    have hi : i.1 < n := i.2
    have hi' : i'.1 < n := i'.2
    have hidx : i.rev.1 + j.1 = i'.rev.1 + j'.1 := by
      simp only [Fin.val_rev]; omega
    have heq := hH i.rev i'.rev j j' hidx
    rwa [hentry, hentry, Fin.rev_rev, Fin.rev_rev] at heq
  · intro hT i i' j j' hij
    rw [hentry, hentry]
    have hi : i.1 < n := i.2
    have hi' : i'.1 < n := i'.2
    apply hT
    simp only [Fin.val_rev]
    omega

/-- Right multiplication by the exchange matrix `P_m` sends `T(n, m)` bijectively to `H(n, m)`. -/
theorem isAsymHankel_mul_exchangeMat_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    IsAsymHankel (M * exchangeMat m) ↔ IsAsymToeplitz M := by
  have hentry : ∀ (X : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m),
      (X * exchangeMat m) i j = X i j.rev := by
    intro X i j
    simp only [Matrix.mul_apply, exchangeMat_apply]
    rw [Finset.sum_eq_single j.rev]
    · simp
    · intro k _ hk
      have hne : k.rev ≠ j := fun h ↦ hk (by simpa using congrArg Fin.rev h)
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  constructor
  · intro hH i i' j j' hij
    have hj : j.1 < m := j.2
    have hj' : j'.1 < m := j'.2
    have hidx : i.1 + j.rev.1 = i'.1 + j'.rev.1 := by
      simp only [Fin.val_rev]; omega
    have heq := hH i i' j.rev j'.rev hidx
    rwa [hentry, hentry, Fin.rev_rev, Fin.rev_rev] at heq
  · intro hT i i' j j' hij
    rw [hentry, hentry]
    have hj : j.1 < m := j.2
    have hj' : j'.1 < m := j'.2
    apply hT
    simp only [Fin.val_rev]
    omega

/-- **Corollary 3.6**: For `H₁ ∈ H(n, m)` and `H₂ ∈ H(m, l)`, writing `A = H₁ P_m ∈ T(n, m)` and
`B = P_m H₂ ∈ T(m, l)` (so `H₁ = A P_m` and `H₂ = P_m B`), `H₁ H₂ ∈ T(n, l)` if and only if
`A B ∈ T(n, l)`. -/
theorem hankel_mul_hankel_isAsymToeplitz_iff {n m l : ℕ}
    {H₁ : Matrix (Fin n) (Fin m) ℂ} {H₂ : Matrix (Fin m) (Fin l) ℂ}
    (hH₁ : IsAsymHankel H₁) (hH₂ : IsAsymHankel H₂) :
    IsAsymToeplitz (H₁ * exchangeMat m) ∧
      IsAsymToeplitz (exchangeMat m * H₂) ∧
      (IsAsymToeplitz (H₁ * H₂) ↔
        IsAsymToeplitz ((H₁ * exchangeMat m) * (exchangeMat m * H₂))) := by
  have hA : IsAsymToeplitz (H₁ * exchangeMat m) := by
    rw [← isAsymHankel_mul_exchangeMat_iff, Matrix.mul_assoc, exchangeMat_mul_self,
      Matrix.mul_one]
    exact hH₁
  have hB : IsAsymToeplitz (exchangeMat m * H₂) := by
    rw [← isAsymHankel_exchangeMat_mul_iff, ← Matrix.mul_assoc, exchangeMat_mul_self,
      Matrix.one_mul]
    exact hH₂
  have hprod : (H₁ * exchangeMat m) * (exchangeMat m * H₂) = H₁ * H₂ := by
    calc
      (H₁ * exchangeMat m) * (exchangeMat m * H₂) =
          H₁ * (exchangeMat m * exchangeMat m) * H₂ := by
        simp only [Matrix.mul_assoc]
      _ = H₁ * H₂ := by rw [exchangeMat_mul_self, Matrix.mul_one]
  exact ⟨hA, hB, by rw [hprod]⟩

/-- **Corollary 3.7**: For `H = P_n A ∈ H(n, m)` with `A ∈ T(n, m)` and `B ∈ T(m, l)`,
`H B ∈ H(n, l)` if and only if `A B ∈ T(n, l)`. -/
theorem hankel_mul_toeplitz_isAsymHankel_iff {n m l : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) :
    IsAsymHankel ((exchangeMat n * A) * B) ↔ IsAsymToeplitz (A * B) := by
  rw [Matrix.mul_assoc, isAsymHankel_exchangeMat_mul_iff]

end Papers.arxiv_2403_10062
