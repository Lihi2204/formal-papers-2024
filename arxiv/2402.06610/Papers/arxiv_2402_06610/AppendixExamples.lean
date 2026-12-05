module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.SylvesterMatrix

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_06610.SylvesterBezout

/-!
# Appendix Worked Examples

Concrete, non-vacuous verifications over `ℚ` of all four worked examples in Appendix
`\label{sect-bez-mu}` of Hong and Kogan (`arXiv:2402.06610v2`):

- `\label{ex-A}` (`exAppVec`, `exAppCoeffMat`, `exAppA`, `sylvesterMatrix_exAppVec`).
- `\label{ex-period}` (`exAppA_col7_comb`, `exAppA_col8_comb`, `nonPivotalIndices_exAppA`,
  `basicNonPivotalIndices_exAppA`).
- `\label{ex-sharp-flat}` (`exSharpVec`, `sharpVec_exSharpVec`, `flatVec_sharpVec_exSharpVec`).
- `\label{ex-Aa}` (`exAaH`, `exAppA_mulVec_exAaH`, `flatScalar_exAppA_mulVec_exAaH`,
  `flatVec_exAaH`, `vecDot_exAppVec_flatVec_exAaH`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`, lines 1973–2245), `\label{ex-A}`,
`\label{ex-period}`, `\label{ex-sharp-flat}`, and `\label{ex-Aa}`. Index sets in lean use 0-based
`Fin 15` indexing, shifting 1-based `{8, 9, 11, 12, 14, 15}` and `{8, 9}` by `-1` to
`{7, 8, 10, 11, 13, 14}` and `{7, 8}`.

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section Helpers

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma vecDot_fin3 (a b : Fin 3 → ℚ[X]) :
    vecDot a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [vecDot_def, Fin.sum_univ_three, add_assoc]

private lemma vecDeg_fin3 (v : Fin 3 → ℚ[X]) :
    vecDeg v = max (v 0).natDegree (max (v 1).natDegree (v 2).natDegree) := by
  rw [vecDeg_def]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (max_le
    (Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ 0))
    (max_le (Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ 2))))
  fin_cases i <;> [exact le_max_left _ _; exact le_max_of_le_right (le_max_left _ _);
    exact le_max_of_le_right (le_max_right _ _)]

private lemma coeff_poly4 (a₄ a₃ a₂ a₁ a₀ : ℚ) (m : ℕ) :
    (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).coeff m =
      match m with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | _ + 5 => 0 := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases m with _ | _ | _ | _ | _ | m <;> norm_num

private lemma poly4_natDegree_le (a₄ a₃ a₂ a₁ a₀ : ℚ) :
    (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_poly4]
  rcases n with _ | _ | _ | _ | _ | n <;> first | omega | rfl

end Helpers

section ExampleA

/-- Polynomial vector `v = [2 + t + t^4, 3 + t^2 + t^4, 6 + 2t^3 + t^4]ᵀ` (`\label{ex-A}`). -/
def exAppVec : Fin 3 → ℚ[X] := ![2 + X + X ^ 4, 3 + X ^ 2 + X ^ 4, 6 + 2 * X ^ 3 + X ^ 4]

theorem exAppVec_def :
    exAppVec = ![2 + X + X ^ 4, 3 + X ^ 2 + X ^ 4, 6 + 2 * X ^ 3 + X ^ 4] := by
  unfold exAppVec; rfl

private lemma exAppVec_poly4 :
    exAppVec 0 = C 1 * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 2 ∧
    exAppVec 1 = C 1 * X ^ 4 + C 0 * X ^ 3 + C 1 * X ^ 2 + C 0 * X + C 3 ∧
    exAppVec 2 = C 1 * X ^ 4 + C 2 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [exAppVec_def, vec3_0]; rw [exAppVec_def, vec3_1];
    rw [exAppVec_def, vec3_2]] <;>
    · simp only [map_ofNat, C_0, C_1, zero_mul, one_mul, add_zero]
      ring

theorem vecDeg_exAppVec : vecDeg exAppVec = 4 := by
  obtain ⟨h0, h1, h2⟩ := exAppVec_poly4
  have h4 : (exAppVec 0).natDegree = 4 := by rw [exAppVec_def, vec3_0]; compute_degree!
  exact le_antisymm (vecDeg_le_iff.mpr (forall_fin3 (h0 ▸ poly4_natDegree_le _ _ _ _ _)
    (h1 ▸ poly4_natDegree_le _ _ _ _ _) (h2 ▸ poly4_natDegree_le _ _ _ _ _)))
    (h4 ▸ natDegree_le_vecDeg exAppVec 0)

theorem exAppVec_vecGcd : vecGcd exAppVec = 1 := by
  have hdot : vecDot exAppVec ![2 - X, 2 * X + 1, -X - 1] = C (1 : ℚ) := by
    rw [vecDot_fin3, exAppVec_def]
    simp only [vec3_0, vec3_1, vec3_2, C_1]
    ring
  exact (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero hdot).1

/-- Coefficient matrix `V ∈ ℚ^{3 × 5}` of `exAppVec` (`\label{ex-A}`). -/
def exAppCoeffMat : Matrix (Fin 3) (Fin 5) ℚ :=
  ![![2, 1, 0, 0, 1], ![3, 0, 1, 0, 1], ![6, 0, 0, 2, 1]]

theorem exAppCoeffMat_def :
    exAppCoeffMat = ![![2, 1, 0, 0, 1], ![3, 0, 1, 0, 1], ![6, 0, 0, 2, 1]] := by
  unfold exAppCoeffMat; rfl

theorem coeffMatrix_exAppVec : coeffMatrix exAppVec 4 = exAppCoeffMat := by
  obtain ⟨h0, h1, h2⟩ := exAppVec_poly4
  refine Matrix.ext fun i m ↦ ?_
  rw [coeffMatrix_apply, exAppCoeffMat_def]
  fin_cases i <;> dsimp <;> [rw [h0]; rw [h1]; rw [h2]] <;> fin_cases m <;>
    rw [coeff_poly4] <;> rfl

/-- Explicit `9 × 15` Sylvester-type matrix `A` from Example `\label{ex-A}`. -/
def exAppA : Matrix (Fin 9) (Fin 15) ℚ :=
  ![![2, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 2, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 2, 3, 6, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 3, 6, 0, 0, 0],
    ![1, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 3, 6],
    ![0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]

theorem exAppA_def :
    exAppA =
      ![![2, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![1, 0, 0, 2, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 1, 0, 1, 0, 0, 2, 3, 6, 0, 0, 0, 0, 0, 0],
        ![0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 3, 6, 0, 0, 0],
        ![1, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 3, 6],
        ![0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0],
        ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 1, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]] := by
  unfold exAppA; rfl

private lemma exAppVec_coeff_eq (r : Fin 3) (k : ℕ) :
    (exAppVec r).coeff k = if hk : k < 5 then exAppCoeffMat r ⟨k, hk⟩ else 0 := by
  obtain ⟨h0, h1, h2⟩ := exAppVec_poly4
  split_ifs with hk
  · rw [← coeffMatrix_apply (d := 4) exAppVec r ⟨k, hk⟩, coeffMatrix_exAppVec]
  · fin_cases r <;> dsimp <;> [rw [h0]; rw [h1]; rw [h2]] <;>
      · rw [coeff_poly4]
        rcases k with _ | _ | _ | _ | _ | k <;> first | omega | rfl

theorem sylvesterMatrix_exAppVec : sylvesterMatrix exAppVec 4 = exAppA := by
  refine Matrix.ext fun i j ↦ ?_
  rw [sylvesterMatrix_apply, exAppVec_coeff_eq, exAppCoeffMat_def, exAppA_def]
  change (if j.1 / 3 ≤ i.1 then
      if hk : i.1 - j.1 / 3 < 5 then
        (![![2, 1, 0, 0, 1], ![3, 0, 1, 0, 1], ![6, 0, 0, 2, 1]] : Matrix (Fin 3) (Fin 5) ℚ)
          ⟨j.1 % 3, Nat.mod_lt j.1 (by decide)⟩ ⟨i.1 - j.1 / 3, hk⟩
      else 0 else 0) =
    (![![2, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       ![1, 0, 0, 2, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       ![0, 1, 0, 1, 0, 0, 2, 3, 6, 0, 0, 0, 0, 0, 0],
       ![0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 3, 6, 0, 0, 0],
       ![1, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 3, 6],
       ![0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0],
       ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 1, 0],
       ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2],
       ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]] : Matrix (Fin 9) (Fin 15) ℚ) i j
  revert i j
  decide

end ExampleA

section ExamplePeriod

theorem exAppA_col7_comb :
    exAppA.col 7 = ∑ m : Fin 7, (![-3, -2, 2, 3, -5, 2, 1] : Fin 7 → ℚ) m •
      exAppA.col ⟨m.1, by omega⟩ := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Fin.sum_univ_seven]
  rw [exAppA_def]
  fin_cases i <;> norm_num

theorem exAppA_col8_comb :
    exAppA.col 8 = ∑ m : Fin 7, (![-9, -8, 7, 12, -15, 5, 1] : Fin 7 → ℚ) m •
      exAppA.col ⟨m.1, by omega⟩ := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Fin.sum_univ_seven]
  rw [exAppA_def]
  fin_cases i <;> norm_num

private lemma exAppA_col_mem_nonPivotal_of_comb (j k : ℕ) (hkj : k ≤ j) (hj : j < 15)
    (c : Fin k → ℚ)
    (hcomb : exAppA.col ⟨j, hj⟩ = ∑ m : Fin k, c m • exAppA.col ⟨m.1, by omega⟩) :
    (⟨j, hj⟩ : Fin (3 * (4 + 1))) ∈ nonPivotalIndices exAppA := by
  rw [mem_nonPivotalIndices, isPivotalCol_def, not_not]
  change exAppA.col ⟨j, hj⟩ ∈ Submodule.span ℚ
    (Set.image (fun m : Fin 15 ↦ fun i ↦ exAppA i m) { m : Fin 15 | m < ⟨j, hj⟩ })
  rw [hcomb]
  refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ (c m) (Submodule.subset_span ?_)
  exact ⟨⟨m.1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), rfl⟩

theorem nonPivotalIndices_exAppA :
    nonPivotalIndices exAppA = {7, 8, 10, 11, 13, 14} := by
  have hrank : exAppA.rank = 9 := by
    rw [← sylvesterMatrix_exAppVec]
    exact lem_rank vecDeg_exAppVec exAppVec_vecGcd
  have hcard_piv : (pivotalIndices exAppA).card = 9 := by
    rw [← rank_eq_card_pivotalIndices, hrank]
  have hdisj : Disjoint (pivotalIndices exAppA) (nonPivotalIndices exAppA) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_pivotalIndices] at hj1
    rw [mem_nonPivotalIndices] at hj2
    exact hj2 hj1
  have hunion : pivotalIndices exAppA ∪ nonPivotalIndices exAppA = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact mem_pivotal_or_nonPivotal exAppA j
  have hcard_np : (nonPivotalIndices exAppA).card = 6 := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_piv] at hsum
    omega
  have h7 : (7 : Fin (3 * (4 + 1))) ∈ nonPivotalIndices exAppA :=
    exAppA_col_mem_nonPivotal_of_comb 7 7 (le_refl 7) (by decide) _ exAppA_col7_comb
  have h8 : (8 : Fin (3 * (4 + 1))) ∈ nonPivotalIndices exAppA :=
    exAppA_col_mem_nonPivotal_of_comb 8 7 (by decide) (by decide) _ exAppA_col8_comb
  have h10 : (10 : Fin (3 * (4 + 1))) ∈ nonPivotalIndices exAppA := by
    rw [← sylvesterMatrix_exAppVec] at h7 ⊢
    exact lem_periodic exAppVec h7 (k := 1) (by decide)
  have h13 : (13 : Fin (3 * (4 + 1))) ∈ nonPivotalIndices exAppA := by
    rw [← sylvesterMatrix_exAppVec] at h7 ⊢
    exact lem_periodic exAppVec h7 (k := 2) (by decide)
  have h11 : (11 : Fin (3 * (4 + 1))) ∈ nonPivotalIndices exAppA := by
    rw [← sylvesterMatrix_exAppVec] at h8 ⊢
    exact lem_periodic exAppVec h8 (k := 1) (by decide)
  have h14 : (14 : Fin (3 * (4 + 1))) ∈ nonPivotalIndices exAppA := by
    rw [← sylvesterMatrix_exAppVec] at h8 ⊢
    exact lem_periodic exAppVec h8 (k := 2) (by decide)
  have hsub : ({7, 8, 10, 11, 13, 14} : Finset (Fin (3 * (4 + 1)))) ⊆
      nonPivotalIndices exAppA := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard_sub : (nonPivotalIndices exAppA).card ≤
      ({7, 8, 10, 11, 13, 14} : Finset (Fin (3 * (4 + 1)))).card := by
    rw [hcard_np]
    decide
  exact (Finset.eq_of_subset_of_card_le hsub hcard_sub).symm

theorem nonPivotalIndices_exAppA_mod_classes :
    (nonPivotalIndices exAppA).filter (fun j ↦ j.1 % 3 = 1) = {7, 10, 13} ∧
    (nonPivotalIndices exAppA).filter (fun j ↦ j.1 % 3 = 2) = {8, 11, 14} := by
  rw [nonPivotalIndices_exAppA]
  constructor <;> decide

theorem basicNonPivotalIndices_exAppA :
    basicNonPivotalIndices (n := 3) (k := 5) exAppA = {7, 8} := by
  have hv0 : exAppVec ≠ 0 := by
    intro h0
    have hdeg := vecDeg_exAppVec
    rw [h0, vecDeg_zero] at hdeg
    omega
  have hcard : (basicNonPivotalIndices (n := 3) (k := 5) exAppA).card = 2 := by
    rw [show basicNonPivotalIndices (n := 3) (k := 5) exAppA =
        basicNonPivotalIndices (sylvesterMatrix exAppVec 4) by rw [sylvesterMatrix_exAppVec]]
    exact lem_card hv0 vecDeg_exAppVec.le
  have h7 : (7 : Fin (3 * (4 + 1))) ∈ basicNonPivotalIndices (n := 3) (k := 5) exAppA := by
    rw [mem_basicNonPivotalIndices, nonPivotalIndices_exAppA]
    refine ⟨by decide, fun _ ↦ by decide⟩
  have h8 : (8 : Fin (3 * (4 + 1))) ∈ basicNonPivotalIndices (n := 3) (k := 5) exAppA := by
    rw [mem_basicNonPivotalIndices, nonPivotalIndices_exAppA]
    refine ⟨by decide, fun _ ↦ by decide⟩
  have hsub : ({7, 8} : Finset (Fin (3 * (4 + 1)))) ⊆
      basicNonPivotalIndices (n := 3) (k := 5) exAppA := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard_sub : (basicNonPivotalIndices (n := 3) (k := 5) exAppA).card ≤
      ({7, 8} : Finset (Fin (3 * (4 + 1)))).card := by
    rw [hcard]
    decide
  exact (Finset.eq_of_subset_of_card_le hsub hcard_sub).symm

end ExamplePeriod

section ExampleSharpFlat

/-- Polynomial vector `h = [9 - 12t - t^2, 8 + 15t, -7 - 5t + t^2]ᵀ` (`\label{ex-sharp-flat}`). -/
def exSharpVec : Fin 3 → ℚ[X] := ![9 - 12 * X - X ^ 2, 8 + 15 * X, -7 - 5 * X + X ^ 2]

theorem exSharpVec_def :
    exSharpVec = ![9 - 12 * X - X ^ 2, 8 + 15 * X, -7 - 5 * X + X ^ 2] := by
  unfold exSharpVec; rfl

private lemma exSharpVec_poly2 :
    exSharpVec 0 = C (-1) * X ^ 2 + C (-12) * X + C 9 ∧
    exSharpVec 1 = C 0 * X ^ 2 + C 15 * X + C 8 ∧
    exSharpVec 2 = C 1 * X ^ 2 + C (-5) * X + C (-7) := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [exSharpVec_def, vec3_0]; rw [exSharpVec_def, vec3_1];
    rw [exSharpVec_def, vec3_2]] <;>
    · simp only [map_neg, map_ofNat, C_0, C_1, zero_mul, one_mul, zero_add]
      ring

private lemma coeff_poly2 (a₂ a₁ a₀ : ℚ) (m : ℕ) :
    (C a₂ * X ^ 2 + C a₁ * X + C a₀).coeff m =
      match m with | 0 => a₀ | 1 => a₁ | 2 => a₂ | _ + 3 => 0 := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases m with _ | _ | _ | m <;> norm_num

theorem vecDeg_exSharpVec : vecDeg exSharpVec = 2 := by
  obtain ⟨h0, h1, h2⟩ := exSharpVec_poly2
  have h2deg : (exSharpVec 0).natDegree = 2 := by rw [exSharpVec_def, vec3_0]; compute_degree!
  refine le_antisymm (vecDeg_le_iff.mpr (forall_fin3 ?_ ?_ ?_))
    (h2deg ▸ natDegree_le_vecDeg exSharpVec 0) <;>
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      (first | rw [h0] | rw [h1] | rw [h2])
      rw [coeff_poly2]
      rcases n with _ | _ | _ | n <;> first | omega | rfl

theorem sharpVec_exSharpVec :
    sharpVec 2 exSharpVec = ![9, 8, -7, -12, 15, -5, -1, 0, 1] := by
  obtain ⟨h0, h1, h2⟩ := exSharpVec_poly2
  ext j
  rw [sharpVec_apply]
  fin_cases j <;>
    · dsimp
      (first | rw [h0] | rw [h1] | rw [h2])
      rw [coeff_poly2]

theorem flatVec_sharpVec_exSharpVec :
    flatVec 2 (sharpVec 2 exSharpVec) = exSharpVec :=
  flatVec_sharpVec 2 vecDeg_exSharpVec.le

theorem flatVec_exSharpVec_coeffs :
    flatVec 2 ![9, 8, -7, -12, 15, -5, -1, 0, 1] = exSharpVec := by
  rw [← sharpVec_exSharpVec, flatVec_sharpVec_exSharpVec]

end ExampleSharpFlat

section ExampleAa

/-- Constant vector `h = [1, 2, …, 15]ᵀ ∈ ℚ^{15}` from Example `\label{ex-Aa}`. -/
def exAaH : Fin 15 → ℚ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem exAaH_def :
    exAaH = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
  unfold exAaH; rfl

private lemma exAaH_apply (j : Fin 15) : exAaH j = (j.1 : ℚ) + 1 := by
  rw [exAaH_def]
  fin_cases j <;> norm_num

theorem exAppA_mulVec_exAaH :
    exAppA *ᵥ exAaH = ![26, 60, 98, 143, 194, 57, 62, 63, 42] := by
  ext i
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]
  rw [exAppA_def, exAaH_def, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  fin_cases i <;> norm_num

theorem flatScalar_exAppA_mulVec_exAaH :
    flatScalar 8 (exAppA *ᵥ exAaH) =
      26 + 60 * X + 98 * X ^ 2 + 143 * X ^ 3 + 194 * X ^ 4 +
        57 * X ^ 5 + 62 * X ^ 6 + 63 * X ^ 7 + 42 * X ^ 8 := by
  rw [exAppA_mulVec_exAaH, flatScalar_def, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, mul_one, map_ofNat]
  ring

theorem flatVec_exAaH :
    flatVec 4 exAaH =
      ![1 + 4 * X + 7 * X ^ 2 + 10 * X ^ 3 + 13 * X ^ 4,
        2 + 5 * X + 8 * X ^ 2 + 11 * X ^ 3 + 14 * X ^ 4,
        3 + 6 * X + 9 * X ^ 2 + 12 * X ^ 3 + 15 * X ^ 4] := by
  refine funext fun i ↦ ?_
  rw [flatVec_apply, Fin.sum_univ_five]
  simp only [exAaH_apply, Fin.val_zero]
  fin_cases i <;>
    · dsimp
      simp only [pow_zero, mul_one, map_add, map_one, map_ofNat, C_0]
      ring

theorem vecDot_exAppVec_flatVec_exAaH :
    vecDot exAppVec (flatVec 4 exAaH) = flatScalar 8 (exAppA *ᵥ exAaH) := by
  rw [← sylvesterMatrix_exAppVec]
  exact lem_aA_flat vecDeg_exAppVec.le exAaH

end ExampleAa

end

end Papers.arxiv_2402_06610
