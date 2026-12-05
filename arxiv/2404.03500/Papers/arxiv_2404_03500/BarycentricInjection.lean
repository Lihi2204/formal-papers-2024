module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Combinatorics.Derangements.RefinedEulerian
public import Papers.arxiv_2404_03500.BarycentricPaths
public import Papers.arxiv_2404_03500.BonaEhrenborgPaths
public import Papers.arxiv_2404_03500.TotalPositivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total Positivity of Order 2 for Refined Eulerian Matrices and Labeled Path Injection

Formalization under standard Lean axioms of the second part of Section 3 (`main.tex` lines
656–976) and Theorem 2.3 (`\label{tp}`, lines 351–354 & 968–976) for refined Eulerian matrices
from Lili Mu and Volkmar Welker, *Total positivity and two inequalities by Athanasiadis and
Tzanaki* (`arXiv:2404.03500v1`).

## Main declarations

* Column-interval `TP_2` factorization, unconditional Theorem 2.3, and Proposition 3.6:
  - `Papers.«arxiv-2404.03500».colIntervalMatrix`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_colIntervalMatrix`
  - `Papers.«arxiv-2404.03500».helicalIntervalMatrix`
  - `Papers.«arxiv-2404.03500».helicalPrefixMatrix`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_refinedEulerianMatrix`
  - `Papers.«arxiv-2404.03500».refinedEulerianNumber_pair_ineq`
  - `Papers.«arxiv-2404.03500».exists_injective_labeledPathPair`
  - `Papers.«arxiv-2404.03500».nonempty_embedding_labeledPathPair`
* Lattice path intersection geometry, literal piecewise map `Φ`, and `d = 5` counterexample:
  - `Papers.«arxiv-2404.03500».pathCoordP`, `Papers.«arxiv-2404.03500».pathCoordQ`
  - `Papers.«arxiv-2404.03500».muWelkerLiteralPhi`
  - `Papers.«arxiv-2404.03500».muWelkerLiteralPhi_mem`
  - `Papers.«arxiv-2404.03500».not_injective_muWelkerLiteralPhi_five`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v1`):
  - Theorem 2.3 (`\label{tp}`, lines 351–354 & 968–976) ->
    `isTotallyNonnegOfOrder_two_refinedEulerianMatrix`, `refinedEulerianNumber_pair_ineq`
  - Lattice path coordinates, Figure 2 (`\label{squ}`), and piecewise map `Φ` (lines 656–918) ->
    `pathCoordP`, `pathCoordQ`, `muWelkerLiteralPhi`
  - Proposition 3.6 (`\label{prop:injection}`, lines 895–899) ->
    `exists_injective_labeledPathPair`, `nonempty_embedding_labeledPathPair`

-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2404_03500

/-! ### 1. Helical `0-1` interval factorization, Theorem 2.3, and Proposition 3.6 -/

section HelicalFactorization

/-- Column-interval `0-1` matrix of size `M × N` whose `(r, c)`-entry is `1` when
`low c ≤ r.val ≤ high c` and `0` otherwise. -/
@[expose] def colIntervalMatrix (R : Type*) [Zero R] [One R] (M N : ℕ) (low high : Fin N → ℕ) :
    Matrix (Fin M) (Fin N) R :=
  Matrix.of fun r c ↦ if low c ≤ r.val ∧ r.val ≤ high c then 1 else 0

/-- Definitional expansion of `colIntervalMatrix`. -/
theorem colIntervalMatrix_def (R : Type*) [Zero R] [One R] (M N : ℕ) (low high : Fin N → ℕ) :
    colIntervalMatrix R M N low high =
      Matrix.of fun r c ↦ if low c ≤ r.val ∧ r.val ≤ high c then 1 else 0 := rfl

/-- Entrywise evaluation of `colIntervalMatrix`. -/
@[simp, grind =]
theorem colIntervalMatrix_apply (R : Type*) [Zero R] [One R] (M N : ℕ) (low high : Fin N → ℕ)
    (r : Fin M) (c : Fin N) :
    colIntervalMatrix R M N low high r c = if low c ≤ r.val ∧ r.val ≤ high c then 1 else 0 :=
  rfl

/-- Any column-interval `0-1` matrix with monotone lower and upper endpoint sequences `low` and
`high` is totally nonnegative of order `2` (`TP_2`). -/
theorem isTotallyNonnegOfOrder_two_colIntervalMatrix {M N : ℕ} {low high : Fin N → ℕ}
    (hlow : Monotone low) (hhigh : Monotone high) :
    (colIntervalMatrix ℝ M N low high).IsTotallyNonnegOfOrder 2 := by
  rw [isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor]
  refine ⟨fun r c ↦ by simp only [colIntervalMatrix_apply]; split_ifs <;> norm_num,
    fun r₁ r₂ hr c₁ c₂ hc ↦ ?_⟩
  rw [Matrix.pairMinor_eq]
  have hrval : r₁.val < r₂.val := hr
  simp only [colIntervalMatrix_apply]
  by_cases h12 : low c₂ ≤ r₁.val ∧ r₁.val ≤ high c₂
  · by_cases h21 : low c₁ ≤ r₂.val ∧ r₂.val ≤ high c₁
    · simp [show low c₁ ≤ r₁.val ∧ r₁.val ≤ high c₁ from
          ⟨le_trans (hlow hc.le) h12.1, le_trans hrval.le h21.2⟩,
        show low c₂ ≤ r₂.val ∧ r₂.val ≤ high c₂ from
          ⟨le_trans h12.1 hrval.le, le_trans h21.2 (hhigh hc.le)⟩, h12, h21]
    · simp only [h21, ↓reduceIte, mul_zero, sub_zero]; split_ifs <;> norm_num
  · simp only [h12, ↓reduceIte, zero_mul, sub_zero]; split_ifs <;> norm_num

/-- Helical shift index `q * m + j`, where `q = c / (m + 1)` and `j = c % (m + 1)`. -/
@[expose] def helicalLow (m c : ℕ) : ℕ :=
  (c / (m + 1)) * m + (c % (m + 1))

private lemma helicalLow_le_succ (m c : ℕ) : helicalLow m c ≤ helicalLow m (c + 1) := by
  have hm : 0 < m + 1 := Nat.succ_pos m
  have hj_lt : c % (m + 1) < m + 1 := Nat.mod_lt c hm
  have hdm := Nat.div_add_mod c (m + 1)
  by_cases hj : c % (m + 1) = m
  · have hmod : (c + 1) % (m + 1) = 0 := by rw [Nat.add_mod, hj]; simp
    have hdiv : (c + 1) / (m + 1) = c / (m + 1) + 1 := by
      rw [show c + 1 = (c / (m + 1) + 1) * (m + 1) by nlinarith, Nat.mul_div_cancel _ hm]
    simp [helicalLow, hdiv, hmod, add_mul, hj]
  · have hmod : (c + 1) % (m + 1) = c % (m + 1) + 1 := by
      have h1mod : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod, h1mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (c + 1) / (m + 1) = c / (m + 1) := by
      rw [show c + 1 = (m + 1) * (c / (m + 1)) + (c % (m + 1) + 1) by omega,
        Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : c % (m + 1) + 1 < m + 1), add_zero]
    simp only [helicalLow, hdiv, hmod]; omega

private lemma helicalLow_mono (m : ℕ) : Monotone (helicalLow m) :=
  monotone_nat_of_le_succ (helicalLow_le_succ m)

/-- The `m`-th helical `0-1` column-interval factor of size
`((D - m + 1) * m) × ((D - m) * (m + 1))`, corresponding to the two-sum recurrence from `m` to
`m + 1` in the helical basis. -/
@[expose] def helicalIntervalMatrix (D m : ℕ) :
    Matrix (Fin ((D - m + 1) * m)) (Fin ((D - m) * (m + 1))) ℝ :=
  colIntervalMatrix ℝ ((D - m + 1) * m) ((D - m) * (m + 1))
    (fun c ↦ helicalLow m c.val) (fun c ↦ helicalLow m c.val + m - 1)

/-- Definitional expansion of `helicalIntervalMatrix`. -/
theorem helicalIntervalMatrix_def (D m : ℕ) :
    helicalIntervalMatrix D m =
      colIntervalMatrix ℝ ((D - m + 1) * m) ((D - m) * (m + 1))
        (fun c ↦ helicalLow m c.val) (fun c ↦ helicalLow m c.val + m - 1) := rfl

/-- Every helical `0-1` interval matrix `helicalIntervalMatrix D m` is `TP_2`. -/
theorem isTotallyNonnegOfOrder_two_helicalIntervalMatrix (D m : ℕ) :
    (helicalIntervalMatrix D m).IsTotallyNonnegOfOrder 2 :=
  isTotallyNonnegOfOrder_two_colIntervalMatrix (fun _ _ hc ↦ helicalLow_mono m hc)
    (fun _ _ hc ↦ Nat.sub_le_sub_right (Nat.add_le_add_right (helicalLow_mono m hc) m) 1)

/-- Intermediate prefix matrix `helicalPrefixMatrix D m` of size `D × ((D - m + 1) * m)` whose
`(i, q * m + k)`-entry (`0 ≤ k < m`) is `A(m, i - q, k)` when `q ≤ i` and `0` otherwise. -/
@[expose] def helicalPrefixMatrix (D m : ℕ) : Matrix (Fin D) (Fin ((D - m + 1) * m)) ℝ :=
  Matrix.of fun i r ↦
    if r.val / m ≤ i.val then (m.refinedEulerianNumber (i.val - r.val / m) (r.val % m) : ℝ) else 0

/-- Definitional expansion of `helicalPrefixMatrix`. -/
theorem helicalPrefixMatrix_def (D m : ℕ) :
    helicalPrefixMatrix D m = Matrix.of fun i r ↦
      if r.val / m ≤ i.val then (m.refinedEulerianNumber (i.val - r.val / m) (r.val % m) : ℝ)
      else 0 := rfl

/-- Entrywise evaluation of `helicalPrefixMatrix`. -/
@[simp, grind =]
theorem helicalPrefixMatrix_apply (D m : ℕ) (i : Fin D) (r : Fin ((D - m + 1) * m)) :
    helicalPrefixMatrix D m i r =
      if r.val / m ≤ i.val then (m.refinedEulerianNumber (i.val - r.val / m) (r.val % m) : ℝ)
      else 0 := rfl

private lemma isTotallyNonnegOfOrder_two_helicalPrefixMatrix_one {D : ℕ} (hD : 1 ≤ D) :
    (helicalPrefixMatrix D 1).IsTotallyNonnegOfOrder 2 := by
  have hdim : (D - 1 + 1) * 1 = D := by omega
  have heq : helicalPrefixMatrix D 1 =
      (1 : Matrix (Fin D) (Fin D) ℝ).submatrix id (Fin.cast hdim) := by
    ext i r
    simp only [helicalPrefixMatrix_apply, Nat.div_one, Nat.mod_one, Nat.refinedEulerianNumber_one,
      and_true, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
    by_cases hri : r.val ≤ i.val <;> by_cases hir : i.val = r.val
    · simp [hir]
    · simp [hri, hir, show i.val - r.val ≠ 0 by omega]
    · omega
    · simp [hri, hir]
  rw [heq]
  exact (((Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr
    Matrix.IsTotallyNonneg.one).ofOrder 2).submatrix strictMono_id fun _ _ h ↦ h

private lemma sum_Ico_shift_div_mod {m q i : ℕ} (hm : 1 ≤ m) {a b : ℕ} (ha : q * m ≤ a)
    (hb : b ≤ (q + 1) * m) :
    ∑ r ∈ Finset.Ico a b,
        (if r / m ≤ i then (m.refinedEulerianNumber (i - r / m) (r % m) : ℝ) else 0) =
      if q ≤ i then
        ∑ k ∈ Finset.Ico (a - q * m) (b - q * m), (m.refinedEulerianNumber (i - q) k : ℝ)
      else 0 := by
  have hqm : (q + 1) * m = q * m + m := by ring
  have hbij : ∑ r ∈ Finset.Ico a b,
      (if r / m ≤ i then (m.refinedEulerianNumber (i - r / m) (r % m) : ℝ) else 0) =
      ∑ k ∈ Finset.Ico (a - q * m) (b - q * m),
        if q ≤ i then (m.refinedEulerianNumber (i - q) k : ℝ) else 0 :=
    Finset.sum_bij (fun r _ ↦ r - q * m)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
      (fun k hk ↦ ⟨q * m + k, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega),
        Nat.add_sub_cancel_left (q * m) k⟩)
      (fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        have hklt : r - q * m < m := by omega
        have hr_eq : r = m * q + (r - q * m) := by
          rw [mul_comm m q, Nat.add_sub_of_le (le_trans ha hr.1)]
        have hdiv : r / m = q := by
          conv_lhs => rw [hr_eq]; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hklt, add_zero]
        have hmod : r % m = r - q * m := by
          conv_lhs => rw [hr_eq]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hklt]
        rw [hdiv, hmod])
  rw [hbij]; split_ifs <;> simp

private lemma helicalPrefixMatrix_mul_helicalIntervalMatrix {D m : ℕ} (hm : 1 ≤ m) (hmd : m < D) :
    (helicalPrefixMatrix D m * helicalIntervalMatrix D m).submatrix id
        (Fin.cast (congrArg (· * (m + 1)) (show D - (m + 1) + 1 = D - m by omega))) =
      helicalPrefixMatrix D (m + 1) := by
  have hdim : (D - (m + 1) + 1) * (m + 1) = (D - m) * (m + 1) :=
    congrArg (· * (m + 1)) (by omega)
  ext i c
  let c' : Fin ((D - m) * (m + 1)) := Fin.cast hdim c
  change (helicalPrefixMatrix D m * helicalIntervalMatrix D m) i c' =
    helicalPrefixMatrix D (m + 1) i c
  set q : ℕ := c.val / (m + 1)
  set j : ℕ := c.val % (m + 1)
  have hj_lt : j < m + 1 := Nat.mod_lt c.val (Nat.succ_pos m)
  have hq_lt : q < D - m :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq c'.isLt (mul_comm (D - m) (m + 1)))
  have hbound : q * m + j + m - 1 < (D - m + 1) * m := by
    have h1 : q * m + m ≤ (D - m) * m :=
      (by ring : q * m + m = (q + 1) * m) ▸ Nat.mul_le_mul_right m hq_lt
    have hdm1 : (D - m + 1) * m = (D - m) * m + m := by rw [add_mul, one_mul]
    have hj_le := Nat.lt_succ_iff.mp hj_lt; omega
  have hmul_eq : (helicalPrefixMatrix D m * helicalIntervalMatrix D m) i c' =
      ∑ r ∈ Finset.Ico (q * m + j) (q * m + j + m),
        (if r / m ≤ i.val then (m.refinedEulerianNumber (i.val - r / m) (r % m) : ℝ) else 0) := by
    rw [Matrix.mul_apply]
    have hite : (∑ r : Fin ((D - m + 1) * m),
        helicalPrefixMatrix D m i r * helicalIntervalMatrix D m r c') =
        ∑ r : Fin ((D - m + 1) * m),
          if q * m + j ≤ r.val ∧ r.val < q * m + j + m then
            if r.val / m ≤ i.val then (m.refinedEulerianNumber (i.val - r.val / m) (r.val % m) : ℝ)
            else 0
          else 0 := Finset.sum_congr rfl fun r _ ↦ by
      simp only [helicalIntervalMatrix, colIntervalMatrix_apply, show helicalLow m c'.val =
        q * m + j from rfl, helicalPrefixMatrix_apply]
      have hiff : (q * m + j ≤ r.val ∧ r.val ≤ q * m + j + m - 1) ↔
          (q * m + j ≤ r.val ∧ r.val < q * m + j + m) := by omega
      by_cases hr : q * m + j ≤ r.val ∧ r.val ≤ q * m + j + m - 1
      · simp [hr, hiff.mp hr]
      · simp [hr, show ¬ (q * m + j ≤ r.val ∧ r.val < q * m + j + m) from fun h ↦ hr (hiff.mpr h)]
    rw [hite, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
      if q * m + j ≤ r ∧ r < q * m + j + m then
        if r / m ≤ i.val then (m.refinedEulerianNumber (i.val - r / m) (r % m) : ℝ) else 0
      else 0), ← Finset.sum_filter]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hmul_eq]
  have hqm : (q + 1) * m = q * m + m := by ring
  have hsplit : Finset.Ico (q * m + j) (q * m + j + m) =
      Finset.Ico (q * m + j) ((q + 1) * m) ∪ Finset.Ico ((q + 1) * m) (q * m + j + m) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico (q * m + j) ((q + 1) * m))
      (Finset.Ico ((q + 1) * m) (q * m + j + m)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_Ico] at hr1 hr2; omega
  rw [hsplit, Finset.sum_union hdisj, sum_Ico_shift_div_mod hm (by omega) le_rfl,
    sum_Ico_shift_div_mod hm le_rfl (by nlinarith [Nat.lt_succ_iff.mp hj_lt]),
    show q * m + j - q * m = j by omega, show (q + 1) * m - q * m = m by omega,
    show (q + 1) * m - (q + 1) * m = 0 by omega,
    show q * m + j + m - (q + 1) * m = j by omega, Nat.Ico_zero_eq_range]
  simp only [helicalPrefixMatrix_apply]
  change (if q ≤ i.val then ∑ k ∈ Finset.Ico j m, (m.refinedEulerianNumber (i.val - q) k : ℝ)
      else 0) + (if q + 1 ≤ i.val then
        ∑ k ∈ Finset.range j, (m.refinedEulerianNumber (i.val - (q + 1)) k : ℝ) else 0) =
    if q ≤ i.val then ((m + 1).refinedEulerianNumber (i.val - q) j : ℝ) else 0
  by_cases hqi : q ≤ i.val
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqi h, ite_eq_left_iff.mpr fun h ↦ absurd hqi h]
    have hrec : ((m + 1).refinedEulerianNumber (i.val - q) j : ℝ) =
        (if 1 ≤ i.val - q then
          ∑ k ∈ Finset.range j, (m.refinedEulerianNumber (i.val - q - 1) k : ℝ)
        else 0) + ∑ k ∈ Finset.Ico j m, (m.refinedEulerianNumber (i.val - q) k : ℝ) := by
      exact_mod_cast Nat.refinedEulerianNumber_succ hm (i.val - q) hj_lt
    rw [hrec]
    by_cases hq1i : q + 1 ≤ i.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq1i h,
        ite_eq_left_iff.mpr fun h ↦ absurd (show 1 ≤ i.val - q by omega) h,
        show i.val - (q + 1) = i.val - q - 1 by omega, add_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq1i,
        ite_eq_right_iff.mpr fun h ↦ absurd h (show ¬ 1 ≤ i.val - q by omega)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqi,
      ite_eq_right_iff.mpr fun h ↦ absurd h (show ¬ q + 1 ≤ i.val by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h hqi, add_zero]

/-- All intermediate helical prefix matrices `helicalPrefixMatrix D m` (`1 ≤ m ≤ D`) are `TP_2`. -/
theorem isTotallyNonnegOfOrder_two_helicalPrefixMatrix {D m : ℕ} (hm : 1 ≤ m) (hmD : m ≤ D) :
    (helicalPrefixMatrix D m).IsTotallyNonnegOfOrder 2 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact isTotallyNonnegOfOrder_two_helicalPrefixMatrix_one (by omega)
    · have hsub := (isTotallyNonnegOfOrder_two_mul (ih (by omega) (by omega))
        (isTotallyNonnegOfOrder_two_helicalIntervalMatrix D k)).submatrix strictMono_id
        (show StrictMono (Fin.cast (congrArg (· * (k + 1))
          (show D - (k + 1) + 1 = D - k by omega))) from fun _ _ h ↦ h)
      rwa [helicalPrefixMatrix_mul_helicalIntervalMatrix (by omega) (by omega)] at hsub

/-- Total nonnegativity of order `2` (`TP_2`) of the refined Eulerian matrix
`Nat.refinedEulerianMatrix ℝ d` for every `d : ℕ`, proved unconditionally via the helical `0-1`
interval factorization. -/
theorem isTotallyNonnegOfOrder_two_refinedEulerianMatrix (d : ℕ) :
    (Nat.refinedEulerianMatrix ℝ d).IsTotallyNonnegOfOrder 2 := by
  rcases d with _ | m
  · exact ((Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr
      (Nat.isTotallyNonneg_refinedEulerianMatrix_zero ℝ)).ofOrder 2
  · have hpref := isTotallyNonnegOfOrder_two_helicalPrefixMatrix (D := m + 1) (m := m + 1)
      (Nat.succ_pos m) le_rfl
    have heq : Nat.refinedEulerianMatrix ℝ (m + 1) =
        (helicalPrefixMatrix (m + 1) (m + 1)).submatrix id
          (Fin.cast (by rw [Nat.sub_self, zero_add, one_mul])) := by
      ext i j
      simp only [Nat.refinedEulerianMatrix_apply, Matrix.submatrix_apply, id_eq,
        helicalPrefixMatrix_apply, Fin.val_cast]
      rw [Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le i.val) h, Nat.sub_zero]
    rw [heq]; exact hpref.submatrix strictMono_id fun _ _ h ↦ h

/-- Consecutive `2 × 2` minor inequality for refined Eulerian numbers:
`A(d, i, j + 1) * A(d, i + 1, j) ≤ A(d, i, j) * A(d, i + 1, j + 1)` holds for all `d, i, j : ℕ`.
-/
theorem refinedEulerianNumber_pair_ineq (d i j : ℕ) :
    d.refinedEulerianNumber i (j + 1) * d.refinedEulerianNumber (i + 1) j ≤
      d.refinedEulerianNumber i j * d.refinedEulerianNumber (i + 1) (j + 1) := by
  by_cases hi : i + 1 < d
  · by_cases hj : j + 1 < d
    · have hminor := (isTotallyNonnegOfOrder_two_refinedEulerianMatrix d).pairMinor_nonneg le_rfl
        (show (⟨i, by omega⟩ : Fin d) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
        (show (⟨j, by omega⟩ : Fin d) < ⟨j + 1, hj⟩ by change j < j + 1; omega)
      simp only [Nat.refinedEulerianMatrix_apply] at hminor; exact_mod_cast hminor
    · rw [Nat.refinedEulerianNumber_eq_zero_of_le_right (j := j + 1) (by omega), zero_mul]
      exact Nat.zero_le _
  · rw [Nat.refinedEulerianNumber_eq_zero_of_le_left (i := i + 1) (by omega), mul_zero]
    exact Nat.zero_le _

/-- For all `d, i, j : ℕ`, there exists an injection from
`labeledPathSet d i (j + 1) × labeledPathSet d (i + 1) j` into
`labeledPathSet d i j × labeledPathSet d (i + 1) (j + 1)`. -/
theorem exists_injective_labeledPathPair (d i j : ℕ) :
    ∃ Φ : ↥(labeledPathSet d i (j + 1)) × ↥(labeledPathSet d (i + 1) j) →
        ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)),
      Function.Injective Φ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_coe, card_labeledPathSet]
    exact refinedEulerianNumber_pair_ineq d i j :
    Fintype.card (↥(labeledPathSet d i (j + 1)) × ↥(labeledPathSet d (i + 1) j)) ≤
      Fintype.card (↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1))))
  exact ⟨e, e.injective⟩

/-- Nonemptiness of embeddings from `labeledPathSet d i (j + 1) × labeledPathSet d (i + 1) j` into
`labeledPathSet d i j × labeledPathSet d (i + 1) (j + 1)`. -/
theorem nonempty_embedding_labeledPathPair (d i j : ℕ) :
    Nonempty ((↥(labeledPathSet d i (j + 1)) × ↥(labeledPathSet d (i + 1) j)) ↪
      (↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)))) :=
  let ⟨Φ, hΦ⟩ := exists_injective_labeledPathPair d i j; ⟨⟨Φ, hΦ⟩⟩

end HelicalFactorization

/-! ### 2. Lattice path intersection geometry and literal piecewise map `Φ` -/

section LatticePathGeometry

/-- Number of north (`N`) steps among the first `k` steps (`0 ≤ r < k`) of `P : LabeledPath d`.
-/
@[expose] def prefixNorthCount {d : ℕ} (P : LabeledPath d) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin d ↦ r.val < k ∧ P.dir r = StepDir.north).card

/-- Definitional expansion of `prefixNorthCount`. -/
theorem prefixNorthCount_def {d : ℕ} (P : LabeledPath d) (k : ℕ) :
    prefixNorthCount P k =
      (Finset.univ.filter fun r : Fin d ↦ r.val < k ∧ P.dir r = StepDir.north).card := rfl

@[simp, grind =]
theorem prefixNorthCount_zero {d : ℕ} (P : LabeledPath d) : prefixNorthCount P 0 = 0 := by
  simp [prefixNorthCount_def]

@[simp, grind =]
theorem prefixNorthCount_full {d : ℕ} (P : LabeledPath d) :
    prefixNorthCount P d = P.northCount := by
  rw [prefixNorthCount_def, LabeledPath.northCount_def]; congr 1; ext r; simp

private lemma prefixNorthCount_succ {d : ℕ} (P : LabeledPath d) {k : ℕ} (hk : k < d) :
    prefixNorthCount P (k + 1) =
      prefixNorthCount P k + if P.dir ⟨k, hk⟩ = StepDir.north then 1 else 0 := by
  rw [prefixNorthCount_def, prefixNorthCount_def]; split_ifs with hN
  · rw [show (Finset.univ.filter fun r : Fin d ↦ r.val < k + 1 ∧ P.dir r = StepDir.north) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun r : Fin d ↦ r.val < k ∧ P.dir r = StepDir.north)
      from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ if h : r.val = k then Or.inl h else Or.inr ⟨by omega, h2⟩,
          fun h ↦ h.elim (fun h ↦ ⟨by omega, (Fin.ext h : r = ⟨k, hk⟩) ▸ hN⟩)
            fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩,
      Finset.card_insert_of_notMem (by simp)]
  · rw [show (Finset.univ.filter fun r : Fin d ↦ r.val < k + 1 ∧ P.dir r = StepDir.north) =
        Finset.univ.filter fun r : Fin d ↦ r.val < k ∧ P.dir r = StepDir.north from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by_contra fun hge ↦
          hN ((Fin.ext (show r.val = k by omega) : r = ⟨k, hk⟩) ▸ h2), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩, add_zero]

private def suffixNorthCount {d : ℕ} (P : LabeledPath d) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin d ↦ k ≤ r.val ∧ P.dir r = StepDir.north).card

private lemma prefixNorthCount_add_suffixNorthCount {d : ℕ} (P : LabeledPath d) (k : ℕ) :
    prefixNorthCount P k + suffixNorthCount P k = P.northCount := by
  rw [prefixNorthCount_def, suffixNorthCount, LabeledPath.northCount_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Fin d ↦ r.val < k ∧ P.dir r = StepDir.north)
      (Finset.univ.filter fun r : Fin d ↦ k ≤ r.val ∧ P.dir r = StepDir.north) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_filter] at hr1 hr2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.lt_or_ge r.val k with hr | hr <;> simp [hr, Nat.not_le.mpr, Nat.not_lt.mpr]

/-- Lattice point reached by path `P : LabeledPath d` after `k` steps (`k ≤ d`) when starting at
`(-1, 1)` with `E = (1, 0)` and `N = (0, 1)`. -/
@[expose] def pathCoordP {d : ℕ} (P : LabeledPath d) (k : ℕ) (_hk : k ≤ d) : ℤ × ℤ :=
  (-1 + ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k),
      if P.dir r = StepDir.east then (1 : ℤ) else 0,
   1 + ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k),
      if P.dir r = StepDir.north then (1 : ℤ) else 0)

/-- Lattice point reached by path `Q : LabeledPath d` after `k` steps (`k ≤ d`) when starting at
`(0, 0)` with `E = (1, 0)` and `N = (0, 1)`. -/
@[expose] def pathCoordQ {d : ℕ} (Q : LabeledPath d) (k : ℕ) (_hk : k ≤ d) : ℤ × ℤ :=
  (∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k),
      if Q.dir r = StepDir.east then (1 : ℤ) else 0,
   ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k),
      if Q.dir r = StepDir.north then (1 : ℤ) else 0)

private lemma sum_east_add_sum_north {d k : ℕ} (P : LabeledPath d) (hk : k ≤ d) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k),
        if P.dir r = StepDir.east then (1 : ℤ) else 0) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k),
        if P.dir r = StepDir.north then (1 : ℤ) else 0) = (k : ℤ) := by
  have hcard : (Finset.univ.filter fun r : Fin d ↦ r.val < k).card = k := by
    conv_rhs => rw [← Finset.card_range k]
    exact Finset.card_bij (fun r _ ↦ r.val)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦
        ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun r _ ↦ by cases P.dir r <;> simp :
      ∀ r ∈ _, _ = (1 : ℤ)), Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

private lemma sum_north_eq_prefixNorthCount {d k : ℕ} (P : LabeledPath d) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k),
        if P.dir r = StepDir.north then (1 : ℤ) else 0) = (prefixNorthCount P k : ℤ) := by
  rw [prefixNorthCount_def, Finset.sum_boole]; congr 2; ext r; simp [Finset.mem_filter]

/-- Closed-form coordinates of `pathCoordP` in terms of `prefixNorthCount`. -/
theorem pathCoordP_eq {d : ℕ} (P : LabeledPath d) {k : ℕ} (hk : k ≤ d) :
    pathCoordP P k hk =
      (-1 + (k : ℤ) - (prefixNorthCount P k : ℤ), 1 + (prefixNorthCount P k : ℤ)) := by
  rw [pathCoordP]; have := sum_east_add_sum_north P hk
  have := sum_north_eq_prefixNorthCount (k := k) P; ext <;> dsimp only <;> omega

/-- Closed-form coordinates of `pathCoordQ` in terms of `prefixNorthCount`. -/
theorem pathCoordQ_eq {d : ℕ} (Q : LabeledPath d) {k : ℕ} (hk : k ≤ d) :
    pathCoordQ Q k hk = ((k : ℤ) - (prefixNorthCount Q k : ℤ), (prefixNorthCount Q k : ℤ)) := by
  rw [pathCoordQ]; have := sum_east_add_sum_north Q hk
  have := sum_north_eq_prefixNorthCount (k := k) Q; ext <;> dsimp only <;> omega

/-- Intersection criterion: `P` and `Q` meet at the same lattice point after `k` steps iff `Q`
has taken exactly one more north step than `P`. -/
theorem pathCoordP_eq_pathCoordQ_iff {d : ℕ} (P Q : LabeledPath d) {k : ℕ} (hk : k ≤ d) :
    pathCoordP P k hk = pathCoordQ Q k hk ↔
      prefixNorthCount P k + 1 = prefixNorthCount Q k := by
  rw [pathCoordP_eq, pathCoordQ_eq, Prod.ext_iff]; dsimp only; omega

/-- Endpoint coordinates for `P ∈ labeledPathSet d i (j + 1)` and `Q ∈ labeledPathSet d (i + 1) j`:
both paths arrive at `((d : ℤ) - i - 1, i + 1)` after `d` steps. -/
theorem pathCoordP_end_eq_pathCoordQ_end {d i j : ℕ}
    {P Q : LabeledPath d} (hP : P ∈ labeledPathSet d i (j + 1))
    (hQ : Q ∈ labeledPathSet d (i + 1) j) :
    pathCoordP P d le_rfl = ((d : ℤ) - (i : ℤ) - 1, (i : ℤ) + 1) ∧
      pathCoordQ Q d le_rfl = ((d : ℤ) - (i : ℤ) - 1, (i : ℤ) + 1) := by
  obtain ⟨hnP, _⟩ := mem_labeledPathSet_iff.mp hP
  obtain ⟨hnQ, _⟩ := mem_labeledPathSet_iff.mp hQ
  rw [pathCoordP_eq, pathCoordQ_eq, prefixNorthCount_full, prefixNorthCount_full, hnP, hnQ]
  push_cast; constructor <;> ext <;> dsimp only <;> omega

/-- At any minimal intersection `k > m₀` starting from a prefix index `m₀` with
`prefixNorthCount Q m₀ ≤ prefixNorthCount P m₀`, `P` must arrive via `east` and `Q` via `north`. -/
theorem dir_at_minimal_intersection {d : ℕ} (P Q : LabeledPath d) {m₀ k : ℕ}
    (hm₀k : m₀ < k) (hkd : k ≤ d)
    (hm₀ : prefixNorthCount Q m₀ ≤ prefixNorthCount P m₀)
    (hmin : ∀ m, m₀ < m → m < k → prefixNorthCount P m + 1 ≠ prefixNorthCount Q m)
    (hint : prefixNorthCount P k + 1 = prefixNorthCount Q k) :
    P.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k - 1, by omega⟩ = StepDir.north := by
  have hle : ∀ m, m₀ ≤ m → m < k → prefixNorthCount Q m ≤ prefixNorthCount P m := by
    intro m hm₁ hm₂; induction m with
    | zero =>
      obtain rfl : m₀ = 0 := by omega
      exact hm₀
    | succ m ih =>
      by_cases hmeq : m₀ = m + 1
      · subst hmeq; exact hm₀
      · have ih' := ih (by omega) (by omega)
        have hP := prefixNorthCount_succ P (show m < d by omega)
        have hQ := prefixNorthCount_succ Q (show m < d by omega)
        have hne := hmin (m + 1) (by omega) hm₂
        split_ifs at hP hQ <;> omega
  have hk1d : k - 1 < d := by omega
  have hle_prev := hle (k - 1) (by omega) (by omega)
  have hP := prefixNorthCount_succ P hk1d
  have hQ := prefixNorthCount_succ Q hk1d
  rw [show k - 1 + 1 = k by omega] at hP hQ
  cases hPd : P.dir ⟨k - 1, hk1d⟩ <;> cases hQd : Q.dir ⟨k - 1, hk1d⟩
  · exfalso; simp_all only [reduceCtorEq, ↓reduceIte, add_zero]; omega
  · exact ⟨rfl, rfl⟩
  · exfalso; simp_all only [reduceCtorEq, ↓reduceIte, add_zero]; omega
  · exfalso; simp_all only [↓reduceIte]; omega

private def firstIntersectFrom {d : ℕ} (P Q : LabeledPath d) (m : ℕ) : ℕ :=
  if hm : m ≤ d then
    if prefixNorthCount P m + 1 = prefixNorthCount Q m then m else firstIntersectFrom P Q (m + 1)
  else d
termination_by d + 1 - m

private lemma firstIntersectFrom_spec {d : ℕ} (P Q : LabeledPath d) {m₀ : ℕ}
    (hm₀d : m₀ ≤ d) (hend : prefixNorthCount P d + 1 = prefixNorthCount Q d) :
    let k := firstIntersectFrom P Q m₀
    m₀ ≤ k ∧ k ≤ d ∧ prefixNorthCount P k + 1 = prefixNorthCount Q k ∧
      ∀ m, m₀ ≤ m → m < k → prefixNorthCount P m + 1 ≠ prefixNorthCount Q m := by
  rw [firstIntersectFrom, dite_eq_left hm₀d]
  by_cases hhit : prefixNorthCount P m₀ + 1 = prefixNorthCount Q m₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hhit h]
    exact ⟨le_rfl, hm₀d, hhit, fun _ _ _ ↦ by omega⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhit]
    have ih := firstIntersectFrom_spec P Q
      (by by_contra hgt; exact hhit ((show m₀ = d by omega) ▸ hend) : m₀ + 1 ≤ d) hend
    exact ⟨by omega, ih.2.1, ih.2.2.1, fun m hm1' hm2' ↦
      if hmeq : m = m₀ then hmeq ▸ hhit else ih.2.2.2 m (by omega) hm2'⟩
termination_by d + 1 - m₀

private def maximalCommonDirIndex {d : ℕ} (P Q : LabeledPath d) (m : ℕ) (_hm : m < d) : ℕ :=
  if hm1 : m + 1 < d then
    if P.dir ⟨m + 1, hm1⟩ = Q.dir ⟨m + 1, hm1⟩ then maximalCommonDirIndex P Q (m + 1) hm1 else m
  else m
termination_by d - m

private lemma maximalCommonDirIndex_spec {d : ℕ} (P Q : LabeledPath d) {m : ℕ} (hm : m < d)
    (hdir_m : P.dir ⟨m, hm⟩ = Q.dir ⟨m, hm⟩) :
    let t := maximalCommonDirIndex P Q m hm
    m ≤ t ∧ t < d ∧
      (∀ r (hr : r < d), m ≤ r → r ≤ t → P.dir ⟨r, hr⟩ = Q.dir ⟨r, hr⟩) ∧
      (∀ (ht1 : t + 1 < d), P.dir ⟨t + 1, ht1⟩ ≠ Q.dir ⟨t + 1, ht1⟩) := by
  rw [maximalCommonDirIndex]; by_cases hm1 : m + 1 < d
  · rw [dite_eq_left hm1]; by_cases heq : P.dir ⟨m + 1, hm1⟩ = Q.dir ⟨m + 1, hm1⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      have ih := maximalCommonDirIndex_spec P Q hm1 heq
      exact ⟨by omega, ih.2.1, fun r hr hmr hrt ↦
        if hrm : r = m then (Fin.ext hrm : (⟨r, hr⟩ : Fin d) = ⟨m, hm⟩) ▸ hdir_m
        else ih.2.2.1 r hr (by omega) hrt, ih.2.2.2⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      exact ⟨le_rfl, hm, fun r hr _ _ ↦
        (Fin.ext (show r = m by omega) : (⟨r, hr⟩ : Fin d) = ⟨m, hm⟩) ▸ hdir_m, fun _ ↦ heq⟩
  · rw [dite_eq_right hm1]
    exact ⟨le_rfl, hm, fun r hr _ _ ↦
      (Fin.ext (show r = m by omega) : (⟨r, hr⟩ : Fin d) = ⟨m, hm⟩) ▸ hdir_m,
      fun ht1 ↦ absurd ht1 hm1⟩
termination_by d - m

private instance instDecidableHasSwapCond {d : ℕ} (P Q : LabeledPath d) (r : ℕ)
    (hr : r + 1 < d) : Decidable (HasSwapCond P Q r hr) :=
  let rl : Fin d := ⟨r, Nat.lt_of_succ_lt hr⟩; let r1 : Fin d := ⟨r + 1, hr⟩
  decidable_of_iff'
    ((P.dir rl = StepDir.north ∧ P.dir r1 = StepDir.north ∧ Q.dir rl = StepDir.north ∧
        Q.dir r1 = StepDir.north ∧ Q.label r1 ≤ P.label rl ∧ P.label r1 ≤ Q.label rl) ∨
      (P.dir rl = StepDir.east ∧ P.dir r1 = StepDir.east ∧ Q.dir rl = StepDir.east ∧
        Q.dir r1 = StepDir.east ∧ Q.label r1 ≤ P.label rl ∧ P.label r1 ≤ Q.label rl) ∨
      (((P.dir rl = StepDir.north ∧ P.dir r1 = StepDir.east ∧ Q.dir rl = StepDir.north ∧
          Q.dir r1 = StepDir.east) ∨
        (P.dir rl = StepDir.east ∧ P.dir r1 = StepDir.north ∧ Q.dir rl = StepDir.east ∧
          Q.dir r1 = StepDir.north)) ∧
        P.label rl + Q.label r1 ≤ r + 2 ∧ Q.label rl + P.label r1 ≤ r + 2)) Iff.rfl

private lemma hasSwapCond_symm {d : ℕ} {P Q : LabeledPath d} {r : ℕ} {hr : r + 1 < d}
    (h : HasSwapCond P Q r hr) : HasSwapCond Q P r hr := by
  rcases h with hA | hB | hC
  · exact Or.inl ⟨hA.2.2.1, hA.2.2.2.1, hA.1, hA.2.1, hA.2.2.2.2.2, hA.2.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨hB.2.2.1, hB.2.2.2.1, hB.1, hB.2.1, hB.2.2.2.2.2, hB.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨hC.1.elim (fun x ↦ Or.inl ⟨x.2.2.1, x.2.2.2, x.1, x.2.1⟩)
      fun x ↦ Or.inr ⟨x.2.2.1, x.2.2.2, x.1, x.2.1⟩, hC.2.2, hC.2.1⟩)

private lemma prefixNorthCount_eq_add_one_of_dir_eq {d : ℕ} (P Q : LabeledPath d)
    {s t : ℕ} (hs : s ≤ t) (ht : t < d)
    (hinit : prefixNorthCount P s + 1 = prefixNorthCount Q s)
    (hdir : ∀ r (hr : r < d), s ≤ r → r ≤ t → P.dir ⟨r, hr⟩ = Q.dir ⟨r, hr⟩) :
    prefixNorthCount P (t + 1) + 1 = prefixNorthCount Q (t + 1) := by
  have hind : ∀ k, s + k ≤ t →
      prefixNorthCount P (s + k + 1) + 1 = prefixNorthCount Q (s + k + 1) := fun k ↦ by
    induction k with
    | zero =>
      intro hst; have hsd : s < d := by omega
      rw [add_zero, prefixNorthCount_succ P hsd, prefixNorthCount_succ Q hsd, hdir s hsd le_rfl hst]
      omega
    | succ k ih =>
      intro hskt; have ih' := ih (by omega); have hkd : s + k + 1 < d := by omega
      rw [show s + (k + 1) + 1 = s + k + 1 + 1 by omega, prefixNorthCount_succ P hkd,
        prefixNorthCount_succ Q hkd, hdir (s + k + 1) hkd (by omega) hskt]; omega
  simpa [show s + (t - s) = t by omega] using hind (t - s) (by omega)

private def relabelLast {d : ℕ} (P : LabeledPath d) (hd : 2 ≤ d)
    (hlast : 2 ≤ P.label ⟨d - 1, by omega⟩) : LabeledPath d where
  dir := P.dir
  label r := if r.val + 1 = d then P.label r - 1 else P.label r
  pos_label r := by
    split_ifs with hr
    · rw [show r = ⟨d - 1, by omega⟩ from Fin.ext (show r.val = d - 1 by omega)]; omega
    · exact P.pos_label r
  l1 h0 := by rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega)]; exact P.l1 h0
  l2 r hr hdir := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (show r.val + 1 ≠ d by omega)]
    split_ifs <;> [exact le_trans (Nat.sub_le _ 1) (P.l2 r hr hdir); exact P.l2 r hr hdir]
  l3 r hr hdir := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (show r.val + 1 ≠ d by omega)]
    split_ifs <;>
      [exact le_trans (Nat.add_le_add_left (Nat.sub_le _ 1) _) (P.l3 r hr hdir);
       exact P.l3 r hr hdir]

private def swapAfterWithLabel {d : ℕ} (P Q : LabeledPath d) (r : Fin d)
    (hr0 : 0 < r.val) (hr : r.val + 1 < d) (u' : ℕ) (hu1 : 1 ≤ u') (hule : u' ≤ P.label r)
    (hl2_at : P.dir r = Q.dir ⟨r.val + 1, hr⟩ → Q.label ⟨r.val + 1, hr⟩ ≤ u')
    (hl3_at : P.dir r ≠ Q.dir ⟨r.val + 1, hr⟩ → u' + Q.label ⟨r.val + 1, hr⟩ ≤ r.val + 2) :
    LabeledPath d where
  dir k := if k.val ≤ r.val then P.dir k else Q.dir k
  label k := if k.val < r.val then P.label k else if k.val = r.val then u' else Q.label k
  pos_label k := by split_ifs <;> first | exact P.pos_label k | exact hu1 | exact Q.pos_label k
  l1 h0 := by
    dsimp only; rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; exact P.l1 h0
  l2 k hk hdir := by
    dsimp only at hdir ⊢
    by_cases hkr : k.val + 1 < r.val
    · split_ifs at hdir ⊢ <;> first | (exfalso; omega) | exact P.l2 k hk hdir
    · by_cases hkeq1 : k.val + 1 = r.val
      · split_ifs at hdir ⊢ <;> first | (exfalso; omega) |
          exact le_trans hule ((Fin.ext hkeq1 : (⟨k.val + 1, hk⟩ : Fin d) = r) ▸ P.l2 k hk hdir)
      · by_cases hkeq : k.val = r.val
        · have hk1_fin : (⟨k.val + 1, hk⟩ : Fin d) = ⟨r.val + 1, hr⟩ := Fin.ext (by dsimp; omega)
          split_ifs at hdir ⊢ <;> try (exfalso; omega)
          rw [hk1_fin] at hdir ⊢; exact hl2_at (Fin.ext hkeq ▸ hdir)
        · split_ifs at hdir ⊢ <;> first | (exfalso; omega) | exact Q.l2 k hk hdir
  l3 k hk hdir := by
    dsimp only at hdir ⊢
    by_cases hkr : k.val + 1 < r.val
    · split_ifs at hdir ⊢ <;> first | (exfalso; omega) | exact P.l3 k hk hdir
    · by_cases hkeq1 : k.val + 1 = r.val
      · split_ifs at hdir ⊢ <;> first | (exfalso; omega) |
          exact le_trans (Nat.add_le_add_left hule _)
            ((Fin.ext hkeq1 : (⟨k.val + 1, hk⟩ : Fin d) = r) ▸ P.l3 k hk hdir)
      · by_cases hkeq : k.val = r.val
        · have hk1_fin : (⟨k.val + 1, hk⟩ : Fin d) = ⟨r.val + 1, hr⟩ := Fin.ext (by dsimp; omega)
          split_ifs at hdir ⊢ <;> try (exfalso; omega)
          rw [hk1_fin] at hdir ⊢; have := hl3_at (Fin.ext hkeq ▸ hdir); omega
        · split_ifs at hdir ⊢ <;> first | (exfalso; omega) | exact Q.l3 k hk hdir

private lemma swapAfterWithLabel_mem {d i j : ℕ} {P Q : LabeledPath d}
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {r : Fin d} (hr0 : 0 < r.val) (hr : r.val + 1 < d)
    (hint : prefixNorthCount P (r.val + 1) + 1 = prefixNorthCount Q (r.val + 1))
    {u' v' : ℕ} (hu1 : 1 ≤ u') (hule : u' ≤ P.label r) (hv1 : 1 ≤ v') (hvle : v' ≤ Q.label r)
    (hPl2 : P.dir r = Q.dir ⟨r.val + 1, hr⟩ → Q.label ⟨r.val + 1, hr⟩ ≤ u')
    (hPl3 : P.dir r ≠ Q.dir ⟨r.val + 1, hr⟩ → u' + Q.label ⟨r.val + 1, hr⟩ ≤ r.val + 2)
    (hQl2 : Q.dir r = P.dir ⟨r.val + 1, hr⟩ → P.label ⟨r.val + 1, hr⟩ ≤ v')
    (hQl3 : Q.dir r ≠ P.dir ⟨r.val + 1, hr⟩ → v' + P.label ⟨r.val + 1, hr⟩ ≤ r.val + 2) :
    swapAfterWithLabel P Q r hr0 hr u' hu1 hule hPl2 hPl3 ∈ labeledPathSet d i j ∧
      swapAfterWithLabel Q P r hr0 hr v' hv1 hvle hQl2 hQl3 ∈ labeledPathSet d (i + 1) (j + 1) := by
  obtain ⟨hnP, hd0, hPlbl⟩ := mem_labeledPathSet_iff.mp hP
  obtain ⟨hnQ, _, hQlbl⟩ := mem_labeledPathSet_iff.mp hQ
  have hnorth_eq : ∀ (A B : LabeledPath d) (w' : ℕ) (hw1 : 1 ≤ w') (hwle : w' ≤ A.label r)
      (hAl2 : A.dir r = B.dir ⟨r.val + 1, hr⟩ → B.label ⟨r.val + 1, hr⟩ ≤ w')
      (hAl3 : A.dir r ≠ B.dir ⟨r.val + 1, hr⟩ → w' + B.label ⟨r.val + 1, hr⟩ ≤ r.val + 2),
      (swapAfterWithLabel A B r hr0 hr w' hw1 hwle hAl2 hAl3).northCount =
        prefixNorthCount A (r.val + 1) + suffixNorthCount B (r.val + 1) := by
    intro A B w' hw1 hwle hAl2 hAl3
    rw [LabeledPath.northCount_def, prefixNorthCount_def, suffixNorthCount]
    have hdisj : Disjoint
        (Finset.univ.filter fun s : Fin d ↦ s.val < r.val + 1 ∧ A.dir s = StepDir.north)
        (Finset.univ.filter fun s : Fin d ↦ r.val + 1 ≤ s.val ∧ B.dir s = StepDir.north) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2; rw [Finset.mem_filter] at hs1 hs2; omega
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    dsimp only [swapAfterWithLabel]
    by_cases hs : s.val ≤ r.val <;> simp only [hs, ↓reduceIte]
    · exact ⟨fun hN ↦ Or.inl ⟨by omega, hN⟩, fun h ↦ h.elim (fun x ↦ x.2) (fun _ ↦ by omega)⟩
    · exact ⟨fun hN ↦ Or.inr ⟨by omega, hN⟩, fun h ↦ h.elim (fun _ ↦ by omega) (fun x ↦ x.2)⟩
  have hlbl_eq : ∀ (A B : LabeledPath d) (w' : ℕ) (hw1 : 1 ≤ w') (hwle : w' ≤ A.label r)
      (hAl2 : A.dir r = B.dir ⟨r.val + 1, hr⟩ → B.label ⟨r.val + 1, hr⟩ ≤ w')
      (hAl3 : A.dir r ≠ B.dir ⟨r.val + 1, hr⟩ → w' + B.label ⟨r.val + 1, hr⟩ ≤ r.val + 2),
      (swapAfterWithLabel A B r hr0 hr w' hw1 hwle hAl2 hAl3).dir
          ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = B.dir ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ ∧
        (swapAfterWithLabel A B r hr0 hr w' hw1 hwle hAl2 hAl3).label
          ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = B.label ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := by
    intro A B w' hw1 hwle hAl2 hAl3
    refine ⟨ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega), ?_⟩
    change (if _ then _ else if _ then _ else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)]
  have hP'e := hlbl_eq P Q u' hu1 hule hPl2 hPl3; have hQ'e := hlbl_eq Q P v' hv1 hvle hQl2 hQl3
  have hQs := prefixNorthCount_add_suffixNorthCount Q (r.val + 1)
  have hPs := prefixNorthCount_add_suffixNorthCount P (r.val + 1)
  exact ⟨(mem_labeledPathSet_iff).mpr ⟨by rw [hnorth_eq P Q u' hu1 hule hPl2 hPl3]; omega, hd0,
      by rw [hP'e.1, hP'e.2]; exact hQlbl⟩,
    (mem_labeledPathSet_iff).mpr ⟨by rw [hnorth_eq Q P v' hv1 hvle hQl2 hQl3]; omega, hd0,
      by rw [hQ'e.1, hQ'e.2]; exact hPlbl⟩⟩

private lemma swapTail_mem {d i j : ℕ} {P Q : LabeledPath d}
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {r : ℕ} (hr : r + 1 < d) (hr0 : 0 < r)
    (hint : prefixNorthCount P (r + 1) + 1 = prefixNorthCount Q (r + 1))
    (hswap : HasSwapCond P Q r hr) :
    P.swapTail Q r hr hswap ∈ labeledPathSet d i j ∧
      Q.swapTail P r hr (hasSwapCond_symm hswap) ∈ labeledPathSet d (i + 1) (j + 1) := by
  have hrlt : r < d := Nat.lt_of_succ_lt hr
  have hPl2 : P.dir ⟨r, hrlt⟩ = Q.dir ⟨r + 1, hr⟩ → Q.label ⟨r + 1, hr⟩ ≤ P.label ⟨r, hrlt⟩ :=
    fun h ↦ hswap.elim (fun hA ↦ hA.2.2.2.2.1) fun hBC ↦ hBC.elim (fun hB ↦ hB.2.2.2.2.1)
      fun hC ↦ hC.1.elim (fun x ↦ absurd (x.1.symm.trans (h.trans x.2.2.2)) (by decide))
        fun x ↦ absurd (x.1.symm.trans (h.trans x.2.2.2)) (by decide)
  have hPl3 : P.dir ⟨r, hrlt⟩ ≠ Q.dir ⟨r + 1, hr⟩ →
      P.label ⟨r, hrlt⟩ + Q.label ⟨r + 1, hr⟩ ≤ r + 2 := fun hne ↦
    hswap.elim (fun hA ↦ absurd (hA.1.trans hA.2.2.2.1.symm) hne)
      fun hBC ↦ hBC.elim (fun hB ↦ absurd (hB.1.trans hB.2.2.2.1.symm) hne) fun hC ↦ hC.2.1
  have hQl2 : Q.dir ⟨r, hrlt⟩ = P.dir ⟨r + 1, hr⟩ → P.label ⟨r + 1, hr⟩ ≤ Q.label ⟨r, hrlt⟩ :=
    fun h ↦ hswap.elim (fun hA ↦ hA.2.2.2.2.2) fun hBC ↦ hBC.elim (fun hB ↦ hB.2.2.2.2.2)
      fun hC ↦ hC.1.elim (fun x ↦ absurd (x.2.2.1.symm.trans (h.trans x.2.1)) (by decide))
        fun x ↦ absurd (x.2.2.1.symm.trans (h.trans x.2.1)) (by decide)
  have hQl3 : Q.dir ⟨r, hrlt⟩ ≠ P.dir ⟨r + 1, hr⟩ →
      Q.label ⟨r, hrlt⟩ + P.label ⟨r + 1, hr⟩ ≤ r + 2 := fun hne ↦
    hswap.elim (fun hA ↦ absurd (hA.2.2.1.trans hA.2.1.symm) hne)
      fun hBC ↦ hBC.elim (fun hB ↦ absurd (hB.2.2.1.trans hB.2.1.symm) hne) fun hC ↦ hC.2.2
  have hmem := swapAfterWithLabel_mem hP hQ (r := ⟨r, hrlt⟩) hr0 hr hint
    (P.pos_label _) le_rfl (Q.pos_label _) le_rfl hPl2 hPl3 hQl2 hQl3
  rw [show P.swapTail Q r hr hswap = swapAfterWithLabel P Q ⟨r, hrlt⟩ hr0 hr (P.label ⟨r, hrlt⟩)
        (P.pos_label _) le_rfl hPl2 hPl3 from by
        ext s; · rfl
        · change (if s.val ≤ r then P.label s else Q.label s) =
            if s.val < r then P.label s else if s.val = r then P.label ⟨r, hrlt⟩ else Q.label s
          split_ifs <;>
            first | rfl | (exfalso; omega) | exact congrArg P.label (Fin.ext (by omega)),
    show Q.swapTail P r hr (hasSwapCond_symm hswap) = swapAfterWithLabel Q P ⟨r, hrlt⟩ hr0 hr
        (Q.label ⟨r, hrlt⟩) (Q.pos_label _) le_rfl hQl2 hQl3 from by
        ext s; · rfl
        · change (if s.val ≤ r then Q.label s else P.label s) =
            if s.val < r then Q.label s else if s.val = r then Q.label ⟨r, hrlt⟩ else P.label s
          split_ifs <;>
            first | rfl | (exfalso; omega) | exact congrArg Q.label (Fin.ext (by omega))]
  exact hmem

private lemma dir_zero_east_impossible {d : ℕ} (Q : LabeledPath d) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (hQ : Q.dir ⟨k - 1, by omega⟩ = StepDir.north) : 2 ≤ k := by
  by_contra hlt; obtain rfl : k = 1 := by omega
  have hl1 := (Q.l1 (by omega)).1
  rw [show (⟨1 - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ from rfl, hl1] at hQ; cases hQ

private lemma not_final_parallel_lt {d i j : ℕ} {P Q : LabeledPath d}
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j) {k : ℕ}
    (hkd : k + 1 = d)
    (hcond : (P.dir ⟨k, by omega⟩ = StepDir.north ∧ Q.dir ⟨k, by omega⟩ = StepDir.north ∧
        Q.label ⟨k, by omega⟩ < P.label ⟨k, by omega⟩) ∨
      (P.dir ⟨k, by omega⟩ = StepDir.east ∧ Q.dir ⟨k, by omega⟩ = StepDir.east ∧
        P.label ⟨k, by omega⟩ < Q.label ⟨k, by omega⟩)) : False := by
  obtain ⟨_, hd0, hPlbl⟩ := mem_labeledPathSet_iff.mp hP
  obtain ⟨_, _, hQlbl⟩ := mem_labeledPathSet_iff.mp hQ
  have hidx : (⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ : Fin d) = ⟨k, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at hPlbl hQlbl
  rcases hcond with ⟨hPN, hQN, hlt⟩ | ⟨hPE, hQE, hlt⟩
  · rw [hPN] at hPlbl; rw [hQN] at hQlbl; simp only [↓reduceIte] at hPlbl hQlbl; omega
  · rw [hPE] at hPlbl; rw [hQE] at hQlbl; simp only [reduceCtorEq, ↓reduceIte] at hPlbl hQlbl; omega

private def findSwapInRange {d : ℕ} (P Q : LabeledPath d) (m t : ℕ) (ht : t < d) : Option ℕ :=
  if hmt : m < t then
    if HasSwapCond P Q m (by omega) then some m else findSwapInRange P Q (m + 1) t ht
  else none
termination_by t - m

private lemma findSwapInRange_some_spec {d : ℕ} (P Q : LabeledPath d) {m t r : ℕ} (ht : t < d)
    (h : findSwapInRange P Q m t ht = some r) :
    ∃ (hr : r + 1 < d), m ≤ r ∧ r < t ∧ HasSwapCond P Q r hr := by
  rw [findSwapInRange] at h; by_cases hmt : m < t
  · rw [dite_eq_left hmt] at h; by_cases hs : HasSwapCond P Q m (by omega)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn] at h
      obtain rfl := Option.some.inj h; exact ⟨by omega, le_rfl, hmt, hs⟩
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hs] at h
      obtain ⟨hr, h1, h2, h3⟩ := findSwapInRange_some_spec P Q ht h
      exact ⟨hr, by omega, h2, h3⟩
  · rw [dite_eq_right hmt] at h; cases h
termination_by t - m

private lemma findSwapInRange_none_spec {d : ℕ} (P Q : LabeledPath d) {m t : ℕ} (ht : t < d)
    (h : findSwapInRange P Q m t ht = none) :
    ∀ r (hr : r + 1 < d), m ≤ r → r < t → ¬ HasSwapCond P Q r hr := by
  rw [findSwapInRange] at h; by_cases hmt : m < t
  · rw [dite_eq_left hmt] at h; by_cases hs : HasSwapCond P Q m (by omega)
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn] at h; cases h
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hs] at h
      have ih := findSwapInRange_none_spec P Q ht h
      exact fun r hr hmr hrt ↦ if hrm : r = m then hrm ▸ hs else ih r hr (by omega) hrt
  · intro _ _ _ _; omega
termination_by t - m

private def relabelLastPair {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j) (hd0 : 0 < d)
    (hPd : P.dir ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = StepDir.east)
    (hQd : Q.dir ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = StepDir.north) :
    ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)) :=
  let hPmem := mem_labeledPathSet_iff.mp hP; let hQmem := mem_labeledPathSet_iff.mp hQ
  have hP_val : P.label ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = j + 2 := by
    have h := hPmem.2.choose_spec
    rw [show (⟨d - 1, Nat.sub_lt hPmem.2.choose Nat.one_pos⟩ : Fin d) =
      ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ from rfl, hPd] at h
    simpa only [reduceCtorEq, ↓reduceIte] using h
  have hQ_val : Q.label ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = d - j := by
    have h := hQmem.2.choose_spec
    rw [show (⟨d - 1, Nat.sub_lt hQmem.2.choose Nat.one_pos⟩ : Fin d) =
      ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ from rfl, hQd] at h
    simpa only [↓reduceIte] using h
  have hPle := P.label_le_dim ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩
  have hd2 : 2 ≤ d := by omega
  let P' := relabelLast P hd2 (by omega); let Q' := relabelLast Q hd2 (by omega)
  have hd1 : (⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ : Fin d).val + 1 = d := by dsimp; omega
  (⟨P', (mem_labeledPathSet_iff).mpr ⟨by simpa [LabeledPath.northCount_def, P', relabelLast] using
      hPmem.1, hd0, by simp only [P', relabelLast, hPd, reduceCtorEq, ↓reduceIte]
                       rw [ite_eq_left_iff.mpr fun h ↦ absurd hd1 h, hP_val]; omega⟩⟩,
   ⟨Q', (mem_labeledPathSet_iff).mpr ⟨by simpa [LabeledPath.northCount_def, Q', relabelLast] using
      hQmem.1, hd0, by simp only [Q', relabelLast, hQd, ↓reduceIte]
                       rw [ite_eq_left_iff.mpr fun h ↦ absurd hd1 h, hQ_val]; omega⟩⟩)

private def swapPairAt {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (r : Fin d) (hr0 : 0 < r.val) (hr : r.val + 1 < d)
    (hint : prefixNorthCount P (r.val + 1) + 1 = prefixNorthCount Q (r.val + 1))
    (u' v' : ℕ) (hu1 : 1 ≤ u') (hule : u' ≤ P.label r) (hv1 : 1 ≤ v') (hvle : v' ≤ Q.label r)
    (hPl2 : P.dir r = Q.dir ⟨r.val + 1, hr⟩ → Q.label ⟨r.val + 1, hr⟩ ≤ u')
    (hPl3 : P.dir r ≠ Q.dir ⟨r.val + 1, hr⟩ → u' + Q.label ⟨r.val + 1, hr⟩ ≤ r.val + 2)
    (hQl2 : Q.dir r = P.dir ⟨r.val + 1, hr⟩ → P.label ⟨r.val + 1, hr⟩ ≤ v')
    (hQl3 : Q.dir r ≠ P.dir ⟨r.val + 1, hr⟩ → v' + P.label ⟨r.val + 1, hr⟩ ≤ r.val + 2) :
    ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)) :=
  have hmem := swapAfterWithLabel_mem hP hQ hr0 hr hint hu1 hule hv1 hvle hPl2 hPl3 hQl2 hQl3
  (⟨swapAfterWithLabel P Q r hr0 hr u' hu1 hule hPl2 hPl3, hmem.1⟩,
    ⟨swapAfterWithLabel Q P r hr0 hr v' hv1 hvle hQl2 hQl3, hmem.2⟩)

private def swapUnchangedAt {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (r : Fin d) (hr0 : 0 < r.val) (hr : r.val + 1 < d)
    (hint : prefixNorthCount P (r.val + 1) + 1 = prefixNorthCount Q (r.val + 1))
    (hPl2 : P.dir r = Q.dir ⟨r.val + 1, hr⟩ → Q.label ⟨r.val + 1, hr⟩ ≤ P.label r)
    (hPl3 : P.dir r ≠ Q.dir ⟨r.val + 1, hr⟩ → P.label r + Q.label ⟨r.val + 1, hr⟩ ≤ r.val + 2)
    (hQl2 : Q.dir r = P.dir ⟨r.val + 1, hr⟩ → P.label ⟨r.val + 1, hr⟩ ≤ Q.label r)
    (hQl3 : Q.dir r ≠ P.dir ⟨r.val + 1, hr⟩ → Q.label r + P.label ⟨r.val + 1, hr⟩ ≤ r.val + 2) :
    ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)) :=
  swapPairAt P Q hP hQ r hr0 hr hint (P.label r) (Q.label r)
    (P.pos_label r) le_rfl (Q.pos_label r) le_rfl hPl2 hPl3 hQl2 hQl3

private def swapDecreasedAt {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (r : Fin d) (hr0 : 0 < r.val) (hr : r.val + 1 < d)
    (hint : prefixNorthCount P (r.val + 1) + 1 = prefixNorthCount Q (r.val + 1))
    (hPle : P.label r ≤ r.val + 1) (hQle : Q.label r ≤ r.val + 1)
    (hsum : r.val + 2 < P.label r + Q.label r)
    (hPl2 : P.dir r = Q.dir ⟨r.val + 1, hr⟩ → Q.label ⟨r.val + 1, hr⟩ ≤ r.val + 2 - Q.label r)
    (hPl3 : P.dir r ≠ Q.dir ⟨r.val + 1, hr⟩ →
      (r.val + 2 - Q.label r) + Q.label ⟨r.val + 1, hr⟩ ≤ r.val + 2)
    (hQl2 : Q.dir r = P.dir ⟨r.val + 1, hr⟩ → P.label ⟨r.val + 1, hr⟩ ≤ r.val + 2 - P.label r)
    (hQl3 : Q.dir r ≠ P.dir ⟨r.val + 1, hr⟩ →
      (r.val + 2 - P.label r) + P.label ⟨r.val + 1, hr⟩ ≤ r.val + 2) :
    ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)) :=
  swapPairAt P Q hP hQ r hr0 hr hint (r.val + 2 - Q.label r) (r.val + 2 - P.label r)
    (by omega) (by omega) (by omega) (by omega) hPl2 hPl3 hQl2 hQl3

private def caseParallelTail {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (k : ℕ) (hk0 : 0 < k) (hk_lt : k < d) (hint_k : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_eq : P.dir ⟨k, hk_lt⟩ = Q.dir ⟨k, hk_lt⟩)
    (hinit : (P.dir ⟨k, hk_lt⟩ = StepDir.east ∧ P.label ⟨k, hk_lt⟩ < Q.label ⟨k, hk_lt⟩) ∨
      (P.dir ⟨k, hk_lt⟩ = StepDir.north ∧ Q.label ⟨k, hk_lt⟩ < P.label ⟨k, hk_lt⟩)) :
    Sum (↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)))
      { t : ℕ // k < t ∧ t ≤ d ∧ prefixNorthCount P t = prefixNorthCount Q t } :=
  let t₀ := maximalCommonDirIndex P Q k hk_lt
  have htspec := maximalCommonDirIndex_spec P Q hk_lt hdir_eq
  have ht0_le : k ≤ t₀ := htspec.1; have ht0_lt : t₀ < d := htspec.2.1
  match hfind : findSwapInRange P Q k t₀ ht0_lt with
  | some r₀ =>
    have hspec := findSwapInRange_some_spec P Q ht0_lt hfind
    have hmem := swapTail_mem hP hQ hspec.1 (by omega)
      (prefixNorthCount_eq_add_one_of_dir_eq P Q (s := k) (t := r₀) hspec.2.1 (by omega) hint_k
        fun r hr hkr _ ↦ htspec.2.2.1 r hr hkr (by omega)) hspec.2.2.2
    Sum.inl (⟨P.swapTail Q r₀ hspec.1 hspec.2.2.2, hmem.1⟩,
      ⟨Q.swapTail P r₀ hspec.1 (hasSwapCond_symm hspec.2.2.2), hmem.2⟩)
  | none =>
    have hno := findSwapInRange_none_spec P Q ht0_lt hfind
    have ht01 : t₀ + 1 < d := by
      by_contra hnot; by_cases hkt : k = t₀
      · rcases hinit with ⟨hE, hlt⟩ | ⟨hN, hlt⟩
        · exact not_final_parallel_lt hP hQ (by omega) (Or.inr ⟨hE, hdir_eq.symm.trans hE, hlt⟩)
        · exact not_final_parallel_lt hP hQ (by omega) (Or.inl ⟨hN, hdir_eq.symm.trans hN, hlt⟩)
      · obtain ⟨r, hr, hkr, hswap⟩ := exists_hasSwapCond_of_tail_dir_eq (by omega : k + 1 < d)
          hP hQ (fun r hr' hkr' ↦ htspec.2.2.1 r hr' hkr' (by omega)) hinit.symm
        exact hno r hr hkr (by omega) hswap
    have hdiff := htspec.2.2.2 ht01
    have hint_t0 := prefixNorthCount_eq_add_one_of_dir_eq P Q (s := k) (t := t₀) ht0_le ht0_lt
      hint_k htspec.2.2.1
    have hpar : (P.dir ⟨t₀, ht0_lt⟩ = StepDir.east → P.label ⟨t₀, ht0_lt⟩ < Q.label ⟨t₀, ht0_lt⟩) ∧
        (P.dir ⟨t₀, ht0_lt⟩ = StepDir.north → Q.label ⟨t₀, ht0_lt⟩ < P.label ⟨t₀, ht0_lt⟩) := by
      by_cases hkt : k < t₀
      · exact parallel_label_lt_or_gt P Q hkt ht0_lt htspec.2.2.1 hinit
          (fun r hr hkr hrt ↦ hno r hr hkr hrt) t₀ ht0_lt ht0_le le_rfl
      · rw [show (⟨t₀, ht0_lt⟩ : Fin d) = ⟨k, hk_lt⟩ from Fin.ext (by dsimp [t₀] at *; omega)]
        exact hinit.elim (fun ⟨hE, hlt⟩ ↦ ⟨fun _ ↦ hlt, fun hN ↦ absurd (hE.symm.trans hN)
          (by decide)⟩) fun ⟨hN, hlt⟩ ↦ ⟨fun hE ↦ absurd (hN.symm.trans hE) (by decide),
            fun _ ↦ hlt⟩
    let rt : Fin d := ⟨t₀, ht0_lt⟩; let rt1 : Fin d := ⟨t₀ + 1, ht01⟩
    have hrt_dir : P.dir rt = Q.dir rt := htspec.2.2.1 t₀ ht0_lt ht0_le le_rfl
    if hPeast : P.dir rt1 = StepDir.east then
      have hQnorth : Q.dir rt1 = StepDir.north := by
        cases hq : Q.dir rt1 <;> [exact absurd (hPeast.trans hq.symm) hdiff; rfl]
      Sum.inl (swapUnchangedAt P Q hP hQ rt (by dsimp [rt]; omega) ht01 hint_t0
        (fun h ↦ le_trans (Q.l2 rt ht01 ((hrt_dir.symm.trans (hQnorth ▸ h)).trans hQnorth.symm))
          (hpar.2 (hQnorth ▸ h)).le)
        (fun hne ↦ by
          have hPE : P.dir rt = StepDir.east := by
            cases hp : P.dir rt <;> [rfl; exact absurd (hp.trans hQnorth.symm) hne]
          have hl3q := Q.l3 rt ht01 (by change Q.dir rt ≠ Q.dir rt1; rw [← hrt_dir, hPE, hQnorth]
                                        decide)
          have hlt := hpar.1 hPE; dsimp [rt] at hl3q hlt ⊢; omega)
        (fun h ↦ le_trans (P.l2 rt ht01 ((hrt_dir.trans (hPeast ▸ h)).trans hPeast.symm))
          (hpar.1 (hrt_dir.trans (hPeast ▸ h))).le)
        (fun hne ↦ by
          have hQN : Q.dir rt = StepDir.north := by
            cases hq : Q.dir rt <;> [exact absurd (hq.trans hPeast.symm) hne; rfl]
          have hl3p := P.l3 rt ht01 (by change P.dir rt ≠ P.dir rt1; rw [hrt_dir, hQN, hPeast]
                                        decide)
          have hlt := hpar.2 (hrt_dir.trans hQN); dsimp [rt] at hl3p hlt ⊢; omega))
    else
      have hPnorth : P.dir rt1 = StepDir.north := by
        cases hp : P.dir rt1 <;> [exact absurd hp hPeast; rfl]
      have hQeast : Q.dir rt1 = StepDir.east := by
        cases hq : Q.dir rt1 <;> [rfl; exact absurd (hPnorth.trans hq.symm) hdiff]
      Sum.inr ⟨t₀ + 2, by omega, by omega, by
        rw [show t₀ + 2 = (t₀ + 1) + 1 by omega, prefixNorthCount_succ P ht01,
          prefixNorthCount_succ Q ht01, show P.dir ⟨t₀ + 1, ht01⟩ = StepDir.north from hPnorth,
          show Q.dir ⟨t₀ + 1, ht01⟩ = StepDir.east from hQeast]
        simp only [↓reduceIte, reduceCtorEq, add_zero]; exact hint_t0⟩

private def literalPhiStep {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (k : ℕ) (hk1 : 1 ≤ k) (hk_lt : k < d) (hint : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_k : P.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k - 1, by omega⟩ = StepDir.north) :
    Sum (↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)))
      { t : ℕ // k < t ∧ t ≤ d ∧ prefixNorthCount P t = prefixNorthCount Q t } :=
  have hk2 : 2 ≤ k := dir_zero_east_impossible Q hk1 hk_lt.le hdir_k.2
  let r : Fin d := ⟨k - 1, by omega⟩
  have hr0 : 0 < r.val := by dsimp [r]; omega
  have hr : r.val + 1 < d := by dsimp [r]; omega
  let r1 : Fin d := ⟨r.val + 1, hr⟩
  have hr_eq : r.val + 1 = k := by dsimp [r]; omega
  have hr1_fin : r1 = ⟨k, hk_lt⟩ := Fin.ext hr_eq
  have hint_r : prefixNorthCount P (r.val + 1) + 1 = prefixNorthCount Q (r.val + 1) := hr_eq ▸ hint
  have hP_dir := hdir_k.1; have hQ_dir := hdir_k.2
  have hP_le := P.label_le_succ r; have hQ_le := Q.label_le_succ r
  have hPpos1 := P.pos_label r1; have hQpos1 := Q.pos_label r1
  match hP1 : P.dir r1, hQ1 : Q.dir r1 with
  | StepDir.east, StepDir.north =>
    have hl2p := P.l2 r hr (hP_dir.trans hP1.symm); have hl2q := Q.l2 r hr (hQ_dir.trans hQ1.symm)
    if h1a : P.label r + Q.label r1 ≤ r.val + 2 ∧ Q.label r + P.label r1 ≤ r.val + 2 then
      Sum.inl (swapUnchangedAt P Q hP hQ r hr0 hr hint_r
        (fun h ↦ absurd (hP_dir.symm.trans (h.trans hQ1)) (by decide)) (fun _ ↦ h1a.1)
        (fun h ↦ absurd (hQ_dir.symm.trans (h.trans hP1)) (by decide)) (fun _ ↦ h1a.2))
    else
      Sum.inl (swapDecreasedAt P Q hP hQ r hr0 hr hint_r hP_le hQ_le (by dsimp [r1] at *; omega)
        (fun h ↦ absurd (hP_dir.symm.trans (h.trans hQ1)) (by decide))
        (fun _ ↦ by dsimp [r1] at *; omega)
        (fun h ↦ absurd (hQ_dir.symm.trans (h.trans hP1)) (by decide))
        (fun _ ↦ by dsimp [r1] at *; omega))
  | StepDir.north, StepDir.east =>
    if h2a : Q.label r1 ≤ P.label r ∧ P.label r1 ≤ Q.label r then
      Sum.inl (swapUnchangedAt P Q hP hQ r hr0 hr hint_r
        (fun _ ↦ h2a.1) (fun h ↦ absurd (hP_dir.trans hQ1.symm) h)
        (fun _ ↦ h2a.2) (fun h ↦ absurd (hQ_dir.trans hP1.symm) h))
    else
      Sum.inr ⟨k + 1, by omega, by omega, by
        rw [prefixNorthCount_succ P hk_lt, prefixNorthCount_succ Q hk_lt, ← hr1_fin, hP1, hQ1]
        simp only [↓reduceIte, reduceCtorEq, add_zero]; exact hint⟩
  | StepDir.north, StepDir.north =>
    have hl3p := P.l3 r hr (by rw [hP_dir, hP1]; decide)
    have hl2q := Q.l2 r hr (hQ_dir.trans hQ1.symm)
    if h3a : P.label r + Q.label r1 ≤ r.val + 2 ∧ P.label r1 ≤ Q.label r then
      Sum.inl (swapUnchangedAt P Q hP hQ r hr0 hr hint_r
        (fun h ↦ absurd (hP_dir.symm.trans (h.trans hQ1)) (by decide)) (fun _ ↦ h3a.1)
        (fun _ ↦ h3a.2) (fun h ↦ absurd (hQ_dir.trans hP1.symm) h))
    else if h3b : r.val + 2 < P.label r + Q.label r1 then
      Sum.inl (swapDecreasedAt P Q hP hQ r hr0 hr hint_r hP_le hQ_le (by dsimp [r1] at *; omega)
        (fun h ↦ absurd (hP_dir.symm.trans (h.trans hQ1)) (by decide))
        (fun _ ↦ by dsimp [r1] at *; omega) (fun _ ↦ by dsimp [r1] at *; omega)
        (fun h ↦ absurd (hQ_dir.trans hP1.symm) h))
    else
      caseParallelTail P Q hP hQ k (by omega) hk_lt hint (by rw [← hr1_fin, hP1, hQ1])
        (Or.inr ⟨by rw [← hr1_fin, hP1], by rw [← hr1_fin]; dsimp [r1] at *; omega⟩)
  | StepDir.east, StepDir.east =>
    have hl2p := P.l2 r hr (hP_dir.trans hP1.symm)
    have hl3q := Q.l3 r hr (by rw [hQ_dir, hQ1]; decide)
    if h4a : Q.label r + P.label r1 ≤ r.val + 2 ∧ Q.label r1 ≤ P.label r then
      Sum.inl (swapUnchangedAt P Q hP hQ r hr0 hr hint_r
        (fun _ ↦ h4a.2) (fun h ↦ absurd (hP_dir.trans hQ1.symm) h)
        (fun h ↦ absurd (hQ_dir.symm.trans (h.trans hP1)) (by decide)) (fun _ ↦ h4a.1))
    else if h4b : r.val + 2 < Q.label r + P.label r1 then
      Sum.inl (swapDecreasedAt P Q hP hQ r hr0 hr hint_r hP_le hQ_le (by dsimp [r1] at *; omega)
        (fun _ ↦ by dsimp [r1] at *; omega) (fun h ↦ absurd (hP_dir.trans hQ1.symm) h)
        (fun h ↦ absurd (hQ_dir.symm.trans (h.trans hP1)) (by decide))
        (fun _ ↦ by dsimp [r1] at *; omega))
    else
      caseParallelTail P Q hP hQ k (by omega) hk_lt hint (by rw [← hr1_fin, hP1, hQ1])
        (Or.inl ⟨by rw [← hr1_fin, hP1], by rw [← hr1_fin]; dsimp [r1] at *; omega⟩)

private def muWelkerLiteralPhiAux {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hint : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_k : P.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k - 1, by omega⟩ = StepDir.north) :
    ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1)) :=
  if hk_eq : k = d then
    relabelLastPair P Q hP hQ (by omega)
      (by simpa [hk_eq] using hdir_k.1) (by simpa [hk_eq] using hdir_k.2)
  else
    have hk_lt : k < d := by omega
    match literalPhiStep P Q hP hQ k hk1 hk_lt hint hdir_k with
    | Sum.inl res => res
    | Sum.inr ⟨tNext, ht1, htd, hteq⟩ =>
      let k' := firstIntersectFrom P Q tNext
      have hend : prefixNorthCount P d + 1 = prefixNorthCount Q d := by
        obtain ⟨hnP, _⟩ := mem_labeledPathSet_iff.mp hP
        obtain ⟨hnQ, _⟩ := mem_labeledPathSet_iff.mp hQ
        rw [prefixNorthCount_full, prefixNorthCount_full, hnP, hnQ]
      have hspec := firstIntersectFrom_spec P Q htd hend
      have htk' : tNext < k' := by
        by_contra hle; have hhit := hspec.2.2.1
        change prefixNorthCount P k' + 1 = prefixNorthCount Q k' at hhit
        rw [show k' = tNext by omega, hteq] at hhit; omega
      muWelkerLiteralPhiAux P Q hP hQ k' (by omega) hspec.2.1 hspec.2.2.1
        (dir_at_minimal_intersection P Q htk' hspec.2.1 hteq.ge
          (fun m _ hm2 ↦ hspec.2.2.2 m (by omega) hm2) hspec.2.2.1)
termination_by d - k

private lemma muWelkerLiteralPhiAux_eq_of_inl {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < d)
    (hint : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_k : P.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k - 1, by omega⟩ = StepDir.north)
    {res : ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1))}
    (hinl : literalPhiStep P Q hP hQ k hk1 hk_lt hint hdir_k = Sum.inl res) :
    muWelkerLiteralPhiAux P Q hP hQ k hk1 hk_lt.le hint hdir_k = res := by
  rw [muWelkerLiteralPhiAux, dite_eq_right (Nat.ne_of_lt hk_lt)]; dsimp only; rw [hinl]

private lemma muWelkerLiteralPhiAux_eq_of_inr {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < d)
    (hint : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_k : P.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k - 1, by omega⟩ = StepDir.north)
    {tNext : ℕ} (ht1 : k < tNext) (htd : tNext ≤ d)
    (hteq : prefixNorthCount P tNext = prefixNorthCount Q tNext)
    (hinr : literalPhiStep P Q hP hQ k hk1 hk_lt hint hdir_k = Sum.inr ⟨tNext, ht1, htd, hteq⟩) :
    ∃ hk1' hkd' hint' hdir',
      muWelkerLiteralPhiAux P Q hP hQ k hk1 hk_lt.le hint hdir_k =
        muWelkerLiteralPhiAux P Q hP hQ (firstIntersectFrom P Q tNext) hk1' hkd' hint' hdir' := by
  rw [muWelkerLiteralPhiAux, dite_eq_right (Nat.ne_of_lt hk_lt)]; dsimp only; rw [hinr]
  exact ⟨_, _, _, _, rfl⟩

/-- Piecewise lattice-path map `Φ : P(d, i, j + 1) × P(d, i + 1, j) →
P(d, i, j) × P(d, i + 1, j + 1)` advancing past Situation `(U)` to the minimal intersection
`k' > t`. While well-defined on the intended domains, this piecewise construction fails to be
injective at `d = 5, i = 1, j = 1` (`not_injective_muWelkerLiteralPhi_five`). -/
def muWelkerLiteralPhi (d i j : ℕ) :
    ↥(labeledPathSet d i (j + 1)) × ↥(labeledPathSet d (i + 1) j) →
      ↥(labeledPathSet d i j) × ↥(labeledPathSet d (i + 1) (j + 1))
  | ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ =>
    let k := firstIntersectFrom P Q 0
    have hend : prefixNorthCount P d + 1 = prefixNorthCount Q d := by
      obtain ⟨hnP, _⟩ := mem_labeledPathSet_iff.mp hP
      obtain ⟨hnQ, _⟩ := mem_labeledPathSet_iff.mp hQ
      rw [prefixNorthCount_full, prefixNorthCount_full, hnP, hnQ]
    have hspec := firstIntersectFrom_spec P Q (Nat.zero_le d) hend
    have hk0 : 0 < k := by
      by_contra hle; have hhit := hspec.2.2.1
      change prefixNorthCount P k + 1 = prefixNorthCount Q k at hhit
      rw [show k = 0 by omega, prefixNorthCount_zero, prefixNorthCount_zero] at hhit; omega
    muWelkerLiteralPhiAux P Q hP hQ k hk0 hspec.2.1 hspec.2.2.1
      (dir_at_minimal_intersection P Q hk0 hspec.2.1 (by simp)
        (fun m _ hm2 ↦ hspec.2.2.2 m (by omega) hm2) hspec.2.2.1)

/-- Well-definedness of `muWelkerLiteralPhi`: the underlying pair of `LabeledPath d` elements
genuinely belongs to `labeledPathSet d i j × labeledPathSet d (i + 1) (j + 1)`. -/
theorem muWelkerLiteralPhi_mem (d i j : ℕ)
    (x : ↥(labeledPathSet d i (j + 1)) × ↥(labeledPathSet d (i + 1) j)) :
    (muWelkerLiteralPhi d i j x).1.1 ∈ labeledPathSet d i j ∧
      (muWelkerLiteralPhi d i j x).2.1 ∈ labeledPathSet d (i + 1) (j + 1) :=
  ⟨(muWelkerLiteralPhi d i j x).1.2, (muWelkerLiteralPhi d i j x).2.2⟩

end LatticePathGeometry

/-! ### 2b. Explicit `d = 5` non-injectivity witness for `muWelkerLiteralPhi` -/

section Counterexample

private def mkFivePath (dirs : Fin 5 → StepDir) (lbls : Fin 5 → ℕ)
    (hpos : ∀ r : Fin 5, 1 ≤ lbls r) (hl1 : dirs 0 = StepDir.east ∧ lbls 0 = 1)
    (hl2 : ∀ r : Fin 4, dirs r.castSucc = dirs r.succ → lbls r.succ ≤ lbls r.castSucc)
    (hl3 : ∀ r : Fin 4, dirs r.castSucc ≠ dirs r.succ →
      lbls r.castSucc + lbls r.succ ≤ r.val + 2) : LabeledPath 5 :=
  ⟨dirs, lbls, hpos, fun _ ↦ hl1, fun r _ h ↦ hl2 ⟨r.val, by omega⟩ h,
    fun r _ h ↦ hl3 ⟨r.val, by omega⟩ h⟩

private def counterP1 : LabeledPath 5 := mkFivePath ![.east, .east, .east, .east, .north]
  ![1, 1, 1, 1, 3] (by decide) (by decide) (by decide) (by decide)
private def counterQ1 : LabeledPath 5 := mkFivePath ![.east, .north, .east, .north, .east]
  ![1, 1, 2, 1, 2] (by decide) (by decide) (by decide) (by decide)
private def counterP2 : LabeledPath 5 := mkFivePath ![.east, .east, .east, .north, .east]
  ![1, 1, 1, 1, 3] (by decide) (by decide) (by decide) (by decide)
private def counterQ2 : LabeledPath 5 := mkFivePath ![.east, .north, .east, .east, .north]
  ![1, 1, 2, 1, 4] (by decide) (by decide) (by decide) (by decide)

private lemma mem_five_of_north_eq {P : LabeledPath 5} {i j : ℕ} {S : Finset (Fin 5)}
    (hS : ∀ r : Fin 5, P.dir r = StepDir.north ↔ r ∈ S) (hcard : S.card = i)
    (hl : P.label ⟨4, by omega⟩ = if P.dir ⟨4, by omega⟩ = StepDir.north then 5 - j else j + 1) :
    P ∈ labeledPathSet 5 i j := by
  rw [mem_labeledPathSet_iff]; refine ⟨?_, Nat.zero_lt_succ 4, hl⟩
  rw [LabeledPath.northCount_def, show (Finset.univ.filter fun r : Fin 5 ↦ P.dir r = StepDir.north)
    = S from by ext r; simp [hS r], hcard]

private lemma counterP1_mem : counterP1 ∈ labeledPathSet 5 1 (1 + 1) :=
  mem_five_of_north_eq (S := {4}) (fun r ↦ by fin_cases r <;> decide) rfl (by decide)
private lemma counterQ1_mem : counterQ1 ∈ labeledPathSet 5 (1 + 1) 1 :=
  mem_five_of_north_eq (S := {1, 3}) (fun r ↦ by fin_cases r <;> decide) rfl (by decide)
private lemma counterP2_mem : counterP2 ∈ labeledPathSet 5 1 (1 + 1) :=
  mem_five_of_north_eq (S := {3}) (fun r ↦ by fin_cases r <;> decide) rfl (by decide)
private lemma counterQ2_mem : counterQ2 ∈ labeledPathSet 5 (1 + 1) 1 :=
  mem_five_of_north_eq (S := {1, 4}) (fun r ↦ by fin_cases r <;> decide) rfl (by decide)

private lemma pnc5 (P : LabeledPath 5) (m : ℕ) (S : Finset (Fin 5))
    (hS : ∀ r : Fin 5, (r.val < m ∧ P.dir r = StepDir.north) ↔ r ∈ S) :
    prefixNorthCount P m = S.card := by
  rw [prefixNorthCount_def, show (Finset.univ.filter fun r : Fin 5 ↦ r.val < m ∧ P.dir r =
    StepDir.north) = S from by ext r; simp [hS r]]

private lemma firstIntersectFrom_step {d : ℕ} (P Q : LabeledPath d) {m : ℕ} (hm : m ≤ d)
    (hne : prefixNorthCount P m + 1 ≠ prefixNorthCount Q m) :
    firstIntersectFrom P Q m = firstIntersectFrom P Q (m + 1) := by
  rw [firstIntersectFrom, dite_eq_left hm, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma firstIntersectFrom_hit {d : ℕ} (P Q : LabeledPath d) {m : ℕ} (hm : m ≤ d)
    (heq : prefixNorthCount P m + 1 = prefixNorthCount Q m) : firstIntersectFrom P Q m = m := by
  rw [firstIntersectFrom, dite_eq_left hm, ite_eq_left_iff.mpr fun h ↦ absurd heq h]

private lemma muWelkerLiteralPhiAux_congr_k {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {k₁ : ℕ} (k₂ : ℕ) (hk : k₁ = k₂) (hk1 : 1 ≤ k₁) (hkd : k₁ ≤ d)
    (hint : prefixNorthCount P k₁ + 1 = prefixNorthCount Q k₁)
    (hdir : P.dir ⟨k₁ - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k₁ - 1, by omega⟩ = StepDir.north)
    (hk1' : 1 ≤ k₂) (hkd' : k₂ ≤ d) (hint' : prefixNorthCount P k₂ + 1 = prefixNorthCount Q k₂)
    (hdir' : P.dir ⟨k₂ - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k₂ - 1, by omega⟩ = StepDir.north) :
    muWelkerLiteralPhiAux P Q hP hQ k₁ hk1 hkd hint hdir =
      muWelkerLiteralPhiAux P Q hP hQ k₂ hk1' hkd' hint' hdir' := by subst hk; rfl

private lemma literalPhiStep_case4c_eq {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < d) (hint_k : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_prev : P.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q.dir ⟨k - 1, by omega⟩ = StepDir.north)
    (hPk : P.dir ⟨k, hk_lt⟩ = StepDir.east) (hQk : Q.dir ⟨k, hk_lt⟩ = StepDir.east)
    (h4a : ¬ (Q.label ⟨k - 1, by omega⟩ + P.label ⟨k, hk_lt⟩ ≤ k + 1 ∧
      Q.label ⟨k, hk_lt⟩ ≤ P.label ⟨k - 1, by omega⟩))
    (h4b : ¬ k + 1 < Q.label ⟨k - 1, by omega⟩ + P.label ⟨k, hk_lt⟩) :
    ∃ h4c, literalPhiStep P Q hP hQ k hk1 hk_lt hint_k hdir_prev =
      caseParallelTail P Q hP hQ k (by omega) hk_lt hint_k (hPk.trans hQk.symm)
        (Or.inl ⟨hPk, h4c⟩) := by
  have hk2 : 2 ≤ k := dir_zero_east_impossible Q hk1 hk_lt.le hdir_prev.2
  have hidx : (⟨(⟨k - 1, by omega⟩ : Fin d).val + 1, by dsimp; omega⟩ : Fin d) = ⟨k, hk_lt⟩ :=
    Fin.ext (by dsimp; omega)
  have hP_le : P.label ⟨k, hk_lt⟩ ≤ P.label ⟨k - 1, by omega⟩ := by
    simpa [hidx] using P.l2 ⟨k - 1, by omega⟩ (by dsimp; omega) (by rw [hidx, hdir_prev.1, hPk])
  refine ⟨lt_of_le_of_lt hP_le (lt_of_not_ge fun hle ↦ h4a ⟨le_of_not_gt h4b, hle⟩), ?_⟩
  dsimp only [literalPhiStep]; split
  · next _ h => cases hQk.symm.trans ((congrArg Q.dir hidx.symm).trans h)
  · next h _ => cases hPk.symm.trans ((congrArg P.dir hidx.symm).trans h)
  · next h _ => cases hPk.symm.trans ((congrArg P.dir hidx.symm).trans h)
  · next _ _ =>
    have hrval : (⟨k - 1, by omega⟩ : Fin d).val + 2 = k + 1 := by dsimp; omega
    split_ifs with h1 h2
    · exact absurd (by simpa only [hidx, hrval] using h1) h4a
    · exact absurd (by simpa only [hidx, hrval] using h2) h4b
    · rfl

private lemma caseParallelTail_stop_inl {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {k : ℕ} (hk0 : 0 < k) (hk_lt : k < d) (hk1 : k + 1 < d)
    (hint_k : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_eq : P.dir ⟨k, hk_lt⟩ = Q.dir ⟨k, hk_lt⟩) (hinit)
    (hPeast : P.dir ⟨k + 1, hk1⟩ = StepDir.east) (hQnorth : Q.dir ⟨k + 1, hk1⟩ = StepDir.north) :
    ∃ a b, caseParallelTail P Q hP hQ k hk0 hk_lt hint_k hdir_eq hinit = Sum.inl (a, b) ∧
      ∀ s : Fin d, a.1.dir s = (if s.val ≤ k then P.dir s else Q.dir s) ∧
        a.1.label s = (if s.val ≤ k then P.label s else Q.label s) ∧
        b.1.dir s = (if s.val ≤ k then Q.dir s else P.dir s) ∧
        b.1.label s = (if s.val ≤ k then Q.label s else P.label s) := by
  dsimp only [caseParallelTail]
  have ht0_eq : maximalCommonDirIndex P Q k hk_lt = k := by
    rw [maximalCommonDirIndex, dite_eq_left hk1, ite_eq_right_iff.mpr fun h ↦ by
      rw [hPeast, hQnorth] at h; cases h]
  have hnone : findSwapInRange P Q k (maximalCommonDirIndex P Q k hk_lt)
      (maximalCommonDirIndex_spec P Q hk_lt hdir_eq).2.1 = none := by
    rw [findSwapInRange, dite_eq_right (by omega)]
  split
  · next _ hfind => exact absurd (hfind.symm.trans hnone) (by simp)
  · have ht0_lt := (maximalCommonDirIndex_spec P Q hk_lt hdir_eq).2.1
    have ht01 : maximalCommonDirIndex P Q k hk_lt + 1 < d := by omega
    rw [dite_eq_left (show P.dir ⟨maximalCommonDirIndex P Q k hk_lt + 1, ht01⟩ = StepDir.east from
      (congrArg P.dir (Fin.ext (by dsimp; omega) : _ = ⟨k + 1, hk1⟩)).trans hPeast)]
    refine ⟨_, _, rfl, fun s ↦ ?_⟩
    dsimp only [swapUnchangedAt, swapPairAt, swapAfterWithLabel]
    have ht0_nlt : ¬ k < maximalCommonDirIndex P Q k hk_lt := by omega
    by_cases hsk : s.val ≤ k
    · have hst : s.val ≤ maximalCommonDirIndex P Q k hk_lt := by omega
      by_cases hlt : s.val < maximalCommonDirIndex P Q k hk_lt
      · simp [hst, hlt, hsk]
      · have hs_eq : s = ⟨maximalCommonDirIndex P Q k hk_lt, ht0_lt⟩ :=
          Fin.ext (by dsimp; omega)
        simp [hs_eq, ht0_nlt]
    · simp [hsk, show ¬ s.val ≤ maximalCommonDirIndex P Q k hk_lt by omega,
        show ¬ s.val < maximalCommonDirIndex P Q k hk_lt by omega,
        show s.val ≠ maximalCommonDirIndex P Q k hk_lt by omega]

private lemma caseParallelTail_stop_inr {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    {k : ℕ} (hk0 : 0 < k) (hk_lt : k < d) (hk1 : k + 1 < d)
    (hint_k : prefixNorthCount P k + 1 = prefixNorthCount Q k)
    (hdir_eq : P.dir ⟨k, hk_lt⟩ = Q.dir ⟨k, hk_lt⟩) (hinit)
    (hPnorth : P.dir ⟨k + 1, hk1⟩ = StepDir.north) (hQeast : Q.dir ⟨k + 1, hk1⟩ = StepDir.east) :
    ∃ ht1 htd hnext, caseParallelTail P Q hP hQ k hk0 hk_lt hint_k hdir_eq hinit =
      Sum.inr ⟨k + 2, ht1, htd, hnext⟩ := by
  dsimp only [caseParallelTail]
  have ht0_eq : maximalCommonDirIndex P Q k hk_lt = k := by
    rw [maximalCommonDirIndex, dite_eq_left hk1, ite_eq_right_iff.mpr fun h ↦ by
      rw [hPnorth, hQeast] at h; cases h]
  have hnone : findSwapInRange P Q k (maximalCommonDirIndex P Q k hk_lt)
      (maximalCommonDirIndex_spec P Q hk_lt hdir_eq).2.1 = none := by
    rw [findSwapInRange, dite_eq_right (by omega)]
  split
  · next _ hfind => exact absurd (hfind.symm.trans hnone) (by simp)
  · have ht01 : maximalCommonDirIndex P Q k hk_lt + 1 < d := by omega
    rw [dite_eq_right (show P.dir ⟨maximalCommonDirIndex P Q k hk_lt + 1, ht01⟩ ≠ StepDir.east by
      rw [show (⟨maximalCommonDirIndex P Q k hk_lt + 1, ht01⟩ : Fin d) = ⟨k + 1, hk1⟩ from
        Fin.ext (by dsimp; omega), hPnorth]; decide)]
    refine ⟨by omega, by omega, ?_, congrArg Sum.inr (Subtype.ext (by dsimp; omega))⟩
    rw [show k + 2 = (k + 1) + 1 by omega, prefixNorthCount_succ P hk1, prefixNorthCount_succ Q hk1,
      hPnorth, hQeast, prefixNorthCount_succ P hk_lt, prefixNorthCount_succ Q hk_lt, hdir_eq]
    cases Q.dir ⟨k, hk_lt⟩ <;> simp [hint_k]

private lemma relabelLastPair_apply {d i j : ℕ} (P Q : LabeledPath d)
    (hP : P ∈ labeledPathSet d i (j + 1)) (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (hd0 : 0 < d) (hPd : P.dir ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = StepDir.east)
    (hQd : Q.dir ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = StepDir.north) (s : Fin d) :
    (relabelLastPair P Q hP hQ hd0 hPd hQd).1.1.dir s = P.dir s ∧
    (relabelLastPair P Q hP hQ hd0 hPd hQd).1.1.label s =
      (if s.val + 1 = d then P.label s - 1 else P.label s) ∧
    (relabelLastPair P Q hP hQ hd0 hPd hQd).2.1.dir s = Q.dir s ∧
    (relabelLastPair P Q hP hQ hd0 hPd hQd).2.1.label s =
      (if s.val + 1 = d then Q.label s - 1 else Q.label s) := ⟨rfl, rfl, rfl, rfl⟩

private lemma hfi1_eq : firstIntersectFrom counterP1 counterQ1 0 = 2 ∧
    prefixNorthCount counterP1 2 + 1 = prefixNorthCount counterQ1 2 := by
  have hp1 := pnc5 counterP1 1 ∅ fun r ↦ by fin_cases r <;> decide
  have hq1 := pnc5 counterQ1 1 ∅ fun r ↦ by fin_cases r <;> decide
  have hp2 := pnc5 counterP1 2 ∅ fun r ↦ by fin_cases r <;> decide
  have hq2 := pnc5 counterQ1 2 {1} fun r ↦ by fin_cases r <;> decide
  exact ⟨by rw [firstIntersectFrom_step _ _ (by omega) (by simp),
      firstIntersectFrom_step _ _ (by omega) (by rw [hp1, hq1]; decide),
      firstIntersectFrom_hit _ _ (by omega) (by rw [hp2, hq2]; decide)], by rw [hp2, hq2]; decide⟩

private lemma hfi2_eq : firstIntersectFrom counterP2 counterQ2 0 = 2 ∧
    firstIntersectFrom counterP2 counterQ2 4 = 5 ∧
    prefixNorthCount counterP2 2 + 1 = prefixNorthCount counterQ2 2 ∧
    prefixNorthCount counterP2 5 + 1 = prefixNorthCount counterQ2 5 := by
  have hp1 := pnc5 counterP2 1 ∅ fun r ↦ by fin_cases r <;> decide
  have hq1 := pnc5 counterQ2 1 ∅ fun r ↦ by fin_cases r <;> decide
  have hp2 := pnc5 counterP2 2 ∅ fun r ↦ by fin_cases r <;> decide
  have hq2 := pnc5 counterQ2 2 {1} fun r ↦ by fin_cases r <;> decide
  have hp4 := pnc5 counterP2 4 {3} fun r ↦ by fin_cases r <;> decide
  have hq4 := pnc5 counterQ2 4 {1} fun r ↦ by fin_cases r <;> decide
  have hp5 := pnc5 counterP2 5 {3} fun r ↦ by fin_cases r <;> decide
  have hq5 := pnc5 counterQ2 5 {1, 4} fun r ↦ by fin_cases r <;> decide
  exact ⟨by rw [firstIntersectFrom_step _ _ (by omega) (by simp),
      firstIntersectFrom_step _ _ (by omega) (by rw [hp1, hq1]; decide),
      firstIntersectFrom_hit _ _ (by omega) (by rw [hp2, hq2]; decide)],
    by rw [firstIntersectFrom_step _ _ (by omega) (by rw [hp4, hq4]; decide),
      firstIntersectFrom_hit _ _ (by omega) (by rw [hp5, hq5]; decide)],
    by rw [hp2, hq2]; decide, by rw [hp5, hq5]; decide⟩

private lemma not_injective_muWelkerLiteralPhi_of_witness {d i j k : ℕ}
    (P₁ Q₁ P₂ Q₂ : LabeledPath d)
    (hP₁ : P₁ ∈ labeledPathSet d i (j + 1)) (hQ₁ : Q₁ ∈ labeledPathSet d (i + 1) j)
    (hP₂ : P₂ ∈ labeledPathSet d i (j + 1)) (hQ₂ : Q₂ ∈ labeledPathSet d (i + 1) j)
    (hk1 : 1 ≤ k) (hk_lt : k < d) (hk1d : k + 1 < d) (hd0 : 0 < d)
    (hfi1 : firstIntersectFrom P₁ Q₁ 0 = k) (hfi2_0 : firstIntersectFrom P₂ Q₂ 0 = k)
    (hfi2_k2 : firstIntersectFrom P₂ Q₂ (k + 2) = d)
    (hint1 : prefixNorthCount P₁ k + 1 = prefixNorthCount Q₁ k)
    (hint2 : prefixNorthCount P₂ k + 1 = prefixNorthCount Q₂ k)
    (hend2 : prefixNorthCount P₂ d + 1 = prefixNorthCount Q₂ d)
    (hdir1 : P₁.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q₁.dir ⟨k - 1, by omega⟩ = StepDir.north)
    (hdir2 : P₂.dir ⟨k - 1, by omega⟩ = StepDir.east ∧ Q₂.dir ⟨k - 1, by omega⟩ = StepDir.north)
    (hP₁k : P₁.dir ⟨k, hk_lt⟩ = StepDir.east) (hQ₁k : Q₁.dir ⟨k, hk_lt⟩ = StepDir.east)
    (hP₂k : P₂.dir ⟨k, hk_lt⟩ = StepDir.east) (hQ₂k : Q₂.dir ⟨k, hk_lt⟩ = StepDir.east)
    (h4a₁ : ¬ (Q₁.label ⟨k - 1, by omega⟩ + P₁.label ⟨k, hk_lt⟩ ≤ k + 1 ∧
      Q₁.label ⟨k, hk_lt⟩ ≤ P₁.label ⟨k - 1, by omega⟩))
    (h4b₁ : ¬ k + 1 < Q₁.label ⟨k - 1, by omega⟩ + P₁.label ⟨k, hk_lt⟩)
    (h4a₂ : ¬ (Q₂.label ⟨k - 1, by omega⟩ + P₂.label ⟨k, hk_lt⟩ ≤ k + 1 ∧
      Q₂.label ⟨k, hk_lt⟩ ≤ P₂.label ⟨k - 1, by omega⟩))
    (h4b₂ : ¬ k + 1 < Q₂.label ⟨k - 1, by omega⟩ + P₂.label ⟨k, hk_lt⟩)
    (hP₁next : P₁.dir ⟨k + 1, hk1d⟩ = StepDir.east) (hQ₁next : Q₁.dir ⟨k + 1, hk1d⟩ = StepDir.north)
    (hP₂next : P₂.dir ⟨k + 1, hk1d⟩ = StepDir.north) (hQ₂next : Q₂.dir ⟨k + 1, hk1d⟩ = StepDir.east)
    (hP₂last : P₂.dir ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = StepDir.east)
    (hQ₂last : Q₂.dir ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ = StepDir.north)
    (hmatch : ∀ s : Fin d,
      (if s.val ≤ k then P₁.dir s else Q₁.dir s) = P₂.dir s ∧
      (if s.val ≤ k then P₁.label s else Q₁.label s) =
        (if s.val + 1 = d then P₂.label s - 1 else P₂.label s) ∧
      (if s.val ≤ k then Q₁.dir s else P₁.dir s) = Q₂.dir s ∧
      (if s.val ≤ k then Q₁.label s else P₁.label s) =
        (if s.val + 1 = d then Q₂.label s - 1 else Q₂.label s))
    (hne : P₁ ≠ P₂) : ¬ Function.Injective (muWelkerLiteralPhi d i j) := by
  intro hinj
  obtain ⟨h4c1, hstep1⟩ := literalPhiStep_case4c_eq P₁ Q₁ hP₁ hQ₁ hk1 hk_lt hint1 hdir1
    hP₁k hQ₁k h4a₁ h4b₁
  obtain ⟨a₁, b₁, htail1, hspec1⟩ := caseParallelTail_stop_inl P₁ Q₁ hP₁ hQ₁ (by omega) hk_lt
    hk1d hint1 (hP₁k.trans hQ₁k.symm) (Or.inl ⟨hP₁k, h4c1⟩) hP₁next hQ₁next
  have hev1 : muWelkerLiteralPhi d i j (⟨P₁, hP₁⟩, ⟨Q₁, hQ₁⟩) = (a₁, b₁) :=
    Eq.trans (muWelkerLiteralPhiAux_congr_k P₁ Q₁ hP₁ hQ₁ k hfi1 _ _ _ _ hk1 hk_lt.le hint1 hdir1)
      (muWelkerLiteralPhiAux_eq_of_inl P₁ Q₁ hP₁ hQ₁ hk1 hk_lt hint1 hdir1 (hstep1.trans htail1))
  obtain ⟨h4c2, hstep2⟩ := literalPhiStep_case4c_eq P₂ Q₂ hP₂ hQ₂ hk1 hk_lt hint2 hdir2
    hP₂k hQ₂k h4a₂ h4b₂
  obtain ⟨ht1, htd, hnext, htail2⟩ := caseParallelTail_stop_inr P₂ Q₂ hP₂ hQ₂ (by omega) hk_lt
    hk1d hint2 (hP₂k.trans hQ₂k.symm) (Or.inl ⟨hP₂k, h4c2⟩) hP₂next hQ₂next
  obtain ⟨_, _, _, _, heq_inr⟩ := muWelkerLiteralPhiAux_eq_of_inr P₂ Q₂ hP₂ hQ₂ hk1 hk_lt hint2
    hdir2 ht1 htd hnext (hstep2.trans htail2)
  have h5 : muWelkerLiteralPhiAux P₂ Q₂ hP₂ hQ₂ d (by omega) le_rfl hend2 ⟨hP₂last, hQ₂last⟩ =
      relabelLastPair P₂ Q₂ hP₂ hQ₂ hd0 hP₂last hQ₂last := by
    rw [muWelkerLiteralPhiAux, dite_eq_left rfl]
  have hev2 : muWelkerLiteralPhi d i j (⟨P₂, hP₂⟩, ⟨Q₂, hQ₂⟩) =
      relabelLastPair P₂ Q₂ hP₂ hQ₂ hd0 hP₂last hQ₂last :=
    Eq.trans (muWelkerLiteralPhiAux_congr_k P₂ Q₂ hP₂ hQ₂ k hfi2_0 _ _ _ _ hk1 hk_lt.le hint2 hdir2)
      (Eq.trans heq_inr (Eq.trans (muWelkerLiteralPhiAux_congr_k P₂ Q₂ hP₂ hQ₂ d hfi2_k2 _ _ _ _
        (by omega) le_rfl hend2 ⟨hP₂last, hQ₂last⟩) h5))
  have hrel := relabelLastPair_apply P₂ Q₂ hP₂ hQ₂ hd0 hP₂last hQ₂last
  have hmid : (a₁, b₁) = relabelLastPair P₂ Q₂ hP₂ hQ₂ hd0 hP₂last hQ₂last :=
    Prod.ext (Subtype.ext (LabeledPath.ext
        (funext fun s ↦ ((hspec1 s).1.trans (hmatch s).1).trans (hrel s).1.symm)
        (funext fun s ↦ ((hspec1 s).2.1.trans (hmatch s).2.1).trans (hrel s).2.1.symm)))
      (Subtype.ext (LabeledPath.ext
        (funext fun s ↦ ((hspec1 s).2.2.1.trans (hmatch s).2.2.1).trans (hrel s).2.2.1.symm)
        (funext fun s ↦ ((hspec1 s).2.2.2.trans (hmatch s).2.2.2).trans (hrel s).2.2.2.symm)))
  exact hne (congrArg (fun p ↦ p.1.1) (hinj (Eq.trans hev1 (Eq.trans hmid hev2.symm))))

/-- Non-injectivity witness for `muWelkerLiteralPhi`: for `d = 5` and `i = j = 1`,
`muWelkerLiteralPhi 5 1 1` maps two distinct pairs in `labeledPathSet 5 1 2 × labeledPathSet 5 2 1`
to the exact same pair in `labeledPathSet 5 1 1 × labeledPathSet 5 2 2`. -/
theorem not_injective_muWelkerLiteralPhi_five :
    ¬ Function.Injective (muWelkerLiteralPhi 5 1 1) :=
  not_injective_muWelkerLiteralPhi_of_witness (d := 5) (i := 1) (j := 1) (k := 2)
    counterP1 counterQ1 counterP2 counterQ2 counterP1_mem counterQ1_mem counterP2_mem counterQ2_mem
    (by omega) (by omega) (by omega) (by omega) hfi1_eq.1 hfi2_eq.1 hfi2_eq.2.1 hfi1_eq.2
    hfi2_eq.2.2.1 hfi2_eq.2.2.2 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    (fun s ↦ by fin_cases s <;> decide)
    (fun h ↦ absurd (congrArg (fun P : LabeledPath 5 ↦ P.dir ⟨3, by omega⟩) h) (by decide))

end Counterexample

end Papers.arxiv_2404_03500
