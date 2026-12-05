module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "In How
   Ways Can You Play Stanley Solitaire?", arXiv:2406.15980, https://arxiv.org/abs/2406.15980.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15980.Defs
public import Papers.arxiv_2406_15980.LehmerSolitaire
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import PaperLib.Combinatorics.Young.EdelmanGreene.Vexillary
public import PaperLib.Combinatorics.Young.EdelmanGreene.Dominant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Three-Pile Fact for Stanley Solitaire (`main.tex`, Lines 212--215)

This module proves the closed-form **Fact** (`main.tex`, lines 212--215) from Shalosh B. Ekhad
and Doron Zeilberger, *In How Ways Can You Play Stanley Solitaire?* (`arXiv:2406.15980v1`):
for all `a ≥ b ≥ c > 0`, the number of ways `S([b, c, a])` to play Stanley Solitaire starting
from `[b, c, a]` is given by `threePileFormulaRat a b c`.
-/

public section

namespace Papers.arxiv_2406_15980

open Finset TauCeti TauCeti.BraidGroup EdelmanGreene

/-! ### Polynomial Decomposition and Recurrences for `threePileFormulaRat` -/

/-- Exact two-term Young--Frobenius--MacMahon decomposition of `threePilePoly a b c * (a - b + 2)`
(`main.tex`, lines 212--215). -/
theorem threePilePoly_mul_decomp (a b c : ℤ) :
    threePilePoly a b c * (a - b + 2) =
      (a + 3) * (a - b + 1) * (a - c + 2) * (b - c + 1) +
        (b + 1) * (b - c) * (a - b + 3) * (a - c + 3) := by
  rw [threePilePoly_def]
  ring

/-- The three-row Young--Frobenius--MacMahon hook-length formula in `ℚ` for row lengths
`(r₀, r₁, r₂)`. -/
@[expose] def yfmThreeRowRat (r₀ r₁ r₂ : ℕ) : ℚ :=
  ((r₀ + r₁ + r₂).factorial : ℚ) /
      (((r₀ + 2).factorial : ℚ) * ((r₁ + 1).factorial : ℚ) * (r₂.factorial : ℚ)) *
    ((r₀ : ℚ) - (r₁ : ℚ) + 1) * ((r₀ : ℚ) - (r₂ : ℚ) + 2) * ((r₁ : ℚ) - (r₂ : ℚ) + 1)

/-- Defining equation for `yfmThreeRowRat`. -/
theorem yfmThreeRowRat_def (r₀ r₁ r₂ : ℕ) :
    yfmThreeRowRat r₀ r₁ r₂ =
      ((r₀ + r₁ + r₂).factorial : ℚ) /
          (((r₀ + 2).factorial : ℚ) * ((r₁ + 1).factorial : ℚ) * (r₂.factorial : ℚ)) *
        ((r₀ : ℚ) - (r₁ : ℚ) + 1) * ((r₀ : ℚ) - (r₂ : ℚ) + 2) *
          ((r₁ : ℚ) - (r₂ : ℚ) + 1) := rfl

/-- On the boundary wall `b = c`, `threePileFormulaRat a c c` reduces to the single three-row
Young--Frobenius--MacMahon term `yfmThreeRowRat a c c`. -/
theorem threePileFormulaRat_wall_b_eq_c (a c : ℕ) :
    threePileFormulaRat a c c = yfmThreeRowRat a c c := by
  rw [threePileFormulaRat_def, yfmThreeRowRat_def, threePilePoly_def]
  have hfa : ((a + 3).factorial : ℚ) = ((a : ℚ) + 3) * ((a + 2).factorial : ℚ) := by
    rw [show a + 3 = (a + 2) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hfa2 : ((a + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfc1 : ((c + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfc : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha3 : (a : ℚ) + 3 ≠ 0 := by positivity
  rw [hfa]
  push_cast
  field_simp
  ring

/-- On the boundary wall `a = b - 1` (with `0 < b`), `threePileFormulaRat (b - 1) b c` reduces to
the single three-row Young--Frobenius--MacMahon term `yfmThreeRowRat b (b - 1) c`. -/
theorem threePileFormulaRat_wall_a_eq_b_sub_one {b c : ℕ} (hb : 0 < b) :
    threePileFormulaRat (b - 1) b c = yfmThreeRowRat b (b - 1) c := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  simp only [Nat.succ_sub_one]
  rw [threePileFormulaRat_def, yfmThreeRowRat_def, threePilePoly_def]
  rw [show b' + (b' + 1) + c = b' + 1 + b' + c by omega]
  have hfb : ((b' + 1 + 1).factorial : ℚ) = ((b' : ℚ) + 2) * ((b' + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfb3 : ((b' + 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfb1 : ((b' + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfc : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb2 : (b' : ℚ) + 2 ≠ 0 := by positivity
  rw [hfb]
  push_cast
  field_simp
  ring

/-- Three-term interior recurrence for `threePileFormulaRat a b c` when `0 < c < b ≤ a`. -/
theorem threePileFormulaRat_rec_three {a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b ≤ a) :
    threePileFormulaRat a b c =
      threePileFormulaRat a (b - 1) c +
        threePileFormulaRat a b (c - 1) +
        threePileFormulaRat (a - 1) b c := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [threePileFormulaRat_def, threePileFormulaRat_def, threePileFormulaRat_def,
    threePileFormulaRat_def, threePilePoly_def, threePilePoly_def, threePilePoly_def,
    threePilePoly_def]
  have hsum1 : a' + 1 + b' + (c' + 1) = a' + b' + c' + 2 := by omega
  have hsum2 : a' + 1 + (b' + 1) + c' = a' + b' + c' + 2 := by omega
  have hsum3 : a' + (b' + 1) + (c' + 1) = a' + b' + c' + 2 := by omega
  have hsum0 : a' + 1 + (b' + 1) + (c' + 1) = (a' + b' + c' + 2) + 1 := by omega
  rw [hsum0, hsum1, hsum2, hsum3]
  have hf_tot : (((a' + b' + c' + 2) + 1).factorial : ℚ) =
      ((a' : ℚ) + (b' : ℚ) + (c' : ℚ) + 3) * ((a' + b' + c' + 2).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf_a : ((a' + 1 + 3).factorial : ℚ) = ((a' : ℚ) + 4) * ((a' + 3).factorial : ℚ) := by
    rw [show a' + 1 + 3 = (a' + 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf_b : ((b' + 1 + 1).factorial : ℚ) = ((b' : ℚ) + 2) * ((b' + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf_c : ((c' + 1).factorial : ℚ) = ((c' : ℚ) + 1) * (c'.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfa3 : ((a' + 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfb1 : ((b' + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfc0 : (c'.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha4 : (a' : ℚ) + 4 ≠ 0 := by positivity
  have hb2 : (b' : ℚ) + 2 ≠ 0 := by positivity
  have hc1 : (c' : ℚ) + 1 ≠ 0 := by positivity
  rw [hf_tot, hf_a, hf_b, hf_c]
  push_cast
  field_simp
  ring

/-- Two-term `c = 0` recurrence for `threePileFormulaRat a b 0` when `0 < b ≤ a`. -/
theorem threePileFormulaRat_rec_c_zero {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    threePileFormulaRat a b 0 =
      threePileFormulaRat a (b - 1) 0 + threePileFormulaRat (a - 1) b 0 := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [threePileFormulaRat_def, threePileFormulaRat_def, threePileFormulaRat_def,
    threePilePoly_def, threePilePoly_def, threePilePoly_def]
  have hsum1 : a' + 1 + b' = a' + b' + 1 := by omega
  have hsum2 : a' + (b' + 1) = a' + b' + 1 := by omega
  have hsum0 : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
  rw [hsum0, hsum1, hsum2]
  have hf_tot : (((a' + b' + 1) + 1).factorial : ℚ) =
      ((a' : ℚ) + (b' : ℚ) + 2) * ((a' + b' + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf_a : ((a' + 1 + 3).factorial : ℚ) = ((a' : ℚ) + 4) * ((a' + 3).factorial : ℚ) := by
    rw [show a' + 1 + 3 = (a' + 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf_b : ((b' + 1 + 1).factorial : ℚ) = ((b' : ℚ) + 2) * ((b' + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfa3 : ((a' + 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfb1 : ((b' + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha4 : (a' : ℚ) + 4 ≠ 0 := by positivity
  have hb2 : (b' : ℚ) + 2 ≠ 0 := by positivity
  rw [hf_tot, hf_a, hf_b, Nat.factorial_zero]
  push_cast
  field_simp
  ring

/-! ### Three-Row Young Diagram Standard Tableau Count via Beta Numbers -/

theorem antitone_vecThree {r₀ r₁ r₂ : ℕ} (h₀₁ : r₁ ≤ r₀) (h₁₂ : r₂ ≤ r₁) :
    Antitone ![r₀, r₁, r₂] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  omega

theorem standardCount_ofRowLensFin_three_rat {r₀ r₁ r₂ : ℕ}
    (h₀₁ : r₁ ≤ r₀) (h₁₂ : r₂ ≤ r₁) :
    (standardCount (YoungDiagram.ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂)) : ℚ) =
      yfmThreeRowRat r₀ r₁ r₂ := by
  set μ := YoungDiagram.ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂)
  have hcol : μ.colLen 0 ≤ 3 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hbeta := standardCount_mul_prod_factorial_betaNumber μ hcol
  have hcard : μ.card = r₀ + r₁ + r₂ := by
    rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_three]
    rfl
  have hb0 : μ.betaNumber 3 0 = r₀ + 2 := by
    rw [YoungDiagram.betaNumber_def]
    have h0 := YoungDiagram.rowLen_ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂) 0
    simpa using h0
  have hb1 : μ.betaNumber 3 1 = r₁ + 1 := by
    rw [YoungDiagram.betaNumber_def]
    have h1 := YoungDiagram.rowLen_ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂) 1
    simpa using h1
  have hb2 : μ.betaNumber 3 2 = r₂ := by
    rw [YoungDiagram.betaNumber_def]
    have h2 := YoungDiagram.rowLen_ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂) 2
    simpa using h2
  have hprod_fact : ∏ i ∈ Finset.range 3, (μ.betaNumber 3 i).factorial =
      (r₀ + 2).factorial * (r₁ + 1).factorial * r₂.factorial := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, hb0, hb1, hb2]
  have hIco0 : Finset.Ico 1 3 = {1, 2} := by decide
  have hIco1 : Finset.Ico 2 3 = {2} := by decide
  have hIco2 : Finset.Ico 3 3 = ∅ := by decide
  have hprod_diff :
      ∏ k ∈ Finset.range 3, ∏ l ∈ Finset.Ico (k + 1) 3, (μ.betaNumber 3 k - μ.betaNumber 3 l) =
        (r₀ + 2 - (r₁ + 1)) * (r₀ + 2 - r₂) * (r₁ + 1 - r₂) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [zero_add, hIco0, hIco1, hIco2,
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.prod_singleton, Finset.prod_empty, mul_one, hb0, hb1, hb2]
  rw [hcard, hprod_fact, hprod_diff] at hbeta
  have hq : (standardCount μ : ℚ) *
      (((r₀ + 2).factorial : ℚ) * ((r₁ + 1).factorial : ℚ) * (r₂.factorial : ℚ)) =
      ((r₀ + r₁ + r₂).factorial : ℚ) *
        (((r₀ : ℚ) - (r₁ : ℚ) + 1) * ((r₀ : ℚ) - (r₂ : ℚ) + 2) * ((r₁ : ℚ) - (r₂ : ℚ) + 1)) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hbeta
    have hd1 : ((r₀ + 1 - r₁ : ℕ) : ℚ) = (r₀ : ℚ) - (r₁ : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hd2 : ((r₀ + 2 - r₂ : ℕ) : ℚ) = (r₀ : ℚ) - (r₂ : ℚ) + 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hd3 : ((r₁ + 1 - r₂ : ℕ) : ℚ) = (r₁ : ℚ) - (r₂ : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at hcast
    rw [hd1, hd2, hd3] at hcast
    linarith
  have hfr0 : ((r₀ + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfr1 : ((r₁ + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfr2 : (r₂.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [yfmThreeRowRat_def]
  field_simp
  linarith

/-! ### Left-Descent Lehmer Code Decrement and Three-Entry Permutation Evaluation -/

/-- If `i : Fin (n - 1)` is a left descent of `σ : Equiv.Perm (Fin n)`, then the Lehmer code of `σ`
at `σ⁻¹ (strandSucc i)` is strictly positive. -/
theorem lehmerCode_pos_of_isLeftDescent {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent σ i) :
    0 < σ.lehmerCode (σ⁻¹ (strandSucc i)) := by
  rw [Equiv.Perm.lehmerCode_def, Finset.card_pos]
  refine ⟨σ⁻¹ (strand i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isLeftDescent_permCoxeterSystem_iff.mp h, ?_⟩⟩
  simp [Fin.lt_def, val_strand, val_strandSucc]

/-- Multiplying `σ : Equiv.Perm (Fin n)` on the left by a left-descent simple reflection `s_i`
decrements the Lehmer code of `σ` at `σ⁻¹ (strandSucc i)` by `1` and leaves all other Lehmer code
entries unchanged. -/
theorem lehmerCode_simple_mul_of_isLeftDescent {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent σ i) (x : Fin n) :
    ((permCoxeterSystem n).simple i * σ).lehmerCode x =
      if x = σ⁻¹ (strandSucc i) then σ.lehmerCode x - 1 else σ.lehmerCode x := by
  rw [permCoxeterSystem_simple]
  set r : Fin n := σ⁻¹ (strandSucc i)
  set s : Fin n := σ⁻¹ (strand i)
  have hrs : r.val < s.val := isLeftDescent_permCoxeterSystem_iff.mp h
  have hσr : (σ r).val = i.val + 1 := by
    have : σ r = strandSucc i := by simp [r]
    simp [this, val_strandSucc]
  have hσs : (σ s).val = i.val := by
    have : σ s = strand i := by simp [s]
    simp [this, val_strand]
  have hval_s : ∀ y : Fin n, (σ y).val = i.val ↔ y.val = s.val := fun y ↦
    ⟨fun hy ↦ congrArg Fin.val (σ.injective (Fin.ext (by omega))),
      fun hy ↦ by rw [Fin.ext hy, hσs]⟩
  have hval_r : ∀ y : Fin n, (σ y).val = i.val + 1 ↔ y.val = r.val := fun y ↦
    ⟨fun hy ↦ congrArg Fin.val (σ.injective (Fin.ext (by omega))),
      fun hy ↦ by rw [Fin.ext hy, hσr]⟩
  split_ifs with hxr
  · subst hxr
    rw [Equiv.Perm.lehmerCode_def, Equiv.Perm.lehmerCode_def]
    have hmem : s ∈ Finset.univ.filter (fun y : Fin n ↦ r < y ∧ σ y < σ r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨hrs, by omega⟩
    have hfilt :
        Finset.univ.filter
            (fun y : Fin n ↦ r < y ∧ (transposition i * σ) y < (transposition i * σ) r) =
          (Finset.univ.filter (fun y : Fin n ↦ r < y ∧ σ y < σ r)).erase s := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Equiv.Perm.mul_apply, Fin.lt_def, val_transposition_apply, hσr]
      have hne_ys : y ≠ s ↔ y.val ≠ s.val := not_congr Fin.ext_iff
      rw [hne_ys]
      have hys := hval_s y
      have hyr := hval_r y
      split_ifs <;> omega
    rw [hfilt, Finset.card_erase_of_mem hmem]
  · rw [Equiv.Perm.lehmerCode_def, Equiv.Perm.lehmerCode_def]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
      Fin.lt_def, val_transposition_apply]
    have hxr_val : x.val ≠ r.val := fun hv ↦ hxr (Fin.ext hv)
    have hxs := hval_s x
    have hxr' := hval_r x
    have hys := hval_s y
    have hyr := hval_r y
    split_ifs <;> omega

/-- For any `σ : Equiv.Perm (Fin n)` and `r : Fin n`, `(σ r).val` equals `σ.lehmerCode r` plus the
number of earlier indices `q < r` with `σ q < σ r`. -/
theorem val_apply_eq_lehmerCode_add_card_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (σ r).val =
      σ.lehmerCode r + (Finset.univ.filter fun q : Fin n ↦ q < r ∧ σ q < σ r).card := by
  rw [Equiv.Perm.lehmerCode_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun q : Fin n ↦ r < q ∧ σ q < σ r)
      (Finset.univ.filter fun q : Fin n ↦ q < r ∧ σ q < σ r) := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    exact lt_asymm h1.1 h2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter fun q : Fin n ↦ r < q ∧ σ q < σ r) ∪
        (Finset.univ.filter fun q : Fin n ↦ q < r ∧ σ q < σ r) =
      Finset.univ.filter fun q : Fin n ↦ σ q < σ r := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hne : q ≠ r := fun heq ↦ by subst heq; exact lt_irrefl _ h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hlt, h⟩
      · exact Or.inl ⟨hgt, h⟩
  rw [hunion, ← Finset.card_image_of_injective _ σ.injective]
  have himg : (Finset.univ.filter fun q : Fin n ↦ σ q < σ r).image σ = Finset.Iio (σ r) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ hq, fun hv ↦ ⟨σ.symm v, by simpa using hv, σ.apply_symm_apply v⟩⟩
  rw [himg, Fin.card_Iio]

theorem val_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) :
    (σ ⟨0, by omega⟩).val = σ.lehmerCode ⟨0, by omega⟩ := by
  rw [val_apply_eq_lehmerCode_add_card_lt]
  have hemp : (Finset.univ.filter fun q : Fin n ↦ q < ⟨0, by omega⟩ ∧ σ q < σ ⟨0, by omega⟩) =
      ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Fin.lt_def]
    omega
  rw [hemp, Finset.card_empty, add_zero]

theorem val_apply_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) :
    (σ ⟨1, by omega⟩).val =
      if σ.lehmerCode ⟨1, by omega⟩ < σ.lehmerCode ⟨0, by omega⟩ then
        σ.lehmerCode ⟨1, by omega⟩
      else
        σ.lehmerCode ⟨1, by omega⟩ + 1 := by
  have h0 := val_apply_zero σ hn
  have h1 := val_apply_eq_lehmerCode_add_card_lt σ ⟨1, by omega⟩
  have hsub :
      (Finset.univ.filter fun q : Fin n ↦ q < ⟨1, by omega⟩ ∧ σ q < σ ⟨1, by omega⟩) =
        ({⟨0, by omega⟩} : Finset (Fin n)).filter (fun q : Fin n ↦ σ q < σ ⟨1, by omega⟩) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.lt_def, Fin.ext_iff]
    exact ⟨fun ⟨hq, hσ⟩ ↦ ⟨by omega, hσ⟩, fun ⟨hq, hσ⟩ ↦ ⟨by omega, hσ⟩⟩
  rw [hsub, Finset.filter_singleton] at h1
  have hcard :
      (if σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ then ({⟨0, by omega⟩} : Finset (Fin n)) else ∅).card =
        if σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ then 1 else 0 := by
    split_ifs <;> rfl
  rw [hcard] at h1
  simp only [Fin.lt_def] at h1
  have hne : (σ ⟨1, by omega⟩).val ≠ (σ ⟨0, by omega⟩).val := fun hv ↦ by
    have heq : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := σ.injective (Fin.ext hv)
    exact Nat.one_ne_zero (congrArg Fin.val heq)
  split_ifs at h1 ⊢ <;> omega

theorem val_apply_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (h : (σ.lehmerCode ⟨1, by omega⟩ ≤ σ.lehmerCode ⟨0, by omega⟩ ∧
          σ.lehmerCode ⟨0, by omega⟩ ≤ σ.lehmerCode ⟨2, by omega⟩) ∨
        (σ.lehmerCode ⟨1, by omega⟩ < σ.lehmerCode ⟨0, by omega⟩ ∧
          σ.lehmerCode ⟨0, by omega⟩ ≤ σ.lehmerCode ⟨2, by omega⟩ + 1)) :
    (σ ⟨2, by omega⟩).val = σ.lehmerCode ⟨2, by omega⟩ + 2 := by
  have h0 := val_apply_zero σ hn
  have h1 := val_apply_one σ hn
  have h2 := val_apply_eq_lehmerCode_add_card_lt σ ⟨2, by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hsub :
      (Finset.univ.filter fun q : Fin n ↦ q < i₂ ∧ σ q < σ i₂) =
        ({i₀, i₁} : Finset (Fin n)).filter (fun q : Fin n ↦ σ q < σ i₂) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, i₀, i₁, i₂]
    exact ⟨fun ⟨hq, hσ⟩ ↦ ⟨by omega, hσ⟩, fun ⟨hq, hσ⟩ ↦ ⟨by omega, hσ⟩⟩
  rw [hsub, Finset.filter_insert, Finset.filter_singleton] at h2
  have hcard :
      (if σ i₀ < σ i₂ then
          insert i₀ (if σ i₁ < σ i₂ then ({i₁} : Finset (Fin n)) else ∅)
        else
          if σ i₁ < σ i₂ then ({i₁} : Finset (Fin n)) else ∅).card =
        (if σ i₀ < σ i₂ then 1 else 0) +
          (if σ i₁ < σ i₂ then 1 else 0) := by
    have h01 : i₀ ≠ i₁ := fun heq ↦ Nat.zero_ne_one (congrArg Fin.val heq)
    split_ifs <;> simp [h01]
  rw [hcard] at h2
  simp only [Fin.lt_def] at h2
  have hne02 : (σ i₂).val ≠ (σ i₀).val := fun hv ↦
    (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val (σ.injective (Fin.ext hv)))
  have hne12 : (σ i₂).val ≠ (σ i₁).val := fun hv ↦
    (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val (σ.injective (Fin.ext hv)))
  change (σ i₀).val = σ.lehmerCode i₀ at h0
  change (σ i₁).val =
    if σ.lehmerCode i₁ < σ.lehmerCode i₀ then σ.lehmerCode i₁ else σ.lehmerCode i₁ + 1 at h1
  change (σ i₂).val =
    σ.lehmerCode i₂ +
      ((if (σ i₀).val < (σ i₂).val then 1 else 0) +
        (if (σ i₁).val < (σ i₂).val then 1 else 0)) at h2
  change (σ.lehmerCode i₁ ≤ σ.lehmerCode i₀ ∧ σ.lehmerCode i₀ ≤ σ.lehmerCode i₂) ∨
    (σ.lehmerCode i₁ < σ.lehmerCode i₀ ∧ σ.lehmerCode i₀ ≤ σ.lehmerCode i₂ + 1) at h
  change (σ i₂).val = σ.lehmerCode i₂ + 2
  split_ifs at h1 h2 <;> omega

/-! ### Rothe Rows and Right Inversion Diagrams for Three-Pile Permutations -/

theorem mem_rotheRow_iff_lt_and_forall_lt_ne {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i v : Fin n) :
    v ∈ rotheRow σ i ↔ v.val < (σ i).val ∧ ∀ q : Fin n, q.val < i.val → v.val ≠ (σ q).val := by
  rw [mem_rotheRow_iff, Fin.lt_def, Fin.lt_def]
  constructor
  · rintro ⟨hlt, hgt⟩
    refine ⟨hlt, fun q hqi hvq ↦ ?_⟩
    have hq_eq : σ.symm v = q := σ.injective (by rw [σ.apply_symm_apply]; exact Fin.ext hvq)
    omega
  · rintro ⟨hlt, hall⟩
    refine ⟨hlt, ?_⟩
    by_contra hnot
    have hle : (σ.symm v).val ≤ i.val := Nat.le_of_not_gt hnot
    rcases Nat.eq_or_lt_of_le hle with heq | hlt_q
    · have hv : v = σ i := by rw [← Fin.ext heq, σ.apply_symm_apply]
      omega
    · exact hall (σ.symm v) hlt_q (by rw [σ.apply_symm_apply])

theorem rotheRow_eq_empty_of_lehmerCode_eq_zero {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (h : σ.lehmerCode i = 0) :
    rotheRow σ i = ∅ := by
  rw [← Finset.card_eq_zero, card_rotheRow, h]

theorem nested_of_four_chain {n : ℕ} {R : Fin n → Finset (Fin n)}
    {S₁ S₂ S₃ : Finset (Fin n)} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃)
    (hR : ∀ i : Fin n, R i = ∅ ∨ R i = S₁ ∨ R i = S₂ ∨ R i = S₃) :
    ∀ i₁ i₂ : Fin n, R i₁ ⊆ R i₂ ∨ R i₂ ⊆ R i₁ := by
  intro i₁ i₂
  have h₁₃ : S₁ ⊆ S₃ := h₁₂.trans h₂₃
  rcases hR i₁ with h₁ | h₁ | h₁ | h₁ <;>
    rcases hR i₂ with h₂ | h₂ | h₂ | h₂ <;>
    rw [h₁, h₂]
  all_goals
    first
    | exact Or.inl (Finset.empty_subset _)
    | exact Or.inr (Finset.empty_subset _)
    | exact Or.inl Subset.rfl
    | exact Or.inl h₁₂
    | exact Or.inr h₁₂
    | exact Or.inl h₂₃
    | exact Or.inr h₂₃
    | exact Or.inl h₁₃
    | exact Or.inr h₁₃

theorem rightInversionDiagram_eq_ofRowLensFin_three {n r₀ r₁ r₂ : ℕ}
    (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) (h₀₁ : r₁ ≤ r₀) (h₁₂ : r₂ ≤ r₁)
    (hzero : ∀ i : Fin n, 3 ≤ i.val → σ.lehmerCode i = 0)
    (hcount : ∀ k : ℕ,
      (if k < σ.lehmerCode ⟨0, by omega⟩ then 1 else 0) +
        (if k < σ.lehmerCode ⟨1, by omega⟩ then 1 else 0) +
        (if k < σ.lehmerCode ⟨2, by omega⟩ then 1 else 0) =
      (if k < r₀ then 1 else 0) + (if k < r₁ then 1 else 0) + (if k < r₂ then 1 else 0)) :
    rightInversionDiagram σ =
      YoungDiagram.ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hcol : ∀ k : ℕ,
      (rightInversionDiagram σ).colLen k =
        (if k < r₀ then 1 else 0) + (if k < r₁ then 1 else 0) + (if k < r₂ then 1 else 0) := by
    intro k
    rw [colLen_rightInversionDiagram, ← hcount k]
    have hsub :
        (Finset.univ.filter fun i : Fin n ↦ k < σ.lehmerCode i) =
          ({i₀, i₁, i₂} : Finset (Fin n)).filter (fun i : Fin n ↦ k < σ.lehmerCode i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i₀, i₁, i₂]
      refine ⟨fun hk ↦ ?_, fun ⟨_, hk⟩ ↦ hk⟩
      by_contra hnot
      have hge : 3 ≤ i.val := by omega
      rw [hzero i hge] at hk
      omega
    rw [hsub, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have h01 : i₀ ≠ i₁ := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
    have h02 : i₀ ≠ i₂ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h)
    have h12 : i₁ ≠ i₂ := fun h ↦ (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
    split_ifs <;> simp [h01, h02, h12]
  refine YoungDiagram.ext (Finset.ext fun ⟨r, k⟩ ↦ ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_rowLen, hcol k]
  by_cases hr : r < 3
  · have hrow := YoungDiagram.rowLen_ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂) ⟨r, hr⟩
    change (YoungDiagram.ofRowLensFin ![r₀, r₁, r₂] (antitone_vecThree h₀₁ h₁₂)).rowLen r =
      ![r₀, r₁, r₂] ⟨r, hr⟩ at hrow
    rw [hrow]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · change 0 < _ ↔ k < r₀
      split_ifs <;> omega
    · change 1 < _ ↔ k < r₁
      split_ifs <;> omega
    · change 2 < _ ↔ k < r₂
      split_ifs <;> omega
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_gt hr)]
    split_ifs <;> omega

end Papers.arxiv_2406_15980
