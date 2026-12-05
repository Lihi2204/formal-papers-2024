module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif Ahsan, Xiran Liu, Noah A. Rosenberg,
   "Combinatorics of a dissimilarity measure for pairs of draws from discrete probability
   vectors on finite sets of objects", arXiv:2410.00221, https://arxiv.org/abs/2410.00221.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00221.IdentityStates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Exact Enumeration of Identity States

This module formalizes the exact enumeration counts for identity states $|\mathcal{C}_I^K|$
from Zarif Ahsan, Xiran Liu, and Noah A. Rosenberg, *Combinatorics of a dissimilarity measure for
pairs of draws from discrete probability vectors on finite sets of objects* (`arXiv:2410.00221`),
including the stabilized counts $|\mathcal{C}_{2K}^K| = 2, 7, 21, 66, 192, 565$ for
$1 \le K \le 6$ and every entry of the enumeration table for $1 \le K \le 6$ and $1 \le I \le 2K$.

## Main declarations

* `Papers.arxiv_2410_00221.countMatrixAux`, `Papers.arxiv_2410_00221.matrixPairs`,
  `Papers.arxiv_2410_00221.countMatrix`,
  `Papers.arxiv_2410_00221.card_multiplicityMatrix_eq_countMatrix`: computable recursive
  counter for $(K+1) \times (K+1)$ multiplicity matrices in $\mathcal{M}_{I,K}$ and proof that
  it equals `Fintype.card (MultiplicityMatrix K I)`.
* `Papers.arxiv_2410_00221.symmWeightI`, `Papers.arxiv_2410_00221.symmWeightK`,
  `Papers.arxiv_2410_00221.countSymmMatrixAux`, `Papers.arxiv_2410_00221.symmPairs`,
  `Papers.arxiv_2410_00221.countSymmMatrix`,
  `Papers.arxiv_2410_00221.card_symmMultiplicityMatrix_eq_countSymmMatrix`: computable recursive
  counter for transpose-invariant multiplicity matrices and proof that it equals
  `Fintype.card { M : MultiplicityMatrix K I // M.transpose = M }`.
* `Papers.arxiv_2410_00221.two_mul_card_identityState_eq_count`,
  `Papers.arxiv_2410_00221.card_identityState_eq_count_div_two`: exact computable formula
  $|\mathcal{C}_I^K| = (\mathrm{countMatrix}\,K\,I + \mathrm{countSymmMatrix}\,K\,I) / 2$.
* `Papers.arxiv_2410_00221.card_identityState_stabilized_k1` through
  `Papers.arxiv_2410_00221.card_identityState_stabilized_k6`,
  `Papers.arxiv_2410_00221.card_identityState_two_mul_le_k1` through
  `Papers.arxiv_2410_00221.card_identityState_two_mul_le_k6`,
  `Papers.arxiv_2410_00221.stabilized_identityState_counts`: exact stabilized values
  $|\mathcal{C}_I^K| = |\mathcal{C}_{2K}^K| = 2, 7, 21, 66, 192, 565$ for $1 \le K \le 6$ and
  all $I \ge 2K$.
* `Papers.arxiv_2410_00221.table5_k1` through `Papers.arxiv_2410_00221.table5_k6`,
  `Papers.arxiv_2410_00221.table5_counts`: exact values of $|\mathcal{C}_I^K|$ for all
  $1 \le K \le 6$ and $1 \le I \le 2K$.

## Source correspondence

* `main-arxivVersion.tex`:
  * Section `\label{sec:enumeration}` (stabilized identity-state counts
    $|\mathcal{C}_{2K}^K| = 2, 7, 21, 66, 192, 565$ for $K = 1, 2, 3, 4, 5, 6$, line 261)
  * Table `\label{tab:5}` (all 42 values of $|\mathcal{C}_I^K|$ for $1 \le K \le 6$ and
    $1 \le I \le 2K$, lines 333–350)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_00221

/-! ### 1. Computable Multiplicity-Matrix Enumeration -/

section MatrixCounting

/-- Fast kernel-friendly minimum of two natural numbers via `Nat.ble`. -/
def natMin (x y : ℕ) : ℕ :=
  match Nat.ble x y with
  | true => x
  | false => y

private lemma natMin_eq (x y : ℕ) : natMin x y = min x y := by
  by_cases h : x ≤ y
  · rw [natMin, Nat.ble_eq.mpr h, min_eq_left h]
  · have hble : Nat.ble x y = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [natMin, hble, min_eq_right (le_of_not_ge h)]

/-- Fast kernel-friendly upper bound `if x = 0 then remI else remX / x`. -/
def divOrRem (remI remX x : ℕ) : ℕ :=
  match x with
  | 0 => remI
  | _ => remX / x

private lemma divOrRem_eq (remI remX x : ℕ) :
    divOrRem remI remX x = if x = 0 then remI else remX / x := by
  cases x <;> rfl

/-- Recursive helper for summing `f 0 + ... + f (n - 1)`. -/
def sumRangeAux (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => f 0
  | n + 1 => sumRangeAux f n + f n

private lemma sumRangeAux_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeAux f n = (Finset.range n).sum f := by
  induction n with
  | zero => simp [sumRangeAux]
  | succ k ih =>
    rcases k with _ | k'
    · simp [sumRangeAux]
    · change sumRangeAux f (k' + 1) + f (k' + 1) = (Finset.range (k' + 1 + 1)).sum f
      rw [ih]
      simp [Finset.sum_range_succ]

private lemma bool_pair_match (p q : Bool) (x y : ℕ) :
    (match p, q with | true, true => x | _, _ => y) =
      if p = true ∧ q = true then x else y := by
  cases p <;> cases q <;> rfl

/-- Recursive counter of nonnegative integer assignments to pairs `(a, b) ∈ ps` with total
entry sum at most `remI`, row-weighted sum `remA`, and column-weighted sum `remB`. -/
def countMatrixAux (ps : List (ℕ × ℕ)) (remI remA remB : ℕ) : ℕ :=
  match remA, remB with
  | 0, 0 => 1
  | _, _ =>
    match remI with
    | 0 => 0
    | _ =>
      match ps with
      | [] => 0
      | (a, b) :: rest =>
        match Nat.ble a remA, Nat.ble b remB with
        | true, true =>
          let maxC := natMin remI (natMin (divOrRem remI remA a) (divOrRem remI remB b))
          sumRangeAux
            (fun c => countMatrixAux rest (remI - c) (remA - c * a) (remB - c * b))
            (maxC + 1)
        | _, _ => countMatrixAux rest remI remA remB

private lemma countMatrixAux_zero_ab (ps : List (ℕ × ℕ)) (remI : ℕ) :
    countMatrixAux ps remI 0 0 = 1 := by
  cases ps <;> rfl

private lemma countMatrixAux_zero_i (ps : List (ℕ × ℕ)) {remA remB : ℕ}
    (hAB : ¬ (remA = 0 ∧ remB = 0)) :
    countMatrixAux ps 0 remA remB = 0 := by
  rcases remA with _ | a <;> rcases remB with _ | b
  · exact absurd ⟨rfl, rfl⟩ hAB
  · cases ps <;> rfl
  · cases ps <;> rfl
  · cases ps <;> rfl

private lemma countMatrixAux_nil (remI remA remB : ℕ) (hAB : ¬ (remA = 0 ∧ remB = 0)) :
    countMatrixAux [] remI remA remB = 0 := by
  rcases remA with _ | a <;> rcases remB with _ | b
  · exact absurd ⟨rfl, rfl⟩ hAB
  · rcases remI with _ | i <;> rfl
  · rcases remI with _ | i <;> rfl
  · rcases remI with _ | i <;> rfl

private lemma countMatrixAux_cons (a b : ℕ) (rest : List (ℕ × ℕ)) (remI remA remB : ℕ)
    (hAB : ¬ (remA = 0 ∧ remB = 0)) (hI : remI ≠ 0) :
    countMatrixAux ((a, b) :: rest) remI remA remB =
      if remA < a ∨ remB < b then countMatrixAux rest remI remA remB
      else
        let maxC := min remI
          (min (if a = 0 then remI else remA / a) (if b = 0 then remI else remB / b))
        (Finset.range (maxC + 1)).sum fun c =>
          countMatrixAux rest (remI - c) (remA - c * a) (remB - c * b) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hI
  have hcond : (Nat.ble a remA = true ∧ Nat.ble b remB = true) ↔ ¬ (remA < a ∨ remB < b) := by
    simp only [Nat.ble_eq]
    omega
  have hbody :
      (match Nat.ble a remA, Nat.ble b remB with
        | true, true =>
          let maxC := natMin (i + 1) (natMin (divOrRem (i + 1) remA a) (divOrRem (i + 1) remB b))
          sumRangeAux
            (fun c => countMatrixAux rest (i + 1 - c) (remA - c * a) (remB - c * b))
            (maxC + 1)
        | _, _ => countMatrixAux rest (i + 1) remA remB) =
      if remA < a ∨ remB < b then countMatrixAux rest (i + 1) remA remB
      else
        let maxC := min (i + 1)
          (min (if a = 0 then i + 1 else remA / a) (if b = 0 then i + 1 else remB / b))
        (Finset.range (maxC + 1)).sum fun c =>
          countMatrixAux rest (i + 1 - c) (remA - c * a) (remB - c * b) := by
    rw [bool_pair_match]
    by_cases hlt : remA < a ∨ remB < b
    · have hnot : ¬ (Nat.ble a remA = true ∧ Nat.ble b remB = true) := by
        rw [hcond]; exact not_not.mpr hlt
      rw [ite_eq_right hnot, ite_eq_left hlt]
    · have hyes : Nat.ble a remA = true ∧ Nat.ble b remB = true := hcond.mpr hlt
      rw [ite_eq_left hyes, ite_eq_right hlt]
      dsimp only
      rw [natMin_eq, natMin_eq, divOrRem_eq, divOrRem_eq, sumRangeAux_eq]
  rcases remA with _ | a' <;> rcases remB with _ | b'
  · exact absurd ⟨rfl, rfl⟩ hAB
  · exact hbody
  · exact hbody
  · exact hbody

/-- Ordered list of nonzero index pairs `(a, b) ∈ {0, ..., K}² \ {(0, 0)}` used to enumerate
multiplicity matrices. -/
def matrixPairs (K : ℕ) : List (ℕ × ℕ) :=
  ((List.range (K + 1)).reverse ×ˢ (List.range (K + 1)).reverse).filter
    fun p => p.1 ≠ 0 ∨ p.2 ≠ 0

/-- Exact number of $(K+1) \times (K+1)$ multiplicity matrices in $\mathcal{M}_{I,K}$. -/
def countMatrix (K I : ℕ) : ℕ :=
  countMatrixAux (matrixPairs K) I K K

private lemma matrixPairs_nodup (K : ℕ) : (matrixPairs K).Nodup := by
  have hrev : (List.range (K + 1)).reverse.Nodup :=
    List.nodup_reverse.mpr List.nodup_range
  exact (hrev.product hrev).filter _

private lemma mem_matrixPairs (K : ℕ) (p : ℕ × ℕ) :
    p ∈ matrixPairs K ↔ p.1 ≤ K ∧ p.2 ≤ K ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0) := by
  rcases p with ⟨a, b⟩
  simp only [matrixPairs, List.mem_filter, List.mem_product, List.mem_reverse, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq, and_assoc]

private abbrev NonzeroEntryMap (ps : List (ℕ × ℕ)) (remI remA remB : ℕ) : Type :=
  { f : ℕ × ℕ → ℕ //
    (∀ p, p ∉ ps → f p = 0) ∧
    (∑ p ∈ ps.toFinset, f p ≤ remI) ∧
    (∑ p ∈ ps.toFinset, p.1 * f p = remA) ∧
    (∑ p ∈ ps.toFinset, p.2 * f p = remB) }

private def nonzeroEntryMapEquiv (ps : List (ℕ × ℕ)) (remI remA remB : ℕ) :
    NonzeroEntryMap ps remI remA remB ≃
      { g : ps.toFinset → Fin (remI + 1) //
        (∑ p : ps.toFinset, (g p : ℕ) ≤ remI) ∧
        (∑ p : ps.toFinset, p.1.1 * (g p : ℕ) = remA) ∧
        (∑ p : ps.toFinset, p.1.2 * (g p : ℕ) = remB) } where
  toFun f :=
    ⟨fun p => ⟨f.1 p.1, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) p.2).trans f.2.2.1)⟩,
      ⟨by rw [Finset.sum_coe_sort ps.toFinset fun p => f.1 p]; exact f.2.2.1,
       by rw [Finset.sum_coe_sort ps.toFinset fun p => p.1 * f.1 p]; exact f.2.2.2.1,
       by rw [Finset.sum_coe_sort ps.toFinset fun p => p.2 * f.1 p]; exact f.2.2.2.2⟩⟩
  invFun g :=
    ⟨fun p => if hp : p ∈ ps.toFinset then (g.1 ⟨p, hp⟩ : ℕ) else 0,
      ⟨fun p hp => dite_eq_right (by simpa only [List.mem_toFinset] using hp),
       by
         have hsum : (∑ p ∈ ps.toFinset,
             if hp : p ∈ ps.toFinset then (g.1 ⟨p, hp⟩ : ℕ) else 0) =
             ∑ p : ps.toFinset, (g.1 p : ℕ) := by
           rw [← Finset.sum_coe_sort ps.toFinset]
           exact Finset.sum_congr rfl fun p _ => dite_eq_left p.2
         rw [hsum]; exact g.2.1,
       by
         have hsum : (∑ p ∈ ps.toFinset, p.1 *
             if hp : p ∈ ps.toFinset then (g.1 ⟨p, hp⟩ : ℕ) else 0) =
             ∑ p : ps.toFinset, p.1.1 * (g.1 p : ℕ) := by
           rw [← Finset.sum_coe_sort ps.toFinset]
           exact Finset.sum_congr rfl fun p _ => by rw [dite_eq_left p.2]
         rw [hsum]; exact g.2.2.1,
       by
         have hsum : (∑ p ∈ ps.toFinset, p.2 *
             if hp : p ∈ ps.toFinset then (g.1 ⟨p, hp⟩ : ℕ) else 0) =
             ∑ p : ps.toFinset, p.1.2 * (g.1 p : ℕ) := by
           rw [← Finset.sum_coe_sort ps.toFinset]
           exact Finset.sum_congr rfl fun p _ => by rw [dite_eq_left p.2]
         rw [hsum]; exact g.2.2.2⟩⟩
  left_inv f := by
    ext p; dsimp only
    by_cases hp : p ∈ ps.toFinset
    · exact dite_eq_left hp
    · rw [dite_eq_right hp]; exact (f.2.1 p (by simpa only [List.mem_toFinset] using hp)).symm
  right_inv g := by
    ext ⟨p, hp⟩; dsimp only; exact dite_eq_left hp

private instance instFintypeNonzeroEntryMap (ps : List (ℕ × ℕ)) (remI remA remB : ℕ) :
    Fintype (NonzeroEntryMap ps remI remA remB) :=
  Fintype.ofEquiv _ (nonzeroEntryMapEquiv ps remI remA remB).symm

private lemma le_matrixMaxC_iff (remI remA remB a b c : ℕ) :
    c ≤ remI ∧ c * a ≤ remA ∧ c * b ≤ remB ↔
      c ≤ min remI
        (min (if a = 0 then remI else remA / a) (if b = 0 then remI else remB / b)) := by
  rw [le_min_iff, le_min_iff]
  have ha : c ≤ remI ∧ c * a ≤ remA ↔ c ≤ remI ∧ c ≤ if a = 0 then remI else remA / a := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [ite_eq_right ha0, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha0)]
  have hb : c ≤ remI ∧ c * b ≤ remB ↔ c ≤ remI ∧ c ≤ if b = 0 then remI else remB / b := by
    by_cases hb0 : b = 0
    · subst hb0; simp
    · rw [ite_eq_right hb0, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb0)]
  tauto

private lemma matrixMaxC_eq_zero_of_lt {remI remA remB a b : ℕ} (h : remA < a ∨ remB < b) :
    min remI (min (if a = 0 then remI else remA / a) (if b = 0 then remI else remB / b)) = 0 := by
  rcases h with ha | hb
  · have ha0 : a ≠ 0 := by omega
    simp [ite_eq_right ha0, Nat.div_eq_of_lt ha]
  · have hb0 : b ≠ 0 := by omega
    simp [ite_eq_right hb0, Nat.div_eq_of_lt hb]

private lemma card_nonzeroEntryMap_zero_ab (ps : List (ℕ × ℕ))
    (hnonzero : ∀ p ∈ ps, p.1 ≠ 0 ∨ p.2 ≠ 0) (remI : ℕ) :
    Fintype.card (NonzeroEntryMap ps remI 0 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun _ => 0, fun _ _ => rfl, by simp, by simp, by simp⟩, fun f => ?_⟩
  ext p
  by_cases hp : p ∈ ps
  · have hp' : p ∈ ps.toFinset := List.mem_toFinset.mpr hp
    have h1 : p.1 * f.1 p = 0 := Finset.sum_eq_zero_iff.mp f.2.2.2.1 p hp'
    have h2 : p.2 * f.1 p = 0 := Finset.sum_eq_zero_iff.mp f.2.2.2.2 p hp'
    rcases hnonzero p hp with ha | hb
    · exact (mul_eq_zero.mp h1).resolve_left ha
    · exact (mul_eq_zero.mp h2).resolve_left hb
  · exact f.2.1 p hp

private lemma isEmpty_nonzeroEntryMap_zero_i (ps : List (ℕ × ℕ)) {remA remB : ℕ}
    (hAB : ¬ (remA = 0 ∧ remB = 0)) :
    IsEmpty (NonzeroEntryMap ps 0 remA remB) := by
  refine ⟨fun f => hAB ⟨?_, ?_⟩⟩
  · have hzero : ∀ p ∈ ps.toFinset, f.1 p = 0 := fun p hp =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp).trans f.2.2.1)
    rw [← f.2.2.2.1]
    exact Finset.sum_eq_zero fun p hp => by rw [hzero p hp, mul_zero]
  · have hzero : ∀ p ∈ ps.toFinset, f.1 p = 0 := fun p hp =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp).trans f.2.2.1)
    rw [← f.2.2.2.2]
    exact Finset.sum_eq_zero fun p hp => by rw [hzero p hp, mul_zero]

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {x y : Σ a : α, { b : β // P a b }} (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a₁, ⟨b₁, hp₁⟩⟩
  rcases y with ⟨a₂, ⟨b₂, hp₂⟩⟩
  dsimp only at h₁ h₂
  subst h₁
  subst h₂
  rfl

private lemma card_nonzeroEntryMap_eq (ps : List (ℕ × ℕ)) (hnodup : ps.Nodup)
    (hnonzero : ∀ p ∈ ps, p.1 ≠ 0 ∨ p.2 ≠ 0) (remI remA remB : ℕ) :
    Fintype.card (NonzeroEntryMap ps remI remA remB) = countMatrixAux ps remI remA remB := by
  induction ps generalizing remI remA remB with
  | nil =>
    by_cases hAB : remA = 0 ∧ remB = 0
    · rcases hAB with ⟨rfl, rfl⟩
      rw [card_nonzeroEntryMap_zero_ab [] hnonzero remI, countMatrixAux_zero_ab]
    · have hempty : IsEmpty (NonzeroEntryMap [] remI remA remB) :=
        ⟨fun f => hAB ⟨by simpa using f.2.2.2.1.symm, by simpa using f.2.2.2.2.symm⟩⟩
      rw [Fintype.card_eq_zero, countMatrixAux_nil remI remA remB hAB]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    have hab_not_mem : (a, b) ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hrest_nz : ∀ p ∈ rest, p.1 ≠ 0 ∨ p.2 ≠ 0 :=
      fun p hp => hnonzero p (List.mem_cons_of_mem _ hp)
    by_cases hAB : remA = 0 ∧ remB = 0
    · rcases hAB with ⟨rfl, rfl⟩
      rw [card_nonzeroEntryMap_zero_ab ((a, b) :: rest) hnonzero remI, countMatrixAux_zero_ab]
    · by_cases hI : remI = 0
      · subst hI
        have hempty := isEmpty_nonzeroEntryMap_zero_i ((a, b) :: rest) hAB
        rw [Fintype.card_eq_zero, countMatrixAux_zero_i ((a, b) :: rest) hAB]
      · have hab_not_fin : (a, b) ∉ rest.toFinset := by
          simpa only [List.mem_toFinset] using hab_not_mem
        let maxC := min remI
          (min (if a = 0 then remI else remA / a) (if b = 0 then remI else remB / b))
        let e : NonzeroEntryMap ((a, b) :: rest) remI remA remB ≃
            Σ c : Fin (maxC + 1),
              NonzeroEntryMap rest (remI - c.1) (remA - c.1 * a) (remB - c.1 * b) :=
          { toFun := fun f =>
              let c := f.1 (a, b)
              have hsumI : c + ∑ p ∈ rest.toFinset, f.1 p ≤ remI := by
                simpa only [List.toFinset_cons, Finset.sum_insert hab_not_fin] using f.2.2.1
              have hsumA : a * c + ∑ p ∈ rest.toFinset, p.1 * f.1 p = remA := by
                simpa only [List.toFinset_cons, Finset.sum_insert hab_not_fin] using f.2.2.2.1
              have hsumB : b * c + ∑ p ∈ rest.toFinset, p.2 * f.1 p = remB := by
                simpa only [List.toFinset_cons, Finset.sum_insert hab_not_fin] using f.2.2.2.2
              have hci : c ≤ remI := Nat.le_trans (Nat.le_add_right _ _) hsumI
              have hca : c * a ≤ remA := by
                rw [mul_comm]; exact Nat.le_trans (Nat.le_add_right _ _) hsumA.le
              have hcb : c * b ≤ remB := by
                rw [mul_comm]; exact Nat.le_trans (Nat.le_add_right _ _) hsumB.le
              have hc_le : c ≤ maxC :=
                (le_matrixMaxC_iff remI remA remB a b c).mp ⟨hci, hca, hcb⟩
              let f' : ℕ × ℕ → ℕ := fun p => if p = (a, b) then 0 else f.1 p
              have hf'_rest : ∀ p ∈ rest.toFinset, f' p = f.1 p := fun p hp =>
                ite_eq_right (fun h => by subst h; exact hab_not_fin hp)
              ⟨⟨c, Nat.lt_succ_of_le hc_le⟩,
                ⟨f',
                  ⟨fun p hp => by
                     dsimp only [f']
                     by_cases h : p = (a, b)
                     · exact ite_eq_left h
                     · rw [ite_eq_right h]; exact f.2.1 p (by simp [h, hp]),
                   by
                     rw [Finset.sum_congr rfl hf'_rest]
                     exact Nat.le_sub_of_add_le' hsumI,
                   by
                     rw [Finset.sum_congr rfl fun p hp => by rw [hf'_rest p hp], mul_comm c a]
                     exact Nat.eq_sub_of_add_eq' hsumA,
                   by
                     rw [Finset.sum_congr rfl fun p hp => by rw [hf'_rest p hp], mul_comm c b]
                     exact Nat.eq_sub_of_add_eq' hsumB⟩⟩⟩
            invFun := fun ⟨c, f'⟩ =>
              have hc_bounds : c.1 ≤ remI ∧ c.1 * a ≤ remA ∧ c.1 * b ≤ remB :=
                (le_matrixMaxC_iff remI remA remB a b c.1).mpr (Nat.lt_succ_iff.mp c.2)
              let f : ℕ × ℕ → ℕ := fun p => if p = (a, b) then c.1 else f'.1 p
              have hf_rest : ∀ p ∈ rest.toFinset, f p = f'.1 p := fun p hp =>
                ite_eq_right (fun h => by subst h; exact hab_not_fin hp)
              ⟨f,
                ⟨fun p hp => by
                   have hne : p ≠ (a, b) := fun h => hp (h ▸ List.mem_cons_self)
                   have hnot : p ∉ rest := fun h => hp (List.mem_cons_of_mem _ h)
                   dsimp only [f]; rw [ite_eq_right hne]; exact f'.2.1 p hnot,
                 by
                   rw [List.toFinset_cons, Finset.sum_insert hab_not_fin]
                   have hfab : f (a, b) = c.1 := ite_eq_left rfl
                   have hrest : ∑ p ∈ rest.toFinset, f p ≤ remI - c.1 := by
                     rw [Finset.sum_congr rfl hf_rest]; exact f'.2.2.1
                   rw [hfab]
                   exact (Nat.add_le_add_left hrest c.1).trans_eq (Nat.add_sub_of_le hc_bounds.1),
                 by
                   rw [List.toFinset_cons, Finset.sum_insert hab_not_fin]
                   have hfab : f (a, b) = c.1 := ite_eq_left rfl
                   have hrest : ∑ p ∈ rest.toFinset, p.1 * f p = remA - c.1 * a := by
                     rw [Finset.sum_congr rfl fun p hp => by rw [hf_rest p hp]]
                     exact f'.2.2.2.1
                   rw [hfab, hrest, mul_comm a c.1, Nat.add_sub_of_le hc_bounds.2.1],
                 by
                   rw [List.toFinset_cons, Finset.sum_insert hab_not_fin]
                   have hfab : f (a, b) = c.1 := ite_eq_left rfl
                   have hrest : ∑ p ∈ rest.toFinset, p.2 * f p = remB - c.1 * b := by
                     rw [Finset.sum_congr rfl fun p hp => by rw [hf_rest p hp]]
                     exact f'.2.2.2.2
                   rw [hfab, hrest, mul_comm b c.1, Nat.add_sub_of_le hc_bounds.2.2]⟩⟩
            left_inv := fun f => by
              ext p
              change (if p = (a, b) then f.1 (a, b) else if p = (a, b) then 0 else f.1 p) = f.1 p
              by_cases h : p = (a, b)
              · subst h; exact ite_eq_left rfl
              · rw [ite_eq_right h, ite_eq_right h]
            right_inv := fun ⟨⟨c, hc⟩, f'⟩ => by
              refine sigma_subtype_ext (Fin.ext (ite_eq_left rfl)) ?_
              funext p
              change (if p = (a, b) then 0 else if p = (a, b) then c else f'.1 p) = f'.1 p
              by_cases h : p = (a, b)
              · subst h; rw [ite_eq_left rfl]; exact (f'.2.1 (a, b) hab_not_mem).symm
              · rw [ite_eq_right h, ite_eq_right h] }
        have hcard : Fintype.card (NonzeroEntryMap ((a, b) :: rest) remI remA remB) =
            (Finset.range (maxC + 1)).sum fun c =>
              countMatrixAux rest (remI - c) (remA - c * a) (remB - c * b) := by
          rw [Fintype.card_congr e, Fintype.card_sigma,
            Fin.sum_univ_eq_sum_range
              (fun c => Fintype.card (NonzeroEntryMap rest (remI - c) (remA - c * a)
                (remB - c * b)))]
          refine Finset.sum_congr rfl fun c _ => ?_
          exact ih hrest_nodup hrest_nz (remI - c) (remA - c * a) (remB - c * b)
        rw [hcard, countMatrixAux_cons a b rest remI remA remB hAB hI]
        dsimp only
        by_cases hlt : remA < a ∨ remB < b
        · rw [ite_eq_left hlt]
          dsimp only [maxC]
          rw [matrixMaxC_eq_zero_of_lt hlt]
          simp
        · rw [ite_eq_right hlt]

private def toNatPair (K : ℕ) : Fin (K + 1) × Fin (K + 1) ↪ ℕ × ℕ where
  toFun ab := (ab.1.val, ab.2.val)
  inj' _ _ h := Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private lemma map_erase_zero_toNatPair (K : ℕ) :
    (Finset.univ.erase ((0, 0) : Fin (K + 1) × Fin (K + 1))).map (toNatPair K) =
      (matrixPairs K).toFinset := by
  ext ⟨a, b⟩
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, ne_eq, Prod.ext_iff,
    Fin.ext_iff, Fin.val_zero, not_and_or, and_true, toNatPair, List.mem_toFinset, mem_matrixPairs]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl, rfl⟩
    exact ⟨Nat.lt_succ_iff.mp x.isLt, Nat.lt_succ_iff.mp y.isLt, hxy⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨(⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩), hab, rfl, rfl⟩

private lemma sum_matrix_eq (K : ℕ) (G : Fin (K + 1) × Fin (K + 1) → ℕ) (F : ℕ × ℕ → ℕ)
    (hGF : ∀ a b : Fin (K + 1), a.val ≠ 0 ∨ b.val ≠ 0 → G (a, b) = F (a.val, b.val)) :
    (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), G (a, b)) =
      G (0, 0) + ∑ p ∈ (matrixPairs K).toFinset, F p ∧
    (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (a : ℕ) * G (a, b)) =
      ∑ p ∈ (matrixPairs K).toFinset, p.1 * F p ∧
    (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (b : ℕ) * G (a, b)) =
      ∑ p ∈ (matrixPairs K).toFinset, p.2 * F p := by
  let S : Finset (Fin (K + 1) × Fin (K + 1)) := Finset.univ.erase (0, 0)
  have hS : ∀ ab ∈ S, ab.1.val ≠ 0 ∨ ab.2.val ≠ 0 := by
    intro ab hab
    rw [Finset.mem_erase, ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_zero,
      not_and_or] at hab
    exact hab.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← Fintype.sum_prod_type G,
      ← Finset.insert_erase (Finset.mem_univ ((0, 0) : Fin (K + 1) × Fin (K + 1))),
      Finset.sum_insert (Finset.notMem_erase _ _), ← map_erase_zero_toNatPair K, Finset.sum_map]
    congr 1
    exact Finset.sum_congr rfl fun ab hab => hGF ab.1 ab.2 (hS ab hab)
  · rw [← Fintype.sum_prod_type (fun ab : Fin (K + 1) × Fin (K + 1) => (ab.1 : ℕ) * G ab),
      ← Finset.insert_erase (Finset.mem_univ ((0, 0) : Fin (K + 1) × Fin (K + 1))),
      Finset.sum_insert (Finset.notMem_erase _ _), ← map_erase_zero_toNatPair K, Finset.sum_map]
    simp only [Fin.val_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun ab hab => by rw [hGF ab.1 ab.2 (hS ab hab)]; rfl
  · rw [← Fintype.sum_prod_type (fun ab : Fin (K + 1) × Fin (K + 1) => (ab.2 : ℕ) * G ab),
      ← Finset.insert_erase (Finset.mem_univ ((0, 0) : Fin (K + 1) × Fin (K + 1))),
      Finset.sum_insert (Finset.notMem_erase _ _), ← map_erase_zero_toNatPair K, Finset.sum_map]
    simp only [Fin.val_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun ab hab => by rw [hGF ab.1 ab.2 (hS ab hab)]; rfl

private def multiplicityMatrixEquiv (K I : ℕ) :
    MultiplicityMatrix K I ≃ NonzeroEntryMap (matrixPairs K) I K K where
  toFun M :=
    let f : ℕ × ℕ → ℕ := fun p =>
      if h : p.1 ≤ K ∧ p.2 ≤ K ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0) then
        M.entry ⟨p.1, Nat.lt_succ_of_le h.1⟩ ⟨p.2, Nat.lt_succ_of_le h.2.1⟩
      else 0
    have hGF : ∀ a b : Fin (K + 1), a.val ≠ 0 ∨ b.val ≠ 0 →
        M.entry a b = f (a.val, b.val) := by
      intro a b hab
      have hcond : a.val ≤ K ∧ b.val ≤ K ∧ (a.val ≠ 0 ∨ b.val ≠ 0) :=
        ⟨Nat.lt_succ_iff.mp a.isLt, Nat.lt_succ_iff.mp b.isLt, hab⟩
      dsimp only [f]; rw [dite_eq_left hcond]
    have hsums := sum_matrix_eq K (fun ab => M.entry ab.1 ab.2) f hGF
    ⟨f,
      ⟨fun p hp => dite_eq_right (by simpa only [mem_matrixPairs] using hp),
       by have hsum := hsums.1; rw [M.sum_eq] at hsum; omega,
       hsums.2.1.symm.trans M.row_weighted_sum,
       hsums.2.2.symm.trans M.col_weighted_sum⟩⟩
  invFun f :=
    let entry : Fin (K + 1) → Fin (K + 1) → ℕ := fun a b =>
      if a = 0 ∧ b = 0 then I - ∑ p ∈ (matrixPairs K).toFinset, f.1 p
      else f.1 (a.val, b.val)
    have hGF : ∀ a b : Fin (K + 1), a.val ≠ 0 ∨ b.val ≠ 0 →
        entry a b = f.1 (a.val, b.val) := by
      intro a b hab
      have hne : ¬ (a = 0 ∧ b = 0) := by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, not_and_or]; exact hab
      exact ite_eq_right hne
    have hsums := sum_matrix_eq K (fun ab => entry ab.1 ab.2) f.1 hGF
    { entry := entry
      sum_eq := by
        have hsum := hsums.1
        have h00 : entry 0 0 = I - ∑ p ∈ (matrixPairs K).toFinset, f.1 p :=
          ite_eq_left (⟨rfl, rfl⟩ : (0 : Fin (K + 1)) = 0 ∧ (0 : Fin (K + 1)) = 0)
        have hle := f.2.2.1; dsimp only at hsum; omega
      row_weighted_sum := hsums.2.1.trans f.2.2.2.1
      col_weighted_sum := hsums.2.2.trans f.2.2.2.2 }
  left_inv M := by
    ext a b
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      let f : ℕ × ℕ → ℕ := fun p =>
        if h : p.1 ≤ K ∧ p.2 ≤ K ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0) then
          M.entry ⟨p.1, Nat.lt_succ_of_le h.1⟩ ⟨p.2, Nat.lt_succ_of_le h.2.1⟩
        else 0
      have hGF : ∀ x y : Fin (K + 1), x.val ≠ 0 ∨ y.val ≠ 0 →
          M.entry x y = f (x.val, y.val) := by
        intro x y hxy
        have hcond : x.val ≤ K ∧ y.val ≤ K ∧ (x.val ≠ 0 ∨ y.val ≠ 0) :=
          ⟨Nat.lt_succ_iff.mp x.isLt, Nat.lt_succ_iff.mp y.isLt, hxy⟩
        dsimp only [f]; rw [dite_eq_left hcond]
      have hsum : I = M.entry 0 0 + ∑ p ∈ (matrixPairs K).toFinset, f p :=
        M.sum_eq.symm.trans (sum_matrix_eq K (fun ab => M.entry ab.1 ab.2) f hGF).1
      change (if (0 : Fin (K + 1)) = 0 ∧ (0 : Fin (K + 1)) = 0 then
        I - ∑ p ∈ (matrixPairs K).toFinset, f p else f (0, 0)) = M.entry 0 0
      have h00 : (0 : Fin (K + 1)) = 0 ∧ (0 : Fin (K + 1)) = 0 := ⟨rfl, rfl⟩
      rw [ite_eq_left h00]; omega
    · dsimp only; rw [ite_eq_right hab]
      have hab' : a.val ≠ 0 ∨ b.val ≠ 0 := by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, not_and_or] at hab; exact hab
      exact dite_eq_left ⟨Nat.lt_succ_iff.mp a.isLt, Nat.lt_succ_iff.mp b.isLt, hab'⟩
  right_inv f := by
    ext ⟨a, b⟩
    by_cases hab : a ≤ K ∧ b ≤ K ∧ (a ≠ 0 ∨ b ≠ 0)
    · dsimp only; rw [dite_eq_left hab]
      have hne : ¬ ((⟨a, Nat.lt_succ_of_le hab.1⟩ : Fin (K + 1)) = 0 ∧
          (⟨b, Nat.lt_succ_of_le hab.2.1⟩ : Fin (K + 1)) = 0) := by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, not_and_or]; exact hab.2.2
      exact ite_eq_right hne
    · dsimp only; rw [dite_eq_right hab]
      exact (f.2.1 (a, b) (by simpa only [mem_matrixPairs] using hab)).symm

/-- Exact count of $(K+1) \times (K+1)$ multiplicity matrices:
$|\mathcal{M}_{I,K}| = \mathrm{countMatrix}\,K\,I$. -/
theorem card_multiplicityMatrix_eq_countMatrix (K I : ℕ) :
    Fintype.card (MultiplicityMatrix K I) = countMatrix K I := by
  rw [Fintype.card_congr (multiplicityMatrixEquiv K I)]
  exact card_nonzeroEntryMap_eq (matrixPairs K) (matrixPairs_nodup K)
    (fun p hp => ((mem_matrixPairs K p).mp hp).2.2) I K K

end MatrixCounting

/-! ### 2. Computable Symmetric Multiplicity-Matrix Enumeration -/

section SymmMatrixCounting

/-- Weight in the total entry sum $I$ for a diagonal or strict upper-triangular pair. -/
def symmWeightI (p : ℕ × ℕ) : ℕ :=
  if p.1 = p.2 then 1 else 2

/-- Weight in the row-weighted sum $K$ for a diagonal or strict upper-triangular pair. -/
def symmWeightK (p : ℕ × ℕ) : ℕ :=
  if p.1 = p.2 then p.1 else p.1 + p.2

/-- Recursive counter of nonnegative integer assignments to pairs `p ∈ ps` (diagonal pairs
`(a, a)` with $1 \le a \le K$ and upper-triangular pairs `(a, b)` with $0 \le a < b \le K$)
subject to total entry weight at most `remI` and weighted row sum `remK`. -/
def countSymmMatrixAux (ps : List (ℕ × ℕ)) (remI remK : ℕ) : ℕ :=
  match remK with
  | 0 => 1
  | _ =>
    match remI with
    | 0 => 0
    | _ =>
      match ps with
      | [] => 0
      | p :: rest =>
        let wI := symmWeightI p
        let wK := symmWeightK p
        match Nat.ble wI remI, Nat.ble wK remK with
        | true, true =>
          let maxC := natMin (remI / wI) (remK / wK)
          sumRangeAux
            (fun c => countSymmMatrixAux rest (remI - c * wI) (remK - c * wK))
            (maxC + 1)
        | _, _ => countSymmMatrixAux rest remI remK

private lemma countSymmMatrixAux_zero_k (ps : List (ℕ × ℕ)) (remI : ℕ) :
    countSymmMatrixAux ps remI 0 = 1 := by
  cases ps <;> rfl

private lemma countSymmMatrixAux_zero_i (ps : List (ℕ × ℕ)) {remK : ℕ} (hK : remK ≠ 0) :
    countSymmMatrixAux ps 0 remK = 0 := by
  rcases remK with _ | k
  · exact absurd rfl hK
  · cases ps <;> rfl

private lemma countSymmMatrixAux_nil (remI remK : ℕ) (hK : remK ≠ 0) :
    countSymmMatrixAux [] remI remK = 0 := by
  rcases remK with _ | k
  · exact absurd rfl hK
  · rcases remI with _ | i <;> rfl

private lemma countSymmMatrixAux_cons (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (remI remK : ℕ)
    (hK : remK ≠ 0) (hI : remI ≠ 0) :
    countSymmMatrixAux (p :: rest) remI remK =
      let wI := symmWeightI p
      let wK := symmWeightK p
      if remI < wI ∨ remK < wK then countSymmMatrixAux rest remI remK
      else
        let maxC := min (remI / wI) (remK / wK)
        (Finset.range (maxC + 1)).sum fun c =>
          countSymmMatrixAux rest (remI - c * wI) (remK - c * wK) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hI
  set wI := symmWeightI p
  set wK := symmWeightK p
  have hcond : (Nat.ble wI (i + 1) = true ∧ Nat.ble wK (k + 1) = true) ↔
      ¬ (i + 1 < wI ∨ k + 1 < wK) := by
    simp only [Nat.ble_eq]; omega
  change (match Nat.ble wI (i + 1), Nat.ble wK (k + 1) with
      | true, true =>
        let maxC := natMin ((i + 1) / wI) ((k + 1) / wK)
        sumRangeAux
          (fun c => countSymmMatrixAux rest (i + 1 - c * wI) (k + 1 - c * wK))
          (maxC + 1)
      | _, _ => countSymmMatrixAux rest (i + 1) (k + 1)) =
    if i + 1 < wI ∨ k + 1 < wK then countSymmMatrixAux rest (i + 1) (k + 1)
    else
      let maxC := min ((i + 1) / wI) ((k + 1) / wK)
      (Finset.range (maxC + 1)).sum fun c =>
        countSymmMatrixAux rest (i + 1 - c * wI) (k + 1 - c * wK)
  rw [bool_pair_match]
  by_cases hlt : i + 1 < wI ∨ k + 1 < wK
  · have hnot : ¬ (Nat.ble wI (i + 1) = true ∧ Nat.ble wK (k + 1) = true) := by
      rw [hcond]; exact not_not.mpr hlt
    rw [ite_eq_right hnot, ite_eq_left hlt]
  · have hyes : Nat.ble wI (i + 1) = true ∧ Nat.ble wK (k + 1) = true := hcond.mpr hlt
    rw [ite_eq_left hyes, ite_eq_right hlt]
    dsimp only; rw [natMin_eq, sumRangeAux_eq]

/-- Ordered list of diagonal pairs `(a, a)` ($1 \le a \le K$) and strict upper-triangular pairs
`(a, b)` ($0 \le a < b \le K$). -/
def symmPairs (K : ℕ) : List (ℕ × ℕ) :=
  ((List.range (K + 1)).reverse ×ˢ (List.range (K + 1)).reverse).filter
    fun p => p.1 ≤ p.2 ∧ 1 ≤ p.2

/-- Exact number of transpose-invariant $(K+1) \times (K+1)$ multiplicity matrices in
$\mathcal{M}_{I,K}$. -/
def countSymmMatrix (K I : ℕ) : ℕ :=
  countSymmMatrixAux (symmPairs K) I K

private lemma symmPairs_nodup (K : ℕ) : (symmPairs K).Nodup := by
  have hrev : (List.range (K + 1)).reverse.Nodup :=
    List.nodup_reverse.mpr List.nodup_range
  exact (hrev.product hrev).filter _

private lemma mem_symmPairs (K : ℕ) (p : ℕ × ℕ) :
    p ∈ symmPairs K ↔ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ K := by
  rcases p with ⟨a, b⟩
  simp only [symmPairs, List.mem_filter, List.mem_product, List.mem_reverse, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq]
  omega

private lemma one_le_symmWeightI (p : ℕ × ℕ) : 1 ≤ symmWeightI p := by
  by_cases h : p.1 = p.2 <;> simp [symmWeightI, h]

private lemma one_le_symmWeightK_of_mem {K : ℕ} {p : ℕ × ℕ} (hp : p ∈ symmPairs K) :
    1 ≤ symmWeightK p := by
  have hmem := (mem_symmPairs K p).mp hp
  by_cases h : p.1 = p.2 <;> simp [symmWeightK, h] <;> omega

private abbrev SymmEntryMap (ps : List (ℕ × ℕ)) (remI remK : ℕ) : Type :=
  { f : ℕ × ℕ → ℕ //
    (∀ p, p ∉ ps → f p = 0) ∧
    (∑ p ∈ ps.toFinset, symmWeightI p * f p ≤ remI) ∧
    (∑ p ∈ ps.toFinset, symmWeightK p * f p = remK) }

private def symmEntryMapEquiv (ps : List (ℕ × ℕ)) (remI remK : ℕ) :
    SymmEntryMap ps remI remK ≃
      { g : ps.toFinset → Fin (remI + 1) //
        (∑ p : ps.toFinset, symmWeightI p.1 * (g p : ℕ) ≤ remI) ∧
        (∑ p : ps.toFinset, symmWeightK p.1 * (g p : ℕ) = remK) } where
  toFun f :=
    ⟨fun p => ⟨f.1 p.1, Nat.lt_succ_of_le (by
      have hle : f.1 p.1 ≤ symmWeightI p.1 * f.1 p.1 :=
        Nat.le_mul_of_pos_left _ (one_le_symmWeightI p.1)
      exact hle.trans ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) p.2).trans f.2.2.1))⟩,
      ⟨by rw [Finset.sum_coe_sort ps.toFinset fun p => symmWeightI p * f.1 p]; exact f.2.2.1,
       by rw [Finset.sum_coe_sort ps.toFinset fun p => symmWeightK p * f.1 p]; exact f.2.2.2⟩⟩
  invFun g :=
    ⟨fun p => if hp : p ∈ ps.toFinset then (g.1 ⟨p, hp⟩ : ℕ) else 0,
      ⟨fun p hp => dite_eq_right (by simpa only [List.mem_toFinset] using hp),
       by
         have hsum : (∑ p ∈ ps.toFinset, symmWeightI p *
             if hp : p ∈ ps.toFinset then (g.1 ⟨p, hp⟩ : ℕ) else 0) =
             ∑ p : ps.toFinset, symmWeightI p.1 * (g.1 p : ℕ) := by
           rw [← Finset.sum_coe_sort ps.toFinset]
           exact Finset.sum_congr rfl fun p _ => by rw [dite_eq_left p.2]
         rw [hsum]; exact g.2.1,
       by
         have hsum : (∑ p ∈ ps.toFinset, symmWeightK p *
             if hp : p ∈ ps.toFinset then (g.1 ⟨p, hp⟩ : ℕ) else 0) =
             ∑ p : ps.toFinset, symmWeightK p.1 * (g.1 p : ℕ) := by
           rw [← Finset.sum_coe_sort ps.toFinset]
           exact Finset.sum_congr rfl fun p _ => by rw [dite_eq_left p.2]
         rw [hsum]; exact g.2.2⟩⟩
  left_inv f := by
    ext p; dsimp only
    by_cases hp : p ∈ ps.toFinset
    · exact dite_eq_left hp
    · rw [dite_eq_right hp]; exact (f.2.1 p (by simpa only [List.mem_toFinset] using hp)).symm
  right_inv g := by
    ext ⟨p, hp⟩; dsimp only; exact dite_eq_left hp

private instance instFintypeSymmEntryMap (ps : List (ℕ × ℕ)) (remI remK : ℕ) :
    Fintype (SymmEntryMap ps remI remK) :=
  Fintype.ofEquiv _ (symmEntryMapEquiv ps remI remK).symm

private lemma le_symmMaxC_iff (remI remK wI wK c : ℕ) (hwI : 1 ≤ wI) (hwK : 1 ≤ wK) :
    c * wI ≤ remI ∧ c * wK ≤ remK ↔ c ≤ min (remI / wI) (remK / wK) := by
  rw [le_min_iff, Nat.le_div_iff_mul_le hwI, Nat.le_div_iff_mul_le hwK]

private lemma symmMaxC_eq_zero_of_lt {remI remK wI wK : ℕ} (h : remI < wI ∨ remK < wK) :
    min (remI / wI) (remK / wK) = 0 := by
  rcases h with hI | hK
  · simp [Nat.div_eq_of_lt hI]
  · simp [Nat.div_eq_of_lt hK]

private lemma card_symmEntryMap_zero_k (ps : List (ℕ × ℕ))
    (hposK : ∀ p ∈ ps, 1 ≤ symmWeightK p) (remI : ℕ) :
    Fintype.card (SymmEntryMap ps remI 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun _ => 0, fun _ _ => rfl, by simp, by simp⟩, fun f => ?_⟩
  ext p
  by_cases hp : p ∈ ps
  · have hp' : p ∈ ps.toFinset := List.mem_toFinset.mpr hp
    have hmul : symmWeightK p * f.1 p = 0 := Finset.sum_eq_zero_iff.mp f.2.2.2 p hp'
    have hpos : symmWeightK p ≠ 0 := by have := hposK p hp; omega
    exact (mul_eq_zero.mp hmul).resolve_left hpos
  · exact f.2.1 p hp

private lemma isEmpty_symmEntryMap_zero_i (ps : List (ℕ × ℕ)) {remK : ℕ} (hK : remK ≠ 0) :
    IsEmpty (SymmEntryMap ps 0 remK) := by
  refine ⟨fun f => hK ?_⟩
  have hzero : ∀ p ∈ ps.toFinset, f.1 p = 0 := by
    intro p hp
    have hmul : symmWeightI p * f.1 p = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp).trans f.2.2.1)
    have hpos : symmWeightI p ≠ 0 := by have := one_le_symmWeightI p; omega
    exact (mul_eq_zero.mp hmul).resolve_left hpos
  rw [← f.2.2.2]
  exact Finset.sum_eq_zero fun p hp => by rw [hzero p hp, mul_zero]

private lemma card_symmEntryMap_eq (ps : List (ℕ × ℕ)) (hnodup : ps.Nodup)
    (hposK : ∀ p ∈ ps, 1 ≤ symmWeightK p) (remI remK : ℕ) :
    Fintype.card (SymmEntryMap ps remI remK) = countSymmMatrixAux ps remI remK := by
  induction ps generalizing remI remK with
  | nil =>
    by_cases hK : remK = 0
    · subst hK; rw [card_symmEntryMap_zero_k [] hposK remI, countSymmMatrixAux_zero_k]
    · have hempty : IsEmpty (SymmEntryMap [] remI remK) :=
        ⟨fun f => hK (by simpa using f.2.2.2.symm)⟩
      rw [Fintype.card_eq_zero, countSymmMatrixAux_nil remI remK hK]
  | cons p rest ih =>
    have hp_not_mem : p ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hrest_posK : ∀ q ∈ rest, 1 ≤ symmWeightK q :=
      fun q hq => hposK q (List.mem_cons_of_mem _ hq)
    by_cases hK : remK = 0
    · subst hK; rw [card_symmEntryMap_zero_k (p :: rest) hposK remI, countSymmMatrixAux_zero_k]
    · by_cases hI : remI = 0
      · subst hI
        have hempty := isEmpty_symmEntryMap_zero_i (p :: rest) hK
        rw [Fintype.card_eq_zero, countSymmMatrixAux_zero_i (p :: rest) hK]
      · have hp_not_fin : p ∉ rest.toFinset := by
          simpa only [List.mem_toFinset] using hp_not_mem
        let wI := symmWeightI p
        let wK := symmWeightK p
        have hwI : 1 ≤ wI := one_le_symmWeightI p
        have hwK : 1 ≤ wK := hposK p List.mem_cons_self
        let maxC := min (remI / wI) (remK / wK)
        let e : SymmEntryMap (p :: rest) remI remK ≃
            Σ c : Fin (maxC + 1), SymmEntryMap rest (remI - c.1 * wI) (remK - c.1 * wK) :=
          { toFun := fun f =>
              let c := f.1 p
              have hsumI : wI * c + ∑ q ∈ rest.toFinset, symmWeightI q * f.1 q ≤ remI := by
                simpa only [List.toFinset_cons, Finset.sum_insert hp_not_fin] using f.2.2.1
              have hsumK : wK * c + ∑ q ∈ rest.toFinset, symmWeightK q * f.1 q = remK := by
                simpa only [List.toFinset_cons, Finset.sum_insert hp_not_fin] using f.2.2.2
              have hci : c * wI ≤ remI := by
                rw [mul_comm]; exact Nat.le_trans (Nat.le_add_right _ _) hsumI
              have hck : c * wK ≤ remK := by
                rw [mul_comm]; exact Nat.le_trans (Nat.le_add_right _ _) hsumK.le
              have hc_le : c ≤ maxC :=
                (le_symmMaxC_iff remI remK wI wK c hwI hwK).mp ⟨hci, hck⟩
              let f' : ℕ × ℕ → ℕ := fun q => if q = p then 0 else f.1 q
              have hf'_rest : ∀ q ∈ rest.toFinset, f' q = f.1 q := fun q hq =>
                ite_eq_right (fun h => by subst h; exact hp_not_fin hq)
              ⟨⟨c, Nat.lt_succ_of_le hc_le⟩,
                ⟨f',
                  ⟨fun q hq => by
                     dsimp only [f']
                     by_cases h : q = p
                     · exact ite_eq_left h
                     · rw [ite_eq_right h]; exact f.2.1 q (by simp [h, hq]),
                   by
                     rw [Finset.sum_congr rfl fun q hq => by rw [hf'_rest q hq], mul_comm c wI]
                     exact Nat.le_sub_of_add_le' hsumI,
                   by
                     rw [Finset.sum_congr rfl fun q hq => by rw [hf'_rest q hq], mul_comm c wK]
                     exact Nat.eq_sub_of_add_eq' hsumK⟩⟩⟩
            invFun := fun ⟨c, f'⟩ =>
              have hc_bounds : c.1 * wI ≤ remI ∧ c.1 * wK ≤ remK :=
                (le_symmMaxC_iff remI remK wI wK c.1 hwI hwK).mpr (Nat.lt_succ_iff.mp c.2)
              let f : ℕ × ℕ → ℕ := fun q => if q = p then c.1 else f'.1 q
              have hf_rest : ∀ q ∈ rest.toFinset, f q = f'.1 q := fun q hq =>
                ite_eq_right (fun h => by subst h; exact hp_not_fin hq)
              ⟨f,
                ⟨fun q hq => by
                   have hne : q ≠ p := fun h => hq (h ▸ List.mem_cons_self)
                   have hnot : q ∉ rest := fun h => hq (List.mem_cons_of_mem _ h)
                   dsimp only [f]; rw [ite_eq_right hne]; exact f'.2.1 q hnot,
                 by
                   rw [List.toFinset_cons, Finset.sum_insert hp_not_fin]
                   have hfp : f p = c.1 := ite_eq_left rfl
                   have hrest : ∑ q ∈ rest.toFinset, symmWeightI q * f q ≤ remI - c.1 * wI := by
                     rw [Finset.sum_congr rfl fun q hq => by rw [hf_rest q hq]]
                     exact f'.2.2.1
                   rw [hfp, mul_comm (symmWeightI p) c.1]
                   exact (Nat.add_le_add_left hrest (c.1 * wI)).trans_eq
                     (Nat.add_sub_of_le hc_bounds.1),
                 by
                   rw [List.toFinset_cons, Finset.sum_insert hp_not_fin]
                   have hfp : f p = c.1 := ite_eq_left rfl
                   have hrest : ∑ q ∈ rest.toFinset, symmWeightK q * f q = remK - c.1 * wK := by
                     rw [Finset.sum_congr rfl fun q hq => by rw [hf_rest q hq]]
                     exact f'.2.2.2
                   rw [hfp, hrest, mul_comm (symmWeightK p) c.1,
                     Nat.add_sub_of_le hc_bounds.2]⟩⟩
            left_inv := fun f => by
              ext q
              change (if q = p then f.1 p else if q = p then 0 else f.1 q) = f.1 q
              by_cases h : q = p
              · subst h; exact ite_eq_left rfl
              · rw [ite_eq_right h, ite_eq_right h]
            right_inv := fun ⟨⟨c, hc⟩, f'⟩ => by
              refine sigma_subtype_ext (Fin.ext (ite_eq_left rfl)) ?_
              funext q
              change (if q = p then 0 else if q = p then c else f'.1 q) = f'.1 q
              by_cases h : q = p
              · rw [h, ite_eq_left rfl]
                exact (f'.2.1 p hp_not_mem).symm
              · rw [ite_eq_right h, ite_eq_right h] }
        have hcard : Fintype.card (SymmEntryMap (p :: rest) remI remK) =
            (Finset.range (maxC + 1)).sum fun c =>
              countSymmMatrixAux rest (remI - c * wI) (remK - c * wK) := by
          rw [Fintype.card_congr e, Fintype.card_sigma,
            Fin.sum_univ_eq_sum_range
              (fun c => Fintype.card (SymmEntryMap rest (remI - c * wI) (remK - c * wK)))]
          refine Finset.sum_congr rfl fun c _ => ?_
          exact ih hrest_nodup hrest_posK (remI - c * wI) (remK - c * wK)
        rw [hcard, countSymmMatrixAux_cons p rest remI remK hK hI]
        dsimp only
        by_cases hlt : remI < wI ∨ remK < wK
        · rw [ite_eq_left hlt]
          dsimp only [maxC]
          rw [symmMaxC_eq_zero_of_lt hlt]
          simp
        · rw [ite_eq_right hlt]

private def swapPairEmb (K : ℕ) :
    Fin (K + 1) × Fin (K + 1) ↪ Fin (K + 1) × Fin (K + 1) where
  toFun ab := (ab.2, ab.1)
  inj' _ _ h := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

private lemma map_upperDiag_toNatPair (K : ℕ) :
    ((Finset.univ.erase ((0, 0) : Fin (K + 1) × Fin (K + 1))).filter
      fun ab => ab.1 ≤ ab.2).map (toNatPair K) = (symmPairs K).toFinset := by
  ext ⟨a, b⟩
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq,
    Prod.ext_iff, Fin.ext_iff, Fin.val_zero, not_and_or, and_true, Fin.le_def, toNatPair,
    List.mem_toFinset, mem_symmPairs]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hxy0, hxy⟩, h1, h2⟩
    have hx : x.val = a := h1
    have hy : y.val = b := h2
    have hyK : y.val ≤ K := Nat.lt_succ_iff.mp y.isLt
    have hxy' : x.val ≤ y.val := hxy
    have hne : x.val ≠ 0 ∨ y.val ≠ 0 := hxy0
    omega
  · rintro ⟨hab, hb1, hbK⟩
    refine ⟨(⟨a, Nat.lt_succ_of_le (hab.trans hbK)⟩, ⟨b, Nat.lt_succ_of_le hbK⟩),
      ⟨Or.inr ?_, ?_⟩, rfl, rfl⟩
    · change b ≠ 0; omega
    · change a ≤ b; exact hab

private lemma map_strictUpper_swap (K : ℕ) :
    (((Finset.univ.erase ((0, 0) : Fin (K + 1) × Fin (K + 1))).filter
      fun ab => ab.1 ≤ ab.2).filter fun ab => ab.1 ≠ ab.2).map (swapPairEmb K) =
      (Finset.univ.erase ((0, 0) : Fin (K + 1) × Fin (K + 1))).filter
        fun ab => ¬ ab.1 ≤ ab.2 := by
  ext ⟨a, b⟩
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq,
    Prod.ext_iff, Fin.ext_iff, Fin.val_zero, not_and_or, and_true, Fin.le_def, swapPairEmb]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨_, hxy⟩, hne⟩, h1, h2⟩
    have ha : y.val = a.val := h1
    have hb : x.val = b.val := h2
    have hxy' : x.val ≤ y.val := hxy
    have hne' : x.val ≠ y.val := hne
    exact ⟨Or.inl (by omega), by omega⟩
  · rintro ⟨_, hnot⟩
    have hnot' : ¬ a.val ≤ b.val := hnot
    refine ⟨(b, a), ⟨⟨Or.inr ?_, ?_⟩, ?_⟩, rfl, rfl⟩
    · change a.val ≠ 0; omega
    · change b.val ≤ a.val; omega
    · intro h
      have hv : b.val = a.val := h
      omega

private lemma sum_symm_eq (K : ℕ) (G : Fin (K + 1) × Fin (K + 1) → ℕ)
    (hG : ∀ a b, G (b, a) = G (a, b)) (F : ℕ × ℕ → ℕ)
    (hGF : ∀ a b : Fin (K + 1), a ≤ b → 1 ≤ b.val → G (a, b) = F (a.val, b.val)) :
    (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), G (a, b)) =
      G (0, 0) + ∑ p ∈ (symmPairs K).toFinset, symmWeightI p * F p ∧
    (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (a : ℕ) * G (a, b)) =
      ∑ p ∈ (symmPairs K).toFinset, symmWeightK p * F p := by
  let S : Finset (Fin (K + 1) × Fin (K + 1)) := Finset.univ.erase (0, 0)
  let DU : Finset (Fin (K + 1) × Fin (K + 1)) := S.filter fun ab => ab.1 ≤ ab.2
  let D : Finset (Fin (K + 1) × Fin (K + 1)) := DU.filter fun ab => ab.1 = ab.2
  let U : Finset (Fin (K + 1) × Fin (K + 1)) := DU.filter fun ab => ab.1 ≠ ab.2
  let L : Finset (Fin (K + 1) × Fin (K + 1)) := S.filter fun ab => ¬ ab.1 ≤ ab.2
  have hDU_mem : ∀ ab ∈ DU, ab.1 ≤ ab.2 ∧ 1 ≤ ab.2.val := by
    intro ab hab
    simp only [DU, S, Finset.mem_filter, Finset.mem_erase, ne_eq, Prod.ext_iff, Fin.ext_iff,
      Fin.val_zero, not_and_or, Fin.le_def] at hab
    exact ⟨hab.2, by omega⟩
  have hL_eq : L = U.map (swapPairEmb K) := (map_strictUpper_swap K).symm
  refine ⟨?_, ?_⟩
  · have hsplitS : ∑ ab ∈ S, G ab = (∑ ab ∈ DU, G ab) + ∑ ab ∈ L, G ab :=
      (Finset.sum_filter_add_sum_filter_not S (fun ab => ab.1 ≤ ab.2) G).symm
    have hsplitDU : ∑ ab ∈ DU, G ab = (∑ ab ∈ D, G ab) + ∑ ab ∈ U, G ab :=
      (Finset.sum_filter_add_sum_filter_not DU (fun ab => ab.1 = ab.2) G).symm
    have hL_sum : ∑ ab ∈ L, G ab = ∑ ab ∈ U, G ab := by
      rw [hL_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun ab _ => ?_
      change G (ab.2, ab.1) = G ab
      exact hG ab.1 ab.2
    have hD_sum : ∑ ab ∈ D, G ab =
        ∑ ab ∈ D, symmWeightI (ab.1.val, ab.2.val) * F (ab.1.val, ab.2.val) := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hmem := Finset.mem_filter.mp hab
      have h12 := hDU_mem ab hmem.1
      have heq : ab.1.val = ab.2.val := congrArg Fin.val hmem.2
      rw [hGF ab.1 ab.2 h12.1 h12.2, symmWeightI, ite_eq_left heq, one_mul]
    have hU_sum : (∑ ab ∈ U, G ab) + ∑ ab ∈ U, G ab =
        ∑ ab ∈ U, symmWeightI (ab.1.val, ab.2.val) * F (ab.1.val, ab.2.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hmem := Finset.mem_filter.mp hab
      have h12 := hDU_mem ab hmem.1
      have hne : ab.1.val ≠ ab.2.val := fun h => hmem.2 (Fin.ext h)
      rw [hGF ab.1 ab.2 h12.1 h12.2, symmWeightI, ite_eq_right hne, two_mul]
    rw [← Fintype.sum_prod_type G,
      ← Finset.insert_erase (Finset.mem_univ ((0, 0) : Fin (K + 1) × Fin (K + 1))),
      Finset.sum_insert (Finset.notMem_erase _ _)]
    change G (0, 0) + ∑ ab ∈ S, G ab = _
    rw [hsplitS, hsplitDU, hL_sum, add_assoc, hD_sum, hU_sum,
      Finset.sum_filter_add_sum_filter_not DU (fun ab => ab.1 = ab.2)
        (fun ab => symmWeightI (ab.1.val, ab.2.val) * F (ab.1.val, ab.2.val)),
      ← map_upperDiag_toNatPair K, Finset.sum_map]
    rfl
  · let H : Fin (K + 1) × Fin (K + 1) → ℕ := fun ab => (ab.1 : ℕ) * G ab
    have hsplitS : ∑ ab ∈ S, H ab = (∑ ab ∈ DU, H ab) + ∑ ab ∈ L, H ab :=
      (Finset.sum_filter_add_sum_filter_not S (fun ab => ab.1 ≤ ab.2) H).symm
    have hsplitDU : ∑ ab ∈ DU, H ab = (∑ ab ∈ D, H ab) + ∑ ab ∈ U, H ab :=
      (Finset.sum_filter_add_sum_filter_not DU (fun ab => ab.1 = ab.2) H).symm
    have hL_sum : ∑ ab ∈ L, H ab = ∑ ab ∈ U, (ab.2 : ℕ) * G ab := by
      rw [hL_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun ab _ => ?_
      change (ab.2 : ℕ) * G (ab.2, ab.1) = (ab.2 : ℕ) * G ab
      rw [hG ab.1 ab.2]
    have hD_sum : ∑ ab ∈ D, H ab =
        ∑ ab ∈ D, symmWeightK (ab.1.val, ab.2.val) * F (ab.1.val, ab.2.val) := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hmem := Finset.mem_filter.mp hab
      have h12 := hDU_mem ab hmem.1
      have heq : ab.1.val = ab.2.val := congrArg Fin.val hmem.2
      dsimp only [H]; rw [hGF ab.1 ab.2 h12.1 h12.2, symmWeightK, ite_eq_left heq]
    have hU_sum : (∑ ab ∈ U, H ab) + ∑ ab ∈ U, (ab.2 : ℕ) * G ab =
        ∑ ab ∈ U, symmWeightK (ab.1.val, ab.2.val) * F (ab.1.val, ab.2.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hmem := Finset.mem_filter.mp hab
      have h12 := hDU_mem ab hmem.1
      have hne : ab.1.val ≠ ab.2.val := fun h => hmem.2 (Fin.ext h)
      dsimp only [H]; rw [hGF ab.1 ab.2 h12.1 h12.2, symmWeightK, ite_eq_right hne, add_mul]
    rw [← Fintype.sum_prod_type H,
      ← Finset.insert_erase (Finset.mem_univ ((0, 0) : Fin (K + 1) × Fin (K + 1))),
      Finset.sum_insert (Finset.notMem_erase _ _)]
    have h00 : H (0, 0) = 0 := by simp [H]
    rw [h00, zero_add]
    change ∑ ab ∈ S, H ab = _
    rw [hsplitS, hsplitDU, hL_sum, add_assoc, hD_sum, hU_sum,
      Finset.sum_filter_add_sum_filter_not DU (fun ab => ab.1 = ab.2)
        (fun ab => symmWeightK (ab.1.val, ab.2.val) * F (ab.1.val, ab.2.val)),
      ← map_upperDiag_toNatPair K, Finset.sum_map]
    rfl

private def symmMultiplicityMatrixEquiv (K I : ℕ) :
    { M : MultiplicityMatrix K I // M.transpose = M } ≃ SymmEntryMap (symmPairs K) I K where
  toFun M :=
    let f : ℕ × ℕ → ℕ := fun p =>
      if h : p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ K then
        M.1.entry ⟨p.1, Nat.lt_succ_of_le (h.1.trans h.2.2)⟩ ⟨p.2, Nat.lt_succ_of_le h.2.2⟩
      else 0
    have hG : ∀ a b : Fin (K + 1), M.1.entry b a = M.1.entry a b := fun a b =>
      congrArg (fun N : MultiplicityMatrix K I => N.entry a b) M.2
    have hGF : ∀ a b : Fin (K + 1), a ≤ b → 1 ≤ b.val →
        M.1.entry a b = f (a.val, b.val) := by
      intro a b hab hb1
      have hcond : a.val ≤ b.val ∧ 1 ≤ b.val ∧ b.val ≤ K :=
        ⟨hab, hb1, Nat.lt_succ_iff.mp b.isLt⟩
      dsimp only [f]; rw [dite_eq_left hcond]
    have hsums := sum_symm_eq K (fun ab => M.1.entry ab.1 ab.2) hG f hGF
    ⟨f,
      ⟨fun p hp => dite_eq_right (by simpa only [mem_symmPairs] using hp),
       by have hsum := hsums.1; rw [M.1.sum_eq] at hsum; omega,
       hsums.2.symm.trans M.1.row_weighted_sum⟩⟩
  invFun f :=
    let entry : Fin (K + 1) → Fin (K + 1) → ℕ := fun a b =>
      if a = 0 ∧ b = 0 then
        I - ∑ p ∈ (symmPairs K).toFinset, symmWeightI p * f.1 p
      else if a ≤ b then f.1 (a.val, b.val)
      else f.1 (b.val, a.val)
    have hsymm : ∀ a b : Fin (K + 1), entry b a = entry a b := by
      intro a b
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩; rfl
      · have hba : ¬ (b = 0 ∧ a = 0) := fun h => hab ⟨h.2, h.1⟩
        dsimp only [entry]; rw [ite_eq_right hba, ite_eq_right hab]
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · rw [ite_eq_right (not_le_of_gt hlt), ite_eq_left (le_of_lt hlt)]
        · simp
        · rw [ite_eq_left (le_of_lt hgt), ite_eq_right (not_le_of_gt hgt)]
    have hGF : ∀ a b : Fin (K + 1), a ≤ b → 1 ≤ b.val →
        entry a b = f.1 (a.val, b.val) := by
      intro a b hab hb1
      have hne : ¬ (a = 0 ∧ b = 0) := by
        intro h; have hb0 : b.val = 0 := congrArg Fin.val h.2; omega
      dsimp only [entry]; rw [ite_eq_right hne, ite_eq_left hab]
    have hsums := sum_symm_eq K (fun ab => entry ab.1 ab.2) hsymm f.1 hGF
    ⟨{ entry := entry
       sum_eq := by
         have hsum := hsums.1
         have h00 : entry 0 0 = I - ∑ p ∈ (symmPairs K).toFinset, symmWeightI p * f.1 p :=
           ite_eq_left (⟨rfl, rfl⟩ : (0 : Fin (K + 1)) = 0 ∧ (0 : Fin (K + 1)) = 0)
         have hle := f.2.2.1; dsimp only at hsum; omega
       row_weighted_sum := hsums.2.trans f.2.2.2
       col_weighted_sum := by
         rw [Finset.sum_comm]
         refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_).trans
           (hsums.2.trans f.2.2.2)
         rw [hsymm a b] },
     by ext a b; exact hsymm a b⟩
  left_inv M := by
    ext a b
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hG : ∀ x y : Fin (K + 1), M.1.entry y x = M.1.entry x y := fun x y =>
        congrArg (fun N : MultiplicityMatrix K I => N.entry x y) M.2
      let f : ℕ × ℕ → ℕ := fun p =>
        if h : p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ K then
          M.1.entry ⟨p.1, Nat.lt_succ_of_le (h.1.trans h.2.2)⟩ ⟨p.2, Nat.lt_succ_of_le h.2.2⟩
        else 0
      have hGF : ∀ x y : Fin (K + 1), x ≤ y → 1 ≤ y.val →
          M.1.entry x y = f (x.val, y.val) := by
        intro x y hxy hy1
        have hcond : x.val ≤ y.val ∧ 1 ≤ y.val ∧ y.val ≤ K :=
          ⟨hxy, hy1, Nat.lt_succ_iff.mp y.isLt⟩
        dsimp only [f]; rw [dite_eq_left hcond]
      have hsum : I = M.1.entry 0 0 + ∑ p ∈ (symmPairs K).toFinset, symmWeightI p * f p :=
        M.1.sum_eq.symm.trans (sum_symm_eq K (fun ab => M.1.entry ab.1 ab.2) hG f hGF).1
      change (if (0 : Fin (K + 1)) = 0 ∧ (0 : Fin (K + 1)) = 0 then
        I - ∑ p ∈ (symmPairs K).toFinset, symmWeightI p * f p
        else if (0 : Fin (K + 1)) ≤ 0 then f (0, 0) else f (0, 0)) = M.1.entry 0 0
      have h00 : (0 : Fin (K + 1)) = 0 ∧ (0 : Fin (K + 1)) = 0 := ⟨rfl, rfl⟩
      rw [ite_eq_left h00]; omega
    · dsimp only; rw [ite_eq_right hab]
      by_cases hle : a ≤ b
      · rw [ite_eq_left hle]
        have hb1 : 1 ≤ b.val := by
          rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, not_and_or] at hab
          have hle' : a.val ≤ b.val := hle; omega
        exact dite_eq_left ⟨hle, hb1, Nat.lt_succ_iff.mp b.isLt⟩
      · rw [ite_eq_right hle]
        have hlt : b ≤ a := le_of_not_ge hle
        have ha1 : 1 ≤ a.val := by have hle' : ¬ a.val ≤ b.val := hle; omega
        have hsymm : M.1.entry b a = M.1.entry a b :=
          congrArg (fun N : MultiplicityMatrix K I => N.entry a b) M.2
        rw [dite_eq_left ⟨hlt, ha1, Nat.lt_succ_iff.mp a.isLt⟩]
        exact hsymm
  right_inv f := by
    ext ⟨a, b⟩
    by_cases hab : a ≤ b ∧ 1 ≤ b ∧ b ≤ K
    · dsimp only; rw [dite_eq_left hab]
      have hne : ¬ ((⟨a, Nat.lt_succ_of_le (hab.1.trans hab.2.2)⟩ : Fin (K + 1)) = 0 ∧
          (⟨b, Nat.lt_succ_of_le hab.2.2⟩ : Fin (K + 1)) = 0) := by
        intro h; have hb0 : b = 0 := congrArg Fin.val h.2; omega
      have hle : (⟨a, Nat.lt_succ_of_le (hab.1.trans hab.2.2)⟩ : Fin (K + 1)) ≤
          ⟨b, Nat.lt_succ_of_le hab.2.2⟩ := hab.1
      rw [ite_eq_right hne, ite_eq_left hle]
    · dsimp only; rw [dite_eq_right hab]
      exact (f.2.1 (a, b) (by simpa only [mem_symmPairs] using hab)).symm

/-- Exact count of transpose-invariant $(K+1) \times (K+1)$ multiplicity matrices:
$|\{M \in \mathcal{M}_{I,K} \mid M^T = M\}| = \mathrm{countSymmMatrix}\,K\,I$. -/
theorem card_symmMultiplicityMatrix_eq_countSymmMatrix (K I : ℕ) :
    Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } = countSymmMatrix K I := by
  rw [Fintype.card_congr (symmMultiplicityMatrixEquiv K I)]
  exact card_symmEntryMap_eq (symmPairs K) (symmPairs_nodup K)
    (fun _ hp => one_le_symmWeightK_of_mem hp) I K

end SymmMatrixCounting

/-! ### 3. Exact Identity-State Counting Formula and Tabulated Values -/

section EnumerationTables

/-- Orbit-counting formula expressed via the computable counters:
$2 |\mathcal{C}_I^K| = \mathrm{countMatrix}\,K\,I + \mathrm{countSymmMatrix}\,K\,I$. -/
theorem two_mul_card_identityState_eq_count (I K : ℕ) :
    2 * Fintype.card (IdentityState I K) = countMatrix K I + countSymmMatrix K I := by
  rw [two_mul_card_identityState_eq_add_symm, card_multiplicityMatrix_eq_countMatrix,
    card_symmMultiplicityMatrix_eq_countSymmMatrix]

/-- Exact computable formula for the number of identity states:
$|\mathcal{C}_I^K| = (\mathrm{countMatrix}\,K\,I + \mathrm{countSymmMatrix}\,K\,I) / 2$. -/
theorem card_identityState_eq_count_div_two (I K : ℕ) :
    Fintype.card (IdentityState I K) = (countMatrix K I + countSymmMatrix K I) / 2 := by
  have h := two_mul_card_identityState_eq_count I K
  omega

private lemma card_identityState_of_count_eq {I K n : ℕ}
    (h : countMatrix K I + countSymmMatrix K I = 2 * n) :
    Fintype.card (IdentityState I K) = n := by
  have htwo := two_mul_card_identityState_eq_count I K
  omega

/-- Stabilized number of identity states for $K = 1$: $|\mathcal{C}_2^1| = 2$. -/
theorem card_identityState_stabilized_k1 : Fintype.card (IdentityState 2 1) = 2 :=
  card_identityState_of_count_eq rfl

/-- Stabilized number of identity states for $K = 2$: $|\mathcal{C}_4^2| = 7$. -/
theorem card_identityState_stabilized_k2 : Fintype.card (IdentityState 4 2) = 7 :=
  card_identityState_of_count_eq rfl

/-- Stabilized number of identity states for $K = 3$: $|\mathcal{C}_6^3| = 21$. -/
theorem card_identityState_stabilized_k3 : Fintype.card (IdentityState 6 3) = 21 :=
  card_identityState_of_count_eq rfl

/-- Stabilized number of identity states for $K = 4$: $|\mathcal{C}_8^4| = 66$. -/
theorem card_identityState_stabilized_k4 : Fintype.card (IdentityState 8 4) = 66 :=
  card_identityState_of_count_eq rfl

/-- Stabilized number of identity states for $K = 5$: $|\mathcal{C}_{10}^5| = 192$. -/
theorem card_identityState_stabilized_k5 : Fintype.card (IdentityState 10 5) = 192 :=
  card_identityState_of_count_eq rfl

/-- Stabilized number of identity states for $K = 6$: $|\mathcal{C}_{12}^6| = 565$. -/
theorem card_identityState_stabilized_k6 : Fintype.card (IdentityState 12 6) = 565 :=
  card_identityState_of_count_eq rfl

/-- Stabilized identity-state count for $K = 1$ and all $I \ge 2$: $|\mathcal{C}_I^1| = 2$. -/
theorem card_identityState_two_mul_le_k1 {I : ℕ} (hI : 2 ≤ I) :
    Fintype.card (IdentityState I 1) = 2 :=
  (card_identityState_eq_of_two_mul_le hI).trans card_identityState_stabilized_k1

/-- Stabilized identity-state count for $K = 2$ and all $I \ge 4$: $|\mathcal{C}_I^2| = 7$. -/
theorem card_identityState_two_mul_le_k2 {I : ℕ} (hI : 4 ≤ I) :
    Fintype.card (IdentityState I 2) = 7 :=
  (card_identityState_eq_of_two_mul_le hI).trans card_identityState_stabilized_k2

/-- Stabilized identity-state count for $K = 3$ and all $I \ge 6$: $|\mathcal{C}_I^3| = 21$. -/
theorem card_identityState_two_mul_le_k3 {I : ℕ} (hI : 6 ≤ I) :
    Fintype.card (IdentityState I 3) = 21 :=
  (card_identityState_eq_of_two_mul_le hI).trans card_identityState_stabilized_k3

/-- Stabilized identity-state count for $K = 4$ and all $I \ge 8$: $|\mathcal{C}_I^4| = 66$. -/
theorem card_identityState_two_mul_le_k4 {I : ℕ} (hI : 8 ≤ I) :
    Fintype.card (IdentityState I 4) = 66 :=
  (card_identityState_eq_of_two_mul_le hI).trans card_identityState_stabilized_k4

/-- Stabilized identity-state count for $K = 5$ and all $I \ge 10$: $|\mathcal{C}_I^5| = 192$. -/
theorem card_identityState_two_mul_le_k5 {I : ℕ} (hI : 10 ≤ I) :
    Fintype.card (IdentityState I 5) = 192 :=
  (card_identityState_eq_of_two_mul_le hI).trans card_identityState_stabilized_k5

/-- Stabilized identity-state count for $K = 6$ and all $I \ge 12$: $|\mathcal{C}_I^6| = 565$. -/
theorem card_identityState_two_mul_le_k6 {I : ℕ} (hI : 12 ≤ I) :
    Fintype.card (IdentityState I 6) = 565 :=
  (card_identityState_eq_of_two_mul_le hI).trans card_identityState_stabilized_k6

/-- Combined stabilized identity-state counts for $1 \le K \le 6$ and all $I \ge 2K$. -/
theorem stabilized_identityState_counts :
    (∀ I, 2 ≤ I → Fintype.card (IdentityState I 1) = 2) ∧
    (∀ I, 4 ≤ I → Fintype.card (IdentityState I 2) = 7) ∧
    (∀ I, 6 ≤ I → Fintype.card (IdentityState I 3) = 21) ∧
    (∀ I, 8 ≤ I → Fintype.card (IdentityState I 4) = 66) ∧
    (∀ I, 10 ≤ I → Fintype.card (IdentityState I 5) = 192) ∧
    (∀ I, 12 ≤ I → Fintype.card (IdentityState I 6) = 565) :=
  ⟨fun _ h => card_identityState_two_mul_le_k1 h,
   fun _ h => card_identityState_two_mul_le_k2 h,
   fun _ h => card_identityState_two_mul_le_k3 h,
   fun _ h => card_identityState_two_mul_le_k4 h,
   fun _ h => card_identityState_two_mul_le_k5 h,
   fun _ h => card_identityState_two_mul_le_k6 h⟩

/-- Identity-state enumeration counts $|\mathcal{C}_I^1|$ for $1 \le I \le 2$. -/
theorem table5_k1 :
    Fintype.card (IdentityState 1 1) = 1 ∧ Fintype.card (IdentityState 2 1) = 2 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_stabilized_k1⟩

/-- Identity-state enumeration counts $|\mathcal{C}_I^2|$ for $1 \le I \le 4$. -/
theorem table5_k2 :
    Fintype.card (IdentityState 1 2) = 1 ∧ Fintype.card (IdentityState 2 2) = 4 ∧
    Fintype.card (IdentityState 3 2) = 6 ∧ Fintype.card (IdentityState 4 2) = 7 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_stabilized_k2⟩

/-- Identity-state enumeration counts $|\mathcal{C}_I^3|$ for $1 \le I \le 6$. -/
theorem table5_k3 :
    Fintype.card (IdentityState 1 3) = 1 ∧ Fintype.card (IdentityState 2 3) = 6 ∧
    Fintype.card (IdentityState 3 3) = 13 ∧ Fintype.card (IdentityState 4 3) = 18 ∧
    Fintype.card (IdentityState 5 3) = 20 ∧ Fintype.card (IdentityState 6 3) = 21 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_stabilized_k3⟩

/-- Identity-state enumeration counts $|\mathcal{C}_I^4|$ for $1 \le I \le 8$. -/
theorem table5_k4 :
    Fintype.card (IdentityState 1 4) = 1 ∧ Fintype.card (IdentityState 2 4) = 9 ∧
    Fintype.card (IdentityState 3 4) = 26 ∧ Fintype.card (IdentityState 4 4) = 45 ∧
    Fintype.card (IdentityState 5 4) = 57 ∧ Fintype.card (IdentityState 6 4) = 63 ∧
    Fintype.card (IdentityState 7 4) = 65 ∧ Fintype.card (IdentityState 8 4) = 66 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_stabilized_k4⟩

/-- Identity-state enumeration counts $|\mathcal{C}_I^5|$ for $1 \le I \le 10$. -/
theorem table5_k5 :
    Fintype.card (IdentityState 1 5) = 1 ∧ Fintype.card (IdentityState 2 5) = 12 ∧
    Fintype.card (IdentityState 3 5) = 46 ∧ Fintype.card (IdentityState 4 5) = 96 ∧
    Fintype.card (IdentityState 5 5) = 140 ∧ Fintype.card (IdentityState 6 5) = 169 ∧
    Fintype.card (IdentityState 7 5) = 183 ∧ Fintype.card (IdentityState 8 5) = 189 ∧
    Fintype.card (IdentityState 9 5) = 191 ∧ Fintype.card (IdentityState 10 5) = 192 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_stabilized_k5⟩

private lemma table5_k6_low :
    Fintype.card (IdentityState 1 6) = 1 ∧ Fintype.card (IdentityState 2 6) = 16 ∧
    Fintype.card (IdentityState 3 6) = 79 ∧ Fintype.card (IdentityState 4 6) = 200 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl⟩

private lemma table5_k6_mid :
    Fintype.card (IdentityState 5 6) = 333 ∧ Fintype.card (IdentityState 6 6) = 440 ∧
    Fintype.card (IdentityState 7 6) = 506 ∧ Fintype.card (IdentityState 8 6) = 541 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl⟩

private lemma table5_k6_high :
    Fintype.card (IdentityState 9 6) = 556 ∧ Fintype.card (IdentityState 10 6) = 562 ∧
    Fintype.card (IdentityState 11 6) = 564 :=
  ⟨card_identityState_of_count_eq rfl, card_identityState_of_count_eq rfl,
   card_identityState_of_count_eq rfl⟩

/-- Identity-state enumeration counts $|\mathcal{C}_I^6|$ for $1 \le I \le 12$. -/
theorem table5_k6 :
    Fintype.card (IdentityState 1 6) = 1 ∧ Fintype.card (IdentityState 2 6) = 16 ∧
    Fintype.card (IdentityState 3 6) = 79 ∧ Fintype.card (IdentityState 4 6) = 200 ∧
    Fintype.card (IdentityState 5 6) = 333 ∧ Fintype.card (IdentityState 6 6) = 440 ∧
    Fintype.card (IdentityState 7 6) = 506 ∧ Fintype.card (IdentityState 8 6) = 541 ∧
    Fintype.card (IdentityState 9 6) = 556 ∧ Fintype.card (IdentityState 10 6) = 562 ∧
    Fintype.card (IdentityState 11 6) = 564 ∧ Fintype.card (IdentityState 12 6) = 565 :=
  ⟨table5_k6_low.1, table5_k6_low.2.1, table5_k6_low.2.2.1, table5_k6_low.2.2.2,
   table5_k6_mid.1, table5_k6_mid.2.1, table5_k6_mid.2.2.1, table5_k6_mid.2.2.2,
   table5_k6_high.1, table5_k6_high.2.1, table5_k6_high.2.2, card_identityState_stabilized_k6⟩

/-- Complete identity-state enumeration counts $|\mathcal{C}_I^K|$ for all $1 \le K \le 6$ and
$1 \le I \le 2K$. -/
theorem table5_counts :
    (Fintype.card (IdentityState 1 1) = 1 ∧ Fintype.card (IdentityState 2 1) = 2) ∧
    (Fintype.card (IdentityState 1 2) = 1 ∧ Fintype.card (IdentityState 2 2) = 4 ∧
     Fintype.card (IdentityState 3 2) = 6 ∧ Fintype.card (IdentityState 4 2) = 7) ∧
    (Fintype.card (IdentityState 1 3) = 1 ∧ Fintype.card (IdentityState 2 3) = 6 ∧
     Fintype.card (IdentityState 3 3) = 13 ∧ Fintype.card (IdentityState 4 3) = 18 ∧
     Fintype.card (IdentityState 5 3) = 20 ∧ Fintype.card (IdentityState 6 3) = 21) ∧
    (Fintype.card (IdentityState 1 4) = 1 ∧ Fintype.card (IdentityState 2 4) = 9 ∧
     Fintype.card (IdentityState 3 4) = 26 ∧ Fintype.card (IdentityState 4 4) = 45 ∧
     Fintype.card (IdentityState 5 4) = 57 ∧ Fintype.card (IdentityState 6 4) = 63 ∧
     Fintype.card (IdentityState 7 4) = 65 ∧ Fintype.card (IdentityState 8 4) = 66) ∧
    (Fintype.card (IdentityState 1 5) = 1 ∧ Fintype.card (IdentityState 2 5) = 12 ∧
     Fintype.card (IdentityState 3 5) = 46 ∧ Fintype.card (IdentityState 4 5) = 96 ∧
     Fintype.card (IdentityState 5 5) = 140 ∧ Fintype.card (IdentityState 6 5) = 169 ∧
     Fintype.card (IdentityState 7 5) = 183 ∧ Fintype.card (IdentityState 8 5) = 189 ∧
     Fintype.card (IdentityState 9 5) = 191 ∧ Fintype.card (IdentityState 10 5) = 192) ∧
    (Fintype.card (IdentityState 1 6) = 1 ∧ Fintype.card (IdentityState 2 6) = 16 ∧
     Fintype.card (IdentityState 3 6) = 79 ∧ Fintype.card (IdentityState 4 6) = 200 ∧
     Fintype.card (IdentityState 5 6) = 333 ∧ Fintype.card (IdentityState 6 6) = 440 ∧
     Fintype.card (IdentityState 7 6) = 506 ∧ Fintype.card (IdentityState 8 6) = 541 ∧
     Fintype.card (IdentityState 9 6) = 556 ∧ Fintype.card (IdentityState 10 6) = 562 ∧
     Fintype.card (IdentityState 11 6) = 564 ∧ Fintype.card (IdentityState 12 6) = 565) :=
  ⟨table5_k1, table5_k2, table5_k3, table5_k4, table5_k5, table5_k6⟩

end EnumerationTables

end Papers.arxiv_2410_00221
