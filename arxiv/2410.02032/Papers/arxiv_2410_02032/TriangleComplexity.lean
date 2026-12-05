module

public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.TriangleBasics
public import Papers.arxiv_2410_02032.TriangleExtensions
public import Papers.arxiv_2410_02032.TriangleAgeZeroOne
public import Papers.arxiv_2410_02032.TriangleExtendedImages
public import Papers.arxiv_2410_02032.TrianglePairSeq

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Triangle Map `(e, e, e)`: Complexity Bounds `2n + 1 ≤ p(n) ≤ 3n`

Formalization of Sections 6.9–6.10 (`L1725–1927`) and Theorem `Main theorem for $eee$` (`L776`) of
Garrity–Osterman (`arXiv:2410.02032`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_02032

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

/-! ### 2. Boundary Prefixes/Suffixes (`biprefix`) and Length Ordering (`eeeseqsbounding`) -/

/-- Canonical left boundary prefix `a_m^+(seq)` for `m ≥ 1` (`L1750`). -/
noncomputable def aPlusEEE (seq : ℕ → ℕ) : ℕ → Word3
  | 0 => []
  | 1 => List.replicate (seq 0) 0 ++ [2]
  | m + 2 => if leftExtensions (gaussLangSeq seq 1)
      (seqWPlusEEE (shiftSeq seq 1) (m + 1)) = {0, 2}
    then [] else List.replicate (seq 0) 0 ++ [2]

/-- Canonical right boundary suffix `b_m^+(seq)` for `m ≥ 1` (`L1753`). -/
noncomputable def bPlusEEE (seq : ℕ → ℕ) : ℕ → Word3
  | 0 => []
  | 1 => []
  | m + 2 =>
    let v := seqWPairEEE (shiftSeq seq 1) (m + 1)
    if v.1 = v.2 then
      if (rightExtensions (gaussLangSeq seq 1) v.1).ncard = 2 ∨ seq 0 = 0 then
        if rightExtensions (gaussLangSeq seq 1) v.1 = {1, 2}
          then List.replicate (seq 0) 0 else []
      else []
    else
      if rightExtensions (gaussLangSeq seq 1) v.1 = {1, 2}
        then List.replicate (seq 0) 0 else []

/-- Canonical left boundary prefix `a_m^-(seq)` for `m ≥ 1` (`L1750`). -/
noncomputable def aMinusEEE (seq : ℕ → ℕ) : ℕ → Word3
  | 0 => []
  | 1 => List.replicate (seq 0) 0 ++ [2]
  | m + 2 => if m % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]

/-- Canonical right boundary suffix `b_m^-(seq)` for `m ≥ 1` (`L1753`). -/
noncomputable def bMinusEEE (seq : ℕ → ℕ) : ℕ → Word3
  | 0 => []
  | 1 => []
  | m + 2 =>
    let v := seqWPairEEE (shiftSeq seq 1) (m + 1)
    if v.1 = v.2 then
      if (rightExtensions (gaussLangSeq seq 1) v.1).ncard = 2 ∨ seq 0 = 0 then
        if rightExtensions (gaussLangSeq seq 1) v.1 = {1, 2}
          then List.replicate (seq 0) 0 else []
      else List.replicate (seq 0) 0
    else
      if rightExtensions (gaussLangSeq seq 1) v.2 = {1, 2}
        then List.replicate (seq 0) 0 else []

private lemma substWord_rep1 (k j : ℕ) :
    substWord (gaussSubstEEE k) (List.replicate j 0) = List.replicate j 1 := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, substWord_cons, gaussSubstEEE_zero, ih, List.replicate_succ]; rfl

/-- Boundary prefix parity and decomposition (`\ref{biprefix}`, `L1772`):
for all `m ≥ 1`, `a_m^+ = a_m^- = []` if `m` is even and `0^{k_0} 2` if `m` is odd, and
`w_m^±(seq) = a_m^±(seq) ++ G_{k_0}(w_{m-1}^±(shiftSeq seq 1)) ++ b_m^±(seq)`. -/
theorem biprefix (seq : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    aPlusEEE seq m = (if m % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]) ∧
    aMinusEEE seq m = (if m % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]) ∧
    seqWPlusEEE seq m = aPlusEEE seq m ++
      substWord (gaussSubstEEE (seq 0)) (seqWPlusEEE (shiftSeq seq 1) (m - 1)) ++
      bPlusEEE seq m ∧
    seqWMinusEEE seq m = aMinusEEE seq m ++
      substWord (gaussSubstEEE (seq 0)) (seqWMinusEEE (shiftSeq seq 1) (m - 1)) ++
      bMinusEEE seq m := by
  rcases m with _ | _ | k
  · omega
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [seqWPlusEEE_one, aPlusEEE, bPlusEEE, seqWPlusEEE_zero]
    · rw [seqWMinusEEE_one]
      dsimp only [aMinusEEE, bMinusEEE]
      simp only [Nat.sub_self, seqWMinusEEE_zero, shiftSeq_apply, Nat.add_zero, substWord_rep1,
        List.append_nil]
  · have hk2 : (k + 2) % 2 = k % 2 := by omega
    have h1 := seqWPairEEE_ind k (shiftSeq seq 1)
    have ha_plus : aPlusEEE seq (k + 2) =
        if (k + 2) % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2] := by
      dsimp only [aPlusEEE]; rw [hk2]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have h02 : leftExtensions (gaussLangSeq seq 1)
            (seqWPlusEEE (shiftSeq seq 1) (k + 1)) = {0, 2} := by
          simpa [← gaussLangSeq_eq_gaussLang_shiftSeq] using (h1.2.2.2.2.2.1 hk0).1
        simp [hk0, h02]
      · have h12 : leftExtensions (gaussLangSeq seq 1)
            (seqWPlusEEE (shiftSeq seq 1) (k + 1)) = {1, 2} := by
          simpa [← gaussLangSeq_eq_gaussLang_shiftSeq] using (h1.2.2.2.2.2.2.1 hk1).1
        simp [hk1, h12, pair_02_ne_12.symm]
    have ha_minus : aMinusEEE seq (k + 2) =
        if (k + 2) % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2] := by
      dsimp only [aMinusEEE]; rw [hk2]
    refine ⟨ha_plus, ha_minus, ?_, ?_⟩
    · rw [seqWPlusEEE_def, seqWPairEEE_succ]
      by_cases h1 : (seqWPairEEE (shiftSeq seq 1) (k + 1)).1 =
          (seqWPairEEE (shiftSeq seq 1) (k + 1)).2
      · by_cases h2 : (rightExtensions (gaussLangSeq seq 1)
            (seqWPairEEE (shiftSeq seq 1) (k + 1)).1).ncard = 2 ∨ seq 0 = 0
        · dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          dsimp only [aPlusEEE, bPlusEEE]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          rw [show k + 2 - 1 = k + 1 from rfl, seqWPlusEEE_def, h1]
        · dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          dsimp only [aPlusEEE, bPlusEEE]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), List.append_nil]
          rw [show k + 2 - 1 = k + 1 from rfl, seqWPlusEEE_def]
      · dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        dsimp only [aPlusEEE, bPlusEEE]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        rw [show k + 2 - 1 = k + 1 from rfl, seqWPlusEEE_def]
    · rw [seqWMinusEEE_def, seqWPairEEE_succ]
      by_cases h1 : (seqWPairEEE (shiftSeq seq 1) (k + 1)).1 =
          (seqWPairEEE (shiftSeq seq 1) (k + 1)).2
      · by_cases h2 : (rightExtensions (gaussLangSeq seq 1)
            (seqWPairEEE (shiftSeq seq 1) (k + 1)).1).ncard = 2 ∨ seq 0 = 0
        · dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          dsimp only [aMinusEEE, bMinusEEE]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          rw [show k + 2 - 1 = k + 1 from rfl, seqWMinusEEE_def, ← h1]
          have h_if : (if leftExtensions (gaussLangSeq seq 1)
                (seqWPairEEE (shiftSeq seq 1) (k + 1)).1 = {0, 2} then ([] : Word3)
              else List.replicate (seq 0) 0 ++ [2]) =
              (if k % 2 = 0 then ([] : Word3) else List.replicate (seq 0) 0 ++ [2]) := by
            have h' := ha_plus
            dsimp only [aPlusEEE] at h'; rw [hk2, seqWPlusEEE_def] at h'
            exact h'
          rw [h_if]
        · dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          dsimp only [aMinusEEE, bMinusEEE]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          rw [show k + 2 - 1 = k + 1 from rfl, seqWMinusEEE_def, ← h1]
          have h_if : (if leftExtensions (gaussLangSeq seq 1)
                (seqWPairEEE (shiftSeq seq 1) (k + 1)).1 = {0, 2} then ([] : Word3)
              else List.replicate (seq 0) 0 ++ [2]) =
              (if k % 2 = 0 then ([] : Word3) else List.replicate (seq 0) 0 ++ [2]) := by
            have h' := ha_plus
            dsimp only [aPlusEEE] at h'; rw [hk2, seqWPlusEEE_def] at h'
            exact h'
          rw [h_if]
      · dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        dsimp only [aMinusEEE, bMinusEEE]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        rw [show k + 2 - 1 = k + 1 from rfl, seqWMinusEEE_def]

private lemma bPlusEEE_cases (seq : ℕ → ℕ) (m : ℕ) :
    bPlusEEE seq m = [] ∨ bPlusEEE seq m = List.replicate (seq 0) 0 := by
  rcases m with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inl rfl
  · dsimp only [bPlusEEE]; split_ifs <;> simp

private lemma bMinusEEE_cases (seq : ℕ → ℕ) (m : ℕ) :
    bMinusEEE seq m = [] ∨ bMinusEEE seq m = List.replicate (seq 0) 0 := by
  rcases m with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inl rfl
  · dsimp only [bMinusEEE]; split_ifs <;> simp

/-- Upper-triangular abelianization coordinates `R(w) = [|w|, |w|₁ + |w|₂, |w|₂]^T` (`L1811`). -/
def rVecEEE (w : Word3) : Fin 3 → ℤ :=
  ![(w.length : ℤ), ((w.count 1 + w.count 2 : ℕ) : ℤ), (w.count 2 : ℤ)]

private lemma rVecEEE_nil : rVecEEE [] = ![0, 0, 0] := by ext i; fin_cases i <;> rfl

private lemma rVecEEE_append (u v : Word3) :
    rVecEEE (u ++ v) = rVecEEE u + rVecEEE v := by
  ext i; fin_cases i <;> simp [rVecEEE, List.count_append]; omega

private lemma rVecEEE_rep0 (k : ℕ) :
    rVecEEE (List.replicate k 0) = ![(k : ℤ), 0, 0] := by
  ext i; fin_cases i <;> simp [rVecEEE, List.count_replicate]

private lemma rVecEEE_rep1 (k : ℕ) :
    rVecEEE (List.replicate k 1) = ![(k : ℤ), (k : ℤ), 0] := by
  ext i; fin_cases i <;> simp [rVecEEE, List.count_replicate]

private lemma rVecEEE_rep02 (k : ℕ) :
    rVecEEE (List.replicate k 0 ++ [2]) = ![(k : ℤ) + 1, 1, 1] := by
  rw [rVecEEE_append, rVecEEE_rep0]; ext i; fin_cases i <;> rfl

private lemma rVecEEE_subst_gaussSubstEEE (k : ℕ) (v : Word3) :
    rVecEEE (substWord (gaussSubstEEE k) v) =
      ![rVecEEE v 0 + (k : ℤ) * rVecEEE v 1 + rVecEEE v 2, rVecEEE v 0, rVecEEE v 1] := by
  induction v with
  | nil => rw [substWord_nil, rVecEEE_nil]; ext i; fin_cases i <;> simp
  | cons c t ih =>
    rw [substWord_cons, rVecEEE_append, ih]
    rcases fin3_cases c with rfl | rfl | rfl
    · rw [gaussSubstEEE_zero]; ext i; fin_cases i <;> simp [rVecEEE] <;> ring
    · rw [gaussSubstEEE_one, rVecEEE_rep02]; ext i; fin_cases i <;> simp [rVecEEE] <;> ring
    · rw [gaussSubstEEE_two, rVecEEE_rep02]; ext i; fin_cases i <;> simp [rVecEEE] <;> ring

private lemma rVecEEE_step_aux (k : ℕ) (a b v : Word3) {m : ℕ}
    (ha : a = (if m % 2 = 0 then [] else List.replicate k 0 ++ [2]))
    (hb : b = [] ∨ b = List.replicate k 0) :
    let A : ℤ := if m % 2 = 0 then 0 else 1
    let B : ℤ := if b = [] then 0 else 1
    rVecEEE (a ++ substWord (gaussSubstEEE k) v ++ b) =
      ![A * ((k : ℤ) + 1) + rVecEEE v 0 + (k : ℤ) * rVecEEE v 1 + rVecEEE v 2 + B * (k : ℤ),
        A + rVecEEE v 0, A + rVecEEE v 1] := by
  have hrb : rVecEEE b = ![(if b = [] then (0 : ℤ) else 1) * (k : ℤ), 0, 0] := by
    rcases hb with rfl | rfl
    · simp [rVecEEE_nil]
    · by_cases hk : k = 0 <;> simp [hk, rVecEEE_nil, rVecEEE_rep0]
  have hra : rVecEEE a =
      ![(if m % 2 = 0 then (0 : ℤ) else 1) * ((k : ℤ) + 1),
        if m % 2 = 0 then 0 else 1, if m % 2 = 0 then 0 else 1] := by
    rw [ha]; split_ifs <;> simp [rVecEEE_nil, rVecEEE_rep02]
  rw [rVecEEE_append, rVecEEE_append, hra, rVecEEE_subst_gaussSubstEEE, hrb]
  ext i; fin_cases i <;> simp; ring

private lemma rVecEEE_step_plus (seq : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let v := seqWPlusEEE (shiftSeq seq 1) (m - 1)
    let A : ℤ := if m % 2 = 0 then 0 else 1
    let B : ℤ := if bPlusEEE seq m = [] then 0 else 1
    rVecEEE (seqWPlusEEE seq m) =
      ![A * ((seq 0 : ℤ) + 1) + rVecEEE v 0 + (seq 0 : ℤ) * rVecEEE v 1 + rVecEEE v 2 +
          B * (seq 0 : ℤ),
        A + rVecEEE v 0, A + rVecEEE v 1] := by
  obtain ⟨ha, _, hseq, _⟩ := biprefix seq hm
  rw [hseq]; exact rVecEEE_step_aux (seq 0) _ _ _ ha (bPlusEEE_cases seq m)

private lemma rVecEEE_step_minus (seq : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let v := seqWMinusEEE (shiftSeq seq 1) (m - 1)
    let A : ℤ := if m % 2 = 0 then 0 else 1
    let B : ℤ := if bMinusEEE seq m = [] then 0 else 1
    rVecEEE (seqWMinusEEE seq m) =
      ![A * ((seq 0 : ℤ) + 1) + rVecEEE v 0 + (seq 0 : ℤ) * rVecEEE v 1 + rVecEEE v 2 +
          B * (seq 0 : ℤ),
        A + rVecEEE v 0, A + rVecEEE v 1] := by
  obtain ⟨_, ha, _, hseq⟩ := biprefix seq hm
  rw [hseq]; exact rVecEEE_step_aux (seq 0) _ _ _ ha (bMinusEEE_cases seq m)

private lemma rVecEEE_nonneg (w : Word3) (i : Fin 3) : 0 ≤ rVecEEE w i := by
  fin_cases i <;> simp [rVecEEE]; omega

private lemma rVecEEE_diff_one (seq : ℕ → ℕ) :
    rVecEEE (seqWMinusEEE seq 1) 0 - rVecEEE (seqWPlusEEE seq 1) 0 = (seq 1 : ℤ) ∧
    rVecEEE (seqWMinusEEE seq 1) 1 - rVecEEE (seqWPlusEEE seq 1) 1 = (seq 1 : ℤ) ∧
    rVecEEE (seqWMinusEEE seq 1) 2 - rVecEEE (seqWPlusEEE seq 1) 2 = 0 := by
  rw [seqWPlusEEE_one, seqWMinusEEE_one, rVecEEE_append, rVecEEE_rep02, rVecEEE_rep1]; simp

private lemma seqWPairEEE_self_eq {seq : ℕ → ℕ} {k : ℕ}
    (hv_eq : seqWPlusEEE (shiftSeq seq 1) (k + 1) = seqWMinusEEE (shiftSeq seq 1) (k + 1))
    (hun : (rightExtensions (gaussLangSeq seq 1) (seqWPlusEEE (shiftSeq seq 1) (k + 1))).ncard = 2 ∨
      seq 0 = 0) :
    seqWPlusEEE seq (k + 2) = seqWMinusEEE seq (k + 2) := by
  rw [seqWPlusEEE_def, seqWMinusEEE_def, seqWPairEEE_succ]
  rw [seqWPlusEEE_def, seqWMinusEEE_def] at hv_eq
  rw [seqWPlusEEE_def] at hun
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_eq h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hun h)]

private lemma eeeseqsbounding_part_a_ind (k : ℕ) : ∀ seq : ℕ → ℕ,
    let w₀ := seqWPlusEEE seq (k + 1)
    let w₁ := seqWMinusEEE seq (k + 1)
    w₀ = w₁ ∨
    (1 ≤ rVecEEE w₁ 0 - rVecEEE w₀ 0 ∧ 0 ≤ rVecEEE w₁ 1 - rVecEEE w₀ 1 ∧
      0 ≤ rVecEEE w₁ 2 - rVecEEE w₀ 2 ∧
      rightExtensions (gaussLang seq) w₀ = {0, 1} ∧
      rightExtensions (gaussLang seq) w₁ = {0, 2}) ∨
    (1 ≤ rVecEEE w₁ 0 - rVecEEE w₀ 0 ∧ 1 ≤ rVecEEE w₁ 1 - rVecEEE w₀ 1 ∧
      0 ≤ rVecEEE w₁ 2 - rVecEEE w₀ 2) := by
  induction k with
  | zero =>
    intro seq w₀ w₁
    rcases Nat.eq_zero_or_pos (seq 1) with hk1 | hk1
    · left; simp [w₀, w₁, seqWPlusEEE_one, seqWMinusEEE_one, hk1]
    · right; right; obtain ⟨d0, d1, d2⟩ := rVecEEE_diff_one seq
      exact ⟨by change (1 : ℤ) ≤ rVecEEE (seqWMinusEEE seq 1) 0 - rVecEEE (seqWPlusEEE seq 1) 0
                omega,
             by change (1 : ℤ) ≤ rVecEEE (seqWMinusEEE seq 1) 1 - rVecEEE (seqWPlusEEE seq 1) 1
                omega,
             by change (0 : ℤ) ≤ rVecEEE (seqWMinusEEE seq 1) 2 - rVecEEE (seqWPlusEEE seq 1) 2
                omega⟩
  | succ k ih =>
    intro seq w₀ w₁
    have hr0 := rVecEEE_step_plus seq (m := k + 2) (by omega)
    have hr1 := rVecEEE_step_minus seq (m := k + 2) (by omega)
    change rVecEEE w₀ = _ at hr0; change rVecEEE w₁ = _ at hr1
    rw [show k + 2 - 1 = k + 1 from rfl] at hr0 hr1
    change _ = ![_, _, _] at hr0 hr1
    have hk0_nn : (0 : ℤ) ≤ seq 0 := Int.natCast_nonneg _
    rcases ih (shiftSeq seq 1) with hv_eq | ⟨hd0, hd1, hd2, hr_v0, hr_v1⟩ | ⟨hd0, hd1, hd2⟩
    · have hrv : rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) =
          rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) := congrArg rVecEEE hv_eq.symm
      by_cases hun : (rightExtensions (gaussLangSeq seq 1)
          (seqWPlusEEE (shiftSeq seq 1) (k + 1))).ncard = 2 ∨ seq 0 = 0
      · exact Or.inl (seqWPairEEE_self_eq hv_eq hun)
      · have hv_eq' : (seqWPairEEE (shiftSeq seq 1) (k + 1)).1 =
            (seqWPairEEE (shiftSeq seq 1) (k + 1)).2 := by
          simpa [seqWPlusEEE_def, seqWMinusEEE_def] using hv_eq
        have hun' : ¬ ((rightExtensions (gaussLangSeq seq 1)
            (seqWPairEEE (shiftSeq seq 1) (k + 1)).1).ncard = 2 ∨ seq 0 = 0) := by
          simpa [seqWPlusEEE_def] using hun
        push Not at hun; rcases hun with ⟨hrc_ne2, hk0_ne⟩
        have hk0_pos : 1 ≤ seq 0 := Nat.pos_of_ne_zero hk0_ne
        have hv0_ind := seqWPairEEE_ind k (shiftSeq seq 1)
        have hrc3 : (rightExtensions (gaussLangSeq seq 1)
            (seqWPlusEEE (shiftSeq seq 1) (k + 1))).ncard = 3 := by
          rcases hv0_ind.2.2.2.2.2.2.2.2.2.1 with h | h <;>
            rw [← gaussLangSeq_eq_gaussLang_shiftSeq] at h
          exacts [absurd h hrc_ne2, h]
        have hv0_bis : (gaussLangSeq seq 1).IsBispecial
            (seqWPlusEEE (shiftSeq seq 1) (k + 1)) := by
          rw [gaussLangSeq_eq_gaussLang_shiftSeq]; exact hv0_ind.2.1
        have hnu := prop_eee_non_unique seq hv0_bis (by rw [hv0_ind.2.2.1]; omega) hrc3
        dsimp only at hnu
        have hb0 : bPlusEEE seq (k + 2) = [] := by
          dsimp only [bPlusEEE]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_eq' h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hun')]
        have hb1 : bMinusEEE seq (k + 2) = List.replicate (seq 0) 0 := by
          dsimp only [bMinusEEE]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_eq' h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hun')]
        have hw0_f : w₀ = (if leftExtensions (gaussLangSeq seq 1)
              (seqWPlusEEE (shiftSeq seq 1) (k + 1)) = {0, 2} then []
            else List.replicate (seq 0) 0 ++ [2]) ++
            substWord (gaussSubstEEE (seq 0)) (seqWPlusEEE (shiftSeq seq 1) (k + 1)) := by
          have hbp := (biprefix seq (by omega : 1 ≤ k + 2)).2.2.1
          change w₀ = aPlusEEE seq (k + 2) ++
            substWord (gaussSubstEEE (seq 0)) (seqWPlusEEE (shiftSeq seq 1) (k + 1)) ++
            bPlusEEE seq (k + 2) at hbp
          rw [hb0, List.append_nil] at hbp
          exact hbp
        have hw1_f : w₁ = w₀ ++ List.replicate (seq 0) 0 := by
          have hbp := (biprefix seq (by omega : 1 ≤ k + 2)).2.2.2
          have ha_eq : aMinusEEE seq (k + 2) = aPlusEEE seq (k + 2) :=
            (biprefix seq (by omega : 1 ≤ k + 2)).2.1.trans
              (biprefix seq (by omega : 1 ≤ k + 2)).1.symm
          change w₁ = aMinusEEE seq (k + 2) ++
            substWord (gaussSubstEEE (seq 0)) (seqWMinusEEE (shiftSeq seq 1) (k + 1)) ++
            bMinusEEE seq (k + 2) at hbp
          rw [ha_eq, hb1, ← hv_eq] at hbp
          exact hbp.trans (congrArg (· ++ List.replicate (seq 0) 0) hw0_f.symm)
        rw [← hw0_f, ← hw1_f] at hnu
        obtain ⟨hr_w0, hr_w1⟩ := hnu.2.2.2.2.2.2.2 hk0_pos
        have hb1_ne : bMinusEEE seq (k + 2) ≠ [] := by rw [hb1]; simp [hk0_ne]
        have h0 : rVecEEE w₁ 0 - rVecEEE w₀ 0 = (seq 0 : ℤ) := by
          rw [hr1, hr0, hb0, ite_eq_right_iff.mpr (fun h ↦ absurd h hb1_ne), hrv]; simp
        have h1 : rVecEEE w₁ 1 - rVecEEE w₀ 1 = 0 := by rw [hr1, hr0, hrv]; simp
        have h2 : rVecEEE w₁ 2 - rVecEEE w₀ 2 = 0 := by rw [hr1, hr0, hrv]; simp
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega, hr_w0, hr_w1⟩)
    · have hb0 : bPlusEEE seq (k + 2) = [] := by
        dsimp only [bPlusEEE]
        have hr_v0' : rightExtensions (gaussLangSeq seq 1)
            (seqWPlusEEE (shiftSeq seq 1) (k + 1)) = {0, 1} := by
          rwa [gaussLangSeq_eq_gaussLang_shiftSeq]
        have hne12 : rightExtensions (gaussLangSeq seq 1)
            (seqWPlusEEE (shiftSeq seq 1) (k + 1)) ≠ {1, 2} := by
          rw [hr_v0']; intro h; have := Set.ext_iff.1 h 0; simp at this
        have hne_v : seqWPlusEEE (shiftSeq seq 1) (k + 1) ≠
            seqWMinusEEE (shiftSeq seq 1) (k + 1) := fun heq ↦ by
          have h012 : ({0, 1} : Set (Fin 3)) = {0, 2} := by
            rw [← hr_v0, heq, hr_v1]
          have := Set.ext_iff.1 h012 1; simp at this
        rw [seqWPlusEEE_def, seqWMinusEEE_def] at hne_v
        rw [seqWPlusEEE_def] at hne12
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_v),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne12)]
      have hbm_nn : 0 ≤ (if bMinusEEE seq (k + 2) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
        split_ifs <;> omega
      have h0 : rVecEEE w₁ 0 - rVecEEE w₀ 0 =
          (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 0 -
            rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 0) +
          (seq 0 : ℤ) * (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 1 -
            rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 1) +
          (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 2 -
            rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 2) +
          (if bMinusEEE seq (k + 2) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
        rw [hr1, hr0, hb0]; simp; ring
      have h1 : rVecEEE w₁ 1 - rVecEEE w₀ 1 = rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 0 -
          rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 0 := by rw [hr1, hr0]; simp
      have h2 : rVecEEE w₁ 2 - rVecEEE w₀ 2 = rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 1 -
          rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 1 := by rw [hr1, hr0]; simp
      have hmul : 0 ≤ (seq 0 : ℤ) * (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 1 -
          rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 1) := mul_nonneg hk0_nn hd1
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · have hmul_ge : (seq 0 : ℤ) ≤ (seq 0 : ℤ) *
          (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 1 -
            rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 1) := by
        calc (seq 0 : ℤ) = (seq 0 : ℤ) * 1 := (mul_one _).symm
          _ ≤ (seq 0 : ℤ) * _ := mul_le_mul_of_nonneg_left hd1 hk0_nn
      have hbp_le : (if bPlusEEE seq (k + 2) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) ≤ seq 0 := by
        split_ifs <;> omega
      have hbm_nn : 0 ≤ (if bMinusEEE seq (k + 2) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
        split_ifs <;> omega
      have h0 : rVecEEE w₁ 0 - rVecEEE w₀ 0 =
          (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 0 -
            rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 0) +
          (seq 0 : ℤ) * (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 1 -
            rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 1) +
          (rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 2 -
            rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 2) +
          (if bMinusEEE seq (k + 2) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) -
          (if bPlusEEE seq (k + 2) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
        rw [hr1, hr0]; simp; ring
      have h1 : rVecEEE w₁ 1 - rVecEEE w₀ 1 = rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 0 -
          rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 0 := by rw [hr1, hr0]; simp
      have h2 : rVecEEE w₁ 2 - rVecEEE w₀ 2 = rVecEEE (seqWMinusEEE (shiftSeq seq 1) (k + 1)) 1 -
          rVecEEE (seqWPlusEEE (shiftSeq seq 1) (k + 1)) 1 := by rw [hr1, hr0]; simp
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)

private lemma eeeseqsbounding_odd_step (seq : ℕ → ℕ) {m : ℕ} (hm_even : m % 2 = 0) (hm2 : 2 ≤ m)
    (hprev : 2 ≤ rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 0 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 0 ∧
      2 ≤ rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1 ∧
      1 ≤ rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 2 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 2) :
    1 ≤ rVecEEE (seqWPlusEEE seq m) 0 - rVecEEE (seqWMinusEEE seq (m - 1)) 0 ∧
    0 ≤ rVecEEE (seqWPlusEEE seq m) 1 - rVecEEE (seqWMinusEEE seq (m - 1)) 1 ∧
    0 ≤ rVecEEE (seqWPlusEEE seq m) 2 - rVecEEE (seqWMinusEEE seq (m - 1)) 2 := by
  have hp := rVecEEE_step_plus seq (m := m) (by omega)
  have hm := rVecEEE_step_minus seq (m := m - 1) (by omega)
  have hm1_odd : (m - 1) % 2 = 1 := by omega
  rw [show m - 1 - 1 = m - 2 from by omega] at hm
  simp only [hm_even, ↓reduceIte, hm1_odd, one_ne_zero] at hp hm
  change _ = ![_, _, _] at hp hm
  have hk0_nn : (0 : ℤ) ≤ seq 0 := Int.natCast_nonneg _
  have hmul_ge : 2 * (seq 0 : ℤ) ≤ (seq 0 : ℤ) *
      (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1) := by
    calc 2 * (seq 0 : ℤ) = (seq 0 : ℤ) * 2 := by ring
      _ ≤ (seq 0 : ℤ) * _ := mul_le_mul_of_nonneg_left hprev.2.1 hk0_nn
  have hbp_nn : 0 ≤ (if bPlusEEE seq m = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
    split_ifs <;> omega
  have hbm_le : (if bMinusEEE seq (m - 1) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) ≤ seq 0 := by
    split_ifs <;> omega
  have h0 : rVecEEE (seqWPlusEEE seq m) 0 - rVecEEE (seqWMinusEEE seq (m - 1)) 0 =
      -((seq 0 : ℤ) + 1) +
      (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 0 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 0) +
      (seq 0 : ℤ) * (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1) +
      (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 2 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 2) +
      (if bPlusEEE seq m = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) -
      (if bMinusEEE seq (m - 1) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
    rw [hp, hm]; simp; ring
  have h1 : rVecEEE (seqWPlusEEE seq m) 1 - rVecEEE (seqWMinusEEE seq (m - 1)) 1 =
      -1 + (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 0 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 0) := by rw [hp, hm]; simp; ring
  have h2 : rVecEEE (seqWPlusEEE seq m) 2 - rVecEEE (seqWMinusEEE seq (m - 1)) 2 =
      -1 + (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1) := by rw [hp, hm]; simp; ring
  exact ⟨by omega, by omega, by omega⟩

private lemma eeeseqsbounding_even_step (seq : ℕ → ℕ) {m : ℕ} (hm_odd : m % 2 = 1) (hm3 : 3 ≤ m)
    (hprev : 1 ≤ rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 0 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 0 ∧
      0 ≤ rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1 ∧
      0 ≤ rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 2 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 2) :
    2 ≤ rVecEEE (seqWPlusEEE seq m) 0 - rVecEEE (seqWMinusEEE seq (m - 1)) 0 ∧
    2 ≤ rVecEEE (seqWPlusEEE seq m) 1 - rVecEEE (seqWMinusEEE seq (m - 1)) 1 ∧
    1 ≤ rVecEEE (seqWPlusEEE seq m) 2 - rVecEEE (seqWMinusEEE seq (m - 1)) 2 := by
  have hp := rVecEEE_step_plus seq (m := m) (by omega)
  have hm := rVecEEE_step_minus seq (m := m - 1) (by omega)
  have hm1_even : (m - 1) % 2 = 0 := by omega
  rw [show m - 1 - 1 = m - 2 from by omega] at hm
  simp only [hm_odd, one_ne_zero, ↓reduceIte, hm1_even] at hp hm
  change _ = ![_, _, _] at hp hm
  have hk0_nn : (0 : ℤ) ≤ seq 0 := Int.natCast_nonneg _
  have hmul : 0 ≤ (seq 0 : ℤ) *
      (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1) := mul_nonneg hk0_nn hprev.2.1
  have hbp_nn : 0 ≤ (if bPlusEEE seq m = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
    split_ifs <;> omega
  have hbm_le : (if bMinusEEE seq (m - 1) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) ≤ seq 0 := by
    split_ifs <;> omega
  have h0 : rVecEEE (seqWPlusEEE seq m) 0 - rVecEEE (seqWMinusEEE seq (m - 1)) 0 =
      ((seq 0 : ℤ) + 1) +
      (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 0 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 0) +
      (seq 0 : ℤ) * (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1) +
      (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 2 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 2) +
      (if bPlusEEE seq m = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) -
      (if bMinusEEE seq (m - 1) = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
    rw [hp, hm]; simp; ring
  have h1 : rVecEEE (seqWPlusEEE seq m) 1 - rVecEEE (seqWMinusEEE seq (m - 1)) 1 =
      1 + (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 0 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 0) := by rw [hp, hm]; simp; ring
  have h2 : rVecEEE (seqWPlusEEE seq m) 2 - rVecEEE (seqWMinusEEE seq (m - 1)) 2 =
      1 + (rVecEEE (seqWPlusEEE (shiftSeq seq 1) (m - 1)) 1 -
        rVecEEE (seqWMinusEEE (shiftSeq seq 1) (m - 2)) 1) := by rw [hp, hm]; simp; ring
  exact ⟨by omega, by omega, by omega⟩

private lemma eeeseqsbounding_w2_sub_w1 (seq : ℕ → ℕ) :
    1 ≤ rVecEEE (seqWPlusEEE seq 2) 0 - rVecEEE (seqWMinusEEE seq 1) 0 ∧
    0 ≤ rVecEEE (seqWPlusEEE seq 2) 1 - rVecEEE (seqWMinusEEE seq 1) 1 ∧
    0 ≤ rVecEEE (seqWPlusEEE seq 2) 2 - rVecEEE (seqWMinusEEE seq 1) 2 := by
  have hp2 := rVecEEE_step_plus seq (m := 2) (by omega)
  simp only [show (2 : ℕ) % 2 = 0 from rfl, ↓reduceIte] at hp2
  change _ = ![_, _, _] at hp2
  have hv1 : rVecEEE (seqWPlusEEE (shiftSeq seq 1) 1) = ![(seq 1 : ℤ) + 1, 1, 1] := by
    rw [seqWPlusEEE_one, rVecEEE_rep02, shiftSeq_apply]
  have hm1 : rVecEEE (seqWMinusEEE seq 1) = ![(seq 0 : ℤ) + 1 + seq 1, 1 + seq 1, 1] := by
    rw [seqWMinusEEE_one, rVecEEE_append, rVecEEE_rep02, rVecEEE_rep1]
    ext i; fin_cases i <;> simp
  have hb_nn : 0 ≤ (if bPlusEEE seq 2 = [] then (0 : ℤ) else 1) * (seq 0 : ℤ) := by
    split_ifs <;> omega
  rw [hp2, hm1, hv1]
  refine ⟨?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · simp

private lemma eeeseqsbounding_part_b_ind (k : ℕ) : ∀ seq : ℕ → ℕ,
    (1 ≤ rVecEEE (seqWPlusEEE seq (2 * k + 2)) 0 - rVecEEE (seqWMinusEEE seq (2 * k + 1)) 0 ∧
      0 ≤ rVecEEE (seqWPlusEEE seq (2 * k + 2)) 1 - rVecEEE (seqWMinusEEE seq (2 * k + 1)) 1 ∧
      0 ≤ rVecEEE (seqWPlusEEE seq (2 * k + 2)) 2 - rVecEEE (seqWMinusEEE seq (2 * k + 1)) 2) ∧
    (2 ≤ rVecEEE (seqWPlusEEE seq (2 * k + 3)) 0 - rVecEEE (seqWMinusEEE seq (2 * k + 2)) 0 ∧
      2 ≤ rVecEEE (seqWPlusEEE seq (2 * k + 3)) 1 - rVecEEE (seqWMinusEEE seq (2 * k + 2)) 1 ∧
      1 ≤ rVecEEE (seqWPlusEEE seq (2 * k + 3)) 2 - rVecEEE (seqWMinusEEE seq (2 * k + 2)) 2) := by
  induction k with
  | zero =>
    intro seq
    exact ⟨eeeseqsbounding_w2_sub_w1 seq,
      eeeseqsbounding_even_step seq (by omega) (by omega)
        (eeeseqsbounding_w2_sub_w1 (shiftSeq seq 1))⟩
  | succ k ih =>
    intro seq
    obtain ⟨ho_sub, he_sub⟩ := ih (shiftSeq seq 1)
    have hodd := eeeseqsbounding_odd_step seq (m := 2 * (k + 1) + 2) (by omega) (by omega)
      (by simpa [show 2 * (k + 1) + 2 - 1 = 2 * k + 3 from by omega,
        show 2 * (k + 1) + 2 - 2 = 2 * k + 2 from by omega] using he_sub)
    obtain ⟨ho_sub', _⟩ := ih (shiftSeq (shiftSeq seq 1) 1)
    have hodd' := eeeseqsbounding_odd_step (shiftSeq seq 1) (m := 2 * (k + 1) + 2) (by omega)
      (by omega) (by
        have he2 := (ih (shiftSeq (shiftSeq seq 1) 1)).2
        simpa [show 2 * (k + 1) + 2 - 1 = 2 * k + 3 from by omega,
          show 2 * (k + 1) + 2 - 2 = 2 * k + 2 from by omega] using he2)
    have heven := eeeseqsbounding_even_step seq (m := 2 * (k + 1) + 3) (by omega) (by omega)
      (by simpa [show 2 * (k + 1) + 3 - 1 = 2 * (k + 1) + 2 from by omega,
        show 2 * (k + 1) + 3 - 2 = 2 * (k + 1) + 1 from by omega] using hodd')
    exact ⟨hodd, heven⟩

/-- Bounding and length monotonicity (`\ref{eeeseqsbounding}`, `L1729`):
(a) `R(w_m^+(seq)) ≤ R(w_m^-(seq))` componentwise for all `m`, and in particular
`|w_m^+(seq)| ≤ |w_m^-(seq)|`;
(b) `|w_m^-(seq)| < |w_{m+1}^+(seq)|` for all `m`. -/
theorem eeeseqsbounding (seq : ℕ → ℕ) (m : ℕ) :
    (∀ i : Fin 3, rVecEEE (seqWPlusEEE seq m) i ≤ rVecEEE (seqWMinusEEE seq m) i) ∧
    (seqWPlusEEE seq m).length ≤ (seqWMinusEEE seq m).length ∧
    (seqWMinusEEE seq m).length < (seqWPlusEEE seq (m + 1)).length := by
  have hr_le : ∀ i : Fin 3, rVecEEE (seqWPlusEEE seq m) i ≤ rVecEEE (seqWMinusEEE seq m) i := by
    cases m with
    | zero =>
      intro i; rw [seqWPlusEEE_zero, seqWMinusEEE_zero, rVecEEE_nil]
      have h0 := rVecEEE_nonneg (List.replicate (seq 0) 0) i
      fin_cases i <;> exact h0
    | succ k =>
      intro i
      rcases eeeseqsbounding_part_a_ind k seq with h | ⟨h0, h1, h2, _⟩ | ⟨h0, h1, h2⟩
      · rw [h]
      · fin_cases i
        · change rVecEEE (seqWPlusEEE seq (k + 1)) 0 ≤ rVecEEE (seqWMinusEEE seq (k + 1)) 0
          omega
        · exact Int.sub_nonneg.1 h1
        · exact Int.sub_nonneg.1 h2
      · fin_cases i
        · change rVecEEE (seqWPlusEEE seq (k + 1)) 0 ≤ rVecEEE (seqWMinusEEE seq (k + 1)) 0
          omega
        · change rVecEEE (seqWPlusEEE seq (k + 1)) 1 ≤ rVecEEE (seqWMinusEEE seq (k + 1)) 1
          omega
        · exact Int.sub_nonneg.1 h2
  have hlen_le : (seqWPlusEEE seq m).length ≤ (seqWMinusEEE seq m).length := by
    have := hr_le 0
    simp only [rVecEEE, Matrix.cons_val_zero, Int.ofNat_le] at this
    exact this
  have hlen_lt : (seqWMinusEEE seq m).length < (seqWPlusEEE seq (m + 1)).length := by
    rcases m with _ | m'
    · simp [seqWMinusEEE_zero, seqWPlusEEE_one]
    · obtain ⟨q, r, hr_lt, hq⟩ : ∃ q r, r < 2 ∧ m' = 2 * q + r :=
        ⟨m' / 2, m' % 2, Nat.mod_lt _ (by omega), (Nat.div_add_mod m' 2).symm⟩
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · have hodd := (eeeseqsbounding_part_b_ind q seq).1.1
        change (seqWMinusEEE seq (m' + 1)).length < (seqWPlusEEE seq (m' + 2)).length
        rw [show m' + 1 = 2 * q + 1 from by omega, show m' + 2 = 2 * q + 2 from by omega]
        simp [rVecEEE] at hodd; omega
      · have heven := (eeeseqsbounding_part_b_ind q seq).2.1
        change (seqWMinusEEE seq (m' + 1)).length < (seqWPlusEEE seq (m' + 2)).length
        rw [show m' + 1 = 2 * q + 2 from by omega, show m' + 2 = 2 * q + 3 from by omega]
        simp [rVecEEE] at heven; omega
  exact ⟨hr_le, hlen_le, hlen_lt⟩

/-! ### 3. Alternating Multiplicity Sum (`L1887`) and Main Complexity Bounds (`L776`) -/

private lemma length_seqWPlusEEE_ge (seq : ℕ → ℕ) (m : ℕ) :
    m ≤ (seqWPlusEEE seq m).length := by
  induction m with
  | zero => simp
  | succ k ih => obtain ⟨_, hle, hlt⟩ := eeeseqsbounding seq k; omega

private lemma seqWPlusEEE_strictMono_length (seq : ℕ → ℕ) :
    StrictMono (fun m ↦ (seqWPlusEEE seq m).length) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  obtain ⟨_, hle, hlt⟩ := eeeseqsbounding seq m; omega

private noncomputable def pairFinsetEEE (seq : ℕ → ℕ) (m : ℕ) : Finset Word3 :=
  {seqWPlusEEE seq m, seqWMinusEEE seq m}

private lemma sum_pairFinsetEEE (seq : ℕ → ℕ) (n m : ℕ) :
    (∑ w ∈ (pairFinsetEEE seq m).filter (· ∈ bispecialFinsetBelow (gaussLang seq) n),
      multiplicity (gaussLang seq) w) =
    (if (seqWPlusEEE seq m).length < n then multiplicity (gaussLang seq)
      (seqWPlusEEE seq m) else 0) +
    (if (seqWMinusEEE seq m).length < n then multiplicity (gaussLang seq)
      (seqWMinusEEE seq m) else 0) := by
  dsimp only [pairFinsetEEE]
  have hp_mem := seqWPlusEEE_mem_gaussLang seq m
  have hp_bis := seqWPlusEEE_isBispecial seq m
  have hm_mem := seqWMinusEEE_mem_gaussLang seq m
  obtain ⟨_, hneg, _, heq0⟩ := multiplicity_seqWPlusEEE_eq_neg_seqWMinusEEE seq m
  by_cases hweq : seqWPlusEEE seq m = seqWMinusEEE seq m
  · have hmp0 : multiplicity (gaussLang seq) (seqWPlusEEE seq m) = 0 := heq0 hweq
    have hmm0 : multiplicity (gaussLang seq) (seqWMinusEEE seq m) = 0 := by omega
    rw [hweq, Finset.pair_eq_singleton]
    by_cases hmem : seqWMinusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n
    · rw [Finset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
        Finset.sum_singleton, hmm0]; split_ifs <;> simp
    · rw [Finset.filter_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hmem),
        Finset.sum_empty, hmm0]; split_ifs <;> simp
  · rw [Finset.filter_insert, Finset.filter_singleton]
    have hp_iff : seqWPlusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n ↔
        (seqWPlusEEE seq m).length < n := by
      rw [mem_bispecialFinsetBelow_iff]; exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hp_mem, h, hp_bis⟩⟩
    by_cases hmm0 : multiplicity (gaussLang seq) (seqWMinusEEE seq m) = 0
    · have hmp0 : multiplicity (gaussLang seq) (seqWPlusEEE seq m) = 0 := by omega
      have hite_p : (if seqWPlusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n then
          multiplicity (gaussLang seq) (seqWPlusEEE seq m) else 0) =
          if (seqWPlusEEE seq m).length < n then
          multiplicity (gaussLang seq) (seqWPlusEEE seq m) else 0 := by
        split_ifs <;> simp only [hmp0]
      have hite_m : (if seqWMinusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n then
          multiplicity (gaussLang seq) (seqWMinusEEE seq m) else 0) =
          if (seqWMinusEEE seq m).length < n then
          multiplicity (gaussLang seq) (seqWMinusEEE seq m) else 0 := by
        split_ifs <;> simp only [hmm0]
      rw [← hite_p, ← hite_m]
      by_cases hp : seqWPlusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n <;>
        by_cases hm : seqWMinusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
          Finset.sum_insert (Finset.notMem_singleton.2 hweq), Finset.sum_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
          insert_empty_eq, Finset.sum_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
          Finset.sum_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
          ite_eq_left_iff.mpr (fun h ↦ absurd hm h), zero_add]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
          Finset.sum_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero]
    · have hm_bis : (gaussLang seq).IsBispecial (seqWMinusEEE seq m) :=
        seqWMinusEEE_isBispecial_of_ne seq hmm0
      have hm_iff : seqWMinusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n ↔
          (seqWMinusEEE seq m).length < n := by
        rw [mem_bispecialFinsetBelow_iff]; exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hm_mem, h, hm_bis⟩⟩
      by_cases hp : seqWPlusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n <;>
        by_cases hm : seqWMinusEEE seq m ∈ bispecialFinsetBelow (gaussLang seq) n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
          Finset.sum_insert (Finset.notMem_singleton.2 hweq), Finset.sum_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd (hp_iff.1 hp) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hm_iff.1 hm) h)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
          insert_empty_eq, Finset.sum_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd (hp_iff.1 hp) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hm_iff.not.1 hm)), add_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
          Finset.sum_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h (hp_iff.not.1 hp)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hm_iff.1 hm) h), zero_add]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
          Finset.sum_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h (hp_iff.not.1 hp)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hm_iff.not.1 hm)), add_zero]

/-- Alternating multiplicity sum over bispecial words of length `< n` (`L1887`):
for all `seq : ℕ → ℕ` and `n : ℕ`,
`∑ w ∈ bispecialFinsetBelow (gaussLang seq) n, multiplicity (gaussLang seq) w ∈ {0, 1}`. -/
theorem sum_multiplicity_bispecialFinsetBelow_mem (seq : ℕ → ℕ) (n : ℕ) :
    ∑ w ∈ bispecialFinsetBelow (gaussLang seq) n, multiplicity (gaussLang seq) w ∈
      ({0, 1} : Set ℤ) := by
  let S : Finset Word3 := (Finset.range (n + 1)).biUnion (pairFinsetEEE seq)
  have hsub : (bispecialFinsetBelow (gaussLang seq) n).filter
      (fun w ↦ multiplicity (gaussLang seq) w ≠ 0) ⊆ S := by
    intro w hw
    rw [Finset.mem_filter, mem_bispecialFinsetBelow_iff] at hw
    rcases hw with ⟨⟨hw_mem, hw_len, hw_bis⟩, hm_ne⟩
    have hcov := exists_eq_seqWPlusEEE_or_seqWMinusEEE seq hw_mem hw_bis (Or.inl hm_ne)
    have hm_le : bispecialAgeEEE seq w ≤ n := by
      have h1 := length_seqWPlusEEE_ge seq (bispecialAgeEEE seq w)
      rcases hcov with h | h
      · have hlen := congrArg List.length h.symm; omega
      · have h2 := (eeeseqsbounding seq (bispecialAgeEEE seq w)).2.1
        have hlen := congrArg List.length h.symm; omega
    rw [Finset.mem_biUnion]
    refine ⟨bispecialAgeEEE seq w, Finset.mem_range.2 (by omega), ?_⟩
    rcases hcov with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))
  have hsum_eq : ∑ w ∈ bispecialFinsetBelow (gaussLang seq) n, multiplicity (gaussLang seq) w =
      ∑ w ∈ S.filter (· ∈ bispecialFinsetBelow (gaussLang seq) n),
        multiplicity (gaussLang seq) w := by
    rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := S.filter _)]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext w; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub (Finset.mem_filter.2 ⟨h1, h2⟩), h1⟩, h2⟩,
      fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hlt_len : ∀ a b : ℕ, a < b →
      (seqWMinusEEE seq a).length < (seqWPlusEEE seq b).length := by
    intro a b hab
    obtain ⟨_, _, hstep⟩ := eeeseqsbounding seq a
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with h_eq | hlt'
    · rw [← h_eq]; exact hstep
    · exact hstep.trans ((seqWPlusEEE_strictMono_length seq) hlt')
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) (pairFinsetEEE seq) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have horder : ∀ a b : ℕ, a < b →
        ∀ u ∈ pairFinsetEEE seq a, ∀ v ∈ pairFinsetEEE seq b, u ≠ v := by
      intro a b hab u hu v hv huv
      have ha_lt_b := hlt_len a b hab
      have hu_le : u.length ≤ (seqWMinusEEE seq a).length := by
        simp only [pairFinsetEEE, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (eeeseqsbounding seq a).2.1
        · exact le_rfl
      have hv_ge : (seqWPlusEEE seq b).length ≤ v.length := by
        simp only [pairFinsetEEE, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact le_rfl
        · exact (eeeseqsbounding seq b).2.1
      have hlen_eq := congrArg List.length huv; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact horder m₁ m₂ hlt w hw₁ w hw₂ rfl
    · exact horder m₂ m₁ hgt w hw₂ w hw₁ rfl
  have hbi : (S.filter (· ∈ bispecialFinsetBelow (gaussLang seq) n)) =
      (Finset.range (n + 1)).biUnion
        (fun m ↦ (pairFinsetEEE seq m).filter (· ∈ bispecialFinsetBelow (gaussLang seq) n)) := by
    ext w; simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨⟨m, hm, hwm⟩, hwb⟩ ↦ ⟨m, hm, hwm, hwb⟩,
      fun ⟨m, hm, hwm, hwb⟩ ↦ ⟨⟨m, hm, hwm⟩, hwb⟩⟩
  have hdisj' : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun m ↦ (pairFinsetEEE seq m).filter (· ∈ bispecialFinsetBelow (gaussLang seq) n)) :=
    fun m₁ hm₁ m₂ hm₂ hne ↦
      (hdisj hm₁ hm₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hsum_eq, hbi, Finset.sum_biUnion hdisj']
  simp_rw [sum_pairFinsetEEE]
  have huniq : ∀ m₁ m₂ : ℕ,
      (seqWPlusEEE seq m₁).length < n → n ≤ (seqWMinusEEE seq m₁).length →
      (seqWPlusEEE seq m₂).length < n → n ≤ (seqWMinusEEE seq m₂).length → m₁ = m₂ := by
    intro m₁ m₂ hp1 hm1 hp2 hm2; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hlt_len m₁ m₂ hlt; omega
    · have := hlt_len m₂ m₁ hgt; omega
  by_cases hex : ∃ m ∈ Finset.range (n + 1),
      (seqWPlusEEE seq m).length < n ∧ n ≤ (seqWMinusEEE seq m).length
  · obtain ⟨m₀, hm₀_mem, hp0, hm0⟩ := hex
    have hnot0 : ¬ (seqWMinusEEE seq m₀).length < n := by omega
    rw [Finset.sum_eq_single m₀]
    · simp only [hp0, ↓reduceIte, hnot0, add_zero]
      obtain ⟨hnn, _, hle, _⟩ := multiplicity_seqWPlusEEE_eq_neg_seqWMinusEEE seq m₀
      rcases (by omega : multiplicity (gaussLang seq) (seqWPlusEEE seq m₀) = 0 ∨
          multiplicity (gaussLang seq) (seqWPlusEEE seq m₀) = 1) with h | h
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr rfl
    · intro m _ hm_ne
      obtain ⟨_, hneg, _, _⟩ := multiplicity_seqWPlusEEE_eq_neg_seqWMinusEEE seq m
      by_cases hpm : (seqWPlusEEE seq m).length < n
      · have hmm : (seqWMinusEEE seq m).length < n := by
          by_contra hge; exact hm_ne (huniq m m₀ hpm (by omega) hp0 hm0)
        simp only [hpm, ↓reduceIte, hmm, hneg]; omega
      · have hmm : ¬ (seqWMinusEEE seq m).length < n := by
          have := (eeeseqsbounding seq m).2.1; omega
        simp [hpm, hmm]
    · intro habs; exact absurd hm₀_mem habs
  · push Not at hex
    have hzero : ∑ x ∈ Finset.range (n + 1),
        ((if (seqWPlusEEE seq x).length < n then multiplicity (gaussLang seq) (seqWPlusEEE seq x)
            else 0) +
         (if (seqWMinusEEE seq x).length < n then multiplicity (gaussLang seq) (seqWMinusEEE seq x)
            else 0)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨_, hneg, _, _⟩ := multiplicity_seqWPlusEEE_eq_neg_seqWMinusEEE seq m
      by_cases hpm : (seqWPlusEEE seq m).length < n
      · have hmm : (seqWMinusEEE seq m).length < n := hex m hm hpm
        simp only [hpm, ↓reduceIte, hmm, hneg]; omega
      · have hmm : ¬ (seqWMinusEEE seq m).length < n := by
          have := (eeeseqsbounding seq m).2.1; omega
        simp [hpm, hmm]
    rw [hzero]; exact Or.inl rfl

/-- Complexity bounds for the Gauss language `gaussLang seq` (`L1891–1927`):
for every `seq : ℕ → ℕ` and every `n ≥ 1`,
`2 * n + 1 ≤ factorComplexity (gaussLang seq) n ≤ 3 * n`. -/
theorem factorComplexity_gaussLang_bounds (seq : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 * n + 1 ≤ factorComplexity (gaussLang seq) n ∧
      factorComplexity (gaussLang seq) n ≤ 3 * n := by
  have hstep : ∀ k : ℕ,
      2 * k + 1 ≤ factorComplexity (gaussLang seq) k ∧
      (1 ≤ k → factorComplexity (gaussLang seq) k ≤ 3 * k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, fun h ↦ by omega⟩
      have hfc0 := factorComplexity_zero_of_nil_mem (nil_mem_gaussLangSeq seq 0)
      rw [← gaussLang_def] at hfc0; omega
    | succ m ih =>
      have hdiff := factorComplexity_succ_sub_eq_bispecial_of_extendable
        (nil_mem_gaussLangSeq seq 0) (gaussLang_isExtendable seq) m
      rw [← gaussLang_def, factorComplexity_gaussLang_one] at hdiff
      have hsum := sum_multiplicity_bispecialFinsetBelow_mem seq m
      have hsum_bounds : (0 : ℤ) ≤ ∑ w ∈ bispecialFinsetBelow (gaussLang seq) m,
            multiplicity (gaussLang seq) w ∧
          ∑ w ∈ bispecialFinsetBelow (gaussLang seq) m, multiplicity (gaussLang seq) w ≤ 1 := by
        rcases hsum with h0 | h1
        · rw [Set.mem_singleton_iff.1 h0]; omega
        · rw [Set.mem_singleton_iff.1 h1]; omega
      have hp_ge : factorComplexity (gaussLang seq) m + 2 ≤
          factorComplexity (gaussLang seq) (m + 1) := by omega
      have hp_le : factorComplexity (gaussLang seq) (m + 1) ≤
          factorComplexity (gaussLang seq) m + 3 := by omega
      refine ⟨by omega, fun _ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [factorComplexity_gaussLang_one]
      · have ihm := ih.2 hm_pos; omega
  exact ⟨(hstep n).1, (hstep n).2 hn⟩

/-- Complexity bounds for the `(e, e, e)` Trip coding language when `0` occurs infinitely often in
the directive sequence `i` (`L776`). -/
theorem factorComplexity_tripEEE_of_infZeros {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i)
    {n : ℕ} (hn : 1 ≤ n) :
    let L := codingLanguage (fun m ↦ tripSubst 1 1 1 (i m))
    2 * n + 1 ≤ factorComplexity L n ∧ factorComplexity L n ≤ 3 * n := by
  dsimp only; rw [codingLanguage_tripEEE_eq_gaussLang hi]
  exact factorComplexity_gaussLang_bounds (gaussSeq i) hn

/-- Complexity bounds for the `(e, e, e)` Trip coding language along any Farey sequence `i` of a
rationally independent point `x ∈ projectiveTriangle` (`L776`). -/
theorem factorComplexity_tripEEE_of_isFareySeq {x : Fin 3 → ℝ} (hx : x ∈ projectiveTriangle)
    (hli : LinearIndependent ℚ x) {i : ℕ → Fin 2} (hi : IsFareySeq 1 1 1 x i)
    {n : ℕ} (hn : 1 ≤ n) :
    let L := codingLanguage (fun m ↦ tripSubst 1 1 1 (i m))
    2 * n + 1 ≤ factorComplexity L n ∧ factorComplexity L n ≤ 3 * n :=
  factorComplexity_tripEEE_of_infZeros (hasInfinitelyManyZeros_of_isFareySeq_eee hx hli hi) hn

/-- Complexity bounds for the canonical `(e, e, e)` Trip coding language of any rationally
independent point `x ∈ projectiveTriangle` (`L776`). -/
theorem factorComplexity_tripEEE_bounds {x : Fin 3 → ℝ} (hx : x ∈ projectiveTriangle)
    (hli : LinearIndependent ℚ x) {n : ℕ} (hn : 1 ≤ n) :
    let L := codingLanguage (fun m ↦ tripSubst 1 1 1 (fareySeq 1 1 1 x m))
    2 * n + 1 ≤ factorComplexity L n ∧ factorComplexity L n ≤ 3 * n :=
  factorComplexity_tripEEE_of_isFareySeq hx hli
    (isFareySeq_fareySeq_eee_of_linearIndependent hx hli) hn

/-- Main theorem for `(e, e, e)` (`\ref{Main theorem for $eee$}`, `L776`):
for any `(e, e, e)` Trip word `u` whose letter frequency vector `f` is `ℚ`-linearly independent,
the factor complexity `p_u(n)` satisfies `2n + 1 ≤ p_u(n) ≤ 3n` for all `n ≥ 1`. -/
theorem th_main_eee {u : InfWord3} {i : ℕ → Fin 2} {f : Fin 3 → ℝ}
    (hu : HasCodingSeq u (fun m ↦ tripSubst 1 1 1 (i m)))
    (hf : HasFreqVector u f) (hli : LinearIndependent ℚ f) {n : ℕ} (hn : 1 ≤ n) :
    2 * n + 1 ≤ factorComplexity (wordLanguage u) n ∧
      factorComplexity (wordLanguage u) n ≤ 3 * n ∧
      2 * n + 1 ≤ wordComplexity u n ∧
      wordComplexity u n ≤ 3 * n := by
  obtain ⟨_, hwl⟩ := wordLanguage_eq_codingLanguage_eee_of_linearIndependent hu hf hli
  obtain ⟨hlo, hhi⟩ := factorComplexity_gaussLang_bounds (gaussSeq i) hn
  rw [← hwl] at hlo hhi; rw [wordComplexity_eq_factorComplexity]
  exact ⟨hlo, hhi, hlo, hhi⟩

end Papers.arxiv_2410_02032

