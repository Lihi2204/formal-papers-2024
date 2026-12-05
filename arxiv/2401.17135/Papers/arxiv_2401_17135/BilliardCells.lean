module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17135.Billiards
public import Papers.arxiv_2401_17135.Checkers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unit-Square Billiard Traversal and Path-Induced Checkerboard Colorings

This module formalizes the unit-square billiard traversal map `stepCell`, its injectivity and
coprime bijectivity on `Fin m × Fin n`, and the strand-consistent path-induced diagonal colorings
used in Section 5 of Johan Wästlund's paper *Billiards, Checkers, and Quadratic Reciprocity*
(`arXiv:2401.17135v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_17135.stepCell`: the unit square `(r, c) : Fin m × Fin n` traversed
  during `[t, t + 1]`, with `billiardRealPos_half_eq` and `stepCell_add_mod_two`.
* `Papers.arxiv_2401_17135.injOn_stepCell`,
  `Papers.arxiv_2401_17135.image_stepCell_eq_univ_of_coprime`,
  `Papers.arxiv_2401_17135.stepCellEquiv`, `Papers.arxiv_2401_17135.stepTime`: injectivity
  of `stepCell` on `Finset.range (Nat.lcm m n)` and bijectivity when `Nat.Coprime m n`.
* `Papers.arxiv_2401_17135.stepCell_at_interior`,
  `Papers.arxiv_2401_17135.stepCell_interior_partner`,
  `Papers.arxiv_2401_17135.stepCell_at_bottom`: step-to-step transitions across interior
  lattice crossings and bottom-boundary bounces.
* `Papers.arxiv_2401_17135.pathPredColoring`,
  `Papers.arxiv_2401_17135.isStrandConsistent_pathPredColoring`,
  `Papers.arxiv_2401_17135.pathPredColoring_bottom_jump_eq_zero`,
  `Papers.arxiv_2401_17135.pathPredColoring_top_jump_eq_zero`,
  `Papers.arxiv_2401_17135.pathPredColoring_left_jump_eq_zero`,
  `Papers.arxiv_2401_17135.pathPredColoring_right_jump_eq_zero`: general predicate-induced
  unit-square diagonal coloring, interior strand consistency, and boundary jump vanishing.

## Source correspondence

- `main.tex` (`arXiv:2401.17135v1`): Section 5, proofs of Proposition 9, Proposition 10, and
  Theorem 11.
-/

public section

namespace Papers.arxiv_2401_17135

/-! ### 1. Unit-Square Billiard Traversal and Uniqueness -/

/-- One-step recurrence for the 1D billiard coordinate `billiardCoord`. -/
lemma billiardCoord_succ {L t : ℕ} (hL : 0 < L) :
    (billiardCoord L (t + 1) : ℤ) = (billiardCoord L t : ℤ) + billiardDir L t := by
  have hdm : L * (t / L) + t % L = t := Nat.div_add_mod t L
  have hmod_lt : t % L < L := Nat.mod_lt t hL
  by_cases hlast : t % L + 1 = L
  · have ht1 : t + 1 = L * (t / L + 1) := by
      calc
        t + 1 = (L * (t / L) + t % L) + 1 := by rw [hdm]
        _ = L * (t / L) + (t % L + 1) := by ring
        _ = L * (t / L) + L := by rw [hlast]
        _ = L * (t / L + 1) := by ring
    have hdiv1 : (t + 1) / L = t / L + 1 := by rw [ht1, Nat.mul_div_right _ hL]
    have hmod1 : (t + 1) % L = 0 := by rw [ht1, Nat.mul_mod_right]
    simp only [billiardCoord_def, billiardDir_def, hL.ne', ↓reduceIte, hdiv1, hmod1]
    by_cases hpar : (t / L) % 2 = 0
    · have hpar1 : (t / L + 1) % 2 ≠ 0 := by omega
      simp only [hpar, hpar1, ↓reduceIte, Nat.sub_zero]
      zify
      omega
    · have hpar1 : (t / L + 1) % 2 = 0 := by omega
      simp only [hpar, hpar1, ↓reduceIte]
      zify [hmod_lt.le]
      omega
  · have hlt : t % L + 1 < L := by omega
    have ht1 : t + 1 = L * (t / L) + (t % L + 1) := by omega
    have hdiv1 : (t + 1) / L = t / L := by
      rw [ht1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt, add_zero]
    have hmod1 : (t + 1) % L = t % L + 1 := by
      rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    simp only [billiardCoord_def, billiardDir_def, hL.ne', ↓reduceIte, hdiv1, hmod1]
    by_cases hpar : (t / L) % 2 = 0
    · simp only [hpar, ↓reduceIte]; push_cast; ring
    · simp only [hpar, ↓reduceIte]
      zify [hmod_lt.le, show t % L + 1 ≤ L by omega]; ring

/-- When `L ∤ t`, the 1D billiard direction does not change across time `t > 0`. -/
lemma billiardDir_pred_of_not_dvd {L t : ℕ} (hL : 0 < L) (ht : 0 < t) (hndvd : ¬ L ∣ t) :
    billiardDir L (t - 1) = billiardDir L t := by
  have hmod_pos : 0 < t % L := Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hdm : L * (t / L) + t % L = t := Nat.div_add_mod t L
  have hlt : t % L - 1 < L := lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.mod_lt t hL)
  have hpred : t - 1 = L * (t / L) + (t % L - 1) := by omega
  have hdiv : (t - 1) / L = t / L := by
    rw [hpred, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt, add_zero]
  simp only [billiardDir_def, hdiv]

private lemma billiardDir_pred_of_dvd {L s : ℕ} (hL : 0 < L) (hs : 0 < s) (hdvd : L ∣ s) :
    billiardDir L (s - 1) = -billiardDir L s := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 0 < q := by nlinarith
  have hdiv_s : L * q / L = q := Nat.mul_div_right q hL
  have hpred : L * q - 1 = L * (q - 1) + (L - 1) := by
    zify [show 1 ≤ L * q by nlinarith, hq, hL]
    ring
  have hdiv_p : (L * q - 1) / L = q - 1 := by
    rw [hpred, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), add_zero]
  simp only [billiardDir_def, hdiv_s, hdiv_p]
  by_cases hpar : q % 2 = 0
  · have hpar1 : (q - 1) % 2 ≠ 0 := by omega
    simp [hpar, hpar1]
  · have hpar1 : (q - 1) % 2 = 0 := by omega
    simp [hpar, hpar1]

/-- In one unit step `[t, t + 1]`, `min (billiardCoord L t) (billiardCoord L (t + 1)) < L`. -/
lemma min_billiardCoord_lt {L t : ℕ} (hL : 0 < L) :
    min (billiardCoord L t) (billiardCoord L (t + 1)) < L := by
  have h1 := billiardCoord_le L t
  have h2 := billiardCoord_le L (t + 1)
  have hs := billiardCoord_succ hL (t := t)
  rcases billiardDir_eq_one_or_neg_one L t with hd | hd <;> rw [hd] at hs <;> omega

/-- Explicit formula for `min (billiardCoord L t) (billiardCoord L (t + 1))`. -/
lemma min_billiardCoord_eq {L t : ℕ} (hL : 0 < L) :
    min (billiardCoord L t) (billiardCoord L (t + 1)) =
      if billiardDir L t = 1 then billiardCoord L t else billiardCoord L t - 1 := by
  have hs := billiardCoord_succ hL (t := t)
  rcases billiardDir_eq_one_or_neg_one L t with hd | hd
  · simp only [hd, ↓reduceIte]; rw [hd] at hs; omega
  · have hne : billiardDir L t ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; rw [hd] at hs; omega

/-- Recovering `billiardCoord L t` and `billiardCoord L (t + 1)` from their minimum and
`billiardDir L t`. -/
lemma billiardCoord_eq_of_min {L t : ℕ} (hL : 0 < L) :
    (billiardCoord L t =
        if billiardDir L t = 1 then min (billiardCoord L t) (billiardCoord L (t + 1))
        else min (billiardCoord L t) (billiardCoord L (t + 1)) + 1) ∧
      (billiardCoord L (t + 1) =
        if billiardDir L t = 1 then min (billiardCoord L t) (billiardCoord L (t + 1)) + 1
        else min (billiardCoord L t) (billiardCoord L (t + 1))) := by
  have hs := billiardCoord_succ hL (t := t)
  rcases billiardDir_eq_one_or_neg_one L t with hd | hd
  · simp only [hd, ↓reduceIte]; rw [hd] at hs; omega
  · have hne : billiardDir L t ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; rw [hd] at hs; omega

/-- Parity modulo `2` of `min (billiardCoord L t) (billiardCoord L (t + 1))`. -/
lemma min_billiardCoord_mod_two {L t : ℕ} (hL : 0 < L) :
    min (billiardCoord L t) (billiardCoord L (t + 1)) % 2 =
      if billiardDir L t = 1 then t % 2 else (t + 1) % 2 := by
  have hmin := min_billiardCoord_eq (L := L) (t := t) hL
  have hmod := billiardCoord_mod_two hL (t := t)
  rcases billiardDir_eq_one_or_neg_one L t with hd | hd
  · simp only [hd, ↓reduceIte] at hmin ⊢; rw [hmin, hmod]
  · have hne : billiardDir L t ≠ 1 := by omega
    simp only [hne, ↓reduceIte] at hmin ⊢
    have hs := billiardCoord_succ hL (t := t)
    rw [hd] at hs
    rw [hmin]
    omega

/-- Relation between `billiardRealCoord` at half-integer time `t + 1 / 2` and `min`. -/
lemma billiardRealCoord_half {L t : ℕ} (hL : 0 < L) :
    billiardRealCoord L ((t : ℝ) + 1 / 2) =
      (min (billiardCoord L t) (billiardCoord L (t + 1)) : ℝ) + 1 / 2 := by
  have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hfloor : ⌊((t : ℝ) + 1 / 2) / (L : ℝ)⌋ = ((t / L : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hL_real, Int.cast_natCast]
      have h1 : ((t / L : ℕ) : ℝ) * L ≤ t := by exact_mod_cast Nat.div_mul_le_self t L
      linarith
    · rw [div_lt_iff₀ hL_real, Int.cast_natCast]
      have hdm : L * (t / L) + t % L = t := Nat.div_add_mod t L
      have hlt : t % L + 1 ≤ L := Nat.mod_lt t hL
      have h1 : (t : ℝ) + 1 ≤ ((t / L : ℕ) + 1) * L := by
        exact_mod_cast (show t + 1 ≤ (t / L + 1) * L by nlinarith)
      linarith
  have hmin : ((min (billiardCoord L t) (billiardCoord L (t + 1)) : ℕ) : ℝ) =
      ((if billiardDir L t = 1 then billiardCoord L t else billiardCoord L t - 1 : ℕ) : ℝ) :=
    congrArg (Nat.cast (R := ℝ)) (min_billiardCoord_eq (L := L) (t := t) hL)
  have hdm : t = L * (t / L) + t % L := (Nat.div_add_mod t L).symm
  have hmod_lt : t % L < L := Nat.mod_lt t hL
  rw [← Nat.cast_min, hmin]
  simp only [billiardRealCoord_def, hL.ne', ↓reduceIte, hfloor]
  have heven_iff : (((t / L : ℕ) : ℤ) % 2 = 0) ↔ ((t / L) % 2 = 0) := by omega
  by_cases hpar : (t / L) % 2 = 0
  · have hdir : billiardDir L t = 1 := by simp [billiardDir_def, hpar]
    have hpar_z : ((t / L : ℕ) : ℤ) % 2 = 0 := heven_iff.mpr hpar
    simp only [hpar_z, hdir, ↓reduceIte, billiardCoord_def, hL.ne', hpar, Int.cast_natCast]
    have hsub : (t / L) * L ≤ t := Nat.div_mul_le_self t L
    have hmod_eq : t - (t / L) * L = t % L := by
      have hdm_z : (t : ℤ) = (L : ℤ) * ((t / L : ℕ) : ℤ) + ((t % L : ℕ) : ℤ) := by
        exact_mod_cast hdm
      zify [hsub]; linarith
    have hmod_r : ((t % L : ℕ) : ℝ) = (t : ℝ) - ((t / L : ℕ) : ℝ) * L := by
      have h := congrArg (Nat.cast (R := ℝ)) hmod_eq
      rw [Nat.cast_sub hsub, Nat.cast_mul] at h; exact h.symm
    rw [hmod_r]; ring
  · have hdir : billiardDir L t = -1 := by simp [billiardDir_def, hpar]
    have hne : billiardDir L t ≠ 1 := by omega
    have hpar_z : ((t / L : ℕ) : ℤ) % 2 ≠ 0 := fun h ↦ hpar (heven_iff.mp h)
    simp only [hpar_z, hne, ↓reduceIte, billiardCoord_def, hL.ne', hpar, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
    have h1 : 1 ≤ L - t % L := by omega
    have hle : t % L ≤ L := hmod_lt.le
    have h1' : t + 1 ≤ (t / L + 1) * L := by nlinarith
    have hsub_eq : (t / L + 1) * L - t - 1 = L - t % L - 1 := by
      have hdm_z : (t : ℤ) = (L : ℤ) * ((t / L : ℕ) : ℤ) + ((t % L : ℕ) : ℤ) := by
        exact_mod_cast hdm
      have h1'' : 1 ≤ (t / L + 1) * L - t := by omega
      have hle2' : t ≤ (t / L + 1) * L := by omega
      zify [h1, hle, h1'', hle2']; linarith
    have hle2 : t ≤ (t / L + 1) * L := by omega
    have hcast :
        ((L - t % L - 1 : ℕ) : ℝ) = (((t / L : ℕ) : ℝ) + 1) * L - (t : ℝ) - 1 := by
      have h := congrArg (Nat.cast (R := ℝ)) hsub_eq
      rw [Nat.cast_sub (by omega), Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one] at h
      exact h.symm
    rw [hcast]; ring

/-- Unit square `(r, c) : Fin m × Fin n` traversed by the `m × n` billiard during `[t, t + 1]`. -/
def stepCell {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) : Fin m × Fin n :=
  (⟨min (billiardCoord m t) (billiardCoord m (t + 1)), min_billiardCoord_lt hm⟩,
   ⟨min (billiardCoord n t) (billiardCoord n (t + 1)), min_billiardCoord_lt hn⟩)

/-- Definitional unfolding of `stepCell`. -/
lemma stepCell_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    stepCell hm hn t =
      (⟨min (billiardCoord m t) (billiardCoord m (t + 1)), min_billiardCoord_lt hm⟩,
       ⟨min (billiardCoord n t) (billiardCoord n (t + 1)), min_billiardCoord_lt hn⟩) := by rfl

/-- Row coordinate of `stepCell hm hn t`. -/
@[simp, grind =]
lemma stepCell_fst_val {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    ((stepCell hm hn t).1 : ℕ) = min (billiardCoord m t) (billiardCoord m (t + 1)) := by rfl

/-- Column coordinate of `stepCell hm hn t`. -/
@[simp, grind =]
lemma stepCell_snd_val {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    ((stepCell hm hn t).2 : ℕ) = min (billiardCoord n t) (billiardCoord n (t + 1)) := by rfl

/-- Swapping rectangle dimensions swaps the coordinates of `stepCell`. -/
lemma stepCell_swap {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    (stepCell hm hn t).swap = stepCell hn hm t := by rfl

/-- `stepCell` recovers the unit square `(r, c)` containing `billiardRealPos m n (t + 1 / 2)`. -/
lemma billiardRealPos_half_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    billiardRealPos m n ((t : ℝ) + 1 / 2) =
      (((stepCell hm hn t).2 : ℝ) + 1 / 2, ((stepCell hm hn t).1 : ℝ) + 1 / 2) := by
  rw [billiardRealPos_def, billiardRealCoord_half hn, billiardRealCoord_half hm,
    stepCell_snd_val, stepCell_fst_val, Nat.cast_min, Nat.cast_min]

/-- Diagonal slope parity of a visited unit square:
`((stepCell hm hn t).1 + (stepCell hm hn t).2) % 2 = 0` iff `billiardDir m t * billiardDir n t = 1`
(`/` diagonal), and `= 1` iff `billiardDir m t * billiardDir n t = -1` (`\` diagonal). -/
lemma stepCell_add_mod_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    (((stepCell hm hn t).1 : ℕ) + ((stepCell hm hn t).2 : ℕ)) % 2 =
      if billiardDir m t * billiardDir n t = 1 then 0 else 1 := by
  rw [stepCell_fst_val, stepCell_snd_val, Nat.add_mod,
    min_billiardCoord_mod_two hm, min_billiardCoord_mod_two hn]
  rcases billiardDir_eq_one_or_neg_one m t with hdm | hdm <;>
    rcases billiardDir_eq_one_or_neg_one n t with hdn | hdn <;>
    simp [hdm, hdn] <;> omega

private lemma billiardDir_mod_two_mul_aux (L t : ℕ) :
    billiardDir L (t % (2 * L)) = billiardDir L t := by
  have hdiv : t = t % (2 * L) + 2 * (t / (2 * L)) * L := by
    calc
      t = t % (2 * L) + 2 * L * (t / (2 * L)) := (Nat.mod_add_div t (2 * L)).symm
      _ = t % (2 * L) + 2 * (t / (2 * L)) * L := by ring
  conv_rhs => rw [hdiv]
  exact (billiardDir_add_two_mul L (t / (2 * L)) (t % (2 * L))).symm

/-- Reconstructing `a % (2 * L)` from `min (billiardCoord L a) (billiardCoord L (a + 1))` and
`billiardDir L a`. -/
lemma mod_two_mul_eq_of_min_dir {L a : ℕ} (hL : 0 < L) :
    a % (2 * L) =
      if billiardDir L a = 1 then min (billiardCoord L a) (billiardCoord L (a + 1))
      else 2 * L - 1 - min (billiardCoord L a) (billiardCoord L (a + 1)) := by
  have ha1 := (billiardCoord_eq_of_min (L := L) (t := a) hL).1
  have hd_a : billiardDir L (a % (2 * L)) = billiardDir L a := billiardDir_mod_two_mul_aux L a
  have hc_a : billiardCoord L (a % (2 * L)) = billiardCoord L a := billiardCoord_mod_two_mul L a
  set r := a % (2 * L)
  have hr : r < 2 * L := Nat.mod_lt a (by omega)
  by_cases hrL : r < L
  · have dr : r / L = 0 := Nat.div_eq_of_lt hrL
    have hdr : billiardDir L a = 1 := by rw [← hd_a]; simp [billiardDir_def, dr]
    have hcr : billiardCoord L a = r := by
      rw [← hc_a]; simp [billiardCoord_def, hL.ne', dr, Nat.mod_eq_of_lt hrL]
    simp only [hdr, ↓reduceIte] at ha1 ⊢
    omega
  · have hr1 : r = L * 1 + (r - L) := by omega
    have dr : r / L = 1 := by
      rw [hr1, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), add_zero]
    have mr : r % L = r - L := by
      nth_rw 1 [hr1]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdr : billiardDir L a = -1 := by rw [← hd_a]; simp [billiardDir_def, dr]
    have hne : billiardDir L a ≠ 1 := by omega
    have hcr : billiardCoord L a = L - (r - L) := by
      rw [← hc_a]; simp [billiardCoord_def, hL.ne', dr, mr]
    simp only [hne, ↓reduceIte] at ha1 ⊢
    omega

private lemma billiardCoord_min_opp_dir_add_mod {L a b : ℕ} (hL : 0 < L)
    (hmin : min (billiardCoord L a) (billiardCoord L (a + 1)) =
      min (billiardCoord L b) (billiardCoord L (b + 1)))
    (hdir : billiardDir L a = -billiardDir L b) :
    (a + b + 1) % (2 * L) = 0 := by
  have ha := mod_two_mul_eq_of_min_dir (L := L) (a := a) hL
  have hb := mod_two_mul_eq_of_min_dir (L := L) (a := b) hL
  have hlt := min_billiardCoord_lt (L := L) (t := a) hL
  have hmod_sum : a % (2 * L) + b % (2 * L) + 1 = 2 * L := by
    rcases billiardDir_eq_one_or_neg_one L a with hda | hda
    · have hdb : billiardDir L b = -1 := by omega
      have hneb : billiardDir L b ≠ 1 := by omega
      simp only [hda, hneb, ↓reduceIte] at ha hb
      omega
    · have hdb : billiardDir L b = 1 := by omega
      have hnea : billiardDir L a ≠ 1 := by omega
      simp only [hnea, hdb, ↓reduceIte] at ha hb
      omega
  have ha_dm := Nat.div_add_mod a (2 * L)
  have hb_dm := Nat.div_add_mod b (2 * L)
  have hsplit : a + b + 1 = (a % (2 * L) + b % (2 * L) + 1) +
      (a / (2 * L) + b / (2 * L)) * (2 * L) := by
    calc
      a + b + 1 = (2 * L * (a / (2 * L)) + a % (2 * L)) +
          (2 * L * (b / (2 * L)) + b % (2 * L)) + 1 := by rw [ha_dm, hb_dm]
      _ = (a % (2 * L) + b % (2 * L) + 1) + (a / (2 * L) + b / (2 * L)) * (2 * L) := by ring
  rw [hsplit, Nat.add_mul_mod_self_right, hmod_sum, Nat.mod_self]

private lemma two_mul_dvd_lcm_absurd {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h2m : 2 * m ∣ s) (h2n : 2 * n ∣ s) (hs0 : 0 < s) (hs_lt : s < 2 * Nat.lcm m n) : False := by
  have hm_s : m ∣ s := dvd_trans ⟨2, by ring⟩ h2m
  have hn_s : n ∣ s := dvd_trans ⟨2, by ring⟩ h2n
  have hlcm_s : Nat.lcm m n ∣ s := Nat.lcm_dvd hm_s hn_s
  have hs_eq : s = Nat.lcm m n := by
    rcases hlcm_s with ⟨k, hk⟩
    have hk0 : 0 < k := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp at hk; omega
      · exact hkpos
    have hk2 : k < 2 := by
      by_contra hge
      have hle : 2 * Nat.lcm m n ≤ Nat.lcm m n * k := by nlinarith
      omega
    rw [hk, show k = 1 by omega, mul_one]
  rw [hs_eq] at h2m h2n
  set L := Nat.lcm m n
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hn.ne')
  rcases h2m with ⟨a, ha⟩
  rcases h2n with ⟨b, hb⟩
  have h2_le_L : 2 ≤ L := by
    have ha0 : 0 < a := by nlinarith
    nlinarith
  have hm_half : m ∣ L / 2 := ⟨a, by
    have hmul : 2 * (m * a) = L := by rw [ha]; ring
    omega⟩
  have hn_half : n ∣ L / 2 := ⟨b, by
    have hmul : 2 * (n * b) = L := by rw [hb]; ring
    omega⟩
  have hlcm_half : L ∣ L / 2 := Nat.lcm_dvd hm_half hn_half
  have hle : L ≤ L / 2 := Nat.le_of_dvd (by omega) hlcm_half
  omega

/-- **Step-cell injectivity**: before the first corner hit at `Nat.lcm m n`, no unit square is
traversed twice (`stepCell hm hn` is injective on `Finset.range (Nat.lcm m n)`). -/
theorem injOn_stepCell {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Set.InjOn (stepCell hm hn) (Finset.range (Nat.lcm m n) : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  have hpar1 := stepCell_add_mod_two hm hn t₁
  have hpar2 := stepCell_add_mod_two hm hn t₂
  rw [heq] at hpar1
  have hrm : min (billiardCoord m t₁) (billiardCoord m (t₁ + 1)) =
      min (billiardCoord m t₂) (billiardCoord m (t₂ + 1)) :=
    congrArg (fun p ↦ (p.1 : ℕ)) heq
  have hcn : min (billiardCoord n t₁) (billiardCoord n (t₁ + 1)) =
      min (billiardCoord n t₂) (billiardCoord n (t₂ + 1)) :=
    congrArg (fun p ↦ (p.2 : ℕ)) heq
  have hdir_cases : (billiardDir m t₁ = billiardDir m t₂ ∧ billiardDir n t₁ = billiardDir n t₂) ∨
      (billiardDir m t₁ = -billiardDir m t₂ ∧ billiardDir n t₁ = -billiardDir n t₂) := by
    rcases billiardDir_eq_one_or_neg_one m t₁ with hm1 | hm1 <;>
      rcases billiardDir_eq_one_or_neg_one n t₁ with hn1 | hn1 <;>
      rcases billiardDir_eq_one_or_neg_one m t₂ with hm2 | hm2 <;>
      rcases billiardDir_eq_one_or_neg_one n t₂ with hn2 | hn2 <;>
      simp_all
  rcases hdir_cases with ⟨hdm, hdn⟩ | ⟨hdm, hdn⟩
  · have hm_mod2 : t₁ % (2 * m) = t₂ % (2 * m) := by
      rw [mod_two_mul_eq_of_min_dir hm, mod_two_mul_eq_of_min_dir hm, hrm, hdm]
    have hn_mod2 : t₁ % (2 * n) = t₂ % (2 * n) := by
      rw [mod_two_mul_eq_of_min_dir hn, mod_two_mul_eq_of_min_dir hn, hcn, hdn]
    have hm_mod : t₁ ≡ t₂ [MOD m] := by
      have h1 : t₁ % m = t₁ % (2 * m) % m :=
        (Nat.mod_mod_of_dvd t₁ (show m ∣ 2 * m from ⟨2, by ring⟩)).symm
      have h2 : t₂ % m = t₂ % (2 * m) % m :=
        (Nat.mod_mod_of_dvd t₂ (show m ∣ 2 * m from ⟨2, by ring⟩)).symm
      rw [Nat.ModEq, h1, h2, hm_mod2]
    have hn_mod : t₁ ≡ t₂ [MOD n] := by
      have h1 : t₁ % n = t₁ % (2 * n) % n :=
        (Nat.mod_mod_of_dvd t₁ (show n ∣ 2 * n from ⟨2, by ring⟩)).symm
      have h2 : t₂ % n = t₂ % (2 * n) % n :=
        (Nat.mod_mod_of_dvd t₂ (show n ∣ 2 * n from ⟨2, by ring⟩)).symm
      rw [Nat.ModEq, h1, h2, hn_mod2]
    have hlcm_mod : t₁ ≡ t₂ [MOD Nat.lcm m n] :=
      Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hm_mod, hn_mod⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hlcm_mod
    exact hlcm_mod
  · exfalso
    have h2m : 2 * m ∣ t₁ + t₂ + 1 :=
      Nat.dvd_of_mod_eq_zero (billiardCoord_min_opp_dir_add_mod hm hrm hdm)
    have h2n : 2 * n ∣ t₁ + t₂ + 1 :=
      Nat.dvd_of_mod_eq_zero (billiardCoord_min_opp_dir_add_mod hn hcn hdn)
    exact two_mul_dvd_lcm_absurd hm hn h2m h2n (by omega) (by omega)

/-- When `Nat.Coprime m n` (`0 < m`, `0 < n`), `stepCell hm hn` maps `Finset.range (m * n)`
bijectively onto `Fin m × Fin n`. -/
theorem image_stepCell_eq_univ_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    (Finset.range (m * n)).image (stepCell hm hn) = Finset.univ := by
  apply Finset.eq_univ_of_card
  have hinj : Set.InjOn (stepCell hm hn) (Finset.range (m * n) : Set ℕ) := by
    rw [← hcop.lcm_eq_mul]; exact injOn_stepCell hm hn
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Equivalence between `Fin (m * n)` and `Fin m × Fin n` via `stepCell` when `Nat.Coprime m n`. -/
noncomputable def stepCellEquiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    Fin (m * n) ≃ Fin m × Fin n := by
  refine Equiv.ofBijective (fun t ↦ stepCell hm hn t.1) ⟨?_, ?_⟩
  · intro t₁ t₂ heq
    have hinj := injOn_stepCell hm hn
    rw [hcop.lcm_eq_mul] at hinj
    exact Fin.ext (hinj (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) heq)
  · intro cell
    have hmem : cell ∈ (Finset.range (m * n)).image (stepCell hm hn) := by
      rw [image_stepCell_eq_univ_of_coprime hm hn hcop]; exact Finset.mem_univ cell
    rcases Finset.mem_image.mp hmem with ⟨t, ht, rfl⟩
    exact ⟨⟨t, Finset.mem_range.mp ht⟩, rfl⟩

/-- Unique billiard step `stepTime hm hn hcop cell < m * n` traversing unit square `cell`. -/
noncomputable def stepTime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (cell : Fin m × Fin n) : ℕ :=
  ((stepCellEquiv hm hn hcop).symm cell).1

/-- Definitional unfolding of `stepTime`. -/
lemma stepTime_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (cell : Fin m × Fin n) :
    stepTime hm hn hcop cell = ((stepCellEquiv hm hn hcop).symm cell).1 := by rfl

/-- `stepTime` is strictly less than `m * n`. -/
lemma stepTime_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (cell : Fin m × Fin n) : stepTime hm hn hcop cell < m * n := by
  exact ((stepCellEquiv hm hn hcop).symm cell).isLt

@[simp, grind =]
lemma stepCell_stepTime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (cell : Fin m × Fin n) : stepCell hm hn (stepTime hm hn hcop cell) = cell := by
  exact (stepCellEquiv hm hn hcop).apply_symm_apply cell

/-- Left inverse property of `stepTime` on times `t < m * n`. -/
lemma stepTime_stepCell {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    {t : ℕ} (ht : t < m * n) : stepTime hm hn hcop (stepCell hm hn t) = t := by
  exact congrArg Fin.val ((stepCellEquiv hm hn hcop).symm_apply_apply ⟨t, ht⟩)

/-! ### 2. Interior Crossing and Boundary Reflection Step Pairs -/

private lemma min_billiardCoord_at_interior {L s y : ℕ} (hL : 0 < L) (hs : 0 < s)
    (hy0 : 0 < y) (hyL : y < L) (hcoord : billiardCoord L s = y) :
    ¬ L ∣ s ∧ billiardDir L (s - 1) = billiardDir L s ∧
      min (billiardCoord L (s - 1)) (billiardCoord L s) =
        (if billiardDir L s = 1 then y - 1 else y) ∧
      min (billiardCoord L s) (billiardCoord L (s + 1)) =
        (if billiardDir L s = 1 then y else y - 1) := by
  have hndvd : ¬ L ∣ s := by
    intro hdvd; rcases (billiardCoord_eq_zero_or_self_iff hL).mpr hdvd with h0 | h1 <;> omega
  have hdir : billiardDir L (s - 1) = billiardDir L s :=
    billiardDir_pred_of_not_dvd hL hs hndvd
  have hsucc := billiardCoord_succ hL (t := s - 1)
  rw [show s - 1 + 1 = s by omega, hdir, hcoord] at hsucc
  have hcur := min_billiardCoord_eq (L := L) (t := s) hL
  have hprev := min_billiardCoord_eq (L := L) (t := s - 1) hL
  rw [show s - 1 + 1 = s by omega, hdir] at hprev
  refine ⟨hndvd, hdir, ?_, ?_⟩
  · rw [hprev]
    rcases billiardDir_eq_one_or_neg_one L s with hd | hd
    · simp only [hd, ↓reduceIte] at hsucc ⊢; omega
    · have hne : billiardDir L s ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [hd] at hsucc; omega
  · rw [hcur, hcoord]

private lemma min_billiardCoord_at_zero {L s : ℕ} (hL : 0 < L) (hs : 0 < s)
    (hcoord : billiardCoord L s = 0) :
    billiardDir L (s - 1) = -1 ∧ billiardDir L s = 1 ∧
      min (billiardCoord L (s - 1)) (billiardCoord L s) = 0 ∧
      min (billiardCoord L s) (billiardCoord L (s + 1)) = 0 := by
  have h2L : 2 * L ∣ s := (billiardCoord_eq_zero_iff hL).mp hcoord
  have hL_s : L ∣ s := dvd_trans ⟨2, by ring⟩ h2L
  rcases h2L with ⟨q, hq⟩
  have hdiv : s / L = 2 * q := by
    rw [hq, show 2 * L * q = L * (2 * q) by ring, Nat.mul_div_right _ hL]
  have hdir_s : billiardDir L s = 1 := by simp [billiardDir_def, hdiv]
  have hdir_p : billiardDir L (s - 1) = -1 := by
    rw [billiardDir_pred_of_dvd hL hs hL_s, hdir_s]
  have hsucc := billiardCoord_succ hL (t := s - 1)
  rw [show s - 1 + 1 = s by omega, hdir_p, hcoord] at hsucc
  refine ⟨hdir_p, hdir_s, ?_, ?_⟩
  · omega
  · rw [min_billiardCoord_eq hL]
    simp [hdir_s, hcoord]

private lemma min_billiardCoord_at_self {L s : ℕ} (hL : 0 < L) (hs : 0 < s)
    (hcoord : billiardCoord L s = L) :
    billiardDir L (s - 1) = 1 ∧ billiardDir L s = -1 ∧
      min (billiardCoord L (s - 1)) (billiardCoord L s) = L - 1 ∧
      min (billiardCoord L s) (billiardCoord L (s + 1)) = L - 1 := by
  obtain ⟨hL_s, h2L_s⟩ := (billiardCoord_eq_self_iff hL).mp hcoord
  rcases hL_s with ⟨q, hq⟩
  have hdiv : s / L = q := by rw [hq, Nat.mul_div_right _ hL]
  have hq_odd : q % 2 ≠ 0 := by
    intro h0
    apply h2L_s
    have hq2 : q = 2 * (q / 2) := by omega
    refine ⟨q / 2, ?_⟩
    rw [hq]
    nth_rw 1 [hq2]
    ring
  have hdir_s : billiardDir L s = -1 := by simp [billiardDir_def, hdiv, hq_odd]
  have hdir_p : billiardDir L (s - 1) = 1 := by
    rw [billiardDir_pred_of_dvd hL hs ⟨q, hq⟩, hdir_s]; ring
  have hsucc := billiardCoord_succ hL (t := s - 1)
  rw [show s - 1 + 1 = s by omega, hdir_p, hcoord] at hsucc
  have hne : billiardDir L s ≠ 1 := by omega
  refine ⟨hdir_p, hdir_s, ?_, ?_⟩
  · omega
  · rw [min_billiardCoord_eq hL]
    simp [hne, hcoord]

/-- Step-to-step transition across an interior lattice crossing `(c + 1, r + 1)` at time `s > 0`. -/
lemma stepCell_at_interior {m n s r c : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : 0 < s)
    (hr : r + 1 < m) (hc : c + 1 < n) (hpos : billiardPos m n s = (c + 1, r + 1)) :
    ¬ m ∣ s ∧ ¬ n ∣ s ∧
      billiardDir m (s - 1) = billiardDir m s ∧ billiardDir n (s - 1) = billiardDir n s ∧
      stepCell hm hn (s - 1) =
        (⟨if billiardDir m s = 1 then r else r + 1, by split_ifs <;> omega⟩,
         ⟨if billiardDir n s = 1 then c else c + 1, by split_ifs <;> omega⟩) ∧
      stepCell hm hn s =
        (⟨if billiardDir m s = 1 then r + 1 else r, by split_ifs <;> omega⟩,
         ⟨if billiardDir n s = 1 then c + 1 else c, by split_ifs <;> omega⟩) := by
  have hy : billiardCoord m s = r + 1 := by simpa [billiardPos_def] using congrArg Prod.snd hpos
  have hx : billiardCoord n s = c + 1 := by simpa [billiardPos_def] using congrArg Prod.fst hpos
  obtain ⟨hmd, hdm, hmp, hmc⟩ := min_billiardCoord_at_interior hm hs (by omega) hr hy
  obtain ⟨hnd, hdn, hnp, hnc⟩ := min_billiardCoord_at_interior hn hs (by omega) hc hx
  refine ⟨hmd, hnd, hdm, hdn, ?_, ?_⟩
  · ext <;> simp only [stepCell_fst_val, stepCell_snd_val]
    · rw [show s - 1 + 1 = s by omega, hmp]; split_ifs <;> omega
    · rw [show s - 1 + 1 = s by omega, hnp]; split_ifs <;> omega
  · ext <;> simp only [stepCell_fst_val, stepCell_snd_val]
    · rw [hmc]; split_ifs <;> omega
    · rw [hnc]; split_ifs <;> omega

private lemma stepCell_min_and_parity {m n t r' c' : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr' : r' < m) (hc' : c' < n)
    (hcell : stepCell hm hn t = (⟨r', hr'⟩, ⟨c', hc'⟩)) :
    min (billiardCoord m t) (billiardCoord m (t + 1)) = r' ∧
      min (billiardCoord n t) (billiardCoord n (t + 1)) = c' ∧
      ((r' + c') % 2 = 0 → billiardDir m t = billiardDir n t) ∧
      ((r' + c') % 2 = 1 → billiardDir m t = -billiardDir n t) := by
  refine ⟨congrArg (fun p ↦ (p.1 : ℕ)) hcell, congrArg (fun p ↦ (p.2 : ℕ)) hcell, ?_, ?_⟩ <;>
    intro hp <;>
    have hpar := stepCell_add_mod_two hm hn t <;>
    rw [hcell] at hpar <;>
    change (r' + c') % 2 = _ at hpar <;>
    rcases billiardDir_eq_one_or_neg_one m t with hdm | hdm <;>
    rcases billiardDir_eq_one_or_neg_one n t with hdn | hdn <;>
    simp_all

/-- Partner step across an interior crossing `(c + 1, r + 1)` with `(r + c) % 2 = 0`: every unit
square `(if a then r + 1 else r, if b then c + 1 else c)` traversed at `t < Nat.lcm m n` crosses
`(c + 1, r + 1)` at `s ∈ (0, Nat.lcm m n)` (`s = t + 1` or `s = t`) into the opposite diagonal
cell `(!a, !b)`. -/
lemma stepCell_interior_partner {m n t r c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ht : t < Nat.lcm m n) (hr : r + 1 < m) (hc : c + 1 < n) (hpar : (r + c) % 2 = 0)
    (a b : Bool)
    (hcell : stepCell hm hn t =
      (⟨if a then r + 1 else r, by cases a <;> simp <;> omega⟩,
       ⟨if b then c + 1 else c, by cases b <;> simp <;> omega⟩)) :
    ∃ s ∈ Finset.Ioo 0 (Nat.lcm m n), billiardPos m n s = (c + 1, r + 1) ∧
      ((s = t + 1 ∧ stepCell hm hn s =
          (⟨if !a then r + 1 else r, by cases a <;> simp <;> omega⟩,
           ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩)) ∨
       (s = t ∧ stepCell hm hn (s - 1) =
          (⟨if !a then r + 1 else r, by cases a <;> simp <;> omega⟩,
           ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩))) := by
  obtain ⟨hrm, hcn, hp0, hp1⟩ := stepCell_min_and_parity hm hn _ _ hcell
  have hdir_sync :
      (billiardDir m t = (if a then -1 else 1) ∧ billiardDir n t = (if b then -1 else 1)) ∨
      (billiardDir m t = (if a then 1 else -1) ∧ billiardDir n t = (if b then 1 else -1)) := by
    rcases billiardDir_eq_one_or_neg_one m t with hdm | hdm <;> cases a <;> cases b <;>
      simp_all <;> omega
  have hm_eq := billiardCoord_eq_of_min (L := m) (t := t) hm
  have hn_eq := billiardCoord_eq_of_min (L := n) (t := t) hn
  rcases hdir_sync with ⟨hdm, hdn⟩ | ⟨hdm, hdn⟩
  · have hy : billiardCoord m (t + 1) = r + 1 := by
      rw [hm_eq.2, hrm, hdm]; cases a <;> simp
    have hx : billiardCoord n (t + 1) = c + 1 := by
      rw [hn_eq.2, hcn, hdn]; cases b <;> simp
    have hpos : billiardPos m n (t + 1) = (c + 1, r + 1) := by simp [billiardPos_def, hx, hy]
    have hndvd_m : ¬ m ∣ t + 1 := by
      intro h; rcases (billiardCoord_eq_zero_or_self_iff hm).mpr h with h0 | h1 <;> omega
    have hlt : t + 1 < Nat.lcm m n := by
      have hne : t + 1 ≠ Nat.lcm m n := fun heq ↦ hndvd_m (heq ▸ Nat.dvd_lcm_left m n)
      omega
    have hpair := stepCell_at_interior hm hn (by omega) hr hc hpos
    have hdm1 : billiardDir m (t + 1) = billiardDir m t := by rw [← hpair.2.2.1]; simp
    have hdn1 : billiardDir n (t + 1) = billiardDir n t := by rw [← hpair.2.2.2.1]; simp
    refine ⟨t + 1, Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, hpos, Or.inl ⟨rfl, ?_⟩⟩
    rw [hpair.2.2.2.2.2]
    ext <;> simp only [hdm1, hdn1, hdm, hdn]
    · cases a <;> simp
    · cases b <;> simp
  · have hy : billiardCoord m t = r + 1 := by
      rw [hm_eq.1, hrm, hdm]; cases a <;> simp
    have hx : billiardCoord n t = c + 1 := by
      rw [hn_eq.1, hcn, hdn]; cases b <;> simp
    have hpos : billiardPos m n t = (c + 1, r + 1) := by simp [billiardPos_def, hx, hy]
    have ht0 : 0 < t := by
      by_contra h0
      have ht_eq : t = 0 := by omega
      subst ht_eq; simp at hy
    have hpair := stepCell_at_interior hm hn ht0 hr hc hpos
    refine ⟨t, Finset.mem_Ioo.mpr ⟨ht0, ht⟩, hpos, Or.inr ⟨rfl, ?_⟩⟩
    rw [hpair.2.2.2.2.1]
    ext <;> simp only [hdm, hdn]
    · cases a <;> simp
    · cases b <;> simp

/-- Step-to-step transition across an interior bottom-side bounce `(c + 1, 0)` at time `s > 0`. -/
lemma stepCell_at_bottom {m n s c : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : 0 < s)
    (hc : c + 1 < n) (hpos : billiardPos m n s = (c + 1, 0)) :
    stepCell hm hn (s - 1) =
        (⟨0, hm⟩, ⟨if billiardDir n s = 1 then c else c + 1, by split_ifs <;> omega⟩) ∧
      stepCell hm hn s =
        (⟨0, hm⟩, ⟨if billiardDir n s = 1 then c + 1 else c, by split_ifs <;> omega⟩) := by
  have hy : billiardCoord m s = 0 := by simpa [billiardPos_def] using congrArg Prod.snd hpos
  have hx : billiardCoord n s = c + 1 := by simpa [billiardPos_def] using congrArg Prod.fst hpos
  obtain ⟨_, _, hmp, hmc⟩ := min_billiardCoord_at_zero hm hs hy
  obtain ⟨_, _, hnp, hnc⟩ := min_billiardCoord_at_interior hn hs (by omega) hc hx
  constructor
  · ext <;> simp only [stepCell_fst_val, stepCell_snd_val]
    · rw [show s - 1 + 1 = s by omega, hmp]
    · rw [show s - 1 + 1 = s by omega, hnp]; split_ifs <;> omega
  · ext <;> simp only [stepCell_fst_val, stepCell_snd_val]
    · exact hmc
    · rw [hnc]; split_ifs <;> omega

private lemma stepCell_bottom_partner {m n t c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ht : t < Nat.lcm m n) (hc : c + 1 < n) (hc_odd : c % 2 = 1) (b : Bool)
    (hcell : stepCell hm hn t =
      (⟨0, hm⟩, ⟨if b then c + 1 else c, by cases b <;> simp <;> omega⟩)) :
    ∃ s ∈ Finset.Ioo 0 (Nat.lcm m n), billiardPos m n s = (c + 1, 0) ∧
      ((s = t + 1 ∧ stepCell hm hn s =
          (⟨0, hm⟩, ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩)) ∨
       (s = t ∧ stepCell hm hn (s - 1) =
          (⟨0, hm⟩, ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩))) := by
  obtain ⟨hrm, hcn, hp0, hp1⟩ := stepCell_min_and_parity hm hn _ _ hcell
  have hdir_sync :
      (billiardDir m t = -1 ∧ billiardDir n t = (if b then -1 else 1)) ∨
      (billiardDir m t = 1 ∧ billiardDir n t = (if b then 1 else -1)) := by
    rcases billiardDir_eq_one_or_neg_one m t with hdm | hdm <;> cases b <;> simp_all <;> omega
  have hm_eq := billiardCoord_eq_of_min (L := m) (t := t) hm
  have hn_eq := billiardCoord_eq_of_min (L := n) (t := t) hn
  rcases hdir_sync with ⟨hdm, hdn⟩ | ⟨hdm, hdn⟩
  · have hy : billiardCoord m (t + 1) = 0 := by rw [hm_eq.2, hrm, hdm]; simp
    have hx : billiardCoord n (t + 1) = c + 1 := by
      rw [hn_eq.2, hcn, hdn]; cases b <;> simp
    have hpos : billiardPos m n (t + 1) = (c + 1, 0) := by simp [billiardPos_def, hx, hy]
    have hndvd_n : ¬ n ∣ t + 1 := by
      intro h; rcases (billiardCoord_eq_zero_or_self_iff hn).mpr h with h0 | h1 <;> omega
    have hlt : t + 1 < Nat.lcm m n := by
      have hne : t + 1 ≠ Nat.lcm m n := fun heq ↦ hndvd_n (heq ▸ Nat.dvd_lcm_right m n)
      omega
    have hdn1 : billiardDir n (t + 1) = billiardDir n t :=
      (billiardDir_pred_of_not_dvd hn (by omega) hndvd_n).symm
    have hpair := stepCell_at_bottom hm hn (by omega) hc hpos
    refine ⟨t + 1, Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, hpos, Or.inl ⟨rfl, ?_⟩⟩
    rw [hpair.2]; ext
    · rfl
    · simp only [hdn1, hdn]; cases b <;> simp
  · have hy : billiardCoord m t = 0 := by rw [hm_eq.1, hrm, hdm]; simp
    have hx : billiardCoord n t = c + 1 := by
      rw [hn_eq.1, hcn, hdn]; cases b <;> simp
    have hpos : billiardPos m n t = (c + 1, 0) := by simp [billiardPos_def, hx, hy]
    have ht0 : 0 < t := by
      by_contra h0
      have ht_eq : t = 0 := by omega
      subst ht_eq; simp at hx
    have hpair := stepCell_at_bottom hm hn ht0 hc hpos
    refine ⟨t, Finset.mem_Ioo.mpr ⟨ht0, ht⟩, hpos, Or.inr ⟨rfl, ?_⟩⟩
    rw [hpair.1]; ext
    · rfl
    · simp only [hdn]; cases b <;> simp

private lemma stepCell_at_top {m n s c : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : 0 < s)
    (hc : c + 1 < n) (hpos : billiardPos m n s = (c + 1, m)) :
    stepCell hm hn (s - 1) =
        (⟨m - 1, by omega⟩,
          ⟨if billiardDir n s = 1 then c else c + 1, by split_ifs <;> omega⟩) ∧
      stepCell hm hn s =
        (⟨m - 1, by omega⟩,
          ⟨if billiardDir n s = 1 then c + 1 else c, by split_ifs <;> omega⟩) := by
  have hy : billiardCoord m s = m := by simpa [billiardPos_def] using congrArg Prod.snd hpos
  have hx : billiardCoord n s = c + 1 := by simpa [billiardPos_def] using congrArg Prod.fst hpos
  obtain ⟨_, _, hmp, hmc⟩ := min_billiardCoord_at_self hm hs hy
  obtain ⟨_, _, hnp, hnc⟩ := min_billiardCoord_at_interior hn hs (by omega) hc hx
  constructor
  · ext <;> simp only [stepCell_fst_val, stepCell_snd_val]
    · rw [show s - 1 + 1 = s by omega, hmp]
    · rw [show s - 1 + 1 = s by omega, hnp]; split_ifs <;> omega
  · ext <;> simp only [stepCell_fst_val, stepCell_snd_val]
    · exact hmc
    · rw [hnc]; split_ifs <;> omega

private lemma stepCell_top_partner {m n t c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ht : t < Nat.lcm m n) (hc : c + 1 < n) (hpar : (m - 1 + c) % 2 = 0) (b : Bool)
    (hcell : stepCell hm hn t =
      (⟨m - 1, by omega⟩, ⟨if b then c + 1 else c, by cases b <;> simp <;> omega⟩)) :
    ∃ s ∈ Finset.Ioo 0 (Nat.lcm m n), billiardPos m n s = (c + 1, m) ∧
      ((s = t + 1 ∧ stepCell hm hn s =
          (⟨m - 1, by omega⟩, ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩)) ∨
       (s = t ∧ stepCell hm hn (s - 1) =
          (⟨m - 1, by omega⟩, ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩))) := by
  obtain ⟨hrm, hcn, hp0, hp1⟩ := stepCell_min_and_parity hm hn _ _ hcell
  have hdir_sync :
      (billiardDir m t = 1 ∧ billiardDir n t = (if b then -1 else 1)) ∨
      (billiardDir m t = -1 ∧ billiardDir n t = (if b then 1 else -1)) := by
    rcases billiardDir_eq_one_or_neg_one m t with hdm | hdm <;> cases b <;> simp_all <;> omega
  have hm_eq := billiardCoord_eq_of_min (L := m) (t := t) hm
  have hn_eq := billiardCoord_eq_of_min (L := n) (t := t) hn
  rcases hdir_sync with ⟨hdm, hdn⟩ | ⟨hdm, hdn⟩
  · have hy : billiardCoord m (t + 1) = m := by rw [hm_eq.2, hrm, hdm]; simp; omega
    have hx : billiardCoord n (t + 1) = c + 1 := by
      rw [hn_eq.2, hcn, hdn]; cases b <;> simp
    have hpos : billiardPos m n (t + 1) = (c + 1, m) := by simp [billiardPos_def, hx, hy]
    have hndvd_n : ¬ n ∣ t + 1 := by
      intro h; rcases (billiardCoord_eq_zero_or_self_iff hn).mpr h with h0 | h1 <;> omega
    have hlt : t + 1 < Nat.lcm m n := by
      have hne : t + 1 ≠ Nat.lcm m n := fun heq ↦ hndvd_n (heq ▸ Nat.dvd_lcm_right m n)
      omega
    have hdn1 : billiardDir n (t + 1) = billiardDir n t :=
      (billiardDir_pred_of_not_dvd hn (by omega) hndvd_n).symm
    have hpair := stepCell_at_top hm hn (by omega) hc hpos
    refine ⟨t + 1, Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, hpos, Or.inl ⟨rfl, ?_⟩⟩
    rw [hpair.2]; ext
    · rfl
    · simp only [hdn1, hdn]; cases b <;> simp
  · have hy : billiardCoord m t = m := by rw [hm_eq.1, hrm, hdm]; simp; omega
    have hx : billiardCoord n t = c + 1 := by
      rw [hn_eq.1, hcn, hdn]; cases b <;> simp
    have hpos : billiardPos m n t = (c + 1, m) := by simp [billiardPos_def, hx, hy]
    have ht0 : 0 < t := by
      by_contra h0
      have ht_eq : t = 0 := by omega
      subst ht_eq; simp at hx
    have hpair := stepCell_at_top hm hn ht0 hc hpos
    refine ⟨t, Finset.mem_Ioo.mpr ⟨ht0, ht⟩, hpos, Or.inr ⟨rfl, ?_⟩⟩
    rw [hpair.1]; ext
    · rfl
    · simp only [hdn]; cases b <;> simp

/-! ### 3. Path-Induced Diagonal Colorings -/

/-- The `ZMod 2`-valued coloring of unit squares in `Fin m × Fin n` assigning `1` to every cell
traversed at some time `t < Nat.lcm m n` satisfying `P t`, and `0` otherwise. -/
def pathPredColoring {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P] :
    Fin m × Fin n → ZMod 2 :=
  fun cell ↦ if ∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t = cell then 1 else 0

/-- Definitional unfolding of `pathPredColoring`. -/
lemma pathPredColoring_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P]
    (cell : Fin m × Fin n) :
    pathPredColoring hm hn P cell =
      if ∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t = cell then 1 else 0 := by rfl

/-- Evaluation of `pathPredColoring`. -/
@[simp, grind =]
lemma pathPredColoring_apply {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P]
    (cell : Fin m × Fin n) :
    pathPredColoring hm hn P cell =
      if ∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t = cell then 1 else 0 := by rfl

private lemma zmod2_add_self_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) = 0 := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp only [hp, hq, ↓reduceIte]
    decide
  · have hq : ¬ q := fun hq' ↦ hp (h.mpr hq')
    simp [hp, hq]

/-- **Interior strand-consistency theorem**: if a time predicate `P` is invariant across every
interior lattice point `(x, y)` visited at time `s ∈ (0, Nat.lcm m n)`, then `pathPredColoring`
is strand-consistent on `Fin m × Fin n`. -/
theorem isStrandConsistent_pathPredColoring {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s ∈ Finset.Ioo 0 (Nat.lcm m n), ∀ {x y : ℕ},
      0 < x → x < n → 0 < y → y < m → billiardPos m n s = (x, y) → (P (s - 1) ↔ P s)) :
    IsStrandConsistent m n (pathPredColoring hm hn P) := by
  rw [isStrandConsistent_def]
  intro r c hr hc hpar
  have step_imp : ∀ a b : Bool,
      (∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t =
          (⟨if a then r + 1 else r, by cases a <;> simp <;> omega⟩,
           ⟨if b then c + 1 else c, by cases b <;> simp <;> omega⟩)) →
      (∃ t' < Nat.lcm m n, P t' ∧ stepCell hm hn t' =
          (⟨if !a then r + 1 else r, by cases a <;> simp <;> omega⟩,
           ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩)) := by
    rintro a b ⟨t, ht, hPt, hcell⟩
    obtain ⟨s, hs, hpos, hcases⟩ := stepCell_interior_partner hm hn ht hr hc hpar a b hcell
    have hPs := hP s hs (by omega) hc (by omega) hr hpos
    rw [Finset.mem_Ioo] at hs
    rcases hcases with ⟨rfl, hcell'⟩ | ⟨rfl, hcell'⟩
    · exact ⟨t + 1, hs.2, hPs.mp (by simpa using hPt), hcell'⟩
    · exact ⟨s - 1, by omega, hPs.mpr hPt, hcell'⟩
  have hiff : ∀ a b : Bool,
      (∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t =
          (⟨if a then r + 1 else r, by cases a <;> simp <;> omega⟩,
           ⟨if b then c + 1 else c, by cases b <;> simp <;> omega⟩)) ↔
      (∃ t' < Nat.lcm m n, P t' ∧ stepCell hm hn t' =
          (⟨if !a then r + 1 else r, by cases a <;> simp <;> omega⟩,
           ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩)) := by
    intro a b
    refine ⟨step_imp a b, ?_⟩
    have h := step_imp (!a) (!b)
    simpa only [Bool.not_not] using h
  constructor
  · simp only [pathPredColoring_apply]
    exact if_congr (hiff false false) rfl rfl
  · simp only [pathPredColoring_apply]
    exact if_congr (hiff true false) rfl rfl

/-- Zero bottom-boundary color jump whenever `P` does not change at any bounce at `(c + 1, 0)`. -/
lemma pathPredColoring_bottom_jump_eq_zero {m n c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : c + 1 < n) (hc_odd : c % 2 = 1) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s ∈ Finset.Ioo 0 (Nat.lcm m n), billiardPos m n s = (c + 1, 0) →
      (P (s - 1) ↔ P s)) :
    pathPredColoring hm hn P (⟨0, hm⟩, ⟨c, by omega⟩) +
      pathPredColoring hm hn P (⟨0, hm⟩, ⟨c + 1, hc⟩) = 0 := by
  have step_imp : ∀ b : Bool,
      (∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t =
          (⟨0, hm⟩, ⟨if b then c + 1 else c, by cases b <;> simp <;> omega⟩)) →
      (∃ t' < Nat.lcm m n, P t' ∧ stepCell hm hn t' =
          (⟨0, hm⟩, ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩)) := by
    rintro b ⟨t, ht, hPt, hcell⟩
    obtain ⟨s, hs, hpos, hcases⟩ := stepCell_bottom_partner hm hn ht hc hc_odd b hcell
    have hPs := hP s hs hpos
    rw [Finset.mem_Ioo] at hs
    rcases hcases with ⟨rfl, hcell'⟩ | ⟨rfl, hcell'⟩
    · exact ⟨t + 1, hs.2, hPs.mp (by simpa using hPt), hcell'⟩
    · exact ⟨s - 1, by omega, hPs.mpr hPt, hcell'⟩
  have hiff :
      (∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t = (⟨0, hm⟩, ⟨c, by omega⟩)) ↔
      (∃ t' < Nat.lcm m n, P t' ∧ stepCell hm hn t' = (⟨0, hm⟩, ⟨c + 1, hc⟩)) :=
    ⟨step_imp false, step_imp true⟩
  simp only [pathPredColoring_apply]
  exact zmod2_add_self_of_iff hiff

/-- Zero top-boundary color jump whenever `P` does not change at any bounce at `(c + 1, m)`. -/
lemma pathPredColoring_top_jump_eq_zero {m n c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : c + 1 < n) (hpar : (m - 1 + c) % 2 = 0) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s ∈ Finset.Ioo 0 (Nat.lcm m n), billiardPos m n s = (c + 1, m) →
      (P (s - 1) ↔ P s)) :
    pathPredColoring hm hn P (⟨m - 1, by omega⟩, ⟨c, by omega⟩) +
      pathPredColoring hm hn P (⟨m - 1, by omega⟩, ⟨c + 1, hc⟩) = 0 := by
  have step_imp : ∀ b : Bool,
      (∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t =
          (⟨m - 1, by omega⟩, ⟨if b then c + 1 else c, by cases b <;> simp <;> omega⟩)) →
      (∃ t' < Nat.lcm m n, P t' ∧ stepCell hm hn t' =
          (⟨m - 1, by omega⟩, ⟨if !b then c + 1 else c, by cases b <;> simp <;> omega⟩)) := by
    rintro b ⟨t, ht, hPt, hcell⟩
    obtain ⟨s, hs, hpos, hcases⟩ := stepCell_top_partner hm hn ht hc hpar b hcell
    have hPs := hP s hs hpos
    rw [Finset.mem_Ioo] at hs
    rcases hcases with ⟨rfl, hcell'⟩ | ⟨rfl, hcell'⟩
    · exact ⟨t + 1, hs.2, hPs.mp (by simpa using hPt), hcell'⟩
    · exact ⟨s - 1, by omega, hPs.mpr hPt, hcell'⟩
  have hiff :
      (∃ t < Nat.lcm m n, P t ∧ stepCell hm hn t = (⟨m - 1, by omega⟩, ⟨c, by omega⟩)) ↔
      (∃ t' < Nat.lcm m n, P t' ∧ stepCell hm hn t' = (⟨m - 1, by omega⟩, ⟨c + 1, hc⟩)) :=
    ⟨step_imp false, step_imp true⟩
  simp only [pathPredColoring_apply]
  exact zmod2_add_self_of_iff hiff

private lemma pathPredColoring_swap {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : ℕ → Prop) [DecidablePred P] (cell : Fin m × Fin n) :
    pathPredColoring hm hn P cell = pathPredColoring hn hm P cell.swap := by
  simp only [pathPredColoring_apply, Nat.lcm_comm m n]
  refine if_congr ?_ rfl rfl
  constructor <;> rintro ⟨t, ht, hPt, hcell⟩
  · exact ⟨t, ht, hPt, by rw [← stepCell_swap, hcell]⟩
  · exact ⟨t, ht, hPt, by rw [← Prod.swap_swap (stepCell hm hn t), stepCell_swap, hcell,
      Prod.swap_swap]⟩

/-- Zero left-boundary color jump whenever `P` does not change at any bounce at `(0, r + 1)`. -/
lemma pathPredColoring_left_jump_eq_zero {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r + 1 < m) (hr_odd : r % 2 = 1) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s ∈ Finset.Ioo 0 (Nat.lcm m n), billiardPos m n s = (0, r + 1) →
      (P (s - 1) ↔ P s)) :
    pathPredColoring hm hn P (⟨r, by omega⟩, ⟨0, hn⟩) +
      pathPredColoring hm hn P (⟨r + 1, hr⟩, ⟨0, hn⟩) = 0 := by
  rw [pathPredColoring_swap hm hn P (⟨r, by omega⟩, ⟨0, hn⟩),
    pathPredColoring_swap hm hn P (⟨r + 1, hr⟩, ⟨0, hn⟩)]
  refine pathPredColoring_bottom_jump_eq_zero hn hm hr hr_odd P fun s hs hpos ↦ ?_
  rw [Nat.lcm_comm] at hs
  have hpos' : billiardPos m n s = (0, r + 1) := by
    simp only [billiardPos_def, Prod.ext_iff] at hpos ⊢
    exact ⟨hpos.2, hpos.1⟩
  exact hP s hs hpos'

/-- Zero right-boundary color jump whenever `P` does not change at any bounce at `(n, r + 1)`. -/
lemma pathPredColoring_right_jump_eq_zero {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r + 1 < m) (hpar : (n - 1 + r) % 2 = 0) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s ∈ Finset.Ioo 0 (Nat.lcm m n), billiardPos m n s = (n, r + 1) →
      (P (s - 1) ↔ P s)) :
    pathPredColoring hm hn P (⟨r, by omega⟩, ⟨n - 1, by omega⟩) +
      pathPredColoring hm hn P (⟨r + 1, hr⟩, ⟨n - 1, by omega⟩) = 0 := by
  rw [pathPredColoring_swap hm hn P (⟨r, by omega⟩, ⟨n - 1, by omega⟩),
    pathPredColoring_swap hm hn P (⟨r + 1, hr⟩, ⟨n - 1, by omega⟩)]
  refine pathPredColoring_top_jump_eq_zero hn hm hr hpar P fun s hs hpos ↦ ?_
  rw [Nat.lcm_comm] at hs
  have hpos' : billiardPos m n s = (n, r + 1) := by
    simp only [billiardPos_def, Prod.ext_iff] at hpos ⊢
    exact ⟨hpos.2, hpos.1⟩
  exact hP s hs hpos'

end Papers.arxiv_2401_17135
