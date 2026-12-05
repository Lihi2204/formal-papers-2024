module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of Hamming
   Balls", arXiv:2411.01496, https://arxiv.org/abs/2411.01496. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01496.BlockDecomposition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Capacity Inequality and LYM Theorem for Downward-Closed Block Subposets

Formalization of the block-interval normalized matching inequality and Kleitman two-layer coupling
lift from Section 3 of Kada Williams, "The Width of Hamming Balls" (`arXiv:2411.01496`), showing
that every downward-closed `BlockSubposet p q P` is a LYM poset and hence a Sperner poset.

## Main declarations

- `Papers.arxiv_2411_01496.blockSubposet_interval_ineq`: block-interval capacity / normalized
  matching inequality for any downward-closed block family `P`.
- `Papers.arxiv_2411_01496.blockSubposet_isLYMPoset`,
  `Papers.arxiv_2411_01496.blockSubposet_isSpernerPoset`: every downward-closed `BlockSubposet`
  is a LYM poset and a Sperner poset.

## Source correspondence

- `main.tex`, Section 3 (Hamming balls are LYM posets):
  - Capacity / block-interval inequality and two-layer coupling lift (Theorem 11):
    `blockSubposet_interval_ineq`, `blockSubposet_isLYMPoset`, `blockSubposet_isSpernerPoset`.
-/

@[expose] public section

namespace Papers.arxiv_2411_01496

/-! ### Block-interval capacity inequality, couplings, and LYM theorem -/

section BlockLYM

private lemma choose_mul_succ_le (n a b : ℕ) (hab : a ≤ b) :
    n.choose a * n.choose (b + 1) ≤ n.choose (a + 1) * n.choose b := by
  by_cases hb : b < n
  · have h1 : 0 < layerSize (Finset (Fin n)) a := by
      rw [layerSize_finset, Fintype.card_fin]; exact Nat.choose_pos (by omega)
    have h2 : 0 < layerSize (Finset (Fin n)) b := by
      rw [layerSize_finset, Fintype.card_fin]; exact Nat.choose_pos (by omega)
    simpa [layerSize_finset, Fintype.card_fin] using
      (isLogConcavePoset_finset (α := Fin n)).mul_succ_le_succ_mul hab h1 h2
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < b + 1), mul_zero]; exact Nat.zero_le _

private lemma zBlock_left_cross_le {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (d b b' : ℤ) (hbb' : b' + 1 < b) :
    zBlock p q P (b - d) b * zBlock p q P (b' - d) (b' + 1) ≤
      zBlock p q P (b - d - 1) b * zBlock p q P (b' + 1 - d) (b' + 1) := by
  classical
  by_cases hu : 0 ≤ b - d ∧ 0 ≤ b ∧ P ((b - d).toNat, b.toNat)
  · by_cases hv : 0 ≤ b' - d ∧ 0 ≤ b' + 1 ∧ P ((b' - d).toNat, (b' + 1).toNat)
    · have ha1 : 1 ≤ (b - d).toNat := by omega
      have ha_le : (b' - d).toNat ≤ (b - d).toNat - 1 := by omega
      have hP_b1 : P ((b - d - 1).toNat, b.toNat) := hP (by omega) le_rfl hu.2.2
      have hP_b2 : P ((b' + 1 - d).toNat, (b' + 1).toNat) := hP (by omega) (by omega) hu.2.2
      have hu' : 0 ≤ b - d - 1 ∧ 0 ≤ b ∧ P ((b - d - 1).toNat, b.toNat) :=
        ⟨by omega, hu.2.1, hP_b1⟩
      have hv' : 0 ≤ b' + 1 - d ∧ 0 ≤ b' + 1 ∧ P ((b' + 1 - d).toNat, (b' + 1).toNat) :=
        ⟨by omega, hv.2.1, hP_b2⟩
      rw [zBlock_pos_eq hu.1 hu.2.1 hu.2.2, zBlock_pos_eq hv.1 hv.2.1 hv.2.2,
        zBlock_pos_eq hu'.1 hu'.2.1 hu'.2.2, zBlock_pos_eq hv'.1 hv'.2.1 hv'.2.2]
      have hch : (p.choose (b - d).toNat : ℚ) * p.choose (b' - d).toNat ≤
          p.choose (b - d - 1).toNat * p.choose (b' + 1 - d).toNat := by
        have hnat := choose_mul_succ_le p (b' - d).toNat ((b - d).toNat - 1) ha_le
        have h1 : (b - d).toNat - 1 + 1 = (b - d).toNat := by omega
        have h2 : (b' - d).toNat + 1 = (b' + 1 - d).toNat := by omega
        have h3 : (b - d).toNat - 1 = (b - d - 1).toNat := by omega
        rw [h1, h2, h3] at hnat
        rw [mul_comm (p.choose (b' - d).toNat), mul_comm (p.choose (b' + 1 - d).toNat)] at hnat
        exact_mod_cast hnat
      calc (p.choose (b - d).toNat : ℚ) * q.choose b.toNat *
            ((p.choose (b' - d).toNat : ℚ) * q.choose (b' + 1).toNat)
        _ = ((p.choose (b - d).toNat : ℚ) * p.choose (b' - d).toNat) *
              ((q.choose b.toNat : ℚ) * q.choose (b' + 1).toNat) := by ring
        _ ≤ ((p.choose (b - d - 1).toNat : ℚ) * p.choose (b' + 1 - d).toNat) *
              ((q.choose b.toNat : ℚ) * q.choose (b' + 1).toNat) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
        _ = (p.choose (b - d - 1).toNat : ℚ) * q.choose b.toNat *
              ((p.choose (b' + 1 - d).toNat : ℚ) * q.choose (b' + 1).toNat) := by ring
    · rw [zBlock_eq_zero_of_not hv, mul_zero]
      exact mul_nonneg (zBlock_nonneg _ _ _ _ _) (zBlock_nonneg _ _ _ _ _)
  · rw [zBlock_eq_zero_of_not hu, zero_mul]
    exact mul_nonneg (zBlock_nonneg _ _ _ _ _) (zBlock_nonneg _ _ _ _ _)

private lemma zBlock_right_cross_le {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (d b b' : ℤ) (hbb' : b < b') :
    zBlock p q P (b - d) b * zBlock p q P (b' - d) (b' + 1) ≤
      zBlock p q P (b - d) (b + 1) * zBlock p q P (b' - d) b' := by
  classical
  by_cases hu : 0 ≤ b - d ∧ 0 ≤ b ∧ P ((b - d).toNat, b.toNat)
  · by_cases hv : 0 ≤ b' - d ∧ 0 ≤ b' + 1 ∧ P ((b' - d).toNat, (b' + 1).toNat)
    · have hb_nn : 0 ≤ b := hu.2.1
      have hbd_nn : 0 ≤ b - d := hu.1
      have hle_nat : b.toNat ≤ b'.toNat := by omega
      have hP_b1 : P ((b - d).toNat, (b + 1).toNat) := hP (by omega) (by omega) hv.2.2
      have hP_b2 : P ((b' - d).toNat, b'.toNat) := hP le_rfl (by omega) hv.2.2
      have hu' : 0 ≤ b - d ∧ 0 ≤ b + 1 ∧ P ((b - d).toNat, (b + 1).toNat) :=
        ⟨hbd_nn, by omega, hP_b1⟩
      have hv' : 0 ≤ b' - d ∧ 0 ≤ b' ∧ P ((b' - d).toNat, b'.toNat) :=
        ⟨hv.1, by omega, hP_b2⟩
      rw [zBlock_pos_eq hu.1 hu.2.1 hu.2.2, zBlock_pos_eq hv.1 hv.2.1 hv.2.2,
        zBlock_pos_eq hu'.1 hu'.2.1 hu'.2.2, zBlock_pos_eq hv'.1 hv'.2.1 hv'.2.2]
      have hch : (q.choose b.toNat : ℚ) * q.choose (b' + 1).toNat ≤
          q.choose (b + 1).toNat * q.choose b'.toNat := by
        have hnat := choose_mul_succ_le q b.toNat b'.toNat hle_nat
        have h1 : b.toNat + 1 = (b + 1).toNat := by omega
        have h2 : b'.toNat + 1 = (b' + 1).toNat := by omega
        rw [h1, h2] at hnat; exact_mod_cast hnat
      calc (p.choose (b - d).toNat : ℚ) * q.choose b.toNat *
            ((p.choose (b' - d).toNat : ℚ) * q.choose (b' + 1).toNat)
        _ = ((p.choose (b - d).toNat : ℚ) * p.choose (b' - d).toNat) *
              ((q.choose b.toNat : ℚ) * q.choose (b' + 1).toNat) := by ring
        _ ≤ ((p.choose (b - d).toNat : ℚ) * p.choose (b' - d).toNat) *
              ((q.choose (b + 1).toNat : ℚ) * q.choose b'.toNat) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
        _ = (p.choose (b - d).toNat : ℚ) * q.choose (b + 1).toNat *
              ((p.choose (b' - d).toNat : ℚ) * q.choose b'.toNat) := by ring
    · rw [zBlock_eq_zero_of_not hv, mul_zero]
      exact mul_nonneg (zBlock_nonneg _ _ _ _ _) (zBlock_nonneg _ _ _ _ _)
  · rw [zBlock_eq_zero_of_not hu, zero_mul]
    exact mul_nonneg (zBlock_nonneg _ _ _ _ _) (zBlock_nonneg _ _ _ _ _)

/-- **Block-interval normalized matching inequality** (Williams 2024): for any downward-closed
block predicate `P`, integer offset `d`, and block interval `-1 ≤ b₁ ≤ b₂ ≤ q`,
`(∑ b ∈ [b₁, b₂], u(b)) * (∑ b' ∈ [-1, q], v(b')) ≤`
`(∑ b' ∈ [b₁ - 1, b₂], v(b')) * (∑ b ∈ [-1, q], u(b))`. -/
theorem blockSubposet_interval_ineq {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (d b₁ b₂ : ℤ) (hb₁ : -1 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ q) :
    (∑ b ∈ Finset.Icc b₁ b₂, zBlock p q P (b - d) b) *
        (∑ b' ∈ Finset.Icc (-1 : ℤ) (q : ℤ), zBlock p q P (b' - d) (b' + 1)) ≤
      (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, zBlock p q P (b' - d) (b' + 1)) *
        (∑ b ∈ Finset.Icc (-1 : ℤ) (q : ℤ), zBlock p q P (b - d) b) := by
  let u : ℤ → ℚ := fun b ↦ zBlock p q P (b - d) b
  let v : ℤ → ℚ := fun b' ↦ zBlock p q P (b' - d) (b' + 1)
  have hu_ext : ∑ b ∈ Finset.Icc (-1 : ℤ) (q : ℤ), u b =
      ∑ b ∈ Finset.Icc (-2 : ℤ) (q : ℤ), u b := by
    refine Finset.sum_subset (fun b hb ↦ Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hb).1; omega, (Finset.mem_Icc.mp hb).2⟩) fun b hb hnot ↦ ?_
    rw [Finset.mem_Icc] at hb hnot; exact zBlock_of_neg_right (by omega)
  have hv_ext : ∑ b' ∈ Finset.Icc (-1 : ℤ) (q : ℤ), v b' =
      ∑ b' ∈ Finset.Icc (-2 : ℤ) (q : ℤ), v b' := by
    refine Finset.sum_subset (fun b' hb ↦ Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hb).1; omega, (Finset.mem_Icc.mp hb).2⟩) fun b' hb hnot ↦ ?_
    rw [Finset.mem_Icc] at hb hnot; exact zBlock_of_neg_right (by omega)
  have hv_split : ∑ b' ∈ Finset.Icc (-2 : ℤ) (q : ℤ), v b' =
      (∑ b' ∈ Finset.Ico (-2 : ℤ) (b₁ - 1), v b') +
        (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, v b') +
        (∑ b' ∈ Finset.Ioc b₂ (q : ℤ), v b') := by
    have s1 : Finset.Icc (-2 : ℤ) (q : ℤ) =
        Finset.Ico (-2 : ℤ) (b₁ - 1) ∪ Finset.Icc (b₁ - 1) (q : ℤ) := by
      ext b'; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
    have s2 : Finset.Icc (b₁ - 1) (q : ℤ) =
        Finset.Icc (b₁ - 1) b₂ ∪ Finset.Ioc b₂ (q : ℤ) := by
      ext b'; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    rw [s1, Finset.sum_union (Finset.disjoint_left.mpr fun b' h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega),
      s2, Finset.sum_union (Finset.disjoint_left.mpr fun b' h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega), add_assoc]
  have hu_split : ∑ b ∈ Finset.Icc (-2 : ℤ) (q : ℤ), u b =
      (∑ b ∈ Finset.Ico (-2 : ℤ) b₁, u b) +
        (∑ b ∈ Finset.Icc b₁ b₂, u b) +
        (∑ b ∈ Finset.Ioc b₂ (q : ℤ), u b) := by
    have s1 : Finset.Icc (-2 : ℤ) (q : ℤ) =
        Finset.Ico (-2 : ℤ) b₁ ∪ Finset.Icc b₁ (q : ℤ) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
    have s2 : Finset.Icc b₁ (q : ℤ) = Finset.Icc b₁ b₂ ∪ Finset.Ioc b₂ (q : ℤ) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    rw [s1, Finset.sum_union (Finset.disjoint_left.mpr fun b h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega),
      s2, Finset.sum_union (Finset.disjoint_left.mpr fun b h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega), add_assoc]
  have hleft : (∑ b ∈ Finset.Icc b₁ b₂, u b) * (∑ b' ∈ Finset.Ico (-2 : ℤ) (b₁ - 1), v b') ≤
      (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, v b') * (∑ b ∈ Finset.Ico (-2 : ℤ) b₁, u b) := by
    calc (∑ b ∈ Finset.Icc b₁ b₂, u b) * (∑ b' ∈ Finset.Ico (-2 : ℤ) (b₁ - 1), v b')
      _ = ∑ b ∈ Finset.Icc b₁ b₂, ∑ b' ∈ Finset.Ico (-2 : ℤ) (b₁ - 1), u b * v b' := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ b ∈ Finset.Icc b₁ b₂, ∑ b' ∈ Finset.Ico (-2 : ℤ) (b₁ - 1),
            v (b - 1) * u (b' + 1) := by
        refine Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun b' hb' ↦ ?_
        rw [Finset.mem_Icc] at hb; rw [Finset.mem_Ico] at hb'
        have hstep := zBlock_left_cross_le (p := p) (q := q) hP d b b' (by omega)
        simpa only [u, v, show b - 1 - d = b - d - 1 by omega, show b - 1 + 1 = b by omega]
          using hstep
      _ = (∑ b ∈ Finset.Icc b₁ b₂, v (b - 1)) *
            (∑ b' ∈ Finset.Ico (-2 : ℤ) (b₁ - 1), u (b' + 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, v b') * (∑ b ∈ Finset.Ico (-2 : ℤ) b₁, u b) := by
        refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ ↦ zBlock_nonneg _ _ _ _ _)
          (Finset.sum_nonneg fun _ _ ↦ zBlock_nonneg _ _ _ _ _)
        · have hs : ∑ b ∈ Finset.Icc b₁ b₂, v (b - 1) = ∑ b ∈ Finset.Icc (b₁ - 1) (b₂ - 1), v b :=
            Finset.sum_bij (fun b _ ↦ b - 1)
              (fun b hb ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hb).1; omega,
                by have := (Finset.mem_Icc.mp hb).2; omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun b hb ↦ ⟨b + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hb).1; omega,
                by have := (Finset.mem_Icc.mp hb).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
          rw [hs]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun b hb ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1,
              by have := (Finset.mem_Icc.mp hb).2; omega⟩)
            (fun _ _ _ ↦ zBlock_nonneg _ _ _ _ _)
        · have hs : ∑ b' ∈ Finset.Ico (-2 : ℤ) (b₁ - 1), u (b' + 1) =
              ∑ b ∈ Finset.Ico (-1 : ℤ) b₁, u b :=
            Finset.sum_bij (fun b' _ ↦ b' + 1)
              (fun b' hb' ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hb').1; omega,
                by have := (Finset.mem_Ico.mp hb').2; omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun b hb ↦ ⟨b - 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hb).1; omega,
                by have := (Finset.mem_Ico.mp hb).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
          rw [hs]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun b hb ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hb).1; omega,
              (Finset.mem_Ico.mp hb).2⟩)
            (fun _ _ _ ↦ zBlock_nonneg _ _ _ _ _)
  have hright : (∑ b ∈ Finset.Icc b₁ b₂, u b) * (∑ b' ∈ Finset.Ioc b₂ (q : ℤ), v b') ≤
      (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, v b') * (∑ b ∈ Finset.Ioc b₂ (q : ℤ), u b) := by
    calc (∑ b ∈ Finset.Icc b₁ b₂, u b) * (∑ b' ∈ Finset.Ioc b₂ (q : ℤ), v b')
      _ = ∑ b ∈ Finset.Icc b₁ b₂, ∑ b' ∈ Finset.Ioc b₂ (q : ℤ), u b * v b' := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ b ∈ Finset.Icc b₁ b₂, ∑ b' ∈ Finset.Ioc b₂ (q : ℤ), v b * u b' := by
        refine Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun b' hb' ↦ ?_
        rw [Finset.mem_Icc] at hb; rw [Finset.mem_Ioc] at hb'
        exact zBlock_right_cross_le hP d b b' (by omega)
      _ = (∑ b ∈ Finset.Icc b₁ b₂, v b) * (∑ b' ∈ Finset.Ioc b₂ (q : ℤ), u b') := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, v b') * (∑ b ∈ Finset.Ioc b₂ (q : ℤ), u b) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (fun b hb ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hb).1; omega,
            (Finset.mem_Icc.mp hb).2⟩) (fun _ _ _ ↦ zBlock_nonneg _ _ _ _ _))
          (Finset.sum_nonneg fun _ _ ↦ zBlock_nonneg _ _ _ _ _)
  change (∑ b ∈ Finset.Icc b₁ b₂, u b) * (∑ b' ∈ Finset.Icc (-1 : ℤ) (q : ℤ), v b') ≤
    (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, v b') * (∑ b ∈ Finset.Icc (-1 : ℤ) (q : ℤ), u b)
  rw [hu_ext, hv_ext, hv_split, hu_split, mul_add, mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add hleft (mul_comm _ _).le) hright

private def runLen {n : ℕ} (A : Finset (Fin n)) : ℕ → ℕ
  | 0 => if h : 0 < n then if ⟨0, h⟩ ∈ A then 1 else 0 else 0
  | k + 1 => if h : k + 1 < n then if ⟨k + 1, h⟩ ∈ A then runLen A k + 1 else 0 else 0

private lemma runLen_spec {n : ℕ} (A : Finset (Fin n)) :
    ∀ k : ℕ, k < n → runLen A k ≤ k + 1 ∧
      (∀ i < runLen A k, ∃ h : k - i < n, ⟨k - i, h⟩ ∈ A) ∧
      (runLen A k ≤ k → ∃ h : k - runLen A k < n, ⟨k - runLen A k, h⟩ ∉ A) := by
  intro k; induction k with
  | zero =>
    intro hk; by_cases hm : ⟨0, hk⟩ ∈ A
    · have hv : runLen A 0 = 1 := by simp [runLen, hk, hm]
      rw [hv]; refine ⟨le_rfl, fun i hi ↦ ?_, fun h ↦ absurd h (by omega)⟩
      have hiz : i = 0 := by omega
      subst hiz; exact ⟨hk, hm⟩
    · have hv : runLen A 0 = 0 := by simp [runLen, hk, hm]
      rw [hv]; exact ⟨Nat.zero_le _, fun _ hi ↦ absurd hi (by omega), fun _ ↦ ⟨hk, hm⟩⟩
  | succ k' ih =>
    intro hk; obtain ⟨ih_le, ih_mem, ih_not⟩ := ih (by omega)
    by_cases hm : ⟨k' + 1, hk⟩ ∈ A
    · have hv : runLen A (k' + 1) = runLen A k' + 1 := by simp [runLen, hk, hm]
      rw [hv]; refine ⟨by omega, fun i hi ↦ ?_, fun hle ↦ ?_⟩
      · cases i with
        | zero => exact ⟨hk, hm⟩
        | succ i' =>
          obtain ⟨hsub, hmem⟩ := ih_mem i' (by omega)
          simpa [Nat.succ_sub_succ] using ⟨hsub, hmem⟩
      · obtain ⟨hsub, hnot⟩ := ih_not (by omega)
        simpa [Nat.succ_sub_succ] using ⟨hsub, hnot⟩
    · have hv : runLen A (k' + 1) = 0 := by simp [runLen, hk, hm]
      rw [hv]; exact ⟨Nat.zero_le _, fun _ hi ↦ absurd hi (by omega), fun _ ↦ ⟨hk, hm⟩⟩

private lemma exists_blockSubposet_block_coupling {p q : ℕ} {P : ℕ × ℕ → Prop}
    (hP : IsDownwardClosedBlock P) (h0 : P (0, 0)) (m : ℕ)
    (hm₀ : 0 < layerSize (BlockSubposet p q P) m)
    (hm₁ : 0 < layerSize (BlockSubposet p q P) (m + 1)) :
    ∃ g : Fin (q + 2) → Fin (q + 2) → ℚ,
      TauCeti.IsEdgeSupportedCoupling (fun k k' ↦ k'.1 = k.1 ∨ k'.1 = k.1 + 1)
        (fun k ↦ zBlock p q P ((q : ℤ) - k.1 - ((m : ℤ) - maxRemInit p P)) ((q : ℤ) - k.1) /
          layerSize (BlockSubposet p q P) m)
        (fun k' ↦ zBlock p q P ((q : ℤ) - k'.1 - ((m : ℤ) - maxRemInit p P))
            ((q : ℤ) - k'.1 + 1) /
          layerSize (BlockSubposet p q P) (m + 1))
        g := by
  let d : ℤ := (m : ℤ) - maxRemInit p P
  let L₀ : ℚ := layerSize (BlockSubposet p q P) m
  let L₁ : ℚ := layerSize (BlockSubposet p q P) (m + 1)
  let w₁ : Fin (q + 2) → ℚ := fun k ↦ zBlock p q P ((q : ℤ) - k.1 - d) ((q : ℤ) - k.1) / L₀
  let w₂ : Fin (q + 2) → ℚ := fun k' ↦ zBlock p q P ((q : ℤ) - k'.1 - d) ((q : ℤ) - k'.1 + 1) / L₁
  have hw₁ : ∀ k, 0 ≤ w₁ k := fun k ↦ div_nonneg (zBlock_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  have hw₂ : ∀ k', 0 ≤ w₂ k' := fun k' ↦ div_nonneg (zBlock_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  have hL₀_pos : 0 < L₀ := Nat.cast_pos.mpr hm₀
  have hL₁_pos : 0 < L₁ := Nat.cast_pos.mpr hm₁
  refine (TauCeti.exists_isEdgeSupportedCoupling_iff hw₁ hw₂).mpr ⟨?_, ?_⟩
  · simp only [w₁, w₂, ← Finset.sum_div, L₀, L₁, d, ← bBlock_sub_layer_sum hP h0,
      ← bBlock_succ_layer_sum hP h0]
    rw [div_self hL₀_pos.ne', div_self hL₁_pos.ne']
  · intro A B hAB
    have hall : ∀ (n : ℕ) (A B : Finset (Fin (q + 2))), A.card ≤ n →
        (∀ k ∈ A, ∀ k', (k'.1 = k.1 ∨ k'.1 = k.1 + 1) → k' ∈ B) →
        ∑ k ∈ A, w₁ k ≤ ∑ k' ∈ B, w₂ k' := by
      intro n; induction n with
      | zero =>
        intro A B hc _; rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc), Finset.sum_empty]
        exact Finset.sum_nonneg fun k' _ ↦ hw₂ k'
      | succ n ih =>
        intro A B hcard hclosed
        rcases A.eq_empty_or_nonempty with rfl | hAne
        · simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k' _ ↦ hw₂ k'
        · let kmax : Fin (q + 2) := A.max' hAne
          have hkmax_mem : kmax ∈ A := Finset.max'_mem A hAne
          obtain ⟨ht_le, ht_mem, ht_not⟩ := runLen_spec A kmax.1 kmax.2
          have ht_pos_raw : 1 ≤ runLen A kmax.1 := by
            by_contra h0c
            have h0_eq : runLen A kmax.1 = 0 := by omega
            obtain ⟨hsub, hnot⟩ := ht_not (by omega)
            have hk_eq : (⟨kmax.1 - runLen A kmax.1, hsub⟩ : Fin (q + 2)) = kmax :=
              Fin.ext (by simp [h0_eq])
            rw [hk_eq] at hnot; exact hnot hkmax_mem
          let t := runLen A kmax.1
          let lo := kmax.1 - (t - 1)
          let I : Finset (Fin (q + 2)) := A.filter fun a ↦ lo ≤ a.1
          let A' : Finset (Fin (q + 2)) := A.filter fun a ↦ a.1 < lo
          let J : Finset (Fin (q + 2)) := B.filter fun k' ↦ lo ≤ k'.1
          let B' : Finset (Fin (q + 2)) := B.filter fun k' ↦ k'.1 < lo
          have hA_split : A = I ∪ A' := by
            ext a; simp only [I, A', Finset.mem_union, Finset.mem_filter]
            by_cases h : lo ≤ a.1 <;> simp [h, not_le.mp]
          have hA_disj : Disjoint I A' := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
            simp only [I, A', Finset.mem_filter] at h1 h2; omega
          have hB_split : B = J ∪ B' := by
            ext k'; simp only [J, B', Finset.mem_union, Finset.mem_filter]
            by_cases h : lo ≤ k'.1 <;> simp [h, not_le.mp]
          have hB_disj : Disjoint J B' := Finset.disjoint_left.mpr fun k' h1 h2 ↦ by
            simp only [J, B', Finset.mem_filter] at h1 h2; omega
          have hA'_card : A'.card ≤ n := by
            have hsum := Finset.card_union_of_disjoint hA_disj
            rw [← hA_split] at hsum
            have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨kmax, Finset.mem_filter.mpr
              ⟨hkmax_mem, Nat.sub_le _ _⟩⟩
            omega
          have hA'_closed : ∀ a ∈ A', ∀ k', (k'.1 = a.1 ∨ k'.1 = a.1 + 1) → k' ∈ B' := by
            intro a ha k' hk'; rw [Finset.mem_filter] at ha
            refine Finset.mem_filter.mpr ⟨hclosed a ha.1 k' hk', ?_⟩
            rcases hk' with heq | heq
            · omega
            · by_contra hge
              obtain ⟨hsub, hnotA⟩ := ht_not (by dsimp only [lo] at *; omega)
              have ha_eq : a = ⟨kmax.1 - t, hsub⟩ := Fin.ext (by dsimp only [lo, t] at *; omega)
              rw [← ha_eq] at hnotA; exact hnotA ha.1
          have hrest : ∑ k ∈ A', w₁ k ≤ ∑ k' ∈ B', w₂ k' := ih A' B' hA'_card hA'_closed
          let b₁ : ℤ := (q : ℤ) - kmax.1
          let b₂ : ℤ := (q : ℤ) - lo
          have hb₁ : -1 ≤ b₁ := by have := kmax.2; dsimp [b₁]; omega
          have hb₁₂ : b₁ ≤ b₂ := by dsimp [b₁, b₂, lo]; omega
          have hb₂ : b₂ ≤ q := by dsimp [b₂]; omega
          have hblk := blockSubposet_interval_ineq (p := p) (q := q) hP d b₁ b₂ hb₁ hb₁₂ hb₂
          have hden_u : ∑ b ∈ Finset.Icc (-1 : ℤ) (q : ℤ), zBlock p q P (b - d) b = L₀ := by
            dsimp only [L₀]; rw [bBlock_sub_layer_sum hP h0 m]
            exact Finset.sum_bij (fun b _ ↦ ⟨(q - b).toNat, by
                have := Finset.mem_Icc.mp ‹_›; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb h ↦ by
                rw [Finset.mem_Icc] at ha hb
                have hv := congrArg Fin.val h; dsimp at hv; omega)
              (fun k _ ↦ ⟨(q : ℤ) - k.1, Finset.mem_Icc.mpr ⟨by have := k.2; omega,
                by omega⟩, Fin.ext (by simp)⟩)
              (fun b hb ↦ by
                rw [Finset.mem_Icc] at hb; dsimp only [d]; congr 2 <;> omega)
          have hden_v : ∑ b' ∈ Finset.Icc (-1 : ℤ) (q : ℤ),
              zBlock p q P (b' - d) (b' + 1) = L₁ := by
            dsimp only [L₁]; rw [bBlock_succ_layer_sum hP h0 m]
            exact Finset.sum_bij (fun b' _ ↦ ⟨(q - b').toNat, by
                have := Finset.mem_Icc.mp ‹_›; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb h ↦ by
                rw [Finset.mem_Icc] at ha hb
                have hv := congrArg Fin.val h; dsimp at hv; omega)
              (fun k' _ ↦ ⟨(q : ℤ) - k'.1, Finset.mem_Icc.mpr ⟨by have := k'.2; omega,
                by omega⟩, Fin.ext (by simp)⟩)
              (fun b' hb' ↦ by
                rw [Finset.mem_Icc] at hb'; dsimp only [d]; congr 2 <;> omega)
          have hI_eq : ∑ a ∈ I, w₁ a = (∑ b ∈ Finset.Icc b₁ b₂, zBlock p q P (b - d) b) / L₀ := by
            rw [← Finset.sum_div]; congr 1
            refine Finset.sum_bij (fun a _ ↦ (q : ℤ) - a.1)
              (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ Fin.ext (by omega))
              (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_filter] at ha
              have hle : a ≤ kmax := Finset.le_max' A a ha.1
              exact Finset.mem_Icc.mpr ⟨by dsimp [b₁]; omega, by dsimp [b₂]; omega⟩
            · rw [Finset.mem_Icc] at hb
              let i : ℕ := kmax.1 - (q - b).toNat
              have hi_lt : i < t := by dsimp [i, b₁, b₂, lo] at *; omega
              obtain ⟨hsub, hmem⟩ := ht_mem i hi_lt
              have hlo_le : lo ≤ kmax.1 - i := by dsimp [i, lo]; omega
              refine ⟨⟨kmax.1 - i, hsub⟩, Finset.mem_filter.mpr ⟨hmem, hlo_le⟩, ?_⟩
              dsimp only [i]; have := kmax.2; omega
          have hJ_ge : (∑ b' ∈ Finset.Icc (b₁ - 1) b₂, zBlock p q P (b' - d) (b' + 1)) / L₁ ≤
              ∑ k' ∈ J, w₂ k' := by
            rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ hL₁_pos.le
            let S := (Finset.Icc (b₁ - 1) b₂).filter fun b' ↦ -1 ≤ b'
            have hS_eq : ∑ b' ∈ Finset.Icc (b₁ - 1) b₂, zBlock p q P (b' - d) (b' + 1) =
                ∑ b' ∈ S, zBlock p q P (b' - d) (b' + 1) := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun b' hb' hnot ↦ ?_
              rw [Finset.mem_filter, not_and] at hnot
              exact zBlock_of_neg_right (by have := hnot hb'; omega)
            let φ : ℤ → Fin (q + 2) :=
              fun b' ↦ ⟨min (q - b').toNat (q + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩
            have hφ_inj : Set.InjOn φ (S : Set ℤ) := by
              intro x hx y hy heq
              have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
              have hval := congrArg Fin.val heq; dsimp [φ] at hval
              rw [Finset.mem_Icc] at hx' hy'
              rw [min_eq_left (by omega), min_eq_left (by omega)] at hval; omega
            have hS_img : S.image φ ⊆ J := by
              intro k' hk'; rcases Finset.mem_image.mp hk' with ⟨b', hb', rfl⟩
              rw [Finset.mem_filter, Finset.mem_Icc] at hb'
              have hval : (φ b').1 = (q - b').toNat := by
                change min (q - b').toNat (q + 1) = (q - b').toNat
                exact min_eq_left (by omega)
              refine Finset.mem_filter.mpr ⟨?_, by rw [hval]; dsimp [b₂] at hb'; omega⟩
              rcases eq_or_lt_of_le hb'.1.1 with heq | hlt
              · obtain ⟨hsub, hmem⟩ := ht_mem 0 ht_pos_raw
                refine hclosed ⟨kmax.1 - 0, hsub⟩ hmem (φ b') (Or.inr ?_)
                rw [hval]; change (q - b').toNat = kmax.1 - 0 + 1
                dsimp only [b₁] at heq; omega
              · let i : ℕ := kmax.1 - (q - b').toNat
                have hi_lt : i < t := by dsimp only [i, b₁, b₂, lo] at *; omega
                obtain ⟨hsub, hmem⟩ := ht_mem i hi_lt
                refine hclosed ⟨kmax.1 - i, hsub⟩ hmem (φ b') (Or.inl ?_)
                rw [hval]; change (q - b').toNat = kmax.1 - i
                dsimp only [i, b₁, b₂, lo] at *; omega
            have hS_sum : ∑ b' ∈ S, zBlock p q P (b' - d) (b' + 1) =
                ∑ k' ∈ S.image φ, zBlock p q P ((q : ℤ) - k'.1 - d) ((q : ℤ) - k'.1 + 1) := by
              symm; refine (Finset.sum_image (f := fun k' : Fin (q + 2) ↦
                  zBlock p q P ((q : ℤ) - k'.1 - d) ((q : ℤ) - k'.1 + 1)) hφ_inj).trans ?_
              refine Finset.sum_congr rfl fun b' hb' ↦ ?_
              rw [Finset.mem_filter, Finset.mem_Icc] at hb'
              have hval : (φ b').1 = (q - b').toNat := by
                change min (q - b').toNat (q + 1) = (q - b').toNat
                exact min_eq_left (by omega)
              rw [hval, show (q : ℤ) - ((q - b').toNat : ℤ) = b' by omega]
            rw [hS_eq, hS_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg hS_img fun k' _ _ ↦
              zBlock_nonneg _ _ _ _ _
          have hI_le_J : ∑ a ∈ I, w₁ a ≤ ∑ k' ∈ J, w₂ k' := by
            rw [hI_eq]; refine le_trans ?_ hJ_ge
            rw [div_le_div_iff₀ hL₀_pos hL₁_pos, ← hden_u, ← hden_v]; exact hblk
          rw [hA_split, Finset.sum_union hA_disj, hB_split, Finset.sum_union hB_disj]
          exact add_le_add hI_le_J hrest
    exact hall (q + 2) A B (le_trans (Finset.card_le_univ _) (by simp)) hAB

private lemma card_filter_subset_succ {α : Type*} [Fintype α] [DecidableEq α] {s : Finset α}
    (k : ℕ) (hs : s.card = k) :
    (Finset.univ.filter fun t : Finset α ↦ t.card = k + 1 ∧ s ⊆ t).card =
      Fintype.card α - k := by
  classical
  rw [← Finset.card_univ, ← hs, ← Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  symm
  refine Finset.card_bij (fun a _ ↦ insert a s) (fun a ha ↦ ?_) (fun a₁ h₁ a₂ h₂ heq ↦ ?_)
    (fun t ht ↦ ?_)
  · rw [Finset.mem_sdiff] at ha; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨by rw [Finset.card_insert_of_notMem ha.2, hs],
      Finset.subset_insert _ _⟩⟩
  · rw [Finset.mem_sdiff] at h₁ h₂
    have ha₁ : a₁ ∈ insert a₂ s := heq ▸ Finset.mem_insert_self a₁ s
    rcases Finset.mem_insert.mp ha₁ with rfl | hmem
    · rfl
    · exact absurd hmem h₁.2
  · rw [Finset.mem_filter] at ht
    have hdiff : (t \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset ht.2.2, ht.2.1, hs]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
    have ha_mem : a ∈ t \ s := ha ▸ Finset.mem_singleton_self a
    rw [Finset.mem_sdiff] at ha_mem
    refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_mem.2⟩, ?_⟩
    ext x; simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact ha_mem.1
      · exact ht.2.2 hx
    · intro hx; by_cases hxs : x ∈ s
      · exact Or.inr hxs
      · have hxs' : x ∈ t \ s := Finset.mem_sdiff.mpr ⟨hx, hxs⟩
        rw [ha, Finset.mem_singleton] at hxs'; exact Or.inl hxs'

private lemma card_filter_subset_pred {α : Type*} [Fintype α] [DecidableEq α] {t : Finset α}
    (k : ℕ) (ht : t.card = k + 1) :
    (Finset.univ.filter fun s : Finset α ↦ s.card = k ∧ s ⊆ t).card = k + 1 := by
  classical
  rw [← ht]; symm
  refine Finset.card_bij (fun a _ ↦ t.erase a) (fun a ha ↦ ?_) (fun a₁ h₁ a₂ h₂ heq ↦ ?_)
    (fun s hs ↦ ?_)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      ⟨by rw [Finset.card_erase_of_mem ha, ht]; omega, Finset.erase_subset _ _⟩⟩
  · by_contra hne
    have ha₁ : a₁ ∈ t.erase a₂ := Finset.mem_erase.mpr ⟨hne, h₁⟩
    rw [← heq] at ha₁; exact (Finset.mem_erase.mp ha₁).1 rfl
  · rw [Finset.mem_filter] at hs
    have hdiff : (t \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs.2.2, hs.2.1, ht]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
    have ha_mem : a ∈ t \ s := ha ▸ Finset.mem_singleton_self a
    rw [Finset.mem_sdiff] at ha_mem
    refine ⟨a, ha_mem.1, ?_⟩
    ext x; simp only [Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hne, hx⟩; by_contra hnx
      have hxs : x ∈ t \ s := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
      rw [ha, Finset.mem_singleton] at hxs; exact hne hxs
    · intro hx; exact ⟨fun heq ↦ ha_mem.2 (heq ▸ hx), hs.2.2 hx⟩

private lemma exists_rat_coupling_right {p q a b : ℕ} {P : ℕ × ℕ → Prop} (hap : a ≤ p)
    (hbq : b < q) (hP₁ : P (a, b)) (hP₂ : P (a, b + 1)) :
    ∃ f : {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b} →
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b + 1} → ℚ,
      TauCeti.IsEdgeSupportedCoupling (fun x y ↦ x.1 < y.1)
        (fun _ ↦ (1 : ℚ) / (p.choose a * q.choose b))
        (fun _ ↦ (1 : ℚ) / (p.choose a * q.choose (b + 1))) f := by
  classical
  let denom : ℚ := (p.choose a : ℚ) * (q.choose b * (q - b : ℕ))
  have hpa_pos : 0 < p.choose a := Nat.choose_pos hap
  have hqb_pos : 0 < q.choose b := Nat.choose_pos (by omega)
  have hqb1_pos : 0 < q.choose (b + 1) := Nat.choose_pos (by omega)
  have hqb_sub : 0 < q - b := by omega
  refine ⟨fun x y ↦ if x.1.1 ⊆ y.1.1 then 1 / denom else 0, ?_⟩
  rw [TauCeti.isEdgeSupportedCoupling_iff]
  refine ⟨fun x y ↦ ?_, fun x y hnot ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only [denom]; split_ifs <;> [exact div_nonneg zero_le_one (by positivity); exact le_rfl]
  · have hnsub : ¬ x.1.1 ⊆ y.1.1 := fun hsub ↦ hnot (lt_of_le_of_ne hsub fun heq ↦ by
      have h1 := congrArg (fun S : BlockSubposet p q P ↦ addCount S.1) heq
      rw [x.2.2, y.2.2] at h1; omega)
    simp [hnsub]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter fun y :
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b + 1} ↦
        x.1.1 ⊆ y.1.1).card = q - b := by
      have hc := card_filter_subset_succ b x.2.2
      rw [Fintype.card_fin] at hc; rw [← hc]
      refine Finset.card_bij (fun y _ ↦ rightPart y.1.1) (fun y hy ↦ ?_)
        (fun y₁ h₁ y₂ h₂ heq ↦ ?_) (fun B' hB' ↦ ?_)
      · rw [Finset.mem_filter] at hy; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, y.2.2, (subset_iff_leftPart_rightPart.mp hy.2).2⟩
      · rw [Finset.mem_filter] at h₁ h₂
        have hxL := (subset_iff_leftPart_rightPart.mp h₁.2).1
        have hyL := (subset_iff_leftPart_rightPart.mp h₂.2).1
        have hc1 : (leftPart y₁.1.1).card = (leftPart x.1.1).card := by
          have := leftPart_card_le x.1.1; have := leftPart_card_le y₁.1.1
          have := x.2.1; have := y₁.2.1; simp only [remCount_def] at *; omega
        have hc2 : (leftPart y₂.1.1).card = (leftPart x.1.1).card := by
          have := leftPart_card_le x.1.1; have := leftPart_card_le y₂.1.1
          have := x.2.1; have := y₂.2.1; simp only [remCount_def] at *; omega
        have hL1 : leftPart y₁.1.1 = leftPart x.1.1 :=
          (Finset.eq_of_subset_of_card_le hxL hc1.le).symm
        have hL2 : leftPart y₂.1.1 = leftPart x.1.1 :=
          (Finset.eq_of_subset_of_card_le hyL hc2.le).symm
        refine Subtype.ext (Subtype.ext (Finset.ext fun z ↦ ?_))
        rcases z with i | j
        · rw [← mem_leftPart, ← mem_leftPart, hL1, hL2]
        · rw [← mem_rightPart, ← mem_rightPart, heq]
      · rw [Finset.mem_filter] at hB'
        let S' : Finset (Fin p ⊕ Fin q) :=
          (leftPart x.1.1).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          B'.map ⟨Sum.inr, Sum.inr_injective⟩
        have hL_S' : leftPart S' = leftPart x.1.1 := by ext i; simp [S']
        have hR_S' : rightPart S' = B' := by ext j; simp [S']
        have hrem_S' : remCount p S' = a := by rw [remCount_def, hL_S']; exact x.2.1
        have hadd_S' : addCount S' = b + 1 := by rw [addCount_def, hR_S']; exact hB'.2.1
        have hmem_S' : P (remCount p S', addCount S') := by rw [hrem_S', hadd_S']; exact hP₂
        refine ⟨⟨⟨S', hmem_S'⟩, hrem_S', hadd_S'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          subset_iff_leftPart_rightPart.mpr ⟨hL_S'.symm.subset, hR_S' ▸ hB'.2.2⟩⟩, hR_S'⟩
    rw [show ((Finset.univ.filter fun y :
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b + 1} ↦
        x.1.1 ⊆ y.1.1).card : ℚ) = (q - b : ℕ) from by exact_mod_cast hcnt]
    dsimp only [denom]
    field_simp [hpa_pos.ne', hqb_pos.ne', hqb_sub.ne']
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter fun x :
        {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b} ↦
        x.1.1 ⊆ y.1.1).card = b + 1 := by
      refine (Finset.card_bij (fun x _ ↦ rightPart x.1.1) (fun x hx ↦ ?_)
        (fun x₁ h₁ x₂ h₂ heq ↦ ?_) (fun B hB ↦ ?_)).trans
        (card_filter_subset_pred b y.2.2)
      · rw [Finset.mem_filter] at hx; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, x.2.2, (subset_iff_leftPart_rightPart.mp hx.2).2⟩
      · rw [Finset.mem_filter] at h₁ h₂
        have hxL := (subset_iff_leftPart_rightPart.mp h₁.2).1
        have hyL := (subset_iff_leftPart_rightPart.mp h₂.2).1
        have hc1 : (leftPart y.1.1).card = (leftPart x₁.1.1).card := by
          have := leftPart_card_le x₁.1.1; have := leftPart_card_le y.1.1
          have := x₁.2.1; have := y.2.1; simp only [remCount_def] at *; omega
        have hc2 : (leftPart y.1.1).card = (leftPart x₂.1.1).card := by
          have := leftPart_card_le x₂.1.1; have := leftPart_card_le y.1.1
          have := x₂.2.1; have := y.2.1; simp only [remCount_def] at *; omega
        have hL1 : leftPart x₁.1.1 = leftPart y.1.1 :=
          Finset.eq_of_subset_of_card_le hxL hc1.le
        have hL2 : leftPart x₂.1.1 = leftPart y.1.1 :=
          Finset.eq_of_subset_of_card_le hyL hc2.le
        refine Subtype.ext (Subtype.ext (Finset.ext fun z ↦ ?_))
        rcases z with i | j
        · rw [← mem_leftPart, ← mem_leftPart, hL1, hL2]
        · rw [← mem_rightPart, ← mem_rightPart, heq]
      · rw [Finset.mem_filter] at hB
        let S' : Finset (Fin p ⊕ Fin q) :=
          (leftPart y.1.1).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          B.map ⟨Sum.inr, Sum.inr_injective⟩
        have hL_S' : leftPart S' = leftPart y.1.1 := by ext i; simp [S']
        have hR_S' : rightPart S' = B := by ext j; simp [S']
        have hrem_S' : remCount p S' = a := by rw [remCount_def, hL_S']; exact y.2.1
        have hadd_S' : addCount S' = b := by rw [addCount_def, hR_S']; exact hB.2.1
        have hmem_S' : P (remCount p S', addCount S') := by rw [hrem_S', hadd_S']; exact hP₁
        refine ⟨⟨⟨S', hmem_S'⟩, hrem_S', hadd_S'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          subset_iff_leftPart_rightPart.mpr ⟨hL_S'.subset, hR_S' ▸ hB.2.2⟩⟩, hR_S'⟩
    have hbinom : (q.choose b : ℚ) * (q - b : ℕ) = q.choose (b + 1) * (b + 1 : ℕ) := by
      exact_mod_cast (Nat.choose_succ_right_eq q b).symm
    rw [show ((Finset.univ.filter fun x :
        {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b} ↦
        x.1.1 ⊆ y.1.1).card : ℚ) = (b + 1 : ℕ) from by exact_mod_cast hcnt]
    dsimp only [denom]; rw [hbinom]
    have hqb1_ne : (q.choose (b + 1) : ℚ) ≠ 0 := by exact_mod_cast hqb1_pos.ne'
    field_simp [hpa_pos.ne', hqb1_ne]

private lemma exists_rat_coupling_left {p q a b : ℕ} {P : ℕ × ℕ → Prop} (hap : a < p)
    (hbq : b ≤ q) (hP₁ : P (a + 1, b)) (hP₂ : P (a, b)) :
    ∃ f : {S : BlockSubposet p q P // remCount p S.1 = a + 1 ∧ addCount S.1 = b} →
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b} → ℚ,
      TauCeti.IsEdgeSupportedCoupling (fun x y ↦ x.1 < y.1)
        (fun _ ↦ (1 : ℚ) / (p.choose (a + 1) * q.choose b))
        (fun _ ↦ (1 : ℚ) / (p.choose a * q.choose b)) f := by
  classical
  let denom : ℚ := (p.choose (a + 1) : ℚ) * (a + 1 : ℕ) * q.choose b
  have hpa_pos : 0 < p.choose a := Nat.choose_pos (by omega)
  have hpa1_pos : 0 < p.choose (a + 1) := Nat.choose_pos (by omega)
  have hqb_pos : 0 < q.choose b := Nat.choose_pos hbq
  have hp_sub : 0 < p - a := by omega
  refine ⟨fun x y ↦ if x.1.1 ⊆ y.1.1 then 1 / denom else 0, ?_⟩
  rw [TauCeti.isEdgeSupportedCoupling_iff]
  refine ⟨fun x y ↦ ?_, fun x y hnot ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only [denom]; split_ifs <;> [exact div_nonneg zero_le_one (by positivity); exact le_rfl]
  · have hnsub : ¬ x.1.1 ⊆ y.1.1 := fun hsub ↦ hnot (lt_of_le_of_ne hsub fun heq ↦ by
      have h1 := congrArg (fun S : BlockSubposet p q P ↦ remCount p S.1) heq
      rw [x.2.1, y.2.1] at h1; omega)
    simp [hnsub]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hxL : (leftPart x.1.1).card = p - (a + 1) := by
      have := leftPart_card_le x.1.1; have := x.2.1; rw [remCount_def] at *; omega
    have hcnt : (Finset.univ.filter fun y :
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b} ↦
        x.1.1 ⊆ y.1.1).card = a + 1 := by
      have hc := card_filter_subset_succ (p - (a + 1)) hxL
      rw [Fintype.card_fin] at hc
      have h1 : p - (p - (a + 1)) = a + 1 := by omega
      have h2 : p - (a + 1) + 1 = p - a := by omega
      have hc' : (Finset.univ.filter fun A' : Finset (Fin p) ↦
          A'.card = p - a ∧ leftPart x.1.1 ⊆ A').card = a + 1 := by
        rw [← h2, hc, h1]
      refine (Finset.card_bij (fun y _ ↦ leftPart y.1.1) (fun y hy ↦ ?_)
        (fun y₁ h₁ y₂ h₂ heq ↦ ?_) (fun A' hA' ↦ ?_)).trans hc'
      · rw [Finset.mem_filter] at hy; rw [Finset.mem_filter]
        have hyL : (leftPart y.1.1).card = p - a := by
          have := leftPart_card_le y.1.1; have := y.2.1; rw [remCount_def] at *; omega
        exact ⟨Finset.mem_univ _, hyL, (subset_iff_leftPart_rightPart.mp hy.2).1⟩
      · rw [Finset.mem_filter] at h₁ h₂
        have hxR := (subset_iff_leftPart_rightPart.mp h₁.2).2
        have hyR := (subset_iff_leftPart_rightPart.mp h₂.2).2
        have hR1 : rightPart y₁.1.1 = rightPart x.1.1 :=
          (Finset.eq_of_subset_of_card_le hxR (by
            have a1 := y₁.2.2; have a2 := x.2.2; simp only [addCount_def] at *; omega)).symm
        have hR2 : rightPart y₂.1.1 = rightPart x.1.1 :=
          (Finset.eq_of_subset_of_card_le hyR (by
            have a1 := y₂.2.2; have a2 := x.2.2; simp only [addCount_def] at *; omega)).symm
        refine Subtype.ext (Subtype.ext (Finset.ext fun z ↦ ?_))
        rcases z with i | j
        · rw [← mem_leftPart, ← mem_leftPart, heq]
        · rw [← mem_rightPart, ← mem_rightPart, hR1, hR2]
      · rw [Finset.mem_filter] at hA'
        let S' : Finset (Fin p ⊕ Fin q) :=
          A'.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (rightPart x.1.1).map ⟨Sum.inr, Sum.inr_injective⟩
        have hL_S' : leftPart S' = A' := by ext i; simp [S']
        have hR_S' : rightPart S' = rightPart x.1.1 := by ext j; simp [S']
        have hrem_S' : remCount p S' = a := by rw [remCount_def, hL_S', hA'.2.1]; omega
        have hadd_S' : addCount S' = b := by rw [addCount_def, hR_S']; exact x.2.2
        have hmem_S' : P (remCount p S', addCount S') := by rw [hrem_S', hadd_S']; exact hP₂
        refine ⟨⟨⟨S', hmem_S'⟩, hrem_S', hadd_S'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          subset_iff_leftPart_rightPart.mpr ⟨hL_S' ▸ hA'.2.2, hR_S'.symm.subset⟩⟩, hL_S'⟩
    rw [show ((Finset.univ.filter fun y :
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b} ↦
        x.1.1 ⊆ y.1.1).card : ℚ) = (a + 1 : ℕ) from by exact_mod_cast hcnt]
    dsimp only [denom]
    field_simp [hpa1_pos.ne', hqb_pos.ne']
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hyL : (leftPart y.1.1).card = p - a := by
      have := leftPart_card_le y.1.1; have := y.2.1; rw [remCount_def] at *; omega
    have hcnt : (Finset.univ.filter fun x :
        {S : BlockSubposet p q P // remCount p S.1 = a + 1 ∧ addCount S.1 = b} ↦
        x.1.1 ⊆ y.1.1).card = p - a := by
      have hyL' : (leftPart y.1.1).card = p - (a + 1) + 1 := by rw [hyL]; omega
      have hc := card_filter_subset_pred (p - (a + 1)) hyL'
      refine (Finset.card_bij (fun x _ ↦ leftPart x.1.1) (fun x hx ↦ ?_)
        (fun x₁ h₁ x₂ h₂ heq ↦ ?_) (fun A hA ↦ ?_)).trans (hc.trans (hyL'.symm.trans hyL))
      · rw [Finset.mem_filter] at hx; rw [Finset.mem_filter]
        have hxL : (leftPart x.1.1).card = p - (a + 1) := by
          have := leftPart_card_le x.1.1; have := x.2.1; rw [remCount_def] at *; omega
        exact ⟨Finset.mem_univ _, hxL, (subset_iff_leftPart_rightPart.mp hx.2).1⟩
      · rw [Finset.mem_filter] at h₁ h₂
        have hxR := (subset_iff_leftPart_rightPart.mp h₁.2).2
        have hyR := (subset_iff_leftPart_rightPart.mp h₂.2).2
        have hR1 : rightPart x₁.1.1 = rightPart y.1.1 :=
          Finset.eq_of_subset_of_card_le hxR (by
            have a1 := x₁.2.2; have a2 := y.2.2; simp only [addCount_def] at *; omega)
        have hR2 : rightPart x₂.1.1 = rightPart y.1.1 :=
          Finset.eq_of_subset_of_card_le hyR (by
            have a1 := x₂.2.2; have a2 := y.2.2; simp only [addCount_def] at *; omega)
        refine Subtype.ext (Subtype.ext (Finset.ext fun z ↦ ?_))
        rcases z with i | j
        · rw [← mem_leftPart, ← mem_leftPart, heq]
        · rw [← mem_rightPart, ← mem_rightPart, hR1, hR2]
      · rw [Finset.mem_filter] at hA
        let S' : Finset (Fin p ⊕ Fin q) :=
          A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (rightPart y.1.1).map ⟨Sum.inr, Sum.inr_injective⟩
        have hL_S' : leftPart S' = A := by ext i; simp [S']
        have hR_S' : rightPart S' = rightPart y.1.1 := by ext j; simp [S']
        have hrem_S' : remCount p S' = a + 1 := by rw [remCount_def, hL_S', hA.2.1]; omega
        have hadd_S' : addCount S' = b := by rw [addCount_def, hR_S']; exact y.2.2
        have hmem_S' : P (remCount p S', addCount S') := by rw [hrem_S', hadd_S']; exact hP₁
        refine ⟨⟨⟨S', hmem_S'⟩, hrem_S', hadd_S'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          subset_iff_leftPart_rightPart.mpr ⟨hL_S' ▸ hA.2.2, hR_S'.subset⟩⟩, hL_S'⟩
    have hbinom : (p.choose (a + 1) : ℚ) * (a + 1 : ℕ) = p.choose a * (p - a : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq p a
    rw [show ((Finset.univ.filter fun x :
        {S : BlockSubposet p q P // remCount p S.1 = a + 1 ∧ addCount S.1 = b} ↦
        x.1.1 ⊆ y.1.1).card : ℚ) = (p - a : ℕ) from by exact_mod_cast hcnt]
    dsimp only [denom]; rw [hbinom]
    have hsub_ne : ((p - a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp_sub.ne'
    field_simp [hpa_pos.ne', hqb_pos.ne', hsub_ne]

private lemma sum_block_slice {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (h0 : P (0, 0)) {m a b : ℕ}
    (hm_eq : (b : ℤ) - a = (m : ℤ) - maxRemInit p P)
    (f : {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b} → ℚ) :
    ∑ u : {u : BlockSubposet p q P // posetRank u = m},
      (if h : remCount p u.1.1 = a ∧ addCount u.1.1 = b then f ⟨u.1, h⟩ else 0) =
      ∑ x : {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b}, f x := by
  classical
  let φ : {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b} →
      {u : BlockSubposet p q P // posetRank u = m} :=
    fun S ↦ ⟨S.1, by
      rw [blockSubposet_posetRank hP h0]
      have h1 := card_eq_sub_remCount_add_addCount S.1.1
      have h2 := remCount_le S.1.1
      have h3 := remCount_le_maxRemInit hP S.1
      have h4 := maxRemInit_le p P
      rw [S.2.1, S.2.2] at h1; omega⟩
  have hφ_inj : Function.Injective φ := fun S₁ S₂ h ↦
    Subtype.ext (congrArg
      (Subtype.val : {u : BlockSubposet p q P // posetRank u = m} → BlockSubposet p q P) h)
  have hsub : ∑ u : {u : BlockSubposet p q P // posetRank u = m},
      (if h : remCount p u.1.1 = a ∧ addCount u.1.1 = b then f ⟨u.1, h⟩ else 0) =
      ∑ u ∈ Finset.univ.image φ,
        (if h : remCount p u.1.1 = a ∧ addCount u.1.1 = b then f ⟨u.1, h⟩ else 0) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hunot ↦ ?_
    split_ifs with h
    · exfalso; apply hunot; rw [Finset.mem_image]; exact ⟨⟨u.1, h⟩, Finset.mem_univ _, rfl⟩
    · rfl
  rw [hsub, Finset.sum_image (fun a₁ _ a₂ _ h ↦ hφ_inj h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcond : remCount p (φ x).1.1 = a ∧ addCount (φ x).1.1 = b := x.2
  rw [dite_eq_left_of_eq_true (eq_true hcond)]

private lemma cR_block_congr {p q : ℕ} {P : ℕ × ℕ → Prop}
    (f : (a b : ℕ) → {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b} →
      {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b + 1} → ℚ)
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (S T : BlockSubposet p q P)
    (hS₁ : remCount p S.1 = a₁ ∧ addCount S.1 = b₁)
    (hT₁ : remCount p T.1 = a₁ ∧ addCount T.1 = b₁ + 1)
    (hS₂ : remCount p S.1 = a₂ ∧ addCount S.1 = b₂)
    (hT₂ : remCount p T.1 = a₂ ∧ addCount T.1 = b₂ + 1) :
    f a₁ b₁ ⟨S, hS₁⟩ ⟨T, hT₁⟩ = f a₂ b₂ ⟨S, hS₂⟩ ⟨T, hT₂⟩ := by
  subst ha hb; rfl

private lemma cL_block_congr {p q : ℕ} {P : ℕ × ℕ → Prop}
    (f : (a b : ℕ) → {S : BlockSubposet p q P // remCount p S.1 = a + 1 ∧ addCount S.1 = b} →
      {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b} → ℚ)
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (S T : BlockSubposet p q P)
    (hS₁ : remCount p S.1 = a₁ + 1 ∧ addCount S.1 = b₁)
    (hT₁ : remCount p T.1 = a₁ ∧ addCount T.1 = b₁)
    (hS₂ : remCount p S.1 = a₂ + 1 ∧ addCount S.1 = b₂)
    (hT₂ : remCount p T.1 = a₂ ∧ addCount T.1 = b₂) :
    f a₁ b₁ ⟨S, hS₁⟩ ⟨T, hT₁⟩ = f a₂ b₂ ⟨S, hS₂⟩ ⟨T, hT₂⟩ := by
  subst ha hb; rfl

private lemma g_col_split_q {h : ℕ} (g : Fin (h + 1) → Fin (h + 1) → ℚ)
    (hsupp : ∀ k k', ¬ (k'.1 = k.1 ∨ k'.1 = k.1 + 1) → g k k' = 0) (k' : ℕ) (hk' : k' ≤ h) :
    g ⟨k', Nat.lt_succ_of_le hk'⟩ ⟨k', Nat.lt_succ_of_le hk'⟩ +
      (if hpos : 0 < k' then g ⟨k' - 1, by omega⟩ ⟨k', Nat.lt_succ_of_le hk'⟩ else 0) =
      ∑ k : Fin (h + 1), g k ⟨k', Nat.lt_succ_of_le hk'⟩ := by
  let k₁ : Fin (h + 1) := ⟨k', Nat.lt_succ_of_le hk'⟩
  by_cases hpos : 0 < k'
  · simp only [hpos, ↓reduceDIte]
    let k₀ : Fin (h + 1) := ⟨k' - 1, by omega⟩
    have hne : k₁ ≠ k₀ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k₀, k₁] at this; omega
    rw [← Finset.sum_subset (s₁ := {k₁, k₀}) (Finset.subset_univ _), Finset.sum_pair hne]
    intro k _ hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hsupp k k₁ fun hrel ↦ hrel.elim (fun heq ↦ hk.1 (Fin.ext heq.symm))
      (fun heq ↦ hk.2 (Fin.ext (by dsimp [k₀, k₁] at heq ⊢; omega)))
  · simp only [hpos, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single k₁]
    · intro k _ hk; exact hsupp k k₁ fun hrel ↦ hrel.elim (fun heq ↦ hk (Fin.ext heq.symm))
        (fun heq ↦ by dsimp [k₁] at heq; omega)
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma g_row_split_q {h : ℕ} (g : Fin (h + 1) → Fin (h + 1) → ℚ)
    (hsupp : ∀ k k', ¬ (k'.1 = k.1 ∨ k'.1 = k.1 + 1) → g k k' = 0) (k : ℕ) (hk : k ≤ h) :
    g ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k, Nat.lt_succ_of_le hk⟩ +
      (if hlt : k < h then g ⟨k, Nat.lt_succ_of_le hk⟩ ⟨k + 1, Nat.lt_succ_of_le hlt⟩ else 0) =
      ∑ k' : Fin (h + 1), g ⟨k, Nat.lt_succ_of_le hk⟩ k' := by
  let k₀ : Fin (h + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  by_cases hlt : k < h
  · simp only [hlt, ↓reduceDIte]
    let k₁ : Fin (h + 1) := ⟨k + 1, Nat.lt_succ_of_le hlt⟩
    have hne : k₀ ≠ k₁ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k₀, k₁] at this; omega
    rw [← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _), Finset.sum_pair hne]
    intro k' _ hk'; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    exact hsupp k₀ k' fun hrel ↦ hrel.elim (fun heq ↦ hk'.1 (Fin.ext heq))
      (fun heq ↦ hk'.2 (Fin.ext (by dsimp [k₀, k₁]; exact heq)))
  · simp only [hlt, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single k₀]
    · intro k' _ hk'; exact hsupp k₀ k' fun hrel ↦ hrel.elim (fun heq ↦ hk' (Fin.ext heq))
        (fun heq ↦ by have := k'.2; dsimp [k₀] at heq; omega)
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- **General block LYM theorem**: any `BlockSubposet p q P` defined by a downward-closed block
predicate `P` is a LYM poset. -/
theorem blockSubposet_isLYMPoset {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P) :
    IsLYMPoset (BlockSubposet p q P) := by
  classical
  by_cases h0 : P (0, 0)
  · refine isLYMPoset_of_twoLayerLYM (hasTwoLayerLYM_of_couplings fun m hne₀ hne₁ ↦ ?_)
    have hm₀ : 0 < layerSize (BlockSubposet p q P) m := layerSize_pos_iff_nonempty.mpr hne₀
    have hm₁ : 0 < layerSize (BlockSubposet p q P) (m + 1) := layerSize_pos_iff_nonempty.mpr hne₁
    let d : ℤ := (m : ℤ) - maxRemInit p P
    obtain ⟨g, hg⟩ := exists_blockSubposet_block_coupling hP h0 m hm₀ hm₁
    let cR : (a b : ℕ) →
        {S : BlockSubposet p q P // remCount p S.1 = a ∧ addCount S.1 = b} →
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b + 1} → ℚ :=
      fun a b x y ↦
        if h : a ≤ p ∧ b < q ∧ P (a, b) ∧ P (a, b + 1) then
          (exists_rat_coupling_right h.1 h.2.1 h.2.2.1 h.2.2.2).choose x y
        else 0
    let cL : (a b : ℕ) →
        {S : BlockSubposet p q P // remCount p S.1 = a + 1 ∧ addCount S.1 = b} →
        {T : BlockSubposet p q P // remCount p T.1 = a ∧ addCount T.1 = b} → ℚ :=
      fun a b x y ↦
        if h : a < p ∧ b ≤ q ∧ P (a + 1, b) ∧ P (a, b) then
          (exists_rat_coupling_left h.1 h.2.1 h.2.2.1 h.2.2.2).choose x y
        else 0
    have hcR : ∀ a b (hap : a ≤ p) (hbq : b < q) (h1 : P (a, b)) (h2 : P (a, b + 1)),
        TauCeti.IsEdgeSupportedCoupling (fun x y ↦ x.1 < y.1)
          (fun _ ↦ (1 : ℚ) / (p.choose a * q.choose b))
          (fun _ ↦ (1 : ℚ) / (p.choose a * q.choose (b + 1))) (cR a b) := by
      intro a b hap hbq h1 h2
      have hcond : a ≤ p ∧ b < q ∧ P (a, b) ∧ P (a, b + 1) := ⟨hap, hbq, h1, h2⟩
      have hspec := (exists_rat_coupling_right (p := p) (q := q) (P := P) hap hbq h1 h2).choose_spec
      convert hspec using 1; funext x y; simp [cR, hcond]
    have hcL : ∀ a b (hap : a < p) (hbq : b ≤ q) (h1 : P (a + 1, b)) (h2 : P (a, b)),
        TauCeti.IsEdgeSupportedCoupling (fun x y ↦ x.1 < y.1)
          (fun _ ↦ (1 : ℚ) / (p.choose (a + 1) * q.choose b))
          (fun _ ↦ (1 : ℚ) / (p.choose a * q.choose b)) (cL a b) := by
      intro a b hap hbq h1 h2
      have hcond : a < p ∧ b ≤ q ∧ P (a + 1, b) ∧ P (a, b) := ⟨hap, hbq, h1, h2⟩
      have hspec := (exists_rat_coupling_left (p := p) (q := q) (P := P) hap hbq h1 h2).choose_spec
      convert hspec using 1; funext x y; simp [cL, hcond]
    let idx₀ : BlockSubposet p q P → Fin (q + 2) :=
      fun S ↦ ⟨q - addCount S.1, by have := addCount_le S.1; omega⟩
    let idx₁ : BlockSubposet p q P → Fin (q + 2) :=
      fun T ↦ ⟨q + 1 - addCount T.1, by have := addCount_le T.1; omega⟩
    let F_R : {u : BlockSubposet p q P // posetRank u = m} →
        {v : BlockSubposet p q P // posetRank v = m + 1} → ℚ :=
      fun u v ↦
        if h : remCount p v.1.1 = remCount p u.1.1 ∧ addCount v.1.1 = addCount u.1.1 + 1 then
          g (idx₀ u.1) (idx₁ v.1) *
            cR (remCount p u.1.1) (addCount u.1.1) ⟨u.1, rfl, rfl⟩ ⟨v.1, h.1, h.2⟩
        else 0
    let F_L : {u : BlockSubposet p q P // posetRank u = m} →
        {v : BlockSubposet p q P // posetRank v = m + 1} → ℚ :=
      fun u v ↦
        if h : remCount p u.1.1 = remCount p v.1.1 + 1 ∧ addCount u.1.1 = addCount v.1.1 then
          g (idx₀ u.1) (idx₁ v.1) *
            cL (remCount p v.1.1) (addCount v.1.1) ⟨u.1, h.1, h.2⟩ ⟨v.1, rfl, rfl⟩
        else 0
    have hF_R_nn : ∀ u v, 0 ≤ F_R u v := fun u v ↦ by
      dsimp only [F_R]; split_ifs with h
      · have hap : remCount p u.1.1 ≤ p := remCount_le u.1.1
        have hbq : addCount u.1.1 < q := by have := addCount_le v.1.1; omega
        exact mul_nonneg (hg.nonneg _ _)
          ((hcR _ _ hap hbq u.1.2 (h.1 ▸ h.2 ▸ v.1.2)).nonneg _ _)
      · exact le_rfl
    have hF_L_nn : ∀ u v, 0 ≤ F_L u v := fun u v ↦ by
      dsimp only [F_L]; split_ifs with h
      · have hap : remCount p v.1.1 < p := by have := remCount_le u.1.1; omega
        have hbq : addCount v.1.1 ≤ q := addCount_le v.1.1
        exact mul_nonneg (hg.nonneg _ _)
          ((hcL _ _ hap hbq (h.1 ▸ h.2 ▸ u.1.2) v.1.2).nonneg _ _)
      · exact le_rfl
    refine ⟨fun u v ↦ F_R u v + F_L u v, fun u v ↦ add_nonneg (hF_R_nn u v) (hF_L_nn u v),
      fun u v hnot ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · have hR0 : F_R u v = 0 := by
        dsimp only [F_R]; split_ifs with h
        · have hap : remCount p u.1.1 ≤ p := remCount_le u.1.1
          have hbq : addCount u.1.1 < q := by have := addCount_le v.1.1; omega
          rw [(hcR _ _ hap hbq u.1.2 (h.1 ▸ h.2 ▸ v.1.2)).eq_zero_of_not_rel hnot, mul_zero]
        · rfl
      have hL0 : F_L u v = 0 := by
        dsimp only [F_L]; split_ifs with h
        · have hap : remCount p v.1.1 < p := by have := remCount_le u.1.1; omega
          have hbq : addCount v.1.1 ≤ q := addCount_le v.1.1
          rw [(hcL _ _ hap hbq (h.1 ▸ h.2 ▸ u.1.2) v.1.2).eq_zero_of_not_rel hnot, mul_zero]
        · rfl
      dsimp only; rw [hR0, hL0, add_zero]
    · obtain ⟨S, hu⟩ := u
      have hu_rk := blockSubposet_posetRank hP h0 S; rw [hu] at hu_rk
      have hS_rem := remCount_le S.1; have hS_add := addCount_le S.1
      have hS_card := card_eq_sub_remCount_add_addCount S.1
      have hS_min := sub_maxRemInit_le_card hP S
      have hmax := maxRemInit_le p P
      have hrem_max := remCount_le_maxRemInit hP S
      have had_rk : (addCount S.1 : ℤ) - remCount p S.1 = d := by
        dsimp only [d]; rw [hu_rk, hS_card]; omega
      have hpa_pos : (0 : ℚ) < p.choose (remCount p S.1) := by
        exact_mod_cast Nat.choose_pos hS_rem
      have hqb_pos : (0 : ℚ) < q.choose (addCount S.1) := by
        exact_mod_cast Nat.choose_pos hS_add
      have hrowR : ∑ v : {v : BlockSubposet p q P // posetRank v = m + 1}, F_R ⟨S, hu⟩ v =
          if addCount S.1 < q ∧ P (remCount p S.1, addCount S.1 + 1) then
            g (idx₀ S) (idx₀ S) / (p.choose (remCount p S.1) * q.choose (addCount S.1)) else 0 := by
        by_cases hcond : addCount S.1 < q ∧ P (remCount p S.1, addCount S.1 + 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
          have hslice := sum_block_slice (p := p) (q := q) (P := P) hP h0
            (m := m + 1) (a := remCount p S.1) (b := addCount S.1 + 1) (by dsimp [d] at *; omega)
            (fun y ↦ g (idx₀ S) (idx₀ S) * cR (remCount p S.1) (addCount S.1) ⟨S, rfl, rfl⟩ y)
          have heq : ∑ v : {v : BlockSubposet p q P // posetRank v = m + 1}, F_R ⟨S, hu⟩ v =
              ∑ v : {v : BlockSubposet p q P // posetRank v = m + 1},
                if h : remCount p v.1.1 = remCount p S.1 ∧ addCount v.1.1 = addCount S.1 + 1 then
                  g (idx₀ S) (idx₀ S) * cR (remCount p S.1) (addCount S.1) ⟨S, rfl, rfl⟩ ⟨v.1, h⟩
                else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only [F_R]
            split_ifs with h
            · have hidx_eq : idx₁ v.1 = idx₀ S := Fin.ext (by
                change q + 1 - addCount v.1.1 = q - addCount S.1
                have := addCount_le v.1.1; omega)
              rw [hidx_eq]
            · rfl
          rw [heq, hslice, ← Finset.mul_sum,
            (hcR _ _ hS_rem hcond.1 S.2 hcond.2).sum_right ⟨S, rfl, rfl⟩, mul_one_div]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
          refine Finset.sum_eq_zero fun v _ ↦ ?_; dsimp only [F_R]; split_ifs with h
          · exfalso; apply hcond; refine ⟨by have := addCount_le v.1.1; omega, ?_⟩
            have hmem := v.1.2; rw [h.1, h.2] at hmem; exact hmem
          · rfl
      have hrowL : ∑ v : {v : BlockSubposet p q P // posetRank v = m + 1}, F_L ⟨S, hu⟩ v =
          if 0 < remCount p S.1 then
            g (idx₀ S) ⟨(idx₀ S).1 + 1, by change q - addCount S.1 + 1 < q + 2; omega⟩ /
              (p.choose (remCount p S.1) * q.choose (addCount S.1)) else 0 := by
        by_cases ha_pos : 0 < remCount p S.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ha_pos).elim]
          let k₁ : Fin (q + 2) := ⟨(idx₀ S).1 + 1, by change q - addCount S.1 + 1 < q + 2; omega⟩
          have hP_prev : P (remCount p S.1 - 1, addCount S.1) := hP (Nat.sub_le _ _) le_rfl S.2
          have hslice := sum_block_slice (p := p) (q := q) (P := P) hP h0
            (m := m + 1) (a := remCount p S.1 - 1) (b := addCount S.1) (by dsimp [d] at *; omega)
            (fun y ↦ g (idx₀ S) k₁ *
              cL (remCount p S.1 - 1) (addCount S.1) ⟨S, by omega, rfl⟩ y)
          have heq : ∑ v : {v : BlockSubposet p q P // posetRank v = m + 1}, F_L ⟨S, hu⟩ v =
              ∑ v : {v : BlockSubposet p q P // posetRank v = m + 1},
                if h : remCount p v.1.1 = remCount p S.1 - 1 ∧ addCount v.1.1 = addCount S.1 then
                  g (idx₀ S) k₁ *
                    cL (remCount p S.1 - 1) (addCount S.1) ⟨S, by omega, rfl⟩ ⟨v.1, h⟩
                else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only [F_L]
            by_cases h1 : remCount p S.1 = remCount p v.1.1 + 1 ∧ addCount S.1 = addCount v.1.1
            · have h2 : remCount p v.1.1 = remCount p S.1 - 1 ∧
                  addCount v.1.1 = addCount S.1 := ⟨by omega, h1.2.symm⟩
              have hidx_v : idx₁ v.1 = k₁ := Fin.ext (by
                change q + 1 - addCount v.1.1 = q - addCount S.1 + 1
                have := addCount_le v.1.1; omega)
              rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
                hidx_v]
              congr 1
              exact cL_block_congr cL h2.1 h2.2 S v.1 h1 ⟨rfl, rfl⟩ ⟨by omega, rfl⟩ h2
            · have h2 : ¬ (remCount p v.1.1 = remCount p S.1 - 1 ∧
                  addCount v.1.1 = addCount S.1) := fun ⟨a, b⟩ ↦ h1 ⟨by omega, b.symm⟩
              rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
          rw [heq, hslice, ← Finset.mul_sum,
            (hcL (remCount p S.1 - 1) (addCount S.1) (by omega) hS_add
              (by simpa [Nat.sub_add_cancel ha_pos] using S.2) hP_prev).sum_right
              ⟨S, by omega, rfl⟩,
            show remCount p S.1 - 1 + 1 = remCount p S.1 by omega, mul_one_div]
        · rw [ite_eq_right_iff.mpr fun h ↦ (ha_pos h).elim]
          refine Finset.sum_eq_zero fun v _ ↦ ?_; dsimp only [F_L]; split_ifs with h
          · omega
          · rfl
      have hg_row := g_row_split_q g (fun _ _ h ↦ hg.eq_zero_of_not_rel h) (idx₀ S).1
        (Nat.lt_succ_iff.mp (idx₀ S).2)
      rw [hg.sum_right (idx₀ S)] at hg_row
      have hidx_rem : (q : ℤ) - (idx₀ S).1 - ((m : ℤ) - maxRemInit p P) = remCount p S.1 := by
        change (q : ℤ) - ((q - addCount S.1 : ℕ) : ℤ) - d = remCount p S.1; omega
      have hidx_add : (q : ℤ) - (idx₀ S).1 = addCount S.1 := by
        change (q : ℤ) - ((q - addCount S.1 : ℕ) : ℤ) = addCount S.1; omega
      rw [hidx_rem, hidx_add, zBlock_natCast, card_bBlock,
        ite_eq_left_iff.mpr (fun h ↦ (h S.2).elim)] at hg_row
      push_cast at hg_row; rw [Fin.eta] at hg_row
      have hR_missing : ¬ (addCount S.1 < q ∧ P (remCount p S.1, addCount S.1 + 1)) →
          g (idx₀ S) (idx₀ S) = 0 := by
        intro hnot
        have hcol0 : ∑ k : Fin (q + 2), g k (idx₀ S) = 0 := by
          rw [hg.sum_left (idx₀ S)]
          have hz : zBlock p q P ((q : ℤ) - (idx₀ S).1 - ((m : ℤ) - maxRemInit p P))
              ((q : ℤ) - (idx₀ S).1 + 1) = 0 := by
            by_cases hq_lt : addCount S.1 < q
            · have hnP : ¬ P (remCount p S.1, addCount S.1 + 1) := fun h ↦ hnot ⟨hq_lt, h⟩
              rw [show (q : ℤ) - (idx₀ S).1 - ((m : ℤ) - maxRemInit p P) = (remCount p S.1 : ℤ)
                by change (q : ℤ) - ((q - addCount S.1 : ℕ) : ℤ) - d = remCount p S.1; omega,
                show (q : ℤ) - (idx₀ S).1 + 1 = ((addCount S.1 + 1 : ℕ) : ℤ)
                by change (q : ℤ) - ((q - addCount S.1 : ℕ) : ℤ) + 1 = _; omega,
                zBlock_natCast, card_bBlock, ite_eq_right_iff.mpr fun h ↦ (hnP h).elim,
                Nat.cast_zero]
            · exact zBlock_of_gt_right (by
                change q < (q : ℤ) - ((q - addCount S.1 : ℕ) : ℤ) + 1; omega)
          rw [hz, zero_div]
        exact le_antisymm (le_trans (Finset.single_le_sum (fun k _ ↦ hg.nonneg k (idx₀ S))
          (Finset.mem_univ _)) hcol0.le) (hg.nonneg _ _)
      have hL_missing : ¬ 0 < remCount p S.1 →
          (if hlt : (idx₀ S).1 < q + 1 then
            g (idx₀ S) ⟨(idx₀ S).1 + 1, Nat.lt_succ_of_le hlt⟩ else 0) = 0 := by
        intro hnot
        split_ifs with hlt
        · have hcol0 : ∑ k : Fin (q + 2), g k ⟨(idx₀ S).1 + 1, Nat.lt_succ_of_le hlt⟩ = 0 := by
            rw [hg.sum_left ⟨(idx₀ S).1 + 1, Nat.lt_succ_of_le hlt⟩]
            have hrem0 : remCount p S.1 = 0 := by omega
            have hneg : (q : ℤ) - ((idx₀ S).1 + 1 : ℕ) - ((m : ℤ) - maxRemInit p P) < 0 := by
              change (q : ℤ) - (((q - addCount S.1) + 1 : ℕ) : ℤ) - d < 0; omega
            rw [zBlock_of_neg_left hneg, zero_div]
          exact le_antisymm (le_trans (Finset.single_le_sum (fun k _ ↦ hg.nonneg k _)
            (Finset.mem_univ _)) hcol0.le) (hg.nonneg _ _)
        · rfl
      have hcomb : (if addCount S.1 < q ∧ P (remCount p S.1, addCount S.1 + 1) then
            g (idx₀ S) (idx₀ S) else 0) +
          (if 0 < remCount p S.1 then
            g (idx₀ S) ⟨(idx₀ S).1 + 1, by change q - addCount S.1 + 1 < q + 2; omega⟩ else 0) =
          (p.choose (remCount p S.1) * q.choose (addCount S.1) : ℚ) /
            layerSize (BlockSubposet p q P) m := by
        have hidx_lt : (idx₀ S).1 < q + 1 := by change q - addCount S.1 < q + 1; omega
        simp only [hidx_lt, ↓reduceDIte] at hg_row hL_missing
        by_cases h1 : addCount S.1 < q ∧ P (remCount p S.1, addCount S.1 + 1) <;>
          by_cases h2 : 0 < remCount p S.1
        · simp only [h1, h2, ↓reduceIte]; exact hg_row
        · simp only [h1, h2, ↓reduceIte, add_zero]; rw [hL_missing h2] at hg_row; simpa using hg_row
        · simp only [h1, h2, ↓reduceIte, zero_add]; rw [hR_missing h1, zero_add] at hg_row
          exact hg_row
        · simp only [h1, h2, ↓reduceIte, add_zero]; rw [hR_missing h1, hL_missing h2, add_zero]
            at hg_row
          exact hg_row
      rw [Finset.sum_add_distrib, hrowR, hrowL]
      have hsum_num :
          (if addCount S.1 < q ∧ P (remCount p S.1, addCount S.1 + 1) then
            g (idx₀ S) (idx₀ S) / (p.choose (remCount p S.1) * q.choose (addCount S.1)) else 0) +
          (if 0 < remCount p S.1 then
            g (idx₀ S) ⟨(idx₀ S).1 + 1, by change q - addCount S.1 + 1 < q + 2; omega⟩ /
              (p.choose (remCount p S.1) * q.choose (addCount S.1)) else 0) =
          ((if addCount S.1 < q ∧ P (remCount p S.1, addCount S.1 + 1) then
              g (idx₀ S) (idx₀ S) else 0) +
            (if 0 < remCount p S.1 then
              g (idx₀ S) ⟨(idx₀ S).1 + 1, by change q - addCount S.1 + 1 < q + 2; omega⟩ else 0)) /
            (p.choose (remCount p S.1) * q.choose (addCount S.1)) := by
        split_ifs <;> simp [add_div]
      rw [hsum_num, hcomb]
      have hL₀_ne : (layerSize (BlockSubposet p q P) m : ℚ) ≠ 0 := by exact_mod_cast hm₀.ne'
      field_simp [hpa_pos.ne', hqb_pos.ne', hL₀_ne]
    · obtain ⟨T, hv⟩ := v
      have hv_rk := blockSubposet_posetRank hP h0 T; rw [hv] at hv_rk
      have hT_rem := remCount_le T.1; have hT_add := addCount_le T.1
      have hT_card := card_eq_sub_remCount_add_addCount T.1
      have hT_min := sub_maxRemInit_le_card hP T
      have hmax := maxRemInit_le p P
      have hrem_max := remCount_le_maxRemInit hP T
      have had_rk : (addCount T.1 : ℤ) - remCount p T.1 = d + 1 := by
        dsimp only [d]
        have hm_eq : (m : ℤ) = (T.1.card : ℤ) - (p - maxRemInit p P : ℕ) - 1 := by omega
        rw [hm_eq, hT_card]; omega
      have hpa_pos : (0 : ℚ) < p.choose (remCount p T.1) := by
        exact_mod_cast Nat.choose_pos hT_rem
      have hqb_pos : (0 : ℚ) < q.choose (addCount T.1) := by
        exact_mod_cast Nat.choose_pos hT_add
      let k₁ : Fin (q + 2) := idx₁ T
      have hk₁_le : k₁.1 ≤ q + 1 := Nat.lt_succ_iff.mp k₁.2
      have hk₁_pos : 0 < k₁.1 := by change 0 < q + 1 - addCount T.1; omega
      have hcolR : ∑ u : {u : BlockSubposet p q P // posetRank u = m}, F_R u ⟨T, hv⟩ =
          if 0 < addCount T.1 then
            g k₁ k₁ / (p.choose (remCount p T.1) * q.choose (addCount T.1)) else 0 := by
        by_cases hadd_pos : 0 < addCount T.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hadd_pos).elim]
          have hP_prev : P (remCount p T.1, addCount T.1 - 1) := hP le_rfl (Nat.sub_le _ _) T.2
          have hslice := sum_block_slice (p := p) (q := q) (P := P) hP h0
            (m := m) (a := remCount p T.1) (b := addCount T.1 - 1) (by dsimp [d] at *; omega)
            (fun x ↦ g k₁ k₁ * cR (remCount p T.1) (addCount T.1 - 1) x ⟨T, rfl, by omega⟩)
          have heq : ∑ u : {u : BlockSubposet p q P // posetRank u = m}, F_R u ⟨T, hv⟩ =
              ∑ u : {u : BlockSubposet p q P // posetRank u = m},
                if h : remCount p u.1.1 = remCount p T.1 ∧ addCount u.1.1 = addCount T.1 - 1 then
                  g k₁ k₁ * cR (remCount p T.1) (addCount T.1 - 1) ⟨u.1, h⟩ ⟨T, rfl, by omega⟩
                else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [F_R]
            by_cases h1 : remCount p T.1 = remCount p u.1.1 ∧ addCount T.1 = addCount u.1.1 + 1
            · have h2 : remCount p u.1.1 = remCount p T.1 ∧
                  addCount u.1.1 = addCount T.1 - 1 := ⟨h1.1.symm, by omega⟩
              have hidx_u : idx₀ u.1 = k₁ := Fin.ext (by
                change q - addCount u.1.1 = q + 1 - addCount T.1; omega)
              rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
                hidx_u]
              congr 1
              exact cR_block_congr cR h2.1 h2.2 u.1 T ⟨rfl, rfl⟩ h1 h2 ⟨rfl, by omega⟩
            · have h2 : ¬ (remCount p u.1.1 = remCount p T.1 ∧
                  addCount u.1.1 = addCount T.1 - 1) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, by omega⟩
              rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
          rw [heq, hslice, ← Finset.mul_sum,
            (hcR (remCount p T.1) (addCount T.1 - 1) hT_rem (by omega) hP_prev
              (by simpa [Nat.sub_add_cancel hadd_pos] using T.2)).sum_left ⟨T, rfl, by omega⟩,
            show addCount T.1 - 1 + 1 = addCount T.1 by omega, mul_one_div]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hadd_pos h).elim]
          refine Finset.sum_eq_zero fun u _ ↦ ?_; dsimp only [F_R]; split_ifs with h
          · omega
          · rfl
      have hcolL : ∑ u : {u : BlockSubposet p q P // posetRank u = m}, F_L u ⟨T, hv⟩ =
          if remCount p T.1 < p ∧ P (remCount p T.1 + 1, addCount T.1) then
            g ⟨k₁.1 - 1, by omega⟩ k₁ / (p.choose (remCount p T.1) * q.choose (addCount T.1))
          else 0 := by
        by_cases hcond : remCount p T.1 < p ∧ P (remCount p T.1 + 1, addCount T.1)
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
          let k₀ : Fin (q + 2) := ⟨k₁.1 - 1, by omega⟩
          have hslice := sum_block_slice (p := p) (q := q) (P := P) hP h0
            (m := m) (a := remCount p T.1 + 1) (b := addCount T.1) (by dsimp [d] at *; omega)
            (fun x ↦ g k₀ k₁ * cL (remCount p T.1) (addCount T.1) x ⟨T, rfl, rfl⟩)
          have heq : ∑ u : {u : BlockSubposet p q P // posetRank u = m}, F_L u ⟨T, hv⟩ =
              ∑ u : {u : BlockSubposet p q P // posetRank u = m},
                if h : remCount p u.1.1 = remCount p T.1 + 1 ∧ addCount u.1.1 = addCount T.1 then
                  g k₀ k₁ * cL (remCount p T.1) (addCount T.1) ⟨u.1, h⟩ ⟨T, rfl, rfl⟩
                else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [F_L]
            split_ifs with h
            · have hidx_u : idx₀ u.1 = k₀ := Fin.ext (by
                change q - addCount u.1.1 = (q + 1 - addCount T.1) - 1; omega)
              rw [hidx_u]
            · rfl
          rw [heq, hslice, ← Finset.mul_sum,
            (hcL (remCount p T.1) (addCount T.1) hcond.1 hT_add hcond.2 T.2).sum_left
              ⟨T, rfl, rfl⟩, mul_one_div]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
          refine Finset.sum_eq_zero fun u _ ↦ ?_; dsimp only [F_L]; split_ifs with h
          · exfalso; apply hcond; refine ⟨by have := remCount_le u.1.1; omega, ?_⟩
            have hmem := u.1.2; rw [h.1, h.2] at hmem; exact hmem
          · rfl
      have hg_col := g_col_split_q g (fun _ _ h ↦ hg.eq_zero_of_not_rel h) k₁.1 hk₁_le
      rw [hg.sum_left k₁] at hg_col
      have hk₁_rem : (q : ℤ) - k₁.1 - ((m : ℤ) - maxRemInit p P) = remCount p T.1 := by
        change (q : ℤ) - ((q + 1 - addCount T.1 : ℕ) : ℤ) - d = remCount p T.1; omega
      have hk₁_add : (q : ℤ) - k₁.1 + 1 = addCount T.1 := by
        change (q : ℤ) - ((q + 1 - addCount T.1 : ℕ) : ℤ) + 1 = addCount T.1; omega
      rw [hk₁_rem, hk₁_add, zBlock_natCast, card_bBlock,
        ite_eq_left_iff.mpr (fun h ↦ (h T.2).elim)] at hg_col
      push_cast at hg_col; rw [Fin.eta] at hg_col
      have hR_missing : ¬ 0 < addCount T.1 → g k₁ k₁ = 0 := by
        intro hnot
        have hrow0 : ∑ k' : Fin (q + 2), g k₁ k' = 0 := by
          rw [hg.sum_right k₁]
          have hadd0 : addCount T.1 = 0 := by omega
          have hneg : (q : ℤ) - k₁.1 < 0 := by
            change (q : ℤ) - ((q + 1 - addCount T.1 : ℕ) : ℤ) < 0; omega
          rw [zBlock_of_neg_right hneg, zero_div]
        exact le_antisymm (le_trans (Finset.single_le_sum (fun k' _ ↦ hg.nonneg k₁ k')
          (Finset.mem_univ _)) hrow0.le) (hg.nonneg _ _)
      have hL_missing : ¬ (remCount p T.1 < p ∧ P (remCount p T.1 + 1, addCount T.1)) →
          g ⟨k₁.1 - 1, by omega⟩ k₁ = 0 := by
        intro hnot
        have hrow0 : ∑ k' : Fin (q + 2), g ⟨k₁.1 - 1, by omega⟩ k' = 0 := by
          rw [hg.sum_right ⟨k₁.1 - 1, by omega⟩]
          by_cases hap : remCount p T.1 < p
          · have hnP : ¬ P (remCount p T.1 + 1, addCount T.1) := fun h ↦ hnot ⟨hap, h⟩
            rw [show (q : ℤ) - ((k₁.1 - 1 : ℕ) : ℤ) - ((m : ℤ) - maxRemInit p P) =
              ((remCount p T.1 + 1 : ℕ) : ℤ) by
                change (q : ℤ) - (((q + 1 - addCount T.1) - 1 : ℕ) : ℤ) - d = _; omega,
              show (q : ℤ) - ((k₁.1 - 1 : ℕ) : ℤ) = (addCount T.1 : ℤ) by
                change (q : ℤ) - (((q + 1 - addCount T.1) - 1 : ℕ) : ℤ) = _; omega,
              zBlock_natCast, card_bBlock, ite_eq_right_iff.mpr fun h ↦ (hnP h).elim,
              Nat.cast_zero, zero_div]
          · have hz : (p.choose (remCount p T.1 + 1) : ℚ) = 0 := by
              exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : p < remCount p T.1 + 1)
            rw [show (q : ℤ) - ((k₁.1 - 1 : ℕ) : ℤ) - ((m : ℤ) - maxRemInit p P) =
              ((remCount p T.1 + 1 : ℕ) : ℤ) by
                change (q : ℤ) - (((q + 1 - addCount T.1) - 1 : ℕ) : ℤ) - d = _; omega,
              show (q : ℤ) - ((k₁.1 - 1 : ℕ) : ℤ) = (addCount T.1 : ℤ) by
                change (q : ℤ) - (((q + 1 - addCount T.1) - 1 : ℕ) : ℤ) = _; omega,
              zBlock_natCast, card_bBlock]
            split_ifs <;> simp [hz]
        exact le_antisymm (le_trans (Finset.single_le_sum (fun k' _ ↦ hg.nonneg _ k')
          (Finset.mem_univ _)) hrow0.le) (hg.nonneg _ _)
      have hcomb : (if 0 < addCount T.1 then g k₁ k₁ else 0) +
          (if remCount p T.1 < p ∧ P (remCount p T.1 + 1, addCount T.1) then
            g ⟨k₁.1 - 1, by omega⟩ k₁ else 0) =
          (p.choose (remCount p T.1) * q.choose (addCount T.1) : ℚ) /
            layerSize (BlockSubposet p q P) (m + 1) := by
        simp only [hk₁_pos, ↓reduceDIte] at hg_col
        by_cases h1 : 0 < addCount T.1 <;>
          by_cases h2 : remCount p T.1 < p ∧ P (remCount p T.1 + 1, addCount T.1)
        · simp only [h1, h2, ↓reduceIte]; exact hg_col
        · simp only [h1, h2, ↓reduceIte, add_zero]; rw [hL_missing h2] at hg_col
          simpa using hg_col
        · simp only [h1, h2, ↓reduceIte, zero_add]; rw [hR_missing h1, zero_add] at hg_col
          exact hg_col
        · simp only [h1, h2, ↓reduceIte, add_zero]; rw [hR_missing h1, hL_missing h2, add_zero]
            at hg_col
          exact hg_col
      rw [Finset.sum_add_distrib, hcolR, hcolL]
      have hsum_num :
          (if 0 < addCount T.1 then
            g k₁ k₁ / (p.choose (remCount p T.1) * q.choose (addCount T.1)) else 0) +
          (if remCount p T.1 < p ∧ P (remCount p T.1 + 1, addCount T.1) then
            g ⟨k₁.1 - 1, by omega⟩ k₁ / (p.choose (remCount p T.1) * q.choose (addCount T.1))
          else 0) =
          ((if 0 < addCount T.1 then g k₁ k₁ else 0) +
            (if remCount p T.1 < p ∧ P (remCount p T.1 + 1, addCount T.1) then
              g ⟨k₁.1 - 1, by omega⟩ k₁ else 0)) /
            (p.choose (remCount p T.1) * q.choose (addCount T.1)) := by
        split_ifs <;> simp [add_div]
      rw [hsum_num, hcomb]
      have hL₁_ne : (layerSize (BlockSubposet p q P) (m + 1) : ℚ) ≠ 0 := by exact_mod_cast hm₁.ne'
      field_simp [hpa_pos.ne', hqb_pos.ne', hL₁_ne]
  · intro A hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
    · simp
    · exact absurd (hP (Nat.zero_le _) (Nat.zero_le _) S.2) h0

/-- **General block Sperner theorem**: any `BlockSubposet p q P` defined by a downward-closed
block predicate `P` is a Sperner poset. -/
theorem blockSubposet_isSpernerPoset {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P) :
    IsSpernerPoset (BlockSubposet p q P) :=
  (blockSubposet_isLYMPoset hP).isSpernerPoset

end BlockLYM

end Papers.arxiv_2411_01496
