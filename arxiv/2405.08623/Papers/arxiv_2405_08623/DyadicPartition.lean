module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.KernelOperator

import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Dyadic Subcell Approximations and Block-Step Kernel Multipliers

Dyadic half-open subcell refinements of intervals `(a, b] ⊆ (0, 1]`, midpoint piecewise-constant
kernel approximations, and finite block-step Schur multiplier norm estimates on `L²((0, 1])`.

## Main declarations

- `dyadicSubCell`, `dyadicMid`, `dyadicBlockApprox`, `abs_dyadicBlockApprox_succ_sub_le`.
- `kernelL2OpNorm_blockStep_mul_le`.

## Source correspondence

- `arXiv:2405.08623v1`, Appendix A.3: dyadic step-kernel
  approximation infrastructure for bounding piecewise-Lipschitz multipliers against `G - G^N` in
  `L²((0, 1])` operator norm.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 3. Dyadic Schur Multiplier Estimates -/

/-- Dyadic half-open subcell `p` at refinement depth `m` inside `(a, b]`. -/
def dyadicSubCell (a b : ℝ) (m : ℕ) (p : Fin (2 ^ m)) : Set ℝ :=
  Set.Ioc (a + (p.1 : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ))
    (a + ((p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ))

/-- Midpoint of the `p`-th dyadic subcell at refinement depth `m` inside `(a, b]`. -/
def dyadicMid (a b : ℝ) (m : ℕ) (p : Fin (2 ^ m)) : ℝ :=
  a + ((p.1 : ℝ) + 1 / 2) * (b - a) / ((2 ^ m : ℕ) : ℝ)

lemma measurableSet_dyadicSubCell (a b : ℝ) (m : ℕ) (p : Fin (2 ^ m)) :
    MeasurableSet (dyadicSubCell a b m p) := measurableSet_Ioc

lemma dyadicSubCell_subset {a b : ℝ} (hab : a < b) (m : ℕ) (p : Fin (2 ^ m)) :
    dyadicSubCell a b m p ⊆ Set.Ioc a b := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  intro x ⟨hx1, hx2⟩
  have h0 : 0 ≤ (p.1 : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab.le)) hpow.le
  have hp_le : ((p.1 + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.2
  have hle : ((p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) ≤ b - a := by
    rw [div_le_iff₀ hpow]; nlinarith [sub_nonneg.mpr hab.le]
  exact ⟨by linarith, by linarith⟩

lemma disjoint_dyadicSubCell {a b : ℝ} (hab : a < b) (m : ℕ) {p q : Fin (2 ^ m)}
    (hpq : p ≠ q) : Disjoint (dyadicSubCell a b m p) (dyadicSubCell a b m q) := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [Set.disjoint_left]; intro x ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
  · have hle : ((p.1 + 1 : ℕ) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact (hp2.trans (by gcongr)).not_gt hq1
  · have hle : ((q.1 + 1 : ℕ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    exact (hq2.trans (by gcongr)).not_gt hp1

lemma iUnion_dyadicSubCell {a b : ℝ} (hab : a < b) (m : ℕ) :
    (⋃ p : Fin (2 ^ m), dyadicSubCell a b m p) = Set.Ioc a b := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨p, hp⟩ ↦ dyadicSubCell_subset hab m p hp, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hx1) hba
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx2 a)
  have hpos : 0 < ⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos ht0 hpow)
  have hle : ⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ ≤ 2 ^ m := Nat.ceil_le.mpr (by nlinarith)
  refine ⟨⟨⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ - 1, (Nat.sub_lt_self zero_lt_one hpos).trans_le hle⟩, ?_⟩
  have hadd : ⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ - 1 + 1 = ⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ :=
    Nat.sub_add_cancel hpos
  have ht_lo : ((⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ - 1 : ℕ) : ℝ) < t * ((2 ^ m : ℕ) : ℝ) :=
    Nat.lt_ceil.mp (Nat.sub_lt hpos zero_lt_one)
  have ht_hi : t * ((2 ^ m : ℕ) : ℝ) ≤ (⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hx_mul : (x - a) * ((2 ^ m : ℕ) : ℝ) = (t * ((2 ^ m : ℕ) : ℝ)) * (b - a) := by
    simp only [t]; field_simp [hba.ne']
  constructor
  · dsimp only
    have hlt_x :
        ((⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ - 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) < x - a := by
      rw [div_lt_iff₀ hpow]; nlinarith [ht_lo]
    linarith
  · dsimp only; rw [hadd]
    have hx_le : x - a ≤ (⌈t * ((2 ^ m : ℕ) : ℝ)⌉₊ : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpow]; nlinarith [ht_hi]
    linarith

lemma dyadicMid_mem_dyadicSubCell {a b : ℝ} (hab : a < b) (m : ℕ) (p : Fin (2 ^ m)) :
    dyadicMid a b m p ∈ dyadicSubCell a b m p := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  dsimp only [dyadicMid, dyadicSubCell]
  exact ⟨by have h1 : (p.1 : ℝ) * (b - a) < ((p.1 : ℝ) + 1 / 2) * (b - a) := by nlinarith
            linarith [div_lt_div_of_pos_right h1 hpow],
    by have h2 : ((p.1 : ℝ) + 1 / 2) * (b - a) ≤ ((p.1 + 1 : ℕ) : ℝ) * (b - a) := by
            push_cast; nlinarith
       linarith [div_le_div_of_nonneg_right h2 hpow.le]⟩

lemma abs_sub_dyadicMid_le {a b : ℝ} (m : ℕ) (p : Fin (2 ^ m)) {x : ℝ}
    (hx : x ∈ dyadicSubCell a b m p) :
    |x - dyadicMid a b m p| ≤ (b - a) / (2 * ((2 ^ m : ℕ) : ℝ)) := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  rw [abs_sub_le_iff]
  have hr1 : a + ((p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) - dyadicMid a b m p =
      (b - a) / (2 * ((2 ^ m : ℕ) : ℝ)) := by
    simp only [dyadicMid]; push_cast; field_simp [hpow.ne']; ring
  have hr2 : dyadicMid a b m p - (a + (p.1 : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ)) =
      (b - a) / (2 * ((2 ^ m : ℕ) : ℝ)) := by
    simp only [dyadicMid]; push_cast; field_simp [hpow.ne']; ring
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Piecewise-constant midpoint block approximation of `r` at dyadic depth `m`. -/
noncomputable def dyadicBlockApprox (r : ℝ → ℝ → ℝ) (a₁ b₁ a₂ b₂ : ℝ) (m : ℕ)
    (u v : ℝ) : ℝ :=
  ∑ p : Fin (2 ^ m), ∑ q : Fin (2 ^ m),
    (dyadicSubCell a₁ b₁ m p).indicator
      (fun _ ↦ (dyadicSubCell a₂ b₂ m q).indicator
        (fun _ ↦ r (dyadicMid a₁ b₁ m p) (dyadicMid a₂ b₂ m q)) v) u

lemma measurable_uncurry_dyadicBlockApprox (r : ℝ → ℝ → ℝ) (a₁ b₁ a₂ b₂ : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (dyadicBlockApprox r a₁ b₁ a₂ b₂ m)) := by
  have heq : Function.uncurry (dyadicBlockApprox r a₁ b₁ a₂ b₂ m) = fun z : ℝ × ℝ ↦
      ∑ p : Fin (2 ^ m), ∑ q : Fin (2 ^ m),
        (dyadicSubCell a₁ b₁ m p ×ˢ dyadicSubCell a₂ b₂ m q).indicator
          (fun _ ↦ r (dyadicMid a₁ b₁ m p) (dyadicMid a₂ b₂ m q)) z := by
    ext ⟨u, v⟩; simp only [Function.uncurry_apply_pair, dyadicBlockApprox]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hu : u ∈ dyadicSubCell a₁ b₁ m p <;>
      by_cases hv : v ∈ dyadicSubCell a₂ b₂ m q <;> simp [hu, hv]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun p _ ↦ Finset.measurable_sum Finset.univ fun q _ ↦
    measurable_const.indicator
      ((measurableSet_dyadicSubCell a₁ b₁ m p).prod (measurableSet_dyadicSubCell a₂ b₂ m q))

lemma dyadicBlockApprox_zero_eval (r : ℝ → ℝ → ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    {u v : ℝ} (hu : u ∈ Set.Ioc a₁ b₁) (hv : v ∈ Set.Ioc a₂ b₂) :
    dyadicBlockApprox r a₁ b₁ a₂ b₂ 0 u v = r ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) := by
  rw [dyadicBlockApprox]
  have h01 : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by ext x; simp [Fin.eq_zero x]
  simp only [h01, Finset.sum_singleton]
  have hu0 : u ∈ dyadicSubCell a₁ b₁ 0 0 := by
    simpa only [dyadicSubCell, pow_zero, Fin.val_zero, Nat.cast_zero, zero_mul, zero_div,
      add_zero, zero_add, Nat.cast_one, one_mul, div_one, add_sub_cancel] using hu
  have hv0 : v ∈ dyadicSubCell a₂ b₂ 0 0 := by
    simpa only [dyadicSubCell, pow_zero, Fin.val_zero, Nat.cast_zero, zero_mul, zero_div,
      add_zero, zero_add, Nat.cast_one, one_mul, div_one, add_sub_cancel] using hv
  rw [Set.indicator_of_mem hu0, Set.indicator_of_mem hv0]
  rw [show dyadicMid a₁ b₁ 0 0 = (a₁ + b₁) / 2 by simp [dyadicMid]; ring,
    show dyadicMid a₂ b₂ 0 0 = (a₂ + b₂) / 2 by simp [dyadicMid]; ring]

lemma dyadicBlockApprox_apply_of_mem (r : ℝ → ℝ → ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (m : ℕ) {p q : Fin (2 ^ m)} {u v : ℝ}
    (hu : u ∈ dyadicSubCell a₁ b₁ m p) (hv : v ∈ dyadicSubCell a₂ b₂ m q) :
    dyadicBlockApprox r a₁ b₁ a₂ b₂ m u v = r (dyadicMid a₁ b₁ m p) (dyadicMid a₂ b₂ m q) := by
  rw [dyadicBlockApprox, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp [hu, hv]
    · intro q' _ hq'; simp [hu, show v ∉ dyadicSubCell a₂ b₂ m q' from
        fun h ↦ Set.disjoint_left.mp (disjoint_dyadicSubCell h₂ m hq') h hv]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro p' _ hp'; simp [show u ∉ dyadicSubCell a₁ b₁ m p' from
      fun h ↦ Set.disjoint_left.mp (disjoint_dyadicSubCell h₁ m hp') h hu]
  · intro hp; exact absurd (Finset.mem_univ p) hp

lemma dyadicBlockApprox_eq_zero_of_notMem {r : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (m : ℕ) {u v : ℝ}
    (hnot : ¬ (u ∈ Set.Ioc a₁ b₁ ∧ v ∈ Set.Ioc a₂ b₂)) :
    dyadicBlockApprox r a₁ b₁ a₂ b₂ m u v = 0 := by
  rw [dyadicBlockApprox]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hu : u ∈ dyadicSubCell a₁ b₁ m p
  · by_cases hv : v ∈ dyadicSubCell a₂ b₂ m q
    · exact absurd ⟨dyadicSubCell_subset h₁ m p hu, dyadicSubCell_subset h₂ m q hv⟩ hnot
    · simp [hu, hv]
  · simp [hu]

lemma dyadicSubCell_succ_subset_left {a b : ℝ} (hab : a < b) (m : ℕ) (p : Fin (2 ^ m)) :
    dyadicSubCell a b (m + 1) ⟨2 * p.1, by omega⟩ ⊆ dyadicSubCell a b m p := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  intro x ⟨hx1, hx2⟩; dsimp only [dyadicSubCell] at hx1 hx2 ⊢
  constructor
  · have heq : ((2 * p.1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (p.1 : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; field_simp [hpow.ne']
    linarith
  · have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have heq1 : ((2 * p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        ((p.1 : ℝ) + 1 / 2) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; field_simp [hpow.ne']
    have hle : ((p.1 : ℝ) + 1 / 2) * (b - a) / ((2 ^ m : ℕ) : ℝ) ≤
        ((p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by
      gcongr; push_cast; linarith
    linarith

lemma dyadicSubCell_succ_subset_right {a b : ℝ} (hab : a < b) (m : ℕ) (p : Fin (2 ^ m)) :
    dyadicSubCell a b (m + 1) ⟨2 * p.1 + 1, by omega⟩ ⊆ dyadicSubCell a b m p := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  intro x ⟨hx1, hx2⟩; dsimp only [dyadicSubCell] at hx1 hx2 ⊢
  constructor
  · have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have heq : ((2 * p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        ((p.1 : ℝ) + 1 / 2) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; field_simp [hpow.ne']
    have hlt : (p.1 : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) ≤
        ((p.1 : ℝ) + 1 / 2) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by gcongr; linarith
    linarith
  · have heq : ((2 * p.1 + 1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        ((p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; field_simp [hpow.ne']; ring
    linarith

lemma dyadicSubCell_succ_eq_union {a b : ℝ} (hab : a < b) (m : ℕ) (p : Fin (2 ^ m)) :
    dyadicSubCell a b m p =
      dyadicSubCell a b (m + 1) ⟨2 * p.1, by omega⟩ ∪
        dyadicSubCell a b (m + 1) ⟨2 * p.1 + 1, by omega⟩ := by
  refine subset_antisymm ?_
    (Set.union_subset (dyadicSubCell_succ_subset_left hab m p)
      (dyadicSubCell_succ_subset_right hab m p))
  intro x hx
  have hx_ioc : x ∈ Set.Ioc a b := dyadicSubCell_subset hab m p hx
  rw [← iUnion_dyadicSubCell hab (m + 1), Set.mem_iUnion] at hx_ioc
  rcases hx_ioc with ⟨r, hr⟩
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hpow1 : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlt1 : (p.1 : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) <
      ((r.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) := by linarith [hx.1, hr.2]
  have hlt2 : (r.1 : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) <
      ((p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by linarith [hr.1, hx.2]
  have hr1 : 2 * p.1 < r.1 + 1 := by
    have : ((2 * p.1 : ℕ) : ℝ) < ((r.1 + 1 : ℕ) : ℝ) := by
      have hm1 : ((2 * p.1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) <
          ((r.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
        calc ((2 * p.1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ)
            = (p.1 : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) := by
              push_cast; rw [pow_succ]; field_simp [hpow.ne']
          _ < ((r.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) := hlt1
      have hm2 := (div_lt_div_iff_of_pos_right hpow1).mp hm1
      nlinarith
    exact_mod_cast this
  have hr2 : r.1 < 2 * (p.1 + 1) := by
    have : (r.1 : ℝ) < ((2 * (p.1 + 1) : ℕ) : ℝ) := by
      have hm1 : (r.1 : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) <
          ((2 * (p.1 + 1) : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
        calc (r.1 : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ)
            < ((p.1 + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ m : ℕ) : ℝ) := hlt2
          _ = ((2 * (p.1 + 1) : ℕ) : ℝ) * (b - a) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
              push_cast; rw [pow_succ]; field_simp [hpow.ne']
      have hm2 := (div_lt_div_iff_of_pos_right hpow1).mp hm1
      nlinarith
    exact_mod_cast this
  rcases show r.1 = 2 * p.1 ∨ r.1 = 2 * p.1 + 1 by omega with heq | heq
  · left; exact (show r = ⟨2 * p.1, by omega⟩ from Fin.ext heq) ▸ hr
  · right; exact (show r = ⟨2 * p.1 + 1, by omega⟩ from Fin.ext heq) ▸ hr

lemma dyadicMid_succ_dist {a b : ℝ} (hab : a < b) (m : ℕ) (p : Fin (2 ^ m)) :
    |dyadicMid a b (m + 1) ⟨2 * p.1, by omega⟩ - dyadicMid a b m p| =
        (b - a) / (2 ^ (m + 2) : ℝ) ∧
      |dyadicMid a b (m + 1) ⟨2 * p.1 + 1, by omega⟩ - dyadicMid a b m p| =
        (b - a) / (2 ^ (m + 2) : ℝ) := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have h1 : dyadicMid a b (m + 1) ⟨2 * p.1, by omega⟩ - dyadicMid a b m p =
      -((b - a) / (2 ^ (m + 2) : ℝ)) := by
    simp only [dyadicMid]; push_cast; rw [pow_succ, pow_succ, pow_succ]; field_simp [hpow.ne']; ring
  have h2 : dyadicMid a b (m + 1) ⟨2 * p.1 + 1, by omega⟩ - dyadicMid a b m p =
      (b - a) / (2 ^ (m + 2) : ℝ) := by
    simp only [dyadicMid]; push_cast; rw [pow_succ, pow_succ, pow_succ]; field_simp [hpow.ne']; ring
  rw [h1, h2, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))]
  exact ⟨rfl, rfl⟩

lemma abs_dyadicBlockApprox_succ_sub_le {r : ℝ → ℝ → ℝ} {L : ℝ}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1) (hL : 0 ≤ L)
    (hlip : ∀ u ∈ Set.Ioc a₁ b₁, ∀ u' ∈ Set.Ioc a₁ b₁,
      ∀ v ∈ Set.Ioc a₂ b₂, ∀ v' ∈ Set.Ioc a₂ b₂, |r u v - r u' v'| ≤ L * (|u - u'| + |v - v'|))
    (m : ℕ) (u v : ℝ) :
    |dyadicBlockApprox r a₁ b₁ a₂ b₂ (m + 1) u v - dyadicBlockApprox r a₁ b₁ a₂ b₂ m u v| ≤
      2 * L * ((2 : ℝ) ^ (m + 2))⁻¹ := by
  by_cases huv : u ∈ Set.Ioc a₁ b₁ ∧ v ∈ Set.Ioc a₂ b₂
  · have hu_m := huv.1; have hv_m := huv.2
    rw [← iUnion_dyadicSubCell h₁ m, Set.mem_iUnion] at hu_m
    rw [← iUnion_dyadicSubCell h₂ m, Set.mem_iUnion] at hv_m
    rcases hu_m with ⟨p, hp⟩; rcases hv_m with ⟨q, hq⟩
    have hp_sub : u ∈ dyadicSubCell a₁ b₁ (m + 1) ⟨2 * p.1, by omega⟩ ∪
        dyadicSubCell a₁ b₁ (m + 1) ⟨2 * p.1 + 1, by omega⟩ :=
      (dyadicSubCell_succ_eq_union h₁ m p) ▸ hp
    have hq_sub : v ∈ dyadicSubCell a₂ b₂ (m + 1) ⟨2 * q.1, by omega⟩ ∪
        dyadicSubCell a₂ b₂ (m + 1) ⟨2 * q.1 + 1, by omega⟩ :=
      (dyadicSubCell_succ_eq_union h₂ m q) ▸ hq
    have hmp := dyadicSubCell_subset h₁ m p (dyadicMid_mem_dyadicSubCell h₁ m p)
    have hmq := dyadicSubCell_subset h₂ m q (dyadicMid_mem_dyadicSubCell h₂ m q)
    have hw1 : b₁ - a₁ ≤ 1 := by linarith
    have hw2 : b₂ - a₂ ≤ 1 := by linarith
    rcases hp_sub with hp1 | hp1 <;> rcases hq_sub with hq1 | hq1 <;>
      rw [dyadicBlockApprox_apply_of_mem r h₁ h₂ (m + 1) hp1 hq1,
        dyadicBlockApprox_apply_of_mem r h₁ h₂ m hp hq]
    · calc |r _ _ - r _ _|
          ≤ L * (|dyadicMid a₁ b₁ (m + 1) ⟨2 * p.1, by omega⟩ - dyadicMid a₁ b₁ m p| +
              |dyadicMid a₂ b₂ (m + 1) ⟨2 * q.1, by omega⟩ - dyadicMid a₂ b₂ m q|) :=
            hlip _ (dyadicSubCell_subset h₁ (m + 1) _ (dyadicMid_mem_dyadicSubCell h₁ (m + 1) _))
              _ hmp _ (dyadicSubCell_subset h₂ (m + 1) _
              (dyadicMid_mem_dyadicSubCell h₂ (m + 1) _)) _ hmq
        _ = L * ((b₁ - a₁) / (2 ^ (m + 2) : ℝ) + (b₂ - a₂) / (2 ^ (m + 2) : ℝ)) := by
            rw [(dyadicMid_succ_dist h₁ m p).1, (dyadicMid_succ_dist h₂ m q).1]
        _ ≤ L * (1 / (2 ^ (m + 2) : ℝ) + 1 / (2 ^ (m + 2) : ℝ)) := by gcongr
        _ = 2 * L * ((2 : ℝ) ^ (m + 2))⁻¹ := by ring
    · calc |r _ _ - r _ _|
          ≤ L * (|dyadicMid a₁ b₁ (m + 1) ⟨2 * p.1, by omega⟩ - dyadicMid a₁ b₁ m p| +
              |dyadicMid a₂ b₂ (m + 1) ⟨2 * q.1 + 1, by omega⟩ - dyadicMid a₂ b₂ m q|) :=
            hlip _ (dyadicSubCell_subset h₁ (m + 1) _ (dyadicMid_mem_dyadicSubCell h₁ (m + 1) _))
              _ hmp _ (dyadicSubCell_subset h₂ (m + 1) _
              (dyadicMid_mem_dyadicSubCell h₂ (m + 1) _)) _ hmq
        _ = L * ((b₁ - a₁) / (2 ^ (m + 2) : ℝ) + (b₂ - a₂) / (2 ^ (m + 2) : ℝ)) := by
            rw [(dyadicMid_succ_dist h₁ m p).1, (dyadicMid_succ_dist h₂ m q).2]
        _ ≤ L * (1 / (2 ^ (m + 2) : ℝ) + 1 / (2 ^ (m + 2) : ℝ)) := by gcongr
        _ = 2 * L * ((2 : ℝ) ^ (m + 2))⁻¹ := by ring
    · calc |r _ _ - r _ _|
          ≤ L * (|dyadicMid a₁ b₁ (m + 1) ⟨2 * p.1 + 1, by omega⟩ - dyadicMid a₁ b₁ m p| +
              |dyadicMid a₂ b₂ (m + 1) ⟨2 * q.1, by omega⟩ - dyadicMid a₂ b₂ m q|) :=
            hlip _ (dyadicSubCell_subset h₁ (m + 1) _ (dyadicMid_mem_dyadicSubCell h₁ (m + 1) _))
              _ hmp _ (dyadicSubCell_subset h₂ (m + 1) _
              (dyadicMid_mem_dyadicSubCell h₂ (m + 1) _)) _ hmq
        _ = L * ((b₁ - a₁) / (2 ^ (m + 2) : ℝ) + (b₂ - a₂) / (2 ^ (m + 2) : ℝ)) := by
            rw [(dyadicMid_succ_dist h₁ m p).2, (dyadicMid_succ_dist h₂ m q).1]
        _ ≤ L * (1 / (2 ^ (m + 2) : ℝ) + 1 / (2 ^ (m + 2) : ℝ)) := by gcongr
        _ = 2 * L * ((2 : ℝ) ^ (m + 2))⁻¹ := by ring
    · calc |r _ _ - r _ _|
          ≤ L * (|dyadicMid a₁ b₁ (m + 1) ⟨2 * p.1 + 1, by omega⟩ - dyadicMid a₁ b₁ m p| +
              |dyadicMid a₂ b₂ (m + 1) ⟨2 * q.1 + 1, by omega⟩ - dyadicMid a₂ b₂ m q|) :=
            hlip _ (dyadicSubCell_subset h₁ (m + 1) _ (dyadicMid_mem_dyadicSubCell h₁ (m + 1) _))
              _ hmp _ (dyadicSubCell_subset h₂ (m + 1) _
              (dyadicMid_mem_dyadicSubCell h₂ (m + 1) _)) _ hmq
        _ = L * ((b₁ - a₁) / (2 ^ (m + 2) : ℝ) + (b₂ - a₂) / (2 ^ (m + 2) : ℝ)) := by
            rw [(dyadicMid_succ_dist h₁ m p).2, (dyadicMid_succ_dist h₂ m q).2]
        _ ≤ L * (1 / (2 ^ (m + 2) : ℝ) + 1 / (2 ^ (m + 2) : ℝ)) := by gcongr
        _ = 2 * L * ((2 : ℝ) ^ (m + 2))⁻¹ := by ring
  · rw [dyadicBlockApprox_eq_zero_of_notMem h₁ h₂ (m + 1) huv,
      dyadicBlockApprox_eq_zero_of_notMem h₁ h₂ m huv, sub_self, abs_zero]
    positivity

lemma kernelL2OpNorm_blockStep_mul_le {D : ℝ → ℝ → ℝ} (hD : IsBoundedKernelOnIoc D)
    {n : ℕ} {A B : Fin n → Set ℝ} (hAm : ∀ p, MeasurableSet (A p))
    (hBm : ∀ q, MeasurableSet (B q))
    (hA_disj : ∀ {p p' : Fin n}, p ≠ p' → Disjoint (A p) (A p'))
    (hB_disj : ∀ {q q' : Fin n}, q ≠ q' → Disjoint (B q) (B q'))
    (c : Fin n → Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ p q, |c p q| ≤ M) :
    let Δ : ℝ → ℝ → ℝ := fun u v ↦
      ∑ p : Fin n, ∑ q : Fin n, (A p).indicator (fun _ ↦ (B q).indicator (fun _ ↦ c p q) v) u
    IsBoundedKernelOnIoc (fun u v ↦ Δ u v * D u v) ∧
      kernelL2OpNorm (fun u v ↦ Δ u v * D u v) ≤ Real.sqrt (n : ℝ) * M * kernelL2OpNorm D := by
  intro Δ
  have hΔ_meas : Measurable (Function.uncurry Δ) := by
    have heq : Function.uncurry Δ = fun z : ℝ × ℝ ↦
        ∑ p : Fin n, ∑ q : Fin n, (A p ×ˢ B q).indicator (fun _ ↦ c p q) z := by
      ext ⟨u, v⟩; simp only [Function.uncurry_apply_pair, Δ]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hu : u ∈ A p <;> by_cases hv : v ∈ B q <;> simp [hu, hv]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun p _ ↦ Finset.measurable_sum Finset.univ fun q _ ↦
      measurable_const.indicator ((hAm p).prod (hBm q))
  have hΔ_bdd : ∀ u v, |Δ u v| ≤ ∑ p : Fin n, ∑ q : Fin n, |c p q| := fun u v ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    by_cases hu : u ∈ A p <;> by_cases hv : v ∈ B q <;> simp [hu, hv]
  have hΔD : IsBoundedKernelOnIoc (fun u v ↦ Δ u v * D u v) := by
    rcases hD with ⟨hDm, CD, hCD, hDbdd⟩
    refine ⟨hΔ_meas.aestronglyMeasurable.mul hDm, (∑ p : Fin n, ∑ q : Fin n, |c p q|) * CD,
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hCD,
      fun u hu v hv ↦ ?_⟩
    rw [abs_mul]; exact mul_le_mul (hΔ_bdd u v) (hDbdd u hu v hv) (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨hΔD, kernelL2OpNorm_le_of_bound hΔD
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (kernelL2OpNorm_nonneg D)) fun f ↦ ?_⟩
  have hBq_mem (q : Fin n) :
      MemLp (fun v ↦ (B q).indicator (fun _ ↦ (1 : ℝ)) v * f v) 2 unitIocMeasure := by
    refine MemLp.mono' (Lp.memLp f).abs
      (((measurable_const.indicator (hBm q)).aestronglyMeasurable).mul
        (Lp.memLp f).aestronglyMeasurable) (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hv : v ∈ B q
    · simp [hv]
    · simp [hv]
  let g_q (q : Fin n) : UnitIocL2 :=
    (hBq_mem q).toLp (fun v ↦ (B q).indicator (fun _ ↦ (1 : ℝ)) v * f v)
  have hgq_coe (q : Fin n) : (g_q q : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun v ↦ (B q).indicator (fun _ ↦ (1 : ℝ)) v * f v := (hBq_mem q).coeFn_toLp
  have hpt : ∀ᵐ u ∂unitIocMeasure, (kernelIntegralCLM (fun u v ↦ Δ u v * D u v) hΔD f u) ^ 2 ≤
      M ^ 2 * ∑ p : Fin n, (A p).indicator (fun _ ↦
        (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2) u := by
    have h_all_ae_1 := ae_all_iff.mpr fun q ↦ coeFn_kernelIntegralCLM D hD (g_q q)
    have h_all_ae_2 := ae_all_iff.mpr fun q ↦ ae_integrable_kernel_mul D hD (g_q q)
    filter_upwards [coeFn_kernelIntegralCLM (fun u v ↦ Δ u v * D u v) hΔD f,
      h_all_ae_1, h_all_ae_2] with u hTf hDq1 hDq2
    rw [hTf]
    by_cases hex : ∃ p : Fin n, u ∈ A p
    · rcases hex with ⟨p, hp⟩
      have hrow_eq : (fun v ↦ Δ u v * D u v * f v) =ᵐ[unitIocMeasure]
          fun v ↦ ∑ q : Fin n, c p q * (D u v * (g_q q : ℝ → ℝ) v) := by
        refine (ae_all_iff.mpr hgq_coe).mono fun v hv ↦ ?_
        have hΔ_eval : Δ u v = ∑ q : Fin n, (B q).indicator (fun _ ↦ c p q) v := by
          dsimp only [Δ]; rw [Finset.sum_eq_single p]
          · simp only [Set.indicator_of_mem hp]
          · intro p' _ hp'; exact Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem
              (fun h ↦ Set.disjoint_left.mp (hA_disj hp') h hp) _
          · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
        dsimp only; rw [hΔ_eval, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hv q]
        by_cases hvq : v ∈ B q
        · simp [hvq]; ring
        · simp [hvq]
      have hint_sum : ∫ v, Δ u v * D u v * f v ∂unitIocMeasure =
          ∑ q : Fin n, c p q * kernelIntegralCLM D hD (g_q q) u := by
        rw [integral_congr_ae hrow_eq,
          integral_finsetSum Finset.univ fun q _ ↦ (hDq2 q).const_mul (c p q)]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, ← hDq1 q]
      have habs : |∫ v, Δ u v * D u v * f v ∂unitIocMeasure| ≤
          M * ∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u| := by
        rw [hint_sum, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc p q) (abs_nonneg _)
      have hsum_ind : ∑ p' : Fin n, (A p').indicator (fun _ ↦
          (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2) u =
          (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2 := by
        rw [Finset.sum_eq_single p]
        · exact Set.indicator_of_mem hp _
        · intro p' _ hp'
          exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hA_disj hp') h hp) _
        · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
      rw [hsum_ind, ← sq_abs (∫ v, Δ u v * D u v * f v ∂unitIocMeasure)]
      simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    · push Not at hex
      have hΔ0 : ∀ v, Δ u v = 0 := fun v ↦
        Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hex p]
      have hint0 : (∫ v, Δ u v * D u v * f v ∂unitIocMeasure) ^ 2 = 0 := by simp [hΔ0]
      rw [hint0]
      exact mul_nonneg (sq_nonneg M) (Finset.sum_nonneg fun p _ ↦ by
        by_cases hu : u ∈ A p <;> simp [hu, sq_nonneg])
  have hint_sq_sum (p : Fin n) : IntegrableOn
      (fun u ↦ (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2) (A p) unitIocMeasure := by
    have hcs_int : Integrable (fun u ↦
        (n : ℝ) * ∑ q : Fin n, (kernelIntegralCLM D hD (g_q q) u) ^ 2) unitIocMeasure :=
      (integrable_finsetSum Finset.univ fun q _ ↦ (Lp.memLp _).integrable_sq).const_mul (n : ℝ)
    have hmeas_sum : AEStronglyMeasurable
        (fun u ↦ (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2) unitIocMeasure :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun q _ ↦
        continuous_abs.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable).pow 2
    refine hcs_int.integrableOn.mono' hmeas_sum.restrict (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs_pt := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun q ↦ |kernelIntegralCLM D hD (g_q q) u|)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] using hcs_pt
  have hint_rhs : Integrable (fun u ↦ M ^ 2 * ∑ p : Fin n, (A p).indicator (fun _ ↦
      (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2) u) unitIocMeasure :=
    (integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_indicator_iff (hAm p)).mpr (hint_sq_sum p)).const_mul (M ^ 2)
  have h1 : ‖kernelIntegralCLM (fun u v ↦ Δ u v * D u v) hΔD f‖ ^ 2 ≤
      M ^ 2 * ∑ p : Fin n, ∫ u in A p,
        (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2 ∂unitIocMeasure := by
    rw [norm_sq_unitIocL2]
    calc ∫ u, (kernelIntegralCLM (fun u v ↦ Δ u v * D u v) hΔD f u) ^ 2 ∂unitIocMeasure
        ≤ ∫ u, M ^ 2 * ∑ p : Fin n, (A p).indicator (fun _ ↦
            (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2) u ∂unitIocMeasure :=
          integral_mono_ae ((Lp.memLp _).integrable_sq) hint_rhs hpt
      _ = M ^ 2 * ∑ p : Fin n, ∫ u in A p,
            (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2 ∂unitIocMeasure := by
          rw [integral_const_mul]
          congr 1
          have hfin := integral_finsetSum Finset.univ (μ := unitIocMeasure)
            (f := fun p a ↦ (A p).indicator (fun _ ↦
              (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) a|) ^ 2) a)
            fun p _ ↦ (integrable_indicator_iff (hAm p)).mpr (hint_sq_sum p)
          rw [hfin]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hind_p := integral_indicator (μ := unitIocMeasure) (hAm p)
            (f := fun a ↦ (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) a|) ^ 2)
          exact hind_p
  have h2 : ∑ p : Fin n, ∫ u in A p,
        (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2 ∂unitIocMeasure ≤
      (n : ℝ) * ∑ q : Fin n, ‖kernelIntegralCLM D hD (g_q q)‖ ^ 2 := by
    have hint_cs : Integrable (fun u ↦
        (n : ℝ) * ∑ q : Fin n, (kernelIntegralCLM D hD (g_q q) u) ^ 2) unitIocMeasure :=
      (integrable_finsetSum Finset.univ fun q _ ↦ (Lp.memLp _).integrable_sq).const_mul (n : ℝ)
    have hsum_le : ∑ p : Fin n, ∫ u in A p,
          (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2 ∂unitIocMeasure ≤
        ∑ p : Fin n, ∫ u in A p,
          (n : ℝ) * ∑ q : Fin n, (kernelIntegralCLM D hD (g_q q) u) ^ 2 ∂unitIocMeasure := by
      refine Finset.sum_le_sum fun p _ ↦
        setIntegral_mono_on (hint_sq_sum p) hint_cs.integrableOn (hAm p) fun u _ ↦ ?_
      have hcs_pt := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n ↦ (1 : ℝ)) (fun q ↦ |kernelIntegralCLM D hD (g_q q) u|)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] using hcs_pt
    calc ∑ p : Fin n, ∫ u in A p,
            (∑ q : Fin n, |kernelIntegralCLM D hD (g_q q) u|) ^ 2 ∂unitIocMeasure
        ≤ ∑ p : Fin n, ∫ u in A p,
            (n : ℝ) * ∑ q : Fin n, (kernelIntegralCLM D hD (g_q q) u) ^ 2 ∂unitIocMeasure := hsum_le
      _ = ∫ u in ⋃ p : Fin n, A p,
            (n : ℝ) * ∑ q : Fin n, (kernelIntegralCLM D hD (g_q q) u) ^ 2 ∂unitIocMeasure := by
          rw [integral_iUnion_fintype hAm (fun _ _ h ↦ hA_disj h) fun _ ↦ hint_cs.integrableOn]
      _ ≤ ∫ u, (n : ℝ) * ∑ q : Fin n, (kernelIntegralCLM D hD (g_q q) u) ^ 2 ∂unitIocMeasure :=
          setIntegral_le_integral hint_cs (Filter.Eventually.of_forall fun _ ↦
            mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = (n : ℝ) * ∑ q : Fin n, ‖kernelIntegralCLM D hD (g_q q)‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦
            (Lp.memLp _).integrable_sq]
          simp_rw [← norm_sq_unitIocL2]
  have h3 : ∑ q : Fin n, ‖kernelIntegralCLM D hD (g_q q)‖ ^ 2 ≤
      kernelL2OpNorm D ^ 2 * ∑ q : Fin n, ‖g_q q‖ ^ 2 := by
    calc ∑ q : Fin n, ‖kernelIntegralCLM D hD (g_q q)‖ ^ 2
        ≤ ∑ q : Fin n, (kernelL2OpNorm D * ‖g_q q‖) ^ 2 :=
          Finset.sum_le_sum fun q _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_kernelIntegralCLM_apply_le hD (g_q q)) 2
      _ = kernelL2OpNorm D ^ 2 * ∑ q : Fin n, ‖g_q q‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  have h4 : ∑ q : Fin n, ‖g_q q‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hgq_sq (q : Fin n) : ‖g_q q‖ ^ 2 = ∫ v in B q, (f v) ^ 2 ∂unitIocMeasure := by
      rw [norm_sq_unitIocL2]
      have hae : (fun v ↦ (g_q q v) ^ 2) =ᵐ[unitIocMeasure]
          (B q).indicator (fun v ↦ (f v) ^ 2) := (hgq_coe q).mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv]; by_cases hvq : v ∈ B q <;> simp [hvq]
      rw [integral_congr_ae hae, integral_indicator (hBm q)]
    simp_rw [hgq_sq]
    calc ∑ q : Fin n, ∫ v in B q, (f v) ^ 2 ∂unitIocMeasure
        = ∫ v in ⋃ q : Fin n, B q, (f v) ^ 2 ∂unitIocMeasure := by
          rw [integral_iUnion_fintype hBm (fun _ _ h ↦ hB_disj h)
            fun _ ↦ ((Lp.memLp f).integrable_sq).integrableOn]
      _ ≤ ∫ v, (f v) ^ 2 ∂unitIocMeasure :=
          setIntegral_le_integral ((Lp.memLp f).integrable_sq)
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖f‖ ^ 2 := (norm_sq_unitIocL2 f).symm
  have hbound_sq : ‖kernelIntegralCLM (fun u v ↦ Δ u v * D u v) hΔD f‖ ^ 2 ≤
      (Real.sqrt (n : ℝ) * M * kernelL2OpNorm D * ‖f‖) ^ 2 :=
    calc ‖kernelIntegralCLM (fun u v ↦ Δ u v * D u v) hΔD f‖ ^ 2
        ≤ M ^ 2 * ((n : ℝ) * (kernelL2OpNorm D ^ 2 * ‖f‖ ^ 2)) := by
          have h12 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg M))
          have h123 := h12.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)) (sq_nonneg M))
          exact h123.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (Nat.cast_nonneg n)) (sq_nonneg M))
      _ = (Real.sqrt (n : ℝ) * M * kernelL2OpNorm D * ‖f‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  exact le_of_sq_le_sq hbound_sq
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (kernelL2OpNorm_nonneg D))
      (norm_nonneg f))


end Papers.arxiv_2405_08623
