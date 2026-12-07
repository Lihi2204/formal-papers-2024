module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2404_00078.SkewConcentration

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Euclidean First-Return Tower for Two-Interval Skew Products

This module implements the exact accelerated Euclidean induction tower for two-interval skew
products `twoIntervalStep (a + b) b` with cocycle `twoIntervalPerm (a + b) b h₀ h₁` on `[0, a + b)`:

- **Tower state (`EuclidState`, `SkewPiece`)**: records the shrinking pair `(a, b)` with irrational
  ratio `a / b`, induced generators `(h₀, h₁)` satisfying `⟨h₀, h₁⟩ = ⟨g₀, g₁⟩`, and a finite
  pairwise-disjoint cover of `[0, 1)` by affine translates `pieceImage a b p` of the two base
  subintervals `[0, a)` and `[a, a + b)` along which `E (y + p.offset) = (E y).image p.perm`
  almost everywhere.
- **Accelerated step (`euclidStep`)**: halves `a + b` via Euclidean division (`euclidStep_len`),
  producing `exists_euclidState_len_lt` for arbitrary mesh bound `ε > 0`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter

section EuclideanInduction

/-- An affine tower piece mapping either `[0, a)` (`isLeft = true`) or `[a, a + b)`
(`isLeft = false`) by translation `+ offset` into `[0, 1)` with accumulated permutation `perm`. -/
structure SkewPiece (Sq : Type*) where
  /-- Whether the piece domain is the left interval `[0, a)` (`true`) or right `[a, a + b)`. -/
  isLeft : Bool
  /-- Translation offset placing `pieceInterval a b isLeft` inside `[0, 1)`. -/
  offset : ℝ
  /-- Permutation word accumulating cocycle transitions from the piece back to `[0, a + b)`. -/
  perm : Equiv.Perm Sq

/-- Base domain interval `[0, a)` (if `isLeft`) or `[a, a + b)` (otherwise). -/
@[expose] def pieceInterval (a b : ℝ) (isLeft : Bool) : Set ℝ :=
  if isLeft then Ico 0 a else Ico a (a + b)

lemma pieceInterval_def (a b : ℝ) (isLeft : Bool) :
    pieceInterval a b isLeft = if isLeft then Ico 0 a else Ico a (a + b) := rfl

@[simp]
lemma pieceInterval_true (a b : ℝ) : pieceInterval a b true = Ico 0 a := rfl

@[simp]
lemma pieceInterval_false (a b : ℝ) : pieceInterval a b false = Ico a (a + b) := rfl

lemma measurableSet_pieceInterval (a b : ℝ) (isLeft : Bool) :
    MeasurableSet (pieceInterval a b isLeft) := by
  by_cases h : isLeft <;> simp [pieceInterval_def, h, measurableSet_Ico]

/-- Translated image of a tower piece inside `[0, 1)`. -/
@[expose] def pieceImage {Sq : Type*} (a b : ℝ) (p : SkewPiece Sq) : Set ℝ :=
  (fun y ↦ y + p.offset) '' pieceInterval a b p.isLeft

lemma pieceImage_eq_Ico {Sq : Type*} (a b : ℝ) (p : SkewPiece Sq) :
    pieceImage a b p =
      if p.isLeft then Ico p.offset (a + p.offset)
      else Ico (a + p.offset) (a + b + p.offset) := by
  by_cases h : p.isLeft <;> simp [pieceImage, pieceInterval, h]

lemma measurableSet_pieceImage {Sq : Type*} (a b : ℝ) (p : SkewPiece Sq) :
    MeasurableSet (pieceImage a b p) := by
  rw [pieceImage_eq_Ico a b p]
  split_ifs <;> exact measurableSet_Ico

/-- State of the accelerated Euclidean tower for an `E : ℝ → Finset Sq` equivariant under
`twoIntervalStep 1 β` with permutations `g₀, g₁`. -/
structure EuclidState (Sq : Type*) [DecidableEq Sq] (g₀ g₁ : Equiv.Perm Sq)
    (E : ℝ → Finset Sq) where
  /-- Current left subinterval length. -/
  a : ℝ
  /-- Current right subinterval length. -/
  b : ℝ
  /-- Positivity of `a`. -/
  ha : 0 < a
  /-- Positivity of `b`. -/
  hb : 0 < b
  /-- Irrationality of the aspect ratio `a / b`. -/
  hirr : Irrational (a / b)
  /-- Induced left permutation on `[0, a)`. -/
  h₀ : Equiv.Perm Sq
  /-- Induced right permutation on `[a, a + b)`. -/
  h₁ : Equiv.Perm Sq
  /-- Generated subgroup equality `⟨h₀, h₁⟩ = ⟨g₀, g₁⟩`. -/
  hsub : Subgroup.closure {h₀, h₁} = Subgroup.closure {g₀, g₁}
  /-- Almost-everywhere equivariance on `[0, a + b)`. -/
  heq : ∀ᵐ y ∂(volume.restrict (Ico 0 (a + b))),
    E (twoIntervalStep (a + b) b y) = (E y).image (twoIntervalPerm (a + b) b h₀ h₁ y)
  /-- Pairwise-disjoint affine pieces partitioning `[0, 1)`. -/
  pieces : List (SkewPiece Sq)
  /-- Each piece image lies inside `[0, 1)`. -/
  hpiece_sub : ∀ p ∈ pieces, pieceImage a b p ⊆ Ico 0 1
  /-- Equivariance of `E` along each tower piece almost everywhere. -/
  hpiece_eq : ∀ p ∈ pieces, ∀ᵐ y ∂(volume.restrict (pieceInterval a b p.isLeft)),
    E (y + p.offset) = (E y).image p.perm
  /-- Pairwise disjointness of the translated piece images. -/
  hpiece_disj : pieces.Pairwise fun p q ↦ Disjoint (pieceImage a b p) (pieceImage a b q)
  /-- Full union covering `[0, 1)`. -/
  hpiece_cov : (⋃ p ∈ pieces, pieceImage a b p) = Ico 0 1

lemma twoIntervalStep_add_lt {a b y : ℝ} (hy : y < a) :
    twoIntervalStep (a + b) b y = y + b :=
  twoIntervalStep_of_lt (by linarith)

lemma twoIntervalStep_add_le {a b y : ℝ} (hy : a ≤ y) :
    twoIntervalStep (a + b) b y = y - a := by
  rw [twoIntervalStep_of_le (by linarith)]
  ring

lemma twoIntervalPerm_add_lt {Sq : Type*} {a b : ℝ} (h₀ h₁ : Equiv.Perm Sq) {y : ℝ}
    (hy : y < a) : twoIntervalPerm (a + b) b h₀ h₁ y = h₀ :=
  twoIntervalPerm_of_lt h₀ h₁ (by linarith)

lemma twoIntervalPerm_add_le {Sq : Type*} {a b : ℝ} (h₀ h₁ : Equiv.Perm Sq) {y : ℝ}
    (hy : a ≤ y) : twoIntervalPerm (a + b) b h₀ h₁ y = h₁ :=
  twoIntervalPerm_of_le h₀ h₁ (by linarith)

private lemma pairwise_flatMap_disjoint {α β : Type*} (L : List α) (f : α → List β)
    (h : α → Set ℝ) (g : β → Set ℝ)
    (hL : L.Pairwise fun x y ↦ Disjoint (h x) (h y))
    (hf : ∀ x ∈ L, (f x).Pairwise fun u v ↦ Disjoint (g u) (g v))
    (hsub : ∀ x ∈ L, ∀ u ∈ f x, g u ⊆ h x) :
    (L.flatMap f).Pairwise fun u v ↦ Disjoint (g u) (g v) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hf x List.mem_cons_self,
      ih hL.2 (fun a ha ↦ hf a (List.mem_cons_of_mem x ha))
        (fun a ha u hu ↦ hsub a (List.mem_cons_of_mem x ha) u hu), ?_⟩
    intro u hu v hv
    rw [List.mem_flatMap] at hv
    rcases hv with ⟨y, hy, hvy⟩
    exact (hL.1 y hy).mono (hsub x List.mem_cons_self u hu)
      (hsub y (List.mem_cons_of_mem x hy) v hvy)

private lemma iUnion_flatMap_eq {α β : Type*} (L : List α) (f : α → List β)
    (h : α → Set ℝ) (g : β → Set ℝ)
    (hcov : ∀ x ∈ L, (⋃ u ∈ f x, g u) = h x) :
    (⋃ u ∈ L.flatMap f, g u) = ⋃ x ∈ L, h x := by
  ext z
  simp only [mem_iUnion, List.mem_flatMap, exists_prop]
  constructor
  · rintro ⟨u, ⟨x, hx, hu⟩, hzu⟩
    refine ⟨x, hx, ?_⟩
    rw [← hcov x hx]
    exact mem_iUnion₂.mpr ⟨u, hu, hzu⟩
  · rintro ⟨x, hx, hzx⟩
    rw [← hcov x hx] at hzx
    rcases mem_iUnion₂.mp hzx with ⟨u, hu, hzu⟩
    exact ⟨u, ⟨x, hx, hu⟩, hzu⟩

private lemma closure_left_step {Sq : Type*} (h₀ h₁ : Equiv.Perm Sq) (q : ℕ) :
    Subgroup.closure {h₁ ^ q * h₀, h₁ ^ (q + 1) * h₀} = Subgroup.closure {h₀, h₁} := by
  let h₀' := h₁ ^ q * h₀
  let h₁' := h₁ ^ (q + 1) * h₀
  have hrec1 : h₁ = h₁' * h₀'⁻¹ := by
    dsimp [h₀', h₁']
    rw [mul_inv_rev, ← mul_assoc, mul_assoc (h₁ ^ (q + 1)), mul_inv_cancel, mul_one,
      pow_succ', mul_assoc, mul_inv_cancel, mul_one]
  have hrec0 : h₀ = (h₁ ^ q)⁻¹ * h₀' := by
    dsimp [h₀']; rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hh₁ : h₁ ∈ Subgroup.closure {h₀', h₁'} := by
    rw [hrec1]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  have hh₀ : h₀ ∈ Subgroup.closure {h₀', h₁'} := by
    rw [hrec0]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hh₁ q))
      (Subgroup.subset_closure (by simp))
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
  · rintro x (rfl | rfl)
    · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.subset_closure (by simp))
    · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.subset_closure (by simp))
  · rintro x (rfl | rfl)
    · exact hh₀
    · exact hh₁

private lemma closure_right_step {Sq : Type*} (h₀ h₁ : Equiv.Perm Sq) (q : ℕ) :
    Subgroup.closure {h₁ * h₀ ^ (q + 1), h₁ * h₀ ^ q} = Subgroup.closure {h₀, h₁} := by
  let h₀' := h₁ * h₀ ^ (q + 1)
  let h₁' := h₁ * h₀ ^ q
  have hrec0 : h₀ = h₁'⁻¹ * h₀' := by
    dsimp [h₀', h₁']
    rw [mul_inv_rev, mul_assoc, ← mul_assoc h₁⁻¹ h₁, inv_mul_cancel, one_mul,
      pow_succ, ← mul_assoc, inv_mul_cancel, one_mul]
  have hrec1 : h₁ = h₁' * (h₀ ^ q)⁻¹ := by
    dsimp [h₁']; rw [mul_assoc, mul_inv_cancel, mul_one]
  have hh₀ : h₀ ∈ Subgroup.closure {h₀', h₁'} := by
    rw [hrec0]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
      (Subgroup.subset_closure (by simp))
  have hh₁ : h₁ ∈ Subgroup.closure {h₀', h₁'} := by
    rw [hrec1]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ hh₀ q))
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
  · rintro x (rfl | rfl)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
  · rintro x (rfl | rfl)
    · exact hh₀
    · exact hh₁

private lemma euclid_a_lt_b_iterate {Sq : Type*} [DecidableEq Sq]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (h₀ h₁ : Equiv.Perm Sq)
    {E : ℝ → Finset Sq}
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 (a + b))),
      E (twoIntervalStep (a + b) b y) = (E y).image (twoIntervalPerm (a + b) b h₀ h₁ y)) :
    let q := Nat.floor (b / a)
    let b' := b - (q : ℝ) * a
    ∀ j ≤ q, ∀ᵐ z ∂(volume.restrict (Ico 0 a)),
      E (z + ((q - j : ℕ) : ℝ) * a + b') = (E z).image (h₁ ^ j * h₀) := by
  intro q b' j hj
  have hqb : (q : ℝ) * a ≤ b :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by linarith) ha.le))
  have hb'0 : 0 ≤ b' := sub_nonneg.mpr hqb
  induction j with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, one_mul]
    have hpull := ae_restrict_shift_pullback (S := Ico 0 (a + b)) (T := Ico 0 a) (c := 0)
      measurableSet_Ico measurableSet_Ico
      (by rw [image_add_Ico]; exact fun y ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩) heq
    filter_upwards [ae_restrict_mem measurableSet_Ico, hpull] with z hz hzp
    rw [add_zero, twoIntervalStep_add_lt hz.2, twoIntervalPerm_add_lt h₀ h₁ hz.2] at hzp
    have heqz : z + (q : ℝ) * a + b' = z + b := by dsimp [b']; ring
    rw [heqz, hzp]
  | succ k ih =>
    have hkj : k ≤ q := by omega
    have hih := ih hkj
    have hsub_in : (fun z ↦ z + (((q - k : ℕ) : ℝ) * a + b')) '' Ico 0 a ⊆ Ico 0 (a + b) := by
      rw [image_add_Ico]
      intro x ⟨hx1, hx2⟩
      have hqk_le : ((q - k : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.sub_le q k)
      have hnonneg : 0 ≤ ((q - k : ℕ) : ℝ) * a + b' :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) ha.le) hb'0
      refine ⟨by linarith, ?_⟩
      calc x < a + (((q - k : ℕ) : ℝ) * a + b') := hx2
        _ ≤ a + ((q : ℝ) * a + b') := by linarith [mul_le_mul_of_nonneg_right hqk_le ha.le]
        _ = a + b := by dsimp [b']; ring
    have hpull := ae_restrict_shift_pullback (S := Ico 0 (a + b)) (T := Ico 0 a)
      (c := ((q - k : ℕ) : ℝ) * a + b') measurableSet_Ico measurableSet_Ico hsub_in heq
    filter_upwards [ae_restrict_mem measurableSet_Ico, hih, hpull] with z hz hzk hzp
    have hqk1 : 1 ≤ ((q - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - k)
    have ha_le : a ≤ z + (((q - k : ℕ) : ℝ) * a + b') := by nlinarith [hz.1]
    rw [twoIntervalStep_add_le ha_le, twoIntervalPerm_add_le h₀ h₁ ha_le] at hzp
    have heq1 : z + (((q - k : ℕ) : ℝ) * a + b') - a = z + ((q - (k + 1) : ℕ) : ℝ) * a + b' := by
      have hsub : ((q - (k + 1) : ℕ) : ℝ) = ((q - k : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hkj]; push_cast; ring
      rw [hsub]; ring
    have heq2 : z + (((q - k : ℕ) : ℝ) * a + b') = z + ((q - k : ℕ) : ℝ) * a + b' := by ring
    rw [heq1, heq2, hzk, finset_image_perm_mul, ← mul_assoc, ← pow_succ'] at hzp
    exact hzp

private lemma euclid_b_lt_a_iterate {Sq : Type*} [DecidableEq Sq]
    {a b : ℝ} (hb : 0 < b) (hba : b < a) (h₀ h₁ : Equiv.Perm Sq)
    {E : ℝ → Finset Sq}
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 (a + b))),
      E (twoIntervalStep (a + b) b y) = (E y).image (twoIntervalPerm (a + b) b h₀ h₁ y)) :
    let q := Nat.floor (a / b)
    (∀ j ≤ q, ∀ᵐ z ∂(volume.restrict (Ico 0 (if j < q then b else a - (q : ℝ) * b))),
      E (z + (j : ℝ) * b) = (E z).image (h₀ ^ j)) := by
  intro q j hj
  have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast ((one_lt_div hb).mpr hba).le)
  have hqb : (q : ℝ) * b ≤ a :=
    (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg (by linarith) hb.le))
  have haq1 : a < ((q : ℝ) + 1) * b :=
    (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (a / b))
  have hstep_all : ∀ j < q, ∀ᵐ z ∂(volume.restrict (Ico 0 b)),
      E (z + (j : ℝ) * b) = (E z).image (h₀ ^ j) := by
    intro j hjl
    induction j with
    | zero =>
      filter_upwards with z
      simp [pow_zero]
    | succ k ih =>
      have hih := ih (by omega)
      have hsub_in : (fun z ↦ z + (k : ℝ) * b) '' Ico 0 b ⊆ Ico 0 (a + b) := by
        rw [image_add_Ico]
        have hk1 : (k : ℝ) + 1 ≤ q := by exact_mod_cast hjl.le
        have hk0 : 0 ≤ (k : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb.le
        intro x ⟨hx1, hx2⟩
        refine ⟨by linarith, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hk1 hb.le]
      have hpull := ae_restrict_shift_pullback (S := Ico 0 (a + b)) (T := Ico 0 b)
        (c := (k : ℝ) * b) measurableSet_Ico measurableSet_Ico hsub_in heq
      filter_upwards [ae_restrict_mem measurableSet_Ico, hih, hpull] with z hz hzk hzp
      have hk1 : (k : ℝ) + 1 ≤ q := by exact_mod_cast hjl.le
      have hlt_a : z + (k : ℝ) * b < a := by
        nlinarith [hz.2, mul_le_mul_of_nonneg_right hk1 hb.le]
      rw [twoIntervalStep_add_lt hlt_a, twoIntervalPerm_add_lt h₀ h₁ hlt_a] at hzp
      rw [show z + (k : ℝ) * b + b = z + ((k + 1 : ℕ) : ℝ) * b by push_cast; ring,
        hzk, finset_image_perm_mul, ← pow_succ'] at hzp
      exact hzp
  rcases lt_or_eq_of_le hj with hlt | rfl
  · simpa [hlt] using hstep_all j hlt
  · simp only [lt_self_iff_false, ↓reduceIte]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hprev := hstep_all m (by omega)
    have ha'_sub : Ico 0 (a - (q : ℝ) * b) ⊆ Ico 0 b := fun z ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩
    have hm1 : m + 1 = q := hm.symm
    have hsub_in : (fun z ↦ z + (m : ℝ) * b) '' Ico 0 (a - (q : ℝ) * b) ⊆ Ico 0 (a + b) := by
      rw [image_add_Ico]
      have hm_eq : (m : ℝ) + 1 = q := by exact_mod_cast hm1
      have hmq : (m : ℝ) * b + b = (q : ℝ) * b := by rw [← hm_eq]; ring
      have hm0 : 0 ≤ (m : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb.le
      intro x ⟨hx1, hx2⟩
      exact ⟨by linarith, by linarith⟩
    have hpull := ae_restrict_shift_pullback (S := Ico 0 (a + b))
      (T := Ico 0 (a - (q : ℝ) * b)) (c := (m : ℝ) * b)
      measurableSet_Ico measurableSet_Ico hsub_in heq
    have hprev' := ae_restrict_of_ae_restrict_of_subset ha'_sub hprev
    filter_upwards [ae_restrict_mem measurableSet_Ico, hprev', hpull] with z hz hzm hzp
    have hm_eq : (m : ℝ) + 1 = q := by exact_mod_cast hm1
    have hlt_a : z + (m : ℝ) * b < a := by nlinarith [hz.2]
    rw [twoIntervalStep_add_lt hlt_a, twoIntervalPerm_add_lt h₀ h₁ hlt_a] at hzp
    rw [show z + (m : ℝ) * b + b = z + (q : ℝ) * b by rw [← hm_eq]; ring,
      hzm, finset_image_perm_mul, ← pow_succ', hm1] at hzp
    exact hzp

/-- Accelerated Euclidean induction step when `S.a < S.b`, replacing `(a, b)` by `(a', b')`
with `b' = S.b - ⌊S.b / S.a⌋₊ * S.a` and `a' = S.a - b'`. -/
noncomputable def euclidStepLeft {Sq : Type*} [DecidableEq Sq] {g₀ g₁ : Equiv.Perm Sq}
    {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E) (hab : S.a < S.b) :
    EuclidState Sq g₀ g₁ E :=
  let q := Nat.floor (S.b / S.a)
  let b' := S.b - (q : ℝ) * S.a
  let a' := S.a - b'
  have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast ((one_lt_div S.ha).mpr hab).le)
  have hqb : (q : ℝ) * S.a ≤ S.b :=
    (le_div_iff₀ S.ha).mp (Nat.floor_le (div_nonneg S.hb.le S.ha.le))
  have hbq1 : S.b < ((q : ℝ) + 1) * S.a :=
    (div_lt_iff₀ S.ha).mp (Nat.lt_floor_add_one (S.b / S.a))
  have hba_irr : Irrational (S.b / S.a) := by
    rw [← inv_div S.a S.b]; exact irrational_inv_iff.mpr S.hirr
  have hb'_irr : Irrational (S.b / S.a - q) := irrational_sub_natCast_iff.mpr hba_irr
  have hb'0 : 0 < b' := by
    by_contra! hle
    have heq0 : b' = 0 := le_antisymm hle (sub_nonneg.mpr hqb)
    have hrat : S.b / S.a - q = 0 := by
      dsimp [b'] at heq0
      have : S.b = (q : ℝ) * S.a := by linarith
      rw [this, mul_div_cancel_right₀ _ S.ha.ne']; ring
    exact hb'_irr.ne_int 0 (by simpa using hrat)
  have ha'0 : 0 < a' := by dsimp [a', b']; linarith
  have ha'b'_irr : Irrational (a' / b') := by
    have h1 : a' / b' = (S.b / S.a - q)⁻¹ - 1 := by
      have hba : S.b / S.a - q = b' / S.a := by dsimp [b']; field_simp [S.ha.ne']
      dsimp [a']; rw [hba, inv_div]; field_simp [hb'0.ne']
    rw [h1]
    simpa using (irrational_sub_natCast_iff (n := 1)).mpr (irrational_inv_iff.mpr hb'_irr)
  let h₀' := S.h₁ ^ q * S.h₀
  let h₁' := S.h₁ ^ (q + 1) * S.h₀
  have hsub' : Subgroup.closure {h₀', h₁'} = Subgroup.closure {g₀, g₁} :=
    (closure_left_step S.h₀ S.h₁ q).trans S.hsub
  have hit := euclid_a_lt_b_iterate S.ha hab S.h₀ S.h₁ S.heq
  have heq' : ∀ᵐ z ∂(volume.restrict (Ico 0 (a' + b'))),
      E (twoIntervalStep (a' + b') b' z) =
        (E z).image (twoIntervalPerm (a' + b') b' h₀' h₁' z) := by
    have ha'b' : a' + b' = S.a := by dsimp [a']; ring
    rw [ha'b', (Ico_union_Ico_eq_Ico ha'0.le (by dsimp [a']; linarith)).symm,
      ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · have hitq := ae_restrict_of_ae_restrict_of_subset
        (show Ico 0 a' ⊆ Ico 0 S.a from fun z ⟨h1, h2⟩ ↦ ⟨h1, by dsimp [a'] at h2; linarith⟩)
        (hit q le_rfl)
      filter_upwards [ae_restrict_mem measurableSet_Ico, hitq] with z hz hzq
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hzq
      rw [← ha'b', twoIntervalStep_add_lt hz.2, twoIntervalPerm_add_lt h₀' h₁' hz.2]
      exact hzq
    · have hitq := ae_restrict_of_ae_restrict_of_subset
        (show Ico a' S.a ⊆ Ico 0 S.a from fun z ⟨h1, h2⟩ ↦ ⟨by dsimp [a'] at h1; linarith, h2⟩)
        (hit q le_rfl)
      have hsub_in : (fun z ↦ z + b') '' Ico a' S.a ⊆ Ico 0 (S.a + S.b) := by
        rw [image_add_Ico]; intro x ⟨hx1, hx2⟩
        exact ⟨by dsimp [a'] at hx1; linarith, by linarith⟩
      have hpull := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
        (T := Ico a' S.a) (c := b') measurableSet_Ico measurableSet_Ico hsub_in S.heq
      filter_upwards [ae_restrict_mem measurableSet_Ico, hitq, hpull] with z hz hzq hzp
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hzq
      have hzb'_ge : S.a ≤ z + b' := by dsimp [a'] at hz; linarith [hz.1]
      rw [twoIntervalStep_add_le hzb'_ge, twoIntervalPerm_add_le S.h₀ S.h₁ hzb'_ge] at hzp
      rw [← ha'b', twoIntervalStep_add_le hz.1, twoIntervalPerm_add_le h₀' h₁' hz.1,
        show z - a' = z + b' - S.a by dsimp [a']; ring, hzp, hzq, finset_image_perm_mul,
        show S.h₁ * (S.h₁ ^ q * S.h₀) = h₁' by dsimp [h₁']; rw [← mul_assoc, ← pow_succ']]
  let splitPiece (p : SkewPiece Sq) : List (SkewPiece Sq) :=
    if p.isLeft then
      [⟨true, p.offset, p.perm⟩, ⟨false, p.offset, p.perm⟩]
    else
      ⟨false, b' + p.offset, p.perm * (S.h₁ ^ q * S.h₀)⟩ ::
        (List.range q).flatMap fun j ↦
          [⟨true, ((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset,
              p.perm * (S.h₁ ^ (q - (j + 1)) * S.h₀)⟩,
           ⟨false, ((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset,
              p.perm * (S.h₁ ^ (q - (j + 1)) * S.h₀)⟩]
  have hsplit_cov : ∀ p ∈ S.pieces,
      (⋃ u ∈ splitPiece p, pieceImage a' b' u) = pieceImage S.a S.b p := by
    intro p _
    have ha'b' : a' + b' = S.a := by dsimp [a']; ring
    by_cases hL : p.isLeft
    · simp only [splitPiece, hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      ext x
      simp only [mem_iUnion, exists_prop, pieceImage_eq_Ico, hL, ↓reduceIte, mem_Ico]
      constructor
      · rintro ⟨u, rfl | rfl, hx⟩
        · exact ⟨hx.1, by linarith [hx.2]⟩
        · exact ⟨by linarith [hx.1], by linarith [hx.2, ha'b']⟩
      · intro ⟨hx1, hx2⟩
        rcases lt_or_ge x (a' + p.offset) with hlt | hge
        · exact ⟨⟨true, p.offset, p.perm⟩, Or.inl rfl, hx1, hlt⟩
        · exact ⟨⟨false, p.offset, p.perm⟩, Or.inr rfl, hge, by linarith⟩
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [splitPiece, hL', Bool.false_eq_true, ↓reduceIte]
      ext x
      simp only [mem_iUnion, List.mem_cons, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false, exists_prop]
      constructor
      · rintro ⟨u, rfl | ⟨j, hj, rfl | rfl⟩, hx⟩
        · rw [pieceImage_eq_Ico] at hx ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, hL', mem_Ico] at hx ⊢
          exact ⟨by linarith [hx.1], by linarith [hx.2, ha'b']⟩
        · rw [pieceImage_eq_Ico] at hx ⊢
          simp only [↓reduceIte, hL', Bool.false_eq_true, mem_Ico] at hx ⊢
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          have hjS : ((j : ℝ) + 1) * S.a + b' ≤ S.b := by
            have : ((j : ℝ) + 1) * S.a ≤ (q : ℝ) * S.a :=
              mul_le_mul_of_nonneg_right hj1 S.ha.le
            dsimp [b']; linarith
          push_cast at hx
          exact ⟨by nlinarith [hx.1], by linarith [hx.2, ha'b', hjS]⟩
        · rw [pieceImage_eq_Ico] at hx ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, hL', mem_Ico] at hx ⊢
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          have hjS : ((j : ℝ) + 1) * S.a + b' ≤ S.b := by
            have : ((j : ℝ) + 1) * S.a ≤ (q : ℝ) * S.a :=
              mul_le_mul_of_nonneg_right hj1 S.ha.le
            dsimp [b']; linarith
          push_cast at hx
          exact ⟨by dsimp [a'] at hx; nlinarith [hx.1], by linarith [hx.2, ha'b', hjS]⟩
      · intro hx
        rw [pieceImage_eq_Ico] at hx
        simp only [hL', Bool.false_eq_true, ↓reduceIte, mem_Ico] at hx
        rcases lt_or_ge x (S.a + b' + p.offset) with hlt0 | hge0
        · refine ⟨⟨false, b' + p.offset, p.perm * (S.h₁ ^ q * S.h₀)⟩, Or.inl rfl, ?_⟩
          rw [pieceImage_eq_Ico]
          simp only [Bool.false_eq_true, ↓reduceIte, mem_Ico]
          exact ⟨by dsimp [a']; linarith [hx.1], by linarith [ha'b']⟩
        · let j := Nat.floor ((x - (S.a + b' + p.offset)) / S.a)
          have hj_nonneg : 0 ≤ (x - (S.a + b' + p.offset)) / S.a :=
            div_nonneg (sub_nonneg.mpr hge0) S.ha.le
          have hj_lt : j < q := by
            have hle : (j : ℝ) ≤ (x - (S.a + b' + p.offset)) / S.a := Nat.floor_le hj_nonneg
            have hlt1 : (x - (S.a + b' + p.offset)) / S.a < q := by
              rw [div_lt_iff₀ S.ha]; dsimp [b'] at hx ⊢; linarith [hx.2]
            exact_mod_cast hle.trans_lt hlt1
          have hj_lo : (j : ℝ) * S.a ≤ x - (S.a + b' + p.offset) :=
            (le_div_iff₀ S.ha).mp (Nat.floor_le hj_nonneg)
          have hj_hi : x - (S.a + b' + p.offset) < ((j : ℝ) + 1) * S.a :=
            (div_lt_iff₀ S.ha).mp (Nat.lt_floor_add_one _)
          rcases lt_or_ge x (a' + (((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset)) with hltj | hgej
          · refine ⟨⟨true, ((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset,
                p.perm * (S.h₁ ^ (q - (j + 1)) * S.h₀)⟩,
              Or.inr ⟨j, hj_lt, Or.inl rfl⟩, ?_⟩
            rw [pieceImage_eq_Ico]; simp only [↓reduceIte, mem_Ico]; push_cast
            exact ⟨by linarith, by simpa using hltj⟩
          · refine ⟨⟨false, ((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset,
                p.perm * (S.h₁ ^ (q - (j + 1)) * S.h₀)⟩,
              Or.inr ⟨j, hj_lt, Or.inr rfl⟩, ?_⟩
            rw [pieceImage_eq_Ico]; simp only [Bool.false_eq_true, ↓reduceIte, mem_Ico]; push_cast
            exact ⟨by simpa using hgej, by linarith [ha'b']⟩
  have hsplit_disj : ∀ p ∈ S.pieces,
      (splitPiece p).Pairwise fun u v ↦ Disjoint (pieceImage a' b' u) (pieceImage a' b' v) := by
    intro p _
    have ha'b' : a' + b' = S.a := by dsimp [a']; ring
    by_cases hL : p.isLeft
    · simp only [splitPiece, hL, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨fun v hv ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hv
      subst hv
      rw [pieceImage_eq_Ico, pieceImage_eq_Ico]
      simp only [↓reduceIte, Bool.false_eq_true, disjoint_left, mem_Ico]
      intro x hx1 hx2; linarith [hx1.2, hx2.1]
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [splitPiece, hL', Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with ⟨j, _, rfl | rfl⟩ <;>
        · rw [pieceImage_eq_Ico, pieceImage_eq_Ico]
          simp only [↓reduceIte, Bool.false_eq_true, disjoint_left, mem_Ico]
          intro x hx1 hx2
          have hj0 : (0 : ℝ) ≤ j := by positivity
          push_cast at hx2
          nlinarith [hx1.2, hx2.1, ha'b']
      · refine pairwise_flatMap_disjoint (List.range q)
          (fun j ↦
            [⟨true, ((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset,
                p.perm * (S.h₁ ^ (q - (j + 1)) * S.h₀)⟩,
             ⟨false, ((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset,
                p.perm * (S.h₁ ^ (q - (j + 1)) * S.h₀)⟩])
          (fun j ↦ Ico (((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset)
            (((j + 2 : ℕ) : ℝ) * S.a + b' + p.offset))
          (pieceImage a' b') ?_ ?_ ?_
        · rw [List.pairwise_iff_getElem]
          intro i k hi hk hik
          have hik1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
          simp only [List.getElem_range, disjoint_left, mem_Ico]
          intro x hx1 hx2; push_cast at hx1 hx2; nlinarith [hx1.2, hx2.1]
        · intro j _
          rw [List.pairwise_cons]
          refine ⟨fun v hv ↦ ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton] at hv
          subst hv
          rw [pieceImage_eq_Ico, pieceImage_eq_Ico]
          simp only [↓reduceIte, Bool.false_eq_true, disjoint_left, mem_Ico]
          intro x hx1 hx2; linarith [hx1.2, hx2.1]
        · intro j _ u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;>
          · rw [pieceImage_eq_Ico]; simp only [↓reduceIte, Bool.false_eq_true]
            intro x ⟨hx1, hx2⟩
            push_cast at hx1 hx2 ⊢
            exact ⟨by linarith [hb'0], by linarith [ha'b', hb'0]⟩
  have hsplit_eq : ∀ p ∈ S.pieces, ∀ u ∈ splitPiece p,
      ∀ᵐ z ∂(volume.restrict (pieceInterval a' b' u.isLeft)),
        E (z + u.offset) = (E z).image u.perm := by
    intro p hp u hu
    have hpeq := S.hpiece_eq p hp
    have ha'b' : a' + b' = S.a := by dsimp [a']; ring
    by_cases hL : p.isLeft
    · simp only [splitPiece, hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
      have hI0 : pieceInterval S.a S.b p.isLeft = Ico 0 S.a := by simp [pieceInterval, hL]
      rw [hI0] at hpeq
      rcases hu with rfl | rfl
      · simp only [pieceInterval, ↓reduceIte]
        exact ae_restrict_of_ae_restrict_of_subset
          (show Ico 0 a' ⊆ Ico 0 S.a from fun z ⟨h1, h2⟩ ↦ ⟨h1, by dsimp [a'] at h2; linarith⟩)
          hpeq
      · simp only [pieceInterval, Bool.false_eq_true, ↓reduceIte]
        exact ae_restrict_of_ae_restrict_of_subset
          (show Ico a' (a' + b') ⊆ Ico 0 S.a from
            fun z ⟨h1, h2⟩ ↦ ⟨by dsimp [a'] at h1; linarith, by linarith⟩)
          hpeq
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [splitPiece, hL', Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at hu
      have hI1 : pieceInterval S.a S.b p.isLeft = Ico S.a (S.a + S.b) := by
        simp [pieceInterval, hL']
      rw [hI1] at hpeq
      rcases hu with rfl | ⟨j, hj, rfl | rfl⟩
      · have hsub1 : (fun z ↦ z + b') '' Ico a' (a' + b') ⊆ Ico S.a (S.a + S.b) := by
          rw [image_add_Ico]; intro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        have hpull := ae_restrict_shift_pullback (S := Ico S.a (S.a + S.b))
          (T := Ico a' (a' + b')) (c := b') measurableSet_Ico measurableSet_Ico hsub1 hpeq
        have hitq := ae_restrict_of_ae_restrict_of_subset
          (show Ico a' (a' + b') ⊆ Ico 0 S.a from
            fun z ⟨h1, h2⟩ ↦ ⟨by dsimp [a'] at h1; linarith, by linarith⟩)
          (hit q le_rfl)
        filter_upwards [hpull, hitq] with z hzp hzq
        rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hzq
        rw [show z + (b' + p.offset) = (z + b') + p.offset by ring, hzp, hzq,
          finset_image_perm_mul]
      · have hsub1 : (fun z ↦ z + (((j + 1 : ℕ) : ℝ) * S.a + b')) '' Ico 0 a' ⊆
            Ico S.a (S.a + S.b) := by
          rw [image_add_Ico]
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          intro x ⟨h1, h2⟩; push_cast at h1 h2; dsimp [a'] at h2
          exact ⟨by nlinarith, by nlinarith [mul_le_mul_of_nonneg_right hj1 S.ha.le]⟩
        have hpull := ae_restrict_shift_pullback (S := Ico S.a (S.a + S.b))
          (T := Ico 0 a') (c := ((j + 1 : ℕ) : ℝ) * S.a + b')
          measurableSet_Ico measurableSet_Ico hsub1 hpeq
        have hitj := ae_restrict_of_ae_restrict_of_subset
          (show Ico 0 a' ⊆ Ico 0 S.a from fun z ⟨h1, h2⟩ ↦ ⟨h1, by dsimp [a'] at h2; linarith⟩)
          (hit (q - (j + 1)) (by omega))
        have hsub_nat : ((q - (q - (j + 1)) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : q - (q - (j + 1)) = j + 1)
        filter_upwards [hpull, hitj] with z hzp hzj
        rw [hsub_nat, add_assoc] at hzj
        rw [show z + (((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset) =
            (z + (((j + 1 : ℕ) : ℝ) * S.a + b')) + p.offset by ring,
          hzp, hzj, finset_image_perm_mul]
      · have hsub1 : (fun z ↦ z + (((j + 1 : ℕ) : ℝ) * S.a + b')) '' Ico a' (a' + b') ⊆
            Ico S.a (S.a + S.b) := by
          rw [image_add_Ico]
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          intro x ⟨h1, h2⟩; push_cast at h1 h2; dsimp [a'] at h1
          exact ⟨by nlinarith, by nlinarith [mul_le_mul_of_nonneg_right hj1 S.ha.le]⟩
        have hpull := ae_restrict_shift_pullback (S := Ico S.a (S.a + S.b))
          (T := Ico a' (a' + b')) (c := ((j + 1 : ℕ) : ℝ) * S.a + b')
          measurableSet_Ico measurableSet_Ico hsub1 hpeq
        have hitj := ae_restrict_of_ae_restrict_of_subset
          (show Ico a' (a' + b') ⊆ Ico 0 S.a from
            fun z ⟨h1, h2⟩ ↦ ⟨by dsimp [a'] at h1; linarith, by linarith⟩)
          (hit (q - (j + 1)) (by omega))
        have hsub_nat : ((q - (q - (j + 1)) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : q - (q - (j + 1)) = j + 1)
        filter_upwards [hpull, hitj] with z hzp hzj
        rw [hsub_nat, add_assoc] at hzj
        rw [show z + (((j + 1 : ℕ) : ℝ) * S.a + b' + p.offset) =
            (z + (((j + 1 : ℕ) : ℝ) * S.a + b')) + p.offset by ring,
          hzp, hzj, finset_image_perm_mul]
  { a := a'
    b := b'
    ha := ha'0
    hb := hb'0
    hirr := ha'b'_irr
    h₀ := h₀'
    h₁ := h₁'
    hsub := hsub'
    heq := heq'
    pieces := S.pieces.flatMap splitPiece
    hpiece_sub := by
      intro u hu
      rw [List.mem_flatMap] at hu
      rcases hu with ⟨p, hp, hup⟩
      have hsub_p := S.hpiece_sub p hp
      rw [← hsplit_cov p hp] at hsub_p
      exact (subset_iUnion₂ (s := fun v _ ↦ pieceImage a' b' v) u hup).trans hsub_p
    hpiece_eq := by
      intro u hu
      rw [List.mem_flatMap] at hu
      rcases hu with ⟨p, hp, hup⟩
      exact hsplit_eq p hp u hup
    hpiece_disj := pairwise_flatMap_disjoint S.pieces splitPiece (pieceImage S.a S.b)
      (pieceImage a' b') S.hpiece_disj hsplit_disj fun p hp u hup ↦ by
        rw [← hsplit_cov p hp]
        exact subset_iUnion₂ (s := fun v _ ↦ pieceImage a' b' v) u hup
    hpiece_cov := by
      rw [iUnion_flatMap_eq S.pieces splitPiece (pieceImage S.a S.b) (pieceImage a' b') hsplit_cov]
      exact S.hpiece_cov }

/-- Accelerated Euclidean induction step when `S.b < S.a`, replacing `(a, b)` by `(a', b')`
with `a' = S.a - ⌊S.a / S.b⌋₊ * S.b` and `b' = S.b - a'`. -/
noncomputable def euclidStepRight {Sq : Type*} [DecidableEq Sq] {g₀ g₁ : Equiv.Perm Sq}
    {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E) (hba : S.b < S.a) :
    EuclidState Sq g₀ g₁ E :=
  let q := Nat.floor (S.a / S.b)
  let a' := S.a - (q : ℝ) * S.b
  let b' := S.b - a'
  have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast ((one_lt_div S.hb).mpr hba).le)
  have hqb : (q : ℝ) * S.b ≤ S.a :=
    (le_div_iff₀ S.hb).mp (Nat.floor_le (div_nonneg S.ha.le S.hb.le))
  have haq1 : S.a < ((q : ℝ) + 1) * S.b :=
    (div_lt_iff₀ S.hb).mp (Nat.lt_floor_add_one (S.a / S.b))
  have ha'_irr : Irrational (S.a / S.b - q) := irrational_sub_natCast_iff.mpr S.hirr
  have ha'0 : 0 < a' := by
    by_contra! hle
    have heq0 : a' = 0 := le_antisymm hle (sub_nonneg.mpr hqb)
    have hrat : S.a / S.b - q = 0 := by
      dsimp [a'] at heq0
      have : S.a = (q : ℝ) * S.b := by linarith
      rw [this, mul_div_cancel_right₀ _ S.hb.ne']; ring
    exact ha'_irr.ne_int 0 (by simpa using hrat)
  have hb'0 : 0 < b' := by dsimp [b', a']; linarith
  have ha'b'_irr : Irrational (a' / b') := by
    have h1 : a' / b' = (1 - (S.a / S.b - q))⁻¹ - 1 := by
      have habq : S.a / S.b - q = a' / S.b := by dsimp [a']; field_simp [S.hb.ne']
      have hsb : S.b - a' ≠ 0 := by dsimp [b'] at hb'0; exact hb'0.ne'
      dsimp [b']; rw [habq, one_sub_div S.hb.ne', inv_div]; field_simp [hsb]; ring
    rw [h1]
    have h1m : Irrational ((1 : ℤ) - (S.a / S.b - q)) := irrational_intCast_sub_iff.mpr ha'_irr
    simpa using (irrational_sub_natCast_iff (n := 1)).mpr (irrational_inv_iff.mpr h1m)
  let h₀' := S.h₁ * S.h₀ ^ (q + 1)
  let h₁' := S.h₁ * S.h₀ ^ q
  have hsub' : Subgroup.closure {h₀', h₁'} = Subgroup.closure {g₀, g₁} :=
    (closure_right_step S.h₀ S.h₁ q).trans S.hsub
  have hit := euclid_b_lt_a_iterate S.hb hba S.h₀ S.h₁ S.heq
  have hitq : ∀ᵐ z ∂(volume.restrict (Ico 0 a')),
      E (z + (q : ℝ) * S.b) = (E z).image (S.h₀ ^ q) := by
    have h := hit q le_rfl
    dsimp only [q] at h
    simp only [lt_self_iff_false, ↓reduceIte] at h
    exact h
  have hitq_right : ∀ᵐ z ∂(volume.restrict (Ico a' S.b)),
      E (z + (q : ℝ) * S.b) = (E z).image (S.h₀ ^ q) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hm_lt : m < q := by omega
    have hprev := hit m (by omega)
    dsimp only [q] at hm_lt
    simp only [hm_lt, ↓reduceIte] at hprev
    have hprev' := ae_restrict_of_ae_restrict_of_subset
      (show Ico a' S.b ⊆ Ico 0 S.b from fun z ⟨h1, h2⟩ ↦ ⟨by dsimp [a'] at h1; linarith, h2⟩)
      hprev
    have hm1 : m + 1 = q := hm.symm
    have hsub_in : (fun z ↦ z + (m : ℝ) * S.b) '' Ico a' S.b ⊆ Ico 0 (S.a + S.b) := by
      rw [image_add_Ico]
      have hm_eq : (m : ℝ) + 1 = q := by exact_mod_cast hm1
      have hmq : (m : ℝ) * S.b + S.b = (q : ℝ) * S.b := by rw [← hm_eq]; ring
      have hm0 : 0 ≤ (m : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
      intro x ⟨hx1, hx2⟩
      exact ⟨by dsimp [a'] at hx1; linarith, by linarith⟩
    have hpull := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
      (T := Ico a' S.b) (c := (m : ℝ) * S.b) measurableSet_Ico measurableSet_Ico hsub_in S.heq
    filter_upwards [ae_restrict_mem measurableSet_Ico, hprev', hpull] with z hz hzm hzp
    have hm_eq : (m : ℝ) + 1 = q := by exact_mod_cast hm1
    have hlt_a : z + (m : ℝ) * S.b < S.a := by nlinarith [hz.2]
    rw [twoIntervalStep_add_lt hlt_a, twoIntervalPerm_add_lt S.h₀ S.h₁ hlt_a] at hzp
    rw [show z + (m : ℝ) * S.b + S.b = z + (q : ℝ) * S.b by rw [← hm_eq]; ring,
      hzm, finset_image_perm_mul, ← pow_succ', hm1] at hzp
    exact hzp
  have hitq1 : ∀ᵐ z ∂(volume.restrict (Ico 0 a')),
      E (z + ((q + 1 : ℕ) : ℝ) * S.b) = (E z).image (S.h₀ ^ (q + 1)) := by
    have hsub_in : (fun z ↦ z + (q : ℝ) * S.b) '' Ico 0 a' ⊆ Ico 0 (S.a + S.b) := by
      rw [image_add_Ico]
      have hq0 : 0 ≤ (q : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
      intro x ⟨hx1, hx2⟩; dsimp [a'] at hx2; exact ⟨by linarith, by linarith⟩
    have hpull := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
      (T := Ico 0 a') (c := (q : ℝ) * S.b) measurableSet_Ico measurableSet_Ico hsub_in S.heq
    filter_upwards [ae_restrict_mem measurableSet_Ico, hitq, hpull] with z hz hzq hzp
    have hlt_a : z + (q : ℝ) * S.b < S.a := by dsimp [a'] at hz; linarith [hz.2]
    rw [twoIntervalStep_add_lt hlt_a, twoIntervalPerm_add_lt S.h₀ S.h₁ hlt_a] at hzp
    rw [show z + (q : ℝ) * S.b + S.b = z + ((q + 1 : ℕ) : ℝ) * S.b by push_cast; ring,
      hzq, finset_image_perm_mul, ← pow_succ'] at hzp
    exact hzp
  have heq' : ∀ᵐ z ∂(volume.restrict (Ico 0 (a' + b'))),
      E (twoIntervalStep (a' + b') b' z) =
        (E z).image (twoIntervalPerm (a' + b') b' h₀' h₁' z) := by
    have ha'b' : a' + b' = S.b := by dsimp [b']; ring
    rw [ha'b', (Ico_union_Ico_eq_Ico ha'0.le (by dsimp [a']; linarith)).symm,
      ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · have hsub_in : (fun z ↦ z + ((q + 1 : ℕ) : ℝ) * S.b) '' Ico 0 a' ⊆
          Ico 0 (S.a + S.b) := by
        rw [image_add_Ico]
        have hq0 : 0 ≤ ((q + 1 : ℕ) : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
        intro x ⟨hx1, hx2⟩; push_cast at hx1 hx2; dsimp [a'] at hx2
        exact ⟨by linarith, by linarith⟩
      have hpull := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
        (T := Ico 0 a') (c := ((q + 1 : ℕ) : ℝ) * S.b)
        measurableSet_Ico measurableSet_Ico hsub_in S.heq
      filter_upwards [ae_restrict_mem measurableSet_Ico, hitq1, hpull] with z hz hzq1 hzp
      have hge_a : S.a ≤ z + ((q + 1 : ℕ) : ℝ) * S.b := by push_cast; linarith [hz.1]
      rw [twoIntervalStep_add_le hge_a, twoIntervalPerm_add_le S.h₀ S.h₁ hge_a] at hzp
      rw [twoIntervalStep_of_lt (by dsimp [b']; linarith [hz.2]),
        twoIntervalPerm_of_lt h₀' h₁' (by dsimp [b']; linarith [hz.2]),
        show z + b' = z + ((q + 1 : ℕ) : ℝ) * S.b - S.a by dsimp [b', a']; push_cast; ring,
        hzp, hzq1, finset_image_perm_mul]
    · have hsub_in : (fun z ↦ z + (q : ℝ) * S.b) '' Ico a' S.b ⊆ Ico 0 (S.a + S.b) := by
        rw [image_add_Ico]
        have hq0 : 0 ≤ (q : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
        intro x ⟨hx1, hx2⟩; exact ⟨by linarith, by linarith⟩
      have hpull := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
        (T := Ico a' S.b) (c := (q : ℝ) * S.b) measurableSet_Ico measurableSet_Ico hsub_in S.heq
      filter_upwards [ae_restrict_mem measurableSet_Ico, hitq_right, hpull] with z hz hzq hzp
      have hge_a : S.a ≤ z + (q : ℝ) * S.b := by dsimp [a'] at hz; linarith [hz.1]
      rw [twoIntervalStep_add_le hge_a, twoIntervalPerm_add_le S.h₀ S.h₁ hge_a] at hzp
      rw [twoIntervalStep_of_le (by dsimp [b']; linarith [hz.1]),
        twoIntervalPerm_of_le h₀' h₁' (by dsimp [b']; linarith [hz.1]),
        show z + b' - S.b = z + (q : ℝ) * S.b - S.a by dsimp [b', a']; ring,
        hzp, hzq, finset_image_perm_mul]
  let splitPiece (p : SkewPiece Sq) : List (SkewPiece Sq) :=
    if p.isLeft then
      ⟨true, (q : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ q⟩ ::
        (List.range q).flatMap fun (j : ℕ) ↦
          [⟨true, (j : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ j⟩,
           ⟨false, (j : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ j⟩]
    else
      [⟨false, (q : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ q⟩,
       ⟨true, ((q + 1 : ℕ) : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ (q + 1)⟩]
  have hsplit_cov : ∀ p ∈ S.pieces,
      (⋃ u ∈ splitPiece p, pieceImage a' b' u) = pieceImage S.a S.b p := by
    intro p _
    have ha'b' : a' + b' = S.b := by dsimp [b']; ring
    by_cases hL : p.isLeft
    · simp only [splitPiece, hL, ↓reduceIte]
      ext x
      simp only [mem_iUnion, List.mem_cons, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false, exists_prop]
      constructor
      · rintro ⟨u, rfl | ⟨j, hj, rfl | rfl⟩, hx⟩
        · rw [pieceImage_eq_Ico] at hx ⊢
          simp only [↓reduceIte, hL, mem_Ico] at hx ⊢
          have hqb0 : 0 ≤ (q : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
          exact ⟨by linarith [hx.1], by dsimp [a'] at hx; linarith [hx.2]⟩
        · rw [pieceImage_eq_Ico] at hx ⊢
          simp only [↓reduceIte, hL, mem_Ico] at hx ⊢
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          have hjS : ((j : ℝ) + 1) * S.b ≤ S.a := by
            have : ((j : ℝ) + 1) * S.b ≤ (q : ℝ) * S.b :=
              mul_le_mul_of_nonneg_right hj1 S.hb.le
            linarith
          exact ⟨by nlinarith [hx.1], by linarith [hx.2, ha'b', hjS]⟩
        · rw [pieceImage_eq_Ico] at hx ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, hL, mem_Ico] at hx ⊢
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          have hjS : ((j : ℝ) + 1) * S.b ≤ S.a := by
            have : ((j : ℝ) + 1) * S.b ≤ (q : ℝ) * S.b :=
              mul_le_mul_of_nonneg_right hj1 S.hb.le
            linarith
          exact ⟨by nlinarith [hx.1], by linarith [hx.2, ha'b', hjS]⟩
      · intro hx
        rw [pieceImage_eq_Ico] at hx
        simp only [hL, ↓reduceIte, mem_Ico] at hx
        rcases le_or_gt ((q : ℝ) * S.b + p.offset) x with hge_q | hlt_q
        · refine ⟨⟨true, (q : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ q⟩, Or.inl rfl, ?_⟩
          rw [pieceImage_eq_Ico]; simp only [↓reduceIte, mem_Ico]
          exact ⟨hge_q, by dsimp [a']; linarith [hx.2]⟩
        · let j := Nat.floor ((x - p.offset) / S.b)
          have hj_nonneg : 0 ≤ (x - p.offset) / S.b := div_nonneg (sub_nonneg.mpr hx.1) S.hb.le
          have hj_lt : j < q := by
            have hle : (j : ℝ) ≤ (x - p.offset) / S.b := Nat.floor_le hj_nonneg
            have hlt1 : (x - p.offset) / S.b < q := (div_lt_iff₀ S.hb).mpr (by linarith)
            exact_mod_cast hle.trans_lt hlt1
          have hj_lo : (j : ℝ) * S.b ≤ x - p.offset :=
            (le_div_iff₀ S.hb).mp (Nat.floor_le hj_nonneg)
          have hj_hi : x - p.offset < ((j : ℝ) + 1) * S.b :=
            (div_lt_iff₀ S.hb).mp (Nat.lt_floor_add_one _)
          rcases lt_or_ge x (a' + ((j : ℝ) * S.b + p.offset)) with hltj | hgej
          · refine ⟨⟨true, (j : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ j⟩,
              Or.inr ⟨j, hj_lt, Or.inl rfl⟩, ?_⟩
            rw [pieceImage_eq_Ico]; simp only [↓reduceIte, mem_Ico]
            exact ⟨by linarith, hltj⟩
          · refine ⟨⟨false, (j : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ j⟩,
              Or.inr ⟨j, hj_lt, Or.inr rfl⟩, ?_⟩
            rw [pieceImage_eq_Ico]; simp only [Bool.false_eq_true, ↓reduceIte, mem_Ico]
            exact ⟨hgej, by linarith [ha'b']⟩
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [splitPiece, hL', Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false]
      ext x
      simp only [mem_iUnion, exists_prop, pieceImage_eq_Ico, hL', Bool.false_eq_true, ↓reduceIte,
        mem_Ico]
      constructor
      · rintro ⟨u, rfl | rfl, hx⟩
        · exact ⟨by dsimp [a'] at hx; linarith [hx.1], by linarith [hx.2, ha'b']⟩
        · push_cast at hx
          exact ⟨by dsimp [b'] at hx; linarith [hx.1], by dsimp [a'] at hx; linarith [hx.2]⟩
      · intro ⟨hx1, hx2⟩
        rcases lt_or_ge x (S.a + b' + p.offset) with hlt | hge
        · exact ⟨⟨false, (q : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ q⟩, Or.inl rfl,
            by dsimp [a']; linarith, by linarith [ha'b']⟩
        · exact ⟨⟨true, ((q + 1 : ℕ) : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ (q + 1)⟩,
            Or.inr rfl, by push_cast; dsimp [b'] at hge; linarith,
            by push_cast; dsimp [a']; linarith⟩
  have hsplit_disj : ∀ p ∈ S.pieces,
      (splitPiece p).Pairwise fun u v ↦ Disjoint (pieceImage a' b' u) (pieceImage a' b' v) := by
    intro p _
    have ha'b' : a' + b' = S.b := by dsimp [b']; ring
    by_cases hL : p.isLeft
    · simp only [splitPiece, hL, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with ⟨j, hj, rfl | rfl⟩ <;>
        · rw [pieceImage_eq_Ico, pieceImage_eq_Ico]
          simp only [↓reduceIte, Bool.false_eq_true, disjoint_left, mem_Ico]
          intro x hx1 hx2
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast List.mem_range.mp hj
          nlinarith [hx1.1, hx2.2, ha'b']
      · refine pairwise_flatMap_disjoint (List.range q)
          (fun (j : ℕ) ↦
            [⟨true, (j : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ j⟩,
             ⟨false, (j : ℝ) * S.b + p.offset, p.perm * S.h₀ ^ j⟩])
          (fun j ↦ Ico ((j : ℝ) * S.b + p.offset) (((j : ℝ) + 1) * S.b + p.offset))
          (pieceImage a' b') ?_ ?_ ?_
        · rw [List.pairwise_iff_getElem]
          intro i k hi hk hik
          have hik1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
          simp only [List.getElem_range, disjoint_left, mem_Ico]
          intro x hx1 hx2; nlinarith [hx1.2, hx2.1]
        · intro j _
          rw [List.pairwise_cons]
          refine ⟨fun v hv ↦ ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton] at hv
          subst hv
          rw [pieceImage_eq_Ico, pieceImage_eq_Ico]
          simp only [↓reduceIte, Bool.false_eq_true, disjoint_left, mem_Ico]
          intro x hx1 hx2; linarith [hx1.2, hx2.1]
        · intro j _ u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;>
          · rw [pieceImage_eq_Ico]; simp only [↓reduceIte, Bool.false_eq_true]
            intro x ⟨hx1, hx2⟩; exact ⟨by linarith, by linarith [ha'b']⟩
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [splitPiece, hL', Bool.false_eq_true, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨fun v hv ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hv
      subst hv
      rw [pieceImage_eq_Ico, pieceImage_eq_Ico]
      simp only [Bool.false_eq_true, ↓reduceIte, disjoint_left, mem_Ico]
      intro x hx1 hx2; push_cast at hx2; linarith [hx1.2, hx2.1, ha'b']
  have hsplit_eq : ∀ p ∈ S.pieces, ∀ u ∈ splitPiece p,
      ∀ᵐ z ∂(volume.restrict (pieceInterval a' b' u.isLeft)),
        E (z + u.offset) = (E z).image u.perm := by
    intro p hp u hu
    have hpeq := S.hpiece_eq p hp
    have ha'b' : a' + b' = S.b := by dsimp [b']; ring
    by_cases hL : p.isLeft
    · simp only [splitPiece, hL, ↓reduceIte, List.mem_cons, List.mem_flatMap,
        List.mem_range, List.not_mem_nil, or_false] at hu
      have hI0 : pieceInterval S.a S.b p.isLeft = Ico 0 S.a := by simp [pieceInterval, hL]
      rw [hI0] at hpeq
      rcases hu with rfl | ⟨j, hj, rfl | rfl⟩
      · have hsub1 : (fun z ↦ z + (q : ℝ) * S.b) '' Ico 0 a' ⊆ Ico 0 S.a := by
          rw [image_add_Ico]
          have hq0 : 0 ≤ (q : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
          intro x ⟨h1, h2⟩; exact ⟨by linarith, by dsimp [a'] at h2; linarith⟩
        have hpull := ae_restrict_shift_pullback (S := Ico 0 S.a)
          (T := Ico 0 a') (c := (q : ℝ) * S.b) measurableSet_Ico measurableSet_Ico hsub1 hpeq
        filter_upwards [hpull, hitq] with z hzp hzq
        rw [show z + ((q : ℝ) * S.b + p.offset) = (z + (q : ℝ) * S.b) + p.offset by ring,
          hzp, hzq, finset_image_perm_mul]
      · have hsub1 : (fun z ↦ z + (j : ℝ) * S.b) '' Ico 0 a' ⊆ Ico 0 S.a := by
          rw [image_add_Ico]
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          have hj0 : 0 ≤ (j : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
          intro x ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩
        have hpull := ae_restrict_shift_pullback (S := Ico 0 S.a)
          (T := Ico 0 a') (c := (j : ℝ) * S.b) measurableSet_Ico measurableSet_Ico hsub1 hpeq
        have hitj := hit j (by omega)
        dsimp only [q] at hj
        simp only [hj, ↓reduceIte] at hitj
        have hitj' := ae_restrict_of_ae_restrict_of_subset
          (show Ico 0 a' ⊆ Ico 0 S.b from fun z ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩) hitj
        filter_upwards [hpull, hitj'] with z hzp hzj
        rw [show z + ((j : ℝ) * S.b + p.offset) = (z + (j : ℝ) * S.b) + p.offset by ring,
          hzp, hzj, finset_image_perm_mul]
      · have hsub1 : (fun z ↦ z + (j : ℝ) * S.b) '' Ico a' (a' + b') ⊆ Ico 0 S.a := by
          rw [image_add_Ico]
          have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
          have hj0 : 0 ≤ (j : ℝ) * S.b := mul_nonneg (Nat.cast_nonneg _) S.hb.le
          intro x ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith [ha'b']⟩
        have hpull := ae_restrict_shift_pullback (S := Ico 0 S.a)
          (T := Ico a' (a' + b')) (c := (j : ℝ) * S.b)
          measurableSet_Ico measurableSet_Ico hsub1 hpeq
        have hitj := hit j (by omega)
        dsimp only [q] at hj
        simp only [hj, ↓reduceIte] at hitj
        have hitj' := ae_restrict_of_ae_restrict_of_subset
          (show Ico a' (a' + b') ⊆ Ico 0 S.b from
            fun z ⟨h1, h2⟩ ↦ ⟨by linarith [ha'0], by linarith [ha'b']⟩) hitj
        filter_upwards [hpull, hitj'] with z hzp hzj
        rw [show z + ((j : ℝ) * S.b + p.offset) = (z + (j : ℝ) * S.b) + p.offset by ring,
          hzp, hzj, finset_image_perm_mul]
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [splitPiece, hL', Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      have hI1 : pieceInterval S.a S.b p.isLeft = Ico S.a (S.a + S.b) := by
        simp [pieceInterval, hL']
      rw [hI1] at hpeq
      rcases hu with rfl | rfl
      · have hsub1 : (fun z ↦ z + (q : ℝ) * S.b) '' Ico a' (a' + b') ⊆ Ico S.a (S.a + S.b) := by
          rw [image_add_Ico]; intro x ⟨h1, h2⟩
          exact ⟨by dsimp [a'] at h1; linarith, by linarith [ha'b']⟩
        have hpull := ae_restrict_shift_pullback (S := Ico S.a (S.a + S.b))
          (T := Ico a' (a' + b')) (c := (q : ℝ) * S.b)
          measurableSet_Ico measurableSet_Ico hsub1 hpeq
        have hitqr := ae_restrict_of_ae_restrict_of_subset
          (show Ico a' (a' + b') ⊆ Ico a' S.b from fun z ⟨h1, h2⟩ ↦ ⟨h1, by linarith [ha'b']⟩)
          hitq_right
        filter_upwards [hpull, hitqr] with z hzp hzq
        rw [show z + ((q : ℝ) * S.b + p.offset) = (z + (q : ℝ) * S.b) + p.offset by ring,
          hzp, hzq, finset_image_perm_mul]
      · have hsub1 : (fun z ↦ z + ((q + 1 : ℕ) : ℝ) * S.b) '' Ico 0 a' ⊆
            Ico S.a (S.a + S.b) := by
          rw [image_add_Ico]; intro x ⟨h1, h2⟩; push_cast at h1 h2; dsimp [a'] at h2
          exact ⟨by linarith, by linarith⟩
        have hpull := ae_restrict_shift_pullback (S := Ico S.a (S.a + S.b))
          (T := Ico 0 a') (c := ((q + 1 : ℕ) : ℝ) * S.b)
          measurableSet_Ico measurableSet_Ico hsub1 hpeq
        filter_upwards [hpull, hitq1] with z hzp hzq1
        rw [show z + (((q + 1 : ℕ) : ℝ) * S.b + p.offset) =
            (z + ((q + 1 : ℕ) : ℝ) * S.b) + p.offset by ring,
          hzp, hzq1, finset_image_perm_mul]
  { a := a'
    b := b'
    ha := ha'0
    hb := hb'0
    hirr := ha'b'_irr
    h₀ := h₀'
    h₁ := h₁'
    hsub := hsub'
    heq := heq'
    pieces := S.pieces.flatMap splitPiece
    hpiece_sub := by
      intro u hu
      rw [List.mem_flatMap] at hu
      rcases hu with ⟨p, hp, hup⟩
      have hsub_p := S.hpiece_sub p hp
      rw [← hsplit_cov p hp] at hsub_p
      exact (subset_iUnion₂ (s := fun v _ ↦ pieceImage a' b' v) u hup).trans hsub_p
    hpiece_eq := by
      intro u hu
      rw [List.mem_flatMap] at hu
      rcases hu with ⟨p, hp, hup⟩
      exact hsplit_eq p hp u hup
    hpiece_disj := pairwise_flatMap_disjoint S.pieces splitPiece (pieceImage S.a S.b)
      (pieceImage a' b') S.hpiece_disj hsplit_disj fun p hp u hup ↦ by
        rw [← hsplit_cov p hp]
        exact subset_iUnion₂ (s := fun v _ ↦ pieceImage a' b' v) u hup
    hpiece_cov := by
      rw [iUnion_flatMap_eq S.pieces splitPiece (pieceImage S.a S.b) (pieceImage a' b') hsplit_cov]
      exact S.hpiece_cov }

/-- Accelerated Euclidean induction step reducing `(S.a, S.b)` to `(a', b')` with
`a' + b' ≤ (S.a + S.b) / 2`. -/
noncomputable def euclidStep {Sq : Type*} [DecidableEq Sq] {g₀ g₁ : Equiv.Perm Sq}
    {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E) : EuclidState Sq g₀ g₁ E :=
  if hab : S.a < S.b then euclidStepLeft S hab
  else
    have hne : S.a ≠ S.b := fun h ↦ S.hirr.ne_rat 1 (by rw [h, div_self S.hb.ne']; simp)
    euclidStepRight S (lt_of_le_of_ne (not_lt.mp hab) hne.symm)

lemma euclidStep_a_add_b_of_lt {Sq : Type*} [DecidableEq Sq] {g₀ g₁ : Equiv.Perm Sq}
    {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E) (hab : S.a < S.b) :
    (euclidStep S).a + (euclidStep S).b = S.a := by
  simp only [euclidStep, hab, ↓reduceDIte]
  dsimp only [euclidStepLeft]
  ring

lemma euclidStep_a_add_b_of_le {Sq : Type*} [DecidableEq Sq] {g₀ g₁ : Equiv.Perm Sq}
    {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E) (hba : S.b ≤ S.a) :
    (euclidStep S).a + (euclidStep S).b = S.b := by
  have hnot : ¬ (S.a < S.b) := not_lt.mpr hba
  simp only [euclidStep, hnot, ↓reduceDIte]
  dsimp only [euclidStepRight]
  ring

lemma euclidStep_len {Sq : Type*} [DecidableEq Sq] {g₀ g₁ : Equiv.Perm Sq}
    {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E) :
    (euclidStep S).a + (euclidStep S).b ≤ (S.a + S.b) / 2 := by
  rcases lt_or_ge S.a S.b with hab | hba
  · rw [euclidStep_a_add_b_of_lt S hab]; linarith
  · rw [euclidStep_a_add_b_of_le S hba]; linarith

/-- Existence of a Euclidean induction tower state of total scale `S.a + S.b < ε` for any
`ε > 0`. -/
theorem exists_euclidState_len_lt {Sq : Type*} [DecidableEq Sq]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : Irrational β)
    (g₀ g₁ : Equiv.Perm Sq) {E : ℝ → Finset Sq}
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 1)),
      E (twoIntervalStep 1 β y) = (E y).image (twoIntervalPerm 1 β g₀ g₁ y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : EuclidState Sq g₀ g₁ E, S.a + S.b < ε := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hirr0 : Irrational ((1 - β) / β) := by
    have heq1 : (1 - β) / β = β⁻¹ - 1 := by field_simp [hβ0.ne']
    rw [heq1]
    simpa using (irrational_sub_natCast_iff (n := 1)).mpr (irrational_inv_iff.mpr hβ)
  let S₀ : EuclidState Sq g₀ g₁ E :=
    { a := 1 - β
      b := β
      ha := h1β
      hb := hβ0
      hirr := hirr0
      h₀ := g₀
      h₁ := g₁
      hsub := rfl
      heq := by simpa [show (1 - β) + β = 1 by ring] using heq
      pieces := [⟨true, 0, 1⟩, ⟨false, 0, 1⟩]
      hpiece_sub := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rw [pieceImage_eq_Ico]; simp only [↓reduceIte, add_zero]
          exact fun x ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩
        · rw [pieceImage_eq_Ico]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
      hpiece_eq := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;>
        · filter_upwards with y; simp
      hpiece_disj := by
        rw [List.pairwise_cons]
        refine ⟨fun v hv ↦ ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton] at hv
        subst hv
        rw [pieceImage_eq_Ico, pieceImage_eq_Ico]
        simp only [↓reduceIte, Bool.false_eq_true, add_zero, disjoint_left, mem_Ico]
        intro x hx1 hx2; linarith [hx1.2, hx2.1]
      hpiece_cov := by
        ext x
        simp only [mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop, mem_Ico]
        constructor
        · rintro ⟨p, rfl | rfl, hxp⟩
          · rw [pieceImage_eq_Ico] at hxp
            simp only [↓reduceIte, add_zero, mem_Ico] at hxp
            exact ⟨hxp.1, by linarith [hxp.2]⟩
          · rw [pieceImage_eq_Ico] at hxp
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mem_Ico] at hxp
            exact ⟨by linarith [hxp.1], by linarith [hxp.2]⟩
        · intro ⟨hx1, hx2⟩
          rcases lt_or_ge x (1 - β) with hlt | hge
          · refine ⟨⟨true, 0, 1⟩, Or.inl rfl, ?_⟩
            rw [pieceImage_eq_Ico]
            simp only [↓reduceIte, add_zero, mem_Ico]
            exact ⟨hx1, hlt⟩
          · refine ⟨⟨false, 0, 1⟩, Or.inr rfl, ?_⟩
            rw [pieceImage_eq_Ico]
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mem_Ico]
            exact ⟨hge, by linarith⟩ }
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let tower : ℕ → EuclidState Sq g₀ g₁ E :=
    Nat.rec S₀ fun _ prev ↦ euclidStep prev
  have hlen : ∀ k : ℕ, (tower k).a + (tower k).b ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [tower, S₀]
    | succ k ih =>
      have hstep : (tower (k + 1)).a + (tower (k + 1)).b ≤ ((tower k).a + (tower k).b) / 2 :=
        euclidStep_len (tower k)
      calc (tower (k + 1)).a + (tower (k + 1)).b
          ≤ ((tower k).a + (tower k).b) / 2 := hstep
        _ ≤ (1 / 2 : ℝ) ^ k / 2 := div_le_div_of_nonneg_right ih zero_le_two
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  exact ⟨tower m, (hlen m).trans_lt hm⟩

end EuclideanInduction

end Papers.arxiv_2404_00078
