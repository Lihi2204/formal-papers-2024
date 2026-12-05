module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Positive Lattice Cone Approximation and Dense Integer Span

Diophantine approximation infrastructure for `arXiv:2407.21425v1` (`\label{lem Weyl}`):
1. Asymptotic `δ`-approximation on `[M, ∞)` by the positive integer cone
   `{m * p + n * q | m, n ∈ ℕ, 1 ≤ m, 1 ≤ n}` when `p, q > 0` and `Irrational (p / q)`.
2. Density of the integer linear span `{m * p + n * q | m, n ∈ ℤ}` in `ℝ` when `p, q > 0` and
   `Irrational (p / q)` (and iff characterization).

## Main declarations

* `Papers.«arxiv-2407.21425».posLatticeCone`
* `Papers.«arxiv-2407.21425».intLinearSpanPair`
* `Papers.«arxiv-2407.21425».exists_threshold_posLatticeCone_approx`
* `Papers.«arxiv-2407.21425».dense_intLinearSpanPair`
* `Papers.«arxiv-2407.21425».dense_intLinearSpanPair_iff`

## Source correspondence

* `arXiv:2407.21425v1`, Section 3.2 (Lemma 3.14, `\label{lem Weyl}`).
-/

@[expose] public section

noncomputable section

open Metric Set Filter
open scoped Topology

namespace Papers.arxiv_2407_21425

section LatticeCone

/-- The positive integer lattice cone `{m * p + n * q | m, n ∈ ℕ, 1 ≤ m, 1 ≤ n}` in `ℝ`. -/
def posLatticeCone (p q : ℝ) : Set ℝ :=
  {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m : ℝ) * p + (n : ℝ) * q}

theorem posLatticeCone_def (p q : ℝ) : posLatticeCone p q =
    {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m : ℝ) * p + (n : ℝ) * q} := by
  unfold posLatticeCone; rfl

@[simp, grind =]
theorem mem_posLatticeCone {p q x : ℝ} :
    x ∈ posLatticeCone p q ↔ ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m : ℝ) * p + (n : ℝ) * q := by
  unfold posLatticeCone; rfl

/-- Symmetry of `posLatticeCone` in its two generators. -/
theorem posLatticeCone_comm (p q : ℝ) : posLatticeCone p q = posLatticeCone q p := by
  ext x; simp only [mem_posLatticeCone]
  exact ⟨fun ⟨m, n, hm, hn, hx⟩ ↦ ⟨n, m, hn, hm, by linarith⟩,
    fun ⟨n, m, hn, hm, hx⟩ ↦ ⟨m, n, hm, hn, by linarith⟩⟩

/-- Closure of `posLatticeCone p q` under addition. -/
theorem add_mem_posLatticeCone {p q x y : ℝ}
    (hx : x ∈ posLatticeCone p q) (hy : y ∈ posLatticeCone p q) : x + y ∈ posLatticeCone p q := by
  rcases hx with ⟨m₁, n₁, hm₁, hn₁, rfl⟩; rcases hy with ⟨m₂, n₂, hm₂, hn₂, rfl⟩
  exact ⟨m₁ + m₂, n₁ + n₂, by omega, by omega, by push_cast; ring⟩

/-- Every element of `posLatticeCone p q` is strictly positive when `p, q > 0`. -/
theorem posLatticeCone_subset_Ioi {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    posLatticeCone p q ⊆ Set.Ioi 0 := by
  rintro x ⟨m, n, hm, hn, rfl⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact Set.mem_Ioi.mpr (by positivity)

/-- The integer linear span `{m * p + n * q | m, n ∈ ℤ}` of two real numbers `p, q`. -/
def intLinearSpanPair (p q : ℝ) : Set ℝ :=
  {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) * p + (n : ℝ) * q}

theorem intLinearSpanPair_def (p q : ℝ) :
    intLinearSpanPair p q = {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) * p + (n : ℝ) * q} := by
  unfold intLinearSpanPair; rfl

@[simp, grind =]
theorem mem_intLinearSpanPair {p q x : ℝ} :
    x ∈ intLinearSpanPair p q ↔ ∃ m n : ℤ, x = (m : ℝ) * p + (n : ℝ) * q := by
  unfold intLinearSpanPair; rfl

/-- Symmetry of `intLinearSpanPair` in its two generators. -/
theorem intLinearSpanPair_comm (p q : ℝ) : intLinearSpanPair p q = intLinearSpanPair q p := by
  ext x; simp only [mem_intLinearSpanPair]
  exact ⟨fun ⟨m, n, hx⟩ ↦ ⟨n, m, by linarith⟩, fun ⟨n, m, hx⟩ ↦ ⟨m, n, by linarith⟩⟩

/-- The positive lattice cone is contained in the full integer linear span. -/
theorem posLatticeCone_subset_intLinearSpanPair (p q : ℝ) :
    posLatticeCone p q ⊆ intLinearSpanPair p q := fun _ ⟨m, n, _, _, h⟩ ↦ ⟨m, n, by simpa using h⟩

/-- Zero belongs to `intLinearSpanPair p q`. -/
theorem zero_mem_intLinearSpanPair (p q : ℝ) : (0 : ℝ) ∈ intLinearSpanPair p q := ⟨0, 0, by simp⟩

/-- Closure of `intLinearSpanPair p q` under subtraction. -/
theorem sub_mem_intLinearSpanPair {p q x y : ℝ}
    (hx : x ∈ intLinearSpanPair p q) (hy : y ∈ intLinearSpanPair p q) :
    x - y ∈ intLinearSpanPair p q := by
  rcases hx with ⟨m₁, n₁, rfl⟩; rcases hy with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ - m₂, n₁ - n₂, by push_cast; ring⟩

/-- `intLinearSpanPair p q` coincides with the additive subgroup generated by `{p, q}`. -/
theorem intLinearSpanPair_eq_addSubgroupClosure (p q : ℝ) :
    intLinearSpanPair p q = (AddSubgroup.closure ({p, q} : Set ℝ) : Set ℝ) := by
  let H := AddSubgroup.closure ({p, q} : Set ℝ)
  ext x; constructor
  · rintro ⟨m, n, rfl⟩
    have hp : (m : ℝ) * p ∈ H := by
      simpa [zsmul_eq_mul] using H.zsmul_mem (AddSubgroup.subset_closure (Set.mem_insert p {q})) m
    have hq : (n : ℝ) * q ∈ H := by
      simpa [zsmul_eq_mul] using H.zsmul_mem
        (AddSubgroup.subset_closure (Set.mem_insert_of_mem p (Set.mem_singleton q))) n
    exact H.add_mem hp hq
  · intro hx
    refine AddSubgroup.closure_induction (fun y hy ↦ ?_) ⟨0, 0, by simp⟩
      (fun _ _ _ _ ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩ ↦ ⟨m₁ + m₂, n₁ + n₂, by subst h₁ h₂; push_cast; ring⟩)
      (fun _ _ ⟨m, n, h⟩ ↦ ⟨-m, -n, by subst h; push_cast; ring⟩) hx
    rcases hy with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩

private lemma fract_bin_index_lt {K : ℕ} (hK : 0 < K) (y : ℝ) :
    (⌊(K : ℝ) * Int.fract y⌋).toNat < K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlt : (K : ℝ) * Int.fract y < K := by
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one y) hK_pos
  have hfloor_nn : 0 ≤ ⌊(K : ℝ) * Int.fract y⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hK_pos.le (Int.fract_nonneg y))
  have hfloor_lt : ⌊(K : ℝ) * Int.fract y⌋ < (K : ℤ) := Int.floor_lt.mpr (by simpa using hlt)
  omega

private lemma fract_mem_bin {K : ℕ} (hK : 0 < K) (y : ℝ) :
    (((⌊(K : ℝ) * Int.fract y⌋).toNat : ℕ) : ℝ) / K ≤ Int.fract y ∧
      Int.fract y < ((((⌊(K : ℝ) * Int.fract y⌋).toNat : ℕ) : ℝ) + 1) / K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set z := ⌊(K : ℝ) * Int.fract y⌋
  have hz : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (mul_nonneg hK_pos.le (Int.fract_nonneg y)))
  exact ⟨by rw [hz, div_le_iff₀ hK_pos, mul_comm]; exact Int.floor_le _,
    by rw [hz, lt_div_iff₀ hK_pos, mul_comm]; exact Int.lt_floor_add_one _⟩

private lemma exists_small_step_of_irrational {α : ℝ} (hα : Irrational α) {K : ℕ} (hK : 2 ≤ K) :
    ∃ d : ℕ, 1 ≤ d ∧
      ((0 < Int.fract ((d : ℝ) * α) ∧ Int.fract ((d : ℝ) * α) < 1 / (K : ℝ)) ∨
        (0 < 1 - Int.fract ((d : ℝ) * α) ∧ 1 - Int.fract ((d : ℝ) * α) < 1 / (K : ℝ))) := by
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let bin : Fin (K + 1) → Fin K := fun j ↦
    ⟨(⌊(K : ℝ) * Int.fract ((j.1 : ℝ) * α)⌋).toNat, fract_bin_index_lt hK_pos _⟩
  obtain ⟨i, j, hij_ne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  obtain ⟨a, b, hab, hab_bin⟩ : ∃ a b : Fin (K + 1), a.1 < b.1 ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact ⟨i, j, hlt, hbin⟩
    · exact ⟨j, i, hgt, hbin.symm⟩
  set d : ℕ := b.1 - a.1
  refine ⟨d, by omega, ?_⟩
  have hd_cast : (d : ℝ) * α = (b.1 : ℝ) * α - (a.1 : ℝ) * α := by
    rw [Nat.cast_sub hab.le, sub_mul]
  rcases fract_mem_bin hK_pos ((a.1 : ℝ) * α) with ⟨ha_lo, ha_hi⟩
  rcases fract_mem_bin hK_pos ((b.1 : ℝ) * α) with ⟨hb_lo, hb_hi⟩
  rw [show (⌊(K : ℝ) * Int.fract ((a.1 : ℝ) * α)⌋).toNat =
    (⌊(K : ℝ) * Int.fract ((b.1 : ℝ) * α)⌋).toNat from congrArg Fin.val hab_bin] at ha_lo ha_hi
  set u := Int.fract ((a.1 : ℝ) * α)
  set v := Int.fract ((b.1 : ℝ) * α)
  have hspan : ((((⌊(K : ℝ) * v⌋).toNat : ℕ) : ℝ) + 1) / K -
      (((⌊(K : ℝ) * v⌋).toNat : ℕ) : ℝ) / K = 1 / (K : ℝ) := by ring
  have hdiff_lt : |v - u| < 1 / (K : ℝ) := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have h1K_lt_one : 1 / (K : ℝ) < 1 :=
    (div_lt_iff₀ hK_real).mpr (by simpa using (show (1 : ℝ) < K by exact_mod_cast (by omega)))
  have hb_eq := Int.floor_add_fract ((b.1 : ℝ) * α)
  have ha_eq := Int.floor_add_fract ((a.1 : ℝ) * α)
  have hvu_ne : v - u ≠ 0 := fun hzero ↦ hα
    ⟨((⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋ : ℤ) : ℚ) / (d : ℚ), by
      push_cast; rw [div_eq_iff (by exact_mod_cast (show d ≠ 0 by omega))]; linarith⟩
  rcases lt_or_gt_of_ne hvu_ne with hneg | hpos
  · right
    have huv_lt : u - v < 1 / (K : ℝ) := by linarith [abs_of_neg hneg]
    have hfract_eq : Int.fract ((d : ℝ) * α) = 1 - (u - v) :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith,
        ⟨⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋ - 1, by push_cast; linarith⟩⟩
    rw [hfract_eq]; exact ⟨by linarith, by linarith⟩
  · left
    have hvu_lt : v - u < 1 / (K : ℝ) := by linarith [abs_of_pos hpos]
    have hfract_eq : Int.fract ((d : ℝ) * α) = v - u :=
      Int.fract_eq_iff.mpr ⟨hpos.le, by linarith,
        ⟨⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋, by push_cast; linarith⟩⟩
    rw [hfract_eq]; exact ⟨hpos, hvu_lt⟩

private lemma exists_nat_mul_in_bin {K : ℕ} (hK_real : (0 : ℝ) < K) {s : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1 / (K : ℝ)) (m : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ (m : ℝ) / K < (t : ℝ) * s ∧ (t : ℝ) * s < ((m : ℝ) + 1) / K := by
  set q₀ : ℕ := ⌊((m : ℝ) / K) / s⌋₊
  refine ⟨q₀ + 1, by omega, ?_, ?_⟩
  · have h1 : ((m : ℝ) / K) / s < (q₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hs_pos] at h1; push_cast; exact h1
  · have h1 : (q₀ : ℝ) ≤ ((m : ℝ) / K) / s :=
      Nat.floor_le (div_nonneg (div_nonneg (Nat.cast_nonneg m) hK_real.le) hs_pos.le)
    rw [le_div_iff₀ hs_pos] at h1
    push_cast; linarith [show (m : ℝ) / K + 1 / (K : ℝ) = ((m : ℝ) + 1) / K by ring]

private lemma exists_nat_fract_in_bin {α : ℝ} (hα : Irrational α) {K : ℕ} (hK : 2 ≤ K)
    (k : Fin K) :
    ∃ n : ℕ, 1 ≤ n ∧ (k.1 : ℝ) / K ≤ Int.fract ((n : ℝ) * α) ∧
      Int.fract ((n : ℝ) * α) < ((k.1 : ℝ) + 1) / K := by
  have hK_real : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hk_le : ((k.1 : ℝ) + 1) / K ≤ 1 :=
    (div_le_iff₀ hK_real).mpr (by simpa using (show (k.1 : ℝ) + 1 ≤ K by exact_mod_cast k.2))
  obtain ⟨d, hd, hstep⟩ := exists_small_step_of_irrational hα hK
  have hd_eq := Int.floor_add_fract ((d : ℝ) * α)
  rcases hstep with ⟨hs_pos, hs_lt⟩ | ⟨hs_pos, hs_lt⟩
  · obtain ⟨t, ht1, ht_gt, ht_lt⟩ := exists_nat_mul_in_bin hK_real hs_pos hs_lt k.1
    have hts_nn : 0 ≤ (t : ℝ) * Int.fract ((d : ℝ) * α) :=
      le_trans (div_nonneg (Nat.cast_nonneg k.1) hK_real.le) ht_gt.le
    have hfract : Int.fract (((t * d : ℕ) : ℝ) * α) = (t : ℝ) * Int.fract ((d : ℝ) * α) := by
      refine Int.fract_eq_iff.mpr ⟨hts_nn, lt_of_lt_of_le ht_lt hk_le,
        ⟨(t : ℤ) * ⌊(d : ℝ) * α⌋, ?_⟩⟩
      push_cast; calc (t : ℝ) * (d : ℝ) * α - (t : ℝ) * Int.fract ((d : ℝ) * α)
          = (t : ℝ) * ((d : ℝ) * α - Int.fract ((d : ℝ) * α)) := by ring
        _ = (t : ℝ) * (⌊(d : ℝ) * α⌋ : ℝ) := by congr 1; linarith
    exact ⟨t * d, Nat.mul_pos ht1 hd, hfract ▸ ht_gt.le, hfract ▸ ht_lt⟩
  · set s := 1 - Int.fract ((d : ℝ) * α)
    let k' : ℕ := K - 1 - k.1
    obtain ⟨t, ht1, ht_gt, ht_lt⟩ := exists_nat_mul_in_bin hK_real hs_pos hs_lt k'
    have hk'_cast : (k' : ℝ) = (K : ℝ) - 1 - (k.1 : ℝ) := by
      dsimp [k']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hlo : (k.1 : ℝ) / K < 1 - (t : ℝ) * s := by
      linarith [show 1 - ((k' : ℝ) + 1) / K = (k.1 : ℝ) / K by
        rw [hk'_cast]; field_simp [hK_real.ne']; ring]
    have hhi : 1 - (t : ℝ) * s < ((k.1 : ℝ) + 1) / K := by
      linarith [show 1 - (k' : ℝ) / K = ((k.1 : ℝ) + 1) / K by
        rw [hk'_cast]; field_simp [hK_real.ne']; ring]
    have hnn : 0 ≤ 1 - (t : ℝ) * s :=
      le_trans (div_nonneg (Nat.cast_nonneg k.1) hK_real.le) hlo.le
    have hfract : Int.fract (((t * d : ℕ) : ℝ) * α) = 1 - (t : ℝ) * s := by
      refine Int.fract_eq_iff.mpr ⟨hnn, lt_of_lt_of_le hhi hk_le,
        ⟨(t : ℤ) * (⌊(d : ℝ) * α⌋ + 1) - 1, ?_⟩⟩
      push_cast; calc (t : ℝ) * (d : ℝ) * α - (1 - (t : ℝ) * s)
          = (t : ℝ) * ((d : ℝ) * α + s) - 1 := by ring
        _ = (t : ℝ) * ((⌊(d : ℝ) * α⌋ : ℝ) + 1) - 1 := by congr 2; dsimp [s]; linarith
    exact ⟨t * d, Nat.mul_pos ht1 hd, hfract ▸ hlo.le, hfract ▸ hhi⟩

/-- For positive real numbers `p, q > 0` with `p / q` irrational and any tolerance `δ > 0`, there
exists a threshold `M > 0` such that every `x ≥ M` lies within `δ` of an element of
`posLatticeCone p q`. -/
theorem exists_threshold_posLatticeCone_approx {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hirr : Irrational (p / q)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ x ≥ M, ∃ g ∈ posLatticeCone p q, |x - g| ≤ δ := by
  let α : ℝ := q / p
  have hα_pos : 0 < α := div_pos hq hp
  have hα_irr : Irrational α := by rw [show α = (p / q)⁻¹ from (inv_div p q).symm]; exact hirr.inv
  let K : ℕ := max 2 (⌈p / δ⌉₊ + 1)
  have hK : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hpK_le : p / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hK_real, ← div_le_iff₀' hδ]
    have h2 : (⌈p / δ⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 (⌈p / δ⌉₊ + 1)
    linarith [Nat.le_ceil (p / δ)]
  choose n hn_pos hn_lo hn_hi using exists_nat_fract_in_bin hα_irr hK
  let Nbar : ℕ := Finset.univ.sup n
  let M : ℝ := (Nbar : ℝ) * q + 2 * p
  refine ⟨M, add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hq.le) (by linarith),
    fun x hx ↦ ?_⟩
  let y : ℝ := x / p
  let b : ℕ := (⌊(K : ℝ) * Int.fract y⌋).toNat
  let k : Fin K := ⟨b, fract_bin_index_lt hK_pos y⟩
  rcases fract_mem_bin hK_pos y with ⟨hy_lo, hy_hi⟩
  change (b : ℝ) / K ≤ Int.fract y at hy_lo
  change Int.fract y < ((b : ℝ) + 1) / K at hy_hi
  have hy_ge : (Nbar : ℝ) * α + 2 ≤ y := by
    have hx_div : M / p ≤ x / p := (div_le_div_iff_of_pos_right hp).mpr hx
    have hM_div : M / p = (Nbar : ℝ) * α + 2 := by dsimp [M, α]; field_simp [hp.ne']
    dsimp [y]; linarith
  have hfloor_n : (⌊(n k : ℝ) * α⌋ : ℝ) ≤ (Nbar : ℝ) * α :=
    le_trans (Int.floor_le _) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ k))) hα_pos.le)
  have hm_int_pos : 0 < ⌊y⌋ - ⌊(n k : ℝ) * α⌋ := by
    exact_mod_cast (show (0 : ℝ) < (⌊y⌋ : ℝ) - (⌊(n k : ℝ) * α⌋ : ℝ) by
      linarith [Int.sub_one_lt_floor y])
  let m : ℕ := (⌊y⌋ - ⌊(n k : ℝ) * α⌋).toNat
  have hm_cast : (m : ℝ) = (⌊y⌋ : ℝ) - (⌊(n k : ℝ) * α⌋ : ℝ) := by
    simpa using (show ((m : ℤ) : ℝ) = ((⌊y⌋ - ⌊(n k : ℝ) * α⌋ : ℤ) : ℝ) by
      congr 1; exact Int.toNat_of_nonneg hm_int_pos.le)
  refine ⟨(m : ℝ) * p + (n k : ℝ) * q, ⟨m, n k, by omega, hn_pos k, rfl⟩, ?_⟩
  have hx_sub : x - ((m : ℝ) * p + (n k : ℝ) * q) =
      p * (Int.fract y - Int.fract ((n k : ℝ) * α)) := by
    rw [show x = p * y by dsimp [y]; field_simp [hp.ne'],
      show q = p * α by dsimp [α]; field_simp [hp.ne'], hm_cast]; unfold Int.fract; ring
  have hfract_diff : |Int.fract y - Int.fract ((n k : ℝ) * α)| ≤ 1 / (K : ℝ) := by
    rw [abs_le]
    have hk_lo : (b : ℝ) / K ≤ Int.fract ((n k : ℝ) * α) := hn_lo k
    have hk_hi : Int.fract ((n k : ℝ) * α) < ((b : ℝ) + 1) / K := hn_hi k
    have hspan : ((b : ℝ) + 1) / K - (b : ℝ) / K = 1 / (K : ℝ) := by ring
    constructor <;> linarith
  rw [hx_sub, abs_mul, abs_of_pos hp]
  calc p * |Int.fract y - Int.fract ((n k : ℝ) * α)|
      ≤ p * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hfract_diff hp.le
    _ = p / (K : ℝ) := by ring
    _ ≤ δ := hpK_le

/-- `intLinearSpanPair p q` is dense in `ℝ` if and only if `p / q` is irrational. -/
theorem dense_intLinearSpanPair_iff {p q : ℝ} :
    Dense (intLinearSpanPair p q) ↔ Irrational (p / q) := by
  rw [intLinearSpanPair_eq_addSubgroupClosure, dense_addSubgroupClosure_pair_iff]

/-- For `p, q > 0` with `p / q` irrational, `intLinearSpanPair p q` is dense in `ℝ`. -/
theorem dense_intLinearSpanPair {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hirr : Irrational (p / q)) : Dense (intLinearSpanPair p q) := by
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨M, _, hM⟩ := exists_threshold_posLatticeCone_approx hp hq hirr (half_pos hε)
  have hpq : 0 < p + q := add_pos hp hq
  let k : ℕ := ⌈(M - x) / (p + q)⌉₊ + 1
  have hshift_ge : M ≤ x + (k : ℝ) * (p + q) := by
    have hk_le : (⌈(M - x) / (p + q)⌉₊ : ℝ) ≤ k := by dsimp [k]; push_cast; linarith
    linarith [(div_le_iff₀ hpq).mp (le_trans (Nat.le_ceil _) hk_le)]
  obtain ⟨g, hg, hg_approx⟩ := hM (x + (k : ℝ) * (p + q)) hshift_ge
  have hk_mem : (k : ℝ) * (p + q) ∈ posLatticeCone p q := ⟨k, k, by omega, by omega, by ring⟩
  refine ⟨g - (k : ℝ) * (p + q), ?_,
    sub_mem_intLinearSpanPair (posLatticeCone_subset_intLinearSpanPair p q hg)
      (posLatticeCone_subset_intLinearSpanPair p q hk_mem)⟩
  rw [Metric.mem_ball, Real.dist_eq, show |(g - (k : ℝ) * (p + q)) - x| =
    |(x + (k : ℝ) * (p + q)) - g| by rw [← abs_neg]; congr 1; ring]
  linarith

end LatticeCone

end Papers.arxiv_2407_21425
