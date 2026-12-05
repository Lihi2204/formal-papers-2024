module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2403_17028.Affine

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Density, One-Dimensional Intervals, and Three-Generator Lemma

This file establishes the density lemma (`L:points`), the 1-dimensional wall classification
for dyadic intervals (`L:3walls`), and the three-generator interval theorem (`L:3gen`).

## Main declarations

- `exists_dyadicRat_between`, `exists_dyadic_between_on_line` (`L:points`)
- `dyadicMid_reflection`, `dyadicUnitInterval`, `dyadicUnitInterval_walls` (`L:3walls`)
- `dyadicClosedInterval`, `mem_dyadicClosure_zero_one_nat`, `isUnit_dyadicRat_iff_abs_eq_two_pow`,
  `dyadicClosure_pair_eq_interval_iff`, `dyadicInterval_three_gen` (`L:3gen`)

## Source correspondence

Formalizes `L:3walls` (Section 2.3), `L:points` and `L:3gen` (Section 3) of K. Matczak,
A. Mućka, and A. B. Romanowska, *Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`).

## Formalization Notes

None.
-/

public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-- **The Density Lemma (`L:points`)**: For any real numbers $t_1 < t_2$, there exists a dyadic
rational $d \in \mathbb{D}$ strictly between $t_1$ and $t_2$. -/
theorem exists_dyadicRat_between {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ∃ d : DyadicRat, t₁ < dyadicToReal d ∧ dyadicToReal d < t₂ := by
  have hpos : 0 < t₂ - t₁ := sub_pos.mpr ht
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  have hk_pow : (1 : ℝ) / (2 : ℝ) ^ (k + 1) < t₂ - t₁ := by
    have hpow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
      have hnat : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k + 1)).le
      exact_mod_cast hnat
    have hdiv : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    exact lt_of_le_of_lt hdiv hk
  let M : ℕ := 2 ^ (k + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let a : ℤ := ⌊t₁ * (M : ℝ)⌋ + 1
  have ha1 : t₁ * (M : ℝ) < (a : ℝ) := by
    simp only [a, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have ha2 : (a : ℝ) ≤ t₁ * (M : ℝ) + 1 := by
    simp only [a, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (t₁ * (M : ℝ))]
  let d : DyadicRat := (a : DyadicRat) * dyadicHalf ^ (k + 1)
  have hd_eq : dyadicToReal d = (a : ℝ) / (M : ℝ) := by
    rw [map_mul, map_intCast, map_pow, dyadicToReal_dyadicHalf]
    simp only [M]
    push_cast
    rw [one_div, inv_pow, ← div_eq_mul_inv]
  refine ⟨d, ?_, ?_⟩
  · rw [hd_eq, lt_div_iff₀ hMpos]
    exact ha1
  · rw [hd_eq, div_lt_iff₀ hMpos]
    have h1 : (1 : ℝ) < (t₂ - t₁) * (M : ℝ) := by
      rw [← div_lt_iff₀ hMpos, div_eq_mul_inv]
      simpa [M, one_div] using hk_pow
    linarith

/-- **The Density Lemma (`L:points`)** on an affine line through two dyadic points
$A, B \in \mathbb{D}^n$. -/
theorem exists_dyadic_between_on_line {n : ℕ} (A B : Fin n → DyadicRat) {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) :
    ∃ D : Fin n → DyadicRat, ∃ d : DyadicRat, t₁ < dyadicToReal d ∧ dyadicToReal d < t₂ ∧
      D = (1 - d) • A + d • B ∧
      dyadicToRealVec n D =
        (1 - dyadicToReal d) • dyadicToRealVec n A + dyadicToReal d • dyadicToRealVec n B := by
  obtain ⟨d, hd1, hd2⟩ := exists_dyadicRat_between ht
  refine ⟨(1 - d) • A + d • B, d, hd1, hd2, rfl, ?_⟩
  ext i
  simp only [dyadicToRealVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [map_add, map_mul, map_mul, map_sub, map_one]

/-- **The Density Lemma (`L:points`)** in coordinate-free geometric form: for any distinct
$A \ne B \in \mathbb{D}^n$ and any two distinct points $C_1 \ne C_2$ on the real affine line
$\mathrm{aff}_{\mathbb{R}}\{A, B\}$, there exists $D \in \mathbb{D}^n$ in the open segment
between $C_1$ and $C_2$. -/
theorem exists_dyadic_in_openSegment_of_mem_affineSpan {n : ℕ}
    {A B : Fin n → DyadicRat} (_hAB : A ≠ B) {C₁ C₂ : Fin n → ℝ}
    (hC₁ : C₁ ∈ affineSpan ℝ {dyadicToRealVec n A, dyadicToRealVec n B})
    (hC₂ : C₂ ∈ affineSpan ℝ {dyadicToRealVec n A, dyadicToRealVec n B})
    (hCne : C₁ ≠ C₂) :
    ∃ D : Fin n → DyadicRat, dyadicToRealVec n D ∈ openSegment ℝ C₁ C₂ := by
  let a : Fin n → ℝ := dyadicToRealVec n A
  let b : Fin n → ℝ := dyadicToRealVec n B
  let L : AffineSubspace ℝ (Fin n → ℝ) := AffineSubspace.map (AffineMap.lineMap a b) ⊤
  have hspan_le : affineSpan ℝ {a, b} ≤ L := by
    rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact ⟨0, AffineSubspace.mem_top _ _ _, AffineMap.lineMap_apply_zero a b⟩
    · exact ⟨1, AffineSubspace.mem_top _ _ _, AffineMap.lineMap_apply_one a b⟩
  obtain ⟨t₁, -, ht₁⟩ := hspan_le hC₁
  obtain ⟨t₂, -, ht₂⟩ := hspan_le hC₂
  have hne : t₁ ≠ t₂ := fun h ↦ hCne (ht₁ ▸ ht₂ ▸ h ▸ rfl)
  rcases lt_or_gt_of_ne hne with ht12 | ht21
  · obtain ⟨d, hd1, hd2⟩ := exists_dyadicRat_between ht12
    let D : Fin n → DyadicRat := AffineMap.lineMap A B d
    have hD_vec : dyadicToRealVec n D =
        (1 - dyadicToReal d) • a + dyadicToReal d • b := by
      ext i
      simp only [D, AffineMap.lineMap_apply_module, dyadicToRealVec_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, a, b]
      rw [map_add, map_mul, map_mul, map_sub, map_one]
    refine ⟨D, ?_⟩
    rw [mem_openSegment_iff_div]
    refine ⟨t₂ - dyadicToReal d, dyadicToReal d - t₁, sub_pos.mpr hd2, sub_pos.mpr hd1, ?_⟩
    rw [← ht₁, ← ht₂, hD_vec]
    ext i
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hden : (t₂ - dyadicToReal d) + (dyadicToReal d - t₁) ≠ 0 := by linarith
    field_simp
    ring
  · obtain ⟨d, hd1, hd2⟩ := exists_dyadicRat_between ht21
    let D : Fin n → DyadicRat := AffineMap.lineMap A B d
    have hD_vec : dyadicToRealVec n D =
        (1 - dyadicToReal d) • a + dyadicToReal d • b := by
      ext i
      simp only [D, AffineMap.lineMap_apply_module, dyadicToRealVec_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, a, b]
      rw [map_add, map_mul, map_mul, map_sub, map_one]
    refine ⟨D, ?_⟩
    rw [mem_openSegment_iff_div]
    refine ⟨dyadicToReal d - t₂, t₁ - dyadicToReal d, sub_pos.mpr hd1, sub_pos.mpr hd2, ?_⟩
    rw [← ht₁, ← ht₂, hD_vec]
    ext i
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hden : (dyadicToReal d - t₂) + (t₁ - dyadicToReal d) ≠ 0 := by linarith
    field_simp
    ring

/-- Every element $x \in \mathbb{D}$ satisfies $2d - x \in \mathbb{D}$ and
$\mathrm{dyadicMid} x\, (2d - x) = d$. -/
theorem dyadicMid_reflection (x d : DyadicRat) : dyadicMid x (2 * d - x) = d := by
  rw [dyadicMid_def, smul_eq_mul]
  have h : x + (2 * d - x) = 2 * d := by ring
  rw [h, ← mul_assoc, dyadicHalf_mul_two, one_mul]

/-- A subset $W \subseteq C$ of a `DyadicGroupoid E` is a **wall** (`IsDyadicWall C W`) if
$W \subseteq C$ and for all $a, b \in C$,
$\mathrm{dyadicMid} a\, b \in W \iff a \in W \land b \in W$. -/
@[expose]
def IsDyadicWall {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    (C : DyadicGroupoid E) (W : Set E) : Prop :=
  W ⊆ (C : Set E) ∧ ∀ a ∈ C, ∀ b ∈ C, dyadicMid a b ∈ W ↔ a ∈ W ∧ b ∈ W

theorem isDyadicWall_def {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    (C : DyadicGroupoid E) (W : Set E) :
    IsDyadicWall C W =
      (W ⊆ (C : Set E) ∧ ∀ a ∈ C, ∀ b ∈ C, dyadicMid a b ∈ W ↔ a ∈ W ∧ b ∈ W) := rfl

theorem IsDyadicWall.subset {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {C : DyadicGroupoid E} {W : Set E} (hW : IsDyadicWall C W) : W ⊆ C := hW.1

theorem IsDyadicWall.mid_mem_iff {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {C : DyadicGroupoid E} {W : Set E} (hW : IsDyadicWall C W) {a b : E} (ha : a ∈ C)
    (hb : b ∈ C) : dyadicMid a b ∈ W ↔ a ∈ W ∧ b ∈ W := hW.2 a ha b hb

/-- A wall of a `DyadicGroupoid` is itself closed under `dyadicMid`. -/
@[expose]
def IsDyadicWall.toDyadicGroupoid {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {C : DyadicGroupoid E} {W : Set E} (hW : IsDyadicWall C W) : DyadicGroupoid E where
  carrier := W
  mid_mem' {_ _} ha hb := (hW.mid_mem_iff (hW.subset ha) (hW.subset hb)).mpr ⟨ha, hb⟩

@[simp]
theorem IsDyadicWall.coe_toDyadicGroupoid {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {C : DyadicGroupoid E} {W : Set E} (hW : IsDyadicWall C W) :
    (hW.toDyadicGroupoid : Set E) = W :=
  rfl

/-- Any closed dyadic interval $[0, k] \cap \mathbb{D}$ as a `DyadicGroupoid`. -/
@[expose]
def dyadicUnitInterval (k : ℕ) : DyadicGroupoid DyadicRat where
  carrier := {x : DyadicRat | 0 ≤ x ∧ x ≤ (k : DyadicRat)}
  mid_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [← dyadicToReal_le_iff, map_zero, dyadicMid_def, smul_eq_mul, map_mul,
        dyadicToReal_dyadicHalf, map_add]
      have ha0 : (0 : ℝ) ≤ dyadicToReal a := by simpa using dyadicToReal_le_iff.mpr ha.1
      have hb0 : (0 : ℝ) ≤ dyadicToReal b := by simpa using dyadicToReal_le_iff.mpr hb.1
      linarith
    · rw [← dyadicToReal_le_iff, dyadicMid_def, smul_eq_mul, map_mul,
        dyadicToReal_dyadicHalf, map_add]
      have hak : dyadicToReal a ≤ dyadicToReal (k : DyadicRat) := dyadicToReal_le_iff.mpr ha.2
      have hbk : dyadicToReal b ≤ dyadicToReal (k : DyadicRat) := dyadicToReal_le_iff.mpr hb.2
      linarith

theorem dyadicUnitInterval_def (k : ℕ) :
    (dyadicUnitInterval k : Set DyadicRat) = {x : DyadicRat | 0 ≤ x ∧ x ≤ (k : DyadicRat)} :=
  rfl

@[simp, grind =]
theorem mem_dyadicUnitInterval_iff {k : ℕ} {x : DyadicRat} :
    x ∈ dyadicUnitInterval k ↔ 0 ≤ x ∧ x ≤ (k : DyadicRat) :=
  Iff.rfl

private lemma dyadicUnitInterval_wall_contains_half {k : ℕ}
    {W : Set DyadicRat} (hW : IsDyadicWall (dyadicUnitInterval k) W)
    {d : DyadicRat} (hd0 : 0 < d) (hdk : d < (k : DyadicRat)) (hdW : d ∈ W) :
    (k : DyadicRat) * dyadicHalf ∈ W := by
  have hstep : ∀ (n : ℕ) (u : DyadicRat), 0 < u → u < (k : DyadicRat) → u ∈ W →
      ((k : ℝ) ≤ (2 : ℝ) ^ n *
        min (dyadicToReal u) (dyadicToReal (k : DyadicRat) - dyadicToReal u)) →
      (k : DyadicRat) * dyadicHalf ∈ W := by
    intro n
    induction n with
    | zero =>
      intro u _ huk _ hbound
      rw [pow_zero, one_mul] at hbound
      have h1 : dyadicToReal (k : DyadicRat) ≤ dyadicToReal u := hbound.trans (min_le_left _ _)
      have h2 : dyadicToReal u < dyadicToReal (k : DyadicRat) := dyadicToReal_lt_iff.mpr huk
      linarith
    | succ n ih =>
      intro u hu0 huk huW hbound
      by_cases hle : u ≤ (k : DyadicRat) * dyadicHalf
      · have h_in : ∀ x : DyadicRat, 0 ≤ x → x ≤ 2 * u → x ∈ W := by
          intro x hx0 hx2u
          have huhR := dyadicToReal_le_iff.mpr hle
          rw [map_mul, dyadicToReal_dyadicHalf] at huhR
          have hx_in : x ∈ dyadicUnitInterval k := by
            refine ⟨hx0, hx2u.trans ?_⟩
            rw [← dyadicToReal_le_iff, map_mul]
            change (2 : ℝ) * dyadicToReal u ≤ dyadicToReal (k : DyadicRat)
            linarith
          have hrefl_in : 2 * u - x ∈ dyadicUnitInterval k := by
            refine ⟨sub_nonneg.mpr hx2u, ?_⟩
            rw [← dyadicToReal_le_iff, map_sub, map_mul]
            have hxR : (0 : ℝ) ≤ dyadicToReal x := by simpa using dyadicToReal_le_iff.mpr hx0
            change (2 : ℝ) * dyadicToReal u - dyadicToReal x ≤ dyadicToReal (k : DyadicRat)
            linarith
          exact ((hW.mid_mem_iff hx_in hrefl_in).mp
            (by rw [dyadicMid_reflection]; exact huW)).1
        by_cases hhalf_le : (k : DyadicRat) * dyadicHalf ≤ 2 * u
        · exact h_in _ (by
            rw [← dyadicToReal_le_iff, map_zero, map_mul, dyadicToReal_dyadicHalf]
            have hk_nn : (0 : ℝ) ≤ dyadicToReal (k : DyadicRat) := by
              exact_mod_cast Nat.cast_nonneg k
            exact mul_nonneg hk_nn (by norm_num)) hhalf_le
        · push Not at hhalf_le
          have h2u_pos : 0 < 2 * u := by
            rw [← dyadicToReal_lt_iff, map_zero, map_mul]
            have huR : 0 < dyadicToReal u := by simpa using dyadicToReal_lt_iff.mpr hu0
            change (0 : ℝ) < 2 * dyadicToReal u
            linarith
          have h2u_lt_k : 2 * u < (k : DyadicRat) := by
            refine lt_of_lt_of_le hhalf_le ?_
            rw [← dyadicToReal_le_iff, map_mul, dyadicToReal_dyadicHalf]
            have hk_nn : (0 : ℝ) ≤ dyadicToReal (k : DyadicRat) := by
              exact_mod_cast Nat.cast_nonneg k
            linarith
          have h2uW : 2 * u ∈ W := h_in (2 * u) h2u_pos.le le_rfl
          have hmin_bound : (k : ℝ) ≤ (2 : ℝ) ^ n *
              min (dyadicToReal (2 * u))
                (dyadicToReal (k : DyadicRat) - dyadicToReal (2 * u)) := by
            have h2uR_lt : dyadicToReal (2 * u) < dyadicToReal (k : DyadicRat) * (1 / 2) := by
              simpa [dyadicToReal_dyadicHalf] using dyadicToReal_lt_iff.mpr hhalf_le
            have hmin_eq : min (dyadicToReal (2 * u))
                (dyadicToReal (k : DyadicRat) - dyadicToReal (2 * u)) =
                2 * dyadicToReal u := by
              rw [min_eq_left (by linarith), map_mul]
              rfl
            rw [hmin_eq]
            have hmin_u : min (dyadicToReal u)
                (dyadicToReal (k : DyadicRat) - dyadicToReal u) ≤ dyadicToReal u :=
              min_le_left _ _
            calc (k : ℝ) = dyadicToReal (k : DyadicRat) := by simp
              _ ≤ (2 : ℝ) ^ (n + 1) *
                    min (dyadicToReal u) (dyadicToReal (k : DyadicRat) - dyadicToReal u) := by
                  simpa using hbound
              _ ≤ (2 : ℝ) ^ (n + 1) * dyadicToReal u := by gcongr
              _ = (2 : ℝ) ^ n * (2 * dyadicToReal u) := by ring
          exact ih (2 * u) h2u_pos h2u_lt_k h2uW hmin_bound
      · push Not at hle
        have h_in :
            ∀ x : DyadicRat, 2 * u - (k : DyadicRat) ≤ x → x ≤ (k : DyadicRat) → x ∈ W := by
          intro x h2ux hxk
          have huhR := dyadicToReal_lt_iff.mpr hle
          rw [map_mul, dyadicToReal_dyadicHalf] at huhR
          have hxR := dyadicToReal_le_iff.mpr h2ux
          rw [map_sub, map_mul] at hxR
          have hxkR := dyadicToReal_le_iff.mpr hxk
          have h2u_eq : dyadicToReal (2 : DyadicRat) = 2 := by
            change ((2 : DyadicRat) : ℝ) = 2
            change ((2 : ℚ) : ℝ) = 2
            norm_num
          rw [h2u_eq] at hxR
          have hx_in : x ∈ dyadicUnitInterval k := by
            refine ⟨?_, hxk⟩
            rw [← dyadicToReal_le_iff, map_zero]
            change dyadicToReal (k : DyadicRat) * (1 / 2) < dyadicToReal u at huhR
            have h0k : (0 : ℝ) ≤ dyadicToReal (k : DyadicRat) := by
              exact_mod_cast Nat.cast_nonneg k
            linarith
          have hrefl_in : 2 * u - x ∈ dyadicUnitInterval k := by
            refine ⟨?_, ?_⟩
            · rw [← dyadicToReal_le_iff, map_zero, map_sub, map_mul, h2u_eq]
              have hukR := dyadicToReal_lt_iff.mpr huk
              have h0k : (0 : ℝ) ≤ dyadicToReal (k : DyadicRat) := by
                exact_mod_cast Nat.cast_nonneg k
              change dyadicToReal (k : DyadicRat) * (1 / 2) < dyadicToReal u at huhR
              linarith
            · rw [← dyadicToReal_le_iff, map_sub, map_mul, h2u_eq]
              linarith
          exact ((hW.mid_mem_iff hx_in hrefl_in).mp
            (by rw [dyadicMid_reflection]; exact huW)).1
        by_cases hhalf_ge : 2 * u - (k : DyadicRat) ≤ (k : DyadicRat) * dyadicHalf
        · exact h_in _ hhalf_ge (by
            rw [← dyadicToReal_le_iff, map_mul, dyadicToReal_dyadicHalf]
            have : (0 : ℝ) ≤ dyadicToReal (k : DyadicRat) := by exact_mod_cast Nat.cast_nonneg k
            linarith)
        · push Not at hhalf_ge
          let v := 2 * u - (k : DyadicRat)
          have hv_gt_half : (k : DyadicRat) * dyadicHalf < v := hhalf_ge
          have hv_pos : 0 < v := by
            rw [← dyadicToReal_lt_iff, map_zero]
            have h1 := dyadicToReal_lt_iff.mpr hv_gt_half
            rw [map_mul, dyadicToReal_dyadicHalf] at h1
            have : (0 : ℝ) ≤ dyadicToReal (k : DyadicRat) := by exact_mod_cast Nat.cast_nonneg k
            linarith
          have hv_lt_k : v < (k : DyadicRat) := by
            rw [← dyadicToReal_lt_iff]
            change dyadicToReal (2 * u - (k : DyadicRat)) < dyadicToReal (k : DyadicRat)
            rw [map_sub, map_mul]
            have hukR := dyadicToReal_lt_iff.mpr huk
            change (2 : ℝ) * dyadicToReal u - dyadicToReal (k : DyadicRat) <
              dyadicToReal (k : DyadicRat)
            linarith
          have hvW : v ∈ W := h_in v le_rfl hv_lt_k.le
          have hmin_bound : (k : ℝ) ≤ (2 : ℝ) ^ n *
              min (dyadicToReal v) (dyadicToReal (k : DyadicRat) - dyadicToReal v) := by
            have hvR_gt : dyadicToReal (k : DyadicRat) * (1 / 2) < dyadicToReal v := by
              simpa [dyadicToReal_dyadicHalf] using dyadicToReal_lt_iff.mpr hv_gt_half
            have hmin_eq : min (dyadicToReal v) (dyadicToReal (k : DyadicRat) - dyadicToReal v) =
                2 * (dyadicToReal (k : DyadicRat) - dyadicToReal u) := by
              rw [min_eq_right (by linarith)]
              change dyadicToReal (k : DyadicRat) - dyadicToReal (2 * u - (k : DyadicRat)) =
                2 * (dyadicToReal (k : DyadicRat) - dyadicToReal u)
              rw [map_sub, map_mul]
              change dyadicToReal (k : DyadicRat) -
                  ((2 : ℝ) * dyadicToReal u - dyadicToReal (k : DyadicRat)) =
                2 * (dyadicToReal (k : DyadicRat) - dyadicToReal u)
              ring
            rw [hmin_eq]
            have hmin_u : min (dyadicToReal u)
                (dyadicToReal (k : DyadicRat) - dyadicToReal u) ≤
                dyadicToReal (k : DyadicRat) - dyadicToReal u := min_le_right _ _
            calc (k : ℝ) = dyadicToReal (k : DyadicRat) := by simp
              _ ≤ (2 : ℝ) ^ (n + 1) *
                    min (dyadicToReal u) (dyadicToReal (k : DyadicRat) - dyadicToReal u) := by
                  simpa using hbound
              _ ≤ (2 : ℝ) ^ (n + 1) * (dyadicToReal (k : DyadicRat) - dyadicToReal u) := by gcongr
              _ = (2 : ℝ) ^ n * (2 * (dyadicToReal (k : DyadicRat) - dyadicToReal u)) := by ring
          exact ih v hv_pos hv_lt_k hvW hmin_bound
  let δ : ℝ := min (dyadicToReal d) (dyadicToReal (k : DyadicRat) - dyadicToReal d)
  have hδ_pos : 0 < δ := by
    refine lt_min ?_ ?_
    · simpa using dyadicToReal_lt_iff.mpr hd0
    · exact sub_pos.mpr (dyadicToReal_lt_iff.mpr hdk)
  obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / δ)
  have hpow_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_pow_self (a := 2) (by decide : 1 < 2)).le
  have hbound : (k : ℝ) ≤ (2 : ℝ) ^ n * δ := by
    have hk_lt : (k : ℝ) < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    nlinarith
  exact hstep n d hd0 hdk hdW hbound

theorem dyadicUnitInterval_wall_eq_all {k : ℕ} (_hk : 0 < k)
    {W : Set DyadicRat} (hW : IsDyadicWall (dyadicUnitInterval k) W)
    {d : DyadicRat} (hd0 : 0 < d) (hdk : d < (k : DyadicRat)) (hdW : d ∈ W) :
    W = (dyadicUnitInterval k : Set DyadicRat) := by
  have hhalf_mem : (k : DyadicRat) * dyadicHalf ∈ W :=
    dyadicUnitInterval_wall_contains_half hW hd0 hdk hdW
  apply Set.Subset.antisymm hW.subset
  intro x hx
  have hk_sub_in : (k : DyadicRat) - x ∈ dyadicUnitInterval k := by
    refine ⟨sub_nonneg.mpr hx.2, ?_⟩
    rw [← dyadicToReal_le_iff, map_sub]
    have hx0R : (0 : ℝ) ≤ dyadicToReal x := by simpa using dyadicToReal_le_iff.mpr hx.1
    linarith
  have hmid : dyadicMid x ((k : DyadicRat) - x) = (k : DyadicRat) * dyadicHalf := by
    rw [dyadicMid_def, smul_eq_mul]
    have h : x + ((k : DyadicRat) - x) = (k : DyadicRat) := by ring
    rw [h, mul_comm]
  exact ((hW.mid_mem_iff hx hk_sub_in).mp (by rwa [hmid])).1

/-- **Lemma 2.7 (`L:3walls`)**: Every nonempty wall of $[0, k] \cap \mathbb{D}$ ($k > 0$)
is $\{0\}$, $\{k\}$, or the whole interval. -/
theorem dyadicUnitInterval_walls {k : ℕ} (hk : 0 < k)
    {W : Set DyadicRat} (hW : IsDyadicWall (dyadicUnitInterval k) W) (hWne : W.Nonempty) :
    W = {0} ∨ W = {(k : DyadicRat)} ∨ W = (dyadicUnitInterval k : Set DyadicRat) := by
  by_cases hmid : ∃ d ∈ W, 0 < d ∧ d < (k : DyadicRat)
  · obtain ⟨d, hdW, hd0, hdk⟩ := hmid
    exact Or.inr (Or.inr (dyadicUnitInterval_wall_eq_all hk hW hd0 hdk hdW))
  · push Not at hmid
    have hsub : W ⊆ {0, (k : DyadicRat)} := by
      intro x hxW
      have hx := hW.subset hxW
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp
      · have hxk : (k : DyadicRat) ≤ x := hmid x hxW hx0
        have heq : x = (k : DyadicRat) := le_antisymm hx.2 hxk
        simp [heq]
    by_cases h0 : (0 : DyadicRat) ∈ W
    · by_cases hkW : (k : DyadicRat) ∈ W
      · have h0_in : (0 : DyadicRat) ∈ dyadicUnitInterval k := ⟨le_rfl, Nat.cast_nonneg k⟩
        have hk_in : (k : DyadicRat) ∈ dyadicUnitInterval k := ⟨Nat.cast_nonneg k, le_rfl⟩
        have hmid_in : dyadicMid 0 (k : DyadicRat) ∈ W :=
          (hW.mid_mem_iff h0_in hk_in).mpr ⟨h0, hkW⟩
        have h0_lt : (0 : DyadicRat) < dyadicMid 0 (k : DyadicRat) := by
          rw [← dyadicToReal_lt_iff, map_zero, dyadicMid_def, smul_eq_mul, map_mul,
            dyadicToReal_dyadicHalf, map_add, map_zero, zero_add]
          have hkposR : (0 : ℝ) < dyadicToReal (k : DyadicRat) := by
            change (0 : ℝ) < ((k : DyadicRat) : ℝ); exact_mod_cast hk
          positivity
        have h_lt_k : dyadicMid 0 (k : DyadicRat) < (k : DyadicRat) := by
          rw [← dyadicToReal_lt_iff, dyadicMid_def, smul_eq_mul, map_mul,
            dyadicToReal_dyadicHalf, map_add, map_zero, zero_add]
          have hkposR : (0 : ℝ) < dyadicToReal (k : DyadicRat) := by
            change (0 : ℝ) < ((k : DyadicRat) : ℝ); exact_mod_cast hk
          linarith
        exact Or.inr (Or.inr (dyadicUnitInterval_wall_eq_all hk hW h0_lt h_lt_k hmid_in))
      · left
        apply Set.Subset.antisymm
        · intro x hxW
          rcases hsub hxW with rfl | rfl
          · rfl
          · exact absurd hxW hkW
        · exact Set.singleton_subset_iff.mpr h0
    · right; left
      obtain ⟨w, hwW⟩ := hWne
      have hwk : w = (k : DyadicRat) := by
        rcases hsub hwW with rfl | rfl
        · exact absurd hwW h0
        · rfl
      apply Set.Subset.antisymm
      · intro x hxW
        rcases hsub hxW with rfl | rfl
        · exact absurd hxW h0
        · rfl
      · exact Set.singleton_subset_iff.mpr (hwk ▸ hwW)

/-! ### 1-dimensional affine intervals & Lemma `L:3gen` -/

/-- The dyadic closed interval `[a, b]` inside `DyadicRat`. -/
@[expose]
def dyadicClosedInterval (a b : DyadicRat) : DyadicGroupoid DyadicRat where
  carrier := {x : DyadicRat | a ≤ x ∧ x ≤ b}
  mid_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · rw [← dyadicToReal_le_iff, dyadicMid_def, smul_eq_mul, map_mul,
        dyadicToReal_dyadicHalf, map_add]
      have hax := dyadicToReal_le_iff.mpr hx.1
      have hay := dyadicToReal_le_iff.mpr hy.1
      linarith
    · rw [← dyadicToReal_le_iff, dyadicMid_def, smul_eq_mul, map_mul,
        dyadicToReal_dyadicHalf, map_add]
      have hxb := dyadicToReal_le_iff.mpr hx.2
      have hyb := dyadicToReal_le_iff.mpr hy.2
      linarith

theorem dyadicClosedInterval_def (a b : DyadicRat) :
    (dyadicClosedInterval a b : Set DyadicRat) = {x : DyadicRat | a ≤ x ∧ x ≤ b} :=
  rfl

@[simp, grind =]
theorem mem_dyadicClosedInterval_iff {a b x : DyadicRat} :
    x ∈ dyadicClosedInterval a b ↔ a ≤ x ∧ x ≤ b :=
  Iff.rfl

/-- `[0, m]` for `m : ℕ` (`0 < m`) is generated by `{0, 1, m}`. -/
theorem mem_dyadicClosure_zero_one_nat {m : ℕ} (hm : 0 < m) {x : DyadicRat}
    (hx0 : 0 ≤ x) (hxm : x ≤ (m : DyadicRat)) :
    x ∈ dyadicClosure ({0, 1, (m : DyadicRat)} : Set DyadicRat) := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    have hw : x = (1 - x) • (0 : DyadicRat) + x • (1 : DyadicRat) := by
      simp [smul_eq_mul]
    rw [hw]
    exact (dyadicClosure ({0, 1, ((1 : ℕ) : DyadicRat)} : Set DyadicRat)).combo_mem
      (subset_dyadicClosure _ (by simp)) (subset_dyadicClosure _ (by simp)) hx0 (by simpa using hxm)
  · have hm2 : 2 ≤ m := by omega
    by_cases hx1 : x ≤ 1
    · have hw : x = (1 - x) • (0 : DyadicRat) + x • (1 : DyadicRat) := by
        simp [smul_eq_mul]
      rw [hw]
      exact (dyadicClosure ({0, 1, (m : DyadicRat)} : Set DyadicRat)).combo_mem
        (subset_dyadicClosure _ (by simp)) (subset_dyadicClosure _ (by simp)) hx0 hx1
    · push Not at hx1
      by_cases hx_top : x = (m : DyadicRat)
      · rw [hx_top]
        exact subset_dyadicClosure _ (by simp)
      · have hx_lt : x < (m : DyadicRat) := lt_of_le_of_ne hxm hx_top
        have hxR1 : (1 : ℝ) < dyadicToReal x := by simpa using dyadicToReal_lt_iff.mpr hx1
        have hxRm : dyadicToReal x < (m : ℝ) := by simpa using dyadicToReal_lt_iff.mpr hx_lt
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hgap : (dyadicToReal x - 1) / ((m : ℝ) - 1) < dyadicToReal x / (m : ℝ) := by
          rw [div_lt_div_iff₀ hm1_pos hm_pos]
          nlinarith
        obtain ⟨w₂, hw₂_gt, hw₂_lt⟩ := exists_dyadicRat_between hgap
        have hw₂_pos : 0 < w₂ := by
          rw [← dyadicToReal_lt_iff, map_zero]
          have h0 : 0 < (dyadicToReal x - 1) / ((m : ℝ) - 1) := div_pos (by linarith) hm1_pos
          linarith
        let w₁ : DyadicRat := x - (m : DyadicRat) * w₂
        let w₀ : DyadicRat := 1 - x + ((m : DyadicRat) - 1) * w₂
        have hw₁_nonneg : 0 ≤ w₁ := by
          rw [← dyadicToReal_le_iff, map_zero]
          have hw₁R : dyadicToReal w₁ = dyadicToReal x - (m : ℝ) * dyadicToReal w₂ := by
            have : w₁ = x - (m : DyadicRat) * w₂ := rfl
            rw [this, map_sub, map_mul]
            rfl
          rw [hw₁R]
          have h := (lt_div_iff₀ hm_pos).mp hw₂_lt
          linarith
        have hw₀_nonneg : 0 ≤ w₀ := by
          rw [← dyadicToReal_le_iff, map_zero]
          have hw₀R : dyadicToReal w₀ = 1 - dyadicToReal x + ((m : ℝ) - 1) * dyadicToReal w₂ := by
            have : w₀ = 1 - x + ((m : DyadicRat) - 1) * w₂ := rfl
            rw [this, map_add, map_sub, map_one, map_mul, map_sub, map_one]
            rfl
          rw [hw₀R]
          have h := (div_lt_iff₀ hm1_pos).mp hw₂_gt
          linarith
        have hsum1 : w₀ + w₁ + w₂ = 1 := by simp only [w₀, w₁]; ring
        have hcomb : w₀ • (0 : DyadicRat) + w₁ • (1 : DyadicRat) + w₂ • (m : DyadicRat) = x := by
          simp only [w₀, w₁, smul_eq_mul, mul_zero, zero_add, mul_one]; ring
        have h01 : (0 : DyadicRat) ≠ 1 := by norm_num
        have h0m : (0 : DyadicRat) ≠ (m : DyadicRat) := by
          intro h
          have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) h
          have hq' : (0 : ℚ) = (m : ℚ) := by simpa using hq
          have hm0 : m = 0 := by exact_mod_cast hq'.symm
          omega
        have h1m : (1 : DyadicRat) ≠ (m : DyadicRat) := by
          intro h
          have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) h
          have hq' : (1 : ℚ) = (m : ℚ) := by simpa using hq
          have hm1' : m = 1 := by exact_mod_cast hq'.symm
          omega
        let s : Finset DyadicRat := {0, 1, (m : DyadicRat)}
        let wt : DyadicRat → DyadicRat := fun y ↦
          if y = 0 then w₀ else if y = 1 then w₁ else w₂
        rw [mem_dyadicClosure_iff_exists_sum]
        refine ⟨s, wt, by simp [s], fun y hy ↦ ?_, ?_, ?_⟩
        · simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · simp [wt, hw₀_nonneg]
          · simp [wt, h01.symm, hw₁_nonneg]
          · simp [wt, h0m.symm, h1m.symm, hw₂_pos.le]
        · simp only [s]
          rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
            Finset.sum_singleton]
          simp only [wt, ↓reduceIte, h01.symm, h0m.symm, h1m.symm]
          calc w₀ + (w₁ + w₂) = w₀ + w₁ + w₂ := (add_assoc _ _ _).symm
            _ = 1 := hsum1
        · simp only [s]
          rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
            Finset.sum_singleton]
          simp only [wt, ↓reduceIte, h01.symm, h0m.symm, h1m.symm, smul_eq_mul, mul_zero,
            zero_add, mul_one]
          calc w₁ + w₂ * (m : DyadicRat) =
                w₀ • (0 : DyadicRat) + w₁ • (1 : DyadicRat) + w₂ • (m : DyadicRat) := by
                simp [smul_eq_mul]
            _ = x := hcomb

/-- Every nonzero element $u \in \mathbb{D}$ has `IsUnit u` iff when written as $a / 2^k$,
the odd part of $|a|$ is $1$, i.e. $|a|$ is a power of $2$. -/
theorem isUnit_dyadicRat_iff_abs_eq_two_pow (u : DyadicRat) :
    IsUnit u ↔ ∃ (s : DyadicRat) (k : ℤ), (s = 1 ∨ s = -1) ∧
      (u : ℚ) = (s : ℚ) * (2 : ℚ) ^ k := by
  constructor
  · rintro ⟨⟨u, v, huv, hvu⟩, rfl⟩
    obtain ⟨a, ka, ha⟩ := exists_int_div_two_pow u
    obtain ⟨b, kb, hb⟩ := exists_int_div_two_pow v
    have hq : ((u * v : DyadicRat) : ℚ) = 1 := by simp [huv]
    change (u : ℚ) * (v : ℚ) = 1 at hq
    rw [ha, hb] at hq
    have ha0 : a ≠ 0 := by intro h0; rw [h0] at hq; simp at hq
    have hm_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
    obtain ⟨r, l, hm_eq⟩ := exists_two_pow_mul_odd hm_pos
    have hl0 : l = 0 := by
      have h2pow : (2 : ℚ) ^ ka ≠ 0 := by positivity
      have h2powb : (2 : ℚ) ^ kb ≠ 0 := by positivity
      have heq_int : a * b = 2 ^ (ka + kb) := by
        have hq' : ((a * b : ℤ) : ℚ) = ((2 ^ (ka + kb) : ℕ) : ℚ) := by
          push_cast
          rw [pow_add]
          have h1 : (a : ℚ) / 2 ^ ka * ((b : ℚ) / 2 ^ kb) = 1 := hq
          field_simp [h2pow, h2powb] at h1 ⊢
          linarith
        exact_mod_cast hq'
      have hdvd : (2 * l + 1 : ℕ) ∣ 2 ^ (ka + kb) := by
        have hnat : a.natAbs * b.natAbs = 2 ^ (ka + kb) := by
          have := congrArg Int.natAbs heq_int
          simpa [Int.natAbs_mul] using this
        refine ⟨2 ^ r * b.natAbs, ?_⟩
        rw [← hnat, hm_eq]
        ring
      have hcop : Nat.Coprime (2 * l + 1) 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      have hdiv1 : (2 * l + 1 : ℕ) ∣ 1 :=
        (hcop.pow_right (ka + kb)).dvd_of_dvd_mul_left (by simpa using hdvd)
      have heq1 : 2 * l + 1 = 1 := Nat.dvd_one.mp hdiv1
      omega
    rw [hl0, mul_zero, zero_add, mul_one] at hm_eq
    by_cases ha_nonneg : 0 ≤ a
    · refine ⟨1, (r : ℤ) - (ka : ℤ), Or.inl rfl, ?_⟩
      have ha_eq : (a : ℚ) = (2 : ℚ) ^ r := by
        have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_nonneg
        have h2 : (a.natAbs : ℚ) = (2 : ℚ) ^ r := by exact_mod_cast hm_eq
        rw [← h1]
        exact_mod_cast h2
      rw [ha, ha_eq]
      simp [zpow_sub₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
    · refine ⟨-1, (r : ℤ) - (ka : ℤ), Or.inr rfl, ?_⟩
      have hlt : a < 0 := lt_of_not_ge ha_nonneg
      have ha_eq : (a : ℚ) = -(2 : ℚ) ^ r := by
        have h2 : (a.natAbs : ℚ) = (2 : ℚ) ^ r := by exact_mod_cast hm_eq
        have h3 : (a : ℚ) = -(a.natAbs : ℚ) := by
          have : a = -(a.natAbs : ℤ) := by omega
          exact_mod_cast this
        rw [h3, h2]
      rw [ha, ha_eq]
      simp [zpow_sub₀ (two_ne_zero : (2 : ℚ) ≠ 0), neg_div]
  · rintro ⟨s, k, hs, huq⟩
    have hus : IsUnit s := by
      rcases hs with rfl | rfl
      · exact isUnit_one
      · exact isUnit_one.neg
    have h2u : IsUnit (2 : DyadicRat) :=
      ⟨⟨2, dyadicHalf, two_mul_dyadicHalf, dyadicHalf_mul_two⟩, rfl⟩
    have hhalfu : IsUnit dyadicHalf :=
      ⟨⟨dyadicHalf, 2, dyadicHalf_mul_two, two_mul_dyadicHalf⟩, rfl⟩
    let p2k : DyadicRat := if 0 ≤ k then (2 : DyadicRat) ^ k.toNat else dyadicHalf ^ (-k).toNat
    have hp2k_unit : IsUnit p2k := by
      dsimp [p2k]
      split_ifs
      · exact h2u.pow _
      · exact hhalfu.pow _
    have hu_eq : u = s * p2k := by
      apply Subtype.ext
      change (u : ℚ) = (s : ℚ) * (p2k : ℚ)
      rw [huq]
      congr 1
      dsimp [p2k]
      split_ifs with hk0
      · have heq : ((2 : DyadicRat) ^ k.toNat : ℚ) = (2 : ℚ) ^ k := by
          have h1 : ((2 : DyadicRat) ^ k.toNat : ℚ) = (2 : ℚ) ^ k.toNat := rfl
          rw [h1, ← zpow_natCast (2 : ℚ) k.toNat, Int.toNat_of_nonneg hk0]
        exact heq.symm
      · have heq : ((dyadicHalf ^ (-k).toNat : DyadicRat) : ℚ) = (2 : ℚ) ^ k := by
          have h1 : ((dyadicHalf ^ (-k).toNat : DyadicRat) : ℚ) =
              ((dyadicHalf : ℚ) ^ (-k).toNat) := by push_cast; rfl
          rw [h1, coe_dyadicHalf, one_div, inv_pow, ← zpow_natCast (2 : ℚ) (-k).toNat,
            ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
        exact heq.symm
    rw [hu_eq]
    exact hus.mul hp2k_unit

theorem dyadicClosure_pair_eq_interval_iff {a b : DyadicRat} (hab : a < b) :
    (dyadicClosure ({a, b} : Set DyadicRat) : Set DyadicRat) =
      (dyadicClosedInterval a b : Set DyadicRat) ↔ IsUnit (b - a) := by
  constructor
  · intro heq
    obtain ⟨m, k, hba⟩ : ∃ (m k : ℕ),
        0 < m ∧ ((b - a : DyadicRat) : ℚ) = (m : ℚ) / (2 : ℚ) ^ k := by
      obtain ⟨z, k, hz⟩ := exists_int_div_two_pow (b - a)
      have hzpos : 0 < z := by
        have hba0 : (0 : ℚ) < ((b - a : DyadicRat) : ℚ) := sub_pos.mpr hab
        rw [hz] at hba0
        have h2 : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
        exact (Int.cast_pos (R := ℚ)).mp (by
          have := mul_pos hba0 h2
          rwa [div_mul_cancel₀ _ h2.ne'] at this)
      lift z to ℕ using hzpos.le
      exact ⟨z, k, by exact_mod_cast hzpos, hz⟩
    obtain ⟨r, l, hm_eq⟩ := exists_two_pow_mul_odd hba.1
    by_cases hl : l = 0
    · rw [hl, mul_zero, zero_add, mul_one] at hm_eq
      rw [isUnit_dyadicRat_iff_abs_eq_two_pow]
      refine ⟨1, (r : ℤ) - (k : ℤ), Or.inl rfl, ?_⟩
      rw [hba.2, hm_eq]
      push_cast
      rw [zpow_sub₀ (two_ne_zero : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast, one_mul]
    · exfalso
      let x : DyadicRat := a + (2 ^ r : DyadicRat) * dyadicHalf ^ k
      have hx_in : x ∈ (dyadicClosedInterval a b : Set DyadicRat) := by
        have hx_gt : a < x := by
          change (a : ℚ) < (x : ℚ)
          have hxq : (x : ℚ) = (a : ℚ) + (2 : ℚ) ^ r * ((dyadicHalf : ℚ) ^ k) := by
            push_cast [x]; rfl
          rw [hxq, coe_dyadicHalf, one_div, inv_pow]
          have hpos : (0 : ℚ) < (2 : ℚ) ^ r * ((2 : ℚ) ^ k)⁻¹ := by positivity
          linarith
        have hx_le : x ≤ b := by
          have hstep : ((2 ^ r : ℕ) : ℚ) / (2 : ℚ) ^ k ≤ ((b - a : DyadicRat) : ℚ) := by
            rw [hba.2, hm_eq]
            have h1 : ((2 ^ r : ℕ) : ℚ) ≤ ((2 ^ r : ℕ) : ℚ) * ((2 * l + 1 : ℕ) : ℚ) := by
              have hge1 : (1 : ℚ) ≤ ((2 * l + 1 : ℕ) : ℚ) := by
                exact_mod_cast (by omega : 1 ≤ 2 * l + 1)
              nlinarith [show (0 : ℚ) ≤ ((2 ^ r : ℕ) : ℚ) by positivity]
            have hmul : ((2 ^ r * (2 * l + 1) : ℕ) : ℚ) =
                ((2 ^ r : ℕ) : ℚ) * ((2 * l + 1 : ℕ) : ℚ) := by push_cast; rfl
            rw [hmul]
            exact div_le_div_of_nonneg_right h1 (by positivity)
          change (x : ℚ) ≤ (b : ℚ)
          have hxq : (x : ℚ) = (a : ℚ) + ((2 ^ r : ℕ) : ℚ) / (2 : ℚ) ^ k := by
            have hx1 : (x : ℚ) = (a : ℚ) + ((2 ^ r : ℕ) : ℚ) * ((dyadicHalf : ℚ) ^ k) := by
              change ((a + (2 : DyadicRat) ^ r * dyadicHalf ^ k : DyadicRat) : ℚ) = _
              push_cast; rfl
            rw [hx1, coe_dyadicHalf, one_div, inv_pow, div_eq_mul_inv]
          rw [hxq]
          have hbaq : ((b - a : DyadicRat) : ℚ) = (b : ℚ) - (a : ℚ) := rfl
          linarith
        exact ⟨hx_gt.le, hx_le⟩
      have hx_cl : x ∈ (dyadicClosure ({a, b} : Set DyadicRat) : Set DyadicRat) := heq.symm ▸ hx_in
      rw [SetLike.mem_coe, mem_dyadicClosure_iff_exists_sum] at hx_cl
      obtain ⟨s, w, hsS, _, hw1, hcomb⟩ := hx_cl
      have hsub : s ⊆ {a, b} := fun y hy ↦ by simpa using hsS hy
      let wa : DyadicRat := if a ∈ s then w a else 0
      let wb : DyadicRat := if b ∈ s then w b else 0
      have hsum1 : wa + wb = 1 := by
        rw [← hw1]
        have heq_sum : ∑ y ∈ s, w y = wa + wb := by
          by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
          · have hs_eq : s = {a, b} := Finset.Subset.antisymm hsub (fun y hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> assumption)
            rw [hs_eq, Finset.sum_insert (by simp [hab.ne]), Finset.sum_singleton]
            simp [wa, wb, ha, hb]
          · have hs_eq : s = {a} := Finset.Subset.antisymm (fun y hy ↦ by
              rcases Finset.mem_insert.mp (hsub hy) with rfl | hyb
              · simp
              · simp only [Finset.mem_singleton] at hyb; subst hyb; exact absurd hy hb)
              (Finset.singleton_subset_iff.mpr ha)
            rw [hs_eq, Finset.sum_singleton]
            simp [wa, wb, ha, hb]
          · have hs_eq : s = {b} := Finset.Subset.antisymm (fun y hy ↦ by
              rcases Finset.mem_insert.mp (hsub hy) with rfl | hyb
              · exact absurd hy ha
              · exact hyb)
              (Finset.singleton_subset_iff.mpr hb)
            rw [hs_eq, Finset.sum_singleton]
            simp [wa, wb, ha, hb]
          · have hs_eq : s = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦ by
              rcases Finset.mem_insert.mp (hsub hy) with rfl | hyb
              · exact ha hy
              · simp only [Finset.mem_singleton] at hyb; subst hyb; exact hb hy
            rw [hs_eq]
            simp [wa, wb, ha, hb]
        exact heq_sum.symm
      have hcomb_ab : wa • a + wb • b = x := by
        rw [← hcomb]
        by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
        · have hs_eq : s = {a, b} := Finset.Subset.antisymm hsub (fun y hy ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption)
          rw [hs_eq, Finset.sum_insert (by simp [hab.ne]), Finset.sum_singleton]
          simp [wa, wb, ha, hb]
        · have hs_eq : s = {a} := Finset.Subset.antisymm (fun y hy ↦ by
            rcases Finset.mem_insert.mp (hsub hy) with rfl | hyb
            · simp
            · simp only [Finset.mem_singleton] at hyb; subst hyb; exact absurd hy hb)
            (Finset.singleton_subset_iff.mpr ha)
          rw [hs_eq, Finset.sum_singleton]
          simp [wa, wb, ha, hb]
        · have hs_eq : s = {b} := Finset.Subset.antisymm (fun y hy ↦ by
            rcases Finset.mem_insert.mp (hsub hy) with rfl | hyb
            · exact absurd hy ha
            · exact hyb)
            (Finset.singleton_subset_iff.mpr hb)
          rw [hs_eq, Finset.sum_singleton]
          simp [wa, wb, ha, hb]
        · have hs_eq : s = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦ by
            rcases Finset.mem_insert.mp (hsub hy) with rfl | hyb
            · exact ha hy
            · simp only [Finset.mem_singleton] at hyb; subst hyb; exact hb hy
          rw [hs_eq] at hw1
          simp at hw1
      have hwa_eq : wa = 1 - wb := eq_sub_of_add_eq hsum1
      have hwb_mul : wb * (b - a) = (2 ^ r : DyadicRat) * dyadicHalf ^ k := by
        have h1 : wa • a + wb • b = a + wb * (b - a) := by
          rw [hwa_eq, smul_eq_mul, smul_eq_mul]
          ring
        rw [h1] at hcomb_ab
        have h2 : a + wb * (b - a) = a + (2 ^ r : DyadicRat) * dyadicHalf ^ k := hcomb_ab
        exact add_left_cancel h2
      obtain ⟨aw, kw, haw⟩ := exists_int_div_two_pow wb
      have hq_eq : ((wb : DyadicRat) : ℚ) * ((b - a : DyadicRat) : ℚ) =
          (((2 ^ r : DyadicRat) * dyadicHalf ^ k : DyadicRat) : ℚ) := by
        exact_mod_cast congrArg (fun d : DyadicRat ↦ (d : ℚ)) hwb_mul
      rw [haw, hba.2, hm_eq] at hq_eq
      have hq_lhs : (aw : ℚ) / 2 ^ kw * ((2 ^ r * (2 * l + 1) : ℕ) : ℚ) / 2 ^ k =
          ((2 ^ r : ℕ) : ℚ) / 2 ^ k := by
        have hpow_r : (((2 ^ r : DyadicRat) : ℚ)) = ((2 ^ r : ℕ) : ℚ) := by push_cast; rfl
        have hpow_k : (((dyadicHalf ^ k : DyadicRat) : ℚ)) = ((2 : ℚ) ^ k)⁻¹ := by
          push_cast; rw [coe_dyadicHalf, one_div, inv_pow]
        have hq' : (aw : ℚ) / 2 ^ kw * (((2 ^ r * (2 * l + 1) : ℕ) : ℚ) / 2 ^ k) =
            ((2 ^ r : DyadicRat) : ℚ) * ((dyadicHalf ^ k : DyadicRat) : ℚ) := by
          simpa using hq_eq
        rw [hpow_r, hpow_k, ← div_eq_mul_inv] at hq'
        linarith [show (aw : ℚ) / 2 ^ kw * (((2 ^ r * (2 * l + 1) : ℕ) : ℚ) / 2 ^ k) =
          (aw : ℚ) / 2 ^ kw * ((2 ^ r * (2 * l + 1) : ℕ) : ℚ) / 2 ^ k by ring]
      have h2k_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
      have h2kw_ne : (2 : ℚ) ^ kw ≠ 0 := by positivity
      have h2r_ne : (2 : ℚ) ^ r ≠ 0 := by positivity
      have hint_eq : aw * (2 * l + 1 : ℤ) = (2 : ℤ) ^ kw := by
        have hq' : ((aw * (2 * l + 1 : ℤ) : ℤ) : ℚ) = (((2 : ℤ) ^ kw : ℤ) : ℚ) := by
          push_cast at hq_lhs ⊢
          field_simp [h2k_ne, h2kw_ne, h2r_ne] at hq_lhs ⊢
          linarith
        exact_mod_cast hq'
      have hdvd : (2 * l + 1 : ℕ) ∣ 2 ^ kw := by
        have hnat := congrArg Int.natAbs hint_eq
        have h1 : aw.natAbs * (2 * l + 1) = 2 ^ kw := by
          have hcast : ((2 * l + 1 : ℤ)).natAbs = 2 * l + 1 := by omega
          simpa [Int.natAbs_mul, hcast] using hnat
        exact ⟨aw.natAbs, by rw [mul_comm]; exact h1.symm⟩
      have hcop : Nat.Coprime (2 * l + 1) 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      have hdiv1 : (2 * l + 1 : ℕ) ∣ 1 := by
        have hp := hcop.pow_right kw
        have hdvd' : 2 * l + 1 ∣ 2 ^ kw * 1 := by simpa using hdvd
        exact hp.dvd_of_dvd_mul_left hdvd'
      have heq1 : 2 * l + 1 = 1 := Nat.dvd_one.mp hdiv1
      omega
  · intro ⟨u, hu⟩
    apply Set.Subset.antisymm
    · intro x hx
      refine dyadicClosure_induction (S := ({a, b} : Set DyadicRat))
        (p := fun y ↦ y ∈ dyadicClosedInterval a b)
        (fun y hy ↦ by
          rcases hy with rfl | rfl
          · exact ⟨le_rfl, hab.le⟩
          · exact ⟨hab.le, le_rfl⟩)
        (fun x y hx' hy' ↦ (dyadicClosedInterval a b).mid_mem hx' hy') hx
    · rintro x ⟨hax, hxb⟩
      let r : DyadicRat := (x - a) * (u⁻¹ : DyadicRatˣ)
      have hu_pos : 0 < (u : DyadicRat) := by rw [hu]; exact sub_pos.mpr hab
      have hinv_pos : 0 < ((u⁻¹ : DyadicRatˣ) : DyadicRat) := by
        rw [← dyadicToReal_lt_iff, map_zero]
        have huR : 0 < dyadicToReal (u : DyadicRat) := by
          simpa using dyadicToReal_lt_iff.mpr hu_pos
        have hmul : dyadicToReal (u : DyadicRat) *
            dyadicToReal ((u⁻¹ : DyadicRatˣ) : DyadicRat) = 1 := by
          rw [← map_mul]; simp
        nlinarith
      have hr0 : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hax) hinv_pos.le
      have hr1 : r ≤ 1 := by
        have h1 : x - a ≤ (u : DyadicRat) := by rw [hu]; exact sub_le_sub_right hxb a
        calc r = (x - a) * ((u⁻¹ : DyadicRatˣ) : DyadicRat) := rfl
          _ ≤ (u : DyadicRat) * ((u⁻¹ : DyadicRatˣ) : DyadicRat) :=
              mul_le_mul_of_nonneg_right h1 hinv_pos.le
          _ = 1 := Units.mul_inv u
      have hx_eq : x = (1 - r) • a + r • b := by
        have hrb : r * (u : DyadicRat) = x - a := by
          dsimp [r]
          rw [mul_assoc, Units.inv_mul, mul_one]
        calc x = a + (x - a) := by ring
          _ = a + r * (u : DyadicRat) := by rw [hrb]
          _ = a + r * (b - a) := by rw [hu]
          _ = (1 - r) • a + r • b := by rw [smul_eq_mul, smul_eq_mul]; ring
      rw [hx_eq]
      exact (dyadicClosure ({a, b} : Set DyadicRat)).combo_mem
        (subset_dyadicClosure _ (by simp)) (subset_dyadicClosure _ (by simp)) hr0 hr1

private theorem mem_dyadicClosure_zero_twoPow_nat {n m : ℕ} (hnm : 2 ^ n < m) {x : DyadicRat}
    (hx0 : 0 ≤ x) (hxm : x ≤ (m : DyadicRat)) :
    x ∈ dyadicClosure ({0, ((2 ^ n : ℕ) : DyadicRat), (m : DyadicRat)} : Set DyadicRat) := by
  have h1_mem : (1 : DyadicRat) ∈
      dyadicClosure ({0, ((2 ^ n : ℕ) : DyadicRat), (m : DyadicRat)} : Set DyadicRat) := by
    have h0_mem : (0 : DyadicRat) ∈
        dyadicClosure ({0, ((2 ^ n : ℕ) : DyadicRat), (m : DyadicRat)} : Set DyadicRat) :=
      subset_dyadicClosure _ (by simp)
    have h2_mem : ((2 ^ n : ℕ) : DyadicRat) ∈
        dyadicClosure ({0, ((2 ^ n : ℕ) : DyadicRat), (m : DyadicRat)} : Set DyadicRat) :=
      subset_dyadicClosure _ (by simp)
    have hhalf0 : (0 : DyadicRat) ≤ dyadicHalf ^ n := by
      rw [← dyadicToReal_le_iff, map_zero, map_pow, dyadicToReal_dyadicHalf]
      positivity
    have hhalf1 : dyadicHalf ^ n ≤ 1 := by
      rw [← dyadicToReal_le_iff, map_one, map_pow, dyadicToReal_dyadicHalf]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have h1_eq : (1 : DyadicRat) =
        (1 - dyadicHalf ^ n) • (0 : DyadicRat) + (dyadicHalf ^ n) • ((2 ^ n : ℕ) : DyadicRat) := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
      push_cast
      rw [← mul_pow, dyadicHalf_mul_two, one_pow]
    rw [h1_eq]
    exact (dyadicClosure _).combo_mem h0_mem h2_mem hhalf0 hhalf1
  have hm_pos : 0 < m := by
    have h2pos : 0 < 2 ^ n := by positivity
    omega
  have hx_sub := mem_dyadicClosure_zero_one_nat hm_pos hx0 hxm
  have hsub : dyadicClosure ({0, 1, (m : DyadicRat)} : Set DyadicRat) ≤
      dyadicClosure ({0, ((2 ^ n : ℕ) : DyadicRat), (m : DyadicRat)} : Set DyadicRat) := by
    intro y hy
    refine dyadicClosure_induction (S := ({0, 1, (m : DyadicRat)} : Set DyadicRat))
      (p := fun z ↦ z ∈ dyadicClosure
        ({0, ((2 ^ n : ℕ) : DyadicRat), (m : DyadicRat)} : Set DyadicRat))
      (fun z hz ↦ by
        rcases hz with rfl | rfl | rfl
        · exact subset_dyadicClosure _ (by simp)
        · exact h1_mem
        · exact subset_dyadicClosure _ (by simp))
      (fun x₁ x₂ hx₁ hx₂ ↦ (dyadicClosure _).mid_mem hx₁ hx₂) hy
  exact hsub hx_sub

/-- **Lemma 3.1 (`L:3gen`)**: Let $a < b < c$ in $\mathbb{D}$. If one of $[a, b]$ or $[b, c]$
forms a dyadic simplex (i.e., coincides with `dyadicClosure {a, b}` or `dyadicClosure {b, c}`),
then `dyadicClosure {a, b, c}` coincides with the full dyadic interval `[a, c]`. -/
theorem dyadicInterval_three_gen {a b c : DyadicRat} (hab : a < b) (hbc : b < c)
    (hsimp : (dyadicClosure ({a, b} : Set DyadicRat) : Set DyadicRat) =
        (dyadicClosedInterval a b : Set DyadicRat) ∨
      (dyadicClosure ({b, c} : Set DyadicRat) : Set DyadicRat) =
        (dyadicClosedInterval b c : Set DyadicRat)) :
    (dyadicClosure ({a, b, c} : Set DyadicRat) : Set DyadicRat) =
      (dyadicClosedInterval a c : Set DyadicRat) := by
  have hsub_le : (dyadicClosure ({a, b, c} : Set DyadicRat) : Set DyadicRat) ⊆
      (dyadicClosedInterval a c : Set DyadicRat) := by
    intro x hx
    refine dyadicClosure_induction (S := ({a, b, c} : Set DyadicRat))
      (p := fun y ↦ y ∈ dyadicClosedInterval a c)
      (fun y hy ↦ by
        rcases hy with rfl | rfl | rfl
        · exact ⟨le_rfl, (hab.trans hbc).le⟩
        · exact ⟨hab.le, hbc.le⟩
        · exact ⟨(hab.trans hbc).le, le_rfl⟩)
      (fun x y hx' hy' ↦ (dyadicClosedInterval a c).mid_mem hx' hy') hx
  apply Set.Subset.antisymm hsub_le
  have hleft : ∀ {a' b' c' : DyadicRat}, a' < b' → b' < c' → IsUnit (b' - a') →
      ∀ x ∈ dyadicClosedInterval a' c',
        x ∈ dyadicClosure ({a', b', c'} : Set DyadicRat) := by
    intro a' b' c' ha'b' hb'c' ⟨u, hu⟩ x ⟨hax, hxc⟩
    let d : DyadicRat := (c' - a') * (u⁻¹ : DyadicRatˣ)
    have hu_pos : 0 < (u : DyadicRat) := by rw [hu]; exact sub_pos.mpr ha'b'
    have hinv_pos : 0 < ((u⁻¹ : DyadicRatˣ) : DyadicRat) := by
      rw [← dyadicToReal_lt_iff, map_zero]
      have huR : 0 < dyadicToReal (u : DyadicRat) := by
        simpa using dyadicToReal_lt_iff.mpr hu_pos
      have hmul : dyadicToReal (u : DyadicRat) *
          dyadicToReal ((u⁻¹ : DyadicRatˣ) : DyadicRat) = 1 := by
        rw [← map_mul]; simp
      nlinarith
    have hd_gt1 : 1 < d := by
      have h1 : (u : DyadicRat) < c' - a' := by rw [hu]; linarith
      calc (1 : DyadicRat) = (u : DyadicRat) * ((u⁻¹ : DyadicRatˣ) : DyadicRat) :=
            (Units.mul_inv u).symm
        _ < (c' - a') * ((u⁻¹ : DyadicRatˣ) : DyadicRat) :=
            mul_lt_mul_of_pos_right h1 hinv_pos
    obtain ⟨m, n, hm_eq⟩ : ∃ (m n : ℕ), (d : ℚ) = (m : ℚ) / (2 : ℚ) ^ n := by
      obtain ⟨z, n, hz⟩ := exists_int_div_two_pow d
      have hd0 : (0 : ℚ) < (d : ℚ) := lt_trans zero_lt_one hd_gt1
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
      have hz0 : 0 < z := (Int.cast_pos (R := ℚ)).mp (by
        have := mul_pos hd0 h2pos; rw [hz, div_mul_cancel₀ _ h2pos.ne'] at this; exact this)
      lift z to ℕ using hz0.le
      exact ⟨z, n, hz⟩
    have hnm : 2 ^ n < m := by
      have h1 : (1 : ℚ) < (m : ℚ) / (2 : ℚ) ^ n := by rw [← hm_eq]; exact_mod_cast hd_gt1
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
      have h2lt : (2 : ℚ) ^ n < (m : ℚ) := (one_lt_div h2pos).mp h1
      exact_mod_cast h2lt
    let y : DyadicRat := (x - a') * ((u⁻¹ : DyadicRatˣ) : DyadicRat) * ((2 ^ n : ℕ) : DyadicRat)
    have hy0 : 0 ≤ y := by
      refine mul_nonneg (mul_nonneg (sub_nonneg.mpr hax) hinv_pos.le) ?_
      exact Nat.cast_nonneg _
    have hym : y ≤ (m : DyadicRat) := by
      have h2nn : (0 : DyadicRat) ≤ ((2 ^ n : ℕ) : DyadicRat) := Nat.cast_nonneg _
      have h1 : (x - a') * ((u⁻¹ : DyadicRatˣ) : DyadicRat) ≤ d :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hxc a') hinv_pos.le
      have h2 : y ≤ d * ((2 ^ n : ℕ) : DyadicRat) := mul_le_mul_of_nonneg_right h1 h2nn
      have hdm : d * ((2 ^ n : ℕ) : DyadicRat) = (m : DyadicRat) := by
        apply Subtype.ext
        change (d : ℚ) * ((2 ^ n : ℕ) : ℚ) = (m : ℚ)
        rw [hm_eq, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      exact h2.trans_eq hdm
    have hy_in := mem_dyadicClosure_zero_twoPow_nat hnm hy0 hym
    let g : DyadicRat →ᵃ[DyadicRat] DyadicRat :=
      { toFun := fun t ↦ a' + t * dyadicHalf ^ n * (u : DyadicRat)
        linear :=
          { toFun := fun t ↦ t * dyadicHalf ^ n * (u : DyadicRat)
            map_add' := fun t₁ t₂ ↦ by ring
            map_smul' := fun r t ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring }
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
          ring }
    have hg0 : g 0 = a' := by simp [g]
    have hg2 : g ((2 ^ n : ℕ) : DyadicRat) = b' := by
      simp only [g, AffineMap.coe_mk]
      have hpow : ((2 ^ n : ℕ) : DyadicRat) * dyadicHalf ^ n = 1 := by
        push_cast
        rw [← mul_pow, two_mul_dyadicHalf, one_pow]
      rw [hpow, one_mul, hu]
      ring
    have hgm : g (m : DyadicRat) = c' := by
      simp only [g, AffineMap.coe_mk]
      have hdm : (m : DyadicRat) * dyadicHalf ^ n = d := by
        apply Subtype.ext
        change (m : ℚ) * ((dyadicHalf : ℚ) ^ n) = (d : ℚ)
        rw [hm_eq, coe_dyadicHalf, one_div, inv_pow, ← div_eq_mul_inv]
      rw [hdm]
      dsimp [d]
      rw [mul_assoc, Units.inv_mul, mul_one]
      ring
    have hgy : g y = x := by
      simp only [g, AffineMap.coe_mk, y]
      have hpow : ((2 ^ n : ℕ) : DyadicRat) * dyadicHalf ^ n = 1 := by
        push_cast
        rw [← mul_pow, two_mul_dyadicHalf, one_pow]
      calc a' + (x - a') * ((u⁻¹ : DyadicRatˣ) : DyadicRat) * ((2 ^ n : ℕ) : DyadicRat) *
              dyadicHalf ^ n * (u : DyadicRat)
          = a' + (x - a') * (((u⁻¹ : DyadicRatˣ) : DyadicRat) * (u : DyadicRat)) *
              (((2 ^ n : ℕ) : DyadicRat) * dyadicHalf ^ n) := by ring
        _ = x := by rw [Units.inv_mul, hpow]; ring
    rw [← hgy]
    refine dyadicClosure_induction
      (S := ({0, ((2 ^ n : ℕ) : DyadicRat), (m : DyadicRat)} : Set DyadicRat))
      (p := fun t ↦ g t ∈ dyadicClosure ({a', b', c'} : Set DyadicRat))
      (fun t ht ↦ by
        rcases ht with rfl | rfl | rfl
        · rw [hg0]; exact subset_dyadicClosure _ (by simp)
        · rw [hg2]; exact subset_dyadicClosure _ (by simp)
        · rw [hgm]; exact subset_dyadicClosure _ (by simp))
      (fun t₁ t₂ ht₁ ht₂ ↦ by
        rw [affineMap_dyadicMid g]
        exact (dyadicClosure _).mid_mem ht₁ ht₂) hy_in
  rcases hsimp with hL | hR
  · rw [dyadicClosure_pair_eq_interval_iff hab] at hL
    exact fun x hx ↦ hleft hab hbc hL x hx
  · rw [dyadicClosure_pair_eq_interval_iff hbc] at hR
    intro x ⟨hax, hxc⟩
    have hu_neg : IsUnit ((-b) - (-c)) := by
      simpa [sub_eq_add_neg, add_comm] using hR
    have hx_neg : -x ∈ dyadicClosedInterval (-c) (-a) :=
      ⟨neg_le_neg hxc, neg_le_neg hax⟩
    have hx_mem := hleft (neg_lt_neg hbc) (neg_lt_neg hab) hu_neg (-x) hx_neg
    let negMap : DyadicRat →ᵃ[DyadicRat] DyadicRat :=
      { toFun := fun t ↦ -t
        linear := -LinearMap.id
        map_vadd' := fun p v ↦ by simp [vadd_eq_add]; ring }
    have hneg_mem : negMap (-x) ∈ dyadicClosure ({a, b, c} : Set DyadicRat) := by
      refine dyadicClosure_induction (S := ({-c, -b, -a} : Set DyadicRat))
        (p := fun t ↦ negMap t ∈ dyadicClosure ({a, b, c} : Set DyadicRat))
        (fun t ht ↦ by
          rcases ht with rfl | rfl | rfl
          · have h1 : negMap (-c) = c := by simp [negMap]
            rw [h1]; exact subset_dyadicClosure _ (by simp)
          · have h1 : negMap (-b) = b := by simp [negMap]
            rw [h1]; exact subset_dyadicClosure _ (by simp)
          · have h1 : negMap (-a) = a := by simp [negMap]
            rw [h1]; exact subset_dyadicClosure _ (by simp))
        (fun t₁ t₂ ht₁ ht₂ ↦ by
          rw [affineMap_dyadicMid negMap]
          exact (dyadicClosure _).mid_mem ht₁ ht₂) hx_mem
    simpa [negMap] using hneg_mem

end Papers.arxiv_2403_17028
