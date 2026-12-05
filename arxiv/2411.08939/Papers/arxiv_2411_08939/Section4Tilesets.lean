module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.Defs
public import Papers.arxiv_2411_08939.Symmetry
public import Papers.arxiv_2411_08939.TransitionsNotL1

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Seven Even Bicolor Tilesets Outside `L^1`: Weak Factors and Weak Mixing for `T_1..T_6`

This module defines the seven representative even bicolor Wang tilesets `sec4T1`..`sec4T7` of
Section 4, establishes weak factor maps from each `wangSubshift sec4T_k` onto `zBarSubshift`, and
proves weak mixing for `wangSubshift sec4T1`..`wangSubshift sec4T6` (under standard Lean axioms).
The non-weakly-mixing seventh tileset `sec4T7` (via the zigzag subshifts `Z` and `Z_0`) and the
combined non-`L^1` theorem for all seven tilesets are completed in `Section4Zigzag`.

## Main declarations

* `Papers.arxiv_2411_08939.sec4T1`..`sec4T7`: the seven representative even bicolor Wang tilesets
  studied in Section 4, together with their canonical minimal orbit bitmasks.
* `Papers.arxiv_2411_08939.weakFactor_zBar_sec4T1`..`weakFactor_zBar_sec4T7`: weak factor maps
  onto `zBarSubshift`.
* `Papers.arxiv_2411_08939.isWeaklyMixing_sec4T1`..`isWeaklyMixing_sec4T6`: weak mixing of
  `wangSubshift sec4T1`..`wangSubshift sec4T6`.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 4, Lemma 4.3, Lemma 4.4, and weak mixing of
  `T_1`–`T_6`): complete formalization of the weak factor maps onto `\overline{ℤ}` and weak
  mixing of the first six tilesets.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### The Seven Even Bicolor Tilesets of Section 4 -/

/-- Representative tileset `T_1 = {0000, 0110, 1010, 0101}` (irregular chevrons, orbit `99`). -/
def sec4T1 : Finset BicolorTile := {t0000, t0110, t1010, t0101}

/-- Representative tileset `T_2 = {0000, 0110, 0011, 1010}` (histograms, orbit `45`). -/
def sec4T2 : Finset BicolorTile := {t0000, t0110, t0011, t1010}

/-- Representative tileset `T_3 = {0000, 0110, 1010, 0101, 1111}` (crossing brackets, orbit `227`).
-/
def sec4T3 : Finset BicolorTile := {t0000, t0110, t1010, t0101, t1111}

/-- Representative tileset `T_4 = {0000, 0110, 0011, 1010, 0101}` (staples with gaps, orbit `103`).
-/
def sec4T4 : Finset BicolorTile := {t0000, t0110, t0011, t1010, t0101}

/-- Representative tileset `T_5 = {0000, 1100, 0110, 0011, 1111}` (slanted histograms, orbit `110`).
-/
def sec4T5 : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1111}

/-- Representative tileset `T_6 = {0000, 0110, 0011, 1010, 0101, 1111}` (overlapping staples,
orbit `231`). -/
def sec4T6 : Finset BicolorTile := {t0000, t0110, t0011, t1010, t0101, t1111}

/-- Representative tileset `T_7 = {0000, 0110, 0011, 1111}` (nested staples, orbit `102`). -/
def sec4T7 : Finset BicolorTile := {t0000, t0110, t0011, t1111}

/-- Canonical minimal orbit bitmask of `sec4T1` is `99`. -/
theorem minOrbitMask8_sec4T1 : minOrbitMask8 (tilesetToMask sec4T1) = 99 := by decide

/-- Canonical minimal orbit bitmask of `sec4T2` is `45`. -/
theorem minOrbitMask8_sec4T2 : minOrbitMask8 (tilesetToMask sec4T2) = 45 := by decide

/-- Canonical minimal orbit bitmask of `sec4T3` is `227`. -/
theorem minOrbitMask8_sec4T3 : minOrbitMask8 (tilesetToMask sec4T3) = 227 := by decide

/-- Canonical minimal orbit bitmask of `sec4T4` is `103`. -/
theorem minOrbitMask8_sec4T4 : minOrbitMask8 (tilesetToMask sec4T4) = 103 := by decide

/-- Canonical minimal orbit bitmask of `sec4T5` is `110`. -/
theorem minOrbitMask8_sec4T5 : minOrbitMask8 (tilesetToMask sec4T5) = 110 := by decide

/-- Canonical minimal orbit bitmask of `sec4T6` is `231`. -/
theorem minOrbitMask8_sec4T6 : minOrbitMask8 (tilesetToMask sec4T6) = 231 := by decide

/-- Canonical minimal orbit bitmask of `sec4T7` is `102`. -/
theorem minOrbitMask8_sec4T7 : minOrbitMask8 (tilesetToMask sec4T7) = 102 := by decide

/-! ### Weak Factor Maps onto `\overline{ℤ}` -/

private def row0Hom : Zd 1 →+ Zd 2 where
  toFun p := vec2 (p 0) 0
  map_zero' := vec2_zero
  map_add' p q := by simpa using vec2_add (p 0) 0 (q 0) 0

private def diagHom : Zd 1 →+ Zd 2 where
  toFun p := vec2 (p 0) (p 0)
  map_zero' := vec2_zero
  map_add' p q := vec2_add (p 0) (p 0) (q 0) (q 0)

private theorem weakFactor_zBar_of_row0 {T : Set BicolorTile}
    (h_right : ∀ t ∈ T, t.right = false → t = t0000 ∨ t = t0101)
    (h0 : t0000 ∈ T)
    (h1 : ∃ t₁ ∈ T, t₁ ≠ t0000 ∧ t₁ ≠ t0101 ∧ t₁.right = t₁.left ∧ t₁.top = t₁.bottom)
    (hstep : ∀ m : ℤ, ∃ x ∈ wangSubshift T,
      ∀ i : ℤ, decide (x (vec2 i 0) ≠ t0000 ∧ x (vec2 i 0) ≠ t0101) = decide (m ≤ i)) :
    IsSubshiftWeakFactor (wangSubshift T) zBarSubshift := by
  let sym : BicolorTile → Bool := fun t ↦ decide (t ≠ t0000 ∧ t ≠ t0101)
  have hmem : ∀ x : wangSubshift T, (fun p : Zd 1 ↦ sym (x.1 (vec2 (p 0) 0))) ∈ zBarSubshift := by
    intro x; rw [mem_zBarSubshift_iff]; intro i hi; by_contra hnot
    have hfalse : sym (x.1 (vec2 (i + 1) 0)) = false := by
      cases h : sym (x.1 (vec2 (i + 1) 0)) <;> simp_all
    have hor : x.1 (vec2 (i + 1) 0) = t0000 ∨ x.1 (vec2 (i + 1) 0) = t0101 := by
      dsimp only [sym] at hfalse
      rw [decide_eq_false_iff_not, not_and_or, not_not, not_not] at hfalse; exact hfalse
    have hleft : (x.1 (vec2 (i + 1) 0)).left = false := by rcases hor with h | h <;> rw [h] <;> rfl
    have hright : (x.1 (vec2 i 0)).right = false := by
      have hh := x.2.2.1 (vec2 i 0); rwa [← vec2_add, add_zero, hleft] at hh
    rcases h_right (x.1 (vec2 i 0)) (x.2.1 (vec2 i 0)) hright with h0' | h1'
    · simp [sym, h0'] at hi
    · simp [sym, h1'] at hi
  let f : wangSubshift T → zBarSubshift := fun x ↦ ⟨fun p ↦ sym (x.1 (vec2 (p 0) 0)), hmem x⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_pi fun p ↦
      (continuous_of_discreteTopology (f := sym)).comp
        ((continuous_apply (vec2 (p 0) 0)).comp continuous_subtype_val)) _
  refine ⟨f, row0Hom, hf_cont, fun y ↦ ?_, fun p x ↦ Subtype.ext <| funext fun q ↦ ?_⟩
  · rcases mem_zBarSubshift_cases y.2 with hy | hy | ⟨m, hy⟩
    · refine ⟨⟨fun _ ↦ t0000, fun _ ↦ h0, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Subtype.ext <| funext fun p ↦ ?_⟩
      rw [hy]; rfl
    · obtain ⟨t₁, ht₁T, ht₁0, ht₁1, ht₁RL, ht₁TB⟩ := h1
      refine ⟨⟨fun _ ↦ t₁, fun _ ↦ ht₁T, fun _ ↦ ht₁RL, fun _ ↦ ht₁TB⟩,
        Subtype.ext <| funext fun p ↦ ?_⟩
      rw [hy]; exact decide_eq_true ⟨ht₁0, ht₁1⟩
    · obtain ⟨x, hx, hx_eq⟩ := hstep m
      exact ⟨⟨x, hx⟩, Subtype.ext <| funext fun p ↦ by rw [hy]; exact hx_eq (p 0)⟩
  · change sym (x.1 (vec2 (p 0 + q 0) 0)) = sym (x.1 (vec2 (p 0) 0 + vec2 (q 0) 0))
    rw [← vec2_add, add_zero]

private def stepConfigT1 (m : ℤ) (p : Zd 2) : BicolorTile :=
  if p 1 = 0 then
    if p 0 < m then t0000 else if p 0 = m then t0110 else t1010
  else if 1 ≤ p 1 ∧ p 0 = m then t0101
  else t0000

private theorem stepConfigT1_mem (m : ℤ) :
    stepConfigT1 m ∈ wangSubshift (sec4T1 : Set BicolorTile) := by
  rw [mem_wangSubshift_iff, isValidWangConfig_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [stepConfigT1]; split_ifs <;> simp [sec4T1]
  · have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
    have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
    dsimp only [stepConfigT1]; rw [h0, h1]; split_ifs <;> first | rfl | omega
  · have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
    have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
    dsimp only [stepConfigT1]; rw [h0, h1]; split_ifs <;> first | rfl | omega

private def stepConfigT2 (m : ℤ) (p : Zd 2) : BicolorTile :=
  if p 1 = 0 then
    if p 0 < m then t0000 else if p 0 = m then t0110 else t1010
  else if p 1 = 1 then
    if p 0 < m then t0000 else if p 0 = m then t0011 else t1010
  else t0000

private theorem stepConfigT2_mem (m : ℤ) :
    stepConfigT2 m ∈ wangSubshift (sec4T2 : Set BicolorTile) := by
  rw [mem_wangSubshift_iff, isValidWangConfig_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [stepConfigT2]; split_ifs <;> simp [sec4T2]
  · have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
    have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
    dsimp only [stepConfigT2]; rw [h0, h1]; split_ifs <;> first | rfl | omega
  · have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
    have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
    dsimp only [stepConfigT2]; rw [h0, h1]; split_ifs <;> first | rfl | omega

private def stepConfigT7 (m : ℤ) (p : Zd 2) : BicolorTile :=
  if p 0 < m - p 1 then t0000 else if p 0 = m - p 1 then t0110 else t1111

private theorem stepConfigT7_mem (m : ℤ) :
    stepConfigT7 m ∈ wangSubshift (sec4T7 : Set BicolorTile) := by
  rw [mem_wangSubshift_iff, isValidWangConfig_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [stepConfigT7]; split_ifs <;> simp [sec4T7]
  · have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
    have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
    dsimp only [stepConfigT7]; rw [h0, h1]; split_ifs <;> first | rfl | omega
  · have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
    have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
    dsimp only [stepConfigT7]; rw [h0, h1]; split_ifs <;> first | rfl | omega

private theorem weakFactor_zBar_of_sec4T1_subset {T : Set BicolorTile}
    (hsub : (sec4T1 : Set BicolorTile) ⊆ T)
    (h_right : ∀ t ∈ T, t.right = false → t = t0000 ∨ t = t0101) :
    IsSubshiftWeakFactor (wangSubshift T) zBarSubshift := by
  refine weakFactor_zBar_of_row0 h_right (hsub (by simp [sec4T1]))
    ⟨t1010, hsub (by simp [sec4T1]), by decide, by decide, rfl, rfl⟩ fun m ↦
      ⟨stepConfigT1 m, wangSubshift_mono hsub (stepConfigT1_mem m), fun i ↦ ?_⟩
  unfold stepConfigT1
  change decide ((if (0 : ℤ) = 0 then (if i < m then t0000 else if i = m then t0110 else t1010)
    else if 1 ≤ (0 : ℤ) ∧ i = m then t0101 else t0000) ≠ t0000 ∧
    (if (0 : ℤ) = 0 then (if i < m then t0000 else if i = m then t0110 else t1010)
    else if 1 ≤ (0 : ℤ) ∧ i = m then t0101 else t0000) ≠ t0101) = decide (m ≤ i)
  by_cases him : i < m
  · rw [ite_eq_left rfl, ite_eq_left him, decide_eq_false (by omega : ¬ m ≤ i)]; rfl
  · rw [ite_eq_left rfl, ite_eq_right him, decide_eq_true (by omega : m ≤ i)]
    by_cases heq : i = m
    · rw [ite_eq_left heq]; decide
    · rw [ite_eq_right heq]; decide

/-- `wangSubshift sec4T1` has `zBarSubshift` as a weak factor. -/
theorem weakFactor_zBar_sec4T1 :
    IsSubshiftWeakFactor (wangSubshift (sec4T1 : Set BicolorTile)) zBarSubshift :=
  weakFactor_zBar_of_sec4T1_subset Subset.rfl fun t ht hr ↦ by
    simp only [Finset.mem_coe, sec4T1, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hr

/-- `wangSubshift sec4T2` has `zBarSubshift` as a weak factor. -/
theorem weakFactor_zBar_sec4T2 :
    IsSubshiftWeakFactor (wangSubshift (sec4T2 : Set BicolorTile)) zBarSubshift := by
  refine weakFactor_zBar_of_row0
    (fun t ht hr ↦ by simp only [Finset.mem_coe, sec4T2, Finset.mem_insert,
      Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | cases hr)
    (by simp [sec4T2]) ⟨t1010, by simp [sec4T2], by decide, by decide, rfl, rfl⟩ fun m ↦
      ⟨stepConfigT2 m, stepConfigT2_mem m, fun i ↦ ?_⟩
  unfold stepConfigT2
  change decide ((if (0 : ℤ) = 0 then (if i < m then t0000 else if i = m then t0110 else t1010)
    else if (0 : ℤ) = 1 then (if i < m then t0000 else if i = m then t0011 else t1010) else t0000) ≠
    t0000 ∧
    (if (0 : ℤ) = 0 then (if i < m then t0000 else if i = m then t0110 else t1010)
    else if (0 : ℤ) = 1 then (if i < m then t0000 else if i = m then t0011 else t1010) else t0000) ≠
    t0101) = decide (m ≤ i)
  by_cases him : i < m
  · rw [ite_eq_left rfl, ite_eq_left him, decide_eq_false (by omega : ¬ m ≤ i)]; rfl
  · rw [ite_eq_left rfl, ite_eq_right him, decide_eq_true (by omega : m ≤ i)]
    by_cases heq : i = m
    · rw [ite_eq_left heq]; decide
    · rw [ite_eq_right heq]; decide

/-- `wangSubshift sec4T3` has `zBarSubshift` as a weak factor. -/
theorem weakFactor_zBar_sec4T3 :
    IsSubshiftWeakFactor (wangSubshift (sec4T3 : Set BicolorTile)) zBarSubshift :=
  weakFactor_zBar_of_sec4T1_subset
    (fun t ht ↦ by simp only [Finset.mem_coe, sec4T1, sec4T3] at ht ⊢; aesop)
    (fun t ht hr ↦ by simp only [Finset.mem_coe, sec4T3, Finset.mem_insert,
      Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases hr)

/-- `wangSubshift sec4T4` has `zBarSubshift` as a weak factor. -/
theorem weakFactor_zBar_sec4T4 :
    IsSubshiftWeakFactor (wangSubshift (sec4T4 : Set BicolorTile)) zBarSubshift :=
  weakFactor_zBar_of_sec4T1_subset
    (fun t ht ↦ by simp only [Finset.mem_coe, sec4T1, sec4T4] at ht ⊢; aesop)
    (fun t ht hr ↦ by simp only [Finset.mem_coe, sec4T4, Finset.mem_insert,
      Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases hr)

/-- `wangSubshift sec4T6` has `zBarSubshift` as a weak factor. -/
theorem weakFactor_zBar_sec4T6 :
    IsSubshiftWeakFactor (wangSubshift (sec4T6 : Set BicolorTile)) zBarSubshift :=
  weakFactor_zBar_of_sec4T1_subset
    (fun t ht ↦ by simp only [Finset.mem_coe, sec4T1, sec4T6] at ht ⊢; aesop)
    (fun t ht hr ↦ by simp only [Finset.mem_coe, sec4T6, Finset.mem_insert,
      Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases hr)

/-- `wangSubshift sec4T7` has `zBarSubshift` as a weak factor. -/
theorem weakFactor_zBar_sec4T7 :
    IsSubshiftWeakFactor (wangSubshift (sec4T7 : Set BicolorTile)) zBarSubshift := by
  refine weakFactor_zBar_of_row0
    (fun t ht hr ↦ by simp only [Finset.mem_coe, sec4T7, Finset.mem_insert,
      Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | cases hr)
    (by simp [sec4T7]) ⟨t1111, by simp [sec4T7], by decide, by decide, rfl, rfl⟩ fun m ↦
      ⟨stepConfigT7 m, stepConfigT7_mem m, fun i ↦ ?_⟩
  unfold stepConfigT7
  change decide ((if i < m - 0 then t0000 else if i = m - 0 then t0110 else t1111) ≠ t0000 ∧
    (if i < m - 0 then t0000 else if i = m - 0 then t0110 else t1111) ≠ t0101) = decide (m ≤ i)
  rw [sub_zero]
  by_cases him : i < m
  · rw [ite_eq_left him, decide_eq_false (by omega : ¬ m ≤ i)]; rfl
  · rw [ite_eq_right him, decide_eq_true (by omega : m ≤ i)]
    by_cases heq : i = m
    · rw [ite_eq_left heq]; decide
    · rw [ite_eq_right heq]; decide

/-- `wangSubshift sec4T5` has `zBarSubshift` as a weak factor via the main diagonal. -/
theorem weakFactor_zBar_sec4T5 :
    IsSubshiftWeakFactor (wangSubshift (sec4T5 : Set BicolorTile)) zBarSubshift := by
  let sym : BicolorTile → Bool := fun t ↦ decide (t ≠ t0000)
  have hmem : ∀ x : wangSubshift (sec4T5 : Set BicolorTile),
      (fun p : Zd 1 ↦ sym (x.1 (vec2 (p 0) (p 0)))) ∈ zBarSubshift := by
    intro x; rw [mem_zBarSubshift_iff]; intro i hi; by_contra hnot
    have h0_next : x.1 (vec2 (i + 1) (i + 1)) = t0000 := by
      change ¬ decide (x.1 (vec2 (i + 1) (i + 1)) ≠ t0000) = true at hnot
      rw [decide_eq_true_eq, not_not] at hnot; exact hnot
    have h_ul_right : (x.1 (vec2 i (i + 1))).right = false := by
      have hh := x.2.2.1 (vec2 i (i + 1)); rwa [← vec2_add, add_zero, h0_next] at hh
    have h_ul_bot : (x.1 (vec2 i (i + 1))).bottom = false := by
      have ht := x.2.1 (vec2 i (i + 1))
      simp only [Finset.mem_coe, sec4T5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h <;> rw [h] at h_ul_right ⊢ <;> first | rfl | cases h_ul_right
    have h_lr_top : (x.1 (vec2 (i + 1) i)).top = false := by
      have hv := x.2.2.2 (vec2 (i + 1) i); rwa [← vec2_add, add_zero, h0_next] at hv
    have h_lr_left : (x.1 (vec2 (i + 1) i)).left = false := by
      have ht := x.2.1 (vec2 (i + 1) i)
      simp only [Finset.mem_coe, sec4T5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h <;> rw [h] at h_lr_top ⊢ <;> first | rfl | cases h_lr_top
    have h_ii_top : (x.1 (vec2 i i)).top = false := by
      have hv := x.2.2.2 (vec2 i i); rwa [← vec2_add, add_zero, h_ul_bot] at hv
    have h_ii_right : (x.1 (vec2 i i)).right = false := by
      have hh := x.2.2.1 (vec2 i i); rwa [← vec2_add, add_zero, h_lr_left] at hh
    have h_ii : x.1 (vec2 i i) = t0000 := by
      have ht := x.2.1 (vec2 i i)
      simp only [Finset.mem_coe, sec4T5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h
      · exact h
      · rw [h] at h_ii_top; cases h_ii_top
      · rw [h] at h_ii_top; cases h_ii_top
      · rw [h] at h_ii_right; cases h_ii_right
      · rw [h] at h_ii_top; cases h_ii_top
    simp [sym, h_ii] at hi
  let f : wangSubshift (sec4T5 : Set BicolorTile) → zBarSubshift :=
    fun x ↦ ⟨fun p ↦ sym (x.1 (vec2 (p 0) (p 0))), hmem x⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_pi fun p ↦
      (continuous_of_discreteTopology (f := sym)).comp
        ((continuous_apply (vec2 (p 0) (p 0))).comp continuous_subtype_val)) _
  have hsub75 : (sec4T7 : Set BicolorTile) ⊆ (sec4T5 : Set BicolorTile) := by
    intro t ht; simp only [Finset.mem_coe, sec4T7, sec4T5] at ht ⊢; aesop
  refine ⟨f, diagHom, hf_cont, fun y ↦ ?_, fun p x ↦ Subtype.ext <| funext fun q ↦ ?_⟩
  · rcases mem_zBarSubshift_cases y.2 with hy | hy | ⟨m, hy⟩
    · refine ⟨⟨fun _ ↦ t0000, fun _ ↦ by simp [sec4T5], fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Subtype.ext <| funext fun p ↦ by rw [hy]; rfl⟩
    · refine ⟨⟨fun _ ↦ t1111, fun _ ↦ by simp [sec4T5], fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Subtype.ext <| funext fun p ↦ by rw [hy]; rfl⟩
    · refine ⟨⟨stepConfigT7 (2 * m), wangSubshift_mono hsub75 (stepConfigT7_mem (2 * m))⟩,
        Subtype.ext <| funext fun p ↦ ?_⟩
      rw [hy]
      change decide ((if p 0 < 2 * m - p 0 then t0000
        else if p 0 = 2 * m - p 0 then t0110 else t1111) ≠ t0000) = decide (m ≤ p 0)
      by_cases hlt : p 0 < 2 * m - p 0
      · rw [ite_eq_left hlt, decide_eq_false (by omega : ¬ m ≤ p 0)]; rfl
      · rw [ite_eq_right hlt, decide_eq_true (by omega : m ≤ p 0)]
        by_cases heq : p 0 = 2 * m - p 0
        · rw [ite_eq_left heq]; decide
        · rw [ite_eq_right heq]; decide
  · change sym (x.1 (vec2 (p 0 + q 0) (p 0 + q 0))) =
      sym (x.1 (vec2 (p 0) (p 0) + vec2 (q 0) (q 0)))
    rw [vec2_add]

/-! ### Weak Mixing of `sec4T1..sec4T6` -/

private def chevronRegion (n : ℕ) : Set (Zd 2) :=
  {p | -(n : ℤ) ≤ p 0 ∧ -(n : ℤ) ≤ p 1 ∧ ¬ ((n : ℤ) ≤ p 0 ∧ (n : ℤ) ≤ p 1)}

private def chevronCell (N : ℤ) (x : Zd 2 → BicolorTile) (i j : ℤ) : BicolorTile :=
  if 0 ≤ i ∧ i < N ∧ 0 ≤ j ∧ j < N then x (vec2 i j)
  else if N ≤ i ∧ 0 ≤ j ∧ j < N then
    if (x (vec2 (N - 1) j)).right then t1010 else t0000
  else if 0 ≤ i ∧ i < N ∧ N ≤ j then
    if (x (vec2 i (N - 1))).top then t0101 else t0000
  else if -N ≤ i ∧ i < 0 ∧ 0 ≤ j then
    if j < i + N then (if (x (vec2 0 j)).left then t1010 else t0000)
    else if j = i + N then (if (x (vec2 0 j)).left then t0110 else t0000)
    else (if (x (vec2 0 (i + N))).left then t0101 else t0000)
  else if 0 ≤ i ∧ -N ≤ j ∧ j < 0 then
    if i < j + N then (if (x (vec2 i 0)).bottom then t0101 else t0000)
    else if i = j + N then (if (x (vec2 i 0)).bottom then t0110 else t0000)
    else (if (x (vec2 (j + N) 0)).bottom then t1010 else t0000)
  else t0000

private def chevronExt (n : ℕ) (x : Zd 2 → BicolorTile) (p : Zd 2) : BicolorTile :=
  chevronCell (n : ℤ) x (p 0) (p 1)

private theorem chevronCell_eq_box {N i j : ℤ} (x : Zd 2 → BicolorTile)
    (hi0 : 0 ≤ i) (hiN : i < N) (hj0 : 0 ≤ j) (hjN : j < N) :
    chevronCell N x i j = x (vec2 i j) := by
  unfold chevronCell; rw [ite_eq_left ⟨hi0, hiN, hj0, hjN⟩]

private theorem chevronCell_eq_east {N i j : ℤ} (x : Zd 2 → BicolorTile)
    (hiN : N ≤ i) (hj0 : 0 ≤ j) (hjN : j < N) :
    chevronCell N x i j = if (x (vec2 (N - 1) j)).right then t1010 else t0000 := by
  unfold chevronCell; rw [ite_eq_right (by omega), ite_eq_left ⟨hiN, hj0, hjN⟩]

private theorem chevronCell_eq_north {N i j : ℤ} (x : Zd 2 → BicolorTile)
    (hi0 : 0 ≤ i) (hiN : i < N) (hjN : N ≤ j) :
    chevronCell N x i j = if (x (vec2 i (N - 1))).top then t0101 else t0000 := by
  unfold chevronCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hi0, hiN, hjN⟩]

private theorem chevronCell_eq_west {N i j : ℤ} (x : Zd 2 → BicolorTile)
    (hi1 : -N ≤ i) (hi2 : i < 0) (hj0 : 0 ≤ j) :
    chevronCell N x i j =
      if j < i + N then (if (x (vec2 0 j)).left then t1010 else t0000)
      else if j = i + N then (if (x (vec2 0 j)).left then t0110 else t0000)
      else (if (x (vec2 0 (i + N))).left then t0101 else t0000) := by
  unfold chevronCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hi1, hi2, hj0⟩]

private theorem chevronCell_eq_south {N i j : ℤ} (x : Zd 2 → BicolorTile)
    (hi0 : 0 ≤ i) (hj1 : -N ≤ j) (hj2 : j < 0) :
    chevronCell N x i j =
      if i < j + N then (if (x (vec2 i 0)).bottom then t0101 else t0000)
      else if i = j + N then (if (x (vec2 i 0)).bottom then t0110 else t0000)
      else (if (x (vec2 (j + N) 0)).bottom then t1010 else t0000) := by
  unfold chevronCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left ⟨hi0, hj1, hj2⟩]

private theorem chevronCell_eq_zero {N i j : ℤ} (x : Zd 2 → BicolorTile)
    (h : j < -N ∨ i < -N ∨ (i < 0 ∧ j < 0) ∨ (N ≤ i ∧ N ≤ j)) :
    chevronCell N x i j = t0000 := by
  unfold chevronCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem chevronCell_symm (N : ℤ) (x : Zd 2 → BicolorTile) (i j : ℤ) :
    chevronCell N (fun q ↦ d4TileAct ⟨true, 3⟩ (x (vec2 (q 1) (q 0)))) j i =
      d4TileAct ⟨true, 3⟩ (chevronCell N x i j) := by
  let x' : Zd 2 → BicolorTile := fun q ↦ d4TileAct ⟨true, 3⟩ (x (vec2 (q 1) (q 0)))
  have htop_eq : ∀ a b : ℤ, (x' (vec2 a b)).top = (x (vec2 b a)).right := fun a b ↦ rfl
  have hright_eq : ∀ a b : ℤ, (x' (vec2 a b)).right = (x (vec2 b a)).top := fun a b ↦ rfl
  have hleft_eq : ∀ a b : ℤ, (x' (vec2 a b)).left = (x (vec2 b a)).bottom := fun a b ↦ rfl
  have hbot_eq : ∀ a b : ℤ, (x' (vec2 a b)).bottom = (x (vec2 b a)).left := fun a b ↦ rfl
  change chevronCell N x' j i = d4TileAct ⟨true, 3⟩ (chevronCell N x i j)
  by_cases c1 : 0 ≤ i ∧ i < N ∧ 0 ≤ j ∧ j < N
  · rw [chevronCell_eq_box x' c1.2.2.1 c1.2.2.2 c1.1 c1.2.1,
      chevronCell_eq_box x c1.1 c1.2.1 c1.2.2.1 c1.2.2.2]; rfl
  · by_cases c2 : N ≤ i ∧ 0 ≤ j ∧ j < N
    · rw [chevronCell_eq_north x' c2.2.1 c2.2.2 c2.1, chevronCell_eq_east x c2.1 c2.2.1 c2.2.2,
        htop_eq]
      cases (x (vec2 (N - 1) j)).right <;> rfl
    · by_cases c3 : 0 ≤ i ∧ i < N ∧ N ≤ j
      · rw [chevronCell_eq_east x' c3.2.2 c3.1 c3.2.1, chevronCell_eq_north x c3.1 c3.2.1 c3.2.2,
          hright_eq]
        cases (x (vec2 i (N - 1))).top <;> rfl
      · by_cases c4 : -N ≤ i ∧ i < 0 ∧ 0 ≤ j
        · rw [chevronCell_eq_south x' c4.2.2 c4.1 c4.2.1, chevronCell_eq_west x c4.1 c4.2.1 c4.2.2,
            hbot_eq, hbot_eq]
          by_cases hk1 : j < i + N
          · rw [ite_eq_left hk1, ite_eq_left hk1]; cases (x (vec2 0 j)).left <;> rfl
          · rw [ite_eq_right hk1, ite_eq_right hk1]
            by_cases hk2 : j = i + N
            · rw [ite_eq_left hk2, ite_eq_left hk2]; cases (x (vec2 0 j)).left <;> rfl
            · rw [ite_eq_right hk2, ite_eq_right hk2]; cases (x (vec2 0 (i + N))).left <;> rfl
        · by_cases c5 : 0 ≤ i ∧ -N ≤ j ∧ j < 0
          · rw [chevronCell_eq_west x' c5.2.1 c5.2.2 c5.1,
              chevronCell_eq_south x c5.1 c5.2.1 c5.2.2, hleft_eq, hleft_eq]
            by_cases hk1 : i < j + N
            · rw [ite_eq_left hk1, ite_eq_left hk1]; cases (x (vec2 i 0)).bottom <;> rfl
            · rw [ite_eq_right hk1, ite_eq_right hk1]
              by_cases hk2 : i = j + N
              · rw [ite_eq_left hk2, ite_eq_left hk2]; cases (x (vec2 i 0)).bottom <;> rfl
              · rw [ite_eq_right hk2, ite_eq_right hk2]; cases (x (vec2 (j + N) 0)).bottom <;> rfl
          · rw [chevronCell_eq_zero x' (by omega), chevronCell_eq_zero x (by omega)]; rfl

private theorem chevronCell_horiz {N : ℤ} (hN : 1 ≤ N) {x : Zd 2 → BicolorTile}
    (hxH : ∀ p : Zd 2, (x p).right = (x (p + vec2 1 0)).left) (i j : ℤ) :
    (chevronCell N x i j).right = (chevronCell N x (i + 1) j).left := by
  by_cases hj1 : j < -N
  · rw [chevronCell_eq_zero x (Or.inl hj1), chevronCell_eq_zero x (Or.inl hj1)]; rfl
  · by_cases hj2 : j < 0
    · by_cases hi1 : i < -1
      · rw [chevronCell_eq_zero x (by omega), chevronCell_eq_zero x (by omega)]; rfl
      · by_cases hi2 : i = -1
        · subst hi2
          rw [chevronCell_eq_zero x (by omega), chevronCell_eq_south x (by omega) (by omega) hj2]
          by_cases hk0 : (-1 + 1 : ℤ) < j + N
          · rw [ite_eq_left hk0]; cases (x (vec2 (-1 + 1) 0)).bottom <;> rfl
          · rw [ite_eq_right hk0, ite_eq_left (by omega)]
            cases (x (vec2 (-1 + 1) 0)).bottom <;> rfl
        · rw [chevronCell_eq_south x (by omega) (by omega) hj2,
            chevronCell_eq_south x (by omega) (by omega) hj2]
          by_cases hk1 : i + 1 < j + N
          · rw [ite_eq_left (by omega), ite_eq_left hk1]
            cases (x (vec2 i 0)).bottom <;> cases (x (vec2 (i + 1) 0)).bottom <;> rfl
          · by_cases hk2 : i + 1 = j + N
            · rw [ite_eq_left (by omega), ite_eq_right hk1, ite_eq_left hk2]
              cases (x (vec2 i 0)).bottom <;> cases (x (vec2 (i + 1) 0)).bottom <;> rfl
            · by_cases hk3 : i = j + N
              · subst hk3
                rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right hk1, ite_eq_right hk2]
                cases (x (vec2 (j + N) 0)).bottom <;> rfl
              · rw [ite_eq_right (by omega), ite_eq_right hk3, ite_eq_right hk1, ite_eq_right hk2]
                cases (x (vec2 (j + N) 0)).bottom <;> rfl
    · by_cases hj3 : j < N
      · by_cases hi0 : i < -N - 1
        · rw [chevronCell_eq_zero x (by omega), chevronCell_eq_zero x (by omega)]; rfl
        · by_cases hi1 : i = -N - 1
          · subst hi1
            rw [chevronCell_eq_zero x (by omega),
              chevronCell_eq_west x (by omega) (by omega) (by omega)]
            by_cases hj0 : j = -N - 1 + 1 + N
            · rw [ite_eq_right (by omega), ite_eq_left hj0]; cases (x (vec2 0 j)).left <;> rfl
            · rw [ite_eq_right (by omega), ite_eq_right hj0]
              cases (x (vec2 0 (-N - 1 + 1 + N))).left <;> rfl
          · by_cases hi2 : i < -1
            · rw [chevronCell_eq_west x (by omega) (by omega) (by omega),
                chevronCell_eq_west x (by omega) (by omega) (by omega)]
              by_cases hk1 : j < i + N
              · have hk1' : j < i + 1 + N := by omega
                rw [ite_eq_left hk1, ite_eq_left hk1']; cases (x (vec2 0 j)).left <;> rfl
              · by_cases hk2 : j = i + N
                · have hk1' : j < i + 1 + N := by omega
                  rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_left hk1']
                  cases (x (vec2 0 j)).left <;> rfl
                · have hnk1' : ¬ j < i + 1 + N := by omega
                  by_cases hk3 : j = i + 1 + N
                  · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hnk1', ite_eq_left hk3]
                    cases (x (vec2 0 (i + N))).left <;> cases (x (vec2 0 j)).left <;> rfl
                  · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hnk1', ite_eq_right hk3]
                    cases (x (vec2 0 (i + N))).left <;> cases (x (vec2 0 (i + 1 + N))).left <;> rfl
            · by_cases hi3 : i = -1
              · subst hi3
                rw [chevronCell_eq_west x (by omega) (by omega) (by omega),
                  chevronCell_eq_box x (by omega) (by omega) (by omega) hj3]
                have hzero : (-1 + 1 : ℤ) = 0 := rfl
                rw [hzero]
                by_cases hlt : j < -1 + N
                · rw [ite_eq_left hlt]; cases (x (vec2 0 j)).left <;> rfl
                · rw [ite_eq_right hlt, ite_eq_left (by omega)]; cases (x (vec2 0 j)).left <;> rfl
              · by_cases hi4 : i < N - 1
                · rw [chevronCell_eq_box x (by omega) (by omega) (by omega) hj3,
                    chevronCell_eq_box x (by omega) (by omega) (by omega) hj3]
                  simpa [← vec2_add] using hxH (vec2 i j)
                · by_cases hi5 : i = N - 1
                  · subst hi5
                    rw [chevronCell_eq_box x (by omega) (by omega) (by omega) hj3,
                      chevronCell_eq_east x (by omega) (by omega) hj3]
                    cases (x (vec2 (N - 1) j)).right <;> rfl
                  · rw [chevronCell_eq_east x (by omega) (by omega) hj3,
                      chevronCell_eq_east x (by omega) (by omega) hj3]
                    cases (x (vec2 (N - 1) j)).right <;> rfl
      · have hlr : ∀ a : ℤ, (chevronCell N x a j).left = false ∧
            (chevronCell N x a j).right = false := fun a ↦ by
          by_cases ha1 : a < -N
          · rw [chevronCell_eq_zero x (by omega)]; exact ⟨rfl, rfl⟩
          · by_cases ha2 : a < 0
            · rw [chevronCell_eq_west x (by omega) ha2 (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
              cases (x (vec2 0 (a + N))).left <;> exact ⟨rfl, rfl⟩
            · by_cases ha3 : a < N
              · rw [chevronCell_eq_north x (by omega) ha3 (by omega)]
                cases (x (vec2 a (N - 1))).top <;> exact ⟨rfl, rfl⟩
              · rw [chevronCell_eq_zero x (by omega)]; exact ⟨rfl, rfl⟩
        rw [(hlr i).2, (hlr (i + 1)).1]

private theorem chevronExt_mem {T : Set BicolorTile} (hT1 : (sec4T1 : Set BicolorTile) ⊆ T)
    {n : ℕ} (hn : 1 ≤ n) {x : Zd 2 → BicolorTile} (hx : x ∈ wangSubshift T) :
    chevronExt n x ∈ wangSubshift T := by
  have hmem1 : ∀ t ∈ sec4T1, t ∈ T := fun t ht ↦ hT1 ht
  rw [mem_wangSubshift_iff, isValidWangConfig_iff] at hx ⊢
  rcases hx with ⟨hxT, hxH, hxV⟩
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [chevronExt, chevronCell]
    split_ifs
    all_goals first | exact hxT _ | exact hmem1 _ (by simp [sec4T1])
  · have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
    have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
    change (chevronCell (n : ℤ) x (p 0) (p 1)).right =
      (chevronCell (n : ℤ) x ((p + vec2 1 0) 0) ((p + vec2 1 0) 1)).left
    rw [h0, h1]; exact chevronCell_horiz (by omega) hxH (p 0) (p 1)
  · have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
    have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
    let x' : Zd 2 → BicolorTile := fun q ↦ d4TileAct ⟨true, 3⟩ (x (vec2 (q 1) (q 0)))
    have hx'H : ∀ q : Zd 2, (x' q).right = (x' (q + vec2 1 0)).left := fun q ↦ by
      have hv := hxV (vec2 (q 1) (q 0))
      have heq : vec2 (q 1) (q 0) + vec2 0 1 = vec2 ((q + vec2 1 0) 1) ((q + vec2 1 0) 0) := by
        rw [← vec2_add]; ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
      rw [heq] at hv; exact hv
    have hh := chevronCell_horiz (N := (n : ℤ)) (by omega) hx'H (p 1) (p 0)
    rw [chevronCell_symm, chevronCell_symm] at hh
    change (chevronCell (n : ℤ) x (p 0) (p 1)).top =
      (chevronCell (n : ℤ) x ((p + vec2 0 1) 0) ((p + vec2 0 1) 1)).bottom
    rw [h0, h1]; exact hh

private theorem chevronExt_eq_on_cubeS (n : ℕ) (x : Zd 2 → BicolorTile)
    {p : Zd 2} (hp : p ∈ cubeS 2 n) : chevronExt n x p = x p := by
  have hp0 := mem_cubeS_iff.mp hp 0; have hp1 := mem_cubeS_iff.mp hp 1
  dsimp only [chevronExt]
  rw [chevronCell_eq_box x hp0.1 hp0.2 hp1.1 hp1.2, eta_vec2]

private theorem chevronExt_outside (n : ℕ) (x : Zd 2 → BicolorTile)
    {p : Zd 2} (hp : p ∉ chevronRegion n) : chevronExt n x p = t0000 := by
  simp only [chevronRegion, Set.mem_ofPred_eq, not_and_or, not_le] at hp
  exact chevronCell_eq_zero x (by omega)

/-- Any bicolor Wang tileset containing `sec4T1` induces a weakly mixing subshift. -/
theorem isWeaklyMixing_of_sec4T1_subset {T : Set BicolorTile}
    (hT : (sec4T1 : Set BicolorTile) ⊆ T) : IsWeaklyMixing (wangSubshift T) := by
  classical
  refine isWeaklyMixing_of_forall_cubeS_independent (by omega) fun n hn ↦ ?_
  let off : Zd 2 := vec2 (2 * (n : ℤ) + 1) (2 * (n : ℤ) + 1)
  have hdisj : Disjoint (cubeS 2 n : Set (Zd 2)) (shiftSet off (cubeS 2 n : Set (Zd 2))) :=
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      have h1 := mem_cubeS_iff.mp (Finset.mem_coe.mp hp₁) 0
      have h2 := mem_cubeS_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hp₂)) 0
      have hoff0 : (p - off) 0 = p 0 - (2 * (n : ℤ) + 1) := rfl
      rw [hoff0] at h2; omega
  refine ⟨off, hdisj, fun π₁ π₂ ⟨x₁, hx₁, hπ₁⟩ ⟨x₂, hx₂, hπ₂⟩ ↦ ?_⟩
  let y₁ : Zd 2 → BicolorTile := chevronExt n x₁
  have hy₁ : y₁ ∈ wangSubshift T := chevronExt_mem hT hn hx₁
  let y₂ : Zd 2 → BicolorTile := shift (-off) (chevronExt n (shift off x₂))
  have hy₂ : y₂ ∈ wangSubshift T :=
    (wangSubshift T).mapsTo (-off) (chevronExt_mem hT hn ((wangSubshift T).mapsTo off hx₂))
  have hy₂_out : ∀ p : Zd 2, p - off ∉ chevronRegion n → y₂ p = t0000 := fun p hp ↦ by
    change chevronExt n (shift off x₂) (-off + p) = t0000
    have heq : -off + p = p - off := by abel
    rw [heq]; exact chevronExt_outside n _ hp
  let z : Zd 2 → BicolorTile := fun p ↦ if p ∈ chevronRegion n then y₁ p else y₂ p
  have hz_eq_y₁ : ∀ p : Zd 2, p - off ∉ chevronRegion n → z p = y₁ p := fun p hp ↦ by
    dsimp only [z]
    by_cases hpL : p ∈ chevronRegion n
    · rw [ite_eq_left hpL]
    · rw [ite_eq_right hpL, hy₂_out p hp]; exact (chevronExt_outside n x₁ hpL).symm
  have hz_eq_y₂ : ∀ p : Zd 2, p ∉ chevronRegion n → z p = y₂ p := fun p hp ↦ by
    dsimp only [z]; rw [ite_eq_right hp]
  have hz_mem : z ∈ wangSubshift T := by
    rw [mem_wangSubshift_iff, isValidWangConfig_iff]
    refine ⟨fun p ↦ by dsimp only [z]; split_ifs; exacts [hy₁.1 p, hy₂.1 p],
      fun p ↦ ?_, fun p ↦ ?_⟩
    · by_cases hsep : (n : ℤ) ≤ p 0 ∧ (n : ℤ) + 1 ≤ p 1
      · have hp1 : p ∉ chevronRegion n := fun h ↦ h.2.2 ⟨hsep.1, by omega⟩
        have hp2 : p + vec2 1 0 ∉ chevronRegion n := fun h ↦ by
          have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
          have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
          exact h.2.2 ⟨by omega, by omega⟩
        rw [hz_eq_y₂ p hp1, hz_eq_y₂ (p + vec2 1 0) hp2]; exact hy₂.2.1 p
      · have hp1 : p - off ∉ chevronRegion n := fun h ↦ by
          have h0 : (p - off) 0 = p 0 - (2 * (n : ℤ) + 1) := rfl
          have h1 : (p - off) 1 = p 1 - (2 * (n : ℤ) + 1) := rfl
          have := h.1; have := h.2.1; omega
        have hp2 : p + vec2 1 0 - off ∉ chevronRegion n := fun h ↦ by
          have h0 : (p + vec2 1 0 - off) 0 = p 0 + 1 - (2 * (n : ℤ) + 1) := rfl
          have h1 : (p + vec2 1 0 - off) 1 = p 1 - (2 * (n : ℤ) + 1) := by
            change p 1 + 0 - (2 * (n : ℤ) + 1) = _; omega
          have := h.1; have := h.2.1; omega
        rw [hz_eq_y₁ p hp1, hz_eq_y₁ (p + vec2 1 0) hp2]; exact hy₁.2.1 p
    · by_cases hsep : (n : ℤ) + 1 ≤ p 0 ∧ (n : ℤ) ≤ p 1
      · have hp1 : p ∉ chevronRegion n := fun h ↦ h.2.2 ⟨by omega, hsep.2⟩
        have hp2 : p + vec2 0 1 ∉ chevronRegion n := fun h ↦ by
          have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
          have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
          exact h.2.2 ⟨by omega, by omega⟩
        rw [hz_eq_y₂ p hp1, hz_eq_y₂ (p + vec2 0 1) hp2]; exact hy₂.2.2 p
      · have hp1 : p - off ∉ chevronRegion n := fun h ↦ by
          have h0 : (p - off) 0 = p 0 - (2 * (n : ℤ) + 1) := rfl
          have h1 : (p - off) 1 = p 1 - (2 * (n : ℤ) + 1) := rfl
          have := h.1; have := h.2.1; omega
        have hp2 : p + vec2 0 1 - off ∉ chevronRegion n := fun h ↦ by
          have h0 : (p + vec2 0 1 - off) 0 = p 0 - (2 * (n : ℤ) + 1) := by
            change p 0 + 0 - (2 * (n : ℤ) + 1) = _; omega
          have h1 : (p + vec2 0 1 - off) 1 = p 1 + 1 - (2 * (n : ℤ) + 1) := rfl
          have := h.1; have := h.2.1; omega
        rw [hz_eq_y₁ p hp1, hz_eq_y₁ (p + vec2 0 1) hp2]; exact hy₁.2.2 p
  refine ⟨z, hz_mem, fun q ↦ ?_, fun r ↦ ?_⟩
  · have hq0 := mem_cubeS_iff.mp (Finset.mem_coe.mp q.2) 0
    have hq1 := mem_cubeS_iff.mp (Finset.mem_coe.mp q.2) 1
    have hqL : q.1 ∈ chevronRegion n := ⟨by omega, by omega, by omega⟩
    dsimp only [z, y₁]
    rw [ite_eq_left hqL, chevronExt_eq_on_cubeS n x₁ (Finset.mem_coe.mp q.2), hπ₁ q]
  · have hr_mem : r.1 - off ∈ cubeS 2 n := Finset.mem_coe.mp (mem_shiftSet_iff.mp r.2)
    have hr0 := mem_cubeS_iff.mp hr_mem 0
    have hr1 := mem_cubeS_iff.mp hr_mem 1
    have hoff0 : (r.1 - off) 0 = r.1 0 - (2 * (n : ℤ) + 1) := rfl
    have hoff1 : (r.1 - off) 1 = r.1 1 - (2 * (n : ℤ) + 1) := rfl
    have hr_notL : r.1 ∉ chevronRegion n := fun h ↦ h.2.2 ⟨by omega, by omega⟩
    dsimp only [z]; rw [ite_eq_right hr_notL]
    change chevronExt n (shift off x₂) (-off + r.1) = π₂ r
    have heq1 : -off + r.1 = r.1 - off := by abel
    have heq2 : off + (r.1 - off) = r.1 := by abel
    rw [heq1, chevronExt_eq_on_cubeS n (shift off x₂) hr_mem, shift_apply, heq2, hπ₂ r]

/-- `wangSubshift sec4T1` is weakly mixing. -/
theorem isWeaklyMixing_sec4T1 : IsWeaklyMixing (wangSubshift (sec4T1 : Set BicolorTile)) :=
  isWeaklyMixing_of_sec4T1_subset Subset.rfl

/-- `wangSubshift sec4T3` is weakly mixing. -/
theorem isWeaklyMixing_sec4T3 : IsWeaklyMixing (wangSubshift (sec4T3 : Set BicolorTile)) :=
  isWeaklyMixing_of_sec4T1_subset fun t ht ↦ by
    simp only [Finset.mem_coe, sec4T1, sec4T3] at ht ⊢; aesop

/-- `wangSubshift sec4T4` is weakly mixing. -/
theorem isWeaklyMixing_sec4T4 : IsWeaklyMixing (wangSubshift (sec4T4 : Set BicolorTile)) :=
  isWeaklyMixing_of_sec4T1_subset fun t ht ↦ by
    simp only [Finset.mem_coe, sec4T1, sec4T4] at ht ⊢; aesop

/-- `wangSubshift sec4T6` is weakly mixing. -/
theorem isWeaklyMixing_sec4T6 : IsWeaklyMixing (wangSubshift (sec4T6 : Set BicolorTile)) :=
  isWeaklyMixing_of_sec4T1_subset fun t ht ↦ by
    simp only [Finset.mem_coe, sec4T1, sec4T6] at ht ⊢; aesop

private theorem sec4T2_right_ray {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T2 : Set BicolorTile)) {i j r : ℤ} (hij : i < j)
    (hi : (x (vec2 i r)).right = true) : x (vec2 j r) = t1010 := by
  suffices ∀ n : ℕ, x (vec2 (i + 1 + (n : ℤ)) r) = t1010 by
    have h := this (j - i - 1).toNat
    rwa [show i + 1 + ((j - i - 1).toNat : ℤ) = j by omega] at h
  intro n
  induction n with
  | zero =>
    have hleft : (x (vec2 (i + 1) r)).left = true := by
      have hh := hx.2.1 (vec2 i r); rw [← vec2_add, add_zero, hi] at hh; exact hh.symm
    have ht := hx.1 (vec2 (i + 1) r)
    simp only [Int.ofNat_zero, add_zero]
    simp only [Finset.mem_coe, sec4T2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h
    · rw [h] at hleft; cases hleft
    · rw [h] at hleft; cases hleft
    · rw [h] at hleft; cases hleft
    · exact h
  | succ n ih =>
    have hleft : (x (vec2 (i + 1 + ((n + 1 : ℕ) : ℤ)) r)).left = true := by
      have hh := hx.2.1 (vec2 (i + 1 + (n : ℤ)) r)
      rw [← vec2_add, add_zero, show i + 1 + (n : ℤ) + 1 = i + 1 + ((n + 1 : ℕ) : ℤ) by omega,
        ih] at hh
      exact hh.symm
    have ht := hx.1 (vec2 (i + 1 + ((n + 1 : ℕ) : ℤ)) r)
    simp only [Finset.mem_coe, sec4T2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h
    · rw [h] at hleft; cases hleft
    · rw [h] at hleft; cases hleft
    · rw [h] at hleft; cases hleft
    · exact h

private theorem sec4T2_top_unique {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T2 : Set BicolorTile)) {i j : ℤ} (hij : i < j)
    (hi : (x (vec2 i 0)).top = true) : x (vec2 j 0) = t1010 := by
  refine sec4T2_right_ray hx hij ?_
  have ht := hx.1 (vec2 i 0)
  simp only [Finset.mem_coe, sec4T2, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h <;> rw [h] at hi ⊢ <;> first | rfl | cases hi

private theorem sec4T2_bottom_unique {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T2 : Set BicolorTile)) {i j : ℤ} (hij : i < j)
    (hi : (x (vec2 i 3)).bottom = true) : x (vec2 j 3) = t1010 := by
  refine sec4T2_right_ray hx hij ?_
  have ht := hx.1 (vec2 i 3)
  simp only [Finset.mem_coe, sec4T2, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h <;> rw [h] at hi ⊢ <;> first | rfl | cases hi

/-- In `wangSubshift sec4T2`, the half-planes `{p | p 1 ≤ 0}` and `{p | 3 ≤ p 1}` are independent.
-/
theorem areIndependent_halfPlanes_sec4T2 :
    AreIndependent (wangSubshift (sec4T2 : Set BicolorTile))
      {p : Zd 2 | p 1 ≤ 0} {p : Zd 2 | 3 ≤ p 1} := by
  classical
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega,
    fun π₁ π₂ ⟨xA, hxA, hπ₁⟩ ⟨xB, hxB, hπ₂⟩ ↦ ?_⟩
  let row1 : ℤ → BicolorTile := fun i ↦
    if (xA (vec2 i 0)).top then t0011
    else if ∃ k < i, (xA (vec2 k 0)).top = true then t1010
    else t0000
  let row2 : ℤ → BicolorTile := fun i ↦
    if (xB (vec2 i 3)).bottom then t0110
    else if ∃ k < i, (xB (vec2 k 3)).bottom = true then t1010
    else t0000
  let z : Zd 2 → BicolorTile := fun p ↦
    if p 1 ≤ 0 then xA p else if p 1 = 1 then row1 (p 0) else if p 1 = 2 then row2 (p 0) else xB p
  have hz_mem : z ∈ wangSubshift (sec4T2 : Set BicolorTile) := by
    rw [mem_wangSubshift_iff, isValidWangConfig_iff]
    refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
    · dsimp only [z, row1, row2]
      split_ifs <;> first | exact hxA.1 p | exact hxB.1 p | simp [sec4T2]
    · have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
      have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
      dsimp only [z]; rw [h0, h1]
      by_cases hp0 : p 1 ≤ 0
      · rw [ite_eq_left hp0, ite_eq_left hp0]; exact hxA.2.1 p
      · rw [ite_eq_right hp0, ite_eq_right hp0]
        by_cases hp1 : p 1 = 1
        · rw [ite_eq_left hp1, ite_eq_left hp1]; dsimp only [row1]
          by_cases htop : (xA (vec2 (p 0) 0)).top = true
          · have hnext : (xA (vec2 (p 0 + 1) 0)).top = false := by
              rw [sec4T2_top_unique hxA (by omega) htop]; rfl
            have hex : ∃ k < p 0 + 1, (xA (vec2 k 0)).top = true := ⟨p 0, by omega, htop⟩
            rw [ite_eq_left htop, ite_eq_right (by rw [hnext]; decide), ite_eq_left hex]; rfl
          · by_cases hex : ∃ k < p 0, (xA (vec2 k 0)).top = true
            · obtain ⟨k, hk, hktop⟩ := hex
              have hnext : (xA (vec2 (p 0 + 1) 0)).top = false := by
                rw [sec4T2_top_unique hxA (by omega) hktop]; rfl
              have hex' : ∃ k' < p 0 + 1, (xA (vec2 k' 0)).top = true := ⟨k, by omega, hktop⟩
              rw [ite_eq_right htop, ite_eq_left ⟨k, hk, hktop⟩,
                ite_eq_right (by rw [hnext]; decide), ite_eq_left hex']; rfl
            · have hno' : ¬ ∃ k' < p 0 + 1, (xA (vec2 k' 0)).top = true := by
                rintro ⟨k', hk', hk'top⟩
                rcases (by omega : k' < p 0 ∨ k' = p 0) with hlt | rfl
                · exact hex ⟨k', hlt, hk'top⟩
                · exact htop hk'top
              rw [ite_eq_right htop, ite_eq_right hex]
              by_cases hnext : (xA (vec2 (p 0 + 1) 0)).top = true
              · rw [ite_eq_left hnext]; rfl
              · rw [ite_eq_right hnext, ite_eq_right hno']; rfl
        · rw [ite_eq_right hp1, ite_eq_right hp1]
          by_cases hp2 : p 1 = 2
          · rw [ite_eq_left hp2, ite_eq_left hp2]; dsimp only [row2]
            by_cases hbot : (xB (vec2 (p 0) 3)).bottom = true
            · have hnext : (xB (vec2 (p 0 + 1) 3)).bottom = false := by
                rw [sec4T2_bottom_unique hxB (by omega) hbot]; rfl
              have hex : ∃ k < p 0 + 1, (xB (vec2 k 3)).bottom = true := ⟨p 0, by omega, hbot⟩
              rw [ite_eq_left hbot, ite_eq_right (by rw [hnext]; decide), ite_eq_left hex]; rfl
            · by_cases hex : ∃ k < p 0, (xB (vec2 k 3)).bottom = true
              · obtain ⟨k, hk, hkbot⟩ := hex
                have hnext : (xB (vec2 (p 0 + 1) 3)).bottom = false := by
                  rw [sec4T2_bottom_unique hxB (by omega) hkbot]; rfl
                have hex' : ∃ k' < p 0 + 1, (xB (vec2 k' 3)).bottom = true := ⟨k, by omega, hkbot⟩
                rw [ite_eq_right hbot, ite_eq_left ⟨k, hk, hkbot⟩,
                  ite_eq_right (by rw [hnext]; decide), ite_eq_left hex']; rfl
              · have hno' : ¬ ∃ k' < p 0 + 1, (xB (vec2 k' 3)).bottom = true := by
                  rintro ⟨k', hk', hk'bot⟩
                  rcases (by omega : k' < p 0 ∨ k' = p 0) with hlt | rfl
                  · exact hex ⟨k', hlt, hk'bot⟩
                  · exact hbot hk'bot
                rw [ite_eq_right hbot, ite_eq_right hex]
                by_cases hnext : (xB (vec2 (p 0 + 1) 3)).bottom = true
                · rw [ite_eq_left hnext]; rfl
                · rw [ite_eq_right hnext, ite_eq_right hno']; rfl
          · rw [ite_eq_right hp2, ite_eq_right hp2]; exact hxB.2.1 p
    · have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
      have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
      dsimp only [z]; rw [h0, h1]
      by_cases hlt0 : p 1 < 0
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact hxA.2.2 p
      · by_cases heq0 : p 1 = 0
        · have hp_eq : p = vec2 (p 0) 0 := by
            ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx, heq0]
          have htop_eq : (xA p).top = (xA (vec2 (p 0) 0)).top :=
            congrArg WangTile.top (congrArg xA hp_eq)
          rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), htop_eq]
          dsimp only [row1]
          cases htop : (xA (vec2 (p 0) 0)).top
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
          · rw [ite_eq_left rfl]; rfl
        · by_cases heq1 : p 1 = 1
          · rw [ite_eq_right (by omega), ite_eq_left heq1, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
            dsimp only [row1, row2]; split_ifs <;> rfl
          · by_cases heq2 : p 1 = 2
            · have hp_next : p + vec2 0 1 = vec2 (p 0) 3 := by
                ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx, heq2]
              rw [ite_eq_right (by omega), ite_eq_right heq1, ite_eq_left heq2,
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hp_next]
              dsimp only [row2]
              cases hbot : (xB (vec2 (p 0) 3)).bottom
              · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
              · rw [ite_eq_left rfl]; rfl
            · rw [ite_eq_right (by omega), ite_eq_right heq1, ite_eq_right heq2,
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              exact hxB.2.2 p
  refine ⟨z, hz_mem, fun p ↦ ?_, fun q ↦ ?_⟩
  · have hp0 : p.1 1 ≤ 0 := p.2
    dsimp only [z]; rw [ite_eq_left hp0, hπ₁ p]
  · have hq3 : 3 ≤ q.1 1 := q.2
    dsimp only [z]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hπ₂ q]

/-- `wangSubshift sec4T2` is weakly mixing. -/
theorem isWeaklyMixing_sec4T2 : IsWeaklyMixing (wangSubshift (sec4T2 : Set BicolorTile)) := by
  refine isWeaklyMixing_of_forall_cubeS_independent (by omega) fun m hm ↦ ?_
  refine ⟨vec2 0 ((m : ℤ) + 2), ?_⟩
  have hind := areIndependent_halfPlanes_sec4T2.shift (vec2 0 ((m : ℤ) - 1))
  refine hind.mono (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_shiftSet_iff]
    have hp1 := mem_cubeS_iff.mp (Finset.mem_coe.mp hp) 1
    change p 1 - ((m : ℤ) - 1) ≤ 0; omega
  · rw [mem_shiftSet_iff]
    have hq1 := mem_cubeS_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hq)) 1
    have hsub : (q - vec2 0 ((m : ℤ) + 2)) 1 = q 1 - ((m : ℤ) + 2) := rfl
    rw [hsub] at hq1; change 3 ≤ q 1 - ((m : ℤ) - 1); omega

private theorem sec4T5_diag_local {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T5 : Set BicolorTile)) (i : ℤ) :
    ((x (vec2 i i)).top = true → (x (vec2 (i + 1) (i + 1))).left = true) ∧
      ((x (vec2 (i + 1) (i + 1))).left = true → (x (vec2 (i + 1) (i + 1))).top = true) := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have hbot : (x (vec2 i (i + 1))).bottom = true := by
      have hv' := hx.2.2 (vec2 i i); rw [← vec2_add, add_zero, hu] at hv'; exact hv'.symm
    have hright : (x (vec2 i (i + 1))).right = true := by
      have ht := hx.1 (vec2 i (i + 1))
      simp only [Finset.mem_coe, sec4T5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h <;> rw [h] at hbot ⊢ <;> first | rfl | cases hbot
    have hh := hx.2.1 (vec2 i (i + 1)); rw [← vec2_add, add_zero, hright] at hh; exact hh.symm
  · have ht := hx.1 (vec2 (i + 1) (i + 1))
    simp only [Finset.mem_coe, sec4T5, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h | h <;> rw [h] at hv ⊢ <;> first | rfl | cases hv

private theorem sec4T5_diag_mono {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T5 : Set BicolorTile)) {k i : ℤ} (hki : k < i)
    (hk : (x (vec2 (k + 1) (k + 1))).left = true) :
    (x (vec2 i i)).top = true ∧ (x (vec2 (i + 1) (i + 1))).left = true := by
  suffices ∀ n : ℕ, (x (vec2 (k + 1 + (n : ℤ)) (k + 1 + (n : ℤ)))).top = true ∧
      (x (vec2 (k + 1 + (n : ℤ) + 1) (k + 1 + (n : ℤ) + 1))).left = true by
    have h := this (i - k - 1).toNat
    rwa [show k + 1 + ((i - k - 1).toNat : ℤ) = i by omega] at h
  intro n
  induction n with
  | zero =>
    simp only [Int.ofNat_zero, add_zero]
    have htop := (sec4T5_diag_local hx k).2 hk
    exact ⟨htop, (sec4T5_diag_local hx (k + 1)).1 htop⟩
  | succ n ih =>
    rw [show k + 1 + ((n + 1 : ℕ) : ℤ) = k + 1 + (n : ℤ) + 1 by omega]
    have htop := (sec4T5_diag_local hx (k + 1 + (n : ℤ))).2 ih.2
    exact ⟨htop, (sec4T5_diag_local hx (k + 1 + (n : ℤ) + 1)).1 htop⟩

private noncomputable def sec4T5Diag1 (x : Zd 2 → BicolorTile) (i : ℤ) : BicolorTile := by
  classical
  exact if ∃ k < i, (x (vec2 k k)).top = false ∧ (x (vec2 (k + 1) (k + 1))).left = true then t1111
    else if (x (vec2 i i)).top then t0011
    else if (x (vec2 (i + 1) (i + 1))).left then t0110
    else t0000

private noncomputable def sec4T5Diag2 (x : Zd 2 → BicolorTile) (i : ℤ) : BicolorTile := by
  classical
  exact if (∃ k < i, (x (vec2 k k)).top = false ∧ (x (vec2 (k + 1) (k + 1))).left = true) ∨
      ((x (vec2 i i)).top = false ∧ (x (vec2 (i + 1) (i + 1))).left = true) then t0011
    else t0000

private noncomputable def sec4T5ExtLower (x : Zd 2 → BicolorTile) (p : Zd 2) : BicolorTile :=
  if p 1 ≤ p 0 then x p
  else if p 1 = p 0 + 1 then sec4T5Diag1 x (p 0)
  else if p 1 = p 0 + 2 then sec4T5Diag2 x (p 0)
  else t0000

private theorem sec4T5ExtLower_mem {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec4T5 : Set BicolorTile)) :
    sec4T5ExtLower x ∈ wangSubshift (sec4T5 : Set BicolorTile) := by
  classical
  let u : ℤ → Bool := fun i ↦ (x (vec2 i i)).top
  let v : ℤ → Bool := fun i ↦ (x (vec2 (i + 1) (i + 1))).left
  let w : ℤ → Prop := fun i ↦ ∃ k < i, u k = false ∧ v k = true
  have hw_imp : ∀ i : ℤ, w i → u i = true ∧ v i = true := fun i ⟨k, hki, _, hvk⟩ ↦
    sec4T5_diag_mono hx hki hvk
  have hu_imp_v : ∀ i : ℤ, u i = true → v i = true := fun i hi ↦ (sec4T5_diag_local hx i).1 hi
  have hw_succ : ∀ i : ℤ, w (i + 1) ↔ (w i ∨ (u i = false ∧ v i = true)) := fun i ↦
    ⟨fun ⟨k, hk, hkv⟩ ↦ by
      rcases (by omega : k < i ∨ k = i) with hlt | rfl
      · exact Or.inl ⟨k, hlt, hkv⟩
      · exact Or.inr hkv,
     fun h ↦ h.elim (fun ⟨k, hk, hkv⟩ ↦ ⟨k, by omega, hkv⟩) (fun hi ↦ ⟨i, by omega, hi⟩)⟩
  rw [mem_wangSubshift_iff, isValidWangConfig_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [sec4T5ExtLower, sec4T5Diag1, sec4T5Diag2]
    split_ifs <;> first | exact hx.1 p | simp [sec4T5]
  · have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
    have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
    dsimp only [sec4T5ExtLower]; rw [h0, h1]
    by_cases hc1 : p 1 ≤ p 0
    · rw [ite_eq_left hc1, ite_eq_left (by omega)]; exact hx.2.1 p
    · rw [ite_eq_right hc1]
      by_cases hc2 : p 1 = p 0 + 1
      · have hp_next : p + vec2 1 0 = vec2 (p 0 + 1) (p 0 + 1) := by
          ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx, hc2]
        rw [ite_eq_left hc2, ite_eq_left (by omega), hp_next]
        change (if w (p 0) then t1111 else if u (p 0) then t0011
          else if v (p 0) then t0110 else t0000).right = v (p 0)
        by_cases hw0 : w (p 0)
        · rw [ite_eq_left hw0, (hw_imp (p 0) hw0).2]; rfl
        · by_cases hu0 : u (p 0) = true
          · rw [ite_eq_right hw0, ite_eq_left hu0, hu_imp_v (p 0) hu0]; rfl
          · rw [ite_eq_right hw0, ite_eq_right hu0]
            cases hv0 : v (p 0)
            · rw [ite_eq_right (by decide)]; rfl
            · rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right hc2]
        by_cases hc3 : p 1 = p 0 + 2
        · rw [ite_eq_left hc3, ite_eq_right (by omega), ite_eq_left (by omega)]
          change (if w (p 0) ∨ (u (p 0) = false ∧ v (p 0) = true) then t0011 else t0000).right =
            (if w (p 0 + 1) then t1111 else if u (p 0 + 1) then t0011
              else if v (p 0 + 1) then t0110 else t0000).left
          rw [hw_succ (p 0)]
          by_cases hs : w (p 0) ∨ (u (p 0) = false ∧ v (p 0) = true)
          · rw [ite_eq_left hs, ite_eq_left hs]; rfl
          · simp only [hs, ↓reduceIte]; split_ifs <;> rfl
        · rw [ite_eq_right hc3]
          by_cases hc4 : p 1 = p 0 + 3
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            dsimp only [sec4T5Diag2]; split_ifs <;> rfl
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
    have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
    dsimp only [sec4T5ExtLower]; rw [h0, h1]
    by_cases hc0 : p 1 < p 0
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact hx.2.2 p
    · by_cases hc1 : p 1 = p 0
      · have hp_eq : p = vec2 (p 0) (p 0) := by
          ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx, hc1]
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hp_eq]
        change u (p 0) = (if w (p 0) then t1111 else if u (p 0) then t0011
          else if v (p 0) then t0110 else t0000).bottom
        by_cases hw0 : w (p 0)
        · rw [ite_eq_left hw0, (hw_imp (p 0) hw0).1]; rfl
        · rw [ite_eq_right hw0]
          cases hu0 : u (p 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
          · rw [ite_eq_left rfl]; rfl
      · by_cases hc2 : p 1 = p 0 + 1
        · rw [ite_eq_right (by omega), ite_eq_left hc2, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
          change (if w (p 0) then t1111 else if u (p 0) then t0011
            else if v (p 0) then t0110 else t0000).top =
            (if w (p 0) ∨ (u (p 0) = false ∧ v (p 0) = true) then t0011 else t0000).bottom
          by_cases hw0 : w (p 0)
          · rw [ite_eq_left hw0, ite_eq_left (Or.inl hw0)]; rfl
          · rw [ite_eq_right hw0]
            cases hu0 : u (p 0) <;> cases hv0 : v (p 0)
            · rw [ite_eq_right (by decide), ite_eq_right (by decide),
                ite_eq_right (by simp [hw0])]; rfl
            · rw [ite_eq_right (by decide), ite_eq_left rfl,
                ite_eq_left (Or.inr ⟨rfl, rfl⟩)]; rfl
            · rw [ite_eq_left rfl, ite_eq_right (by simp [hw0])]; rfl
            · rw [ite_eq_left rfl, ite_eq_right (by simp [hw0])]; rfl
        · by_cases hc3 : p 1 = p 0 + 2
          · rw [ite_eq_right (by omega), ite_eq_right hc2, ite_eq_left hc3,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            dsimp only [sec4T5Diag2]; split_ifs <;> rfl
          · rw [ite_eq_right (by omega), ite_eq_right hc2, ite_eq_right hc3,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- In `wangSubshift sec4T5`, the diagonal half-planes `{p | p 1 ≤ p 0}` and
`{p | p 0 + 5 ≤ p 1}` are independent. -/
theorem areIndependent_halfPlanes_sec4T5 :
    AreIndependent (wangSubshift (sec4T5 : Set BicolorTile))
      {p : Zd 2 | p 1 ≤ p 0} {p : Zd 2 | p 0 + 5 ≤ p 1} := by
  classical
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega,
    fun π₁ π₂ ⟨xA, hxA, hπ₁⟩ ⟨xB, hxB, hπ₂⟩ ↦ ?_⟩
  let d : D4Elem := ⟨true, 3⟩
  have hd2 : d * d = 1 := rfl
  have hd_set : d4TileAct d '' (sec4T5 : Set BicolorTile) = (sec4T5 : Set BicolorTile) := by
    ext t; simp only [mem_image, Finset.mem_coe]
    refine ⟨fun ⟨s, hs, hst⟩ ↦ ?_, fun ht ↦ ?_⟩
    · subst hst; simp only [sec4T5, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨d4TileAct d t, ?_, ?_⟩
      · simp only [sec4T5, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [← d4TileAct_mul, hd2, d4TileAct_one]
  have hd_map : ∀ y ∈ wangSubshift (sec4T5 : Set BicolorTile),
      (fun q ↦ d4TileAct d (y (vec2 (q 1) (q 0)))) ∈ wangSubshift (sec4T5 : Set BicolorTile) := by
    intro y hy
    rw [mem_wangSubshift_iff, isValidWangConfig_iff]
    refine ⟨fun q ↦ hd_set ▸ mem_image_of_mem _ (hy.1 _), fun q ↦ ?_, fun q ↦ ?_⟩
    · have hv := hy.2.2 (vec2 (q 1) (q 0))
      have heq : vec2 (q 1) (q 0) + vec2 0 1 = vec2 ((q + vec2 1 0) 1) ((q + vec2 1 0) 0) := by
        rw [← vec2_add]; ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
      rw [heq] at hv; exact hv
    · have hh := hy.2.1 (vec2 (q 1) (q 0))
      have heq : vec2 (q 1) (q 0) + vec2 1 0 = vec2 ((q + vec2 0 1) 1) ((q + vec2 0 1) 0) := by
        rw [← vec2_add]; ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
      rw [heq] at hh; exact hh
  let yA : Zd 2 → BicolorTile := sec4T5ExtLower xA
  have hyA : yA ∈ wangSubshift (sec4T5 : Set BicolorTile) := sec4T5ExtLower_mem hxA
  let xB' : Zd 2 → BicolorTile := fun q ↦ d4TileAct d (shift (vec2 0 5) xB (vec2 (q 1) (q 0)))
  have hxB' : xB' ∈ wangSubshift (sec4T5 : Set BicolorTile) :=
    hd_map _ ((wangSubshift _).mapsTo (vec2 0 5) hxB)
  let yB : Zd 2 → BicolorTile :=
    shift (vec2 0 (-5)) (fun q ↦ d4TileAct d (sec4T5ExtLower xB' (vec2 (q 1) (q 0))))
  have hyB : yB ∈ wangSubshift (sec4T5 : Set BicolorTile) :=
    (wangSubshift _).mapsTo (vec2 0 (-5)) (hd_map _ (sec4T5ExtLower_mem hxB'))
  have hyA_zero : ∀ p : Zd 2, p 0 + 3 ≤ p 1 → yA p = t0000 := fun p hp ↦ by
    dsimp only [yA, sec4T5ExtLower]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hyB_zero : ∀ p : Zd 2, p 1 ≤ p 0 + 2 → yB p = t0000 := fun p hp ↦ by
    change d4TileAct d (sec4T5ExtLower xB' (vec2 ((vec2 0 (-5) + p) 1) ((vec2 0 (-5) + p) 0))) =
      t0000
    have hc0 : (vec2 0 (-5) + p) 0 = p 0 := by change 0 + p 0 = p 0; omega
    have hc1 : (vec2 0 (-5) + p) 1 = p 1 - 5 := by change -5 + p 1 = p 1 - 5; omega
    rw [hc0, hc1]
    have hout : sec4T5ExtLower xB' (vec2 (p 1 - 5) (p 0)) = t0000 := by
      dsimp only [sec4T5ExtLower]
      rw [vec2_zero_idx, vec2_one_idx, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    rw [hout]; rfl
  let z : Zd 2 → BicolorTile := fun p ↦ if p 1 ≤ p 0 + 2 then yA p else yB p
  have hz_mem : z ∈ wangSubshift (sec4T5 : Set BicolorTile) := by
    rw [mem_wangSubshift_iff, isValidWangConfig_iff]
    refine ⟨fun p ↦ by dsimp only [z]; split_ifs; exacts [hyA.1 p, hyB.1 p],
      fun p ↦ ?_, fun p ↦ ?_⟩
    · have h0 : (p + vec2 1 0) 0 = p 0 + 1 := rfl
      have h1 : (p + vec2 1 0) 1 = p 1 := by change p 1 + 0 = p 1; omega
      dsimp only [z]; rw [h0, h1]
      by_cases hc1 : p 1 ≤ p 0 + 2
      · rw [ite_eq_left hc1, ite_eq_left (by omega)]; exact hyA.2.1 p
      · rw [ite_eq_right hc1]
        by_cases hc2 : p 1 = p 0 + 3
        · rw [ite_eq_left (by omega)]
          have hrB : (yB p).right = false := by
            rw [hyB.2.1 p, hyB_zero (p + vec2 1 0) (by omega)]; rfl
          have hlA : (yA (p + vec2 1 0)).left = false := by
            rw [← hyA.2.1 p, hyA_zero p (by omega)]; rfl
          rw [hrB, hlA]
        · rw [ite_eq_right (by omega)]; exact hyB.2.1 p
    · have h0 : (p + vec2 0 1) 0 = p 0 := by change p 0 + 0 = p 0; omega
      have h1 : (p + vec2 0 1) 1 = p 1 + 1 := rfl
      dsimp only [z]; rw [h0, h1]
      by_cases hc1 : p 1 ≤ p 0 + 1
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact hyA.2.2 p
      · by_cases hc2 : p 1 = p 0 + 2
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          have htA : (yA p).top = false := by
            rw [hyA.2.2 p, hyA_zero (p + vec2 0 1) (by omega)]; rfl
          have hbB : (yB (p + vec2 0 1)).bottom = false := by
            rw [← hyB.2.2 p, hyB_zero p (by omega)]; rfl
          rw [htA, hbB]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hyB.2.2 p
  refine ⟨z, hz_mem, fun p ↦ ?_, fun q ↦ ?_⟩
  · have hp : p.1 1 ≤ p.1 0 := p.2
    dsimp only [z, yA, sec4T5ExtLower]
    rw [ite_eq_left (by omega : p.1 1 ≤ p.1 0 + 2), ite_eq_left hp, hπ₁ p]
  · have hq : q.1 0 + 5 ≤ q.1 1 := q.2
    dsimp only [z]
    rw [ite_eq_right (by omega : ¬ q.1 1 ≤ q.1 0 + 2)]
    change d4TileAct d (sec4T5ExtLower xB' (vec2 ((vec2 0 (-5) + q.1) 1) ((vec2 0 (-5) + q.1) 0))) =
      π₂ q
    have hc0 : (vec2 0 (-5) + q.1) 0 = q.1 0 := by change 0 + q.1 0 = q.1 0; omega
    have hc1 : (vec2 0 (-5) + q.1) 1 = q.1 1 - 5 := by change -5 + q.1 1 = q.1 1 - 5; omega
    rw [hc0, hc1]
    have hle : q.1 0 ≤ q.1 1 - 5 := by omega
    dsimp only [sec4T5ExtLower]
    rw [vec2_zero_idx, vec2_one_idx, ite_eq_left hle]
    dsimp only [xB']
    rw [vec2_zero_idx, vec2_one_idx, ← d4TileAct_mul, hd2, d4TileAct_one, shift_apply, ← vec2_add]
    have hq_eq : vec2 (0 + q.1 0) (5 + (q.1 1 - 5)) = q.1 := by
      ext idx; fin_cases idx <;> simp [vec2_zero_idx, vec2_one_idx]
    rw [hq_eq, hπ₂ q]

/-- `wangSubshift sec4T5` is weakly mixing. -/
theorem isWeaklyMixing_sec4T5 : IsWeaklyMixing (wangSubshift (sec4T5 : Set BicolorTile)) := by
  refine isWeaklyMixing_of_forall_cubeS_independent (by omega) fun m hm ↦ ?_
  refine ⟨vec2 0 (2 * (m : ℤ) + 3), ?_⟩
  have hind := areIndependent_halfPlanes_sec4T5.shift (vec2 0 ((m : ℤ) - 1))
  refine hind.mono (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_shiftSet_iff]
    have hp0 := mem_cubeS_iff.mp (Finset.mem_coe.mp hp) 0
    have hp1 := mem_cubeS_iff.mp (Finset.mem_coe.mp hp) 1
    change p 1 - ((m : ℤ) - 1) ≤ p 0 - 0; omega
  · rw [mem_shiftSet_iff]
    have hq0 := mem_cubeS_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hq)) 0
    have hq1 := mem_cubeS_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hq)) 1
    have hs0 : (q - vec2 0 (2 * (m : ℤ) + 3)) 0 = q 0 := by change q 0 - 0 = q 0; omega
    have hs1 : (q - vec2 0 (2 * (m : ℤ) + 3)) 1 = q 1 - (2 * (m : ℤ) + 3) := rfl
    rw [hs0] at hq0; rw [hs1] at hq1
    change q 0 - 0 + 5 ≤ q 1 - ((m : ℤ) - 1); omega

end Papers.arxiv_2411_08939
