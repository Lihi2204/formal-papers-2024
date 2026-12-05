module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_116.Harper

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Local LYM, Binomial Monotonicity, and Lemma 24

This module builds on `Harper.lean` (Theorem 3) to prove **Lemma 24** (`lemma24_boundary_lower`)
of `lipics-icalp-2024-116`:
* Local LYM inequality on a single weight layer (`local_lym_upper`).
* Cross-multiplied monotonicity of `C(k, j + 1) / V(k, j)` in both radius and dimension
  (`choose_mul_vol_mono_radius`, `choose_mul_vol_mono_dim`).
* Linear boundary interpolation on Hales initial segments
  (`vertexBoundary_halesInitSeg_linear_bound`).
* **Lemma 24** (`lemma24_boundary_lower`) and half-ball volume identity `hammingBallVol_half_le`.
* Compiling witness `lemma24_needs_m_le_k_counterexample`.
-/

public section

namespace Papers.lipics_icalp_2024_116

open Cslib Cslib.BitString Finset

/-! ### 1. Local LYM Inequality -/

/-- Upper shadow of a subset `S ⊆ {0, 1}^k` on weight layer `r`: strings of weight `r + 1` at
Hamming distance `1` from `S`. -/
@[expose] def upperShadow {k : ℕ} (r : ℕ) (S : Finset (BitString k)) : Finset (BitString k) :=
  Finset.univ.filter fun y => BitString.weight y = r + 1 ∧ ∃ x ∈ S, hammingDist x y = 1

/-- Local LYM inequality on layer `r` of `{0, 1}^k`:
`|S| * (k - r) ≤ |upperShadow r S| * (r + 1)`. -/
theorem local_lym_upper {k r : ℕ} {S : Finset (BitString k)}
    (hS : ∀ x ∈ S, BitString.weight x = r) :
    S.card * (k - r) ≤ (upperShadow r S).card * (r + 1) := by
  classical
  let E : Finset (BitString k × BitString k) :=
    (S ×ˢ upperShadow r S).filter fun p => hammingDist p.1 p.2 = 1
  have hleft : E.card = S.card * (k - r) := by
    have hsum : E.card = ∑ x ∈ S,
        ((upperShadow r S).filter fun y => hammingDist x y = 1).card := by
      have hbi : E = S.biUnion fun x =>
          ((upperShadow r S).filter fun y => hammingDist x y = 1).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hx, hy⟩, hd⟩
          exact ⟨x, hx, y, ⟨hy, hd⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨hy', hd⟩, heq⟩
          cases heq
          exact ⟨⟨hx', hy'⟩, hd⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h⟩ := hp2
        exact hne (Prod.mk.inj h).1.symm
    rw [hsum]
    have hdeg : ∀ x ∈ S,
        ((upperShadow r S).filter fun y => hammingDist x y = 1).card = k - r := by
      intro x hx
      have hwx : BitString.weight x = r := hS x hx
      have hbij : ((upperShadow r S).filter fun y => hammingDist x y = 1).card =
          (Finset.univ.filter fun j : Fin k => x j = false).card := by
        refine Finset.card_bij (fun y hy => Classical.choose
            (hammingDist_eq_one_iff_exists_flipBit.mp (Finset.mem_filter.mp hy).2)) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, upperShadow, Finset.mem_univ, true_and] at hy ⊢
          set j := Classical.choose (hammingDist_eq_one_iff_exists_flipBit.mp hy.2)
          have hyj : y = flipBit x j :=
            Classical.choose_spec (hammingDist_eq_one_iff_exists_flipBit.mp hy.2)
          cases hxj : x j
          · rfl
          · have := weight_flipBit_of_true hxj; rw [← hyj] at this; omega
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 := Classical.choose_spec
            (hammingDist_eq_one_iff_exists_flipBit.mp (Finset.mem_filter.mp hy₁).2)
          have h2 := Classical.choose_spec
            (hammingDist_eq_one_iff_exists_flipBit.mp (Finset.mem_filter.mp hy₂).2)
          rw [h1, h2, heq]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨flipBit x j, ?_, ?_⟩
          · simp only [Finset.mem_filter, upperShadow, Finset.mem_univ, true_and]
            exact ⟨⟨by rw [weight_flipBit_of_false hj, hwx], x, hx, hammingDist_flipBit x j⟩,
              hammingDist_flipBit x j⟩
          · set j' := Classical.choose
              (hammingDist_eq_one_iff_exists_flipBit.mp (hammingDist_flipBit x j))
            have hspec : flipBit x j = flipBit x j' :=
              Classical.choose_spec
                (hammingDist_eq_one_iff_exists_flipBit.mp (hammingDist_flipBit x j))
            by_contra hne
            have h := congrFun hspec j
            rw [flipBit_apply_same, flipBit_apply_ne x (Ne.symm hne), hj] at h
            exact Bool.false_ne_true h.symm
      rw [hbij]
      have hcomp : (Finset.univ.filter fun j : Fin k => x j = false) =
          Finset.univ.filter fun j : Fin k => ¬ (x j = true) := by ext j; simp
      rw [hcomp]
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun j : Fin k => x j = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      rw [← weight_eq_card_filter, hwx] at hadd
      omega
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hright : E.card ≤ (upperShadow r S).card * (r + 1) := by
    have hsum : E.card = ∑ y ∈ upperShadow r S,
        (S.filter fun x => hammingDist x y = 1).card := by
      have hbi : E = (upperShadow r S).biUnion fun y =>
          (S.filter fun x => hammingDist x y = 1).map
            ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨x, y⟩
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hx, hy⟩, hd⟩
          exact ⟨y, hy, x, ⟨hx, hd⟩, rfl⟩
        · rintro ⟨y', hy', x', ⟨hx', hd⟩, heq⟩
          cases heq
          exact ⟨⟨hx', hy'⟩, hd⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => Finset.card_map _
      · intro y₁ _ y₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h⟩ := hp2
        exact hne (Prod.mk.inj h).2.symm
    rw [hsum]
    calc ∑ y ∈ upperShadow r S, (S.filter fun x => hammingDist x y = 1).card
        ≤ ∑ _y ∈ upperShadow r S, (r + 1) := by
          refine Finset.sum_le_sum fun y hy => ?_
          simp only [upperShadow, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hkpos : 0 < k := by
            have hpos : 0 < BitString.weight y := by omega
            obtain ⟨j, _⟩ := Finset.card_pos.mp hpos
            exact Fin.pos j
          have hinj : (S.filter fun x => hammingDist x y = 1).card ≤
              (Finset.univ.filter fun j : Fin k => y j = true).card := by
            refine Finset.card_le_card_of_injOn
              (fun x => if hx : hammingDist y x = 1 then
                Classical.choose (hammingDist_eq_one_iff_exists_flipBit.mp hx)
                else ⟨0, hkpos⟩)
              ?_ ?_
            · intro x hx
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have hdyx : hammingDist y x = 1 := hammingDist_comm x y ▸ hx.2
              simp only [hdyx, ↓reduceDIte]
              set j := Classical.choose (hammingDist_eq_one_iff_exists_flipBit.mp hdyx)
              have hxj : x = flipBit y j :=
                Classical.choose_spec (hammingDist_eq_one_iff_exists_flipBit.mp hdyx)
              cases hyj : y j
              · have := weight_flipBit_of_false hyj
                have hwx := hS x hx.1
                rw [← hxj, hwx, hy.1] at this
                omega
              · rfl
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
              have h1 : hammingDist y x₁ = 1 := hammingDist_comm x₁ y ▸ hx₁.2
              have h2 : hammingDist y x₂ = 1 := hammingDist_comm x₂ y ▸ hx₂.2
              simp only [h1, h2, ↓reduceDIte] at heq
              have hs1 := Classical.choose_spec (hammingDist_eq_one_iff_exists_flipBit.mp h1)
              have hs2 := Classical.choose_spec (hammingDist_eq_one_iff_exists_flipBit.mp h2)
              rw [hs1, hs2, heq]
          simpa [← weight_eq_card_filter, hy.1] using hinj
      _ = (upperShadow r S).card * (r + 1) := by simp
  omega

/-! ### 2. Binomial and Half-Ball Volume Inequalities -/

/-- Key binomial inequality: `C(k, j + 1) * V(k, j + 1) ≥ C(k, j + 2) * V(k, j)`. -/
theorem choose_mul_hammingBallVol_ge (k j : ℕ) :
    Nat.choose k (j + 2) * hammingBallVol k j ≤
      Nat.choose k (j + 1) * hammingBallVol k (j + 1) := by
  have hterm : ∀ i ≤ j,
      Nat.choose k (j + 2) * Nat.choose k i ≤
        Nat.choose k (j + 1) * Nat.choose k (i + 1) := by
    intro i hij
    have h1 : Nat.choose k (j + 2) * (j + 2) = Nat.choose k (j + 1) * (k - (j + 1)) := by
      have h' := Nat.choose_succ_right_eq k (j + 1)
      linarith
    have h2 : Nat.choose k (i + 1) * (i + 1) = Nat.choose k i * (k - i) := by
      have h' := Nat.choose_succ_right_eq k i
      linarith
    have hmul : (Nat.choose k (j + 2) * Nat.choose k i) * ((j + 2) * (i + 1)) ≤
        (Nat.choose k (j + 1) * Nat.choose k (i + 1)) * ((j + 2) * (i + 1)) := by
      calc (Nat.choose k (j + 2) * Nat.choose k i) * ((j + 2) * (i + 1))
          = (Nat.choose k (j + 2) * (j + 2)) * (Nat.choose k i * (i + 1)) := by ring
        _ = (Nat.choose k (j + 1) * (k - (j + 1))) * (Nat.choose k i * (i + 1)) := by rw [h1]
        _ = Nat.choose k (j + 1) * Nat.choose k i * ((k - (j + 1)) * (i + 1)) := by ring
        _ ≤ Nat.choose k (j + 1) * Nat.choose k i * ((j + 2) * (k - i)) := by
            refine Nat.mul_le_mul_left _ ?_
            by_cases hkj : k ≤ j + 1
            · simp [Nat.sub_eq_zero_of_le hkj]
            · have hi_le_k : i ≤ k := by omega
              have hkj' : j + 1 ≤ k := by omega
              zify [hi_le_k, hkj']
              nlinarith
        _ = Nat.choose k (j + 1) * (Nat.choose k i * (k - i)) * (j + 2) := by ring
        _ = Nat.choose k (j + 1) * (Nat.choose k (i + 1) * (i + 1)) * (j + 2) := by rw [← h2]
        _ = (Nat.choose k (j + 1) * Nat.choose k (i + 1)) * ((j + 2) * (i + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hsum : ∑ i ∈ Finset.range (j + 1), Nat.choose k (j + 2) * Nat.choose k i ≤
      ∑ i ∈ Finset.range (j + 1), Nat.choose k (j + 1) * Nat.choose k (i + 1) :=
    Finset.sum_le_sum fun i hi => hterm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hvol_shift : ∑ i ∈ Finset.range (j + 1), Nat.choose k (i + 1) + 1 =
      hammingBallVol k (j + 1) := by
    rw [hammingBallVol_eq_sum, Finset.sum_range_succ' (fun i => Nat.choose k i) (j + 1)]
    simp [Nat.choose_zero_right]
  have hle : ∑ i ∈ Finset.range (j + 1), Nat.choose k (i + 1) ≤ hammingBallVol k (j + 1) := by
    omega
  exact hsum.trans (Nat.mul_le_mul_left _ hle)

/-- Monotonicity of `C(k, j + 1) / V(k, j)` in `j` (cross-multiplied): for `j ≤ r`,
`C(k, r + 1) * V(k, j) ≤ C(k, j + 1) * V(k, r)`. -/
theorem choose_mul_vol_mono_radius {k j r : ℕ} (hjr : j ≤ r) :
    Nat.choose k (r + 1) * hammingBallVol k j ≤
      Nat.choose k (j + 1) * hammingBallVol k r := by
  induction hjr with
  | refl => exact le_rfl
  | @step r' hle ih =>
    have hstep := choose_mul_hammingBallVol_ge k r'
    have hpos : 0 < hammingBallVol k r' := hammingBallVol_pos k r'
    have hmul : Nat.choose k (r' + 2) * hammingBallVol k j * hammingBallVol k r' ≤
        Nat.choose k (j + 1) * hammingBallVol k (r' + 1) * hammingBallVol k r' := by
      calc Nat.choose k (r' + 2) * hammingBallVol k j * hammingBallVol k r'
          = (Nat.choose k (r' + 2) * hammingBallVol k r') * hammingBallVol k j := by ring
        _ ≤ (Nat.choose k (r' + 1) * hammingBallVol k (r' + 1)) * hammingBallVol k j :=
            Nat.mul_le_mul_right _ hstep
        _ = (Nat.choose k (r' + 1) * hammingBallVol k j) * hammingBallVol k (r' + 1) := by ring
        _ ≤ (Nat.choose k (j + 1) * hammingBallVol k r') * hammingBallVol k (r' + 1) :=
            Nat.mul_le_mul_right _ ih
        _ = Nat.choose k (j + 1) * hammingBallVol k (r' + 1) * hammingBallVol k r' := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Pascal identity for Hamming ball volumes: `V(k + 1, r + 1) = V(k, r + 1) + V(k, r)`. -/
theorem hammingBallVol_succ_left (k r : ℕ) :
    hammingBallVol (k + 1) (r + 1) = hammingBallVol k (r + 1) + hammingBallVol k r := by
  induction r with
  | zero =>
    rw [hammingBallVol_eq_sum, hammingBallVol_eq_sum,
      hammingBallVol_eq_sum]; simp [Finset.sum_range_succ, Nat.choose_one_right]
    ring
  | succ r ih =>
    rw [hammingBallVol_succ (k + 1) (r + 1), ih, hammingBallVol_succ k (r + 1),
      hammingBallVol_succ k r, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega

/-- Monotonicity of `C(k, r + 1) / V(k, r)` in `k` (cross-multiplied): for `m ≤ k`,
`C(m, r + 1) * V(k, r) ≤ C(k, r + 1) * V(m, r)`. -/
theorem choose_mul_vol_mono_dim {m k r : ℕ} (hmk : m ≤ k) :
    Nat.choose m (r + 1) * hammingBallVol k r ≤
      Nat.choose k (r + 1) * hammingBallVol m r := by
  induction hmk with
  | refl => exact le_rfl
  | @step k' hle ih =>
    have hstep : Nat.choose k' (r + 1) * hammingBallVol (k' + 1) r ≤
        Nat.choose (k' + 1) (r + 1) * hammingBallVol k' r := by
      cases r with
      | zero =>
        simp [hammingBallVol_zero, Nat.choose_one_right]
      | succ r' =>
        rw [hammingBallVol_succ_left, Nat.choose_succ_succ, mul_add, add_mul]
        have h := choose_mul_hammingBallVol_ge k' r'
        simp only [Nat.succ_eq_add_one] at h ⊢
        linarith
    have hpos : 0 < hammingBallVol k' r := hammingBallVol_pos k' r
    have hmul : Nat.choose m (r + 1) * hammingBallVol (k' + 1) r * hammingBallVol k' r ≤
        Nat.choose (k' + 1) (r + 1) * hammingBallVol m r * hammingBallVol k' r := by
      calc Nat.choose m (r + 1) * hammingBallVol (k' + 1) r * hammingBallVol k' r
          = (Nat.choose m (r + 1) * hammingBallVol k' r) * hammingBallVol (k' + 1) r := by ring
        _ ≤ (Nat.choose k' (r + 1) * hammingBallVol m r) * hammingBallVol (k' + 1) r :=
            Nat.mul_le_mul_right _ ih
        _ = (Nat.choose k' (r + 1) * hammingBallVol (k' + 1) r) * hammingBallVol m r := by ring
        _ ≤ (Nat.choose (k' + 1) (r + 1) * hammingBallVol k' r) * hammingBallVol m r :=
            Nat.mul_le_mul_right _ hstep
        _ = Nat.choose (k' + 1) (r + 1) * hammingBallVol m r * hammingBallVol k' r := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Exact half-cube volume for odd dimension `2s + 1`: `V(2s + 1, s) = 2^{2s}`. -/
theorem hammingBallVol_odd_half (s : ℕ) :
    hammingBallVol (2 * s + 1) s = 2 ^ (2 * s) := by
  have hsym : ∑ i ∈ Finset.range (s + 1), Nat.choose (2 * s + 1) i =
      ∑ i ∈ Finset.range (s + 1), Nat.choose (2 * s + 1) (2 * s + 1 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Nat.choose_symm (by rw [Finset.mem_range] at hi; omega)).symm
  have htotal : hammingBallVol (2 * s + 1) (2 * s + 1) = 2 ^ (2 * s + 1) :=
    hammingBallVol_eq_two_pow le_rfl
  have hsplit : hammingBallVol (2 * s + 1) (2 * s + 1) =
      hammingBallVol (2 * s + 1) s +
        ∑ i ∈ Finset.range (s + 1), Nat.choose (2 * s + 1) (s + 1 + i) := by
    rw [hammingBallVol_eq_sum, hammingBallVol_eq_sum, show 2 * s + 1 + 1 =
      (s + 1) + (s + 1) by omega,
      Finset.sum_range_add]
  have hrev : ∑ i ∈ Finset.range (s + 1), Nat.choose (2 * s + 1) (s + 1 + i) =
      ∑ i ∈ Finset.range (s + 1), Nat.choose (2 * s + 1) (2 * s + 1 - i) := by
    rw [← Finset.sum_range_reflect (fun i => Nat.choose (2 * s + 1) (s + 1 + i)) (s + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
  have h2eq : 2 * hammingBallVol (2 * s + 1) s = 2 ^ (2 * s + 1) := by
    rw [← htotal, hsplit, hrev, ← hsym, hammingBallVol_eq_sum]; ring
  rw [pow_succ] at h2eq
  omega

/-- Exact identity for even dimension `2(s + 1)`:
`2 * V(2(s + 1), s) + C(2(s + 1), s + 1) = 2^{2(s + 1)}`. -/
theorem hammingBallVol_even_half (s : ℕ) :
    2 * hammingBallVol (2 * (s + 1)) s + Nat.choose (2 * (s + 1)) (s + 1) = 2 ^ (2 * (s + 1)) := by
  have h1 := hammingBallVol_odd_half s
  have heq1 : hammingBallVol (2 * (s + 1)) (s + 1) =
      2 * hammingBallVol (2 * s + 1) s + Nat.choose (2 * s + 1) (s + 1) := by
    have hk_eq : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
    rw [hk_eq, hammingBallVol_succ_left, hammingBallVol_succ]
    ring
  have hC_eq : Nat.choose (2 * (s + 1)) (s + 1) = 2 * Nat.choose (2 * s + 1) (s + 1) := by
    have hk_eq : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
    rw [hk_eq, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * s + 1) s = Nat.choose (2 * s + 1) (s + 1) := by
      have := Nat.choose_symm (n := 2 * s + 1) (k := s) (by omega)
      simpa [show 2 * s + 1 - s = s + 1 by omega] using this.symm
    simp only [Nat.succ_eq_add_one] at hsym ⊢
    omega
  have hstep : hammingBallVol (2 * (s + 1)) (s + 1) =
      hammingBallVol (2 * (s + 1)) s + Nat.choose (2 * (s + 1)) (s + 1) :=
    hammingBallVol_succ _ _
  have hpow : 2 ^ (2 * (s + 1)) = 4 * 2 ^ (2 * s) := by
    rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring
  omega

/-- Half-cube volume bound: `V(m, ⌊(m - 1) / 2⌋) ≤ 2^{m - 1}` for all `m ≥ 1`. -/
theorem hammingBallVol_half_le {m : ℕ} (hm : 1 ≤ m) :
    hammingBallVol m ((m - 1) / 2) ≤ 2 ^ (m - 1) := by
  rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h := hammingBallVol_even_half s'
    have h1 : s' + 1 + (s' + 1) = 2 * (s' + 1) := by omega
    have h2 : (2 * (s' + 1) - 1) / 2 = s' := by omega
    have h3 : 2 ^ (2 * (s' + 1)) = 2 * 2 ^ (2 * (s' + 1) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h1, h2]
    omega
  · have h := hammingBallVol_odd_half s
    have h1 : (2 * s + 1 - 1) / 2 = s := by omega
    have h2 : 2 * s + 1 - 1 = 2 * s := by omega
    rw [h1, h2, h]

/-- Strict excess past the half-cube in even dimension `2(s + 1)`:
`2^{2s + 1} < V(2(s + 1), s + 1)`. -/
theorem two_pow_lt_hammingBallVol_even (s : ℕ) :
    2 ^ (2 * s + 1) < hammingBallVol (2 * (s + 1)) (s + 1) := by
  have h := hammingBallVol_even_half s
  rw [hammingBallVol_succ]
  have hC : 0 < Nat.choose (2 * (s + 1)) (s + 1) := Nat.choose_pos (by omega)
  have hpow : 2 ^ (2 * (s + 1)) = 2 * 2 ^ (2 * s + 1) := by
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, pow_succ']
  omega

/-- Any nonempty proper subset of `{0, 1}^k` has nonempty vertex boundary. -/
theorem one_le_card_vertexBoundary {k : ℕ} {A : Finset (BitString k)}
    (hne : A.Nonempty) (hproper : A.card < 2 ^ k) :
    1 ≤ (vertexBoundary A).card := by
  have hcompl : (Finset.univ \ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hsub : Finset.univ ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp h
    have hge := Finset.card_le_card hsub
    rw [card_bitString_univ] at hge
    omega
  let P := A ×ˢ (Finset.univ \ A)
  have hPne : P.Nonempty := hne.product hcompl
  obtain ⟨⟨x, y⟩, hxy_mem, hmin⟩ := Finset.exists_min_image P (fun p => hammingDist p.1 p.2) hPne
  simp only [P, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxy_mem
  have hne_xy : x ≠ y := fun h => hxy_mem.2 (h ▸ hxy_mem.1)
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne_xy
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  let z := flipBit x j
  have hdz : hammingDist z y + 1 = hammingDist x y := by
    have hfilt : (Finset.univ.filter fun l : Fin k => z l ≠ y l) =
        (Finset.univ.filter fun l : Fin k => x l ≠ y l).erase j := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hlj : l = j
      · subst hlj
        simp only [z, flipBit_apply_same, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
        cases hx : x l <;> cases hy : y l <;> simp_all
      · simp [z, flipBit_apply_ne x hlj, hlj]
    simp only [hammingDist, hfilt]
    exact Finset.card_erase_add_one (by simp [hj])
  have hz_not : z ∉ A := by
    intro hzA
    have hmem : (z, y) ∈ P := by simp [P, hzA, hxy_mem.2]
    have hle := hmin (z, y) hmem
    dsimp only at hle
    omega
  exact Finset.card_pos.mpr ⟨z, mem_vertexBoundary_iff.mpr ⟨hz_not, x, hxy_mem.1,
    hammingDist_flipBit x j⟩⟩

/-! ### 3. Linear Boundary Interpolation and Lemma 24 -/

/-- Boundary lower bound on a Hales initial segment `I_a^k` with `V(k, r) ≤ a < V(k, r + 1)`:
`|Γ' I_a^k| * C(k, r + 1) ≥ (C(k, r + 1) - d) * C(k, r + 1) + d * C(k, r + 2)` where
`d = a - V(k, r)`. -/
theorem vertexBoundary_halesInitSeg_linear_bound {k r a : ℕ}
    (hlo : hammingBallVol k r ≤ a) (hhi : a < hammingBallVol k (r + 1)) :
    (Nat.choose k (r + 1) - (a - hammingBallVol k r)) * Nat.choose k (r + 1) +
      (a - hammingBallVol k r) * Nat.choose k (r + 2) ≤
      (vertexBoundary (halesInitSeg k a)).card * Nat.choose k (r + 1) := by
  have ha_le : a ≤ 2 ^ k := by
    calc a ≤ hammingBallVol k (r + 1) := hhi.le
      _ = (Finset.univ.filter fun x : BitString k => BitString.weight x ≤ r + 1).card :=
          card_filter_weight_le.symm
      _ ≤ (Finset.univ : Finset (BitString k)).card := Finset.card_le_univ _
      _ = 2 ^ k := card_bitString_univ k
  have hC_pos : 0 < Nat.choose k (r + 1) := by
    rw [hammingBallVol_succ] at hhi
    omega
  set d := a - hammingBallVol k r
  set I := halesInitSeg k a
  set B := Finset.univ.filter fun x : BitString k => BitString.weight x ≤ r
  set L := Finset.univ.filter fun x : BitString k => BitString.weight x = r + 1
  set S := I ∩ L
  have hB_eq : B = halesInitSeg k (hammingBallVol k r) := halesInitSeg_weight_le.symm
  have hB_sub : B ⊆ I := by
    rw [hB_eq]
    intro x hx
    simp only [I, mem_halesInitSeg_iff] at hx ⊢
    exact lt_of_lt_of_le hx hlo
  have hI_sub : I ⊆ B ∪ L := by
    have hBL : B ∪ L = halesInitSeg k (hammingBallVol k (r + 1)) := by
      rw [halesInitSeg_weight_le]
      ext x
      simp only [B, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hBL]
    intro x hx
    simp only [I, mem_halesInitSeg_iff] at hx ⊢
    exact lt_trans hx hhi
  have hI_part : I = B ∪ S := by
    ext x
    simp only [S, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hI_sub hx) with hB | hL
      · exact Or.inl hB
      · exact Or.inr ⟨hx, hL⟩
    · rintro (hB | ⟨hx, _⟩)
      · exact hB_sub hB
      · exact hx
  have hBS_disj : Disjoint B S := by
    rw [Finset.disjoint_left]
    intro x hxB hxS
    simp only [B, S, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hxB hxS
    omega
  have hS_card : S.card = d := by
    have hcardI : I.card = a := card_halesInitSeg ha_le
    rw [hI_part, Finset.card_union_of_disjoint hBS_disj, card_filter_weight_le] at hcardI
    omega
  have hLS_sub : L \ S ⊆ vertexBoundary I := by
    intro y hy
    simp only [Finset.mem_sdiff, S, Finset.mem_inter] at hy
    have hyL : BitString.weight y = r + 1 := by simpa [L] using hy.1
    have hyI : y ∉ I := fun h => hy.2 ⟨h, hy.1⟩
    rw [mem_vertexBoundary_iff]
    refine ⟨hyI, ?_⟩
    have hpos : 0 < BitString.weight y := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let x := flipBit y j
    have hwx : BitString.weight x = r := by
      have := weight_flipBit_of_true hj; dsimp only [x]; omega
    exact ⟨x, hB_sub (by simp [B, hwx]), hammingDist_comm y x ▸ hammingDist_flipBit y j⟩
  have hUS_sub : upperShadow (r + 1) S ⊆ vertexBoundary I := by
    intro y hy
    simp only [upperShadow, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hwy, x, hxS, hxy⟩ := hy
    rw [mem_vertexBoundary_iff]
    refine ⟨?_, x, (Finset.mem_inter.mp hxS).1, hxy⟩
    intro hyI
    rcases Finset.mem_union.mp (hI_sub hyI) with hyB | hyL
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hyB; omega
    · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hyL; omega
  have hdisj_bd : Disjoint (L \ S) (upperShadow (r + 1) S) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_sdiff, L, upperShadow, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy1 hy2
    omega
  have hbd_ge : (L \ S).card + (upperShadow (r + 1) S).card ≤ (vertexBoundary I).card := by
    rw [← Finset.card_union_of_disjoint hdisj_bd]
    exact Finset.card_le_card (Finset.union_subset hLS_sub hUS_sub)
  have hLS_card : (L \ S).card = Nat.choose k (r + 1) - d := by
    have hS_sub_L : S ⊆ L := Finset.inter_subset_right
    rw [Finset.card_sdiff_of_subset hS_sub_L, card_layer, hS_card]
  have hlym : d * (k - (r + 1)) ≤ (upperShadow (r + 1) S).card * (r + 2) := by
    rw [← hS_card]
    exact local_lym_upper fun x hx => by simpa [L] using (Finset.mem_inter.mp hx).2
  have habsorb : Nat.choose k (r + 2) * (r + 2) = Nat.choose k (r + 1) * (k - (r + 1)) := by
    have h := Nat.choose_succ_right_eq k (r + 1)
    linarith
  have hmul : ((Nat.choose k (r + 1) - d) * Nat.choose k (r + 1) + d * Nat.choose k (r + 2)) *
      (r + 2) ≤ (vertexBoundary I).card * Nat.choose k (r + 1) * (r + 2) := by
    calc ((Nat.choose k (r + 1) - d) * Nat.choose k (r + 1) + d * Nat.choose k (r + 2)) * (r + 2)
        = (Nat.choose k (r + 1) - d) * (r + 2) * Nat.choose k (r + 1) +
            d * (Nat.choose k (r + 2) * (r + 2)) := by ring
      _ = (Nat.choose k (r + 1) - d) * (r + 2) * Nat.choose k (r + 1) +
            d * (Nat.choose k (r + 1) * (k - (r + 1))) := by rw [habsorb]
      _ = ((Nat.choose k (r + 1) - d) * (r + 2) + d * (k - (r + 1))) *
            Nat.choose k (r + 1) := by ring
      _ ≤ ((Nat.choose k (r + 1) - d) * (r + 2) + (upperShadow (r + 1) S).card * (r + 2)) *
            Nat.choose k (r + 1) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left hlym _)
      _ = ((L \ S).card + (upperShadow (r + 1) S).card) * Nat.choose k (r + 1) * (r + 2) := by
          rw [hLS_card]; ring
      _ ≤ (vertexBoundary I).card * Nat.choose k (r + 1) * (r + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbd_ge)
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Binomial monotonicity on the lower half: for `a ≤ b ≤ k / 2`, `C(k, a) ≤ C(k, b)`. -/
theorem choose_mono_half {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ k / 2) :
    Nat.choose k a ≤ Nat.choose k b := by
  induction hab with
  | refl => exact le_rfl
  | @step b' hle ih =>
    have hstep : Nat.choose k b' ≤ Nat.choose k (b' + 1) := by
      have h := Nat.choose_succ_right_eq k b'
      have hmul : Nat.choose k b' * (b' + 1) ≤ Nat.choose k (b' + 1) * (b' + 1) := by
        have hle2 : b' + 1 ≤ k - b' := by omega
        calc Nat.choose k b' * (b' + 1) ≤ Nat.choose k b' * (k - b') :=
              Nat.mul_le_mul_left _ hle2
          _ = Nat.choose k (b' + 1) * (b' + 1) := by linarith
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    exact (ih (by omega)).trans hstep

/-- Binomial monotonicity on the lower half: for `a ≤ b` and `a + b ≤ k`, `C(k, a) ≤ C(k, b)`. -/
theorem choose_le_choose_of_le_of_add_le {k a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ k) :
    Nat.choose k a ≤ Nat.choose k b := by
  by_cases hb : b ≤ k / 2
  · exact choose_mono_half hab hb
  · have hsym : Nat.choose k b = Nat.choose k (k - b) :=
      (Nat.choose_symm (by omega)).symm
    rw [hsym]
    exact choose_mono_half (by omega) (by omega)

/-- **Lemma 24**: If `1 ≤ m ≤ k` and `A ⊆ {0, 1}^k` satisfies
`V(m, ⌊(m - 1) / 2⌋ - 2) ≤ |A| ≤ 2^{k - 1}`, then
`|Γ' A| ≥ C(m, ⌊(m - 1) / 2⌋ - 1)`. -/
theorem lemma24_boundary_lower {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    {A : Finset (BitString k)}
    (hlo : hammingBallVol m ((m - 1) / 2 - 2) ≤ A.card)
    (hhi : A.card ≤ 2 ^ (k - 1)) :
    Nat.choose m ((m - 1) / 2 - 1) ≤ (vertexBoundary A).card := by
  by_cases hm4 : m ≤ 4
  · have hidx : (m - 1) / 2 - 1 = 0 := by omega
    rw [hidx, Nat.choose_zero_right]
    have hpos : 0 < A.card := lt_of_lt_of_le (hammingBallVol_pos m _) hlo
    have hlt : A.card < 2 ^ k := by
      have hpow : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    exact one_le_card_vertexBoundary (Finset.card_pos.mp hpos) hlt
  · refine le_trans ?_ (harper_vertexBoundary A)
    set a := A.card
    set r₀ := (m - 1) / 2 - 2
    have hr₀_eq : r₀ + 1 = (m - 1) / 2 - 1 := by omega
    rw [← hr₀_eq]
    have ha_pos : 0 < a := lt_of_lt_of_le (hammingBallVol_pos m r₀) hlo
    have hpow_lt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    have ha_lt_pow : a < 2 ^ k := lt_of_le_of_lt hhi hpow_lt
    have hex_r : ∃ r : ℕ, hammingBallVol k r ≤ a ∧ a < hammingBallVol k (r + 1) := by
      have hex_gt : ∃ s : ℕ, a < hammingBallVol k s :=
        ⟨k, by rw [hammingBallVol_eq_two_pow le_rfl]; exact ha_lt_pow⟩
      let s := Nat.find hex_gt
      have hs_gt : a < hammingBallVol k s := Nat.find_spec hex_gt
      have hs_pos : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        rw [hs0, hammingBallVol_zero] at hs_gt
        omega
      refine ⟨s - 1, ?_, ?_⟩
      · have hprev := Nat.find_min hex_gt (show s - 1 < s by omega)
        omega
      · rwa [Nat.sub_add_cancel hs_pos]
    obtain ⟨r, hr_lo, hr_hi⟩ := hex_r
    have hlin := vertexBoundary_halesInitSeg_linear_bound hr_lo hr_hi
    set d := a - hammingBallVol k r
    have hC_pos : 0 < Nat.choose k (r + 1) := by
      rw [hammingBallVol_succ] at hr_hi
      omega
    by_cases hrr₀ : r + 1 ≤ r₀
    · have h1 : Nat.choose m (r₀ + 1) * hammingBallVol k r ≤
          Nat.choose k (r + 1) * hammingBallVol m r₀ := by
        have hm1 := choose_mul_vol_mono_radius (k := k) (j := r) (r := r₀) (by omega)
        have hm2 := choose_mul_vol_mono_dim (m := m) (k := k) (r := r₀) hmk
        have hpos := hammingBallVol_pos k r₀
        have hmul : Nat.choose m (r₀ + 1) * hammingBallVol k r * hammingBallVol k r₀ ≤
            Nat.choose k (r + 1) * hammingBallVol m r₀ * hammingBallVol k r₀ := by
          calc Nat.choose m (r₀ + 1) * hammingBallVol k r * hammingBallVol k r₀
              = (Nat.choose m (r₀ + 1) * hammingBallVol k r₀) * hammingBallVol k r := by ring
            _ ≤ (Nat.choose k (r₀ + 1) * hammingBallVol m r₀) * hammingBallVol k r :=
                Nat.mul_le_mul_right _ hm2
            _ = (Nat.choose k (r₀ + 1) * hammingBallVol k r) * hammingBallVol m r₀ := by ring
            _ ≤ (Nat.choose k (r + 1) * hammingBallVol k r₀) * hammingBallVol m r₀ :=
                Nat.mul_le_mul_right _ hm1
            _ = Nat.choose k (r + 1) * hammingBallVol m r₀ * hammingBallVol k r₀ := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
      have h2 : Nat.choose m (r₀ + 1) * hammingBallVol k (r + 1) ≤
          Nat.choose k (r + 2) * hammingBallVol m r₀ := by
        have hm1 := choose_mul_vol_mono_radius (k := k) (j := r + 1) (r := r₀) hrr₀
        have hm2 := choose_mul_vol_mono_dim (m := m) (k := k) (r := r₀) hmk
        have hpos := hammingBallVol_pos k r₀
        have hmul : Nat.choose m (r₀ + 1) * hammingBallVol k (r + 1) * hammingBallVol k r₀ ≤
            Nat.choose k (r + 2) * hammingBallVol m r₀ * hammingBallVol k r₀ := by
          calc Nat.choose m (r₀ + 1) * hammingBallVol k (r + 1) * hammingBallVol k r₀
              = (Nat.choose m (r₀ + 1) * hammingBallVol k r₀) * hammingBallVol k (r + 1) := by ring
            _ ≤ (Nat.choose k (r₀ + 1) * hammingBallVol m r₀) * hammingBallVol k (r + 1) :=
                Nat.mul_le_mul_right _ hm2
            _ = (Nat.choose k (r₀ + 1) * hammingBallVol k (r + 1)) * hammingBallVol m r₀ := by ring
            _ ≤ (Nat.choose k (r + 2) * hammingBallVol k r₀) * hammingBallVol m r₀ :=
                Nat.mul_le_mul_right _ hm1
            _ = Nat.choose k (r + 2) * hammingBallVol m r₀ * hammingBallVol k r₀ := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
      have hd_le : d ≤ Nat.choose k (r + 1) := by rw [hammingBallVol_succ] at hr_hi; omega
      have ha_eq : hammingBallVol k r + d = a := by omega
      have hmul_final : Nat.choose m (r₀ + 1) * (Nat.choose k (r + 1) * hammingBallVol m r₀) ≤
          (vertexBoundary (halesInitSeg k a)).card *
            (Nat.choose k (r + 1) * hammingBallVol m r₀) := by
        calc Nat.choose m (r₀ + 1) * (Nat.choose k (r + 1) * hammingBallVol m r₀)
            ≤ Nat.choose m (r₀ + 1) * (Nat.choose k (r + 1) * a) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlo)
          _ = Nat.choose m (r₀ + 1) * (Nat.choose k (r + 1) * (hammingBallVol k r + d)) := by
              rw [ha_eq]
          _ = (Nat.choose k (r + 1) - d) * (Nat.choose m (r₀ + 1) * hammingBallVol k r) +
                d * (Nat.choose m (r₀ + 1) * (hammingBallVol k r + Nat.choose k (r + 1))) := by
              zify [hd_le]; ring
          _ = (Nat.choose k (r + 1) - d) * (Nat.choose m (r₀ + 1) * hammingBallVol k r) +
                d * (Nat.choose m (r₀ + 1) * hammingBallVol k (r + 1)) := by
              rw [hammingBallVol_succ]
          _ ≤ (Nat.choose k (r + 1) - d) * (Nat.choose k (r + 1) * hammingBallVol m r₀) +
                d * (Nat.choose k (r + 2) * hammingBallVol m r₀) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
          _ = ((Nat.choose k (r + 1) - d) * Nat.choose k (r + 1) + d * Nat.choose k (r + 2)) *
                hammingBallVol m r₀ := by ring
          _ ≤ (vertexBoundary (halesInitSeg k a)).card * Nat.choose k (r + 1) *
                hammingBallVol m r₀ := Nat.mul_le_mul_right _ hlin
          _ = (vertexBoundary (halesInitSeg k a)).card *
                (Nat.choose k (r + 1) * hammingBallVol m r₀) := by ring
      exact Nat.le_of_mul_le_mul_right hmul_final (Nat.mul_pos hC_pos (hammingBallVol_pos m r₀))
    · have hr_ge : r₀ ≤ r := by omega
      have hd_le : d ≤ Nat.choose k (r + 1) := by rw [hammingBallVol_succ] at hr_hi; omega
      have hr_le_half : r ≤ k / 2 := by
        by_contra hgt
        rcases Nat.even_or_odd k with ⟨s, hk_eq⟩ | ⟨s, hk_eq⟩
        · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          have hk2 : k = 2 * (s' + 1) := by omega
          have hge_s : s' + 1 ≤ r := by omega
          have hvol_lt : 2 ^ (2 * s' + 1) < hammingBallVol k r := by
            rw [hk2]
            exact (two_pow_lt_hammingBallVol_even s').trans_le (hammingBallVol_mono hge_s)
          have hpow_eq : k - 1 = 2 * s' + 1 := by omega
          rw [hpow_eq] at hhi
          omega
        · have hge_s : s + 1 ≤ r := by omega
          have hvol_lt : 2 ^ (2 * s) < hammingBallVol k r := by
            rw [hk_eq]
            have h1 : 2 ^ (2 * s) < hammingBallVol (2 * s + 1) (s + 1) := by
              rw [hammingBallVol_succ, hammingBallVol_odd_half]
              have hC : 0 < Nat.choose (2 * s + 1) (s + 1) := Nat.choose_pos (by omega)
              omega
            exact h1.trans_le (hammingBallVol_mono hge_s)
          have hpow_eq : k - 1 = 2 * s := by omega
          rw [hpow_eq] at hhi
          omega
      have hC1_ge : Nat.choose m (r₀ + 1) ≤ Nat.choose k (r + 1) :=
        (Nat.choose_le_choose (r₀ + 1) hmk).trans
          (choose_le_choose_of_le_of_add_le (by omega) (by omega))
      by_cases hd0 : d = 0
      · simp only [d, hd0, Nat.sub_zero, zero_mul, add_zero] at hlin
        exact hC1_ge.trans (Nat.le_of_mul_le_mul_right hlin hC_pos)
      · have hr_le_strict : r + 2 ≤ k - (r₀ + 1) := by
          rcases Nat.even_or_odd k with ⟨s, hk_eq⟩ | ⟨s, hk_eq⟩
          · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            have hk2 : k = 2 * (s' + 1) := by omega
            have hr_lt_s : r < s' + 1 := by
              by_contra hge
              have hvol_lt : 2 ^ (2 * s' + 1) < hammingBallVol k r := by
                rw [hk2]
                exact (two_pow_lt_hammingBallVol_even s').trans_le
                  (hammingBallVol_mono (by omega))
              have hpow_eq : k - 1 = 2 * s' + 1 := by omega
              rw [hpow_eq] at hhi
              omega
            omega
          · have hr_lt_s : r < s := by
              by_contra hge
              have hle_v : 2 ^ (2 * s) ≤ hammingBallVol k r := by
                rw [hk_eq, ← hammingBallVol_odd_half s]
                exact hammingBallVol_mono (by omega)
              have hpow_eq : k - 1 = 2 * s := by omega
              rw [hpow_eq] at hhi
              omega
            omega
        have hC2_ge : Nat.choose m (r₀ + 1) ≤ Nat.choose k (r + 2) :=
          (Nat.choose_le_choose (r₀ + 1) hmk).trans
            (choose_le_choose_of_le_of_add_le (by omega) (by omega))
        have hmul : Nat.choose m (r₀ + 1) * Nat.choose k (r + 1) ≤
            (vertexBoundary (halesInitSeg k a)).card * Nat.choose k (r + 1) := by
          calc Nat.choose m (r₀ + 1) * Nat.choose k (r + 1)
              = (Nat.choose k (r + 1) - d) * Nat.choose m (r₀ + 1) +
                  d * Nat.choose m (r₀ + 1) := by zify [hd_le]; ring
            _ ≤ (Nat.choose k (r + 1) - d) * Nat.choose k (r + 1) +
                  d * Nat.choose k (r + 2) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hC1_ge) (Nat.mul_le_mul_left _ hC2_ge)
            _ ≤ (vertexBoundary (halesInitSeg k a)).card * Nat.choose k (r + 1) := hlin
        exact Nat.le_of_mul_le_mul_right hmul hC_pos

/-- Compiling witness showing that Lemma 24 requires `m ≤ k`: for `k = 4, m = 5`, the singleton
`A = {0} ⊆ {0, 1}^4` satisfies `V(5, 0) = 1 ≤ |A| ≤ 2^3`, yet `|Γ' A| = 4 < 5 = C(5, 1)`. -/
theorem lemma24_needs_m_le_k_counterexample :
    ∃ A : Finset (BitString 4),
      hammingBallVol 5 ((5 - 1) / 2 - 2) ≤ A.card ∧
      A.card ≤ 2 ^ (4 - 1) ∧
      (vertexBoundary A).card < Nat.choose 5 ((5 - 1) / 2 - 1) := by
  refine ⟨{(0 : BitString 4)}, ?_, ?_, ?_⟩ <;> decide

end Papers.lipics_icalp_2024_116
