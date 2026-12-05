module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengning Zhang, "On the Elementary Proof
   of the Inverse Erd\H{o}s-Heilbronn Problem", arXiv:2408.13755,
   https://arxiv.org/abs/2408.13755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13755.Defs

import Papers.arxiv_2408_13755.ModPrimeGap
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring

/-!
# Standard Pairs from Critical Pairs and Standard Sets in `ℤ/pℤ`

This module formalizes Theorem 7 of Shengning Zhang's paper (`arXiv:2408.13755`), showing that
if `(A, B)` is a critical pair in `ZMod p` (`p` prime) with `#A + #B ≤ p`, `5 ≤ #A`, and
`IsStandardSet A`, then `IsStandardPair A B`, together with a concrete modular-wraparound witness
in `ZMod 13`, all proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_13755.isStandardPair_of_isCriticalPair_of_isStandardSet`: if `(A, B)` is
  a critical pair in `ZMod p` (`p` prime) with `#A + #B ≤ p`, `5 ≤ #A`, and `IsStandardSet A`,
  then `IsStandardPair A B`.
- `Papers.arxiv_2408_13755.exists_isCriticalPair_isStandardPair_wraparound_zmod13`: concrete
  non-degenerate witness in `ZMod 13` (`A = B = {2, 5, 8, 11, 1}`, `d = 3`) satisfying all
  hypotheses and conclusions with genuine modular wraparound (`11 + 11 = 22 ≥ 13`).

## Source correspondence

- Section 5, Theorem 7 (`main.tex`, lines 419–452): formalized by
  `isStandardPair_of_isCriticalPair_of_isStandardSet`, illustrated in the modular-wraparound
  regime by `exists_isCriticalPair_isStandardPair_wraparound_zmod13`.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2408_13755

private lemma affine_inv_mul_sub_injective {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    (τ : ZMod p) : Function.Injective (fun x : ZMod p ↦ d⁻¹ * (x - τ)) := by
  intro x y hxy
  exact sub_left_injective (mul_left_cancel₀ (inv_ne_zero hd) hxy)

private lemma affine_inv_mul_sub_image_ap {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {d τ : ZMod p} (hd : d ≠ 0)
    (hA : A = (Finset.range #A).image (fun i : ℕ ↦ τ + i • d)) :
    A.image (fun x ↦ d⁻¹ * (x - τ)) = (Finset.range #A).image (Nat.cast : ℕ → ZMod p) := by
  nth_rw 1 [hA]
  rw [Finset.image_image]
  congr 1
  ext i
  simp only [Function.comp_apply, nsmul_eq_mul]
  calc
    d⁻¹ * (τ + (i : ZMod p) * d - τ) = d⁻¹ * (d * (i : ZMod p)) := by ring
    _ = (i : ZMod p) := inv_mul_cancel_left₀ hd (i : ZMod p)

private lemma two_ne_zero_of_five_le_prime {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  have hp_gt2 : 2 < p := lt_of_lt_of_le (by decide : 2 < 5) hp5
  intro hzero
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (not_le_of_gt hp_gt2)

private lemma natCast_zmod_injOn_range_of_lt {p m : ℕ} (hmp : m ≤ p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range m : Set ℕ) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hmp),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hmp)] at hval
  exact hval

private lemma add_natCast_zmod_injOn_range_of_lt {p n : ℕ} (b₀ : ZMod p) (hnp : n ≤ p) :
    Set.InjOn (fun t : ℕ ↦ b₀ + (t : ZMod p)) (Finset.range n : Set ℕ) :=
  fun _ hi _ hj hij ↦ natCast_zmod_injOn_range_of_lt hnp hi hj (add_left_cancel hij)

/-- If `(A, B)` is a critical pair in `ZMod p` (`p` prime) with `#A + #B ≤ p`, `5 ≤ #A`, and
`IsStandardSet A`, then `IsStandardPair A B`. -/
theorem isStandardPair_of_isCriticalPair_of_isStandardSet {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hp : #A + #B ≤ p) (hA : 5 ≤ #A)
    (hcrit : IsCriticalPair A B) (hstd : IsStandardSet A) :
    IsStandardPair A B := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨_, τ, d, hd_ne, hA_eq⟩ := isStandardSet_iff.mp hstd
  have hd_gen : IsAddGenerator d := isAddGenerator_zmod_iff.mpr hd_ne
  have hgap_ge_orig : #A ≤ longestGapLength B d :=
    longestGapLength_ge_card_of_isCriticalPair hp hA hcrit hd_gen ⟨τ, hA_eq⟩
  let m : ℕ := #A
  let n : ℕ := #B
  let f : ZMod p → ZMod p := fun x ↦ d⁻¹ * (x - τ)
  have hf_inj : Function.Injective f := affine_inv_mul_sub_injective hd_ne τ
  let A' : Finset (ZMod p) := A.image f
  let B' : Finset (ZMod p) := B.image f
  have hA'_eq : A' = (Finset.range m).image (Nat.cast : ℕ → ZMod p) :=
    affine_inv_mul_sub_image_ap hd_ne hA_eq
  have hm_card : #A' = m := Finset.card_image_of_injective A hf_inj
  have hn_card : #B' = n := Finset.card_image_of_injective B hf_inj
  have hcrit' : IsCriticalPair A' B' :=
    (isCriticalPair_zmod_image_mul_sub_iff (inv_ne_zero hd_ne) τ).mpr hcrit
  have hgap_eq : longestGapLength B' 1 = longestGapLength B d :=
    longestGapLength_image_inv_mul_sub B hd_ne τ
  let L : ℕ := longestGapLength B' 1
  have hm_le_L : m ≤ L := by rw [← hgap_eq] at hgap_ge_orig; exact hgap_ge_orig
  have hp5 : 5 ≤ p := le_trans hA (le_trans (Nat.le_add_right m n) hp)
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_five_le_prime hp5
  have hn2 : 2 ≤ n := hcrit.two_le_card_right
  have hm_lt_p : m < p := by omega
  have hn_lt_p : n < p := by omega
  have hA'_ne : A'.Nonempty := hcrit'.nonempty_left
  have hB'_ne : B'.Nonempty := hcrit'.nonempty_right
  obtain ⟨u, v, huv_gap, huv_len⟩ :=
    exists_isGap_gapLength_eq_longestGapLength hB'_ne (by omega : #B' < p) one_ne_zero
  let u₀ : ℕ := u + p
  let v₀ : ℕ := v + p
  have hgap : IsGap B' 1 u₀ v₀ := (isGap_add_period B' 1 u v).mpr huv_gap
  have hL_len : gapLength u₀ v₀ = L := by
    rw [gapLength_apply, show v₀ + 1 - u₀ = v + 1 - u by omega, ← gapLength_apply u v]
    exact huv_len
  have hu₀_le_v₀ : u₀ ≤ v₀ := (isGap_iff.mp hgap).1
  have hu₀_pos : 1 ≤ u₀ := by omega
  have hL_apply : L = v₀ + 1 - u₀ := by rw [← hL_len, gapLength_apply]
  have hL_le_sub : L ≤ p - n := by
    rw [← hL_len, ← hn_card]
    exact gapLength_le_sub_card_of_isGap hB'_ne one_ne_zero hgap
  let bstar : ZMod p := ((u₀ - 1 : ℕ) : ZMod p)
  let b₀ : ZMod p := ((v₀ + 1 : ℕ) : ZMod p)
  have hbstar_mem : bstar ∈ B' := by
    by_contra hnot
    have hgap1 : IsGap B' 1 (u₀ - 1) v₀ := isGap_iff.mpr ⟨by omega, fun r hr ↦ by
      simp only [Finset.mem_Icc] at hr
      rcases eq_or_lt_of_le hr.1 with rfl | hlt_r
      · simpa only [nsmul_eq_mul, mul_one] using hnot
      · exact (isGap_iff.mp hgap).2 r (Finset.mem_Icc.mpr ⟨by omega, hr.2⟩)⟩
    have hle := gapLength_le_longestGapLength hB'_ne one_ne_zero hgap1
    rw [gapLength_apply] at hle; omega
  have hb₀_mem : b₀ ∈ B' := by
    by_contra hnot
    have hgap1 : IsGap B' 1 u₀ (v₀ + 1) := isGap_iff.mpr ⟨by omega, fun r hr ↦ by
      simp only [Finset.mem_Icc] at hr
      rcases eq_or_lt_of_le hr.2 with rfl | hlt_r
      · simpa only [nsmul_eq_mul, mul_one] using hnot
      · exact (isGap_iff.mp hgap).2 r (Finset.mem_Icc.mpr ⟨hr.1, by omega⟩)⟩
    have hle := gapLength_le_longestGapLength hB'_ne one_ne_zero hgap1
    rw [gapLength_apply] at hle; omega
  have havoid : ∀ i : ℕ, 1 ≤ i → i ≤ L → bstar + (i : ZMod p) ∉ B' := by
    intro i hi1 hiL
    have heq : bstar + (i : ZMod p) = ((u₀ - 1 + i : ℕ) : ZMod p) := by rw [Nat.cast_add]
    have hnot := (isGap_iff.mp hgap).2 (u₀ - 1 + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simpa only [nsmul_eq_mul, mul_one, ← heq] using hnot
  have hA'_nat : ∀ i < m, (i : ZMod p) ∈ A' := fun i hi ↦ by
    rw [hA'_eq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have h0_A' : (0 : ZMod p) ∈ A' := by simpa using hA'_nat 0 (by omega)
  have h1_A' : (1 : ZMod p) ∈ A' := by simpa using hA'_nat 1 (by omega)
  have h2_A' : (2 : ZMod p) ∈ A' := by simpa using hA'_nat 2 (by omega)
  let S₁ : Finset (ZMod p) := A'.restrictedAdd {bstar}
  let S₂ : Finset (ZMod p) := ({0} : Finset (ZMod p)).restrictedAdd B'
  have hS₁_sub : S₁ ⊆ A'.restrictedAdd B' :=
    Finset.restrictedAdd_mono Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hbstar_mem)
  have hS₂_sub : S₂ ⊆ A'.restrictedAdd B' :=
    Finset.restrictedAdd_mono (Finset.singleton_subset_iff.mpr h0_A') Finset.Subset.rfl
  have hinter_sub : S₁ ∩ S₂ ⊆ {bstar} := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_restrictedAdd.mp hx2 with ⟨a₀, ha₀, b, hb, _, rfl⟩
    rw [Finset.mem_singleton] at ha₀; subst ha₀; rw [zero_add] at hx1 ⊢
    rcases Finset.mem_restrictedAdd.mp hx1 with ⟨a, ha, b', hb', _, hab⟩
    rw [Finset.mem_singleton] at hb'; subst hb'; rw [hA'_eq] at ha
    rcases Finset.mem_image.mp ha with ⟨i, hi_lt, rfl⟩
    have hi_lt' : i < m := Finset.mem_range.mp hi_lt
    have hi0 : i = 0 := by
      by_contra hne0
      exact havoid i (Nat.pos_of_ne_zero hne0) (by omega) (by rw [add_comm, hab]; exact hb)
    subst hi0
    rw [Finset.mem_singleton, ← hab, Nat.cast_zero, zero_add]
  have hS₁_ge : m - 1 ≤ #S₁ := by
    rw [← hm_card, card_restrictedAdd_singleton_right]; exact Finset.pred_card_le_card_erase
  have hS₂_ge : n - 1 ≤ #S₂ := by
    rw [← hn_card, card_restrictedAdd_singleton_left]; exact Finset.pred_card_le_card_erase
  have hunion_le : #(S₁ ∪ S₂) ≤ m + n - 3 := by
    have hcard_le := Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
    rwa [hcrit'.card_restrictedAdd_eq_nat, hm_card, hn_card] at hcard_le
  have hinter_le : #(S₁ ∩ S₂) ≤ 1 :=
    (Finset.card_le_card hinter_sub).trans_eq (Finset.card_singleton bstar)
  have hcard_union_inter := Finset.card_union_add_card_inter S₁ S₂
  have hS₁_eq : #S₁ = m - 1 := by omega
  have hS₂_eq : #S₂ = n - 1 := by omega
  have hinter_eq : #(S₁ ∩ S₂) = 1 := by omega
  have hunion_eq_card : #(S₁ ∪ S₂) = m + n - 3 := by omega
  have hunion_eq : S₁ ∪ S₂ = A'.restrictedAdd B' := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset hS₁_sub hS₂_sub) ?_
    rw [hcrit'.card_restrictedAdd_eq_nat, hm_card, hn_card, hunion_eq_card]
  have hbstar_inter : bstar ∈ S₁ ∩ S₂ := by
    by_contra hnot
    have h0 : #(S₁ ∩ S₂) = 0 := Finset.card_eq_zero.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
        hnot ((Finset.mem_singleton.mp (hinter_sub hy)) ▸ hy)
    omega
  have hbstar_ne_zero : bstar ≠ 0 := by
    rcases Finset.mem_restrictedAdd.mp (Finset.mem_inter.mp hbstar_inter).2 with
      ⟨a₀, ha₀, _, _, hne, hsum⟩
    rw [Finset.mem_singleton] at ha₀; subst ha₀; rw [zero_add] at hsum
    exact hsum ▸ hne.symm
  have h0_B' : (0 : ZMod p) ∈ B' := by
    by_contra hnot
    rw [card_restrictedAdd_singleton_left_of_notMem hnot, hn_card] at hS₂_eq; omega
  have hstep_gen : ∀ w ∈ B', w ≠ 1 → w ≠ bstar → w + 1 ∈ B' := by
    intro w hw hw1 hwb
    have hmem : 1 + w ∈ A'.restrictedAdd B' :=
      Finset.mem_restrictedAdd.mpr ⟨1, h1_A', w, hw, hw1.symm, rfl⟩
    rw [← hunion_eq, Finset.mem_union] at hmem
    rcases hmem with hS1 | hS2
    · rcases Finset.mem_restrictedAdd.mp hS1 with ⟨a, ha, b, hb, _, hab_sum⟩
      rw [Finset.mem_singleton] at hb; subst hb; rw [hA'_eq] at ha
      rcases Finset.mem_image.mp ha with ⟨i, hi_lt, rfl⟩
      have hi_lt' : i < m := Finset.mem_range.mp hi_lt
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
      · rw [Nat.cast_zero, zero_add] at hab_sum; rw [add_comm, ← hab_sum]; exact hbstar_mem
      · rw [Nat.cast_one] at hab_sum; exact absurd (add_left_cancel hab_sum.symm) hwb
      · have hbad : bstar + ((i - 1 : ℕ) : ZMod p) = w := by
          have hi_cast : (i : ZMod p) = ((i - 1 : ℕ) : ZMod p) + 1 := by
            have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel (by omega : 1 ≤ i))
            simpa [Nat.cast_one] using h.symm
          rw [hi_cast] at hab_sum
          exact add_right_cancel (b := (1 : ZMod p)) <| by rw [add_comm w 1, ← hab_sum]; ring
        exact absurd (hbad ▸ hw) (havoid (i - 1) (by omega) (by omega))
    · rcases Finset.mem_restrictedAdd.mp hS2 with ⟨a₀, ha₀, b, hb, _, hab⟩
      rw [Finset.mem_singleton] at ha₀; subst ha₀; rw [zero_add] at hab; rwa [add_comm, ← hab]
  have h1_B' : (1 : ZMod p) ∈ B' := by
    simpa only [zero_add] using hstep_gen 0 h0_B' zero_ne_one hbstar_ne_zero.symm
  have h2_B' : (2 : ZMod p) ∈ B' := by
    have hmem : (2 : ZMod p) ∈ A'.restrictedAdd B' :=
      Finset.mem_restrictedAdd.mpr ⟨2, h2_A', 0, h0_B', h2_ne, add_zero 2⟩
    rw [← hunion_eq, Finset.mem_union] at hmem
    rcases hmem with hS1 | hS2
    · rcases Finset.mem_restrictedAdd.mp hS1 with ⟨a, ha, b, hb, hab_ne, hab_sum⟩
      rw [Finset.mem_singleton] at hb; subst hb; rw [hA'_eq] at ha
      rcases Finset.mem_image.mp ha with ⟨i, hi_lt, rfl⟩
      have hi_lt' : i < m := Finset.mem_range.mp hi_lt
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
      · rw [Nat.cast_zero, zero_add] at hab_sum; exact hab_sum ▸ hbstar_mem
      · rw [Nat.cast_one] at hab_sum hab_ne
        exact absurd (add_left_cancel (a := (1 : ZMod p)) <| by
          calc 1 + 1 = (2 : ZMod p) := by ring
            _ = 1 + bstar := hab_sum.symm) hab_ne
      · have hbad : bstar + ((i - 1 : ℕ) : ZMod p) = 1 := by
          have hi_cast : (i : ZMod p) = ((i - 1 : ℕ) : ZMod p) + 1 := by
            have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel (by omega : 1 ≤ i))
            simpa [Nat.cast_one] using h.symm
          rw [hi_cast] at hab_sum
          exact add_right_cancel (b := (1 : ZMod p)) <| by
            rw [show (1 + 1 : ZMod p) = 2 by ring, ← hab_sum]; ring
        exact absurd (hbad ▸ h1_B') (havoid (i - 1) (by omega) (by omega))
    · rcases Finset.mem_restrictedAdd.mp hS2 with ⟨a₀, ha₀, b, hb, _, hab⟩
      rw [Finset.mem_singleton] at ha₀; subst ha₀; rw [zero_add] at hab; exact hab ▸ hb
  have hstep : ∀ w ∈ B', w ≠ bstar → w + 1 ∈ B' := by
    intro w hw hwb
    by_cases hw1 : w = 1
    · subst hw1; simpa only [one_add_one_eq_two] using h2_B'
    · exact hstep_gen w hw hw1 hwb
  have hprog_mem : ∀ t < n, b₀ + (t : ZMod p) ∈ B' := by
    intro t
    induction t with
    | zero => intro _; simpa only [Nat.cast_zero, add_zero] using hb₀_mem
    | succ t ih =>
      intro ht
      have hw_mem : b₀ + (t : ZMod p) ∈ B' := ih (by omega)
      have hw_ne : b₀ + (t : ZMod p) ≠ bstar := fun heq ↦ by
        have hzero : ((L + 1 + t : ℕ) : ZMod p) = 0 := by
          apply add_left_cancel (a := ((u₀ - 1 : ℕ) : ZMod p))
          rw [← Nat.cast_add, add_zero, show u₀ - 1 + (L + 1 + t) = v₀ + 1 + t by omega,
            Nat.cast_add]
          exact heq
        have hdvd : p ∣ L + 1 + t := (ZMod.natCast_eq_zero_iff (L + 1 + t) p).mp hzero
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt (by omega : L + 1 + t < p))
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hstep _ hw_mem hw_ne
  have hB'_eq : B' = (Finset.range n).image (fun t : ℕ ↦ b₀ + (t : ZMod p)) := by
    let P : Finset (ZMod p) := (Finset.range n).image (fun t : ℕ ↦ b₀ + (t : ZMod p))
    have hP_sub : P ⊆ B' := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact hprog_mem t (Finset.mem_range.mp ht)
    have hP_card : #P = #B' := by
      rw [hn_card, Finset.card_image_of_injOn (add_natCast_zmod_injOn_range_of_lt b₀
        (Nat.le_of_lt hn_lt_p)), Finset.card_range]
    exact (Finset.eq_of_subset_of_card_le hP_sub (le_of_eq hP_card.symm)).symm
  let E₁ : Finset (ZMod p) := if b₀ = 0 then {0} else ∅
  let E₂ : Finset (ZMod p) :=
    if ((m - 1 : ℕ) : ZMod p) = b₀ + ((n - 1 : ℕ) : ZMod p) then
      {2 * ((m - 1 : ℕ) : ZMod p)}
    else ∅
  have hdiff_sub : (A' + B') \ A'.restrictedAdd B' ⊆ E₁ ∪ E₂ := by
    intro z hz
    simp only [Finset.mem_sdiff] at hz
    rcases hz with ⟨hz_add, hz_not⟩
    rcases Finset.mem_add.mp hz_add with ⟨a, ha, b, hb, rfl⟩
    rw [hA'_eq] at ha; rw [hB'_eq] at hb
    rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
    have hs_lt : s < m := Finset.mem_range.mp hs
    have ht_lt : t < n := Finset.mem_range.mp ht
    have heq_st : (s : ZMod p) = b₀ + (t : ZMod p) := by
      by_contra hne
      exact hz_not
        (Finset.mem_restrictedAdd.mpr ⟨_, hA'_nat s hs_lt, _, hprog_mem t ht_lt, hne, rfl⟩)
    have hnot_left : ¬ (0 < s ∧ t + 1 < n) := by
      rintro ⟨hs0, htn⟩
      let a' : ZMod p := ((s - 1 : ℕ) : ZMod p)
      let b' : ZMod p := b₀ + ((t + 1 : ℕ) : ZMod p)
      have ha'_eq : a' = (s : ZMod p) - 1 := eq_sub_of_add_eq <| by
        have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel hs0)
        simpa [a', Nat.cast_one] using h
      have hb'_eq : b' = b₀ + (t : ZMod p) + 1 := by
        simp only [b', Nat.cast_add, Nat.cast_one, add_assoc]
      have hne_ab' : a' ≠ b' := fun heq' ↦ h2_ne <| by
        rw [ha'_eq, hb'_eq, ← heq_st] at heq'
        calc (2 : ZMod p) = ((s : ZMod p) + 1) - ((s : ZMod p) - 1) := by ring
          _ = 0 := by rw [← heq', sub_self]
      exact hz_not (Finset.mem_restrictedAdd.mpr ⟨a', hA'_nat (s - 1) (by omega),
        b', hprog_mem (t + 1) htn, hne_ab', by rw [ha'_eq, hb'_eq]; ring⟩)
    have hnot_right : ¬ (s + 1 < m ∧ 0 < t) := by
      rintro ⟨hsm, ht0⟩
      let a' : ZMod p := ((s + 1 : ℕ) : ZMod p)
      let b' : ZMod p := b₀ + ((t - 1 : ℕ) : ZMod p)
      have ha'_eq : a' = (s : ZMod p) + 1 := by simp only [a', Nat.cast_add, Nat.cast_one]
      have hb'_eq : b' = b₀ + (t : ZMod p) - 1 := eq_sub_of_add_eq <| by
        have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel ht0)
        have ht1 : ((t - 1 : ℕ) : ZMod p) + 1 = (t : ZMod p) := by simpa [Nat.cast_one] using h
        rw [show b' = b₀ + ((t - 1 : ℕ) : ZMod p) from rfl, add_assoc, ht1]
      have hne_ab' : a' ≠ b' := fun heq' ↦ h2_ne <| by
        rw [ha'_eq, hb'_eq, ← heq_st] at heq'
        calc (2 : ZMod p) = ((s : ZMod p) + 1) - ((s : ZMod p) - 1) := by ring
          _ = 0 := by rw [heq', sub_self]
      exact hz_not (Finset.mem_restrictedAdd.mpr ⟨a', hA'_nat (s + 1) hsm,
        b', hprog_mem (t - 1) (by omega), hne_ab', by rw [ha'_eq, hb'_eq]; ring⟩)
    have hcase1 : s = 0 ∨ t = n - 1 := by omega
    have hcase2 : s = m - 1 ∨ t = 0 := by omega
    rcases hcase1 with rfl | rfl
    · rcases hcase2 with h0m | rfl
      · exfalso; omega
      · have hb₀_zero : b₀ = 0 := by
          simpa only [Nat.cast_zero, add_zero] using heq_st.symm
        refine Finset.mem_union_left E₂ ?_
        simp only [E₁, ite_eq_left_iff.mpr (fun h ↦ absurd hb₀_zero h), Finset.mem_singleton]
        rw [Nat.cast_zero, hb₀_zero, add_zero, add_zero]
    · rcases hcase2 with rfl | hn0
      · refine Finset.mem_union_right E₁ ?_
        simp only [E₂, ite_eq_left_iff.mpr (fun h ↦ absurd heq_st h), Finset.mem_singleton]
        rw [← heq_st, two_mul]
      · exfalso; omega
  have hcd := ZMod.cauchy_davenport hp_prime hA'_ne hB'_ne
  rw [hm_card, hn_card] at hcd
  have hadd_card : m + n - 1 ≤ #(A' + B') := le_trans (le_min (by omega) (le_refl _)) hcd
  have hdiff_card : 2 ≤ #((A' + B') \ A'.restrictedAdd B') := by
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card (Finset.restrictedAdd_subset_add A' B')
    rw [hcrit'.card_restrictedAdd_eq_nat, hm_card, hn_card] at hcard_sdiff; omega
  have hE_ge2 : 2 ≤ #(E₁ ∪ E₂) := le_trans hdiff_card (Finset.card_le_card hdiff_sub)
  have hE₁_le : #E₁ ≤ 1 := by dsimp [E₁]; split_ifs <;> simp
  have hE₂_le : #E₂ ≤ 1 := by dsimp [E₂]; split_ifs <;> simp
  have hE₁_eq1 : #E₁ = 1 := by have := Finset.card_union_le E₁ E₂; omega
  have hE₂_eq1 : #E₂ = 1 := by have := Finset.card_union_le E₁ E₂; omega
  have hb₀_zero : b₀ = 0 := by
    by_contra hne
    simp only [E₁, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Finset.card_empty] at hE₁_eq1
    omega
  have htop_eq : ((m - 1 : ℕ) : ZMod p) = b₀ + ((n - 1 : ℕ) : ZMod p) := by
    by_contra hne
    simp only [E₂, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Finset.card_empty] at hE₂_eq1
    omega
  rw [hb₀_zero, zero_add] at htop_eq
  have hmn_sub : m - 1 = n - 1 := by
    have hval := congrArg ZMod.val htop_eq
    rwa [ZMod.val_natCast_of_lt (by omega : m - 1 < p),
      ZMod.val_natCast_of_lt (by omega : n - 1 < p)] at hval
  have hmn : m = n := by omega
  have hB'_eq_A' : B' = A' := by
    rw [hB'_eq, hA'_eq, hmn]; congr 1; ext t; rw [hb₀_zero, zero_add]
  have hAB : A = B := by
    ext x
    have hx : f x ∈ A' ↔ f x ∈ B' := by rw [hB'_eq_A']
    simp only [A', B', Finset.mem_image] at hx
    exact ⟨fun h ↦ by rcases hx.mp ⟨x, h, rfl⟩ with ⟨y, hy, hyx⟩; rwa [← hf_inj hyx],
      fun h ↦ by rcases hx.mpr ⟨x, h, rfl⟩ with ⟨y, hy, hyx⟩; rwa [← hf_inj hyx]⟩
  exact isStandardPair_iff.mpr ⟨hstd, hAB⟩

/-- Concrete non-degenerate modular-wraparound witness in `ZMod 13` (`A = B = {2, 5, 8, 11, 1}`,
`d = 3`) satisfying all critical-pair, standard-set, and longest-gap properties outside the
no-wraparound regime (`11 + 11 = 22 ≥ 13`). -/
theorem exists_isCriticalPair_isStandardPair_wraparound_zmod13 :
    ∃ (A B : Finset (ZMod 13)) (d : ZMod 13)
      (hA : (A.image ZMod.val).Nonempty) (hB : (B.image ZMod.val).Nonempty),
      Nat.Prime 13 ∧ A = {2, 5, 8, 11, 1} ∧ B = {2, 5, 8, 11, 1} ∧ d = 3 ∧
        #A = 5 ∧ #A + #B ≤ 13 ∧ IsCriticalPair A B ∧ IsStandardSet A ∧
        IsAddGenerator d ∧ longestGapLength B d = 8 ∧ IsStandardPair A B ∧
        (A.image ZMod.val).max' hA + (B.image ZMod.val).max' hB = 22 ∧
        13 ≤ (A.image ZMod.val).max' hA + (B.image ZMod.val).max' hB := by
  have hp13 : Nat.Prime 13 := by decide
  let A : Finset (ZMod 13) := {2, 5, 8, 11, 1}
  let B : Finset (ZMod 13) := {2, 5, 8, 11, 1}
  let d : ZMod 13 := 3
  have hA_val : (A.image ZMod.val).Nonempty := by dsimp only [A]; decide
  have hB_val : (B.image ZMod.val).Nonempty := by dsimp only [B]; decide
  have hcrit : IsCriticalPair A B := by
    rw [isCriticalPair_iff, Finset.restrictedAdd_def]; dsimp only [A, B]; decide
  have hstd : IsStandardSet A := by
    rw [isStandardSet_iff]
    refine ⟨by dsimp only [A]; decide, 2, d, by dsimp only [d]; decide, ?_⟩
    dsimp only [A, d]; decide
  have hB_ne : B.Nonempty := by dsimp only [B]; decide
  have hB_lt : #B < 13 := by dsimp only [B]; decide
  have hd_ne : d ≠ 0 := by dsimp only [d]; decide
  have hd_gen : IsAddGenerator d := (@isAddGenerator_zmod_iff 13 ⟨hp13⟩ d).mpr hd_ne
  have hgap1017 : IsGap B d 10 17 := by
    rw [isGap_iff]
    refine ⟨by decide, fun r hr ↦ ?_⟩
    simp only [Finset.mem_Icc] at hr
    dsimp only [B, d]
    rcases (by omega : r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨
      r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hge8 : 8 ≤ longestGapLength B d := by
    simpa [gapLength_apply] using
      @gapLength_le_longestGapLength 13 ⟨hp13⟩ B hB_ne d hd_ne 10 17 hgap1017
  have hle8 : longestGapLength B d ≤ 8 := by
    obtain ⟨m, n, hgap, hlen⟩ :=
      @exists_isGap_gapLength_eq_longestGapLength 13 ⟨hp13⟩ B hB_ne hB_lt d hd_ne
    rw [← hlen]
    exact (@gapLength_le_sub_card_of_isGap 13 ⟨hp13⟩ B hB_ne d hd_ne m n hgap).trans
      (by dsimp only [B]; decide)
  have hlen_eq : longestGapLength B d = 8 := le_antisymm hle8 hge8
  have hpair : IsStandardPair A B := isStandardPair_iff.mpr ⟨hstd, rfl⟩
  have hmax_eq : (A.image ZMod.val).max' hA_val + (B.image ZMod.val).max' hB_val = 22 := by
    have hclosed :
        (({2, 5, 8, 11, 1} : Finset (ZMod 13)).image ZMod.val).max' (by decide) +
          (({2, 5, 8, 11, 1} : Finset (ZMod 13)).image ZMod.val).max' (by decide) = 22 := by
      decide
    exact hclosed
  exact ⟨A, B, d, hA_val, hB_val, hp13, rfl, rfl, rfl, by dsimp only [A]; decide,
    by dsimp only [A, B]; decide, hcrit, hstd, hd_gen, hlen_eq, hpair, hmax_eq, by omega⟩

end Papers.arxiv_2408_13755
