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

import Mathlib.Tactic.Ring

/-!
# Modular Gap Lower Bound for Critical Pairs in `ℤ/pℤ`

This module formalizes Theorem 6 of Shengning Zhang's paper (`arXiv:2408.13755`) on the longest
gap length for critical pairs in `ZMod p` (`p` prime), together with a concrete counterexample
and direct refutations showing that the progression step must match the generator `d`, all proved
in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_13755.exists_counterexample_longestGapLength_lt_card`: concrete
  counterexample in `ZMod 11` (`A = B = {0, 1, 2, 3, 4}`, `d = 2`) where `(A, B)` is a critical
  pair with `#A + #B ≤ 11`, `5 ≤ #A`, `IsStandardSet A`, and `IsAddGenerator d`, yet
  `longestGapLength B d = 3 < #A`.
- `Papers.arxiv_2408_13755.not_forall_longestGapLength_ge_card_of_isCriticalPair`: direct
  refutation of the literal universal statement of Theorem 6 without the progression hypothesis.
- `Papers.arxiv_2408_13755.not_forall_longestGapLength_ge_card_of_isStandardSet`: sharper
  refutation showing that even assuming `IsStandardSet A` does not repair Theorem 6 without
  matching the progression step `d`.
- `Papers.arxiv_2408_13755.longestGapLength_ge_card_of_isCriticalPair`,
  `Papers.arxiv_2408_13755.exists_isGap_card_le_of_isCriticalPair`: for a critical pair
  `(A, B)` in `ZMod p` (`p` prime) with `#A + #B ≤ p`, `5 ≤ #A`, and `A` an arithmetic
  progression `{τ + i • d : 0 ≤ i < #A}` of nonzero step `d`, we have `#A ≤ longestGapLength B d`,
  witnessed by an explicit gap `[m, n]` of length at least `#A`.

## Source correspondence

- Section 5, Theorem 6 (`main.tex`, lines 363–416): formalized in repaired form by
  `longestGapLength_ge_card_of_isCriticalPair` and `exists_isGap_card_le_of_isCriticalPair`,
  with `exists_counterexample_longestGapLength_lt_card`,
  `not_forall_longestGapLength_ge_card_of_isCriticalPair`, and
  `not_forall_longestGapLength_ge_card_of_isStandardSet` witnessing the omitted progression-step
  hypothesis. See `README.md` (`## Formalization Notes`) for full discussion.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2408_13755

private lemma affine_inv_mul_sub_injective {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    (τ : ZMod p) : Function.Injective (fun x : ZMod p ↦ d⁻¹ * (x - τ)) := by
  intro x y hxy
  have hsub : x - τ = y - τ := mul_left_cancel₀ (inv_ne_zero hd) hxy
  exact sub_left_injective hsub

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

/-- Counterexample showing that for a critical pair `(A, B)` in `ZMod 11` with `#A + #B ≤ 11`,
`5 ≤ #A`, and `IsStandardSet A`, the longest gap in `B` with respect to an arbitrary additive
generator `d` can still be strictly smaller than `#A` when `A` is not an arithmetic progression
of step `d`. -/
theorem exists_counterexample_longestGapLength_lt_card :
    ∃ (A B : Finset (ZMod 11)) (d : ZMod 11),
      Nat.Prime 11 ∧ #A + #B ≤ 11 ∧ 5 ≤ #A ∧ IsCriticalPair A B ∧ IsStandardSet A ∧
        IsAddGenerator d ∧ longestGapLength B d = 3 ∧ longestGapLength B d < #A := by
  have hp11 : Nat.Prime 11 := by decide
  let A : Finset (ZMod 11) := {0, 1, 2, 3, 4}
  let B : Finset (ZMod 11) := {0, 1, 2, 3, 4}
  let d : ZMod 11 := 2
  have hcrit : IsCriticalPair A B := by
    rw [isCriticalPair_iff, Finset.restrictedAdd_def]
    dsimp only [A, B]
    decide
  have hstd : IsStandardSet A := by
    rw [isStandardSet_iff]
    refine ⟨by dsimp only [A]; decide, 0, 1, by decide, ?_⟩
    dsimp only [A]
    decide
  have hB_ne : B.Nonempty := by dsimp only [B]; decide
  have hB_lt : #B < 11 := by dsimp only [B]; decide
  have hd_ne : d ≠ 0 := by dsimp only [d]; decide
  have hd_gen : IsAddGenerator d := (@isAddGenerator_zmod_iff 11 ⟨hp11⟩ d).mpr hd_ne
  have hgap35 : IsGap B d 3 5 := by
    rw [isGap_iff]
    refine ⟨by decide, fun r hr ↦ ?_⟩
    simp only [Finset.mem_Icc] at hr
    dsimp only [B, d]
    rcases (by omega : r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl <;> decide
  have hge3 : 3 ≤ longestGapLength B d := by
    simpa [gapLength_apply] using
      @gapLength_le_longestGapLength 11 ⟨hp11⟩ B hB_ne d hd_ne 3 5 hgap35
  have hle3 : longestGapLength B d ≤ 3 := by
    obtain ⟨m, n, hgap, hlen⟩ :=
      @exists_isGap_gapLength_eq_longestGapLength 11 ⟨hp11⟩ B hB_ne hB_lt d hd_ne
    rw [← hlen, gapLength_apply]
    by_contra hlt
    have h4 : 4 ≤ n + 1 - m := by omega
    rcases isGap_iff.mp hgap with ⟨hmn, hnotMem⟩
    have hhit : ∀ r₀ ∈ Finset.range 11, ∃ k ∈ Finset.range 4,
        ((r₀ + k : ℕ) : ZMod 11) * d ∈ B := by
      dsimp only [B, d]; decide
    obtain ⟨k, hk_mem, hk_B⟩ := hhit (m % 11) (Finset.mem_range.mpr (Nat.mod_lt m (by decide)))
    have hk_lt4 : k < 4 := Finset.mem_range.mp hk_mem
    have hIcc : m + k ∈ Finset.Icc m n := by simp only [Finset.mem_Icc]; omega
    have hcast_mod : ((m + k : ℕ) : ZMod 11) = ((m % 11 + k : ℕ) : ZMod 11) := by
      have hdiv : m = 11 * (m / 11) + m % 11 := (Nat.div_add_mod m 11).symm
      nth_rw 1 [hdiv]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        ← Nat.cast_add]
    have hsmul : (m + k) • d = ((m % 11 + k : ℕ) : ZMod 11) * d := by
      rw [nsmul_eq_mul, hcast_mod]
    exact hnotMem (m + k) hIcc (hsmul.symm ▸ hk_B)
  have hlen_eq : longestGapLength B d = 3 := le_antisymm hle3 hge3
  exact ⟨A, B, d, hp11, by dsimp only [A, B]; decide, by dsimp only [A]; decide, hcrit, hstd,
    hd_gen, hlen_eq, by rw [hlen_eq]; dsimp only [A]; decide⟩

/-- Direct refutation of the literal universal statement of Theorem 6 without assuming that `A`
is an arithmetic progression of step `d`. -/
theorem not_forall_longestGapLength_ge_card_of_isCriticalPair :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (d : ZMod p),
      A.Nonempty → B.Nonempty → #A + #B ≤ p → 5 ≤ #A →
        IsCriticalPair A B → IsAddGenerator d → #A ≤ longestGapLength B d := by
  intro hforall
  obtain ⟨A, B, d, hp11, hp_le, hA5, hcrit, _, hd_gen, _, hlt⟩ :=
    exists_counterexample_longestGapLength_lt_card
  have hle := @hforall 11 ⟨hp11⟩ A B d hcrit.nonempty_left hcrit.nonempty_right hp_le hA5 hcrit
    hd_gen
  omega

/-- Sharper refutation showing that even assuming `IsStandardSet A` does not repair Theorem 6
without requiring `A` to have progression step `d`. -/
theorem not_forall_longestGapLength_ge_card_of_isStandardSet :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (d : ZMod p),
      A.Nonempty → B.Nonempty → #A + #B ≤ p → 5 ≤ #A →
        IsCriticalPair A B → IsStandardSet A → IsAddGenerator d →
          #A ≤ longestGapLength B d := by
  intro hforall
  obtain ⟨A, B, d, hp11, hp_le, hA5, hcrit, hstd, hd_gen, _, hlt⟩ :=
    exists_counterexample_longestGapLength_lt_card
  have hle := @hforall 11 ⟨hp11⟩ A B d hcrit.nonempty_left hcrit.nonempty_right hp_le hA5 hcrit
    hstd hd_gen
  omega

private lemma three_distinct_of_three_le_card {S : Finset ℕ} (hS : 3 ≤ #S) :
    ∃ i₁ i₂ i₃ : ℕ, i₁ ∈ S ∧ i₂ ∈ S ∧ i₃ ∈ S ∧ i₁ < i₂ ∧ i₂ < i₃ := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i₁ := S.min' hS_ne
  have hi₁ : i₁ ∈ S := Finset.min'_mem S hS_ne
  let S₁ := S.erase i₁
  have hS₁_card : 2 ≤ #S₁ := by rw [Finset.card_erase_of_mem hi₁]; omega
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let i₂ := S₁.min' hS₁_ne
  have hi₂_mem : i₂ ∈ S₁ := Finset.min'_mem S₁ hS₁_ne
  have hi₂ : i₂ ∈ S := Finset.mem_of_mem_erase hi₂_mem
  have hi₁₂ : i₁ < i₂ :=
    lt_of_le_of_ne (Finset.min'_le S i₂ hi₂) (Finset.ne_of_mem_erase hi₂_mem).symm
  let S₂ := S₁.erase i₂
  have hS₂_card : 1 ≤ #S₂ := by rw [Finset.card_erase_of_mem hi₂_mem]; omega
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let i₃ := S₂.min' hS₂_ne
  have hi₃_mem : i₃ ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
  have hi₃₁ : i₃ ∈ S₁ := Finset.mem_of_mem_erase hi₃_mem
  have hi₃ : i₃ ∈ S := Finset.mem_of_mem_erase hi₃₁
  have hi₂₃ : i₂ < i₃ :=
    lt_of_le_of_ne (Finset.min'_le S₁ i₃ hi₃₁) (Finset.ne_of_mem_erase hi₃_mem).symm
  exact ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, hi₁₂, hi₂₃⟩

/-- For a critical pair `(A, B)` in `ZMod p` (`p` prime) with `#A + #B ≤ p` and `5 ≤ #A`, if `A`
is an arithmetic progression of step `d` (`IsAddGenerator d`), then `longestGapLength B d` is at
least `#A`. -/
theorem longestGapLength_ge_card_of_isCriticalPair {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hp : #A + #B ≤ p) (hA : 5 ≤ #A)
    (hcrit : IsCriticalPair A B) {d : ZMod p} (hd : IsAddGenerator d)
    (hA_ap : ∃ τ : ZMod p, A = (Finset.range #A).image (fun i : ℕ ↦ τ + i • d)) :
    #A ≤ longestGapLength B d := by
  have hd_ne : d ≠ 0 := isAddGenerator_zmod_iff.mp hd
  rcases hA_ap with ⟨τ, hA_eq⟩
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
  have hp5 : 5 ≤ p := le_trans hA (le_trans (Nat.le_add_right m n) hp)
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_five_le_prime hp5
  have hn2 : 2 ≤ n := hcrit.two_le_card_right
  have hm_pos : 0 < m := lt_of_lt_of_le (by decide : 0 < 5) hA
  have hm_lt_p : m < p := by omega
  have hB'_ne : B'.Nonempty := hcrit'.nonempty_right
  rw [← hgap_eq]
  by_contra hlt
  have hlt' : longestGapLength B' 1 < m := Nat.lt_of_not_le hlt
  have hsum_univ : ∀ z : ZMod p, z ∈ A' + B' := by
    intro z
    let a : ℕ := z.val + p - (m - 1)
    let b : ℕ := z.val + p
    have hab : a ≤ b := by omega
    have hlen_m : gapLength a b = m := by rw [gapLength_apply]; omega
    have hex_r : ∃ r ∈ Finset.Icc a b, (r : ZMod p) ∈ B' := by
      by_contra! hno
      have hgap : IsGap B' 1 a b := isGap_iff.mpr ⟨hab, fun r hr ↦ by
        simpa only [nsmul_eq_mul, mul_one] using hno r hr⟩
      have hle := gapLength_le_longestGapLength hB'_ne one_ne_zero hgap
      omega
    rcases hex_r with ⟨r, hr, hr_mem⟩
    simp only [Finset.mem_Icc] at hr
    let j : ℕ := z.val + p - r
    have hj_lt : j < m := by omega
    have hj_mem : (j : ZMod p) ∈ A' := by
      rw [hA'_eq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩
    have hjr : (j : ZMod p) + (r : ZMod p) = z := by
      have hsum_nat : j + r = z.val + p := by omega
      rw [← Nat.cast_add, hsum_nat, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
        add_zero]
    exact hjr ▸ Finset.add_mem_add hj_mem hr_mem
  let S : Finset ℕ :=
    (Finset.range m).filter (fun i : ℕ ↦ 2 * (i : ZMod p) ∉ A'.restrictedAdd B')
  have hS_subset :
      Finset.univ \ A'.restrictedAdd B' ⊆ S.image (fun i : ℕ ↦ 2 * (i : ZMod p)) := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
    rcases Finset.mem_add.mp (hsum_univ z) with ⟨x, hx, y, hy, rfl⟩
    have hxy : x = y := by
      by_contra hne
      exact hz (Finset.mem_restrictedAdd.mpr ⟨x, hx, y, hy, hne, rfl⟩)
    subst hxy
    rw [hA'_eq] at hx
    rcases Finset.mem_image.mp hx with ⟨j, hj_lt, rfl⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_lt, ?_⟩, two_mul _⟩
    rwa [two_mul]
  have hcard_S : 3 ≤ #S := by
    have hdiff_card : #(Finset.univ \ A'.restrictedAdd B') = p - #(A'.restrictedAdd B') := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (ZMod p))
        (A'.restrictedAdd B')
      rw [Finset.univ_inter, Finset.card_univ, ZMod.card p] at h
      omega
    have hcrit_card : #(A'.restrictedAdd B') = m + n - 3 := by
      rw [hcrit'.card_restrictedAdd_eq_nat, hm_card, hn_card]
    have hle_img := Finset.card_le_card hS_subset
    have himg_le : #(S.image (fun i : ℕ ↦ 2 * (i : ZMod p))) ≤ #S := Finset.card_image_le
    omega
  have hS_mem : ∀ i ∈ S, (i : ZMod p) ∈ B' := by
    intro i hi
    have hi_not : 2 * (i : ZMod p) ∉ A'.restrictedAdd B' := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_add.mp (hsum_univ (2 * (i : ZMod p))) with ⟨x, hx, y, hy, hxy_sum⟩
    have hxy : x = y := by
      by_contra hne
      exact hi_not (Finset.mem_restrictedAdd.mpr ⟨x, hx, y, hy, hne, hxy_sum⟩)
    subst hxy
    have h2x : 2 * x = 2 * (i : ZMod p) := by simpa only [two_mul] using hxy_sum
    have hx_eq : x = (i : ZMod p) := mul_left_cancel₀ h2_ne h2x
    exact hx_eq ▸ hy
  have hS_avoid : ∀ i ∈ S, ∀ k < m, k ≠ i → ((2 * i - k : ℤ) : ZMod p) ∉ B' := by
    intro i hi k hk_lt hki hb_mem
    have hi_lt : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi_not : 2 * (i : ZMod p) ∉ A'.restrictedAdd B' := (Finset.mem_filter.mp hi).2
    have hk_A' : (k : ZMod p) ∈ A' := by
      rw [hA'_eq]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩
    have hsum_2i : (k : ZMod p) + ((2 * i - k : ℤ) : ZMod p) = 2 * (i : ZMod p) := by
      push_cast; ring
    have heq_kb : (k : ZMod p) = ((2 * i - k : ℤ) : ZMod p) := by
      by_contra hne
      exact hi_not (Finset.mem_restrictedAdd.mpr ⟨_, hk_A', _, hb_mem, hne, hsum_2i⟩)
    have h2k : 2 * (k : ZMod p) = 2 * (i : ZMod p) := by
      calc
        2 * (k : ZMod p) = (k : ZMod p) + (k : ZMod p) := two_mul _
        _ = (k : ZMod p) + ((2 * i - k : ℤ) : ZMod p) := by nth_rw 2 [heq_kb]
        _ = 2 * (i : ZMod p) := hsum_2i
    have hki_cast : (k : ZMod p) = (i : ZMod p) := mul_left_cancel₀ h2_ne h2k
    exact hki (natCast_zmod_injOn_range_of_lt (Nat.le_of_lt hm_lt_p)
      (Finset.mem_range.mpr hk_lt) (Finset.mem_range.mpr hi_lt) hki_cast)
  obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, hi₁₂, hi₂₃⟩ := three_distinct_of_three_le_card hcard_S
  have hi₃_lt : i₃ < m := Finset.mem_range.mp (Finset.mem_filter.mp hi₃).1
  have hm_le : m ≤ 2 * i₂ - i₁ := by
    by_contra hlt_k
    let k : ℕ := 2 * i₂ - i₁
    have hk_lt : k < m := by omega
    have hk_ne : k ≠ i₂ := by omega
    have hcast_i₁ : ((2 * i₂ - k : ℤ) : ZMod p) = (i₁ : ZMod p) := by
      have hk_int : (2 * i₂ - k : ℤ) = (i₁ : ℤ) := by omega
      rw [hk_int, Int.cast_natCast]
    exact hS_avoid i₂ hi₂ k hk_lt hk_ne (hcast_i₁.symm ▸ hS_mem i₁ hi₁)
  have hi₃_gt : 2 * i₂ < i₃ := by
    by_contra hle_i₃
    let k' : ℕ := 2 * i₂ - i₃
    have hk'_lt : k' < m := by omega
    have hk'_ne : k' ≠ i₂ := by omega
    have hcast_i₃ : ((2 * i₂ - k' : ℤ) : ZMod p) = (i₃ : ZMod p) := by
      have hk'_int : (2 * i₂ - k' : ℤ) = (i₃ : ℤ) := by omega
      rw [hk'_int, Int.cast_natCast]
    exact hS_avoid i₂ hi₂ k' hk'_lt hk'_ne (hcast_i₃.symm ▸ hS_mem i₃ hi₃)
  omega

/-- Explicit gap witness form of Theorem 6: under the hypotheses of
`longestGapLength_ge_card_of_isCriticalPair`, there exists an actual gap `[m, n]` in `B` with
respect to `d` of length `gapLength m n ≥ #A`. -/
theorem exists_isGap_card_le_of_isCriticalPair {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hp : #A + #B ≤ p) (hA : 5 ≤ #A)
    (hcrit : IsCriticalPair A B) {d : ZMod p} (hd : IsAddGenerator d)
    (hA_ap : ∃ τ : ZMod p, A = (Finset.range #A).image (fun i : ℕ ↦ τ + i • d)) :
    ∃ m n : ℕ, IsGap B d m n ∧ #A ≤ gapLength m n := by
  have hd_ne : d ≠ 0 := isAddGenerator_zmod_iff.mp hd
  have hB_lt : #B < p := by omega
  exact (le_longestGapLength_iff_exists_isGap hcrit.nonempty_right hB_lt hd_ne #A).mp
    (longestGapLength_ge_card_of_isCriticalPair hp hA hcrit hd hA_ap)

end Papers.arxiv_2408_13755
