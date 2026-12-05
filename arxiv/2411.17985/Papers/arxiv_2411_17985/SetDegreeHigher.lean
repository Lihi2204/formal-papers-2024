module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "$d$-Degree
   Erd\H{o}s-Ko-Rado theorem for finite vector spaces", arXiv:2411.17985 (v1),
   https://arxiv.org/abs/2411.17985v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17985.SetDegreeEstimates
public import PaperLib.Combinatorics.SetFamily.Wilson

/-!
# Huang–Zhang `d ≥ 2` Set Degree Erdős–Ko–Rado Theorem

Unconditional formalization in Lean under standard Lean axioms of the Huang–Zhang `d ≥ 2` set degree
Erdős–Ko–Rado upper bound recalled in `main.tex`
(`arXiv:2411.17985v1`, `\ref{dd2}`).

## Main declarations

- `Papers.arxiv_2411_17985.huangZhang_set_deg_le`

## Source correspondence

From `main.tex` (`arXiv:2411.17985v1`):
- `\ref{dd2}` (lines 91–96): `huangZhang_set_deg_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17985

open Finset
open scoped RealInnerProductSpace

/-- **Huang–Zhang `d ≥ 2` Set EKR Upper Bound**: for `2 ≤ d < k` and `2 * k + 2 * d - 3 ≤ |α|`,
any `k`-sized intersecting family `ℱ` on `α` satisfies
`ℱ.minDegreeAt d ≤ C(n - d - 1, k - d - 1)`. -/
theorem huangZhang_set_deg_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hkn : 2 * k + 2 * d - 3 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.minDegreeAt d ≤ (Fintype.card α - d - 1).choose (k - d - 1) := by
  by_contra! hlt
  set n := Fintype.card α; set M := (n - d - 1).choose (k - d - 1)
  set B := (n - 1).choose (k - 1); set N := n.choose k
  have hk2 : 2 * k + 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - d - 1 ≤ n - d - 1)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - d)
  have hkd_pos : (0 : ℝ) < ((k - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - d)
  have hnkC_pos : (0 : ℝ) < ((n - k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - k)
  have hkdC_pos : (0 : ℝ) < (k.choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ k)
  have hndC_pos : (0 : ℝ) < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ n)
  have hnddC_pos : (0 : ℝ) < ((n - d).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ n - d)
  have hndkdC_pos : (0 : ℝ) < ((n - d).choose (k - d) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - d ≤ n - d)
  obtain ⟨h, hh⟩ : ∃ h : Johnson.Space α k, h = Johnson.sliceIndicator k ℱ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Johnson.Space α k, p = fun i ↦ Johnson.harmonicProj k i h := ⟨_, rfl⟩
  have hp_apply : ∀ i, p i = Johnson.harmonicProj k i h := fun i ↦ congrFun hp i
  obtain ⟨u, hu⟩ : ∃ u : Johnson.Space α d, u = Johnson.inclOp d k h := ⟨_, rfl⟩
  let c : ℝ := ((k - d : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * (((n - k).choose k : ℕ) : ℝ)
  let a : ℕ → ℝ := fun i ↦ c + (-1 : ℝ) ^ i * (((n - k - i).choose (k - i) : ℕ) : ℝ)
  let b : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i * (((k - i).choose (d - i) : ℕ) : ℝ) *
    (((n - d - i).choose (d - i) : ℕ) : ℝ) * (((n - d - i).choose (k - d) : ℕ) : ℝ)
  let f : ℝ := 2 * ((k.choose d : ℕ) : ℝ) * (((n - d).choose d : ℕ) : ℝ) * (M : ℝ)
  let g : ℝ := ((n.choose d : ℕ) : ℝ) * (((n - d).choose d : ℕ) : ℝ) * (M : ℝ) ^ 2
  have hc_pos : 0 < c := by dsimp only [c]; exact mul_pos (div_pos hkd_pos hnk_pos) hnkC_pos
  have hquad : ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (((n - k - i).choose (k - i) : ℕ) : ℝ) *
      ‖p i‖ ^ 2 = 0 := by
    have h0 := Johnson.inner_sliceIndicator_kneserOp_eq_zero (k := k) hint
    rw [← hh, Johnson.inner_kneserOp_eq_sum_harmonicProj (by omega) (by omega) h] at h0
    rw [hp]; exact h0
  have hnorm : ∑ i ∈ range (k + 1), ‖p i‖ ^ 2 = (#ℱ : ℝ) := by
    rw [hp, ← Johnson.norm_sq_eq_sum_harmonicProj, hh, Johnson.norm_sq_sliceIndicator hsz]
  have hp0 : ‖p 0‖ ^ 2 = (#ℱ : ℝ) ^ 2 / (N : ℝ) := by
    rw [hp, Johnson.norm_sq_harmonicProj_zero (by omega) h, hh, Johnson.sum_sliceIndicator hsz]
  have ha_nonneg : ∀ i ∈ Ico (d + 1) (k + 1), 0 ≤ a i := fun i hi ↦ by
    rcases Nat.even_or_odd i with hev | hod
    · dsimp only [a]; rw [hev.neg_one_pow, one_mul]
      linarith only [hc_pos, (Nat.cast_nonneg ((n - k - i).choose (k - i)) : (0 : ℝ) ≤ _)]
    · have hl200 := hz_choose_l200 hdk hk2 (mem_Ico.mp hi).1 (Nat.lt_succ_iff.mp (mem_Ico.mp hi).2)
      dsimp only [a]; rw [hod.neg_one_pow, neg_one_mul]; linarith only [hl200.1, hl200.2]
  have hl1 : ∑ i ∈ range (d + 1), a i * ‖p i‖ ^ 2 ≤ c * (#ℱ : ℝ) := by
    have hsum_all : ∑ i ∈ range (k + 1), a i * ‖p i‖ ^ 2 = c * (#ℱ : ℝ) := by
      have hsp : ∑ i ∈ range (k + 1), a i * ‖p i‖ ^ 2 =
          c * (∑ i ∈ range (k + 1), ‖p i‖ ^ 2) + ∑ i ∈ range (k + 1),
            (-1 : ℝ) ^ i * (((n - k - i).choose (k - i) : ℕ) : ℝ) * ‖p i‖ ^ 2 := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp only [a]; ring
      rw [hsp, hnorm, hquad, add_zero]
    rw [← sum_range_add_sum_Ico (fun i ↦ a i * ‖p i‖ ^ 2) (by omega : d + 1 ≤ k + 1)] at hsum_all
    have htail : 0 ≤ ∑ i ∈ Ico (d + 1) (k + 1), a i * ‖p i‖ ^ 2 :=
      sum_nonneg fun i hi ↦ mul_nonneg (ha_nonneg i hi) (sq_nonneg _)
    linarith only [hsum_all, htail]
  have hl2 : 0 < ∑ i ∈ range (d + 1), b i * ‖p i‖ ^ 2 - f * (#ℱ : ℝ) + g := by
    have hu_gt : ∀ S : Johnson.Slice α d, (M : ℝ) + 1 ≤ u S := fun S ↦ by
      rw [hu, hh, Johnson.inclOp_sliceIndicator_apply hsz S]
      exact_mod_cast Nat.succ_le_of_lt (hlt.trans_le (Finset.minDegreeAt_le_card_starAt ℱ S.2))
    obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (s := (Finset.univ : Finset α))
      (by rw [card_univ]; omega : d ≤ #(Finset.univ : Finset α))
    obtain ⟨T₀, hT₀_sub, hT₀⟩ := exists_subset_card_eq (s := Finset.univ \ S₀)
      (by rw [card_sdiff_of_subset (subset_univ S₀), card_univ, hS₀]; omega :
        d ≤ #(Finset.univ \ S₀))
    have hST : Disjoint S₀ T₀ :=
      disjoint_left.mpr fun x hxS hxT ↦ (mem_sdiff.mp (hT₀_sub hxT)).2 hxS
    let S₀' : Johnson.Slice α d := ⟨S₀, hS₀⟩; let T₀' : Johnson.Slice α d := ⟨T₀, hT₀⟩
    have hterm_ge : (1 : ℝ) ≤
        if Disjoint S₀'.1 T₀'.1 then (u S₀' - (M : ℝ)) * (u T₀' - (M : ℝ)) else 0 := by
      rw [ite_eq_left hST]; nlinarith only [hu_gt S₀', hu_gt T₀']
    have hrow_nonneg : ∀ S T : Johnson.Slice α d,
        (0 : ℝ) ≤ if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0 :=
      fun S T ↦ by
        by_cases hd' : Disjoint S.1 T.1
        · rw [ite_eq_left hd']
          exact mul_nonneg (by linarith only [hu_gt S]) (by linarith only [hu_gt T])
        · rw [ite_eq_right hd']
    have hsum_pos : 0 < ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
        if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0 := by
      have h1 : (1 : ℝ) ≤ ∑ T : Johnson.Slice α d,
          if Disjoint S₀'.1 T.1 then (u S₀' - (M : ℝ)) * (u T - (M : ℝ)) else 0 :=
        hterm_ge.trans (single_le_sum (fun T _ ↦ hrow_nonneg S₀' T) (mem_univ T₀'))
      have h2 : (1 : ℝ) ≤ ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
          if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0 :=
        h1.trans (single_le_sum (fun S _ ↦ sum_nonneg fun T _ ↦ hrow_nonneg S T) (mem_univ S₀'))
      linarith only [h2]
    have hdisj_eq : ⟪u, Johnson.disjOp d d u⟫ = ∑ i ∈ range (d + 1), b i * ‖p i‖ ^ 2 := by
      rw [hu, hz_inner_disjOp_inclOp_eq h hdk (by omega)]
      exact sum_congr rfl fun i _ ↦ by dsimp only [b]; rw [hp_apply i]
    have hexp := hz_johnson_disj_quad_expand (d := d) hsz M
    dsimp only at hexp; rw [← hh, ← hu, hdisj_eq] at hexp
    rw [hexp] at hsum_pos
    have hrewrite : ∑ i ∈ range (d + 1), b i * ‖p i‖ ^ 2 -
        2 * (((Fintype.card α - d).choose d : ℕ) : ℝ) * (M : ℝ) *
          ((k.choose d : ℕ) : ℝ) * (#ℱ : ℝ) +
        ((Fintype.card α).choose d : ℝ) * (((Fintype.card α - d).choose d : ℕ) : ℝ) * (M : ℝ) ^ 2 =
        ∑ i ∈ range (d + 1), b i * ‖p i‖ ^ 2 - f * (#ℱ : ℝ) + g := by dsimp only [f, g, n]; ring
    linarith only [hsum_pos, hrewrite]
  have ha1_eq : -a 1 = (d : ℝ) / ((n - k : ℕ) : ℝ) * ((n - k).choose k : ℝ) := by
    have habs := hz_choose_pred_mul_cast (by omega : 1 ≤ n - k) (by omega : 1 ≤ k)
    have hkd_sub : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := by rw [Nat.cast_sub (by omega : d ≤ k)]
    dsimp only [a, c]; simp only [pow_one, neg_mul, one_mul]; rw [hkd_sub]
    field_simp [hnk_pos.ne']; linarith only [habs]
  have ha1_neg : a 1 < 0 := by
    have hpos : 0 < -a 1 := by rw [ha1_eq]; positivity
    linarith only [hpos]
  have hb1_neg : b 1 < 0 := by
    dsimp only [b]; simp only [pow_one, neg_mul, one_mul]
    have h1 : 0 < ((k - 1).choose (d - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ k - 1)
    have h2 : 0 < ((n - d - 1).choose (d - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ n - d - 1)
    have h3 : 0 < ((n - d - 1).choose (k - d) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - d ≤ n - d - 1)
    have hprod : 0 < ((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
        ((n - d - 1).choose (k - d) : ℝ) := mul_pos (mul_pos h1 h2) h3
    linarith only [hprod]
  have hneg_a1 : 0 < -a 1 := by linarith only [ha1_neg]
  have hneg_b1 : 0 < -b 1 := by linarith only [hb1_neg]
  have hc4 : ∀ i ∈ Ico 2 (d + 1), b i ≤ a i * b 1 / a 1 := fun i hi ↦ by
    have hi2 : 2 ≤ i := (mem_Ico.mp hi).1
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_Ico.mp hi).2
    let alpha : ℕ → ℝ := fun j ↦ (hzFall (k - 1) (j - 1) : ℝ) / (hzFall (n - k - 1) (j - 1) : ℝ)
    let beta : ℕ → ℝ := fun j ↦ (hzFall (d - 1) (j - 1) : ℝ) / (hzFall (n - d - 1) (j - 1) : ℝ)
    have hai_ratio : a i / (-a 1) =
        ((k - d : ℕ) : ℝ) / (d : ℝ) + (-1 : ℝ) ^ i * ((k : ℝ) / (d : ℝ)) * alpha i := by
      have htop := hz_choose_sub_top_ratio_eq_fall (n := n) (k := k) (i := i)
        (by omega : 1 ≤ i) (by omega : i ≤ k) (by dsimp only [n] at hk2; omega)
      have h1 : c / (-a 1) = ((k - d : ℕ) : ℝ) / (d : ℝ) := by
        rw [ha1_eq]; dsimp only [c]; field_simp [hnk_pos.ne', hnkC_pos.ne', hdpos.ne']
      have h2 :
          (((n - k - i).choose (k - i) : ℕ) : ℝ) / (-a 1) = ((k : ℝ) / (d : ℝ)) * alpha i := by
        have h' : (((n - k - i).choose (k - i) : ℕ) : ℝ) =
            ((k : ℝ) / ((n - k : ℕ) : ℝ)) * alpha i * ((n - k).choose k : ℝ) := by
          rw [← htop]; field_simp [hnkC_pos.ne']
        rw [h', ha1_eq]; field_simp [hnk_pos.ne', hnkC_pos.ne', hdpos.ne']
      calc a i / (-a 1) = c / (-a 1) + (-1 : ℝ) ^ i *
              ((((n - k - i).choose (k - i) : ℕ) : ℝ) / (-a 1)) := by dsimp only [a]; ring
        _ = ((k - d : ℕ) : ℝ) / (d : ℝ) + (-1 : ℝ) ^ i * ((k : ℝ) / (d : ℝ)) * alpha i := by
            rw [h1, h2]; ring
    have hbi_ratio : b i / (-b 1) = (-1 : ℝ) ^ i * (beta i ^ 2 / alpha i) := by
      have hr1 := hz_choose_sub_ratio_eq_fall (by omega : 1 ≤ i) (by omega : i ≤ d)
        (by omega : d ≤ k)
      have hr2 := hz_choose_sub_ratio_eq_fall (by omega : 1 ≤ i) (by omega : i ≤ d)
        (by omega : d ≤ n - d)
      have hr3 := hz_choose_sub_fixed_ratio_eq_fall (by omega : 1 ≤ i) hid hdk
        (by omega : k + d ≤ n)
      have hb1_val : -b 1 = ((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
          ((n - d - 1).choose (k - d) : ℝ) := by
        dsimp only [b]; simp only [pow_one, neg_mul, one_mul, neg_neg]
      have hdiv : b i / (-b 1) = (-1 : ℝ) ^ i *
          (((k - i).choose (d - i) : ℝ) / ((k - 1).choose (d - 1) : ℝ)) *
          (((n - d - i).choose (d - i) : ℝ) / ((n - d - 1).choose (d - 1) : ℝ)) *
          (((n - d - i).choose (k - d) : ℝ) / ((n - d - 1).choose (k - d) : ℝ)) := by
        dsimp only [b]; rw [hb1_val]; field_simp
      rw [hdiv, hr1, hr2, hr3]
      have hfk_ne : (hzFall (k - 1) (i - 1) : ℝ) ≠ 0 := by
        exact_mod_cast (hzFall_pos (by omega : i - 1 ≤ k - 1)).ne'
      have hfnk_ne : (hzFall (n - k - 1) (i - 1) : ℝ) ≠ 0 := by
        exact_mod_cast (hzFall_pos (by omega : i - 1 ≤ n - k - 1)).ne'
      have hfnd_ne : (hzFall (n - d - 1) (i - 1) : ℝ) ≠ 0 := by
        exact_mod_cast (hzFall_pos (by omega : i - 1 ≤ n - d - 1)).ne'
      dsimp only [alpha, beta]; field_simp [hfk_ne, hfnk_ne, hfnd_ne]
    have hcmp : b i / (-b 1) ≤ a i / (-a 1) := by
      rw [hbi_ratio, hai_ratio]
      have ha_pos : 0 < alpha i := div_pos
        (by exact_mod_cast hzFall_pos (by omega : i - 1 ≤ k - 1))
        (by exact_mod_cast hzFall_pos (by omega : i - 1 ≤ n - k - 1))
      rcases Nat.even_or_odd i with hev | hod
      · rw [hev.neg_one_pow, one_mul, one_mul]
        have hb_pos : 0 < beta i := div_pos
          (by exact_mod_cast hzFall_pos (by omega : i - 1 ≤ d - 1))
          (by exact_mod_cast hzFall_pos (by omega : i - 1 ≤ n - d - 1))
        have hb_lt : beta i < alpha i := by
          dsimp only [alpha, beta]
          rw [div_lt_div_iff₀ (by exact_mod_cast hzFall_pos (by omega : i - 1 ≤ n - d - 1))
            (by exact_mod_cast hzFall_pos (by omega : i - 1 ≤ n - k - 1))]
          exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt
            (hzFall_lt_hzFall (by omega : 1 ≤ i - 1) (by omega) (by omega : d - 1 < k - 1))
            (hzFall_lt_hzFall (by omega : 1 ≤ i - 1) (by omega)
              (by omega : n - k - 1 < n - d - 1))
        have hsq : beta i ^ 2 / alpha i ≤ alpha i := by
          rw [div_le_iff₀ ha_pos]; nlinarith only [hb_pos, hb_lt]
        have hdk_le : (d : ℝ) * (beta i ^ 2 / alpha i) ≤ (k : ℝ) * alpha i :=
          mul_le_mul (by exact_mod_cast hdk.le) hsq (div_nonneg (sq_nonneg _) ha_pos.le) hkpos.le
        rw [← sub_nonneg, show ((k - d : ℕ) : ℝ) / (d : ℝ) + (k : ℝ) / (d : ℝ) * alpha i -
            beta i ^ 2 / alpha i = (((k - d : ℕ) : ℝ) + ((k : ℝ) * alpha i -
              (d : ℝ) * (beta i ^ 2 / alpha i))) / (d : ℝ) by field_simp [hdpos.ne']; ring]
        exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hdk_le)) hdpos.le
      · rw [hod.neg_one_pow, neg_one_mul, neg_one_mul]
        have hi3 : 3 ≤ i := by
          rcases eq_or_lt_of_le hi2 with rfl | hlt
          · exact absurd (by decide : Even 2) (Nat.not_even_iff_odd.mpr hod)
          · exact hlt
        have hc3 := (hz_c3_ineq hi3 hid hdk hkn).le
        have hkd_sub : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := by
          rw [Nat.cast_sub (by omega : d ≤ k)]
        rw [← sub_nonneg, show ((k - d : ℕ) : ℝ) / (d : ℝ) + -((k : ℝ) / (d : ℝ)) * alpha i -
            -(beta i ^ 2 / alpha i) = (((k : ℝ) - (d : ℝ)) - ((k : ℝ) * alpha i -
              (d : ℝ) * (beta i ^ 2 / alpha i))) / (d : ℝ) by
          rw [hkd_sub]; field_simp [hdpos.ne', ha_pos.ne']; ring]
        exact div_nonneg (sub_nonneg.mpr hc3) hdpos.le
    have hmul := mul_le_mul_of_nonneg_right hcmp hneg_b1.le
    rw [div_mul_cancel₀ _ hneg_b1.ne'] at hmul
    rw [show a i * b 1 / a 1 = a i / (-a 1) * (-b 1) by field_simp [ha1_neg.ne']]
    exact hmul
  have hcomb_pos : 0 < (b 0 - a 0 * b 1 / a 1) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) -
      (f - c * b 1 / a 1) * (#ℱ : ℝ) + g := by
    have hsub : 0 < ∑ i ∈ range (d + 1), (b i - a i * b 1 / a 1) * ‖p i‖ ^ 2 -
        (f - c * b 1 / a 1) * (#ℱ : ℝ) + g := by
      have hlin : ∑ i ∈ range (d + 1), (a i * b 1 / a 1) * ‖p i‖ ^ 2 ≤
          (c * b 1 / a 1) * (#ℱ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hl1 (div_pos_of_neg_of_neg hb1_neg ha1_neg).le
        rw [sum_mul] at hmul
        calc ∑ i ∈ range (d + 1), (a i * b 1 / a 1) * ‖p i‖ ^ 2
            = ∑ i ∈ range (d + 1), a i * ‖p i‖ ^ 2 * (b 1 / a 1) :=
              sum_congr rfl fun _ _ ↦ by ring
          _ ≤ c * (#ℱ : ℝ) * (b 1 / a 1) := hmul
          _ = (c * b 1 / a 1) * (#ℱ : ℝ) := by ring
      have hsplit_s : ∑ i ∈ range (d + 1), (b i - a i * b 1 / a 1) * ‖p i‖ ^ 2 =
          ∑ i ∈ range (d + 1), b i * ‖p i‖ ^ 2 -
            ∑ i ∈ range (d + 1), (a i * b 1 / a 1) * ‖p i‖ ^ 2 := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      linarith only [hl2, hlin, hsplit_s]
    have hsplit_r : ∑ i ∈ range (d + 1), (b i - a i * b 1 / a 1) * ‖p i‖ ^ 2 =
        (b 0 - a 0 * b 1 / a 1) * ‖p 0‖ ^ 2 + (b 1 - a 1 * b 1 / a 1) * ‖p 1‖ ^ 2 +
          ∑ i ∈ Ico 2 (d + 1), (b i - a i * b 1 / a 1) * ‖p i‖ ^ 2 := by
      rw [← sum_range_add_sum_Ico (fun i ↦ (b i - a i * b 1 / a 1) * ‖p i‖ ^ 2)
        (by omega : 2 ≤ d + 1), sum_range_succ, sum_range_one]
    have h1_zero : (b 1 - a 1 * b 1 / a 1) * ‖p 1‖ ^ 2 = 0 := by
      rw [show a 1 * b 1 / a 1 = b 1 by rw [mul_div_cancel_left₀ _ ha1_neg.ne], sub_self, zero_mul]
    have htail_le : ∑ i ∈ Ico 2 (d + 1), (b i - a i * b 1 / a 1) * ‖p i‖ ^ 2 ≤ 0 :=
      sum_nonpos fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc4 i hi)) (sq_nonneg _)
    rw [hsplit_r, hp0, h1_zero, add_zero] at hsub
    linarith only [hsub, htail_le]
  have hk_id := hz_choose_pred_mul_cast (by omega : 1 ≤ k) (by omega : 1 ≤ d)
  have hnd_id := hz_choose_pred_mul_cast (by omega : 1 ≤ n - d) (by omega : 1 ≤ d)
  have hnkd_id := hz_choose_pred_mul_sub_cast (by omega : 1 ≤ n - d) (by omega : k - d ≤ n - d)
  have hM_id := hz_choose_succ_right_cast (by omega : 1 ≤ k - d) (by omega : k - d ≤ n - d)
  rw [show n - d - (k - d) = n - k by omega] at hnkd_id hM_id
  have hb1v : -b 1 = ((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
      ((n - d - 1).choose (k - d) : ℝ) := by
    dsimp only [b]; simp only [pow_one, neg_mul, one_mul, neg_neg]
  have hb0v : b 0 = (k.choose d : ℝ) * ((n - d).choose d : ℝ) * ((n - d).choose (k - d) : ℝ) := by
    dsimp only [b]; simp only [pow_zero, Nat.sub_zero, one_mul]
  have hnk_sub_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega : k ≤ n)]
  have hnd_sub_eq : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := by rw [Nat.cast_sub (by omega : d ≤ n)]
  have hkd_sub_eq : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := by rw [Nat.cast_sub (by omega : d ≤ k)]
  have hb0_pos : 0 < b 0 := by rw [hb0v]; positivity
  have hc1_eq : b 0 - a 0 * b 1 / a 1 =
      ((n : ℝ) * ((k - d : ℕ) : ℝ) / ((k : ℝ) * ((n - d : ℕ) : ℝ))) * b 0 := by
    have ha0_eq : a 0 / (-a 1) = ((n - d : ℕ) : ℝ) / (d : ℝ) := by
      have ha0_v : a 0 = ((n - d : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * ((n - k).choose k : ℝ) := by
        dsimp only [a, c]; simp only [pow_zero, Nat.sub_zero, one_mul]
        have h1 : (((k - d : ℕ) : ℝ) + ((n - k : ℕ) : ℝ)) = ((n - d : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (k - d) + (n - k) = n - d)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        field_simp [hnk_pos.ne']; exact h1
      rw [ha0_v, ha1_eq]; field_simp [hnk_pos.ne', hnkC_pos.ne', hdpos.ne']
    have hb1_ratio : (-b 1) / b 0 =
        ((d : ℝ) ^ 2 * ((n - k : ℕ) : ℝ)) / ((k : ℝ) * ((n - d : ℕ) : ℝ) ^ 2) := by
      rw [hb1v, hb0v, div_eq_div_iff (by positivity) (by positivity)]
      calc ((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
            ((n - d - 1).choose (k - d) : ℝ) * ((k : ℝ) * ((n - d : ℕ) : ℝ) ^ 2)
          = (((k - 1).choose (d - 1) : ℝ) * (k : ℝ)) *
              (((n - d - 1).choose (d - 1) : ℝ) * ((n - d : ℕ) : ℝ)) *
              (((n - d - 1).choose (k - d) : ℝ) * ((n - d : ℕ) : ℝ)) := by ring
        _ = ((d : ℝ) * (k.choose d : ℝ)) * ((d : ℝ) * ((n - d).choose d : ℝ)) *
              (((n - d).choose (k - d) : ℝ) * ((n - k : ℕ) : ℝ)) := by rw [hk_id, hnd_id, hnkd_id]
        _ = ((d : ℝ) ^ 2 * ((n - k : ℕ) : ℝ)) *
              ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * ((n - d).choose (k - d) : ℝ)) := by ring
    have hsub_id : 1 - ((n - d : ℕ) : ℝ) / (d : ℝ) *
        ((d : ℝ) ^ 2 * ((n - k : ℕ) : ℝ) / ((k : ℝ) * ((n - d : ℕ) : ℝ) ^ 2)) =
        (n : ℝ) * ((k - d : ℕ) : ℝ) / ((k : ℝ) * ((n - d : ℕ) : ℝ)) := by
      field_simp [hdpos.ne', hkpos.ne', hnd_pos.ne']
      rw [hnd_sub_eq, hnk_sub_eq, hkd_sub_eq]; ring
    rw [show b 0 - a 0 * b 1 / a 1 = b 0 * (1 - (a 0 / (-a 1)) * ((-b 1) / b 0)) by
        field_simp [ha1_neg.ne', hb0_pos.ne'], ha0_eq, hb1_ratio, hsub_id, mul_comm]
  have hc2_eq : f - c * b 1 / a 1 =
      ((k : ℝ) * ((n - d : ℕ) : ℝ) + (n : ℝ) * ((k - d : ℕ) : ℝ)) /
        ((k : ℝ) * ((n - d : ℕ) : ℝ)) * ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ)) := by
    have hc_div : c / (-a 1) = ((k - d : ℕ) : ℝ) / (d : ℝ) := by
      rw [ha1_eq]; dsimp only [c]; field_simp [hnk_pos.ne', hnkC_pos.ne', hdpos.ne']
    have hcb1 : c * b 1 / a 1 = ((n - k : ℕ) : ℝ) * (d : ℝ) / ((k : ℝ) * ((n - d : ℕ) : ℝ)) *
        ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ)) := by
      rw [show c * b 1 / a 1 = (c / (-a 1)) * (-b 1) by field_simp [ha1_neg.ne'],
        hc_div, hb1v, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff hdpos.ne' (mul_pos hkpos hnd_pos).ne']
      calc ((k - d : ℕ) : ℝ) *
            (((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
              ((n - d - 1).choose (k - d) : ℝ)) * ((k : ℝ) * ((n - d : ℕ) : ℝ))
          = (((k - 1).choose (d - 1) : ℝ) * (k : ℝ)) *
              (((n - d - 1).choose (d - 1) : ℝ) * ((n - d : ℕ) : ℝ)) *
              (((n - d - 1).choose (k - d) : ℝ) * ((k - d : ℕ) : ℝ)) := by ring
        _ = ((d : ℝ) * (k.choose d : ℝ)) * ((d : ℝ) * ((n - d).choose d : ℝ)) *
              ((M : ℝ) * ((n - k : ℕ) : ℝ)) := by rw [hk_id, hnd_id, hM_id]
        _ = ((n - k : ℕ) : ℝ) * (d : ℝ) *
              ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ)) * (d : ℝ) := by ring
    have hsub_id : 2 - ((n - k : ℕ) : ℝ) * (d : ℝ) / ((k : ℝ) * ((n - d : ℕ) : ℝ)) =
        ((k : ℝ) * ((n - d : ℕ) : ℝ) + (n : ℝ) * ((k - d : ℕ) : ℝ)) /
          ((k : ℝ) * ((n - d : ℕ) : ℝ)) := by
      field_simp [hkpos.ne', hnd_pos.ne']
      rw [hnd_sub_eq, hnk_sub_eq, hkd_sub_eq]; ring
    rw [show f - c * b 1 / a 1 = (2 - ((n - k : ℕ) : ℝ) * (d : ℝ) /
        ((k : ℝ) * ((n - d : ℕ) : ℝ))) * ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ)) by
      rw [hcb1]; dsimp only [f]; ring, hsub_id]
  have hN_eq : (n.choose d : ℝ) * ((n - d).choose (k - d) : ℝ) = (N : ℝ) * (k.choose d : ℝ) := by
    rw [Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
      Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
      show n - d - (k - d) = n - k by omega]
    field_simp
  have hMB_eq : (k : ℝ) * ((n - d : ℕ) : ℝ) * (M : ℝ) * (n.choose d : ℝ) =
      (n : ℝ) * ((k - d : ℕ) : ℝ) * (k.choose d : ℝ) * (B : ℝ) := by
    dsimp only [M, B]
    rw [Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
      Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
      show n - d - 1 - (k - d - 1) = n - k by omega, show n - 1 - (k - 1) = n - k by omega]
    have hnf : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have hndf : ((n - d).factorial : ℝ) = ((n - d : ℕ) : ℝ) * ((n - d - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n - d ≠ 0)).symm
    have hkdf : ((k - d).factorial : ℝ) = ((k - d : ℕ) : ℝ) * ((k - d - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k - d ≠ 0)).symm
    rw [hnf, hkf, hndf, hkdf]; field_simp [hkpos.ne', hnd_pos.ne', hkd_pos.ne']
  let Q : ℝ := (k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) / (B : ℝ)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hquad_fac : (b 0 - a 0 * b 1 / a 1) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) -
      (f - c * b 1 / a 1) * (#ℱ : ℝ) + g =
      Q * ((#ℱ : ℝ) - (B : ℝ)) * ((#ℱ : ℝ) - (n.choose d : ℝ) * (M : ℝ) / (k.choose d : ℝ)) := by
    have hC2 : (b 0 - a 0 * b 1 / a 1) / (N : ℝ) = Q := by
      rw [hc1_eq, hb0v, div_mul_eq_mul_div, div_div, div_eq_div_iff
        (mul_pos (mul_pos hkpos hnd_pos) hNpos).ne' hBpos.ne']
      refine mul_right_cancel₀ hndC_pos.ne' ?_
      calc (n : ℝ) * ((k - d : ℕ) : ℝ) *
            ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * ((n - d).choose (k - d) : ℝ)) *
            (B : ℝ) * (n.choose d : ℝ)
          = ((n : ℝ) * ((k - d : ℕ) : ℝ) * (k.choose d : ℝ) * (B : ℝ)) *
              ((n - d).choose d : ℝ) * ((n.choose d : ℝ) * ((n - d).choose (k - d) : ℝ)) := by ring
        _ = ((k : ℝ) * ((n - d : ℕ) : ℝ) * (M : ℝ) * (n.choose d : ℝ)) *
              ((n - d).choose d : ℝ) * ((N : ℝ) * (k.choose d : ℝ)) := by rw [← hMB_eq, hN_eq]
        _ = (k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) *
              ((k : ℝ) * ((n - d : ℕ) : ℝ) * (N : ℝ)) * (n.choose d : ℝ) := by ring
    have hC1 : f - c * b 1 / a 1 =
        Q * ((B : ℝ) + (n.choose d : ℝ) * (M : ℝ) / (k.choose d : ℝ)) := by
      rw [hc2_eq]; dsimp only [Q]
      have hterm1 : (k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) / (B : ℝ) * (B : ℝ) =
          (k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) := div_mul_cancel₀ _ hBpos.ne'
      have hterm2 : (k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) / (B : ℝ) *
          ((n.choose d : ℝ) * (M : ℝ) / (k.choose d : ℝ)) =
          ((n - d).choose d : ℝ) * (M : ℝ) ^ 2 * (n.choose d : ℝ) / (B : ℝ) := by
        field_simp [hBpos.ne', hkdC_pos.ne']
      rw [eq_comm, mul_add, hterm1, hterm2, add_div' _ _ _ hBpos.ne', div_mul_eq_mul_div,
        div_eq_div_iff hBpos.ne' (mul_pos hkpos hnd_pos).ne']
      calc ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) * (B : ℝ) +
            ((n - d).choose d : ℝ) * (M : ℝ) ^ 2 * (n.choose d : ℝ)) *
            ((k : ℝ) * ((n - d : ℕ) : ℝ))
          = (k : ℝ) * ((n - d : ℕ) : ℝ) * (k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) *
              (B : ℝ) + ((k : ℝ) * ((n - d : ℕ) : ℝ) * (M : ℝ) * (n.choose d : ℝ)) *
              ((n - d).choose d : ℝ) * (M : ℝ) := by ring
        _ = (k : ℝ) * ((n - d : ℕ) : ℝ) * (k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ) *
              (B : ℝ) + ((n : ℝ) * ((k - d : ℕ) : ℝ) * (k.choose d : ℝ) * (B : ℝ)) *
              ((n - d).choose d : ℝ) * (M : ℝ) := by rw [hMB_eq]
        _ = ((k : ℝ) * ((n - d : ℕ) : ℝ) + (n : ℝ) * ((k - d : ℕ) : ℝ)) *
              ((k.choose d : ℝ) * ((n - d).choose d : ℝ) * (M : ℝ)) * (B : ℝ) := by ring
    have hC0 : g = Q * (B : ℝ) * ((n.choose d : ℝ) * (M : ℝ) / (k.choose d : ℝ)) := by
      dsimp only [g, Q]; field_simp [hBpos.ne', hkdC_pos.ne']
    have hC2' : (b 0 - a 0 * b 1 / a 1) * ((#ℱ : ℝ) ^ 2 / (N : ℝ)) = Q * (#ℱ : ℝ) ^ 2 := by
      rw [← hC2]; ring
    rw [hC2', hC1, hC0]; ring
  have hEKR : (#ℱ : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast Finset.card_le_choose_sub_of_sized_isTIntersecting (by omega : 1 ≤ k)
      (by dsimp only [n] at hk2; omega) hsz (Set.isTIntersecting_one_iff.mpr hint)
  have hDC : (n.choose d : ℝ) * (M : ℝ) / (k.choose d : ℝ) < (#ℱ : ℝ) := by
    rw [div_lt_iff₀ hkdC_pos]
    have hnat := Finset.lt_card_mul_choose_of_lt_minDegreeAt (by omega : d ≤ n) hsz hlt
    exact_mod_cast (by linarith only [hnat] : n.choose d * M < #ℱ * k.choose d)
  have hnonpos : Q * ((#ℱ : ℝ) - (B : ℝ)) *
      ((#ℱ : ℝ) - (n.choose d : ℝ) * (M : ℝ) / (k.choose d : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (sub_nonpos.mpr hEKR))
      (sub_pos.mpr hDC).le
  linarith only [hcomb_pos, hquad_fac, hnonpos]

end Papers.arxiv_2411_17985

end
