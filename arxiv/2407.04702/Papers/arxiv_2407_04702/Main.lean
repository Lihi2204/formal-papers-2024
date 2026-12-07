module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang, Shuqiang Zhu, "On the
   Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses",
   arXiv:2407.04702 (v2), https://arxiv.org/abs/2407.04702v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04702.SymmetricLemmas
public import Papers.arxiv_2407_04702.TwoGroups

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Main Nonexistence Theorem for Three Special Masses (`thm:threeunequal`)

Formalization of Theorem `\label{thm:threeunequal}` (L270–273 and L509–560) of
`arXiv:2407.04702v2` (*On the Nonexistence of Centered Co-Circular Central Configurations With
Three Unequal masses*, Zhengyang Tang & Shuqiang Zhu), together with planar ordered-circle and
unordered distinct-special-mass liftings, Newtonian specializations (`α = 1`), and concrete
non-vacuity and sharpness witnesses on $n = 4$ and $n = 5$ systems.

## Main declarations

- `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_threeSpecial_normal_not_symm`:
  normalized `(l, s, n - 1)` form of `thm:threeunequal`.
- `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_of_threeSpecial_not_symm`,
  `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_minAngleConfig_of_threeSpecial_not_symm`,
  `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_of_threeSpecial_witness_not_symm`:
  $\mathcal{CC}_0$ and literal `(m, θ_m)` statements of `thm:threeunequal`.
- `isCenteredCospherical_ordered_circle_iff`,
  `not_isCenteredCospherical_of_ordered_circle_of_threeSpecial_not_symm`,
  `not_newtonian_centered_cocircular_of_ordered_circle_of_threeSpecial_not_symm`,
  `not_isCenteredCospherical_of_threeSpecial_pairwise_ne`,
  `not_newtonian_centered_cocircular_of_threeSpecial_pairwise_ne`:
  arbitrary planar circle and Newtonian (`α = 1`) liftings.
- `Papers.arxiv_2407_04702.exists_threeSpecial_not_symm_pairwise_ne_five`,
  `Papers.arxiv_2407_04702.exists_threeSpecial_two_equal_not_symm_five`,
  `Papers.arxiv_2407_04702.exists_threeSpecial_ordered_symm_five`,
  `Papers.arxiv_2407_04702.regularAngle_four_isCenteredCocircularCC`:
  non-vacuity and sharpness witnesses (`fig:symmetric` and regular square).

## Source correspondence

From `n+3_20241009.tex` (`arXiv:2407.04702v2`):
- Section `\label{sec:main}` (L270–285, L506–560): `\label{thm:threeunequal}` and
  `\label{fig:symmetric}`.

## Formalization Notes

None (in `Proof of Theorem \ref{thm:threeunequal}`, L519–556, Case 1 and Case 3 each list two
of the three sign inequalities from `lemma:two-sides`/`rmk:two-sides` and `rmk:one-side`;
including the third sign inequality from those established results closes both cases).
-/

public section

namespace Papers.arxiv_2407_04702

open Dynamics PaperLib.Dynamics.NBodyGeometry
open scoped Real

/-! ### Private algebraic case-elimination and dihedral-sorting helpers -/

private lemma threeSpecial_case1_false {x y N : ℝ} (hx : 0 < x) (hxy : x < y) (hyN : y < N)
    (hA : 0 < (x - N / 2) * (y - N / 2))
    (hB : 0 < (y - x - N / 2) * (N - x - N / 2))
    (hC : 0 < (x + N - y - N / 2) * (N - y - N / 2)) : False := by
  by_cases hx_half : N / 2 < x
  · have h1 : 0 < x + N - y - N / 2 := by linarith
    have h2 : N - y - N / 2 < 0 := by linarith
    nlinarith
  · have hx_lt : x < N / 2 := lt_of_le_of_ne (not_lt.mp hx_half) fun heq ↦ by
      rw [heq, sub_self, zero_mul] at hA; exact lt_irrefl 0 hA
    have hy_lt : y < N / 2 := by nlinarith
    have h1 : y - x - N / 2 < 0 := by linarith
    have h2 : 0 < N - x - N / 2 := by linarith
    nlinarith

private lemma threeSpecial_case2_false {x y N : ℝ} (hxy : x < y)
    (hA : (x - N / 2) * (y - N / 2) < 0)
    (hB : 0 < (y - x - N / 2) * (N - x - N / 2))
    (hC : (x + N - y - N / 2) * (N - y - N / 2) < 0) : False := by
  have hx_lt : x < N / 2 := by nlinarith
  have hy_gt : N / 2 < y := by nlinarith
  have h1 : 0 < y - x - N / 2 := by nlinarith
  have h2 : 0 < x + N - y - N / 2 := by nlinarith
  linarith

private lemma threeSpecial_case3_false {x y N : ℝ} (hx : 0 < x) (hxy : x < y) (hyN : y < N)
    (hA : 0 < (x - N / 2) * (y - N / 2))
    (hB : (y - x - N / 2) * (N - x - N / 2) < 0)
    (hC : (x + N - y - N / 2) * (N - y - N / 2) < 0) : False := by
  by_cases hx_half : N / 2 < x
  · have h1 : y - x - N / 2 < 0 := by linarith
    have h2 : N - x - N / 2 < 0 := by linarith
    nlinarith
  · have hx_lt : x < N / 2 := lt_of_le_of_ne (not_lt.mp hx_half) fun heq ↦ by
      rw [heq, sub_self, zero_mul] at hA; exact lt_irrefl 0 hA
    have hy_lt : y < N / 2 := by nlinarith
    have h1 : 0 < x + N - y - N / 2 := by linarith
    have h2 : 0 < N - y - N / 2 := by linarith
    nlinarith

private lemma not_normal_lt_of_threeSpecial {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, by omega⟩)
    (hml_lt_s : m l < m s) (hms_lt_n : m s < m ⟨n - 1, by omega⟩)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ) : False := by
  have hl_lt : l.val < s.val := hls
  have hx0 : (0 : ℝ) < (l.val : ℝ) + 1 := by positivity
  have hxy : (l.val : ℝ) + 1 < (s.val : ℝ) + 1 := by
    exact_mod_cast Nat.add_lt_add_right hl_lt 1
  have hyN : (s.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hsn
  by_cases h1 : 1 < m l ∨ m ⟨n - 1, by omega⟩ < 1
  · have hm_ls : 0 < (m l - 1) * (m s - 1) := by
      rcases h1 with hgt | hlt
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hm_sn : 0 < (m s - 1) * (m ⟨n - 1, by omega⟩ - 1) := by
      rcases h1 with hgt | hlt
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hm_ln : 0 < (m l - 1) * (m ⟨n - 1, by omega⟩ - 1) := by
      rcases h1 with hgt | hlt
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact threeSpecial_case1_false hx0 hxy hyN
      (threeSpecial_two_sides hn hα hm hls hsn hbg hl1 hs1 hn1 hns hcc hm_ls)
      (threeSpecial_two_sides_rot_l hn hα hm hls hsn hbg hl1 hs1 hn1 hns hcc hm_sn)
      (threeSpecial_two_sides_rot_s hn hα hm hls hsn hbg hl1 hs1 hn1 hns hcc hm_ln)
  · push Not at h1
    have hml_lt : m l < 1 := lt_of_le_of_ne h1.1 hl1
    have hmn_gt : 1 < m ⟨n - 1, by omega⟩ := lt_of_le_of_ne h1.2 hn1.symm
    rcases lt_or_gt_of_ne hs1 with hms_lt | hms_gt
    · exact threeSpecial_case3_false hx0 hxy hyN
        (threeSpecial_two_sides hn hα hm hls hsn hbg hl1 hs1 hn1 hns hcc
          (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
        (threeSpecial_one_side_rot_l hn hα hm hls hsn hbg hl1 hs1 hn1 hcc
          (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
        (threeSpecial_one_side_rot_s hn hα hm hls hsn hbg hl1 hs1 hn1 hcc
          (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
    · exact threeSpecial_case2_false hxy
        (threeSpecial_one_side hn hα hm hls hsn hbg hl1 hs1 hn1 hcc
          (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
        (threeSpecial_two_sides_rot_l hn hα hm hls hsn hbg hl1 hs1 hn1 hns hcc
          (mul_pos (by linarith) (by linarith)))
        (threeSpecial_one_side_rot_s hn hα hm hls hsn hbg hl1 hs1 hn1 hcc
          (mul_neg_of_neg_of_pos (by linarith) (by linarith)))

private lemma exists_sr_dihedralMass_iff' {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (m : Fin n → ℝ) :
    (∃ b : ZMod n, dihedralMass (DihedralGroup.sr b) (dihedralMass g m) = dihedralMass g m) ↔
      ∃ b : ZMod n, dihedralMass (DihedralGroup.sr b) m = m := by
  have hconj (g₀ : DihedralGroup n) (b : ZMod n) :
      ∃ b' : ZMod n, g₀ * DihedralGroup.sr b = DihedralGroup.sr b' * g₀ := by
    rcases g₀ with a | a
    · exact ⟨b - 2 * a, by rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring⟩
    · exact ⟨2 * a - b, by rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr]; congr 1; ring⟩
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b', hb'⟩ := hconj g⁻¹ b; have h1 := congrArg (dihedralMass g⁻¹) hb
    rw [← dihedralMass_mul, ← dihedralMass_mul, hb', mul_assoc, inv_mul_cancel, mul_one,
      ← dihedralMass_mul, inv_mul_cancel, dihedralMass_one] at h1; exact ⟨b', h1⟩
  · obtain ⟨b', hb'⟩ := hconj g b; have h1 := congrArg (dihedralMass g) hb
    rw [← dihedralMass_mul, hb', dihedralMass_mul] at h1; exact ⟨b', h1⟩

private def NormalConfig {n : ℕ} (α : ℝ) (m : Fin n → ℝ) (l s : Fin n) (θ : Fin n → ℝ) :
    Prop :=
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt
  (∀ k, 0 < m k) ∧ l < s ∧ s.val + 1 < n ∧
    (∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ → m k = 1) ∧
    m l ≠ 1 ∧ m s ≠ 1 ∧ m ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ ≠ 1 ∧
    ¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ ∧
    IsCenteredCocircularCC α m θ

private lemma not_normalConfig_of_lt {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} {l s : Fin n} {θ : Fin n → ℝ} (hN : NormalConfig α m l s θ)
    (hlt1 : m l < m s) (hlt2 : m s < m ⟨n - 1, by omega⟩) : False :=
  not_normal_lt_of_threeSpecial hn hα hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1
    hN.2.2.2.2.2.1 hN.2.2.2.2.2.2.1 hN.2.2.2.2.2.2.2.1 hlt1 hlt2 hN.2.2.2.2.2.2.2.2

private lemma normalConfig_dihedral {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : NormalConfig α m l s θ) (g : DihedralGroup n)
    {l' s' : Fin n} (hl's' : l' < s') (hs'n : s'.val + 1 < n)
    (hmem : ∀ k, (k = l' ∨ k = s' ∨ k = ⟨n - 1, by omega⟩) →
      dihedralPerm n g⁻¹ k = l ∨ dihedralPerm n g⁻¹ k = s ∨
        dihedralPerm n g⁻¹ k = ⟨n - 1, by omega⟩) :
    NormalConfig α (dihedralMass g m) l' s' (dihedralAngle (NeZero.pos n) g θ) := by
  rcases hN with ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hns, hcc⟩
  have hl_lt : l.val < s.val := hls; have hl'_lt : l'.val < s'.val := hl's'
  let σ := dihedralPerm n g⁻¹; let last : Fin n := ⟨n - 1, by omega⟩
  have hcard3 {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hS : ({l, s, last} : Finset (Fin n)).card = 3 := hcard3 hls.ne
    (Fin.ne_of_val_ne (by dsimp [last]; omega)) (Fin.ne_of_val_ne (by dsimp [last]; omega))
  have hS' : ({l', s', last} : Finset (Fin n)).card = 3 := hcard3 hl's'.ne
    (Fin.ne_of_val_ne (by dsimp [last]; omega)) (Fin.ne_of_val_ne (by dsimp [last]; omega))
  have himg : ({l', s', last} : Finset (Fin n)).image σ = {l, s, last} := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
      (by rw [Finset.card_image_of_injective _ σ.injective, hS, hS'])
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; exact hmem k hk
  have hbg' : ∀ k, k ≠ l' → k ≠ s' → k ≠ last → dihedralMass g m k = 1 := fun k hkl hks hkn ↦ by
    rw [dihedralMass_def, Function.comp_apply]
    have hnot (u : Fin n) (hu : u = l ∨ u = s ∨ u = last) (h : σ k = u) : False := by
      have hmem' : σ k ∈ ({l', s', last} : Finset (Fin n)).image σ := by
        rw [himg, h]; rcases hu with rfl | rfl | rfl <;> simp
      obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hmem'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl
      exacts [hkl (σ.injective hv_eq).symm, hks (σ.injective hv_eq).symm,
        hkn (σ.injective hv_eq).symm]
    exact hbg (σ k) (fun h ↦ hnot l (Or.inl rfl) h) (fun h ↦ hnot s (Or.inr (Or.inl rfl)) h)
      (fun h ↦ hnot last (Or.inr (Or.inr rfl)) h)
  have hne' (k : Fin n) (hk : k = l' ∨ k = s' ∨ k = last) : dihedralMass g m k ≠ 1 := by
    rw [dihedralMass_def, Function.comp_apply]; rcases hmem k hk with h | h | h <;> rw [h]
    exacts [hl1, hs1, hn1]
  have hl'1 := hne' l' (Or.inl rfl); have hs'1 := hne' s' (Or.inr (Or.inl rfl))
  have hn'1 := hne' last (Or.inr (Or.inr rfl))
  have hcc' := (isCenteredCocircularCC_dihedral_iff (isCenteredCocircularCC_iff.mp hcc).1 g).mpr hcc
  have hns' : ¬ ThreeBodiesOrderedSymmetrically (dihedralMass g m) l' s' last := fun hsym ↦ by
    have hiff1 := isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr hn ⟨hls.ne,
      Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [last]; omega)⟩
      ⟨hl1, hs1, hn1⟩ hbg
    have hiff2 := isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr hn ⟨hl's'.ne,
      Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [last]; omega)⟩
      ⟨hl'1, hs'1, hn'1⟩ hbg'
    exact hns (hiff1.mpr ((exists_sr_dihedralMass_iff' g m).mp (hiff2.mp hsym)))
  exact ⟨fun k ↦ by rw [dihedralMass_def, Function.comp_apply]; exact hm _,
    hl's', hs'n, hbg', hl'1, hs'1, hn'1, hns', hcc'⟩

private lemma normalConfig_sr_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : NormalConfig α m l s θ) :
    have hl_lt : l.val < s.val := hN.2.1
    have hsn := hN.2.2.1
    let g := DihedralGroup.sr (0 : ZMod n)
    let l' : Fin n := ⟨n - 2 - s.val, by omega⟩
    let s' : Fin n := ⟨n - 2 - l.val, by omega⟩
    NormalConfig α (dihedralMass g m) l' s' (dihedralAngle (NeZero.pos n) g θ) ∧
      dihedralMass g m l' = m s ∧ dihedralMass g m s' = m l ∧
      dihedralMass g m ⟨n - 1, by omega⟩ = m ⟨n - 1, by omega⟩ := by
  have hl_lt : l.val < s.val := hN.2.1; have hsn := hN.2.2.1; have hn0 := NeZero.pos n
  let g := DihedralGroup.sr (0 : ZMod n)
  let l' : Fin n := ⟨n - 2 - s.val, by omega⟩; let s' : Fin n := ⟨n - 2 - l.val, by omega⟩
  have hp_l' : dihedralPerm n g⁻¹ l' = s := by
    rw [dihedralPerm_sr_zero_inv, dihedralS_apply_lt hn0 (by dsimp [l']; omega)]
    exact Fin.ext (by dsimp [l']; omega)
  have hp_s' : dihedralPerm n g⁻¹ s' = l := by
    rw [dihedralPerm_sr_zero_inv, dihedralS_apply_lt hn0 (by dsimp [s']; omega)]
    exact Fin.ext (by dsimp [s']; omega)
  have hp_last : dihedralPerm n g⁻¹ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    rw [dihedralPerm_sr_zero_inv]; exact dihedralS_apply_last hn0
  refine ⟨normalConfig_dihedral hn hN g
    (show l' < s' by change n - 2 - s.val < n - 2 - l.val; omega) (by dsimp [s']; omega) ?_,
    ?_, ?_, ?_⟩
  · rintro k (rfl | rfl | rfl)
    exacts [Or.inr (Or.inl hp_l'), Or.inl hp_s', Or.inr (Or.inr hp_last)]
  · rw [dihedralMass_def, Function.comp_apply, hp_l']
  · rw [dihedralMass_def, Function.comp_apply, hp_s']
  · rw [dihedralMass_def, Function.comp_apply, hp_last]

private lemma normalConfig_rot_l {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : NormalConfig α m l s θ) :
    have hl_lt : l.val < s.val := hN.2.1
    have hsn := hN.2.2.1
    let g := DihedralGroup.r ((l.val + 1 : ℕ) : ZMod n)
    let l' : Fin n := ⟨s.val - l.val - 1, by omega⟩
    let s' : Fin n := ⟨n - 2 - l.val, by omega⟩
    NormalConfig α (dihedralMass g m) l' s' (dihedralAngle (NeZero.pos n) g θ) ∧
      dihedralMass g m l' = m s ∧
      dihedralMass g m s' = m ⟨n - 1, by omega⟩ ∧
      dihedralMass g m ⟨n - 1, by omega⟩ = m l := by
  have hl_lt : l.val < s.val := hN.2.1; have hsn := hN.2.2.1; have hn0 := NeZero.pos n
  let a : ZMod n := ((l.val + 1 : ℕ) : ZMod n); let d : Fin n := ⟨a.val, ZMod.val_lt a⟩
  have hd : d.val = l.val + 1 := by dsimp [d, a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let l' : Fin n := ⟨s.val - l.val - 1, by omega⟩; let s' : Fin n := ⟨n - 2 - l.val, by omega⟩
  have hl' : l' + d = s := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [l']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hs' : s' + d = ⟨n - 1, by omega⟩ := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [s']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hlast : (⟨n - 1, by omega⟩ : Fin n) + d = l := Fin.ext (by
    rw [Fin.val_add, hd, show n - 1 + (l.val + 1) = l.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt])
  refine ⟨normalConfig_dihedral hn hN (DihedralGroup.r a)
    (show l' < s' by change s.val - l.val - 1 < n - 2 - l.val; omega) (by dsimp [s']; omega) ?_,
    ?_, ?_, ?_⟩
  · rintro k (rfl | rfl | rfl) <;> rw [dihedralPerm_r_inv_apply]
    exacts [Or.inr (Or.inl hl'), Or.inr (Or.inr hs'), Or.inl hlast]
  · rw [dihedralMass_r_apply, hl']
  · rw [dihedralMass_r_apply, hs']
  · rw [dihedralMass_r_apply, hlast]

private lemma normalConfig_rot_s {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : NormalConfig α m l s θ) :
    have hl_lt : l.val < s.val := hN.2.1
    have hsn := hN.2.2.1
    let g := DihedralGroup.r ((s.val + 1 : ℕ) : ZMod n)
    let l' : Fin n := ⟨n - 2 - s.val, by omega⟩
    let s' : Fin n := ⟨l.val + n - s.val - 1, by omega⟩
    NormalConfig α (dihedralMass g m) l' s' (dihedralAngle (NeZero.pos n) g θ) ∧
      dihedralMass g m l' = m ⟨n - 1, by omega⟩ ∧
      dihedralMass g m s' = m l ∧
      dihedralMass g m ⟨n - 1, by omega⟩ = m s := by
  have hl_lt : l.val < s.val := hN.2.1; have hsn := hN.2.2.1; have hn0 := NeZero.pos n
  let a : ZMod n := ((s.val + 1 : ℕ) : ZMod n); let d : Fin n := ⟨a.val, ZMod.val_lt a⟩
  have hd : d.val = s.val + 1 := by dsimp [d, a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let l' : Fin n := ⟨n - 2 - s.val, by omega⟩; let s' : Fin n := ⟨l.val + n - s.val - 1, by omega⟩
  have hl' : l' + d = ⟨n - 1, by omega⟩ := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [l']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hs' : s' + d = l := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [s']
    rw [show l.val + n - s.val - 1 + (s.val + 1) = l.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt])
  have hlast : (⟨n - 1, by omega⟩ : Fin n) + d = s := Fin.ext (by
    rw [Fin.val_add, hd, show n - 1 + (s.val + 1) = s.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt])
  refine ⟨normalConfig_dihedral hn hN (DihedralGroup.r a)
    (show l' < s' by change n - 2 - s.val < l.val + n - s.val - 1; omega) (by dsimp [s']; omega) ?_,
    ?_, ?_, ?_⟩
  · rintro k (rfl | rfl | rfl) <;> rw [dihedralPerm_r_inv_apply]
    exacts [Or.inr (Or.inr hl'), Or.inl hs', Or.inr (Or.inl hlast)]
  · rw [dihedralMass_r_apply, hl']
  · rw [dihedralMass_r_apply, hs']
  · rw [dihedralMass_r_apply, hlast]

/-! ### Main nonexistence theorem (`thm:threeunequal`) -/

section MainTheorem

/-- **Normalized `thm:threeunequal`**: in canonical `(l, s, n - 1)` normal form with background
mass `1`, if the three special masses are not ordered symmetrically, then `(m, θ) ∉ 𝒞𝒞₀`. -/
theorem not_isCenteredCocircularCC_threeSpecial_normal_not_symm {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, by omega⟩)
    {θ : Fin n → ℝ} :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc
  by_cases heq : m l = m s ∨ m s = m ⟨n - 1, by omega⟩ ∨ m l = m ⟨n - 1, by omega⟩
  · exact not_isCenteredCocircularCC_threeSpecial_normal_of_two_equal
      hn hα hm hls hsn hbg hl1 hs1 hn1 hns heq hcc
  · push Not at heq
    let _ : NeZero n := ⟨by omega⟩
    let hN : NormalConfig α m l s θ := ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hns, hcc⟩
    rcases lt_or_gt_of_ne heq.1 with hls_lt | hsl_lt <;>
      rcases lt_or_gt_of_ne heq.2.1 with hsn_lt | hns_lt <;>
      rcases lt_or_gt_of_ne heq.2.2 with hln_lt | hnl_lt
    · exact not_normalConfig_of_lt hn hα hN hls_lt hsn_lt
    · linarith
    · obtain ⟨hN1, h1, h2, h3⟩ := normalConfig_rot_s hn hN
      obtain ⟨hN2, h1', h2', h3'⟩ := normalConfig_sr_zero hn hN1
      exact not_normalConfig_of_lt hn hα hN2 (by rw [h1', h2', h2, h1]; exact hln_lt)
        (by rw [h2', h3', h1, h3]; exact hns_lt)
    · obtain ⟨hN1, h1, h2, h3⟩ := normalConfig_rot_s hn hN
      exact not_normalConfig_of_lt hn hα hN1 (by rw [h1, h2]; exact hnl_lt)
        (by rw [h2, h3]; exact hls_lt)
    · obtain ⟨hN1, h1, h2, h3⟩ := normalConfig_sr_zero hn hN
      exact not_normalConfig_of_lt hn hα hN1 (by rw [h1, h2]; exact hsl_lt)
        (by rw [h2, h3]; exact hln_lt)
    · obtain ⟨hN1, h1, h2, h3⟩ := normalConfig_rot_l hn hN
      exact not_normalConfig_of_lt hn hα hN1 (by rw [h1, h2]; exact hsn_lt)
        (by rw [h2, h3]; exact hnl_lt)
    · linarith
    · obtain ⟨hN1, h1, h2, h3⟩ := normalConfig_rot_l hn hN
      obtain ⟨hN2, h1', h2', h3'⟩ := normalConfig_sr_zero hn hN1
      exact not_normalConfig_of_lt hn hα hN2 (by rw [h1', h2', h2, h1]; exact hns_lt)
        (by rw [h2', h3', h1, h3]; exact hsl_lt)

/-- **Theorem `thm:threeunequal` ($\mathcal{CC}_0$ form)**: if `m` has three special masses (all
but three masses are equal) and they are not ordered symmetrically, then `(m, θ) ∉ 𝒞𝒞₀`. -/
theorem not_isCenteredCocircularCC_of_threeSpecial_not_symm {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hsp : IsThreeSpecialMasses m)
    (hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m)
    {θ : Fin n → ℝ} :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc
  have hn : 3 ≤ n := by
    rw [isThreeSpecialMasses_iff] at hsp
    rcases hsp with ⟨_, i₁, i₂, i₃, h12, h23, h13, _⟩
    have hcard : ({i₁, i₂, i₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({i₁, i₂, i₃} : Finset (Fin n))
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨_, _, l, s, _, hls, hsn, hbg, hl1, hs1, hn1, hm', hcc', hns'⟩ :=
    exists_threeSpecial_normal_form hn hm hsp hcc
  exact not_isCenteredCocircularCC_threeSpecial_normal_not_symm
    hn hα hm' hls hsn hbg hl1 hs1 hn1 (hns' hns) hcc'

/-- **Theorem `thm:threeunequal` (literal `(m, θ_m)` form)**: for positive masses with three
special masses not ordered symmetrically, `(m, minAngleConfig hn α m) ∉ 𝒞𝒞₀`. -/
theorem not_isCenteredCocircularCC_minAngleConfig_of_threeSpecial_not_symm
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hsp : IsThreeSpecialMasses m)
    (hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m) :
    ¬ IsCenteredCocircularCC α m (minAngleConfig hn α m) :=
  not_isCenteredCocircularCC_of_threeSpecial_not_symm hα hm hsp hns

/-- Unnormalized witness corollary of `thm:threeunequal` in $\mathcal{CC}_0$ for explicit special
indices `(i₁, i₂, i₃)` and background mass `c`. -/
theorem not_isCenteredCocircularCC_of_threeSpecial_witness_not_symm {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {c : ℝ} {i₁ i₂ i₃ : Fin n} (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃)
    (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c)
    (hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m)
    {θ : Fin n → ℝ} :
    ¬ IsCenteredCocircularCC α m θ :=
  not_isCenteredCocircularCC_of_threeSpecial_not_symm hα hm (isThreeSpecialMasses_iff.mpr
    ⟨c, i₁, i₂, i₃, hdist.1, hdist.2.1, hdist.2.2, hne.1, hne.2.1, hne.2.2, heq⟩) hns

end MainTheorem

/-! ### Planar ordered-circle and unordered distinct-special-mass liftings -/

section PlanarLiftings

/-- For `n ≥ 3`, an arbitrary counterclockwise-ordered planar circle configuration
`q k = c₀ + R • (cos (ϕ k), sin (ϕ k))` (`R > 0`, `StrictMono ϕ`, `ϕ last - ϕ 0 < 2π`) is a
centered cospherical `α`-power-law central configuration if and only if `(m, θ) ∈ 𝒞𝒞₀` for
`θ k = ϕ k - ϕ last + 2π`. -/
theorem isCenteredCospherical_ordered_circle_iff {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (c₀ : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR : 0 < R) {ϕ : Fin n → ℝ} (hϕ_mono : StrictMono ϕ)
    (hϕ_span : ϕ ⟨n - 1, by omega⟩ - ϕ ⟨0, by omega⟩ < 2 * π) :
    let q : Fin n → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ c₀ + R • WithLp.toLp 2 ![Real.cos (ϕ k), Real.sin (ϕ k)]
    let θ : Fin n → ℝ := fun k ↦ ϕ k - ϕ ⟨n - 1, by omega⟩ + 2 * π
    IsCenteredCosphericalPowerLawCentralConfig α m q ↔ IsCenteredCocircularCC α m θ := by
  intro q θ
  have hm_tot : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  have hθ_ord : IsCircleAngleOrder θ := by
    rw [isCircleAngleOrder_iff]
    refine ⟨by omega, ?_, fun a b hab ↦ ?_, ?_⟩
    · dsimp [θ]; linarith
    · dsimp [θ]; linarith [hϕ_mono hab]
    · dsimp [θ]; ring
  have hrot : (planeRot (-ϕ ⟨n - 1, by omega⟩)).toLinearIsometry ∘
      (R⁻¹ • (fun k ↦ q k + (-c₀))) = circlePos θ := by
    funext k
    simp only [Function.comp_apply, Pi.smul_apply, LinearIsometryEquiv.coe_toLinearIsometry, q]
    have hsub : (c₀ + R • WithLp.toLp 2 ![Real.cos (ϕ k), Real.sin (ϕ k)]) + -c₀ =
        R • WithLp.toLp 2 ![Real.cos (ϕ k), Real.sin (ϕ k)] := by module
    rw [hsub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul, planeRot_circlePos, circlePos_def]
    have harg : ϕ k + -ϕ ⟨n - 1, by omega⟩ = θ k - 2 * π := by dsimp [θ]; ring
    rw [harg, show θ k - 2 * π = -(2 * π - θ k) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_neg]
  rw [isCenteredCocircularCC_iff_isCenteredCospherical hn, and_iff_right hθ_ord, ← hrot,
    isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff,
    isCenteredCosphericalPowerLawCentralConfig_smul_iff (inv_ne_zero hR.ne'),
    isCenteredCosphericalPowerLawCentralConfig_add_const_iff hm_tot (-c₀)]

/-- **Ordered-circle planar form of `thm:threeunequal`**: no counterclockwise-ordered circular
configuration of `n` positive bodies with three special masses not ordered symmetrically can be a
centered cospherical `α`-power-law central configuration. -/
theorem not_isCenteredCospherical_of_ordered_circle_of_threeSpecial_not_symm {n : ℕ}
    (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hsp : IsThreeSpecialMasses m) (hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m)
    (c₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) {ϕ : Fin n → ℝ}
    (hϕ_mono : StrictMono ϕ) (hϕ_span : ϕ ⟨n - 1, by omega⟩ - ϕ ⟨0, by omega⟩ < 2 * π) :
    let q : Fin n → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ c₀ + R • WithLp.toLp 2 ![Real.cos (ϕ k), Real.sin (ϕ k)]
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  intro q hq
  have hcc := (isCenteredCospherical_ordered_circle_iff hn hm c₀ hR hϕ_mono hϕ_span).mp hq
  exact not_isCenteredCocircularCC_of_threeSpecial_not_symm hα hm hsp hns hcc

/-- **Ordered-circle Newtonian specialization (`α = 1`) of `thm:threeunequal`**: no
counterclockwise-ordered co-circular configuration of `n` positive bodies with three special
masses not ordered symmetrically is a centered Newtonian central configuration. -/
theorem not_newtonian_centered_cocircular_of_ordered_circle_of_threeSpecial_not_symm {n : ℕ}
    (hn : 3 ≤ n) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hsp : IsThreeSpecialMasses m) (hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m)
    (c₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) {ϕ : Fin n → ℝ}
    (hϕ_mono : StrictMono ϕ) (hϕ_span : ϕ ⟨n - 1, by omega⟩ - ϕ ⟨0, by omega⟩ < 2 * π) :
    let q : Fin n → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ c₀ + R • WithLp.toLp 2 ![Real.cos (ϕ k), Real.sin (ϕ k)]
    ¬ (IsCentralConfig m q ∧ IsCocircularCenteredAtCircleCenter m q) := by
  rintro q ⟨hcc, hcoc⟩
  exact not_isCenteredCospherical_of_ordered_circle_of_threeSpecial_not_symm
    hn one_pos hm hsp hns c₀ hR hϕ_mono hϕ_span
    (isCenteredCospherical_one_of_isCentralConfig_and_isCocircular hcc hcoc)

private lemma isThreeSpecialMasses_comp_equiv_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {m : Fin n → ℝ} : IsThreeSpecialMasses (m ∘ σ) ↔ IsThreeSpecialMasses m := by
  have hmp {m₀ : Fin n → ℝ} (τ : Equiv.Perm (Fin n)) (h : IsThreeSpecialMasses m₀) :
      IsThreeSpecialMasses (m₀ ∘ τ) := by
    rw [isThreeSpecialMasses_iff] at h ⊢
    rcases h with ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3, heq⟩
    refine ⟨c, τ.symm i₁, τ.symm i₂, τ.symm i₃, τ.symm.injective.ne h12,
      τ.symm.injective.ne h23, τ.symm.injective.ne h13, by simpa using hn1, by simpa using hn2,
      by simpa using hn3, fun k hk1 hk2 hk3 ↦ ?_⟩
    exact heq (τ k) (fun h ↦ hk1 (τ.eq_symm_apply.mpr h))
      (fun h ↦ hk2 (τ.eq_symm_apply.mpr h)) (fun h ↦ hk3 (τ.eq_symm_apply.mpr h))
  refine ⟨fun h ↦ ?_, hmp σ⟩
  convert hmp σ.symm h using 1
  funext k; simp

private lemma not_symm_comp_equiv_of_pairwise_ne {n : ℕ} {m : Fin n → ℝ} {c : ℝ}
    {i₁ i₂ i₃ : Fin n} (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃)
    (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c)
    (hpw : m i₁ ≠ m i₂ ∧ m i₂ ≠ m i₃ ∧ m i₁ ≠ m i₃) (σ : Equiv.Perm (Fin n)) :
    ¬ IsThreeSpecialMassesOrderedSymmetrically (m ∘ σ) := by
  intro hsym_full
  rw [isThreeSpecialMassesOrderedSymmetrically_iff] at hsym_full
  rcases hsym_full with ⟨c', j₁, j₂, j₃, hj12, hj23, hj13, hjn1, hjn2, hjn3, hjeq, hsym⟩
  let a₁ := σ j₁; let a₂ := σ j₂; let a₃ := σ j₃
  have ha12 : a₁ ≠ a₂ := σ.injective.ne hj12
  have ha23 : a₂ ≠ a₃ := σ.injective.ne hj23
  have ha13 : a₁ ≠ a₃ := σ.injective.ne hj13
  have ha_eq : ∀ k, k ≠ a₁ → k ≠ a₂ → k ≠ a₃ → m k = c' := fun k hk1 hk2 hk3 ↦ by
    have hk := hjeq (σ.symm k) (fun h ↦ hk1 (Equiv.symm_apply_eq σ |>.mp h))
      (fun h ↦ hk2 (Equiv.symm_apply_eq σ |>.mp h))
      (fun h ↦ hk3 (Equiv.symm_apply_eq σ |>.mp h))
    simpa using hk
  have ha_ne : m a₁ ≠ c' ∧ m a₂ ≠ c' ∧ m a₃ ≠ c' := ⟨hjn1, hjn2, hjn3⟩
  have hpair : m a₁ = m a₂ ∨ m a₂ = m a₃ ∨ m a₁ = m a₃ := by
    rw [threeBodiesOrderedSymmetrically_iff] at hsym
    rcases hsym with ⟨_, _, _, (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hinj_on_I : ∀ x y : Fin n,
      (x = i₁ ∨ x = i₂ ∨ x = i₃) → (y = i₁ ∨ y = i₂ ∨ y = i₃) → x ≠ y → m x ≠ m y := by
    rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) hxy
    exacts [absurd rfl hxy, hpw.1, hpw.2.2, hpw.1.symm, absurd rfl hxy, hpw.2.1,
      hpw.2.2.symm, hpw.2.1.symm, absurd rfl hxy]
  have hn3 : 3 ≤ n := by
    have hcard : ({i₁, i₂, i₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.2]),
        Finset.card_insert_of_notMem (by simp [hdist.2.1]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({i₁, i₂, i₃} : Finset (Fin n))
    rw [hcard, Fintype.card_fin] at hle; exact hle
  by_cases hcc' : c' = c
  · have ha_ne' : m a₁ ≠ c ∧ m a₂ ≠ c ∧ m a₃ ≠ c := by rwa [hcc'] at ha_ne
    have hmem (x : Fin n) (hx : m x ≠ c) : x = i₁ ∨ x = i₂ ∨ x = i₃ := by
      by_contra hnot; push Not at hnot; exact hx (heq x hnot.1 hnot.2.1 hnot.2.2)
    rcases hpair with h | h | h
    · exact hinj_on_I a₁ a₂ (hmem a₁ ha_ne'.1) (hmem a₂ ha_ne'.2.1) ha12 h
    · exact hinj_on_I a₂ a₃ (hmem a₂ ha_ne'.2.1) (hmem a₃ ha_ne'.2.2) ha23 h
    · exact hinj_on_I a₁ a₃ (hmem a₁ ha_ne'.1) (hmem a₃ ha_ne'.2.2) ha13 h
  · have hbg_mem (k : Fin n) (hk : k ≠ a₁ ∧ k ≠ a₂ ∧ k ≠ a₃) :
        k = i₁ ∨ k = i₂ ∨ k = i₃ := by
      by_contra hnot; push Not at hnot
      exact hcc' ((ha_eq k hk.1 hk.2.1 hk.2.2).symm.trans (heq k hnot.1 hnot.2.1 hnot.2.2))
    let T : Finset (Fin n) := {a₁, a₂, a₃}
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha12, ha13]),
        Finset.card_insert_of_notMem (by simp [ha23]), Finset.card_singleton]
    let Tbg := Finset.univ \ T
    have hTbg_card : Tbg.card = n - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hT_card]
    by_cases hn5 : 5 ≤ n
    · have h2 : 1 < Tbg.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      simp only [Tbg, Finset.mem_sdiff, Finset.mem_univ, true_and, T, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx hy
      exact hinj_on_I x y (hbg_mem x hx) (hbg_mem y hy) hxy
        ((ha_eq x hx.1 hx.2.1 hx.2.2).trans (ha_eq y hy.1 hy.2.1 hy.2.2).symm)
    · have hm_inj : Function.Injective m := by
        intro x y hxy
        by_contra hne_xy
        by_cases hx_mem : x = i₁ ∨ x = i₂ ∨ x = i₃
        · by_cases hy_mem : y = i₁ ∨ y = i₂ ∨ y = i₃
          · exact hinj_on_I x y hx_mem hy_mem hne_xy hxy
          · push Not at hy_mem
            rw [heq y hy_mem.1 hy_mem.2.1 hy_mem.2.2] at hxy
            rcases hx_mem with rfl | rfl | rfl
            exacts [hne.1 hxy, hne.2.1 hxy, hne.2.2 hxy]
        · push Not at hx_mem
          by_cases hy_mem : y = i₁ ∨ y = i₂ ∨ y = i₃
          · rw [heq x hx_mem.1 hx_mem.2.1 hx_mem.2.2] at hxy
            rcases hy_mem with rfl | rfl | rfl
            exacts [hne.1 hxy.symm, hne.2.1 hxy.symm, hne.2.2 hxy.symm]
          · push Not at hy_mem
            have hI : ({i₁, i₂, i₃} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.2]),
                Finset.card_insert_of_notMem (by simp [hdist.2.1]), Finset.card_singleton]
            have hset : ({x, y, i₁, i₂, i₃} : Finset (Fin n)).card = 5 := by
              rw [Finset.card_insert_of_notMem (by simp [hne_xy, hx_mem.1, hx_mem.2.1, hx_mem.2.2]),
                Finset.card_insert_of_notMem (by simp [hy_mem.1, hy_mem.2.1, hy_mem.2.2]), hI]
            have hle := Finset.card_le_univ ({x, y, i₁, i₂, i₃} : Finset (Fin n))
            rw [hset, Fintype.card_fin] at hle; omega
      rcases hpair with h | h | h
      exacts [ha12 (hm_inj h), ha23 (hm_inj h), ha13 (hm_inj h)]

/-- **Unordered planar form of `thm:threeunequal` for three pairwise distinct special masses**:
for arbitrary planar positions `q : Fin n → ℝ²`, if `m` has `n - 3` equal positive masses `c` and
three pairwise distinct special masses distinct from `c`, no centered cospherical `α`-power-law
central configuration exists. -/
theorem not_isCenteredCospherical_of_threeSpecial_pairwise_ne {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {c : ℝ} {i₁ i₂ i₃ : Fin n}
    (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃) (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c)
    (hpw : m i₁ ≠ m i₂ ∧ m i₂ ≠ m i₃ ∧ m i₁ ≠ m i₃)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  have hsp : IsThreeSpecialMasses m := isThreeSpecialMasses_iff.mpr
    ⟨c, i₁, i₂, i₃, hdist.1, hdist.2.1, hdist.2.2, hne.1, hne.2.1, hne.2.2, heq⟩
  have hn3 : 3 ≤ n := by
    have hcard : ({i₁, i₂, i₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.2]),
        Finset.card_insert_of_notMem (by simp [hdist.2.1]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({i₁, i₂, i₃} : Finset (Fin n))
    rw [hcard, Fintype.card_fin] at hle; exact hle
  refine not_isCenteredCospherical_of_forall_perm_not_cc (by omega) fun σ θ ↦ ?_
  exact not_isCenteredCocircularCC_of_threeSpecial_not_symm hα (fun k ↦ hm (σ k))
    ((isThreeSpecialMasses_comp_equiv_iff σ).mpr hsp)
    (not_symm_comp_equiv_of_pairwise_ne hdist hne heq hpw σ)

/-- **Newtonian specialization (`α = 1`) for three pairwise distinct special masses**: for
arbitrary planar positions `q`, if `n - 3` positive masses equal `c` and the remaining three are
pairwise distinct and differ from `c`, then `(m, q)` cannot be a centered Newtonian co-circular
central configuration. -/
theorem not_newtonian_centered_cocircular_of_threeSpecial_pairwise_ne {n : ℕ}
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {c : ℝ} {i₁ i₂ i₃ : Fin n}
    (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃) (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c)
    (hpw : m i₁ ≠ m i₂ ∧ m i₂ ≠ m i₃ ∧ m i₁ ≠ m i₃)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ¬ (IsCentralConfig m q ∧ IsCocircularCenteredAtCircleCenter m q) := by
  rintro ⟨hcc, hcoc⟩
  exact not_isCenteredCospherical_of_threeSpecial_pairwise_ne one_pos hm hdist hne heq hpw
    (isCenteredCospherical_one_of_isCentralConfig_and_isCocircular hcc hcoc)

end PlanarLiftings

/-! ### Non-vacuity and sharpness witnesses (`n = 4` and `n = 5`) -/

section Witnesses

private lemma fin5_not_symm_12123 :
    ¬ IsThreeSpecialMassesOrderedSymmetrically (![1, 2, 1, 2, 3] : Fin 5 → ℝ) := by
  let m : Fin 5 → ℝ := ![1, 2, 1, 2, 3]
  intro hsym_full
  rw [isThreeSpecialMassesOrderedSymmetrically_iff] at hsym_full
  rcases hsym_full with ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3, heq, hsym⟩
  rw [threeBodiesOrderedSymmetrically_iff_zmod] at hsym
  have hcheck : ∀ (p q r : Fin 5), p ≠ q → q ≠ r → p ≠ r →
      (∀ k, k ≠ p → k ≠ q → k ≠ r → m k = c) →
      m p = m q → (p.val : ZMod 5) + (q.val : ZMod 5) = 2 * (r.val : ZMod 5) → False := by
    intro p q r hpq hqr hpr hbg hmpq hce
    have hpq_pair : (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨
        (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) := by
      fin_cases p <;> fin_cases q <;> simp [m] at hpq hmpq ⊢
    rcases hpq_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases r
      · exact hpr rfl
      · have h3 := hbg 3 (by decide) (by decide) (by decide)
        have h4 := hbg 4 (by decide) (by decide) (by decide)
        norm_num [m] at h3 h4; linarith
      · exact hqr rfl
      · revert hce; decide
      · revert hce; decide
    · fin_cases r
      · exact hqr rfl
      · have h3 := hbg 3 (by decide) (by decide) (by decide)
        have h4 := hbg 4 (by decide) (by decide) (by decide)
        norm_num [m] at h3 h4; linarith
      · exact hpr rfl
      · revert hce; decide
      · revert hce; decide
    · fin_cases r
      · revert hce; decide
      · exact hpr rfl
      · have h0 := hbg 0 (by decide) (by decide) (by decide)
        have h4 := hbg 4 (by decide) (by decide) (by decide)
        norm_num [m] at h0 h4; linarith
      · exact hqr rfl
      · revert hce; decide
    · fin_cases r
      · revert hce; decide
      · exact hqr rfl
      · have h0 := hbg 0 (by decide) (by decide) (by decide)
        have h4 := hbg 4 (by decide) (by decide) (by decide)
        norm_num [m] at h0 h4; linarith
      · exact hpr rfl
      · revert hce; decide
  rcases hsym with ⟨_, _, _, (⟨hm12, hc⟩ | ⟨hm23, hc⟩ | ⟨hm13, hc⟩)⟩
  · exact hcheck i₁ i₂ i₃ h12 h23 h13 heq hm12 hc
  · exact hcheck i₂ i₃ i₁ h23 h13.symm h12.symm
      (fun k hk2 hk3 hk1 ↦ heq k hk1 hk2 hk3) hm23 hc
  · exact hcheck i₁ i₃ i₂ h13 h23.symm h12
      (fun k hk1 hk3 hk2 ↦ heq k hk1 hk2 hk3) hm13 hc

/-- Non-vacuity witness (`n = 5`, pairwise distinct special masses `2, 3, 4` and background `1`):
all hypotheses of `thm:threeunequal` hold jointly and yield both $\mathcal{CC}_0$ and planar
nonexistence. -/
theorem exists_threeSpecial_not_symm_pairwise_ne_five :
    ∃ (m : Fin 5 → ℝ),
      (∀ k, 0 < m k) ∧ IsThreeSpecialMasses m ∧ ¬ IsThreeSpecialMassesOrderedSymmetrically m ∧
        (∀ θ : Fin 5 → ℝ, ¬ IsCenteredCocircularCC 1 m θ) ∧
        (∀ q : Fin 5 → EuclideanSpace ℝ (Fin 2),
          ¬ IsCenteredCosphericalPowerLawCentralConfig 1 m q) := by
  let m : Fin 5 → ℝ := ![1, 2, 3, 1, 4]
  have hm : ∀ k, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  have hbg : ∀ k : Fin 5, k ≠ 1 → k ≠ 2 → k ≠ 4 → m k = 1 := fun k h1 h2 h4 ↦ by
    fin_cases k <;> simp_all [m]
  have hsp : IsThreeSpecialMasses m := isThreeSpecialMasses_iff.mpr
    ⟨1, 1, 2, 4, by decide, by decide, by decide,
      by norm_num [m], by norm_num [m], by norm_num [m], hbg⟩
  have hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m := by
    simpa using not_symm_comp_equiv_of_pairwise_ne (m := m) (c := 1)
      (i₁ := 1) (i₂ := 2) (i₃ := 4) ⟨by decide, by decide, by decide⟩
      ⟨by norm_num [m], by norm_num [m], by norm_num [m]⟩ hbg
      ⟨by norm_num [m], by norm_num [m], by norm_num [m]⟩ (Equiv.refl (Fin 5))
  refine ⟨m, hm, hsp, hns,
    fun θ ↦ not_isCenteredCocircularCC_of_threeSpecial_not_symm one_pos hm hsp hns,
    fun q ↦ not_isCenteredCospherical_of_threeSpecial_pairwise_ne one_pos hm
      ⟨by decide, by decide, by decide⟩ ⟨by norm_num [m], by norm_num [m], by norm_num [m]⟩
      hbg ⟨by norm_num [m], by norm_num [m], by norm_num [m]⟩⟩

/-- Non-vacuity witness (`n = 5`, two equal special masses `2, 2, 3` not ordered symmetrically,
`m = ![1, 2, 1, 2, 3]`): shows non-symmetric two-equal special-mass configurations exist and are
excluded from $\mathcal{CC}_0$. -/
theorem exists_threeSpecial_two_equal_not_symm_five :
    ∃ (m : Fin 5 → ℝ),
      (∀ k, 0 < m k) ∧ IsThreeSpecialMasses m ∧ ¬ IsThreeSpecialMassesOrderedSymmetrically m ∧
        (∀ θ : Fin 5 → ℝ, ¬ IsCenteredCocircularCC 1 m θ) := by
  let m : Fin 5 → ℝ := ![1, 2, 1, 2, 3]
  have hm : ∀ k, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  have hbg : ∀ k : Fin 5, k ≠ 1 → k ≠ 3 → k ≠ 4 → m k = 1 := fun k h1 h3 h4 ↦ by
    fin_cases k <;> simp_all [m]
  have hsp : IsThreeSpecialMasses m := isThreeSpecialMasses_iff.mpr
    ⟨1, 1, 3, 4, by decide, by decide, by decide,
      by norm_num [m], by norm_num [m], by norm_num [m], hbg⟩
  refine ⟨m, hm, hsp, fin5_not_symm_12123,
    fun θ ↦ not_isCenteredCocircularCC_of_threeSpecial_not_symm one_pos hm hsp fin5_not_symm_12123⟩

/-- Non-vacuity witness for `fig:symmetric` (`n = 5`, `m = ![1, 2, 2, 1, 3]`): `m_2 = m_3 = 2`
lie symmetrically around `m_5 = 3` (each separated from `m_5` by one body). -/
theorem exists_threeSpecial_ordered_symm_five :
    ∃ (m : Fin 5 → ℝ),
      (∀ k, 0 < m k) ∧ IsThreeSpecialMasses m ∧ IsThreeSpecialMassesOrderedSymmetrically m := by
  let m : Fin 5 → ℝ := ![1, 2, 2, 1, 3]
  refine ⟨m, fun k ↦ by fin_cases k <;> norm_num [m],
    isThreeSpecialMasses_iff.mpr
      ⟨1, 1, 2, 4, by decide, by decide, by decide, by norm_num [m], by norm_num [m],
        by norm_num [m], fun k h1 h2 h4 ↦ by fin_cases k <;> simp_all [m]⟩,
    isThreeSpecialMassesOrderedSymmetrically_iff.mpr
      ⟨1, 1, 2, 4, by decide, by decide, by decide, by norm_num [m], by norm_num [m],
        by norm_num [m], fun k h1 h2 h4 ↦ by fin_cases k <;> simp_all [m],
        (threeBodiesOrderedSymmetrically_iff_zmod m 1 2 4).mpr
          ⟨by decide, by decide, by decide, Or.inl ⟨by norm_num [m], by decide⟩⟩⟩⟩

/-- Sharpness witness (`n = 4`, equal masses): `(fun _ ↦ 1, regularAngle 4)` IS a centered
co-circular Newtonian central configuration, witnessing that non-equality of masses is essential
for nonexistence. -/
theorem regularAngle_four_isCenteredCocircularCC :
    IsCenteredCocircularCC 1 (fun _ : Fin 4 ↦ (1 : ℝ)) (regularAngle 4) ∧
      IsCentralConfig (fun _ : Fin 4 ↦ (1 : ℝ)) (circlePos (regularAngle 4)) ∧
      IsCocircularCenteredAtCircleCenter
        (fun _ : Fin 4 ↦ (1 : ℝ)) (circlePos (regularAngle 4)) := by
  have hord : IsCircleAngleOrder (regularAngle 4) := regularAngle_isCircleAngleOrder (by decide)
  have hpos0 : circlePos (regularAngle 4) 0 = WithLp.toLp 2 ![0, 1] := by
    have ha : regularAngle 4 0 = π / 2 := by simp [regularAngle_apply]; ring
    ext j; fin_cases j
    · change circlePos (regularAngle 4) 0 0 = 0
      rw [circlePos_apply_zero, ha, Real.cos_pi_div_two]
    · change circlePos (regularAngle 4) 0 1 = 1
      rw [circlePos_apply_one, ha, Real.sin_pi_div_two]
  have hpos1 : circlePos (regularAngle 4) 1 = WithLp.toLp 2 ![-1, 0] := by
    have ha : regularAngle 4 1 = π := by simp [regularAngle_apply]; ring
    ext j; fin_cases j
    · change circlePos (regularAngle 4) 1 0 = -1
      rw [circlePos_apply_zero, ha, Real.cos_pi]
    · change circlePos (regularAngle 4) 1 1 = 0
      rw [circlePos_apply_one, ha, Real.sin_pi]
  have hpos2 : circlePos (regularAngle 4) 2 = WithLp.toLp 2 ![0, -1] := by
    have ha : regularAngle 4 2 = π + π / 2 := by simp [regularAngle_apply]; ring
    ext j; fin_cases j
    · change circlePos (regularAngle 4) 2 0 = 0
      rw [circlePos_apply_zero, ha, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi]
      ring
    · change circlePos (regularAngle 4) 2 1 = -1
      rw [circlePos_apply_one, ha, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
  have hpos3 : circlePos (regularAngle 4) 3 = WithLp.toLp 2 ![1, 0] := by
    have ha : regularAngle 4 3 = 2 * π := by simp [regularAngle_apply]; ring
    ext j; fin_cases j
    · change circlePos (regularAngle 4) 3 0 = 1
      rw [circlePos_apply_zero, ha, Real.cos_two_pi]
    · change circlePos (regularAngle 4) 3 1 = 0
      rw [circlePos_apply_one, ha, Real.sin_two_pi]
  have hnorm_sq2 (u v : EuclideanSpace ℝ (Fin 2)) (h : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 2) :
      ‖u - v‖ ^ ((1 : ℝ) + 2) = 2 * Real.sqrt 2 := by
    have hn : ‖u - v‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [h]
    rw [hn, show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hnorm_sq4 (u v : EuclideanSpace ℝ (Fin 2)) (h : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 4) :
      ‖u - v‖ ^ ((1 : ℝ) + 2) = 8 := by
    have hn : ‖u - v‖ = 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [h, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hn, show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hd01 : ‖circlePos (regularAngle 4) 0 - circlePos (regularAngle 4) 1‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := hnorm_sq2 _ _ (by rw [hpos0, hpos1]; norm_num)
  have hd12 : ‖circlePos (regularAngle 4) 1 - circlePos (regularAngle 4) 2‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := hnorm_sq2 _ _ (by rw [hpos1, hpos2]; norm_num)
  have hd23 : ‖circlePos (regularAngle 4) 2 - circlePos (regularAngle 4) 3‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := hnorm_sq2 _ _ (by rw [hpos2, hpos3]; norm_num)
  have hd30 : ‖circlePos (regularAngle 4) 3 - circlePos (regularAngle 4) 0‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := hnorm_sq2 _ _ (by rw [hpos3, hpos0]; norm_num)
  have hd02 : ‖circlePos (regularAngle 4) 0 - circlePos (regularAngle 4) 2‖ ^ ((1 : ℝ) + 2) =
      8 := hnorm_sq4 _ _ (by rw [hpos0, hpos2]; norm_num)
  have hd13 : ‖circlePos (regularAngle 4) 1 - circlePos (regularAngle 4) 3‖ ^ ((1 : ℝ) + 2) =
      8 := hnorm_sq4 _ _ (by rw [hpos1, hpos3]; norm_num)
  have h10 : ‖circlePos (regularAngle 4) 1 - circlePos (regularAngle 4) 0‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := by rw [norm_sub_rev]; exact hd01
  have h21 : ‖circlePos (regularAngle 4) 2 - circlePos (regularAngle 4) 1‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := by rw [norm_sub_rev]; exact hd12
  have h32 : ‖circlePos (regularAngle 4) 3 - circlePos (regularAngle 4) 2‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := by rw [norm_sub_rev]; exact hd23
  have h03 : ‖circlePos (regularAngle 4) 0 - circlePos (regularAngle 4) 3‖ ^ ((1 : ℝ) + 2) =
      2 * Real.sqrt 2 := by rw [norm_sub_rev]; exact hd30
  have h20 : ‖circlePos (regularAngle 4) 2 - circlePos (regularAngle 4) 0‖ ^ ((1 : ℝ) + 2) =
      8 := by rw [norm_sub_rev]; exact hd02
  have h31 : ‖circlePos (regularAngle 4) 3 - circlePos (regularAngle 4) 1‖ ^ ((1 : ℝ) + 2) =
      8 := by rw [norm_sub_rev]; exact hd13
  let lam : ℝ := 1 / Real.sqrt 2 + 1 / 4
  have hk0 : (∑ j ∈ Finset.univ.erase (0 : Fin 4),
      ((1 : ℝ) / ‖circlePos (regularAngle 4) j - circlePos (regularAngle 4) 0‖ ^ ((1 : ℝ) + 2)) •
        (circlePos (regularAngle 4) j - circlePos (regularAngle 4) 0)) +
      (lam / 1) • circlePos (regularAngle 4) 0 = 0 := by
    have hu : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h10, h20, hd30, hpos0, hpos1, hpos2, hpos3]
    ext i; fin_cases i
    · simp [lam]
    · simp [lam]; ring
  have hk1 : (∑ j ∈ Finset.univ.erase (1 : Fin 4),
      ((1 : ℝ) / ‖circlePos (regularAngle 4) j - circlePos (regularAngle 4) 1‖ ^ ((1 : ℝ) + 2)) •
        (circlePos (regularAngle 4) j - circlePos (regularAngle 4) 1)) +
      (lam / 1) • circlePos (regularAngle 4) 1 = 0 := by
    have hu : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hd01, h21, h31, hpos0, hpos1, hpos2, hpos3]
    ext i; fin_cases i
    · simp [lam]; ring
    · simp [lam]
  have hk2 : (∑ j ∈ Finset.univ.erase (2 : Fin 4),
      ((1 : ℝ) / ‖circlePos (regularAngle 4) j - circlePos (regularAngle 4) 2‖ ^ ((1 : ℝ) + 2)) •
        (circlePos (regularAngle 4) j - circlePos (regularAngle 4) 2)) +
      (lam / 1) • circlePos (regularAngle 4) 2 = 0 := by
    have hu : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hd02, hd12, h32, hpos0, hpos1, hpos2, hpos3]
    ext i; fin_cases i
    · simp [lam]
    · simp [lam]; ring
  have hk3 : (∑ j ∈ Finset.univ.erase (3 : Fin 4),
      ((1 : ℝ) / ‖circlePos (regularAngle 4) j - circlePos (regularAngle 4) 3‖ ^ ((1 : ℝ) + 2)) •
        (circlePos (regularAngle 4) j - circlePos (regularAngle 4) 3)) +
      (lam / 1) • circlePos (regularAngle 4) 3 = 0 := by
    have hu : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h03, hd13, hd23, hpos0, hpos1, hpos2, hpos3]
    ext i; fin_cases i
    · simp [lam]; ring
    · simp [lam]
  have hcc : IsCenteredCocircularCC 1 (fun _ : Fin 4 ↦ (1 : ℝ)) (regularAngle 4) := by
    rw [isCenteredCocircularCC_iff]
    refine ⟨hord, lam, ?_⟩
    rw [isCenteredCosphericalPowerLawCentralConfigWith_zero_one_iff one_pos (by decide)
      (fun _ ↦ one_pos) (circlePos_norm _)]
    refine ⟨hord.isCollisionFree, fun k ↦ ?_⟩
    fin_cases k <;> [exact hk0; exact hk1; exact hk2; exact hk3]
  exact ⟨hcc, isCenteredCocircularCC_one_imp hcc⟩

end Witnesses

end Papers.arxiv_2407_04702
