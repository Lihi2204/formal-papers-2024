module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14634.Bounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary Parameter Hierarchy and Cases 1 and 2.1 of Theorem 1

This module defines the rational parameter hierarchy (`\eta`, `\delta_4`, `\delta_3`, `\delta`,
`\delta_1`, `\delta_2`, `\varepsilon`) and large-`n` threshold `n_0\text{Small}`, proves shared
trace-restriction and degree-counting helpers, and establishes Cases 1 and 2.1 of Section 2 of
Chakravarty and Mubayi.

## Main declarations
* `Papers.arxiv_2411_14634.ηParam`, `δ₄Param`, `δ₃Param`, `δParam`, `δ₁Param`, `δ₂Param`,
  `εParam`, `n₀Small` (with definitional unfolding lemmas `ηParam_def`, `δ₄Param_def`,
  `δ₃Param_def`, `δParam_def`, `δ₁Param_def`, `δ₂Param_def`, `εParam_def`, `n₀Small_def`):
  rational parameter hierarchy and large-`n` threshold.
* `Papers.arxiv_2411_14634.case1_lower_bound`: Case 1 (`a_1 < (1 - \delta)\sqrt{n}`).
* `Papers.arxiv_2411_14634.case2_1_lower_bound`: Case 2.1
  (`(1 + \delta_1)\sqrt{n} \le a_1 \le 10\sqrt{sn}`).

## Source correspondence
* Parameter hierarchy (`scover.tex`, lines 164–171): `ηParam`
  through `n₀Small`.
* Case 1 (`scover.tex`, lines 274–280): `case1_lower_bound`.
* Case 2.1 (`scover.tex`, lines 282–350): `case2_1_lower_bound`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

universe u

section Parameters

/-- Base scale parameter `\eta(s) = 1 / (1000 s^4)`. -/
noncomputable def ηParam (s : ℕ) : ℝ := 1 / (1000 * (s : ℝ) ^ 4)

/-- Parameter `\delta_4(s) = \eta(s)^2`. -/
noncomputable def δ₄Param (s : ℕ) : ℝ := (ηParam s) ^ 2

/-- Parameter `\delta_3(s) = \eta(s)`. -/
noncomputable def δ₃Param (s : ℕ) : ℝ := ηParam s

/-- Parameter `\delta(s) = \eta(s)^4`. -/
noncomputable def δParam (s : ℕ) : ℝ := (ηParam s) ^ 4

/-- Parameter `\delta_1(s) = \eta(s)^8`. -/
noncomputable def δ₁Param (s : ℕ) : ℝ := (ηParam s) ^ 8

/-- Parameter `\delta_2(s) = \eta(s)^{16}`. -/
noncomputable def δ₂Param (s : ℕ) : ℝ := (ηParam s) ^ 16

/-- Slack parameter `\varepsilon(s) = 1 / (10 s^2)`. -/
noncomputable def εParam (s : ℕ) : ℝ := 1 / (10 * (s : ℝ) ^ 2)

/-- Explicit threshold `n_0(s)` ensuring all asymptotic inequalities in Cases 1–3 hold. -/
def n₀Small (s n₀ : ℕ) : ℕ := max (2 * n₀) ((1000 * s ^ 4) ^ 40)

theorem ηParam_def (s : ℕ) : ηParam s = 1 / (1000 * (s : ℝ) ^ 4) := rfl
theorem δ₄Param_def (s : ℕ) : δ₄Param s = (ηParam s) ^ 2 := rfl
theorem δ₃Param_def (s : ℕ) : δ₃Param s = ηParam s := rfl
theorem δParam_def (s : ℕ) : δParam s = (ηParam s) ^ 4 := rfl
theorem δ₁Param_def (s : ℕ) : δ₁Param s = (ηParam s) ^ 8 := rfl
theorem δ₂Param_def (s : ℕ) : δ₂Param s = (ηParam s) ^ 16 := rfl
theorem εParam_def (s : ℕ) : εParam s = 1 / (10 * (s : ℝ) ^ 2) := rfl
theorem n₀Small_def (s n₀ : ℕ) : n₀Small s n₀ = max (2 * n₀) ((1000 * s ^ 4) ^ 40) := rfl

theorem hs_real {s : ℕ} (hs : 3 ≤ s) : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs

theorem hs1_pos {s : ℕ} (hs : 3 ≤ s) : (0 : ℝ) < (s : ℝ) - 1 := by
  have := hs_real hs; linarith

theorem hs2_pos {s : ℕ} (hs : 3 ≤ s) : (0 : ℝ) < (s : ℝ) - 2 := by
  have := hs_real hs; linarith

theorem η_pos {s : ℕ} (hs : 3 ≤ s) : 0 < ηParam s := by
  have := hs_real hs; unfold ηParam; positivity

theorem η_lt_small {s : ℕ} (hs : 3 ≤ s) : ηParam s < 1 / 80000 := by
  have hs3 := hs_real hs
  have hpow : (81 : ℝ) ≤ (s : ℝ) ^ 4 := by
    have : (3 : ℝ) ^ 4 ≤ (s : ℝ) ^ 4 := by gcongr
    linarith
  unfold ηParam
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem δ_hierarchy {s : ℕ} (hs : 3 ≤ s) :
    0 < δ₂Param s ∧ δ₂Param s ≤ (ηParam s) ^ 13 * (δ₃Param s * δ₄Param s) ∧
    0 < δ₁Param s ∧ δ₁Param s ≤ (ηParam s) ^ 6 * δ₄Param s ∧
    0 < δParam s ∧ δParam s = δ₃Param s * (δ₃Param s * δ₄Param s) ∧
    0 < δ₄Param s ∧ δ₄Param s = (ηParam s) ^ 2 ∧
    0 < δ₃Param s ∧ δ₃Param s = ηParam s ∧
    δParam s ≤ 1 / 2 ∧ δ₃Param s * (s : ℝ) ≤ 1 / 1000 ∧ δ₄Param s * (s : ℝ) ≤ 1 / 1000 := by
  have hη0 := η_pos hs
  have hη1 := η_lt_small hs
  have hs3 := hs_real hs
  have hpow : (1 : ℝ) ≤ (s : ℝ) ^ 3 := by
    have : (3 : ℝ) ^ 3 ≤ (s : ℝ) ^ 3 := by gcongr
    linarith
  have hηs : ηParam s * (s : ℝ) ≤ 1 / 1000 := by
    unfold ηParam
    calc 1 / (1000 * (s : ℝ) ^ 4) * (s : ℝ)
        = 1 / (1000 * (s : ℝ) ^ 3) := by field_simp
      _ ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · unfold δ₂Param; positivity
  · unfold δ₂Param δ₃Param δ₄Param; nlinarith [pow_pos hη0 13]
  · unfold δ₁Param; positivity
  · unfold δ₁Param δ₄Param; nlinarith [pow_pos hη0 6]
  · unfold δParam; positivity
  · unfold δParam δ₃Param δ₄Param; ring
  · unfold δ₄Param; positivity
  · unfold δ₃Param; positivity
  · unfold δParam
    have : (ηParam s) ^ 4 ≤ (1 / 80000 : ℝ) ^ 4 := by gcongr
    linarith
  · simpa [δ₃Param] using hηs
  · unfold δ₄Param; nlinarith [sq_nonneg (ηParam s)]

theorem sqrt_n_large {s n₀ n : ℕ} (hn : n₀Small s n₀ ≤ n) :
    ((1000 * (s : ℝ) ^ 4) ^ 20) ≤ Real.sqrt n ∧
    ((1000 * (s : ℝ) ^ 4) ^ 40) ≤ (n : ℝ) := by
  have h1 : (1000 * s ^ 4) ^ 40 ≤ n := le_trans (le_max_right _ _) hn
  have h1r : ((1000 * (s : ℝ) ^ 4) ^ 40) ≤ (n : ℝ) := by exact_mod_cast h1
  refine ⟨?_, h1r⟩
  have hsq : (((1000 * (s : ℝ) ^ 4) ^ 20)) ^ 2 ≤ (n : ℝ) := by
    calc (((1000 * (s : ℝ) ^ 4) ^ 20)) ^ 2 = (1000 * (s : ℝ) ^ 4) ^ 40 := by ring
      _ ≤ (n : ℝ) := h1r
  exact Real.le_sqrt_of_sq_le hsq

theorem inv_sqrt_n_le_δ₂ {s n₀ n : ℕ} (hs : 3 ≤ s) (hn : n₀Small s n₀ ≤ n) :
    (1000 * (s : ℝ) ^ 4) ^ 4 / Real.sqrt n ≤ δ₂Param s := by
  obtain ⟨hsq, _⟩ := sqrt_n_large hn
  have hs3 := hs_real hs
  have hbase : (0 : ℝ) < (1000 * (s : ℝ) ^ 4) ^ 20 := by positivity
  have hsq_pos : 0 < Real.sqrt n := lt_of_lt_of_le hbase hsq
  rw [div_le_iff₀ hsq_pos]
  calc (1000 * (s : ℝ) ^ 4) ^ 4
      = δ₂Param s * (1000 * (s : ℝ) ^ 4) ^ 20 := by unfold δ₂Param ηParam; field_simp
    _ ≤ δ₂Param s * Real.sqrt n := by
          gcongr
          unfold δ₂Param ηParam; positivity

theorem n_pos_of_large {s n₀ n : ℕ} (hs : 3 ≤ s) (hn : n₀Small s n₀ ≤ n) :
    (0 : ℝ) < (n : ℝ) := by
  have hs3 := hs_real hs
  have h2 := (sqrt_n_large hn).2
  have : (0 : ℝ) < (1000 * (s : ℝ) ^ 4) ^ 40 := by positivity
  linarith

theorem hn_bounds_5_cond {s n₀ n : ℕ} (hs : 3 ≤ s) (hn : n₀Small s n₀ ≤ n) :
    max (2 * n₀) 3 ≤ n ∧ 2 * (s : ℝ) < (1 - δParam s) * Real.sqrt n := by
  have hs3 := hs_real hs
  have h2n₀ : 2 * n₀ ≤ n := le_trans (le_max_left _ _) hn
  have h3 : 3 ≤ n := by
    have h1 : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s (by omega)
    have h2 : 3 ≤ 1000 * s ^ 4 := by omega
    have h3' : 1000 * s ^ 4 ≤ (1000 * s ^ 4) ^ 40 := Nat.le_self_pow (by decide) _
    exact le_trans (le_trans h2 h3') (le_trans (le_max_right _ _) hn)
  refine ⟨max_le h2n₀ h3, ?_⟩
  have hδhalf := (δ_hierarchy hs).2.2.2.2.2.2.2.2.2.2.1
  have hsq := (sqrt_n_large hn).1
  have hpow : 10 * (s : ℝ) ≤ (1000 * (s : ℝ) ^ 4) ^ 20 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := by
      have : (3 : ℝ) ^ 3 ≤ (s : ℝ) ^ 3 := by gcongr
      linarith
    have hbase : 10 * (s : ℝ) ≤ 1000 * (s : ℝ) ^ 4 := by nlinarith
    exact le_trans hbase (le_self_pow₀ (by nlinarith) (by decide))
  nlinarith only [hs3, hδhalf, hsq, hpow]

theorem s_sq_le_s4 {s : ℕ} (hs : 3 ≤ s) :
    (1 : ℝ) ≤ (s : ℝ) ^ 2 ∧ (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := by
  have hs3 := hs_real hs
  have h2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs3]
  exact ⟨h2, by nlinarith only [h2, show (s : ℝ) ^ 4 = (s : ℝ) ^ 2 * (s : ℝ) ^ 2 by ring]⟩

theorem poly_le_1000_s4 {s : ℕ} (hs : 3 ≤ s) {c : ℝ} (hc : c ≤ 1000 * (s : ℝ) ^ 4) :
    c ≤ (1000 * (s : ℝ) ^ 4) ^ 4 := by
  have hs3 := hs_real hs
  have hs4 := (s_sq_le_s4 hs).2
  exact le_trans hc (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide))

end Parameters

section Helpers

variable {V : Type u} [DecidableEq V]

theorem two_mul_choose_two_real (k : ℕ) :
    2 * ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := by
  have h2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have h2r : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2r
    linarith

theorem choose_two_real_le_half_sq (k : ℕ) :
    ((k.choose 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith [two_mul_choose_two_real k]

theorem sum_choose_two_restrictCover_eq {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) (Y : Finset V) :
    ∑ B ∈ restrictCover L Y, ((B.card.choose 2 : ℕ) : ℝ) =
      ∑ A ∈ L, (((A ∩ Y).card.choose 2 : ℕ) : ℝ) := by
  have heq : restrictCover L Y =
      (L.filter fun A ↦ 2 ≤ (A ∩ Y).card).image fun A ↦ A ∩ Y := by
    ext B
    rw [mem_restrictCover]
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨A, hA, hB⟩, h2⟩ ↦ ⟨A, ⟨hA, hB ▸ h2⟩, hB⟩,
      fun ⟨A, ⟨hA, h2⟩, hB⟩ ↦ ⟨⟨A, hA, hB⟩, hB ▸ h2⟩⟩
  rw [heq, Finset.sum_image]
  · refine Finset.sum_filter_of_ne fun A _ hne ↦ ?_
    by_contra hlt
    exact hne (by simp [Nat.choose_eq_zero_of_lt (by omega : (A ∩ Y).card < 2)])
  · simpa only [Finset.coe_filter] using injOn_inter_of_pairwise_inter_le_one hlin Y

theorem sum_choose_two_nbhd_ge {s : ℕ} (hs : 3 ≤ s) {X : Finset V}
    {L : Finset (Finset V)} (hL : IsSCover s X L) (v : V) :
    let P : Finset V := (lineNbhd L v).biUnion id
    (P.card : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (P.card : ℝ) / 2 ≤
      ∑ A ∈ L, (((A ∩ P).card.choose 2 : ℕ) : ℝ) := by
  intro P
  have hPX : P ⊆ X := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    exact hL.1 A (mem_lineNbhd.mp hA).1 hxA
  have hscov : IsSCover s P (restrictCover L P) := by
    refine isSCover_restrictCover hL.2.1 fun S hSP hScard ↦ ?_
    obtain ⟨A, hAL, h2⟩ := hL.2.2 S (hSP.trans hPX) hScard
    exact ⟨A, hAL, h2⟩
  rw [← sum_choose_two_restrictCover_eq hL.2.1 P]
  exact lemma_bounds_4 (by omega : 2 ≤ s) rfl hscov

theorem sum_choose_two_outside_nbhd_ge {s : ℕ} (hs : 3 ≤ s) {X : Finset V}
    {L : Finset (Finset V)} (hL : IsSCover s X L) {v : V} (hvX : v ∈ X)
    (hdeg_pos : 1 ≤ lineDegree L v) :
    let Q : Finset V := X \ (lineNbhd L v).biUnion id
    (Q.card : ℝ) ^ 2 / (2 * ((s : ℝ) - 2)) - (Q.card : ℝ) / 2 ≤
      ∑ A ∈ L, (((A ∩ Q).card.choose 2 : ℕ) : ℝ) := by
  intro Q
  have hscov : IsSCover (s - 1) Q (restrictCover L Q) := by
    refine isSCover_restrictCover hL.2.1 fun S hSQ hScard ↦ ?_
    have hv_not_S : v ∉ S := by
      intro hvS
      have hvQ := hSQ hvS
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at hvQ
      push Not at hvQ
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hdeg_pos
      have hA' := mem_lineNbhd.mp hA
      exact hvQ.2 A (mem_lineNbhd.mpr ⟨hA'.1, hA'.2⟩) hA'.2
    have hcard : (insert v S).card = s := by
      rw [Finset.card_insert_of_notMem hv_not_S, hScard]; omega
    obtain ⟨A, hAL, h2⟩ := hL.2.2 (insert v S)
      (Finset.insert_subset hvX (hSQ.trans Finset.sdiff_subset)) hcard
    have hv_not_A : v ∉ A := by
      intro hvA
      obtain ⟨x, hxS, y, hyS, hxy, hxA, hyA⟩ := two_le_card_inter_iff.mp h2
      have hne_v : x ≠ v ∨ y ≠ v := by
        by_cases hxv : x = v
        · right; intro hyv; exact hxy (hxv.trans hyv.symm)
        · left; exact hxv
      rcases hne_v with hxv | hyv
      · have hxQ := hSQ (by simp [Finset.mem_insert] at hxS; exact hxS.resolve_left hxv)
        rw [Finset.mem_sdiff, Finset.mem_biUnion] at hxQ
        push Not at hxQ
        exact hxQ.2 A (mem_lineNbhd.mpr ⟨hAL, hvA⟩) hxA
      · have hyQ := hSQ (by simp [Finset.mem_insert] at hyS; exact hyS.resolve_left hyv)
        rw [Finset.mem_sdiff, Finset.mem_biUnion] at hyQ
        push Not at hyQ
        exact hyQ.2 A (mem_lineNbhd.mpr ⟨hAL, hvA⟩) hyA
    have heq_inter : insert v S ∩ A = S ∩ A := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun h ↦ hv_not_A (h ▸ h2), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    rw [heq_inter] at h2
    exact ⟨A, hAL, h2⟩
  have hb4 := lemma_bounds_4 (by omega : 2 ≤ s - 1) rfl hscov
  have hs_sub : (((s - 1 : ℕ) : ℝ) - 1) = (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
  rw [hs_sub] at hb4
  rw [← sum_choose_two_restrictCover_eq hL.2.1 Q]
  exact hb4

theorem exists_max_line {s n₀ n : ℕ} (hs : 3 ≤ s) (hn_large : n₀Small s n₀ ≤ n)
    {X : Finset V} (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover s X L) :
    ∃ A₁ ∈ L, (∀ A ∈ L, A.card ≤ A₁.card) ∧ 2 ≤ A₁.card := by
  have hsn : s ≤ n := by
    have h1 : 1 ≤ s ^ 3 := Nat.one_le_pow 3 s (by omega)
    have h2 : s ≤ 1000 * s ^ 4 := by
      calc s = 1 * s := (one_mul s).symm
        _ ≤ s ^ 3 * s := Nat.mul_le_mul_right s h1
        _ = s ^ 4 := by ring
        _ ≤ 1000 * s ^ 4 := by omega
    have h3 : 1000 * s ^ 4 ≤ (1000 * s ^ 4) ^ 40 := Nat.le_self_pow (by decide) _
    exact le_trans (le_trans h2 h3) (le_trans (le_max_right _ _) hn_large)
  obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq (hn ▸ hsn)
  obtain ⟨A₀, hA₀L, h2⟩ := hL.2.2 S hSX hScard
  obtain ⟨A₁, hA₁L, hA₁_max⟩ := Finset.exists_max_image L (fun A ↦ A.card) ⟨A₀, hA₀L⟩
  have hA₁_ge2 : 2 ≤ A₁.card :=
    le_trans h2 (le_trans (Finset.card_le_card Finset.inter_subset_right) (hA₁_max A₀ hA₀L))
  exact ⟨A₁, hA₁L, hA₁_max, hA₁_ge2⟩

end Helpers

section Case1And2Setup

variable {V : Type u} [DecidableEq V]

/-- **Case 1** (`scover.tex`, lines 274–280): if the maximum line size satisfies
`a_1 < (1 - \delta)\sqrt{n}`, then `|\mathcal{L}| > (n - 1)/(s - 1) + s - 1`. -/
theorem case1_lower_bound {s n₀ n : ℕ} (hs : 3 ≤ s) (hn_large : n₀Small s n₀ ≤ n)
    {X : Finset V} {L : Finset (Finset V)} (hn : X.card = n) (hL : IsSCover s X L)
    {A₁ : Finset V} (hA₁_max : ∀ A ∈ L, A.card ≤ A₁.card)
    (ha₁_lt : (A₁.card : ℝ) < (1 - δParam s) * Real.sqrt n) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
  have hs1 := hs1_pos hs
  have hs3 := hs_real hs
  have hn_pos := n_pos_of_large hs hn_large
  have hδ0 := (δ_hierarchy hs).2.2.2.2.1
  have hδhalf := (δ_hierarchy hs).2.2.2.2.2.2.2.2.2.2.1
  have hb4 := lemma_bounds_4 (by omega : 2 ≤ s) hn hL
  have hsum_le : ∑ A ∈ L, ((A.card.choose 2 : ℕ) : ℝ) ≤
      (L.card : ℝ) * ((1 - δParam s) ^ 2 * (n : ℝ) / 2) := by
    calc ∑ A ∈ L, ((A.card.choose 2 : ℕ) : ℝ)
        ≤ ∑ _ ∈ L, ((1 - δParam s) ^ 2 * (n : ℝ) / 2) := by
          refine Finset.sum_le_sum fun A hA ↦ ?_
          have hA_le : (A.card : ℝ) ≤ (1 - δParam s) * Real.sqrt n :=
            le_trans (by exact_mod_cast hA₁_max A hA) (le_of_lt ha₁_lt)
          have hA_sq : (A.card : ℝ) ^ 2 ≤ ((1 - δParam s) * Real.sqrt n) ^ 2 := by gcongr
          rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at hA_sq
          linarith [choose_two_real_le_half_sq A.card]
      _ = (L.card : ℝ) * ((1 - δParam s) ^ 2 * (n : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb : (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (n : ℝ) / 2 ≤
      (L.card : ℝ) * ((1 - δParam s) ^ 2 * (n : ℝ) / 2) := le_trans hb4 hsum_le
  have hmul_s : (n : ℝ) * ((n : ℝ) - ((s : ℝ) - 1)) ≤
      (L.card : ℝ) * ((s : ℝ) - 1) * (1 - δParam s) ^ 2 * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * ((s : ℝ) - 1))
    have hdiv : 2 * ((s : ℝ) - 1) * ((n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1))) = (n : ℝ) ^ 2 := by
      field_simp
    linarith [show 2 * ((s : ℝ) - 1) * ((n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (n : ℝ) / 2) =
      2 * ((s : ℝ) - 1) * ((n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1))) - ((s : ℝ) - 1) * (n : ℝ) by ring,
      show 2 * ((s : ℝ) - 1) * ((L.card : ℝ) * ((1 - δParam s) ^ 2 * (n : ℝ) / 2)) =
      (L.card : ℝ) * ((s : ℝ) - 1) * (1 - δParam s) ^ 2 * (n : ℝ) by ring]
  have hcancel_n : (n : ℝ) - ((s : ℝ) - 1) ≤ (L.card : ℝ) * ((s : ℝ) - 1) * (1 - δParam s) ^ 2 :=
    le_of_mul_le_mul_right (by linarith) hn_pos
  have hL_nonneg : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
  have hsq_lt : (1 - δParam s) ^ 2 ≤ 1 - δParam s := by nlinarith only [hδ0, hδhalf]
  have hstep1 : (n : ℝ) - ((s : ℝ) - 1) ≤ (L.card : ℝ) * ((s : ℝ) - 1) * (1 - δParam s) :=
    le_trans hcancel_n (mul_le_mul_of_nonneg_left hsq_lt (by positivity))
  have hδn : 2 * (s : ℝ) ^ 2 < δParam s * (n : ℝ) := by
    have h2 := (sqrt_n_large hn_large).2
    have hpow : (1000 * (s : ℝ) ^ 4) ^ 4 * (2 * (s : ℝ) ^ 2) < (1000 * (s : ℝ) ^ 4) ^ 40 := by
      have hs4 := (s_sq_le_s4 hs).2
      have h1 : 2 * (s : ℝ) ^ 2 < (1000 * (s : ℝ) ^ 4) ^ 36 := by
        have hlt : 2 * (s : ℝ) ^ 2 < 1000 * (s : ℝ) ^ 4 := by nlinarith only [hs3, hs4]
        exact lt_of_lt_of_le hlt (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide))
      calc (1000 * (s : ℝ) ^ 4) ^ 4 * (2 * (s : ℝ) ^ 2)
          < (1000 * (s : ℝ) ^ 4) ^ 4 * (1000 * (s : ℝ) ^ 4) ^ 36 := by gcongr
        _ = (1000 * (s : ℝ) ^ 4) ^ 40 := by ring
    unfold δParam ηParam
    rw [div_pow, one_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith only [h2, hpow]
  have hs_le_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs3]
  have hLs_nn : 0 ≤ (L.card : ℝ) * ((s : ℝ) - 1) := by positivity
  have hLs_ge : (n : ℝ) - ((s : ℝ) - 1) ≤ (L.card : ℝ) * ((s : ℝ) - 1) := by
    nlinarith only [hstep1, hLs_nn, hδ0]
  have hn_gt_s : (s : ℝ) - 1 < (n : ℝ) := by nlinarith only [hδn, hδhalf, hs3, hs_le_sq]
  have hL_ge1 : 1 ≤ (L.card : ℝ) := by
    have hpos : (0 : ℝ) < (L.card : ℝ) * ((s : ℝ) - 1) := by linarith only [hLs_ge, hn_gt_s]
    have : 0 < L.card := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hpos
    exact_mod_cast this
  rw [div_add', div_lt_iff₀ hs1]
  · have hδ_Ls : δParam s * ((n : ℝ) - ((s : ℝ) - 1)) ≤ δParam s * ((L.card : ℝ) * ((s : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hLs_ge (le_of_lt hδ0)
    have hexpand : (L.card : ℝ) * ((s : ℝ) - 1) =
        (L.card : ℝ) * ((s : ℝ) - 1) * (1 - δParam s) +
          δParam s * ((L.card : ℝ) * ((s : ℝ) - 1)) := by ring
    nlinarith only [hstep1, hδn, hδ_Ls, hexpand, hs3, hs_le_sq, hδ0, hδhalf]
  · exact ne_of_gt hs1

/-- Shared structural and degree bounds in Case 2 (`(1 - \delta)\sqrt{n} \le a_1 \le 10\sqrt{sn}`)
under the contradiction assumption `|\mathcal{L}| \le (n - 1)/(s - 1) + s - 1`. -/
theorem case2_setup {s n₀ n : ℕ} (hs : 3 ≤ s) (hind : IndHyp.{u} (s - 1) n₀)
    (hn_large : n₀Small s n₀ ≤ n) {X : Finset V} {L : Finset (Finset V)}
    (hn : X.card = n) (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {A₁ : Finset V} (hA₁ : A₁ ∈ L) (hA₁_max : ∀ A ∈ L, A.card ≤ A₁.card)
    (ha₁_ge : (1 - δParam s) * Real.sqrt n ≤ (A₁.card : ℝ))
    (ha₁_le : (A₁.card : ℝ) ≤ 10 * Real.sqrt ((s : ℝ) * (n : ℝ)))
    {v : V} (hvA₁ : v ∈ A₁) (hd_min : ∀ w ∈ A₁, lineDegree L v ≤ lineDegree L w)
    (hL_le : (L.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1)) :
    s + 2 < lineDegree L v ∧
    ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) - 1 ≤ (lineDegree L v : ℝ) ∧
    (lineDegree L v : ℝ) ≤
      ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) + ((s : ℝ) - 2) / (A₁.card : ℝ) + 1 ∧
    (lineDegree L v : ℝ) ≤
      Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) + δ₂Param s + 1 ∧
    (n : ℝ) / ((s : ℝ) - 1) ≤ (((lineNbhd L v).biUnion id).card : ℝ) := by
  have hs1 := hs1_pos hs
  have hs2 := hs2_pos hs
  have hs3 := hs_real hs
  have hn_pos := n_pos_of_large hs hn_large
  have hsq_pos : 0 < Real.sqrt n := by
    have : (0 : ℝ) < (1000 * (s : ℝ) ^ 4) ^ 20 := by
      have : (0 : ℝ) < (s : ℝ) := by linarith only [hs3]
      positivity
    exact lt_of_lt_of_le this (sqrt_n_large hn_large).1
  have hδ0 := (δ_hierarchy hs).2.2.2.2.1
  have hδhalf := (δ_hierarchy hs).2.2.2.2.2.2.2.2.2.2.1
  have ha₁_pos : (0 : ℝ) < (A₁.card : ℝ) := by
    have : (0 : ℝ) < (1 - δParam s) * Real.sqrt n := mul_pos (by linarith only [hδhalf]) hsq_pos
    linarith only [ha₁_ge, this]
  have ha₁_nat_pos : 0 < A₁.card := by exact_mod_cast ha₁_pos
  have hdiv_pos : 0 < (s - 1) * A₁.card := Nat.mul_pos (by omega) ha₁_nat_pos
  let q := ((n - 1) + (s - 1) * (s - 2)) / ((s - 1) * A₁.card)
  let r := ((n - 1) + (s - 1) * (s - 2)) % ((s - 1) * A₁.card)
  have hqr : (n - 1) + (s - 1) * (s - 2) = ((s - 1) * A₁.card) * q + r :=
    (Nat.div_add_mod _ _).symm
  have hr : r < (s - 1) * A₁.card := Nat.mod_lt _ hdiv_pos
  obtain ⟨hb5_1, hb5_2⟩ := hn_bounds_5_cond hs hn_large
  have hd_cases : lineDegree L v = q ∨ lineDegree L v = q + 1 := by
    by_contra hneither
    push Not at hneither
    linarith [lemma_bounds_5 hs hind hδ0 hδhalf hb5_1 hb5_2 hn hL hmax hA₁ hA₁_max ha₁_ge
      hvA₁ hd_min hqr hr hneither.1 hneither.2]
  have hn1 : 1 ≤ n := by have : 3 ≤ n := le_trans (le_max_right _ _) hb5_1; omega
  have hqr_real : ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2) =
      ((s : ℝ) - 1) * (A₁.card : ℝ) * (q : ℝ) + (r : ℝ) := by
    have hcast : (((n - 1) + (s - 1) * (s - 2) : ℕ) : ℝ) =
        ((((s - 1) * A₁.card) * q + r : ℕ) : ℝ) := by exact_mod_cast hqr
    push_cast [Nat.cast_sub hn1, Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_sub (by omega : 2 ≤ s)] at hcast
    exact hcast
  have hr_real : (r : ℝ) < ((s : ℝ) - 1) * (A₁.card : ℝ) := by
    have hcast : ((r : ℕ) : ℝ) < (((s - 1) * A₁.card : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast [Nat.cast_sub (by omega : 1 ≤ s)] at hcast
    exact hcast
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hd_ge_q : (q : ℝ) ≤ (lineDegree L v : ℝ) := by
    rcases hd_cases with h | h <;> rw [h]; simp
  have hd_le_q1 : (lineDegree L v : ℝ) ≤ (q : ℝ) + 1 := by
    rcases hd_cases with h | h <;> rw [h] <;> simp
  have hd_low : ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) - 1 ≤ (lineDegree L v : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith only [hqr_real, hr_real, hd_ge_q, hs1, hs2]
  have hd_gt_s2 : s + 2 < lineDegree L v := by
    have hsq := (sqrt_n_large hn_large).1
    have hsn : Real.sqrt ((s : ℝ) * (n : ℝ)) = Real.sqrt s * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    have hsqrt_s : Real.sqrt s ≤ (s : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [hs3]⟩
    have ha₁_bound : (A₁.card : ℝ) ≤ 10 * (s : ℝ) * Real.sqrt n := by
      rw [hsn] at ha₁_le; nlinarith only [ha₁_le, hsqrt_s, hsq_pos]
    have hbig : ((s : ℝ) + 3) * (((s : ℝ) - 1) * (A₁.card : ℝ)) < (n : ℝ) - 1 := by
      have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
        (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
      have hs4 := (s_sq_le_s4 hs).2
      have hdom : ((s : ℝ) + 3) * ((s : ℝ) - 1) * (10 * (s : ℝ)) + 1 ≤ Real.sqrt n := by
        have h1 : ((s : ℝ) + 3) * ((s : ℝ) - 1) * (10 * (s : ℝ)) + 1 ≤ 1000 * (s : ℝ) ^ 4 := by
          have : ((s : ℝ) + 3) * ((s : ℝ) - 1) ≤ 2 * (s : ℝ) ^ 2 := by nlinarith only [hs3]
          nlinarith only [this, hs3, hs4]
        exact le_trans h1 (le_trans (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide)) hsq)
      have hprod_pos : 0 < ((s : ℝ) + 3) * ((s : ℝ) - 1) * (10 * (s : ℝ)) := by
        have : (0 : ℝ) < (s : ℝ) := by linarith only [hs3]
        positivity
      have h1_lt_sq : 1 < Real.sqrt n := by linarith only [hdom, hprod_pos]
      calc ((s : ℝ) + 3) * (((s : ℝ) - 1) * (A₁.card : ℝ))
          ≤ ((s : ℝ) + 3) * (((s : ℝ) - 1) * (10 * (s : ℝ) * Real.sqrt n)) := by gcongr
        _ = (((s : ℝ) + 3) * ((s : ℝ) - 1) * (10 * (s : ℝ))) * Real.sqrt n := by ring
        _ ≤ (Real.sqrt n - 1) * Real.sqrt n := by gcongr; linarith only [hdom]
        _ = Real.sqrt n * Real.sqrt n - Real.sqrt n := by ring
        _ = (n : ℝ) - Real.sqrt n := by rw [← hn_eq]
        _ < (n : ℝ) - 1 := by linarith only [h1_lt_sq]
    have hd_real_gt : (s : ℝ) + 2 < (lineDegree L v : ℝ) := by
      have : (s : ℝ) + 3 < ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; exact hbig
      linarith only [this, hd_low]
    have hcast : ((s + 2 : ℕ) : ℝ) < (lineDegree L v : ℝ) := by push_cast; exact hd_real_gt
    exact_mod_cast hcast
  have hd_up1 : (lineDegree L v : ℝ) ≤
      ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) + ((s : ℝ) - 2) / (A₁.card : ℝ) + 1 := by
    have hq_le : (q : ℝ) ≤
        ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) + ((s : ℝ) - 2) / (A₁.card : ℝ) := by
      have h1 : ((s : ℝ) - 1) * (A₁.card : ℝ) * (q : ℝ) ≤
          ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2) := by linarith only [hqr_real, hr_nonneg]
      calc (q : ℝ) ≤ (((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2)) /
              (((s : ℝ) - 1) * (A₁.card : ℝ)) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith only [h1])
        _ = ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) + ((s : ℝ) - 2) / (A₁.card : ℝ) := by
              field_simp
    linarith only [hd_le_q1, hq_le]
  have hd_up2 : (lineDegree L v : ℝ) ≤
      Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) + δ₂Param s + 1 := by
    have hterm1 : ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) ≤
        Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) := by
      have hden2 : 0 < (1 - δParam s) * ((s : ℝ) - 1) :=
        mul_pos (by linarith only [hδhalf]) hs1
      rw [div_le_div_iff₀ (by positivity) hden2]
      have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
        (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
      calc ((n : ℝ) - 1) * ((1 - δParam s) * ((s : ℝ) - 1))
          ≤ (Real.sqrt n * Real.sqrt n) * ((1 - δParam s) * ((s : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hn_eq]) (le_of_lt hden2)
        _ = Real.sqrt n * (((s : ℝ) - 1) * ((1 - δParam s) * Real.sqrt n)) := by ring
        _ ≤ Real.sqrt n * (((s : ℝ) - 1) * (A₁.card : ℝ)) := by gcongr
    have hterm2 : ((s : ℝ) - 2) / (A₁.card : ℝ) ≤ δ₂Param s := by
      have hinv := inv_sqrt_n_le_δ₂ hs hn_large
      have h1 : ((s : ℝ) - 2) / (A₁.card : ℝ) ≤
          (1000 * (s : ℝ) ^ 4) ^ 4 / Real.sqrt n := by
        rw [div_le_div_iff₀ ha₁_pos hsq_pos]
        have hs_le4 : (s : ℝ) - 2 ≤ (1 - δParam s) * ((1000 * (s : ℝ) ^ 4) ^ 4) := by
          have hs4 := (s_sq_le_s4 hs).2
          have hpow := poly_le_1000_s4 hs (le_rfl : 1000 * (s : ℝ) ^ 4 ≤ 1000 * (s : ℝ) ^ 4)
          have hpos4 : (0 : ℝ) ≤ (1000 * (s : ℝ) ^ 4) ^ 4 := by positivity
          have hhalf : 1 / 2 ≤ 1 - δParam s := by linarith only [hδhalf]
          have hmul_half : (1 / 2) * ((1000 * (s : ℝ) ^ 4) ^ 4) ≤
              (1 - δParam s) * ((1000 * (s : ℝ) ^ 4) ^ 4) :=
            mul_le_mul_of_nonneg_right hhalf hpos4
          have h500 : (s : ℝ) - 2 ≤ (1 / 2) * ((1000 * (s : ℝ) ^ 4) ^ 4) := by
            nlinarith only [hs3, hs4, hpow]
          linarith only [h500, hmul_half]
        calc ((s : ℝ) - 2) * Real.sqrt n
            ≤ ((1 - δParam s) * ((1000 * (s : ℝ) ^ 4) ^ 4)) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right hs_le4 (le_of_lt hsq_pos)
          _ = (1000 * (s : ℝ) ^ 4) ^ 4 * ((1 - δParam s) * Real.sqrt n) := by ring
          _ ≤ (1000 * (s : ℝ) ^ 4) ^ 4 * (A₁.card : ℝ) :=
              mul_le_mul_of_nonneg_left ha₁_ge (by positivity)
      exact le_trans h1 hinv
    linarith only [hd_up1, hterm1, hterm2]
  let P : Finset V := (lineNbhd L v).biUnion id
  let Q : Finset V := X \ P
  have hPQ : Q.card + P.card = n := by
    rw [← hn]
    exact Finset.card_sdiff_add_card_eq_card fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
      exact hL.1 A (mem_lineNbhd.mp hA).1 hxA
  have hQ_le : (Q.card : ℝ) ≤ ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) := by
    by_contra hQ_gt
    push Not at hQ_gt
    have hb2 := lemma_bounds_2 hs hind hb5_1 hn hL hmax (hL.1 A₁ hA₁ hvA₁)
      (by omega : 1 ≤ lineDegree L v) hQ_gt
    have hd_r : (s : ℝ) + 2 < (lineDegree L v : ℝ) := by exact_mod_cast hd_gt_s2
    have hQ_sub : (n : ℝ) / ((s : ℝ) - 1) - 1 / ((s : ℝ) - 2) <
        ((Q.card : ℝ) - 1) / ((s : ℝ) - 2) := by
      rw [div_sub_div _ _ (ne_of_gt hs1) (ne_of_gt hs2), div_lt_div_iff₀ (by positivity) hs2]
      have hmul : ((s : ℝ) - 2) * (n : ℝ) < (Q.card : ℝ) * ((s : ℝ) - 1) :=
        (div_lt_iff₀ hs1).mp (by
          calc ((s : ℝ) - 2) * (n : ℝ) / ((s : ℝ) - 1)
              = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) := by ring
            _ < (Q.card : ℝ) := hQ_gt)
      have hlt1 : (n : ℝ) * ((s : ℝ) - 2) - ((s : ℝ) - 1) * 1 <
          ((Q.card : ℝ) - 1) * ((s : ℝ) - 1) := by linarith only [hmul]
      have hlt2 := mul_lt_mul_of_pos_right hlt1 hs2
      linarith [show ((Q.card : ℝ) - 1) * ((s : ℝ) - 1) * ((s : ℝ) - 2) =
        ((Q.card : ℝ) - 1) * (((s : ℝ) - 1) * ((s : ℝ) - 2)) by ring]
    have h1 : 1 / ((s : ℝ) - 2) ≤ 1 := by rw [div_le_one hs2]; linarith
    have hdiv : ((n : ℝ) - 1) / ((s : ℝ) - 1) = (n : ℝ) / ((s : ℝ) - 1) - 1 / ((s : ℝ) - 1) := by
      ring
    have h1s1 : 0 < 1 / ((s : ℝ) - 1) := by positivity
    linarith only [hb2, hd_r, hQ_sub, h1, hdiv, h1s1, hL_le, hs3]
  have hP_ge : (n : ℝ) / ((s : ℝ) - 1) ≤ (P.card : ℝ) := by
    have hPQ_real : (Q.card : ℝ) + (P.card : ℝ) = (n : ℝ) := by exact_mod_cast hPQ
    have : (n : ℝ) = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) + (n : ℝ) / ((s : ℝ) - 1) := by
      field_simp; ring
    linarith only [hPQ_real, hQ_le, this]
  exact ⟨hd_gt_s2, hd_low, hd_up1, hd_up2, hP_ge⟩

/-- **Case 2.1** (`scover.tex`, lines 282–350): if `(1 + \delta_1)\sqrt{n} \le a_1 \le 10\sqrt{sn}`,
then `|\mathcal{L}| > (n - 1)/(s - 1) + s - 1`. -/
theorem case2_1_lower_bound {s n₀ n : ℕ} (hs : 3 ≤ s) (hind : IndHyp.{u} (s - 1) n₀)
    (hn_large : n₀Small s n₀ ≤ n) {X : Finset V} {L : Finset (Finset V)}
    (hn : X.card = n) (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {A₁ : Finset V} (hA₁ : A₁ ∈ L) (hA₁_max : ∀ A ∈ L, A.card ≤ A₁.card)
    (ha₁_ge : (1 + δ₁Param s) * Real.sqrt n ≤ (A₁.card : ℝ))
    (ha₁_le : (A₁.card : ℝ) ≤ 10 * Real.sqrt ((s : ℝ) * (n : ℝ))) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
  by_contra hL_le
  push Not at hL_le
  have hs1 := hs1_pos hs
  have hs3 := hs_real hs
  have hn_pos := n_pos_of_large hs hn_large
  have hsq_pos : 0 < Real.sqrt n := by
    have : (0 : ℝ) < (1000 * (s : ℝ) ^ 4) ^ 20 := by
      have : (0 : ℝ) < (s : ℝ) := by linarith only [hs3]
      positivity
    exact lt_of_lt_of_le this (sqrt_n_large hn_large).1
  have hδ0 := (δ_hierarchy hs).2.2.2.2.1
  have hδ1 := (δ_hierarchy hs).2.2.1
  have hδ2 := (δ_hierarchy hs).1
  have hδhalf := (δ_hierarchy hs).2.2.2.2.2.2.2.2.2.2.1
  have ha₁_ge' : (1 - δParam s) * Real.sqrt n ≤ (A₁.card : ℝ) := by
    nlinarith only [ha₁_ge, hδ0, hδ1, hsq_pos]
  have hA₁_ne : A₁.Nonempty := by
    have : (0 : ℝ) < (A₁.card : ℝ) := by nlinarith only [ha₁_ge, hδ1, hsq_pos]
    exact Finset.card_pos.mp (by exact_mod_cast this)
  obtain ⟨v, hvA₁, hd_min⟩ := Finset.exists_min_image A₁ (fun w ↦ lineDegree L w) hA₁_ne
  obtain ⟨hd_gt, _, hd_up1, hd_up2, hP_ge⟩ :=
    case2_setup hs hind hn_large hn hL hmax hA₁ hA₁_max ha₁_ge' ha₁_le hvA₁ hd_min hL_le
  let d := lineDegree L v
  let P : Finset V := (lineNbhd L v).biUnion id
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha₁_pos : (0 : ℝ) < (A₁.card : ℝ) := by nlinarith only [ha₁_ge, hδ1, hsq_pos]
  -- Upper bound on pairs in `P` covered by `L`.
  have hsumP_le : ∑ A ∈ L, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
      (d : ℝ) * ((A₁.card : ℝ) ^ 2 / 2) + (L.card : ℝ) * ((d : ℝ) ^ 2 / 2) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun A ↦ v ∈ A) L)]
    have hnbhd_sum : ∑ A ∈ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
        (d : ℝ) * ((A₁.card : ℝ) ^ 2 / 2) := by
      calc ∑ A ∈ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ)
          ≤ ∑ _ ∈ lineNbhd L v, ((A₁.card : ℝ) ^ 2 / 2) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hsub : A ⊆ P := Finset.subset_biUnion_of_mem id hA
            rw [Finset.inter_eq_left.mpr hsub]
            have hle : (A.card : ℝ) ≤ (A₁.card : ℝ) := by
              exact_mod_cast hA₁_max A (mem_lineNbhd.mp hA).1
            have : (A.card : ℝ) ^ 2 ≤ (A₁.card : ℝ) ^ 2 := by gcongr
            linarith [choose_two_real_le_half_sq A.card]
        _ = (d : ℝ) * ((A₁.card : ℝ) ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have hrem_sum : ∑ A ∈ L \ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
        (L.card : ℝ) * ((d : ℝ) ^ 2 / 2) := by
      calc ∑ A ∈ L \ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ)
          ≤ ∑ _ ∈ L \ lineNbhd L v, ((d : ℝ) ^ 2 / 2) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hA_mem := Finset.mem_sdiff.mp hA
            have hAP_le : (A ∩ P).card ≤ d := by
              have hsub : A ∩ P ⊆ (lineNbhd L v).biUnion fun B ↦ A ∩ B := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxA, hxP⟩
                rcases Finset.mem_biUnion.mp hxP with ⟨B, hB, hxB⟩
                exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
              calc (A ∩ P).card ≤ ((lineNbhd L v).biUnion fun B ↦ A ∩ B).card :=
                    Finset.card_le_card hsub
                _ ≤ ∑ B ∈ lineNbhd L v, (A ∩ B).card := Finset.card_biUnion_le
                _ ≤ ∑ _ ∈ lineNbhd L v, 1 := by
                    refine Finset.sum_le_sum fun B hB ↦
                      hL.2.1 A hA_mem.1 B (mem_lineNbhd.mp hB).1 ?_
                    rintro rfl; exact hA_mem.2 hB
                _ = d := by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
            have hle_r : ((A ∩ P).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hAP_le
            have : ((A ∩ P).card : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
            linarith [choose_two_real_le_half_sq (A ∩ P).card]
        _ = ((L \ lineNbhd L v).card : ℝ) * ((d : ℝ) ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L.card : ℝ) * ((d : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
              (by positivity)
    exact (add_comm _ _).trans_le (add_le_add hnbhd_sum hrem_sum)
  have hP_low := sum_choose_two_nbhd_ge hs hL v
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) / ((s : ℝ) - 1) := by positivity
    linarith
  have hs4 := (s_sq_le_s4 hs).2
  have hinv := inv_sqrt_n_le_δ₂ hs hn_large
  have hmul_inv : (1000 * (s : ℝ) ^ 4) ^ 4 ≤ δ₂Param s * Real.sqrt n :=
    (div_le_iff₀ hsq_pos).mp hinv
  have hsq1 : (1 : ℝ) ≤ Real.sqrt n :=
    le_trans (one_le_pow₀ (by nlinarith only [hs3, hs4])) (sqrt_n_large hn_large).1
  have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
  have hp_s1 : (n : ℝ) ≤ (P.card : ℝ) * ((s : ℝ) - 1) := (div_le_iff₀ hs1).mp hP_ge
  -- Error bounds `(s - 1)/p ≤ δ₂/2` and `a₁^2 d (s - 1) ≤ (δ₂/2) p^2`.
  have herr1 : ((s : ℝ) - 1) * (P.card : ℝ) ≤ (δ₂Param s / 2) * (P.card : ℝ) ^ 2 := by
    have h1 : ((s : ℝ) - 1) ^ 2 ≤ (δ₂Param s / 2) * (n : ℝ) := by
      have hsmall := poly_le_1000_s4 hs
        (show 2 * ((s : ℝ) - 1) ^ 2 ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
      nlinarith only [hsmall, hmul_inv, hn_eq, hsq1, hδ2]
    have h2 : (s : ℝ) - 1 ≤ (δ₂Param s / 2) * (P.card : ℝ) := by
      nlinarith only [h1, hp_s1, hδ2, hs1]
    nlinarith only [h2, hP_pos]
  have herr2 : (A₁.card : ℝ) ^ 2 * (d : ℝ) * ((s : ℝ) - 1) ≤
      (δ₂Param s / 2) * (P.card : ℝ) ^ 2 := by
    have ha₁_sq : (A₁.card : ℝ) ^ 2 ≤ 100 * (s : ℝ) * (n : ℝ) := by
      calc (A₁.card : ℝ) ^ 2 ≤ (10 * Real.sqrt ((s : ℝ) * (n : ℝ))) ^ 2 := by gcongr
        _ = 100 * (s : ℝ) * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hd_s1 : (d : ℝ) * ((s : ℝ) - 1) ≤
        Real.sqrt n / (1 - δParam s) + ((s : ℝ) - 1) * (δ₂Param s + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hd_up2 (le_of_lt hs1)
      have hdiv : Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) * ((s : ℝ) - 1) =
          Real.sqrt n / (1 - δParam s) := by field_simp
      linarith [show (Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) + δ₂Param s + 1) *
        ((s : ℝ) - 1) = Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) * ((s : ℝ) - 1) +
        ((s : ℝ) - 1) * (δ₂Param s + 1) by ring]
    have hsqrt_half : Real.sqrt n / (1 - δParam s) ≤ 2 * Real.sqrt n := by
      rw [div_le_iff₀ (by linarith only [hδhalf])]
      nlinarith only [hδhalf, hsq_pos]
    have hδ2_le1 : δ₂Param s ≤ 1 := by
      have hη0 := η_pos hs; have hη1 := η_lt_small hs
      unfold δ₂Param; exact pow_le_one₀ (le_of_lt hη0) (by linarith)
    have hcoeff := poly_le_1000_s4 hs (show 2 * (300 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) ^ 2) ≤
      1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4, sq_nonneg (s : ℝ)])
    have hds_bound : 100 * (s : ℝ) * ((s : ℝ) - 1) ^ 2 * ((d : ℝ) * ((s : ℝ) - 1)) ≤
        (δ₂Param s / 2) * (n : ℝ) := by
      have h1 : (d : ℝ) * ((s : ℝ) - 1) ≤ 3 * (s : ℝ) * Real.sqrt n := by
        nlinarith only [hd_s1, hsqrt_half, hδ2_le1, hs3, hsq1]
      have h3 : 300 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) ^ 2 ≤ (δ₂Param s / 2) * Real.sqrt n := by
        linarith only [hcoeff, hmul_inv]
      calc 100 * (s : ℝ) * ((s : ℝ) - 1) ^ 2 * ((d : ℝ) * ((s : ℝ) - 1))
          ≤ 100 * (s : ℝ) * ((s : ℝ) - 1) ^ 2 * (3 * (s : ℝ) * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (300 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) ^ 2) * Real.sqrt n := by ring
        _ ≤ ((δ₂Param s / 2) * Real.sqrt n) * Real.sqrt n :=
            mul_le_mul_of_nonneg_right h3 (le_of_lt hsq_pos)
        _ = (δ₂Param s / 2) * (n : ℝ) := by rw [mul_assoc, ← hn_eq]
    have hp_sq : (n : ℝ) ^ 2 ≤ ((s : ℝ) - 1) ^ 2 * (P.card : ℝ) ^ 2 := by
      nlinarith only [hp_s1, hs1, hn_pos, hP_pos]
    have hstep1 : (A₁.card : ℝ) ^ 2 * (d : ℝ) * ((s : ℝ) - 1) ^ 3 ≤
        (δ₂Param s / 2) * (n : ℝ) ^ 2 := by
      have hmul_a : (A₁.card : ℝ) ^ 2 * ((d : ℝ) * ((s : ℝ) - 1)) ≤
          (100 * (s : ℝ) * (n : ℝ)) * ((d : ℝ) * ((s : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right ha₁_sq (mul_nonneg (le_of_lt hd_pos) (le_of_lt hs1))
      have hmul_s : ((A₁.card : ℝ) ^ 2 * ((d : ℝ) * ((s : ℝ) - 1))) * ((s : ℝ) - 1) ^ 2 ≤
          ((100 * (s : ℝ) * (n : ℝ)) * ((d : ℝ) * ((s : ℝ) - 1))) * ((s : ℝ) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hmul_a (sq_nonneg _)
      nlinarith only [hmul_s, hds_bound, hn_pos]
    have hstep2 : (δ₂Param s / 2) * (n : ℝ) ^ 2 ≤
        (δ₂Param s / 2) * (((s : ℝ) - 1) ^ 2 * (P.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hp_sq (by positivity)
    have hs1_sq_pos : (0 : ℝ) < ((s : ℝ) - 1) ^ 2 := by positivity
    nlinarith only [hstep1, hstep2, hs1_sq_pos]
  have hm_d2 : (1 - δ₂Param s) * (P.card : ℝ) ^ 2 ≤
      (L.card : ℝ) * (d : ℝ) ^ 2 * ((s : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hP_low hsumP_le)
      (by positivity : 0 ≤ 2 * ((s : ℝ) - 1))
    have hdiv :
        2 * ((s : ℝ) - 1) * ((P.card : ℝ) ^ 2 / (2 * ((s : ℝ) - 1))) = (P.card : ℝ) ^ 2 := by
      field_simp
    have hlhs_eq :
        2 * ((s : ℝ) - 1) * ((P.card : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (P.card : ℝ) / 2) =
        2 * ((s : ℝ) - 1) * ((P.card : ℝ) ^ 2 / (2 * ((s : ℝ) - 1))) -
          ((s : ℝ) - 1) * (P.card : ℝ) := by ring
    have hrhs_eq : 2 * ((s : ℝ) - 1) *
        ((d : ℝ) * ((A₁.card : ℝ) ^ 2 / 2) + (L.card : ℝ) * ((d : ℝ) ^ 2 / 2)) =
        (A₁.card : ℝ) ^ 2 * (d : ℝ) * ((s : ℝ) - 1) +
          (L.card : ℝ) * (d : ℝ) ^ 2 * ((s : ℝ) - 1) := by ring
    linarith [hmul, hdiv, hlhs_eq, hrhs_eq]
  -- Upper bound `d * (s - 1) * a₁ ≤ n * (1 + δ₂)`.
  have hd_s1_a₁ : (d : ℝ) * ((s : ℝ) - 1) * (A₁.card : ℝ) ≤ (n : ℝ) * (1 + δ₂Param s) := by
    have hmul := mul_le_mul_of_nonneg_right hd_up1
      (by positivity : (0 : ℝ) ≤ ((s : ℝ) - 1) * (A₁.card : ℝ))
    have hdiv :
        (((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) + ((s : ℝ) - 2) / (A₁.card : ℝ) + 1) *
        (((s : ℝ) - 1) * (A₁.card : ℝ)) =
        ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2) + ((s : ℝ) - 1) * (A₁.card : ℝ) := by
      field_simp
    have hsn : Real.sqrt ((s : ℝ) * (n : ℝ)) = Real.sqrt s * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    have hsqrt_s : Real.sqrt s ≤ (s : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [hs3]⟩
    have ha₁_bound : (A₁.card : ℝ) ≤ 10 * (s : ℝ) * Real.sqrt n := by
      rw [hsn] at ha₁_le; nlinarith only [ha₁_le, hsqrt_s, hsq_pos]
    have hcoeff := poly_le_1000_s4 hs (show ((s : ℝ) - 1) * ((s : ℝ) - 2) +
      ((s : ℝ) - 1) * (10 * (s : ℝ)) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
    have herr : ((s : ℝ) - 1) * ((s : ℝ) - 2) + ((s : ℝ) - 1) * (A₁.card : ℝ) ≤
        δ₂Param s * (n : ℝ) := by
      have h1a : ((s : ℝ) - 1) * ((s : ℝ) - 2) ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) * Real.sqrt n :=
        le_mul_of_one_le_right (mul_nonneg (le_of_lt hs1) (le_of_lt (hs2_pos hs))) hsq1
      have h1b : ((s : ℝ) - 1) * (A₁.card : ℝ) ≤ ((s : ℝ) - 1) * (10 * (s : ℝ)) * Real.sqrt n := by
        calc ((s : ℝ) - 1) * (A₁.card : ℝ)
            ≤ ((s : ℝ) - 1) * (10 * (s : ℝ) * Real.sqrt n) :=
              mul_le_mul_of_nonneg_left ha₁_bound (le_of_lt hs1)
          _ = ((s : ℝ) - 1) * (10 * (s : ℝ)) * Real.sqrt n := by ring
      have h2 : (((s : ℝ) - 1) * ((s : ℝ) - 2) + ((s : ℝ) - 1) * (10 * (s : ℝ))) * Real.sqrt n ≤
          (δ₂Param s * Real.sqrt n) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (le_trans hcoeff hmul_inv) (le_of_lt hsq_pos)
      have h3 : (δ₂Param s * Real.sqrt n) * Real.sqrt n = δ₂Param s * (n : ℝ) := by
        rw [mul_assoc, ← hn_eq]
      linarith only [h1a, h1b, h2, h3]
    linarith [show (d : ℝ) * (((s : ℝ) - 1) * (A₁.card : ℝ)) =
      (d : ℝ) * ((s : ℝ) - 1) * (A₁.card : ℝ) by ring]
  have hδ2_lt1 : δ₂Param s < 1 := by
    have hη0 := η_pos hs; have hη1 := η_lt_small hs
    unfold δ₂Param; exact pow_lt_one₀ (le_of_lt hη0) (by linarith) (by decide)
  have hfinal1 : (1 - δ₂Param s) * (n : ℝ) ^ 2 * (A₁.card : ℝ) ^ 2 ≤
      (L.card : ℝ) * ((s : ℝ) - 1) * (n : ℝ) ^ 2 * (1 + δ₂Param s) ^ 2 := by
    have hp_sq : (n : ℝ) ^ 2 ≤ ((s : ℝ) - 1) ^ 2 * (P.card : ℝ) ^ 2 := by
      nlinarith only [hp_s1, hs1, hn_pos, hP_pos]
    have hd_sq : ((d : ℝ) * ((s : ℝ) - 1) * (A₁.card : ℝ)) ^ 2 ≤
        ((n : ℝ) * (1 + δ₂Param s)) ^ 2 := by gcongr
    have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
    calc (1 - δ₂Param s) * (n : ℝ) ^ 2 * (A₁.card : ℝ) ^ 2
        ≤ (1 - δ₂Param s) * (((s : ℝ) - 1) ^ 2 * (P.card : ℝ) ^ 2) * (A₁.card : ℝ) ^ 2 := by
            gcongr
      _ = ((1 - δ₂Param s) * (P.card : ℝ) ^ 2) * (((s : ℝ) - 1) * (A₁.card : ℝ)) ^ 2 := by ring
      _ ≤ ((L.card : ℝ) * (d : ℝ) ^ 2 * ((s : ℝ) - 1)) * (((s : ℝ) - 1) * (A₁.card : ℝ)) ^ 2 := by
            gcongr
      _ = (L.card : ℝ) * ((s : ℝ) - 1) * ((d : ℝ) * ((s : ℝ) - 1) * (A₁.card : ℝ)) ^ 2 := by
            ring
      _ ≤ (L.card : ℝ) * ((s : ℝ) - 1) * ((n : ℝ) * (1 + δ₂Param s)) ^ 2 := by gcongr
      _ = (L.card : ℝ) * ((s : ℝ) - 1) * (n : ℝ) ^ 2 * (1 + δ₂Param s) ^ 2 := by ring
  have ha₁_sq : (1 + δ₁Param s) ^ 2 * (n : ℝ) ≤ (A₁.card : ℝ) ^ 2 := by
    calc (1 + δ₁Param s) ^ 2 * (n : ℝ)
        = ((1 + δ₁Param s) * Real.sqrt n) ^ 2 := by rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      _ ≤ (A₁.card : ℝ) ^ 2 := by gcongr
  have hfinal2 : (1 - δ₂Param s) * (1 + δ₁Param s) ^ 2 * (n : ℝ) ≤
      (L.card : ℝ) * ((s : ℝ) - 1) * (1 + δ₂Param s) ^ 2 := by
    have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hstep : ((1 - δ₂Param s) * (1 + δ₁Param s) ^ 2 * (n : ℝ)) * (n : ℝ) ^ 2 ≤
        ((L.card : ℝ) * ((s : ℝ) - 1) * (1 + δ₂Param s) ^ 2) * (n : ℝ) ^ 2 := by
      calc ((1 - δ₂Param s) * (1 + δ₁Param s) ^ 2 * (n : ℝ)) * (n : ℝ) ^ 2
          = (1 - δ₂Param s) * (n : ℝ) ^ 2 * ((1 + δ₁Param s) ^ 2 * (n : ℝ)) := by ring
        _ ≤ (1 - δ₂Param s) * (n : ℝ) ^ 2 * (A₁.card : ℝ) ^ 2 := by gcongr
        _ ≤ (L.card : ℝ) * ((s : ℝ) - 1) * (n : ℝ) ^ 2 * (1 + δ₂Param s) ^ 2 := hfinal1
        _ = ((L.card : ℝ) * ((s : ℝ) - 1) * (1 + δ₂Param s) ^ 2) * (n : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right hstep hn_sq_pos
  have hratio : (1 + δ₁Param s) * (1 + δ₂Param s) ^ 2 < (1 - δ₂Param s) * (1 + δ₁Param s) ^ 2 := by
    have hη0 := η_pos hs; have hη1 := η_lt_small hs
    have h12 : δ₂Param s ≤ δ₁Param s * (ηParam s) ^ 8 := by
      unfold δ₂Param δ₁Param; ring_nf; exact le_rfl
    have hη8 : (ηParam s) ^ 8 ≤ 1 / 100 := by
      have : (ηParam s) ^ 8 ≤ (1 / 80000 : ℝ) ^ 8 := by gcongr
      linarith
    have hδ1_le1 : δ₁Param s ≤ 1 := by
      unfold δ₁Param; exact pow_le_one₀ (le_of_lt hη0) (by linarith)
    have hδ2_bound : δ₂Param s ≤ δ₁Param s / 100 := by nlinarith only [h12, hη8, hδ1]
    have hsq2 : (1 + δ₂Param s) ^ 2 ≤ 1 + 3 * δ₂Param s := by nlinarith only [hδ2, hδ2_lt1]
    have hprod21 : δ₂Param s * δ₁Param s ≤ δ₂Param s := by nlinarith only [hδ2, hδ1, hδ1_le1]
    have hlin : (1 + δ₂Param s) ^ 2 < (1 - δ₂Param s) * (1 + δ₁Param s) := by
      linarith [show (1 - δ₂Param s) * (1 + δ₁Param s) =
        1 + δ₁Param s - δ₂Param s - δ₂Param s * δ₁Param s by ring]
    nlinarith only [hlin, hδ1]
  have hm_ge_n : (1 + δ₁Param s) * (n : ℝ) ≤ (L.card : ℝ) * ((s : ℝ) - 1) := by
    have hpos_fac : 0 < (1 + δ₂Param s) ^ 2 := by positivity
    nlinarith only [hfinal2, hratio, hn_pos, hpos_fac]
  have hδ1n : ((s : ℝ) - 1) ^ 2 < δ₁Param s * (n : ℝ) := by
    have h2 := (sqrt_n_large hn_large).2
    have hbase1 : (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 := by nlinarith only [hs3, hs4]
    have hpow : (1000 * (s : ℝ) ^ 4) ^ 8 * ((s : ℝ) - 1) ^ 2 < (1000 * (s : ℝ) ^ 4) ^ 40 := by
      have h1 : ((s : ℝ) - 1) ^ 2 < (1000 * (s : ℝ) ^ 4) ^ 32 :=
        lt_of_lt_of_le (by nlinarith only [hs3, hs4]) (le_self_pow₀ hbase1 (by decide))
      calc (1000 * (s : ℝ) ^ 4) ^ 8 * ((s : ℝ) - 1) ^ 2
          < (1000 * (s : ℝ) ^ 4) ^ 8 * (1000 * (s : ℝ) ^ 4) ^ 32 := by gcongr
        _ = (1000 * (s : ℝ) ^ 4) ^ 40 := by ring
    unfold δ₁Param ηParam
    rw [div_pow, one_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    calc ((s : ℝ) - 1) ^ 2 * (1000 * (s : ℝ) ^ 4) ^ 8
        = (1000 * (s : ℝ) ^ 4) ^ 8 * ((s : ℝ) - 1) ^ 2 := by ring
      _ < (1000 * (s : ℝ) ^ 4) ^ 40 := hpow
      _ ≤ 1 * (n : ℝ) := by linarith only [h2]
  have hn_gt_tgt : ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
    rw [div_add', div_lt_iff₀ hs1]
    · nlinarith only [hm_ge_n, hδ1n, hs3]
    · exact ne_of_gt hs1
  linarith only [hn_gt_tgt, hL_le]

end Case1And2Setup

end Papers.arxiv_2411_14634
