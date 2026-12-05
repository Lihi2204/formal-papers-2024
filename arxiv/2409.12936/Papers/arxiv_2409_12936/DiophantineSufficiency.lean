module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Kai Leung, Christian Táfula,
   "Multiplicative recurrence of Möbius transformations", arXiv:2409.12936,
   https://arxiv.org/abs/2409.12936. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12936.CliqueRecurrence
public import Papers.arxiv_2409_12936.DiophantineNecessity

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sufficiency for Simultaneous Diophantine Approximation and Density Recurrence

This module formalizes Section 5 of *Multiplicative recurrence of Möbius transformations*
(`arXiv:2409.12936`), together with the repaired and unconditional forms of
`\label{thm:diophantine}`, its Section 1 simultaneous Diophantine approximation corollary, the
measure-preserving semigroup recurrence density remark, and the `(a, b, c, d) = (2, 1, 2, 1)`
counterexample for `\label{thm:diophantine}`, in Lean under standard Lean axioms.

## Main declarations

* `lowerAsymptoticDensity_diophApproxSet_pos_of_eq_mul_pred` and
  `lowerAsymptoticDensity_diophApproxSet_pos_of_dvd_lcm`: Section 5 sufficiency proof via bounded-
  interval cliques, pigeonhole coloring on `Circle`, and affine reduction.
* `diophApproxSet_pos_lowerAsymptoticDensity_iff` and
  `diophApproxSet_pos_lowerAsymptoticDensity_iff_unconditional`: repaired `\label{thm:diophantine}`
  (requiring `a ≠ c ∨ b ≠ d`) and its unconditional form covering `a = c ∧ b = d`.
* `diophApproxSet_2_1_2_1_counterexample`: genuine-carrier counterexample for
  `(a, b, c, d) = (2, 1, 2, 1)` showing why `a ≠ c ∨ b ≠ d` is needed in `\label{thm:diophantine}`.
* `liminf_sup_norm_sub_eq_zero_of_dvd_lcm` and `lowerAsymptoticDensity_measurePreserving_inter_pos`:
  the unconditional simultaneous Diophantine approximation corollary and the measure-preserving
  semigroup recurrence density remark from Section 1.

## Source correspondence

* Section 1 (`ultimate.tex`, Introduction): `\label{thm:diophantine}` (repaired under
  `a ≠ c ∨ b ≠ d`), the Remark following `\label{thm:diophantine}`, and the simultaneous
  Diophantine approximation Corollary.
* Section 5 (`ultimate.tex`): the base-case sufficiency proposition for
  `a = b(b - 1)` and lifting via `mobius_reduction` to general `a ∣ lcm(b, d)`.

## Formalization Notes

* In `\label{thm:diophantine}` (`ultimate.tex:311-319`), the source omits the non-degeneracy
  condition `a ≠ c ∨ b ≠ d`; when `a = c = 2` and `b = d = 1`, `diophApproxSet 2 1 2 1 f ε` has
  lower asymptotic density `1 > 0` for all `f` and `ε > 0` even though `2 ∤ lcm(1, 1)`
  (`diophApproxSet_2_1_2_1_counterexample`).
-/

public section

namespace Papers.arxiv_2409_12936

open Filter Function MeasureTheory
open scoped Topology symmDiff

/-! ### Block-witness density lemma and affine pushforward -/

private lemma lowerAsymptoticDensity_pos_of_block_witnesses {H : ℕ+} {S : Set ℕ}
    (n g : ℕ → ℕ)
    (hn_mem : ∀ t : ℕ, n t ∈ S)
    (hn_le : ∀ t : ℕ, n t ≤ (t + 1) * (H : ℕ))
    (hg_pos : ∀ t : ℕ, 1 ≤ g t)
    (hg_le : ∀ t : ℕ, g t ≤ (H : ℕ))
    (hinj : ∀ t₁ t₂ : ℕ, g t₁ = g t₂ → n t₁ = n t₂ → t₁ = t₂) :
    0 < ProbabilityTheory.lowerAsymptoticDensity S := by
  classical
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast H.pos
  let u : ℕ → ℝ := fun l ↦ 1 / ((H : ℝ) ^ 2) - 1 / ((H : ℝ) * (l : ℝ))
  have hu_tend : Tendsto u atTop (𝓝 (1 / ((H : ℝ) ^ 2))) := by
    have hdiv : Tendsto (fun l : ℕ ↦ ((1 / (H : ℝ)) / (l : ℝ))) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (1 / (H : ℝ))
    have hsub : Tendsto (fun l : ℕ ↦ 1 / ((H : ℝ) ^ 2) - (1 / (H : ℝ)) / (l : ℝ))
        atTop (𝓝 (1 / ((H : ℝ) ^ 2) - 0)) :=
      tendsto_const_nhds.sub hdiv
    rw [sub_zero] at hsub
    refine hsub.congr fun l ↦ ?_
    dsimp [u]
    rw [div_div]
  have hbound_Iic : ∀ l : ℕ, 1 ≤ l →
      u l ≤ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ) := by
    intro l hl1
    let T : ℕ := l / (H : ℕ)
    let Fl : Finset ℕ := (Finset.Iic l).filter (· ∈ S)
    have hFl_card : (Set.Iic l ∩ S).ncard = Fl.card := by
      rw [← Set.ncard_coe_finset Fl]
      congr 1
      ext m
      simp [Fl, Set.mem_Iic]
    have hfiber_le : ∀ c ∈ Finset.Icc 1 (H : ℕ),
        ((Finset.range T).filter (fun t ↦ g t = c)).card ≤ Fl.card := by
      intro c _
      refine Finset.card_le_card_of_injOn n ?_ ?_
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
        rw [Finset.mem_coe]
        simp only [Fl, Finset.mem_filter, Finset.mem_Iic]
        have hle1 : n t ≤ (t + 1) * (H : ℕ) := hn_le t
        have hle2 : (t + 1) * (H : ℕ) ≤ T * (H : ℕ) :=
          Nat.mul_le_mul_right (H : ℕ) ht.1
        have hle3 : T * (H : ℕ) ≤ l := Nat.div_mul_le_self l (H : ℕ)
        exact ⟨hle1.trans (hle2.trans hle3), hn_mem t⟩
      · intro t₁ ht₁ t₂ ht₂ hneq
        rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
        exact hinj t₁ t₂ (ht₁.2.trans ht₂.2.symm) hneq
    have hT_le : T ≤ (H : ℕ) * Fl.card := by
      have hcard_sum : (Finset.range T).card =
          ∑ c ∈ Finset.Icc 1 (H : ℕ),
            ((Finset.range T).filter (fun t ↦ g t = c)).card := by
        refine Finset.card_eq_sum_card_fiberwise fun t _ ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hg_pos t, hg_le t⟩
      rw [Finset.card_range] at hcard_sum
      calc T = ∑ c ∈ Finset.Icc 1 (H : ℕ),
            ((Finset.range T).filter (fun t ↦ g t = c)).card := hcard_sum
        _ ≤ ∑ _ ∈ Finset.Icc 1 (H : ℕ), Fl.card := Finset.sum_le_sum hfiber_le
        _ = (Finset.Icc 1 (H : ℕ)).card * Fl.card := by simp [smul_eq_mul]
        _ = (H : ℕ) * Fl.card := by simp [Nat.card_Icc]
    have hl_lt : l < (H : ℕ) * (T + 1) := Nat.lt_mul_div_succ l H.pos
    have hmul_le : (l : ℝ) - (H : ℝ) ≤ (H : ℝ) ^ 2 * (Fl.card : ℝ) := by
      have hnat : l ≤ (H : ℕ) * (H : ℕ) * Fl.card + (H : ℕ) := by
        calc l ≤ (H : ℕ) * (T + 1) := hl_lt.le
          _ = T * (H : ℕ) + (H : ℕ) := by ring
          _ ≤ ((H : ℕ) * Fl.card) * (H : ℕ) + (H : ℕ) := by gcongr
          _ = (H : ℕ) * (H : ℕ) * Fl.card + (H : ℕ) := by ring
      have hR : (l : ℝ) ≤ (H : ℝ) ^ 2 * (Fl.card : ℝ) + (H : ℝ) := by
        have hR' : ((l : ℕ) : ℝ) ≤ (((H : ℕ) * (H : ℕ) * Fl.card + (H : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR'
        linarith [sq (H : ℝ)]
      linarith
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    rw [hFl_card]
    have hden_pos : (0 : ℝ) < (H : ℝ) ^ 2 * (l : ℝ) := mul_pos (sq_pos_of_pos hH_pos) hl_pos
    calc u l = ((l : ℝ) - (H : ℝ)) / ((H : ℝ) ^ 2 * (l : ℝ)) := by
          dsimp [u]; field_simp [hH_pos.ne', hl_pos.ne']
      _ ≤ ((H : ℝ) ^ 2 * (Fl.card : ℝ)) / ((H : ℝ) ^ 2 * (l : ℝ)) :=
          div_le_div_of_nonneg_right hmul_le hden_pos.le
      _ = (Fl.card : ℝ) / (l : ℝ) := by field_simp [hH_pos.ne', hl_pos.ne']
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun l : ℕ ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)) := by
    refine Filter.isCoboundedUnder_ge_of_le atTop (x := 2) fun l ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0))]
      have hcard : (Set.Iic l ∩ S).ncard ≤ l + 1 := by
        have hsub : Set.Iic l ∩ S ⊆ (Finset.Iic l : Set ℕ) := by
          intro m hm
          exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hm.1)
        have hnc := Set.ncard_le_ncard hsub (Finset.finite_toSet (Finset.Iic l))
        rw [Set.ncard_coe_finset, Nat.card_Iic] at hnc
        exact hnc
      have h1l : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl0
      have hcardR : ((Set.Iic l ∩ S).ncard : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hcard
      linarith
  have hlim_le : 1 / ((H : ℝ) ^ 2) ≤ ProbabilityTheory.lowerAsymptoticDensity S := by
    rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div S, ← hu_tend.liminf_eq]
    exact Filter.liminf_le_liminf
      (Filter.eventually_atTop.mpr ⟨1, hbound_Iic⟩) hu_tend.isBoundedUnder_ge hcobdd
  have hpos : 0 < 1 / ((H : ℝ) ^ 2) := one_div_pos.mpr (sq_pos_of_pos hH_pos)
  exact hpos.trans_le hlim_le

private lemma lowerAsymptoticDensity_pos_of_affine_image_subset {S T : Set ℕ} (C D : ℕ+)
    (hsub : (fun m : ℕ ↦ (C : ℕ) * m + (D : ℕ)) '' S ⊆ T)
    (hpos : 0 < ProbabilityTheory.lowerAsymptoticDensity S) :
    0 < ProbabilityTheory.lowerAsymptoticDensity T := by
  classical
  let φ : ℕ → ℕ := fun l ↦ (l - (D : ℕ)) / (C : ℕ)
  have hφ_tend : Tendsto φ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M * (C : ℕ) + (D : ℕ), fun l hl ↦ ?_⟩
    dsimp [φ]
    exact (Nat.le_div_iff_mul_le C.pos).mpr (by omega)
  let u : ℕ → ℝ := fun l ↦ ((Set.Iic (φ l) ∩ S).ncard : ℝ) / ((φ l : ℕ) : ℝ)
  let v : ℕ → ℝ := fun l ↦ ((φ l : ℕ) : ℝ) / (l : ℝ)
  have hv_tend : Tendsto v atTop (𝓝 (1 / (C : ℝ))) := by
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast C.pos
    let lo : ℕ → ℝ := fun l ↦ 1 / (C : ℝ) - ((D : ℝ) + (C : ℝ)) / ((C : ℝ) * (l : ℝ))
    have hlo_tend : Tendsto lo atTop (𝓝 (1 / (C : ℝ))) := by
      have hdiv := tendsto_const_div_atTop_nhds_zero_nat (((D : ℝ) + (C : ℝ)) / (C : ℝ))
      have hsub' : Tendsto (fun l : ℕ ↦ 1 / (C : ℝ) - (((D : ℝ) + (C : ℝ)) / (C : ℝ)) / (l : ℝ))
          atTop (𝓝 (1 / (C : ℝ) - 0)) :=
        tendsto_const_nhds.sub hdiv
      rw [sub_zero] at hsub'
      refine hsub'.congr fun l ↦ ?_
      dsimp [lo]
      rw [div_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop ((D : ℕ) + (C : ℕ))] with l hl
      have hD_pos : 0 < (D : ℕ) := D.pos
      have hC_posN : 0 < (C : ℕ) := C.pos
      have hl_pos : (0 : ℝ) < (l : ℝ) := by
        exact_mod_cast (show 0 < l by omega)
      have hlt : l - (D : ℕ) < (C : ℕ) * (φ l + 1) := Nat.lt_mul_div_succ (l - (D : ℕ)) C.pos
      have hR : (l : ℝ) - ((D : ℝ) + (C : ℝ)) ≤ (φ l : ℝ) * (C : ℝ) := by
        have hnat : l ≤ φ l * (C : ℕ) + (D : ℕ) + (C : ℕ) := by
          have hsub_add : l - (D : ℕ) + (D : ℕ) = l := Nat.sub_add_cancel (by omega)
          have hlt' : l - (D : ℕ) < φ l * (C : ℕ) + (C : ℕ) := by
            linarith [show (C : ℕ) * (φ l + 1) = φ l * (C : ℕ) + (C : ℕ) by ring]
          omega
        have hR' : ((l : ℕ) : ℝ) ≤ ((φ l * (C : ℕ) + (D : ℕ) + (C : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR'
        linarith
      have hden_pos : (0 : ℝ) < (C : ℝ) * (l : ℝ) := mul_pos hC_pos hl_pos
      calc lo l = ((l : ℝ) - ((D : ℝ) + (C : ℝ))) / ((C : ℝ) * (l : ℝ)) := by
            dsimp [lo]; field_simp [hC_pos.ne', hl_pos.ne']
        _ ≤ ((φ l : ℝ) * (C : ℝ)) / ((C : ℝ) * (l : ℝ)) :=
            div_le_div_of_nonneg_right hR hden_pos.le
        _ = v l := by dsimp [v]; field_simp [hC_pos.ne', hl_pos.ne']
    · filter_upwards [eventually_ge_atTop 1] with l hl
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
      have hmul : φ l * (C : ℕ) ≤ l := (Nat.div_mul_le_self (l - (D : ℕ)) C).trans (Nat.sub_le _ _)
      have hmulR : ((φ l : ℕ) : ℝ) * (C : ℝ) ≤ (l : ℝ) := by exact_mod_cast hmul
      dsimp [v]
      exact (div_le_div_iff₀ hl_pos hC_pos).mpr (by linarith)
  have hu_ge_half : ∀ᶠ l in atTop, ProbabilityTheory.lowerAsymptoticDensity S / 2 < u l := by
    have hhalf_lt : ProbabilityTheory.lowerAsymptoticDensity S / 2 <
        Filter.liminf (fun m : ℕ ↦ ((Set.Iic m ∩ S).ncard : ℝ) / (m : ℝ)) atTop := by
      rw [← ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div S]
      exact half_lt_self hpos
    have hbdd_S : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun m : ℕ ↦ ((Set.Iic m ∩ S).ncard : ℝ) / (m : ℝ)) :=
      Filter.isBoundedUnder_of ⟨0, fun m ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
    exact hφ_tend.eventually (Filter.eventually_lt_of_lt_liminf hhalf_lt hbdd_S)
  have hC_pos : 0 < 1 / (C : ℝ) := one_div_pos.mpr (by exact_mod_cast C.pos)
  have hv_ge_half : ∀ᶠ l in atTop, (1 / (C : ℝ)) / 2 < v l :=
    hv_tend.eventually (Ioi_mem_nhds (half_lt_self hC_pos))
  have huv_le : ∀ᶠ l in atTop, u l * v l ≤ ((Set.Iic l ∩ T).ncard : ℝ) / (l : ℝ) := by
    filter_upwards [eventually_ge_atTop ((D : ℕ) + (C : ℕ))] with l hl
    have hφ_pos : 0 < φ l := (Nat.div_pos (by omega) C.pos)
    have hφR_ne : ((φ l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos.ne'
    have hmul_eq : u l * v l = ((Set.Iic (φ l) ∩ S).ncard : ℝ) / (l : ℝ) := by
      dsimp [u, v]
      field_simp [hφR_ne]
    rw [hmul_eq]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg l)
    have hcard_le : (Set.Iic (φ l) ∩ S).ncard ≤ (Set.Iic l ∩ T).ncard := by
      let FS : Finset ℕ := (Finset.Iic (φ l)).filter (· ∈ S)
      let FT : Finset ℕ := (Finset.Iic l).filter (· ∈ T)
      have hFS : (Set.Iic (φ l) ∩ S).ncard = FS.card := by
        rw [← Set.ncard_coe_finset FS]
        congr 1; ext m; simp [FS, Set.mem_Iic]
      have hFT : (Set.Iic l ∩ T).ncard = FT.card := by
        rw [← Set.ncard_coe_finset FT]
        congr 1; ext m; simp [FT, Set.mem_Iic]
      rw [hFS, hFT]
      refine Finset.card_le_card_of_injOn (fun m ↦ (C : ℕ) * m + (D : ℕ)) ?_ ?_
      · intro m hm
        rw [Finset.mem_coe] at hm ⊢
        simp only [FS, Finset.mem_filter, Finset.mem_Iic] at hm
        simp only [FT, Finset.mem_filter, Finset.mem_Iic]
        have hm_le : (C : ℕ) * m + (D : ℕ) ≤ l := by
          have h1 : (C : ℕ) * m ≤ (C : ℕ) * φ l := Nat.mul_le_mul_left C hm.1
          have h2 : (C : ℕ) * φ l ≤ l - (D : ℕ) := Nat.mul_div_le (l - (D : ℕ)) C
          omega
        exact ⟨hm_le, hsub ⟨m, hm.2, rfl⟩⟩
      · intro m₁ _ m₂ _ heq
        have hmul_eq' : (C : ℕ) * m₁ = (C : ℕ) * m₂ := Nat.add_right_cancel heq
        exact Nat.eq_of_mul_eq_mul_left C.pos hmul_eq'
    exact_mod_cast hcard_le
  have hcobdd_T : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun l : ℕ ↦ ((Set.Iic l ∩ T).ncard : ℝ) / (l : ℝ)) := by
    refine Filter.isCoboundedUnder_ge_of_le atTop (x := 2) fun l ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0))]
      have hcard : (Set.Iic l ∩ T).ncard ≤ l + 1 := by
        have hsub' : Set.Iic l ∩ T ⊆ (Finset.Iic l : Set ℕ) := by
          intro m hm; exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hm.1)
        have hnc := Set.ncard_le_ncard hsub' (Finset.finite_toSet (Finset.Iic l))
        rw [Set.ncard_coe_finset, Nat.card_Iic] at hnc
        exact hnc
      have h1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl0
      have hcardR : ((Set.Iic l ∩ T).ncard : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hcard
      linarith
  let c₀ : ℝ := (ProbabilityTheory.lowerAsymptoticDensity S / 2) * ((1 / (C : ℝ)) / 2)
  have hc₀_pos : 0 < c₀ := mul_pos (half_pos hpos) (half_pos hC_pos)
  have hc₀_le : c₀ ≤ ProbabilityTheory.lowerAsymptoticDensity T := by
    rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div T]
    refine Filter.le_liminf_of_le hcobdd_T ?_
    filter_upwards [hu_ge_half, hv_ge_half, huv_le] with l hu_l hv_l huv_l
    have hc_prod : c₀ ≤ u l * v l :=
      mul_le_mul hu_l.le hv_l.le (half_pos hC_pos).le (le_trans (half_pos hpos).le hu_l.le)
    exact hc_prod.trans huv_l
  exact hc₀_pos.trans_le hc₀_le

/-! ### Section 5: Sufficiency for `a = b(b - 1)` and general `a ∣ lcm(b, d)` -/

private lemma circle_norm_mul_sub_mul (z x y : Circle) :
    ‖((z * x : Circle) : ℂ) - ((z * y : Circle) : ℂ)‖ = ‖(x : ℂ) - (y : ℂ)‖ := by
  rw [Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private lemma exists_common_factor_of_mobiusGraph_adj_pred {a b u v : ℕ+}
    (hadj : (mobiusGraph a (b : ℤ) a ((b : ℤ) - 1)).Adj u v) :
    ∃ x y g n : ℕ+, ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧
      (x : ℕ) = (g : ℕ) * ((a : ℕ) * n + b) ∧
      (y : ℕ) = (g : ℕ) * ((a : ℕ) * n + ((b : ℕ) - 1)) ∧
      (g : ℕ) = (x : ℕ) - (y : ℕ) := by
  have factor_dir : ∀ {x y : ℕ+},
      (x : ℚ) / y ∈ mobiusSet a (b : ℤ) a ((b : ℤ) - 1) →
      ∃ g n : ℕ+, (x : ℕ) = (g : ℕ) * ((a : ℕ) * n + b) ∧
        (y : ℕ) = (g : ℕ) * ((a : ℕ) * n + ((b : ℕ) - 1)) ∧
        (g : ℕ) = (x : ℕ) - (y : ℕ) := by
    intro x y hxy
    rcases (mem_mobiusSet_iff_exists _ _ _ _ _).mp hxy with ⟨-, -, n, hn⟩
    have hb1 : 1 ≤ (b : ℕ) := b.pos
    have hden_pos : 0 < (a : ℕ) * n + ((b : ℕ) - 1) := by positivity
    have hdenQ : ((a : ℚ) * n + (((b : ℤ) - 1 : ℤ) : ℚ)) ≠ 0 := by
      have hcast : ((a : ℚ) * n + (((b : ℤ) - 1 : ℤ) : ℚ)) =
          (((a : ℕ) * n + ((b : ℕ) - 1) : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1]; push_cast; ring
      rw [hcast]
      exact_mod_cast hden_pos.ne'
    have hyQ : (y : ℚ) ≠ 0 := by exact_mod_cast y.ne_zero
    have hmulQ := (div_eq_div_iff hyQ hdenQ).mp hn
    have hmulN : (x : ℕ) * ((a : ℕ) * n + ((b : ℕ) - 1)) = (y : ℕ) * ((a : ℕ) * n + b) := by
      have hnatQ : (((x : ℕ) * ((a : ℕ) * n + ((b : ℕ) - 1)) : ℕ) : ℚ) =
          (((y : ℕ) * ((a : ℕ) * n + b) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1, Nat.cast_mul,
          Nat.cast_add, Nat.cast_mul]
        push_cast at hmulQ ⊢
        linarith [hmulQ]
      exact_mod_cast hnatQ
    have hcop : Nat.Coprime ((a : ℕ) * n + b) ((a : ℕ) * n + ((b : ℕ) - 1)) := by
      have heq : (a : ℕ) * n + b = ((a : ℕ) * n + ((b : ℕ) - 1)) + 1 := by omega
      rw [heq]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    have hdvd_x : (a : ℕ) * n + b ∣ (x : ℕ) :=
      hcop.dvd_of_dvd_mul_right ⟨y, by linarith⟩
    let g_nat : ℕ := (x : ℕ) / ((a : ℕ) * n + b)
    have hx_eq : (x : ℕ) = g_nat * ((a : ℕ) * n + b) := (Nat.div_mul_cancel hdvd_x).symm
    have hy_eq : (y : ℕ) = g_nat * ((a : ℕ) * n + ((b : ℕ) - 1)) := by
      have hpos : 0 < (a : ℕ) * n + b := by positivity
      have h1 : (y : ℕ) * ((a : ℕ) * n + b) =
          g_nat * ((a : ℕ) * n + ((b : ℕ) - 1)) * ((a : ℕ) * n + b) := by
        calc (y : ℕ) * ((a : ℕ) * n + b)
            = (x : ℕ) * ((a : ℕ) * n + ((b : ℕ) - 1)) := hmulN.symm
          _ = g_nat * ((a : ℕ) * n + b) * ((a : ℕ) * n + ((b : ℕ) - 1)) := by rw [hx_eq]
          _ = g_nat * ((a : ℕ) * n + ((b : ℕ) - 1)) * ((a : ℕ) * n + b) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos h1
    have hg_eq : g_nat = (x : ℕ) - (y : ℕ) := by
      have hle : g_nat * ((a : ℕ) * n + ((b : ℕ) - 1)) ≤ g_nat * ((a : ℕ) * n + b) :=
        Nat.mul_le_mul_left g_nat (by omega)
      have hsub : g_nat * ((a : ℕ) * n + b) - g_nat * ((a : ℕ) * n + ((b : ℕ) - 1)) = g_nat := by
        zify [hb1, hle]; ring
      rw [hx_eq, hy_eq, hsub]
    have hg_pos : 0 < g_nat := by
      have hlt_fac : (a : ℕ) * n + ((b : ℕ) - 1) < (a : ℕ) * n + b := by omega
      have hpos_fac : 0 < (a : ℕ) * n + ((b : ℕ) - 1) := by positivity
      have hyx : (y : ℕ) < (x : ℕ) := by nlinarith [x.pos, y.pos]
      omega
    exact ⟨⟨g_nat, hg_pos⟩, n, hx_eq, hy_eq, hg_eq⟩
  rw [mobiusGraph_adj] at hadj
  rcases hadj.2 with h1 | h2
  · obtain ⟨g, n, hx, hy, hg⟩ := factor_dir h1
    exact ⟨u, v, g, n, Or.inl ⟨rfl, rfl⟩, hx, hy, hg⟩
  · obtain ⟨g, n, hx, hy, hg⟩ := factor_dir h2
    exact ⟨v, u, g, n, Or.inr ⟨rfl, rfl⟩, hx, hy, hg⟩

private lemma circle_norm_sub_lt_of_bucket_eq {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 2 * Real.pi / (k : ℝ) < ε) {x y : Circle}
    (hcol : min ⌊(k : ℝ) * ((Complex.arg (x : ℂ) + Real.pi) / (2 * Real.pi))⌋₊ (k - 1) =
      min ⌊(k : ℝ) * ((Complex.arg (y : ℂ) + Real.pi) / (2 * Real.pi))⌋₊ (k - 1)) :
    ‖(x : ℂ) - (y : ℂ)‖ < ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let θ : Circle → ℝ := fun z ↦ (Complex.arg (z : ℂ) + Real.pi) / (2 * Real.pi)
  let bkt : Circle → ℕ := fun z ↦ min ⌊(k : ℝ) * θ z⌋₊ (k - 1)
  have hmem_Icc : ∀ z : Circle, (bkt z : ℝ) ≤ (k : ℝ) * θ z ∧ (k : ℝ) * θ z ≤ (bkt z : ℝ) + 1 := by
    intro z
    have hθ0 : 0 ≤ θ z := by
      dsimp [θ]
      exact div_nonneg (by linarith [Complex.neg_pi_lt_arg (z : ℂ)]) hpi_pos.le
    have hθ1 : θ z ≤ 1 := by
      dsimp [θ]
      exact (div_le_one hpi_pos).mpr (by linarith [Complex.arg_le_pi (z : ℂ)])
    have ht0 : 0 ≤ (k : ℝ) * θ z := mul_nonneg hk_pos.le hθ0
    have htk : (k : ℝ) * θ z ≤ (k : ℝ) := mul_le_of_le_one_right hk_pos.le hθ1
    dsimp [bkt]
    rcases lt_or_ge ⌊(k : ℝ) * θ z⌋₊ (k - 1) with hlt | hge
    · rw [min_eq_left hlt.le]
      exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one _).le⟩
    · rw [min_eq_right hge]
      have hlo : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) * θ z :=
        (Nat.cast_le.mpr hge).trans (Nat.floor_le ht0)
      have hhi : (k : ℝ) * θ z ≤ ((k - 1 : ℕ) : ℝ) + 1 := by
        have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
        linarith
      exact ⟨hlo, hhi⟩
  have hx := hmem_Icc x
  have hy := hmem_Icc y
  have hbkt : bkt x = bkt y := hcol
  rw [hbkt] at hx
  have hdiff_le : |(k : ℝ) * θ x - (k : ℝ) * θ y| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hθ_sub : θ x - θ y = (Complex.arg (x : ℂ) - Complex.arg (y : ℂ)) / (2 * Real.pi) := by
    dsimp [θ]; ring
  have harg_le : |Complex.arg (x : ℂ) - Complex.arg (y : ℂ)| ≤ 2 * Real.pi / (k : ℝ) := by
    have h1 : (k : ℝ) / (2 * Real.pi) * |Complex.arg (x : ℂ) - Complex.arg (y : ℂ)| ≤ 1 := by
      have hpos_coef : 0 ≤ (k : ℝ) / (2 * Real.pi) := by positivity
      calc (k : ℝ) / (2 * Real.pi) * |Complex.arg (x : ℂ) - Complex.arg (y : ℂ)|
          = |(k : ℝ) / (2 * Real.pi) * (Complex.arg (x : ℂ) - Complex.arg (y : ℂ))| := by
            rw [abs_mul, abs_of_nonneg hpos_coef]
        _ = |(k : ℝ) * θ x - (k : ℝ) * θ y| := by rw [← mul_sub, hθ_sub]; ring_nf
        _ ≤ 1 := hdiff_le
    calc |Complex.arg (x : ℂ) - Complex.arg (y : ℂ)|
        = ((2 * Real.pi) / (k : ℝ)) *
            ((k : ℝ) / (2 * Real.pi) * |Complex.arg (x : ℂ) - Complex.arg (y : ℂ)|) := by
          field_simp [hk_pos.ne', hpi_pos.ne']
      _ ≤ ((2 * Real.pi) / (k : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Real.pi / (k : ℝ) := mul_one _
  have hnorm_eq :
      ‖(x : ℂ) - (y : ℂ)‖ =
        ‖Complex.exp (Complex.I * ↑(Complex.arg (x : ℂ) - Complex.arg (y : ℂ))) - 1‖ := by
    calc ‖(x : ℂ) - (y : ℂ)‖
        = ‖((Circle.exp (Complex.arg (x : ℂ)) : Circle) : ℂ) -
            ((Circle.exp (Complex.arg (y : ℂ)) : Circle) : ℂ)‖ := by
          rw [Circle.exp_arg, Circle.exp_arg]
      _ = ‖Complex.exp (↑(Complex.arg (y : ℂ)) * Complex.I) *
            (Complex.exp (Complex.I * ↑(Complex.arg (x : ℂ) - Complex.arg (y : ℂ))) - 1)‖ := by
          simp only [Circle.coe_exp, mul_sub, mul_one, ← Complex.exp_add]
          congr 2
          push_cast
          ring_nf
      _ = ‖Complex.exp (↑(Complex.arg (y : ℂ)) * Complex.I)‖ *
            ‖Complex.exp (Complex.I * ↑(Complex.arg (x : ℂ) - Complex.arg (y : ℂ))) - 1‖ :=
          norm_mul _ _
      _ = ‖Complex.exp (Complex.I * ↑(Complex.arg (x : ℂ) - Complex.arg (y : ℂ))) - 1‖ := by
          rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_eq]
  calc ‖Complex.exp (Complex.I * ↑(Complex.arg (x : ℂ) - Complex.arg (y : ℂ))) - 1‖
      ≤ ‖Complex.arg (x : ℂ) - Complex.arg (y : ℂ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |Complex.arg (x : ℂ) - Complex.arg (y : ℂ)| := Real.norm_eq_abs _
    _ ≤ 2 * Real.pi / (k : ℝ) := harg_le
    _ < ε := hε

/-- If `a = b * (b - 1)` with `b ≥ 2`, then for every `r : ℕ+`, every `f : Fin r → (ℕ+ →* Circle)`,
and every `ε > 0`, `diophApproxSet a b a (b - 1) f ε` has positive lower asymptotic density. -/
theorem lowerAsymptoticDensity_diophApproxSet_pos_of_eq_mul_pred {r a b : ℕ+}
    (ha : (a : ℕ) = (b : ℕ) * ((b : ℕ) - 1)) (hb : 2 ≤ (b : ℕ))
    (f : Fin r → (ℕ+ →* Circle)) {ε : ℝ} (hε : 0 < ε) :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      (diophApproxSet a (b : ℤ) a ((b : ℤ) - 1) f ε) := by
  let k : ℕ := Nat.ceil (2 * Real.pi / ε) + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge
  have hε_bound : 2 * Real.pi / (k : ℝ) < ε := by
    have hceil : 2 * Real.pi / ε ≤ (Nat.ceil (2 * Real.pi / ε) : ℝ) := Nat.le_ceil _
    have hlt : 2 * Real.pi / ε < (k : ℝ) := by
      dsimp [k]; push_cast; linarith
    have hlt2 : 2 * Real.pi < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    exact (div_lt_iff₀ hk_pos).mpr (by linarith)
  let K : ℕ := k ^ (r : ℕ) + 1
  have hK2 : 2 ≤ K := by
    have hpow : 1 ≤ k ^ (r : ℕ) := Nat.one_le_pow _ _ hk_ge
    omega
  obtain ⟨H, hH⟩ := exists_isNClique_interval_of_eq_mul_pred ha K hK2
  let col : ℕ+ → (Fin r → Fin k) := fun m j ↦
    ⟨min ⌊(k : ℝ) * ((Complex.arg (f j m : ℂ) + Real.pi) / (2 * Real.pi))⌋₊ (k - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hk_ge one_pos)⟩
  have hblock : ∀ t : ℕ, ∃ x_t n_t g_t : ℕ,
      t * (H : ℕ) + 1 ≤ x_t ∧ x_t ≤ (t + 1) * (H : ℕ) ∧
      x_t = g_t * ((a : ℕ) * n_t + (b : ℕ)) ∧
      1 ≤ g_t ∧ g_t ≤ (H : ℕ) ∧
      n_t ∈ diophApproxSet a (b : ℤ) a ((b : ℤ) - 1) f ε := by
    intro t
    obtain ⟨s, hs_int, hs_clique⟩ := hH (t * (H : ℕ))
    have hcard_lt : (Finset.univ : Finset (Fin r → Fin k)).card < s.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        hs_clique.card_eq]
      dsimp [K]
      omega
    obtain ⟨u, hu, v, hv, huv_ne, hcol_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt fun _ _ ↦ Finset.mem_univ _
    have hadj : (mobiusGraph a (b : ℤ) a ((b : ℤ) - 1)).Adj u v :=
      hs_clique.isClique hu hv huv_ne
    obtain ⟨x, y, g, n, hxy, hx_eq, hy_eq, hg_eq⟩ :=
      exists_common_factor_of_mobiusGraph_adj_pred hadj
    have hx_mem : x ∈ s := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hy_mem : y ∈ s := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hx_bnd := hs_int x hx_mem
    have hy_bnd := hs_int y hy_mem
    have hg_le : (g : ℕ) ≤ (H : ℕ) := by omega
    have hcol_xy : col x = col y := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol_eq
      · exact hcol_eq.symm
    have hn_mem : (n : ℕ) ∈ diophApproxSet a (b : ℤ) a ((b : ℤ) - 1) f ε := by
      rw [mem_diophApproxSet_iff]
      have hb1 : 1 ≤ (b : ℕ) := by omega
      have h1Z : 0 < (a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ) := by positivity
      have h2Z : 0 < (a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1) := by
        have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast a.pos
        have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast n.pos
        have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
      refine ⟨n.pos, h1Z, h2Z, fun j ↦ ?_⟩
      let uNum : ℕ+ := ⟨((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat, by omega⟩
      let vDen : ℕ+ := ⟨((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat, by omega⟩
      have hx_mul : x = g * uNum := by
        apply PNat.coe_injective
        change (x : ℕ) = (g : ℕ) * ((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat
        have hnat : ((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat = (a : ℕ) * n + b := by
          have hZ : ((((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat : ℕ) : ℤ) =
              ((a : ℕ) * n + b : ℕ) := by
            rw [Int.toNat_of_nonneg h1Z.le]; push_cast; ring
          exact_mod_cast hZ
        rw [hnat, hx_eq]
      have hy_mul : y = g * vDen := by
        apply PNat.coe_injective
        change (y : ℕ) = (g : ℕ) * ((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat
        have hnat : ((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat =
            (a : ℕ) * n + ((b : ℕ) - 1) := by
          have hZ : ((((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat : ℕ) : ℤ) =
              ((a : ℕ) * n + ((b : ℕ) - 1) : ℕ) := by
            rw [Int.toNat_of_nonneg h2Z.le, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1]
            push_cast; ring
          exact_mod_cast hZ
        rw [hnat, hy_eq]
      have hcol_j := congrArg (fun φ : Fin r → Fin k ↦ (φ j).val) hcol_xy
      dsimp only [col] at hcol_j
      have hnorm_xy : ‖((f j x : Circle) : ℂ) - ((f j y : Circle) : ℂ)‖ < ε :=
        circle_norm_sub_lt_of_bucket_eq hk_ge hε_bound hcol_j
      rw [hx_mul, hy_mul, map_mul, map_mul, circle_norm_mul_sub_mul] at hnorm_xy
      exact hnorm_xy
    refine ⟨(x : ℕ), (n : ℕ), (g : ℕ), hx_bnd.1, ?_, hx_eq, g.pos, hg_le, hn_mem⟩
    linarith [hx_bnd.2]
  choose x n g hx_lo hx_hi hx_eq hg_pos hg_le hn_mem using hblock
  refine lowerAsymptoticDensity_pos_of_block_witnesses n g hn_mem ?_ hg_pos hg_le ?_
  · intro t
    calc n t ≤ (a : ℕ) * n t + (b : ℕ) :=
          Nat.le_trans (Nat.le_mul_of_pos_left (n t) a.pos) (Nat.le_add_right _ _)
      _ ≤ g t * ((a : ℕ) * n t + (b : ℕ)) := Nat.le_mul_of_pos_left _ (hg_pos t)
      _ = x t := (hx_eq t).symm
      _ ≤ (t + 1) * (H : ℕ) := hx_hi t
  · intro t₁ t₂ hg_eq hn_eq
    have hx_same : x t₁ = x t₂ := by rw [hx_eq t₁, hx_eq t₂, hg_eq, hn_eq]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x t₁ ≤ (t₁ + 1) * (H : ℕ) := hx_hi t₁
      have h2 : t₂ * (H : ℕ) + 1 ≤ x t₂ := hx_lo t₂
      have h3 : (t₁ + 1) * (H : ℕ) ≤ t₂ * (H : ℕ) := Nat.mul_le_mul_right (H : ℕ) hlt
      omega
    · have h1 : x t₂ ≤ (t₂ + 1) * (H : ℕ) := hx_hi t₂
      have h2 : t₁ * (H : ℕ) + 1 ≤ x t₁ := hx_lo t₁
      have h3 : (t₂ + 1) * (H : ℕ) ≤ t₁ * (H : ℕ) := Nat.mul_le_mul_right (H : ℕ) hgt
      omega

private lemma diophApproxSet_swap_bd (a : ℕ+) (b d : ℤ) {r : ℕ+}
    (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ) :
    diophApproxSet a b a d f ε = diophApproxSet a d a b f ε := by
  ext n
  simp only [mem_diophApproxSet_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h1, h2, hlt⟩
    refine ⟨h2, h1, fun j ↦ ?_⟩
    rw [norm_sub_rev]
    exact hlt j
  · rintro ⟨h2, h1, hlt⟩
    refine ⟨h1, h2, fun j ↦ ?_⟩
    rw [norm_sub_rev]
    exact hlt j

private lemma exists_affine_factor_of_lt_of_dvd_lcm {a : ℕ+} {b d : ℤ}
    (hdb : d < b) (hdvd : (a : ℤ) ∣ (Int.lcm b d : ℤ)) :
    ∃ (K A B C D : ℕ+), 2 ≤ (B : ℕ) ∧ (A : ℕ) = (B : ℕ) * ((B : ℕ) - 1) ∧
      (∀ m : ℕ+,
        (a : ℤ) * ((C : ℤ) * m + D) + b = (K : ℤ) * ((A : ℤ) * m + B) ∧
        (a : ℤ) * ((C : ℤ) * m + D) + d = (K : ℤ) * ((A : ℤ) * m + ((B : ℤ) - 1))) := by
  let g : ℕ := Nat.gcd a (Nat.gcd b.natAbs d.natAbs)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ a.pos
  let gPN : ℕ+ := ⟨g, hg_pos⟩
  have hg_dvd_a : g ∣ (a : ℕ) := Nat.gcd_dvd_left _ _
  have hg_dvd_b : (g : ℤ) ∣ b :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right (a : ℕ) _).trans (Nat.gcd_dvd_left b.natAbs d.natAbs))
  have hg_dvd_d : (g : ℤ) ∣ d :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right (a : ℕ) _).trans (Nat.gcd_dvd_right b.natAbs d.natAbs))
  have ha'_pos : 0 < (a : ℕ) / g := Nat.div_pos (Nat.le_of_dvd a.pos hg_dvd_a) hg_pos
  let a' : ℕ+ := ⟨(a : ℕ) / g, ha'_pos⟩
  let b' : ℤ := b / (g : ℤ)
  let d' : ℤ := d / (g : ℤ)
  have ha_mul : gPN * a' = a := PNat.coe_injective (Nat.mul_div_cancel' hg_dvd_a)
  have hb_mul : (gPN : ℤ) * b' = b := Int.mul_ediv_cancel' hg_dvd_b
  have hd_mul : (gPN : ℤ) * d' = d := Int.mul_ediv_cancel' hg_dvd_d
  have hdb' : d' < b' := by
    have hgZ : (0 : ℤ) < gPN := by exact_mod_cast hg_pos
    nlinarith
  have hdvd_lcm' : (a' : ℤ) ∣ (Int.lcm b' d' : ℤ) := by
    have ha_nat : (a : ℕ) = g * a' := congrArg (fun x : ℕ+ ↦ (x : ℕ)) ha_mul.symm
    have hb_nat : b.natAbs = g * b'.natAbs := by
      rw [← hb_mul, Int.natAbs_mul]; simp [gPN]
    have hd_nat : d.natAbs = g * d'.natAbs := by
      rw [← hd_mul, Int.natAbs_mul]; simp [gPN]
    have hlcm_eq : Int.lcm b d = g * Int.lcm b' d' := by
      rw [Int.lcm_def, Int.lcm_def, hb_nat, hd_nat, Nat.lcm_mul_left]
    have ha_lcm : g * (a' : ℕ) ∣ g * Int.lcm b' d' := by
      rw [← ha_nat, ← hlcm_eq]; exact Int.ofNat_dvd.mp hdvd
    exact Int.natCast_dvd_natCast.mpr ((Nat.mul_dvd_mul_iff_left hg_pos).mp ha_lcm)
  have hgcd' : Nat.gcd (a' : ℕ) (Nat.gcd b'.natAbs d'.natAbs) = 1 := by
    have hmul : g * Nat.gcd (a' : ℕ) (Nat.gcd b'.natAbs d'.natAbs) = g := by
      have ha_nat : (a : ℕ) = g * a' := congrArg (fun x : ℕ+ ↦ (x : ℕ)) ha_mul.symm
      have hb_nat : b.natAbs = g * b'.natAbs := by
        rw [← hb_mul, Int.natAbs_mul]; simp [gPN]
      have hd_nat : d.natAbs = g * d'.natAbs := by
        rw [← hd_mul, Int.natAbs_mul]; simp [gPN]
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← ha_nat, ← hb_nat, ← hd_nat]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hcop' : Nat.Coprime (a' : ℕ) (b' - d').natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpa hpbd ↦ ?_
    have hp_lcm : p ∣ Nat.lcm b'.natAbs d'.natAbs :=
      dvd_trans hpa (Int.ofNat_dvd.mp hdvd_lcm')
    have hp_mul : p ∣ b'.natAbs * d'.natAbs :=
      dvd_trans hp_lcm (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hp_bdZ : (p : ℤ) ∣ b' - d' := Int.natCast_dvd.mpr hpbd
    have hboth : p ∣ b'.natAbs ∧ p ∣ d'.natAbs := by
      rcases hp.dvd_mul.mp hp_mul with hpb | hpd
      · have hpbZ : (p : ℤ) ∣ b' := Int.natCast_dvd.mpr hpb
        have hpdZ : (p : ℤ) ∣ d' := by simpa using dvd_sub hpbZ hp_bdZ
        exact ⟨hpb, Int.natCast_dvd.mp hpdZ⟩
      · have hpdZ : (p : ℤ) ∣ d' := Int.natCast_dvd.mpr hpd
        have hpbZ : (p : ℤ) ∣ b' := by simpa using dvd_add hp_bdZ hpdZ
        exact ⟨Int.natCast_dvd.mp hpbZ, hpd⟩
    have hp_gcd : p ∣ Nat.gcd (a' : ℕ) (Nat.gcd b'.natAbs d'.natAbs) :=
      Nat.dvd_gcd hpa (Nat.dvd_gcd hboth.1 hboth.2)
    rw [hgcd'] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  have hdvd_mul' : (a' : ℤ) ∣ b' * d' := by
    have hlcm_dvd : Int.lcm b' d' ∣ (b' * d').natAbs := by
      rw [Int.lcm_def, Int.natAbs_mul]
      exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    exact hdvd_lcm'.trans (Int.natCast_dvd.mpr hlcm_dvd)
  obtain ⟨A, B, C, D, hB2, hAB, -, hint, -⟩ := mobius_reduction hdb' hcop' hdvd_mul'
  let Δ : ℕ+ := ⟨(b' - d').toNat, by omega⟩
  have hΔ_eq : (Δ : ℤ) = b' - d' := by
    change ((b' - d').toNat : ℤ) = b' - d'
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨gPN * Δ, A, B, C, D, hB2, hAB, fun m ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hint m
  have ha_z : (a : ℤ) = (gPN : ℤ) * (a' : ℤ) := by
    have := congrArg (fun x : ℕ+ ↦ ((x : ℕ) : ℤ)) ha_mul.symm
    simpa using this
  have hK_z : ((gPN * Δ : ℕ+) : ℤ) = (gPN : ℤ) * (b' - d') := by
    rw [PNat.mul_coe, Nat.cast_mul, hΔ_eq]
  constructor
  · calc (a : ℤ) * ((C : ℤ) * m + D) + b
        = (gPN : ℤ) * ((a' : ℤ) * ((C : ℤ) * m + D) + b') := by rw [ha_z, ← hb_mul]; ring
      _ = (gPN : ℤ) * ((b' - d') * ((A : ℤ) * m + B)) := by rw [h1]
      _ = ((gPN * Δ : ℕ+) : ℤ) * ((A : ℤ) * m + B) := by rw [hK_z]; ring
  · calc (a : ℤ) * ((C : ℤ) * m + D) + d
        = (gPN : ℤ) * ((a' : ℤ) * ((C : ℤ) * m + D) + d') := by rw [ha_z, ← hd_mul]; ring
      _ = (gPN : ℤ) * ((b' - d') * ((A : ℤ) * m + ((B : ℤ) - 1))) := by rw [h2]
      _ = ((gPN * Δ : ℕ+) : ℤ) * ((A : ℤ) * m + ((B : ℤ) - 1)) := by rw [hK_z]; ring

private lemma lowerAsymptoticDensity_eq_one_of_cofinite {S : Set ℕ} (hfin : Sᶜ.Finite) :
    ProbabilityTheory.lowerAsymptoticDensity S = 1 := by
  have hsymm : (S ∆ Set.univ).Finite := by
    refine hfin.subset fun n hn ↦ ?_
    rcases hn with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd (Set.mem_univ n) h2
    · exact h2
  have hdens : ProbabilityTheory.HasAsymptoticDensity S 1 :=
    (ProbabilityTheory.hasAsymptoticDensity_congr_symmDiff hsymm).mpr
      ProbabilityTheory.hasAsymptoticDensity_univ
  exact hdens.lowerAsymptoticDensity_eq

private lemma pos_linear_of_ge_natAbs_succ (a : ℕ+) (b : ℤ) {n : ℕ} (hge : b.natAbs + 1 ≤ n) :
    0 < n ∧ 0 < (a : ℤ) * n + b := by
  have hn0 : 0 < n := by omega
  have hpos : 0 < (a : ℤ) * n + b := by
    have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast a.pos
    have hn1 : ((b.natAbs + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hge
    have ha_mul : (n : ℤ) ≤ (a : ℤ) * n := le_mul_of_one_le_left (by positivity) ha1
    omega
  exact ⟨hn0, hpos⟩

private lemma diophApproxSet_diag_cofinite (a : ℕ+) (b : ℤ) {r : ℕ+}
    (f : Fin r → (ℕ+ →* Circle)) {ε : ℝ} (hε : 0 < ε) :
    ((diophApproxSet a b a b f ε)ᶜ).Finite := by
  refine (Finset.range (b.natAbs + 1)).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  apply hn
  rw [mem_diophApproxSet_iff]
  obtain ⟨hn0, hpos⟩ := pos_linear_of_ge_natAbs_succ a b hge
  exact ⟨hn0, hpos, hpos, fun _ ↦ by simpa using hε⟩

/-- If `a ∣ lcm(b, d)`, then for every `r : ℕ+`, every `f : Fin r → (ℕ+ →* Circle)`,
and every `ε > 0`, `diophApproxSet a b a d f ε` has positive lower asymptotic density. -/
theorem lowerAsymptoticDensity_diophApproxSet_pos_of_dvd_lcm {r a : ℕ+} {b d : ℤ}
    (hdvd : (a : ℤ) ∣ (Int.lcm b d : ℤ))
    (f : Fin r → (ℕ+ →* Circle)) {ε : ℝ} (hε : 0 < ε) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (diophApproxSet a b a d f ε) := by
  by_cases hbd : b = d
  · subst hbd
    rw [lowerAsymptoticDensity_eq_one_of_cofinite (diophApproxSet_diag_cofinite a b f hε)]
    norm_num
  wlog hdb : d < b generalizing b d
  · have hlt : b < d := lt_of_le_of_ne (le_of_not_gt hdb) hbd
    have hdvd' : (a : ℤ) ∣ (Int.lcm d b : ℤ) := by
      rw [Int.lcm_def, Nat.lcm_comm, ← Int.lcm_def]; exact hdvd
    rw [diophApproxSet_swap_bd]
    exact this hdvd' (Ne.symm hbd) hlt
  obtain ⟨K, A, B, C, D, hB2, hAB, hlift⟩ := exists_affine_factor_of_lt_of_dvd_lcm hdb hdvd
  have hbase := lowerAsymptoticDensity_diophApproxSet_pos_of_eq_mul_pred hAB hB2 f hε
  refine lowerAsymptoticDensity_pos_of_affine_image_subset C D ?_ hbase
  rintro _ ⟨m, hm, rfl⟩
  rw [mem_diophApproxSet_iff] at hm ⊢
  rcases hm with ⟨hm0, hm1, hm2, hmlt⟩
  let mPN : ℕ+ := ⟨m, hm0⟩
  obtain ⟨hnum, hden⟩ := hlift mPN
  have hn0 : 0 < (C : ℕ) * m + (D : ℕ) := by positivity
  have hK_pos : (0 : ℤ) < (K : ℤ) := by exact_mod_cast K.pos
  have hnum_cast : (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b =
      (K : ℤ) * ((A : ℤ) * m + (B : ℤ)) := by
    simpa [mPN] using hnum
  have hden_cast : (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d =
      (K : ℤ) * ((A : ℤ) * m + ((B : ℤ) - 1)) := by
    simpa [mPN] using hden
  have hn1 : 0 < (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b := by
    rw [hnum_cast]; exact mul_pos hK_pos hm1
  have hn2 : 0 < (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d := by
    rw [hden_cast]; exact mul_pos hK_pos hm2
  refine ⟨hn0, hn1, hn2, fun j ↦ ?_⟩
  let uA : ℕ+ := ⟨((A : ℤ) * m + (B : ℤ)).toNat, by omega⟩
  let vA : ℕ+ := ⟨((A : ℤ) * m + ((B : ℤ) - 1)).toNat, by omega⟩
  have hu_eq : (⟨((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b).toNat, by omega⟩ : ℕ+) = K * uA := by
    apply PNat.coe_injective
    have hZ : (((K * uA : ℕ+) : ℕ) : ℤ) = (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b := by
      change (((K : ℕ) * ((A : ℤ) * m + (B : ℤ)).toNat : ℕ) : ℤ) = _
      rw [Nat.cast_mul, Int.toNat_of_nonneg hm1.le, hnum_cast]
    have hL : ((((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b).toNat : ℕ) : ℤ) =
        (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b := Int.toNat_of_nonneg hn1.le
    exact_mod_cast hL.trans hZ.symm
  have hv_eq : (⟨((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d).toNat, by omega⟩ : ℕ+) = K * vA := by
    apply PNat.coe_injective
    have hZ : (((K * vA : ℕ+) : ℕ) : ℤ) = (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d := by
      change (((K : ℕ) * ((A : ℤ) * m + ((B : ℤ) - 1)).toNat : ℕ) : ℤ) = _
      rw [Nat.cast_mul, Int.toNat_of_nonneg hm2.le, hden_cast]
    have hL : ((((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d).toNat : ℕ) : ℤ) =
        (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d := Int.toNat_of_nonneg hn2.le
    exact_mod_cast hL.trans hZ.symm
  rw [hu_eq, hv_eq, map_mul, map_mul, circle_norm_mul_sub_mul]
  exact hmlt j

/-! ### Repaired and unconditional simultaneous Diophantine characterization and errata -/

/-- Under the non-degeneracy hypothesis `a ≠ c ∨ b ≠ d`, for any fixed `r : ℕ+`,
`diophApproxSet a b c d f ε` has positive lower asymptotic density for all
`f : Fin r → (ℕ+ →* Circle)` and `ε > 0` if and only if `a = c` and `a ∣ lcm(b, d)`. -/
theorem diophApproxSet_pos_lowerAsymptoticDensity_iff (r : ℕ+) {a c : ℕ+} {b d : ℤ}
    (hne : a ≠ c ∨ b ≠ d) :
    (∀ (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ), 0 < ε →
      0 < ProbabilityTheory.lowerAsymptoticDensity (diophApproxSet a b c d f ε)) ↔
      a = c ∧ (a : ℤ) ∣ (Int.lcm b d : ℤ) := by
  constructor
  · intro h
    by_contra hnot
    have hcond : a ≠ c ∨ (a = c ∧ b ≠ d ∧ ¬((a : ℤ) ∣ (Int.lcm b d : ℤ))) := by
      by_cases hac : a = c
      · have hndvd : ¬((a : ℤ) ∣ (Int.lcm b d : ℤ)) := fun hd ↦ hnot ⟨hac, hd⟩
        have hbd : b ≠ d := hne.resolve_left (fun h' ↦ h' hac)
        exact Or.inr ⟨hac, hbd, hndvd⟩
      · exact Or.inl hac
    obtain ⟨f₁, ε, hε, h0⟩ := exists_diophApproxSet_density_zero_of_not_dvd_lcm hcond
    let f : Fin r → (ℕ+ →* Circle) := fun _ ↦ f₁ 0
    have hset : diophApproxSet a b c d f ε = diophApproxSet a b c d (r := 1) f₁ ε := by
      ext n
      simp only [mem_diophApproxSet_iff, f]
      refine and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
      constructor
      · intro hj j₁
        have hj₁_lt : j₁.val < 1 := j₁.isLt
        have hj₁_eq : j₁ = 0 := Fin.ext (Nat.lt_one_iff.mp hj₁_lt)
        subst hj₁_eq
        exact hj ⟨0, r.pos⟩
      · intro hj _
        exact hj 0
    have hpos := h f ε hε
    rw [hset, h0] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨rfl, hdvd⟩ f ε hε
    exact lowerAsymptoticDensity_diophApproxSet_pos_of_dvd_lcm hdvd f hε

/-- Unconditional characterization without `a ≠ c ∨ b ≠ d`: for any fixed `r : ℕ+`,
`diophApproxSet a b c d f ε` has positive lower asymptotic density for all
`f : Fin r → (ℕ+ →* Circle)` and `ε > 0` if and only if `a = c` and either `a ∣ lcm(b, d)` or
`b = d`. -/
theorem diophApproxSet_pos_lowerAsymptoticDensity_iff_unconditional (r : ℕ+) (a c : ℕ+)
    (b d : ℤ) :
    (∀ (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ), 0 < ε →
      0 < ProbabilityTheory.lowerAsymptoticDensity (diophApproxSet a b c d f ε)) ↔
      a = c ∧ ((a : ℤ) ∣ (Int.lcm b d : ℤ) ∨ b = d) := by
  by_cases hne : a ≠ c ∨ b ≠ d
  · rw [diophApproxSet_pos_lowerAsymptoticDensity_iff r hne]
    constructor
    · rintro ⟨rfl, hdvd⟩; exact ⟨rfl, Or.inl hdvd⟩
    · rintro ⟨rfl, hdvd | rfl⟩
      · exact ⟨rfl, hdvd⟩
      · exact absurd rfl (hne.resolve_left (fun h ↦ h rfl))
  · push Not at hne
    rcases hne with ⟨rfl, rfl⟩
    constructor
    · intro _; exact ⟨rfl, Or.inr rfl⟩
    · intro _ f ε hε
      rw [lowerAsymptoticDensity_eq_one_of_cofinite (diophApproxSet_diag_cofinite a b f hε)]
      norm_num

/-- Counterexample showing that `a ≠ c ∨ b ≠ d` is necessary in `\label{thm:diophantine}`:
for any `r : ℕ+` and `(a, b, c, d) = (2, 1, 2, 1)`, `diophApproxSet 2 1 2 1 f ε` always has
positive lower asymptotic density even though `2 ∤ lcm(1, 1)`. -/
theorem diophApproxSet_2_1_2_1_counterexample (r : ℕ+) :
    (∀ (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ), 0 < ε →
      0 < ProbabilityTheory.lowerAsymptoticDensity (diophApproxSet 2 1 2 1 f ε)) ∧
      ¬((2 : ℤ) ∣ (Int.lcm (1 : ℤ) 1 : ℤ)) := by
  refine ⟨?_, by decide⟩
  exact (diophApproxSet_pos_lowerAsymptoticDensity_iff_unconditional r 2 2 1 1).mpr
    ⟨rfl, Or.inr rfl⟩

/-! ### Corollary and measure-preserving recurrence remark in Section 1 -/

/-- Unconditional simultaneous Diophantine approximation corollary: if `a ∣ lcm(b, d)`, then for
every `r : ℕ+` and `f : Fin r → (ℕ+ →* Circle)`,
`liminf_{n → ∞} sup_{j} ‖f_j(a * n + b) - f_j(a * n + d)‖ = 0`. -/
theorem liminf_sup_norm_sub_eq_zero_of_dvd_lcm {r a : ℕ+} {b d : ℤ}
    (hdvd : (a : ℤ) ∣ (Int.lcm b d : ℤ)) (f : Fin r → (ℕ+ →* Circle)) :
    Filter.liminf (fun n : ℕ ↦
      if h : 0 < (a : ℤ) * n + b ∧ 0 < (a : ℤ) * n + d then
        ⨆ j : Fin r,
          ‖((f j ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
            ((f j ⟨((a : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖
      else 0) Filter.atTop = 0 := by
  let g : ℕ → ℝ := fun n ↦
    if h : 0 < (a : ℤ) * n + b ∧ 0 < (a : ℤ) * n + d then
      ⨆ j : Fin r,
        ‖((f j ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
          ((f j ⟨((a : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖
    else 0
  have : Nonempty (Fin r) := ⟨⟨0, r.pos⟩⟩
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp [g]
    split_ifs
    · exact Real.iSup_nonneg fun j ↦ norm_nonneg _
    · exact le_rfl
  have hg_le_two : ∀ n : ℕ, g n ≤ 2 := by
    intro n
    dsimp [g]
    split_ifs
    · refine ciSup_le fun j ↦ ?_
      calc
        ‖((f j _ : Circle) : ℂ) - ((f j _ : Circle) : ℂ)‖
            ≤ ‖((f j _ : Circle) : ℂ)‖ + ‖((f j _ : Circle) : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp [Circle.norm_coe]
        _ = 2 := by norm_num
    · norm_num
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop g :=
    Filter.isCoboundedUnder_ge_of_le atTop hg_le_two
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop g :=
    Filter.isBoundedUnder_of ⟨0, hg_nonneg⟩
  have hlim_ge : 0 ≤ Filter.liminf g atTop :=
    Filter.le_liminf_of_le hcobdd (Eventually.of_forall hg_nonneg)
  have hlim_le : Filter.liminf g atTop ≤ 0 := by
    by_contra! hpos
    let ε : ℝ := Filter.liminf g atTop / 2
    have hε_pos : 0 < ε := half_pos hpos
    have hε_lt : ε < Filter.liminf g atTop := half_lt_self hpos
    have hev := Filter.eventually_lt_of_lt_liminf hε_lt hbdd
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hfin : (diophApproxSet a b a d f (ε / 2)).Finite := by
      refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hge
      rw [mem_diophApproxSet_iff] at hn
      rcases hn with ⟨_, h1, h2, hlt⟩
      have hgn_le : g n ≤ ε / 2 := by
        simp only [g, h1, h2, and_self, ↓reduceDIte]
        exact ciSup_le fun j ↦ (hlt j).le
      linarith [hN n hge]
    have hdens0 : ProbabilityTheory.lowerAsymptoticDensity
        (diophApproxSet a b a d f (ε / 2)) = 0 :=
      hfin.hasAsymptoticDensity_zero.lowerAsymptoticDensity_eq
    have hdens_pos :=
      lowerAsymptoticDensity_diophApproxSet_pos_of_dvd_lcm hdvd f (half_pos hε_pos)
    linarith
  exact le_antisymm hlim_le hlim_ge

private lemma indicator_sum_le_one_add_offDiag_dioph {X : Type*} (s : Finset ℕ+)
    (A : ℕ+ → Set X) (ω : X) :
    ∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω ≤
      1 + ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω := by
  classical
  let t : Finset ℕ+ := s.filter (fun i ↦ ω ∈ A i)
  have hsum1 : ∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω = (t.card : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    rfl
  have hfilter : s.offDiag.filter (fun p ↦ ω ∈ A p.1 ∩ A p.2) = t.offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Set.mem_inter_iff, t]
    tauto
  have hsum2 :
      ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω = (t.offDiag.card : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, hfilter]
  rw [hsum1, hsum2]
  have hcard : t.card ≤ 1 + t.offDiag.card := by
    rw [Finset.offDiag_card]
    rcases Nat.lt_trichotomy t.card 1 with h0 | h1 | h2
    · have : t.card = 0 := by omega
      simp [this]
    · simp [h1]
    · have hm : t.card * t.card - t.card = t.card * (t.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hge : t.card ≤ t.card * (t.card - 1) :=
        Nat.le_mul_of_pos_right t.card (by omega)
      omega
  exact_mod_cast hcard

private lemma lowerAsymptoticDensity_measurePreserving_inter_pos_of_eq_mul_pred.{u} {a b : ℕ+}
    (ha : (a : ℕ) = (b : ℕ) * ((b : ℕ) - 1)) (hb : 2 ≤ (b : ℕ))
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : ℕ+ → X → X) (hTmul : ∀ m n : ℕ+, T (m * n) = T m ∘ T n)
    (hTmp : ∀ n : ℕ+, MeasurePreserving (T n) μ μ)
    {B : Set X} (hB : MeasurableSet B) (hBpos : 0 < μ B) :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {n : ℕ | 0 < n ∧ ∃ (h1 : 0 < (a : ℤ) * n + (b : ℤ))
        (h2 : 0 < (a : ℤ) * n + ((b : ℤ) - 1)),
        0 < μ (T ⟨((a : ℤ) * n + (b : ℤ)).toNat, by have := h1; omega⟩ ⁻¹' B ∩
          T ⟨((a : ℤ) * n + ((b : ℤ) - 1)).toNat, by have := h2; omega⟩ ⁻¹' B)} := by
  have hB_ne_top : μ B ≠ ⊤ := measure_ne_top μ B
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hBpos.ne' hB_ne_top
  have hB_real_le : μ.real B ≤ 1 := by
    rw [Measure.real_def]
    calc (μ B).toReal ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ B))
      _ = 1 := by simp
  let k : ℕ := Nat.floor (μ.real B)⁻¹ + 1
  have hk_ge2 : 2 ≤ k := by
    have hinv_ge : ((1 : ℕ) : ℝ) ≤ (μ.real B)⁻¹ := by
      rw [Nat.cast_one]
      exact (one_le_inv₀ hB_real_pos).mpr hB_real_le
    have hfloor : 1 ≤ Nat.floor (μ.real B)⁻¹ := Nat.le_floor hinv_ge
    dsimp [k]
    omega
  have hk_gt : (μ.real B)⁻¹ < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (μ.real B)⁻¹
  have hk_mul : 1 < (k : ℝ) * μ.real B := by
    calc (1 : ℝ) = (μ.real B)⁻¹ * μ.real B := (inv_mul_cancel₀ hB_real_pos.ne').symm
      _ < (k : ℝ) * μ.real B := mul_lt_mul_of_pos_right hk_gt hB_real_pos
  obtain ⟨H, hH⟩ := exists_isNClique_interval_of_eq_mul_pred ha k hk_ge2
  let A : ℕ+ → Set X := fun n ↦ T n ⁻¹' B
  have hA_meas : ∀ n : ℕ+, MeasurableSet (A n) := fun n ↦ hB.preimage (hTmp n).measurable
  have hA_real : ∀ n : ℕ+, μ.real (A n) = μ.real B := fun n ↦ by
    simp only [Measure.real_def, A]
    rw [(hTmp n).measure_preimage hB.nullMeasurableSet]
  have hint_ind : ∀ E : Set X, MeasurableSet E → Integrable (E.indicator (1 : X → ℝ)) μ :=
    fun E hE ↦ (integrable_const (1 : ℝ)).indicator hE
  have hint_val : ∀ E : Set X, MeasurableSet E →
      ∫ ω, E.indicator (1 : X → ℝ) ω ∂μ = μ.real E := fun E hE ↦ integral_indicator_one hE
  let Srec : Set ℕ :=
    {n : ℕ | 0 < n ∧ ∃ (h1 : 0 < (a : ℤ) * n + (b : ℤ))
      (h2 : 0 < (a : ℤ) * n + ((b : ℤ) - 1)),
      0 < μ (T ⟨((a : ℤ) * n + (b : ℤ)).toNat, by have := h1; omega⟩ ⁻¹' B ∩
        T ⟨((a : ℤ) * n + ((b : ℤ) - 1)).toNat, by have := h2; omega⟩ ⁻¹' B)}
  have hblock : ∀ t : ℕ, ∃ x_t n_t g_t : ℕ,
      t * (H : ℕ) + 1 ≤ x_t ∧ x_t ≤ (t + 1) * (H : ℕ) ∧
      x_t = g_t * ((a : ℕ) * n_t + (b : ℕ)) ∧
      1 ≤ g_t ∧ g_t ≤ (H : ℕ) ∧
      n_t ∈ Srec := by
    intro t
    obtain ⟨s, hs_int, hs_clique⟩ := hH (t * (H : ℕ))
    have hint_lhs : Integrable (fun ω ↦ ∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω) μ :=
      integrable_finsetSum s fun i _ ↦ hint_ind (A i) (hA_meas i)
    have hint_off :
        Integrable (fun ω ↦ ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω) μ :=
      integrable_finsetSum s.offDiag fun p _ ↦
        hint_ind (A p.1 ∩ A p.2) ((hA_meas p.1).inter (hA_meas p.2))
    have hint_rhs :
        Integrable (fun ω ↦ 1 + ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω) μ :=
      (integrable_const (1 : ℝ)).add hint_off
    have hmono := integral_mono hint_lhs hint_rhs (indicator_sum_le_one_add_offDiag_dioph s A)
    have hlhs_eq :
        ∫ ω, (∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω) ∂μ = (k : ℝ) * μ.real B := by
      rw [integral_finsetSum s fun i _ ↦ hint_ind (A i) (hA_meas i)]
      calc ∑ i ∈ s, ∫ ω, (A i).indicator (1 : X → ℝ) ω ∂μ
          = ∑ i ∈ s, μ.real (A i) :=
            Finset.sum_congr rfl fun i _ ↦ hint_val (A i) (hA_meas i)
        _ = ∑ _ ∈ s, μ.real B := Finset.sum_congr rfl fun i _ ↦ hA_real i
        _ = (s.card : ℝ) * μ.real B := by simp [nsmul_eq_mul]
        _ = (k : ℝ) * μ.real B := by rw [hs_clique.card_eq]
    have hrhs_eq :
        ∫ ω, (1 + ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω) ∂μ =
          1 + ∑ p ∈ s.offDiag, μ.real (A p.1 ∩ A p.2) := by
      rw [integral_add (integrable_const (1 : ℝ)) hint_off, integral_const, smul_eq_mul, mul_one,
        integral_finsetSum s.offDiag fun p _ ↦
          hint_ind (A p.1 ∩ A p.2) ((hA_meas p.1).inter (hA_meas p.2))]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, add_right_inj]
      exact Finset.sum_congr rfl fun p _ ↦ hint_val _ ((hA_meas p.1).inter (hA_meas p.2))
    rw [hlhs_eq, hrhs_eq] at hmono
    have hsum_pos : 0 < ∑ p ∈ s.offDiag, μ.real (A p.1 ∩ A p.2) := by linarith
    have hex : ∃ p ∈ s.offDiag, 0 < μ.real (A p.1 ∩ A p.2) := by
      by_contra! hle
      exact hsum_pos.not_ge (Finset.sum_nonpos fun p hp ↦ hle p hp)
    obtain ⟨p, hp, hpreal⟩ := hex
    have hp_pos : 0 < μ (A p.1 ∩ A p.2) := by
      rw [Measure.real_def] at hpreal
      exact (ENNReal.toReal_pos_iff.mp hpreal).1
    rw [Finset.mem_offDiag] at hp
    have hadj : (mobiusGraph a (b : ℤ) a ((b : ℤ) - 1)).Adj p.1 p.2 :=
      hs_clique.isClique hp.1 hp.2.1 hp.2.2
    obtain ⟨x, y, g, n, hxy, hx_eq, hy_eq, hg_eq⟩ :=
      exists_common_factor_of_mobiusGraph_adj_pred hadj
    have hx_mem : x ∈ s := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.1
      · exact hp.2.1
    have hy_mem : y ∈ s := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.2.1
      · exact hp.1
    have hx_bnd := hs_int x hx_mem
    have hy_bnd := hs_int y hy_mem
    have hg_le : (g : ℕ) ≤ (H : ℕ) := by omega
    have hxy_pos : 0 < μ (T x ⁻¹' B ∩ T y ⁻¹' B) := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp_pos
      · simpa [A, Set.inter_comm] using hp_pos
    have hb1 : 1 ≤ (b : ℕ) := by omega
    have h1Z : 0 < (a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ) := by positivity
    have h2Z : 0 < (a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1) := by
      have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast a.pos
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast n.pos
      have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
      nlinarith
    let uNum : ℕ+ := ⟨((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat, by omega⟩
    let vDen : ℕ+ := ⟨((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat, by omega⟩
    have hx_mul : x = uNum * g := by
      apply PNat.coe_injective
      change (x : ℕ) = ((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat * (g : ℕ)
      have hnat : ((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat = (a : ℕ) * n + b := by
        have hZ : ((((a : ℤ) * ((n : ℕ) : ℤ) + (b : ℤ)).toNat : ℕ) : ℤ) =
            ((a : ℕ) * n + b : ℕ) := by
          rw [Int.toNat_of_nonneg h1Z.le]; push_cast; ring
        exact_mod_cast hZ
      rw [hnat, hx_eq, mul_comm]
    have hy_mul : y = vDen * g := by
      apply PNat.coe_injective
      change (y : ℕ) = ((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat * (g : ℕ)
      have hnat : ((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat =
          (a : ℕ) * n + ((b : ℕ) - 1) := by
        have hZ : ((((a : ℤ) * ((n : ℕ) : ℤ) + ((b : ℤ) - 1)).toNat : ℕ) : ℤ) =
            ((a : ℕ) * n + ((b : ℕ) - 1) : ℕ) := by
          rw [Int.toNat_of_nonneg h2Z.le, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1]
          push_cast; ring
        exact_mod_cast hZ
      rw [hnat, hy_eq, mul_comm]
    have hpre_eq : T x ⁻¹' B ∩ T y ⁻¹' B = T g ⁻¹' (T uNum ⁻¹' B ∩ T vDen ⁻¹' B) := by
      rw [hx_mul, hy_mul, hTmul uNum g, hTmul vDen g, Set.preimage_comp, Set.preimage_comp,
        Set.preimage_inter]
    have hmeas_uv : MeasurableSet (T uNum ⁻¹' B ∩ T vDen ⁻¹' B) :=
      (hA_meas uNum).inter (hA_meas vDen)
    have hmu_uv : 0 < μ (T uNum ⁻¹' B ∩ T vDen ⁻¹' B) := by
      rw [← (hTmp g).measure_preimage hmeas_uv.nullMeasurableSet, ← hpre_eq]
      exact hxy_pos
    have hn_mem : (n : ℕ) ∈ Srec := ⟨n.pos, h1Z, h2Z, hmu_uv⟩
    refine ⟨(x : ℕ), (n : ℕ), (g : ℕ), hx_bnd.1, ?_, hx_eq, g.pos, hg_le, hn_mem⟩
    linarith [hx_bnd.2]
  choose x n g hx_lo hx_hi hx_eq hg_pos hg_le hn_mem using hblock
  refine lowerAsymptoticDensity_pos_of_block_witnesses n g hn_mem ?_ hg_pos hg_le ?_
  · intro t
    calc n t ≤ (a : ℕ) * n t + (b : ℕ) :=
          Nat.le_trans (Nat.le_mul_of_pos_left (n t) a.pos) (Nat.le_add_right _ _)
      _ ≤ g t * ((a : ℕ) * n t + (b : ℕ)) := Nat.le_mul_of_pos_left _ (hg_pos t)
      _ = x t := (hx_eq t).symm
      _ ≤ (t + 1) * (H : ℕ) := hx_hi t
  · intro t₁ t₂ hg_eq hn_eq
    have hx_same : x t₁ = x t₂ := by rw [hx_eq t₁, hx_eq t₂, hg_eq, hn_eq]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x t₁ ≤ (t₁ + 1) * (H : ℕ) := hx_hi t₁
      have h2 : t₂ * (H : ℕ) + 1 ≤ x t₂ := hx_lo t₂
      have h3 : (t₁ + 1) * (H : ℕ) ≤ t₂ * (H : ℕ) := Nat.mul_le_mul_right (H : ℕ) hlt
      omega
    · have h1 : x t₂ ≤ (t₂ + 1) * (H : ℕ) := hx_hi t₂
      have h2 : t₁ * (H : ℕ) + 1 ≤ x t₁ := hx_lo t₁
      have h3 : (t₂ + 1) * (H : ℕ) ≤ t₁ * (H : ℕ) := Nat.mul_le_mul_right (H : ℕ) hgt
      omega

/-- Measure-preserving multiplicative recurrence density remark: if `a ∣ lcm(b, d)`,
then for any measure-preserving action `T` of `(ℕ+, ×)` on a probability space `(X, μ)` in
`Type u` and any measurable set `B` with `μ B > 0`, the set of positive integers `n` with
`μ (T (a * n + b) ⁻¹' B ∩ T (a * n + d) ⁻¹' B) > 0` has positive lower asymptotic density. -/
theorem lowerAsymptoticDensity_measurePreserving_inter_pos.{u} {a : ℕ+} {b d : ℤ}
    (hdvd : (a : ℤ) ∣ (Int.lcm b d : ℤ))
    {X : Type u} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (T : ℕ+ → X → X)
    (hTmul : ∀ m n : ℕ+, T (m * n) = T m ∘ T n)
    (hTmp : ∀ n : ℕ+, MeasureTheory.MeasurePreserving (T n) μ μ)
    {B : Set X} (hB : MeasurableSet B) (hBpos : 0 < μ B) :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {n : ℕ | 0 < n ∧ ∃ (h1 : 0 < (a : ℤ) * n + b) (h2 : 0 < (a : ℤ) * n + d),
        0 < μ (T ⟨((a : ℤ) * n + b).toNat, by have := h1; omega⟩ ⁻¹' B ∩
          T ⟨((a : ℤ) * n + d).toNat, by have := h2; omega⟩ ⁻¹' B)} := by
  by_cases hbd : b = d
  · subst hbd
    let S : Set ℕ :=
      {n : ℕ | 0 < n ∧ ∃ (h1 : 0 < (a : ℤ) * n + b) (h2 : 0 < (a : ℤ) * n + b),
        0 < μ (T ⟨((a : ℤ) * n + b).toNat, by have := h1; omega⟩ ⁻¹' B ∩
          T ⟨((a : ℤ) * n + b).toNat, by have := h2; omega⟩ ⁻¹' B)}
    have hfin : Sᶜ.Finite := by
      refine (Finset.range (b.natAbs + 1)).finite_toSet.subset fun n hn ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hge
      apply hn
      obtain ⟨hn0, hpos⟩ := pos_linear_of_ge_natAbs_succ a b hge
      refine ⟨hn0, hpos, hpos, ?_⟩
      rw [Set.inter_self, (hTmp ⟨((a : ℤ) * n + b).toNat, by omega⟩).measure_preimage
        hB.nullMeasurableSet]
      exact hBpos
    change 0 < ProbabilityTheory.lowerAsymptoticDensity S
    rw [lowerAsymptoticDensity_eq_one_of_cofinite hfin]
    norm_num
  wlog hdb : d < b generalizing b d
  · have hlt : b < d := lt_of_le_of_ne (le_of_not_gt hdb) hbd
    have hdvd' : (a : ℤ) ∣ (Int.lcm d b : ℤ) := by
      rw [Int.lcm_def, Nat.lcm_comm, ← Int.lcm_def]; exact hdvd
    have hset_eq :
        {n : ℕ | 0 < n ∧ ∃ (h1 : 0 < (a : ℤ) * n + b) (h2 : 0 < (a : ℤ) * n + d),
          0 < μ (T ⟨((a : ℤ) * n + b).toNat, by have := h1; omega⟩ ⁻¹' B ∩
            T ⟨((a : ℤ) * n + d).toNat, by have := h2; omega⟩ ⁻¹' B)} =
        {n : ℕ | 0 < n ∧ ∃ (h1 : 0 < (a : ℤ) * n + d) (h2 : 0 < (a : ℤ) * n + b),
          0 < μ (T ⟨((a : ℤ) * n + d).toNat, by have := h1; omega⟩ ⁻¹' B ∩
            T ⟨((a : ℤ) * n + b).toNat, by have := h2; omega⟩ ⁻¹' B)} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hn0, h1, h2, hμ⟩
        exact ⟨hn0, h2, h1, Set.inter_comm _ _ ▸ hμ⟩
      · rintro ⟨hn0, h2, h1, hμ⟩
        exact ⟨hn0, h1, h2, Set.inter_comm _ _ ▸ hμ⟩
    rw [hset_eq]
    exact this hdvd' (Ne.symm hbd) hlt
  obtain ⟨K, A, B₀, C, D, hB2, hAB, hlift⟩ := exists_affine_factor_of_lt_of_dvd_lcm hdb hdvd
  have hbase := lowerAsymptoticDensity_measurePreserving_inter_pos_of_eq_mul_pred.{u} hAB hB2
    μ T hTmul hTmp hB hBpos
  refine lowerAsymptoticDensity_pos_of_affine_image_subset C D ?_ hbase
  rintro _ ⟨m, hm, rfl⟩
  rcases hm with ⟨hm0, hm1, hm2, hμ_m⟩
  let mPN : ℕ+ := ⟨m, hm0⟩
  obtain ⟨hnum, hden⟩ := hlift mPN
  have hn0 : 0 < (C : ℕ) * m + (D : ℕ) := by positivity
  have hK_pos : (0 : ℤ) < (K : ℤ) := by exact_mod_cast K.pos
  have hnum_cast : (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b =
      (K : ℤ) * ((A : ℤ) * m + (B₀ : ℤ)) := by
    simpa [mPN] using hnum
  have hden_cast : (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d =
      (K : ℤ) * ((A : ℤ) * m + ((B₀ : ℤ) - 1)) := by
    simpa [mPN] using hden
  have hn1 : 0 < (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b := by
    rw [hnum_cast]; exact mul_pos hK_pos hm1
  have hn2 : 0 < (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d := by
    rw [hden_cast]; exact mul_pos hK_pos hm2
  refine ⟨hn0, hn1, hn2, ?_⟩
  let uA : ℕ+ := ⟨((A : ℤ) * m + (B₀ : ℤ)).toNat, by omega⟩
  let vA : ℕ+ := ⟨((A : ℤ) * m + ((B₀ : ℤ) - 1)).toNat, by omega⟩
  let uN : ℕ+ := ⟨((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b).toNat, by omega⟩
  let vN : ℕ+ := ⟨((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d).toNat, by omega⟩
  have hu_eq : uN = uA * K := by
    apply PNat.coe_injective
    have hZ : (((uA * K : ℕ+) : ℕ) : ℤ) = (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b := by
      change ((((A : ℤ) * m + (B₀ : ℤ)).toNat * (K : ℕ) : ℕ) : ℤ) = _
      rw [Nat.cast_mul, Int.toNat_of_nonneg hm1.le, mul_comm, hnum_cast]
    have hL : ((uN : ℕ) : ℤ) = (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b := by
      change ((((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + b).toNat : ℕ) : ℤ) = _
      exact Int.toNat_of_nonneg hn1.le
    exact_mod_cast hL.trans hZ.symm
  have hv_eq : vN = vA * K := by
    apply PNat.coe_injective
    have hZ : (((vA * K : ℕ+) : ℕ) : ℤ) = (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d := by
      change ((((A : ℤ) * m + ((B₀ : ℤ) - 1)).toNat * (K : ℕ) : ℕ) : ℤ) = _
      rw [Nat.cast_mul, Int.toNat_of_nonneg hm2.le, mul_comm, hden_cast]
    have hL : ((vN : ℕ) : ℤ) = (a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d := by
      change ((((a : ℤ) * ((C : ℕ) * m + (D : ℕ) : ℕ) + d).toNat : ℕ) : ℤ) = _
      exact Int.toNat_of_nonneg hn2.le
    exact_mod_cast hL.trans hZ.symm
  have hpre_eq : T uN ⁻¹' B ∩ T vN ⁻¹' B = T K ⁻¹' (T uA ⁻¹' B ∩ T vA ⁻¹' B) := by
    rw [hu_eq, hv_eq, hTmul uA K, hTmul vA K, Set.preimage_comp, Set.preimage_comp,
      Set.preimage_inter]
  have hmeas_uv : MeasurableSet (T uA ⁻¹' B ∩ T vA ⁻¹' B) :=
    (hB.preimage (hTmp uA).measurable).inter (hB.preimage (hTmp vA).measurable)
  change 0 < μ (T uN ⁻¹' B ∩ T vN ⁻¹' B)
  rw [hpre_eq, (hTmp K).measure_preimage hmeas_uv.nullMeasurableSet]
  exact hμ_m

end Papers.arxiv_2409_12936
