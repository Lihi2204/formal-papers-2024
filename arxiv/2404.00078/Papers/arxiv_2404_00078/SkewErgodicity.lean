module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.EuclideanTower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# No Invariant Measurable Sets for Pretransitive Two-Interval Skew Products

This module combines the Euclidean induction tower (`EuclideanTower`) and the concentration
rigidity lemma (`SkewConcentration`) with the Lebesgue differentiation theorem to prove
`twoIntervalSkew_no_invariant_set`: for any irrational `β ∈ (0, 1)` and pair `g₀, g₁` generating
a pretransitive action on a finite set `Sq`, there is no measurable equivariant `Finset Sq`
family `E : ℝ → Finset Sq` with `1 ≤ (E y).card < Fintype.card Sq` almost everywhere on `[0, 1)`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section MainDichotomy

private lemma lebesgue_density_good_ball {A : Set ℝ} (hAm : MeasurableSet A)
    (hA_sub : A ⊆ Ico 0 1) (hA_pos : 0 < volume A) {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, Ioo (y₀ - δ) (y₀ + δ) ⊆ Ico 0 1 ∧
      volume (Ioo (y₀ - δ) (y₀ + δ) \ A) ≤ ENNReal.ofReal (ε * (2 * δ)) := by
  let f : ℝ → ℝ≥0∞ := A.indicator fun _ ↦ (1 : ℝ≥0∞)
  have hf_m : AEMeasurable f volume := (measurable_const.indicator hAm).aemeasurable
  have hf_fin : ∫⁻ x, f x ∂volume ≠ ⊤ := by
    rw [lintegral_indicator hAm, setLIntegral_const, one_mul]
    exact ne_top_of_le_ne_top (by simp) (measure_mono hA_sub)
  have hae := Measure.ae_tendsto_setLAverage_ball volume hf_m hf_fin
  have hA0 : volume (A ∩ Ioo 0 1) ≠ 0 := by
    have hdiff : A \ (A ∩ Ioo 0 1) ⊆ {(0 : ℝ)} := fun x ⟨hxA, hxN⟩ ↦ by
      have hxI := hA_sub hxA
      rcases eq_or_lt_of_le hxI.1 with rfl | h0
      · rfl
      · exact False.elim (hxN ⟨hxA, h0, hxI.2⟩)
    intro h0
    have hle : volume A ≤ volume (A ∩ Ioo 0 1) + volume {(0 : ℝ)} := calc
      volume A ≤ volume ((A ∩ Ioo 0 1) ∪ {(0 : ℝ)}) := measure_mono fun x hx ↦ by
        by_cases h : x ∈ A ∩ Ioo 0 1
        · exact Or.inl h
        · exact Or.inr (hdiff ⟨hx, h⟩)
      _ ≤ volume (A ∩ Ioo 0 1) + volume {(0 : ℝ)} := measure_union_le _ _
    rw [h0, Real.volume_singleton, add_zero] at hle
    exact hA_pos.not_ge hle
  have hnot : ¬ (∀ᵐ y ∂volume, y ∉ A ∩ Ioo 0 1) := by
    rw [ae_iff]
    intro h0
    apply hA0
    convert h0 using 2
    ext y; simp; tauto
  have hex : ∃ y₀ ∈ A ∩ Ioo 0 1,
      Tendsto (fun r ↦ ⨍⁻ y in Metric.ball y₀ r, f y ∂volume) (𝓝[>] 0) (𝓝 (f y₀)) := by
    by_contra! hno
    exact hnot (hae.mono fun y hy hyA ↦ hno y hyA hy)
  obtain ⟨y₀, hy₀, hten⟩ := hex
  have hfy₀ : f y₀ = 1 := Set.indicator_of_mem hy₀.1 _
  rw [hfy₀] at hten
  have hlt1 : (1 - ENNReal.ofReal ε : ℝ≥0∞) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hε).ne'
  have hev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 - ENNReal.ofReal ε <
      ⨍⁻ y in Metric.ball y₀ r, f y ∂volume := hten (Ioi_mem_nhds hlt1)
  have hlim0 : 0 < min y₀ (1 - y₀) := lt_min hy₀.2.1 (sub_pos.mpr hy₀.2.2)
  have hev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min y₀ (1 - y₀)) := Ioo_mem_nhdsGT hlim0
  obtain ⟨δ, hδ_mem, hδ_avg⟩ := (hev2.and hev1).exists
  have hδ : 0 < δ := hδ_mem.1
  have hδ1 : δ < y₀ := hδ_mem.2.trans_le (min_le_left _ _)
  have hδ2 : δ < 1 - y₀ := hδ_mem.2.trans_le (min_le_right _ _)
  have hsub : Ioo (y₀ - δ) (y₀ + δ) ⊆ Ico 0 1 := fun y ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hball : Metric.ball y₀ δ = Ioo (y₀ - δ) (y₀ + δ) := Real.ball_eq_Ioo y₀ δ
  have hvol_ball : volume (Ioo (y₀ - δ) (y₀ + δ)) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have havg_eq : ⨍⁻ y in Metric.ball y₀ δ, f y ∂volume =
      volume (Ioo (y₀ - δ) (y₀ + δ) ∩ A) / ENNReal.ofReal (2 * δ) := by
    rw [setLAverage_eq, hball, hvol_ball]
    dsimp [f]
    rw [lintegral_indicator hAm, setLIntegral_const, one_mul, Measure.restrict_apply hAm,
      inter_comm, mul_comm, div_eq_mul_inv]
  rw [havg_eq] at hδ_avg
  have hA_ge : (1 - ENNReal.ofReal ε) * ENNReal.ofReal (2 * δ) ≤
      volume (Ioo (y₀ - δ) (y₀ + δ) ∩ A) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hδ_avg.le
  have hsplit : volume (Ioo (y₀ - δ) (y₀ + δ)) =
      volume (Ioo (y₀ - δ) (y₀ + δ) ∩ A) + volume (Ioo (y₀ - δ) (y₀ + δ) \ A) := by
    have hdisj : Disjoint (Ioo (y₀ - δ) (y₀ + δ) ∩ A) (Ioo (y₀ - δ) (y₀ + δ) \ A) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ hx2.2 hx1.2
    rw [← measure_union hdisj (measurableSet_Ioo.diff hAm), inter_union_sdiff]
  rw [hvol_ball] at hsplit
  have hdiff_le : volume (Ioo (y₀ - δ) (y₀ + δ) \ A) ≤ ENNReal.ofReal (ε * (2 * δ)) := by
    have hsum : (1 - ENNReal.ofReal ε) * ENNReal.ofReal (2 * δ) +
        volume (Ioo (y₀ - δ) (y₀ + δ) \ A) ≤ ENNReal.ofReal (2 * δ) := by
      calc (1 - ENNReal.ofReal ε) * ENNReal.ofReal (2 * δ) +
            volume (Ioo (y₀ - δ) (y₀ + δ) \ A)
          ≤ volume (Ioo (y₀ - δ) (y₀ + δ) ∩ A) + volume (Ioo (y₀ - δ) (y₀ + δ) \ A) :=
            add_le_add_left hA_ge _
        _ = ENNReal.ofReal (2 * δ) := hsplit.symm
    have heq_sub : ENNReal.ofReal (2 * δ) - (1 - ENNReal.ofReal ε) * ENNReal.ofReal (2 * δ) ≤
        ENNReal.ofReal (ε * (2 * δ)) := by
      rcases le_or_gt ε 1 with hε1 | hε1
      · have heq1 : (1 - ENNReal.ofReal ε) * ENNReal.ofReal (2 * δ) =
            ENNReal.ofReal ((1 - ε) * (2 * δ)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hε.le,
            ← ENNReal.ofReal_mul (sub_nonneg.mpr hε1)]
        rw [heq1, ← ENNReal.ofReal_sub _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      · have h0 : 1 - ENNReal.ofReal ε = 0 :=
          tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr hε1.le)
        rw [h0, zero_mul, tsub_zero]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hne_top : (1 - ENNReal.ofReal ε) * ENNReal.ofReal (2 * δ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        ENNReal.ofReal_ne_top
    exact (ENNReal.le_sub_of_add_le_left hne_top hsum).trans heq_sub
  exact ⟨y₀, hy₀.2, δ, hδ, hsub, hdiff_le⟩

private lemma finset_image_closure_invariant {Sq : Type*} [DecidableEq Sq]
    {h₀ h₁ : Equiv.Perm Sq} {C₀ : Finset Sq}
    (h0 : C₀.image h₀ = C₀) (h1 : C₀.image h₁ = C₀) :
    ∀ g ∈ Subgroup.closure {h₀, h₁}, C₀.image g = C₀ := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl; exacts [h0, h1]
  | one => ext x; simp
  | mul x y _ _ ihx ihy => rw [← finset_image_perm_mul, ihy, ihx]
  | inv x _ ihx => exact finset_image_perm_inv_eq x C₀ C₀ ihx

private lemma twoIntervalSkew_not_concentrated_on_left {Sq : Type*} [DecidableEq Sq]
    {g₀ g₁ : Equiv.Perm Sq} {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E)
    (hEm : ∀ T : Finset Sq, MeasurableSet { y | E y = T })
    {C₀ : Finset Sq}
    (hconc : volume { y ∈ Ico 0 S.a | E y ≠ C₀ } < ENNReal.ofReal (S.a / 100)) :
    ∀ g ∈ Subgroup.closure {g₀, g₁}, C₀.image g = C₀ := by
  by_cases hab : S.a < S.b
  · let hstep := euclidStep S
    have hlen : hstep.a + hstep.b = S.a := euclidStep_a_add_b_of_lt S hab
    have hconc' : volume { y ∈ Ico 0 (hstep.a + hstep.b) | E y ≠ C₀ } <
        ENNReal.ofReal ((hstep.a + hstep.b) / 100) := by
      simpa [hlen] using hconc
    have hres := twoIntervalSkew_not_concentrated hstep.hb (by linarith [hstep.ha])
      hstep.h₀ hstep.h₁ (hEm C₀) hstep.heq hconc'
    intro g hg
    rw [← hstep.hsub] at hg
    exact finset_image_closure_invariant hres.1 hres.2 g hg
  · have hne : S.a ≠ S.b := fun h ↦ S.hirr.ne_rat 1 (by rw [h, div_self S.hb.ne']; simp)
    have hba : S.b < S.a := lt_of_le_of_ne (not_lt.mp hab) hne.symm
    have heq_sub : ∀ᵐ y ∂(volume.restrict (Ico 0 S.a)),
        E (twoIntervalStep S.a S.b y) =
          (E y).image (twoIntervalPerm S.a S.b S.h₀ (S.h₁ * S.h₀) y) := by
      have hsplit : Ico 0 S.a = Ico 0 (S.a - S.b) ∪ Ico (S.a - S.b) S.a :=
        (Ico_union_Ico_eq_Ico (sub_nonneg.mpr hba.le) (by linarith [S.hb])).symm
      rw [hsplit, ae_restrict_union_iff]
      refine ⟨?_, ?_⟩
      · have hpull := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
          (T := Ico 0 (S.a - S.b)) (c := 0) measurableSet_Ico measurableSet_Ico
          (by rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith [S.hb]⟩) S.heq
        filter_upwards [ae_restrict_mem measurableSet_Ico, hpull] with y hy hyp
        have hlt_a : y < S.a := by linarith [hy.2, S.hb]
        rw [add_zero, twoIntervalStep_add_lt hlt_a,
          twoIntervalPerm_add_lt S.h₀ S.h₁ hlt_a] at hyp
        rw [twoIntervalStep_of_lt hy.2, twoIntervalPerm_of_lt S.h₀ (S.h₁ * S.h₀) hy.2]
        exact hyp
      · have hsub0 : (fun y ↦ y + 0) '' Ico (S.a - S.b) S.a ⊆ Ico 0 (S.a + S.b) := by
          rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith [hba], by linarith [S.hb]⟩
        have hsubb : (fun y ↦ y + S.b) '' Ico (S.a - S.b) S.a ⊆ Ico 0 (S.a + S.b) := by
          rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
        have hpull0 := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
          (T := Ico (S.a - S.b) S.a) (c := 0) measurableSet_Ico measurableSet_Ico hsub0 S.heq
        have hpullb := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b))
          (T := Ico (S.a - S.b) S.a) (c := S.b) measurableSet_Ico measurableSet_Ico hsubb S.heq
        filter_upwards [ae_restrict_mem measurableSet_Ico, hpull0, hpullb] with y hy hy0 hyb
        have hge_a : S.a ≤ y + S.b := by linarith [hy.1]
        rw [add_zero, twoIntervalStep_add_lt hy.2, twoIntervalPerm_add_lt S.h₀ S.h₁ hy.2] at hy0
        rw [twoIntervalStep_add_le hge_a, twoIntervalPerm_add_le S.h₀ S.h₁ hge_a] at hyb
        rw [twoIntervalStep_of_le hy.1, twoIntervalPerm_of_le S.h₀ (S.h₁ * S.h₀) hy.1,
          hyb, hy0, finset_image_perm_mul]
    have hres2 := twoIntervalSkew_not_concentrated S.hb hba S.h₀ (S.h₁ * S.h₀) (hEm C₀)
      heq_sub hconc
    have hgen : Subgroup.closure {S.h₀, S.h₁ * S.h₀} = Subgroup.closure {g₀, g₁} := by
      rw [← S.hsub]
      apply le_antisymm <;> rw [Subgroup.closure_le]
      · rintro x (rfl | rfl)
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))
      · rintro x (rfl | rfl)
        · exact Subgroup.subset_closure (by simp)
        · rw [show S.h₁ = (S.h₁ * S.h₀) * S.h₀⁻¹ by simp]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    intro g hg
    rw [← hgen] at hg
    exact finset_image_closure_invariant hres2.1 hres2.2 g hg

private lemma twoIntervalSkew_not_concentrated_on_right {Sq : Type*} [DecidableEq Sq]
    {g₀ g₁ : Equiv.Perm Sq} {E : ℝ → Finset Sq} (S : EuclidState Sq g₀ g₁ E)
    (hEm : ∀ T : Finset Sq, MeasurableSet { y | E y = T })
    {C₀ : Finset Sq}
    (hconc : volume { z ∈ Ico S.a (S.a + S.b) | E z ≠ C₀ } < ENNReal.ofReal (S.b / 100)) :
    ∀ g ∈ Subgroup.closure {g₀, g₁}, C₀.image g = C₀ := by
  by_cases hab : S.a < S.b
  · let E' : ℝ → Finset Sq := fun z ↦ E (z + S.a)
    have hEm' : MeasurableSet { z | E' z = C₀ } := by
      have heq : { z | E' z = C₀ } = (fun z ↦ z + S.a) ⁻¹' { y | E y = C₀ } := rfl
      rw [heq]
      exact (hEm C₀).preimage (measurable_id.add_const _)
    have hconc' : volume { z ∈ Ico 0 S.b | E' z ≠ C₀ } < ENNReal.ofReal (S.b / 100) := by
      have heq : { z ∈ Ico 0 S.b | E' z ≠ C₀ } =
          (fun z ↦ z + S.a) ⁻¹' { y ∈ Ico S.a (S.a + S.b) | E y ≠ C₀ } := by
        ext z
        simp only [E', mem_preimage, mem_Ico]
        exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨⟨by linarith, by linarith⟩, hne⟩,
          fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨⟨by linarith, by linarith⟩, hne⟩⟩
      rw [heq, measure_preimage_add_right]
      exact hconc
    have heq' : ∀ᵐ z ∂(volume.restrict (Ico 0 S.b)),
        E' (twoIntervalStep S.b (S.b - S.a) z) =
          (E' z).image (twoIntervalPerm S.b (S.b - S.a) (S.h₀ * S.h₁) S.h₁ z) := by
      have hsplit : Ico 0 S.b = Ico 0 S.a ∪ Ico S.a S.b :=
        (Ico_union_Ico_eq_Ico S.ha.le hab.le).symm
      rw [hsplit, ae_restrict_union_iff]
      refine ⟨?_, ?_⟩
      · have hsub1 : (fun z ↦ z + S.a) '' Ico 0 S.a ⊆ Ico 0 (S.a + S.b) := by
          rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith [S.ha], by linarith⟩
        have hsub2 : (fun z ↦ z + 0) '' Ico 0 S.a ⊆ Ico 0 (S.a + S.b) := by
          rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
        have hpull1 := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b)) (T := Ico 0 S.a)
          (c := S.a) measurableSet_Ico measurableSet_Ico hsub1 S.heq
        have hpull2 := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b)) (T := Ico 0 S.a)
          (c := 0) measurableSet_Ico measurableSet_Ico hsub2 S.heq
        filter_upwards [ae_restrict_mem measurableSet_Ico, hpull1, hpull2] with z hz hz1 hz2
        have hza : S.a ≤ z + S.a := by linarith [hz.1]
        rw [twoIntervalStep_add_le hza, twoIntervalPerm_add_le S.h₀ S.h₁ hza,
          add_sub_cancel_right] at hz1
        rw [add_zero, twoIntervalStep_add_lt hz.2, twoIntervalPerm_add_lt S.h₀ S.h₁ hz.2] at hz2
        have hlt_b : z < S.b - (S.b - S.a) := by linarith [hz.2]
        rw [twoIntervalStep_of_lt hlt_b, twoIntervalPerm_of_lt (S.h₀ * S.h₁) S.h₁ hlt_b]
        dsimp only [E']
        rw [show z + (S.b - S.a) + S.a = z + S.b by ring, hz2, hz1, finset_image_perm_mul]
      · have hsub1 : (fun z ↦ z + S.a) '' Ico S.a S.b ⊆ Ico 0 (S.a + S.b) := by
          rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith [S.ha], by linarith⟩
        have hpull1 := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b)) (T := Ico S.a S.b)
          (c := S.a) measurableSet_Ico measurableSet_Ico hsub1 S.heq
        filter_upwards [ae_restrict_mem measurableSet_Ico, hpull1] with z hz hz1
        have hza : S.a ≤ z + S.a := by linarith [hz.1, S.ha]
        rw [twoIntervalStep_add_le hza, twoIntervalPerm_add_le S.h₀ S.h₁ hza,
          add_sub_cancel_right] at hz1
        have hge_b : S.b - (S.b - S.a) ≤ z := by linarith [hz.1]
        rw [twoIntervalStep_of_le hge_b, twoIntervalPerm_of_le (S.h₀ * S.h₁) S.h₁ hge_b]
        dsimp only [E']
        rw [show z + (S.b - S.a) - S.b + S.a = z by ring, hz1]
    have hres := twoIntervalSkew_not_concentrated (sub_pos.mpr hab) (by linarith [S.ha])
      (S.h₀ * S.h₁) S.h₁ hEm' heq' hconc'
    have hgen : Subgroup.closure {S.h₀ * S.h₁, S.h₁} = Subgroup.closure {g₀, g₁} := by
      rw [← S.hsub]
      apply le_antisymm <;> rw [Subgroup.closure_le]
      · rintro x (rfl | rfl)
        · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))
        · exact Subgroup.subset_closure (by simp)
      · rintro x (rfl | rfl)
        · rw [show S.h₀ = (S.h₀ * S.h₁) * S.h₁⁻¹ by simp]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        · exact Subgroup.subset_closure (by simp)
    intro g hg
    rw [← hgen] at hg
    exact finset_image_closure_invariant hres.1 hres.2 g hg
  · have hne : S.a ≠ S.b := fun h ↦ S.hirr.ne_rat 1 (by rw [h, div_self S.hb.ne']; simp)
    have hba : S.b ≤ S.a := (lt_of_le_of_ne (not_lt.mp hab) hne.symm).le
    let hstep := euclidStep S
    have hlen : hstep.a + hstep.b = S.b := euclidStep_a_add_b_of_le S hba
    let D₀ := C₀.image S.h₁
    have hsub_in : (fun z ↦ z + S.a) '' Ico 0 S.b ⊆ Ico 0 (S.a + S.b) := by
      rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith [S.ha], by linarith⟩
    have hpull := ae_restrict_shift_pullback (S := Ico 0 (S.a + S.b)) (T := Ico 0 S.b)
      (c := S.a) measurableSet_Ico measurableSet_Ico hsub_in S.heq
    have hBad_eq : volume { z ∈ Ico 0 S.b | E z ≠ D₀ } ≤
        volume { y ∈ Ico S.a (S.a + S.b) | E y ≠ C₀ } := by
      have hae_z : ∀ᵐ z ∂(volume.restrict (Ico 0 S.b)),
          E z = (E (z + S.a)).image S.h₁ := by
        filter_upwards [ae_restrict_mem measurableSet_Ico, hpull] with z hz hzp
        have hge : S.a ≤ z + S.a := by linarith [hz.1]
        rw [twoIntervalStep_add_le hge, twoIntervalPerm_add_le S.h₀ S.h₁ hge,
          add_sub_cancel_right] at hzp
        exact hzp
      have hnull0 : volume { z ∈ Ico 0 S.b | ¬ E z = (E (z + S.a)).image S.h₁ } = 0 :=
        null_of_ae_restrict measurableSet_Ico hae_z
      have hsub_bad : { z ∈ Ico 0 S.b | E z ≠ D₀ } ⊆
          { z ∈ Ico 0 S.b | E (z + S.a) ≠ C₀ } ∪
            { z ∈ Ico 0 S.b | ¬ E z = (E (z + S.a)).image S.h₁ } := by
        intro z ⟨hz, hne⟩
        by_cases heq_z : E z = (E (z + S.a)).image S.h₁
        · exact Or.inl ⟨hz, fun hC ↦ hne (by rw [heq_z, hC])⟩
        · exact Or.inr ⟨hz, heq_z⟩
      have hsh_eq : volume { z ∈ Ico 0 S.b | E (z + S.a) ≠ C₀ } =
          volume { y ∈ Ico S.a (S.a + S.b) | E y ≠ C₀ } := by
        have heq_s : { z ∈ Ico 0 S.b | E (z + S.a) ≠ C₀ } =
            (fun z ↦ z + S.a) ⁻¹' { y ∈ Ico S.a (S.a + S.b) | E y ≠ C₀ } := by
          ext z
          simp only [mem_preimage, mem_Ico]
          exact ⟨fun ⟨⟨h1, h2⟩, h⟩ ↦ ⟨⟨by linarith, by linarith⟩, h⟩,
            fun ⟨⟨h1, h2⟩, h⟩ ↦ ⟨⟨by linarith, by linarith⟩, h⟩⟩
        rw [heq_s, measure_preimage_add_right]
      exact (measure_mono hsub_bad).trans
        ((measure_union_le _ _).trans (by rw [hnull0, add_zero, hsh_eq]))
    have hconc' : volume { z ∈ Ico 0 (hstep.a + hstep.b) | E z ≠ D₀ } <
        ENNReal.ofReal ((hstep.a + hstep.b) / 100) := by
      rw [hlen]
      exact hBad_eq.trans_lt hconc
    have hres := twoIntervalSkew_not_concentrated hstep.hb (by linarith [hstep.ha])
      hstep.h₀ hstep.h₁ (hEm D₀) hstep.heq hconc'
    have hD_fix : ∀ g ∈ Subgroup.closure {g₀, g₁}, D₀.image g = D₀ := by
      intro g hg
      rw [← hstep.hsub] at hg
      exact finset_image_closure_invariant hres.1 hres.2 g hg
    have hS1 : S.h₁ ∈ Subgroup.closure {g₀, g₁} := by
      rw [← S.hsub]; exact Subgroup.subset_closure (by simp)
    have hCD : C₀ = D₀ := by
      have hfix1 := hD_fix S.h₁ hS1
      have hinv := finset_image_perm_inv_eq S.h₁ D₀ D₀ hfix1
      dsimp only [D₀] at hinv
      rw [finset_image_perm_inv_eq S.h₁ C₀ (C₀.image S.h₁) rfl] at hinv
      exact hinv
    intro g hg
    rw [hCD]
    exact hD_fix g hg

/-- **No nontrivial measurable equivariant `Finset Sq` family**: for any irrational
`β ∈ (0, 1)` and pair `g₀, g₁` whose generated subgroup acts pretransitively on `Sq`, there is
no measurable map `E : ℝ → Finset Sq` that is equivariant under `twoIntervalStep 1 β` and
satisfies `1 ≤ (E y).card < Fintype.card Sq` almost everywhere on `[0, 1)`. -/
theorem twoIntervalSkew_no_invariant_set {Sq : Type*} [Fintype Sq] [DecidableEq Sq]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : Irrational β) (g₀ g₁ : Equiv.Perm Sq)
    (htrans : MulAction.IsPretransitive (Subgroup.closure {g₀, g₁}) Sq)
    {E : ℝ → Finset Sq} (hEm : ∀ S : Finset Sq, MeasurableSet { y | E y = S })
    (hcard : ∀ᵐ y ∂(volume.restrict (Ico 0 1)), 1 ≤ (E y).card ∧ (E y).card < Fintype.card Sq)
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 1)),
      E (twoIntervalStep 1 β y) = (E y).image (twoIntervalPerm 1 β g₀ g₁ y)) :
    False := by
  classical
  have hpos_ex : ∃ S₀ : Finset Sq, 0 < volume { y ∈ Ico 0 1 | E y = S₀ } ∧
      1 ≤ S₀.card ∧ S₀.card < Fintype.card Sq := by
    let GoodSet := { y ∈ Ico 0 1 | 1 ≤ (E y).card ∧ (E y).card < Fintype.card Sq }
    have hnull_bad : volume (Ico 0 1 \ GoodSet) = 0 := by
      have heq_set : { y ∈ Ico 0 1 | ¬ (1 ≤ (E y).card ∧ (E y).card < Fintype.card Sq) } =
          Ico 0 1 \ GoodSet := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_sep_iff, GoodSet, not_and]
        tauto
      rw [← heq_set]
      exact null_of_ae_restrict measurableSet_Ico hcard
    have hvol_good : 0 < volume GoodSet := by
      by_contra! hle
      have h0 : volume GoodSet = 0 := le_antisymm hle bot_le
      have h1 : volume (Ico (0 : ℝ) 1) ≤ volume GoodSet + volume (Ico 0 1 \ GoodSet) :=
        (measure_mono fun y hy ↦ by
          by_cases hg : y ∈ GoodSet
          · exact Or.inl hg
          · exact Or.inr ⟨hy, hg⟩).trans (measure_union_le _ _)
      rw [h0, hnull_bad, add_zero, Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at h1
      simp at h1
    have hsub_fin : GoodSet ⊆
        ⋃ S₀ ∈ (Finset.univ : Finset (Finset Sq)).filter
          (fun S₀ ↦ 1 ≤ S₀.card ∧ S₀.card < Fintype.card Sq),
        { y ∈ Ico 0 1 | E y = S₀ } := by
      intro y ⟨hy, h1, h2⟩
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) ⟨hy, rfl⟩
    by_contra hno
    push Not at hno
    have hzero : volume (⋃ S₀ ∈ (Finset.univ : Finset (Finset Sq)).filter
        (fun S₀ ↦ 1 ≤ S₀.card ∧ S₀.card < Fintype.card Sq),
        { y ∈ Ico 0 1 | E y = S₀ }) = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun S₀ hS₀ ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hS₀
      by_contra hpos
      exact (hno S₀ (pos_iff_ne_zero.mpr hpos) hS₀.2.1).not_gt hS₀.2.2
    exact hvol_good.not_ge ((measure_mono hsub_fin).trans_eq hzero)
  obtain ⟨S₀, hS₀_pos, hS₀_1, hS₀_lt⟩ := hpos_ex
  let A := { y ∈ Ico 0 1 | E y = S₀ }
  have hAm : MeasurableSet A := measurableSet_Ico.inter (hEm S₀)
  have hA_sub : A ⊆ Ico 0 1 := fun _ hy ↦ hy.1
  obtain ⟨y₀, _, δ, hδ, hIoo_sub, hdiff_le⟩ :=
    lebesgue_density_good_ball hAm hA_sub hS₀_pos (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨S, hS_len⟩ :=
    exists_euclidState_len_lt hβ0 hβ1 hβ g₀ g₁ heq (by positivity : 0 < δ / 10)
  have hpiece_len : ∀ p ∈ S.pieces, ∀ x y, x ∈ pieceImage S.a S.b p → y ∈ pieceImage S.a S.b p →
      |x - y| < δ / 2 := by
    intro p _ x y hx hy
    rw [pieceImage_eq_Ico] at hx hy
    by_cases hL : p.isLeft
    · simp only [hL, ↓reduceIte, mem_Ico] at hx hy
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2, S.hb, hS_len],
             by linarith [hx.1, hx.2, hy.1, hy.2, S.hb, hS_len]⟩
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [hL', Bool.false_eq_true, ↓reduceIte, mem_Ico] at hx hy
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2, S.ha, hS_len],
             by linarith [hx.1, hx.2, hy.1, hy.2, S.ha, hS_len]⟩
  let goodPieces := S.pieces.filter fun p ↦
    decide (pieceImage S.a S.b p ⊆ Ioo (y₀ - δ) (y₀ + δ))
  have hmid_cov : Ico (y₀ - δ / 2) (y₀ + δ / 2) ⊆
      ⋃ p ∈ goodPieces, pieceImage S.a S.b p := by
    intro x hx
    have hx01 : x ∈ Ico 0 1 := hIoo_sub ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← S.hpiece_cov] at hx01
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx01
    refine mem_iUnion₂.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true ?_⟩, hxp⟩
    intro z hz
    have hzx := hpiece_len p hp z x hz hxp
    rw [abs_sub_lt_iff] at hzx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgood_sum_vol : ENNReal.ofReal δ ≤
      ∑ i : Fin goodPieces.length, volume (pieceImage S.a S.b goodPieces[i]) := by
    have hdisj : Pairwise fun i j : Fin goodPieces.length ↦
        Disjoint (pieceImage S.a S.b goodPieces[i]) (pieceImage S.a S.b goodPieces[j]) := by
      intro i j hij
      exact lt_or_gt_of_ne (Fin.val_ne_of_ne hij) |>.elim
        (fun hlt ↦ (List.pairwise_iff_getElem.mp (S.hpiece_disj.filter _)) i.1 j.1 i.2 j.2 hlt)
        (fun hgt ↦ ((List.pairwise_iff_getElem.mp (S.hpiece_disj.filter _))
          j.1 i.1 j.2 i.2 hgt).symm)
    have hmeas : ∀ i : Fin goodPieces.length, MeasurableSet (pieceImage S.a S.b goodPieces[i]) :=
      fun i ↦ measurableSet_pieceImage S.a S.b _
    have hsub_u : Ico (y₀ - δ / 2) (y₀ + δ / 2) ⊆
        ⋃ i : Fin goodPieces.length, pieceImage S.a S.b goodPieces[i] := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hmid_cov hx)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxp⟩
    have hunion := measure_iUnion (μ := volume) hdisj hmeas
    rw [tsum_fintype] at hunion
    rw [← hunion]
    calc ENNReal.ofReal δ = volume (Ico (y₀ - δ / 2) (y₀ + δ / 2)) := by
          rw [Real.volume_Ico]; congr 1; ring
      _ ≤ volume (⋃ i : Fin goodPieces.length, pieceImage S.a S.b goodPieces[i]) :=
          measure_mono hsub_u
  have hbad_sum : ∑ i : Fin goodPieces.length, volume (pieceImage S.a S.b goodPieces[i] \ A) ≤
      ENNReal.ofReal ((1 / 1000 : ℝ) * (2 * δ)) := by
    have hdisj : Pairwise fun i j : Fin goodPieces.length ↦
        Disjoint (pieceImage S.a S.b goodPieces[i] \ A)
          (pieceImage S.a S.b goodPieces[j] \ A) := by
      intro i j hij
      have hd := lt_or_gt_of_ne (Fin.val_ne_of_ne hij) |>.elim
        (fun hlt ↦ (List.pairwise_iff_getElem.mp (S.hpiece_disj.filter _)) i.1 j.1 i.2 j.2 hlt)
        (fun hgt ↦ ((List.pairwise_iff_getElem.mp (S.hpiece_disj.filter _))
          j.1 i.1 j.2 i.2 hgt).symm)
      exact hd.mono sdiff_subset sdiff_subset
    have hmeas : ∀ i : Fin goodPieces.length,
        MeasurableSet (pieceImage S.a S.b goodPieces[i] \ A) :=
      fun i ↦ (measurableSet_pieceImage S.a S.b _).diff hAm
    have hsub_u : (⋃ i : Fin goodPieces.length, pieceImage S.a S.b goodPieces[i] \ A) ⊆
        Ioo (y₀ - δ) (y₀ + δ) \ A := by
      intro x hx
      obtain ⟨i, hxi, hxNA⟩ := mem_iUnion.mp hx
      have hip := List.getElem_mem i.2
      have hsub := of_decide_eq_true (List.mem_filter.mp hip).2
      exact ⟨hsub hxi, hxNA⟩
    have hunion := measure_iUnion (μ := volume) hdisj hmeas
    rw [tsum_fintype] at hunion
    rw [← hunion]
    exact (measure_mono hsub_u).trans hdiff_le
  have hex_win : ∃ i : Fin goodPieces.length,
      volume (pieceImage S.a S.b goodPieces[i] \ A) <
        ENNReal.ofReal ((if goodPieces[i].isLeft then S.a else S.b) / 100) := by
    by_contra! hge
    have h100 : ENNReal.ofReal (1 / 100) *
          ∑ i : Fin goodPieces.length, volume (pieceImage S.a S.b goodPieces[i]) ≤
        ∑ i : Fin goodPieces.length, volume (pieceImage S.a S.b goodPieces[i] \ A) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlen_i : volume (pieceImage S.a S.b goodPieces[i]) =
          ENNReal.ofReal (if goodPieces[i].isLeft then S.a else S.b) := by
        rw [pieceImage_eq_Ico]
        split_ifs <;> simp [Real.volume_Ico]
      rw [hlen_i, ← ENNReal.ofReal_mul (by norm_num)]
      have hmul_eq : (1 / 100 : ℝ) * (if goodPieces[i].isLeft then S.a else S.b) =
          (if goodPieces[i].isLeft then S.a else S.b) / 100 := by ring
      rw [hmul_eq]
      exact hge i
    have hcmp : ENNReal.ofReal (δ / 100) ≤ ENNReal.ofReal ((1 / 1000 : ℝ) * (2 * δ)) := by
      have hmul_δ : ENNReal.ofReal (δ / 100) ≤ ENNReal.ofReal (1 / 100) *
          ∑ i : Fin goodPieces.length, volume (pieceImage S.a S.b goodPieces[i]) := by
        calc ENNReal.ofReal (δ / 100)
            = ENNReal.ofReal (1 / 100) * ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
          _ ≤ ENNReal.ofReal (1 / 100) *
                ∑ i : Fin goodPieces.length, volume (pieceImage S.a S.b goodPieces[i]) :=
              mul_le_mul_of_nonneg_left hgood_sum_vol (by positivity)
      exact (hmul_δ.trans h100).trans hbad_sum
    have hreal := ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hcmp
    linarith
  obtain ⟨i, hwin_lt⟩ := hex_win
  have hip : goodPieces[i] ∈ S.pieces := (List.mem_filter.mp (List.getElem_mem i.2)).1
  let p := goodPieces[i]
  let C₀ := S₀.image (⇑(p.perm⁻¹ : Equiv.Perm Sq))
  have hpeq := S.hpiece_eq p hip
  have hconc_I : volume { y ∈ pieceInterval S.a S.b p.isLeft | E y ≠ C₀ } <
      ENNReal.ofReal ((if p.isLeft then S.a else S.b) / 100) := by
    have hae_iff : ∀ᵐ y ∂(volume.restrict (pieceInterval S.a S.b p.isLeft)),
        E y = C₀ ↔ ¬ (y + p.offset ∈ pieceImage S.a S.b p \ A) := by
      filter_upwards [ae_restrict_mem (measurableSet_pieceInterval S.a S.b p.isLeft),
        hpeq] with y hy hy_eq
      have hy_im : y + p.offset ∈ pieceImage S.a S.b p := ⟨y, hy, rfl⟩
      have hy_01 : y + p.offset ∈ Ico 0 1 := S.hpiece_sub p hip hy_im
      simp only [Set.mem_sdiff, A, mem_sep_iff, hy_im, true_and, hy_01, not_not]
      constructor
      · intro hEq
        rw [hy_eq, hEq]
        ext x; simp [C₀]
      · intro hEq
        have heq2 : (E y).image p.perm = S₀ := by rw [← hy_eq, hEq]
        exact (finset_image_perm_inv_eq p.perm (E y) S₀ heq2).symm
    have hnull_eq : volume { y ∈ pieceInterval S.a S.b p.isLeft | E y ≠ C₀ } ≤
        volume { y ∈ pieceInterval S.a S.b p.isLeft |
          y + p.offset ∈ pieceImage S.a S.b p \ A } := by
      have hm_p : MeasurableSet (pieceInterval S.a S.b p.isLeft) :=
        measurableSet_pieceInterval S.a S.b p.isLeft
      have hnull0 := null_of_ae_restrict hm_p hae_iff
      have hsub0 : { y ∈ pieceInterval S.a S.b p.isLeft | E y ≠ C₀ } ⊆
          { y ∈ pieceInterval S.a S.b p.isLeft | y + p.offset ∈ pieceImage S.a S.b p \ A } ∪
          { y ∈ pieceInterval S.a S.b p.isLeft |
            ¬ (E y = C₀ ↔ ¬ (y + p.offset ∈ pieceImage S.a S.b p \ A)) } := by
        intro y ⟨hy, hne⟩
        by_cases hiff : E y = C₀ ↔ ¬ (y + p.offset ∈ pieceImage S.a S.b p \ A)
        · exact Or.inl ⟨hy, not_not.mp fun hNA ↦ hne (hiff.mpr hNA)⟩
        · exact Or.inr ⟨hy, hiff⟩
      exact (measure_mono hsub0).trans ((measure_union_le _ _).trans (by rw [hnull0, add_zero]))
    have hsh_eq : volume { y ∈ pieceInterval S.a S.b p.isLeft |
        y + p.offset ∈ pieceImage S.a S.b p \ A } ≤
        volume (pieceImage S.a S.b p \ A) := by
      rw [volume_shift_preimage_eq]
      exact measure_mono inter_subset_right
    exact (hnull_eq.trans hsh_eq).trans_lt hwin_lt
  have hC₀_fix : ∀ g ∈ Subgroup.closure {g₀, g₁}, C₀.image g = C₀ := by
    by_cases hL : p.isLeft
    · simp only [hL, pieceInterval_true] at hconc_I
      exact twoIntervalSkew_not_concentrated_on_left S hEm hconc_I
    · have hL' : p.isLeft = false := Bool.eq_false_iff.mpr hL
      simp only [hL', pieceInterval_false] at hconc_I
      exact twoIntervalSkew_not_concentrated_on_right S hEm hconc_I
  have hC₀_card : C₀.card = S₀.card := Finset.card_image_of_injective S₀ p.perm⁻¹.injective
  have hC₀_ne : C₀.Nonempty := Finset.card_pos.mp (hC₀_card ▸ hS₀_1)
  have hC₀_proper : ∃ c₂ : Sq, c₂ ∉ C₀ := by
    by_contra! hall
    have hsub_u : Finset.univ ⊆ C₀ := fun x _ ↦ hall x
    have hle := Finset.card_le_card hsub_u
    rw [Finset.card_univ, hC₀_card] at hle
    exact hS₀_lt.not_ge hle
  obtain ⟨c₁, hc₁⟩ := hC₀_ne
  obtain ⟨c₂, hc₂⟩ := hC₀_proper
  obtain ⟨⟨g, hg⟩, hgc⟩ := htrans.exists_smul_eq c₁ c₂
  change g c₁ = c₂ at hgc
  have hmem : g c₁ ∈ C₀ := by
    rw [← hC₀_fix g hg]
    exact Finset.mem_image_of_mem _ hc₁
  exact hc₂ (hgc ▸ hmem)

end MainDichotomy

end Papers.arxiv_2404_00078
