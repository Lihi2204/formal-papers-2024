module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "Compact
   majority-minority districts almost never exist", arXiv:2408.05832,
   https://arxiv.org/abs/2408.05832. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05832.GridGeometry

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.EMetricSpace.CurveLength
import TauCeti.Topology.JordanCurve.Length
import TauCeti.Topology.MetricSpace.Arclength.SimpleClosed

/-!
# Buffon Closed-Curve Counting and Split-Precinct Bounds

Probabilistic arclength-averaging on rectifiable planar Jordan curves and the resulting
perimeter upper bound on split grid precincts for Alexeev-Mixon (`arXiv:2408.05832v1`) under
standard Lean axioms:

* Unit-length simple rectifiable subarcs `IsUnitLengthSubarc C U` and the identity
  `μH[1] U = 1`.
* Buffon closed-curve counting: if a rectifiable Jordan curve `C ⊆ R2` has length
  `(μH[1] C).toReal > 1` and every unit-length subsegment of `C` contains at most `t` points
  of a finite set `P ⊆ C`, drawing a unit-length subarc uniformly along the arclength
  parametrization yields `|P| ≤ t * length(C)`.
* Combining Buffon counting with the squares-per-unit-length bound gives that any rectifiable
  Jordan curve `C` with `length(C) > 1` intersects at most `4 * length(C)` unit squares (and
  at most `4 * length(C)` open unit-square interiors).

## Main declarations

* `Papers.«arxiv-2408.05832».IsUnitLengthSubarc`,
  `Papers.«arxiv-2408.05832».isUnitLengthSubarc_iff`,
  `Papers.«arxiv-2408.05832».isUnitLengthSubarc_hausdorffMeasure`.
* `Papers.«arxiv-2408.05832».buffon_closed_curve`.
* `Papers.«arxiv-2408.05832».card_unitPrecincts_inter_jordanCurve_le`,
  `Papers.«arxiv-2408.05832».card_unitPrecinctInteriors_inter_jordanCurve_le`.

## Source correspondence

* `main.tex` (`arXiv:2408.05832v1`):
  - Section 2 (`\label{lem.buffon}`, lines 143-151): `IsUnitLengthSubarc`,
    `buffon_closed_curve`.
  - Section 2 (`\label{thm.model free}` proof, lines 191-193) and Section 3 (line 228):
    `card_unitPrecincts_inter_jordanCurve_le`,
    `card_unitPrecinctInteriors_inter_jordanCurve_le`.

See `README.md#formalization-notes` for the Jordan-curve boundary note on planar voting
districts.
-/

public section

namespace Papers.arxiv_2408_05832

open Bornology Function MeasureTheory Metric Set
open scoped ENNReal

/-! ### 1. Unit-Length Subsegments -/

/-- A subset `U : Set R2` is a **unit-length subsegment** (simple rectifiable subarc of unit
length) of `C : Set R2` if `U ⊆ C` is the image of an injective continuous curve `γ : ℝ → R2`
on a compact interval `Icc a b` (`a ≤ b`) of total variation `1`. -/
def IsUnitLengthSubarc (C U : Set R2) : Prop :=
  ∃ γ : ℝ → R2, ∃ a b : ℝ,
    a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
    γ '' Icc a b = U ∧ U ⊆ C ∧ eVariationOn γ (Icc a b) = 1

/-- Unfolding characterization of `IsUnitLengthSubarc`. -/
@[simp]
theorem isUnitLengthSubarc_iff (C U : Set R2) :
    IsUnitLengthSubarc C U ↔
      ∃ γ : ℝ → R2, ∃ a b : ℝ,
        a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
        γ '' Icc a b = U ∧ U ⊆ C ∧ eVariationOn γ (Icc a b) = 1 := by
  rfl

/-- Every unit-length subsegment `U` of `C` has 1-dimensional Hausdorff measure `μH[1] U = 1`. -/
theorem isUnitLengthSubarc_hausdorffMeasure {C U : Set R2} (h : IsUnitLengthSubarc C U) :
    μH[1] U = 1 := by
  rcases h with ⟨γ, a, b, _, hcont, hinj, rfl, _, hvar⟩
  rw [← hcont.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Icc_self), hvar]

/-! ### 2. Two-Period Unit-Speed Parametrization and Buffon Counting -/

private noncomputable def twoPeriodCurve (g : ℝ → R2) (L u : ℝ) : R2 :=
  if u ≤ L then g u else g (u - L)

private lemma eqOn_twoPeriodCurve_first (g : ℝ → R2) (L : ℝ) :
    EqOn (twoPeriodCurve g L) g (Icc 0 L) :=
  fun _ hu ↦ ite_eq_left hu.2

private lemma eqOn_twoPeriodCurve_second {g : ℝ → R2} {L : ℝ} (hclosed : g 0 = g L) :
    EqOn (twoPeriodCurve g L) (fun u ↦ g (u - L)) (Icc L (2 * L)) := by
  intro u hu
  dsimp only [twoPeriodCurve]
  split_ifs with hle
  · have huL : u = L := le_antisymm hle hu.1
    rw [huL, sub_self, hclosed]
  · rfl

private lemma hasUnitSpeedOn_twoPeriodCurve_second {g : ℝ → R2} {L : ℝ}
    (hclosed : g 0 = g L) (hunit : HasUnitSpeedOn g (Icc 0 L)) :
    HasUnitSpeedOn (twoPeriodCurve g L) (Icc L (2 * L)) := by
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  have hsub : Icc L (2 * L) ∩ Icc x y = Icc x y :=
    inter_eq_self_of_subset_right (Icc_subset_Icc hx.1 hy.2)
  rw [hsub, eVariationOn.congr ((eqOn_twoPeriodCurve_second hclosed).mono
    (Icc_subset_Icc hx.1 hy.2))]
  have hmono : MonotoneOn (fun u : ℝ ↦ u - L) (Icc x y) :=
    fun _ _ _ _ h ↦ sub_le_sub_right h L
  have him : (fun u : ℝ ↦ u - L) '' Icc x y = Icc (x - L) (y - L) := by
    ext z
    simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨u, hu, huz⟩ ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      fun hz ↦ ⟨z + L, ⟨by linarith [hz.1], by linarith [hz.2]⟩, add_sub_cancel_right z L⟩⟩
  have hcomp : (fun u ↦ g (u - L)) = g ∘ fun u ↦ u - L := rfl
  rw [hcomp, eVariationOn.comp_eq_of_monotoneOn g (fun u ↦ u - L) hmono, him]
  have hx' : x - L ∈ Icc 0 L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y - L ∈ Icc 0 L := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub' : Icc 0 L ∩ Icc (x - L) (y - L) = Icc (x - L) (y - L) :=
    inter_eq_self_of_subset_right (Icc_subset_Icc hx'.1 hy'.2)
  rw [← hsub', hunit hx' hy']
  congr 1
  simp only [NNReal.coe_one, one_mul]
  ring

private lemma hasUnitSpeedOn_twoPeriodCurve {g : ℝ → R2} {L : ℝ}
    (hclosed : g 0 = g L) (hunit : HasUnitSpeedOn g (Icc 0 L)) :
    HasUnitSpeedOn (twoPeriodCurve g L) (Icc 0 (2 * L)) := by
  have hfirst : HasUnitSpeedOn (twoPeriodCurve g L) (Icc 0 L) := by
    intro x hx y hy
    rw [eVariationOn.congr ((eqOn_twoPeriodCurve_first g L).mono inter_subset_left)]
    exact hunit hx hy
  exact hfirst.Icc_Icc (hasUnitSpeedOn_twoPeriodCurve_second hclosed hunit)

private lemma image_twoPeriodCurve_subset {g : ℝ → R2} {C : Set R2} {L s : ℝ}
    (hL : 1 < L) (him : g '' Icc 0 L = C) (hs : s ∈ Ico 0 L) :
    twoPeriodCurve g L '' Icc s (s + 1) ⊆ C := by
  rintro _ ⟨u, hu, rfl⟩
  rw [← him]
  dsimp only [twoPeriodCurve]
  split_ifs with hle
  · exact ⟨u, ⟨hs.1.trans hu.1, hle⟩, rfl⟩
  · exact ⟨u - L, ⟨by linarith, by linarith [hu.2, hs.2]⟩, rfl⟩

private lemma injOn_twoPeriodCurve_unit {g : ℝ → R2} {L s : ℝ} (hL : 1 < L)
    (hrep : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L,
      g u = g v ↔ u = v ∨ (u = 0 ∧ v = L) ∨ (u = L ∧ v = 0))
    (hs : s ∈ Ico 0 L) :
    InjOn (twoPeriodCurve g L) (Icc s (s + 1)) := by
  intro u hu v hv heq
  wlog huv : u ≤ v generalizing u v
  · exact (this hv hu heq.symm (le_of_not_ge huv)).symm
  have hdiff : v - u ≤ 1 := by linarith [hu.1, hv.2]
  dsimp only [twoPeriodCurve] at heq
  by_cases hvL : v ≤ L
  · have huL : u ≤ L := huv.trans hvL
    rw [ite_eq_left huL, ite_eq_left hvL] at heq
    rcases (hrep u ⟨hs.1.trans hu.1, huL⟩ v ⟨hs.1.trans hv.1, hvL⟩).1 heq with
      h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · linarith
    · linarith
  · by_cases huL : u ≤ L
    · rw [ite_eq_left huL, ite_eq_right hvL] at heq
      have hv' : v - L ∈ Icc 0 L := ⟨by linarith, by linarith [hv.2, hs.2]⟩
      rcases (hrep u ⟨hs.1.trans hu.1, huL⟩ (v - L) hv').1 heq with
        h | ⟨_, hvL2⟩ | ⟨_, hv0⟩
      · linarith
      · linarith [hv.2, hs.2]
      · linarith
    · rw [ite_eq_right huL, ite_eq_right hvL] at heq
      have hu' : u - L ∈ Icc 0 L := ⟨by linarith, by linarith [hu.2, hs.2]⟩
      have hv' : v - L ∈ Icc 0 L := ⟨by linarith, by linarith [hv.2, hs.2]⟩
      rcases (hrep (u - L) hu' (v - L) hv').1 heq with h | ⟨hu0, _⟩ | ⟨_, hv0⟩
      · linarith
      · linarith
      · linarith

private lemma isUnitLengthSubarc_twoPeriodCurve {g : ℝ → R2} {C : Set R2} {L s : ℝ}
    (hL : 1 < L) (hclosed : g 0 = g L) (hunit : HasUnitSpeedOn g (Icc 0 L))
    (him : g '' Icc 0 L = C)
    (hrep : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L,
      g u = g v ↔ u = v ∨ (u = 0 ∧ v = L) ∨ (u = L ∧ v = 0))
    (hs : s ∈ Ico 0 L) :
    IsUnitLengthSubarc C (twoPeriodCurve g L '' Icc s (s + 1)) := by
  have hunit2 : HasUnitSpeedOn (twoPeriodCurve g L) (Icc 0 (2 * L)) :=
    hasUnitSpeedOn_twoPeriodCurve hclosed hunit
  have hsub2 : Icc s (s + 1) ⊆ Icc 0 (2 * L) :=
    Icc_subset_Icc hs.1 (by linarith [hs.2])
  have hcont : ContinuousOn (twoPeriodCurve g L) (Icc s (s + 1)) :=
    hunit2.lipschitzOnWith.continuousOn.mono hsub2
  have hvar : eVariationOn (twoPeriodCurve g L) (Icc s (s + 1)) = 1 := by
    have hs_mem : s ∈ Icc 0 (2 * L) := ⟨hs.1, by linarith [hs.2]⟩
    have hs1_mem : s + 1 ∈ Icc 0 (2 * L) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hinter : Icc 0 (2 * L) ∩ Icc s (s + 1) = Icc s (s + 1) :=
      inter_eq_self_of_subset_right hsub2
    rw [← hinter, hunit2 hs_mem hs1_mem]
    simp
  exact ⟨twoPeriodCurve g L, s, s + 1, by linarith, hcont,
    injOn_twoPeriodCurve_unit hL hrep hs, rfl, image_twoPeriodCurve_subset hL him hs, hvar⟩

private lemma twoPeriodCurve_eq_iff {g : ℝ → R2} {L τ u : ℝ}
    (hrep : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      g a = g b ↔ a = b ∨ (a = 0 ∧ b = L) ∨ (a = L ∧ b = 0))
    (hτ : τ ∈ Ico 0 L) (hu : u ∈ Ico 0 (2 * L)) :
    twoPeriodCurve g L u = g τ ↔ u = τ ∨ u = τ + L := by
  have hτ_cc : τ ∈ Icc 0 L := Ico_subset_Icc_self hτ
  dsimp only [twoPeriodCurve]
  split_ifs with huL
  · rw [hrep u ⟨hu.1, huL⟩ τ hτ_cc]
    constructor
    · rintro (rfl | ⟨_, hτL⟩ | ⟨hu_eq, hτ0⟩)
      · exact Or.inl rfl
      · linarith [hτ.2]
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · have hτ0 : τ = 0 := le_antisymm (by linarith) hτ.1
        subst hτ0
        exact Or.inr (Or.inr ⟨zero_add L, rfl⟩)
  · have hu' : u - L ∈ Icc 0 L := ⟨by linarith, by linarith [hu.2]⟩
    rw [hrep (u - L) hu' τ hτ_cc]
    constructor
    · rintro (h | ⟨hu0, _⟩ | ⟨huL2, _⟩)
      · exact Or.inr (by linarith)
      · linarith
      · linarith [hu.2]
    · rintro (rfl | rfl)
      · linarith [hτ.2]
      · exact Or.inl (add_sub_cancel_right τ L)

private lemma mem_image_twoPeriodCurve_iff {g : ℝ → R2} {L τ s : ℝ}
    (hL : 1 < L)
    (hrep : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      g a = g b ↔ a = b ∨ (a = 0 ∧ b = L) ∨ (a = L ∧ b = 0))
    (hτ : τ ∈ Ico 0 L) (hs : s ∈ Ico 0 L) :
    g τ ∈ twoPeriodCurve g L '' Icc s (s + 1) ↔
      τ ∈ Icc s (s + 1) ∨ τ + L ∈ Icc s (s + 1) := by
  rw [mem_image]
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    have hu2 : u ∈ Ico 0 (2 * L) := ⟨hs.1.trans hu.1, by linarith [hu.2, hs.2]⟩
    rcases (twoPeriodCurve_eq_iff hrep hτ hu2).1 hu_eq with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (h1 | h2)
    · refine ⟨τ, h1, (twoPeriodCurve_eq_iff hrep hτ ?_).2 (Or.inl rfl)⟩
      exact ⟨hτ.1, by linarith [hτ.2]⟩
    · refine ⟨τ + L, h2, (twoPeriodCurve_eq_iff hrep hτ ?_).2 (Or.inr rfl)⟩
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

private def hitWindow (L τ : ℝ) : Set ℝ :=
  {s ∈ Ico 0 L | τ ∈ Icc s (s + 1) ∨ τ + L ∈ Icc s (s + 1)}

private lemma hitWindow_eq_of_one_le {L τ : ℝ} (hτ : τ ∈ Ico 0 L) (h1 : 1 ≤ τ) :
    hitWindow L τ = Icc (τ - 1) τ := by
  ext s
  simp only [hitWindow, mem_Ico, mem_Icc]
  constructor
  · rintro ⟨⟨_, hsL⟩, ⟨hsτ, hτs⟩ | ⟨_, hτLs⟩⟩
    · exact ⟨by linarith, hsτ⟩
    · linarith
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨by linarith, hhi.trans_lt hτ.2⟩, Or.inl ⟨hhi, by linarith⟩⟩

private lemma hitWindow_eq_of_lt_one {L τ : ℝ} (hL : 1 < L) (hτ : τ ∈ Ico 0 L) (h1 : τ < 1) :
    hitWindow L τ = Icc 0 τ ∪ Ico (τ + L - 1) L := by
  ext s
  simp only [hitWindow, mem_Ico, mem_Icc, mem_union]
  constructor
  · rintro ⟨⟨hs0, hsL⟩, ⟨hsτ, _⟩ | ⟨ _, hτLs⟩⟩
    · exact Or.inl ⟨hs0, hsτ⟩
    · exact Or.inr ⟨by linarith, hsL⟩
  · rintro (⟨hs0, hsτ⟩ | ⟨hs_lo, hsL⟩)
    · exact ⟨⟨hs0, by linarith⟩, Or.inl ⟨hsτ, by linarith⟩⟩
    · exact ⟨⟨by linarith [hτ.1], hsL⟩, Or.inr ⟨by linarith [hτ.1], by linarith⟩⟩

private lemma measurableSet_hitWindow {L τ : ℝ} (hL : 1 < L) (hτ : τ ∈ Ico 0 L) :
    MeasurableSet (hitWindow L τ) := by
  by_cases h1 : 1 ≤ τ
  · rw [hitWindow_eq_of_one_le hτ h1]
    exact measurableSet_Icc
  · rw [hitWindow_eq_of_lt_one hL hτ (lt_of_not_ge h1)]
    exact measurableSet_Icc.union measurableSet_Ico

private lemma volume_real_hitWindow {L τ : ℝ} (hL : 1 < L) (hτ : τ ∈ Ico 0 L) :
    volume.real (hitWindow L τ) = 1 := by
  by_cases h1 : 1 ≤ τ
  · rw [hitWindow_eq_of_one_le hτ h1, measureReal_def, Real.volume_Icc]
    have hdiff : τ - (τ - 1) = 1 := by ring
    rw [hdiff, ENNReal.ofReal_one, ENNReal.toReal_one]
  · have hlt1 : τ < 1 := lt_of_not_ge h1
    rw [hitWindow_eq_of_lt_one hL hτ hlt1]
    have hdisj : Disjoint (Icc 0 τ) (Ico (τ + L - 1) L) := by
      rw [Set.disjoint_left]
      intro s hs1 hs2
      linarith [hs1.2, hs2.1]
    rw [measureReal_def, measure_union hdisj measurableSet_Ico, Real.volume_Icc,
      Real.volume_Ico, sub_zero]
    have hdiff : L - (τ + L - 1) = 1 - τ := by ring
    rw [hdiff, ← ENNReal.ofReal_add hτ.1 (by linarith), add_sub_cancel, ENNReal.ofReal_one,
      ENNReal.toReal_one]

private lemma setIntegral_indicator_hitWindow {L τ : ℝ} (hL : 1 < L) (hτ : τ ∈ Ico 0 L) :
    ∫ s in Ico 0 L, (hitWindow L τ).indicator (fun _ ↦ (1 : ℝ)) s = 1 := by
  have hmeas : MeasurableSet (hitWindow L τ) := measurableSet_hitWindow hL hτ
  have hsub : Ico 0 L ∩ hitWindow L τ = hitWindow L τ :=
    inter_eq_self_of_subset_right fun _ hs ↦ hs.1
  rw [setIntegral_indicator hmeas, hsub, setIntegral_const, smul_eq_mul, mul_one,
    volume_real_hitWindow hL hτ]

/-- **Buffon closed-curve lemma**: if `C ⊆ R2` is a rectifiable Jordan curve with
`1 < (μH[1] C).toReal` and `P ⊆ C` is a finite point set such that every unit-length
subsegment of `C` contains at most `t` points of `P`, then
`(P.ncard : ℝ) ≤ t * (μH[1] C).toReal`. -/
theorem buffon_closed_curve {C P : Set R2} {t : ℝ}
    (hJ : TauCeti.IsJordanCurve C) (hfin : μH[1] C ≠ ∞)
    (hlen : 1 < (μH[1] C).toReal)
    (hP_fin : P.Finite) (hP_sub : P ⊆ C)
    (hsub : ∀ U : Set R2, IsUnitLengthSubarc C U → ((P ∩ U).ncard : ℝ) ≤ t) :
    (P.ncard : ℝ) ≤ t * (μH[1] C).toReal := by
  classical
  set L : ℝ := (μH[1] C).toReal
  obtain ⟨γ₀, hγ₀_cont, hγ₀_closed, hγ₀_inj, hγ₀_bv, hγ₀_im⟩ :=
    (TauCeti.isJordanCurve_and_hausdorffMeasure_lt_top_iff (X := R2) zero_lt_one).1
      ⟨hJ, hfin.lt_top⟩
  have hL_eq : (eVariationOn γ₀ (Icc 0 1)).toReal = L := by
    rw [hγ₀_cont.eVariationOn_eq_hausdorffMeasure_image (hγ₀_inj.mono Ioo_subset_Ico_self),
      hγ₀_im]
  obtain ⟨g, _, hg_unit, _, hg0, hgL, hg_im, hg_rep⟩ :=
    hγ₀_bv.exists_simple_closed_arclength_parametrization hγ₀_cont hγ₀_inj hγ₀_closed zero_le_one
  rw [hL_eq] at hg_unit hgL hg_im hg_rep
  rw [hγ₀_im] at hg_im
  have hg_closed : g 0 = g L := hg0.trans (hγ₀_closed.trans hgL.symm)
  have hg_im_co : g '' Ico 0 L = C := by
    refine subset_antisymm ((image_mono Ico_subset_Icc_self).trans hg_im.subset) ?_
    rw [← hg_im]
    rintro _ ⟨u, hu, rfl⟩
    by_cases huL : u = L
    · exact ⟨0, ⟨le_rfl, by linarith⟩, by rw [huL, hg_closed]⟩
    · exact ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 huL⟩, rfl⟩
  let F : Finset R2 := hP_fin.toFinset
  have hmemC (x : R2) (hx : x ∈ F) : ∃ τ ∈ Ico 0 L, g τ = x := by
    have hxC : x ∈ g '' Ico 0 L := by
      rw [hg_im_co]
      exact hP_sub ((Set.Finite.mem_toFinset hP_fin).1 hx)
    exact hxC
  let τ : R2 → ℝ := fun x ↦ if hx : x ∈ F then (hmemC x hx).choose else 0
  have hτ_mem {x : R2} (hx : x ∈ F) : τ x ∈ Ico 0 L := by
    simp only [τ, hx, ↓reduceDIte]
    exact (hmemC x hx).choose_spec.1
  have hτ_eq {x : R2} (hx : x ∈ F) : g (τ x) = x := by
    simp only [τ, hx, ↓reduceDIte]
    exact (hmemC x hx).choose_spec.2
  let U : ℝ → Set R2 := fun s ↦ twoPeriodCurve g L '' Icc s (s + 1)
  let ind : R2 → ℝ → ℝ := fun x ↦ (hitWindow L (τ x)).indicator (fun _ ↦ (1 : ℝ))
  have hind_int {x : R2} (hx : x ∈ F) : IntegrableOn (ind x) (Ico 0 L) volume := by
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ico 0 L)) :=
      integrableOn_const (hs := by simp [Real.volume_Ico])
    exact hconst.indicator (measurableSet_hitWindow hlen (hτ_mem hx))
  have hsum_eq (s : ℝ) (hs : s ∈ Ico 0 L) :
      (∑ x ∈ F, ind x s) = ((P ∩ U s).ncard : ℝ) := by
    have hpt (x : R2) (hx : x ∈ F) : ind x s = if x ∈ U s then 1 else 0 := by
      dsimp only [ind]
      by_cases hxU : x ∈ U s
      · have hsW : s ∈ hitWindow L (τ x) := by
          refine ⟨hs, ?_⟩
          rw [← mem_image_twoPeriodCurve_iff hlen hg_rep (hτ_mem hx) hs, hτ_eq hx]
          exact hxU
        rw [indicator_of_mem hsW, ite_eq_left hxU]
      · have hsW : s ∉ hitWindow L (τ x) := by
          intro hmem
          apply hxU
          rw [← hτ_eq hx, mem_image_twoPeriodCurve_iff hlen hg_rep (hτ_mem hx) hs]
          exact hmem.2
        rw [indicator_of_notMem hsW, ite_eq_right hxU]
    rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
    have hset : ((F.filter (· ∈ U s) : Finset R2) : Set R2) = P ∩ U s := by
      ext x
      simp [F]
    rw [← Set.ncard_coe_finset, hset]
  have hsum_int : IntegrableOn (fun s ↦ ∑ x ∈ F, ind x s) (Ico 0 L) volume :=
    integrable_finsetSum F fun x hx ↦ hind_int hx
  have hcard_eq_int : (P.ncard : ℝ) = ∫ s in Ico 0 L, ∑ x ∈ F, ind x s := by
    rw [integral_finsetSum F (fun x hx ↦ hind_int hx)]
    have h1 : ∀ x ∈ F, ∫ s in Ico 0 L, ind x s = 1 :=
      fun x hx ↦ setIntegral_indicator_hitWindow hlen (hτ_mem hx)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card P hP_fin]
  have hint_le : ∫ s in Ico 0 L, ∑ x ∈ F, ind x s ≤ ∫ _ in Ico 0 L, t := by
    refine setIntegral_mono_on hsum_int
      (integrableOn_const (hs := by simp [Real.volume_Ico])) measurableSet_Ico ?_
    intro s hs
    rw [hsum_eq s hs]
    exact hsub (U s) (isUnitLengthSubarc_twoPeriodCurve hlen hg_closed hg_unit hg_im hg_rep hs)
  have hconst_int : ∫ _ in Ico 0 L, t = t * L := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (by linarith), mul_comm]
  linarith

/-! ### 3. Split-Precinct Bounds for Rectifiable Jordan Curves -/

/-- Combining the squares-per-unit-length bound with the Buffon closed-curve lemma: every
rectifiable Jordan curve `C ⊆ R2` with `1 < (μH[1] C).toReal` intersects at most
`4 * (μH[1] C).toReal` half-open unit precincts `unitPrecinct p`. -/
theorem card_unitPrecincts_inter_jordanCurve_le {C : Set R2}
    (hJ : TauCeti.IsJordanCurve C) (hfin : μH[1] C ≠ ∞)
    (hlen : 1 < (μH[1] C).toReal) :
    (Set.ncard {p : ℤ × ℤ | (unitPrecinct p ∩ C).Nonempty} : ℝ) ≤
      4 * (μH[1] C).toReal := by
  let Q : Set (ℤ × ℤ) := {p : ℤ × ℤ | (unitPrecinct p ∩ C).Nonempty}
  have hQ_fin : Q.Finite := finite_unitPrecinct_inter_nonempty hJ.isCompact.isBounded
  have _ : Finite Q := hQ_fin.to_subtype
  let f : Q → R2 := fun p ↦ p.2.choose
  have hf_mem (p : Q) : f p ∈ unitPrecinct p.1 ∩ C := p.2.choose_spec
  have hf_idx (p : Q) : precinctIndex (f p) = p.1 :=
    (eq_precinctIndex_of_mem_unitPrecinct (hf_mem p).1).symm
  have hf_inj : Injective f := by
    intro p q hpq
    apply Subtype.ext
    rw [← hf_idx p, ← hf_idx q, hpq]
  let P : Set R2 := range f
  have hP_fin : P.Finite := Set.finite_range f
  have hP_sub : P ⊆ C := by
    rintro _ ⟨p, rfl⟩
    exact (hf_mem p).2
  have hP_card : P.ncard = Q.ncard := by
    change (range f).ncard = Q.ncard
    rw [← image_univ, Set.ncard_image_of_injective univ hf_inj, Set.ncard_coe]
  have hidx_inj : InjOn precinctIndex P := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    have hpq : p = q := Subtype.ext (by rw [← hf_idx p, ← hf_idx q, h])
    rw [hpq]
  have hsub : ∀ U : Set R2, IsUnitLengthSubarc C U → ((P ∩ U).ncard : ℝ) ≤ 4 := by
    rintro U ⟨γ, a, b, _, hcont, _, rfl, _, hvar⟩
    let Q_U : Set (ℤ × ℤ) := {p : ℤ × ℤ | (unitPrecinct p ∩ (γ '' Icc a b)).Nonempty}
    have hQU_fin : Q_U.Finite :=
      finite_unitPrecinct_inter_nonempty (isCompact_Icc.image_of_continuousOn hcont).isBounded
    have hle4 : (P ∩ (γ '' Icc a b)).ncard ≤ 4 := by
      refine (Set.ncard_le_ncard_of_injOn precinctIndex ?_
        (hidx_inj.mono inter_subset_left) hQU_fin).trans
        (card_unitPrecincts_inter_curve_le_four hcont hvar.le)
      rintro x ⟨_, hxU⟩
      exact ⟨x, mem_unitPrecinct_precinctIndex x, hxU⟩
    exact_mod_cast hle4
  rw [← hP_card]
  exact buffon_closed_curve hJ hfin hlen hP_fin hP_sub hsub

/-- Every rectifiable Jordan curve `C ⊆ R2` with `1 < (μH[1] C).toReal` intersects the open
interior `unitPrecinctInterior p` of at most `4 * (μH[1] C).toReal` unit precincts. -/
theorem card_unitPrecinctInteriors_inter_jordanCurve_le {C : Set R2}
    (hJ : TauCeti.IsJordanCurve C) (hfin : μH[1] C ≠ ∞)
    (hlen : 1 < (μH[1] C).toReal) :
    (Set.ncard {p : ℤ × ℤ | (unitPrecinctInterior p ∩ C).Nonempty} : ℝ) ≤
      4 * (μH[1] C).toReal := by
  have hsub : {p : ℤ × ℤ | (unitPrecinctInterior p ∩ C).Nonempty} ⊆
      {p : ℤ × ℤ | (unitPrecinct p ∩ C).Nonempty} := by
    rintro p ⟨x, hxp, hxC⟩
    exact ⟨x, unitPrecinctInterior_subset_unitPrecinct p hxp, hxC⟩
  have hfin_sq : {p : ℤ × ℤ | (unitPrecinct p ∩ C).Nonempty}.Finite :=
    finite_unitPrecinct_inter_nonempty hJ.isCompact.isBounded
  have hle : Set.ncard {p : ℤ × ℤ | (unitPrecinctInterior p ∩ C).Nonempty} ≤
      Set.ncard {p : ℤ × ℤ | (unitPrecinct p ∩ C).Nonempty} :=
    Set.ncard_le_ncard hsub hfin_sq
  exact (Nat.cast_le.2 hle).trans (card_unitPrecincts_inter_jordanCurve_le hJ hfin hlen)

end Papers.arxiv_2408_05832
