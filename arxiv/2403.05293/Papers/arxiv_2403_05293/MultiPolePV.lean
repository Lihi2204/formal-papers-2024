module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05293.ModifiedPrincipalValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Pole Principal Value Calculus on Bounded Intervals

This module develops the global multi-pole properties of `HasModifiedPVOn`, `modifiedPVOn`,
`HasCauchyPVOn`, and `cauchyPVOn` on `[0, τ]` from Appendix A and
Appendix C.3 of Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`).

All results in this module rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2403_05293.HasModifiedPVOn.unique`,
  `Papers.arxiv_2403_05293.HasModifiedPVOn.modifiedPVOn_eq`,
  `Papers.arxiv_2403_05293.HasCauchyPVOn.unique`,
  `Papers.arxiv_2403_05293.HasCauchyPVOn.cauchyPVOn_eq`: uniqueness and value characterization
  independent of isolation radii.
* `Papers.arxiv_2403_05293.hasModifiedPVOn_iff_chain_of_continuousOn`,
  `Papers.arxiv_2403_05293.hasCauchyPVOn_iff_chain_of_continuousOn`: equivalence with any
  valid isolation radius choice under off-pole continuity.
* `Papers.arxiv_2403_05293.HasModifiedPVOn.of_intervalIntegrable`,
  `Papers.arxiv_2403_05293.HasCauchyPVOn.of_intervalIntegrable`,
  `Papers.arxiv_2403_05293.hasModifiedPVOn_of_disjoint`,
  `Papers.arxiv_2403_05293.hasCauchyPVOn_of_disjoint`: agreement with ordinary interval
  integrals when integrable or pole-free.
* `Papers.arxiv_2403_05293.HasModifiedPVOn.add`,
  `Papers.arxiv_2403_05293.HasModifiedPVOn.sub`,
  `Papers.arxiv_2403_05293.HasCauchyPVOn.add`,
  `Papers.arxiv_2403_05293.HasCauchyPVOn.sub`,
  `Papers.arxiv_2403_05293.HasModifiedPVOn.congr_off_poles`,
  `Papers.arxiv_2403_05293.HasCauchyPVOn.congr_off_poles`: linearity and off-pole congruence.
* `Papers.arxiv_2403_05293.HasModifiedPVOn.extend_right`,
  `Papers.arxiv_2403_05293.hasModifiedPVOn_insert_of_tendsto_asymmetric`,
  `Papers.arxiv_2403_05293.hasCauchyPVOn_neg_deriv_of_jump_zero`: endpoint extension, inductive
  pole insertion across a new pole, and fundamental theorem of calculus across interior poles with
  vanishing symmetric jumps.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Chain Invariance, Uniqueness, and Equivalence with Any Isolation Radii -/

private lemma chain_unique_same_radii {lam : ℝ} {f : ℝ → ℝ} {a b : ℝ} {L : List ℝ} {ε : ℝ → ℝ}
    {v₁ v₂ : ℝ} (h₁ : HasModifiedPVChain lam f a L b ε v₁)
    (h₂ : HasModifiedPVChain lam f a L b ε v₂) : v₁ = v₂ := by
  induction L generalizing a v₁ v₂ with
  | nil =>
    exact (hasModifiedPVChain_nil.mp h₁).2.trans (hasModifiedPVChain_nil.mp h₂).2.symm
  | cons T rest ih =>
    rcases hasModifiedPVChain_cons.mp h₁ with ⟨vp₁, vr₁, _, hp₁, hr₁, rfl⟩
    rcases hasModifiedPVChain_cons.mp h₂ with ⟨vp₂, vr₂, _, hp₂, hr₂, rfl⟩
    rw [hp₁.unique hp₂, ih hr₁ hr₂]

private lemma chain_shift_left {lam : ℝ} {f : ℝ → ℝ} {a₀ a₁ b : ℝ} {L : List ℝ} {ε : ℝ → ℝ}
    {v₁ : ℝ} (hint : IntervalIntegrable f volume a₀ a₁)
    (h₁ : HasModifiedPVChain lam f a₁ L b ε v₁) :
    HasModifiedPVChain lam f a₀ L b ε ((∫ t in a₀..a₁, f t) + v₁) := by
  cases L with
  | nil =>
    rcases hasModifiedPVChain_nil.mp h₁ with ⟨h1, h2⟩
    exact hasModifiedPVChain_nil.mpr ⟨hint.trans h1,
      by rw [h2, intervalIntegral.integral_add_adjacent_intervals hint h1]⟩
  | cons T rest =>
    rcases hasModifiedPVChain_cons.mp h₁ with ⟨vp, vr, hintT, hp, hr, rfl⟩
    exact hasModifiedPVChain_cons.mpr ⟨vp, vr, hint.trans hintT, hp, hr, by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint hintT]; ring⟩

private lemma chain_shrink_radii {lam : ℝ} {f : ℝ → ℝ} {a b : ℝ} {L : List ℝ}
    {ε₁ ε₂ : ℝ → ℝ} {v₂ : ℝ} (hpos : ∀ T ∈ L, 0 < ε₁ T ∧ ε₁ T ≤ ε₂ T)
    (h₂ : HasModifiedPVChain lam f a L b ε₂ v₂) :
    HasModifiedPVChain lam f a L b ε₁ v₂ := by
  induction L generalizing a v₂ with
  | nil =>
    rw [hasModifiedPVChain_nil] at h₂ ⊢; exact h₂
  | cons T rest ih =>
    rcases hasModifiedPVChain_cons.mp h₂ with ⟨vp₂, vr₂, hintA, hp₂, hr₂, rfl⟩
    have hT := hpos T List.mem_cons_self
    rcases hp₂.shrink_radius hT.1 hT.2 with ⟨hintL, hintR, hp₁⟩
    refine hasModifiedPVChain_cons.mpr ⟨_, _, hintA.trans hintL, hp₁,
      ih (fun S hS ↦ hpos S (List.mem_cons_of_mem T hS)) (chain_shift_left hintR hr₂), ?_⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals hintA hintL]

private lemma chain_unshift_left {lam : ℝ} {f : ℝ → ℝ} {a₁ a₂ b : ℝ} {L : List ℝ} {ε : ℝ → ℝ}
    {v₁ : ℝ} (ha₁₂ : a₁ ≤ a₂)
    (hbound : (L = [] → a₂ ≤ b) ∧ ∀ S rest, L = S :: rest → a₂ ≤ S - ε S)
    (h₁ : HasModifiedPVChain lam f a₁ L b ε v₁) :
    HasModifiedPVChain lam f a₂ L b ε (v₁ - ∫ t in a₁..a₂, f t) := by
  cases L with
  | nil =>
    rcases hasModifiedPVChain_nil.mp h₁ with ⟨h1, h2⟩
    have hb := hbound.1 rfl
    have hm1 := intervalIntegrable_mono_Icc h1 a₁ a₂ le_rfl ha₁₂ hb
    have hm2 := intervalIntegrable_mono_Icc h1 a₂ b ha₁₂ hb le_rfl
    exact hasModifiedPVChain_nil.mpr
      ⟨hm2, by linarith [h2, intervalIntegral.integral_add_adjacent_intervals hm1 hm2]⟩
  | cons S rest =>
    have hb := hbound.2 S rest rfl
    rcases hasModifiedPVChain_cons.mp h₁ with ⟨vp, vr, hint, hp, hr, rfl⟩
    have hm1 := intervalIntegrable_mono_Icc hint a₁ a₂ le_rfl ha₁₂ hb
    have hm2 := intervalIntegrable_mono_Icc hint a₂ (S - ε S) ha₁₂ hb le_rfl
    exact hasModifiedPVChain_cons.mpr ⟨vp, vr, hm2, hp, hr,
      by linarith [intervalIntegral.integral_add_adjacent_intervals hm1 hm2]⟩

private lemma chain_expand_radii {lam : ℝ} {f : ℝ → ℝ} {a b : ℝ} {L : List ℝ}
    {ε₁ ε₂ : ℝ → ℝ} {v₁ : ℝ} (hpw : L.Pairwise (· < ·))
    (haL : ∀ T ∈ L, a < T - ε₂ T ∧ T + ε₂ T < b ∧ 0 < ε₁ T ∧ ε₁ T ≤ ε₂ T)
    (hsep : ∀ T₁ ∈ L, ∀ T₂ ∈ L, T₁ < T₂ → T₁ + ε₂ T₁ < T₂ - ε₂ T₂)
    (hcont : ∀ T ∈ L, ContinuousOn f (Icc (T - ε₂ T) (T + ε₂ T) \ {T}))
    (h₁ : HasModifiedPVChain lam f a L b ε₁ v₁) :
    HasModifiedPVChain lam f a L b ε₂ v₁ := by
  induction L generalizing a v₁ with
  | nil =>
    rw [hasModifiedPVChain_nil] at h₁ ⊢; exact h₁
  | cons T rest ih =>
    rcases hasModifiedPVChain_cons.mp h₁ with ⟨vp₁, vr₁, hintA₁, hp₁, hr₁, rfl⟩
    have hT := haL T List.mem_cons_self; have hpw_cons := List.pairwise_cons.mp hpw
    have hp₂ := (hasModifiedPVAtPole_radius_change_iff hT.2.2.1 hT.2.2.2
      (hcont T List.mem_cons_self)).mp hp₁
    have hint_left := intervalIntegrable_mono_Icc hintA₁ a (T - ε₂ T) le_rfl hT.1.le
      (by linarith [hT.2.2.2])
    have hint_midL := intervalIntegrable_mono_Icc hintA₁ (T - ε₂ T) (T - ε₁ T) hT.1.le
      (by linarith [hT.2.2.2]) le_rfl
    have hbound : (rest = [] → T + ε₂ T ≤ b) ∧
        ∀ S tl, rest = S :: tl → T + ε₂ T ≤ S - ε₁ S :=
      ⟨fun _ ↦ hT.2.1.le, fun S tl htl ↦ by
        have hSm : S ∈ rest := htl ▸ List.mem_cons_self
        linarith [hsep T List.mem_cons_self S (List.mem_cons_of_mem T hSm) (hpw_cons.1 S hSm),
          (haL S (List.mem_cons_of_mem T hSm)).2.2.2]⟩
    have hr_un := chain_unshift_left (a₂ := T + ε₂ T) (by linarith [hT.2.2.2]) hbound hr₁
    have hr₂ := ih hpw_cons.2
      (fun S hS ↦ ⟨hsep T List.mem_cons_self S (List.mem_cons_of_mem T hS) (hpw_cons.1 S hS),
        (haL S (List.mem_cons_of_mem T hS)).2.1, (haL S (List.mem_cons_of_mem T hS)).2.2⟩)
      (fun S₁ hS₁ S₂ hS₂ h12 ↦ hsep S₁ (List.mem_cons_of_mem T hS₁) S₂
        (List.mem_cons_of_mem T hS₂) h12)
      (fun S hS ↦ hcont S (List.mem_cons_of_mem T hS)) hr_un
    exact hasModifiedPVChain_cons.mpr ⟨_, _, hint_left, hp₂, hr₂, by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_left hint_midL]⟩

theorem HasModifiedPVOn.unique {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ v₁ v₂ : ℝ}
    (h₁ : HasModifiedPVOn lam poles f τ v₁) (h₂ : HasModifiedPVOn lam poles f τ v₂) : v₁ = v₂ := by
  rcases hasModifiedPVOn_iff.mp h₁ with ⟨ε₁, hrad₁, hch₁⟩
  rcases hasModifiedPVOn_iff.mp h₂ with ⟨ε₂, hrad₂, hch₂⟩
  have h1' := (isIsolationRadiiOn_iff.mp hrad₁).2.1
  have h2' := (isIsolationRadiiOn_iff.mp hrad₂).2.1
  exact chain_unique_same_radii (ε := fun T ↦ min (ε₁ T) (ε₂ T))
    (chain_shrink_radii (fun T hT ↦ by
      have hm := mem_sorted_poles_iff.mp hT
      exact ⟨lt_min (h1' T hm.1 hm.2).1 (h2' T hm.1 hm.2).1, min_le_left _ _⟩) hch₁)
    (chain_shrink_radii (fun T hT ↦ by
      have hm := mem_sorted_poles_iff.mp hT
      exact ⟨lt_min (h1' T hm.1 hm.2).1 (h2' T hm.1 hm.2).1, min_le_right _ _⟩) hch₂)

theorem HasModifiedPVOn.modifiedPVOn_eq {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (h : HasModifiedPVOn lam poles f τ v) : modifiedPVOn lam poles f τ = v :=
  (hasModifiedPVOn_modifiedPVOn h).unique h

theorem HasCauchyPVOn.unique {poles : Finset ℝ} {f : ℝ → ℝ} {τ v₁ v₂ : ℝ}
    (h₁ : HasCauchyPVOn poles f τ v₁) (h₂ : HasCauchyPVOn poles f τ v₂) : v₁ = v₂ :=
  (hasCauchyPVOn_iff_zero.mp h₁).unique (hasCauchyPVOn_iff_zero.mp h₂)

theorem HasCauchyPVOn.cauchyPVOn_eq {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (h : HasCauchyPVOn poles f τ v) : cauchyPVOn poles f τ = v :=
  (hasCauchyPVOn_cauchyPVOn h).unique h

/-- Independence of `HasModifiedPVOn` from the choice of valid isolation radii `ε` when `f` is
continuous off `poles`. -/
theorem hasModifiedPVOn_iff_chain_of_continuousOn {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ}
    {τ v : ℝ} {ε : ℝ → ℝ} (hrad : IsIsolationRadiiOn poles τ ε)
    (hf : ContinuousOn f (Icc 0 τ \ (poles : Set ℝ))) :
    HasModifiedPVOn lam poles f τ v ↔
      HasModifiedPVChain lam f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v := by
  constructor
  · intro h
    rcases hasModifiedPVOn_iff.mp h with ⟨ε₁, hrad₁, hch₁⟩
    have hr := isIsolationRadiiOn_iff.mp hrad
    have hr₁ := isIsolationRadiiOn_iff.mp hrad₁
    refine chain_expand_radii (ε₁ := fun T ↦ min (ε₁ T) (ε T)) (sorted_poles_pairwise_lt _)
      ?_ ?_ ?_ (chain_shrink_radii (fun T hT ↦ by
        have hm := mem_sorted_poles_iff.mp hT
        exact ⟨lt_min (hr₁.2.1 T hm.1 hm.2).1 (hr.2.1 T hm.1 hm.2).1, min_le_left _ _⟩) hch₁)
    · intro T hT; have hm := mem_sorted_poles_iff.mp hT; have he := hr.2.1 T hm.1 hm.2
      exact ⟨he.2.1, he.2.2, lt_min (hr₁.2.1 T hm.1 hm.2).1 he.1, min_le_right _ _⟩
    · intro T₁ hT₁ T₂ hT₂ h12
      have hm₁ := mem_sorted_poles_iff.mp hT₁; have hm₂ := mem_sorted_poles_iff.mp hT₂
      exact hr.2.2 T₁ hm₁.1 T₂ hm₂.1 ⟨hm₁.2.1, h12, hm₂.2.2⟩
    · intro T hT; have hm := mem_sorted_poles_iff.mp hT
      exact hf.mono (punctured_subset_off_poles hrad hm.1 hm.2)
  · exact fun hch ↦ hasModifiedPVOn_iff.mpr ⟨ε, hrad, hch⟩

theorem hasCauchyPVOn_iff_chain_of_continuousOn {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    {ε : ℝ → ℝ} (hrad : IsIsolationRadiiOn poles τ ε)
    (hf : ContinuousOn f (Icc 0 τ \ (poles : Set ℝ))) :
    HasCauchyPVOn poles f τ v ↔
      HasCauchyPVChain f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v := by
  rw [hasCauchyPVOn_iff_zero, hasCauchyPVChain_iff_zero]
  exact hasModifiedPVOn_iff_chain_of_continuousOn hrad hf

/-! ### Reduction to Interval Integrals, Congruence, and Linearity -/

private lemma chain_of_intervalIntegrable (lam : ℝ) {f : ℝ → ℝ} {a b : ℝ} {L : List ℝ}
    {ε : ℝ → ℝ} (hpw : L.Pairwise (· < ·))
    (haL : ∀ T ∈ L, 0 < ε T ∧ a < T - ε T ∧ T + ε T < b)
    (hsep : ∀ T₁ ∈ L, ∀ T₂ ∈ L, T₁ < T₂ → T₁ + ε T₁ < T₂ - ε T₂)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    HasModifiedPVChain lam f a L b ε (∫ t in a..b, f t) := by
  induction L generalizing a with
  | nil => exact hasModifiedPVChain_nil.mpr ⟨hf, rfl⟩
  | cons T rest ih =>
    have hT := haL T List.mem_cons_self; have hpw_cons := List.pairwise_cons.mp hpw
    have hint1 := intervalIntegrable_mono_Icc hf a (T - ε T) le_rfl hT.2.1.le
      (by linarith [hT.1, hT.2.2])
    have hint2 := intervalIntegrable_mono_Icc hf (T - ε T) (T + ε T) hT.2.1.le
      (by linarith [hT.1]) hT.2.2.le
    have hint3 := intervalIntegrable_mono_Icc hf (T + ε T) b (by linarith [hT.1, hT.2.1])
      hT.2.2.le le_rfl
    refine hasModifiedPVChain_cons.mpr ⟨_, _, hint1,
      HasModifiedPVAtPole.of_intervalIntegrable lam hT.1 hint2,
      ih hpw_cons.2 (fun S hS ↦ ⟨(haL S (List.mem_cons_of_mem T hS)).1,
        hsep T List.mem_cons_self S (List.mem_cons_of_mem T hS) (hpw_cons.1 S hS),
        (haL S (List.mem_cons_of_mem T hS)).2.2⟩)
      (fun S₁ hS₁ S₂ hS₂ h12 ↦ hsep S₁ (List.mem_cons_of_mem T hS₁) S₂
        (List.mem_cons_of_mem T hS₂) h12) hT.2.2.le hint3, ?_⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3]

/-- Any `IntervalIntegrable` function on `[0, τ]` (`0 ≤ τ`) has modified Cauchy principal value
equal to its ordinary interval integral. -/
theorem HasModifiedPVOn.of_intervalIntegrable (lam : ℝ) (poles : Finset ℝ) {f : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hf : IntervalIntegrable f volume 0 τ) :
    HasModifiedPVOn lam poles f τ (∫ t in (0 : ℝ)..τ, f t) := by
  rcases exists_isIsolationRadiiOn poles hτ with ⟨r, _, hrad⟩
  have hr := isIsolationRadiiOn_iff.mp hrad
  refine hasModifiedPVOn_iff.mpr ⟨fun _ ↦ r, hrad,
    chain_of_intervalIntegrable lam (sorted_poles_pairwise_lt _)
      (fun T hT ↦ hr.2.1 T (mem_sorted_poles_iff.mp hT).1 (mem_sorted_poles_iff.mp hT).2)
      (fun T₁ hT₁ T₂ hT₂ h12 ↦ hr.2.2 T₁ (mem_sorted_poles_iff.mp hT₁).1 T₂
        (mem_sorted_poles_iff.mp hT₂).1
        ⟨(mem_sorted_poles_iff.mp hT₁).2.1, h12, (mem_sorted_poles_iff.mp hT₂).2.2⟩) hτ hf⟩

theorem HasCauchyPVOn.of_intervalIntegrable (poles : Finset ℝ) {f : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hf : IntervalIntegrable f volume 0 τ) :
    HasCauchyPVOn poles f τ (∫ t in (0 : ℝ)..τ, f t) :=
  hasCauchyPVOn_iff_zero.mpr (HasModifiedPVOn.of_intervalIntegrable 0 poles hτ hf)

/-- When `poles` has no elements in `(0, τ)` and `f` is continuous on `[0, τ]`, the modified
principal value equals the ordinary interval integral. -/
theorem hasModifiedPVOn_of_disjoint (lam : ℝ) {poles : Finset ℝ} {f : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hdisj : ∀ T ∈ poles, ¬ (0 < T ∧ T < τ)) (hf : ContinuousOn f (Icc 0 τ)) :
    HasModifiedPVOn lam poles f τ (∫ t in (0 : ℝ)..τ, f t) := by
  rcases exists_isIsolationRadiiOn poles hτ with ⟨r, _, hrad⟩
  have hemp : poles.filter (fun T ↦ 0 < T ∧ T < τ) = ∅ := Finset.filter_eq_empty_iff.mpr hdisj
  exact hasModifiedPVOn_iff.mpr ⟨fun _ ↦ r, hrad, by
    simp [hemp, intervalIntegrable_of_continuousOn_Icc hf 0 τ hτ Subset.rfl]⟩

theorem modifiedPVOn_eq_intervalIntegral_of_disjoint (lam : ℝ) {poles : Finset ℝ} {f : ℝ → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hdisj : ∀ T ∈ poles, ¬ (0 < T ∧ T < τ))
    (hf : ContinuousOn f (Icc 0 τ)) :
    modifiedPVOn lam poles f τ = ∫ t in (0 : ℝ)..τ, f t :=
  (hasModifiedPVOn_of_disjoint lam hτ hdisj hf).modifiedPVOn_eq

theorem hasCauchyPVOn_of_disjoint {poles : Finset ℝ} {f : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hdisj : ∀ T ∈ poles, ¬ (0 < T ∧ T < τ)) (hf : ContinuousOn f (Icc 0 τ)) :
    HasCauchyPVOn poles f τ (∫ t in (0 : ℝ)..τ, f t) :=
  hasCauchyPVOn_iff_zero.mpr (hasModifiedPVOn_of_disjoint 0 hτ hdisj hf)

theorem cauchyPVOn_eq_intervalIntegral_of_disjoint {poles : Finset ℝ} {f : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hdisj : ∀ T ∈ poles, ¬ (0 < T ∧ T < τ)) (hf : ContinuousOn f (Icc 0 τ)) :
    cauchyPVOn poles f τ = ∫ t in (0 : ℝ)..τ, f t :=
  (hasCauchyPVOn_of_disjoint hτ hdisj hf).cauchyPVOn_eq

private lemma chain_add {lam : ℝ} {f g : ℝ → ℝ} {a b : ℝ} {L : List ℝ} {ε : ℝ → ℝ} {vf vg : ℝ}
    (hf : HasModifiedPVChain lam f a L b ε vf) (hg : HasModifiedPVChain lam g a L b ε vg) :
    HasModifiedPVChain lam (fun t ↦ f t + g t) a L b ε (vf + vg) := by
  induction L generalizing a vf vg with
  | nil =>
    rcases hasModifiedPVChain_nil.mp hf with ⟨hf1, hf2⟩
    rcases hasModifiedPVChain_nil.mp hg with ⟨hg1, hg2⟩
    exact hasModifiedPVChain_nil.mpr
      ⟨hf1.add hg1, by rw [hf2, hg2, intervalIntegral.integral_add hf1 hg1]⟩
  | cons T rest ih =>
    rcases hasModifiedPVChain_cons.mp hf with ⟨vpf, vrf, hintf, hpf, hrf, rfl⟩
    rcases hasModifiedPVChain_cons.mp hg with ⟨vpg, vrg, hintg, hpg, hrg, rfl⟩
    exact hasModifiedPVChain_cons.mpr ⟨vpf + vpg, vrf + vrg, hintf.add hintg, hpf.add hpg,
      ih hrf hrg, by rw [intervalIntegral.integral_add hintf hintg]; ring⟩

private lemma chain_const_mul {lam : ℝ} {f : ℝ → ℝ} {a b : ℝ} {L : List ℝ} {ε : ℝ → ℝ} {v : ℝ}
    (hf : HasModifiedPVChain lam f a L b ε v) (c : ℝ) :
    HasModifiedPVChain lam (fun t ↦ c * f t) a L b ε (c * v) := by
  induction L generalizing a v with
  | nil =>
    rcases hasModifiedPVChain_nil.mp hf with ⟨h1, h2⟩
    exact hasModifiedPVChain_nil.mpr
      ⟨h1.const_mul c, by rw [h2, intervalIntegral.integral_const_mul]⟩
  | cons T rest ih =>
    rcases hasModifiedPVChain_cons.mp hf with ⟨vp, vr, hint, hp, hr, rfl⟩
    exact hasModifiedPVChain_cons.mpr ⟨c * vp, c * vr, hint.const_mul c, hp.const_mul c, ih hr, by
      rw [intervalIntegral.integral_const_mul]; ring⟩

private lemma chain_congr {lam : ℝ} {f g : ℝ → ℝ} {a b : ℝ} {L : List ℝ} {ε : ℝ → ℝ} {v : ℝ}
    (hpw : L.Pairwise (· < ·)) (haL : ∀ T ∈ L, 0 < ε T ∧ a < T - ε T ∧ T + ε T < b)
    (hsep : ∀ T₁ ∈ L, ∀ T₂ ∈ L, T₁ < T₂ → T₁ + ε T₁ < T₂ - ε T₂) (hab : a ≤ b)
    (heq : ∀ t ∈ Icc a b \ {t | t ∈ L}, f t = g t)
    (hf : HasModifiedPVChain lam f a L b ε v) : HasModifiedPVChain lam g a L b ε v := by
  induction L generalizing a v with
  | nil =>
    rcases hasModifiedPVChain_nil.mp hf with ⟨h1, h2⟩
    have hfg : EqOn f g (uIcc a b) := by
      rw [uIcc_of_le hab]; exact fun x hx ↦ heq x ⟨hx, List.not_mem_nil⟩
    exact hasModifiedPVChain_nil.mpr
      ⟨h1.congr (hfg.mono uIoc_subset_uIcc), h2.trans (intervalIntegral.integral_congr hfg)⟩
  | cons T rest ih =>
    rcases hasModifiedPVChain_cons.mp hf with ⟨vp, vr, hint, hp, hr, rfl⟩
    have hT := haL T List.mem_cons_self; have hpw_cons := List.pairwise_cons.mp hpw
    have hfgA : EqOn f g (uIcc a (T - ε T)) := by
      rw [uIcc_of_le hT.2.1.le]; intro x hx
      refine heq x ⟨⟨hx.1, by linarith [hx.2, hT.1, hT.2.2]⟩, fun hxL ↦ ?_⟩
      rcases List.mem_cons.mp hxL with rfl | hxr
      · linarith [hx.2, hT.1]
      · linarith [hx.2, hT.1, hpw_cons.1 x hxr]
    have hp' : HasModifiedPVAtPole lam g T (ε T) vp := hp.congr fun x hx ↦
      heq x ⟨⟨by linarith [hx.1.1, hT.2.1], by linarith [hx.1.2, hT.2.2]⟩, fun hxL ↦ by
        rcases List.mem_cons.mp hxL with rfl | hxr
        · exact hx.2 rfl
        · linarith [hx.1.2, hsep T List.mem_cons_self x (List.mem_cons_of_mem T hxr)
            (hpw_cons.1 x hxr), (haL x (List.mem_cons_of_mem T hxr)).1]⟩
    exact hasModifiedPVChain_cons.mpr ⟨vp, vr, hint.congr (hfgA.mono uIoc_subset_uIcc), hp',
      ih hpw_cons.2 (fun S hS ↦ ⟨(haL S (List.mem_cons_of_mem T hS)).1,
        hsep T List.mem_cons_self S (List.mem_cons_of_mem T hS) (hpw_cons.1 S hS),
        (haL S (List.mem_cons_of_mem T hS)).2.2⟩)
      (fun S₁ hS₁ S₂ hS₂ h12 ↦ hsep S₁ (List.mem_cons_of_mem T hS₁) S₂
        (List.mem_cons_of_mem T hS₂) h12) hT.2.2.le
      (fun x hx ↦ heq x ⟨⟨by linarith [hx.1.1, hT.1, hT.2.1], hx.1.2⟩, fun hxL ↦ by
        rcases List.mem_cons.mp hxL with rfl | hxr
        · linarith [hx.1.1, hT.1]
        · exact hx.2 hxr⟩) hr, by rw [intervalIntegral.integral_congr hfgA]⟩

theorem HasModifiedPVOn.congr_off_poles {lam : ℝ} {poles : Finset ℝ} {f g : ℝ → ℝ} {τ v : ℝ}
    (hf : HasModifiedPVOn lam poles f τ v) (h0 : 0 ∉ poles) (hτ_not : τ ∉ poles)
    (heq : ∀ t ∈ Icc 0 τ \ (poles : Set ℝ), f t = g t) :
    HasModifiedPVOn lam poles g τ v := by
  rcases hasModifiedPVOn_iff.mp hf with ⟨ε, hrad, hch⟩
  have hr := isIsolationRadiiOn_iff.mp hrad
  refine hasModifiedPVOn_iff.mpr ⟨ε, hrad, chain_congr (sorted_poles_pairwise_lt _)
    (fun T hT ↦ hr.2.1 T (mem_sorted_poles_iff.mp hT).1 (mem_sorted_poles_iff.mp hT).2)
    (fun T₁ hT₁ T₂ hT₂ h12 ↦ hr.2.2 T₁ (mem_sorted_poles_iff.mp hT₁).1 T₂
      (mem_sorted_poles_iff.mp hT₂).1
      ⟨(mem_sorted_poles_iff.mp hT₁).2.1, h12, (mem_sorted_poles_iff.mp hT₂).2.2⟩) hr.1 ?_ hch⟩
  exact fun x hx ↦ heq x ⟨hx.1, fun hxp ↦ hx.2 (mem_sorted_poles_iff.mpr
    ⟨hxp, lt_of_le_of_ne hx.1.1 fun h ↦ h0 (h ▸ hxp),
      lt_of_le_of_ne hx.1.2 fun h ↦ hτ_not (h ▸ hxp)⟩)⟩

theorem HasCauchyPVOn.congr_off_poles {poles : Finset ℝ} {f g : ℝ → ℝ} {τ v : ℝ}
    (hf : HasCauchyPVOn poles f τ v) (h0 : 0 ∉ poles) (hτ_not : τ ∉ poles)
    (heq : ∀ t ∈ Icc 0 τ \ (poles : Set ℝ), f t = g t) : HasCauchyPVOn poles g τ v :=
  hasCauchyPVOn_iff_zero.mpr ((hasCauchyPVOn_iff_zero.mp hf).congr_off_poles h0 hτ_not heq)

/-- Replacing `poles` by any finset with the same elements in `(0, τ)` preserves
`HasModifiedPVOn`. -/
theorem hasModifiedPVOn_congr_poles {lam : ℝ} {poles₁ poles₂ : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (heq : ∀ T, 0 < T ∧ T < τ → (T ∈ poles₁ ↔ T ∈ poles₂)) :
    HasModifiedPVOn lam poles₁ f τ v ↔ HasModifiedPVOn lam poles₂ f τ v := by
  have hfilt : poles₁.filter (fun T ↦ 0 < T ∧ T < τ) = poles₂.filter (fun T ↦ 0 < T ∧ T < τ) := by
    ext T; simp only [Finset.mem_filter]; exact and_congr_left (heq T)
  have hrad : ∀ ε : ℝ → ℝ, IsIsolationRadiiOn poles₁ τ ε ↔ IsIsolationRadiiOn poles₂ τ ε := by
    intro ε; simp only [isIsolationRadiiOn_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · constructor
      · intro h T hT h0τ; exact h T ((heq T h0τ).mpr hT) h0τ
      · intro h T hT h0τ; exact h T ((heq T h0τ).mp hT) h0τ
    · constructor
      · intro h T₁ h1 T₂ h2 ⟨h0, h12, hτ2⟩
        exact h T₁ ((heq T₁ ⟨h0, h12.trans hτ2⟩).mpr h1) T₂
          ((heq T₂ ⟨h0.trans h12, hτ2⟩).mpr h2) ⟨h0, h12, hτ2⟩
      · intro h T₁ h1 T₂ h2 ⟨h0, h12, hτ2⟩
        exact h T₁ ((heq T₁ ⟨h0, h12.trans hτ2⟩).mp h1) T₂
          ((heq T₂ ⟨h0.trans h12, hτ2⟩).mp h2) ⟨h0, h12, hτ2⟩
  simp only [hasModifiedPVOn_iff, hfilt]
  exact exists_congr fun ε ↦ and_congr (hrad ε) Iff.rfl

/-- Replacing `poles` by any finset with the same elements in `(0, τ)` preserves `modifiedPVOn`. -/
theorem modifiedPVOn_congr_poles {lam : ℝ} {poles₁ poles₂ : Finset ℝ} {f : ℝ → ℝ} {τ : ℝ}
    (heq : ∀ T, 0 < T ∧ T < τ → (T ∈ poles₁ ↔ T ∈ poles₂)) :
    modifiedPVOn lam poles₁ f τ = modifiedPVOn lam poles₂ f τ := by
  by_cases hex : ∃ v, HasModifiedPVOn lam poles₁ f τ v
  · rcases hex with ⟨v, hv⟩
    rw [hv.modifiedPVOn_eq, ((hasModifiedPVOn_congr_poles heq).mp hv).modifiedPVOn_eq]
  · have hnot2 : ¬ ∃ v, HasModifiedPVOn lam poles₂ f τ v :=
      fun ⟨v, hv⟩ ↦ hex ⟨v, (hasModifiedPVOn_congr_poles heq).mpr hv⟩
    rw [modifiedPVOn_eq_zero_of_not_exists hex, modifiedPVOn_eq_zero_of_not_exists hnot2]

/-- Replacing `poles` by any finset with the same elements in `(0, τ)` preserves `HasCauchyPVOn`. -/
theorem hasCauchyPVOn_congr_poles {poles₁ poles₂ : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (heq : ∀ T, 0 < T ∧ T < τ → (T ∈ poles₁ ↔ T ∈ poles₂)) :
    HasCauchyPVOn poles₁ f τ v ↔ HasCauchyPVOn poles₂ f τ v := by
  rw [hasCauchyPVOn_iff_zero, hasCauchyPVOn_iff_zero]
  exact hasModifiedPVOn_congr_poles heq

/-- Replacing `poles` by any finset with the same elements in `(0, τ)` preserves `cauchyPVOn`. -/
theorem cauchyPVOn_congr_poles {poles₁ poles₂ : Finset ℝ} {f : ℝ → ℝ} {τ : ℝ}
    (heq : ∀ T, 0 < T ∧ T < τ → (T ∈ poles₁ ↔ T ∈ poles₂)) :
    cauchyPVOn poles₁ f τ = cauchyPVOn poles₂ f τ := by
  by_cases hex : ∃ v, HasCauchyPVOn poles₁ f τ v
  · rcases hex with ⟨v, hv⟩
    rw [hv.cauchyPVOn_eq, ((hasCauchyPVOn_congr_poles heq).mp hv).cauchyPVOn_eq]
  · have hnot2 : ¬ ∃ v, HasCauchyPVOn poles₂ f τ v :=
      fun ⟨v, hv⟩ ↦ hex ⟨v, (hasCauchyPVOn_congr_poles heq).mpr hv⟩
    rw [cauchyPVOn_eq_zero_of_not_exists hex, cauchyPVOn_eq_zero_of_not_exists hnot2]

theorem HasModifiedPVOn.add {lam : ℝ} {poles : Finset ℝ} {f g : ℝ → ℝ} {τ vf vg : ℝ}
    (hf : HasModifiedPVOn lam poles f τ vf) (hg : HasModifiedPVOn lam poles g τ vg) :
    HasModifiedPVOn lam poles (fun t ↦ f t + g t) τ (vf + vg) := by
  rcases hasModifiedPVOn_iff.mp hf with ⟨ε₁, hrad₁, hch₁⟩
  rcases hasModifiedPVOn_iff.mp hg with ⟨ε₂, hrad₂, hch₂⟩
  have hr₁ := (isIsolationRadiiOn_iff.mp hrad₁).2.1
  have hr₂ := (isIsolationRadiiOn_iff.mp hrad₂).2.1
  exact hasModifiedPVOn_iff.mpr ⟨fun T ↦ min (ε₁ T) (ε₂ T), hrad₁.inf hrad₂,
    chain_add (chain_shrink_radii (fun T hT ↦ by
      have hm := mem_sorted_poles_iff.mp hT
      exact ⟨lt_min (hr₁ T hm.1 hm.2).1 (hr₂ T hm.1 hm.2).1, min_le_left _ _⟩) hch₁)
    (chain_shrink_radii (fun T hT ↦ by
      have hm := mem_sorted_poles_iff.mp hT
      exact ⟨lt_min (hr₁ T hm.1 hm.2).1 (hr₂ T hm.1 hm.2).1, min_le_right _ _⟩) hch₂)⟩

theorem HasModifiedPVOn.const_mul {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (hf : HasModifiedPVOn lam poles f τ v) (c : ℝ) :
    HasModifiedPVOn lam poles (fun t ↦ c * f t) τ (c * v) := by
  rcases hasModifiedPVOn_iff.mp hf with ⟨ε, hrad, hch⟩
  exact hasModifiedPVOn_iff.mpr ⟨ε, hrad, chain_const_mul hch c⟩

theorem HasModifiedPVOn.neg {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (hf : HasModifiedPVOn lam poles f τ v) : HasModifiedPVOn lam poles (fun t ↦ -f t) τ (-v) := by
  simpa using hf.const_mul (-1)

theorem HasModifiedPVOn.sub {lam : ℝ} {poles : Finset ℝ} {f g : ℝ → ℝ} {τ vf vg : ℝ}
    (hf : HasModifiedPVOn lam poles f τ vf) (hg : HasModifiedPVOn lam poles g τ vg) :
    HasModifiedPVOn lam poles (fun t ↦ f t - g t) τ (vf - vg) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasCauchyPVOn.add {poles : Finset ℝ} {f g : ℝ → ℝ} {τ vf vg : ℝ}
    (hf : HasCauchyPVOn poles f τ vf) (hg : HasCauchyPVOn poles g τ vg) :
    HasCauchyPVOn poles (fun t ↦ f t + g t) τ (vf + vg) :=
  hasCauchyPVOn_iff_zero.mpr ((hasCauchyPVOn_iff_zero.mp hf).add (hasCauchyPVOn_iff_zero.mp hg))

theorem HasCauchyPVOn.const_mul {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (hf : HasCauchyPVOn poles f τ v) (c : ℝ) :
    HasCauchyPVOn poles (fun t ↦ c * f t) τ (c * v) :=
  hasCauchyPVOn_iff_zero.mpr ((hasCauchyPVOn_iff_zero.mp hf).const_mul c)

theorem HasCauchyPVOn.neg {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (hf : HasCauchyPVOn poles f τ v) : HasCauchyPVOn poles (fun t ↦ -f t) τ (-v) :=
  hasCauchyPVOn_iff_zero.mpr (hasCauchyPVOn_iff_zero.mp hf).neg

theorem HasCauchyPVOn.sub {poles : Finset ℝ} {f g : ℝ → ℝ} {τ vf vg : ℝ}
    (hf : HasCauchyPVOn poles f τ vf) (hg : HasCauchyPVOn poles g τ vg) :
    HasCauchyPVOn poles (fun t ↦ f t - g t) τ (vf - vg) :=
  hasCauchyPVOn_iff_zero.mpr ((hasCauchyPVOn_iff_zero.mp hf).sub (hasCauchyPVOn_iff_zero.mp hg))

/-- Additivity of `modifiedPVOn` when both summands admit modified principal values on `[0, τ]`. -/
theorem modifiedPVOn_add {lam : ℝ} {poles : Finset ℝ} {f g : ℝ → ℝ} {τ : ℝ}
    (hf : ∃ vf, HasModifiedPVOn lam poles f τ vf)
    (hg : ∃ vg, HasModifiedPVOn lam poles g τ vg) :
    modifiedPVOn lam poles (fun t ↦ f t + g t) τ =
      modifiedPVOn lam poles f τ + modifiedPVOn lam poles g τ := by
  rcases hf with ⟨vf, hvf⟩; rcases hg with ⟨vg, hvg⟩
  rw [hvf.modifiedPVOn_eq, hvg.modifiedPVOn_eq, (hvf.add hvg).modifiedPVOn_eq]

/-- Subtractivity of `modifiedPVOn` when both functions admit modified principal values on
`[0, τ]`. -/
theorem modifiedPVOn_sub {lam : ℝ} {poles : Finset ℝ} {f g : ℝ → ℝ} {τ : ℝ}
    (hf : ∃ vf, HasModifiedPVOn lam poles f τ vf)
    (hg : ∃ vg, HasModifiedPVOn lam poles g τ vg) :
    modifiedPVOn lam poles (fun t ↦ f t - g t) τ =
      modifiedPVOn lam poles f τ - modifiedPVOn lam poles g τ := by
  rcases hf with ⟨vf, hvf⟩; rcases hg with ⟨vg, hvg⟩
  rw [hvf.modifiedPVOn_eq, hvg.modifiedPVOn_eq, (hvf.sub hvg).modifiedPVOn_eq]

/-- Additivity of `cauchyPVOn` when both summands admit Cauchy principal values on `[0, τ]`. -/
theorem cauchyPVOn_add {poles : Finset ℝ} {f g : ℝ → ℝ} {τ : ℝ}
    (hf : ∃ vf, HasCauchyPVOn poles f τ vf) (hg : ∃ vg, HasCauchyPVOn poles g τ vg) :
    cauchyPVOn poles (fun t ↦ f t + g t) τ = cauchyPVOn poles f τ + cauchyPVOn poles g τ := by
  rcases hf with ⟨vf, hvf⟩; rcases hg with ⟨vg, hvg⟩
  rw [hvf.cauchyPVOn_eq, hvg.cauchyPVOn_eq, (hvf.add hvg).cauchyPVOn_eq]

/-- Subtractivity of `cauchyPVOn` when both functions admit Cauchy principal values on `[0, τ]`. -/
theorem cauchyPVOn_sub {poles : Finset ℝ} {f g : ℝ → ℝ} {τ : ℝ}
    (hf : ∃ vf, HasCauchyPVOn poles f τ vf) (hg : ∃ vg, HasCauchyPVOn poles g τ vg) :
    cauchyPVOn poles (fun t ↦ f t - g t) τ = cauchyPVOn poles f τ - cauchyPVOn poles g τ := by
  rcases hf with ⟨vf, hvf⟩; rcases hg with ⟨vg, hvg⟩
  rw [hvf.cauchyPVOn_eq, hvg.cauchyPVOn_eq, (hvf.sub hvg).cauchyPVOn_eq]

/-! ### Endpoint Extension, Inductive Pole Insertion, and Pole-Crossing FTC -/

private lemma chain_extend_right {lam : ℝ} {f : ℝ → ℝ} {a b₁ b₂ : ℝ} {L : List ℝ} {ε : ℝ → ℝ}
    {v₁ : ℝ} (h₁ : HasModifiedPVChain lam f a L b₁ ε v₁)
    (hint : IntervalIntegrable f volume b₁ b₂) :
    HasModifiedPVChain lam f a L b₂ ε (v₁ + ∫ t in b₁..b₂, f t) := by
  induction L generalizing a v₁ with
  | nil =>
    rcases hasModifiedPVChain_nil.mp h₁ with ⟨h1, h2⟩
    exact hasModifiedPVChain_nil.mpr ⟨h1.trans hint,
      by rw [h2, intervalIntegral.integral_add_adjacent_intervals h1 hint]⟩
  | cons T rest ih =>
    rcases hasModifiedPVChain_cons.mp h₁ with ⟨vp, vr, hintA, hp, hr, rfl⟩
    exact hasModifiedPVChain_cons.mpr ⟨vp, _, hintA, hp, ih hr, by ring⟩

private lemma chain_append_singleton {lam : ℝ} {f : ℝ → ℝ} {a T b : ℝ} {L : List ℝ} {ε : ℝ → ℝ}
    {vL vT : ℝ} (hL : HasModifiedPVChain lam f a L (T - ε T) ε vL)
    (hT : HasModifiedPVAtPole lam f T (ε T) vT) (hb : IntervalIntegrable f volume (T + ε T) b) :
    HasModifiedPVChain lam f a (L ++ [T]) b ε (vL + vT + ∫ t in (T + ε T)..b, f t) := by
  induction L generalizing a vL with
  | nil =>
    rcases hasModifiedPVChain_nil.mp hL with ⟨h1, h2⟩
    exact hasModifiedPVChain_cons.mpr
      ⟨vT, ∫ t in (T + ε T)..b, f t, h1, hT, hasModifiedPVChain_nil.mpr ⟨hb, rfl⟩, by rw [h2]⟩
  | cons S rest ih =>
    rcases hasModifiedPVChain_cons.mp hL with ⟨vp, vr, hintA, hp, hr, rfl⟩
    exact hasModifiedPVChain_cons.mpr ⟨vp, _, hintA, hp, ih hr, by ring⟩

/-- Extending the upper endpoint across a pole-free interval `[τ₁, τ₂]` adds
`∫ t in τ₁..τ₂, f t`. -/
theorem HasModifiedPVOn.extend_right {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ₁ τ₂ v₁ : ℝ}
    (h₁ : HasModifiedPVOn lam poles f τ₁ v₁) (h₁₂ : τ₁ ≤ τ₂)
    (hno : ∀ T ∈ poles, ¬ (τ₁ ≤ T ∧ T < τ₂)) (hint : IntervalIntegrable f volume τ₁ τ₂) :
    HasModifiedPVOn lam poles f τ₂ (v₁ + ∫ t in τ₁..τ₂, f t) := by
  rcases hasModifiedPVOn_iff.mp h₁ with ⟨ε, hrad, hch⟩
  have hr := isIsolationRadiiOn_iff.mp hrad
  have hlt1 : ∀ T ∈ poles, T < τ₂ → T < τ₁ := fun T hT h2 ↦ by
    by_contra hge; push Not at hge; exact hno T hT ⟨hge, h2⟩
  have hfilt : poles.filter (fun T ↦ 0 < T ∧ T < τ₂) = poles.filter (fun T ↦ 0 < T ∧ T < τ₁) := by
    ext T; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hT, h0, h2⟩ ↦ ⟨hT, h0, hlt1 T hT h2⟩, fun ⟨hT, h0, h1⟩ ↦ ⟨hT, h0, h1.trans_le h₁₂⟩⟩
  refine hasModifiedPVOn_iff.mpr ⟨ε, isIsolationRadiiOn_iff.mpr ⟨hr.1.trans h₁₂,
    fun T hT ⟨h0, h2⟩ ↦ ⟨(hr.2.1 T hT ⟨h0, hlt1 T hT h2⟩).1,
      (hr.2.1 T hT ⟨h0, hlt1 T hT h2⟩).2.1, (hr.2.1 T hT ⟨h0, hlt1 T hT h2⟩).2.2.trans_le h₁₂⟩,
    fun T₁ hT₁ T₂ hT₂ ⟨h0, h12, h2⟩ ↦ hr.2.2 T₁ hT₁ T₂ hT₂ ⟨h0, h12, hlt1 T₂ hT₂ h2⟩⟩, ?_⟩
  rw [hfilt]; exact chain_extend_right hch hint

theorem HasCauchyPVOn.extend_right {poles : Finset ℝ} {f : ℝ → ℝ} {τ₁ τ₂ v₁ : ℝ}
    (h₁ : HasCauchyPVOn poles f τ₁ v₁) (h₁₂ : τ₁ ≤ τ₂)
    (hno : ∀ T ∈ poles, ¬ (τ₁ ≤ T ∧ T < τ₂)) (hint : IntervalIntegrable f volume τ₁ τ₂) :
    HasCauchyPVOn poles f τ₂ (v₁ + ∫ t in τ₁..τ₂, f t) :=
  hasCauchyPVOn_iff_zero.mpr ((hasCauchyPVOn_iff_zero.mp h₁).extend_right h₁₂ hno hint)

/-- Inductive pole-crossing step for `HasModifiedPVOn` across a new pole `T ∈ (0, τ)` strictly
above all poles in `poles`. -/
theorem hasModifiedPVOn_insert_of_tendsto_asymmetric {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ}
    {T τ v : ℝ} {I_left : ℝ → ℝ}
    (hT0 : 0 < T) (hTτ : T < τ) (hmax : ∀ S ∈ poles, S < T)
    (hf : ContinuousOn f (Icc 0 τ \ ((insert T poles : Finset ℝ) : Set ℝ)))
    (hleft : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasModifiedPVOn lam poles f (T - δ) (I_left δ))
    (htend : Tendsto (fun δ ↦ I_left δ * Real.exp (2 * δ / lam) + ∫ t in (T + δ)..τ, f t)
      (𝓝[>] 0) (𝓝 v)) :
    HasModifiedPVOn lam (insert T poles) f τ v := by
  rcases exists_isIsolationRadiiOn (insert T poles) (by linarith) with ⟨r, hr_pos, hrad_r⟩
  have hev₀ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 r ∧ HasModifiedPVOn lam poles f (T - δ) (I_left δ) :=
    by filter_upwards [Ioo_mem_nhdsGT hr_pos, hleft] with δ h1 h2 using ⟨h1, h2⟩
  rcases hev₀.exists with ⟨ε₀, ⟨hε₀_pos, hε₀_lt⟩, hPV_ε₀⟩
  have hrad_ins : IsIsolationRadiiOn (insert T poles) τ (fun _ ↦ ε₀) :=
    hrad_r.mono_const hε₀_pos hε₀_lt.le
  have hri := isIsolationRadiiOn_iff.mp hrad_ins
  have hTr := hri.2.1 T (Finset.mem_insert_self T poles) ⟨hT0, hTτ⟩
  have hS_lt : ∀ S ∈ poles, 0 < S → S + ε₀ < T - ε₀ := fun S hS hS0 ↦
    hri.2.2 S (Finset.mem_insert_of_mem hS) T (Finset.mem_insert_self T poles)
      ⟨hS0, hmax S hS, hTτ⟩
  have hrad_prev : IsIsolationRadiiOn poles (T - ε₀) (fun _ ↦ ε₀) :=
    isIsolationRadiiOn_iff.mpr ⟨hTr.2.1.le, fun S hS ⟨hS0, _⟩ ↦ ⟨hε₀_pos,
      (hri.2.1 S (Finset.mem_insert_of_mem hS) ⟨hS0, (hmax S hS).trans hTτ⟩).2.1,
      hS_lt S hS hS0⟩,
      fun S₁ hS₁ S₂ hS₂ ⟨h0, h12, _⟩ ↦ hri.2.2 S₁ (Finset.mem_insert_of_mem hS₁)
        S₂ (Finset.mem_insert_of_mem hS₂) ⟨h0, h12, (hmax S₂ hS₂).trans hTτ⟩⟩
  have hf_prev : ContinuousOn f (Icc 0 (T - ε₀) \ (poles : Set ℝ)) :=
    hf.mono fun x hx ↦ ⟨⟨hx.1.1, by linarith [hx.1.2, hTτ, hε₀_pos]⟩, fun hxins ↦ by
      rcases Finset.mem_insert.mp hxins with rfl | hxp
      · linarith [hx.1.2]
      · exact hx.2 hxp⟩
  have hch_prev := (hasModifiedPVOn_iff_chain_of_continuousOn hrad_prev hf_prev).mp hPV_ε₀
  have hf_punct : ContinuousOn f (Icc (T - ε₀) (T + ε₀) \ {T}) :=
    hf.mono (punctured_subset_off_poles hrad_ins (Finset.mem_insert_self T poles) ⟨hT0, hTτ⟩)
  have hint_tail : IntervalIntegrable f volume (T + ε₀) τ :=
    intervalIntegrable_of_continuousOn_Icc hf (T + ε₀) τ hTr.2.2.le fun x hx ↦
      ⟨⟨by linarith [hx.1], hx.2⟩, fun hxins ↦ by
        rcases Finset.mem_insert.mp hxins with rfl | hxp
        · linarith [hx.1]
        · linarith [hmax x hxp, hx.1]⟩
  have hpT : HasModifiedPVAtPole lam f T ε₀ (v - I_left ε₀ - ∫ t in (T + ε₀)..τ, f t) := by
    rw [hasModifiedPVAtPole_iff_tendsto_of_continuousOn hε₀_pos hf_punct,
      tendsto_modifiedPV_weights_iff_asymmetric]
    have h1 := (tendsto_const_nhds (x := I_left ε₀)).mul
      (by simpa [mul_div_assoc, div_eq_inv_mul] using tendsto_exp_mul_nhdsGT_zero (2 / lam))
    have hsub := (htend.sub h1).sub (tendsto_const_nhds (x := ∫ t in (T + ε₀)..τ, f t))
    rw [mul_one] at hsub; refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos, hleft] with δ hδ hPV_δ
    have hintL := intervalIntegrable_of_continuousOn_Icc hf_punct (T - ε₀) (T - δ)
      (by linarith [hδ.2]) fun x hx ↦
        ⟨⟨hx.1, by linarith [hx.2, hδ.1]⟩,
          fun h ↦ by rw [mem_singleton_iff] at h; linarith [hx.2, hδ.1]⟩
    have hintR := intervalIntegrable_of_continuousOn_Icc hf_punct (T + δ) (T + ε₀)
      (by linarith [hδ.2]) fun x hx ↦
        ⟨⟨by linarith [hx.1, hδ.1], hx.2⟩,
          fun h ↦ by rw [mem_singleton_iff] at h; linarith [hx.1, hδ.1]⟩
    have hext : HasModifiedPVOn lam poles f (T - δ) (I_left ε₀ + ∫ t in (T - ε₀)..(T - δ), f t) :=
      hPV_ε₀.extend_right (by linarith [hδ.2])
        (fun S hS ⟨hge, _⟩ ↦ by linarith [hS_lt S hS (by linarith [hTr.2.1])]) hintL
    rw [hPV_δ.unique hext, ← intervalIntegral.integral_add_adjacent_intervals hintR hint_tail]
    ring_nf
  have hfilt_eq : (insert T poles).filter (fun S ↦ 0 < S ∧ S < τ) =
      insert T (poles.filter (fun S ↦ 0 < S ∧ S < T - ε₀)) := by
    have hp : poles.filter (fun S ↦ 0 < S ∧ S < T - ε₀) = poles.filter (fun S ↦ 0 < S ∧ S < τ) := by
      ext S; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hS, h0, hlt⟩ ↦ ⟨hS, h0, by linarith⟩,
        fun ⟨hS, h0, _⟩ ↦ ⟨hS, h0, by linarith [hS_lt S hS h0]⟩⟩
    rw [hp, Finset.filter_insert, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hT0, hTτ⟩)]
  refine hasModifiedPVOn_iff.mpr ⟨fun _ ↦ ε₀, hrad_ins, ?_⟩
  rw [hfilt_eq, sort_insert_max (fun S hS ↦ hmax S (Finset.mem_filter.mp hS).1)]
  convert chain_append_singleton (ε := fun _ ↦ ε₀) hch_prev hpT hint_tail using 1; ring

private lemma cauchyPVChain_neg_deriv_of_jump_zero {g g' : ℝ → ℝ} {a b r : ℝ} {L : List ℝ}
    (hpw : L.Pairwise (· < ·)) (hr : 0 < r) (haL : ∀ T ∈ L, a < T - r ∧ T + r < b)
    (hsep : ∀ T₁ ∈ L, ∀ T₂ ∈ L, T₁ < T₂ → T₁ + r < T₂ - r) (hab : a ≤ b)
    (hg_deriv : ∀ t ∈ Icc a b \ {t | t ∈ L}, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc a b \ {t | t ∈ L}))
    (hjump : ∀ T ∈ L, Tendsto (fun δ : ℝ ↦ g (T + δ) - g (T - δ)) (𝓝[>] 0) (𝓝 0)) :
    HasCauchyPVChain (fun t ↦ -g' t) a L b (fun _ ↦ r) (g a - g b) := by
  induction L generalizing a with
  | nil =>
    have hsub : Icc a b ⊆ Icc a b \ {t | t ∈ ([] : List ℝ)} :=
      fun t ht ↦ ⟨ht, List.not_mem_nil⟩
    have hint := intervalIntegrable_of_continuousOn_Icc hg'_cont.neg a b hab hsub
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -g t)
      (fun t ht ↦ (hg_deriv t (hsub (by rwa [uIcc_of_le hab] at ht))).neg) hint
    exact hasCauchyPVChain_nil.mpr ⟨hint, by linarith⟩
  | cons T rest ih =>
    have hftc : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ Icc x y, t ∉ T :: rest) →
        IntervalIntegrable (fun t ↦ -g' t) volume x y ∧ (∫ t in x..y, -g' t) = g x - g y := by
      intro x y hx hxy hy hdisj
      have hsub : Icc x y ⊆ Icc a b \ {t | t ∈ T :: rest} :=
        fun t ht ↦ ⟨⟨hx.trans ht.1, ht.2.trans hy⟩, hdisj t ht⟩
      have hint := intervalIntegrable_of_continuousOn_Icc hg'_cont.neg x y hxy hsub
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -g t)
        (fun t ht ↦ (hg_deriv t (hsub (by rwa [uIcc_of_le hxy] at ht))).neg) hint
      exact ⟨hint, by linarith⟩
    have hT := haL T List.mem_cons_self; have hpw_cons := List.pairwise_cons.mp hpw
    have h1 := hftc a (T - r) le_rfl hT.1.le (by linarith [hT.2]) fun x hx hxL ↦ by
      rcases List.mem_cons.mp hxL with rfl | hxr
      · linarith [hx.2]
      · linarith [hx.2, hpw_cons.1 x hxr]
    have hpunct : ContinuousOn (fun t ↦ -g' t) (Icc (T - r) (T + r) \ {T}) :=
      hg'_cont.neg.mono fun x hx ↦ ⟨⟨by linarith [hx.1.1, hT.1], by linarith [hx.1.2, hT.2]⟩,
        fun hxL ↦ by
          rcases List.mem_cons.mp hxL with rfl | hxr
          · exact hx.2 rfl
          · linarith [hx.1.2, hsep T List.mem_cons_self x (List.mem_cons_of_mem T hxr)
              (hpw_cons.1 x hxr)]⟩
    have hp : HasCauchyPVAtPole (fun t ↦ -g' t) T r (g (T - r) - g (T + r)) := by
      rw [hasCauchyPVAtPole_iff_tendsto_of_continuousOn hr hpunct]
      have hj := (tendsto_const_nhds (x := g (T - r) - g (T + r))).add (hjump T List.mem_cons_self)
      rw [add_zero] at hj; refine hj.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
      have hL := hftc (T - r) (T - δ) hT.1.le (by linarith [hδ.2]) (by linarith [hT.2, hδ.1])
        fun x hx hxL ↦ by
          rcases List.mem_cons.mp hxL with rfl | hxr
          · linarith [hx.2, hδ.1]
          · linarith [hx.2, hδ.1, hpw_cons.1 x hxr]
      have hR := hftc (T + δ) (T + r) (by linarith [hT.1, hδ.1]) (by linarith [hδ.2]) hT.2.le
        fun x hx hxL ↦ by
          rcases List.mem_cons.mp hxL with rfl | hxr
          · linarith [hx.1, hδ.1]
          · linarith [hx.2, hsep T List.mem_cons_self x (List.mem_cons_of_mem T hxr)
              (hpw_cons.1 x hxr)]
      rw [hL.2, hR.2]; ring
    have hr_ih := ih hpw_cons.2
      (fun S hS ↦ ⟨hsep T List.mem_cons_self S (List.mem_cons_of_mem T hS) (hpw_cons.1 S hS),
        (haL S (List.mem_cons_of_mem T hS)).2⟩)
      (fun S₁ hS₁ S₂ hS₂ h12 ↦ hsep S₁ (List.mem_cons_of_mem T hS₁) S₂
        (List.mem_cons_of_mem T hS₂) h12) hT.2.le
      (fun t ht ↦ hg_deriv t ⟨⟨by linarith [ht.1.1, hT.1], ht.1.2⟩, fun hxL ↦ by
        rcases List.mem_cons.mp hxL with rfl | hxr
        · linarith [ht.1.1]
        · exact ht.2 hxr⟩)
      (hg'_cont.mono fun t ht ↦ ⟨⟨by linarith [ht.1.1, hT.1], ht.1.2⟩, fun hxL ↦ by
        rcases List.mem_cons.mp hxL with rfl | hxr
        · linarith [ht.1.1]
        · exact ht.2 hxr⟩)
      (fun S hS ↦ hjump S (List.mem_cons_of_mem T hS))
    exact hasCauchyPVChain_cons.mpr ⟨_, _, h1.1, hp, hr_ih, by rw [h1.2]; ring⟩

/-- Fundamental theorem of calculus telescoping across interior poles with vanishing symmetric
jumps: $\mathrm{p.v.} \int_0^\tau (-g'(t))\,dt = g(0) - g(\tau)$. -/
theorem hasCauchyPVOn_neg_deriv_of_jump_zero {poles : Finset ℝ} {g g' : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (h0 : 0 ∉ poles) (hτ_not : τ ∉ poles)
    (hg_deriv : ∀ t ∈ Icc 0 τ \ (poles : Set ℝ), HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc 0 τ \ (poles : Set ℝ)))
    (hjump : ∀ T ∈ poles, 0 < T ∧ T < τ →
      Tendsto (fun δ : ℝ ↦ g (T + δ) - g (T - δ)) (𝓝[>] 0) (𝓝 0)) :
    HasCauchyPVOn poles (fun t ↦ -g' t) τ (g 0 - g τ) := by
  rcases exists_isIsolationRadiiOn poles hτ with ⟨r, hr, hrad⟩
  have hri := isIsolationRadiiOn_iff.mp hrad
  have hsub : Icc 0 τ \ {t | t ∈ (poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)} ⊆
      Icc 0 τ \ (poles : Set ℝ) := fun x hx ↦
    ⟨hx.1, fun hxp ↦ hx.2 (mem_sorted_poles_iff.mpr
      ⟨hxp, lt_of_le_of_ne hx.1.1 fun h ↦ h0 (h ▸ hxp),
        lt_of_le_of_ne hx.1.2 fun h ↦ hτ_not (h ▸ hxp)⟩)⟩
  exact hasCauchyPVOn_iff.mpr ⟨fun _ ↦ r, hrad,
    cauchyPVChain_neg_deriv_of_jump_zero (sorted_poles_pairwise_lt _) hr
      (fun T hT ↦ ⟨(hri.2.1 T (mem_sorted_poles_iff.mp hT).1 (mem_sorted_poles_iff.mp hT).2).2.1,
        (hri.2.1 T (mem_sorted_poles_iff.mp hT).1 (mem_sorted_poles_iff.mp hT).2).2.2⟩)
      (fun T₁ hT₁ T₂ hT₂ h12 ↦ hri.2.2 T₁ (mem_sorted_poles_iff.mp hT₁).1 T₂
        (mem_sorted_poles_iff.mp hT₂).1
        ⟨(mem_sorted_poles_iff.mp hT₁).2.1, h12, (mem_sorted_poles_iff.mp hT₂).2.2⟩)
      hτ (fun t ht ↦ hg_deriv t (hsub ht)) (hg'_cont.mono hsub)
      (fun T hT ↦ hjump T (mem_sorted_poles_iff.mp hT).1 (mem_sorted_poles_iff.mp hT).2)⟩

end Papers.arxiv_2403_05293
