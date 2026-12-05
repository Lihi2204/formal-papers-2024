module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.SolutionSpaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dispersive Time Reparametrization (`arXiv:2406.18793`)

Dispersive time reparametrization `s = ∫ τ in 0..t, coeffB α β τ` normalizing the leading `∂_x³`
coefficient to `χ` on `[0, 1] × [0, S]`, `C³` invertibility of the time map, uniform `C²` bounds
on the reparametrized coefficients `γ̃`, `L̃`, and `η̃`, and pushforward of classical cylindrical
three-boundary-condition solutions, verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

section TimeReparam
variable {α β : ℝ → ℝ} {α₀ β₀ γ χ T : ℝ}

/-- Dispersive time reparametrization `σ(t) = ∫ τ in 0..t, coeffB α β τ`. -/
noncomputable def reparamTime (α β : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, coeffB α β τ
theorem reparamTime_def (α β : ℝ → ℝ) (t : ℝ) :
    reparamTime α β t = ∫ τ in (0 : ℝ)..t, coeffB α β τ := by rfl
@[simp, grind =] theorem reparamTime_apply (α β : ℝ → ℝ) (t : ℝ) :
    reparamTime α β t = ∫ τ in (0 : ℝ)..t, coeffB α β τ := by rfl
theorem reparamTime_zero (α β : ℝ → ℝ) : reparamTime α β 0 = 0 := by simp

/-- Reparametrized final time horizon `S = reparamTime α β T`. -/
noncomputable def reparamHorizon (α β : ℝ → ℝ) (T : ℝ) : ℝ := reparamTime α β T
theorem reparamHorizon_def (α β : ℝ → ℝ) (T : ℝ) :
    reparamHorizon α β T = reparamTime α β T := by rfl
@[simp, grind =] theorem reparamHorizon_apply (α β : ℝ → ℝ) (T : ℝ) :
    reparamHorizon α β T = reparamTime α β T := by rfl

/-- Inverse time reparametrization on `[0, T]` mapping `s ∈ [0, S]` back to `t ∈ [0, T]`. -/
noncomputable def invReparamTime (α β : ℝ → ℝ) (T s : ℝ) : ℝ :=
  Function.invFunOn (reparamTime α β) (Icc 0 T) s
theorem invReparamTime_def (α β : ℝ → ℝ) (T s : ℝ) :
    invReparamTime α β T s = Function.invFunOn (reparamTime α β) (Icc 0 T) s := by rfl
@[simp, grind =] theorem invReparamTime_apply (α β : ℝ → ℝ) (T s : ℝ) :
    invReparamTime α β T s = Function.invFunOn (reparamTime α β) (Icc 0 T) s := by rfl

private lemma exists_ray_pos_width (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    ∃ δ > 0, ∀ τ ∈ Ioi (-δ), α₀ / 2 ≤ β τ - α τ := by
  obtain ⟨hα₀, hbd⟩ := isBoundedMovingWidth_iff.1 hw
  have hcont : ContinuousAt (fun τ ↦ β τ - α τ) 0 := (hβ.continuous.sub hα.continuous).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (α₀ / 2) (half_pos hα₀)
  refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
  rcases le_or_gt 0 τ with h0 | hneg
  · linarith [hα₀, (hbd τ h0).1]
  · have hd : dist τ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hneg]; linarith [mem_Ioi.1 hτ]
    have hb := hball hd; rw [Real.dist_eq, abs_lt] at hb
    linarith [hα₀, (hbd 0 le_rfl).1, hb.1]

private lemma reparamTime_open_ray {δ : ℝ} (hδ : 0 < δ) (hα : ContDiff ℝ 3 α)
    (hβ : ContDiff ℝ 3 β) (hpos : ∀ τ ∈ Ioi (-δ), 0 < β τ - α τ) :
    (∀ t ∈ Ioi (-δ), HasDerivAt (reparamTime α β) (coeffB α β t) t) ∧
      ContDiffOn ℝ 4 (reparamTime α β) (Ioi (-δ)) ∧
      StrictMonoOn (reparamTime α β) (Ioi (-δ)) := by
  have hne : ∀ τ ∈ Ioi (-δ), β τ - α τ ≠ 0 := fun τ hτ ↦ (hpos τ hτ).ne'
  have hcB : ContDiffOn ℝ 3 (coeffB α β) (Ioi (-δ)) :=
    (((hβ.contDiffOn.sub hα.contDiffOn).inv hne).pow 3).congr fun τ _ ↦ by
      simp [coeffB_apply, widthInv_apply]
  have hBcont : ContinuousOn (coeffB α β) (Ioi (-δ)) := hcB.continuousOn
  have hd : ∀ t ∈ Ioi (-δ), HasDerivAt (reparamTime α β) (coeffB α β t) t := fun t ht ↦ by
    have h0 : (0 : ℝ) ∈ Ioi (-δ) := by simp [hδ]
    have hint : IntervalIntegrable (coeffB α β) volume 0 t :=
      (hBcont.mono ((convex_Ioi (-δ)).ordConnected.uIcc_subset h0 ht)).intervalIntegrable
    have hnhd := isOpen_Ioi.mem_nhds ht
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hBcont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hBcont.continuousAt hnhd)
  have hc4 : ContDiffOn ℝ 4 (reparamTime α β) (Ioi (-δ)) := by
    rw [show (4 : WithTop ℕ∞) = (3 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt,
      by simp, hcB.congr fun t ht ↦ (hd t ht).deriv⟩
  refine ⟨hd, hc4, strictMonoOn_of_deriv_pos (convex_Ioi (-δ)) hc4.continuousOn fun t ht ↦ ?_⟩
  rw [isOpen_Ioi.interior_eq] at ht
  rw [(hd t ht).deriv, coeffB_apply, widthInv_apply]; exact pow_pos (inv_pos.2 (hpos t ht)) 3

theorem hasDerivAt_reparamTime (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (reparamTime α β) (coeffB α β t) t := by
  obtain ⟨δ, hδ, hbd⟩ := exists_ray_pos_width hw hα hβ
  have hα₀ := (isBoundedMovingWidth_iff.1 hw).1
  exact (reparamTime_open_ray hδ hα hβ fun τ hτ ↦
    lt_of_lt_of_le (half_pos hα₀) (hbd τ hτ)).1 t (mem_Ioi.2 (by linarith))

theorem contDiffOn_reparamTime (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (T : ℝ) :
    ContDiffOn ℝ 4 (reparamTime α β) (Icc 0 T) := by
  obtain ⟨δ, hδ, hbd⟩ := exists_ray_pos_width hw hα hβ
  have hα₀ := (isBoundedMovingWidth_iff.1 hw).1
  exact (reparamTime_open_ray hδ hα hβ fun τ hτ ↦
    lt_of_lt_of_le (half_pos hα₀) (hbd τ hτ)).2.1.mono fun t ht ↦ mem_Ioi.2 (by linarith [ht.1])

theorem strictMonoOn_reparamTime (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (T : ℝ) :
    StrictMonoOn (reparamTime α β) (Icc 0 T) := by
  obtain ⟨δ, hδ, hbd⟩ := exists_ray_pos_width hw hα hβ
  have hα₀ := (isBoundedMovingWidth_iff.1 hw).1
  exact (reparamTime_open_ray hδ hα hβ fun τ hτ ↦
    lt_of_lt_of_le (half_pos hα₀) (hbd τ hτ)).2.2.mono fun t ht ↦ mem_Ioi.2 (by linarith [ht.1])

theorem reparamHorizon_pos (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) : 0 < reparamHorizon α β T := by
  rw [reparamHorizon_apply, ← reparamTime_zero α β]
  exact strictMonoOn_reparamTime hw hα hβ T (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT

private lemma bijOn_reparamTime_Icc (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    BijOn (reparamTime α β) (Icc 0 T) (Icc 0 (reparamHorizon α β T)) := by
  have hm := strictMonoOn_reparamTime hw hα hβ T
  have himg : reparamTime α β '' Icc 0 T = Icc 0 (reparamHorizon α β T) := by
    simpa [reparamTime_zero, reparamHorizon_apply] using
      ContinuousOn.image_Icc_of_monotoneOn hT
        (contDiffOn_reparamTime hw hα hβ T).continuousOn hm.monotoneOn
  exact ⟨fun t ht ↦ himg ▸ mem_image_of_mem _ ht, hm.injOn, himg ▸ surjOn_image _ _⟩

theorem invReparamTime_reparamTime (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {t : ℝ} (ht : t ∈ Icc 0 T) :
    invReparamTime α β T (reparamTime α β t) = t :=
  (bijOn_reparamTime_Icc hT hw hα hβ).invOn_invFunOn.1 ht

theorem reparamTime_invReparamTime (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {s : ℝ}
    (hs : s ∈ Icc 0 (reparamHorizon α β T)) :
    reparamTime α β (invReparamTime α β T s) = s :=
  (bijOn_reparamTime_Icc hT hw hα hβ).invOn_invFunOn.2 hs

theorem mapsTo_invReparamTime_Icc (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    MapsTo (invReparamTime α β T) (Icc 0 (reparamHorizon α β T)) (Icc 0 T) :=
  (bijOn_reparamTime_Icc hT hw hα hβ).surjOn.mapsTo_invFunOn

theorem invReparamTime_zero (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) : invReparamTime α β T 0 = 0 := by
  simpa [reparamTime_zero] using invReparamTime_reparamTime hT hw hα hβ (left_mem_Icc.2 hT)

theorem invReparamTime_reparamHorizon (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    invReparamTime α β T (reparamHorizon α β T) = T :=
  invReparamTime_reparamTime hT hw hα hβ (right_mem_Icc.2 hT)

theorem strictMonoOn_invReparamTime (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    StrictMonoOn (invReparamTime α β T) (Icc 0 (reparamHorizon α β T)) :=
  fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    by_contra! hge
    have hm := (strictMonoOn_reparamTime hw hα hβ T).monotoneOn
      (mapsTo_invReparamTime_Icc hT hw hα hβ hs₂) (mapsTo_invReparamTime_Icc hT hw hα hβ hs₁) hge
    rw [reparamTime_invReparamTime hT hw hα hβ hs₁,
      reparamTime_invReparamTime hT hw hα hβ hs₂] at hm
    linarith

theorem mapsTo_invReparamTime_Ioo (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    MapsTo (invReparamTime α β T) (Ioo 0 (reparamHorizon α β T)) (Ioo 0 T) := fun s hs ↦ by
  have hS := reparamHorizon_pos hT hw hα hβ
  have hm := strictMonoOn_invReparamTime hT.le hw hα hβ
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = invReparamTime α β T 0 := (invReparamTime_zero hT.le hw hα hβ).symm
      _ < invReparamTime α β T s := hm (left_mem_Icc.2 hS.le) (Ioo_subset_Icc_self hs) hs.1
  · calc invReparamTime α β T s < invReparamTime α β T (reparamHorizon α β T) :=
          hm (Ioo_subset_Icc_self hs) (right_mem_Icc.2 hS.le) hs.2
      _ = T := invReparamTime_reparamHorizon hT.le hw hα hβ

private lemma exists_smooth_ext_invReparam (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    ∃ (V : Set ℝ) (g : ℝ → ℝ), IsOpen V ∧ Icc 0 (reparamHorizon α β T) ⊆ V ∧
      EqOn (invReparamTime α β T) g (Icc 0 (reparamHorizon α β T)) ∧
      ContDiffOn ℝ 4 g V ∧ ∀ s ∈ V, HasDerivAt g (coeffB α β (g s))⁻¹ s := by
  obtain ⟨δ, hδ, hbd⟩ := exists_ray_pos_width hw hα hβ
  have hα₀ := (isBoundedMovingWidth_iff.1 hw).1
  have hpos : ∀ τ ∈ Ioi (-δ), 0 < β τ - α τ := fun τ hτ ↦
    lt_of_lt_of_le (half_pos hα₀) (hbd τ hτ)
  obtain ⟨hd, hc4, hmono⟩ := reparamTime_open_ray hδ hα hβ hpos
  let a := -δ / 2; let b := T + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hJsub : Icc a b ⊆ Ioi (-δ) := fun t ht ↦ mem_Ioi.2 (by dsimp [a] at ht; linarith [ht.1])
  have himg : reparamTime α β '' Icc a b = Icc (reparamTime α β a) (reparamTime α β b) :=
    ContinuousOn.image_Icc_of_monotoneOn hab (hc4.continuousOn.mono hJsub)
      (hmono.mono hJsub).monotoneOn
  have hbij : BijOn (reparamTime α β) (Icc a b) (Icc (reparamTime α β a) (reparamTime α β b)) :=
    ⟨fun t ht ↦ himg ▸ mem_image_of_mem _ ht, (hmono.mono hJsub).injOn, himg ▸ surjOn_image _ _⟩
  let g := Function.invFunOn (reparamTime α β) (Icc a b)
  let V := Ioo (reparamTime α β a) (reparamTime α β b)
  have ha0 : reparamTime α β a < 0 := by
    rw [← reparamTime_zero α β]
    exact hmono (hJsub (left_mem_Icc.2 hab)) (mem_Ioi.2 (by linarith)) (by dsimp [a]; linarith)
  have hbT : reparamHorizon α β T < reparamTime α β b :=
    hmono (mem_Ioi.2 (by linarith)) (hJsub (right_mem_Icc.2 hab)) (by dsimp [b]; linarith)
  have hIV : Icc 0 (reparamHorizon α β T) ⊆ V := fun s hs ↦
    ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have heq : EqOn (invReparamTime α β T) g (Icc 0 (reparamHorizon α β T)) := fun s hs ↦ by
    have ht : invReparamTime α β T s ∈ Icc 0 T := mapsTo_invReparamTime_Icc hT hw hα hβ hs
    have hinv := hbij.invOn_invFunOn.1 (⟨by dsimp [a]; linarith [ht.1],
      by dsimp [b]; linarith [ht.2]⟩ : invReparamTime α β T s ∈ Icc a b)
    rw [reparamTime_invReparamTime hT hw hα hβ hs] at hinv; exact hinv.symm
  have hg_mem : ∀ s ∈ V, g s ∈ Ioo a b ∧ reparamTime α β (g s) = s := fun s hs ↦ by
    have hsJ := Ioo_subset_Icc_self hs
    have hgJ : g s ∈ Icc a b := hbij.surjOn.mapsTo_invFunOn hsJ
    have hgs : reparamTime α β (g s) = s := hbij.invOn_invFunOn.2 hsJ
    exact ⟨⟨lt_of_le_of_ne hgJ.1 fun h ↦ hs.1.ne (by rw [h, hgs]),
      lt_of_le_of_ne hgJ.2 fun h ↦ hs.2.ne (by rw [← h, hgs])⟩, hgs⟩
  have hleft : ∀ t ∈ Ioo a b, ∀ᶠ x in 𝓝 t, g (reparamTime α β x) = x := fun t ht ↦
    Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun x hx ↦ hbij.invOn_invFunOn.1 hx
  have hg_reg : (∀ s ∈ V, ContDiffAt ℝ 4 g s) ∧
      ∀ s ∈ V, HasDerivAt g (coeffB α β (g s))⁻¹ s := by
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩ <;> obtain ⟨hgt, hgs⟩ := hg_mem s hs <;>
      have htU : g s ∈ Ioi (-δ) := hJsub (Ioo_subset_Icc_self hgt)
    · have hne : coeffB α β (g s) ≠ 0 := by
        rw [coeffB_apply, widthInv_apply]; exact (pow_pos (inv_pos.2 (hpos (g s) htU)) 3).ne'
      have hcd : ContDiffAt ℝ 4 (reparamTime α β) (g s) :=
        hc4.contDiffAt (isOpen_Ioi.mem_nhds htU)
      have hfd := (hd (g s) htU).hasFDerivAt_equiv hne
      have hsd : HasStrictDerivAt (reparamTime α β) (coeffB α β (g s)) (g s) :=
        (hcd.of_le (by norm_num)).hasStrictDerivAt (hd (g s) htU) one_ne_zero
      rw [← hgs]; exact (hcd.to_localInverse hfd (by norm_num)).congr_of_eventuallyEq
        ((hsd.hasStrictFDerivAt_equiv hne).localInverse_unique (hleft (g s) hgt))
    · have hne : coeffB α β (g s) ≠ 0 := by
        rw [coeffB_apply, widthInv_apply]; exact (pow_pos (inv_pos.2 (hpos (g s) htU)) 3).ne'
      have hcd : ContDiffAt ℝ 4 (reparamTime α β) (g s) :=
        hc4.contDiffAt (isOpen_Ioi.mem_nhds htU)
      have hsd : HasStrictDerivAt (reparamTime α β) (coeffB α β (g s)) (g s) :=
        (hcd.of_le (by norm_num)).hasStrictDerivAt (hd (g s) htU) one_ne_zero
      have hdr := (hsd.to_local_left_inverse hne (hleft (g s) hgt)).hasDerivAt
      rwa [hgs] at hdr
  exact ⟨V, g, isOpen_Ioo, hIV, heq, fun s hs ↦ (hg_reg.1 s hs).contDiffWithinAt, hg_reg.2⟩

theorem contDiffOn_invReparamTime (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    ContDiffOn ℝ 3 (invReparamTime α β T) (Icc 0 (reparamHorizon α β T)) := by
  obtain ⟨V, g, _, hIV, heq, hc4, _⟩ := exists_smooth_ext_invReparam hT hw hα hβ
  exact ((hc4.of_le (by norm_num)).mono hIV).congr heq

theorem continuousOn_invReparamTime (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    ContinuousOn (invReparamTime α β T) (Icc 0 (reparamHorizon α β T)) :=
  (contDiffOn_invReparamTime hT hw hα hβ).continuousOn

theorem hasDerivWithinAt_invReparamTime (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {s : ℝ}
    (hs : s ∈ Icc 0 (reparamHorizon α β T)) :
    HasDerivWithinAt (invReparamTime α β T) (coeffB α β (invReparamTime α β T s))⁻¹
      (Icc 0 (reparamHorizon α β T)) s := by
  obtain ⟨V, g, _, hIV, heq, _, hdg⟩ := exists_smooth_ext_invReparam hT hw hα hβ
  rw [heq hs]; exact (hdg s (hIV hs)).hasDerivWithinAt.congr heq (heq hs)

theorem hasDerivAt_invReparamTime (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {s : ℝ}
    (hs : s ∈ Ioo 0 (reparamHorizon α β T)) :
    HasDerivAt (invReparamTime α β T) (coeffB α β (invReparamTime α β T s))⁻¹ s :=
  (hasDerivWithinAt_invReparamTime hT.le hw hα hβ (Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

/-- Reparametrized second-order coefficient `γ̃(s) = γ (β(t(s)) - α(t(s)))`. -/
noncomputable def reparamGamma (α β : ℝ → ℝ) (γ T s : ℝ) : ℝ :=
  γ * (β (invReparamTime α β T s) - α (invReparamTime α β T s))
theorem reparamGamma_def (α β : ℝ → ℝ) (γ T s : ℝ) : reparamGamma α β γ T s =
    γ * (β (invReparamTime α β T s) - α (invReparamTime α β T s)) := by rfl
@[simp, grind =] theorem reparamGamma_apply (α β : ℝ → ℝ) (γ T s : ℝ) : reparamGamma α β γ T s =
    γ * (β (invReparamTime α β T s) - α (invReparamTime α β T s)) := by rfl

/-- Reparametrized advection coefficient `L̃(x, s) = (β(t(s)) - α(t(s)))³ L(x, t(s))`. -/
noncomputable def reparamL (α β : ℝ → ℝ) (T x s : ℝ) : ℝ :=
  (β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 3 *
    coeffL α β x (invReparamTime α β T s)
theorem reparamL_def (α β : ℝ → ℝ) (T x s : ℝ) : reparamL α β T x s =
    (β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 3 *
      coeffL α β x (invReparamTime α β T s) := by rfl
@[simp, grind =] theorem reparamL_apply (α β : ℝ → ℝ) (T x s : ℝ) : reparamL α β T x s =
    (β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 3 *
      coeffL α β x (invReparamTime α β T s) := by rfl

/-- Reparametrized cubic nonlinearity coefficient `η̃(s) = (β(t(s)) - α(t(s)))³`. -/
noncomputable def reparamEta (α β : ℝ → ℝ) (T s : ℝ) : ℝ :=
  (β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 3
theorem reparamEta_def (α β : ℝ → ℝ) (T s : ℝ) : reparamEta α β T s =
    (β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 3 := by rfl
@[simp, grind =] theorem reparamEta_apply (α β : ℝ → ℝ) (T s : ℝ) : reparamEta α β T s =
    (β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 3 := by rfl

theorem reparamL_eq_neg_sq_mul (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (x : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (reparamHorizon α β T)) :
    let ts := invReparamTime α β T s
    reparamL α β T x s =
      -(β ts - α ts) ^ 2 * (deriv α ts + x * (deriv β ts - deriv α ts)) := by
  intro ts
  have hne := hw.sub_ne_zero (mapsTo_invReparamTime_Icc hT hw hα hβ hs).1
  simp only [reparamL_apply, coeffL_apply, widthInv_apply, ts]; field_simp [hne]; ring

theorem contDiffOn_reparamGamma (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (γ : ℝ) :
    ContDiffOn ℝ 3 (reparamGamma α β γ T) (Icc 0 (reparamHorizon α β T)) :=
  contDiffOn_const.mul ((hβ.comp_contDiffOn (contDiffOn_invReparamTime hT hw hα hβ)).sub
    (hα.comp_contDiffOn (contDiffOn_invReparamTime hT hw hα hβ)))

theorem abs_reparamGamma_le (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (γ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (reparamHorizon α β T)) : |reparamGamma α β γ T s| ≤ |γ| * β₀ := by
  obtain ⟨hα₀, hbd_all⟩ := isBoundedMovingWidth_iff.1 hw
  have hbd := hbd_all _ (mapsTo_invReparamTime_Icc hT hw hα hβ hs).1
  rw [reparamGamma_apply, abs_mul, abs_of_pos (lt_of_lt_of_le hα₀ hbd.1)]
  exact mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg γ)

theorem contDiffOn_reparamEta (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    ContDiffOn ℝ 3 (reparamEta α β T) (Icc 0 (reparamHorizon α β T)) :=
  ((hβ.comp_contDiffOn (contDiffOn_invReparamTime hT hw hα hβ)).sub
    (hα.comp_contDiffOn (contDiffOn_invReparamTime hT hw hα hβ))).pow 3

theorem le_reparamEta (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {s : ℝ}
    (hs : s ∈ Icc 0 (reparamHorizon α β T)) : α₀ ^ 3 ≤ reparamEta α β T s :=
  pow_le_pow_left₀ (isBoundedMovingWidth_iff.1 hw).1.le
    ((isBoundedMovingWidth_iff.1 hw).2 _ (mapsTo_invReparamTime_Icc hT hw hα hβ hs).1).1 3

theorem reparamEta_le (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {s : ℝ}
    (hs : s ∈ Icc 0 (reparamHorizon α β T)) : reparamEta α β T s ≤ β₀ ^ 3 := by
  obtain ⟨hα₀, hbd_all⟩ := isBoundedMovingWidth_iff.1 hw
  have hbd := hbd_all _ (mapsTo_invReparamTime_Icc hT hw hα hβ hs).1
  exact pow_le_pow_left₀ (le_trans hα₀.le hbd.1) hbd.2 3

theorem contDiffOn_reparamL_s (hT : 0 ≤ T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (x : ℝ) :
    ContDiffOn ℝ 2 (reparamL α β T x) (Icc 0 (reparamHorizon α β T)) := by
  have hi : ContDiffOn ℝ 2 (invReparamTime α β T) (Icc 0 (reparamHorizon α β T)) :=
    (contDiffOn_invReparamTime hT hw hα hβ).of_le (by norm_num)
  have hα' : ContDiff ℝ 2 (deriv α) := (hα : ContDiff ℝ (2 + 1) α).deriv'
  have hβ' : ContDiff ℝ 2 (deriv β) := (hβ : ContDiff ℝ (2 + 1) β).deriv'
  have hw2 := (((hβ.of_le (by norm_num)).comp_contDiffOn hi).sub
    ((hα.of_le (by norm_num)).comp_contDiffOn hi)).pow 2
  exact (hw2.neg.mul ((hα'.comp_contDiffOn hi).add
    (contDiffOn_const.mul ((hβ'.comp_contDiffOn hi).sub (hα'.comp_contDiffOn hi))))).congr
      fun s hs ↦ reparamL_eq_neg_sq_mul hT hw hα hβ x hs

theorem continuousOn_reparamL_x (α β : ℝ → ℝ) (T s : ℝ) :
    ContinuousOn (fun x ↦ reparamL α β T x s) (Icc 0 1) := by
  simp only [reparamL_apply, coeffL_apply]
  exact continuousOn_const.mul ((continuousOn_const.mul continuousOn_const).sub
    ((continuousOn_id.mul continuousOn_const).mul continuousOn_const))

private lemma exists_c2_bound_on_Icc {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 S)) :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 S, |f s| ≤ M ∧
      |derivWithin f (Icc 0 S) s| ≤ M ∧ |iteratedDerivWithin 2 f (Icc 0 S) s| ≤ M := by
  have hu : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have hf1 : ContDiffOn ℝ 1 (derivWithin f (Icc 0 S)) (Icc 0 S) :=
    hf.derivWithin hu (by norm_num)
  have hf2 : ContinuousOn (iteratedDerivWithin 2 f (Icc 0 S)) (Icc 0 S) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact hf1.continuousOn_derivWithin hu le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf1.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2
  refine ⟨max 0 (max M₀ (max M₁ M₂)), le_max_left _ _, fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hM₀ s hs).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Real.norm_eq_abs _ ▸ hM₁ s hs).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (Real.norm_eq_abs _ ▸ hM₂ s hs).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem exists_c2_bounds_reparamGamma (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (γ : ℝ) :
    let S := reparamHorizon α β T
    ∃ Mγ ≥ 0, ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      |derivWithin (reparamGamma α β γ T) (Icc 0 S) s| ≤ Mγ ∧
      |iteratedDerivWithin 2 (reparamGamma α β γ T) (Icc 0 S) s| ≤ Mγ :=
  exists_c2_bound_on_Icc (reparamHorizon_pos hT hw hα hβ)
    ((contDiffOn_reparamGamma hT.le hw hα hβ γ).of_le (by norm_num))

theorem exists_c2_bounds_reparamEta (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    let S := reparamHorizon α β T
    ∃ Mη ≥ 0, ∀ s ∈ Icc 0 S, |reparamEta α β T s| ≤ Mη ∧
      |derivWithin (reparamEta α β T) (Icc 0 S) s| ≤ Mη ∧
      |iteratedDerivWithin 2 (reparamEta α β T) (Icc 0 S) s| ≤ Mη :=
  exists_c2_bound_on_Icc (reparamHorizon_pos hT hw hα hβ)
    ((contDiffOn_reparamEta hT.le hw hα hβ).of_le (by norm_num))

theorem exists_c2_bounds_reparamL (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) :
    let S := reparamHorizon α β T
    ∃ ML ≥ 0, ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
      |reparamL α β T x s| ≤ ML ∧ |derivWithin (reparamL α β T x) (Icc 0 S) s| ≤ ML ∧
        |iteratedDerivWithin 2 (reparamL α β T x) (Icc 0 S) s| ≤ ML := by
  intro S
  have hS : 0 < S := reparamHorizon_pos hT hw hα hβ
  have hu : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have hi : ContDiffOn ℝ 2 (invReparamTime α β T) (Icc 0 S) :=
    (contDiffOn_invReparamTime hT.le hw hα hβ).of_le (by norm_num)
  have hα' : ContDiff ℝ 2 (deriv α) := (hα : ContDiff ℝ (2 + 1) α).deriv'
  have hβ' : ContDiff ℝ 2 (deriv β) := (hβ : ContDiff ℝ (2 + 1) β).deriv'
  have hw2 := (((hβ.of_le (by norm_num)).comp_contDiffOn hi).sub
    ((hα.of_le (by norm_num)).comp_contDiffOn hi)).pow 2
  let A : ℝ → ℝ := fun s ↦ -(β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 2 *
    deriv α (invReparamTime α β T s)
  let B : ℝ → ℝ := fun s ↦ -(β (invReparamTime α β T s) - α (invReparamTime α β T s)) ^ 2 *
    (deriv β (invReparamTime α β T s) - deriv α (invReparamTime α β T s))
  have hA : ContDiffOn ℝ 2 A (Icc 0 S) := hw2.neg.mul (hα'.comp_contDiffOn hi)
  have hB : ContDiffOn ℝ 2 B (Icc 0 S) :=
    hw2.neg.mul ((hβ'.comp_contDiffOn hi).sub (hα'.comp_contDiffOn hi))
  obtain ⟨MA, hMA0, hMA⟩ := exists_c2_bound_on_Icc hS hA
  obtain ⟨MB, hMB0, hMB⟩ := exists_c2_bound_on_Icc hS hB
  refine ⟨MA + MB, add_nonneg hMA0 hMB0, fun x hx s hs ↦ ?_⟩
  have heq : EqOn (reparamL α β T x) (fun τ ↦ A τ + x * B τ) (Icc 0 S) := fun τ hτ ↦ by
    rw [reparamL_eq_neg_sq_mul hT.le hw hα hβ x hτ]; dsimp [A, B]; ring
  obtain ⟨hA_s, hA1_s, hA2_s⟩ := hMA s hs
  obtain ⟨hB_s, hB1_s, hB2_s⟩ := hMB s hs
  have hx1 : |x| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
  have hd1 : derivWithin (reparamL α β T x) (Icc 0 S) s =
      derivWithin A (Icc 0 S) s + x * derivWithin B (Icc 0 S) s := by
    rw [derivWithin_congr heq (heq hs)]
    exact (((hA.differentiableOn two_ne_zero s hs).hasDerivWithinAt).add
      (((hB.differentiableOn two_ne_zero s hs).hasDerivWithinAt).const_mul x)).derivWithin
      (hu s hs)
  have hd2 : iteratedDerivWithin 2 (reparamL α β T x) (Icc 0 S) s =
      iteratedDerivWithin 2 A (Icc 0 S) s + x * iteratedDerivWithin 2 B (Icc 0 S) s := by
    rw [iteratedDerivWithin_congr heq hs,
      show (fun τ ↦ A τ + x * B τ) = (fun τ ↦ A τ + x • B τ) from rfl,
      iteratedDerivWithin_fun_add hs hu (hA s hs) ((hB s hs).const_smul x),
      iteratedDerivWithin_fun_const_smul hs hu x (hB s hs), smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [heq hs]; exact (abs_add_le _ _).trans (by
      rw [abs_mul x (B s)]; nlinarith [mul_le_mul hx1 hB_s (abs_nonneg _) zero_le_one])
  · rw [hd1]; exact (abs_add_le _ _).trans (by
      rw [abs_mul x (derivWithin B (Icc 0 S) s)]
      nlinarith [mul_le_mul hx1 hB1_s (abs_nonneg _) zero_le_one])
  · rw [hd2]; exact (abs_add_le _ _).trans (by
      rw [abs_mul x (iteratedDerivWithin 2 B (Icc 0 S) s)]
      nlinarith [mul_le_mul hx1 hB2_s (abs_nonneg _) zero_le_one])

/-- Classical solution of the time-reparametrized three-BC HNLS problem on `[0, 1] × [0, S]`. -/
def IsReparamClassicalThreeBCSol (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ)
    (w : ℝ → ℝ → ℂ) : Prop :=
  let S := reparamHorizon α β T
  IsClassicalReg w S ∧ HasThreeBC w S ∧ (∀ x ∈ Icc 0 1, w x 0 = u₀ x) ∧
    ∀ x ∈ Ioo 0 1, ∀ s ∈ Ioo 0 S,
      Complex.I * dt w x s + Complex.I * (χ : ℂ) * dxxx w x s +
        (reparamGamma α β γ T s : ℂ) * dxx w x s +
        Complex.I * (reparamL α β T x s : ℂ) * dx w x s -
        (reparamEta α β T s : ℂ) * ((‖w x s‖ ^ 2 : ℝ) : ℂ) * w x s = 0

theorem isReparamClassicalThreeBCSol_def (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ)
    (w : ℝ → ℝ → ℂ) : IsReparamClassicalThreeBCSol α β γ χ T u₀ w =
    (IsClassicalReg w (reparamHorizon α β T) ∧ HasThreeBC w (reparamHorizon α β T) ∧
      (∀ x ∈ Icc 0 1, w x 0 = u₀ x) ∧
      ∀ x ∈ Ioo 0 1, ∀ s ∈ Ioo 0 (reparamHorizon α β T),
        Complex.I * dt w x s + Complex.I * (χ : ℂ) * dxxx w x s +
          (reparamGamma α β γ T s : ℂ) * dxx w x s +
          Complex.I * (reparamL α β T x s : ℂ) * dx w x s -
          (reparamEta α β T s : ℂ) * ((‖w x s‖ ^ 2 : ℝ) : ℂ) * w x s = 0) := by rfl

@[simp, grind =] theorem isReparamClassicalThreeBCSol_iff {u₀ : ℝ → ℂ} {w : ℝ → ℝ → ℂ} :
    IsReparamClassicalThreeBCSol α β γ χ T u₀ w ↔
      IsClassicalReg w (reparamHorizon α β T) ∧ HasThreeBC w (reparamHorizon α β T) ∧
        (∀ x ∈ Icc 0 1, w x 0 = u₀ x) ∧
        ∀ x ∈ Ioo 0 1, ∀ s ∈ Ioo 0 (reparamHorizon α β T),
          Complex.I * dt w x s + Complex.I * (χ : ℂ) * dxxx w x s +
            (reparamGamma α β γ T s : ℂ) * dxx w x s +
            Complex.I * (reparamL α β T x s : ℂ) * dx w x s -
            (reparamEta α β T s : ℂ) * ((‖w x s‖ ^ 2 : ℝ) : ℂ) * w x s = 0 := by rfl

theorem isClassicalCylThreeBCSol_of_reparam (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {u₀ : ℝ → ℂ} {w : ℝ → ℝ → ℂ}
    (hsol : IsReparamClassicalThreeBCSol α β γ χ T u₀ w) :
    IsClassicalCylThreeBCSol α β γ χ T u₀ (fun x t ↦ w x (reparamTime α β t)) := by
  obtain ⟨hreg, hbc, hic, hpde⟩ := hsol
  obtain ⟨hw0, hw1, hw2, hw3, hwt, hwx_d, hwt_d⟩ := isClassicalReg_iff.1 hreg
  let σ := reparamTime α β; let S := reparamHorizon α β T
  let u : ℝ → ℝ → ℂ := fun x t ↦ w x (σ t)
  have hbij := bijOn_reparamTime_Icc hT.le hw hα hβ
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, σ p.2)) (Icc 0 1 ×ˢ Icc 0 T) (Icc 0 1 ×ˢ Icc 0 S) :=
    fun _ hp ↦ ⟨hp.1, hbij.mapsTo hp.2⟩
  have hcm : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, σ p.2)) (Icc 0 1 ×ˢ Icc 0 T) :=
    continuousOn_fst.prodMk
      ((contDiffOn_reparamTime hw hα hβ T).continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hdt_hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun τ ↦ u x τ) ((coeffB α β t : ℂ) * dt w x (σ t)) t := fun x hx t ht ↦
    ((hwt_d x hx (σ t) (hbij.mapsTo ht)).scomp t
      (hasDerivAt_reparamTime hw hα hβ ht.1)).congr_deriv (by simp [Complex.real_smul])
  have hBcont : ContinuousOn (fun p : ℝ × ℝ ↦ (coeffB α β p.2 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_coeffB (s := Icc 0 T) hα.continuous.continuousOn hβ.continuous.continuousOn
        fun τ hτ ↦ hw.sub_ne_zero hτ.1).comp continuousOn_snd fun _ hp ↦ hp.2)
  have hdx_u : dx u = fun x t ↦ dx w x (σ t) := by ext x t; simp [dx_apply, u]
  have hdxx_u : dxx u = fun x t ↦ dxx w x (σ t) := by ext x t; simp [dxx_apply, u]
  have hdxxx_u : dxxx u = fun x t ↦ dxxx w x (σ t) := by ext x t; simp [dxxx_apply, u]
  have hu_reg : IsClassicalReg u T := isClassicalReg_iff.2
    ⟨hw0.comp hcm hmap, hdx_u ▸ hw1.comp hcm hmap, hdxx_u ▸ hw2.comp hcm hmap,
      hdxxx_u ▸ hw3.comp hcm hmap,
      (hBcont.mul (hwt.comp hcm hmap)).congr
        fun p hp ↦ by
          have hd := (hdt_hd p.1 hp.1 p.2 hp.2).deriv
          rw [← dt_apply] at hd
          exact hd,
      fun t ht x ↦ by
        rw [hdx_u, hdxx_u, hdxxx_u]; exact hwx_d (σ t) (hbij.mapsTo ht) x,
      fun x hx t ht ↦ by have hd := hdt_hd x hx t ht; rwa [dt_apply, hd.deriv]⟩
  refine isClassicalCylThreeBCSol_iff.2 ⟨hu_reg, fun x hx t ht ↦ ?_,
    fun x hx ↦ by rw [reparamTime_zero, hic x hx],
    hasThreeBC_iff.2 fun t ht ↦ by
      rw [hdx_u]; exact hasThreeBC_iff.1 hbc (σ t) (hbij.mapsTo ht)⟩
  have htIcc := Ioo_subset_Icc_self ht; have hxIcc := Ioo_subset_Icc_self hx
  have hm := strictMonoOn_reparamTime hw hα hβ T
  have hsIoo : σ t ∈ Ioo 0 S :=
    ⟨by rw [← reparamTime_zero α β]; exact hm (left_mem_Icc.2 hT.le) htIcc ht.1,
      hm htIcc (right_mem_Icc.2 hT.le) ht.2⟩
  have hinv : invReparamTime α β T (σ t) = t := invReparamTime_reparamTime hT.le hw hα hβ htIcc
  have hdt_eq : dt u x t = (coeffB α β t : ℂ) * dt w x (σ t) := by
    rw [dt_apply, (hdt_hd x hxIcc t htIcc).deriv]
  have hne : ((β t - α t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw.sub_ne_zero htIcc.1)
  have hB_pow : ((coeffB α β t : ℝ) : ℂ) = ((β t - α t : ℝ) : ℂ)⁻¹ ^ 3 := by
    rw [coeffB_apply, widthInv_apply]; push_cast; rfl
  have hC_pow : ((coeffC α β t : ℝ) : ℂ) = ((β t - α t : ℝ) : ℂ)⁻¹ ^ 2 := by
    rw [coeffC_apply, widthInv_apply]; push_cast; rfl
  have hp := congrArg ((coeffB α β t : ℂ) * ·) (hpde x hx (σ t) hsIoo)
  simp only [reparamGamma_apply, reparamL_apply, reparamEta_apply, hinv, mul_zero] at hp
  rw [hnlsOp_apply, hdt_eq, hdx_u, hdxx_u, hdxxx_u, coeffI_apply, hB_pow, hC_pow]
  rw [hB_pow] at hp
  have hcalc : Complex.I * (((β t - α t : ℝ) : ℂ)⁻¹ ^ 3 * dt w x (σ t)) +
      Complex.I * (χ : ℂ) * ((β t - α t : ℝ) : ℂ)⁻¹ ^ 3 * dxxx w x (σ t) +
      (γ : ℂ) * ((β t - α t : ℝ) : ℂ)⁻¹ ^ 2 * dxx w x (σ t) +
      Complex.I * (coeffL α β x t : ℂ) * dx w x (σ t) -
      ((‖w x (σ t)‖ ^ 2 : ℝ) : ℂ) * w x (σ t) =
      ((β t - α t : ℝ) : ℂ)⁻¹ ^ 3 *
        (Complex.I * dt w x (σ t) + Complex.I * (χ : ℂ) * dxxx w x (σ t) +
          ((γ * (β t - α t) : ℝ) : ℂ) * dxx w x (σ t) +
          Complex.I * (((β t - α t) ^ 3 * coeffL α β x t : ℝ) : ℂ) * dx w x (σ t) -
          (((β t - α t) ^ 3 : ℝ) : ℂ) * ((‖w x (σ t)‖ ^ 2 : ℝ) : ℂ) * w x (σ t)) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [hne]
  rw [hcalc, hp]

end TimeReparam
end Papers.arxiv_2406_18793
