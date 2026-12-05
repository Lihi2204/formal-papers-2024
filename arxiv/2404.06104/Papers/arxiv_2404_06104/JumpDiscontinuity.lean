module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.MonotoneNonSmooth

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Jump-Discontinuous Activation Functions

This module formalizes Section 5.5 (`sec:jump`) of Alessandro Benfenati and Alessio Marta, "A
singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
Layers and Random Walks on $n$-dimensional Classes" (`arXiv:2404.06104`).

## Main declarations

- `heaviside`, `heavisideExMap`, `heavisideExRegion`, `isOpen_heavisideExRegion`,
  `contDiffOn_heavisideExMap`, `heavisideExOpens`, `heavisideExPullback`,
  `fderiv_heavisideExMap_eq_zero`, `heavisideExPullback_toMatrix_eq_zero`.
- `jumpAct`, `jumpAct_of_lt`, `jumpAct_of_mem_Icc`, `jumpAct_of_gt`, `monotone_jumpAct`,
  `jumpAct_layer_fiber_classification`, `not_null_between_jumpAct_const_regions`.
- `antitone_jumpAct`, `jumpAct_layer_fiber_classification_anti`,
  `not_null_between_jumpAct_const_regions_anti`,
  `eq_of_isAdmissibleNullCurveOn_jumpAct_avoiding_jumps`.
- `jumpRowFun`, `jumpLayerNonDiffLocus`, `isClosed_jumpLayerNonDiffLocus`,
  `volume_jumpLayerNonDiffLocus`, `contDiffOn_layerMap_jumpAct_compl`,
  `jumpActLayer_partition_and_jump`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal Pointwise

noncomputable section

/-! ### Jump-discontinuous activation functions (`sec:jump`) -/

section JumpDiscontinuity

/-- Heaviside step activation `heaviside x = 1` if `0 ≤ x` else `0`. -/
def heaviside (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- Single-neuron Heaviside layer `heaviside ∘ reluExLinear` on `ℝ^3`. -/
def heavisideExMap (x : EuclideanSpace ℝ (Fin 3)) : ℝ := heaviside (reluExLinear x)

/-- Open domain `{x ∈ ℝ^3 | reluExLinear x ≠ 0}` on which `heavisideExMap` is locally constant. -/
def heavisideExRegion : Set (EuclideanSpace ℝ (Fin 3)) := {x | reluExLinear x ≠ 0}

lemma isOpen_heavisideExRegion : IsOpen heavisideExRegion :=
  (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage
    reluExLinear.toContinuousLinearMap.continuous

lemma contDiffOn_heavisideExMap : ContDiffOn ℝ (⊤ + 1) heavisideExMap heavisideExRegion := by
  intro y hy
  rcases lt_or_gt_of_ne hy with hn | hp
  · have hnhds : heavisideExMap =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_reluExNegRegion.mem_nhds hn] with z hz
      exact ite_eq_right_iff.mpr fun h ↦ absurd hz (not_lt.2 h)
    exact contDiffAt_const.contDiffWithinAt.congr_of_eventuallyEq (nhdsWithin_le_nhds hnhds)
      (ite_eq_right_iff.mpr fun h ↦ absurd hn (not_lt.2 h))
  · have hnhds : heavisideExMap =ᶠ[𝓝 y] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [isOpen_reluExPosRegion.mem_nhds hp] with z hz
      exact ite_eq_left_iff.mpr fun h ↦ absurd hz.le h
    exact contDiffAt_const.contDiffWithinAt.congr_of_eventuallyEq (nhdsWithin_le_nhds hnhds)
      (ite_eq_left_iff.mpr fun h ↦ absurd hp.le h)

/-- Open domain `{x ∈ ℝ^3 | reluExLinear x ≠ 0}` as an `Opens` subset. -/
def heavisideExOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨heavisideExRegion, isOpen_heavisideExRegion⟩

/-- Pullback metric of `heavisideExMap` on `{reluExLinear x ≠ 0}`. -/
def heavisideExPullback :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ heavisideExOpens :=
  pullbackFromAmbient heavisideExOpens heavisideExMap
    (show ContDiffOn ℝ (⊤ + 1) heavisideExMap heavisideExOpens from contDiffOn_heavisideExMap)
    (ofEuclidean ℝ ⊤)

/-- Away from `{reluExLinear x = 0}`, the Fréchet derivative of `heavisideExMap` vanishes. -/
lemma fderiv_heavisideExMap_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : reluExLinear x ≠ 0) :
    fderiv ℝ heavisideExMap x = 0 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hnhds : heavisideExMap =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_reluExNegRegion.mem_nhds hneg] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.2 h)
    rw [hnhds.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  · have hnhds : heavisideExMap =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [isOpen_reluExPosRegion.mem_nhds hpos] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
    rw [hnhds.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)

/-- Pullback metric of `heavisideExMap` vanishes off `{A x = 0}` yet separates `±e₀`. -/
theorem heavisideExPullback_toMatrix_eq_zero
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ heavisideExRegion) :
    toMatrix heavisideExPullback ⟨x, hx⟩ = 0 ∧
      heavisideExMap (EuclideanSpace.single 0 1) ≠
        heavisideExMap (EuclideanSpace.single 0 (-1)) := by
  let p : heavisideExOpens := ⟨x, hx⟩
  change toMatrix heavisideExPullback p = 0 ∧ _
  refine ⟨?_, by simp [heavisideExMap, heaviside]⟩
  ext i j
  rw [heavisideExPullback, toMatrix_apply, pullbackFromAmbient_ofEuclidean_form]
  change inner ℝ (fderiv ℝ heavisideExMap x _) (fderiv ℝ heavisideExMap x _) = 0
  rw [fderiv_heavisideExMap_eq_zero hx]
  simp

/-- Repaired three-piece jump-discontinuous activation (`sec:jump`): constant `α` on `(-∞, a)`,
`h₁` on `[a, b]`, and constant `β` on `(b, ∞)`. -/
def jumpAct (α β a b : ℝ) (h₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then α else if x ≤ b then h₁ x else β

lemma jumpAct_of_lt {α β a b : ℝ} {h₁ : ℝ → ℝ} {x : ℝ} (hx : x < a) :
    jumpAct α β a b h₁ x = α := ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma jumpAct_of_mem_Icc {α β a b : ℝ} {h₁ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc a b) :
    jumpAct α β a b h₁ x = h₁ x := by
  simp only [jumpAct, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hx.1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]

lemma jumpAct_of_gt {α β a b : ℝ} {h₁ : ℝ → ℝ} (hab : a ≤ b) {x : ℝ} (hx : b < x) :
    jumpAct α β a b h₁ x = β := by
  simp only [jumpAct, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 (hab.trans hx.le))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hx))]

/-- Monotonicity of `jumpAct α β a b h₁` and strict separation `α < β`. -/
theorem monotone_jumpAct {α β a b : ℝ} {h₁ : ℝ → ℝ} (hab : a < b) (hα : α ≤ h₁ a) (hβ : h₁ b ≤ β)
    (hh : StrictMonoOn h₁ (Icc a b)) :
    Monotone (jumpAct α β a b h₁) ∧ α < β := by
  have hlt : h₁ a < h₁ b := hh (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  refine ⟨fun x y hxy ↦ ?_, lt_of_le_of_lt hα (lt_of_lt_of_le hlt hβ)⟩
  rcases lt_or_ge x a with hxa | hax
  · rw [jumpAct_of_lt hxa]; rcases lt_or_ge y a with hya | hay
    · rw [jumpAct_of_lt hya]
    · rcases le_or_gt y b with hyb | hby
      · rw [jumpAct_of_mem_Icc ⟨hay, hyb⟩]
        exact hα.trans (hh.monotoneOn (left_mem_Icc.2 hab.le) ⟨hay, hyb⟩ hay)
      · rw [jumpAct_of_gt hab.le hby]; exact hα.trans (hlt.le.trans hβ)
  · rcases le_or_gt x b with hxb | hbx
    · rw [jumpAct_of_mem_Icc ⟨hax, hxb⟩]; rcases le_or_gt y b with hyb | hby
      · rw [jumpAct_of_mem_Icc ⟨hax.trans hxy, hyb⟩]
        exact hh.monotoneOn ⟨hax, hxb⟩ ⟨hax.trans hxy, hyb⟩ hxy
      · rw [jumpAct_of_gt hab.le hby]
        exact (hh.monotoneOn ⟨hax, hxb⟩ (right_mem_Icc.2 hab.le) hxb).trans hβ
    · rw [jumpAct_of_gt hab.le hbx, jumpAct_of_gt hab.le (hbx.trans_le hxy)]

/-- Exact fiber classification for `jumpAct α β a b h₁ ∘ A` with `A ≠ 0`. -/
theorem jumpAct_layer_fiber_classification {n : ℕ} {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
    (hA : A ≠ 0) {α β a b : ℝ} {h₁ : ℝ → ℝ} (hab : a < b) (hα : α ≤ h₁ a) (hβ : h₁ b ≤ β)
    (hh : StrictMonoOn h₁ (Icc a b)) (p : EuclideanSpace ℝ (Fin n)) :
    ((jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p} = {q | q - p ∈ LinearMap.ker A} ∧
      Module.finrank ℝ (LinearMap.ker A) = n - 1) ∨
      (∃ q ∈ (jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p},
        ∃ r > 0, Metric.ball q r ⊆ (jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p}) := by
  have ball_of_half : ∀ c d : ℝ, (d < 0 ∧ ∀ q, A q < c →
      jumpAct α β a b h₁ (A q) = jumpAct α β a b h₁ (A p)) ∨
      (0 < d ∧ ∀ q, c < A q → jumpAct α β a b h₁ (A q) = jumpAct α β a b h₁ (A p)) →
      ∃ q ∈ (jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p},
        ∃ r > 0, Metric.ball q r ⊆ (jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p} := by
    intro c d hcd
    obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by by_contra h; push Not at h; exact hA (LinearMap.ext h)
    let q : EuclideanSpace ℝ (Fin n) := ((c + d) / A v) • v
    have hAq : A q = c + d := by simp [q, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    rcases hcd with ⟨hd, hf⟩ | ⟨hd, hf⟩
    · have hq_lt : q ∈ {x | A x < c} := by simp only [Set.mem_ofPred_eq, hAq]; linarith
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
        (isOpen_lt A.toContinuousLinearMap.continuous continuous_const) q hq_lt
      exact ⟨q, hf q hq_lt, r, hr, fun x hx ↦ hf x (hb hx)⟩
    · have hq_gt : q ∈ {x | c < A x} := by simp only [Set.mem_ofPred_eq, hAq]; linarith
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
        (isOpen_lt continuous_const A.toContinuousLinearMap.continuous) q hq_gt
      exact ⟨q, hf q hq_gt, r, hr, fun x hx ↦ hf x (hb hx)⟩
  rcases lt_or_ge (A p) a with hpa | hap
  · exact Or.inr (ball_of_half a (-1) (Or.inl ⟨by norm_num, fun q hq ↦ by
      rw [jumpAct_of_lt hq, jumpAct_of_lt hpa]⟩))
  · rcases le_or_gt (A p) b with hpb | hbp
    · by_cases ha_eq : A p = a ∧ α = h₁ a
      · exact Or.inr (ball_of_half a (-1) (Or.inl ⟨by norm_num, fun q hq ↦ by
          rw [jumpAct_of_lt hq, jumpAct_of_mem_Icc ⟨hap, hpb⟩, ha_eq.1, ha_eq.2]⟩))
      · by_cases hb_eq : A p = b ∧ h₁ b = β
        · exact Or.inr (ball_of_half b 1 (Or.inr ⟨by norm_num, fun q hq ↦ by
            rw [jumpAct_of_gt hab.le hq, jumpAct_of_mem_Icc ⟨hap, hpb⟩, hb_eq.1, hb_eq.2]⟩))
        · left; refine ⟨?_, finrank_ker_eq_sub_one hA⟩; ext q
          simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, Set.mem_ofPred_eq,
            LinearMap.mem_ker, map_sub]
          refine ⟨fun hq ↦ ?_, fun hsub ↦ by rw [sub_eq_zero.1 hsub]⟩
          rw [jumpAct_of_mem_Icc ⟨hap, hpb⟩] at hq
          rcases lt_or_ge (A q) a with hqa | haq
          · rw [jumpAct_of_lt hqa] at hq
            rcases eq_or_lt_of_le hap with hpa' | hpa'
            · rw [← hpa'] at hq; exact absurd ⟨hpa'.symm, hq⟩ ha_eq
            · have := hh (left_mem_Icc.2 hab.le) ⟨hap, hpb⟩ hpa'; linarith
          · rcases le_or_gt (A q) b with hqb | hbq
            · rw [jumpAct_of_mem_Icc ⟨haq, hqb⟩] at hq
              exact sub_eq_zero.2 (hh.injOn ⟨haq, hqb⟩ ⟨hap, hpb⟩ hq)
            · rw [jumpAct_of_gt hab.le hbq] at hq
              rcases eq_or_lt_of_le hpb with hpb' | hpb'
              · rw [hpb'] at hq; exact absurd ⟨hpb', hq.symm⟩ hb_eq
              · have := hh ⟨hap, hpb⟩ (right_mem_Icc.2 hab.le) hpb'; linarith
    · exact Or.inr (ball_of_half b 1 (Or.inr ⟨by norm_num, fun q hq ↦ by
        rw [jumpAct_of_gt hab.le hq, jumpAct_of_gt hab.le hbp]⟩))

/-- Points in the lower (`A p < a`) and upper (`b < A q`) constant regions of `jumpAct` have
distinct values and cannot be connected by any admissible piecewise `C^1` null curve across
`(a, b)`. -/
theorem not_null_between_jumpAct_const_regions {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {α β a b : ℝ} {h₁ : ℝ → ℝ} (hab : a < b) (hα : α ≤ h₁ a) (hβ : h₁ b ≤ β)
    (hh_diff : DifferentiableOn ℝ h₁ (Ioo a b)) (hh_mono : StrictMonoOn h₁ (Icc a b)) :
    (∀ p q, A p < a → b < A q → jumpAct α β a b h₁ (A p) ≠ jumpAct α β a b h₁ (A q)) ∧
      ¬ ∃ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (u₀ u₁ : ℝ), u₀ < u₁ ∧ ContinuousOn γ (Icc u₀ u₁) ∧
        (∃ (k : ℕ) (τ : Fin (k + 2) → ℝ), τ 0 = u₀ ∧ τ (Fin.last (k + 1)) = u₁ ∧
          (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧
          ∀ i : Fin (k + 1),
            ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ
              (Icc (τ i.castSucc) (τ i.succ)) ∧
            ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
              A (γ s) ∈ Ioo a b → deriv h₁ (A (γ s)) * deriv (A ∘ γ) s = 0) ∧
        A (γ u₀) ≤ a ∧ b ≤ A (γ u₁) := by
  refine ⟨fun p q hp hq ↦ ?_, ?_⟩
  · rw [jumpAct_of_lt hp, jumpAct_of_gt hab.le hq]
    exact (monotone_jumpAct hab hα hβ hh_mono).2.ne
  · rintro ⟨γ, u₀, u₁, hu, hγ_cont, ⟨k, τ, hτ0, hτlast, _, hpieces⟩, ha0, hb1⟩
    let m : ℝ := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hψ_cont : ContinuousOn (A ∘ γ) (Icc u₀ u₁) :=
      A.toContinuousLinearMap.continuous.comp_continuousOn hγ_cont
    obtain ⟨s₁, hs₁, hs₁eq⟩ := intermediate_value_Icc hu.le hψ_cont
      ⟨ha0.trans hm.1.le, hm.2.le.trans hb1⟩
    have hψ_diff : ∀ i : Fin (k + 1), DifferentiableOn ℝ (A ∘ γ) (Ioo (τ i.castSucc) (τ i.succ)) :=
      fun i s hs ↦ (A.toContinuousLinearMap.differentiableAt.comp s
        (((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
          (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero)).differentiableWithinAt
    have hconst := piecewise_const_on_open_value hψ_cont hτ0 hτlast hψ_diff
      isOpen_Ioo (hh_mono.mono Ioo_subset_Icc_self).injOn hh_diff
      (fun i s hs hsa ↦ (hpieces i).2 s hs hsa) hm ⟨s₁, hs₁, hs₁eq⟩
    have heq : A (γ u₀) = m := hconst u₀ (left_mem_Icc.2 hu.le)
    dsimp [m] at heq; linarith

private lemma jumpAct_neg_eq (α β a b : ℝ) (h₁ : ℝ → ℝ) (x : ℝ) :
    jumpAct (-α) (-β) a b (-h₁) x = -jumpAct α β a b h₁ x := by
  simp only [jumpAct, Pi.neg_apply]
  split_ifs <;> rfl

/-- Decreasing/antitone counterpart of `monotone_jumpAct` (`manuscript.tex:956`): when
`α ≥ h₁ a > h₁ b ≥ β` with `h₁` strictly antitone on `[a, b]`, `jumpAct α β a b h₁` is antitone
and `β < α`. -/
theorem antitone_jumpAct {α β a b : ℝ} {h₁ : ℝ → ℝ} (hab : a < b) (hα : h₁ a ≤ α) (hβ : β ≤ h₁ b)
    (hh : StrictAntiOn h₁ (Icc a b)) :
    Antitone (jumpAct α β a b h₁) ∧ β < α := by
  have hα' : -α ≤ (-h₁) a := neg_le_neg hα
  have hβ' : (-h₁) b ≤ -β := neg_le_neg hβ
  have hh' : StrictMonoOn (-h₁) (Icc a b) := fun x hx y hy hxy ↦ neg_lt_neg (hh hx hy hxy)
  obtain ⟨hm, hlt⟩ := monotone_jumpAct hab hα' hβ' hh'
  refine ⟨fun x y hxy ↦ ?_, neg_lt_neg_iff.1 hlt⟩
  have h1 := hm hxy
  rw [jumpAct_neg_eq, jumpAct_neg_eq] at h1
  linarith

/-- Decreasing/antitone counterpart of `jumpAct_layer_fiber_classification`
(`manuscript.tex:956`). -/
theorem jumpAct_layer_fiber_classification_anti {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ} (hA : A ≠ 0) {α β a b : ℝ} {h₁ : ℝ → ℝ}
    (hab : a < b) (hα : h₁ a ≤ α) (hβ : β ≤ h₁ b) (hh : StrictAntiOn h₁ (Icc a b))
    (p : EuclideanSpace ℝ (Fin n)) :
    ((jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p} =
        {q | q - p ∈ LinearMap.ker A} ∧
      Module.finrank ℝ (LinearMap.ker A) = n - 1) ∨
      (∃ q ∈ (jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p},
        ∃ r > 0, Metric.ball q r ⊆
          (jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p}) := by
  have hpre : (jumpAct α β a b h₁ ∘ A) ⁻¹' {(jumpAct α β a b h₁ ∘ A) p} =
      (jumpAct (-α) (-β) a b (-h₁) ∘ A) ⁻¹'
        {(jumpAct (-α) (-β) a b (-h₁) ∘ A) p} := by
    ext q
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, jumpAct_neg_eq, neg_inj]
  rw [hpre]
  have hα' : -α ≤ (-h₁) a := neg_le_neg hα
  have hβ' : (-h₁) b ≤ -β := neg_le_neg hβ
  have hh' : StrictMonoOn (-h₁) (Icc a b) := fun x hx y hy hxy ↦ neg_lt_neg (hh hx hy hxy)
  exact jumpAct_layer_fiber_classification hA hab hα' hβ' hh' p

/-- Decreasing/antitone counterpart of `not_null_between_jumpAct_const_regions`
(`manuscript.tex:956`). -/
theorem not_null_between_jumpAct_const_regions_anti {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {α β a b : ℝ} {h₁ : ℝ → ℝ}
    (hab : a < b) (hα : h₁ a ≤ α) (hβ : β ≤ h₁ b)
    (hh_diff : DifferentiableOn ℝ h₁ (Ioo a b)) (hh_mono : StrictAntiOn h₁ (Icc a b)) :
    (∀ p q, A p < a → b < A q → jumpAct α β a b h₁ (A p) ≠ jumpAct α β a b h₁ (A q)) ∧
      ¬ ∃ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (u₀ u₁ : ℝ), u₀ < u₁ ∧
        ContinuousOn γ (Icc u₀ u₁) ∧
        (∃ (k : ℕ) (τ : Fin (k + 2) → ℝ), τ 0 = u₀ ∧ τ (Fin.last (k + 1)) = u₁ ∧
          (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧
          ∀ i : Fin (k + 1),
            ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ
              (Icc (τ i.castSucc) (τ i.succ)) ∧
            ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
              A (γ s) ∈ Ioo a b → deriv h₁ (A (γ s)) * deriv (A ∘ γ) s = 0) ∧
        A (γ u₀) ≤ a ∧ b ≤ A (γ u₁) := by
  have hα' : -α ≤ (-h₁) a := neg_le_neg hα
  have hβ' : (-h₁) b ≤ -β := neg_le_neg hβ
  have hh_diff' : DifferentiableOn ℝ (-h₁) (Ioo a b) := hh_diff.neg
  have hh_mono' : StrictMonoOn (-h₁) (Icc a b) :=
    fun x hx y hy hxy ↦ neg_lt_neg (hh_mono hx hy hxy)
  obtain ⟨hsep, hno⟩ := not_null_between_jumpAct_const_regions A hab hα' hβ' hh_diff' hh_mono'
  refine ⟨fun p q hp hq heq ↦ hsep p q hp hq ?_, ?_⟩
  · rw [jumpAct_neg_eq, jumpAct_neg_eq, heq]
  · rintro ⟨γ, u₀, u₁, hu, hγ_cont, ⟨k, τ, hτ0, hτlast, hτstrict, hpieces⟩, ha0, hb1⟩
    refine hno ⟨γ, u₀, u₁, hu, hγ_cont, ⟨k, τ, hτ0, hτlast, hτstrict, fun i ↦
      ⟨(hpieces i).1, fun s hs hsa ↦ ?_⟩⟩, ha0, hb1⟩
    have hneg_deriv : deriv (-h₁) (A (γ s)) = -deriv h₁ (A (γ s)) := deriv.neg
    rw [hneg_deriv, neg_mul, neg_eq_zero]
    exact (hpieces i).2 s hs hsa

/-- Any admissible null curve for `jumpAct α β a b h₁ ∘ A` on `[u₀, u₁]` that avoids the jump
hyperplanes `{A x = a}` and `{A x = b}` keeps `jumpAct α β a b h₁ (A (γ s))` constant on
`[u₀, u₁]`. -/
theorem eq_of_isAdmissibleNullCurveOn_jumpAct_avoiding_jumps {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {α β a b : ℝ} {h₁ : ℝ → ℝ} (hab : a < b)
    (hh_diff : DifferentiableOn ℝ h₁ (Ioo a b))
    (_hh_mono : StrictMonoOn h₁ (Ioo a b) ∨ StrictAntiOn h₁ (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, deriv h₁ x ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ}
    (hγ : IsAdmissibleNullCurveOn A (jumpAct α β a b h₁) γ u₀ u₁)
    (havoid : ∀ s ∈ Icc u₀ u₁, A (γ s) ≠ a ∧ A (γ s) ≠ b) :
    ∀ s ∈ Icc u₀ u₁, jumpAct α β a b h₁ (A (γ s)) = jumpAct α β a b h₁ (A (γ u₀)) := by
  rcases hγ with ⟨hγ_pc, k, τ, hτ0, hτlast, _, hpieces⟩
  have hu : u₀ < u₁ := hγ_pc.lt
  have hψ_cont : ContinuousOn (A ∘ γ) (Icc u₀ u₁) :=
    A.toContinuousLinearMap.continuous.comp_continuousOn hγ_pc.continuousOn
  have hu₀_mem : u₀ ∈ Icc u₀ u₁ := left_mem_Icc.2 hu.le
  obtain ⟨hu₀_a, hu₀_b⟩ := havoid u₀ hu₀_mem
  rcases lt_or_gt_of_ne hu₀_a with hlt_a | hgt_a
  · have hall_lt : ∀ s ∈ Icc u₀ u₁, A (γ s) < a := fun s hs ↦ by_contra fun hnot ↦ by
      push Not at hnot
      obtain ⟨s₁, hs₁, hs₁eq⟩ := intermediate_value_Icc hs.1
        (hψ_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hlt_a.le, hnot⟩
      exact (havoid s₁ (Icc_subset_Icc_right hs.2 hs₁)).1 hs₁eq
    intro s hs
    rw [jumpAct_of_lt (hall_lt s hs), jumpAct_of_lt hlt_a]
  · rcases lt_or_gt_of_ne hu₀_b with hlt_b | hgt_b
    · have hall_oo : ∀ s ∈ Icc u₀ u₁, A (γ s) ∈ Ioo a b := fun s hs ↦ by
        refine ⟨by_contra fun hnot ↦ ?_, by_contra fun hnot ↦ ?_⟩
        · push Not at hnot
          obtain ⟨s₁, hs₁, hs₁eq⟩ := intermediate_value_Icc' hs.1
            (hψ_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hnot, hgt_a.le⟩
          exact (havoid s₁ (Icc_subset_Icc_right hs.2 hs₁)).1 hs₁eq
        · push Not at hnot
          obtain ⟨s₁, hs₁, hs₁eq⟩ := intermediate_value_Icc hs.1
            (hψ_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hlt_b.le, hnot⟩
          exact (havoid s₁ (Icc_subset_Icc_right hs.2 hs₁)).2 hs₁eq
      have hψ_diff : ∀ i : Fin (k + 1),
          DifferentiableOn ℝ (A ∘ γ) (Ioo (τ i.castSucc) (τ i.succ)) := fun i s hs ↦
        (A.toContinuousLinearMap.differentiableAt.comp s
          (((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
            (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero)).differentiableWithinAt
      have hconst := piecewise_const_on_open_value hψ_cont hτ0 hτlast hψ_diff
        isOpen_Ioo (Set.injOn_id _) differentiableOn_id
        (fun i s hs hsa ↦ by
          have hnhds : jumpAct α β a b h₁ =ᶠ[𝓝 (A (γ s))] h₁ := by
            filter_upwards [isOpen_Ioo.mem_nhds hsa] with y hy
            exact jumpAct_of_mem_Icc (Ioo_subset_Icc_self hy)
          have hσs : DifferentiableAt ℝ (jumpAct α β a b h₁) (A (γ s)) :=
            (hh_diff.differentiableAt (isOpen_Ioo.mem_nhds hsa)).congr_of_eventuallyEq hnhds
          have hγs := ((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
            (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
          have h0 := (hpieces i).2 s hs hσs
          rw [deriv_comp_eq_mul_deriv A hγs hσs, hnhds.deriv_eq] at h0
          rw [deriv_id, one_mul]
          exact (mul_eq_zero.1 h0).resolve_left (hderiv (A (γ s)) hsa))
        ⟨hgt_a, hlt_b⟩ ⟨u₀, hu₀_mem, rfl⟩
      intro s hs
      have hA_eq : A (γ s) = A (γ u₀) := hconst s hs
      rw [hA_eq]
    · have hall_gt : ∀ s ∈ Icc u₀ u₁, b < A (γ s) := fun s hs ↦ by_contra fun hnot ↦ by
        push Not at hnot
        obtain ⟨s₁, hs₁, hs₁eq⟩ := intermediate_value_Icc' hs.1
          (hψ_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hnot, hgt_b.le⟩
        exact (havoid s₁ (Icc_subset_Icc_right hs.2 hs₁)).2 hs₁eq
      intro s hs
      rw [jumpAct_of_gt hab.le (hall_gt s hs), jumpAct_of_gt hab.le hgt_b]

/-- Row functional `x ↦ ∑ i, L.weight j i * x i` for row `j` of an `AffineLayer m n`. -/
def jumpRowFun {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin m, L.weight j i * x i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]

private lemma jumpRowFun_ne_zero_of_weight_ne {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {j : Fin n} (hj : ∃ i, L.weight j i ≠ 0) :
    jumpRowFun L j ≠ 0 := by
  obtain ⟨i, hi⟩ := hj
  intro h0
  have h1 := LinearMap.congr_fun h0 (EuclideanSpace.single i 1)
  simp [jumpRowFun, PiLp.single_apply, hi] at h1

private lemma jumpAct_add_eq (α β a b c : ℝ) (h₁ : ℝ → ℝ) :
    (fun t : ℝ ↦ jumpAct α β a b h₁ (t + c)) =
      jumpAct α β (a - c) (b - c) (fun t ↦ h₁ (t + c)) := by
  ext t
  simp only [jumpAct]
  by_cases hta : t + c < a
  · have hta' : t < a - c := by linarith
    simp [hta, hta']
  · have hta' : ¬ t < a - c := by linarith
    by_cases htb : t + c ≤ b
    · have htb' : t ≤ b - c := by linarith
      simp [hta, hta', htb, htb']
    · have htb' : ¬ t ≤ b - c := by linarith
      simp [hta, hta', htb, htb']

/-- Locus of jump hyperplanes `{x ∈ ℝ^m | L.eval x j = a}` and `{x ∈ ℝ^m | L.eval x j = b}` for
rows `j` of `L` with nonzero weight vector. -/
def jumpLayerNonDiffLocus {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  ⋃ j ∈ {j : Fin n | ∃ i, L.weight j i ≠ 0},
    ({x | L.eval x.ofLp j = a} ∪ {x | L.eval x.ofLp j = b})

/-- The jump hyperplane locus `jumpLayerNonDiffLocus L a b` is closed in `ℝ^m`. -/
theorem isClosed_jumpLayerNonDiffLocus {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a b : ℝ) :
    IsClosed (jumpLayerNonDiffLocus L a b) :=
  (Set.toFinite _).isClosed_biUnion fun j _ ↦
    (isClosed_singleton.preimage
      ((jumpRowFun L j).toContinuousLinearMap.continuous.add continuous_const)).union
      (isClosed_singleton.preimage
        ((jumpRowFun L j).toContinuousLinearMap.continuous.add continuous_const))

/-- The jump hyperplane locus `jumpLayerNonDiffLocus L a b` has Lebesgue measure zero in `ℝ^m`. -/
theorem volume_jumpLayerNonDiffLocus {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a b : ℝ) :
    volume (jumpLayerNonDiffLocus L a b) = 0 := by
  refine (MeasureTheory.measure_biUnion_null_iff (Set.toFinite _).countable).2 fun j hj ↦ ?_
  have hα := jumpRowFun_ne_zero_of_weight_ne L hj
  refine MeasureTheory.measure_union_null ?_ ?_
  · have hset : {x : EuclideanSpace ℝ (Fin m) | L.eval x.ofLp j = a} =
        {x | jumpRowFun L j x + (L.bias j - a) = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      change jumpRowFun L j x + L.bias j = a ↔ jumpRowFun L j x + (L.bias j - a) = 0
      constructor <;> intro h <;> linarith
    rw [hset]
    exact volume_affineHyperplane_eq_zero hα (L.bias j - a)
  · have hset : {x : EuclideanSpace ℝ (Fin m) | L.eval x.ofLp j = b} =
        {x | jumpRowFun L j x + (L.bias j - b) = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      change jumpRowFun L j x + L.bias j = b ↔ jumpRowFun L j x + (L.bias j - b) = 0
      constructor <;> intro h <;> linarith
    rw [hset]
    exact volume_affineHyperplane_eq_zero hα (L.bias j - b)

/-- Away from the jump hyperplanes `jumpLayerNonDiffLocus L a b`, the Euclidean jump-activated
layer map is `C^1`. -/
theorem contDiffOn_layerMap_jumpAct_compl {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {α β a b : ℝ} {h₁ : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h₁ (Ioo a b)) :
    ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        WithLp.toLp 2 (NeuralNetwork.multidimAct (jumpAct α β a b h₁) (L.eval x.ofLp)))
      (jumpLayerNonDiffLocus L a b)ᶜ := by
  intro x hx
  have hpi : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin m) ↦
      fun j : Fin n ↦ jumpAct α β a b h₁ (L.eval y.ofLp j)) x := contDiffAt_pi.2 fun j ↦ by
    have hcd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin m) ↦ L.eval y.ofLp j) :=
      (jumpRowFun L j).toContinuousLinearMap.contDiff.add contDiff_const
    by_cases hj : ∃ i, L.weight j i ≠ 0
    · have hne_a : L.eval x.ofLp j ≠ a := fun heq ↦
        hx (Set.mem_biUnion hj (Or.inl heq))
      have hne_b : L.eval x.ofLp j ≠ b := fun heq ↦
        hx (Set.mem_biUnion hj (Or.inr heq))
      rcases lt_or_gt_of_ne hne_a with hlta | hgta
      · have hnhds : (fun y : EuclideanSpace ℝ (Fin m) ↦
            jumpAct α β a b h₁ (L.eval y.ofLp j)) =ᶠ[𝓝 x] fun _ ↦ α := by
          filter_upwards [(isOpen_Iio.preimage hcd.continuous).mem_nhds hlta] with y hy
          exact jumpAct_of_lt hy
        exact contDiffAt_const.congr_of_eventuallyEq hnhds
      · rcases lt_or_gt_of_ne hne_b with hltb | hgtb
        · have hxab : L.eval x.ofLp j ∈ Ioo a b := ⟨hgta, hltb⟩
          have hnhds : (fun y : EuclideanSpace ℝ (Fin m) ↦
              jumpAct α β a b h₁ (L.eval y.ofLp j)) =ᶠ[𝓝 x]
              fun y ↦ h₁ (L.eval y.ofLp j) := by
            filter_upwards [(isOpen_Ioo.preimage hcd.continuous).mem_nhds hxab] with y hy
            exact jumpAct_of_mem_Icc (Ioo_subset_Icc_self hy)
          exact ((hh.contDiffAt (isOpen_Ioo.mem_nhds hxab)).comp x
            hcd.contDiffAt).congr_of_eventuallyEq hnhds
        · have hxab : L.eval x.ofLp j ∈ Ioi a ∩ Ioi b := ⟨hgta, hgtb⟩
          have hnhds : (fun y : EuclideanSpace ℝ (Fin m) ↦
              jumpAct α β a b h₁ (L.eval y.ofLp j)) =ᶠ[𝓝 x] fun _ ↦ β := by
            filter_upwards [((isOpen_Ioi.inter isOpen_Ioi).preimage hcd.continuous).mem_nhds
              hxab] with y hy
            simp only [jumpAct, not_lt.2 hy.1.le, not_le.2 hy.2, ↓reduceIte]
          exact contDiffAt_const.congr_of_eventuallyEq hnhds
    · push Not at hj
      have hconst : (fun y : EuclideanSpace ℝ (Fin m) ↦
          jumpAct α β a b h₁ (L.eval y.ofLp j)) =
          fun _ ↦ jumpAct α β a b h₁ (L.bias j) := by
        ext y
        simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hj]
      rw [hconst]
      exact contDiffAt_const
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
    x hpi).contDiffWithinAt

/-- Multi-dimensional jump-discontinuous layer partition, pullback metric kernel dimension bound,
and invariance of the layer output along coordinatewise admissible null curves avoiding the jump
hyperplanes (`sec:jump`). -/
theorem jumpActLayer_partition_and_jump {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {α β a b : ℝ} {h₁ : ℝ → ℝ} (hab : a < b) (_hα : α ≤ h₁ a) (_hβ : h₁ b ≤ β)
    (hh_diff : ContDiffOn ℝ 1 h₁ (Ioo a b)) (hh_mono : StrictMonoOn h₁ (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, deriv h₁ x ≠ 0)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) :
    let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct (jumpAct α β a b h₁) (L.eval x.ofLp))
    (IsClosed (jumpLayerNonDiffLocus L a b) ∧ volume (jumpLayerNonDiffLocus L a b) = 0) ∧
    (∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
      (hU_sub : (U : Set (EuclideanSpace ℝ (Fin m))) ⊆ (jumpLayerNonDiffLocus L a b)ᶜ),
      let gU : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 0 U :=
        pullbackFromAmbient U F ((contDiffOn_layerMap_jumpAct_compl L hh_diff).mono hU_sub) g
      ∀ p : U, Module.finrank ℝ (gU.nullSubspace p) ≤ m) ∧
    (∀ (γ : ℝ → EuclideanSpace ℝ (Fin m)) (u₀ u₁ : ℝ),
      (∀ s ∈ Icc u₀ u₁, ∀ j : Fin n, L.eval (γ s).ofLp j ≠ a ∧ L.eval (γ s).ofLp j ≠ b) →
      (∀ j : Fin n, IsAdmissibleNullCurveOn (jumpRowFun L j)
        (fun t ↦ jumpAct α β a b h₁ (t + L.bias j)) γ u₀ u₁) →
      ∀ s ∈ Icc u₀ u₁, F (γ s) = F (γ u₀)) := by
  dsimp only
  refine ⟨⟨isClosed_jumpLayerNonDiffLocus L a b, volume_jumpLayerNonDiffLocus L a b⟩,
    fun U hU_sub p ↦ ?_,
    fun γ u₀ u₁ havoid hγ s hs ↦ ?_⟩
  · exact (Submodule.finrank_le _).trans_eq
      ((tangentToAmbient p).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin)
  · ext j
    simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct]
    change jumpAct α β a b h₁ (jumpRowFun L j (γ s) + L.bias j) =
      jumpAct α β a b h₁ (jumpRowFun L j (γ u₀) + L.bias j)
    have hab' : a - L.bias j < b - L.bias j := sub_lt_sub_right hab (L.bias j)
    have hh_diff' :
        DifferentiableOn ℝ (fun t ↦ h₁ (t + L.bias j)) (Ioo (a - L.bias j) (b - L.bias j)) :=
      (hh_diff.differentiableOn one_ne_zero).comp
        (differentiable_id.add_const (L.bias j)).differentiableOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hh_mono' :
        StrictMonoOn (fun t ↦ h₁ (t + L.bias j)) (Ioo (a - L.bias j) (b - L.bias j)) ∨
        StrictAntiOn (fun t ↦ h₁ (t + L.bias j)) (Ioo (a - L.bias j) (b - L.bias j)) :=
      Or.inl fun x hx y hy hxy ↦
        hh_mono ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    have hderiv' :
        ∀ x ∈ Ioo (a - L.bias j) (b - L.bias j), deriv (fun t ↦ h₁ (t + L.bias j)) x ≠ 0 := by
      intro x hx
      have hxab : x + L.bias j ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hhd : HasDerivAt h₁ (deriv h₁ (x + L.bias j)) (x + L.bias j) :=
        ((hh_diff.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds hxab)).hasDerivAt
      have hhd' : HasDerivAt (fun t ↦ h₁ (t + L.bias j)) (deriv h₁ (x + L.bias j)) x :=
        hhd.comp_add_const x (L.bias j)
      rw [hhd'.deriv]
      exact hderiv (x + L.bias j) hxab
    have hγ' : IsAdmissibleNullCurveOn (jumpRowFun L j)
        (jumpAct α β (a - L.bias j) (b - L.bias j) (fun t ↦ h₁ (t + L.bias j))) γ u₀ u₁ := by
      rw [← jumpAct_add_eq]
      exact hγ j
    have havoid' : ∀ t ∈ Icc u₀ u₁,
        jumpRowFun L j (γ t) ≠ a - L.bias j ∧ jumpRowFun L j (γ t) ≠ b - L.bias j := by
      intro t ht
      obtain ⟨hta, htb⟩ := havoid t ht j
      simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct] at hta htb
      change jumpRowFun L j (γ t) + L.bias j ≠ a at hta
      change jumpRowFun L j (γ t) + L.bias j ≠ b at htb
      exact ⟨fun h ↦ hta (by linarith), fun h ↦ htb (by linarith)⟩
    have hres := eq_of_isAdmissibleNullCurveOn_jumpAct_avoiding_jumps
      (jumpRowFun L j) hab' hh_diff' hh_mono' hderiv' hγ' havoid' s hs
    simpa only [← jumpAct_add_eq] using hres

end JumpDiscontinuity

end

end Papers.arxiv_2404_06104
