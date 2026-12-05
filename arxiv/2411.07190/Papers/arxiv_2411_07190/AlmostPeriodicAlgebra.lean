module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2411_07190.Defs
public import Papers.arxiv_2411_07190.StripAlmostPeriodic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Algebra of Almost Periodic Functions on Strips and on the Real Line

Strip almost-periodicity algebra, Levin's normal-family lemmas on holomorphic strip
almost-periodic functions, and the real-line `ODE.IsBohrAlmostPeriodic` algebra and
compact-support vanishing principle from S. Yu. Favorov, *Application of Meyer's theorem on
quasicrystals to exponential polynomials and Dirichlet series* (`arXiv:2411.07190`, lines 154–173
and 277–303).

## Main declarations

* Strip algebra: `isAlmostPeriodicOnStrip_const`, `IsAlmostPeriodicOnStrip.{mono,
  isBounded_on_substrip,smul,neg,add,sub,finset_sum,mul,finset_prod,inv_of_substrip_lower_bound,
  inv}`, `DirichletSeries.logDeriv_isAlmostPeriodicOnStrip_{upper,lower}`.
* Levin lemmas: `exists_substrip_lower_bound_of_dist_zeros`,
  `exists_substrip_uniform_zero_count_bound`, `exists_substrip_order_le`.
* Real-line AP: `isBohrAlmostPeriodic_{periodic,cexp,neg,smul,add,sub,finset_sum}`,
  `isBohrAlmostPeriodic_{of_uniform_limit,tsum_of_norm_summable}`,
  `eq_zero_of_isBohrAlmostPeriodic_of_hasCompactSupport`.

## Source correspondence & errata

`main.tex` (`arXiv:2411.07190`): L154–156, L172–173 (strip algebra
and `Q'/Q`), L158–170 `\label{num}` (Levin Ch. 6 Lemmas 1–2), L277–303 `\label{c}` (real-line AP).
Source discrepancies: None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2411_07190

/-! ### 0. Strip Geometry and Bochner Almost-Period Helpers -/

private def stripSet (α β : EReal) : Set ℂ :=
  {z : ℂ | α < (z.im : EReal) ∧ (z.im : EReal) < β}

private lemma isOpen_stripSet (α β : EReal) : IsOpen (stripSet α β) := by
  have h₁ : IsOpen {z : ℂ | α < (z.im : EReal)} := by
    cases α using EReal.rec with
    | bot => simp [EReal.bot_lt_coe, isOpen_univ]
    | coe a => simpa only [EReal.coe_lt_coe_iff] using isOpen_lt continuous_const continuous_im
    | top => simp [isOpen_empty]
  have h₂ : IsOpen {z : ℂ | (z.im : EReal) < β} := by
    cases β using EReal.rec with
    | bot => simp [isOpen_empty]
    | coe b => simpa only [EReal.coe_lt_coe_iff] using isOpen_lt continuous_im continuous_const
    | top => simp [EReal.coe_lt_top, isOpen_univ]
  exact h₁.inter h₂

private lemma convex_stripSet (α β : EReal) : Convex ℝ (stripSet α β) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [stripSet, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  rw [show (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im by simp]
  have hmid (c d u v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) (h : u ≤ v) :
      u ≤ c * u + d * v ∧ c * u + d * v ≤ v := by
    have h1 := mul_le_mul_of_nonneg_left h hd; have h2 := mul_le_mul_of_nonneg_left h hc
    have hs : (c + d) * u = u ∧ (c + d) * v = v := by rw [hcd, one_mul, one_mul]; exact ⟨rfl, rfl⟩
    exact ⟨by linarith, by linarith⟩
  cases le_total z₁.im z₂.im with
  | inl h => exact ⟨lt_of_lt_of_le hz₁.1 (EReal.coe_le_coe_iff.mpr (hmid a b _ _ ha hb hab h).1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (hmid a b _ _ ha hb hab h).2) hz₂.2⟩
  | inr h =>
    have hm := hmid b a _ _ hb ha (by linarith) h
    rw [add_comm (b * z₂.im) (a * z₁.im)] at hm
    exact ⟨lt_of_lt_of_le hz₂.1 (EReal.coe_le_coe_iff.mpr hm.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hm.2) hz₁.2⟩

private lemma exists_between_ereal_real {α : EReal} {y : ℝ} (h : α < (y : EReal)) :
    ∃ α' : ℝ, α < (α' : EReal) ∧ α' < y := by
  cases α using EReal.rec with
  | bot => exact ⟨y - 1, EReal.bot_lt_coe _, sub_one_lt y⟩
  | coe a => have := EReal.coe_lt_coe_iff.mp h; exact ⟨(a + y) / 2,
      EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
  | top => exact (not_top_lt h).elim

private lemma exists_between_real_ereal {y : ℝ} {β : EReal} (h : (y : EReal) < β) :
    ∃ β' : ℝ, y < β' ∧ (β' : EReal) < β := by
  cases β using EReal.rec with
  | bot => exact (not_lt_bot h).elim
  | coe b => have := EReal.coe_lt_coe_iff.mp h; exact ⟨(y + b) / 2, by linarith,
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨y + 1, lt_add_one y, EReal.coe_lt_top _⟩

private lemma isCompact_rect {x₁ x₂ y₁ y₂ : ℝ} :
    IsCompact {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂} := by
  rw [show {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂} =
      Complex.equivRealProdCLM ⁻¹' (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) by
    ext z; simp [Complex.equivRealProdCLM_apply]; tauto]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

private lemma differentiableOn_shift {f : ℂ → ℂ} {α β : EReal}
    (hf : DifferentiableOn ℂ f (stripSet α β)) (r : ℝ) :
    DifferentiableOn ℂ (fun w ↦ f (w + (r : ℂ))) (stripSet α β) :=
  hf.comp (differentiable_id.add (differentiable_const _)).differentiableOn fun w hw ↦ by
    change α < ((w + (r : ℂ)).im : EReal) ∧ ((w + (r : ℂ)).im : EReal) < β
    simpa [stripSet] using hw

private lemma relDense_pair_common {P₁ Q₁ P₂ Q₂ : ℝ → Prop} {L₁ L₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h₁ : ∀ x : ℝ, ∃ τ ∈ Set.Icc x (x + L₁), P₁ τ)
    (h₂ : ∀ x : ℝ, ∃ τ ∈ Set.Icc x (x + L₂), P₂ τ)
    (hstep₁ : ∀ σ ρ τ : ℝ, P₁ σ → P₁ ρ → |(σ - ρ) - τ| < δ₁ → Q₁ τ)
    (hstep₂ : ∀ σ ρ τ : ℝ, P₂ σ → P₂ ρ → |(σ - ρ) - τ| < δ₂ → Q₂ τ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, ∃ τ ∈ Set.Ioo x (x + L), Q₁ τ ∧ Q₂ τ := by
  classical
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ s τ₁ τ₂ : ℝ, p = (τ₁ - s, τ₂ - s) ∧
    τ₁ ∈ Set.Icc s (s + L₁) ∧ τ₂ ∈ Set.Icc s (s + L₂) ∧ P₁ τ₁ ∧ P₂ τ₂}
  have hA_sub : A ⊆ Set.Icc 0 L₁ ×ˢ Set.Icc 0 L₂ := by
    rintro p ⟨_, τ₁, τ₂, rfl, h₁, h₂, _, _⟩
    exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩
  obtain ⟨F, hFA, hF_fin, hF_cov⟩ := totallyBounded_iff_subset.mp
    ((isCompact_Icc.prod isCompact_Icc).totallyBounded.subset hA_sub) _
    (Metric.dist_mem_uniformity (lt_min hδ₁ hδ₂))
  have hF_ne : hF_fin.toFinset.Nonempty := by
    obtain ⟨τ₁, hτ₁, hp₁⟩ := h₁ 0; obtain ⟨τ₂, hτ₂, hp₂⟩ := h₂ 0
    obtain ⟨p₀, hp₀F, _⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨0, τ₁, τ₂, rfl, hτ₁, hτ₂, hp₁, hp₂⟩)
    exact ⟨p₀, hF_fin.mem_toFinset.mpr hp₀F⟩
  let sOf : ℝ × ℝ → ℝ := fun p ↦ if hp : p ∈ A then Classical.choose hp else 0
  let R : ℝ := hF_fin.toFinset.sup' hF_ne (fun p ↦ |sOf p|)
  have hR0 : 0 ≤ R :=
    let ⟨p₀, hp₀⟩ := hF_ne; (abs_nonneg _).trans (Finset.le_sup' (fun p ↦ |sOf p|) hp₀)
  refine ⟨2 * R + 2, by linarith, fun x ↦ ?_⟩
  let x₀ : ℝ := x + R + 1
  obtain ⟨σ₁, hσ₁, hσ₁_p⟩ := h₁ x₀; obtain ⟨σ₂, hσ₂, hσ₂_p⟩ := h₂ x₀
  obtain ⟨p, hpF, hqp⟩ := Set.mem_iUnion₂.mp
    (hF_cov (⟨x₀, σ₁, σ₂, rfl, hσ₁, hσ₂, hσ₁_p, hσ₂_p⟩ : (σ₁ - x₀, σ₂ - x₀) ∈ A))
  have hpA : p ∈ A := hFA hpF
  obtain ⟨τ₁, τ₂, hp_eq, _, _, hτ₁_p, hτ₂_p⟩ :
      ∃ τ₁ τ₂ : ℝ, p = (τ₁ - sOf p, τ₂ - sOf p) ∧ τ₁ ∈ Set.Icc (sOf p) (sOf p + L₁) ∧
        τ₂ ∈ Set.Icc (sOf p) (sOf p + L₂) ∧ P₁ τ₁ ∧ P₂ τ₂ := by
    dsimp only [sOf]; split_ifs; exact Classical.choose_spec hpA
  have hs_le := abs_le.mp (Finset.le_sup' (fun q ↦ |sOf q|) (hF_fin.mem_toFinset.mpr hpF))
  have hqp' : dist (σ₁ - x₀, σ₂ - x₀) p < min δ₁ δ₂ := hqp
  rw [hp_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hqp'
  refine ⟨x₀ - sOf p, ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩,
    hstep₁ σ₁ τ₁ (x₀ - sOf p) hσ₁_p hτ₁_p (by
      rw [show (σ₁ - τ₁) - (x₀ - sOf p) = (σ₁ - x₀) - (τ₁ - sOf p) by ring]
      exact hqp'.1.trans_le (min_le_left _ _)),
    hstep₂ σ₂ τ₂ (x₀ - sOf p) hσ₂_p hτ₂_p (by
      rw [show (σ₂ - τ₂) - (x₀ - sOf p) = (σ₂ - x₀) - (τ₂ - sOf p) by ring]
      exact hqp'.2.trans_le (min_le_right _ _))⟩

/-! ### 1. Strip Almost Periodicity Algebra -/

/-- Any constant function is Bohr almost periodic on every horizontal strip. -/
theorem isAlmostPeriodicOnStrip_const (c : ℂ) (α β : EReal) :
    IsAlmostPeriodicOnStrip (fun _ : ℂ ↦ c) α β :=
  ⟨continuousOn_const, fun _ _ ε _ _ _ hε ↦ ⟨1, one_pos, fun x ↦
    ⟨x + 1 / 2, ⟨by linarith, by linarith⟩, fun _ _ _ _ ↦ by simpa using hε⟩⟩⟩

/-- Strip almost periodicity is monotone under shrinking the horizontal strip. -/
theorem IsAlmostPeriodicOnStrip.mono {g : ℂ → ℂ} {α₁ β₁ α₂ β₂ : EReal}
    (hg : IsAlmostPeriodicOnStrip g α₁ β₁) (hα : α₁ ≤ α₂) (hβ : β₂ ≤ β₁) :
    IsAlmostPeriodicOnStrip g α₂ β₂ :=
  ⟨hg.1.mono fun _ hz ↦ ⟨lt_of_le_of_lt hα hz.1, lt_of_lt_of_le hz.2 hβ⟩,
    fun α' β' ε hα' hαβ hβ' hε ↦ hg.2 α' β' ε (lt_of_le_of_lt hα hα') hαβ
      (lt_of_lt_of_le hβ' hβ) hε⟩

/-- Every strip almost-periodic function is bounded on every strictly interior closed substrip. -/
theorem IsAlmostPeriodicOnStrip.isBounded_on_substrip {g : ℂ → ℂ} {α β : EReal}
    (hg : IsAlmostPeriodicOnStrip g α β) {α' β' : ℝ}
    (hα : α < (α' : EReal)) (hαβ : (α' : EReal) < (β' : EReal)) (hβ : (β' : EReal) < β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, α' ≤ z.im → z.im ≤ β' → ‖g z‖ ≤ M := by
  obtain ⟨L, _, hrel⟩ := hg.2 α' β' 1 hα hαβ hβ one_pos
  have hK_sub : {z : ℂ | 0 ≤ z.re ∧ z.re ≤ L ∧ α' ≤ z.im ∧ z.im ≤ β'} ⊆ stripSet α β :=
    fun z hz ↦ ⟨lt_of_lt_of_le hα (EReal.coe_le_coe_iff.mpr hz.2.2.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2.2.2) hβ⟩
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_rect.image_of_continuousOn (hg.1.mono hK_sub)).isBounded.subset_closedBall 0
  refine ⟨max M₀ 0 + 1, by positivity, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨τ, hτ, hτ_ap⟩ := hrel (-z.re)
  let w : ℂ := ((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
  have hgw : ‖g w‖ ≤ M₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hM₀ ⟨w, ⟨by simp [w]; linarith [hτ.1], by simp [w]; linarith [hτ.2],
        by simp [w, hz₁], by simp [w, hz₂]⟩, rfl⟩
  have hdiff : ‖g w - g z‖ < 1 := by
    have hpt := hτ_ap z.re z.im hz₁ hz₂; rwa [Complex.re_add_im z] at hpt
  have htri := norm_sub_le (g w) (g w - g z); rw [sub_sub_cancel] at htri
  linarith [le_max_left M₀ 0]

/-- Scaling a strip almost-periodic function by a complex constant preserves strip almost
periodicity. -/
theorem IsAlmostPeriodicOnStrip.smul (c : ℂ) {g : ℂ → ℂ} {α β : EReal}
    (hg : IsAlmostPeriodicOnStrip g α β) :
    IsAlmostPeriodicOnStrip (fun z ↦ c * g z) α β := by
  refine ⟨continuousOn_const.mul hg.1, fun α' β' ε hα hαβ hβ hε ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; exact ⟨1, one_pos, fun x ↦ ⟨x + 1 / 2, ⟨by linarith, by linarith⟩,
      fun _ _ _ _ ↦ by simpa using hε⟩⟩
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨L, hL, hrel⟩ := hg.2 α' β' (ε / ‖c‖) hα hαβ hβ (div_pos hε hc_pos)
    refine ⟨L, hL, fun x ↦ let ⟨τ, hτ, hτ_ap⟩ := hrel x; ⟨τ, hτ, fun u y hy₁ hy₂ ↦ ?_⟩⟩
    rw [← mul_sub, norm_mul]
    exact (mul_lt_mul_of_pos_left (hτ_ap u y hy₁ hy₂) hc_pos).trans_eq
      (mul_div_cancel₀ ε hc_pos.ne')

/-- Negation preserves Bohr almost periodicity on a horizontal strip. -/
theorem IsAlmostPeriodicOnStrip.neg {g : ℂ → ℂ} {α β : EReal}
    (hg : IsAlmostPeriodicOnStrip g α β) :
    IsAlmostPeriodicOnStrip (fun z ↦ -g z) α β := by
  simpa only [neg_one_mul] using hg.smul (-1)

private lemma isAlmostPeriodicOnStrip_uniformContinuousOn {g : ℂ → ℂ} {α β : EReal}
    (hg : IsAlmostPeriodicOnStrip g α β) {α' β' : ℝ}
    (hα : α < (α' : EReal)) (hαβ : (α' : EReal) < (β' : EReal)) (hβ : (β' : EReal) < β) :
    UniformContinuousOn g {z : ℂ | α' ≤ z.im ∧ z.im ≤ β'} := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨L, _, hrel⟩ := hg.2 α' β' (ε / 3) hα hαβ hβ (by positivity)
  have hK_sub : {z : ℂ | -1 ≤ z.re ∧ z.re ≤ L + 1 ∧ α' ≤ z.im ∧ z.im ≤ β'} ⊆ stripSet α β :=
    fun z hz ↦ ⟨lt_of_lt_of_le hα (EReal.coe_le_coe_iff.mpr hz.2.2.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2.2.2) hβ⟩
  obtain ⟨δ₁, hδ₁, hK_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_rect.uniformContinuousOn_of_continuous (hg.1.mono hK_sub)) (ε / 3) (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun z₁ hz₁ z₂ hz₂ hz_dist ↦ ?_⟩
  obtain ⟨τ, hτ, hτ_ap⟩ := hrel (-z₁.re)
  have hre : |z₂.re - z₁.re| < 1 := by
    have h1 : |z₂.re - z₁.re| ≤ ‖z₂ - z₁‖ := by simpa using Complex.abs_re_le_norm (z₂ - z₁)
    rw [← dist_eq_norm, dist_comm] at h1; exact h1.trans_lt (hz_dist.trans_le (min_le_right _ _))
  have hshift (z : ℂ) (h1 : α' ≤ z.im) (h2 : z.im ≤ β') :
      dist (g (z + (τ : ℂ))) (g z) < ε / 3 := by
    rw [dist_eq_norm, show z + (τ : ℂ) = ((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I by
      simp only [Complex.ofReal_add]; rw [add_right_comm, Complex.re_add_im z]]
    simpa only [Complex.re_add_im] using hτ_ap z.re z.im h1 h2
  have h2 : dist (g (z₁ + (τ : ℂ))) (g (z₂ + (τ : ℂ))) < ε / 3 := hK_uc (z₁ + (τ : ℂ))
    ⟨by simp; linarith [hτ.1], by simp; linarith [hτ.2], by simpa using hz₁.1,
      by simpa using hz₁.2⟩
    (z₂ + (τ : ℂ)) ⟨by simp; linarith [hτ.1, (abs_lt.mp hre).1],
      by simp; linarith [hτ.2, (abs_lt.mp hre).2], by simpa using hz₂.1, by simpa using hz₂.2⟩
    (by rw [dist_add_right]; exact hz_dist.trans_le (min_le_left _ _))
  linarith [dist_triangle4 (g z₁) (g (z₁ + (τ : ℂ))) (g (z₂ + (τ : ℂ))) (g z₂),
    dist_comm (g (z₁ + (τ : ℂ))) (g z₁) ▸ hshift _ hz₁.1 hz₁.2, hshift z₂ hz₂.1 hz₂.2]

private lemma isAlmostPeriodicOnStrip_pair {g₁ g₂ : ℂ → ℂ} {α β : EReal}
    (hg₁ : IsAlmostPeriodicOnStrip g₁ α β) (hg₂ : IsAlmostPeriodicOnStrip g₂ α β)
    {α' β' ε₁ ε₂ : ℝ} (hα : α < (α' : EReal)) (hαβ : (α' : EReal) < (β' : EReal))
    (hβ : (β' : EReal) < β) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, ∃ τ ∈ Set.Ioo x (x + L),
      (∀ u y : ℝ, α' ≤ y → y ≤ β' →
        ‖g₁ ((u + τ : ℝ) + (y : ℂ) * Complex.I) - g₁ ((u : ℂ) + (y : ℂ) * Complex.I)‖ < ε₁) ∧
      (∀ u y : ℝ, α' ≤ y → y ≤ β' →
        ‖g₂ ((u + τ : ℝ) + (y : ℂ) * Complex.I) - g₂ ((u : ℂ) + (y : ℂ) * Complex.I)‖ < ε₂) := by
  let S' : Set ℂ := {z : ℂ | α' ≤ z.im ∧ z.im ≤ β'}
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isAlmostPeriodicOnStrip_uniformContinuousOn hg₁ hα hαβ hβ) (ε₁ / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp
    (isAlmostPeriodicOnStrip_uniformContinuousOn hg₂ hα hαβ hβ) (ε₂ / 3) (by positivity)
  obtain ⟨L₁, _, hrel₁⟩ := hg₁.2 α' β' (ε₁ / 3) hα hαβ hβ (by positivity)
  obtain ⟨L₂, _, hrel₂⟩ := hg₂.2 α' β' (ε₂ / 3) hα hαβ hβ (by positivity)
  let IsAP (g : ℂ → ℂ) (ε τ : ℝ) : Prop := ∀ u y : ℝ, α' ≤ y → y ≤ β' →
    ‖g ((u + τ : ℝ) + (y : ℂ) * Complex.I) - g ((u : ℂ) + (y : ℂ) * Complex.I)‖ < ε
  have hstep {g : ℂ → ℂ} {ε δg : ℝ}
      (huc : ∀ z₁ ∈ S', ∀ z₂ ∈ S', dist z₁ z₂ < δg → dist (g z₁) (g z₂) < ε / 3)
      (σ ρ τ : ℝ) (hσ : IsAP g (ε / 3) σ) (hρ : IsAP g (ε / 3) ρ)
      (hclose : |(σ - ρ) - τ| < δg) : IsAP g ε τ := by
    intro u y hy₁ hy₂
    let z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    let z_τ : ℂ := ((u + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let z_d : ℂ := ((u + (σ - ρ) : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let z_m : ℂ := ((u - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have h1 : ‖g z_τ - g z_d‖ < ε / 3 := by
      rw [← dist_eq_norm]
      refine huc z_τ ⟨by simp [z_τ, hy₁], by simp [z_τ, hy₂]⟩
        z_d ⟨by simp [z_d, hy₁], by simp [z_d, hy₂]⟩ ?_
      rw [dist_eq_norm, show z_τ - z_d = (((τ - (σ - ρ) : ℝ) : ℂ)) by
        simp only [z_τ, z_d, Complex.ofReal_add, Complex.ofReal_sub]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hclose
    have h2 : ‖g z_d - g z_m‖ < ε / 3 := by
      simpa only [z_d, z_m, show u - ρ + σ = u + (σ - ρ) by ring] using hσ (u - ρ) y hy₁ hy₂
    have h3 : ‖g z - g z_m‖ < ε / 3 := by
      simpa only [z, z_m, show u - ρ + ρ = u by ring] using hρ (u - ρ) y hy₁ hy₂
    rw [show g z_τ - g z = (g z_τ - g z_d) + ((g z_d - g z_m) - (g z - g z_m)) by ring]
    linarith [norm_add_le (g z_τ - g z_d) ((g z_d - g z_m) - (g z - g z_m)),
      norm_sub_le (g z_d - g z_m) (g z - g z_m)]
  exact relDense_pair_common hδ₁ hδ₂
    (fun x ↦ let ⟨τ, hτ, hp⟩ := hrel₁ x; ⟨τ, Ioo_subset_Icc_self hτ, hp⟩)
    (fun x ↦ let ⟨τ, hτ, hp⟩ := hrel₂ x; ⟨τ, Ioo_subset_Icc_self hτ, hp⟩)
    (hstep huc₁) (hstep huc₂)

/-- Sum of two strip almost-periodic functions is strip almost periodic. -/
theorem IsAlmostPeriodicOnStrip.add {g₁ g₂ : ℂ → ℂ} {α β : EReal}
    (hg₁ : IsAlmostPeriodicOnStrip g₁ α β) (hg₂ : IsAlmostPeriodicOnStrip g₂ α β) :
    IsAlmostPeriodicOnStrip (fun z ↦ g₁ z + g₂ z) α β := by
  refine ⟨hg₁.1.add hg₂.1, fun α' β' ε hα hαβ hβ hε ↦ ?_⟩
  obtain ⟨L, hL, hrel⟩ :=
    isAlmostPeriodicOnStrip_pair hg₁ hg₂ hα hαβ hβ (half_pos hε) (half_pos hε)
  refine ⟨L, hL, fun x ↦ let ⟨τ, hτ, h₁, h₂⟩ := hrel x; ⟨τ, hτ, fun u y hy₁ hy₂ ↦ ?_⟩⟩
  rw [show (g₁ ((u + τ : ℝ) + (y : ℂ) * Complex.I) + g₂ ((u + τ : ℝ) + (y : ℂ) * Complex.I)) -
      (g₁ ((u : ℂ) + (y : ℂ) * Complex.I) + g₂ ((u : ℂ) + (y : ℂ) * Complex.I)) =
      (g₁ ((u + τ : ℝ) + (y : ℂ) * Complex.I) - g₁ ((u : ℂ) + (y : ℂ) * Complex.I)) +
      (g₂ ((u + τ : ℝ) + (y : ℂ) * Complex.I) - g₂ ((u : ℂ) + (y : ℂ) * Complex.I)) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith [h₁ u y hy₁ hy₂, h₂ u y hy₁ hy₂])

/-- Difference of two strip almost-periodic functions is strip almost periodic. -/
theorem IsAlmostPeriodicOnStrip.sub {g₁ g₂ : ℂ → ℂ} {α β : EReal}
    (hg₁ : IsAlmostPeriodicOnStrip g₁ α β) (hg₂ : IsAlmostPeriodicOnStrip g₂ α β) :
    IsAlmostPeriodicOnStrip (fun z ↦ g₁ z - g₂ z) α β := by
  simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg

/-- Finite sum of strip almost-periodic functions is strip almost periodic. -/
theorem IsAlmostPeriodicOnStrip.finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    {α β : EReal} (hg : ∀ i ∈ s, IsAlmostPeriodicOnStrip (g i) α β) :
    IsAlmostPeriodicOnStrip (fun z ↦ ∑ i ∈ s, g i z) α β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlmostPeriodicOnStrip_const 0 α β
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Product of two strip almost-periodic functions is strip almost periodic. -/
theorem IsAlmostPeriodicOnStrip.mul {g₁ g₂ : ℂ → ℂ} {α β : EReal}
    (hg₁ : IsAlmostPeriodicOnStrip g₁ α β) (hg₂ : IsAlmostPeriodicOnStrip g₂ α β) :
    IsAlmostPeriodicOnStrip (fun z ↦ g₁ z * g₂ z) α β := by
  refine ⟨hg₁.1.mul hg₂.1, fun α' β' ε hα hαβ hβ hε ↦ ?_⟩
  obtain ⟨M₁, _, hM₁⟩ := hg₁.isBounded_on_substrip hα hαβ hβ
  obtain ⟨M₂, _, hM₂⟩ := hg₂.isBounded_on_substrip hα hαβ hβ
  let ε₁ := ε / (2 * (M₂ + 1)); let ε₂ := ε / (2 * (M₁ + 1))
  obtain ⟨L, hL, hrel⟩ := isAlmostPeriodicOnStrip_pair hg₁ hg₂ hα hαβ hβ
    (ε₁ := ε₁) (ε₂ := ε₂) (by positivity) (by positivity)
  refine ⟨L, hL, fun x ↦ let ⟨τ, hτ, h₁, h₂⟩ := hrel x; ⟨τ, hτ, fun u y hy₁ hy₂ ↦ ?_⟩⟩
  let w : ℂ := ((u + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I
  let z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have hb₁ : ‖(g₁ w - g₁ z) * g₂ w‖ < ε / 2 := by
    rw [norm_mul, show ε / 2 = ε₁ * (M₂ + 1) by dsimp only [ε₁]; field_simp]
    exact (mul_le_mul_of_nonneg_left
      (by linarith [hM₂ w (by simp [w, hy₁]) (by simp [w, hy₂])]) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (h₁ u y hy₁ hy₂) (by positivity))
  have hb₂ : ‖g₁ z * (g₂ w - g₂ z)‖ < ε / 2 := by
    rw [norm_mul, show ε / 2 = (M₁ + 1) * ε₂ by dsimp only [ε₂]; field_simp]
    exact (mul_le_mul_of_nonneg_right
      (by linarith [hM₁ z (by simp [z, hy₁]) (by simp [z, hy₂])]) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (h₂ u y hy₁ hy₂) (by positivity))
  rw [show g₁ w * g₂ w - g₁ z * g₂ z = (g₁ w - g₁ z) * g₂ w + g₁ z * (g₂ w - g₂ z) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Finite product of strip almost-periodic functions is strip almost periodic. -/
theorem IsAlmostPeriodicOnStrip.finset_prod {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    {α β : EReal} (hg : ∀ i ∈ s, IsAlmostPeriodicOnStrip (g i) α β) :
    IsAlmostPeriodicOnStrip (fun z ↦ ∏ i ∈ s, g i z) α β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlmostPeriodicOnStrip_const 1 α β
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hg a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Reciprocal of a strip almost-periodic function bounded below on every interior closed substrip
is strip almost periodic. -/
theorem IsAlmostPeriodicOnStrip.inv_of_substrip_lower_bound {g : ℂ → ℂ} {α β : EReal}
    (hg : IsAlmostPeriodicOnStrip g α β)
    (hlow : ∀ α' β' : ℝ, α < (α' : EReal) → (α' : EReal) < (β' : EReal) → (β' : EReal) < β →
      ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, α' ≤ z.im → z.im ≤ β' → c ≤ ‖g z‖) :
    IsAlmostPeriodicOnStrip (fun z ↦ (g z)⁻¹) α β := by
  refine ⟨hg.1.inv₀ fun z hz ↦ ?_, fun α' β' ε hα hαβ hβ hε ↦ ?_⟩
  · obtain ⟨α', hα', hlt1⟩ := exists_between_ereal_real hz.1
    obtain ⟨β', hlt2, hβ'⟩ := exists_between_real_ereal hz.2
    obtain ⟨c, hc, hc_le⟩ := hlow α' β' hα' (EReal.coe_lt_coe_iff.mpr (hlt1.trans hlt2)) hβ'
    exact norm_pos_iff.mp (lt_of_lt_of_le hc (hc_le z hlt1.le hlt2.le))
  · obtain ⟨c, hc, hc_le⟩ := hlow α' β' hα hαβ hβ
    obtain ⟨L, hL, hrel⟩ := hg.2 α' β' (ε * c ^ 2) hα hαβ hβ (by positivity)
    refine ⟨L, hL, fun x ↦ let ⟨τ, hτ, hτ_ap⟩ := hrel x; ⟨τ, hτ, fun u y hy₁ hy₂ ↦ ?_⟩⟩
    let w : ℂ := ((u + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    have hgw := hc_le w (by simp [w, hy₁]) (by simp [w, hy₂])
    have hgz := hc_le z (by simp [z, hy₁]) (by simp [z, hy₂])
    have hinv : (g w)⁻¹ - (g z)⁻¹ = (g z - g w) / (g w * g z) := by
      field_simp [norm_pos_iff.mp (lt_of_lt_of_le hc hgw),
        norm_pos_iff.mp (lt_of_lt_of_le hc hgz)]
    rw [hinv, norm_div, norm_mul, show ε = (ε * c ^ 2) / c ^ 2 by field_simp [hc.ne']]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by nlinarith [hc.le])).trans_lt (div_lt_div_of_pos_right
        (by rw [norm_sub_rev]; exact hτ_ap u y hy₁ hy₂) (by positivity))

/-- Reciprocal of a strip almost-periodic function with a uniform positive lower bound on the
strip is strip almost periodic. -/
theorem IsAlmostPeriodicOnStrip.inv {g : ℂ → ℂ} {α β : EReal}
    (hg : IsAlmostPeriodicOnStrip g α β) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z : ℂ, α < (z.im : EReal) → (z.im : EReal) < β → c ≤ ‖g z‖) :
    IsAlmostPeriodicOnStrip (fun z ↦ (g z)⁻¹) α β :=
  hg.inv_of_substrip_lower_bound fun _α' _β' hα _ hβ ↦
    ⟨c, hc, fun z hz₁ hz₂ ↦ hlow z (lt_of_lt_of_le hα (EReal.coe_le_coe_iff.mpr hz₁))
      (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz₂) hβ)⟩

/-- For a Dirichlet series `Q` with only real zeros, `Q'/Q` is Bohr almost periodic on the open
upper half-plane `Im z > 0`. -/
theorem DirichletSeries.logDeriv_isAlmostPeriodicOnStrip_upper {Q : DirichletSeries}
    (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    IsAlmostPeriodicOnStrip (fun z ↦ deriv (Q : ℂ → ℂ) z / Q z) (0 : EReal) ⊤ := by
  have hinv : IsAlmostPeriodicOnStrip (fun z ↦ (Q z)⁻¹) (0 : EReal) ⊤ := by
    refine (Q.isAlmostPeriodicOnStrip.mono bot_le le_top).inv_of_substrip_lower_bound
      fun α' _ hα hαβ _ ↦ ?_
    have hα' : 0 < α' := by exact_mod_cast hα
    obtain ⟨c, hc, hc_le⟩ := Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal hα'
      (EReal.coe_lt_coe_iff.mp hαβ).le
    exact ⟨c, hc, fun z hz₁ _ ↦ hc_le z (by rwa [abs_of_pos (lt_of_lt_of_le hα' hz₁)])
      (by rwa [abs_of_pos (lt_of_lt_of_le hα' hz₁)])⟩
  simpa only [← Q.deriv_apply, ← div_eq_mul_inv] using
    (Q.derivSeries.isAlmostPeriodicOnStrip.mono bot_le le_top).mul hinv

/-- For a Dirichlet series `Q` with only real zeros, `Q'/Q` is Bohr almost periodic on the open
lower half-plane `Im z < 0`. -/
theorem DirichletSeries.logDeriv_isAlmostPeriodicOnStrip_lower {Q : DirichletSeries}
    (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    IsAlmostPeriodicOnStrip (fun z ↦ deriv (Q : ℂ → ℂ) z / Q z) ⊥ (0 : EReal) := by
  have hinv : IsAlmostPeriodicOnStrip (fun z ↦ (Q z)⁻¹) ⊥ (0 : EReal) := by
    refine (Q.isAlmostPeriodicOnStrip.mono bot_le le_top).inv_of_substrip_lower_bound
      fun _ β' _ hαβ hβ ↦ ?_
    have hβ' : β' < 0 := by exact_mod_cast hβ
    obtain ⟨c, hc, hc_le⟩ :=
      Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal (neg_pos.mpr hβ')
        (neg_le_neg (EReal.coe_lt_coe_iff.mp hαβ).le)
    exact ⟨c, hc, fun z _ hz₂ ↦ hc_le z (by rw [abs_of_neg (lt_of_le_of_lt hz₂ hβ')]; linarith)
      (by rw [abs_of_neg (lt_of_le_of_lt hz₂ hβ')]; linarith)⟩
  simpa only [← Q.deriv_apply, ← div_eq_mul_inv] using
    (Q.derivSeries.isAlmostPeriodicOnStrip.mono bot_le le_top).mul hinv

/-! ### 2. Normal-Family Lemmas for Holomorphic Strip Almost-Periodic Functions -/

private lemma exists_subseq_tendstoLocallyUniformlyOn_ne_zero {f : ℂ → ℂ} {α β : EReal}
    (hf_diff : DifferentiableOn ℂ f (stripSet α β))
    (hf_ap : IsAlmostPeriodicOnStrip f α β)
    (hne : ∃ z₀ : ℂ, α < (z₀.im : EReal) ∧ (z₀.im : EReal) < β ∧ f z₀ ≠ 0)
    (x : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g (stripSet α β) ∧
      TendstoLocallyUniformlyOn (fun n w ↦ f (w + (x (φ n) : ℂ))) g atTop (stripSet α β) ∧
      ∃ w₀ : ℂ, α < (w₀.im : EReal) ∧ (w₀.im : EReal) < β ∧ g w₀ ≠ 0 := by
  let S := stripSet α β; have hS_open : IsOpen S := isOpen_stripSet α β
  have hF_loc : TauCeti.IsLocallyBoundedOn (fun n w ↦ f (w + (x n : ℂ))) S := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hKS hK
    by_cases hKne : K.Nonempty
    · obtain ⟨_, ⟨w₁, hw₁K, rfl⟩, hy₁⟩ :=
        (hK.image Complex.continuous_im).exists_isMinOn (hKne.image _) continuousOn_id
      obtain ⟨_, ⟨w₂, hw₂K, rfl⟩, hy₂⟩ :=
        (hK.image Complex.continuous_im).exists_isMaxOn (hKne.image _) continuousOn_id
      obtain ⟨α', hα', hα'_lt⟩ := exists_between_ereal_real (hKS hw₁K).1
      obtain ⟨β', hβ'_gt, hβ'⟩ := exists_between_real_ereal (hKS hw₂K).2
      obtain ⟨M, _, hM⟩ := hf_ap.isBounded_on_substrip hα'
        (EReal.coe_lt_coe_iff.mpr (hα'_lt.trans ((hy₁ ⟨w₂, hw₂K, rfl⟩).trans_lt hβ'_gt))) hβ'
      exact ⟨M, fun n w hwK ↦ hM (w + (x n : ℂ))
        (by simpa using hα'_lt.le.trans (hy₁ ⟨w, hwK, rfl⟩))
        (by simpa using (hy₂ ⟨w, hwK, rfl⟩).trans hβ'_gt.le)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact ⟨0, fun _ _ h ↦ h.elim⟩
  obtain ⟨φ, g, hφ, hg_diff, hconv⟩ :=
    TauCeti.montel (E := ℂ) hS_open (fun n ↦ differentiableOn_shift hf_diff (x n)) hF_loc
  obtain ⟨z₀, hz₀₁, hz₀₂, hfz₀⟩ := hne
  obtain ⟨α₀, hα₀, hα₀_lt⟩ := exists_between_ereal_real hz₀₁
  obtain ⟨β₀, hβ₀_gt, hβ₀⟩ := exists_between_real_ereal hz₀₂
  let δ := ‖f z₀‖ / 2; have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hfz₀)
  obtain ⟨L, _, hrel⟩ :=
    hf_ap.2 α₀ β₀ δ hα₀ (EReal.coe_lt_coe_iff.mpr (hα₀_lt.trans hβ₀_gt)) hβ₀ hδ
  let τ (n : ℕ) := Classical.choose (hrel (x (φ n)))
  have hτ_spec (n : ℕ) := Classical.choose_spec (hrel (x (φ n)))
  let d (n : ℕ) := τ n - x (φ n)
  have hd_mem (n : ℕ) : d n ∈ Set.Icc 0 L :=
    ⟨by linarith [(hτ_spec n).1.1], by linarith [(hτ_spec n).1.2]⟩
  obtain ⟨d₀, _, ψ, hψ, hd_lim⟩ := isCompact_Icc.tendsto_subseq hd_mem
  let K_seg : Set ℂ := (fun r : ℝ ↦ z₀ + (r : ℂ)) '' Set.Icc 0 L
  have hunif_ψ : TendstoUniformlyOn (fun n w ↦ f (w + (x (φ (ψ n)) : ℂ))) g atTop K_seg :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ hψ.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact
        hS_open).mp hconv K_seg (by rintro _ ⟨r, _, rfl⟩; simpa [S, stripSet] using ⟨hz₀₁, hz₀₂⟩)
        (isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal))) ε hε)
  let w₀ : ℂ := z₀ + (d₀ : ℂ)
  have hw₀_mem : w₀ ∈ S := by simpa [S, stripSet, w₀] using ⟨hz₀₁, hz₀₂⟩
  have hseq_lim : Tendsto (fun n ↦ f (z₀ + (τ (ψ n) : ℂ))) atTop (𝓝 (g w₀)) := by
    have hg_lim := (hg_diff.continuousOn.continuousAt (hS_open.mem_nhds hw₀_mem)).tendsto.comp
      ((continuous_const.add Complex.continuous_ofReal).continuousAt.tendsto.comp hd_lim)
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_ψ) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hg_lim) (ε / 2) (half_pos hε)] with n hn1 hn2
    rw [show z₀ + (τ (ψ n) : ℂ) = (z₀ + (d (ψ n) : ℂ)) + (x (φ (ψ n)) : ℂ) by
      simp only [d, Complex.ofReal_sub]; ring]
    have h1 := hn1 _ ⟨d (ψ n), hd_mem (ψ n), rfl⟩; rw [dist_comm] at h1
    change dist (g (z₀ + (d (ψ n) : ℂ))) (g w₀) < ε / 2 at hn2
    linarith [dist_triangle (f ((z₀ + (d (ψ n) : ℂ)) + (x (φ (ψ n)) : ℂ)))
      (g (z₀ + (d (ψ n) : ℂ))) (g w₀)]
  have hnorm_ge (n : ℕ) : δ ≤ ‖f (z₀ + (τ (ψ n) : ℂ))‖ := by
    have hpt := (hτ_spec (ψ n)).2 z₀.re z₀.im hα₀_lt.le hβ₀_gt.le
    rw [show ((z₀.re + τ (ψ n) : ℝ) : ℂ) + (z₀.im : ℂ) * Complex.I = z₀ + (τ (ψ n) : ℂ) by
      simp only [Complex.ofReal_add]; rw [add_right_comm, Complex.re_add_im z₀],
      Complex.re_add_im z₀] at hpt
    have htri := norm_sub_le (f (z₀ + (τ (ψ n) : ℂ))) (f (z₀ + (τ (ψ n) : ℂ)) - f z₀)
    rw [sub_sub_cancel] at htri; dsimp only [δ] at hpt ⊢; linarith
  exact ⟨φ, g, hφ, hg_diff, hconv, w₀, hw₀_mem.1, hw₀_mem.2, norm_pos_iff.mp
    (lt_of_lt_of_le hδ (ge_of_tendsto hseq_lim.norm (Eventually.of_forall hnorm_ge)))⟩

/-- **Levin Ch. 6, Lemma 1**: any holomorphic strip almost-periodic function not identically
zero has a uniform positive lower bound on every strictly interior closed substrip away from an
`ε`-neighborhood of its zero set. -/
theorem exists_substrip_lower_bound_of_dist_zeros {f : ℂ → ℂ} {α β : EReal}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | α < (z.im : EReal) ∧ (z.im : EReal) < β})
    (hf_ap : IsAlmostPeriodicOnStrip f α β)
    (hne : ∃ z₀ : ℂ, α < (z₀.im : EReal) ∧ (z₀.im : EReal) < β ∧ f z₀ ≠ 0)
    {α' β' ε : ℝ} (hα : α < (α' : EReal)) (hβ : (β' : EReal) < β) (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, α' ≤ z.im → z.im ≤ β' →
      (∀ w : ℂ, α < (w.im : EReal) → (w.im : EReal) < β → f w = 0 → ε ≤ dist z w) →
      m ≤ ‖f z‖ := by
  by_contra hno; push Not at hno
  have hseq (n : ℕ) := hno (1 / ((n : ℝ) + 1)) (by positivity)
  let z (n : ℕ) := Classical.choose (hseq n)
  have hz_spec (n : ℕ) := Classical.choose_spec (hseq n)
  let x (n : ℕ) := (z n).re
  obtain ⟨φ, g, hφ, hg_diff, hconv, w₀, hw₀₁, hw₀₂, hgw₀⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_ne_zero hf_diff hf_ap hne x
  let y (n : ℕ) := (z (φ n)).im
  obtain ⟨t₀, ht₀_mem, ψ, hψ, ht₀_lim⟩ := isCompact_Icc.tendsto_subseq
    (fun n ↦ ⟨(hz_spec (φ n)).1, (hz_spec (φ n)).2.1⟩ : ∀ n, y n ∈ Set.Icc α' β')
  let S := stripSet α β; have hS_open : IsOpen S := isOpen_stripSet α β
  let y₀ : ℂ := (t₀ : ℂ) * Complex.I
  have hy₀_mem : y₀ ∈ S := by
    simpa [S, stripSet, y₀] using ⟨lt_of_lt_of_le hα (EReal.coe_le_coe_iff.mpr ht₀_mem.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht₀_mem.2) hβ⟩
  let y_seq (n : ℕ) : ℂ := (y (ψ n) : ℂ) * Complex.I
  have hy_lim : Tendsto y_seq atTop (𝓝 y₀) :=
    ((Complex.continuous_ofReal.mul continuous_const).continuousAt.tendsto).comp ht₀_lim
  have hf_lim0 : Tendsto (fun n ↦ f (y_seq n + (x (φ (ψ n)) : ℂ))) atTop (𝓝 0) := by
    have heq (n : ℕ) : y_seq n + (x (φ (ψ n)) : ℂ) = z (φ (ψ n)) := by
      dsimp only [y_seq, y, x]; rw [add_comm]; exact Complex.re_add_im (z (φ (ψ n)))
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [heq]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hz_spec (φ (ψ n))).2.2.2.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop)
  have hconv_ψ : TendstoLocallyUniformlyOn (fun n w ↦ f (w + (x (φ (ψ n)) : ℂ))) g atTop S :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hS_open).mpr fun K hKS hK ↦
      Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ hψ.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp
          ((tendstoLocallyUniformlyOn_iff_forall_isCompact hS_open).mp hconv K hKS hK) δ hδ)
  have hf_lim_g : Tendsto (fun n ↦ f (y_seq n + (x (φ (ψ n)) : ℂ))) atTop (𝓝 (g y₀)) := by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hS_open y₀ hy₀_mem
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hS_open).mp hconv_ψ
      (Metric.closedBall y₀ (r / 2))
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub) (isCompact_closedBall _ _)
    have hg_lim := (hg_diff.continuousOn.continuousAt (hS_open.mem_nhds hy₀_mem)).tendsto.comp
      hy_lim
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (δ / 2) (half_pos hδ),
      (tendsto_iff_dist_tendsto_zero.mp hy_lim).eventually (gt_mem_nhds (half_pos hr)),
      (Metric.tendsto_nhds.mp hg_lim) (δ / 2) (half_pos hδ)] with n hnu hnb hnc
    have h1 := hnu (y_seq n) (Metric.mem_closedBall.mpr hnb.le); rw [dist_comm] at h1
    dsimp only [Function.comp_def] at hnc
    linarith [dist_triangle (f (y_seq n + (x (φ (ψ n)) : ℂ))) (g (y_seq n)) (g y₀)]
  have hhurw := TauCeti.hurwitz_eventually_exists_eq_zero hS_open
    (convex_stripSet α β).isPreconnected
    (Eventually.of_forall fun n ↦ differentiableOn_shift hf_diff (x (φ (ψ n)))) hconv_ψ hy₀_mem
    (tendsto_nhds_unique hf_lim_g hf_lim0) (fun h ↦ hgw₀ (h w₀ ⟨hw₀₁, hw₀₂⟩)) (half_pos hε)
  obtain ⟨n, ⟨u, hu_mem, hu_zero⟩, hn_close⟩ := (hhurw.and
    ((tendsto_iff_dist_tendsto_zero.mp hy_lim).eventually (gt_mem_nhds (half_pos hε)))).exists
  have hdist_ge := (hz_spec (φ (ψ n))).2.2.1 (u + (x (φ (ψ n)) : ℂ))
    (by simpa [S, stripSet] using hu_mem.1.1) (by simpa [S, stripSet] using hu_mem.1.2) hu_zero
  have hdist_eq : dist (z (φ (ψ n))) (u + (x (φ (ψ n)) : ℂ)) = dist (y_seq n) u := by
    rw [show z (φ (ψ n)) = y_seq n + (x (φ (ψ n)) : ℂ) by
      dsimp only [y_seq, y, x]; rw [add_comm]; exact (Complex.re_add_im (z (φ (ψ n)))).symm,
      dist_add_right]
  linarith [dist_triangle (y_seq n) y₀ u,
    show dist y₀ u < ε / 2 by simpa [dist_comm] using hu_mem.2]

private lemma analyticOrderNatAt_comp_add_const {f : ℂ → ℂ} {c z : ℂ}
    (hf : AnalyticAt ℂ f (z + c)) :
    analyticOrderNatAt (fun w ↦ f (w + c)) z = analyticOrderNatAt f (z + c) := by
  have hcomp : analyticOrderAt (fun w ↦ f (w + c)) z = analyticOrderAt f (z + c) := by
    by_cases htop : analyticOrderAt f (z + c) = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      exact (continuousAt_id.add continuousAt_const).tendsto.eventually
        (analyticOrderAt_eq_top.mp htop)
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop; rw [← hn]
      obtain ⟨g, hg, hgz, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hn.symm
      have hf' := hf.comp_of_eq (analyticAt_id.add analyticAt_const) rfl
      refine (hf'.analyticOrderAt_eq_natCast).mpr
        ⟨fun w ↦ g (w + c), hg.comp_of_eq (analyticAt_id.add analyticAt_const) rfl, hgz, ?_⟩
      filter_upwards [(continuousAt_id.add continuousAt_const).tendsto.eventually hfg] with w hw
      simpa only [Function.comp_apply, Pi.add_apply, id_eq, add_sub_add_right_eq_sub,
        smul_eq_mul] using hw
  simpa only [analyticOrderNatAt] using congrArg ENat.toNat hcomp

private lemma sum_biUnion_le_sum {α : Type*} (C : Finset α) (S : α → Finset ℂ) (g : ℂ → ℕ) :
    ∑ w ∈ C.biUnion S, g w ≤ ∑ c ∈ C, ∑ w ∈ S c, g w := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C hc ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hc]
    have hsplit := Finset.sum_sdiff (Finset.subset_union_left (s₁ := S c) (s₂ := C.biUnion S))
      (f := g)
    have hle := Finset.sum_le_sum_of_subset
      (fun x hx ↦ by rw [Finset.mem_sdiff, Finset.mem_union] at hx; tauto :
        (S c ∪ C.biUnion S) \ S c ⊆ C.biUnion S) (f := g)
    omega

/-- **Levin Ch. 6, Lemma 2**: for any holomorphic strip almost-periodic function not identically
zero, the total zero count (with multiplicity) in `[x, x + 1] × [α', β']` is uniformly bounded
in `x ∈ ℝ`. -/
theorem exists_substrip_uniform_zero_count_bound {f : ℂ → ℂ} {α β : EReal}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | α < (z.im : EReal) ∧ (z.im : EReal) < β})
    (hf_ap : IsAlmostPeriodicOnStrip f α β)
    (hne : ∃ z₀ : ℂ, α < (z₀.im : EReal) ∧ (z₀.im : EReal) < β ∧ f z₀ ≠ 0)
    {α' β' : ℝ} (hα : α < (α' : EReal)) (hβ : (β' : EReal) < β) :
    ∃ K : ℕ, ∀ x : ℝ,
      (∑' z : {z : ℂ // x ≤ z.re ∧ z.re ≤ x + 1 ∧ α' ≤ z.im ∧ z.im ≤ β'},
        analyticOrderNatAt f z.1) ≤ K := by
  classical
  let S := stripSet α β; have hS_open := isOpen_stripSet α β
  have hS_preconn := (convex_stripSet α β).isPreconnected
  have hf_an := hf_diff.analyticOnNhd hS_open
  let R₀ : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ α' ≤ z.im ∧ z.im ≤ β'}
  have hR₀_sub : R₀ ⊆ S := fun z hz ↦
    ⟨lt_of_lt_of_le hα (EReal.coe_le_coe_iff.mpr hz.2.2.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2.2.2) hβ⟩
  by_contra hno; push Not at hno
  let x (n : ℕ) := Classical.choose (hno n); have hx_gt (n : ℕ) := Classical.choose_spec (hno n)
  obtain ⟨φ, g, hφ, hg_diff, hconv, w₀, hw₀₁, hw₀₂, hgw₀⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_ne_zero hf_diff hf_ap hne x
  have hg_an := hg_diff.analyticOnNhd hS_open
  have hball_ex (c : ℂ) (hc : c ∈ R₀) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ S ∧
      ∀ z ∈ Metric.sphere c r, g z ≠ 0 := by
    have hpunct : ∀ᶠ z in 𝓝[≠] c, g z ≠ 0 := not_frequently.mp fun h ↦
      hgw₀ (hg_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hS_preconn
        (hR₀_sub hc) (by simpa using h) ⟨hw₀₁, hw₀₂⟩)
    obtain ⟨r, hr, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
      ((hS_open.eventually_mem (hR₀_sub hc)).and (eventually_nhdsWithin_iff.mp hpunct))
    exact ⟨r, hr, fun z hz ↦ (hzf hz).1, fun z hz ↦
      (hzf (Metric.sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr.ne')⟩
  let rad (c : ℂ) : ℝ := if hc : c ∈ R₀ then Classical.choose (hball_ex c hc) else 1
  have hrad_spec (c : ℂ) (hc : c ∈ R₀) : 0 < rad c ∧ Metric.closedBall c (rad c) ⊆ S ∧
      ∀ z ∈ Metric.sphere c (rad c), g z ≠ 0 := by
    dsimp only [rad]; split_ifs; exact Classical.choose_spec (hball_ex c hc)
  obtain ⟨C', hC'_sub, hC'_fin, hC'_cov⟩ := isCompact_rect.elim_finite_subcover_image
    (fun c _ ↦ Metric.isOpen_ball) (fun c hc ↦ Set.mem_biUnion hc (Metric.mem_ball_self
      (hrad_spec c hc).1))
  let C : Finset ℂ := hC'_fin.toFinset
  have hC_sub (c : ℂ) (hc : c ∈ C) : c ∈ R₀ := hC'_sub (hC'_fin.mem_toFinset.mp hc)
  let F (n : ℕ) (w : ℂ) : ℂ := f (w + (x (φ n) : ℂ))
  have hF_an (n : ℕ) := (differentiableOn_shift hf_diff (x (φ n))).analyticOnNhd hS_open
  let K_g : ℕ := ∑ c ∈ C, ∑ᶠ z ∈ Metric.ball c (rad c), analyticOrderNatAt g z
  have hev_cnt (c : ℂ) (hc : c ∈ C) : ∀ᶠ n in atTop,
      (∑ᶠ z ∈ Metric.ball c (rad c), analyticOrderNatAt (F n) z) =
        ∑ᶠ z ∈ Metric.ball c (rad c), analyticOrderNatAt g z :=
    let hsp := hrad_spec c (hC_sub c hc)
    TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq (hg_an.mono hsp.2.1)
      (Eventually.of_forall fun n ↦ (hF_an n).mono hsp.2.1)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hS_open).mp hconv (Metric.sphere c (rad c))
        (Metric.sphere_subset_closedBall.trans hsp.2.1) (isCompact_sphere _ _)) hsp.2.2
  have hev_nz (c : ℂ) (hc : c ∈ C) : ∀ᶠ n in atTop, F n (c + (rad c : ℂ)) ≠ 0 := by
    have hsp := hrad_spec c (hC_sub c hc)
    have hpt : c + (rad c : ℂ) ∈ Metric.sphere c (rad c) := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hsp.1.le]
    exact (hconv.tendsto_at (hsp.2.1 (Metric.sphere_subset_closedBall hpt))).eventually_ne
      (hsp.2.2 _ hpt)
  obtain ⟨n, _, hn_cnt, hn_nz⟩ := ((eventually_ge_atTop (K_g + 1)).and
    ((eventually_all_finset C).mpr hev_cnt |>.and ((eventually_all_finset C).mpr hev_nz))).exists
  obtain ⟨z₀, hz₀₁, hz₀₂, hfz₀⟩ := hne
  have hS₀_fin : {w ∈ R₀ | F n w = 0}.Finite :=
    (hF_an n).finite_setOf_mem_and_eq_zero_of_isCompact hS_preconn
      (by simpa [S, stripSet] using ⟨hz₀₁, hz₀₂⟩ : z₀ - (x (φ n) : ℂ) ∈ S)
      (by simpa [F] using hfz₀ : F n (z₀ - (x (φ n) : ℂ)) ≠ 0) isCompact_rect hR₀_sub
  let S₀ : Finset ℂ := hS₀_fin.toFinset
  have hsum_eq :
      (∑' z : {z : ℂ // x (φ n) ≤ z.re ∧ z.re ≤ x (φ n) + 1 ∧ α' ≤ z.im ∧ z.im ≤ β'},
        analyticOrderNatAt f z.1) = ∑ w ∈ S₀, analyticOrderNatAt (F n) w := by
    let e : ↥R₀ ≃ {z : ℂ // x (φ n) ≤ z.re ∧ z.re ≤ x (φ n) + 1 ∧ α' ≤ z.im ∧ z.im ≤ β'} :=
      { toFun := fun w ↦ ⟨w.1 + (x (φ n) : ℂ), ⟨by simp; linarith [w.2.1],
          by simp; linarith [w.2.2.1], by simpa using w.2.2.2.1, by simpa using w.2.2.2.2⟩⟩
        invFun := fun z ↦ ⟨z.1 - (x (φ n) : ℂ), ⟨by simp; linarith [z.2.1],
          by simp; linarith [z.2.2.1], by simpa using z.2.2.2.1, by simpa using z.2.2.2.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) }
    rw [← e.tsum_eq]
    have hord (w : ↥R₀) : analyticOrderNatAt f (e w).1 = analyticOrderNatAt (F n) w.1 :=
      (analyticOrderNatAt_comp_add_const (hf_an _ (by
        change α < ((w.1 + (x (φ n) : ℂ)).im : EReal) ∧ ((w.1 + (x (φ n) : ℂ)).im : EReal) < β
        simpa [S, stripSet] using hR₀_sub w.2))).symm
    simp_rw [hord, tsum_subtype R₀ (analyticOrderNatAt (F n))]
    rw [tsum_eq_sum (s := S₀) fun w hw ↦ by
      by_cases hwR : w ∈ R₀
      · rw [Set.indicator_of_mem hwR]; simp [analyticOrderNatAt,
          analyticOrderAt_eq_zero.2 (.inr (fun h0 ↦ hw (hS₀_fin.mem_toFinset.mpr ⟨hwR, h0⟩)))]
      · exact Set.indicator_of_notMem hwR _]
    exact Finset.sum_congr rfl fun w hw ↦ Set.indicator_of_mem (hS₀_fin.mem_toFinset.mp hw).1 _
  have hS_c (c : ℂ) (hc : c ∈ C) : ∃ S_c : Finset ℂ,
      (∀ w, w ∈ S_c ↔ w ∈ Metric.ball c (rad c) ∧ F n w = 0) ∧
      (∑ᶠ w ∈ Metric.ball c (rad c), analyticOrderNatAt (F n) w) =
        ∑ w ∈ S_c, analyticOrderNatAt (F n) w := by
    have hsp := hrad_spec c (hC_sub c hc)
    exact ((hF_an n).mono hsp.2.1).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hsp.1.le]) (hn_nz c hc)
  let S_c (c : ℂ) : Finset ℂ := if hc : c ∈ C then (hS_c c hc).choose else ∅
  have hsub_union : S₀ ⊆ C.biUnion S_c := fun w hw ↦ by
    obtain ⟨hwR, hw0⟩ := hS₀_fin.mem_toFinset.mp hw
    obtain ⟨c, hcC', hwc⟩ := Set.mem_iUnion₂.mp (hC'_cov hwR)
    have hcC : c ∈ C := hC'_fin.mem_toFinset.mpr hcC'
    refine Finset.mem_biUnion.mpr ⟨c, hcC, ?_⟩
    dsimp only [S_c]; split_ifs; exact ((hS_c c hcC).choose_spec.1 w).mpr ⟨hwc, hw0⟩
  have hsum_le : ∑ w ∈ S₀, analyticOrderNatAt (F n) w ≤ K_g :=
    (Finset.sum_le_sum_of_subset hsub_union).trans ((sum_biUnion_le_sum C S_c _).trans_eq
      ((Finset.sum_congr rfl fun c hc ↦ by
        dsimp only [S_c]; split_ifs; exact (hS_c c hc).choose_spec.2.symm).trans
        (Finset.sum_congr rfl fun c hc ↦ hn_cnt c hc)))
  have hlt := hx_gt (φ n); rw [hsum_eq] at hlt; have hφ_ge : n ≤ φ n := hφ.id_le n; omega

/-- Every holomorphic strip almost-periodic function not identically zero has uniformly bounded
zero multiplicity on every strictly interior closed substrip. -/
theorem exists_substrip_order_le {f : ℂ → ℂ} {α β : EReal}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | α < (z.im : EReal) ∧ (z.im : EReal) < β})
    (hf_ap : IsAlmostPeriodicOnStrip f α β)
    (hne : ∃ z₀ : ℂ, α < (z₀.im : EReal) ∧ (z₀.im : EReal) < β ∧ f z₀ ≠ 0)
    {α' β' : ℝ} (hα : α < (α' : EReal)) (hβ : (β' : EReal) < β) :
    ∃ K : ℕ, ∀ z : ℂ, α' ≤ z.im → z.im ≤ β' → analyticOrderNatAt f z ≤ K := by
  obtain ⟨K, hK⟩ := exists_substrip_uniform_zero_count_bound hf_diff hf_ap hne hα hβ
  obtain ⟨z₀, hz₀₁, hz₀₂, hfz₀⟩ := hne
  refine ⟨K, fun z hz₁ hz₂ ↦ ?_⟩
  let Rz : Set ℂ := {w : ℂ | z.re ≤ w.re ∧ w.re ≤ z.re + 1 ∧ α' ≤ w.im ∧ w.im ≤ β'}
  have hfin_zeros : {w ∈ Rz | f w = 0}.Finite :=
    (hf_diff.analyticOnNhd (isOpen_stripSet α β)).finite_setOf_mem_and_eq_zero_of_isCompact
      (convex_stripSet α β).isPreconnected ⟨hz₀₁, hz₀₂⟩ hfz₀ isCompact_rect fun w hw ↦
      ⟨lt_of_lt_of_le hα (EReal.coe_le_coe_iff.mpr hw.2.2.1),
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hw.2.2.2) hβ⟩
  have hfin_supp : (Function.support fun w : ↥Rz ↦ analyticOrderNatAt f w.1).Finite :=
    (hfin_zeros.preimage Subtype.val_injective.injOn).subset fun w hw ↦ by
      simp only [Function.mem_support, ne_eq, Set.mem_preimage, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨w.2, apply_eq_zero_of_analyticOrderNatAt_ne_zero hw⟩
  have hsum : Summable fun w : ↥Rz ↦ analyticOrderNatAt f w.1 :=
    summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun w hw ↦ by
      simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at hw; exact hw
  exact (hsum.le_tsum ⟨z, ⟨le_rfl, by linarith, hz₁, hz₂⟩⟩ fun _ _ ↦ Nat.zero_le _).trans
    (hK z.re)

/-! ### 3. Real-Line `ODE.IsBohrAlmostPeriodic` Algebra and Vanishing -/

/-- Every continuous periodic function on `ℝ` with positive period is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_periodic {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {p : ℝ} (hp : 0 < p) (hper : Function.Periodic f p) :
    ODE.IsBohrAlmostPeriodic f := by
  rw [ODE.isBohrAlmostPeriodic_iff]
  refine ⟨hf, fun ε hε ↦ ⟨p, hp, fun a ↦ ⟨(⌈a / p⌉ : ℝ) * p,
    ⟨(div_le_iff₀ hp).mp (Int.le_ceil (a / p)), ?_⟩, fun t ↦ ?_⟩⟩⟩
  · have := (mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (a / p)) hp).le
    rw [add_mul, div_mul_cancel₀ a hp.ne', one_mul] at this; exact this
  · rw [hper.int_mul ⌈a / p⌉ t, sub_self, norm_zero]; exact hε.le

/-- Any complex exponential `t ↦ c * exp (2 * π * i * γ * t)` with real frequency `γ` is Bohr
almost periodic on `ℝ`. -/
theorem isBohrAlmostPeriodic_cexp (c : ℂ) (γ : ℝ) :
    ODE.IsBohrAlmostPeriodic
      (fun t : ℝ ↦ c * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (t : ℂ))) := by
  by_cases hγ : γ = 0
  · subst hγ; simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      using ODE.isBohrAlmostPeriodic_const c
  · refine isBohrAlmostPeriodic_periodic (by fun_prop) (p := 1 / |γ|) (by positivity) fun t ↦ ?_
    have hexp_per :
        Complex.exp (2 * Real.pi * Complex.I * ((γ : ℂ) * ((1 / |γ| : ℝ) : ℂ))) = 1 := by
      by_cases hpos : 0 < γ
      · rw [abs_of_pos hpos, one_div]; push_cast
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hγ), mul_one, Complex.exp_two_pi_mul_I]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hγ), one_div, Complex.ofReal_inv,
          Complex.ofReal_neg, inv_neg, mul_neg, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hγ),
          mul_neg_one, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [show Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * ((t + 1 / |γ| : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (t : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((γ : ℂ) * ((1 / |γ| : ℝ) : ℂ))) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring, hexp_per, mul_one]

/-- Negation preserves Bohr almost periodicity on `ℝ`. -/
theorem isBohrAlmostPeriodic_neg {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ODE.IsBohrAlmostPeriodic f) :
    ODE.IsBohrAlmostPeriodic (fun t ↦ -f t) := by
  rw [ODE.isBohrAlmostPeriodic_iff] at hf ⊢
  refine ⟨hf.1.neg, fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, hrel⟩ := hf.2 ε hε
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hτ_ap⟩ := hrel a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  rw [show -f (t + τ) - -f t = -(f (t + τ) - f t) by abel, norm_neg]; exact hτ_ap t

/-- Scalar multiplication preserves Bohr almost periodicity on `ℝ`. -/
theorem isBohrAlmostPeriodic_smul {𝕜 E : Type*} [SeminormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (c : 𝕜) {f : ℝ → E}
    (hf : ODE.IsBohrAlmostPeriodic f) :
    ODE.IsBohrAlmostPeriodic (fun t ↦ c • f t) := by
  rw [ODE.isBohrAlmostPeriodic_iff] at hf ⊢
  refine ⟨continuous_const.smul hf.1, fun ε hε ↦ ?_⟩
  by_cases hc : ‖c‖ = 0
  · exact ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, fun t ↦ by
      rw [← smul_sub]; exact (norm_smul_le _ _).trans (by rw [hc, zero_mul]; exact hε.le)⟩⟩
  · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    obtain ⟨L, hL, hrel⟩ := hf.2 (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hτ_ap⟩ := hrel a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
    rw [← smul_sub]
    exact (norm_smul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hτ_ap t) hc_pos.le).trans_eq (mul_div_cancel₀ ε hc))

private lemma isBohrAlmostPeriodic_uniformContinuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ODE.IsBohrAlmostPeriodic f) : UniformContinuous f := by
  rw [ODE.isBohrAlmostPeriodic_iff] at hf; rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨L, _, hrel⟩ := hf.2 (ε / 3) (by positivity)
  obtain ⟨δ₁, hδ₁, hK_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := L + 1)).uniformContinuousOn_of_continuous
      hf.1.continuousOn) (ε / 3) (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun t₁ t₂ hdist ↦ ?_⟩
  obtain ⟨τ, hτ, hτ_ap⟩ := hrel (-t₁)
  have hdiff : |t₂ - t₁| < 1 := by
    rw [← Real.dist_eq, dist_comm]; exact hdist.trans_le (min_le_right _ _)
  have h2 : dist (f (t₁ + τ)) (f (t₂ + τ)) < ε / 3 := hK_uc _
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    _ ⟨by linarith [hτ.1, (abs_lt.mp hdiff).1], by linarith [hτ.2, (abs_lt.mp hdiff).2]⟩
    (by rw [dist_add_right]; exact hdist.trans_le (min_le_left _ _))
  linarith [dist_triangle4 (f t₁) (f (t₁ + τ)) (f (t₂ + τ)) (f t₂),
    show dist (f t₁) (f (t₁ + τ)) ≤ ε / 3 by rw [dist_comm, dist_eq_norm]; exact hτ_ap t₁,
    show dist (f (t₂ + τ)) (f t₂) ≤ ε / 3 by rw [dist_eq_norm]; exact hτ_ap t₂]

private lemma isBohrAlmostPeriodic_pair {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} (hf : ODE.IsBohrAlmostPeriodic f) (hg : ODE.IsBohrAlmostPeriodic g)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ τ ∈ Set.Icc a (a + L),
      (∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ ε₁) ∧ (∀ t : ℝ, ‖g (t + τ) - g t‖ ≤ ε₂) := by
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuous_iff.mp
    (isBohrAlmostPeriodic_uniformContinuous hf) (ε₁ / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuous_iff.mp
    (isBohrAlmostPeriodic_uniformContinuous hg) (ε₂ / 3) (by positivity)
  obtain ⟨L₁, _, hrel₁⟩ := (ODE.isBohrAlmostPeriodic_iff.mp hf).2 (ε₁ / 3) (by positivity)
  obtain ⟨L₂, _, hrel₂⟩ := (ODE.isBohrAlmostPeriodic_iff.mp hg).2 (ε₂ / 3) (by positivity)
  let IsAP (h : ℝ → E) (ε τ : ℝ) : Prop := ∀ t : ℝ, ‖h (t + τ) - h t‖ ≤ ε
  have hstep {h : ℝ → E} {ε δh : ℝ}
      (huc : ∀ x y : ℝ, dist x y < δh → dist (h x) (h y) < ε / 3) (σ ρ τ : ℝ)
      (hσ : IsAP h (ε / 3) σ) (hρ : IsAP h (ε / 3) ρ) (hclose : |(σ - ρ) - τ| < δh) :
      IsAP h ε τ := fun t ↦ by
    have h1 : ‖h (t + τ) - h (t + (σ - ρ))‖ < ε / 3 := by
      rw [← dist_eq_norm]; refine huc _ _ ?_
      rwa [Real.dist_eq, show (t + τ) - (t + (σ - ρ)) = -((σ - ρ) - τ) by ring, abs_neg]
    rw [show h (t + τ) - h t = (h (t + τ) - h (t + (σ - ρ))) +
      ((h (t + (σ - ρ)) - h (t - ρ)) - (h t - h (t - ρ))) by abel]
    linarith [norm_add_le (h (t + τ) - h (t + (σ - ρ)))
      ((h (t + (σ - ρ)) - h (t - ρ)) - (h t - h (t - ρ))),
      norm_sub_le (h (t + (σ - ρ)) - h (t - ρ)) (h t - h (t - ρ)),
      show ‖h (t + (σ - ρ)) - h (t - ρ)‖ ≤ ε / 3 by
        simpa only [show t - ρ + σ = t + (σ - ρ) by ring] using hσ (t - ρ),
      show ‖h t - h (t - ρ)‖ ≤ ε / 3 by
        simpa only [show t - ρ + ρ = t by ring] using hρ (t - ρ)]
  obtain ⟨L, hL, hrel⟩ := relDense_pair_common hδ₁ hδ₂ hrel₁ hrel₂ (hstep huc₁) (hstep huc₂)
  exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, h1, h2⟩ := hrel a; ⟨τ, Ioo_subset_Icc_self hτ, h1, h2⟩⟩

/-- Sum of two Bohr almost-periodic functions on `ℝ` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_add {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : ODE.IsBohrAlmostPeriodic f) (hg : ODE.IsBohrAlmostPeriodic g) :
    ODE.IsBohrAlmostPeriodic (fun t ↦ f t + g t) := by
  rw [ODE.isBohrAlmostPeriodic_iff]
  refine ⟨(ODE.isBohrAlmostPeriodic_iff.mp hf).1.add (ODE.isBohrAlmostPeriodic_iff.mp hg).1,
    fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, hrel⟩ := isBohrAlmostPeriodic_pair hf hg (half_pos hε) (half_pos hε)
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, h₁, h₂⟩ := hrel a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  rw [show (f (t + τ) + g (t + τ)) - (f t + g t) = (f (t + τ) - f t) + (g (t + τ) - g t) by abel]
  exact (norm_add_le _ _).trans (by linarith [h₁ t, h₂ t])

/-- Difference of two Bohr almost-periodic functions on `ℝ` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_sub {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : ODE.IsBohrAlmostPeriodic f) (hg : ODE.IsBohrAlmostPeriodic g) :
    ODE.IsBohrAlmostPeriodic (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using isBohrAlmostPeriodic_add hf (isBohrAlmostPeriodic_neg hg)

/-- Finite sum of Bohr almost-periodic functions on `ℝ` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_finset_sum {E ι : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {F : ι → ℝ → E} (hF : ∀ i ∈ s, ODE.IsBohrAlmostPeriodic (F i)) :
    ODE.IsBohrAlmostPeriodic (fun t ↦ ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ODE.isBohrAlmostPeriodic_const]
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using isBohrAlmostPeriodic_add
      (hF a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Uniform limit of Bohr almost-periodic functions on `ℝ` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_of_uniform_limit {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} [l.NeBot] {F : ι → ℝ → E} {f : ℝ → E}
    (hF : ∀ i, ODE.IsBohrAlmostPeriodic (F i)) (hlim : TendstoUniformly F f l) :
    ODE.IsBohrAlmostPeriodic f := by
  rw [ODE.isBohrAlmostPeriodic_iff]
  refine ⟨hlim.continuous
    ((Eventually.of_forall fun i ↦ (ODE.isBohrAlmostPeriodic_iff.mp (hF i)).1).frequently),
    fun ε hε ↦ ?_⟩
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformly_iff.mp hlim (ε / 3) (by positivity)).exists
  obtain ⟨L, hL, hrel⟩ := (ODE.isBohrAlmostPeriodic_iff.mp (hF i)).2 (ε / 3) (by positivity)
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hτ_ap⟩ := hrel a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  rw [show f (t + τ) - f t =
    (f (t + τ) - F i (t + τ)) + ((F i (t + τ) - F i t) + (F i t - f t)) by abel]
  linarith [norm_add_le (f (t + τ) - F i (t + τ)) ((F i (t + τ) - F i t) + (F i t - f t)),
    norm_add_le (F i (t + τ) - F i t) (F i t - f t), hτ_ap t,
    show ‖f (t + τ) - F i (t + τ)‖ < ε / 3 by rw [← dist_eq_norm]; exact hi (t + τ),
    show ‖F i t - f t‖ < ε / 3 by rw [← dist_eq_norm, dist_comm]; exact hi t]

/-- An absolutely uniformly convergent series of Bohr almost-periodic functions on `ℝ` is Bohr
almost periodic. -/
theorem isBohrAlmostPeriodic_tsum_of_norm_summable {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {ι : Type*} {F : ι → ℝ → E} {M : ι → ℝ}
    (hF : ∀ i, ODE.IsBohrAlmostPeriodic (F i)) (hM : Summable M)
    (hbd : ∀ i t, ‖F i t‖ ≤ M i) :
    ODE.IsBohrAlmostPeriodic (fun t ↦ ∑' i, F i t) :=
  isBohrAlmostPeriodic_of_uniform_limit
    (fun s ↦ isBohrAlmostPeriodic_finset_sum s fun i _ ↦ hF i) (tendstoUniformly_tsum hM hbd)

/-- Every Bohr almost-periodic function on `ℝ` with compact support vanishes identically. -/
theorem eq_zero_of_isBohrAlmostPeriodic_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ODE.IsBohrAlmostPeriodic f) (hcs : HasCompactSupport f) :
    f = 0 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  ext t₀; simp only [Pi.zero_apply]; by_contra hne
  obtain ⟨L, _, hrel⟩ :=
    (ODE.isBohrAlmostPeriodic_iff.mp hf).2 (‖f t₀‖ / 2) (half_pos (norm_pos_iff.mpr hne))
  obtain ⟨τ, hτ, hτ_ap⟩ := hrel (max R 0 - t₀ + 1)
  have houtside : t₀ + τ ∉ tsupport f := fun hmem ↦ by
    have hcb : ‖t₀ + τ‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
    rw [Real.norm_eq_abs] at hcb; linarith [hτ.1, le_max_left R 0, le_abs_self (t₀ + τ)]
  have hle := hτ_ap t₀
  rw [image_eq_zero_of_notMem_tsupport houtside, zero_sub, norm_neg] at hle
  linarith [norm_pos_iff.mpr hne]

end Papers.arxiv_2411_07190
