module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Parametric ODE Expansion for Periodic Angular Sections

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
existence, uniqueness, regularity, and uniform $O(I^2)$ Poincaré-map expansion estimates on
$[\theta_0, \theta_0 + 2\pi]$ (and $O(I)$-perturbed angular sections) for a $2\pi$-periodic scalar
ODE $\frac{dr}{d\theta} = g(r, \theta, I)$ with $g(r, \theta, 0) = 0$.

These results implement the parametric ODE perturbation step of Lemma `lem:gain_lose`
(Section 7.1 of the source paper) via `IsPicardLindelof`, Taylor/mean-value bounds, and
`intervalIntegral`.
-/

namespace Papers.arxiv_2410_08653

open scoped NNReal

public section

/-! ## First-order parameter derivative and periodic drift integral -/

/-- First-order parameter derivative $b(r, \theta) := \partial_I g(r, \theta, 0)$. -/
noncomputable def poincareCoeff (g : ℝ → ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun I ↦ g r θ I) 0

theorem poincareCoeff_def (g : ℝ → ℝ → ℝ → ℝ) :
    poincareCoeff g = fun r θ ↦ deriv (fun I ↦ g r θ I) 0 := by
  unfold poincareCoeff
  rfl

@[simp]
theorem poincareCoeff_apply (g : ℝ → ℝ → ℝ → ℝ) (r θ : ℝ) :
    poincareCoeff g r θ = deriv (fun I ↦ g r θ I) 0 := by
  unfold poincareCoeff
  rfl

/-- Average drift integral $B(r) := \int_0^{2\pi} b(r, \theta)\, d\theta$. -/
noncomputable def poincareDrift (g : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), poincareCoeff g r θ

theorem poincareDrift_def (g : ℝ → ℝ → ℝ → ℝ) :
    poincareDrift g = fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), poincareCoeff g r θ := by
  unfold poincareDrift
  rfl

@[simp]
theorem poincareDrift_apply (g : ℝ → ℝ → ℝ → ℝ) (r : ℝ) :
    poincareDrift g r = ∫ θ in (0 : ℝ)..(2 * Real.pi), poincareCoeff g r θ := by
  unfold poincareDrift
  rfl

theorem poincareCoeff_periodic {g : ℝ → ℝ → ℝ → ℝ}
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I) (r : ℝ) :
    Function.Periodic (poincareCoeff g r) (2 * Real.pi) := by
  intro θ
  simp only [poincareCoeff_apply]
  have hfun : (fun I ↦ g r (θ + 2 * Real.pi) I) = fun I ↦ g r θ I := by
    funext I
    exact hg_per r θ I
  rw [hfun]

theorem integral_poincareCoeff_eq_poincareDrift {g : ℝ → ℝ → ℝ → ℝ}
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I) (r θ₀ : ℝ) :
    ∫ θ in θ₀..(θ₀ + 2 * Real.pi), poincareCoeff g r θ = poincareDrift g r := by
  rw [poincareDrift_apply]
  have h := (poincareCoeff_periodic hg_per r).intervalIntegral_add_eq θ₀ 0
  simpa only [zero_add] using h

/-! ## Private analytic helpers on the periodic strip -/

private lemma strip_isOpen (rMin rMax I₀ : ℝ) :
    IsOpen (Set.Ioo rMin rMax ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-I₀) I₀) :=
  isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)

private lemma box_subset_strip {rMin rMax I₀ rA rB δ₀ I₁ : ℝ}
    (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax) (hI₁ : I₁ ∈ Set.Ioo 0 I₀) :
    Set.Icc (rA - δ₀) (rB + δ₀) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-I₁) I₁ ⊆
      Set.Ioo rMin rMax ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-I₀) I₀ := by
  intro z hz
  refine ⟨⟨lt_of_lt_of_le hrMin hz.1.1, lt_of_le_of_lt hz.1.2 hrMax⟩, Set.mem_univ _, ?_⟩
  exact ⟨lt_of_lt_of_le (neg_lt_neg hI₁.2) hz.2.2.1, lt_of_le_of_lt hz.2.2.2 hI₁.2⟩

private lemma mem_strip_of_box {rMin rMax I₀ rA rB δ₀ I₁ r θ I : ℝ}
    (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax) (hI₁ : I₁ ∈ Set.Ioo 0 I₀)
    (hr : r ∈ Set.Icc (rA - δ₀) (rB + δ₀)) (hI : I ∈ Set.Icc (-I₁) I₁) :
    (r, θ, I) ∈ Set.Ioo rMin rMax ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-I₀) I₀ :=
  ⟨⟨lt_of_lt_of_le hrMin hr.1, lt_of_le_of_lt hr.2 hrMax⟩, Set.mem_univ _,
    ⟨lt_of_lt_of_le (neg_lt_neg hI₁.2) hI.1, lt_of_le_of_lt hI.2 hI₁.2⟩⟩

private lemma poincareCoeff_continuous {rMin rMax I₀ r : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hr : r ∈ Set.Ioo rMin rMax) (hI₀ : 0 < I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀)) :
    Continuous (poincareCoeff g r) := by
  have hS_open := strip_isOpen rMin rMax I₀
  have hGf : ContDiffOn ℝ 1
      (fderiv ℝ (fun w : ℝ × ℝ × ℝ ↦ g w.1 w.2.1 w.2.2))
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀) :=
    hg_contDiff.fderiv_of_isOpen hS_open (by norm_num)
  have hGI_cont : ContinuousOn
      (fun z ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ ↦ g w.1 w.2.1 w.2.2) z (0, 0, 1))
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀) :=
    hGf.continuousOn.clm_apply continuousOn_const
  have h0S : (0 : ℝ) ∈ Set.Ioo (-I₀) I₀ := ⟨neg_lt_zero.mpr hI₀, hI₀⟩
  have hmaps : Set.MapsTo (fun θ : ℝ ↦ (r, θ, (0 : ℝ))) Set.univ
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀) :=
    fun θ _ ↦ ⟨hr, Set.mem_univ _, h0S⟩
  have hpath : Continuous (fun θ : ℝ ↦ (r, θ, (0 : ℝ))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have heq : (fun θ ↦ poincareCoeff g r θ) =
      fun θ ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ ↦ g w.1 w.2.1 w.2.2) (r, θ, 0) (0, 0, 1) := by
    funext θ
    have hz : (r, θ, (0 : ℝ)) ∈ Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀ :=
      ⟨hr, Set.mem_univ _, h0S⟩
    have hdiff : DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ ↦ g w.1 w.2.1 w.2.2) (r, θ, 0) :=
      (hg_contDiff.contDiffAt (hS_open.mem_nhds hz)).differentiableAt (by norm_num)
    have hpa : HasDerivAt (fun I' : ℝ ↦ (r, θ, I')) (0, 0, 1) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) r).prodMk
        ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ)))
    have hd : HasDerivAt (fun I' ↦ g r θ I')
        (fderiv ℝ (fun w : ℝ × ℝ × ℝ ↦ g w.1 w.2.1 w.2.2) (r, θ, 0) (0, 0, 1)) 0 := by
      simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpa
    exact hd.deriv
  change Continuous (fun θ ↦ poincareCoeff g r θ)
  rw [heq]
  exact hGI_cont.comp_continuous hpath (fun θ ↦ hmaps (Set.mem_univ θ))

private lemma exists_uniform_ode_bounds {rMin rMax I₀ rA rB δ₀ I₁ : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI₀ : 0 < I₀) (hI₁ : I₁ ∈ Set.Ioo 0 I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I)
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0) :
    ∃ L_r M₁ M₂ L_b : ℝ≥0,
      (∀ θ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
        LipschitzOnWith L_r (fun r ↦ g r θ I) (Set.Icc (rA - δ₀) (rB + δ₀))) ∧
      (∀ r ∈ Set.Icc (rA - δ₀) (rB + δ₀), ∀ θ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
        |g r θ I| ≤ (M₁ : ℝ) * |I|) ∧
      (∀ r ∈ Set.Icc (rA - δ₀) (rB + δ₀), ∀ θ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
        |g r θ I - I * poincareCoeff g r θ| ≤ (M₂ : ℝ) / 2 * I ^ 2) ∧
      (∀ r ∈ Set.Icc (rA - δ₀) (rB + δ₀), ∀ r₀ ∈ Set.Icc (rA - δ₀) (rB + δ₀), ∀ θ : ℝ,
        |poincareCoeff g r θ - poincareCoeff g r₀ θ| ≤ (L_b : ℝ) * |r - r₀|) := by
  let S : Set (ℝ × ℝ × ℝ) :=
    Set.Ioo rMin rMax ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-I₀) I₀
  let G : ℝ × ℝ × ℝ → ℝ := fun z ↦ g z.1 z.2.1 z.2.2
  have hS_open : IsOpen S := strip_isOpen rMin rMax I₀
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (rA - δ₀) (rB + δ₀) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-I₁) I₁
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_sub : K ⊆ S := box_subset_strip hrMin hrMax hI₁
  let Gr : ℝ × ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z (1, 0, 0)
  let GI : ℝ × ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z (0, 0, 1)
  have hGf_cd : ContDiffOn ℝ 1 (fderiv ℝ G) S :=
    hg_contDiff.fderiv_of_isOpen hS_open (by norm_num)
  have hGr_cont : ContinuousOn Gr S :=
    hGf_cd.continuousOn.clm_apply continuousOn_const
  have hGI_cd : ContDiffOn ℝ 1 GI S := hGf_cd.clm_apply contDiffOn_const
  have hGIf_cont : ContinuousOn (fderiv ℝ GI) S :=
    hGI_cd.continuousOn_fderiv_of_isOpen hS_open le_rfl
  let GII : ℝ × ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ GI z (0, 0, 1)
  let GrI : ℝ × ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ GI z (1, 0, 0)
  obtain ⟨Cr, hCr⟩ := hK_compact.exists_bound_of_continuousOn (hGr_cont.mono hK_sub)
  obtain ⟨C1, hC1⟩ := hK_compact.exists_bound_of_continuousOn (hGI_cd.continuousOn.mono hK_sub)
  obtain ⟨C2, hC2⟩ :=
    hK_compact.exists_bound_of_continuousOn ((hGIf_cont.clm_apply continuousOn_const).mono hK_sub)
  obtain ⟨Cb, hCb⟩ :=
    hK_compact.exists_bound_of_continuousOn ((hGIf_cont.clm_apply continuousOn_const).mono hK_sub)
  let L_r : ℝ≥0 := ⟨max Cr 0, le_max_right _ _⟩
  let M₁ : ℝ≥0 := ⟨max C1 0, le_max_right _ _⟩
  let M₂ : ℝ≥0 := ⟨max C2 0, le_max_right _ _⟩
  let L_b : ℝ≥0 := ⟨max Cb 0, le_max_right _ _⟩
  have hS_deriv_r : ∀ r θ I, (r, θ, I) ∈ S →
      HasDerivAt (fun r' ↦ g r' θ I) (Gr (r, θ, I)) r := by
    intro r θ I hz
    have hdiff : DifferentiableAt ℝ G (r, θ, I) :=
      (hg_contDiff.contDiffAt (hS_open.mem_nhds hz)).differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun r' : ℝ ↦ (r', θ, I)) (1, 0, 0) r :=
      (hasDerivAt_id r).prodMk ((hasDerivAt_const r θ).prodMk (hasDerivAt_const r I))
    simpa [G, Gr, Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt r hpath
  have hS_deriv_I : ∀ r θ I, (r, θ, I) ∈ S →
      HasDerivAt (fun I' ↦ g r θ I') (GI (r, θ, I)) I := by
    intro r θ I hz
    have hdiff : DifferentiableAt ℝ G (r, θ, I) :=
      (hg_contDiff.contDiffAt (hS_open.mem_nhds hz)).differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun I' : ℝ ↦ (r, θ, I')) (0, 0, 1) I :=
      (hasDerivAt_const I r).prodMk ((hasDerivAt_const I θ).prodMk (hasDerivAt_id I))
    simpa [G, GI, Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt I hpath
  have hS_deriv2_I : ∀ r θ I, (r, θ, I) ∈ S →
      iteratedDeriv 2 (fun I' ↦ g r θ I') I = GII (r, θ, I) := by
    intro r θ I hz
    have heq : (deriv (fun I' ↦ g r θ I')) =ᶠ[nhds I] (fun I' ↦ GI (r, θ, I')) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz.2.2] with I' hI'
      exact (hS_deriv_I r θ I' ⟨hz.1, hz.2.1, hI'⟩).deriv
    have hGI_diff : DifferentiableAt ℝ GI (r, θ, I) :=
      (hGI_cd.contDiffAt (hS_open.mem_nhds hz)).differentiableAt one_ne_zero
    have hpath : HasDerivAt (fun I' : ℝ ↦ (r, θ, I')) (0, 0, 1) I :=
      (hasDerivAt_const I r).prodMk ((hasDerivAt_const I θ).prodMk (hasDerivAt_id I))
    have hdGI : HasDerivAt (fun I' ↦ GI (r, θ, I')) (GII (r, θ, I)) I := by
      simpa [GII, Function.comp_def] using hGI_diff.hasFDerivAt.comp_hasDerivAt I hpath
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
    exact hdGI.deriv
  have hS_deriv_b : ∀ r θ, r ∈ Set.Ioo rMin rMax →
      HasDerivAt (fun r' ↦ poincareCoeff g r' θ) (GrI (r, θ, 0)) r := by
    intro r θ hr
    have hz0 : (r, θ, (0 : ℝ)) ∈ S := ⟨hr, Set.mem_univ _, ⟨neg_lt_zero.mpr hI₀, hI₀⟩⟩
    have heq : (fun r' ↦ poincareCoeff g r' θ) =ᶠ[nhds r] (fun r' ↦ GI (r', θ, 0)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with r' hr'
      exact (hS_deriv_I r' θ 0 ⟨hr', Set.mem_univ _, ⟨neg_lt_zero.mpr hI₀, hI₀⟩⟩).deriv
    have hGI_diff : DifferentiableAt ℝ GI (r, θ, 0) :=
      (hGI_cd.contDiffAt (hS_open.mem_nhds hz0)).differentiableAt one_ne_zero
    have hpath : HasDerivAt (fun r' : ℝ ↦ (r', θ, (0 : ℝ))) (1, 0, 0) r :=
      (hasDerivAt_id r).prodMk ((hasDerivAt_const r θ).prodMk (hasDerivAt_const r (0 : ℝ)))
    have hd : HasDerivAt (fun r' ↦ GI (r', θ, 0)) (GrI (r, θ, 0)) r := by
      simpa [GrI, Function.comp_def] using hGI_diff.hasFDerivAt.comp_hasDerivAt r hpath
    exact hd.congr_of_eventuallyEq heq
  refine ⟨L_r, M₁, M₂, L_b, ?_, ?_, ?_, ?_⟩
  · intro θ I hI
    apply (convex_Icc (rA - δ₀) (rB + δ₀)).lipschitzOnWith_of_nnNorm_deriv_le
    · exact fun r hr ↦
        (hS_deriv_r r θ I (mem_strip_of_box hrMin hrMax hI₁ hr hI)).differentiableAt
    · intro r hr
      have hper : Function.Periodic (fun θ' ↦ deriv (fun r' ↦ g r' θ' I) r) (2 * Real.pi) := by
        intro θ'
        have hfun : (fun r' ↦ g r' (θ' + 2 * Real.pi) I) = fun r' ↦ g r' θ' I := by
          funext r'; exact hg_per r' θ' I
        simp [hfun]
      obtain ⟨θ', hθ', heqθ⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
      have hmemK : (r, θ', I) ∈ K := ⟨hr, ⟨hθ'.1, le_of_lt hθ'.2⟩, hI⟩
      change ‖deriv (fun r' ↦ g r' θ I) r‖₊ ≤ L_r
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, heqθ,
        (hS_deriv_r r θ' I (hK_sub hmemK)).deriv]
      exact (hCr (r, θ', I) hmemK).trans (le_max_left Cr 0)
  · intro r hr θ I hI
    have hdI : ∀ s ∈ Set.Icc (-I₁) I₁, DifferentiableAt ℝ (fun I' ↦ g r θ I') s := fun s hs ↦
      (hS_deriv_I r θ s (mem_strip_of_box hrMin hrMax hI₁ hr hs)).differentiableAt
    have hbd : ∀ s ∈ Set.Icc (-I₁) I₁, ‖deriv (fun I' ↦ g r θ I') s‖ ≤ (M₁ : ℝ) := by
      intro s hs
      have hper : Function.Periodic (fun θ' ↦ deriv (fun I' ↦ g r θ' I') s) (2 * Real.pi) := by
        intro θ'
        have hfun : (fun I' ↦ g r (θ' + 2 * Real.pi) I') = fun I' ↦ g r θ' I' := by
          funext I'; exact hg_per r θ' I'
        simp [hfun]
      obtain ⟨θ', hθ', heqθ⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
      have hmemK : (r, θ', s) ∈ K := ⟨hr, ⟨hθ'.1, le_of_lt hθ'.2⟩, hs⟩
      rw [heqθ, (hS_deriv_I r θ' s (hK_sub hmemK)).deriv]
      exact (hC1 (r, θ', s) hmemK).trans (le_max_left C1 0)
    have h0 : (0 : ℝ) ∈ Set.Icc (-I₁) I₁ := ⟨neg_nonpos.mpr (le_of_lt hI₁.1), le_of_lt hI₁.1⟩
    have hmvt := (convex_Icc (-I₁) I₁).norm_image_sub_le_of_norm_deriv_le hdI hbd h0 hI
    have hrS : r ∈ Set.Ioo rMin rMax :=
      ⟨lt_of_lt_of_le hrMin hr.1, lt_of_le_of_lt hr.2 hrMax⟩
    simpa [hg_zero r hrS θ] using hmvt
  · intro r hr θ I hI
    by_cases hIzero : I = 0
    · subst hIzero
      have hrS : r ∈ Set.Ioo rMin rMax :=
        ⟨lt_of_lt_of_le hrMin hr.1, lt_of_le_of_lt hr.2 hrMax⟩
      simp [hg_zero r hrS θ]
    · have h0ne : (0 : ℝ) ≠ I := Ne.symm hIzero
      have h0 : (0 : ℝ) ∈ Set.Icc (-I₁) I₁ := ⟨neg_nonpos.mpr (le_of_lt hI₁.1), le_of_lt hI₁.1⟩
      have hu_sub : Set.uIcc (0 : ℝ) I ⊆ Set.Icc (-I₁) I₁ := Set.uIcc_subset_Icc h0 hI
      have hcd : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (fun I' ↦ g r θ I') (Set.uIcc 0 I) := by
        have hpath : ContDiff ℝ 2 (fun I' : ℝ ↦ (r, θ, I')) :=
          contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
        have hmaps : Set.MapsTo (fun I' : ℝ ↦ (r, θ, I')) (Set.uIcc 0 I) S :=
          fun I' hI' ↦ mem_strip_of_box hrMin hrMax hI₁ hr (hu_sub hI')
        simpa [G, Function.comp_def] using hg_contDiff.comp hpath.contDiffOn hmaps
      obtain ⟨s', hs', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h0ne hcd
      have hs'_box : s' ∈ Set.Icc (-I₁) I₁ := hu_sub (Set.Ioo_subset_Icc_self hs')
      have hdif0 : DifferentiableAt ℝ (fun I' ↦ g r θ I') 0 :=
        (hS_deriv_I r θ 0 (mem_strip_of_box hrMin hrMax hI₁ hr h0)).differentiableAt
      have htaylor : taylorWithinEval (fun I' ↦ g r θ I') 1 (Set.uIcc 0 I) 0 I =
          I * poincareCoeff g r θ := by
        have hrS : r ∈ Set.Ioo rMin rMax :=
          ⟨lt_of_lt_of_le hrMin hr.1, lt_of_le_of_lt hr.2 hrMax⟩
        rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
          hdif0.derivWithin ((uniqueDiffOn_uIcc h0ne).uniqueDiffWithinAt Set.left_mem_uIcc),
          hg_zero r hrS θ]
        simp [poincareCoeff_apply, mul_comm]
      have hper : Function.Periodic
          (fun θ' ↦ iteratedDeriv 2 (fun I' ↦ g r θ' I') s') (2 * Real.pi) := by
        intro θ'
        have hfun : (fun I' ↦ g r (θ' + 2 * Real.pi) I') = fun I' ↦ g r θ' I' := by
          funext I'; exact hg_per r θ' I'
        simp [hfun]
      obtain ⟨θ', hθ', heqθ⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
      have hmemK : (r, θ', s') ∈ K := ⟨hr, ⟨hθ'.1, le_of_lt hθ'.2⟩, hs'_box⟩
      have hbd2 : |iteratedDeriv 2 (fun I' ↦ g r θ I') s'| ≤ (M₂ : ℝ) := by
        rw [heqθ, hS_deriv2_I r θ' s' (hK_sub hmemK)]
        exact (hC2 (r, θ', s') hmemK).trans (le_max_left C2 0)
      rw [htaylor] at hrem
      rw [hrem]
      simp only [Nat.reduceAdd, sub_zero, Nat.factorial_two, Nat.cast_ofNat]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
      calc |iteratedDeriv 2 (fun I' ↦ g r θ I') s'| * I ^ 2 / 2
          ≤ (M₂ : ℝ) * I ^ 2 / 2 := by gcongr
        _ = (M₂ : ℝ) / 2 * I ^ 2 := by ring
  · intro r hr r₀ hr₀ θ
    have hd : ∀ r' ∈ Set.Icc (rA - δ₀) (rB + δ₀),
        DifferentiableAt ℝ (fun t ↦ poincareCoeff g t θ) r' := by
      intro r' hr'
      exact (hS_deriv_b r' θ
        ⟨lt_of_lt_of_le hrMin hr'.1, lt_of_le_of_lt hr'.2 hrMax⟩).differentiableAt
    have hbd : ∀ r' ∈ Set.Icc (rA - δ₀) (rB + δ₀),
        ‖deriv (fun t ↦ poincareCoeff g t θ) r'‖ ≤ (L_b : ℝ) := by
      intro r' hr'
      have hper : Function.Periodic
          (fun θ' ↦ deriv (fun t ↦ poincareCoeff g t θ') r') (2 * Real.pi) := by
        intro θ'
        have hfun : (fun t ↦ poincareCoeff g t (θ' + 2 * Real.pi)) =
            fun t ↦ poincareCoeff g t θ' := by
          funext t; exact poincareCoeff_periodic hg_per t θ'
        exact congrArg (fun f ↦ deriv f r') hfun
      obtain ⟨θ', hθ', heqθ⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
      have h0_box : (0 : ℝ) ∈ Set.Icc (-I₁) I₁ :=
        ⟨neg_nonpos.mpr (le_of_lt hI₁.1), le_of_lt hI₁.1⟩
      have hmemK : (r', θ', (0 : ℝ)) ∈ K := ⟨hr', ⟨hθ'.1, le_of_lt hθ'.2⟩, h0_box⟩
      have hr'S : r' ∈ Set.Ioo rMin rMax :=
        ⟨lt_of_lt_of_le hrMin hr'.1, lt_of_le_of_lt hr'.2 hrMax⟩
      rw [heqθ, (hS_deriv_b r' θ' hr'S).deriv]
      exact (hCb (r', θ', 0) hmemK).trans (le_max_left Cb 0)
    exact (convex_Icc (rA - δ₀) (rB + δ₀)).norm_image_sub_le_of_norm_deriv_le hd hbd hr₀ hr

private lemma hasDerivWithinAt_Icc_to_Ici {f : ℝ → ℝ} {f' : ℝ → ℝ} {a b θ : ℝ}
    (hf : HasDerivWithinAt f (f' θ) (Set.Icc a b) θ) (hθ : θ ∈ Set.Ico a b) :
    HasDerivWithinAt f (f' θ) (Set.Ici θ) θ := by
  have hmem : Set.Icc a b ∈ nhdsWithin θ (Set.Ici θ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hθ.2, fun _ hx ↦ ⟨hθ.1.trans hx.2, le_of_lt hx.1⟩⟩
  exact hf.mono_of_mem_nhdsWithin hmem

private lemma poincareODE_increment_le {g : ℝ → ℝ → ℝ → ℝ} {rA rB δ₀ M₁ I a b : ℝ}
    {rHat : ℝ → ℝ}
    (hM₁ : ∀ r ∈ Set.Icc (rA - δ₀) (rB + δ₀), ∀ θ : ℝ, |g r θ I| ≤ M₁ * |I|)
    (hstay : ∀ θ ∈ Set.uIcc a b, rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀))
    (hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.uIcc a b) θ) :
    |rHat b - rHat a| ≤ M₁ * |I| * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hstay hderiv
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
      (fun θ hθ ↦ hM₁ (rHat θ) (hstay θ ⟨hθ.1, le_of_lt hθ.2⟩) θ) b ⟨hab, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmvt
  · rw [Set.uIcc_of_ge hba] at hstay hderiv
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
      (fun θ hθ ↦ hM₁ (rHat θ) (hstay θ ⟨hθ.1, le_of_lt hθ.2⟩) θ) a ⟨hba, le_rfl⟩
    rw [abs_sub_comm (rHat b) (rHat a), abs_sub_comm b a]
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hba)] using hmvt

/-! ## Existence, uniqueness, and regularity of parametric ODE solutions -/

/-- Two solutions of $dr/d\theta = g(r, \theta, I)$ on $[\theta_0, \theta_1]$ remaining in
$[r_A - \delta_0, r_B + \delta_0]$ with equal initial value at $\theta_0$ coincide on
$[\theta_0, \theta_1]$. -/
theorem poincareODE_sol_unique {rMin rMax I₀ rA rB δ₀ θ₀ θ₁ I : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ} {rHat₁ rHat₂ : ℝ → ℝ}
    (hrAB : rA ≤ rB) (hδ₀ : 0 < δ₀) (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI₀ : 0 < I₀) (hI : I ∈ Set.Ioo (-I₀) I₀) (hθ : θ₀ ≤ θ₁)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I', g r (θ + 2 * Real.pi) I' = g r θ I')
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0)
    (hr1_init : rHat₁ θ₀ = rHat₂ θ₀)
    (hr1_stay : ∀ θ ∈ Set.Icc θ₀ θ₁, rHat₁ θ ∈ Set.Icc (rA - δ₀) (rB + δ₀))
    (hr1_deriv : ∀ θ ∈ Set.Icc θ₀ θ₁,
      HasDerivWithinAt rHat₁ (g (rHat₁ θ) θ I) (Set.Icc θ₀ θ₁) θ)
    (hr2_stay : ∀ θ ∈ Set.Icc θ₀ θ₁, rHat₂ θ ∈ Set.Icc (rA - δ₀) (rB + δ₀))
    (hr2_deriv : ∀ θ ∈ Set.Icc θ₀ θ₁,
      HasDerivWithinAt rHat₂ (g (rHat₂ θ) θ I) (Set.Icc θ₀ θ₁) θ) :
    Set.EqOn rHat₁ rHat₂ (Set.Icc θ₀ θ₁) := by
  let _ := hrAB
  let _ := hδ₀
  rcases eq_or_lt_of_le hθ with rfl | _
  · intro θ hθmem
    rw [Set.Icc_self, Set.mem_singleton_iff] at hθmem
    subst hθmem
    exact hr1_init
  · set I₁ := (|I| + I₀) / 2
    have hIabs : |I| < I₀ := abs_lt.mpr hI
    have hI₁ : I₁ ∈ Set.Ioo 0 I₀ := ⟨by dsimp [I₁]; positivity, by dsimp [I₁]; linarith⟩
    have hI_box : I ∈ Set.Icc (-I₁) I₁ := by
      have h1 : |I| ≤ I₁ := by dsimp [I₁]; linarith [hIabs]
      exact ⟨by linarith [neg_abs_le I], by linarith [le_abs_self I]⟩
    obtain ⟨L_r, _, _, _, hLip, _, _, _⟩ :=
      exists_uniform_ode_bounds hrMin hrMax hI₀ hI₁ hg_contDiff hg_per hg_zero
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun θ r ↦ g r θ I) (s := fun _ ↦ Set.Icc (rA - δ₀) (rB + δ₀)) (K := L_r)
      (fun θ _ ↦ hLip θ I hI_box)
      (HasDerivWithinAt.continuousOn hr1_deriv)
      (fun θ hθ' ↦ hasDerivWithinAt_Icc_to_Ici
        (f' := fun t ↦ g (rHat₁ t) t I) (hr1_deriv θ (Set.Ico_subset_Icc_self hθ')) hθ')
      (fun θ hθ' ↦ hr1_stay θ (Set.Ico_subset_Icc_self hθ'))
      (HasDerivWithinAt.continuousOn hr2_deriv)
      (fun θ hθ' ↦ hasDerivWithinAt_Icc_to_Ici
        (f' := fun t ↦ g (rHat₂ t) t I) (hr2_deriv θ (Set.Ico_subset_Icc_self hθ')) hθ')
      (fun θ hθ' ↦ hr2_stay θ (Set.Ico_subset_Icc_self hθ'))
      hr1_init

/-- Any solution of $dr/d\theta = g(r, \theta, I)$ on $[\theta_0, \theta_1]$ remaining in
$[r_A - \delta_0, r_B + \delta_0]$ is $C^2$ on $[\theta_0, \theta_1]$. -/
theorem contDiffOn_two_of_poincareODE_sol {rMin rMax I₀ rA rB δ₀ θ₀ θ₁ I : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ} {rHat : ℝ → ℝ}
    (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI : I ∈ Set.Ioo (-I₀) I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hstay : ∀ θ ∈ Set.Icc θ₀ θ₁, rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀))
    (hderiv : ∀ θ ∈ Set.Icc θ₀ θ₁,
      HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.Icc θ₀ θ₁) θ) :
    ContDiffOn ℝ 2 rHat (Set.Icc θ₀ θ₁) := by
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1, I))
      (Set.Icc θ₀ θ₁ ×ˢ Set.Icc (rA - δ₀) (rB + δ₀))
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀) :=
    fun _ hp ↦ ⟨⟨lt_of_lt_of_le hrMin hp.2.1, lt_of_le_of_lt hp.2.2 hrMax⟩, Set.mem_univ _, hI⟩
  have hpath : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.2, p.1, I)) :=
    contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)
  have hvf : ContDiffOn ℝ 2 (Function.uncurry (fun θ r ↦ g r θ I))
      (Set.Icc θ₀ θ₁ ×ˢ Set.Icc (rA - δ₀) (rB + δ₀)) :=
    hg_contDiff.comp hpath.contDiffOn hmaps
  exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (2 : ℕ∞)) hvf hderiv hstay

/-- General existence and uniqueness of a $C^1$ solution on $[\theta_0, \theta_0 + T]$ for
arbitrary horizon $T > 0$ via `IsPicardLindelof`. -/
theorem existsUnique_parametricODE_sol {rMin rMax I₀ rA rB δ₀ T : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hrAB : rA ≤ rB) (hδ₀ : 0 < δ₀) (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI₀ : 0 < I₀) (hT : 0 < T)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I)
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0) :
    ∃ I₁ ∈ Set.Ioo 0 I₀, ∀ r₀ ∈ Set.Icc rA rB, ∀ θ₀ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
      ∃ rHat : ℝ → ℝ,
        (rHat θ₀ = r₀ ∧
         ContDiffOn ℝ 1 rHat (Set.Icc θ₀ (θ₀ + T)) ∧
         (∀ θ ∈ Set.Icc θ₀ (θ₀ + T), rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) ∧
         (∀ θ ∈ Set.Icc θ₀ (θ₀ + T),
           HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.Icc θ₀ (θ₀ + T)) θ)) ∧
        (∀ rHat' : ℝ → ℝ, rHat' θ₀ = r₀ →
          (∀ θ ∈ Set.Icc θ₀ (θ₀ + T), rHat' θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) →
          (∀ θ ∈ Set.Icc θ₀ (θ₀ + T),
            HasDerivWithinAt rHat' (g (rHat' θ) θ I) (Set.Icc θ₀ (θ₀ + T)) θ) →
          Set.EqOn rHat' rHat (Set.Icc θ₀ (θ₀ + T))) := by
  set Iref := I₀ / 2
  have hIref : Iref ∈ Set.Ioo 0 I₀ := ⟨half_pos hI₀, half_lt_self hI₀⟩
  obtain ⟨L_r, M₁, _, _, hLip, hBound, _, _⟩ :=
    exists_uniform_ode_bounds hrMin hrMax hI₀ hIref hg_contDiff hg_per hg_zero
  set I₁ := min Iref (δ₀ / (2 * ((M₁ : ℝ) + 1) * T))
  have hI₁_pos : 0 < I₁ := lt_min hIref.1 (by positivity)
  have hI₁_lt : I₁ < I₀ := lt_of_le_of_lt (min_le_left _ _) hIref.2
  refine ⟨I₁, ⟨hI₁_pos, hI₁_lt⟩, fun r₀ hr₀ θ₀ I hI ↦ ?_⟩
  have hI_ref : I ∈ Set.Icc (-Iref) Iref := by
    have hle : I₁ ≤ Iref := min_le_left _ _
    exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hI_strip : I ∈ Set.Ioo (-I₀) I₀ :=
    ⟨lt_of_lt_of_le (neg_lt_neg hI₁_lt) hI.1, lt_of_le_of_lt hI.2 hI₁_lt⟩
  set x₀ := (rA + rB) / 2
  set rInit : ℝ≥0 := ⟨(rB - rA) / 2, by linarith⟩
  set aRad : ℝ≥0 := ⟨(rB - rA) / 2 + δ₀, by linarith⟩
  set L_I : ℝ≥0 := M₁ * ⟨|I|, abs_nonneg I⟩
  have hr₀_ball : r₀ ∈ Metric.closedBall x₀ rInit := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
    change _ ≤ (rB - rA) / 2 ∧ _ ≤ (rB - rA) / 2
    dsimp [x₀]
    constructor <;> linarith [hr₀.1, hr₀.2]
  have haRad : (aRad : ℝ) = (rB - rA) / 2 + δ₀ := rfl
  have hrInit : (rInit : ℝ) = (rB - rA) / 2 := rfl
  have hLI : (L_I : ℝ) = (M₁ : ℝ) * |I| := rfl
  have hball_eq : Metric.closedBall x₀ (aRad : ℝ) = Set.Icc (rA - δ₀) (rB + δ₀) := by
    ext r
    simp only [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff, Set.mem_Icc]
    rw [haRad]
    dsimp [x₀]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hPL : IsPicardLindelof (fun θ r ↦ g r θ I)
      (⟨θ₀, ⟨le_rfl, by linarith⟩⟩ : Set.Icc θ₀ (θ₀ + T)) x₀ aRad rInit L_I L_r := by
    refine ⟨fun θ _ ↦ ?_, fun r hr ↦ ?_, fun θ _ r hr ↦ ?_, ?_⟩
    · rw [hball_eq]; exact hLip θ I hI_ref
    · rw [hball_eq] at hr
      have hmaps : Set.MapsTo (fun θ' : ℝ ↦ (r, θ', I)) (Set.Icc θ₀ (θ₀ + T))
          (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀) :=
        fun θ' _ ↦ mem_strip_of_box hrMin hrMax hIref hr hI_ref
      have hpath : ContinuousOn (fun θ' : ℝ ↦ (r, θ', I)) (Set.Icc θ₀ (θ₀ + T)) :=
        continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)
      exact hg_contDiff.continuousOn.comp hpath hmaps
    · rw [hball_eq] at hr
      rw [Real.norm_eq_abs, hLI]
      exact hBound r hr θ I hI_ref
    · have hmax : max ((θ₀ + T) - θ₀) (θ₀ - θ₀) = T := by simp [le_of_lt hT]
      have hI_abs : |I| ≤ I₁ := abs_le.mpr hI
      have hI₁_bound : I₁ ≤ δ₀ / (2 * ((M₁ : ℝ) + 1) * T) := min_le_right _ _
      have hmul : (L_I : ℝ) * T ≤ δ₀ := by
        calc (L_I : ℝ) * T = (M₁ : ℝ) * |I| * T := by rw [hLI]
          _ ≤ ((M₁ : ℝ) + 1) * I₁ * T := by gcongr; linarith [NNReal.coe_nonneg M₁]
          _ ≤ ((M₁ : ℝ) + 1) * (δ₀ / (2 * ((M₁ : ℝ) + 1) * T)) * T := by gcongr
          _ = δ₀ / 2 := by
              have hne1 : (M₁ : ℝ) + 1 ≠ 0 := by positivity
              have hne2 : T ≠ 0 := ne_of_gt hT
              field_simp
          _ ≤ δ₀ := by linarith
      rw [hmax, haRad, hrInit]
      linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hr₀_ball
  let rHat : ℝ → ℝ := α.compProj
  have hrHat_init : rHat θ₀ = r₀ := by
    change α.compProj (⟨θ₀, ⟨le_rfl, by linarith⟩⟩ : Set.Icc θ₀ (θ₀ + T)).1 = r₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hrHat_stay : ∀ θ ∈ Set.Icc θ₀ (θ₀ + T), rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀) := by
    intro θ _; rw [← hball_eq]; exact α.compProj_mem_closedBall hPL.mul_max_le
  have hrHat_deriv : ∀ θ ∈ Set.Icc θ₀ (θ₀ + T),
      HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.Icc θ₀ (θ₀ + T)) θ := by
    intro θ ht
    have ht₀ : θ₀ ∈ Set.Icc θ₀ (θ₀ + T) := ⟨le_rfl, by linarith⟩
    have hpic := ODE.hasDerivWithinAt_picard_Icc ht₀ hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      r₀ ht
    refine hpic.congr_of_mem (fun θ' ht' ↦ ?_) ht
    change α.compProj θ' = ODE.picard (fun θ r ↦ g r θ I) θ₀ r₀ α.compProj θ'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hrHat_c1 : ContDiffOn ℝ 1 rHat (Set.Icc θ₀ (θ₀ + T)) :=
    (contDiffOn_two_of_poincareODE_sol hrMin hrMax hI_strip hg_contDiff hrHat_stay
      hrHat_deriv).of_le (by norm_num)
  refine ⟨rHat, ⟨hrHat_init, hrHat_c1, hrHat_stay, hrHat_deriv⟩, ?_⟩
  intro rHat' hr'_init hr'_stay hr'_deriv
  exact poincareODE_sol_unique hrAB hδ₀ hrMin hrMax hI₀ hI_strip (by linarith) hg_contDiff
    hg_per hg_zero (hr'_init.trans hrHat_init.symm) hr'_stay hr'_deriv hrHat_stay hrHat_deriv

/-- Existence and uniqueness of a $C^1$ solution on $[\theta_0, \theta_0 + 2\pi]$ remaining in
$[r_A - \delta_0, r_B + \delta_0]$ via `IsPicardLindelof`. -/
theorem existsUnique_poincareODE_sol {rMin rMax I₀ rA rB δ₀ : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hrAB : rA ≤ rB) (hδ₀ : 0 < δ₀) (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI₀ : 0 < I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I)
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0) :
    ∃ I₁ ∈ Set.Ioo 0 I₀, ∀ r₀ ∈ Set.Icc rA rB, ∀ θ₀ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
      ∃ rHat : ℝ → ℝ,
        (rHat θ₀ = r₀ ∧
         ContDiffOn ℝ 1 rHat (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) ∧
         (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) ∧
         (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi),
           HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) θ)) ∧
        (∀ rHat' : ℝ → ℝ, rHat' θ₀ = r₀ →
          (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), rHat' θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) →
          (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi),
            HasDerivWithinAt rHat' (g (rHat' θ) θ I) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) θ) →
          Set.EqOn rHat' rHat (Set.Icc θ₀ (θ₀ + 2 * Real.pi))) :=
  existsUnique_parametricODE_sol hrAB hδ₀ hrMin hrMax hI₀ Real.two_pi_pos
    hg_contDiff hg_per hg_zero

/-! ## Uniform $O(I^2)$ Taylor expansion on $[\theta_0, \theta_0 + 2\pi]$ -/

/-- Uniform $O(I)$ trajectory deviation and $O(I^2)$ Poincaré return-map expansion on
$[\theta_0, \theta_0 + 2\pi]$ for any fixed $I_1 \in (0, I_0)$. -/
theorem poincareODE_taylor_bound {rMin rMax I₀ rA rB δ₀ I₁ : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hrAB : rA ≤ rB) (hδ₀ : 0 < δ₀) (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI₀ : 0 < I₀) (hI₁ : I₁ ∈ Set.Ioo 0 I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I)
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0) :
    ∃ C₁ > 0, ∃ κ > 0, ∀ r₀ ∈ Set.Icc rA rB, ∀ θ₀ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
      ∀ rHat : ℝ → ℝ, rHat θ₀ = r₀ →
        (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) →
        (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi),
          HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) θ) →
        (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), |rHat θ - r₀| ≤ C₁ * |I|) ∧
        |rHat (θ₀ + 2 * Real.pi) - r₀ -
          I * (∫ θ in θ₀..(θ₀ + 2 * Real.pi), poincareCoeff g r₀ θ)| ≤ κ * I ^ 2 ∧
        |rHat (θ₀ + 2 * Real.pi) - r₀ - I * poincareDrift g r₀| ≤ κ * I ^ 2 ∧
        ∫ θ in θ₀..(θ₀ + 2 * Real.pi), poincareCoeff g r₀ θ = poincareDrift g r₀ := by
  let _ := hrAB
  obtain ⟨_, M₁, M₂, L_b, _, hBound, hTaylor, hLipb⟩ :=
    exists_uniform_ode_bounds hrMin hrMax hI₀ hI₁ hg_contDiff hg_per hg_zero
  set C₁ : ℝ := 2 * Real.pi * (M₁ : ℝ) + 1
  set κ : ℝ := 2 * Real.pi * ((M₂ : ℝ) / 2 + (L_b : ℝ) * C₁) + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  refine ⟨C₁, hC₁_pos, κ, hκ_pos, fun r₀ hr₀ θ₀ I hI rHat hrInit hstay hderiv ↦ ?_⟩
  have hθ_le : θ₀ ≤ θ₀ + 2 * Real.pi := by linarith [Real.two_pi_pos]
  have hdev : ∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), |rHat θ - r₀| ≤ C₁ * |I| := by
    intro θ hθ
    have hstay' : ∀ s ∈ Set.uIcc θ₀ θ, rHat s ∈ Set.Icc (rA - δ₀) (rB + δ₀) :=
      fun s hs ↦ hstay s (Set.uIcc_subset_Icc ⟨le_rfl, hθ_le⟩ hθ hs)
    have hderiv' : ∀ s ∈ Set.uIcc θ₀ θ,
        HasDerivWithinAt rHat (g (rHat s) s I) (Set.uIcc θ₀ θ) s :=
      fun s hs ↦ (hderiv s (Set.uIcc_subset_Icc ⟨le_rfl, hθ_le⟩ hθ hs)).mono
        (Set.uIcc_subset_Icc ⟨le_rfl, hθ_le⟩ hθ)
    have hinc := poincareODE_increment_le
      (fun r hr s ↦ hBound r hr s I hI) hstay' hderiv'
    rw [hrInit, abs_of_nonneg (sub_nonneg.mpr hθ.1)] at hinc
    calc |rHat θ - r₀| ≤ (M₁ : ℝ) * |I| * (θ - θ₀) := hinc
      _ ≤ (M₁ : ℝ) * |I| * (2 * Real.pi) := by gcongr; linarith [hθ.2]
      _ = 2 * Real.pi * (M₁ : ℝ) * |I| := by ring
      _ ≤ C₁ * |I| := by dsimp [C₁]; gcongr; linarith
  have hper_eq := integral_poincareCoeff_eq_poincareDrift hg_per r₀ θ₀
  have hrHat_cont : ContinuousOn rHat (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) :=
    HasDerivWithinAt.continuousOn hderiv
  have hg_cont : ContinuousOn (fun θ ↦ g (rHat θ) θ I) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) := by
    have hmaps : Set.MapsTo (fun θ ↦ (rHat θ, θ, I)) (Set.Icc θ₀ (θ₀ + 2 * Real.pi))
        (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀) :=
      fun θ hθ ↦ mem_strip_of_box hrMin hrMax hI₁ (hstay θ hθ) hI
    have hpath : ContinuousOn (fun θ ↦ (rHat θ, θ, I)) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) :=
      hrHat_cont.prodMk (continuousOn_id.prodMk continuousOn_const)
    exact hg_contDiff.continuousOn.comp hpath hmaps
  have hg_int : IntervalIntegrable (fun θ ↦ g (rHat θ) θ I) MeasureTheory.volume
      θ₀ (θ₀ + 2 * Real.pi) :=
    hg_cont.intervalIntegrable_of_Icc hθ_le
  have hr₀_box : r₀ ∈ Set.Icc (rA - δ₀) (rB + δ₀) := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hr₀_strip : r₀ ∈ Set.Ioo rMin rMax :=
    ⟨lt_of_lt_of_le hrMin hr₀_box.1, lt_of_le_of_lt hr₀_box.2 hrMax⟩
  have hb_int : IntervalIntegrable (fun θ ↦ I * poincareCoeff g r₀ θ) MeasureTheory.volume
      θ₀ (θ₀ + 2 * Real.pi) :=
    (continuous_const.mul (poincareCoeff_continuous hr₀_strip hI₀ hg_contDiff)).intervalIntegrable
      θ₀ (θ₀ + 2 * Real.pi)
  have hftc : ∫ θ in θ₀..(θ₀ + 2 * Real.pi), g (rHat θ) θ I =
      rHat (θ₀ + 2 * Real.pi) - r₀ := by
    rw [← hrInit]
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hθ_le hrHat_cont ?_ hg_int
    intro θ hθ
    exact ((hderiv θ (Set.Ioo_subset_Icc_self hθ)).hasDerivAt
      (Icc_mem_nhds hθ.1 hθ.2)).hasDerivWithinAt
  have hint_diff : rHat (θ₀ + 2 * Real.pi) - r₀ -
      I * (∫ θ in θ₀..(θ₀ + 2 * Real.pi), poincareCoeff g r₀ θ) =
      ∫ θ in θ₀..(θ₀ + 2 * Real.pi), (g (rHat θ) θ I - I * poincareCoeff g r₀ θ) := by
    rw [intervalIntegral.integral_sub hg_int hb_int, hftc, intervalIntegral.integral_const_mul]
  have hpointwise : ∀ θ ∈ Set.uIoc θ₀ (θ₀ + 2 * Real.pi),
      ‖g (rHat θ) θ I - I * poincareCoeff g r₀ θ‖ ≤ ((M₂ : ℝ) / 2 + (L_b : ℝ) * C₁) * I ^ 2 := by
    intro θ hθ
    have hθ_icc : θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) := by
      rw [Set.uIoc_of_le hθ_le] at hθ
      exact Set.Ioc_subset_Icc_self hθ
    have ht1 := hTaylor (rHat θ) (hstay θ hθ_icc) θ I hI
    have ht2 := hLipb (rHat θ) (hstay θ hθ_icc) r₀ hr₀_box θ
    have ht3 := hdev θ hθ_icc
    rw [Real.norm_eq_abs]
    calc |g (rHat θ) θ I - I * poincareCoeff g r₀ θ|
        = |(g (rHat θ) θ I - I * poincareCoeff g (rHat θ) θ) +
            I * (poincareCoeff g (rHat θ) θ - poincareCoeff g r₀ θ)| := by ring_nf
      _ ≤ |g (rHat θ) θ I - I * poincareCoeff g (rHat θ) θ| +
            |I * (poincareCoeff g (rHat θ) θ - poincareCoeff g r₀ θ)| := abs_add_le _ _
      _ ≤ (M₂ : ℝ) / 2 * I ^ 2 + |I| * ((L_b : ℝ) * |rHat θ - r₀|) := by
          rw [abs_mul]; gcongr
      _ ≤ (M₂ : ℝ) / 2 * I ^ 2 + |I| * ((L_b : ℝ) * (C₁ * |I|)) := by gcongr
      _ = ((M₂ : ℝ) / 2 + (L_b : ℝ) * C₁) * I ^ 2 := by
          have hsq : |I| * |I| = I ^ 2 := by rw [← sq_abs, sq]
          calc (M₂ : ℝ) / 2 * I ^ 2 + |I| * ((L_b : ℝ) * (C₁ * |I|))
              = (M₂ : ℝ) / 2 * I ^ 2 + (L_b : ℝ) * C₁ * (|I| * |I|) := by ring
            _ = ((M₂ : ℝ) / 2 + (L_b : ℝ) * C₁) * I ^ 2 := by rw [hsq]; ring
  have hmain : |rHat (θ₀ + 2 * Real.pi) - r₀ -
      I * (∫ θ in θ₀..(θ₀ + 2 * Real.pi), poincareCoeff g r₀ θ)| ≤ κ * I ^ 2 := by
    rw [hint_diff, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpointwise
    rw [show |(θ₀ + 2 * Real.pi) - θ₀| = 2 * Real.pi from by
      rw [add_sub_cancel_left, abs_of_pos Real.two_pi_pos]] at hnorm
    calc ‖∫ θ in θ₀..(θ₀ + 2 * Real.pi), (g (rHat θ) θ I - I * poincareCoeff g r₀ θ)‖
        ≤ ((M₂ : ℝ) / 2 + (L_b : ℝ) * C₁) * I ^ 2 * (2 * Real.pi) := hnorm
      _ = (2 * Real.pi * ((M₂ : ℝ) / 2 + (L_b : ℝ) * C₁)) * I ^ 2 := by ring
      _ ≤ κ * I ^ 2 := by dsimp [κ]; gcongr; linarith
  refine ⟨hdev, hmain, ?_, hper_eq⟩
  rwa [hper_eq] at hmain

/-- Perturbed-section variant of `poincareODE_taylor_bound`: if $\theta_1$ satisfies
$|\theta_1 - (\theta_0 + 2\pi)| \le C_\theta |I|$ and the solution stays in
$[r_A - \delta_0, r_B + \delta_0]$ on $uIcc(\theta_0 + 2\pi, \theta_1)$, then
$|\hat{r}(\theta_1) - r_0 - I B(r_0)| \le (\kappa + M_1 C_\theta) I^2$. -/
theorem poincareODE_taylor_bound_perturbed {rMin rMax I₀ rA rB δ₀ I₁ : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hrAB : rA ≤ rB) (hδ₀ : 0 < δ₀) (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI₀ : 0 < I₀) (hI₁ : I₁ ∈ Set.Ioo 0 I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I)
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0) :
    ∃ M₁ > 0, ∃ C₁ > 0, ∃ κ > 0, ∀ r₀ ∈ Set.Icc rA rB, ∀ θ₀ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
      ∀ rHat : ℝ → ℝ, rHat θ₀ = r₀ →
        (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) →
        (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi),
          HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) θ) →
        (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), |rHat θ - r₀| ≤ C₁ * |I|) ∧
        |rHat (θ₀ + 2 * Real.pi) - r₀ - I * poincareDrift g r₀| ≤ κ * I ^ 2 ∧
        (∀ C_θ θ₁ : ℝ, |θ₁ - (θ₀ + 2 * Real.pi)| ≤ C_θ * |I| →
          (∀ θ ∈ Set.uIcc (θ₀ + 2 * Real.pi) θ₁, rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) →
          (∀ θ ∈ Set.uIcc (θ₀ + 2 * Real.pi) θ₁,
            HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.uIcc (θ₀ + 2 * Real.pi) θ₁) θ) →
          |rHat θ₁ - rHat (θ₀ + 2 * Real.pi)| ≤ M₁ * C_θ * I ^ 2 ∧
          |rHat θ₁ - r₀ - I * poincareDrift g r₀| ≤ (κ + M₁ * C_θ) * I ^ 2) := by
  obtain ⟨_, M₁nn, _, _, _, hBound, _, _⟩ :=
    exists_uniform_ode_bounds hrMin hrMax hI₀ hI₁ hg_contDiff hg_per hg_zero
  obtain ⟨C₁, hC₁, κ, hκ, hmain⟩ :=
    poincareODE_taylor_bound hrAB hδ₀ hrMin hrMax hI₀ hI₁ hg_contDiff hg_per hg_zero
  set M₁ : ℝ := (M₁nn : ℝ) + 1
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  refine ⟨M₁, hM₁_pos, C₁, hC₁, κ, hκ, fun r₀ hr₀ θ₀ I hI rHat hrInit hstay hderiv ↦ ?_⟩
  obtain ⟨hdev, _, hdrift, _⟩ := hmain r₀ hr₀ θ₀ I hI rHat hrInit hstay hderiv
  refine ⟨hdev, hdrift, fun C_θ θ₁ hθ₁ hstay₁ hderiv₁ ↦ ?_⟩
  have hM₁_bd : ∀ r ∈ Set.Icc (rA - δ₀) (rB + δ₀), ∀ θ : ℝ, |g r θ I| ≤ M₁ * |I| := by
    intro r hr θ
    have := hBound r hr θ I hI
    calc |g r θ I| ≤ (M₁nn : ℝ) * |I| := this
      _ ≤ M₁ * |I| := by dsimp [M₁]; gcongr; linarith
  have hinc := poincareODE_increment_le hM₁_bd hstay₁ hderiv₁
  have hstep : |rHat θ₁ - rHat (θ₀ + 2 * Real.pi)| ≤ M₁ * C_θ * I ^ 2 := by
    calc |rHat θ₁ - rHat (θ₀ + 2 * Real.pi)|
        ≤ M₁ * |I| * |θ₁ - (θ₀ + 2 * Real.pi)| := hinc
      _ ≤ M₁ * |I| * (C_θ * |I|) := by gcongr
      _ = M₁ * C_θ * (|I| * |I|) := by ring
      _ = M₁ * C_θ * I ^ 2 := by rw [← sq_abs, sq]
  refine ⟨hstep, ?_⟩
  calc |rHat θ₁ - r₀ - I * poincareDrift g r₀|
      = |(rHat θ₁ - rHat (θ₀ + 2 * Real.pi)) +
          (rHat (θ₀ + 2 * Real.pi) - r₀ - I * poincareDrift g r₀)| := by ring_nf
    _ ≤ |rHat θ₁ - rHat (θ₀ + 2 * Real.pi)| +
          |rHat (θ₀ + 2 * Real.pi) - r₀ - I * poincareDrift g r₀| := abs_add_le _ _
    _ ≤ M₁ * C_θ * I ^ 2 + κ * I ^ 2 := add_le_add hstep hdrift
    _ = (κ + M₁ * C_θ) * I ^ 2 := by ring

/-- Combined existence, uniqueness, and uniform $O(I^2)$ Taylor expansion on
$[\theta_0, \theta_0 + 2\pi]$ for a shared parameter threshold $I_1 \in (0, I_0)$. -/
theorem exists_poincareODE_sol_and_taylor_bound {rMin rMax I₀ rA rB δ₀ : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hrAB : rA ≤ rB) (hδ₀ : 0 < δ₀) (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax)
    (hI₀ : 0 < I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I)
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0) :
    ∃ I₁ ∈ Set.Ioo 0 I₀, ∃ C₁ > 0, ∃ κ > 0,
      ∀ r₀ ∈ Set.Icc rA rB, ∀ θ₀ : ℝ, ∀ I ∈ Set.Icc (-I₁) I₁,
        ∃ rHat : ℝ → ℝ,
          (rHat θ₀ = r₀ ∧
           ContDiffOn ℝ 1 rHat (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) ∧
           (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), rHat θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) ∧
           (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi),
             HasDerivWithinAt rHat (g (rHat θ) θ I) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) θ) ∧
           (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), |rHat θ - r₀| ≤ C₁ * |I|) ∧
           |rHat (θ₀ + 2 * Real.pi) - r₀ - I * poincareDrift g r₀| ≤ κ * I ^ 2) ∧
          (∀ rHat' : ℝ → ℝ, rHat' θ₀ = r₀ →
            (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), rHat' θ ∈ Set.Icc (rA - δ₀) (rB + δ₀)) →
            (∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi),
              HasDerivWithinAt rHat' (g (rHat' θ) θ I) (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) θ) →
            Set.EqOn rHat' rHat (Set.Icc θ₀ (θ₀ + 2 * Real.pi))) := by
  obtain ⟨I₁, hI₁, hsol⟩ :=
    existsUnique_poincareODE_sol hrAB hδ₀ hrMin hrMax hI₀ hg_contDiff hg_per hg_zero
  obtain ⟨C₁, hC₁, κ, hκ, hbd⟩ :=
    poincareODE_taylor_bound hrAB hδ₀ hrMin hrMax hI₀ hI₁ hg_contDiff hg_per hg_zero
  refine ⟨I₁, hI₁, C₁, hC₁, κ, hκ, fun r₀ hr₀ θ₀ I hI ↦ ?_⟩
  obtain ⟨rHat, ⟨hinit, hc1, hstay, hderiv⟩, huniq⟩ := hsol r₀ hr₀ θ₀ I hI
  obtain ⟨hdev, _, hdrift, _⟩ := hbd r₀ hr₀ θ₀ I hI rHat hinit hstay hderiv
  exact ⟨rHat, ⟨hinit, hc1, hstay, hderiv, hdev, hdrift⟩, huniq⟩

/-! ## Regularity of the drift integral and algebraic Poincaré advance step -/

/-- The drift integral $r \mapsto \int_0^{2\pi} b(r, \theta)\, d\theta$ is Lipschitz continuous on
$[r_A, r_B]$. -/
theorem poincareDrift_continuousOn {rMin rMax I₀ rA rB δ₀ : ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hδ₀ : 0 < δ₀) (hrMin : rMin < rA - δ₀) (hrMax : rB + δ₀ < rMax) (hI₀ : 0 < I₀)
    (hg_contDiff : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      (Set.Ioo rMin rMax ×ˢ Set.univ ×ˢ Set.Ioo (-I₀) I₀))
    (hg_per : ∀ r θ I, g r (θ + 2 * Real.pi) I = g r θ I)
    (hg_zero : ∀ r ∈ Set.Ioo rMin rMax, ∀ θ, g r θ 0 = 0) :
    ContinuousOn (poincareDrift g) (Set.Icc rA rB) := by
  let _ := hδ₀
  let I₁ := I₀ / 2
  have hI₁ : I₁ ∈ Set.Ioo 0 I₀ := ⟨half_pos hI₀, half_lt_self hI₀⟩
  obtain ⟨_, _, _, L_b, _, _, _, hLipb⟩ :=
    exists_uniform_ode_bounds hrMin hrMax hI₀ hI₁ hg_contDiff hg_per hg_zero
  have hb_int : ∀ r ∈ Set.Icc rA rB,
      IntervalIntegrable (fun θ ↦ poincareCoeff g r θ) MeasureTheory.volume 0 (2 * Real.pi) := by
    intro r hr
    have hrS : r ∈ Set.Ioo rMin rMax :=
      ⟨lt_of_lt_of_le hrMin (by linarith [hr.1]), lt_of_le_of_lt (by linarith [hr.2]) hrMax⟩
    exact (poincareCoeff_continuous hrS hI₀ hg_contDiff).intervalIntegrable 0 (2 * Real.pi)
  set twoPi : ℝ≥0 := ⟨2 * Real.pi, le_of_lt Real.two_pi_pos⟩
  have hK : ((twoPi * L_b : ℝ≥0) : ℝ) = 2 * Real.pi * (L_b : ℝ) := rfl
  have hLip : LipschitzOnWith (twoPi * L_b) (poincareDrift g) (Set.Icc rA rB) := by
    refine LipschitzOnWith.of_dist_le_mul fun r hr r₀ hr₀ ↦ ?_
    have hr_box : r ∈ Set.Icc (rA - δ₀) (rB + δ₀) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hr₀_box : r₀ ∈ Set.Icc (rA - δ₀) (rB + δ₀) := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
    rw [Real.dist_eq, poincareDrift_apply, poincareDrift_apply,
      ← intervalIntegral.integral_sub (hb_int r hr) (hb_int r₀ hr₀), ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := (L_b : ℝ) * |r - r₀|)
      (fun θ _ ↦ by rw [Real.norm_eq_abs]; exact hLipb r hr_box r₀ hr₀_box θ)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hnorm
    rw [Real.dist_eq, hK]
    exact hnorm.trans_eq (by ring)
  exact hLip.continuousOn

/-- Algebraic Poincaré advance step for $I \in (0, I^\star]$ with
$I^\star < \varepsilon_2 / \kappa$. -/
theorem poincare_advance_step {g : ℝ → ℝ → ℝ → ℝ} {r Δ ε₂ κ I IStar : ℝ}
    (hκ : 0 < κ) (hB : ε₂ ≤ poincareDrift g r) (hΔ : |Δ| ≤ κ * I ^ 2)
    (hI : I ∈ Set.Ioc 0 IStar) (hIStar : IStar < ε₂ / κ) :
    r + (I * ε₂ - κ * I ^ 2) ≤ r + I * poincareDrift g r + Δ ∧ 0 < I * ε₂ - κ * I ^ 2 ∧
      r < r + I * poincareDrift g r + Δ := by
  have hIpos : 0 < I := hI.1
  have hκI : κ * I < ε₂ := (lt_div_iff₀' hκ).mp (lt_of_le_of_lt hI.2 hIStar)
  have hγ : 0 < I * ε₂ - κ * I ^ 2 := by
    have hfac : I * ε₂ - κ * I ^ 2 = I * (ε₂ - κ * I) := by ring
    rw [hfac]
    exact mul_pos hIpos (sub_pos.mpr hκI)
  have hΔ_low : -(κ * I ^ 2) ≤ Δ := neg_le_of_abs_le hΔ
  have hB_mul : I * ε₂ ≤ I * poincareDrift g r := mul_le_mul_of_nonneg_left hB (le_of_lt hIpos)
  exact ⟨by linarith, hγ, by linarith⟩

/-- Algebraic Poincaré advance step for $I \in [-I^\star, 0)$ with
$I^\star < \varepsilon_2 / \kappa$. -/
theorem poincare_advance_step_neg {g : ℝ → ℝ → ℝ → ℝ} {r Δ ε₂ κ I IStar : ℝ}
    (hκ : 0 < κ) (hB : ε₂ ≤ poincareDrift g r) (hΔ : |Δ| ≤ κ * I ^ 2)
    (hI : I ∈ Set.Ico (-IStar) 0) (hIStar : IStar < ε₂ / κ) :
    r + I * poincareDrift g r + Δ ≤ r - (|I| * ε₂ - κ * I ^ 2) ∧ 0 < |I| * ε₂ - κ * I ^ 2 ∧
      r + I * poincareDrift g r + Δ < r := by
  have hIneg : I < 0 := hI.2
  have hIabs : |I| = -I := abs_of_neg hIneg
  have hIabs_pos : 0 < |I| := abs_pos.mpr (ne_of_lt hIneg)
  have hIabs_le : |I| ≤ IStar := by rw [hIabs]; linarith [hI.1]
  have hκI : κ * |I| < ε₂ := (lt_div_iff₀' hκ).mp (lt_of_le_of_lt hIabs_le hIStar)
  have hγ : 0 < |I| * ε₂ - κ * I ^ 2 := by
    rw [← sq_abs I]
    have hfac : |I| * ε₂ - κ * |I| ^ 2 = |I| * (ε₂ - κ * |I|) := by ring
    rw [hfac]
    exact mul_pos hIabs_pos (sub_pos.mpr hκI)
  have hΔ_hi : Δ ≤ κ * I ^ 2 := le_of_abs_le hΔ
  have hB_mul : I * poincareDrift g r ≤ -(|I| * ε₂) := by
    rw [hIabs]
    have hmul : (-I) * ε₂ ≤ (-I) * poincareDrift g r := mul_le_mul_of_nonneg_left hB (by linarith)
    linarith
  exact ⟨by linarith, hγ, by linarith⟩

end

end Papers.arxiv_2410_08653
