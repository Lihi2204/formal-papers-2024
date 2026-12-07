module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v6. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.BurgersHJDual

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# First Variation, Euler–Lagrange Recovery, and Witness for Burgers–HJ

First variation, 2D integration by parts, Euler–Lagrange recovery (including natural boundary
conditions), the Burgers differentiation bridge, and a concrete dual solution witness for Kouskiya
and Acharya (`arXiv:2401.08814v6`), building on `BurgersHJDual` under standard Lean axioms.

## Main declarations
* `viscousBurgersHJWeakResidual`, `burgersHJWeakResidual`, `hasDerivAt_viscousBurgersHJDualAction`,
  `hasDerivAt_burgersHJDualAction`: weak residuals and first variations at $\varepsilon = 0$.
* `viscousBurgersHJWeakResidual_eq_ibp`, `burgersHJWeakResidual_eq_ibp`,
  `viscousBurgersHJWeakResidual_dirichlet_eq_zero_iff_eulerLagrange`,
  `viscousBurgersHJWeakResidual_eq_zero_iff_eulerLagrange`,
  `burgersHJWeakResidual_eq_zero_iff_eulerLagrange`: 2D integration by parts and recovery.
* `isClassicalViscousBurgersOn_partialX_of_hj`, `isClassicalConservationSolution_partialX_of_hj`,
  `hjResidual_const_x_of_viscousBurgers`, `hjResidual_const_x_of_inviscidBurgers`: Burgers bridge.
* `hjWitnessSolY`, `hjWitnessSolU`, `hjWitnessDualLam`, `hjWitnessDualGam`, `hjWitnessBaseY`,
  `hjWitnessBaseU`, `hj_dual_solution_witness`: concrete dual solution witness on $(0, 1)^2$.

## Source correspondence (`main.tex`, `arXiv:2401.08814v6`)
- `\label{eq:HJ_original}` (Sec. 3): `isClassicalViscousBurgersOn_partialX_of_hj`,
  `isClassicalConservationSolution_partialX_of_hj`, `hjResidual_const_x_of_viscousBurgers`,
  `hjResidual_const_x_of_inviscidBurgers`.
- `\label{eq:weak_dual_HJ}`, `\label{sec:algo2}` (ll. 650–652): `burgersHJWeakResidual`,
  `hasDerivAt_burgersHJDualAction`, `burgersHJWeakResidual_eq_ibp`,
  `burgersHJWeakResidual_eq_zero_iff_eulerLagrange`.
- `\label{eq:HJ_side_cond}` (Sec. 5.3): `viscousBurgersHJWeakResidual`,
  `hasDerivAt_viscousBurgersHJDualAction`, `viscousBurgersHJWeakResidual_eq_ibp`,
  `viscousBurgersHJWeakResidual_eq_zero_iff_eulerLagrange`,
  `viscousBurgersHJWeakResidual_dirichlet_eq_zero_iff_eulerLagrange`.
- Witness: `hjWitnessSolY`, `hjWitnessSolU`, `hjWitnessDualLam`, `hjWitnessDualGam`,
  `hjWitnessBaseY`, `hjWitnessBaseU`, `hj_dual_solution_witness`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2401_08814
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

private lemma hasDerivAt_sliceX {u : ℝ × ℝ → ℝ} {x t : ℝ} (hq : DifferentiableAt ℝ u (x, t)) :
    HasDerivAt (fun y ↦ u (y, t)) (fderiv ℝ u (x, t) (1, 0)) x :=
  hq.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

private lemma hasDerivAt_sliceT {u : ℝ × ℝ → ℝ} {x t : ℝ} (hq : DifferentiableAt ℝ u (x, t)) :
    HasDerivAt (fun s ↦ u (x, s)) (fderiv ℝ u (x, t) (0, 1)) t :=
  hq.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

private lemma continuousOn_sliceT {L T : ℝ} {f : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc 0 L) (hf : ContinuousOn f (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ f (x₀, t)) (Set.Icc 0 T) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx₀, ht⟩

private lemma continuousOn_sliceX {L T : ℝ} {f : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun x ↦ f (x, 0)) (Set.Icc 0 L) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, le_rfl, hT⟩

/-! ### First variation, 2D integration by parts, Euler–Lagrange recovery, and natural BCs -/

section FirstVariationAndHJRecovery

private lemma c1_slice_props_of_contDiffAt {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ S, ContDiffAt ℝ 1 u p) :
    ContinuousOn u S ∧ (∀ p ∈ S, DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1) ∧
      (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
      ContinuousOn (fun p ↦ partialX u p.1 p.2) S ∧
      ContinuousOn (fun p ↦ partialT u p.1 p.2) S := by
  refine ⟨fun p hp ↦ (hu p hp).continuousAt.continuousWithinAt,
    fun p hp ↦ (hasDerivAt_sliceX ((hu p hp).differentiableAt one_ne_zero)).differentiableAt,
    fun p hp ↦ (hasDerivAt_sliceT ((hu p hp).differentiableAt one_ne_zero)).differentiableAt,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ u q (1, 0)) =ᶠ[𝓝 p] fun q ↦ partialX u q.1 q.2 := by
      filter_upwards [(hu p hp).eventually (by simp)] with q hq
      rw [partialX_apply, (hasDerivAt_sliceX (hq.differentiableAt one_ne_zero)).deriv]
    exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).congr hev).continuousWithinAt
  · have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ u q (0, 1)) =ᶠ[𝓝 p] fun q ↦ partialT u q.1 q.2 := by
      filter_upwards [(hu p hp).eventually (by simp)] with q hq
      rw [partialT_apply, (hasDerivAt_sliceT (hq.differentiableAt one_ne_zero)).deriv]
    exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).congr hev).continuousWithinAt

private lemma hasDerivAt_affine_boundary_integral {δ b : ℝ} {w l dl : ℝ → ℝ}
    (hδ : 0 < δ) (hb : 0 ≤ b) (hw : ContinuousOn w (Set.Icc 0 b))
    (hl : ContinuousOn l (Set.Icc 0 b)) (hdl : ContinuousOn dl (Set.Icc 0 b)) :
    HasDerivAt (fun ε ↦ ∫ s in 0..b, w s * (l s + ε * dl s)) (∫ s in 0..b, w s * dl s) 0 := by
  have proj : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc 0 b) →
      ContinuousOn (fun q : ℝ × ℝ ↦ g q.2) (Set.Icc (-δ) δ ×ˢ Set.Icc 0 b) :=
    fun hg ↦ hg.comp continuousOn_snd fun _ hq ↦ hq.2
  exact hasDerivAt_intervalIntegral_of_continuousOn hδ hb
    (G := fun ε s ↦ w s * (l s + ε * dl s)) (G' := fun _ s ↦ w s * dl s)
    ((proj hw).mul ((proj hl).add (continuousOn_fst.mul (proj hdl)))) ((proj hw).mul (proj hdl))
    fun ε _ s _ ↦ ((((hasDerivAt_id' ε).mul_const (dl s)).const_add (l s)).const_mul
      (w s)).congr_deriv (by ring)

private lemma intervalIntegral_sub_mul {b : ℝ} {f g h : ℝ → ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hg : ContinuousOn g (Set.Icc 0 b))
    (hh : ContinuousOn h (Set.Icc 0 b)) :
    (∫ s in 0..b, (f s - g s) * h s) = (∫ s in 0..b, f s * h s) - ∫ s in 0..b, g s * h s := by
  have hi : ∀ {k : ℝ → ℝ}, ContinuousOn k (Set.Icc 0 b) →
      IntervalIntegrable (fun s ↦ k s * h s) volume 0 b := fun hk ↦ by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hb]; exact hk.mul hh
  rw [show (fun s ↦ (f s - g s) * h s) = fun s ↦ f s * h s - g s * h s from
      funext fun _ ↦ sub_mul _ _ _, intervalIntegral.integral_sub (hi hf) (hi hg)]

private lemma intervalIntegral_mul_eq_zero_of_Ioo {b : ℝ} {f h : ℝ → ℝ} (hb : 0 ≤ b)
    (hf : ∀ s ∈ Set.Ioo 0 b, f s = 0) : (∫ s in 0..b, f s * h s) = 0 := by
  rw [intervalIntegral.integral_of_le hb, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hf s hs, zero_mul]

private lemma rectIntegral_mul_eq_zero_of_Ioo {L T : ℝ} {f g : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hc : ContinuousOn (fun p ↦ f p * g p) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hf : ∀ p ∈ spaceTimeRect 0 L T, f p = 0) : rectIntegral 0 L 0 T (fun p ↦ f p * g p) = 0 := by
  rw [rectIntegral_eq_setIntegral_Ioo hL hT hc]
  exact setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
    rw [hf p (mem_spaceTimeRect.mpr hp), zero_mul]

private lemma test_eq_zero_outside_Ioo {b : ℝ} {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 0 b)
    {s : ℝ} (hs : s ∉ Set.Ioo 0 b) : ψ s = 0 :=
  Function.notMem_support.mp fun hm ↦ hs (hsupp (subset_tsupport _ hm))

private lemma eq_of_intervalIntegral_unitCutoff_mul_eq_zero {b c : ℝ} (hc : 0 < c)
    {f g : ℝ → ℝ} (hfg : ContinuousOn (fun s ↦ f s - g s) (Set.Ioo 0 b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo 0 b →
      (∫ s in 0..b, (f s - g s) * (unitCutoff c 0 * ψ s)) = 0) :
    ∀ s ∈ Set.Ioo 0 b, f s = g s := fun s hs ↦
  sub_eq_zero.mp (eq_zero_of_intervalIntegral_mul_test_eq_zero hfg (fun ψ hψ hsupp ↦ by
    have h0 := h ψ hψ hsupp; simp only [unitCutoff_zero hc, one_mul] at h0; exact h0) s hs)

private lemma rectIntegral_lin5 {L T c : ℝ} {f1 f2 f3 f4 f5 : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (h1 : ContinuousOn f1 (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (h2 : ContinuousOn f2 (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (h3 : ContinuousOn f3 (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (h4 : ContinuousOn f4 (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (h5 : ContinuousOn f5 (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    rectIntegral 0 L 0 T (fun p ↦ -f1 p + f2 p - f3 p + c * f4 p - f5 p) =
      -rectIntegral 0 L 0 T f1 + rectIntegral 0 L 0 T f2 - rectIntegral 0 L 0 T f3 +
        c * rectIntegral 0 L 0 T f4 - rectIntegral 0 L 0 T f5 := by
  have hc4 : ContinuousOn (fun p ↦ c * f4 p) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    continuousOn_const.mul h4
  have h12 : ContinuousOn (fun p ↦ -f1 p + f2 p) (Set.Icc 0 L ×ˢ Set.Icc 0 T) := h1.neg.add h2
  have h123 : ContinuousOn (fun p ↦ -f1 p + f2 p - f3 p) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    h12.sub h3
  have h1234 : ContinuousOn (fun p ↦ -f1 p + f2 p - f3 p + c * f4 p)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := h123.add hc4
  rw [rectIntegral_sub hL hT h1234 h5, rectIntegral_add hL hT h123 hc4,
    rectIntegral_sub hL hT h12 h3, rectIntegral_add hL hT (f := fun p ↦ -f1 p) h1.neg h2,
    rectIntegral_neg, rectIntegral_smul]

/-- First-variation weak residual $R_{\nu}[\lambda, \gamma; \delta\lambda, \delta\gamma]$ of the
viscous dual Burgers–HJ action functional in direction $(\delta\lambda, \delta\gamma)$. -/
def viscousBurgersHJWeakResidual (L T ν βY βu : ℝ) (Y0 Yl fLeft fRight : ℝ → ℝ)
    (YBar uBar lam gam δlam δgam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T
    (fun p ↦ -burgersHJDtPY βY YBar lam gam p * partialT δlam p.1 p.2 +
      (viscousBurgersHJDtPU ν βu uBar lam gam p) ^ 2 * δlam p / 2 -
      burgersHJDtPY βY YBar lam gam p * partialX δgam p.1 p.2 +
      ν * viscousBurgersHJDtPU ν βu uBar lam gam p * partialX δlam p.1 p.2 -
      viscousBurgersHJDtPU ν βu uBar lam gam p * δgam p) -
    ((∫ t in 0..T, fRight t * δlam (L, t)) - (∫ t in 0..T, fLeft t * δlam (0, t))) -
    (∫ x in 0..L, Y0 x * δlam (x, 0)) - (∫ t in 0..T, Yl t * δgam (0, t))
@[simp, grind =] theorem viscousBurgersHJWeakResidual_apply (L T ν βY βu : ℝ)
    (Y0 Yl fLeft fRight : ℝ → ℝ) (YBar uBar lam gam δlam δgam : ℝ × ℝ → ℝ) :
    viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam δlam δgam =
      rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar lam gam p * partialT δlam p.1 p.2 +
        (viscousBurgersHJDtPU ν βu uBar lam gam p) ^ 2 * δlam p / 2 -
        burgersHJDtPY βY YBar lam gam p * partialX δgam p.1 p.2 +
        ν * viscousBurgersHJDtPU ν βu uBar lam gam p * partialX δlam p.1 p.2 -
        viscousBurgersHJDtPU ν βu uBar lam gam p * δgam p) -
      ((∫ t in 0..T, fRight t * δlam (L, t)) - (∫ t in 0..T, fLeft t * δlam (0, t))) -
      (∫ x in 0..L, Y0 x * δlam (x, 0)) - (∫ t in 0..T, Yl t * δgam (0, t)) := (rfl)

/-- First-variation weak residual $R[\lambda, \gamma; \delta\lambda, \delta\gamma]$ of the
inviscid dual Burgers–HJ action functional in direction $(\delta\lambda, \delta\gamma)$. -/
def burgersHJWeakResidual (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar lam gam δlam δgam : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar lam gam p * partialT δlam p.1 p.2 +
      (burgersHJDtPU βu uBar lam gam p) ^ 2 * δlam p / 2 -
      burgersHJDtPY βY YBar lam gam p * partialX δgam p.1 p.2 -
      burgersHJDtPU βu uBar lam gam p * δgam p) -
    (∫ x in 0..L, Y0 x * δlam (x, 0)) - (∫ t in 0..T, Yl t * δgam (0, t))
@[simp, grind =] theorem burgersHJWeakResidual_apply (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar lam gam δlam δgam : ℝ × ℝ → ℝ) :
    burgersHJWeakResidual L T βY βu Y0 Yl YBar uBar lam gam δlam δgam =
      rectIntegral 0 L 0 T (fun p ↦ -burgersHJDtPY βY YBar lam gam p * partialT δlam p.1 p.2 +
        (burgersHJDtPU βu uBar lam gam p) ^ 2 * δlam p / 2 -
        burgersHJDtPY βY YBar lam gam p * partialX δgam p.1 p.2 -
        burgersHJDtPU βu uBar lam gam p * δgam p) -
      (∫ x in 0..L, Y0 x * δlam (x, 0)) - (∫ t in 0..T, Yl t * δgam (0, t)) := (rfl)

/-- Specialization of `viscousBurgersHJWeakResidual` at $\nu = 0$, $f_{\mathrm{Left}} = 0$,
$f_{\mathrm{Right}} = 0$ equals `burgersHJWeakResidual`. -/
theorem viscousBurgersHJWeakResidual_zero_nu (L T βY βu : ℝ) (Y0 Yl : ℝ → ℝ)
    (YBar uBar lam gam δlam δgam : ℝ × ℝ → ℝ) :
    viscousBurgersHJWeakResidual L T 0 βY βu Y0 Yl 0 0 YBar uBar lam gam δlam δgam =
      burgersHJWeakResidual L T βY βu Y0 Yl YBar uBar lam gam δlam δgam := by
  simp [viscousBurgersHJWeakResidual_apply, burgersHJWeakResidual_apply]

section WeakFormTheorems

variable {L T ν βY βu : ℝ} {Y0 Yl fLeft fRight : ℝ → ℝ} {YBar uBar lam gam δlam δgam : ℝ × ℝ → ℝ}

/-- **First variation theorem for the viscous dual Burgers–HJ action functional**. -/
theorem hasDerivAt_viscousBurgersHJDualAction (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hfL : ContinuousOn fLeft (Set.Icc 0 T)) (hfR : ContinuousOn fRight (Set.Icc 0 T))
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 lam p)
    (hgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 gam p)
    (hδlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δlam p)
    (hδgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δgam p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + lam p) :
    HasDerivAt (fun ε ↦ viscousBurgersHJDualAction L T ν βY βu Y0 Yl fLeft fRight YBar uBar
        (fun p ↦ lam p + ε * δlam p) (fun p ↦ gam p + ε * δgam p))
      (viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam δlam δgam)
      0 := by
  obtain ⟨hlam_c, hlam_dx, hlam_dt, hlam_px, hlam_pt⟩ := c1_slice_props_of_contDiffAt hlam
  obtain ⟨hgam_c, hgam_dx, _, hgam_px, _⟩ := c1_slice_props_of_contDiffAt hgam
  obtain ⟨hδlam_c, hδlam_dx, hδlam_dt, hδlam_px, hδlam_pt⟩ := c1_slice_props_of_contDiffAt hδlam
  obtain ⟨hδgam_c, hδgam_dx, _, hδgam_px, _⟩ := c1_slice_props_of_contDiffAt hδgam
  rw [spaceTimeClosedRect_def] at hYBar huBar hlam_c hlam_dx hlam_dt hlam_px hlam_pt hgap hgam_c
  rw [spaceTimeClosedRect_def] at hgam_dx hgam_px hδlam_c hδlam_dx hδlam_dt hδlam_px hδlam_pt
  rw [spaceTimeClosedRect_def] at hδgam_c hδgam_dx hδgam_px
  let R : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 T
  have hKR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨pMin, hpMin_mem, hpMin⟩ := hKR.exists_isMinOn ⟨(0, 0), ⟨le_rfl, hL⟩, ⟨le_rfl, hT⟩⟩
    ((continuousOn_const (c := βu)).add hlam_c)
  let m : ℝ := βu + lam pMin; have hm_pos : 0 < m := hgap pMin hpMin_mem
  obtain ⟨B, hB⟩ := hKR.bddAbove_image hδlam_c.norm
  let M : ℝ := max B 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let δ : ℝ := m / (2 * M); have hδ_pos : 0 < δ := div_pos hm_pos (mul_pos zero_lt_two hM_pos)
  have hden_pos : ∀ ε ∈ Set.Icc (-δ) δ, ∀ p ∈ R, 0 < βu + (lam p + ε * δlam p) :=
    fun ε hε p hp ↦ by
      have hm_le : m ≤ βu + lam p := hpMin hp; have hB_le : ‖δlam p‖ ≤ B := hB ⟨p, hp, rfl⟩
      have hp_abs : |δlam p| ≤ M := (Real.norm_eq_abs _ ▸ hB_le).trans (le_max_left B 1)
      have hprod : |ε * δlam p| ≤ m / 2 := by
        rw [abs_mul]
        calc |ε| * |δlam p| ≤ δ * M := mul_le_mul (abs_le.mpr hε) hp_abs (abs_nonneg _) hδ_pos.le
          _ = m / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
      linarith [hm_le, neg_abs_le (ε * δlam p)]
  let P : Set (ℝ × (ℝ × ℝ)) := Set.Icc (-δ) δ ×ˢ R
  have proj_P : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f R →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ f q.2) P :=
    fun hf ↦ hf.comp continuousOn_snd fun _ hq ↦ hq.2
  have aff_P : ∀ {f g : ℝ × ℝ → ℝ}, ContinuousOn f R → ContinuousOn g R →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ f q.2 + q.1 * g q.2) P :=
    fun hf hg ↦ (proj_P hf).add (continuousOn_fst.mul (proj_P hg))
  let lamEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ lam p + ε * δlam p
  let gamEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ gam p + ε * δgam p
  let dtLamEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ partialT lam p.1 p.2 + ε * partialT δlam p.1 p.2
  let dxLamEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ partialX lam p.1 p.2 + ε * partialX δlam p.1 p.2
  let dxGamEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ partialX gam p.1 p.2 + ε * partialX δgam p.1 p.2
  let YEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    burgersHJDtPYFormula βY (YBar p) (dtLamEps ε p) (dxGamEps ε p)
  let uEps : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    viscousBurgersHJDtPUFormula ν βu (uBar p) (lamEps ε p) (gamEps ε p) (dxLamEps ε p)
  let F : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    viscousBurgersHJLagrangian ν βY βu (YEps ε p) (uEps ε p) (YBar p) (uBar p)
      (lamEps ε p) (gamEps ε p) (dtLamEps ε p) (dxLamEps ε p) (dxGamEps ε p)
  let F' : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ -YEps ε p * partialT δlam p.1 p.2 +
    (uEps ε p) ^ 2 * δlam p / 2 - YEps ε p * partialX δgam p.1 p.2 +
    ν * uEps ε p * partialX δlam p.1 p.2 - uEps ε p * δgam p
  have hlamE_P := aff_P hlam_c hδlam_c; have hgamE_P := aff_P hgam_c hδgam_c
  have hdtLE_P := aff_P hlam_pt hδlam_pt; have hdxLE_P := aff_P hlam_px hδlam_px
  have hdxGE_P := aff_P hgam_px hδgam_px
  have hYE_P : ContinuousOn (Function.uncurry YEps) P := by
    convert (proj_P hYBar).add ((hdtLE_P.add hdxGE_P).div_const βY) using 1; ext ⟨ε, p⟩
    simp only [YEps, Function.uncurry, burgersHJDtPYFormula_apply, dtLamEps, dxGamEps, Pi.add_apply]
  have huE_P : ContinuousOn (Function.uncurry uEps) P := by
    convert (proj_P huBar).add (((hgamE_P.sub (hlamE_P.mul (proj_P huBar))).sub
      ((continuousOn_const (c := ν)).mul hdxLE_P)).div
      ((continuousOn_const (c := βu)).add hlamE_P)
      fun q hq ↦ (hden_pos q.1 hq.1 q.2 hq.2).ne') using 1; ext ⟨ε, p⟩
    simp only [uEps, Function.uncurry, viscousBurgersHJDtPUFormula_apply, lamEps, gamEps, dxLamEps,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  have hF_P : ContinuousOn (Function.uncurry F) P := by
    convert (((((hYE_P.neg.mul hdtLE_P).add (((huE_P.pow 2).mul hlamE_P).div_const 2)).sub
      (hYE_P.mul hdxGE_P)).add (((continuousOn_const (c := ν)).mul huE_P).mul hdxLE_P)).sub
      (huE_P.mul hgamE_P)).add
      (((continuousOn_const (c := βY / 2)).mul ((hYE_P.sub (proj_P hYBar)).pow 2)).add
        ((continuousOn_const (c := βu / 2)).mul ((huE_P.sub (proj_P huBar)).pow 2))) using 1
    ext ⟨ε, p⟩
    simp only [F, Function.uncurry, viscousBurgersHJLagrangian_apply, burgersHJAuxPot_apply,
      dtLamEps, dxLamEps, dxGamEps, lamEps, gamEps, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.mul_apply, Pi.pow_apply]
  have hF'_P : ContinuousOn (Function.uncurry F') P := ((((hYE_P.neg.mul (proj_P hδlam_pt)).add
    (((huE_P.pow 2).mul (proj_P hδlam_c)).div_const 2)).sub (hYE_P.mul (proj_P hδgam_px))).add
    ((continuousOn_const.mul huE_P).mul (proj_P hδlam_px))).sub (huE_P.mul (proj_P hδgam_c))
  have hBulk := hasDerivAt_rectIntegral_of_continuousOn hδ_pos hL hT hF_P hF'_P fun ε hε p hp ↦
    hasDerivAt_viscousBurgersHJLagrangian_dtp_param hβY (hden_pos ε hε p hp).ne'
  have hBulk_eq : ∀ ε, rectIntegral 0 L 0 T
        (fun p ↦ viscousBurgersHJLagrangian ν βY βu
          (burgersHJDtPY βY YBar (fun q ↦ lam q + ε * δlam q) (fun q ↦ gam q + ε * δgam q) p)
          (viscousBurgersHJDtPU ν βu uBar (fun q ↦ lam q + ε * δlam q)
            (fun q ↦ gam q + ε * δgam q) p) (YBar p) (uBar p) (lam p + ε * δlam p)
          (gam p + ε * δgam p) (partialT (fun q ↦ lam q + ε * δlam q) p.1 p.2)
          (partialX (fun q ↦ lam q + ε * δlam q) p.1 p.2)
          (partialX (fun q ↦ gam q + ε * δgam q) p.1 p.2)) =
      rectIntegral 0 L 0 T (F ε) := fun ε ↦ rectIntegral_congr hL hT fun p hp ↦ by
    have hpt : partialT (fun q ↦ lam q + ε * δlam q) p.1 p.2 =
        partialT lam p.1 p.2 + ε * partialT δlam p.1 p.2 := by
      rw [partialT_add (v := fun q ↦ ε * δlam q) (hlam_dt p hp) ((hδlam_dt p hp).const_mul ε),
        partialT_smul]
    have hpxL : partialX (fun q ↦ lam q + ε * δlam q) p.1 p.2 =
        partialX lam p.1 p.2 + ε * partialX δlam p.1 p.2 := by
      rw [partialX_add (v := fun q ↦ ε * δlam q) (hlam_dx p hp) ((hδlam_dx p hp).const_mul ε),
        partialX_smul]
    have hpxG : partialX (fun q ↦ gam q + ε * δgam q) p.1 p.2 =
        partialX gam p.1 p.2 + ε * partialX δgam p.1 p.2 := by
      rw [partialX_add (v := fun q ↦ ε * δgam q) (hgam_dx p hp) ((hδgam_dx p hp).const_mul ε),
        partialX_smul]
    simp only [F, YEps, uEps, lamEps, gamEps, dtLamEps, dxLamEps, dxGamEps,
      burgersHJDtPY_apply, viscousBurgersHJDtPU_apply, hpt, hpxL, hpxG]
  have hF'0_eq := rectIntegral_congr (xl := 0) (xr := L) (t0 := 0) (t1 := T) (f := F' 0)
    (g := fun p ↦ -burgersHJDtPY βY YBar lam gam p * partialT δlam p.1 p.2 +
      (viscousBurgersHJDtPU ν βu uBar lam gam p) ^ 2 * δlam p / 2 -
      burgersHJDtPY βY YBar lam gam p * partialX δgam p.1 p.2 +
      ν * viscousBurgersHJDtPU ν βu uBar lam gam p * partialX δlam p.1 p.2 -
      viscousBurgersHJDtPU ν βu uBar lam gam p * δgam p) hL hT fun p _ ↦ by
    simp [F', YEps, uEps, lamEps, gamEps, dtLamEps, dxLamEps, dxGamEps,
      burgersHJDtPY_apply, viscousBurgersHJDtPU_apply]
  rw [hF'0_eq] at hBulk
  have hBulk' := hBulk.congr_of_eventuallyEq (Eventually.of_forall hBulk_eq)
  have hBfR := hasDerivAt_affine_boundary_integral hδ_pos hT hfR
    (continuousOn_sliceT ⟨hL, le_rfl⟩ hlam_c) (continuousOn_sliceT ⟨hL, le_rfl⟩ hδlam_c)
  have hBfL := hasDerivAt_affine_boundary_integral hδ_pos hT hfL
    (continuousOn_sliceT ⟨le_rfl, hL⟩ hlam_c) (continuousOn_sliceT ⟨le_rfl, hL⟩ hδlam_c)
  have hBY0 := hasDerivAt_affine_boundary_integral hδ_pos hL hY0
    (continuousOn_sliceX hT hlam_c) (continuousOn_sliceX hT hδlam_c)
  have hBYl := hasDerivAt_affine_boundary_integral hδ_pos hT hYl
    (continuousOn_sliceT ⟨le_rfl, hL⟩ hgam_c) (continuousOn_sliceT ⟨le_rfl, hL⟩ hδgam_c)
  simp only [viscousBurgersHJDualAction_apply, viscousBurgersHJPreDualAction_apply,
    viscousBurgersHJWeakResidual_apply]
  exact ((hBulk'.sub (hBfR.sub hBfL)).sub hBY0).sub hBYl

/-- **First variation theorem for the inviscid dual Burgers–HJ action functional**. -/
theorem hasDerivAt_burgersHJDualAction (hL : 0 ≤ L) (hT : 0 ≤ T) (hβY : βY ≠ 0)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hYBar : ContinuousOn YBar (spaceTimeClosedRect 0 L T))
    (huBar : ContinuousOn uBar (spaceTimeClosedRect 0 L T))
    (hlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 lam p)
    (hgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 gam p)
    (hδlam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δlam p)
    (hδgam : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 δgam p)
    (hgap : ∀ p ∈ spaceTimeClosedRect 0 L T, 0 < βu + lam p) :
    HasDerivAt (fun ε ↦ burgersHJDualAction L T βY βu Y0 Yl YBar uBar
        (fun p ↦ lam p + ε * δlam p) (fun p ↦ gam p + ε * δgam p))
      (burgersHJWeakResidual L T βY βu Y0 Yl YBar uBar lam gam δlam δgam) 0 := by
  have h := hasDerivAt_viscousBurgersHJDualAction (ν := 0) (fLeft := 0) (fRight := 0) hL hT hβY
    hY0 hYl continuousOn_const continuousOn_const hYBar huBar hlam hgam hδlam hδgam hgap
  simpa only [viscousBurgersHJDualAction_zero_nu, viscousBurgersHJWeakResidual_zero_nu] using h

/-- **Two-dimensional integration-by-parts decomposition** of `viscousBurgersHJWeakResidual`. -/
theorem viscousBurgersHJWeakResidual_eq_ibp (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hfL : ContinuousOn fLeft (Set.Icc 0 T)) (hfR : ContinuousOn fRight (Set.Icc 0 T))
    (hYHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPY βY YBar lam gam) p)
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T,
      ContDiffAt ℝ 1 (viscousBurgersHJDtPU ν βu uBar lam gam) p)
    (hδlam : ContDiff ℝ ∞ δlam) (hδgam : ContDiff ℝ ∞ δgam)
    (hδlamT : ∀ x, δlam (x, T) = 0) (hδgamL : ∀ t, δgam (L, t) = 0) :
    let YHat := burgersHJDtPY βY YBar lam gam
    let uHat := viscousBurgersHJDtPU ν βu uBar lam gam
    viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam δlam δgam =
      rectIntegral 0 L 0 T
        (fun p ↦ (partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 - ν * partialX uHat p.1 p.2) *
          δlam p) +
      rectIntegral 0 L 0 T (fun p ↦ (partialX YHat p.1 p.2 - uHat p) * δgam p) +
      (∫ x in 0..L, (YHat (x, 0) - Y0 x) * δlam (x, 0)) +
      (∫ t in 0..T, (YHat (0, t) - Yl t) * δgam (0, t)) +
      (∫ t in 0..T, (ν * uHat (L, t) - fRight t) * δlam (L, t)) -
      (∫ t in 0..T, (ν * uHat (0, t) - fLeft t) * δlam (0, t)) := by
  intro YHat uHat
  obtain ⟨hY_c, hY_dx, hY_dt, hY_px, hY_pt⟩ := c1_slice_props_of_contDiffAt hYHat
  obtain ⟨hu_c, hu_dx, _, hu_px, _⟩ := c1_slice_props_of_contDiffAt huHat
  obtain ⟨hδl_c, hδl_dx, hδl_dt, hδl_px, hδl_pt⟩ := c1_slice_props_of_contDiffAt
    (S := spaceTimeClosedRect 0 L T) fun _ _ ↦ (hδlam.of_le (by simp)).contDiffAt
  obtain ⟨hδg_c, hδg_dx, _, hδg_px, _⟩ := c1_slice_props_of_contDiffAt
    (S := spaceTimeClosedRect 0 L T) fun _ _ ↦ (hδgam.of_le (by simp)).contDiffAt
  let R : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 T
  rw [spaceTimeClosedRect_def] at hY_c hY_dx hY_dt hY_px hY_pt hu_c hu_dx hu_px
  rw [spaceTimeClosedRect_def] at hδl_c hδl_dx hδl_dt hδl_px hδl_pt hδg_c hδg_dx hδg_px
  have hibpT_Y := rectIntegral_mul_partialT_eq hL hT hY_c hδl_c
    (fun x hx t ht ↦ hY_dt (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩)
    (fun x hx t ht ↦ hδl_dt (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩) hY_pt hδl_pt
  have hibpX_Y := rectIntegral_mul_partialX_eq hL hT hY_c hδg_c
    (fun x hx t ht ↦ hY_dx (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩)
    (fun x hx t ht ↦ hδg_dx (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩) hY_px hδg_px
  have hibpX_u := rectIntegral_mul_partialX_eq hL hT hu_c hδl_c
    (fun x hx t ht ↦ hu_dx (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩)
    (fun x hx t ht ↦ hδl_dx (x, t) ⟨Ioo_subset_Icc_self hx, ht⟩) hu_px hδl_px
  have hbndT_Y : (∫ x in 0..L, (YHat (x, T) * δlam (x, T) - YHat (x, 0) * δlam (x, 0))) =
      -∫ x in 0..L, YHat (x, 0) * δlam (x, 0) := by
    simp only [hδlamT, mul_zero, zero_sub, intervalIntegral.integral_neg]
  have hbndX_Y : (∫ t in 0..T, (YHat (L, t) * δgam (L, t) - YHat (0, t) * δgam (0, t))) =
      -∫ t in 0..T, YHat (0, t) * δgam (0, t) := by
    simp only [hδgamL, mul_zero, zero_sub, intervalIntegral.integral_neg]
  have hbndX_u : (∫ t in 0..T, (uHat (L, t) * δlam (L, t) - uHat (0, t) * δlam (0, t))) =
      (∫ t in 0..T, uHat (L, t) * δlam (L, t)) - ∫ t in 0..T, uHat (0, t) * δlam (0, t) := by
    have hi : ∀ {x₀ : ℝ}, x₀ ∈ Set.Icc 0 L →
        IntervalIntegrable (fun t ↦ uHat (x₀, t) * δlam (x₀, t)) volume 0 T := fun hx₀ ↦ by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
      exact (continuousOn_sliceT hx₀ hu_c).mul (continuousOn_sliceT hx₀ hδl_c)
    exact intervalIntegral.integral_sub (hi ⟨hL, le_rfl⟩) (hi ⟨le_rfl, hL⟩)
  have hbulk_lhs :
      rectIntegral 0 L 0 T (fun p ↦ -YHat p * partialT δlam p.1 p.2 +
        (uHat p) ^ 2 * δlam p / 2 - YHat p * partialX δgam p.1 p.2 +
        ν * uHat p * partialX δlam p.1 p.2 - uHat p * δgam p) =
      -rectIntegral 0 L 0 T (fun p ↦ YHat p * partialT δlam p.1 p.2) +
        rectIntegral 0 L 0 T (fun p ↦ (uHat p) ^ 2 * δlam p / 2) -
        rectIntegral 0 L 0 T (fun p ↦ YHat p * partialX δgam p.1 p.2) +
        ν * rectIntegral 0 L 0 T (fun p ↦ uHat p * partialX δlam p.1 p.2) -
        rectIntegral 0 L 0 T (fun p ↦ uHat p * δgam p) :=
    (congrArg (rectIntegral 0 L 0 T) (funext fun _ ↦ by ring)).trans
      (rectIntegral_lin5 (c := ν) hL hT (hY_c.mul hδl_pt) (((hu_c.pow 2).mul hδl_c).div_const 2)
        (hY_c.mul hδg_px) (hu_c.mul hδl_px) (hu_c.mul hδg_c))
  have hbulk_rhs : rectIntegral 0 L 0 T
        (fun p ↦ (partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 - ν * partialX uHat p.1 p.2) *
          δlam p) +
      rectIntegral 0 L 0 T (fun p ↦ (partialX YHat p.1 p.2 - uHat p) * δgam p) =
      rectIntegral 0 L 0 T (fun p ↦ partialT YHat p.1 p.2 * δlam p) +
        rectIntegral 0 L 0 T (fun p ↦ (uHat p) ^ 2 * δlam p / 2) -
        ν * rectIntegral 0 L 0 T (fun p ↦ partialX uHat p.1 p.2 * δlam p) +
        rectIntegral 0 L 0 T (fun p ↦ partialX YHat p.1 p.2 * δgam p) -
        rectIntegral 0 L 0 T (fun p ↦ uHat p * δgam p) := by
    have hA : rectIntegral 0 L 0 T (fun p ↦ (partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 -
          ν * partialX uHat p.1 p.2) * δlam p) =
        rectIntegral 0 L 0 T (fun p ↦ partialT YHat p.1 p.2 * δlam p) +
          rectIntegral 0 L 0 T (fun p ↦ (uHat p) ^ 2 * δlam p / 2) -
          ν * rectIntegral 0 L 0 T (fun p ↦ partialX uHat p.1 p.2 * δlam p) := by
      have h1 : ContinuousOn (fun p ↦ partialT YHat p.1 p.2 * δlam p) R := hY_pt.mul hδl_c
      have h2 : ContinuousOn (fun p ↦ (uHat p) ^ 2 * δlam p / 2) R :=
        ((hu_c.pow 2).mul hδl_c).div_const 2
      have h3 : ContinuousOn (fun p ↦ ν * (partialX uHat p.1 p.2 * δlam p)) R :=
        continuousOn_const.mul (hu_px.mul hδl_c)
      rw [show (fun p ↦ (partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 -
            ν * partialX uHat p.1 p.2) * δlam p) =
          fun p ↦ (partialT YHat p.1 p.2 * δlam p + (uHat p) ^ 2 * δlam p / 2) -
            ν * (partialX uHat p.1 p.2 * δlam p) from funext fun _ ↦ by ring,
        rectIntegral_sub (f := fun p ↦ partialT YHat p.1 p.2 * δlam p + (uHat p) ^ 2 * δlam p / 2)
          (g := fun p ↦ ν * (partialX uHat p.1 p.2 * δlam p)) hL hT (h1.add h2) h3,
        rectIntegral_add (f := fun p ↦ partialT YHat p.1 p.2 * δlam p)
          (g := fun p ↦ (uHat p) ^ 2 * δlam p / 2) hL hT h1 h2,
        rectIntegral_smul]
    have hB := (congrArg (rectIntegral 0 L 0 T) (funext fun _ ↦ sub_mul _ _ _)).trans
      (rectIntegral_sub hL hT (hY_px.mul hδg_c) (hu_c.mul hδg_c))
    rw [hA, hB]; ring
  have hbnd_Y0 := intervalIntegral_sub_mul hL
    (continuousOn_sliceX hT hY_c) hY0 (continuousOn_sliceX hT hδl_c)
  have hbnd_Yl := intervalIntegral_sub_mul hT
    (continuousOn_sliceT ⟨le_rfl, hL⟩ hY_c) hYl (continuousOn_sliceT ⟨le_rfl, hL⟩ hδg_c)
  have hbnd_f : ∀ {x₀ : ℝ} {f : ℝ → ℝ}, x₀ ∈ Set.Icc 0 L → ContinuousOn f (Set.Icc 0 T) →
      (∫ t in 0..T, (ν * uHat (x₀, t) - f t) * δlam (x₀, t)) =
        (∫ t in 0..T, (ν * uHat (x₀, t)) * δlam (x₀, t)) - ∫ t in 0..T, f t * δlam (x₀, t) :=
    fun hx₀ hf ↦ intervalIntegral_sub_mul hT
      ((continuousOn_const (c := ν)).mul (continuousOn_sliceT hx₀ hu_c)) hf
      (continuousOn_sliceT hx₀ hδl_c)
  rw [viscousBurgersHJWeakResidual_apply, hbulk_lhs, hibpT_Y, hibpX_Y, hibpX_u,
    hbndT_Y, hbndX_Y, hbndX_u, hbulk_rhs, hbnd_Y0, hbnd_Yl,
    hbnd_f ⟨hL, le_rfl⟩ hfR, hbnd_f ⟨le_rfl, hL⟩ hfL]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]; ring

/-- **Two-dimensional integration-by-parts decomposition** of `burgersHJWeakResidual`. -/
theorem burgersHJWeakResidual_eq_ibp (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hYHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPY βY YBar lam gam) p)
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPU βu uBar lam gam) p)
    (hδlam : ContDiff ℝ ∞ δlam) (hδgam : ContDiff ℝ ∞ δgam)
    (hδlamT : ∀ x, δlam (x, T) = 0) (hδgamL : ∀ t, δgam (L, t) = 0) :
    let YHat := burgersHJDtPY βY YBar lam gam
    let uHat := burgersHJDtPU βu uBar lam gam
    burgersHJWeakResidual L T βY βu Y0 Yl YBar uBar lam gam δlam δgam =
      rectIntegral 0 L 0 T (fun p ↦ (partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2) * δlam p) +
      rectIntegral 0 L 0 T (fun p ↦ (partialX YHat p.1 p.2 - uHat p) * δgam p) +
      (∫ x in 0..L, (YHat (x, 0) - Y0 x) * δlam (x, 0)) +
      (∫ t in 0..T, (YHat (0, t) - Yl t) * δgam (0, t)) := by
  have huHat' : ∀ p ∈ spaceTimeClosedRect 0 L T,
      ContDiffAt ℝ 1 (viscousBurgersHJDtPU 0 βu uBar lam gam) p := by
    simpa only [viscousBurgersHJDtPU_zero_nu] using huHat
  have h := viscousBurgersHJWeakResidual_eq_ibp (ν := 0) (fLeft := 0) (fRight := 0) hL hT hY0 hYl
    continuousOn_const continuousOn_const hYHat huHat' hδlam hδgam hδlamT hδgamL
  simpa only [viscousBurgersHJWeakResidual_zero_nu, viscousBurgersHJDtPU_zero_nu,
    zero_mul, sub_zero, Pi.zero_apply, intervalIntegral.integral_zero, add_zero] using h

private lemma viscousWeakResidual_eq_bnd_of_bulk_zero (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hfL : ContinuousOn fLeft (Set.Icc 0 T)) (hfR : ContinuousOn fRight (Set.Icc 0 T))
    (hYHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPY βY YBar lam gam) p)
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T,
      ContDiffAt ℝ 1 (viscousBurgersHJDtPU ν βu uBar lam gam) p)
    (hpde1 : ∀ p ∈ spaceTimeRect 0 L T, partialT (burgersHJDtPY βY YBar lam gam) p.1 p.2 +
      (viscousBurgersHJDtPU ν βu uBar lam gam p) ^ 2 / 2 -
      ν * partialX (viscousBurgersHJDtPU ν βu uBar lam gam) p.1 p.2 = 0)
    (hpde2 : ∀ p ∈ spaceTimeRect 0 L T,
      partialX (burgersHJDtPY βY YBar lam gam) p.1 p.2 = viscousBurgersHJDtPU ν βu uBar lam gam p)
    (hδl : ContDiff ℝ ∞ δlam) (hδg : ContDiff ℝ ∞ δgam)
    (hδlT : ∀ x, δlam (x, T) = 0) (hδgL : ∀ t, δgam (L, t) = 0) :
    let YHat := burgersHJDtPY βY YBar lam gam
    let uHat := viscousBurgersHJDtPU ν βu uBar lam gam
    viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam δlam δgam =
      (∫ x in 0..L, (YHat (x, 0) - Y0 x) * δlam (x, 0)) +
      (∫ t in 0..T, (YHat (0, t) - Yl t) * δgam (0, t)) +
      (∫ t in 0..T, (ν * uHat (L, t) - fRight t) * δlam (L, t)) -
      (∫ t in 0..T, (ν * uHat (0, t) - fLeft t) * δlam (0, t)) := by
  intro YHat uHat
  obtain ⟨_, _, _, hY_px, hY_pt⟩ := c1_slice_props_of_contDiffAt hYHat
  obtain ⟨hu_c, _, _, hu_px, _⟩ := c1_slice_props_of_contDiffAt huHat
  rw [spaceTimeClosedRect_def] at hY_px hY_pt hu_c hu_px
  have h1 : ContinuousOn (fun p ↦ (partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 -
      ν * partialX uHat p.1 p.2) * δlam p) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    ((hY_pt.add ((hu_c.pow 2).div_const 2)).sub (continuousOn_const.mul hu_px)).mul
      hδl.continuous.continuousOn
  have h2 : ContinuousOn (fun p ↦ (partialX YHat p.1 p.2 - uHat p) * δgam p)
      (Set.Icc 0 L ×ˢ Set.Icc 0 T) := (hY_px.sub hu_c).mul hδg.continuous.continuousOn
  rw [viscousBurgersHJWeakResidual_eq_ibp hL hT hY0 hYl hfL hfR hYHat huHat hδl hδg hδlT hδgL,
    rectIntegral_mul_eq_zero_of_Ioo hL hT h1 hpde1,
    rectIntegral_mul_eq_zero_of_Ioo hL hT h2 fun p hp ↦ sub_eq_zero.mpr (hpde2 p hp)]
  ring

/-- **Euler–Lagrange recovery equivalence (viscous with Dirichlet $\lambda$ on $x = 0, L$)**. -/
theorem viscousBurgersHJWeakResidual_dirichlet_eq_zero_iff_eulerLagrange
    (hL : 0 < L) (hT : 0 < T)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hfL : ContinuousOn fLeft (Set.Icc 0 T)) (hfR : ContinuousOn fRight (Set.Icc 0 T))
    (hYHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPY βY YBar lam gam) p)
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T,
      ContDiffAt ℝ 1 (viscousBurgersHJDtPU ν βu uBar lam gam) p) :
    let YHat := burgersHJDtPY βY YBar lam gam
    let uHat := viscousBurgersHJDtPU ν βu uBar lam gam
    (∀ δlam δgam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → ContDiff ℝ ∞ δgam →
        (∀ x, δlam (x, T) = 0) → (∀ t, δlam (0, t) = 0) → (∀ t, δlam (L, t) = 0) →
        (∀ t, δgam (L, t) = 0) →
        viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam δlam δgam =
          0) ↔
      (∀ p ∈ spaceTimeRect 0 L T,
        partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 - ν * partialX uHat p.1 p.2 = 0) ∧
      (∀ p ∈ spaceTimeRect 0 L T, partialX YHat p.1 p.2 = uHat p) ∧
      (∀ x ∈ Set.Ioo 0 L, YHat (x, 0) = Y0 x) ∧ (∀ t ∈ Set.Ioo 0 T, YHat (0, t) = Yl t) := by
  intro YHat uHat
  obtain ⟨hY_c, _, _, hY_px, hY_pt⟩ := c1_slice_props_of_contDiffAt hYHat
  obtain ⟨hu_c, _, _, hu_px, _⟩ := c1_slice_props_of_contDiffAt huHat
  rw [spaceTimeClosedRect_def] at hY_c hY_px hY_pt hu_c hu_px
  have hsub : spaceTimeRect 0 L T ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 T := by
    rw [spaceTimeRect_def]; exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hz0 : (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 := rfl
  constructor
  · intro hres
    have hpde1 : ∀ p ∈ spaceTimeRect 0 L T,
        partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 - ν * partialX uHat p.1 p.2 = 0 := by
      refine eq_zero_of_rectIntegral_mul_test_eq_zero
        (((hY_pt.add ((hu_c.pow 2).div_const 2)).sub (continuousOn_const.mul hu_px)).mono hsub)
        fun φ hφ hsupp ↦ ?_
      obtain ⟨hφ0, hφL, hφb, hφT⟩ := eq_zero_on_boundary_of_tsupport_subset_spaceTimeRect hsupp
      have h0 := hres φ 0 hφ contDiff_const hφT hφ0 hφL (fun _ ↦ rfl)
      rw [viscousBurgersHJWeakResidual_eq_ibp (δgam := 0) hL.le hT.le hY0 hYl hfL hfR hYHat huHat
        hφ contDiff_const hφT (fun _ ↦ rfl)] at h0
      simpa only [hφb, hφL, hφ0, Pi.zero_apply, mul_zero, hz0, rectIntegral_zero,
        intervalIntegral.integral_zero, add_zero, sub_zero] using h0
    have hpde2 : ∀ p ∈ spaceTimeRect 0 L T, partialX YHat p.1 p.2 = uHat p := by
      have hdiff_c : ContinuousOn (fun p ↦ partialX YHat p.1 p.2 - uHat p)
          (spaceTimeRect 0 L T) := (hY_px.sub hu_c).mono hsub
      refine fun p hp ↦ sub_eq_zero.mp (eq_zero_of_rectIntegral_mul_test_eq_zero
        hdiff_c (fun φ hφ hsupp ↦ ?_) p hp)
      obtain ⟨hφ0, hφL, _, _⟩ := eq_zero_on_boundary_of_tsupport_subset_spaceTimeRect hsupp
      have h0 := hres 0 φ contDiff_const hφ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hφL
      rw [viscousBurgersHJWeakResidual_eq_ibp (δlam := 0) hL.le hT.le hY0 hYl hfL hfR hYHat huHat
        contDiff_const hφ (fun _ ↦ rfl) hφL] at h0
      simpa only [hφ0, Pi.zero_apply, mul_zero, hz0, rectIntegral_zero,
        intervalIntegral.integral_zero, add_zero, zero_add, sub_zero] using h0
    have hic : ∀ x ∈ Set.Ioo 0 L, YHat (x, 0) = Y0 x := by
      refine eq_of_intervalIntegral_unitCutoff_mul_eq_zero hT
        (((continuousOn_sliceX hT.le hY_c).sub hY0).mono Ioo_subset_Icc_self)
        fun ψ hψ hsupp ↦ ?_
      let δl : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * unitCutoff T p.2
      have hδ_cd : ContDiff ℝ ∞ δl :=
        (hψ.comp contDiff_fst).mul ((contDiff_infty_unitCutoff T).comp contDiff_snd)
      have hδT : ∀ x, δl (x, T) = 0 := fun _ ↦ by simp [δl, unitCutoff_self hT]
      have hδ0 : ∀ t, δl (0, t) = 0 := fun _ ↦ by
        simp [δl, test_eq_zero_outside_Ioo hsupp (s := 0) (fun h ↦ lt_irrefl 0 h.1)]
      have hδL : ∀ t, δl (L, t) = 0 := fun _ ↦ by
        simp [δl, test_eq_zero_outside_Ioo hsupp (s := L) (fun h ↦ lt_irrefl L h.2)]
      have h0 := hres δl 0 hδ_cd contDiff_const hδT hδ0 hδL (fun _ ↦ rfl)
      rw [viscousWeakResidual_eq_bnd_of_bulk_zero (δgam := 0) hL.le hT.le hY0 hYl hfL hfR hYHat
        huHat hpde1 hpde2 hδ_cd contDiff_const hδT (fun _ ↦ rfl)] at h0
      simpa only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, hδL, hδ0, add_zero,
        sub_zero, δl, mul_comm (unitCutoff T 0)] using h0
    have hbc : ∀ t ∈ Set.Ioo 0 T, YHat (0, t) = Yl t := by
      refine eq_of_intervalIntegral_unitCutoff_mul_eq_zero hL
        (((continuousOn_sliceT ⟨le_rfl, hL.le⟩ hY_c).sub hYl).mono Ioo_subset_Icc_self)
        fun χ hχ hsupp ↦ ?_
      let δg : ℝ × ℝ → ℝ := fun p ↦ unitCutoff L p.1 * χ p.2
      have hδ_cd : ContDiff ℝ ∞ δg :=
        ((contDiff_infty_unitCutoff L).comp contDiff_fst).mul (hχ.comp contDiff_snd)
      have hδL : ∀ t, δg (L, t) = 0 := fun _ ↦ by simp [δg, unitCutoff_self hL]
      have h0 := hres 0 δg contDiff_const hδ_cd (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hδL
      rw [viscousWeakResidual_eq_bnd_of_bulk_zero (δlam := 0) hL.le hT.le hY0 hYl hfL hfR hYHat
        huHat hpde1 hpde2 contDiff_const hδ_cd (fun _ ↦ rfl) hδL] at h0
      simpa only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, add_zero, zero_add,
        sub_zero, δg] using h0
    exact ⟨hpde1, hpde2, hic, hbc⟩
  · rintro ⟨hpde1, hpde2, hic, hbc⟩ δl δg hδl hδg hδlT hδl0 hδlL hδgL
    rw [viscousWeakResidual_eq_bnd_of_bulk_zero hL.le hT.le hY0 hYl hfL hfR hYHat huHat
      hpde1 hpde2 hδl hδg hδlT hδgL,
      intervalIntegral_mul_eq_zero_of_Ioo hL.le fun x hx ↦ sub_eq_zero.mpr (hic x hx),
      intervalIntegral_mul_eq_zero_of_Ioo hT.le fun t ht ↦ sub_eq_zero.mpr (hbc t ht)]
    simp only [hδlL, hδl0, mul_zero, intervalIntegral.integral_zero, add_zero, sub_zero]

/-- **Euler–Lagrange recovery equivalence (viscous with free $\lambda$ at $x = 0, L$)**:
vanishing of `viscousBurgersHJWeakResidual` for variations with $\delta\lambda(\cdot, T) = 0$
and $\delta\gamma(L, \cdot) = 0$ recovers the viscous Burgers–HJ system, side conditions, and
natural boundary conditions $\nu\,\hat{u}(0, t) = f_L(t)$ and $\nu\,\hat{u}(L, t) = f_R(t)$. -/
theorem viscousBurgersHJWeakResidual_eq_zero_iff_eulerLagrange (hL : 0 < L) (hT : 0 < T)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hfL : ContinuousOn fLeft (Set.Icc 0 T)) (hfR : ContinuousOn fRight (Set.Icc 0 T))
    (hYHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPY βY YBar lam gam) p)
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T,
      ContDiffAt ℝ 1 (viscousBurgersHJDtPU ν βu uBar lam gam) p) :
    let YHat := burgersHJDtPY βY YBar lam gam
    let uHat := viscousBurgersHJDtPU ν βu uBar lam gam
    (∀ δlam δgam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → ContDiff ℝ ∞ δgam →
        (∀ x, δlam (x, T) = 0) → (∀ t, δgam (L, t) = 0) →
        viscousBurgersHJWeakResidual L T ν βY βu Y0 Yl fLeft fRight YBar uBar lam gam δlam δgam =
          0) ↔
      (∀ p ∈ spaceTimeRect 0 L T,
        partialT YHat p.1 p.2 + (uHat p) ^ 2 / 2 - ν * partialX uHat p.1 p.2 = 0) ∧
      (∀ p ∈ spaceTimeRect 0 L T, partialX YHat p.1 p.2 = uHat p) ∧
      (∀ x ∈ Set.Ioo 0 L, YHat (x, 0) = Y0 x) ∧ (∀ t ∈ Set.Ioo 0 T, YHat (0, t) = Yl t) ∧
      (∀ t ∈ Set.Ioo 0 T, ν * uHat (0, t) = fLeft t) ∧
      (∀ t ∈ Set.Ioo 0 T, ν * uHat (L, t) = fRight t) := by
  intro YHat uHat
  obtain ⟨hu_c, _, _, _, _⟩ := c1_slice_props_of_contDiffAt huHat
  rw [spaceTimeClosedRect_def] at hu_c
  constructor
  · intro hres
    obtain ⟨hpde1, hpde2, hic, hbc⟩ :=
      (viscousBurgersHJWeakResidual_dirichlet_eq_zero_iff_eulerLagrange
        hL hT hY0 hYl hfL hfR hYHat huHat).mp
      fun δl δg hδl hδg hδlT _ _ hδgL ↦ hres δl δg hδl hδg hδlT hδgL
    have hnatL : ∀ t ∈ Set.Ioo 0 T, ν * uHat (0, t) = fLeft t := by
      refine eq_of_intervalIntegral_unitCutoff_mul_eq_zero hL
        (((continuousOn_const.mul (continuousOn_sliceT ⟨le_rfl, hL.le⟩ hu_c)).sub hfL).mono
          Ioo_subset_Icc_self) fun χ hχ hsupp ↦ ?_
      let δl : ℝ × ℝ → ℝ := fun p ↦ unitCutoff L p.1 * χ p.2
      have hδ_cd : ContDiff ℝ ∞ δl :=
        ((contDiff_infty_unitCutoff L).comp contDiff_fst).mul (hχ.comp contDiff_snd)
      have hδT : ∀ x, δl (x, T) = 0 := fun _ ↦ by
        simp [δl, test_eq_zero_outside_Ioo hsupp (s := T) (fun h ↦ lt_irrefl T h.2)]
      have h0 := hres δl 0 hδ_cd contDiff_const hδT (fun _ ↦ rfl)
      rw [viscousWeakResidual_eq_bnd_of_bulk_zero (δgam := 0) hL.le hT.le hY0 hYl hfL hfR hYHat
        huHat hpde1 hpde2 hδ_cd contDiff_const hδT (fun _ ↦ rfl),
        intervalIntegral_mul_eq_zero_of_Ioo hL.le fun x hx ↦ sub_eq_zero.mpr (hic x hx)] at h0
      simpa only [Pi.zero_apply, mul_zero, zero_mul, intervalIntegral.integral_zero,
        δl, unitCutoff_self hL, add_zero, zero_sub, neg_eq_zero] using h0
    have hnatR : ∀ t ∈ Set.Ioo 0 T, ν * uHat (L, t) = fRight t := by
      refine eq_of_intervalIntegral_unitCutoff_mul_eq_zero hL
        (((continuousOn_const.mul (continuousOn_sliceT ⟨hL.le, le_rfl⟩ hu_c)).sub hfR).mono
          Ioo_subset_Icc_self) fun χ hχ hsupp ↦ ?_
      let δl : ℝ × ℝ → ℝ := fun p ↦ unitCutoff L (L - p.1) * χ p.2
      have hδ_cd : ContDiff ℝ ∞ δl :=
        ((contDiff_infty_unitCutoff L).comp (contDiff_const.sub contDiff_fst)).mul
          (hχ.comp contDiff_snd)
      have hδT : ∀ x, δl (x, T) = 0 := fun _ ↦ by
        simp [δl, test_eq_zero_outside_Ioo hsupp (s := T) (fun h ↦ lt_irrefl T h.2)]
      have h0 := hres δl 0 hδ_cd contDiff_const hδT (fun _ ↦ rfl)
      rw [viscousWeakResidual_eq_bnd_of_bulk_zero (δgam := 0) hL.le hT.le hY0 hYl hfL hfR hYHat
        huHat hpde1 hpde2 hδ_cd contDiff_const hδT (fun _ ↦ rfl),
        intervalIntegral_mul_eq_zero_of_Ioo hL.le fun x hx ↦ sub_eq_zero.mpr (hic x hx)] at h0
      simpa only [Pi.zero_apply, mul_zero, zero_mul, intervalIntegral.integral_zero,
        δl, sub_zero, sub_self, unitCutoff_self hL, add_zero, zero_add] using h0
    exact ⟨hpde1, hpde2, hic, hbc, hnatL, hnatR⟩
  · rintro ⟨hpde1, hpde2, hic, hbc, hnatL, hnatR⟩ δl δg hδl hδg hδlT hδgL
    rw [viscousWeakResidual_eq_bnd_of_bulk_zero hL.le hT.le hY0 hYl hfL hfR hYHat huHat
      hpde1 hpde2 hδl hδg hδlT hδgL,
      intervalIntegral_mul_eq_zero_of_Ioo hL.le fun x hx ↦ sub_eq_zero.mpr (hic x hx),
      intervalIntegral_mul_eq_zero_of_Ioo hT.le fun t ht ↦ sub_eq_zero.mpr (hbc t ht),
      intervalIntegral_mul_eq_zero_of_Ioo hT.le fun t ht ↦ sub_eq_zero.mpr (hnatR t ht),
      intervalIntegral_mul_eq_zero_of_Ioo hT.le fun t ht ↦ sub_eq_zero.mpr (hnatL t ht)]
    ring

/-- **Euler–Lagrange recovery equivalence (inviscid Burgers–HJ)**. -/
theorem burgersHJWeakResidual_eq_zero_iff_eulerLagrange (hL : 0 < L) (hT : 0 < T)
    (hY0 : ContinuousOn Y0 (Set.Icc 0 L)) (hYl : ContinuousOn Yl (Set.Icc 0 T))
    (hYHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPY βY YBar lam gam) p)
    (huHat : ∀ p ∈ spaceTimeClosedRect 0 L T, ContDiffAt ℝ 1 (burgersHJDtPU βu uBar lam gam) p) :
    let YHat := burgersHJDtPY βY YBar lam gam
    let uHat := burgersHJDtPU βu uBar lam gam
    (∀ δlam δgam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → ContDiff ℝ ∞ δgam →
        (∀ x, δlam (x, T) = 0) → (∀ t, δgam (L, t) = 0) →
        burgersHJWeakResidual L T βY βu Y0 Yl YBar uBar lam gam δlam δgam = 0) ↔
      (∀ p ∈ spaceTimeRect 0 L T, partialT YHat p.1 p.2 = -(uHat p) ^ 2 / 2) ∧
      (∀ p ∈ spaceTimeRect 0 L T, partialX YHat p.1 p.2 = uHat p) ∧
      (∀ x ∈ Set.Ioo 0 L, YHat (x, 0) = Y0 x) ∧ (∀ t ∈ Set.Ioo 0 T, YHat (0, t) = Yl t) := by
  intro YHat uHat
  have huHat' : ∀ p ∈ spaceTimeClosedRect 0 L T,
      ContDiffAt ℝ 1 (viscousBurgersHJDtPU 0 βu uBar lam gam) p := by
    simpa only [viscousBurgersHJDtPU_zero_nu] using huHat
  have h := viscousBurgersHJWeakResidual_eq_zero_iff_eulerLagrange
    (ν := 0) (fLeft := 0) (fRight := 0) hL hT hY0 hYl continuousOn_const continuousOn_const
    hYHat huHat'
  simp only [viscousBurgersHJWeakResidual_zero_nu, viscousBurgersHJDtPU_zero_nu] at h
  exact ⟨fun hres ↦ let ⟨h1, h2, h3, h4, _, _⟩ := h.mp hres
      ⟨fun p hp ↦ by linarith [h1 p hp], h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ h.mpr ⟨fun p hp ↦ by linarith [h1 p hp], h2, h3, h4,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

end WeakFormTheorems
end FirstVariationAndHJRecovery

/-! ### Differentiation bridge between Burgers–HJ and Burgers equations -/

section HJBurgersDifferentiationBridge

private lemma c2_partial_props {S : Set (ℝ × ℝ)} {Y : ℝ × ℝ → ℝ}
    (hY : ∀ p ∈ S, ContDiffAt ℝ 2 Y p) :
    (∀ p ∈ S, ContDiffAt ℝ 1 (fun q ↦ partialX Y q.1 q.2) p) ∧
      (∀ p ∈ S, ContDiffAt ℝ 1 (fun q ↦ partialT Y q.1 q.2) p) ∧
      (∀ p ∈ S, partialX (fun q ↦ partialT Y q.1 q.2) p.1 p.2 =
        partialT (fun q ↦ partialX Y q.1 q.2) p.1 p.2) := by
  have hf1 : ∀ p ∈ S, ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ fderiv ℝ Y q (1, 0)) p := fun p hp ↦
    ((hY p hp).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have hf2 : ∀ p ∈ S, ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ fderiv ℝ Y q (0, 1)) p := fun p hp ↦
    ((hY p hp).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ Y q (1, 0)) =ᶠ[𝓝 p] fun q ↦ partialX Y q.1 q.2 := by
      filter_upwards [(hY p hp).eventually (by simp)] with q hq
      rw [partialX_apply, (hasDerivAt_sliceX (hq.differentiableAt (by simp))).deriv]
    exact (hf1 p hp).congr_of_eventuallyEq hev.symm
  · have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ Y q (0, 1)) =ᶠ[𝓝 p] fun q ↦ partialT Y q.1 q.2 := by
      filter_upwards [(hY p hp).eventually (by simp)] with q hq
      rw [partialT_apply, (hasDerivAt_sliceT (hq.differentiableAt (by simp))).deriv]
    exact (hf2 p hp).congr_of_eventuallyEq hev.symm
  · have hevX : (fun y : ℝ ↦ fderiv ℝ Y (y, p.2) (0, 1)) =ᶠ[𝓝 p.1] fun y ↦ partialT Y y p.2 := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        ((hY p hp).eventually (by simp))] with y hy
      have hy' : DifferentiableAt ℝ Y (y, p.2) := hy.differentiableAt (by simp)
      rw [partialT_apply, (hasDerivAt_sliceT hy').deriv]
    have hevT : (fun s : ℝ ↦ fderiv ℝ Y (p.1, s) (1, 0)) =ᶠ[𝓝 p.2] fun s ↦ partialX Y p.1 s := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        ((hY p hp).eventually (by simp))] with s hs
      have hs' : DifferentiableAt ℝ Y (p.1, s) := hs.differentiableAt (by simp)
      rw [partialX_apply, (hasDerivAt_sliceX hs').deriv]
    have hdf := ((hY p hp).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hdX : HasDerivAt (fun y : ℝ ↦ fderiv ℝ Y (y, p.2) (0, 1))
        (fderiv ℝ (fderiv ℝ Y) p (1, 0) (0, 1)) p.1 := by
      have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) p)
      have hslice : HasFDerivAt (fun y : ℝ ↦ (y, p.2))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      refine (hclm.comp p.1 hslice).hasDerivAt.congr_deriv ?_
      simp [ContinuousLinearMap.flip_apply]
    have hdT : HasDerivAt (fun s : ℝ ↦ fderiv ℝ Y (p.1, s) (1, 0))
        (fderiv ℝ (fderiv ℝ Y) p (0, 1) (1, 0)) p.2 := by
      have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) p)
      have hslice : HasFDerivAt (fun s : ℝ ↦ (p.1, s))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      refine (hclm.comp p.2 hslice).hasDerivAt.congr_deriv ?_
      simp [ContinuousLinearMap.flip_apply]
    rw [partialX_apply, partialT_apply, (hdX.congr_of_eventuallyEq hevX.symm).deriv,
      (hdT.congr_of_eventuallyEq hevT.symm).deriv]
    exact ((hY p hp).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma eq_of_deriv_eq_zero_on_Ioo {a b : ℝ} {g : ℝ → ℝ}
    (hdiff : ∀ y ∈ Set.Ioo a b, DifferentiableAt ℝ g y)
    (hderiv : ∀ y ∈ Set.Ioo a b, deriv g y = 0)
    {x xStar : ℝ} (hx : x ∈ Set.Ioo a b) (hxStar : xStar ∈ Set.Ioo a b) : g x = g xStar := by
  have hlt : ∀ {u v : ℝ}, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → u < v → g u = g v :=
    fun {u v} hu hv huv ↦ by
      have hsub : Set.Icc u v ⊆ Set.Ioo a b := fun _ hz ↦ ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g huv
        (fun z hz ↦ (hdiff z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
      rw [hderiv c (hsub (Ioo_subset_Icc_self hc))] at hslope
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
        (sub_ne_zero.mpr huv.ne'))).symm
  rcases lt_trichotomy x xStar with h | rfl | h
  exacts [hlt hx hxStar h, rfl, (hlt hxStar hx h).symm]

private lemma hasDerivAt_partialT_sliceX {Y : ℝ × ℝ → ℝ} {x t : ℝ}
    (h : DifferentiableAt ℝ (fun y ↦ partialT Y y t) x) :
    HasDerivAt (fun y ↦ partialT Y y t) (partialX (fun q ↦ partialT Y q.1 q.2) x t) x := by
  rw [partialX_apply]; exact h.hasDerivAt

private lemma hasDerivAt_sq_div_two_sliceX {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (h : DifferentiableAt ℝ (fun y ↦ u (y, t)) x) :
    HasDerivAt (fun y ↦ (u (y, t)) ^ 2 / 2) (u (x, t) * partialX u x t) x :=
  ((h.hasDerivAt.pow 2).div_const 2).congr_deriv (by rw [partialX_apply]; ring)

private lemma partialT_eq_partialT_partialX {L T : ℝ} {Y u : ℝ × ℝ → ℝ}
    (hux : ∀ p ∈ spaceTimeRect 0 L T, partialX Y p.1 p.2 = u p)
    {y t : ℝ} (hyt : (y, t) ∈ spaceTimeRect 0 L T) :
    partialT u y t = partialT (fun q ↦ partialX Y q.1 q.2) y t := by
  have hev : (fun s : ℝ ↦ u (y, s)) =ᶠ[𝓝 t] fun s ↦ partialX Y y s := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      ((isOpen_spaceTimeRect 0 L T).mem_nhds hyt)] with s hs; exact (hux (y, s) hs).symm
  rw [partialT_apply, partialT_apply]; exact hev.deriv_eq

/-- **Spatial differentiation of viscous Burgers–HJ yields viscous Burgers**. -/
theorem isClassicalViscousBurgersOn_partialX_of_hj {ν L T : ℝ} {Y : ℝ × ℝ → ℝ} (hν : 0 < ν)
    (hY : ∀ p ∈ spaceTimeRect 0 L T, ContDiffAt ℝ 2 Y p)
    (hhj : ∀ p ∈ spaceTimeRect 0 L T, partialT Y p.1 p.2 + (partialX Y p.1 p.2) ^ 2 / 2 =
      ν * partialX (fun q ↦ partialX Y q.1 q.2) p.1 p.2) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν
      (flipXT (fun q ↦ partialX Y q.1 q.2)) (Set.Ioo 0 L) (Set.Ioo 0 T) := by
  let u : ℝ × ℝ → ℝ := fun q ↦ partialX Y q.1 q.2
  obtain ⟨hu_c1, hYt_c1, hmix⟩ := c2_partial_props hY
  obtain ⟨_, hu_dx, hu_dt, _, _⟩ := c1_slice_props_of_contDiffAt hu_c1
  obtain ⟨_, hYt_dx, _, _, _⟩ := c1_slice_props_of_contDiffAt hYt_c1
  rw [isClassicalViscousBurgersOn_flipXT_iff]
  refine ⟨hν, fun x t hxt ↦ ?_⟩
  have h_eq_ev : (fun y : ℝ ↦ ν * partialX u y t) =ᶠ[𝓝 x]
      fun y ↦ partialT Y y t + (u (y, t)) ^ 2 / 2 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      ((isOpen_spaceTimeRect 0 L T).mem_nhds hxt)] with y hy; exact (hhj (y, t) hy).symm
  have hu_dx_xt := hu_dx (x, t) hxt
  have hd_ux : HasDerivAt (fun y : ℝ ↦ partialX u y t)
      ((partialX (fun q ↦ partialT Y q.1 q.2) x t + u (x, t) * partialX u x t) / ν) x := by
    simpa [hν.ne'] using (((hasDerivAt_partialT_sliceX (hYt_dx (x, t) hxt)).add
      (hasDerivAt_sq_div_two_sliceX hu_dx_xt)).congr_of_eventuallyEq h_eq_ev).div_const ν
  refine ⟨hu_dx_xt, hd_ux.differentiableAt, hu_dt (x, t) hxt, ?_⟩
  have hderiv_eq : ν * deriv (fun y ↦ partialX u y t) x =
      partialX (fun q ↦ partialT Y q.1 q.2) x t + u (x, t) * partialX u x t := by
    rw [hd_ux.deriv]; field_simp [hν.ne']
  change partialT u x t + u (x, t) * partialX u x t = ν * deriv (fun y ↦ partialX u y t) x
  rw [hderiv_eq, hmix (x, t) hxt]

/-- **Spatial differentiation of inviscid Burgers–HJ yields inviscid Burgers**. -/
theorem isClassicalConservationSolution_partialX_of_hj {L T : ℝ} {Y : ℝ × ℝ → ℝ}
    (hY : ∀ p ∈ spaceTimeRect 0 L T, ContDiffAt ℝ 2 Y p)
    (hhj : ∀ p ∈ spaceTimeRect 0 L T, partialT Y p.1 p.2 + (partialX Y p.1 p.2) ^ 2 / 2 = 0) :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ioo 0 T) (Set.Ioo 0 L) (swapXT (fun q ↦ partialX Y q.1 q.2)) := by
  let u : ℝ × ℝ → ℝ := fun q ↦ partialX Y q.1 q.2
  obtain ⟨hu_c1, hYt_c1, hmix⟩ := c2_partial_props hY
  obtain ⟨_, hu_dx, hu_dt, _, _⟩ := c1_slice_props_of_contDiffAt hu_c1
  obtain ⟨_, hYt_dx, _, _, _⟩ := c1_slice_props_of_contDiffAt hYt_c1
  rw [isClassicalConservationSolution_swapXT_iff]; intro x t hxt
  have hflux_eq : (fun y : ℝ ↦ TauCeti.PDE.burgersFlux (u (y, t))) = fun y ↦ (u (y, t)) ^ 2 / 2 :=
    funext fun y ↦ by rw [TauCeti.PDE.burgersFlux_apply]; ring
  have hd_u2 := hasDerivAt_sq_div_two_sliceX (u := u) (hu_dx (x, t) hxt)
  have hzero_ev : (fun y : ℝ ↦ partialT Y y t + (u (y, t)) ^ 2 / 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      ((isOpen_spaceTimeRect 0 L T).mem_nhds hxt)] with y hy; exact hhj (y, t) hy
  have hderiv0 : partialX (fun q ↦ partialT Y q.1 q.2) x t + u (x, t) * partialX u x t = 0 := by
    have h0 := (((hasDerivAt_partialT_sliceX (hYt_dx (x, t) hxt)).add
      hd_u2).congr_of_eventuallyEq hzero_ev.symm).deriv
    rw [deriv_const] at h0; exact h0.symm
  have hd_flux : HasDerivAt (fun y : ℝ ↦ TauCeti.PDE.burgersFlux (u (y, t)))
      (u (x, t) * partialX u x t) x := hflux_eq ▸ hd_u2
  refine ⟨hu_dt (x, t) hxt, hd_flux.differentiableAt, ?_⟩
  change partialT u x t + partialX (fun p ↦ TauCeti.PDE.burgersFlux (u p)) x t = 0
  rw [partialX_apply, hd_flux.deriv]; exact (hmix (x, t) hxt) ▸ hderiv0

/-- **Converse spatial integration remark (viscous case)**: if $Y$ is $C^2$ with $\partial_x Y = u$
and $u$ solves classical viscous Burgers, then $\partial_t Y + \frac{1}{2} u^2 - \nu\,\partial_x u$
is independent of $x \in (0, L)$. -/
theorem hjResidual_const_x_of_viscousBurgers {ν L T : ℝ} {Y u : ℝ × ℝ → ℝ}
    (hY : ∀ p ∈ spaceTimeRect 0 L T, ContDiffAt ℝ 2 Y p)
    (hux : ∀ p ∈ spaceTimeRect 0 L T, partialX Y p.1 p.2 = u p)
    (hburg : TauCeti.PDE.IsClassicalViscousBurgersOn ν (flipXT u) (Set.Ioo 0 L) (Set.Ioo 0 T))
    {x xStar t : ℝ} (hx : x ∈ Set.Ioo 0 L) (hxStar : xStar ∈ Set.Ioo 0 L)
    (ht : t ∈ Set.Ioo 0 T) :
    partialT Y x t + (u (x, t)) ^ 2 / 2 - ν * partialX u x t =
      partialT Y xStar t + (u (xStar, t)) ^ 2 / 2 - ν * partialX u xStar t := by
  obtain ⟨_, hYt_c1, hmix⟩ := c2_partial_props hY
  obtain ⟨_, hYt_dx, _, _, _⟩ := c1_slice_props_of_contDiffAt hYt_c1
  rw [isClassicalViscousBurgersOn_flipXT_iff] at hburg; obtain ⟨_, hpde⟩ := hburg
  let g : ℝ → ℝ := fun y ↦ partialT Y y t + (u (y, t)) ^ 2 / 2 - ν * partialX u y t
  refine eq_of_deriv_eq_zero_on_Ioo (g := g) (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx hxStar
  · have hyt : (y, t) ∈ spaceTimeRect 0 L T := mem_spaceTimeRect.mpr ⟨hy, ht⟩
    obtain ⟨hudx, huxx, _, _⟩ := hpde y t hyt
    exact ((hYt_dx (y, t) hyt).add ((hudx.pow 2).div_const 2)).sub (huxx.const_mul ν)
  · have hyt : (y, t) ∈ spaceTimeRect 0 L T := mem_spaceTimeRect.mpr ⟨hy, ht⟩
    obtain ⟨hudx, huxx, _, hb⟩ := hpde y t hyt
    have hdg : HasDerivAt g
        (partialX (fun q ↦ partialT Y q.1 q.2) y t + u (y, t) * partialX u y t -
          ν * deriv (fun z ↦ partialX u z t) y) y :=
      (((hasDerivAt_partialT_sliceX (hYt_dx (y, t) hyt)).add
        (hasDerivAt_sq_div_two_sliceX hudx)).sub
        (huxx.hasDerivAt.const_mul ν)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hdg.deriv, hmix (y, t) hyt, ← partialT_eq_partialT_partialX hux hyt]; linarith

/-- **Converse spatial integration remark (inviscid case)**: if $Y$ is $C^2$ with $\partial_x Y = u$
and $u$ solves classical inviscid Burgers, then $\partial_t Y + \frac{1}{2} u^2$ is independent of
$x \in (0, L)$. -/
theorem hjResidual_const_x_of_inviscidBurgers {L T : ℝ} {Y u : ℝ × ℝ → ℝ}
    (hY : ∀ p ∈ spaceTimeRect 0 L T, ContDiffAt ℝ 2 Y p)
    (hux : ∀ p ∈ spaceTimeRect 0 L T, partialX Y p.1 p.2 = u p)
    (hburg : TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ioo 0 T) (Set.Ioo 0 L) (swapXT u))
    {x xStar t : ℝ} (hx : x ∈ Set.Ioo 0 L) (hxStar : xStar ∈ Set.Ioo 0 L)
    (ht : t ∈ Set.Ioo 0 T) :
    partialT Y x t + (u (x, t)) ^ 2 / 2 = partialT Y xStar t + (u (xStar, t)) ^ 2 / 2 := by
  obtain ⟨hu_c1, hYt_c1, hmix⟩ := c2_partial_props hY
  obtain ⟨_, hu_dx, _, _, _⟩ := c1_slice_props_of_contDiffAt hu_c1
  obtain ⟨_, hYt_dx, _, _, _⟩ := c1_slice_props_of_contDiffAt hYt_c1
  rw [isClassicalConservationSolution_swapXT_iff] at hburg
  have hu_dx' : ∀ y ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun z ↦ u (z, t)) y := fun y hy ↦ by
    have hyt : (y, t) ∈ spaceTimeRect 0 L T := mem_spaceTimeRect.mpr ⟨hy, ht⟩
    have hev : (fun z : ℝ ↦ partialX Y z t) =ᶠ[𝓝 y] fun z ↦ u (z, t) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        ((isOpen_spaceTimeRect 0 L T).mem_nhds hyt)] with z hz; exact hux (z, t) hz
    exact (hu_dx (y, t) hyt).congr_of_eventuallyEq hev.symm
  let g : ℝ → ℝ := fun y ↦ partialT Y y t + (u (y, t)) ^ 2 / 2
  refine eq_of_deriv_eq_zero_on_Ioo (g := g)
    (fun y hy ↦ (hYt_dx (y, t) (mem_spaceTimeRect.mpr ⟨hy, ht⟩)).add
      ((hu_dx' y hy).pow 2 |>.div_const 2)) (fun y hy ↦ ?_) hx hxStar
  have hyt : (y, t) ∈ spaceTimeRect 0 L T := mem_spaceTimeRect.mpr ⟨hy, ht⟩
  obtain ⟨_, _, hb⟩ := hburg y t hyt
  have hd_flux := hasDerivAt_sq_div_two_sliceX (hu_dx' y hy)
  have hpx_flux : partialX (fun p ↦ TauCeti.PDE.burgersFlux (u p)) y t =
      u (y, t) * partialX u y t := by
    rw [partialX_apply, show (fun z : ℝ ↦ TauCeti.PDE.burgersFlux (u (z, t))) =
      fun z ↦ (u (z, t)) ^ 2 / 2 from funext fun _ ↦ by rw [TauCeti.PDE.burgersFlux_apply]; ring,
      hd_flux.deriv]
  have hdg : HasDerivAt g (partialX (fun q ↦ partialT Y q.1 q.2) y t + u (y, t) * partialX u y t)
      y :=
    ((hasDerivAt_partialT_sliceX (hYt_dx (y, t) hyt)).add hd_flux).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hdg.deriv, hmix (y, t) hyt, ← partialT_eq_partialT_partialX hux hyt, ← hpx_flux]; exact hb

end HJBurgersDifferentiationBridge

/-! ### Non-vacuity concrete dual solution witness -/

section HJConcreteWitness

/-- Exact primal Hamilton–Jacobi potential $Y_{\mathrm{wit}}(x, t) = x - t / 2$. -/
def hjWitnessSolY (p : ℝ × ℝ) : ℝ := p.1 - p.2 / 2
@[simp, grind =] theorem hjWitnessSolY_apply (p : ℝ × ℝ) : hjWitnessSolY p = p.1 - p.2 / 2 := (rfl)

/-- Exact primal Burgers velocity $u_{\mathrm{wit}}(x, t) = 1 = \partial_x Y_{\mathrm{wit}}$. -/
def hjWitnessSolU (_ : ℝ × ℝ) : ℝ := 1
@[simp, grind =] theorem hjWitnessSolU_apply (p : ℝ × ℝ) : hjWitnessSolU p = 1 := (rfl)

/-- Non-zero smooth dual field $\lambda_{\mathrm{wit}}(x, t) = \frac{1}{4}(1 - x)(1 - t)$. -/
def hjWitnessDualLam (p : ℝ × ℝ) : ℝ := (1 / 4 : ℝ) * (1 - p.1) * (1 - p.2)
@[simp, grind =] theorem hjWitnessDualLam_apply (p : ℝ × ℝ) :
    hjWitnessDualLam p = (1 / 4 : ℝ) * (1 - p.1) * (1 - p.2) := (rfl)

/-- Non-zero smooth dual field $\gamma_{\mathrm{wit}}(x, t) = \frac{1}{2}(1 - x)(1 - t)$. -/
def hjWitnessDualGam (p : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * (1 - p.1) * (1 - p.2)
@[simp, grind =] theorem hjWitnessDualGam_apply (p : ℝ × ℝ) :
    hjWitnessDualGam p = (1 / 2 : ℝ) * (1 - p.1) * (1 - p.2) := (rfl)

/-- Base state $\bar{Y}_{\mathrm{wit}}$ with $\beta_Y = 2$ giving $\hat{Y} = Y_{\mathrm{wit}}$. -/
def hjWitnessBaseY (p : ℝ × ℝ) : ℝ := (p.1 - p.2 / 2) + ((1 - p.1) + 2 * (1 - p.2)) / 8
@[simp, grind =] theorem hjWitnessBaseY_apply (p : ℝ × ℝ) :
    hjWitnessBaseY p = (p.1 - p.2 / 2) + ((1 - p.1) + 2 * (1 - p.2)) / 8 := (rfl)

/-- Base state $\bar{u}_{\mathrm{wit}}$ calibrated with $\beta_u = 2$ so $\hat{u} = 1$. -/
def hjWitnessBaseU (ν : ℝ) (p : ℝ × ℝ) : ℝ := 1 - ((1 - p.1) * (1 - p.2) + ν * (1 - p.2)) / 8
@[simp, grind =] theorem hjWitnessBaseU_apply (ν : ℝ) (p : ℝ × ℝ) :
    hjWitnessBaseU ν p = 1 - ((1 - p.1) * (1 - p.2) + ν * (1 - p.2)) / 8 := (rfl)

private lemma partialT_hjWitnessDualLam (x t : ℝ) :
    partialT hjWitnessDualLam x t = -(1 / 4 : ℝ) * (1 - x) := by
  rw [partialT_apply]
  exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul
    ((1 / 4 : ℝ) * (1 - x))).congr_deriv (by ring)).deriv
private lemma partialX_bilinear {f : ℝ × ℝ → ℝ} (c x t : ℝ)
    (hf : ∀ p, f p = c * (1 - p.1) * (1 - p.2)) : partialX f x t = -c * (1 - t) := by
  rw [partialX_apply, show (fun y ↦ f (y, t)) = fun y ↦ c * (1 - y) * (1 - t) from
    funext fun y ↦ hf (y, t)]
  exact (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul
    c).mul_const (1 - t)).congr_deriv (by ring)).deriv
private lemma partialX_hjWitnessSolY (x t : ℝ) : partialX hjWitnessSolY x t = 1 := by
  rw [partialX_apply]; exact (((hasDerivAt_id' x).sub_const (t / 2)).congr_deriv (by ring)).deriv
private lemma partialT_hjWitnessSolY (x t : ℝ) : partialT hjWitnessSolY x t = -(1 / 2 : ℝ) := by
  rw [partialT_apply]
  exact (((hasDerivAt_const t x).sub ((hasDerivAt_id' t).div_const 2)).congr_deriv (by ring)).deriv

/-- **Non-degenerate intended-domain witness** on $(0, 1) \times (0, 1)$ with
$\beta_Y = \beta_u = 2$ simultaneously inhabiting non-zero dual multipliers $(\lambda, \gamma)$,
distinct base states, strict convexity $2 + \lambda > 0$, vanishing first variation of $S_H$ (for
both inviscid and viscous cases), and classical Burgers–HJ and Burgers recovery. -/
theorem hj_dual_solution_witness :
    hjWitnessDualLam (0, 0) = 1 / 4 ∧ hjWitnessDualGam (0, 0) = 1 / 2 ∧
      (∀ x, hjWitnessDualLam (x, 1) = 0) ∧ (∀ t, hjWitnessDualGam (1, t) = 0) ∧
      hjWitnessBaseY (0, 0) ≠
        burgersHJDtPY 2 hjWitnessBaseY hjWitnessDualLam hjWitnessDualGam (0, 0) ∧
      (∀ ν : ℝ, 0 ≤ ν → hjWitnessBaseU ν (0, 0) ≠
        viscousBurgersHJDtPU ν 2 (hjWitnessBaseU ν) hjWitnessDualLam hjWitnessDualGam (0, 0)) ∧
      (∀ p, burgersHJDtPY 2 hjWitnessBaseY hjWitnessDualLam hjWitnessDualGam p =
        hjWitnessSolY p) ∧
      (∀ ν : ℝ, ∀ p ∈ spaceTimeClosedRect 0 1 1,
        viscousBurgersHJDtPU ν 2 (hjWitnessBaseU ν) hjWitnessDualLam hjWitnessDualGam p =
          hjWitnessSolU p) ∧
      (∀ p ∈ spaceTimeClosedRect 0 1 1, 0 < 2 + hjWitnessDualLam p) ∧
      (∀ ν : ℝ, ∀ δlam δgam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → ContDiff ℝ ∞ δgam →
        (∀ x, δlam (x, 1) = 0) → (∀ t, δgam (1, t) = 0) →
        HasDerivAt (fun ε ↦ viscousBurgersHJDualAction 1 1 ν 2 2 (fun x ↦ x) (fun t ↦ -t / 2)
            (fun _ ↦ ν) (fun _ ↦ ν) hjWitnessBaseY (hjWitnessBaseU ν)
            (fun p ↦ hjWitnessDualLam p + ε * δlam p)
            (fun p ↦ hjWitnessDualGam p + ε * δgam p)) 0 0) ∧
      (∀ δlam δgam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → ContDiff ℝ ∞ δgam →
        (∀ x, δlam (x, 1) = 0) → (∀ t, δgam (1, t) = 0) →
        burgersHJWeakResidual 1 1 2 2 (fun x ↦ x) (fun t ↦ -t / 2)
          hjWitnessBaseY (hjWitnessBaseU 0) hjWitnessDualLam hjWitnessDualGam δlam δgam = 0) ∧
      (∀ ν : ℝ, 0 < ν →
        TauCeti.PDE.IsClassicalViscousBurgersOn ν
          (flipXT (fun q ↦ partialX hjWitnessSolY q.1 q.2)) (Set.Ioo 0 1) (Set.Ioo 0 1)) ∧
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
        (Set.Ioo 0 1) (Set.Ioo 0 1) (swapXT (fun q ↦ partialX hjWitnessSolY q.1 q.2)) := by
  have hYHat_eq : ∀ p,
      burgersHJDtPY 2 hjWitnessBaseY hjWitnessDualLam hjWitnessDualGam p = hjWitnessSolY p :=
    fun p ↦ by
      rw [burgersHJDtPY_apply, burgersHJDtPYFormula_apply, hjWitnessBaseY_apply,
        partialT_hjWitnessDualLam, partialX_bilinear (1 / 2) p.1 p.2 hjWitnessDualGam_apply,
        hjWitnessSolY_apply]; ring
  have hpos_rect : ∀ p ∈ spaceTimeClosedRect 0 1 1, 0 < 2 + hjWitnessDualLam p := fun p hp ↦ by
    rw [mem_spaceTimeClosedRect] at hp; rw [hjWitnessDualLam_apply]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (sub_nonneg.mpr hp.1.2))
      (sub_nonneg.mpr hp.2.2); linarith
  have hu_at : ∀ ν : ℝ, ∀ q : ℝ × ℝ, 0 < 2 + hjWitnessDualLam q →
      viscousBurgersHJDtPU ν 2 (hjWitnessBaseU ν) hjWitnessDualLam hjWitnessDualGam q = 1 :=
    fun ν q hq ↦ by
      have hq_ne : 2 + hjWitnessDualLam q ≠ 0 := hq.ne'
      rw [viscousBurgersHJDtPU_apply, viscousBurgersHJDtPUFormula_eq_div hq_ne,
        hjWitnessBaseU_apply, hjWitnessDualLam_apply, hjWitnessDualGam_apply,
        partialX_bilinear (1 / 4) q.1 q.2 hjWitnessDualLam_apply]
      rw [hjWitnessDualLam_apply] at hq_ne; exact (div_eq_iff hq_ne).mpr (by ring)
  have huHat_rect : ∀ ν : ℝ, ∀ p ∈ spaceTimeClosedRect 0 1 1,
      viscousBurgersHJDtPU ν 2 (hjWitnessBaseU ν) hjWitnessDualLam hjWitnessDualGam p =
        hjWitnessSolU p := fun ν p hp ↦ by rw [hu_at ν p (hpos_rect p hp), hjWitnessSolU_apply]
  have hopen_pos : IsOpen {q : ℝ × ℝ | 0 < 2 + hjWitnessDualLam q} :=
    isOpen_lt continuous_const (continuous_const.add
      ((continuous_const.mul (continuous_const.sub continuous_fst)).mul
        (continuous_const.sub continuous_snd)))
  have hYHat_c1 : ∀ p ∈ spaceTimeClosedRect 0 1 1,
      ContDiffAt ℝ 1 (burgersHJDtPY 2 hjWitnessBaseY hjWitnessDualLam hjWitnessDualGam) p :=
    fun _ _ ↦ by rw [funext hYHat_eq]; exact contDiffAt_fst.sub (contDiffAt_snd.div_const 2)
  have huHat_c1 : ∀ ν : ℝ, ∀ p ∈ spaceTimeClosedRect 0 1 1, ContDiffAt ℝ 1
      (viscousBurgersHJDtPU ν 2 (hjWitnessBaseU ν) hjWitnessDualLam hjWitnessDualGam) p :=
    fun ν p hp ↦ contDiffAt_const.congr_of_eventuallyEq <| by
      filter_upwards [hopen_pos.mem_nhds (hpos_rect p hp)] with q hq; exact hu_at ν q hq
  have hres_visc : ∀ ν : ℝ, ∀ δlam δgam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δlam → ContDiff ℝ ∞ δgam →
      (∀ x, δlam (x, 1) = 0) → (∀ t, δgam (1, t) = 0) →
      viscousBurgersHJWeakResidual 1 1 ν 2 2 (fun x ↦ x) (fun t ↦ -t / 2)
        (fun _ ↦ ν) (fun _ ↦ ν) hjWitnessBaseY (hjWitnessBaseU ν)
        hjWitnessDualLam hjWitnessDualGam δlam δgam = 0 := fun ν δl δg hδl hδg hδlT hδgL ↦
    (viscousBurgersHJWeakResidual_eq_zero_iff_eulerLagrange
      (Y0 := fun x ↦ x) (Yl := fun t ↦ -t / 2) (fLeft := fun _ ↦ ν) (fRight := fun _ ↦ ν)
      zero_lt_one zero_lt_one continuousOn_id (continuousOn_id.neg.div_const 2)
      continuousOn_const continuousOn_const hYHat_c1 (huHat_c1 ν)).mpr
      ⟨fun p hp ↦ by
        have hm := spaceTimeRect_subset_spaceTimeClosedRect 0 1 1 hp
        have hev_u : (fun y : ℝ ↦ viscousBurgersHJDtPU ν 2 (hjWitnessBaseU ν)
            hjWitnessDualLam hjWitnessDualGam (y, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
            (hopen_pos.mem_nhds (hpos_rect p hm))] with y hy; exact hu_at ν (y, p.2) hy
        rw [funext hYHat_eq, huHat_rect ν p hm, partialT_hjWitnessSolY, hjWitnessSolU_apply,
          partialX_apply, hev_u.deriv_eq, deriv_const]; ring,
      fun p hp ↦ by
        rw [funext hYHat_eq, huHat_rect ν p (spaceTimeRect_subset_spaceTimeClosedRect 0 1 1 hp),
          partialX_hjWitnessSolY, hjWitnessSolU_apply],
      fun x _ ↦ by rw [hYHat_eq (x, 0), hjWitnessSolY_apply]; ring,
      fun t _ ↦ by rw [hYHat_eq (0, t), hjWitnessSolY_apply]; ring,
      fun t ht ↦ by rw [huHat_rect ν (0, t) (mem_spaceTimeClosedRect.mpr ⟨⟨le_rfl, zero_le_one⟩,
        ⟨ht.1.le, ht.2.le⟩⟩), hjWitnessSolU_apply, mul_one],
      fun t ht ↦ by rw [huHat_rect ν (1, t) (mem_spaceTimeClosedRect.mpr ⟨⟨zero_le_one, le_rfl⟩,
        ⟨ht.1.le, ht.2.le⟩⟩), hjWitnessSolU_apply, mul_one]⟩ δl δg hδl hδg hδlT hδgL
  have hY_c2 : ∀ p ∈ spaceTimeRect 0 1 1, ContDiffAt ℝ 2 hjWitnessSolY p := fun _ _ ↦
    contDiffAt_fst.sub (contDiffAt_snd.div_const 2)
  have hhj_visc : ∀ ν : ℝ, ∀ p ∈ spaceTimeRect 0 1 1,
      partialT hjWitnessSolY p.1 p.2 + (partialX hjWitnessSolY p.1 p.2) ^ 2 / 2 =
        ν * partialX (fun q ↦ partialX hjWitnessSolY q.1 q.2) p.1 p.2 := fun ν _ _ ↦ by
    rw [partialT_hjWitnessSolY, partialX_hjWitnessSolY,
      show (fun q : ℝ × ℝ ↦ partialX hjWitnessSolY q.1 q.2) = fun _ ↦ (1 : ℝ) from
        funext fun q ↦ partialX_hjWitnessSolY q.1 q.2, partialX_const]; ring
  refine ⟨by norm_num [hjWitnessDualLam_apply], by norm_num [hjWitnessDualGam_apply],
    fun _ ↦ by simp [hjWitnessDualLam_apply], fun _ ↦ by simp [hjWitnessDualGam_apply],
    by rw [hYHat_eq (0, 0)]; norm_num [hjWitnessBaseY_apply, hjWitnessSolY_apply],
    fun ν hν ↦ by
      rw [huHat_rect ν (0, 0) (mem_spaceTimeClosedRect.mpr ⟨⟨le_rfl, zero_le_one⟩,
        ⟨le_rfl, zero_le_one⟩⟩), hjWitnessBaseU_apply, hjWitnessSolU_apply]
      simp only [sub_zero, mul_one]; intro h; linarith,
    hYHat_eq, huHat_rect, hpos_rect, fun ν δl δg hδl hδg hδlT hδgL ↦ ?_,
    fun δl δg hδl hδg hδlT hδgL ↦ by
      have h0 := hres_visc 0 δl δg hδl hδg hδlT hδgL
      rwa [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, viscousBurgersHJWeakResidual_zero_nu] at h0,
    fun ν hν ↦ isClassicalViscousBurgersOn_partialX_of_hj hν hY_c2 (hhj_visc ν),
    isClassicalConservationSolution_partialX_of_hj hY_c2
      fun p hp ↦ by rw [hhj_visc 0 p hp, zero_mul]⟩
  have hYBar_c : ContinuousOn hjWitnessBaseY (spaceTimeClosedRect 0 1 1) := by
    rw [spaceTimeClosedRect_def]
    exact (continuousOn_fst.sub (continuousOn_snd.div_const 2)).add
      (((continuousOn_const.sub continuousOn_fst).add
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd))).div_const 8)
  have huBar_c : ContinuousOn (hjWitnessBaseU ν) (spaceTimeClosedRect 0 1 1) := by
    rw [spaceTimeClosedRect_def]
    exact continuousOn_const.sub ((((continuousOn_const.sub continuousOn_fst).mul
      (continuousOn_const.sub continuousOn_snd)).add
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd))).div_const 8)
  have hlam_cd : ContDiff ℝ ∞ hjWitnessDualLam :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).mul (contDiff_const.sub contDiff_snd)
  have hgam_cd : ContDiff ℝ ∞ hjWitnessDualGam :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).mul (contDiff_const.sub contDiff_snd)
  have hd := hasDerivAt_viscousBurgersHJDualAction (L := 1) (T := 1) (ν := ν) (βY := 2) (βu := 2)
    (Y0 := fun x ↦ x) (Yl := fun t ↦ -t / 2) (fLeft := fun _ ↦ ν) (fRight := fun _ ↦ ν)
    zero_le_one zero_le_one two_ne_zero continuousOn_id (continuousOn_id.neg.div_const 2)
    continuousOn_const continuousOn_const hYBar_c huBar_c
    (fun _ _ ↦ (hlam_cd.of_le (by simp)).contDiffAt)
    (fun _ _ ↦ (hgam_cd.of_le (by simp)).contDiffAt)
    (fun _ _ ↦ (hδl.of_le (by simp)).contDiffAt)
    (fun _ _ ↦ (hδg.of_le (by simp)).contDiffAt) hpos_rect
  rwa [hres_visc ν δl δg hδl hδg hδlT hδgL] at hd

end HJConcreteWitness

end Papers.arxiv_2401_08814
