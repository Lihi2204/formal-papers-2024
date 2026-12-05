module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11415.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import TauCeti.Analysis.ODE.Gronwall

/-!
# Polyak–Łojasiewicz Background Results

This module formalizes the Polyak–Łojasiewicz (PL) background results from Section 2.1 of Chewi
and Stromme (2024, `arXiv:2411.11415`) under standard Lean axioms:

* `exists_isNegativeGradientCurve_exp_decay`: global forward existence, exponential energy decay,
  and uniform path-length displacement bound for negative gradient flow trajectories of $C^2$ PL
  functions.
* `dynPlConstant_eq_plConstant` and `dynPlConstant_lt_top_iff`: equality of the dynamic and
  static PL constants $\cpl^{\mathrm{dyn}}(h) = \cpl(h)$.
* `nonempty_setOf_isMinOn`, `quadratic_growth_of_plConstant_lt_top`, and
  `quadratic_growth_unique_minimizer`: quadratic growth
  $\frac{1}{2\cpl(h)} d(x, S)^2 \le h(x) - h_\star$.
* `hessian_lower_bound_of_quadratic_growth`, `hessian_lower_bound_of_plConstant_lt_top`, and
  `inv_plConstant_le_lambdaMinHessian`: Hessian lower bound
  $\nabla^2 h(x_\star) \succeq \cpl(h)^{-1} I$ at a unique minimizer.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2411_11415

section NegativeGradientFlow

private lemma fderiv_apply_neg_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (h : E → ℝ) (y : E) :
    fderiv ℝ h y (-gradient h y) = -‖gradient h y‖ ^ 2 := by
  have hdual : fderiv ℝ h y (-gradient h y) = ⟪gradient h y, -gradient h y⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hdual, inner_neg_right, real_inner_self_eq_norm_sq]

private lemma hasDerivWithinAt_comp_neg_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} (hh : Differentiable ℝ h) {γ : ℝ → E} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (-gradient h (γ s)) S s) :
    HasDerivWithinAt (fun t ↦ h (γ t)) (-‖gradient h (γ s)‖ ^ 2) S s := by
  have hcomp : HasDerivWithinAt (h ∘ γ) (fderiv ℝ h (γ s) (-gradient h (γ s))) S s :=
    (hh (γ s)).hasFDerivAt.comp_hasDerivWithinAt s hγ
  rwa [fderiv_apply_neg_gradient] at hcomp

private lemma hasDerivAt_comp_neg_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} (hh : Differentiable ℝ h) {γ : ℝ → E} {s : ℝ}
    (hγ : HasDerivAt γ (-gradient h (γ s)) s) :
    HasDerivAt (fun t ↦ h (γ t)) (-‖gradient h (γ s)‖ ^ 2) s := by
  have hcomp := (hh (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
  rwa [fderiv_apply_neg_gradient] at hcomp

private lemma antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos
    {g g' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Ici 0) s)
    (hg' : ∀ s ∈ Icc a b, g' s ≤ 0) :
    g b ≤ g a := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun s hs ↦ ha.trans hs.1
  have hcont : ContinuousOn g (Icc a b) := fun s hs ↦
    (hg s hs).continuousWithinAt.mono hsub
  have hdiff : DifferentiableOn ℝ g (interior (Icc a b)) := by
    rw [interior_Icc]
    intro s hs
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioi_mem_nhds (ha.trans_lt hs.1)) Ioi_subset_Ici_self
    exact ((hg s (Ioo_subset_Icc_self hs)).hasDerivAt hnhds).differentiableAt.differentiableWithinAt
  have hderiv : ∀ s ∈ interior (Icc a b), deriv g s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioi_mem_nhds (ha.trans_lt hs.1)) Ioi_subset_Ici_self
    rw [((hg s (Ioo_subset_Icc_self hs)).hasDerivAt hnhds).deriv]
    exact hg' s (Ioo_subset_Icc_self hs)
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff hderiv
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma norm_sub_le_sqrt_of_pl_segment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} (hh : Differentiable ℝ h) {C : ℝ} (hC : 0 < C)
    (hpl : ∀ x : E, h x - sInf (Set.range h) ≤ (C / 2) * ‖gradient h x‖ ^ 2)
    {γ : ℝ → E} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hγ : ∀ s ∈ Icc a b, HasDerivWithinAt γ (-gradient h (γ s)) (Ici 0) s)
    {ε : ℝ} (hε0 : 0 < ε)
    (hlow : ∀ s ∈ Icc a b, ε ≤ h (γ s) - sInf (Set.range h)) :
    ‖γ b - γ a‖ ≤
      Real.sqrt (2 * (1 + ε) * C * (h (γ a) - sInf (Set.range h) + ε ^ 2)) := by
  let hStar := sInf (Set.range h)
  let κ := 2 * (1 + ε) * C
  have hκ : 0 < κ := by positivity
  let W : ℝ → ℝ := fun s ↦ Real.sqrt (κ * (h (γ s) - hStar + ε ^ 2))
  have hW_pos : ∀ s ∈ Icc a b, 0 < κ * (h (γ s) - hStar + ε ^ 2) := by
    intro s hs
    have hls : ε ≤ h (γ s) - hStar := hlow s hs
    have hpos_in : 0 < h (γ s) - hStar + ε ^ 2 := by nlinarith
    positivity
  have hW_deriv : ∀ s ∈ Icc a b,
      HasDerivWithinAt W
        ((-κ * ‖gradient h (γ s)‖ ^ 2) / (2 * W s)) (Ici 0) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun t ↦ κ * (h (γ t) - hStar + ε ^ 2))
        (-κ * ‖gradient h (γ s)‖ ^ 2) (Ici 0) s := by
      have hd := (hasDerivWithinAt_comp_neg_gradient hh (hγ s hs)).sub_const hStar
      have hd' := hd.add_const (ε ^ 2)
      convert hd'.const_mul κ using 1
      ring
    have h2 := h1.sqrt (hW_pos s hs).ne'
    convert h2 using 1
  have hslope : ∀ s ∈ Icc a b,
      ‖gradient h (γ s)‖ + (-κ * ‖gradient h (γ s)‖ ^ 2) / (2 * W s) ≤ 0 := by
    intro s hs
    have hWs : 0 < W s := Real.sqrt_pos.mpr (hW_pos s hs)
    have hpl_s : h (γ s) - hStar ≤ (C / 2) * ‖gradient h (γ s)‖ ^ 2 := hpl (γ s)
    have hlow_s : ε ≤ h (γ s) - hStar := hlow s hs
    have hquad : W s ^ 2 ≤ ((1 + ε) * C * ‖gradient h (γ s)‖) ^ 2 := by
      dsimp [W, κ]
      rw [Real.sq_sqrt (hW_pos s hs).le]
      have h1 : h (γ s) - hStar + ε ^ 2 ≤ (1 + ε) * (h (γ s) - hStar) := by nlinarith
      have h12 : h (γ s) - hStar + ε ^ 2 ≤ (1 + ε) * ((C / 2) * ‖gradient h (γ s)‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hpl_s (by positivity))
      calc 2 * (1 + ε) * C * (h (γ s) - hStar + ε ^ 2)
          ≤ 2 * (1 + ε) * C * ((1 + ε) * ((C / 2) * ‖gradient h (γ s)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = ((1 + ε) * C * ‖gradient h (γ s)‖) ^ 2 := by ring
    have hlin : W s ≤ (1 + ε) * C * ‖gradient h (γ s)‖ := by
      have hnonneg : 0 ≤ (1 + ε) * C * ‖gradient h (γ s)‖ := by positivity
      nlinarith [sq_nonneg (W s - (1 + ε) * C * ‖gradient h (γ s)‖)]
    rw [add_div' (hc := by positivity), div_le_iff₀ (by positivity)]
    dsimp [κ]
    nlinarith [norm_nonneg (gradient h (γ s))]
  have hunit : ∀ u : E, ‖u‖ = 1 → ⟪u, γ b - γ a⟫_ℝ ≤ W a - W b := by
    intro u hu
    let F : ℝ → ℝ := fun s ↦ ⟪u, γ s⟫_ℝ + W s
    have hF_deriv : ∀ s ∈ Icc a b,
        HasDerivWithinAt F
          (⟪u, -gradient h (γ s)⟫_ℝ + (-κ * ‖gradient h (γ s)‖ ^ 2) / (2 * W s)) (Ici 0) s := by
      intro s hs
      have hinner : HasDerivWithinAt (fun t ↦ ⟪u, γ t⟫_ℝ) (⟪u, -gradient h (γ s)⟫_ℝ) (Ici 0) s := by
        simpa using HasDerivWithinAt.inner (𝕜 := ℝ) (hasDerivWithinAt_const s (Ici 0) u) (hγ s hs)
      exact hinner.add (hW_deriv s hs)
    have hF_le : F b ≤ F a := by
      refine antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos ha hab hF_deriv fun s hs ↦ ?_
      have hcs : ⟪u, -gradient h (γ s)⟫_ℝ ≤ ‖gradient h (γ s)‖ := by
        calc ⟪u, -gradient h (γ s)⟫_ℝ
            ≤ |⟪u, -gradient h (γ s)⟫_ℝ| := le_abs_self _
          _ ≤ ‖u‖ * ‖-gradient h (γ s)‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient h (γ s)‖ := by rw [hu, norm_neg, one_mul]
      linarith [hslope s hs]
    dsimp [F] at hF_le
    rw [inner_sub_right]
    linarith
  have hnorm : ‖γ b - γ a‖ ≤ W a - W b := by
    rcases eq_or_ne (γ b - γ a) 0 with h0 | hne
    · rw [h0, norm_zero]
      have hW_dec : W b ≤ W a := by
        refine antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos ha hab hW_deriv fun s hs ↦ ?_
        have hWs : 0 < W s := Real.sqrt_pos.mpr (hW_pos s hs)
        have hnum : -κ * ‖gradient h (γ s)‖ ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg ‖gradient h (γ s)‖]
        exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      linarith
    · let u : E := ‖γ b - γ a‖⁻¹ • (γ b - γ a)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      have h1 := hunit u hu
      have h2 : ⟪u, γ b - γ a⟫_ℝ = ‖γ b - γ a‖ := by
        dsimp [u]
        rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
      linarith
  have hWb_nonneg : 0 ≤ W b := Real.sqrt_nonneg _
  dsimp [W, κ] at hnorm
  linarith

private lemma norm_sub_le_of_small_energy_segment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} (hh : Differentiable ℝ h) (hbdd : BddBelow (Set.range h))
    {γ : ℝ → E} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hγ : ∀ s ∈ Icc a b, HasDerivWithinAt γ (-gradient h (γ s)) (Ici 0) s)
    {ε : ℝ} (hε : 0 < ε) (hhi : h (γ a) - sInf (Set.range h) ≤ ε) :
    ‖γ b - γ a‖ ≤ Real.sqrt ε * Real.sqrt (b - a + 1) := by
  let hStar := sInf (Set.range h)
  let δ := Real.sqrt ε / Real.sqrt (b - a + 1)
  have hba1 : 0 < b - a + 1 := by linarith
  have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr hε) (Real.sqrt_pos.mpr hba1)
  have hunit : ∀ u : E, ‖u‖ = 1 →
      ⟪u, γ b - γ a⟫_ℝ ≤ Real.sqrt ε * Real.sqrt (b - a + 1) := by
    intro u hu
    let F : ℝ → ℝ := fun s ↦ ⟪u, γ s⟫_ℝ - (δ / 2) * s + (1 / (2 * δ)) * (h (γ s) - hStar)
    have hF_deriv : ∀ s ∈ Icc a b,
        HasDerivWithinAt F
          (⟪u, -gradient h (γ s)⟫_ℝ - δ / 2 + (1 / (2 * δ)) * (-‖gradient h (γ s)‖ ^ 2))
          (Ici 0) s := by
      intro s hs
      have hinner : HasDerivWithinAt (fun t ↦ ⟪u, γ t⟫_ℝ) (⟪u, -gradient h (γ s)⟫_ℝ) (Ici 0) s := by
        simpa using HasDerivWithinAt.inner (𝕜 := ℝ) (hasDerivWithinAt_const s (Ici 0) u) (hγ s hs)
      have hlin_s : HasDerivWithinAt (fun t : ℝ ↦ (δ / 2) * t) (δ / 2) (Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_mul (δ / 2)).hasDerivWithinAt
      have hh_s : HasDerivWithinAt (fun t ↦ (1 / (2 * δ)) * (h (γ t) - hStar))
          ((1 / (2 * δ)) * (-‖gradient h (γ s)‖ ^ 2)) (Ici 0) s :=
        ((hasDerivWithinAt_comp_neg_gradient hh (hγ s hs)).sub_const hStar).const_mul _
      exact (hinner.sub hlin_s).add hh_s
    have hF_le : F b ≤ F a := by
      refine antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos ha hab hF_deriv fun s hs ↦ ?_
      have hcs : ⟪u, -gradient h (γ s)⟫_ℝ ≤ ‖gradient h (γ s)‖ := by
        calc ⟪u, -gradient h (γ s)⟫_ℝ
            ≤ |⟪u, -gradient h (γ s)⟫_ℝ| := le_abs_self _
          _ ≤ ‖u‖ * ‖-gradient h (γ s)‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient h (γ s)‖ := by rw [hu, norm_neg, one_mul]
      have hamgm : ‖gradient h (γ s)‖ - δ / 2 + (1 / (2 * δ)) * (-‖gradient h (γ s)‖ ^ 2) ≤ 0 := by
        rw [one_div_mul_eq_div, add_div' (hc := by positivity), div_le_iff₀ (by positivity)]
        have hid : (‖gradient h (γ s)‖ - δ / 2) * (2 * δ) + -‖gradient h (γ s)‖ ^ 2 =
            -(‖gradient h (γ s)‖ - δ) ^ 2 := by ring
        nlinarith [sq_nonneg (‖gradient h (γ s)‖ - δ)]
      linarith
    have hb_nonneg : 0 ≤ h (γ b) - hStar :=
      sub_nonneg.mpr (csInf_le hbdd ⟨γ b, rfl⟩)
    dsimp [F, hStar] at hF_le
    rw [inner_sub_right]
    have h1 : ⟪u, γ b⟫_ℝ - ⟪u, γ a⟫_ℝ ≤ (δ / 2) * (b - a) + (1 / (2 * δ)) * ε := by
      have hb1 : 0 ≤ (1 / (2 * δ)) * (h (γ b) - hStar) := mul_nonneg (by positivity) hb_nonneg
      have hb2 : (1 / (2 * δ)) * (h (γ a) - hStar) ≤ (1 / (2 * δ)) * ε :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      dsimp [hStar] at hb1 hb2
      have hlin_ba : (δ / 2) * (b - a) = (δ / 2) * b - (δ / 2) * a := by ring
      linarith
    have h2 : (δ / 2) * (b - a) + (1 / (2 * δ)) * ε ≤ Real.sqrt ε * Real.sqrt (b - a + 1) := by
      dsimp [δ]
      have hsq1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      have hsq2 : Real.sqrt (b - a + 1) ^ 2 = b - a + 1 := Real.sq_sqrt hba1.le
      have hpos1 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hpos2 : 0 < Real.sqrt (b - a + 1) := Real.sqrt_pos.mpr hba1
      field_simp
      nlinarith [show 0 ≤ b - a by linarith]
    exact h1.trans h2
  rcases eq_or_ne (γ b - γ a) 0 with h0 | hne
  · rw [h0, norm_zero]
    positivity
  · let u : E := ‖γ b - γ a‖⁻¹ • (γ b - γ a)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have h1 := hunit u hu
    have h2 : ⟪u, γ b - γ a⟫_ℝ = ‖γ b - γ a‖ := by
      dsimp [u]
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
    linarith

private lemma gradient_eq_zero_of_pl_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} (hbdd : BddBelow (Set.range h))
    (hpl : ∀ x : E, h x - sInf (Set.range h) ≤ (0 / 2) * ‖gradient h x‖ ^ 2) (y : E) :
    gradient h y = 0 := by
  have hconst : h = fun _ ↦ sInf (Set.range h) := by
    ext x
    have hle : h x - sInf (Set.range h) ≤ 0 := by simpa using hpl x
    have hge : 0 ≤ h x - sInf (Set.range h) := sub_nonneg.mpr (csInf_le hbdd ⟨x, rfl⟩)
    linarith
  rw [hconst, gradient, fderiv_const_apply, map_zero]

private lemma norm_sub_zero_le_of_partial_curve
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} (hh : Differentiable ℝ h) (hbdd : BddBelow (Set.range h))
    {C : ℝ} (hC : 0 ≤ C)
    (hpl : ∀ x : E, h x - sInf (Set.range h) ≤ (C / 2) * ‖gradient h x‖ ^ 2)
    {T : ℝ} {γ : ℝ → E}
    (hγ : ∀ s ∈ Ico 0 T, HasDerivWithinAt γ (-gradient h (γ s)) (Ici 0) s)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖γ t - γ 0‖ ≤ Real.sqrt (2 * C * (h (γ 0) - sInf (Set.range h))) := by
  let hStar := sInf (Set.range h)
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hzero : ∀ s ∈ Icc 0 t, gradient h (γ s) = 0 := fun s _ ↦
      gradient_eq_zero_of_pl_zero hbdd hpl (γ s)
    have hunit : ∀ u : E, ‖u‖ = 1 → ⟪u, γ t - γ 0⟫_ℝ ≤ 0 := by
      intro u _
      let F : ℝ → ℝ := fun s ↦ ⟪u, γ s⟫_ℝ
      have hF_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt F 0 (Ici 0) s := by
        intro s hs
        have hinner : HasDerivWithinAt F (⟪u, -gradient h (γ s)⟫_ℝ) (Ici 0) s := by
          simpa [F] using HasDerivWithinAt.inner (𝕜 := ℝ) (hasDerivWithinAt_const s (Ici 0) u)
            (hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩)
        simpa [hzero s hs] using hinner
      have hF_le : F t ≤ F 0 :=
        antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos le_rfl ht.1 hF_deriv (fun _ _ ↦ le_rfl)
      dsimp [F] at hF_le
      rw [inner_sub_right]
      linarith
    have hnorm : ‖γ t - γ 0‖ ≤ 0 := by
      rcases eq_or_ne (γ t - γ 0) 0 with h0 | hne
      · rw [h0, norm_zero]
      · let u : E := ‖γ t - γ 0‖⁻¹ • (γ t - γ 0)
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have h1 := hunit u hu
        have h2 : ⟪u, γ t - γ 0⟫_ℝ = ‖γ t - γ 0‖ := by
          dsimp [u]
          rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
        linarith
    have hsqrt0 : Real.sqrt (2 * 0 * (h (γ 0) - sInf (Set.range h))) = 0 := by simp
    linarith
  · let φ : ℝ → ℝ := fun s ↦ h (γ s) - hStar
    have hφ_deriv : ∀ s ∈ Icc 0 t,
        HasDerivWithinAt φ (-‖gradient h (γ s)‖ ^ 2) (Ici 0) s := fun s hs ↦
      (hasDerivWithinAt_comp_neg_gradient hh (hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩)).sub_const hStar
    have hφ_cont : ContinuousOn φ (Icc 0 t) := fun s hs ↦
      (hφ_deriv s hs).continuousWithinAt.mono (fun r hr ↦ hr.1)
    have hdec : AntitoneOn φ (Icc 0 t) := fun a ha b hb hab ↦
      antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos ha.1 hab
        (fun s hs ↦ hφ_deriv s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
        (fun s _ ↦ neg_nonpos.mpr (sq_nonneg _))
    have happrox : ∀ ε ∈ Ioo (0 : ℝ) 1,
        ‖γ t - γ 0‖ ≤
          Real.sqrt (2 * (1 + ε) * C * (φ 0 + ε ^ 2)) + Real.sqrt ε * Real.sqrt (t + 1) := by
      intro ε hε
      rcases le_or_gt ε (φ t) with hge | hlt
      · have hlow : ∀ s ∈ Icc 0 t, ε ≤ φ s := fun s hs ↦ hge.trans (hdec hs ⟨ht.1, le_rfl⟩ hs.2)
        have hseg := norm_sub_le_sqrt_of_pl_segment hh hCpos hpl le_rfl ht.1
          (fun s hs ↦ hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩) hε.1 hlow
        have hnonneg : 0 ≤ Real.sqrt ε * Real.sqrt (t + 1) := by positivity
        dsimp [φ, hStar] at hseg ⊢
        linarith
      · let S : Set ℝ := {s ∈ Icc 0 t | φ s ≤ ε}
        have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hlt.le⟩
        have hS_comp : IsCompact S :=
          isCompact_Icc.of_isClosed_subset
            (hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
            (fun _ hs ↦ hs.1)
        let s₀ := sInf S
        have hs₀_mem : s₀ ∈ S := hS_comp.sInf_mem hS_ne
        have hs₀_0t : s₀ ∈ Icc 0 t := hs₀_mem.1
        have hs₀_le : φ s₀ ≤ ε := hs₀_mem.2
        have hseg2 : ‖γ t - γ s₀‖ ≤ Real.sqrt ε * Real.sqrt (t + 1) := by
          have h2 := norm_sub_le_of_small_energy_segment hh hbdd hs₀_0t.1 hs₀_0t.2
            (fun s hs ↦ hγ s ⟨hs₀_0t.1.trans hs.1, hs.2.trans_lt ht.2⟩) hε.1 hs₀_le
          have hsqrt_le : Real.sqrt (t - s₀ + 1) ≤ Real.sqrt (t + 1) :=
            Real.sqrt_le_sqrt (by linarith [hs₀_0t.1])
          exact h2.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
        rcases eq_or_lt_of_le hs₀_0t.1 with hs₀0 | hs₀pos
        · have h0_eq : s₀ = 0 := hs₀0.symm
          rw [h0_eq] at hseg2
          have hnonneg : 0 ≤ Real.sqrt (2 * (1 + ε) * C * (φ 0 + ε ^ 2)) := Real.sqrt_nonneg _
          linarith
        · have hlow0 : ∀ s ∈ Icc 0 s₀, ε ≤ φ s := by
            have hIco : ∀ s ∈ Ico 0 s₀, ε ≤ φ s := by
              intro s hs
              by_contra hnot
              push Not at hnot
              have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hs₀_0t.2⟩, hnot.le⟩
              exact not_lt_of_ge (csInf_le hS_comp.bddBelow hs_mem) hs.2
            have hcl : closure (Ico 0 s₀) = Icc 0 s₀ := closure_Ico hs₀pos.ne
            have hcont0 : ContinuousOn φ (Icc 0 s₀) :=
              hφ_cont.mono (Icc_subset_Icc_right hs₀_0t.2)
            have hclosed : IsClosed {s ∈ Icc 0 s₀ | ε ≤ φ s} :=
              hcont0.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
            have hsub : Ico 0 s₀ ⊆ {s ∈ Icc 0 s₀ | ε ≤ φ s} := fun s hs ↦
              ⟨Ico_subset_Icc_self hs, hIco s hs⟩
            intro s hs
            have hmem : s ∈ {r ∈ Icc 0 s₀ | ε ≤ φ r} := by
              rw [← hcl] at hs
              exact closure_minimal hsub hclosed hs
            exact hmem.2
          have hseg1 := norm_sub_le_sqrt_of_pl_segment hh hCpos hpl le_rfl hs₀_0t.1
            (fun s hs ↦ hγ s ⟨hs.1, (hs.2.trans hs₀_0t.2).trans_lt ht.2⟩) hε.1 hlow0
          have htri : ‖γ t - γ 0‖ ≤ ‖γ t - γ s₀‖ + ‖γ s₀ - γ 0‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          dsimp [φ, hStar] at hseg1 ⊢
          linarith
    let RHS : ℝ → ℝ := fun ε ↦
      Real.sqrt (2 * (1 + ε) * C * (φ 0 + ε ^ 2)) + Real.sqrt ε * Real.sqrt (t + 1)
    have hcont_rhs : ContinuousAt RHS 0 := by
      dsimp [RHS]
      fun_prop
    have htend : Tendsto RHS (𝓝[>] 0) (𝓝 (Real.sqrt (2 * C * φ 0))) := by
      have h0 : RHS 0 = Real.sqrt (2 * C * φ 0) := by
        dsimp [RHS]
        simp
      rw [← h0]
      exact hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖γ t - γ 0‖ ≤ RHS ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact happrox ε hε
    exact ge_of_tendsto htend hev

/-- Global forward existence, exponential energy decay, and uniform path-length displacement
bound for negative gradient flow trajectories of $C^2$ PL functions (`main.tex:545–553`, `566–572`).
-/
theorem exists_isNegativeGradientCurve_exp_decay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) (x₀ : E) :
    ∃ γ : ℝ → E,
      IsNegativeGradientCurve h x₀ γ ∧
      (∀ s : ℝ, 0 ≤ s →
        h (γ s) - sInf (Set.range h) ≤
          Real.exp (-2 * s / (plConstant h).toReal) * (h x₀ - sInf (Set.range h))) ∧
      ((plConstant h).toReal = 0 → ∀ s : ℝ, 0 ≤ s → h (γ s) = sInf (Set.range h)) ∧
      (∀ s : ℝ, 0 ≤ s →
        ‖γ s - x₀‖ ≤ Real.sqrt (2 * (plConstant h).toReal * (h x₀ - sInf (Set.range h)))) := by
  let hStar := sInf (Set.range h)
  let C := (plConstant h).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hpl_bound : ∀ x : E, h x - hStar ≤ (C / 2) * ‖gradient h x‖ ^ 2 :=
    sub_sInf_le_half_plConstant_mul_norm_gradient_sq hpl.ne
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hv : ContDiffOn ℝ 1 (fun x ↦ -gradient h x) Set.univ :=
    ((hh.gradient_right (m := 1) le_rfl).neg).contDiffOn
  let R := Real.sqrt (2 * C * (h x₀ - hStar)) + 1
  let K := Metric.closedBall x₀ R
  have hK : IsCompact K := isCompact_closedBall x₀ R
  have htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ Set.univ ∧ HasDerivWithinAt γ (-gradient h (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ_sol t ht
    have hdisp := norm_sub_zero_le_of_partial_curve hh1 hbdd hC_nonneg hpl_bound
      (fun s hs ↦ (hγ_sol s hs).2) ht
    rw [hγ0] at hdisp
    change dist (γ t) x₀ ≤ R
    rw [dist_eq_norm]
    dsimp [R, C, hStar] at hdisp ⊢
    linarith
  obtain ⟨γ, hγ0, hγ_sol, -⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv (mem_univ x₀) hK
      (subset_univ K) htrap
  have hcurve : IsNegativeGradientCurve h x₀ γ := ⟨hγ0, fun s hs ↦ (hγ_sol s hs).2.2⟩
  have hdisp_all : ∀ s : ℝ, 0 ≤ s → ‖γ s - x₀‖ ≤ Real.sqrt (2 * C * (h x₀ - hStar)) := by
    intro s hs
    have hdisp := norm_sub_zero_le_of_partial_curve hh1 hbdd hC_nonneg hpl_bound
      (fun r hr ↦ (hγ_sol r hr.1).2.2.hasDerivWithinAt)
      (T := s + 1) ⟨hs, by linarith⟩
    rwa [hγ0] at hdisp
  have hzero_case : C = 0 → ∀ s : ℝ, 0 ≤ s → h (γ s) = hStar := by
    intro hC0 s _
    have hle : h (γ s) - hStar ≤ 0 := by
      have := hpl_bound (γ s)
      rw [hC0] at this
      linarith
    have hge : 0 ≤ h (γ s) - hStar := sub_nonneg.mpr (csInf_le hbdd ⟨γ s, rfl⟩)
    linarith
  have hdecay : ∀ s : ℝ, 0 ≤ s →
      h (γ s) - hStar ≤ Real.exp (-2 * s / C) * (h x₀ - hStar) := by
    rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
    · intro s hs
      have heq := hzero_case hC0.symm s hs
      have hx0_nonneg : 0 ≤ h x₀ - hStar := sub_nonneg.mpr (csInf_le hbdd ⟨x₀, rfl⟩)
      have hexp_nonneg : 0 ≤ Real.exp (-2 * s / C) * (h x₀ - hStar) :=
        mul_nonneg (Real.exp_nonneg _) hx0_nonneg
      linarith
    · let g : ℝ → ℝ := fun s ↦ h (γ s) - hStar
      have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g (-‖gradient h (γ s)‖ ^ 2) s := fun s hs ↦
        (hasDerivAt_comp_neg_gradient hh1 (hγ_sol s hs).2.2).sub_const hStar
      have hg_le : ∀ s ∈ Ici (0 : ℝ), -‖gradient h (γ s)‖ ^ 2 ≤ -(2 / C) * g s := by
        intro s _
        have h1 := hpl_bound (γ s)
        have h2 : (2 / C) * g s ≤ ‖gradient h (γ s)‖ ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hCpos]
          dsimp [g]
          linarith
        linarith
      intro s hs
      have hgr := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hg_deriv hg_le hs
      dsimp [g] at hgr
      rw [hγ0] at hgr
      have hexp_eq : Real.exp (-(2 / C * (s - 0))) = Real.exp (-2 * s / C) := by
        congr 1; ring
      rw [hexp_eq, mul_comm] at hgr
      exact hgr
  exact ⟨γ, hcurve, hdecay, hzero_case, hdisp_all⟩

end NegativeGradientFlow

section DynamicPLConstant

/-- The dynamic Polyak–Łojasiewicz constant is bounded above by the static PL constant
(`main.tex:566–572`). -/
theorem dynPlConstant_le_plConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h)) :
    dynPlConstant h ≤ plConstant h := by
  rcases eq_top_or_lt_top (plConstant h) with htop | hlt
  · rw [htop]; exact le_top
  · let C₀ : ℝ≥0 := (plConstant h).toNNReal
    have hC₀_coe : (C₀ : ℝ≥0∞) = plConstant h := ENNReal.coe_toNNReal hlt.ne
    have hC₀_real : (C₀ : ℝ) = (plConstant h).toReal := rfl
    have hprop : ∀ x₀ : E, ∃ γ : ℝ → E, IsNegativeGradientCurve h x₀ γ ∧
        ∀ s : ℝ, 0 ≤ s →
          h (γ s) - sInf (Set.range h) ≤
            (if (C₀ : ℝ) = 0 then (if s = 0 then 1 else 0)
             else Real.exp (-2 * s / (C₀ : ℝ))) *
              (h x₀ - sInf (Set.range h)) := by
      intro x₀
      obtain ⟨γ, hcurve, hdecay, hzero, _⟩ :=
        exists_isNegativeGradientCurve_exp_decay hh hbdd hlt x₀
      refine ⟨γ, hcurve, fun s hs ↦ ?_⟩
      rw [hC₀_real]
      split_ifs with h0 hs0
      · subst hs0
        rw [hcurve.1, one_mul]
      · have heq := hzero h0 s hs
        linarith
      · exact hdecay s hs
    exact (iInf_le _ ⟨C₀, hprop⟩).trans hC₀_coe.le

/-- The static Polyak–Łojasiewicz constant is bounded above by the dynamic PL constant
(`main.tex:574–582`). -/
theorem plConstant_le_dynPlConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h)) :
    plConstant h ≤ dynPlConstant h := by
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  refine le_iInf fun ⟨C, hC⟩ ↦ plConstant_le_of_forall fun x₀ ↦ ?_
  obtain ⟨γ, hcurve, hdecay⟩ := hC x₀
  rcases eq_or_ne (C : ℝ) 0 with hC0 | hCne
  · have hzero : ∀ s ∈ Ioi (0 : ℝ), h (γ s) = sInf (Set.range h) := by
      intro s hs
      have h1 := hdecay s hs.le
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hC0 hne),
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hs.ne'), zero_mul] at h1
      have h2 : 0 ≤ h (γ s) - sInf (Set.range h) :=
        sub_nonneg.mpr (csInf_le hbdd ⟨γ s, rfl⟩)
      linarith
    have hcont : ContinuousAt (fun s ↦ h (γ s)) 0 :=
      (hh1.continuous.continuousAt).comp (hcurve.2 0 le_rfl).continuousAt
    have htend1 : Tendsto (fun s ↦ h (γ s)) (𝓝[>] 0) (𝓝 (h x₀)) := by
      rw [← hcurve.1]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htend2 : Tendsto (fun s ↦ h (γ s)) (𝓝[>] 0) (𝓝 (sInf (Set.range h))) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
        (hzero s hs).symm)
    have hx₀_eq : h x₀ = sInf (Set.range h) := tendsto_nhds_unique htend1 htend2
    rw [hC0, hx₀_eq, sub_self, zero_div, zero_mul]
  · have hCpos : 0 < (C : ℝ) := lt_of_le_of_ne C.coe_nonneg (Ne.symm hCne)
    have hd_γ0 : HasDerivAt (fun s ↦ h (γ s)) (-‖gradient h x₀‖ ^ 2) 0 := by
      have hd := hasDerivAt_comp_neg_gradient hh1 (hcurve.2 0 le_rfl)
      rwa [hcurve.1] at hd
    have hsl_γ : Tendsto (fun s : ℝ ↦ s⁻¹ • (h (γ s) - h (γ 0)))
        (𝓝[>] 0) (𝓝 (-‖gradient h x₀‖ ^ 2)) := by
      simpa using hd_γ0.tendsto_slope_zero_right
    let ψ : ℝ → ℝ := fun s ↦ (Real.exp (-2 * s / (C : ℝ)) - 1) * (h x₀ - sInf (Set.range h))
    have hd_ψ : HasDerivAt ψ ((-2 / (C : ℝ)) * (h x₀ - sInf (Set.range h))) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s / (C : ℝ)) (-2 / (C : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).div_const (C : ℝ)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s / (C : ℝ)) - 1) (-2 / (C : ℝ)) 0 := by
        have hcomp := hlin.exp.sub_const 1
        convert hcomp using 1
        norm_num
      simpa [ψ] using hexp.mul_const (h x₀ - sInf (Set.range h))
    have hsl_ψ : Tendsto (fun s : ℝ ↦ s⁻¹ • (ψ s - ψ 0))
        (𝓝[>] 0) (𝓝 ((-2 / (C : ℝ)) * (h x₀ - sInf (Set.range h)))) := by
      simpa using hd_ψ.tendsto_slope_zero_right
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
        s⁻¹ • (h (γ s) - h (γ 0)) ≤ s⁻¹ • (ψ s - ψ 0) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have h1 := hdecay s hs.le
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hCne)] at h1
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hdiff : h (γ s) - h (γ 0) ≤ ψ s - ψ 0 := by
        rw [hcurve.1, hψ0, sub_zero]
        dsimp [ψ]
        linarith
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs.le)
    have hlim : -‖gradient h x₀‖ ^ 2 ≤ (-2 / (C : ℝ)) * (h x₀ - sInf (Set.range h)) :=
      le_of_tendsto_of_tendsto hsl_γ hsl_ψ hev
    rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hCpos] at hlim
    linarith

/-- The dynamic and static Polyak–Łojasiewicz constants coincide (`main.tex:562`). -/
theorem dynPlConstant_eq_plConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h)) :
    dynPlConstant h = plConstant h :=
  le_antisymm (dynPlConstant_le_plConstant hh hbdd) (plConstant_le_dynPlConstant hh hbdd)

/-- Finiteness of the dynamic PL constant is equivalent to finiteness of the static PL constant
(`main.tex:559`). -/
theorem dynPlConstant_lt_top_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h)) :
    dynPlConstant h < ⊤ ↔ plConstant h < ⊤ := by
  rw [dynPlConstant_eq_plConstant hh hbdd]

end DynamicPLConstant

section QuadraticGrowth

private lemma exists_minimizer_in_ball_of_plConstant_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) (x₀ : E) :
    ∃ yStar ∈ Metric.closedBall x₀
      (Real.sqrt (2 * (plConstant h).toReal * (h x₀ - sInf (Set.range h)))),
      h yStar = sInf (Set.range h) := by
  obtain ⟨γ, _, hdecay, hzero, hdisp⟩ :=
    exists_isNegativeGradientCurve_exp_decay hh hbdd hpl x₀
  let R := Real.sqrt (2 * (plConstant h).toReal * (h x₀ - sInf (Set.range h)))
  have hmem : ∀ n : ℕ, γ (n : ℝ) ∈ Metric.closedBall x₀ R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hdisp (n : ℝ) (Nat.cast_nonneg n)
  obtain ⟨yStar, hyStar_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall x₀ R).tendsto_subseq hmem
  have hcont : Tendsto (fun n : ℕ ↦ h (γ (φ n : ℝ))) atTop (𝓝 (h yStar)) :=
    (hh.continuous.tendsto yStar).comp hφ_tend
  have hinf : Tendsto (fun n : ℕ ↦ h (γ (φ n : ℝ))) atTop (𝓝 (sInf (Set.range h))) := by
    let hStar := sInf (Set.range h)
    let C := (plConstant h).toReal
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := plConstant h)) with hC0 | hCpos
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (hzero hC0.symm (φ n : ℝ) (Nat.cast_nonneg _)).symm
    · have hφ_real : Tendsto (fun n : ℕ ↦ (φ n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      have harg : Tendsto (fun n : ℕ ↦ -2 * (φ n : ℝ) / C) atTop atBot := by
        have h1 : Tendsto (fun x : ℝ ↦ (-2 / C) * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) hCpos) tendsto_id
        have hcomp := h1.comp hφ_real
        convert hcomp using 1
        ext n
        dsimp
        ring
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-2 * (φ n : ℝ) / C) * (h x₀ - hStar))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp harg).mul_const (h x₀ - hStar)
      have hsub_tend : Tendsto (fun n : ℕ ↦ h (γ (φ n : ℝ)) - hStar) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
          (fun n ↦ sub_nonneg.mpr (csInf_le hbdd ⟨γ (φ n : ℝ), rfl⟩))
          (fun n ↦ hdecay (φ n : ℝ) (Nat.cast_nonneg _))
      simpa using hsub_tend.add_const hStar
  exact ⟨yStar, hyStar_mem, tendsto_nhds_unique hcont hinf⟩

/-- Any $C^2$ PL function bounded below attains its infimum (`main.tex:599`). -/
theorem nonempty_setOf_isMinOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) :
    {y : E | h y = sInf (Set.range h)}.Nonempty := by
  obtain ⟨yStar, _, hyStar⟩ := exists_minimizer_in_ball_of_plConstant_lt_top hh hbdd hpl (0 : E)
  exact ⟨yStar, hyStar⟩

/-- **Quadratic growth inequality** (`eqn:qg`, `main.tex:601–603`): for a $C^2$ PL function $h$,
$\frac{1}{2\cpl(h)} d(x, S)^2 \le h(x) - h_\star$ where $S$ is the set of global minimizers. -/
theorem quadratic_growth_of_plConstant_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) (x : E) :
    (1 / (2 * (plConstant h).toReal)) *
        Metric.infDist x {y : E | h y = sInf (Set.range h)} ^ 2 ≤
      h x - sInf (Set.range h) := by
  let hStar := sInf (Set.range h)
  let C := (plConstant h).toReal
  let S := {y : E | h y = hStar}
  obtain ⟨yStar, hyStar_ball, hyStar_min⟩ :=
    exists_minimizer_in_ball_of_plConstant_lt_top hh hbdd hpl x
  have hdist_le : dist x yStar ≤ Real.sqrt (2 * C * (h x - hStar)) := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hyStar_ball
  have hinfDist_le : Metric.infDist x S ≤ Real.sqrt (2 * C * (h x - hStar)) :=
    (Metric.infDist_le_dist_of_mem hyStar_min).trans hdist_le
  have hsq : Metric.infDist x S ^ 2 ≤ 2 * C * (h x - hStar) := by
    calc Metric.infDist x S ^ 2
        ≤ Real.sqrt (2 * C * (h x - hStar)) ^ 2 :=
          pow_le_pow_left₀ Metric.infDist_nonneg hinfDist_le 2
      _ = 2 * C * (h x - hStar) := by
          have hnonneg : 0 ≤ 2 * C * (h x - hStar) := by
            have h1 : 0 ≤ C := ENNReal.toReal_nonneg
            have h2 : 0 ≤ h x - hStar := sub_nonneg.mpr (csInf_le hbdd ⟨x, rfl⟩)
            positivity
          exact Real.sq_sqrt hnonneg
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := plConstant h)) with hC0 | hCpos
  · have hC0' : C = 0 := hC0.symm
    have h2 : 0 ≤ h x - hStar := sub_nonneg.mpr (csInf_le hbdd ⟨x, rfl⟩)
    dsimp [C, hStar] at hC0' h2
    rw [hC0']
    simp [h2]
  · have hCne : C ≠ 0 := hCpos.ne'
    calc (1 / (2 * C)) * Metric.infDist x S ^ 2
        ≤ (1 / (2 * C)) * (2 * C * (h x - hStar)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = h x - hStar := by field_simp

/-- Quadratic growth when $h$ has a unique global minimizer $x_\star$ (`main.tex:601–612`). -/
theorem quadratic_growth_unique_minimizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) {xStar : E}
    (huniq : ∀ y : E, h y = sInf (Set.range h) ↔ y = xStar) (x : E) :
    (1 / (2 * (plConstant h).toReal)) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar := by
  have hS : {y : E | h y = sInf (Set.range h)} = {xStar} := Set.ext huniq
  have hxStar_val : h xStar = sInf (Set.range h) := (huniq xStar).mpr rfl
  have hqg := quadratic_growth_of_plConstant_lt_top hh hbdd hpl x
  rw [hS, Metric.infDist_singleton, dist_eq_norm] at hqg
  linarith

end QuadraticGrowth

section HessianControl

/-- Quadratic growth at a global minimizer $x_\star$ implies the Hessian lower bound
$\nabla^2 h(x_\star) \succeq C^{-1} I$ (`main.tex:619–623`). -/
theorem hessian_lower_bound_of_quadratic_growth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} {xStar : E} (hh : ContDiffAt ℝ 2 h xStar)
    (hmin : IsMinOn h Set.univ xStar) {C : ℝ} (hC : 0 < C)
    (hqg : ∀ x : E, (1 / (2 * C)) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar) (v : E) :
    C⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator h xStar v⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦ h (xStar + t • v)
  let Hvv : ℝ := ⟪v, TauCeti.hessianOperator h xStar v⟫_ℝ
  have hline_cont : Continuous (fun t : ℝ ↦ xStar + t • v) := by fun_prop
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ xStar + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add xStar
  have hev_diff_h : ∀ᶠ y in 𝓝 xStar, DifferentiableAt ℝ h y := by
    filter_upwards [hh.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hev_diff_line : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (xStar + t • v) := by
    have h0 : xStar + (0 : ℝ) • v = xStar := by simp
    exact (hline_cont.tendsto 0).eventually (h0.symm ▸ hev_diff_h)
  have hev_deriv_g : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt g (fderiv ℝ h (xStar + t • v) v) t := by
    filter_upwards [hev_diff_line] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
  have hg_min : IsLocalMin g 0 := by
    have hmin_g : IsMinOn g Set.univ 0 := fun t _ ↦ by
      dsimp [g]
      simpa using hmin (mem_univ (xStar + t • v))
    exact hmin_g.isLocalMin univ_mem
  have hderiv_g0 : deriv g 0 = 0 := hg_min.deriv_eq_zero
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ h) xStar :=
    (hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_fd_line : HasDerivAt (fun t : ℝ ↦ fderiv ℝ h (xStar + t • v))
      (fderiv ℝ (fderiv ℝ h) xStar v) 0 := by
    have hfd_x0 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) xStar) (xStar + (0 : ℝ) • v) := by
      simpa using hfd_diff.hasFDerivAt
    exact hfd_x0.comp_hasDerivAt (0 : ℝ) (hline_deriv 0)
  have hd_fd_apply : HasDerivAt (fun t : ℝ ↦ fderiv ℝ h (xStar + t • v) v) Hvv 0 := by
    have happ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ h (xStar + t • v) v)
        (fderiv ℝ (fderiv ℝ h) xStar v v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_fd_line
    have heq : fderiv ℝ (fderiv ℝ h) xStar v v = Hvv := by
      dsimp [Hvv]
      rw [← TauCeti.inner_hessianOperator_left, real_inner_comm]
    rwa [heq] at happ
  have hd_deriv_g : HasDerivAt (deriv g) Hvv 0 := by
    refine hd_fd_apply.congr_of_eventuallyEq ?_
    filter_upwards [hev_deriv_g] with t ht
    exact ht.deriv
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (deriv g t - deriv g 0)) (𝓝[>] 0) (𝓝 Hvv) := by
    simpa using hd_deriv_g.tendsto_slope_zero_right
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * deriv g t < Hvv + ε := by
    have hmem : Iio (Hvv + ε) ∈ 𝓝 Hvv := Iio_mem_nhds (by linarith)
    filter_upwards [hsl hmem] with t ht
    simpa [hderiv_g0, smul_eq_mul] using ht
  have hev_both : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ g t ∧ deriv g t ≤ (Hvv + ε) * t := by
    filter_upwards [hev_lt, self_mem_nhdsWithin,
      hev_deriv_g.filter_mono nhdsWithin_le_nhds] with t ht_lt (ht_pos : 0 < t) ht_dg
    refine ⟨ht_dg.differentiableAt, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left ht_lt.le ht_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_comm] at hmul
  obtain ⟨U, hU, hUI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_both
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo 0 δ →
      DifferentiableAt ℝ g t ∧ deriv g t ≤ (Hvv + ε) * t := by
    intro t ht
    refine hUI ⟨hball ?_, ht.1⟩
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨(neg_lt_zero.mpr hδ).trans ht.1, ht.2⟩
  let t₀ := δ / 2
  have ht₀ : 0 < t₀ := half_pos hδ
  let ψ : ℝ → ℝ := fun t ↦ g t - g 0 - ((Hvv + ε) / 2) * t ^ 2
  have hψ_cont : ContinuousOn ψ (Icc 0 t₀) := by
    intro t ht
    have hdiff_g : DifferentiableAt ℝ g t := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · exact (hev_deriv_g.self_of_nhds).differentiableAt
      · exact (hIoo ⟨htpos, ht.2.trans_lt (half_lt_self hδ)⟩).1
    exact ((hdiff_g.continuousAt.sub continuousAt_const).sub
      (by fun_prop)).continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (interior (Icc 0 t₀)) := by
    rw [interior_Icc]
    intro t ht
    have hdiff_g := (hIoo ⟨ht.1, ht.2.trans (half_lt_self hδ)⟩).1
    exact ((hdiff_g.sub (differentiableAt_const _)).sub
      ((differentiableAt_id.pow 2).const_mul _)).differentiableWithinAt
  have hψ_deriv : ∀ t ∈ interior (Icc 0 t₀), deriv ψ t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    have hmem : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans (half_lt_self hδ)⟩
    have hdiff_g := (hIoo hmem).1
    have hdg_le := (hIoo hmem).2
    have hd_ψ : HasDerivAt ψ (deriv g t - (Hvv + ε) * t) t := by
      have hd1 := hdiff_g.hasDerivAt.sub_const (g 0)
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((Hvv + ε) / 2) * s ^ 2) ((Hvv + ε) * t) t := by
        have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          have hmul := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
          convert hmul using 1
          · ext s; simp only [Pi.mul_apply]; ring
          · ring
        convert hpow.const_mul ((Hvv + ε) / 2) using 1
        ring
      exact hd1.sub hd2
    rw [hd_ψ.deriv]
    linarith
  have hψ_le : ψ t₀ ≤ ψ 0 :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hψ_cont hψ_diff hψ_deriv
      ⟨le_rfl, ht₀.le⟩ ⟨ht₀.le, le_rfl⟩ ht₀.le
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at hψ_le
  have hqg_t₀ := hqg (xStar + t₀ • v)
  have hnorm_t₀ : ‖(xStar + t₀ • v) - xStar‖ ^ 2 = t₀ ^ 2 * ‖v‖ ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀, mul_pow]
  rw [hnorm_t₀] at hqg_t₀
  have hg_t₀ : g t₀ - g 0 ≤ ((Hvv + ε) / 2) * t₀ ^ 2 := by
    dsimp [ψ] at hψ_le
    linarith
  have hg_eq : g t₀ - g 0 = h (xStar + t₀ • v) - h xStar := by
    dsimp [g]; simp
  rw [← hg_eq] at hqg_t₀
  have hcomb : (1 / (2 * C)) * (t₀ ^ 2 * ‖v‖ ^ 2) ≤ ((Hvv + ε) / 2) * t₀ ^ 2 :=
    hqg_t₀.trans hg_t₀
  have hhalf_sq : 0 < t₀ ^ 2 / 2 := by positivity
  have hfactor : (t₀ ^ 2 / 2) * (C⁻¹ * ‖v‖ ^ 2) ≤ (t₀ ^ 2 / 2) * (Hvv + ε) := by
    have hCne : C ≠ 0 := hC.ne'
    calc (t₀ ^ 2 / 2) * (C⁻¹ * ‖v‖ ^ 2)
        = (1 / (2 * C)) * (t₀ ^ 2 * ‖v‖ ^ 2) := by field_simp
      _ ≤ ((Hvv + ε) / 2) * t₀ ^ 2 := hcomb
      _ = (t₀ ^ 2 / 2) * (Hvv + ε) := by ring
  exact le_of_mul_le_mul_left hfactor hhalf_sq

/-- On a nontrivial space, a PL function with a unique minimizer has strictly positive PL
constant (`(plConstant h).toReal > 0`). -/
theorem plConstant_toReal_pos_of_unique_minimizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {h : E → ℝ} (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) {xStar : E}
    (huniq : ∀ y : E, h y = sInf (Set.range h) ↔ y = xStar) :
    0 < (plConstant h).toReal := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne xStar
  have hbound := sub_sInf_le_half_plConstant_mul_norm_gradient_sq hpl.ne x
  rw [← h0, zero_div, zero_mul] at hbound
  have hge : 0 ≤ h x - sInf (Set.range h) := sub_nonneg.mpr (csInf_le hbdd ⟨x, rfl⟩)
  have heq : h x = sInf (Set.range h) := by linarith
  exact hx ((huniq x).mp heq)

/-- **Hessian of PL functions at the minimizer** (`prop:PL_implies_Hessian_control`,
`eqn:Hessian_at_minimizer`, `main.tex:615–624`): if $h \in C^2$ has $\cpl(h) < \infty$ and a
unique minimizer $x_\star$, then $\nabla^2 h(x_\star) \succeq \cpl(h)^{-1} I$. -/
theorem hessian_lower_bound_of_plConstant_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) {xStar : E}
    (huniq : ∀ y : E, h y = sInf (Set.range h) ↔ y = xStar) (v : E) :
    (plConstant h).toReal⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator h xStar v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
    have hCpos : 0 < (plConstant h).toReal :=
      plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
    have hmin : IsMinOn h Set.univ xStar := by
      intro x _
      rw [(huniq xStar).mpr rfl]
      exact csInf_le hbdd ⟨x, rfl⟩
    exact hessian_lower_bound_of_quadratic_growth (hh.contDiffAt) hmin hCpos
      (quadratic_growth_unique_minimizer hh hbdd hpl huniq) v

/-- Lower bound $\cpl(h)^{-1} \le \lambda_{\min}(\nabla^2 h(x_\star))$ on a nontrivial
finite-dimensional inner product space (`main.tex:622`). -/
theorem inv_plConstant_le_lambdaMinHessian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) {xStar : E}
    (huniq : ∀ y : E, h y = sInf (Set.range h) ↔ y = xStar) :
    (plConstant h).toReal⁻¹ ≤ lambdaMinHessian h xStar := by
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_rayleigh_eq_lambdaMinHessian h xStar
  rw [← hv_eq]
  have hlb := hessian_lower_bound_of_plConstant_lt_top hh hbdd hpl huniq v
  rwa [hv_norm, one_pow, mul_one] at hlb

/-- Positivity of $\lambda_{\min}(\nabla^2 h(x_\star))$ when $h \in C^2$ has $\cpl(h) < \infty$
and a unique minimizer $x_\star$ (`main.tex:622`). -/
theorem lambdaMinHessian_pos_of_plConstant_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (hbdd : BddBelow (Set.range h))
    (hpl : plConstant h < ⊤) {xStar : E}
    (huniq : ∀ y : E, h y = sInf (Set.range h) ↔ y = xStar) :
    0 < lambdaMinHessian h xStar :=
  lt_of_lt_of_le (inv_pos.mpr (plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq))
    (inv_plConstant_le_lambdaMinHessian hh hbdd hpl huniq)

end HessianControl

end Papers.arxiv_2411_11415
