module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bravetti, Miguel Ángel García
   Ariza, Pablo Padilla, "Asymmetric Relaxations Through the Lens of Information Geometry",
   arXiv:2402.14267 (v2), https://arxiv.org/abs/2402.14267v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14267.DualGeometry
public import Papers.arxiv_2402_14267.GradientFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Geometric Criterion for Asymmetric Relaxations

This module formalizes Section 5 of `arXiv:2402.14267v2` under standard Lean
axioms:

- **Real-analysis critical-point criterion**: `pos_of_zero_tendsto_zero_of_crit_strictMax` proves
  that if `f 0 = 0`, `f → 0` at `+∞`, `f` is continuous on `[0, ∞)` and differentiable on
  `(0, ∞)`, and every positive critical point `t > 0` admits `f'' < 0` with
  `HasDerivAt (deriv f) f'' t`, then `0 < f t` for all `t > 0`.
- **Second derivative along Hessian gradient flows** (`Eq. (18)`, and
  `\label{eq:main}` at `drafta.tex:502`): `hasDerivAt_hessSpeedSq_along_gradFlow`,
  `hasDerivAt_bregmanDivergence_along_gradFlow`,
  `secondDeriv_bregmanDivergence_along_gradFlow`, and `equalSpeed_secondDeriv_diff`.
- **Theorem 2 in primal `θ`- and dual `η`-coordinates**:
  `asymmetric_relaxation_criterion`, `hasDerivAt_bregmanDivergence_dual_along_flow`,
  `secondDeriv_bregmanDivergence_dual_along_flow`, `asymmetric_relaxation_dual`, and the
  scalar 1D specialization `asymmetric_relaxation_dual_1d`.
- **Source erratum counterexample**: `thm_main_nonstrict_counterexample` exhibits a strictly
  convex quadratic potential `φ(x) = x² / 2` where non-strict `C(γ̇₂, γ̇₂, γ̇₂) ≤ C(γ̇₁, γ̇₁, γ̇₁)`
  holds at all times without strict faster relaxation.

## Formalization Notes

- `drafta.tex` (`arXiv:2402.14267v2`, Theorem 2 `\label{thm:main}`,
  lines 508–517) states a non-strict inequality `C(γ̇¹, γ̇¹, γ̇¹) ≥ C(γ̇², γ̇², γ̇²)` and leaves
  `λ > 0`, equal initial divergence, and asymptotic equilibration implicit;
  `thm_main_nonstrict_counterexample` shows strict inequality is needed for strict faster
  relaxation.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2402_14267

section CriticalPointAsymmetry

private lemma not_isLocalMin_of_crit_strictMax {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hdiff : DifferentiableOn ℝ f (Ioi 0))
    (hcrit : ∀ t : ℝ, 0 < t → deriv f t = 0 →
      ∃ f'' : ℝ, f'' < 0 ∧ HasDerivAt (deriv f) f'' t)
    {c : ℝ} (hc : 0 < c) (hc_min : IsLocalMin f c) : False := by
  have hc_deriv : deriv f c = 0 := hc_min.deriv_eq_zero
  rcases hcrit c hc hc_deriv with ⟨f'', hf''_neg, hf''_deriv⟩
  have hsl : Tendsto (slope (deriv f) c) (𝓝[>] c) (𝓝 f'') :=
    (hasDerivAt_iff_tendsto_slope.mp hf''_deriv).mono_left
      (nhdsWithin_mono c fun _ hx ↦ ne_of_gt hx)
  have hev_neg : ∀ᶠ r in 𝓝[>] c, slope (deriv f) c r < 0 := hsl.eventually (gt_mem_nhds hf''_neg)
  have hev_min : ∀ᶠ r in 𝓝[>] c, f c ≤ f r := hc_min.filter_mono nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] c, f c ≤ f r ∧ slope (deriv f) c r < 0 := hev_min.and hev_neg
  rcases mem_nhdsGT_iff_exists_Ioc_subset.mp hev with ⟨b, hcb, hb⟩
  have hcont_cb : ContinuousOn f (Icc c b) := hcont.mono fun _ hx ↦ hc.le.trans hx.1
  have hderiv_cb : ∀ x ∈ Ioo c b, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hdiff x (hc.trans hx.1)).differentiableAt (Ioi_mem_nhds (hc.trans hx.1))).hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hcb hcont_cb hderiv_cb
  have hslope_neg : slope (deriv f) c ξ < 0 := (hb ⟨hξ.1, hξ.2.le⟩).2
  rw [slope_def_field, hc_deriv, sub_zero] at hslope_neg
  have hξ_neg : deriv f ξ < 0 := by
    have := (div_lt_iff₀ (sub_pos.mpr hξ.1)).mp hslope_neg
    linarith
  have hfb : f c ≤ f b := (hb ⟨hcb, le_rfl⟩).1
  have hpos_slope : 0 ≤ (f b - f c) / (b - c) :=
    div_nonneg (sub_nonneg.mpr hfb) (sub_pos.mpr hcb).le
  linarith

/-- **Strict positivity from local-maximum critical points** (`arXiv:2402.14267v2`, Section 5):
if `f 0 = 0`, `f` is continuous on `[0, ∞)`, differentiable on `(0, ∞)`, tends to `0` at `+∞`,
and every critical point `t > 0` (`deriv f t = 0`) admits `f'' < 0` with
`HasDerivAt (deriv f) f'' t`, then `0 < f t` for all `t > 0`. -/
theorem pos_of_zero_tendsto_zero_of_crit_strictMax {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hcont : ContinuousOn f (Ici 0))
    (htend : Tendsto f atTop (𝓝 0)) (hdiff : DifferentiableOn ℝ f (Ioi 0))
    (hcrit : ∀ t : ℝ, 0 < t → deriv f t = 0 →
      ∃ f'' : ℝ, f'' < 0 ∧ HasDerivAt (deriv f) f'' t) :
    ∀ t : ℝ, 0 < t → 0 < f t := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₀, ht₀_pos, ht₀_le⟩
  by_cases hneg : ∃ t₁ : ℝ, 0 < t₁ ∧ f t₁ < 0
  · rcases hneg with ⟨t₁, ht₁_pos, ht₁_neg⟩
    have hev : ∀ᶠ t in atTop, f t₁ < f t := htend.eventually (lt_mem_nhds ht₁_neg)
    rcases (atTop_basis.eventually_iff).mp hev with ⟨N, _, hN⟩
    let M : ℝ := max N (t₁ + 1)
    have ht₁_lt_M : t₁ < M := by dsimp [M]; linarith [le_max_right N (t₁ + 1)]
    have hfM : f t₁ < f M := hN (mem_Ici.mpr (le_max_left N (t₁ + 1)))
    obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨t₁, ht₁_pos.le, ht₁_lt_M.le⟩ (hcont.mono Icc_subset_Ici_self)
    have hfc_le_t₁ : f c ≤ f t₁ := hc_min ⟨ht₁_pos.le, ht₁_lt_M.le⟩
    have hfc_neg : f c < 0 := hfc_le_t₁.trans_lt ht₁_neg
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc_mem.1 with rfl | h
      · linarith [hf0]
      · exact h
    have hc_lt_M : c < M := by
      rcases eq_or_lt_of_le hc_mem.2 with rfl | h
      · linarith [hfM, hfc_le_t₁]
      · exact h
    exact not_isLocalMin_of_crit_strictMax hcont hdiff hcrit hc_pos
      (hc_min.isLocalMin (Icc_mem_nhds hc_pos hc_lt_M))
  · push Not at hneg
    have ht₀_eq : f t₀ = 0 := le_antisymm ht₀_le (hneg t₀ ht₀_pos)
    have ht₀_min : IsLocalMin f t₀ := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds ht₀_pos) fun t ht ↦ ?_
      rw [ht₀_eq]
      exact hneg t ht
    exact not_isLocalMin_of_crit_strictMax hcont hdiff hcrit ht₀_pos ht₀_min

end CriticalPointAsymmetry

section SecondDerivAlongGradFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Time derivative of squared Hessian speed along a gradient flow**
(`arXiv:2402.14267v2`, Eq. `(18)`):
`d/dt [g_{γ t}(γ̇ t, γ̇ t)] = -C_{γ t}(γ̇ t, γ̇ t, γ̇ t) - 2 λ g_{γ t}(γ̇ t, γ̇ t)`. -/
theorem hasDerivAt_hessSpeedSq_along_gradFlow
    {φ : E → ℝ} {q : E} {lam : ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hflow : HasHessianGradFlow φ q lam γ s) (hs : s ∈ 𝓝 t)
    (hφ : ContDiffAt ℝ 3 φ (γ t)) (hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t)
    (hgInv : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ t) (gInv (γ t) α) v = α v) :
    HasDerivAt (fun r ↦ hessMetric φ (γ r) (deriv γ r) (deriv γ r))
      (-amariChentsov φ gInv (γ t) (deriv γ t) (deriv γ t) (deriv γ t) -
        2 * lam * hessMetric φ (γ t) (deriv γ t) (deriv γ t)) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hγ : DifferentiableAt ℝ γ t := hasHessianGradFlow_differentiableAt hflow ht
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) (γ t) :=
    ((hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm := ((hd2.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).clm_apply hγ2).clm_apply hγ2
  change HasDerivAt (fun r ↦ fderiv ℝ (fderiv ℝ φ) (γ r) (deriv γ r) (deriv γ r)) _ t at hclm
  simp_rw [← hessMetric_def] at hclm
  refine hclm.congr_deriv ?_
  have hpre := hessMetric_hessGradFlow_pregeodesic hflow hs hφ hγ2 hgInv (deriv γ t)
  conv_lhs at hpre =>
    rw [hessMetric_def, map_add, add_apply, ← hessMetric_def, ← hessMetric_def, hgInv]
  conv_rhs at hpre =>
    rw [hessMetric_def, map_smul, smul_apply, smul_eq_mul, ← hessMetric_def]
  have hsymm : hessMetric φ (γ t) (deriv γ t) (deriv (deriv γ) t) =
      hessMetric φ (γ t) (deriv (deriv γ) t) (deriv γ t) :=
    hessMetric_symm (hφ.of_le (by norm_num)) (deriv γ t) (deriv (deriv γ) t)
  have hAC : amariChentsov φ gInv (γ t) (deriv γ t) (deriv γ t) (deriv γ t) =
      thirdFDeriv φ (γ t) (deriv γ t) (deriv γ t) (deriv γ t) :=
    amariChentsov_eq_thirdFDeriv hφ hgInv (deriv γ t) (deriv γ t) (deriv γ t)
  simp only [Function.comp_apply, add_apply, ← hessMetric_def, ← thirdFDeriv_def]
  rw [← thirdFDeriv_def] at hpre
  linarith

/-- **First derivative of Bregman divergence along a Hessian gradient flow**
(`arXiv:2402.14267v2`, Eq. `(11)`):
`d/dt D_φ(γ(t) ‖ q) = -(1 / λ) g_{γ(t)}(γ̇(t), γ̇(t))`. -/
theorem hasDerivAt_bregmanDivergence_along_gradFlow
    {φ : E → ℝ} {q : E} {lam : ℝ} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hflow : HasHessianGradFlow φ q lam γ s) (ht : t ∈ s)
    (hφ : DifferentiableAt ℝ φ (γ t)) (hlam : lam ≠ 0) :
    HasDerivAt (fun r ↦ bregmanDivergence φ (γ r) q)
      (-(1 / lam) * hessMetric φ (γ t) (deriv γ t) (deriv γ t)) t := by
  have hγ : DifferentiableAt ℝ γ t := hasHessianGradFlow_differentiableAt hflow ht
  have hsub := ((hφ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).sub_const (φ q)).sub
    ((fderiv ℝ φ q).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt.sub_const q))
  have hcongr : HasDerivAt (fun r ↦ bregmanDivergence φ (γ r) q)
      (fderiv ℝ φ (γ t) (deriv γ t) - fderiv ℝ φ q (deriv γ t)) t := by
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      |>.congr_deriv ?_
    · simp only [Pi.sub_apply, Function.comp_apply, bregmanDivergence_def]
    · simp
  refine hcongr.congr_deriv ?_
  have hode := hasHessianGradFlow_apply hflow ht (deriv γ t)
  rw [hode]
  field_simp [hlam]

/-- **Second derivative of Bregman divergence along a Hessian gradient flow**
(`arXiv:2402.14267v2`, Eq. `(18)`):
`d²/dt² D_φ(γ(t) ‖ q) = (C_{γ(t)}(γ̇(t), γ̇(t), γ̇(t)) + 2 λ g_{γ(t)}(γ̇(t), γ̇(t))) / λ`. -/
theorem secondDeriv_bregmanDivergence_along_gradFlow
    {φ : E → ℝ} {q : E} {lam : ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hflow : HasHessianGradFlow φ q lam γ s) (hs : s ∈ 𝓝 t)
    (hφ : ContDiffAt ℝ 3 φ (γ t)) (hγ2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t)
    (hgInv : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ t) (gInv (γ t) α) v = α v)
    (hlam : lam ≠ 0) :
    HasDerivAt (deriv (fun r ↦ bregmanDivergence φ (γ r) q))
      ((amariChentsov φ gInv (γ t) (deriv γ t) (deriv γ t) (deriv γ t) +
        2 * lam * hessMetric φ (γ t) (deriv γ t) (deriv γ t)) / lam) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hγ : DifferentiableAt ℝ γ t := hasHessianGradFlow_differentiableAt hflow ht
  have hφ_nhds : ∀ᶠ y in 𝓝 (γ t), DifferentiableAt ℝ φ y :=
    ((hφ.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
  have hev_diff : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ φ (γ r) := hγ.continuousAt.eventually hφ_nhds
  have hev : deriv (fun r ↦ bregmanDivergence φ (γ r) q) =ᶠ[𝓝 t]
      fun r ↦ -(1 / lam) * hessMetric φ (γ r) (deriv γ r) (deriv γ r) := by
    filter_upwards [hs, hev_diff] with r hr hrφ
    exact (hasDerivAt_bregmanDivergence_along_gradFlow hflow hr hrφ hlam).deriv
  have hspeed :=
    (hasDerivAt_hessSpeedSq_along_gradFlow hflow hs hφ hγ2 hgInv).const_mul (-(1 / lam))
  refine (hspeed.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hlam]
  ring

/-- **Equal-speed second-derivative difference** (`arXiv:2402.14267v2`,
`drafta.tex:502`): at any time `t` where `g_{γ₂ t}(γ̇₂ t, γ̇₂ t) = g_{γ₁ t}(γ̇₁ t, γ̇₁ t)`, the
difference `ΔD*(t) = D_φ(γ₂(t) ‖ q) - D_φ(γ₁(t) ‖ q)` has `ΔḊ*(t) = 0` and
`ΔD̈*(t) = (C(γ̇₂, γ̇₂, γ̇₂) - C(γ̇₁, γ̇₁, γ₁)) / λ`. -/
theorem equalSpeed_secondDeriv_diff
    {φ : E → ℝ} {q : E} {lam : ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {γ₁ γ₂ : ℝ → E} {s₁ s₂ : Set ℝ} {t : ℝ}
    (hflow₁ : HasHessianGradFlow φ q lam γ₁ s₁) (hs₁ : s₁ ∈ 𝓝 t)
    (hflow₂ : HasHessianGradFlow φ q lam γ₂ s₂) (hs₂ : s₂ ∈ 𝓝 t)
    (hφ₁ : ContDiffAt ℝ 3 φ (γ₁ t)) (hφ₂ : ContDiffAt ℝ 3 φ (γ₂ t))
    (hγ₁2 : HasDerivAt (deriv γ₁) (deriv (deriv γ₁) t) t)
    (hγ₂2 : HasDerivAt (deriv γ₂) (deriv (deriv γ₂) t) t)
    (hgInv₁ : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ₁ t) (gInv (γ₁ t) α) v = α v)
    (hgInv₂ : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ₂ t) (gInv (γ₂ t) α) v = α v)
    (hlam : lam ≠ 0)
    (heq : hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) =
      hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t)) :
    deriv (fun r ↦ bregmanDivergence φ (γ₂ r) q - bregmanDivergence φ (γ₁ r) q) t = 0 ∧
      HasDerivAt (deriv (fun r ↦ bregmanDivergence φ (γ₂ r) q - bregmanDivergence φ (γ₁ r) q))
        ((amariChentsov φ gInv (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) (deriv γ₂ t) -
          amariChentsov φ gInv (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) (deriv γ₁ t)) / lam) t := by
  have ht₁ : t ∈ s₁ := mem_of_mem_nhds hs₁
  have ht₂ : t ∈ s₂ := mem_of_mem_nhds hs₂
  have hγ₁ : DifferentiableAt ℝ γ₁ t := hasHessianGradFlow_differentiableAt hflow₁ ht₁
  have hγ₂ : DifferentiableAt ℝ γ₂ t := hasHessianGradFlow_differentiableAt hflow₂ ht₂
  have hd1 : HasDerivAt (fun r ↦ bregmanDivergence φ (γ₁ r) q)
      (-(1 / lam) * hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t)) t :=
    hasDerivAt_bregmanDivergence_along_gradFlow hflow₁ ht₁
      (hφ₁.differentiableAt (by norm_num)) hlam
  have hd2 : HasDerivAt (fun r ↦ bregmanDivergence φ (γ₂ r) q)
      (-(1 / lam) * hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t)) t :=
    hasDerivAt_bregmanDivergence_along_gradFlow hflow₂ ht₂
      (hφ₂.differentiableAt (by norm_num)) hlam
  constructor
  · have hd_sub : HasDerivAt
        (fun r ↦ bregmanDivergence φ (γ₂ r) q - bregmanDivergence φ (γ₁ r) q)
        (-(1 / lam) * hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) -
          -(1 / lam) * hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t)) t :=
      (hd2.sub hd1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hd_sub.deriv, heq, sub_self]
  · have hφ₁_nhds : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ φ (γ₁ r) :=
      hγ₁.continuousAt.eventually (((hφ₁.of_le (m := 1) (by norm_num)).eventually
        (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    have hφ₂_nhds : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ φ (γ₂ r) :=
      hγ₂.continuousAt.eventually (((hφ₂.of_le (m := 1) (by norm_num)).eventually
        (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    have hev_deriv :
        deriv (fun r ↦ bregmanDivergence φ (γ₂ r) q - bregmanDivergence φ (γ₁ r) q) =ᶠ[𝓝 t]
        fun r ↦ deriv (fun u ↦ bregmanDivergence φ (γ₂ u) q) r -
          deriv (fun u ↦ bregmanDivergence φ (γ₁ u) q) r := by
      filter_upwards [hs₁, hs₂, hφ₁_nhds, hφ₂_nhds] with r hr₁ hr₂ hrφ₁ hrφ₂
      have hda₁ :=
        (hasDerivAt_bregmanDivergence_along_gradFlow hflow₁ hr₁ hrφ₁ hlam).differentiableAt
      have hda₂ :=
        (hasDerivAt_bregmanDivergence_along_gradFlow hflow₂ hr₂ hrφ₂ hlam).differentiableAt
      exact deriv_sub hda₂ hda₁
    have h2_1 := secondDeriv_bregmanDivergence_along_gradFlow hflow₁ hs₁ hφ₁ hγ₁2 hgInv₁ hlam
    have h2_2 := secondDeriv_bregmanDivergence_along_gradFlow hflow₂ hs₂ hφ₂ hγ₂2 hgInv₂ hlam
    refine ((h2_2.sub h2_1).congr_of_eventuallyEq hev_deriv).congr_deriv ?_
    rw [heq]
    ring

/-- **Theorem 2: General Asymmetric Relaxation Criterion** (`arXiv:2402.14267v2`,
Section 5 `\label{thm:main}`): for two Hessian gradient flows `γ₁, γ₂` with rate `λ > 0`
starting from equidistant initial states `D_φ(γ₁(0) ‖ q) = D_φ(γ₂(0) ‖ q)` and relaxing to
`0` relative divergence (`ΔD*(t) → 0`), if at every equal-speed time `t > 0` the strict
Amari–Chentsov inequality `C(γ̇₂, γ̇₂, γ̇₂) < C(γ̇₁, γ̇₁, γ̇₁)` holds, then `γ₁` relaxes
strictly faster than `γ₂`: `D_φ(γ₁(t) ‖ q) < D_φ(γ₂(t) ‖ q)` for all `t > 0`. -/
theorem asymmetric_relaxation_criterion
    {φ : E → ℝ} {q : E} {lam : ℝ} {gInv : E → (E →L[ℝ] ℝ) → E} {γ₁ γ₂ : ℝ → E}
    (hlam : 0 < lam)
    (hφ₁₀ : ContinuousAt φ (γ₁ 0)) (hφ₂₀ : ContinuousAt φ (γ₂ 0))
    (hφ₁ : ∀ t > 0, ContDiffAt ℝ 3 φ (γ₁ t)) (hφ₂ : ∀ t > 0, ContDiffAt ℝ 3 φ (γ₂ t))
    (hγ₁_cont : ContinuousOn γ₁ (Ici 0)) (hγ₂_cont : ContinuousOn γ₂ (Ici 0))
    (hflow₁ : HasHessianGradFlow φ q lam γ₁ (Ioi 0))
    (hflow₂ : HasHessianGradFlow φ q lam γ₂ (Ioi 0))
    (hγ₁2 : ∀ t > 0, HasDerivAt (deriv γ₁) (deriv (deriv γ₁) t) t)
    (hγ₂2 : ∀ t > 0, HasDerivAt (deriv γ₂) (deriv (deriv γ₂) t) t)
    (hgInv₁ : ∀ t > 0, ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ₁ t) (gInv (γ₁ t) α) v = α v)
    (hgInv₂ : ∀ t > 0, ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ (γ₂ t) (gInv (γ₂ t) α) v = α v)
    (h_init : bregmanDivergence φ (γ₁ 0) q = bregmanDivergence φ (γ₂ 0) q)
    (htend : Tendsto
      (fun t ↦ bregmanDivergence φ (γ₂ t) q - bregmanDivergence φ (γ₁ t) q) atTop (𝓝 0))
    (hcrit : ∀ t > 0,
      hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) =
        hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) →
      amariChentsov φ gInv (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) (deriv γ₂ t) <
        amariChentsov φ gInv (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) (deriv γ₁ t)) :
    ∀ t > 0, bregmanDivergence φ (γ₁ t) q < bregmanDivergence φ (γ₂ t) q := by
  let f : ℝ → ℝ := fun t ↦ bregmanDivergence φ (γ₂ t) q - bregmanDivergence φ (γ₁ t) q
  have hcont_one : ∀ (γ : ℝ → E), ContinuousAt φ (γ 0) → (∀ t > 0, ContDiffAt ℝ 3 φ (γ t)) →
      ContinuousOn γ (Ici 0) →
      ContinuousOn (fun t ↦ bregmanDivergence φ (γ t) q) (Ici 0) := by
    intro γ hφ0 hφp hγc t ht
    simp_rw [bregmanDivergence_def]
    have hφ_cwa : ContinuousWithinAt (fun r ↦ φ (γ r)) (Ici 0) t := by
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htp
      · exact hφ0.comp_continuousWithinAt (hγc 0 ht)
      · exact (hφp t htp).continuousAt.comp_continuousWithinAt (hγc t ht)
    have hlin_cwa : ContinuousWithinAt (fun r ↦ fderiv ℝ φ q (γ r - q)) (Ici 0) t :=
      (fderiv ℝ φ q).continuous.continuousAt.comp_continuousWithinAt
        ((hγc t ht).sub continuousWithinAt_const)
    exact (hφ_cwa.sub continuousWithinAt_const).sub hlin_cwa
  have hcont : ContinuousOn f (Ici 0) :=
    (hcont_one γ₂ hφ₂₀ hφ₂ hγ₂_cont).sub (hcont_one γ₁ hφ₁₀ hφ₁ hγ₁_cont)
  have hdiff : DifferentiableOn ℝ f (Ioi 0) := fun t ht ↦ by
    have hd1 := (hasDerivAt_bregmanDivergence_along_gradFlow hflow₁ ht
      ((hφ₁ t ht).differentiableAt (by norm_num)) hlam.ne').differentiableAt
    have hd2 := (hasDerivAt_bregmanDivergence_along_gradFlow hflow₂ ht
      ((hφ₂ t ht).differentiableAt (by norm_num)) hlam.ne').differentiableAt
    exact (hd2.sub hd1).differentiableWithinAt
  have hf0 : f 0 = 0 := sub_eq_zero.mpr h_init.symm
  have hpos := pos_of_zero_tendsto_zero_of_crit_strictMax hf0 hcont htend hdiff fun t ht hderiv ↦ by
    have hd1 := hasDerivAt_bregmanDivergence_along_gradFlow hflow₁ ht
      ((hφ₁ t ht).differentiableAt (by norm_num)) hlam.ne'
    have hd2 := hasDerivAt_bregmanDivergence_along_gradFlow hflow₂ ht
      ((hφ₂ t ht).differentiableAt (by norm_num)) hlam.ne'
    have hderiv_eq : deriv f t =
        -(1 / lam) * hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) -
          -(1 / lam) * hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) := (hd2.sub hd1).deriv
    have heq : hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) =
        hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) := by
      have hmul : (1 / lam) * (hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) -
          hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd h1 (one_div_ne_zero hlam.ne')
      · linarith
    have hsec := (equalSpeed_secondDeriv_diff hflow₁ (Ioi_mem_nhds ht) hflow₂ (Ioi_mem_nhds ht)
      (hφ₁ t ht) (hφ₂ t ht) (hγ₁2 t ht) (hγ₂2 t ht) (hgInv₁ t ht) (hgInv₂ t ht) hlam.ne' heq).2
    refine ⟨_, div_neg_of_neg_of_pos (sub_neg.mpr (hcrit t ht heq)) hlam, hsec⟩
  intro t ht
  exact sub_pos.mp (hpos t ht)

end SecondDerivAlongGradFlow

section DualCoordinateAsymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First derivative of dual Bregman divergence along a dual-coordinate flow**
(`arXiv:2402.14267v2`, Eqs. `(7)` & `(11)`): if `η̇(t) = -λ (η(t) - η_q)` with `λ ≠ 0`, then
`d/dt [D_ψ(η_q ‖ η(t))] = -(1 / λ) g_{η(t)}(η̇(t), η̇(t))`. -/
theorem hasDerivAt_bregmanDivergence_dual_along_flow
    {ψ : E → ℝ} {ηq : E} {lam : ℝ} {η : ℝ → E} {t : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (η t)) (hη : HasDerivAt η (-lam • (η t - ηq)) t)
    (hlam : lam ≠ 0) :
    HasDerivAt (fun r ↦ bregmanDivergence ψ ηq (η r))
      (-(1 / lam) * hessMetric ψ (η t) (deriv η t) (deriv η t)) t := by
  have hψ0 : DifferentiableAt ℝ ψ (η t) := hψ.differentiableAt (by norm_num)
  have hψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) (η t) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hηd : DifferentiableAt ℝ η t := hη.differentiableAt
  have hd_val : HasDerivAt (fun r ↦ ψ (η r)) (fderiv ℝ ψ (η t) (deriv η t)) t :=
    hψ0.hasFDerivAt.comp_hasDerivAt t hηd.hasDerivAt
  have hd_sub : HasDerivAt (fun r ↦ ηq - η r) (-deriv η t) t :=
    ((hasDerivAt_const t ηq).sub hηd.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
  have hd_lin : HasDerivAt (fun r ↦ fderiv ℝ ψ (η r) (ηq - η r))
      (fderiv ℝ (fderiv ℝ ψ) (η t) (deriv η t) (ηq - η t) + fderiv ℝ ψ (η t) (-deriv η t)) t :=
    (hψ1.hasFDerivAt.comp_hasDerivAt t hηd.hasDerivAt).clm_apply hd_sub
  have hd_breg : HasDerivAt (fun r ↦ bregmanDivergence ψ ηq (η r))
      (-(hessMetric ψ (η t) (deriv η t) (ηq - η t))) t := by
    refine (((hasDerivAt_const t (ψ ηq)).sub hd_val).sub hd_lin).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
    · simp only [Pi.sub_apply, bregmanDivergence_def]
    · simp only [map_neg, zero_sub, hessMetric_def]
      ring
  refine hd_breg.congr_deriv ?_
  have hdiff_eq : ηq - η t = (1 / lam) • deriv η t := by
    rw [hη.deriv, smul_smul]
    simp [hlam]
  rw [hdiff_eq, hessMetric_def, map_smul, smul_eq_mul, ← hessMetric_def]
  ring

/-- **Second derivative of dual Bregman divergence along a dual-coordinate flow**
(`arXiv:2402.14267v2`, Eq. `(18)` and Section 5): if `η̇ = -λ (η - η_q)` on a neighborhood `s`
of `t`, then `d²/dt² [D_ψ(η_q ‖ η(t))] = (C*(η̇, η̇, η̇) + 2 λ g(η̇, η̇)) / λ` where
`C*(u, v, w) = -D³ψ(η)(u, v, w)` is `amariChentsovDual`. -/
theorem secondDeriv_bregmanDivergence_dual_along_flow
    {ψ : E → ℝ} {ηq : E} {lam : ℝ} {η : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hs : s ∈ 𝓝 t) (hψ : ContDiffAt ℝ 3 ψ (η t))
    (hη : ∀ r ∈ s, HasDerivAt η (-lam • (η r - ηq)) r) (hlam : lam ≠ 0) :
    HasDerivAt (deriv (fun r ↦ bregmanDivergence ψ ηq (η r)))
      ((amariChentsovDual ψ (η t) (deriv η t) (deriv η t) (deriv η t) +
        2 * lam * hessMetric ψ (η t) (deriv η t) (deriv η t)) / lam) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hηt : HasDerivAt η (-lam • (η t - ηq)) t := hη t ht
  have hψ2_nhds : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 2 ψ (η r) :=
    hηt.continuousAt.eventually ((hψ.of_le (m := 2) (by norm_num)).eventually (by norm_num))
  have hev_first : deriv (fun r ↦ bregmanDivergence ψ ηq (η r)) =ᶠ[𝓝 t]
      fun r ↦ -(1 / lam) * hessMetric ψ (η r) (deriv η r) (deriv η r) := by
    filter_upwards [hs, hψ2_nhds] with r hr hrψ
    exact (hasDerivAt_bregmanDivergence_dual_along_flow hrψ (hη r hr) hlam).deriv
  have hη2 : HasDerivAt (deriv η) (-lam • deriv η t) t := by
    have hev_d : deriv η =ᶠ[𝓝 t] fun r ↦ -lam • (η r - ηq) := by
      filter_upwards [hs] with r hr
      exact (hη r hr).deriv
    exact ((hηt.differentiableAt.hasDerivAt.sub_const ηq).const_smul (-lam)).congr_of_eventuallyEq
      hev_d
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) (η t) :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm := ((hd2.hasFDerivAt.comp_hasDerivAt t hηt.differentiableAt.hasDerivAt).clm_apply
    hη2).clm_apply hη2
  change HasDerivAt (fun r ↦ fderiv ℝ (fderiv ℝ ψ) (η r) (deriv η r) (deriv η r)) _ t at hclm
  simp_rw [← hessMetric_def] at hclm
  refine ((hclm.const_mul (-(1 / lam))).congr_of_eventuallyEq hev_first).congr_deriv ?_
  simp only [Function.comp_apply, add_apply, ← hessMetric_def, ← thirdFDeriv_def, map_smul,
    smul_apply, smul_eq_mul, amariChentsovDual_def]
  field_simp [hlam]
  ring

/-- If `ψ` is `C¹` at `ηq` and `η(t) → ηq`, then `D_ψ(ηq ‖ η(t)) → 0`. -/
theorem tendsto_bregmanDivergence_right_of_tendsto
    {ψ : E → ℝ} {ηq : E} {η : ℝ → E}
    (hψ : ContDiffAt ℝ 1 ψ ηq) (hη : Tendsto η atTop (𝓝 ηq)) :
    Tendsto (fun t ↦ bregmanDivergence ψ ηq (η t)) atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun p ↦ bregmanDivergence ψ ηq p) ηq := by
    simp_rw [bregmanDivergence_def]
    have hfd : ContinuousAt (fderiv ℝ ψ) ηq :=
      (hψ.fderiv_right (m := 0) le_rfl).continuousAt
    exact (continuousAt_const.sub hψ.continuousAt).sub
      (hfd.clm_apply (continuousAt_const.sub continuousAt_id))
  simpa [bregmanDivergence_self, Function.comp_def] using hcont.tendsto.comp hη

/-- **Dual `η`-coordinate Theorem 2** (`arXiv:2402.14267v2`, Section 5):
for two dual-coordinate relaxation flows `η₁, η₂` solving `η̇ = -λ (η - η_q)` with `λ > 0`,
equal initial divergence `D_ψ(η_q ‖ η₁(0)) = D_ψ(η_q ‖ η₂(0))`, and `ΔD*(t) → 0` at `+∞`,
strict dual Amari–Chentsov inequality `C*(η̇₂, η̇₂, η̇₂) < C*(η̇₁, η̇₁, η̇₁)` at every equal-speed
time `t > 0` implies `D_ψ(η_q ‖ η₁(t)) < D_ψ(η_q ‖ η₂(t))` for all `t > 0`. -/
theorem asymmetric_relaxation_dual
    {ψ : E → ℝ} {ηq : E} {lam : ℝ} {η₁ η₂ : ℝ → E}
    (hlam : 0 < lam)
    (hψ₁₀ : ContDiffAt ℝ 1 ψ (η₁ 0)) (hψ₂₀ : ContDiffAt ℝ 1 ψ (η₂ 0))
    (hψ₁ : ∀ t > 0, ContDiffAt ℝ 3 ψ (η₁ t)) (hψ₂ : ∀ t > 0, ContDiffAt ℝ 3 ψ (η₂ t))
    (hη₁_cont : ContinuousOn η₁ (Ici 0)) (hη₂_cont : ContinuousOn η₂ (Ici 0))
    (hη₁ : ∀ t > 0, HasDerivAt η₁ (-lam • (η₁ t - ηq)) t)
    (hη₂ : ∀ t > 0, HasDerivAt η₂ (-lam • (η₂ t - ηq)) t)
    (h_init : bregmanDivergence ψ ηq (η₁ 0) = bregmanDivergence ψ ηq (η₂ 0))
    (htend : Tendsto
      (fun t ↦ bregmanDivergence ψ ηq (η₂ t) - bregmanDivergence ψ ηq (η₁ t)) atTop (𝓝 0))
    (hcrit : ∀ t > 0,
      hessMetric ψ (η₂ t) (deriv η₂ t) (deriv η₂ t) =
        hessMetric ψ (η₁ t) (deriv η₁ t) (deriv η₁ t) →
      amariChentsovDual ψ (η₂ t) (deriv η₂ t) (deriv η₂ t) (deriv η₂ t) <
        amariChentsovDual ψ (η₁ t) (deriv η₁ t) (deriv η₁ t) (deriv η₁ t)) :
    ∀ t > 0, bregmanDivergence ψ ηq (η₁ t) < bregmanDivergence ψ ηq (η₂ t) := by
  let f : ℝ → ℝ := fun t ↦ bregmanDivergence ψ ηq (η₂ t) - bregmanDivergence ψ ηq (η₁ t)
  have hcont_one : ∀ (η : ℝ → E), ContDiffAt ℝ 1 ψ (η 0) → (∀ t > 0, ContDiffAt ℝ 3 ψ (η t)) →
      ContinuousOn η (Ici 0) →
      ContinuousOn (fun t ↦ bregmanDivergence ψ ηq (η t)) (Ici 0) := by
    intro η hψ0 hψp hηc t ht
    have hψ1t : ContDiffAt ℝ 1 ψ (η t) := by
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htp
      · exact hψ0
      · exact (hψp t htp).of_le (by norm_num)
    have hfd_c : ContinuousAt (fderiv ℝ ψ) (η t) :=
      (hψ1t.fderiv_right (m := 0) le_rfl).continuousAt
    simp_rw [bregmanDivergence_def]
    exact (continuousWithinAt_const.sub
      (hψ1t.continuousAt.comp_continuousWithinAt (hηc t ht))).sub
      ((hfd_c.comp_continuousWithinAt (hηc t ht)).clm_apply
        (continuousWithinAt_const.sub (hηc t ht)))
  have hcont : ContinuousOn f (Ici 0) :=
    (hcont_one η₂ hψ₂₀ hψ₂ hη₂_cont).sub (hcont_one η₁ hψ₁₀ hψ₁ hη₁_cont)
  have hdiff : DifferentiableOn ℝ f (Ioi 0) := fun t ht ↦ by
    have hd1 := (hasDerivAt_bregmanDivergence_dual_along_flow ((hψ₁ t ht).of_le (by norm_num))
      (hη₁ t ht) hlam.ne').differentiableAt
    have hd2 := (hasDerivAt_bregmanDivergence_dual_along_flow ((hψ₂ t ht).of_le (by norm_num))
      (hη₂ t ht) hlam.ne').differentiableAt
    exact (hd2.sub hd1).differentiableWithinAt
  have hf0 : f 0 = 0 := sub_eq_zero.mpr h_init.symm
  have hpos := pos_of_zero_tendsto_zero_of_crit_strictMax hf0 hcont htend hdiff fun t ht hderiv ↦ by
    have hd1 := hasDerivAt_bregmanDivergence_dual_along_flow ((hψ₁ t ht).of_le (by norm_num))
      (hη₁ t ht) hlam.ne'
    have hd2 := hasDerivAt_bregmanDivergence_dual_along_flow ((hψ₂ t ht).of_le (by norm_num))
      (hη₂ t ht) hlam.ne'
    have hderiv_eq : deriv f t =
        -(1 / lam) * hessMetric ψ (η₂ t) (deriv η₂ t) (deriv η₂ t) -
          -(1 / lam) * hessMetric ψ (η₁ t) (deriv η₁ t) (deriv η₁ t) := (hd2.sub hd1).deriv
    have heq : hessMetric ψ (η₂ t) (deriv η₂ t) (deriv η₂ t) =
        hessMetric ψ (η₁ t) (deriv η₁ t) (deriv η₁ t) := by
      have hmul : (1 / lam) * (hessMetric ψ (η₁ t) (deriv η₁ t) (deriv η₁ t) -
          hessMetric ψ (η₂ t) (deriv η₂ t) (deriv η₂ t)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd h1 (one_div_ne_zero hlam.ne')
      · linarith
    have hev_diff : ∀ (η : ℝ → E), (∀ r > 0, ContDiffAt ℝ 3 ψ (η r)) →
        (∀ r > 0, HasDerivAt η (-lam • (η r - ηq)) r) →
        ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ (fun u ↦ bregmanDivergence ψ ηq (η u)) r := by
      intro η hψp hηp
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact (hasDerivAt_bregmanDivergence_dual_along_flow ((hψp r hr).of_le (by norm_num))
        (hηp r hr) hlam.ne').differentiableAt
    have hev_deriv : deriv f =ᶠ[𝓝 t]
        fun r ↦ deriv (fun u ↦ bregmanDivergence ψ ηq (η₂ u)) r -
          deriv (fun u ↦ bregmanDivergence ψ ηq (η₁ u)) r := by
      filter_upwards [hev_diff η₁ hψ₁ hη₁, hev_diff η₂ hψ₂ hη₂] with r hr₁ hr₂
      exact deriv_sub hr₂ hr₁
    have h2_1 := secondDeriv_bregmanDivergence_dual_along_flow
      (Ioi_mem_nhds ht) (hψ₁ t ht) hη₁ hlam.ne'
    have h2_2 := secondDeriv_bregmanDivergence_dual_along_flow
      (Ioi_mem_nhds ht) (hψ₂ t ht) hη₂ hlam.ne'
    have h2_sub : HasDerivAt (deriv f)
        ((amariChentsovDual ψ (η₂ t) (deriv η₂ t) (deriv η₂ t) (deriv η₂ t) -
          amariChentsovDual ψ (η₁ t) (deriv η₁ t) (deriv η₁ t) (deriv η₁ t)) / lam) t := by
      refine ((h2_2.sub h2_1).congr_of_eventuallyEq hev_deriv).congr_deriv ?_
      rw [heq]
      ring
    exact ⟨_, div_neg_of_neg_of_pos (sub_neg.mpr (hcrit t ht heq)) hlam, h2_sub⟩
  intro t ht
  exact sub_pos.mp (hpos t ht)

section RealOneDim

private lemma fderiv_real_eq (ψ : ℝ → ℝ) :
    fderiv ℝ ψ = fun x : ℝ ↦ deriv ψ x • ContinuousLinearMap.id ℝ ℝ := by
  ext x
  simp [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

private lemma fderiv_second_real_eq (ψ : ℝ → ℝ) :
    fderiv ℝ (fderiv ℝ ψ) =
      fun x : ℝ ↦ deriv (deriv ψ) x •
        (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := by
  let L₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let L₂ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := L₁.smulRight L₁
  ext x
  rw [fderiv_real_eq ψ]
  by_cases hd : DifferentiableAt ℝ (deriv ψ) x
  · have hfd : HasFDerivAt (fun y ↦ deriv ψ y • L₁) (deriv (deriv ψ) x • L₂) x := by
      refine ((hd.hasDerivAt.hasFDerivAt).smul_const L₁).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun z ↦ by
        simp [L₁, L₂, smul_eq_mul]; ring
    rw [hfd.fderiv]
  · have hnd : ¬DifferentiableAt ℝ (fun y ↦ deriv ψ y • L₁) x := by
      intro hda
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp x hda
      have heq : ((ContinuousLinearMap.apply ℝ ℝ 1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ) ∘
          fun y ↦ deriv ψ y • L₁) = deriv ψ := funext fun y ↦ by
        simp [L₁, smul_eq_mul]
      rw [heq] at hcomp
      exact hd hcomp
    rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]
    simp

private lemma fderiv_third_real_eq (ψ : ℝ → ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) =
      fun x : ℝ ↦ deriv (deriv (deriv ψ)) x •
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) := by
  let L₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let L₂ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := L₁.smulRight L₁
  let L₃ : ℝ →L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) := L₁.smulRight L₂
  ext x
  rw [fderiv_second_real_eq ψ]
  by_cases hd : DifferentiableAt ℝ (deriv (deriv ψ)) x
  · have hfd : HasFDerivAt (fun y ↦ deriv (deriv ψ) y • L₂)
        (deriv (deriv (deriv ψ)) x • L₃) x := by
      refine ((hd.hasDerivAt.hasFDerivAt).smul_const L₂).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦
        ContinuousLinearMap.ext fun c ↦ by simp [L₁, L₂, L₃, smul_eq_mul]; ring
    rw [hfd.fderiv]
  · have hnd : ¬DifferentiableAt ℝ (fun y ↦ deriv (deriv ψ) y • L₂) x := by
      intro hda
      have h1 := (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) 1).differentiableAt.comp x hda
      have h2 := (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp x h1
      have heq : ((ContinuousLinearMap.apply ℝ ℝ 1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ) ∘
          (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) 1 :
            (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) →L[ℝ] (ℝ →L[ℝ] ℝ)) ∘
          fun y ↦ deriv (deriv ψ) y • L₂) = deriv (deriv ψ) := funext fun y ↦ by
        simp [L₁, L₂, smul_eq_mul]
      rw [heq] at h2
      exact hd h2
    rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]
    simp

/-- 1D scalar Bregman divergence identity: `D_ψ(p ‖ q) = ψ(p) - ψ(q) - ψ'(q)(p - q)`. -/
theorem bregmanDivergence_real (ψ : ℝ → ℝ) (p q : ℝ) :
    bregmanDivergence ψ p q = ψ p - ψ q - deriv ψ q * (p - q) := by
  rw [bregmanDivergence_def, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- 1D scalar Hessian metric identity: `g_η(u, v) = ψ''(η) u v`. -/
theorem hessMetric_real (ψ : ℝ → ℝ) (η u v : ℝ) :
    hessMetric ψ η u v = deriv (deriv ψ) η * u * v := by
  rw [hessMetric_def, fderiv_second_real_eq]
  simp [smul_eq_mul, mul_assoc]

/-- 1D scalar third Fréchet derivative identity: `D³ψ(η)(u, v, w) = ψ'''(η) u v w`. -/
theorem thirdFDeriv_real (ψ : ℝ → ℝ) (η u v w : ℝ) :
    thirdFDeriv ψ η u v w = deriv (deriv (deriv ψ)) η * u * v * w := by
  rw [thirdFDeriv_def, fderiv_third_real_eq]
  simp [smul_eq_mul, mul_assoc]

/-- 1D scalar dual Amari–Chentsov identity: `C*_η(u, v, w) = -ψ'''(η) u v w`. -/
theorem amariChentsovDual_real (ψ : ℝ → ℝ) (η u v w : ℝ) :
    amariChentsovDual ψ η u v w = -deriv (deriv (deriv ψ)) η * u * v * w := by
  rw [amariChentsovDual_def, thirdFDeriv_real]
  ring

/-- **One-dimensional dual-coordinate Theorem 2** (`arXiv:2402.14267v2`, Eq. `(19)` and
Sections 5–6): specialization of `asymmetric_relaxation_dual` to scalar dual coordinates
`η₁, η₂ : ℝ → ℝ` evolving in an open domain `Ω ⊆ ℝ` where `ψ` is `C³`. -/
theorem asymmetric_relaxation_dual_1d
    {ψ : ℝ → ℝ} {Ω : Set ℝ} {ηq lam : ℝ} {η₁ η₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hη₁_mem : ∀ t ≥ 0, η₁ t ∈ Ω) (hη₂_mem : ∀ t ≥ 0, η₂ t ∈ Ω)
    (hη₁_cont : ContinuousOn η₁ (Ici 0)) (hη₂_cont : ContinuousOn η₂ (Ici 0))
    (hη₁ : ∀ t > 0, HasDerivAt η₁ (-lam * (η₁ t - ηq)) t)
    (hη₂ : ∀ t > 0, HasDerivAt η₂ (-lam * (η₂ t - ηq)) t)
    (h_init : bregmanDivergence ψ ηq (η₁ 0) = bregmanDivergence ψ ηq (η₂ 0))
    (htend : Tendsto
      (fun t ↦ bregmanDivergence ψ ηq (η₂ t) - bregmanDivergence ψ ηq (η₁ t)) atTop (𝓝 0))
    (hcrit : ∀ t > 0,
      deriv (deriv ψ) (η₂ t) * (deriv η₂ t) ^ 2 =
        deriv (deriv ψ) (η₁ t) * (deriv η₁ t) ^ 2 →
      -deriv (deriv (deriv ψ)) (η₂ t) * (deriv η₂ t) ^ 3 <
        -deriv (deriv (deriv ψ)) (η₁ t) * (deriv η₁ t) ^ 3) :
    ∀ t > 0, bregmanDivergence ψ ηq (η₁ t) < bregmanDivergence ψ ηq (η₂ t) := by
  refine asymmetric_relaxation_dual hlam
    ((hψ.contDiffAt (hΩ.mem_nhds (hη₁_mem 0 le_rfl))).of_le (by norm_num))
    ((hψ.contDiffAt (hΩ.mem_nhds (hη₂_mem 0 le_rfl))).of_le (by norm_num))
    (fun t ht ↦ hψ.contDiffAt (hΩ.mem_nhds (hη₁_mem t ht.le)))
    (fun t ht ↦ hψ.contDiffAt (hΩ.mem_nhds (hη₂_mem t ht.le)))
    hη₁_cont hη₂_cont hη₁ hη₂ h_init htend fun t ht heq ↦ ?_
  simp only [hessMetric_real, amariChentsovDual_real] at heq ⊢
  have heq' : deriv (deriv ψ) (η₂ t) * deriv η₂ t ^ 2 =
      deriv (deriv ψ) (η₁ t) * deriv η₁ t ^ 2 := by
    nlinarith [heq]
  have hlt := hcrit t ht heq'
  linarith [show -deriv (deriv (deriv ψ)) (η₂ t) * deriv η₂ t * deriv η₂ t * deriv η₂ t =
      -deriv (deriv (deriv ψ)) (η₂ t) * deriv η₂ t ^ 3 by ring,
    show -deriv (deriv (deriv ψ)) (η₁ t) * deriv η₁ t * deriv η₁ t * deriv η₁ t =
      -deriv (deriv (deriv ψ)) (η₁ t) * deriv η₁ t ^ 3 by ring]

end RealOneDim

end DualCoordinateAsymmetry

section NonstrictErratumCounterexample

/-- **Counterexample showing strict inequality is necessary in Theorem 2**
(`arXiv:2402.14267v2`, Theorem 2 `\label{thm:main}` at `drafta.tex:514`):
for the strictly convex quadratic potential `φ(x) = x² / 2` with `q = 0`, `λ = 1`, and distinct
equidistant trajectories `γ₁(t) = exp(-t)` and `γ₂(t) = -exp(-t)`, we have
`C(γ̇₂, γ̇₂, γ̇₂) ≤ C(γ̇₁, γ̇₁, γ̇₁)` identically (both vanish since `D³φ = 0`), while
`D_φ(γ₁(t) ‖ 0) = D_φ(γ₂(t) ‖ 0)` for all `t ≥ 0`, so `γ₁` does not relax strictly faster than
`γ₂`. -/
theorem thm_main_nonstrict_counterexample :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let gInv : ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun _ α ↦ α 1
    let q : ℝ := 0
    let γ₁ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let γ₂ : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    StrictConvexOn ℝ Set.univ φ ∧
      γ₁ 0 ≠ γ₂ 0 ∧ γ₁ 0 ≠ q ∧ γ₂ 0 ≠ q ∧
      HasHessianGradFlow φ q 1 γ₁ Set.univ ∧
      HasHessianGradFlow φ q 1 γ₂ Set.univ ∧
      bregmanDivergence φ (γ₁ 0) q = bregmanDivergence φ (γ₂ 0) q ∧
      Tendsto (fun t ↦ bregmanDivergence φ (γ₂ t) q - bregmanDivergence φ (γ₁ t) q) atTop (𝓝 0) ∧
      (∀ t : ℝ,
        amariChentsov φ gInv (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) (deriv γ₂ t) ≤
          amariChentsov φ gInv (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) (deriv γ₁ t)) ∧
      (∀ t ≥ 0, bregmanDivergence φ (γ₁ t) q = bregmanDivergence φ (γ₂ t) q) ∧
      ¬ (∀ t > 0, bregmanDivergence φ (γ₁ t) q < bregmanDivergence φ (γ₂ t) q) := by
  dsimp only
  set φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  set gInv : ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun _ α ↦ α 1
  set γ₁ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  set γ₂ : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hstrict : StrictConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hdiff : ((a • x + b • y) ^ 2 / 2) - (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) =
        -(a * b * (x - y) ^ 2) / 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [smul_eq_mul, smul_eq_mul, ha1]
      ring
    have hpos : 0 < a * b * (x - y) ^ 2 / 2 :=
      div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) two_pos
    simp only [smul_eq_mul, φ] at hdiff ⊢
    linarith
  have hdφ : ∀ x : ℝ, HasDerivAt φ x x := fun x ↦ by
    simpa [φ] using (hasDerivAt_pow 2 x).div_const 2
  have hderiv_φ : deriv φ = id := funext fun x ↦ (hdφ x).deriv
  have hd2_φ : ∀ x : ℝ, deriv (deriv φ) x = 1 := fun x ↦ by
    rw [hderiv_φ]
    exact (hasDerivAt_id x).deriv
  have hd3_φ : ∀ x : ℝ, deriv (deriv (deriv φ)) x = 0 := fun x ↦ by
    rw [show deriv (deriv φ) = fun _ ↦ (1 : ℝ) from funext hd2_φ]
    exact deriv_const x 1
  have hγ₁ : ∀ t : ℝ, HasDerivAt γ₁ (-γ₁ t) t := fun t ↦
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by simp [γ₁])
  have hγ₂ : ∀ t : ℝ, HasDerivAt γ₂ (-γ₂ t) t := fun t ↦
    ((hγ₁ t).neg).congr_deriv (by simp [γ₁, γ₂])
  have hflow₁ : HasHessianGradFlow φ 0 1 γ₁ Set.univ :=
    (hasHessianGradFlow_def φ 0 1 γ₁ Set.univ).mpr fun t _ ↦
      ⟨(hγ₁ t).differentiableAt, fun v ↦ by
        rw [hessMetric_real, hd2_φ, (hγ₁ t).deriv, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv,
          (hdφ _).deriv, (hdφ _).deriv]
        simp [smul_eq_mul, mul_comm]⟩
  have hflow₂ : HasHessianGradFlow φ 0 1 γ₂ Set.univ :=
    (hasHessianGradFlow_def φ 0 1 γ₂ Set.univ).mpr fun t _ ↦
      ⟨(hγ₂ t).differentiableAt, fun v ↦ by
        rw [hessMetric_real, hd2_φ, (hγ₂ t).deriv, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv,
          (hdφ _).deriv, (hdφ _).deriv]
        simp [smul_eq_mul, mul_comm]⟩
  have hbreg_eq : ∀ t : ℝ,
      bregmanDivergence φ (γ₁ t) 0 = bregmanDivergence φ (γ₂ t) 0 := fun t ↦ by
    simp only [bregmanDivergence_real, (hdφ 0).deriv, φ, γ₁, γ₂]
    ring
  have hcd : ContDiff ℝ 3 φ := (contDiff_id.pow 2).div_const 2
  have hgInv : ∀ x (α : ℝ →L[ℝ] ℝ) (v : ℝ), hessMetric φ x (gInv x α) v = α v := fun x α v ↦ by
    rw [hessMetric_real, hd2_φ]
    dsimp [gInv]
    simpa [smul_eq_mul, mul_comm] using (α.map_smul v 1).symm
  have hAC_zero : ∀ x u v w : ℝ, amariChentsov φ gInv x u v w = 0 := fun x u v w ↦ by
    rw [amariChentsov_eq_thirdFDeriv hcd.contDiffAt (hgInv x), thirdFDeriv_real, hd3_φ]
    ring
  refine ⟨hstrict, ?_, ?_, ?_, hflow₁, hflow₂, hbreg_eq 0, ?_, ?_, fun t _ ↦ hbreg_eq t, ?_⟩
  · dsimp [γ₁, γ₂]; norm_num
  · dsimp [γ₁]; norm_num
  · dsimp [γ₂]; norm_num
  · have hzero :
        (fun t ↦ bregmanDivergence φ (γ₂ t) 0 - bregmanDivergence φ (γ₁ t) 0) = fun _ ↦ 0 :=
      funext fun t ↦ by rw [hbreg_eq t, sub_self]
    rw [hzero]
    exact tendsto_const_nhds
  · intro t
    rw [hAC_zero, hAC_zero]
  · intro hlt
    exact (hlt 1 one_pos).ne (hbreg_eq 1)

end NonstrictErratumCounterexample

section PrimalCriterionNonVacuity

private lemma hasDerivAt_neg_log_inv_curve (c₀ : ℝ) {t : ℝ}
    (hden : 1 + c₀ * Real.exp (-t) ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (1 + c₀ * Real.exp (-r))⁻¹)
      ((1 + c₀ * Real.exp (-t))⁻¹ - ((1 + c₀ * Real.exp (-t))⁻¹) ^ 2) t := by
  have hexp : HasDerivAt (fun r : ℝ ↦ 1 + c₀ * Real.exp (-r)) (-c₀ * Real.exp (-t)) t := by
    have h1 := ((hasDerivAt_id t).neg.exp).const_mul c₀
    simpa [id_eq] using (hasDerivAt_const t (1 : ℝ)).fun_add h1
  refine (hexp.inv hden).congr_deriv ?_
  field_simp [hden]
  ring

/-- **Joint non-vacuity witness for primal Theorem 2** (`asymmetric_relaxation_criterion`):
on `φ(x) = -log x` with `q = 1`, `λ = 1`, `gInv x α = x ^ 2 * α 1`, and trajectories
`γ₁(t) = (1 - (1/2) e^{-t})⁻¹` (starting from `2`) vs `γ₂(t) = (1 + (x₀⁻¹ - 1) e^{-t})⁻¹`
(starting from equidistant `x₀ ∈ (e⁻², 1)`), `γ₁` and `γ₂` satisfy `HasHessianGradFlow`,
the strict Amari–Chentsov hypothesis `C(γ̇₂) < C(γ̇₁)` holds at every equal-speed time `t > 0`,
and `asymmetric_relaxation_criterion` concludes `D_φ(γ₁(t) ‖ 1) < D_φ(γ₂(t) ‖ 1)`. -/
theorem asymmetric_relaxation_criterion_nonvacuous :
    let φ : ℝ → ℝ := fun x ↦ -Real.log x
    let gInv : ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun x α ↦ x ^ 2 * α 1
    let γ₁ : ℝ → ℝ := fun t ↦ (1 - (1 / 2 : ℝ) * Real.exp (-t))⁻¹
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧
      let γ₂ : ℝ → ℝ := fun t ↦ (1 + (x₀⁻¹ - 1) * Real.exp (-t))⁻¹
      HasHessianGradFlow φ 1 1 γ₁ (Ioi 0) ∧
      HasHessianGradFlow φ 1 1 γ₂ (Ioi 0) ∧
      bregmanDivergence φ (γ₁ 0) 1 = bregmanDivergence φ (γ₂ 0) 1 ∧
      (∀ t > 0,
        hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) =
          hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) →
        amariChentsov φ gInv (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) (deriv γ₂ t) <
          amariChentsov φ gInv (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) (deriv γ₁ t)) ∧
      ∀ t > 0, bregmanDivergence φ (γ₁ t) 1 < bregmanDivergence φ (γ₂ t) 1 := by
  dsimp only
  set φ : ℝ → ℝ := fun x ↦ -Real.log x
  set gInv : ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun x α ↦ x ^ 2 * α 1
  set γ₁ : ℝ → ℝ := fun t ↦ (1 - (1 / 2 : ℝ) * Real.exp (-t))⁻¹
  have hlog2 : 0 < 1 - Real.log 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr hexp1
    linarith
  have h_iv : ∃ x₀ ∈ Icc (Real.exp (-2) : ℝ) 1, -Real.log x₀ + x₀ - 1 = 1 - Real.log 2 := by
    have hexp_le : Real.exp (-2) ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr (by norm_num)
    have hcont : ContinuousOn (fun x : ℝ ↦ -Real.log x + x - 1) (Icc (Real.exp (-2)) 1) :=
      fun x hx ↦ (((Real.continuousAt_log
        (lt_of_lt_of_le (Real.exp_pos _) hx.1).ne').neg).add continuousAt_id).sub
        continuousAt_const |>.continuousWithinAt
    have hlo : 1 - Real.log 2 ≤ -Real.log (Real.exp (-2)) + Real.exp (-2) - 1 := by
      rw [Real.log_exp]; linarith [Real.exp_pos (-2), Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hhi : -Real.log 1 + 1 - 1 ≤ 1 - Real.log 2 := by
      rw [Real.log_one]; linarith
    have hmem : (1 - Real.log 2) ∈ Icc (-Real.log 1 + 1 - 1)
        (-Real.log (Real.exp (-2)) + Real.exp (-2) - 1) := ⟨hhi, hlo⟩
    exact intermediate_value_Icc' hexp_le hcont hmem
  rcases h_iv with ⟨x₀, hx₀_mem, hx₀_eq⟩
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (Real.exp_pos _) hx₀_mem.1
  have hx₀_lt : x₀ < 1 := by
    rcases eq_or_lt_of_le hx₀_mem.2 with rfl | hlt
    · exfalso; rw [Real.log_one] at hx₀_eq; linarith
    · exact hlt
  have hφ1 : ∀ x : ℝ, 0 < x → deriv φ x = -x⁻¹ := fun x hx ↦ by
    have hd := (Real.hasDerivAt_log hx.ne').fun_neg
    simp [φ, hd.deriv]
  have hbreg_eq2 : bregmanDivergence φ ((1 + (x₀⁻¹ - 1) * Real.exp (-0))⁻¹) 1 =
      -Real.log x₀ + x₀ - 1 := by
    rw [neg_zero, Real.exp_zero, mul_one, add_sub_cancel, inv_inv, bregmanDivergence_real,
      hφ1 1 one_pos]
    simp [φ]; ring
  have hbreg_eq1 : bregmanDivergence φ (γ₁ 0) 1 = 1 - Real.log 2 := by
    have hγ₁0 : γ₁ 0 = 2 := by simp [γ₁]; norm_num
    rw [bregmanDivergence_real, hφ1 1 one_pos, hγ₁0]
    simp [φ]; ring
  have hinit_eq : bregmanDivergence φ (γ₁ 0) 1 =
      bregmanDivergence φ ((1 + (x₀⁻¹ - 1) * Real.exp (-0))⁻¹) 1 := by linarith
  set γ₂ : ℝ → ℝ := fun t ↦ (1 + (x₀⁻¹ - 1) * Real.exp (-t))⁻¹
  have hden₂ : ∀ t ≥ 0, 0 < 1 + (x₀⁻¹ - 1) * Real.exp (-t) := fun t _ ↦ by
    linarith [mul_pos (sub_pos.mpr ((one_lt_inv₀ hx₀_pos).mpr hx₀_lt)) (Real.exp_pos (-t))]
  have hden₁ : ∀ t ≥ 0, 0 < 1 - (1 / 2 : ℝ) * Real.exp (-t) := fun t ht ↦ by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hγ₁_pos : ∀ t ≥ 0, 0 < γ₁ t := fun t ht ↦ inv_pos.mpr (hden₁ t ht)
  have hγ₂_pos : ∀ t ≥ 0, 0 < γ₂ t := fun t ht ↦ inv_pos.mpr (hden₂ t ht)
  have hγ₂_lt : ∀ t ≥ 0, γ₂ t < 1 := fun t _ ↦ by
    have : 1 < 1 + (x₀⁻¹ - 1) * Real.exp (-t) := by
      linarith [mul_pos (sub_pos.mpr ((one_lt_inv₀ hx₀_pos).mpr hx₀_lt)) (Real.exp_pos (-t))]
    exact inv_lt_one_of_one_lt₀ this
  have hγ₁_gt : ∀ t ≥ 0, 1 < γ₁ t := fun t ht ↦ by
    have hpos := hden₁ t ht
    have hlt : 1 - (1 / 2 : ℝ) * Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    exact (one_lt_inv₀ hpos).mpr hlt
  have hφ_cd : ∀ x : ℝ, 0 < x → ContDiffAt ℝ 3 φ x := fun x hx ↦
    (Real.contDiffAt_log.mpr hx.ne').neg
  have hφ2 : ∀ x : ℝ, 0 < x → deriv (deriv φ) x = x ^ (-2 : ℤ) := fun x hx ↦ by
    have hev : deriv φ =ᶠ[𝓝 x] fun y : ℝ ↦ -y⁻¹ :=
      (lt_mem_nhds hx).mono fun y hy ↦ hφ1 y hy
    have hd : HasDerivAt (fun y : ℝ ↦ -y⁻¹) (x ^ (-2 : ℤ)) x := by
      refine (hasDerivAt_inv hx.ne').fun_neg.congr_deriv ?_
      rw [zpow_neg, zpow_two, neg_neg, sq]
    rw [hev.deriv_eq, hd.deriv]
  have hφ3 : ∀ x : ℝ, 0 < x → deriv (deriv (deriv φ)) x = -2 * x ^ (-3 : ℤ) := fun x hx ↦ by
    have hev : deriv (deriv φ) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ (-2 : ℤ) :=
      (lt_mem_nhds hx).mono fun y hy ↦ hφ2 y hy
    have hd := hasDerivAt_zpow (-2 : ℤ) x (Or.inl hx.ne')
    rw [hev.deriv_eq, hd.deriv, show (-2 : ℤ) - 1 = (-3 : ℤ) by rfl]
    norm_cast
  have hdγ₁ : ∀ t ≥ 0, HasDerivAt γ₁ (γ₁ t - (γ₁ t) ^ 2) t := fun t ht ↦ by
    have hne : 1 + (-(1 / 2 : ℝ)) * Real.exp (-t) ≠ 0 := by linarith [hden₁ t ht]
    have hd := hasDerivAt_neg_log_inv_curve (-(1 / 2)) hne
    simpa [γ₁, sub_eq_add_neg, neg_mul] using hd
  have hdγ₂ : ∀ t ≥ 0, HasDerivAt γ₂ (γ₂ t - (γ₂ t) ^ 2) t := fun t ht ↦
    hasDerivAt_neg_log_inv_curve (x₀⁻¹ - 1) (hden₂ t ht).ne'
  have hflow₁ : HasHessianGradFlow φ 1 1 γ₁ (Ioi 0) :=
    (hasHessianGradFlow_def φ 1 1 γ₁ (Ioi 0)).mpr fun t ht ↦ by
      have hpos := hγ₁_pos t ht.le
      refine ⟨(hdγ₁ t ht.le).differentiableAt, fun v ↦ ?_⟩
      rw [hessMetric_real, hφ2 _ hpos, (hdγ₁ t ht.le).deriv, fderiv_eq_smul_deriv,
        fderiv_eq_smul_deriv, hφ1 _ hpos, hφ1 1 one_pos]
      simp only [smul_eq_mul, inv_one, zpow_neg, zpow_two]
      field_simp [hpos.ne']; ring
  have hflow₂ : HasHessianGradFlow φ 1 1 γ₂ (Ioi 0) :=
    (hasHessianGradFlow_def φ 1 1 γ₂ (Ioi 0)).mpr fun t ht ↦ by
      have hpos := hγ₂_pos t ht.le
      refine ⟨(hdγ₂ t ht.le).differentiableAt, fun v ↦ ?_⟩
      rw [hessMetric_real, hφ2 _ hpos, (hdγ₂ t ht.le).deriv, fderiv_eq_smul_deriv,
        fderiv_eq_smul_deriv, hφ1 _ hpos, hφ1 1 one_pos]
      simp only [smul_eq_mul, inv_one, zpow_neg, zpow_two]
      field_simp [hpos.ne']; ring
  have hcont₁ : ContinuousOn γ₁ (Ici 0) := fun t ht ↦
    (hdγ₁ t (mem_Ici.mp ht)).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn γ₂ (Ici 0) := fun t ht ↦
    (hdγ₂ t (mem_Ici.mp ht)).continuousAt.continuousWithinAt
  have hd2_1 : ∀ t > 0, HasDerivAt (deriv γ₁) (deriv (deriv γ₁) t) t := fun t ht ↦ by
    have hev : deriv γ₁ =ᶠ[𝓝 t] fun r ↦ γ₁ r - (γ₁ r) ^ 2 :=
      Eventually.mono (Ioi_mem_nhds ht) fun r hr ↦ (hdγ₁ r hr.le).deriv
    have hd := (hdγ₁ t ht.le).sub ((hdγ₁ t ht.le).pow 2)
    have hdc := hd.congr_of_eventuallyEq hev
    simpa only [hdc.deriv] using hdc
  have hd2_2 : ∀ t > 0, HasDerivAt (deriv γ₂) (deriv (deriv γ₂) t) t := fun t ht ↦ by
    have hev : deriv γ₂ =ᶠ[𝓝 t] fun r ↦ γ₂ r - (γ₂ r) ^ 2 :=
      Eventually.mono (Ioi_mem_nhds ht) fun r hr ↦ (hdγ₂ r hr.le).deriv
    have hd := (hdγ₂ t ht.le).sub ((hdγ₂ t ht.le).pow 2)
    have hdc := hd.congr_of_eventuallyEq hev
    simpa only [hdc.deriv] using hdc
  have hgInv₁ : ∀ t > 0, ∀ (α : ℝ →L[ℝ] ℝ) (v : ℝ),
      hessMetric φ (γ₁ t) (gInv (γ₁ t) α) v = α v := fun t ht α v ↦ by
    have hpos := hγ₁_pos t ht.le
    rw [hessMetric_real, hφ2 _ hpos]
    change (γ₁ t) ^ (-2 : ℤ) * ((γ₁ t) ^ 2 * α 1) * v = α v
    rw [show (γ₁ t) ^ (-2 : ℤ) * ((γ₁ t) ^ 2 * α 1) * v = (α 1) * v by
      rw [zpow_neg, zpow_two]; field_simp [hpos.ne']]
    simpa [smul_eq_mul, mul_comm] using (α.map_smul v 1).symm
  have hgInv₂ : ∀ t > 0, ∀ (α : ℝ →L[ℝ] ℝ) (v : ℝ),
      hessMetric φ (γ₂ t) (gInv (γ₂ t) α) v = α v := fun t ht α v ↦ by
    have hpos := hγ₂_pos t ht.le
    rw [hessMetric_real, hφ2 _ hpos]
    change (γ₂ t) ^ (-2 : ℤ) * ((γ₂ t) ^ 2 * α 1) * v = α v
    rw [show (γ₂ t) ^ (-2 : ℤ) * ((γ₂ t) ^ 2 * α 1) * v = (α 1) * v by
      rw [zpow_neg, zpow_two]; field_simp [hpos.ne']]
    simpa [smul_eq_mul, mul_comm] using (α.map_smul v 1).symm
  have htend₁ : Tendsto γ₁ atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 / 2 : ℝ))
    simpa [γ₁] using hexp.inv₀ one_ne_zero
  have htend₂ : Tendsto γ₂ atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ 1 + (x₀⁻¹ - 1) * Real.exp (-t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (x₀⁻¹ - 1))
    simpa [γ₂] using hexp.inv₀ one_ne_zero
  have htend_breg : Tendsto (fun t ↦ bregmanDivergence φ (γ₂ t) 1 - bregmanDivergence φ (γ₁ t) 1)
      atTop (𝓝 0) := by
    have hb : ∀ γ : ℝ → ℝ, Tendsto γ atTop (𝓝 1) →
        Tendsto (fun t ↦ bregmanDivergence φ (γ t) 1) atTop (𝓝 0) := fun γ hγ ↦ by
      have hcont_b : ContinuousAt (fun x ↦ bregmanDivergence φ x 1) 1 := by
        have heq : (fun x ↦ bregmanDivergence φ x 1) = fun x ↦ -Real.log x + x - 1 :=
          funext fun x ↦ by
            rw [bregmanDivergence_real, hφ1 1 one_pos]; simp [φ]; ring
        rw [heq]
        exact (((Real.continuousAt_log one_ne_zero).neg).add continuousAt_id).sub
          continuousAt_const
      simpa [Function.comp_def, bregmanDivergence_self] using hcont_b.tendsto.comp hγ
    simpa using (hb γ₂ htend₂).sub (hb γ₁ htend₁)
  have hcrit : ∀ t > 0,
      hessMetric φ (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) =
        hessMetric φ (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) →
      amariChentsov φ gInv (γ₂ t) (deriv γ₂ t) (deriv γ₂ t) (deriv γ₂ t) <
        amariChentsov φ gInv (γ₁ t) (deriv γ₁ t) (deriv γ₁ t) (deriv γ₁ t) := by
    intro t ht _
    have hp1 := hγ₁_pos t ht.le
    have hp2 := hγ₂_pos t ht.le
    rw [amariChentsov_eq_thirdFDeriv (hφ_cd _ hp2) (hgInv₂ t ht),
      amariChentsov_eq_thirdFDeriv (hφ_cd _ hp1) (hgInv₁ t ht),
      thirdFDeriv_real, thirdFDeriv_real, hφ3 _ hp2, hφ3 _ hp1,
      (hdγ₁ t ht.le).deriv, (hdγ₂ t ht.le).deriv]
    have h_gt1 : 1 < γ₁ t := hγ₁_gt t ht.le
    have h_lt2 : γ₂ t < 1 := hγ₂_lt t ht.le
    have hd1 : γ₁ t - (γ₁ t) ^ 2 < 0 := by nlinarith [h_gt1]
    have hd2 : 0 < γ₂ t - (γ₂ t) ^ 2 := by nlinarith [hp2, h_lt2]
    have hpow1 : (γ₁ t - (γ₁ t) ^ 2) ^ 3 < 0 := by nlinarith [sq_pos_of_neg hd1]
    have hpow2 : 0 < (γ₂ t - (γ₂ t) ^ 2) ^ 3 := pow_pos hd2 3
    have hneg2 : -2 * (γ₂ t) ^ (-3 : ℤ) * (γ₂ t - (γ₂ t) ^ 2) * (γ₂ t - (γ₂ t) ^ 2) *
        (γ₂ t - (γ₂ t) ^ 2) < 0 := by
      have hpos_z : 0 < (γ₂ t) ^ (-3 : ℤ) := zpow_pos hp2 _
      have hneg_pref : -2 * (γ₂ t) ^ (-3 : ℤ) < 0 := by linarith
      rw [show -2 * (γ₂ t) ^ (-3 : ℤ) * (γ₂ t - (γ₂ t) ^ 2) * (γ₂ t - (γ₂ t) ^ 2) *
        (γ₂ t - (γ₂ t) ^ 2) = (-2 * (γ₂ t) ^ (-3 : ℤ)) * (γ₂ t - (γ₂ t) ^ 2) ^ 3 by ring]
      exact mul_neg_of_neg_of_pos hneg_pref hpow2
    have hpos1 : 0 < -2 * (γ₁ t) ^ (-3 : ℤ) * (γ₁ t - (γ₁ t) ^ 2) * (γ₁ t - (γ₁ t) ^ 2) *
        (γ₁ t - (γ₁ t) ^ 2) := by
      have hpos_z : 0 < (γ₁ t) ^ (-3 : ℤ) := zpow_pos hp1 _
      have hneg_pref : -2 * (γ₁ t) ^ (-3 : ℤ) < 0 := by linarith
      rw [show -2 * (γ₁ t) ^ (-3 : ℤ) * (γ₁ t - (γ₁ t) ^ 2) * (γ₁ t - (γ₁ t) ^ 2) *
        (γ₁ t - (γ₁ t) ^ 2) = (-2 * (γ₁ t) ^ (-3 : ℤ)) * (γ₁ t - (γ₁ t) ^ 2) ^ 3 by ring]
      exact mul_pos_of_neg_of_neg hneg_pref hpow1
    exact hneg2.trans hpos1
  exact ⟨x₀, hx₀_pos, hx₀_lt, hflow₁, hflow₂, hinit_eq, hcrit,
    asymmetric_relaxation_criterion one_pos
      (hφ_cd _ (hγ₁_pos 0 le_rfl)).continuousAt (hφ_cd _ (hγ₂_pos 0 le_rfl)).continuousAt
      (fun t ht ↦ hφ_cd _ (hγ₁_pos t ht.le)) (fun t ht ↦ hφ_cd _ (hγ₂_pos t ht.le))
      hcont₁ hcont₂ hflow₁ hflow₂ hd2_1 hd2_2 hgInv₁ hgInv₂ hinit_eq htend_breg hcrit⟩

end PrimalCriterionNonVacuity

end Papers.arxiv_2402_14267
