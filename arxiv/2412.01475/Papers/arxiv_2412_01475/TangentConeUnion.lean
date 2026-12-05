module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.ConeUnion
public import Papers.arxiv_2412_01475.FlippedDiagXRay

import Mathlib.Analysis.Convex.Deriv

/-!
# Parallel-Diagonal $C^1$ Tangency and Cone-Union Convexity

This module formalizes Proposition `\label{prop_cone_union_tangent}` from Section
`\label{sec_cones}` of J. Haddad, *Planar radial mean bodies are convex* (`arXiv:2412.01475`):
when $K \subseteq \mathbb{R}^2$ is a convex polygon with pairwise non-parallel vertex chords and
$x_0 \ne 0$ is parallel to a diagonal $q_{i_b} - q_{i_a}$ (not a side), the radial mean
functional $\|\cdot\|_{R_p K}$ ($p \in (-1, 0)$) is $C^1$ at $x_0$ and convex on an open ball
centered at $x_0$.

The proof combines the parallel-diagonal alternating subdivisions on $K$ and its reflected image
$T(K)$ (`Papers.arxiv_2412_01475.exists_altGenerators_for_parallel_diagonal`) with the
quadratic contact estimate (`Papers.arxiv_2412_01475.exists_quadratic_bound_of_flipped_mid`) to
identify the Fréchet derivatives of the two smooth convex half-plane extensions along the ray
$\mathbb{R}_{> 0} u_0$, yielding $C^1$ regularity on a neighborhood of $u_0$ and monotonicity of
directional derivatives along every line segment in the ball.

## Main declarations

- `Papers.arxiv_2412_01475.prop_cone_union_tangent`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Proposition `\label{prop_cone_union_tangent}`:
  `Papers.arxiv_2412_01475.prop_cone_union_tangent`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Calculus and piecewise $C^1$ convexity helpers -/

section TangentHelpers

/-- Quadratic contact with a differentiable function transfers its Fréchet derivative. -/
private lemma hasFDerivAt_of_quadratic_contact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {L : E →L[ℝ] ℝ} {x₀ : E}
    (hg : HasFDerivAt g L x₀) (hfg0 : f x₀ = g x₀)
    (hquad : ∃ δ > 0, ∃ C ≥ 0, ∀ x ∈ ball x₀ δ, |f x - g x| ≤ C * ‖x - x₀‖ ^ 2) :
    HasFDerivAt f L x₀ := by
  rw [hasFDerivAt_iff_isLittleO] at hg ⊢
  obtain ⟨δ, hδ, C, hC, hbd⟩ := hquad
  have hdiff_o : (fun x ↦ f x - g x) =o[𝓝 x₀] (fun x ↦ x - x₀) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set r : ℝ := min δ (c / (C + 1))
    have hr_pos : 0 < r := lt_min hδ (by positivity)
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with x hx
    have hxδ : x ∈ ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx_le : ‖x - x₀‖ ≤ c / (C + 1) := by
      have h1 : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
      exact (h1.trans_le (min_le_right _ _)).le
    rw [Real.norm_eq_abs]
    calc |f x - g x| ≤ C * ‖x - x₀‖ ^ 2 := hbd x hxδ
      _ = (C * ‖x - x₀‖) * ‖x - x₀‖ := by ring
      _ ≤ ((C + 1) * (c / (C + 1))) * ‖x - x₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul (by linarith) hx_le (norm_nonneg _) (by positivity)
      _ = c * ‖x - x₀‖ := by
          have hC1 : C + 1 ≠ 0 := by linarith
          rw [mul_div_cancel₀ _ hC1]
  have hsum := hg.add hdiff_o
  refine hsum.congr' (.of_forall fun x ↦ ?_) (.of_forall fun _ ↦ rfl)
  dsimp only; rw [hfg0]; ring

/-- Positive $1$-homogeneity transports a Fréchet derivative along the open ray
$\mathbb{R}_{>0} u_0$. -/
private lemma hasFDerivAt_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {u₀ : E} {t : ℝ} (ht : 0 < t)
    (hf : HasFDerivAt f L u₀)
    (hhom : ∀ᶠ y in 𝓝 (t • u₀), f y = t * f (t⁻¹ • y)) :
    HasFDerivAt f L (t • u₀) := by
  let φ : E →L[ℝ] E := t⁻¹ • ContinuousLinearMap.id ℝ E
  have hφ_at : φ (t • u₀) = u₀ := by
    simp [φ, smul_smul, mul_inv_cancel₀ ht.ne']
  have h1 : HasFDerivAt (fun y ↦ f (φ y)) (L.comp φ) (t • u₀) := by
    rw [← hφ_at] at hf
    exact hf.comp (t • u₀) φ.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ t * f (φ y)) (t • L.comp φ) (t • u₀) := h1.const_mul t
  have hL : t • L.comp φ = L := by
    ext v
    simp [φ, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
  rw [hL] at h2
  exact h2.congr_of_eventuallyEq (hhom.mono fun y hy ↦ hy)

/-- Pasting two continuous functions across a hyperplane $\{x \mid \langle x, w \rangle = 0\}$
when they agree on the hyperplane. -/
private lemma continuousOn_if_inner_le_zero {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace Y]
    {U : Set E} {w : E} {F₁ F₂ : E → Y} [DecidablePred fun x : E ↦ ⟪x, w⟫ ≤ 0]
    (hF₁ : ContinuousOn F₁ U) (hF₂ : ContinuousOn F₂ U)
    (hagree : ∀ x ∈ U, ⟪x, w⟫ = 0 → F₁ x = F₂ x) :
    ContinuousOn (fun x ↦ if ⟪x, w⟫ ≤ 0 then F₁ x else F₂ x) U := by
  refine ContinuousOn.if (fun x hx ↦ ?_) (hF₁.mono inter_subset_left) (hF₂.mono inter_subset_left)
  have hcl : IsClosed {y : E | ⟪y, w⟫ ≤ 0} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hle : ⟪x, w⟫ ≤ 0 := by
    have := hx.2.1; rwa [hcl.closure_eq] at this
  have hge : 0 ≤ ⟪x, w⟫ := by
    by_contra hlt; push Not at hlt
    have hsub : {y : E | ⟪y, w⟫ < 0} ⊆ interior {y : E | ⟪y, w⟫ ≤ 0} :=
      interior_maximal (fun _ (hy : ⟪_, w⟫ < 0) ↦ show ⟪_, w⟫ ≤ 0 from hy.le)
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    exact hx.2.2 (hsub hlt)
  exact hagree x hx.1 (le_antisymm hle hge)

/-- A differentiable function on a ball that agrees in value and derivative with two differentiable
convex functions on opposite closed half-planes is convex on the ball. -/
private lemma convexOn_ball_of_piecewise_convex_c1 {u₀ : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg₁_conv : ConvexOn ℝ (ball u₀ δ) g₁) (hg₂_conv : ConvexOn ℝ (ball u₀ δ) g₂)
    (hg₁_diff : ∀ x ∈ ball u₀ δ, DifferentiableAt ℝ g₁ x)
    (hg₂_diff : ∀ x ∈ ball u₀ δ, DifferentiableAt ℝ g₂ x)
    (hf_diff : ∀ x ∈ ball u₀ δ, DifferentiableAt ℝ f x)
    (hf_deriv₁ : ∀ x ∈ ball u₀ δ, ⟪x, rotRight u₀⟫ ≤ 0 → fderiv ℝ f x = fderiv ℝ g₁ x)
    (hf_deriv₂ : ∀ x ∈ ball u₀ δ, 0 ≤ ⟪x, rotRight u₀⟫ → fderiv ℝ f x = fderiv ℝ g₂ x) :
    ConvexOn ℝ (ball u₀ δ) f := by
  refine ⟨convex_ball u₀ δ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball u₀ δ := fun t ht ↦
    convex_ball u₀ δ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x |>.congr_deriv
        (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
      (hasDerivAt_id t).smul_const y
    exact (h1.add h2).congr_deriv (by module)
  let φ : ℝ → ℝ := f ∘ γ
  let φ₁ : ℝ → ℝ := g₁ ∘ γ
  let φ₂ : ℝ → ℝ := g₂ ∘ γ
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ f (γ t) (y - x)) t := fun t ht ↦
    (hf_diff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hφ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₁ (fderiv ℝ g₁ (γ t) (y - x)) t := fun t ht ↦
    (hg₁_diff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hφ₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₂ (fderiv ℝ g₂ (γ t) (y - x)) t := fun t ht ↦
    (hg₂_diff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hconv_comp : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, ConvexOn ℝ (ball u₀ δ) g →
      ConvexOn ℝ (Icc (0 : ℝ) 1) (g ∘ γ) := fun {g} hg ↦ by
    refine ⟨convex_Icc 0 1, fun s hs t ht p q hp hq hpq ↦ ?_⟩
    have hγ_comb : γ (p • s + q • t) = p • γ s + q • γ t := by
      dsimp only [γ, smul_eq_mul]
      rw [show 1 - (p * s + q * t) = p * (1 - s) + q * (1 - t) by linear_combination -hpq]
      module
    change g (γ (p • s + q • t)) ≤ _
    rw [hγ_comb]
    exact hg.2 (hγ_mem s hs) (hγ_mem t ht) hp hq hpq
  have hmono₁ : MonotoneOn (deriv φ₁) (Icc (0 : ℝ) 1) :=
    (hconv_comp hg₁_conv).monotoneOn_deriv fun t ht ↦ (hφ₁_deriv t ht).differentiableAt
  have hmono₂ : MonotoneOn (deriv φ₂) (Icc (0 : ℝ) 1) :=
    (hconv_comp hg₂_conv).monotoneOn_deriv fun t ht ↦ (hφ₂_deriv t ht).differentiableAt
  let ψ : ℝ → ℝ := fun t ↦ ⟪γ t, rotRight u₀⟫
  have hψ_aff : ∀ t : ℝ, ψ t = (1 - t) * ⟪x, rotRight u₀⟫ + t * ⟪y, rotRight u₀⟫ := fun t ↦ by
    simp only [ψ, γ, inner_add_left, real_inner_smul_left]
  have hψ_comb : ∀ α s t : ℝ, ψ ((1 - α) * s + α * t) = (1 - α) * ψ s + α * ψ t :=
    fun α s t ↦ by rw [hψ_aff, hψ_aff, hψ_aff]; ring
  have hd_eq₁ : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≤ 0 → deriv φ t = deriv φ₁ t := fun t ht hψ ↦ by
    rw [(hφ_deriv t ht).deriv, (hφ₁_deriv t ht).deriv, hf_deriv₁ (γ t) (hγ_mem t ht) hψ]
  have hd_eq₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ t → deriv φ t = deriv φ₂ t := fun t ht hψ ↦ by
    rw [(hφ_deriv t ht).deriv, (hφ₂_deriv t ht).deriv, hf_deriv₂ (γ t) (hγ_mem t ht) hψ]
  have hmono_φ : MonotoneOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := by
    intro s₁ hs₁ s₂ hs₂ hle
    have hs₁' : s₁ ∈ Icc (0 : ℝ) 1 := interior_subset hs₁
    have hs₂' : s₂ ∈ Icc (0 : ℝ) 1 := interior_subset hs₂
    by_cases h1 : ψ s₁ ≤ 0
    · by_cases h2 : ψ s₂ ≤ 0
      · rw [hd_eq₁ s₁ hs₁' h1, hd_eq₁ s₂ hs₂' h2]; exact hmono₁ hs₁' hs₂' hle
      · push Not at h2
        have hden_pos : 0 < ψ s₂ - ψ s₁ := by linarith
        set α : ℝ := (-ψ s₁) / (ψ s₂ - ψ s₁)
        set s₀ : ℝ := s₁ + α * (s₂ - s₁)
        have hfrac_nn : 0 ≤ α := div_nonneg (by linarith) hden_pos.le
        have hfrac_le1 : α ≤ 1 := by rw [div_le_one hden_pos]; linarith
        have hs₀_ge : s₁ ≤ s₀ := by
          dsimp only [s₀]; nlinarith [mul_nonneg hfrac_nn (sub_nonneg.mpr hle)]
        have hs₀_le : s₀ ≤ s₂ := by
          dsimp only [s₀]
          have : α * (s₂ - s₁) ≤ 1 * (s₂ - s₁) :=
            mul_le_mul_of_nonneg_right hfrac_le1 (sub_nonneg.mpr hle)
          linarith
        have hs₀' : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₁'.1.trans hs₀_ge, hs₀_le.trans hs₂'.2⟩
        have hψ₀ : ψ s₀ = 0 := by
          have hs₀_comb : s₀ = (1 - α) * s₁ + α * s₂ := by dsimp only [s₀]; ring
          rw [hs₀_comb, hψ_comb]; dsimp only [α]; field_simp [hden_pos.ne']; ring
        calc deriv φ s₁ = deriv φ₁ s₁ := hd_eq₁ s₁ hs₁' h1
          _ ≤ deriv φ₁ s₀ := hmono₁ hs₁' hs₀' hs₀_ge
          _ = deriv φ s₀ := (hd_eq₁ s₀ hs₀' hψ₀.le).symm
          _ = deriv φ₂ s₀ := hd_eq₂ s₀ hs₀' hψ₀.ge
          _ ≤ deriv φ₂ s₂ := hmono₂ hs₀' hs₂' hs₀_le
          _ = deriv φ s₂ := (hd_eq₂ s₂ hs₂' h2.le).symm
    · push Not at h1
      by_cases h2 : 0 ≤ ψ s₂
      · rw [hd_eq₂ s₁ hs₁' h1.le, hd_eq₂ s₂ hs₂' h2]; exact hmono₂ hs₁' hs₂' hle
      · push Not at h2
        have hden_pos : 0 < ψ s₁ - ψ s₂ := by linarith
        set α : ℝ := ψ s₁ / (ψ s₁ - ψ s₂)
        set s₀ : ℝ := s₁ + α * (s₂ - s₁)
        have hfrac_nn : 0 ≤ α := div_nonneg h1.le hden_pos.le
        have hfrac_le1 : α ≤ 1 := by rw [div_le_one hden_pos]; linarith
        have hs₀_ge : s₁ ≤ s₀ := by
          dsimp only [s₀]; nlinarith [mul_nonneg hfrac_nn (sub_nonneg.mpr hle)]
        have hs₀_le : s₀ ≤ s₂ := by
          dsimp only [s₀]
          have : α * (s₂ - s₁) ≤ 1 * (s₂ - s₁) :=
            mul_le_mul_of_nonneg_right hfrac_le1 (sub_nonneg.mpr hle)
          linarith
        have hs₀' : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₁'.1.trans hs₀_ge, hs₀_le.trans hs₂'.2⟩
        have hψ₀ : ψ s₀ = 0 := by
          have hs₀_comb : s₀ = (1 - α) * s₁ + α * s₂ := by dsimp only [s₀]; ring
          rw [hs₀_comb, hψ_comb]; dsimp only [α]; field_simp [hden_pos.ne']; ring
        calc deriv φ s₁ = deriv φ₂ s₁ := hd_eq₂ s₁ hs₁' h1.le
          _ ≤ deriv φ₂ s₀ := hmono₂ hs₁' hs₀' hs₀_ge
          _ = deriv φ s₀ := (hd_eq₂ s₀ hs₀' hψ₀.ge).symm
          _ = deriv φ₁ s₀ := hd_eq₁ s₀ hs₀' hψ₀.le
          _ ≤ deriv φ₁ s₂ := hmono₁ hs₀' hs₂' hs₀_le
          _ = deriv φ s₂ := (hd_eq₁ s₂ hs₂' h2.le).symm
  have hφ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    hmono_φ.convexOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  have hcomb := hφ_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hγb : γ (a * 0 + b * 1) = a • x + b • y := by simp [γ, ha_eq]
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  simpa only [φ, Function.comp_apply, smul_eq_mul, hγb, hγ0, hγ1] using hcomb

end TangentHelpers

/-! ### Parallel-diagonal $C^1$ regularity and local convexity (`prop_cone_union_tangent`) -/

section PropConeUnionTangent

/-- Core parallel-diagonal $C^1$ regularity and local convexity at a unit direction $u_0$ along a
diagonal $q_{i_b} - q_{i_a} = \lambda u_0$ ($\lambda > 0$). -/
private lemma prop_cone_union_tangent_unit {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hchords : HasPairwiseNonParallelChords q)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {i_a i_b : Fin k} (hab : i_a ≠ i_b) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : q i_b - q i_a = lam • u₀)
    (hnot_side : ∀ i : Fin k, ({i_a, i_b} : Finset (Fin k)) ≠ {i, nextFin hpoly.pos_k i}) :
    ContDiffAt ℝ 1 (radialMeanNorm K p) u₀ ∧
    ∃ δ > 0, ConvexOn ℝ (ball u₀ δ) (radialMeanNorm K p) := by
  classical
  have hnop : HasNoOppositeParallelSides K := hchords.hasNoOppositeParallelSides hpoly
  -- Side 1: K itself
  obtain ⟨a₁, m₁, k₁, z₁, hk₁_ge2, hk₁_lt, hk₁_ev, hgen₁, ⟨hk₁_m, hz₁k⟩, hu₀_cone₁, ε₁, hε₁,
      hball₁⟩ :=
    exists_altGenerators_for_parallel_diagonal hpoly hchords hu₀ hab hlam hdiag hnot_side
  obtain ⟨v₁, v₂, hcone₁, hopen₁, hf₁_pos, hconv₁⟩ :=
    exists_openCone_convexOn_altFunF_rpow hgen₁ (hnop.vadd a₁) hp1 hp0
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hquad₁⟩ :=
    exists_quadratic_bound_of_flipped_mid hgen₁ (hnop.vadd a₁) hp1 hp0 hk₁_ge2 hk₁_lt hk₁_ev hu₀
      hu₀_cone₁ hlam hz₁k hε₁ (fun x hx ↦ (hball₁ x hx).2)
  -- Side 2: reflected polygon T '' K
  let S := reflAlong u₀ hu₀
  let T := negReflAlong u₀ hu₀
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := T '' K
  let q₂ : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ T (q i)
  have hpoly₂ : IsPolygonBoundary K₂ q₂ := hpoly.image_linearIsometryEquiv T
  have hchords₂ : HasPairwiseNonParallelChords q₂ := hchords.image_negReflAlong u₀ hu₀
  have hnop₂ : HasNoOppositeParallelSides K₂ := hchords₂.hasNoOppositeParallelSides hpoly₂
  have hdiag₂ : q₂ i_a - q₂ i_b = lam • u₀ := by
    dsimp only [q₂, T]
    rw [← map_sub, ← neg_sub, hdiag, map_neg, map_smul, negReflAlong_self, smul_neg, neg_neg]
  have hnot_side₂ : ∀ i : Fin k, ({i_b, i_a} : Finset (Fin k)) ≠ {i, nextFin hpoly₂.pos_k i} :=
    fun i h ↦ hnot_side i (by rwa [Finset.pair_comm])
  obtain ⟨a₂, m₂, k₂, z₂, hk₂_ge2, hk₂_lt, hk₂_ev, hgen₂, ⟨hk₂_m, hz₂k⟩, hu₀_cone₂, ε₂, hε₂,
      hball₂⟩ :=
    exists_altGenerators_for_parallel_diagonal hpoly₂ hchords₂ hu₀ hab.symm hlam hdiag₂ hnot_side₂
  obtain ⟨w₁, w₂, hcone₂, hopen₂, hf₂_pos, hconv₂⟩ :=
    exists_openCone_convexOn_altFunF_rpow hgen₂ (hnop₂.vadd a₂) hp1 hp0
  obtain ⟨δ₂, hδ₂, C₂, hC₂, hquad₂⟩ :=
    exists_quadratic_bound_of_flipped_mid hgen₂ (hnop₂.vadd a₂) hp1 hp0 hk₂_ge2 hk₂_lt hk₂_ev hu₀
      hu₀_cone₂ hlam hz₂k hε₂ (fun x hx ↦ (hball₂ x hx).2)
  -- Common open ball around u₀
  set W : Set (EuclideanSpace ℝ (Fin 2)) :=
    (ball u₀ (min (min ε₁ δ₁) (1 / 2)) ∩ ball u₀ (min ε₂ δ₂)) ∩
      (openCone v₁ v₂ ∩ S ⁻¹' openCone w₁ w₂)
  have hW_open : IsOpen W :=
    (isOpen_ball.inter isOpen_ball).inter
      ((isOpen_openCone v₁ v₂).inter ((isOpen_openCone w₁ w₂).preimage S.continuous))
  have hu₀_W : u₀ ∈ W :=
    ⟨⟨mem_ball_self (lt_min (lt_min hε₁ hδ₁) (by norm_num)),
      mem_ball_self (lt_min hε₂ hδ₂)⟩,
      ⟨hcone₁ hu₀_cone₁, by
        change S u₀ ∈ openCone w₁ w₂; rw [reflAlong_self]; exact hcone₂ hu₀_cone₂⟩⟩
  obtain ⟨δ, hδ_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open u₀ hu₀_W
  -- Two smooth convex functions g₁ and g₂ on open neighborhoods of ball u₀ δ
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (altFunF (a₁ +ᵥ K) z₁ p x) ^ (-p⁻¹)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (altFunF (a₂ +ᵥ K₂) z₂ p (S x)) ^ (-p⁻¹)
  have hg₁_cd : ContDiffOn ℝ ⊤ g₁ (openCone v₁ v₂) :=
    ((contDiffOn_altFunF (a₁ +ᵥ K) z₁ p).mono hopen₁).rpow_const_of_ne
      fun x hx ↦ (hf₁_pos x hx).ne'
  have hg₂_cd : ContDiffOn ℝ ⊤ g₂ (S ⁻¹' openCone w₁ w₂) := by
    have hcd2 : ContDiffOn ℝ ⊤ (fun y ↦ (altFunF (a₂ +ᵥ K₂) z₂ p y) ^ (-p⁻¹)) (openCone w₁ w₂) :=
      ((contDiffOn_altFunF (a₂ +ᵥ K₂) z₂ p).mono hopen₂).rpow_const_of_ne
        fun y hy ↦ (hf₂_pos y hy).ne'
    exact hcd2.comp S.contDiff.contDiffOn (mapsTo_preimage S _)
  have hg₁_diff : ∀ x ∈ ball u₀ δ, DifferentiableAt ℝ g₁ x := fun x hx ↦
    (hg₁_cd.contDiffAt ((isOpen_openCone v₁ v₂).mem_nhds (hball_W hx).2.1)).differentiableAt
      (by simp)
  have hg₂_diff : ∀ x ∈ ball u₀ δ, DifferentiableAt ℝ g₂ x := fun x hx ↦
    (hg₂_cd.contDiffAt
      (((isOpen_openCone w₁ w₂).preimage S.continuous).mem_nhds (hball_W hx).2.2)).differentiableAt
      (by simp)
  have hg₁_conv : ConvexOn ℝ (ball u₀ δ) g₁ :=
    hconv₁.subset (fun x hx ↦ (hball_W hx).2.1) (convex_ball u₀ δ)
  have hg₂_conv : ConvexOn ℝ (ball u₀ δ) g₂ :=
    (hconv₂.comp_linearMap S.toLinearMap).subset (fun x hx ↦ (hball_W hx).2.2) (convex_ball u₀ δ)
  have hrot_anti : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪u₀, rotRight x⟫ = -⟪x, rotRight u₀⟫ := fun x ↦ by
    have hrl : rotLeft u₀ = -rotRight u₀ := by rw [rotRight_eq_neg_rotLeft, neg_neg]
    rw [real_inner_comm, inner_rotRight_left, hrl, inner_neg_right]
  have hS_dist : ∀ x : EuclideanSpace ℝ (Fin 2), dist (S x) u₀ = dist x u₀ := fun x ↦ by
    rw [dist_eq_norm, dist_eq_norm, show S x - u₀ = S (x - u₀) by rw [map_sub, reflAlong_self],
      S.norm_map]
  have hnorm₂ : ∀ x : EuclideanSpace ℝ (Fin 2),
      radialMeanNorm (a₂ +ᵥ K₂) p (S x) = radialMeanNorm K p x := fun x ↦ by
    rw [radialMeanNorm_vadd, radialMeanNorm_negReflAlong hpoly.isConvexBody hp1]
  -- Agreement of g₁ on {⟪x, R u₀⟫ ≤ 0} and g₂ on {⟪x, R u₀⟫ ≥ 0}
  have hg₁_eq : ∀ x ∈ ball u₀ δ, ⟪x, rotRight u₀⟫ ≤ 0 → radialMeanNorm K p x = g₁ x := by
    intro x hx hle
    have hxW := hball_W hx
    have hx_eps₁ : x ∈ ball u₀ ε₁ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hxW.1.1
    have hx_ne : x ≠ 0 := (openCone_subset_closedConeOutsideOrigin v₁ v₂ hxW.2.1).1
    have hx_cone₁ : x ∈ altCone z₁ := by
      refine ⟨hx_ne, fun j ↦ ?_⟩
      rw [← inner_rotRight_left, real_inner_comm]
      rcases hle.lt_or_eq with hlt | heq
      · exact ((hball₁ x hx_eps₁).1 hlt j).le
      · by_cases hjk : j.1 = k₁
        · have hj_eq : j = ⟨k₁, hk₁_m⟩ := Fin.ext hjk
          rw [hj_eq, hz₁k, real_inner_smul_left, hrot_anti, heq]; norm_num
        · exact ((hball₁ x hx_eps₁).2 j hjk).le
    rw [← radialMeanNorm_vadd K a₁ p x]
    exact radialMeanNorm_eq_altFunF hgen₁ (hnop.vadd a₁) hp1 hp0.ne hx_cone₁
  have hg₂_eq : ∀ x ∈ ball u₀ δ, 0 ≤ ⟪x, rotRight u₀⟫ → radialMeanNorm K p x = g₂ x := by
    intro x hx hge
    have hxW := hball_W hx
    have hSx_eps₂ : S x ∈ ball u₀ ε₂ := by
      rw [mem_ball, hS_dist]
      exact (mem_ball.mp hxW.1.2).trans_le (min_le_left _ _)
    have hSx_ne : S x ≠ 0 := (openCone_subset_closedConeOutsideOrigin w₁ w₂ hxW.2.2).1
    have hSx_cone₂ : S x ∈ altCone z₂ := by
      refine ⟨hSx_ne, fun j ↦ ?_⟩
      rw [← inner_rotRight_left, real_inner_comm]
      have hSx_le : ⟪S x, rotRight u₀⟫ ≤ 0 := by rw [inner_reflAlong_rotRight]; linarith
      rcases hSx_le.lt_or_eq with hlt | heq
      · exact ((hball₂ (S x) hSx_eps₂).1 hlt j).le
      · by_cases hjk : j.1 = k₂
        · have hj_eq : j = ⟨k₂, hk₂_m⟩ := Fin.ext hjk
          rw [hj_eq, hz₂k, real_inner_smul_left, hrot_anti, heq]; norm_num
        · exact ((hball₂ (S x) hSx_eps₂).2 j hjk).le
    rw [← hnorm₂ x]
    exact radialMeanNorm_eq_altFunF hgen₂ (hnop₂.vadd a₂) hp1 hp0.ne hSx_cone₂
  -- Fréchet derivatives at u₀ via quadratic contact on both sides
  have hderiv_u₀_1 : HasFDerivAt (radialMeanNorm K p) (fderiv ℝ g₁ u₀) u₀ := by
    refine hasFDerivAt_of_quadratic_contact (hg₁_diff u₀ (mem_ball_self hδ_pos)).hasFDerivAt
      (hg₁_eq u₀ (mem_ball_self hδ_pos)
        (by rw [real_inner_comm, inner_rotRight_self]))
      ⟨δ, hδ_pos, C₁, hC₁, fun x hx ↦ ?_⟩
    by_cases hle : ⟪x, rotRight u₀⟫ ≤ 0
    · rw [hg₁_eq x hx hle, sub_self, abs_zero]; positivity
    · push Not at hle
      have hx_δ₁ : x ∈ ball u₀ δ₁ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hball_W hx).1.1
      rw [abs_sub_comm, ← radialMeanNorm_vadd K a₁ p x]
      exact hquad₁ x hx_δ₁ hle
  have hderiv_u₀_2 : HasFDerivAt (radialMeanNorm K p) (fderiv ℝ g₂ u₀) u₀ := by
    refine hasFDerivAt_of_quadratic_contact (hg₂_diff u₀ (mem_ball_self hδ_pos)).hasFDerivAt
      (hg₂_eq u₀ (mem_ball_self hδ_pos)
        (by rw [real_inner_comm, inner_rotRight_self]))
      ⟨δ, hδ_pos, C₂, hC₂, fun x hx ↦ ?_⟩
    by_cases hge : 0 ≤ ⟪x, rotRight u₀⟫
    · rw [hg₂_eq x hx hge, sub_self, abs_zero]; positivity
    · push Not at hge
      have hSx_δ₂ : S x ∈ ball u₀ δ₂ := by
        rw [mem_ball, hS_dist]
        exact (mem_ball.mp (hball_W hx).1.2).trans_le (min_le_right _ _)
      have hSx_pos : 0 < ⟪S x, rotRight u₀⟫ := by rw [inner_reflAlong_rotRight]; linarith
      have hbd := hquad₂ (S x) hSx_δ₂ hSx_pos
      have hnorm_eq : ‖S x - u₀‖ = ‖x - u₀‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, hS_dist]
      rw [abs_sub_comm, ← hnorm₂ x, ← hnorm_eq]
      exact hbd
  have hderiv_u₀_eq : fderiv ℝ g₁ u₀ = fderiv ℝ g₂ u₀ := hderiv_u₀_1.unique hderiv_u₀_2
  -- Transport Fréchet derivatives along the boundary ray {x ∈ ball u₀ δ | ⟪x, R u₀⟫ = 0}
  have hbd_deriv : ∀ x ∈ ball u₀ δ, ⟪x, rotRight u₀⟫ = 0 →
      HasFDerivAt (radialMeanNorm K p) (fderiv ℝ g₁ u₀) x ∧
      fderiv ℝ g₁ x = fderiv ℝ g₁ u₀ ∧ fderiv ℝ g₂ x = fderiv ℝ g₁ u₀ := by
    intro x hx h0
    have hx_half : ‖x - u₀‖ < 1 / 2 := by
      simpa [mem_ball, dist_eq_norm] using
        Metric.ball_subset_ball (min_le_right _ _) (hball_W hx).1.1
    have ht_pos : 0 < ⟪x, u₀⟫ := by
      have h1 : |⟪x - u₀, u₀⟫| ≤ ‖x - u₀‖ := by
        calc |⟪x - u₀, u₀⟫| ≤ ‖x - u₀‖ * ‖u₀‖ := abs_real_inner_le_norm _ _
          _ = ‖x - u₀‖ := by rw [hu₀, mul_one]
      have h2 : ⟪x - u₀, u₀⟫ = ⟪x, u₀⟫ - 1 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hu₀, one_pow]
      linarith [(abs_le.mp h1).1]
    set t : ℝ := ⟪x, u₀⟫
    have hx_eq : x = t • u₀ := by
      have hd := planar_ortho_decomp hu₀ x
      rw [h0, zero_smul, add_zero] at hd; exact hd
    have hrad_hom : ∀ᶠ y in 𝓝 (t • u₀),
        radialMeanNorm K p y = t * radialMeanNorm K p (t⁻¹ • y) :=
      .of_forall fun y ↦ by
        rw [← radialMeanNorm_smul_pos K hp0.ne ht_pos (t⁻¹ • y), smul_smul,
          mul_inv_cancel₀ ht_pos.ne', one_smul]
    have hrad_at : HasFDerivAt (radialMeanNorm K p) (fderiv ℝ g₁ u₀) x := by
      rw [hx_eq]; exact hasFDerivAt_smul_pos ht_pos hderiv_u₀_1 hrad_hom
    have hg₁_hom : ∀ᶠ y in 𝓝 (t • u₀), g₁ y = t * g₁ (t⁻¹ • y) := by
      have hx_cone : t • u₀ ∈ openCone v₁ v₂ := hx_eq ▸ (hball_W hx).2.1
      filter_upwards [(isOpen_openCone v₁ v₂).mem_nhds hx_cone] with y hy
      have hy_inv : t⁻¹ • y ∈ openCone v₁ v₂ :=
        smul_mem_openCone_of_pos (inv_pos.mpr ht_pos) hy
      have hy_eq : y = t • (t⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      conv_lhs => rw [hy_eq]
      exact altFunF_rpow_smul_pos (a₁ +ᵥ K) hp0.ne ht_pos (hopen₁ hy_inv) (hf₁_pos _ hy_inv).le
    have hg₁_at : HasFDerivAt g₁ (fderiv ℝ g₁ u₀) x := by
      rw [hx_eq]
      exact hasFDerivAt_smul_pos ht_pos (hg₁_diff u₀ (mem_ball_self hδ_pos)).hasFDerivAt hg₁_hom
    have hg₂_hom : ∀ᶠ y in 𝓝 (t • u₀), g₂ y = t * g₂ (t⁻¹ • y) := by
      have hx_cone : t • u₀ ∈ S ⁻¹' openCone w₁ w₂ := hx_eq ▸ (hball_W hx).2.2
      filter_upwards [((isOpen_openCone w₁ w₂).preimage S.continuous).mem_nhds hx_cone] with y hy
      have hSy_inv : t⁻¹ • S y ∈ openCone w₁ w₂ :=
        smul_mem_openCone_of_pos (inv_pos.mpr ht_pos) hy
      have hSy_eq : S y = t • (t⁻¹ • S y) := by
        rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      dsimp only [g₂]
      rw [map_smul]
      conv_lhs => rw [hSy_eq]
      exact altFunF_rpow_smul_pos (a₂ +ᵥ K₂) hp0.ne ht_pos (hopen₂ hSy_inv)
        (hf₂_pos _ hSy_inv).le
    have hg₂_at : HasFDerivAt g₂ (fderiv ℝ g₂ u₀) x := by
      rw [hx_eq]
      exact hasFDerivAt_smul_pos ht_pos (hg₂_diff u₀ (mem_ball_self hδ_pos)).hasFDerivAt hg₂_hom
    exact ⟨hrad_at, hg₁_at.fderiv, hg₂_at.fderiv.trans hderiv_u₀_eq.symm⟩
  -- Pasted derivative map L on ball u₀ δ
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun x ↦ if ⟪x, rotRight u₀⟫ ≤ 0 then fderiv ℝ g₁ x else fderiv ℝ g₂ x
  have hL_has : ∀ x ∈ ball u₀ δ, HasFDerivAt (radialMeanNorm K p) (L x) x := by
    intro x hx
    rcases lt_trichotomy ⟪x, rotRight u₀⟫ 0 with hlt | heq | hgt
    · have hU : ball u₀ δ ∩ {y : EuclideanSpace ℝ (Fin 2) | ⟪y, rotRight u₀⟫ < 0} ∈ 𝓝 x :=
        (isOpen_ball.inter
          (isOpen_lt (continuous_id.inner continuous_const) continuous_const)).mem_nhds ⟨hx, hlt⟩
      have hev : radialMeanNorm K p =ᶠ[𝓝 x] g₁ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hU, fun y hy ↦ hg₁_eq y hy.1 hy.2.le⟩
      simpa only [L, hlt.le, ↓reduceIte] using
        (hg₁_diff x hx).hasFDerivAt.congr_of_eventuallyEq hev
    · obtain ⟨hrad, hg₁x, -⟩ := hbd_deriv x hx heq
      simpa only [L, heq.le, ↓reduceIte, hg₁x] using hrad
    · have hU : ball u₀ δ ∩ {y : EuclideanSpace ℝ (Fin 2) | 0 < ⟪y, rotRight u₀⟫} ∈ 𝓝 x :=
        (isOpen_ball.inter
          (isOpen_lt continuous_const (continuous_id.inner continuous_const))).mem_nhds ⟨hx, hgt⟩
      have hev : radialMeanNorm K p =ᶠ[𝓝 x] g₂ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hU, fun y hy ↦ hg₂_eq y hy.1 hy.2.le⟩
      simpa only [L, not_le.mpr hgt, ↓reduceIte] using
        (hg₂_diff x hx).hasFDerivAt.congr_of_eventuallyEq hev
  have hL_cont : ContinuousOn L (ball u₀ δ) := by
    have hcont₁ : ContinuousOn (fderiv ℝ g₁) (ball u₀ δ) :=
      (hg₁_cd.continuousOn_fderiv_of_isOpen (isOpen_openCone v₁ v₂) (by simp)).mono
        fun x hx ↦ (hball_W hx).2.1
    have hcont₂ : ContinuousOn (fderiv ℝ g₂) (ball u₀ δ) :=
      (hg₂_cd.continuousOn_fderiv_of_isOpen ((isOpen_openCone w₁ w₂).preimage S.continuous)
        (by simp)).mono fun x hx ↦ (hball_W hx).2.2
    exact continuousOn_if_inner_le_zero hcont₁ hcont₂ fun x hx h0 ↦ by
      obtain ⟨-, h1, h2⟩ := hbd_deriv x hx h0; exact h1.trans h2.symm
  have hcd_u₀ : ContDiffAt ℝ 1 (radialMeanNorm K p) u₀ :=
    contDiffAt_one_iff.mpr ⟨L, ball u₀ δ, Metric.ball_mem_nhds u₀ hδ_pos, hL_cont, hL_has⟩
  have hconv_u₀ : ConvexOn ℝ (ball u₀ δ) (radialMeanNorm K p) := by
    refine convexOn_ball_of_piecewise_convex_c1 hg₁_conv hg₂_conv hg₁_diff hg₂_diff
      (fun x hx ↦ (hL_has x hx).differentiableAt) ?_ ?_
    · intro x hx hle
      rw [(hL_has x hx).fderiv]
      simp only [L, hle, ↓reduceIte]
    · intro x hx hge
      rw [(hL_has x hx).fderiv]
      rcases hge.lt_or_eq with hgt | heq
      · simp only [L, not_le.mpr hgt, ↓reduceIte]
      · obtain ⟨-, h1, h2⟩ := hbd_deriv x hx heq.symm
        simp only [L, heq.symm.le, ↓reduceIte, h1, h2]
  exact ⟨hcd_u₀, δ, hδ_pos, hconv_u₀⟩

/-- **Proposition `prop_cone_union_tangent`**: let $K \subseteq \mathbb{R}^2$ be a convex polygon
with boundary vertices $q \colon \mathrm{Fin}\,k \to \mathbb{R}^2$ having pairwise non-parallel
chords, and let $p \in (-1, 0)$. If $x_0 \ne 0$ is parallel to a diagonal $q_{i_b} - q_{i_a}$
($i_a \ne i_b$, not a boundary side of $K$), then $\|\cdot\|_{R_p K}$ is $C^1$ at $x_0$ and
convex on an open ball centered at $x_0$. -/
theorem prop_cone_union_tangent {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hchords : HasPairwiseNonParallelChords q)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0)
    {i_a i_b : Fin k} (hab : i_a ≠ i_b)
    (hpar : ⟪rotLeft (q i_b - q i_a), x₀⟫ = 0)
    (hnot_side : ∀ i : Fin k, ({i_a, i_b} : Finset (Fin k)) ≠ {i, nextFin hpoly.pos_k i}) :
    ContDiffAt ℝ 1 (radialMeanNorm K p) x₀ ∧
    ∃ ε > 0, ConvexOn ℝ (ball x₀ ε) (radialMeanNorm K p) := by
  set d : EuclideanSpace ℝ (Fin 2) := q i_b - q i_a
  have hd_ne : d ≠ 0 := by
    intro h0
    have hq_eq : q i_b = q i_a := sub_eq_zero.mp h0
    have hk3 : 3 ≤ k := hpoly.three_le
    have hcard : ({i_a, i_b} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    have hlt : ({i_a, i_b} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hja : j ≠ i_a := fun h ↦ hj (by simp [h])
    have hne_pair : ({i_b, i_a} : Finset (Fin k)) ≠ {j, i_a} := fun h ↦ by
      have : j ∈ ({i_b, i_a} : Finset (Fin k)) := h ▸ Finset.mem_insert_self j {i_a}
      rcases Finset.mem_insert.mp this with rfl | h2
      · exact hj (by simp)
      · exact hja (Finset.mem_singleton.mp h2)
    exact hchords hab.symm hja hne_pair (by rw [hq_eq, sub_self, map_zero, inner_zero_left])
  have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  set u₀ : EuclideanSpace ℝ (Fin 2) := ‖d‖⁻¹ • d
  have hu₀ : ‖u₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnd.ne']
  have hd_eq : d = ‖d‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hnd.ne']
  obtain ⟨hcd_u₀, δ, hδ, hconv_u₀⟩ :=
    prop_cone_union_tangent_unit hpoly hchords hp1 hp0 hu₀ hab hnd hd_eq hnot_side
  -- Express x₀ = (sgn * ‖x₀‖) • u₀ with sgn ∈ {1, -1}
  have hx₀_par : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ x₀ = (sgn * ‖x₀‖) • u₀ := by
    have horth : ⟪x₀, rotRight u₀⟫ = 0 := by
      rw [rotRight_eq_neg_rotLeft, inner_neg_right, real_inner_comm,
        show rotLeft u₀ = ‖d‖⁻¹ • rotLeft d by simp [u₀], real_inner_smul_left, hpar, mul_zero,
        neg_zero]
    have hdecomp := planar_ortho_decomp hu₀ x₀
    rw [horth, zero_smul, add_zero] at hdecomp
    have hsq : ⟪x₀, u₀⟫ ^ 2 = ‖x₀‖ ^ 2 := by
      have h1 := congrArg (fun v ↦ ‖v‖ ^ 2) hdecomp
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu₀, one_pow, mul_one] at h1
      exact h1.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hpos]; exact hdecomp⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← hneg]; exact hdecomp⟩
  obtain ⟨sgn, hsgn, hx₀_eq⟩ := hx₀_par
  have hnx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hcd_x₀ : ContDiffAt ℝ 1 (radialMeanNorm K p) x₀ := by
    let ψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (sgn * ‖x₀‖⁻¹) • ContinuousLinearMap.id ℝ _
    have hc : sgn * ‖x₀‖⁻¹ * (sgn * ‖x₀‖) = 1 := by
      have hs : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      calc sgn * ‖x₀‖⁻¹ * (sgn * ‖x₀‖) = (sgn * sgn) * (‖x₀‖⁻¹ * ‖x₀‖) := by ring
        _ = 1 * 1 := by rw [hs, inv_mul_cancel₀ hnx.ne']
        _ = 1 := one_mul 1
    have hψ_x₀ : ψ x₀ = u₀ := by
      simp only [ψ, smul_apply, ContinuousLinearMap.id_apply]
      conv_lhs => arg 2; rw [hx₀_eq]
      rw [smul_smul, hc, one_smul]
    have hfun_eq : radialMeanNorm K p = fun y ↦ ‖x₀‖ * radialMeanNorm K p (ψ y) := by
      ext y
      simp only [ψ, smul_apply, ContinuousLinearMap.id_apply]
      rcases hsgn with rfl | rfl
      · rw [one_mul, radialMeanNorm_smul_pos K hp0.ne (inv_pos.mpr hnx) y,
          mul_inv_cancel_left₀ hnx.ne']
      · rw [neg_one_mul, neg_smul, radialMeanNorm_neg hpoly.isConvexBody hp1,
          radialMeanNorm_smul_pos K hp0.ne (inv_pos.mpr hnx) y, mul_inv_cancel_left₀ hnx.ne']
    rw [hfun_eq]
    have hcomp : ContDiffAt ℝ 1 (fun y ↦ radialMeanNorm K p (ψ y)) x₀ := by
      rw [← hψ_x₀] at hcd_u₀
      exact hcd_u₀.comp x₀ ψ.contDiff.contDiffAt
    exact contDiffAt_const.mul hcomp
  exact ⟨hcd_x₀,
    convexOn_ball_radialMeanNorm_of_unit hpoly.isConvexBody hp1 hp0 hx₀ hsgn hx₀_eq hδ hconv_u₀⟩

end PropConeUnionTangent

end Papers.arxiv_2412_01475
