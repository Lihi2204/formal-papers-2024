module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Kerger, Marco Molinaro, Hongyi
   Jiang, Amitabh Basu, "A Universal Transfer Theorem for Convex Optimization Algorithms Using
   Inexact First-order Oracles", arXiv:2406.00576, https://arxiv.org/abs/2406.00576v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00576.Defs
public import Papers.arxiv_2406_00576.RandomizedSmoothing
import PaperLib.Analysis.Variational.MoreauDecomposition
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Online Smooth-Convex Extensibility and Smooth Transfer (`arXiv:2406.00576v1`)

Online localized ball-smoothing extension of `η`-approximate first-order oracle responses,
Moreau–Baillon–Haddad global smooth Lipschitz convex extension, and the universal black-box
transfer theorem for `α`-smooth `M`-Lipschitz convex optimization over `ℱ¹(M, α, R)` from
Phillip Kerger, Marco Molinaro, Hongyi Jiang, and Amitabh Basu, *A Universal Transfer Theorem for
Convex Optimization Algorithms Using Inexact First-order Oracles* (`arXiv:2406.00576v1`),
formalized under standard Lean axioms.

## Main declarations
- `exists_global_isAlphaSmooth_isMLipschitz_extension`, `smoothExtRadius`, `smoothExtShift`,
  `smoothAlphaPrime`, `smoothExtFt`, `smoothExtPairs`, `smoothExtFilter`,
  `smoothExtFilter_eq_smoothExtPairs`, `smoothExtBarS`, `smoothExtS`, `lemma_smoothFt`.
- `thm_smoothExt_onBall`, `thm_smoothExt_of_approxPairs`, `thm_smoothExt`, `approxToExactSmoothAlg`,
  `thm_smooth_main`, `thm_smooth_main_of_isApproxFirstOrderOracle`, `thm_smooth_main_sInf`,
  `thm_smooth_main_counterexample_univ`, `thm_smooth_main_intended_domain_witness_d2`.

## Source correspondence
- `main.tex`; `smooth_ext_app.tex`.

## Formalization Notes
Boundary hypotheses for `\label{thm:smooth-main}` (`IsClosed X`, `X ⊆ Metric.closedBall 0 R`, and
`QueriesInBall R alg`) are documented in `README.md#formalization-notes` (including
`thm_smooth_main_counterexample_univ`); without `IsClosed X`, `thm_smooth_main_sInf` bounds error
relative to `optVal X F`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric NonsmoothOptimization Optimization Set TauCeti TauCeti.Probability
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2406_00576
local notation "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. Moreau–Baillon–Haddad Global Smooth Lipschitz Convex Extension -/

section GlobalSmoothExtension
variable {d : ℕ}

private lemma affine_comb_eq (c : ℝ) (v x₀ u₁ u₂ : Euc d) {a b : ℝ} (hab : a + b = 1) :
    c + ⟪v, (a • u₁ + b • u₂) - x₀⟫_ℝ = a * (c + ⟪v, u₁ - x₀⟫_ℝ) + b * (c + ⟪v, u₂ - x₀⟫_ℝ) := by
  rw [show (a • u₁ + b • u₂) - x₀ = a • (u₁ - x₀) + b • (u₂ - x₀) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul],
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith [show (a + b) * c = c by rw [hab, one_mul]]

private lemma convexOn_univ_max {g₁ g₂ : Euc d → ℝ} (h₁ : ConvexOn ℝ univ g₁)
    (h₂ : ConvexOn ℝ univ g₂) : ConvexOn ℝ univ (fun x ↦ max (g₁ x) (g₂ x)) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have c₁ := h₁.2 hx hy ha hb hab; have c₂ := h₂.2 hx hy ha hb hab
  simp only [smul_eq_mul] at c₁ c₂ ⊢
  exact max_le (c₁.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    (c₂.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))

private lemma hasGradientAt_affine (c : ℝ) (v x₀ x : Euc d) :
    HasGradientAt (fun z ↦ c + ⟪v, z - x₀⟫_ℝ) v x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have h0 : (fun h : Euc d ↦ (c + ⟪v, x + h - x₀⟫_ℝ) - (c + ⟪v, x - x₀⟫_ℝ) - ⟪v, h⟫_ℝ) = 0 := by
    ext h; rw [show x + h - x₀ = (x - x₀) + h by abel, inner_add_right, Pi.zero_apply]; ring
  exact h0 ▸ Asymptotics.isLittleO_zero _ _

private lemma convex_epigraph_coe_of_convexOn {h : Euc d → ℝ} (hh : ConvexOn ℝ univ h) :
    Convex ℝ {p : Euc d × ℝ | (h p.1 : EReal) ≤ p.2} := by
  intro ⟨u₁, r₁⟩ hp₁ ⟨u₂, r₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := hh.2 (mem_univ u₁) (mem_univ u₂) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc ⊢
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb))

private lemma moreauEnvelope_coe_props {h : Euc d → ℝ} {M' : ℝ} {τ : ℝ≥0}
    (hh_conv : ConvexOn ℝ univ h) (hh_lip : IsMLipschitz M' h) (hτ : 0 < τ) :
    let env := moreauEnvelope (fun u ↦ (h u : EReal)) τ
    ConvexOn ℝ univ env ∧ IsMLipschitz M' env ∧ IsAlphaSmooth (τ : ℝ)⁻¹ env ∧
      (∀ x u : Euc d, env x ≤ h u + ‖x - u‖ ^ 2 / (2 * (τ : ℝ))) ∧
      ∀ x : Euc d, env x = h (proximalMap (fun u ↦ (h u : EReal)) τ x) +
        ‖x - proximalMap (fun u ↦ (h u : EReal)) τ x‖ ^ 2 / (2 * (τ : ℝ)) := by
  let φ (u : Euc d) : EReal := (h u : EReal); have hφ := isProper_coe h
  have hconv := convex_epigraph_coe_of_convexOn hh_conv
  have hlsc := (continuous_coe_real_ereal.comp hh_lip.continuous).lowerSemicontinuous
  have hle (x u : Euc d) : moreauEnvelope φ τ x ≤ h u + ‖x - u‖ ^ 2 / (2 * (τ : ℝ)) := by
    simpa only [EReal.toReal_coe] using
      moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ x (EReal.coe_ne_top (h u))
  have heq (x : Euc d) :
      moreauEnvelope φ τ x = h (proximalMap φ τ x) + ‖x - proximalMap φ τ x‖ ^ 2 / (2 * (τ : ℝ)) :=
    by simpa only [EReal.toReal_coe] using moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
  have hsub (x y : Euc d) : moreauEnvelope φ τ y - moreauEnvelope φ τ x ≤ M' * ‖y - x‖ := by
    let p := proximalMap φ τ x; have hx := heq x; have hy := hle y (p + (y - x))
    have hhlip := (abs_le.mp (isMLipschitz_iff.mp hh_lip (p + (y - x)) p)).2
    rw [congrArg norm (by abel : y - (p + (y - x)) = x - p)] at hy
    rw [add_sub_cancel_left] at hhlip; dsimp only [p] at hy hhlip; linarith
  exact ⟨convexOn_moreauEnvelope hφ hconv hlsc hτ, isMLipschitz_iff.mpr fun x y ↦ abs_le.mpr
    ⟨by have hxy := hsub x y; rw [norm_sub_rev] at hxy; linarith, hsub y x⟩,
    isAlphaSmooth_iff.mpr ⟨differentiable_moreauEnvelope hφ hconv hlsc hτ, fun x y ↦ by
      simpa only [dist_eq_norm, NNReal.coe_inv] using
        (lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hτ).dist_le_mul x y⟩, hle, heq⟩

private lemma baillon_haddad_on_closedBall {S : Euc d → ℝ} {R α' : ℝ} (_hR : 0 < R) (hα' : 0 < α')
    (hS_conv : ConvexOn ℝ univ S) (hS_smooth : IsAlphaSmoothOn (closedBall 0 (4 * R)) α' S)
    {x y : Euc d} (hx : x ∈ closedBall 0 (4 * R / 3)) (hy : y ∈ closedBall 0 (4 * R / 3)) :
    S x + ⟪gradient S x, y - x⟫_ℝ + ‖gradient S y - gradient S x‖ ^ 2 / (2 * α') ≤ S y := by
  obtain ⟨hS_diff, hS_grad⟩ := isAlphaSmoothOn_iff.mp hS_smooth
  have hx4 : x ∈ closedBall 0 (4 * R) := closedBall_subset_closedBall (by linarith) hx
  have hy4 : y ∈ closedBall 0 (4 * R) := closedBall_subset_closedBall (by linarith) hy
  set Δg : Euc d := gradient S y - gradient S x; let z : Euc d := y - (α')⁻¹ • Δg
  have hxy : ‖y - x‖ ≤ 8 * R / 3 := by
    rw [mem_closedBall, dist_zero_right] at hx hy; linarith [norm_sub_le y x]
  have hzy : ‖z - y‖ = (α')⁻¹ * ‖Δg‖ := by
    dsimp only [z]; rw [sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hα'.le)]
  have hz4 : z ∈ closedBall (0 : Euc d) (4 * R) := by
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    have hΔg := (hS_grad y hy4 x hx4).trans (mul_le_mul_of_nonneg_left hxy hα'.le)
    have hzy_le : ‖z - y‖ ≤ 8 * R / 3 := hzy ▸ (mul_le_mul_of_nonneg_left hΔg
      (inv_nonneg.mpr hα'.le)).trans_eq (inv_mul_cancel_left₀ hα'.ne' _)
    have htri := norm_add_le y (z - y); rw [add_sub_cancel] at htri; linarith
  have hcxz := mem_hilbertSubdiff_iff.mp (gradient_mem_hilbertSubdiff hS_conv (hS_diff x hx4)) z
  have hsyz := apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn (convex_closedBall 0 (4 * R))
    hS_smooth hy4 hz4
  rw [show z - x = (y - x) - (α')⁻¹ • Δg by dsimp only [z]; abel, inner_sub_right,
    real_inner_smul_right] at hcxz
  rw [hzy, show z - y = -((α')⁻¹ • Δg) by dsimp only [z]; abel, inner_neg_right,
    real_inner_smul_right] at hsyz
  have hm : (α')⁻¹ * ⟪gradient S y, Δg⟫_ℝ - (α')⁻¹ * ⟪gradient S x, Δg⟫_ℝ = (α')⁻¹ * ‖Δg‖ ^ 2 := by
    rw [← mul_sub, ← inner_sub_left, show gradient S y - gradient S x = Δg from rfl,
      real_inner_self_eq_norm_sq]
  have ha : -((α')⁻¹ * ‖Δg‖ ^ 2) + (α' / 2) * ((α')⁻¹ * ‖Δg‖) ^ 2 = -(‖Δg‖ ^ 2 / (2 * α')) := by
    field_simp [hα'.ne']; ring
  linarith

/-- Any globally convex, globally `M'`-Lipschitz function `S : Euc d → ℝ` (`0 ≤ M'`) that is
`α'`-smooth on `closedBall 0 (4 * R)` (`0 < R`, `0 ≤ α'`) extends to a globally convex, globally
`M'`-Lipschitz, globally `α'`-smooth function agreeing in value and gradient on `closedBall 0 R`. -/
theorem exists_global_isAlphaSmooth_isMLipschitz_extension {S : Euc d → ℝ} {R M' α' : ℝ}
    (hR : 0 < R) (hM' : 0 ≤ M') (hα' : 0 ≤ α') (hS_conv : ConvexOn ℝ univ S)
    (hS_lip : IsMLipschitz M' S) (hS_smooth : IsAlphaSmoothOn (closedBall 0 (4 * R)) α' S) :
    ∃ S_glob : Euc d → ℝ, ConvexOn ℝ univ S_glob ∧ IsMLipschitz M' S_glob ∧
      IsAlphaSmooth α' S_glob ∧ ∀ x ∈ closedBall 0 R, S_glob x = S x ∧
        gradient S_glob x = gradient S x := by
  classical
  suffices ∃ S_glob : Euc d → ℝ, ConvexOn ℝ univ S_glob ∧ IsMLipschitz M' S_glob ∧
      IsAlphaSmooth α' S_glob ∧ ∀ z ∈ closedBall 0 (4 * R / 3), S_glob z = S z by
    obtain ⟨S_glob, hc, hl, hs, hag⟩ := this; refine ⟨S_glob, hc, hl, hs, fun x hx ↦ ?_⟩
    have hxb : x ∈ ball (0 : Euc d) (4 * R / 3) := by
      rw [mem_closedBall] at hx; rw [mem_ball]; linarith
    exact ⟨hag x (ball_subset_closedBall hxb), (eventuallyEq_of_mem (isOpen_ball.mem_nhds hxb)
      fun z hz ↦ hag z (ball_subset_closedBall hz)).gradient_eq⟩
  have hK'_sub : closedBall (0 : Euc d) (4 * R / 3) ⊆ closedBall 0 (4 * R) :=
    closedBall_subset_closedBall (by linarith)
  rcases eq_or_lt_of_le hα' with rfl | hα'_pos
  · obtain ⟨hS_diff, _⟩ := isAlphaSmoothOn_iff.mp hS_smooth
    have h0 : (0 : Euc d) ∈ closedBall 0 (4 * R) := mem_closedBall_self (by positivity)
    set g₀ : Euc d := gradient S 0
    have hg₀_sub := gradient_mem_hilbertSubdiff hS_conv (hS_diff 0 h0)
    have hg₀_norm := norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hS_lip hM' hg₀_sub
    let S_glob (z : Euc d) : ℝ := S 0 + ⟪g₀, z - 0⟫_ℝ; have hg := hasGradientAt_affine (S 0) g₀ 0
    refine ⟨S_glob, ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ (affine_comb_eq (S 0) g₀ 0 x y hab).le⟩,
      isMLipschitz_iff.mpr fun x y ↦ ?_,
      isAlphaSmooth_iff.mpr ⟨fun z ↦ (hg z).differentiableAt, fun x y ↦ ?_⟩, fun z hz ↦ ?_⟩
    · rw [show S_glob x - S_glob y = ⟪g₀, x - y⟫_ℝ by
        dsimp only [S_glob]; rw [add_sub_add_left_eq_sub, ← inner_sub_right, sub_zero, sub_zero]]
      exact (abs_real_inner_le_norm g₀ (x - y)).trans
        (mul_le_mul_of_nonneg_right hg₀_norm (norm_nonneg _))
    · rw [(hg x).gradient, (hg y).gradient, sub_self, norm_zero, zero_mul]
    · dsimp only [S_glob]; linarith [mem_hilbertSubdiff_iff.mp hg₀_sub z,
        apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn (convex_closedBall 0 (4 * R)) hS_smooth
          h0 (hK'_sub hz)]
  · obtain ⟨hS_diff, hS_grad⟩ := isAlphaSmoothOn_iff.mp hS_smooth
    set K' : Set (Euc d) := closedBall 0 (4 * R / 3)
    have hgrad_cont : ContinuousOn (gradient S) K' :=
      (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal α') fun y₁ hy₁ y₂ hy₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal α' hα'_pos.le]
        exact hS_grad y₁ (hK'_sub hy₁) y₂ (hK'_sub hy₂)).continuousOn
    let ℓ (y u : Euc d) : ℝ := (S y + ‖gradient S y‖ ^ 2 / (2 * α')) + ⟪gradient S y, u - y⟫_ℝ
    have hatt (u : Euc d) : ∃ y₀ ∈ K', IsMaxOn (fun y ↦ ℓ y u) K' y₀ :=
      (isCompact_closedBall 0 (4 * R / 3)).exists_isMaxOn ⟨0, mem_closedBall_self (by positivity)⟩
        ((hS_lip.continuous.continuousOn.add ((hgrad_cont.norm.pow 2).div_const (2 * α'))).add
          (hgrad_cont.inner (continuousOn_const.sub continuousOn_id)))
    let yOpt (u : Euc d) : Euc d := (hatt u).choose; let h (u : Euc d) : ℝ := ℓ (yOpt u) u
    have hyOpt (u : Euc d) : yOpt u ∈ K' := (hatt u).choose_spec.1
    have hle_h (u : Euc d) {y : Euc d} (hy : y ∈ K') : ℓ y u ≤ h u :=
      isMaxOn_iff.mp (hatt u).choose_spec.2 y hy
    have hh_conv : ConvexOn ℝ univ h := ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ by
      simp only [h, smul_eq_mul]
      exact (affine_comb_eq _ (gradient S (yOpt (a • u₁ + b • u₂))) _ u₁ u₂ hab).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left (hle_h u₁ (hyOpt _)) ha)
          (mul_le_mul_of_nonneg_left (hle_h u₂ (hyOpt _)) hb))⟩
    have hh_lip : IsMLipschitz M' h := by
      have hsub (u₁ u₂ : Euc d) : h u₁ - h u₂ ≤ M' * ‖u₁ - u₂‖ := by
        have hg_norm := norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hS_lip hM'
          (gradient_mem_hilbertSubdiff hS_conv (hS_diff (yOpt u₁) (hK'_sub (hyOpt u₁))))
        have hdiff : h u₁ - ℓ (yOpt u₁) u₂ = ⟪gradient S (yOpt u₁), u₁ - u₂⟫_ℝ := by
          dsimp only [h, ℓ]
          rw [add_sub_add_left_eq_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
        have hcs := (real_inner_le_norm (gradient S (yOpt u₁)) (u₁ - u₂)).trans
          (mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _))
        linarith [hle_h u₂ (hyOpt u₁)]
      exact isMLipschitz_iff.mpr fun u₁ u₂ ↦ abs_le.mpr
        ⟨by have h21 := hsub u₂ u₁; rw [norm_sub_rev] at h21; linarith, hsub u₁ u₂⟩
    let τ : ℝ≥0 := ⟨(α')⁻¹, inv_nonneg.mpr hα'_pos.le⟩
    have hτ_pos : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr hα'_pos)
    obtain ⟨hc, hl, hs0, hle_all, heq_all⟩ := moreauEnvelope_coe_props hh_conv hh_lip hτ_pos
    let S_glob : Euc d → ℝ := moreauEnvelope (fun u ↦ (h u : EReal)) τ
    refine ⟨S_glob, hc, hl, by rwa [show (τ : ℝ)⁻¹ = α' from inv_inv α'] at hs0,
      fun x hx ↦ le_antisymm ?_ ?_⟩
    · let u₀ : Euc d := x - (α')⁻¹ • gradient S x; let y : Euc d := yOpt u₀
      have hnu₀ : ‖x - u₀‖ = (α')⁻¹ * ‖gradient S x‖ := by
        dsimp only [u₀]; rw [sub_sub_cancel, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hα'_pos.le)]
      have hbh := baillon_haddad_on_closedBall hR hα'_pos hS_conv hS_smooth (hyOpt u₀) hx
      rw [norm_sub_rev (gradient S x) (gradient S y)] at hbh
      have hid : ℓ y u₀ + ‖x - u₀‖ ^ 2 / (2 * (τ : ℝ)) =
          S y + ⟪gradient S y, x - y⟫_ℝ + ‖gradient S y - gradient S x‖ ^ 2 / (2 * α') := by
        change ℓ y u₀ + ‖x - u₀‖ ^ 2 / (2 * (α')⁻¹) = _; dsimp only [ℓ]
        rw [show u₀ - y = (x - y) - (α')⁻¹ • gradient S x by dsimp only [u₀]; abel,
          inner_sub_right, real_inner_smul_right, hnu₀, norm_sub_sq_real]
        field_simp [hα'_pos.ne']; ring
      exact ((hle_all x u₀).trans_eq hid).trans hbh
    · let p : Euc d := proximalMap (fun u ↦ (h u : EReal)) τ x
      let w : Euc d := (p - x) + (α')⁻¹ • gradient S x
      have hw_sq : ℓ x p + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) = S x + (α' / 2) * ‖w‖ ^ 2 := by
        change ℓ x p + ‖x - p‖ ^ 2 / (2 * (α')⁻¹) = S x + (α' / 2) * ‖w‖ ^ 2; dsimp only [ℓ, w]
        rw [norm_sub_rev x p, norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hα'_pos.le), real_inner_comm (p - x)]
        field_simp [hα'_pos.ne']; ring
      linarith [heq_all x, hle_h p hx, show 0 ≤ (α' / 2) * ‖w‖ ^ 2 by positivity]

end GlobalSmoothExtension

/-! ### 2. Online Smooth-Extension Procedure and Protected-Ball Invariants (`lemma_smoothFt`) -/

section SmoothExtProcedure
variable {d T : ℕ}

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- Ball-smoothing radius `r = √(η / α)` used by the online smooth-extension procedure. -/
def smoothExtRadius (η α : ℝ) : ℝ := Real.sqrt (η / α)
theorem smoothExtRadius_def (η α : ℝ) : smoothExtRadius η α = Real.sqrt (η / α) := by rfl
theorem smoothExtRadius_nonneg (η α : ℝ) : 0 ≤ smoothExtRadius η α := Real.sqrt_nonneg _
@[simp] theorem smoothExtRadius_zero_left (α : ℝ) : smoothExtRadius 0 α = 0 :=
  by simp [smoothExtRadius]
theorem sq_smoothExtRadius {η α : ℝ} (hη : 0 ≤ η) (hα : 0 < α) :
    smoothExtRadius η α ^ 2 = η / α := Real.sq_sqrt (div_nonneg hη hα.le)

/-- Cumulative downward shift `s_k = 4 * η * k + α * r ^ 2 * k` at 1-indexed step `k`. -/
def smoothExtShift (η α : ℝ) (k : ℕ) : ℝ := 4 * η * (k : ℝ) + α * smoothExtRadius η α ^ 2 * (k : ℝ)
theorem smoothExtShift_def (η α : ℝ) (k : ℕ) :
    smoothExtShift η α k = 4 * η * (k : ℝ) + α * smoothExtRadius η α ^ 2 * (k : ℝ) := by rfl
@[simp] theorem smoothExtShift_zero_eta (α : ℝ) (k : ℕ) : smoothExtShift 0 α k = 0 :=
  by simp [smoothExtShift]
theorem smoothExtShift_eq_five_mul {η α : ℝ} (hη : 0 ≤ η) (hα : 0 < α) (k : ℕ) :
    smoothExtShift η α k = 5 * η * (k : ℝ) := by
  rw [smoothExtShift_def, sq_smoothExtRadius hη hα, mul_div_cancel₀ η hα.ne']; ring

/-- Effective smoothness constant `α' = α * √d * (4 * √(5 * (T + 1)) + 3)` over `T` steps. -/
def smoothAlphaPrime (d T : ℕ) (α : ℝ) : ℝ :=
  α * Real.sqrt d * (4 * Real.sqrt (5 * ((T : ℝ) + 1)) + 3)
theorem smoothAlphaPrime_def (d T : ℕ) (α : ℝ) :
    smoothAlphaPrime d T α = α * Real.sqrt d * (4 * Real.sqrt (5 * ((T : ℝ) + 1)) + 3) := by rfl
theorem smoothAlphaPrime_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ smoothAlphaPrime d T α := by
  rw [smoothAlphaPrime_def]; positivity
@[simp] theorem smoothAlphaPrime_zero_dim (T : ℕ) (α : ℝ) : smoothAlphaPrime 0 T α = 0 :=
  by simp [smoothAlphaPrime]

private def smoothExtPiece (η α : ℝ) (x₀ : Euc d) (p : FirstOrderPair d) (k : ℕ) (x : Euc d) : ℝ :=
  p.1 + ⟪p.2, x - x₀⟫_ℝ - (smoothExtShift η α k + 2 * η)
private def smoothExtPrefixFt {n : ℕ} (η α : ℝ) (xs : Fin (n + 1) → Euc d)
    (raw : Fin (n + 1) → FirstOrderPair d) (x : Euc d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ smoothExtPiece η α (xs j) (raw j) (j.val + 1) x

/-- Piecewise affine convex minorant `F_t` constructed at step `t` from the `(t.val + 1)`-prefix. -/
def smoothExtFt (η α : ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d) (t : Fin T)
    (x : Euc d) : ℝ :=
  smoothExtPrefixFt η α (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
    (fun j : Fin (t.val + 1) ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩) x
theorem smoothExtFt_def (η α : ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d) (t : Fin T)
    (x : Euc d) : smoothExtFt η α xs raw t x = Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (t.val + 1) ↦ let j' : Fin T := ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩
        (raw j').1 + ⟪(raw j').2, x - xs j'⟫_ℝ - (smoothExtShift η α (j.val + 1) + 2 * η)) := by rfl

private lemma piece_le_smoothExtFt (η α : ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d)
    {t j : Fin T} (hjt : j ≤ t) (x : Euc d) :
    smoothExtPiece η α (xs j) (raw j) (j.val + 1) x ≤ smoothExtFt η α xs raw t x :=
  Finset.le_sup' (f := fun m : Fin (t.val + 1) ↦ smoothExtPiece η α
    (xs ⟨m.val, Nat.lt_of_lt_of_le m.isLt t.isLt⟩) (raw ⟨m.val, Nat.lt_of_lt_of_le m.isLt t.isLt⟩)
    (m.val + 1) x) (Finset.mem_univ ⟨j.val, Nat.lt_succ_of_le hjt⟩)

private lemma smoothExtFt_le_iff {η α c : ℝ} {xs : Fin T → Euc d} {raw : Fin T → FirstOrderPair d}
    {t : Fin T} {x : Euc d} : smoothExtFt η α xs raw t x ≤ c ↔
      ∀ j : Fin T, j ≤ t → smoothExtPiece η α (xs j) (raw j) (j.val + 1) x ≤ c := by
  change Finset.univ.sup' Finset.univ_nonempty _ ≤ c ↔ _; rw [Finset.sup'_le_iff]
  exact ⟨fun h j hjt ↦ h ⟨j.val, Nat.lt_succ_of_le hjt⟩ (Finset.mem_univ _),
    fun h m _ ↦ h ⟨m.val, Nat.lt_of_lt_of_le m.isLt t.isLt⟩ (Nat.le_of_lt_succ m.isLt)⟩

theorem smoothExtFt_zero (η α : ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d)
    (hT : 0 < T) (x : Euc d) : smoothExtFt η α xs raw ⟨0, hT⟩ x =
      (raw ⟨0, hT⟩).1 + ⟪(raw ⟨0, hT⟩).2, x - xs ⟨0, hT⟩⟫_ℝ - (smoothExtShift η α 1 + 2 * η) := by
  refine le_antisymm (smoothExtFt_le_iff.mpr fun j hj ↦ ?_)
    (piece_le_smoothExtFt η α xs raw (t := ⟨0, hT⟩) (j := ⟨0, hT⟩) le_rfl x)
  obtain rfl : j = ⟨0, hT⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj); exact le_rfl

/-- Global convexity of `smoothExtFt η α xs raw t`. -/
theorem convexOn_smoothExtFt (η α : ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d)
    (t : Fin T) : ConvexOn ℝ univ (smoothExtFt η α xs raw t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; refine smoothExtFt_le_iff.mpr fun j hjt ↦ ?_
  have haff := affine_comb_eq ((raw j).1 - (smoothExtShift η α (j.val + 1) + 2 * η)) (raw j).2
    (xs j) x y hab
  have h1 := mul_le_mul_of_nonneg_left (piece_le_smoothExtFt η α xs raw hjt x) ha
  have h2 := mul_le_mul_of_nonneg_left (piece_le_smoothExtFt η α xs raw hjt y) hb
  dsimp only [smoothExtPiece] at h1 h2 ⊢; linarith

/-- Global `M'`-Lipschitz continuity of `smoothExtFt η α xs raw t` when `‖(raw j).2‖ ≤ M'`. -/
theorem isMLipschitz_smoothExtFt {η α M' : ℝ} {xs : Fin T → Euc d} {raw : Fin T → FirstOrderPair d}
    {t : Fin T} (hnorm : ∀ j : Fin T, j ≤ t → ‖(raw j).2‖ ≤ M') :
    IsMLipschitz M' (smoothExtFt η α xs raw t) := by
  have hsub (x y : Euc d) :
      smoothExtFt η α xs raw t x - smoothExtFt η α xs raw t y ≤ M' * ‖x - y‖ := by
    rw [sub_le_iff_le_add']; refine smoothExtFt_le_iff.mpr fun j hjt ↦ ?_
    have hy := piece_le_smoothExtFt η α xs raw hjt y
    have hcs : ⟪(raw j).2, x - xs j⟫_ℝ - ⟪(raw j).2, y - xs j⟫_ℝ ≤ M' * ‖x - y‖ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hnorm j hjt) (norm_nonneg _))
    dsimp only [smoothExtPiece] at hy ⊢; linarith
  exact isMLipschitz_iff.mpr fun x y ↦ abs_le.mpr
    ⟨by have hyx := hsub y x; rw [norm_sub_rev] at hyx; linarith, hsub x y⟩

/-- Causal online filter outputting `((F_t)_r(x_t), gradient (F_t)_r (x_t))`. -/
def smoothExtFilter (d T : ℕ) (η α : ℝ) : OnlineFirstOrderFilter d T := fun t xs raw ↦
  let Fr := ballSmoothedFun (smoothExtRadius η α) (smoothExtPrefixFt η α xs raw)
  (Fr (xs (Fin.last t.val)), gradient Fr (xs (Fin.last t.val)))

/-- Modified first-order pairs `((F_t)_r(x_t), gradient (F_t)_r (x_t))` on `xs` and `raw`. -/
def smoothExtPairs (η α : ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d) (t : Fin T) :
    FirstOrderPair d :=
  let Fr := ballSmoothedFun (smoothExtRadius η α) (smoothExtFt η α xs raw t)
  (Fr (xs t), gradient Fr (xs t))
theorem smoothExtPairs_def (η α : ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d)
    (t : Fin T) : smoothExtPairs η α xs raw t =
      (ballSmoothedFun (smoothExtRadius η α) (smoothExtFt η α xs raw t) (xs t),
        gradient (ballSmoothedFun (smoothExtRadius η α) (smoothExtFt η α xs raw t)) (xs t)) := by
  rfl
@[simp] theorem smoothExtFilter_eq_smoothExtPairs (η α : ℝ) (xs : Fin T → Euc d)
    (raw : Fin T → FirstOrderPair d) (t : Fin T) :
    smoothExtFilter d T η α t (fun j ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
        (fun j ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩) =
      smoothExtPairs η α xs raw t := by rfl

/-- Unsmoothed final envelope `max (F_T(x)) (f(x) - s_{T + 1})` (`f(x) - s_1` when `T = 0`). -/
def smoothExtBarS (η α : ℝ) (f : Euc d → ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d)
    (x : Euc d) : ℝ := if hT : 0 < T then
      max (smoothExtFt η α xs raw ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ x)
        (f x - smoothExtShift η α (T + 1)) else f x - smoothExtShift η α 1
theorem smoothExtBarS_def (η α : ℝ) (f : Euc d → ℝ) (xs : Fin T → Euc d)
    (raw : Fin T → FirstOrderPair d) (x : Euc d) : smoothExtBarS η α f xs raw x =
      if hT : 0 < T then max (smoothExtFt η α xs raw ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ x)
        (f x - smoothExtShift η α (T + 1)) else f x - smoothExtShift η α 1 := by rfl
theorem smoothExtBarS_apply_of_pos (η α : ℝ) (f : Euc d → ℝ) (xs : Fin T → Euc d)
    (raw : Fin T → FirstOrderPair d) (hT : 0 < T) (x : Euc d) : smoothExtBarS η α f xs raw x =
      max (smoothExtFt η α xs raw ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ x)
        (f x - smoothExtShift η α (T + 1)) := by
  rw [smoothExtBarS_def, dite_eq_left_of_eq_true (eq_true hT)]

/-- Final ball-smoothed function `(smoothExtBarS)_r` of the online smooth-extension procedure. -/
def smoothExtS (η α : ℝ) (f : Euc d → ℝ) (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d) :
    Euc d → ℝ := ballSmoothedFun (smoothExtRadius η α) (smoothExtBarS η α f xs raw)
theorem smoothExtS_def (η α : ℝ) (f : Euc d → ℝ) (xs : Fin T → Euc d)
    (raw : Fin T → FirstOrderPair d) : smoothExtS η α f xs raw =
      ballSmoothedFun (smoothExtRadius η α) (smoothExtBarS η α f xs raw) := by rfl

private lemma sqrt_two_mul_smoothExtRadius_le {R η α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hη : η ≤ α * R ^ 2 / 2) : Real.sqrt 2 * smoothExtRadius η α ≤ R := by
  rw [smoothExtRadius_def, ← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq hR.le]
  exact Real.sqrt_le_sqrt (by rw [mul_div_assoc', div_le_iff₀ hα]; linarith)

private lemma exact_smoothExtFt_eventuallyEq_at_zero {f : Euc d → ℝ} {R α : ℝ}
    {xs : Fin T → Euc d} {raw : Fin T → FirstOrderPair d} {t τ : Fin T} (hR : 0 < R)
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : IsAlphaSmooth α f)
    (hraw : ∀ j : Fin T, j ≤ t → IsApproxFirstOrderPair f R 0 (xs j) (raw j)) (hτt : τ ≤ t) :
    smoothExtFt 0 α xs raw t =ᶠ[𝓝 (xs τ)] fun z ↦ f (xs τ) + ⟪gradient f (xs τ), z - xs τ⟫_ℝ := by
  obtain ⟨hf_diff, _⟩ := isAlphaSmooth_iff.mp hf_smooth
  let L (j : Fin T) (z : Euc d) : ℝ := f (xs j) + ⟪gradient f (xs j), z - xs j⟫_ℝ
  have hraw_eq (j : Fin T) (hj : j ≤ t) : (raw j).1 = f (xs j) ∧ (raw j).2 = gradient f (xs j) := by
    obtain ⟨hv, hsub⟩ := isExactFirstOrderPair_iff.mp
      ((isApproxFirstOrderPair_zero_iff hR).mp (hraw j hj))
    exact ⟨hv, eq_gradient_of_mem_hilbertSubdiff (hf_diff (xs j)) hsub⟩
  have hL_le_f (j : Fin T) (z : Euc d) : L j z ≤ f z :=
    mem_hilbertSubdiff_iff.mp (gradient_mem_hilbertSubdiff hf_conv (hf_diff (xs j))) z
  have hall : ∀ᶠ z in 𝓝 (xs τ), ∀ m : Fin (t.val + 1),
      L ⟨m.val, Nat.lt_of_lt_of_le m.isLt t.isLt⟩ z ≤ L τ z := by
    rw [eventually_all]; intro m; set j : Fin T := ⟨m.val, Nat.lt_of_lt_of_le m.isLt t.isLt⟩
    rcases lt_or_eq_of_le (hL_le_f j (xs τ)) with hlt | heq
    · have hc (i : Fin T) : Continuous (L i) :=
        continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
      have hlt' : L j (xs τ) < L τ (xs τ) := by
        dsimp only [L]; simp only [sub_self, inner_zero_right, add_zero]; exact hlt
      exact Filter.mem_of_superset ((isOpen_lt (hc j) (hc τ)).mem_nhds hlt') fun _ hz ↦ hz.le
    · have hsub_τ : gradient f (xs j) ∈ hilbertSubdiff f (xs τ) := mem_hilbertSubdiff_iff.mpr
        fun z ↦ by
          have hz := hL_le_f j z; dsimp only [L] at hz heq
          rw [show z - xs j = (xs τ - xs j) + (z - xs τ) by abel, inner_add_right] at hz; linarith
      have hgrad_eq := eq_gradient_of_mem_hilbertSubdiff (hf_diff (xs τ)) hsub_τ
      refine Eventually.of_forall fun z ↦ ?_; dsimp only [L] at heq ⊢
      rw [← heq, show z - xs j = (xs τ - xs j) + (z - xs τ) by abel, inner_add_right, hgrad_eq]
      linarith
  refine hall.mono fun z hz ↦ le_antisymm (smoothExtFt_le_iff.mpr fun j hjt ↦ ?_) ?_
  · obtain ⟨hv, hg⟩ := hraw_eq j hjt
    simpa only [smoothExtPiece, L, hv, hg, smoothExtShift_zero_eta, mul_zero, add_zero, sub_zero]
      using hz ⟨j.val, Nat.lt_succ_of_le hjt⟩
  · obtain ⟨hv, hg⟩ := hraw_eq τ hτt
    simpa only [smoothExtPiece, hv, hg, smoothExtShift_zero_eta, mul_zero, add_zero, sub_zero]
      using piece_le_smoothExtFt 0 α xs raw hτt z

/-- Structural invariants of `smoothExtFt` for `0 ≤ η ≤ α * R ^ 2 / 2`. -/
theorem lemma_smoothFt {f : Euc d → ℝ} {R α η : ℝ} {xs : Fin T → Euc d}
    {raw : Fin T → FirstOrderPair d} (t : Fin T) (hR : 0 < R) (hα : 0 < α) (hη0 : 0 ≤ η)
    (hη : η ≤ α * R ^ 2 / 2) (hf_conv : ConvexOn ℝ univ f) (hf_smooth : IsAlphaSmooth α f)
    (hxs : ∀ j : Fin T, j ≤ t → xs j ∈ closedBall 0 R)
    (hraw : ∀ j : Fin T, j ≤ t → IsApproxFirstOrderPair f R η (xs j) (raw j)) :
    (∀ x ∈ closedBall 0 (11 * R), smoothExtFt η α xs raw t x ≤ f x) ∧
    (∀ x ∈ closedBall 0 (4 * R), smoothExtFt η α xs raw t x ≤ f x) ∧
    (∀ τ : Fin T, τ ≤ t → ∀ x ∈ closedBall (xs τ) (Real.sqrt 2 * smoothExtRadius η α),
      f x - smoothExtShift η α (t.val + 2) ≤ smoothExtFt η α xs raw t x) ∧
    (∀ τ : Fin T, τ ≤ t → (∀ x ∈ closedBall (xs τ) (Real.sqrt 2 * smoothExtRadius η α),
      smoothExtFt η α xs raw t x = smoothExtFt η α xs raw τ x) ∧ smoothExtPairs η α xs raw τ =
        (ballSmoothedFun (smoothExtRadius η α) (smoothExtFt η α xs raw t) (xs τ),
          gradient (ballSmoothedFun (smoothExtRadius η α) (smoothExtFt η α xs raw t)) (xs τ))) := by
  obtain ⟨hf_diff, _⟩ := isAlphaSmooth_iff.mp hf_smooth
  have hraw_err (j : Fin T) (hj : j ≤ t) :
      |(raw j).1 - f (xs j)| ≤ η ∧ ‖(raw j).2 - gradient f (xs j)‖ ≤ η / (2 * R) := by
    obtain ⟨hv, g, hg, hgn⟩ := isApproxFirstOrderPair_iff.mp (hraw j hj)
    exact ⟨hv, by rwa [eq_gradient_of_mem_hilbertSubdiff (hf_diff (xs j)) hg] at hgn⟩
  have hpiece_up (j : Fin T) (hj : j ≤ t) (x : Euc d) : smoothExtPiece η α (xs j) (raw j)
      (j.val + 1) x ≤ f x + (η / (2 * R)) * ‖x - xs j‖ - (5 * η * (j.val + 1 : ℕ) + η) := by
    obtain ⟨hv, hgn⟩ := hraw_err j hj
    have hinner := (real_inner_le_norm ((raw j).2 - gradient f (xs j)) (x - xs j)).trans
      (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))
    have hconv_j := mem_hilbertSubdiff_iff.mp
      (gradient_mem_hilbertSubdiff hf_conv (hf_diff (xs j))) x
    have hid : ⟪(raw j).2, x - xs j⟫_ℝ =
        ⟪gradient f (xs j), x - xs j⟫_ℝ + ⟪(raw j).2 - gradient f (xs j), x - xs j⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    dsimp only [smoothExtPiece]; rw [smoothExtShift_eq_five_mul hη0 hα]; linarith [(abs_le.mp hv).2]
  have hup11 (x : Euc d) (hx : x ∈ closedBall 0 (11 * R)) : smoothExtFt η α xs raw t x ≤ f x :=
    smoothExtFt_le_iff.mpr fun j hj ↦ by
      have hx_n : ‖x‖ ≤ 11 * R := by simpa [dist_zero_right] using hx
      have hj_n : ‖xs j‖ ≤ R := by simpa [dist_zero_right] using hxs j hj
      have hmul : (η / (2 * R)) * ‖x - xs j‖ ≤ 6 * η :=
        (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x (xs j)] : ‖x - xs j‖ ≤ 12 * R)
          (by positivity)).trans_eq (by field_simp [hR.ne']; ring)
      have hm1 : (1 : ℝ) ≤ (j.val + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      nlinarith [hpiece_up j hj x]
  have hrad_le := sqrt_two_mul_smoothExtRadius_le hR hα hη
  have hpiece_low (τ : Fin T) (hτt : τ ≤ t) (x : Euc d)
      (hx : x ∈ closedBall (xs τ) (Real.sqrt 2 * smoothExtRadius η α)) :
      f x - (5 * η * (τ.val + 1 : ℕ) + (9 / 2) * η) ≤
        smoothExtPiece η α (xs τ) (raw τ) (τ.val + 1) x := by
    obtain ⟨hv, hgn⟩ := hraw_err τ hτt
    have hdr : ‖x - xs τ‖ ≤ Real.sqrt 2 * smoothExtRadius η α := by simpa [dist_eq_norm] using hx
    have hgn' : ‖gradient f (xs τ) - (raw τ).2‖ ≤ η / (2 * R) := by rwa [norm_sub_rev]
    have hinner : ⟪gradient f (xs τ) - (raw τ).2, x - xs τ⟫_ℝ ≤ η / 2 := (real_inner_le_norm _
      _).trans ((mul_le_mul hgn' (hdr.trans hrad_le) (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hR.ne']))
    have hsq : ‖x - xs τ‖ ^ 2 ≤ 2 * (η / α) := (sq_le_sq' (by linarith [norm_nonneg (x - xs τ)])
      hdr).trans_eq (by rw [mul_pow, Real.sq_sqrt zero_le_two, sq_smoothExtRadius hη0 hα])
    have hquad : (α / 2) * ‖x - xs τ‖ ^ 2 ≤ η :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hα.ne'])
    have hsm := apply_le_add_inner_add_half_sq_of_isAlphaSmooth hf_smooth (xs τ) x
    have hid : ⟪gradient f (xs τ), x - xs τ⟫_ℝ =
        ⟪(raw τ).2, x - xs τ⟫_ℝ + ⟪gradient f (xs τ) - (raw τ).2, x - xs τ⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    dsimp only [smoothExtPiece]; rw [smoothExtShift_eq_five_mul hη0 hα]; linarith [(abs_le.mp hv).1]
  have heq_ball (τ : Fin T) (hτt : τ ≤ t) (x : Euc d)
      (hx : x ∈ closedBall (xs τ) (Real.sqrt 2 * smoothExtRadius η α)) :
      smoothExtFt η α xs raw t x = smoothExtFt η α xs raw τ x := by
    refine le_antisymm (smoothExtFt_le_iff.mpr fun j hjt ↦ ?_)
      (smoothExtFt_le_iff.mpr fun j hjτ ↦ piece_le_smoothExtFt η α xs raw (hjτ.trans hτt) x)
    rcases le_or_gt j τ with hjτ | hτj
    · exact piece_le_smoothExtFt η α xs raw hjτ x
    · have hxτ : ‖x - xs τ‖ ≤ Real.sqrt 2 * smoothExtRadius η α := by simpa [dist_eq_norm] using hx
      have hτR : ‖xs τ‖ ≤ R := by simpa [dist_zero_right] using hxs τ hτt
      have hjR : ‖xs j‖ ≤ R := by simpa [dist_zero_right] using hxs j hjt
      have htri :=
        (norm_sub_le (x - xs τ + xs τ) (xs j)).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [sub_add_cancel] at htri; have hxj : ‖x - xs j‖ ≤ 3 * R := by linarith [hxτ.trans hrad_le]
      have hmul : (η / (2 * R)) * ‖x - xs j‖ ≤ (3 / 2) * η :=
        (mul_le_mul_of_nonneg_left hxj (by positivity)).trans_eq (by field_simp [hR.ne'])
      have hm_ge : ((τ.val + 1 : ℕ) : ℝ) + 1 ≤ ((j.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hτj
      nlinarith [hpiece_up j hjt x, hpiece_low τ hτt x hx,
        piece_le_smoothExtFt η α xs raw (le_rfl : τ ≤ τ) x]
  refine ⟨hup11, fun x hx ↦ hup11 x (closedBall_subset_closedBall (by linarith) hx),
    fun τ hτt x hx ↦ ?_, fun τ hτt ↦ ⟨heq_ball τ hτt, ?_⟩⟩
  · have hle_nat : ((τ.val + 1 : ℕ) : ℝ) + 1 ≤ ((t.val + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ hτt)
    rw [smoothExtShift_eq_five_mul hη0 hα]
    nlinarith [hpiece_low τ hτt x hx, piece_le_smoothExtFt η α xs raw hτt x]
  · rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · have hev := (exact_smoothExtFt_eventuallyEq_at_zero hR hf_conv hf_smooth
        (fun j hj ↦ hraw j (hj.trans hτt)) le_rfl).trans
        (exact_smoothExtFt_eventuallyEq_at_zero hR hf_conv hf_smooth hraw hτt).symm
      have hzero_sm (g : Euc d → ℝ) : ballSmoothedFun 0 g = g :=
        funext (ballSmoothedFun_zero_radius g)
      rw [smoothExtPairs_def, smoothExtRadius_zero_left, hzero_sm, hzero_sm]
      exact Prod.ext hev.eq_of_nhds hev.gradient_eq
    · have hr_pos : 0 < smoothExtRadius η α := Real.sqrt_pos.mpr (div_pos hη_pos hα)
      have hr_lt := lt_mul_of_one_lt_left hr_pos one_lt_sqrt_two
      have hag_symm (z : Euc d) (hz : z ∈ closedBall (xs τ) (Real.sqrt 2 * smoothExtRadius η α)) :
          smoothExtFt η α xs raw τ z = smoothExtFt η α xs raw t z := (heq_ball τ hτt z hz).symm
      rw [smoothExtPairs_def]
      exact Prod.ext (ballSmoothedFun_eq_of_eqOn_closedBall hr_pos.le
          (fun z hz ↦ hag_symm z (closedBall_subset_closedBall hr_lt.le hz)))
        (gradient_ballSmoothedFun_eq_of_eqOn_closedBall hr_pos.le hr_lt hag_symm)

end SmoothExtProcedure

/-! ### 3. Online Smooth-Convex Extensibility and Smooth Transfer (`thm_smooth_main`) -/

section SmoothTransferTheorems
variable {d T : ℕ}

private lemma integrable_shift_uniformBallMeasure {g : Euc d → ℝ} (hg : Continuous g)
    (x : Euc d) (r : ℝ) :
    Integrable (fun u ↦ g (x + r • u)) (uniformBallMeasure (0 : Euc d) 1) := by
  have hcont : Continuous (fun u ↦ g (x + r • u)) :=
    hg.comp (continuous_const.add (continuous_id.const_smul r))
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Euc d) 1).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : Euc d) 1] with u hu; exact hC u hu

private lemma smoothing_param_eq_smoothAlphaPrime (d T : ℕ) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    4 * Real.sqrt (α * smoothExtShift η α (T + 1) * d) / smoothExtRadius η α +
      3 * α * Real.sqrt d = smoothAlphaPrime d T α := by
  have hr_pos : 0 < smoothExtRadius η α := Real.sqrt_pos.mpr (div_pos hη hα)
  rw [smoothExtShift_eq_five_mul hη.le hα, smoothAlphaPrime_def,
    show ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 by push_cast; ring,
    show α * (5 * η * ((T : ℝ) + 1)) * (d : ℝ) =
      (α * smoothExtRadius η α) ^ 2 * (5 * ((T : ℝ) + 1)) * (d : ℝ) by
      rw [mul_pow, sq_smoothExtRadius hη.le hα]; field_simp [hα.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp [hr_pos.ne']

private lemma isAlphaSmoothOn_smoothAlphaPrime_of_isAlphaSmooth {f : Euc d → ℝ} {R α : ℝ}
    (hα : 0 < α) (hf_smooth : IsAlphaSmooth α f) :
    IsAlphaSmoothOn (closedBall 0 (4 * R)) (smoothAlphaPrime d T α) f := by
  obtain ⟨hf_diff, _⟩ := isAlphaSmooth_iff.mp hf_smooth
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine isAlphaSmoothOn_iff.mpr ⟨fun x _ ↦ hf_diff x, fun x _ y _ ↦ ?_⟩
    have : Subsingleton (Euc 0) := inferInstance
    rw [Subsingleton.elim (gradient f x) (gradient f y), sub_self, norm_zero,
      smoothAlphaPrime_zero_dim, zero_mul]
  · have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd_pos)
    have hα_le : α ≤ smoothAlphaPrime d T α := by
      rw [smoothAlphaPrime_def]
      refine (le_mul_of_one_le_right hα.le hd1).trans
        (le_mul_of_one_le_right (mul_nonneg hα.le (Real.sqrt_nonneg d)) ?_)
      linarith [Real.sqrt_nonneg (5 * ((T : ℝ) + 1))]
    exact (hf_smooth.mono hα_le).isAlphaSmoothOn _

/-- Closed-ball smooth-convex extensibility of `smoothExtS η α f xs raw` under `1 ≤ T` and
`η ≤ α * R ^ 2 / (5 * T)`. -/
theorem thm_smoothExt_onBall {f : Euc d → ℝ} {R M α η : ℝ} {xs : Fin T → Euc d}
    {raw : Fin T → FirstOrderPair d} (hT : 1 ≤ T) (hR : 0 < R) (hM : 0 ≤ M) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η ≤ α * R ^ 2 / (5 * (T : ℝ))) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : IsMLipschitz M f) (hf_smooth : IsAlphaSmooth α f)
    (hxs : ∀ t : Fin T, xs t ∈ closedBall 0 R)
    (hraw : ∀ t : Fin T, IsApproxFirstOrderPair f R η (xs t) (raw t)) :
    let S := smoothExtS η α f xs raw
    ConvexOn ℝ univ S ∧ IsMLipschitz (M + η / (2 * R)) S ∧
      IsSmoothExtensionOnBall R (M + η / (2 * R)) (smoothAlphaPrime d T α) xs
        (smoothExtPairs η α xs raw) S ∧
      IsAlphaSmoothOn (closedBall 0 (4 * R)) (smoothAlphaPrime d T α) S ∧
      (∀ x ∈ closedBall 0 R, f x - 5 * η * ((T : ℝ) + 1) ≤ S x ∧ S x ≤ f x + η / 2) ∧
      (∀ x ∈ closedBall 0 R, |S x - f x| ≤ 5 * η * ((T : ℝ) + 2)) := by
  dsimp only; have hT_pos : 0 < T := hT; have hT_real : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hη_five : 5 * η * (T : ℝ) ≤ α * R ^ 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (T : ℝ))).mp hη]
  have hη_half : η ≤ α * R ^ 2 / 2 := by nlinarith
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT_pos zero_lt_one⟩
  let M' : ℝ := M + η / (2 * R); have hM' : 0 ≤ M' := by dsimp only [M']; positivity
  have hnorm_raw (j : Fin T) (_ : j ≤ tLast) : ‖(raw j).2‖ ≤ M' := by
    obtain ⟨_, g, hg, hgn⟩ := isApproxFirstOrderPair_iff.mp (hraw j)
    have hgM := norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hf_lip hM hg
    calc ‖(raw j).2‖ = ‖g + ((raw j).2 - g)‖ := by rw [add_sub_cancel]
      _ ≤ M + η / (2 * R) := (norm_add_le _ _).trans (add_le_add hgM hgn)
  let barS := smoothExtBarS η α f xs raw
  have hbarS_eq : barS = fun x ↦
      max (smoothExtFt η α xs raw tLast x) (f x - smoothExtShift η α (T + 1)) :=
    funext (smoothExtBarS_apply_of_pos η α f xs raw hT_pos)
  have hbarS_conv : ConvexOn ℝ univ barS := by
    rw [hbarS_eq]; refine convexOn_univ_max (convexOn_smoothExtFt η α xs raw tLast)
      ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hc := hf_conv.2 hx hy ha hb hab; simp only [smul_eq_mul] at hc ⊢
    linarith [show (a + b) * smoothExtShift η α (T + 1) = smoothExtShift η α (T + 1) by
      rw [hab, one_mul]]
  have hbarS_lip : IsMLipschitz M' barS := by
    rw [hbarS_eq]; exact (isMLipschitz_smoothExtFt hnorm_raw).max
      ((hf_lip.mono (le_add_of_nonneg_right (by positivity))).sub_const
        (smoothExtShift η α (T + 1)))
  have hS_conv := ConvexOn.ballSmoothedFun_univ hbarS_lip.continuous hbarS_conv
    (smoothExtRadius η α)
  have hS_lip := hbarS_lip.ballSmoothedFun hM' (smoothExtRadius η α)
  obtain ⟨hFt_up11, -, hFt_low, hFt_prot⟩ := lemma_smoothFt tLast hR hα hη0 hη_half hf_conv
    hf_smooth (fun j _ ↦ hxs j) (fun j _ ↦ hraw j)
  have htLast_shift : tLast.val + 2 = T + 1 := by dsimp only [tLast]; omega
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · have hFt_le_all (x : Euc d) : smoothExtFt 0 α xs raw tLast x ≤ f x :=
      smoothExtFt_le_iff.mpr fun j _ ↦ by
        obtain ⟨hv, hsub⟩ := isExactFirstOrderPair_iff.mp
          ((isApproxFirstOrderPair_zero_iff hR).mp (hraw j))
        simpa only [smoothExtPiece, hv, smoothExtShift_zero_eta, mul_zero, add_zero, sub_zero] using
          mem_hilbertSubdiff_iff.mp hsub x
    have hS_eq_f : smoothExtS 0 α f xs raw = f := by
      ext x; rw [smoothExtS_def, smoothExtRadius_zero_left, ballSmoothedFun_zero_radius]
      change barS x = f x; rw [hbarS_eq]; dsimp only
      rw [smoothExtShift_zero_eta, sub_zero]; exact max_eq_right (hFt_le_all x)
    have hS_smooth4 : IsAlphaSmoothOn (closedBall 0 (4 * R))
        (smoothAlphaPrime d T α) (smoothExtS 0 α f xs raw) :=
      hS_eq_f.symm ▸ isAlphaSmoothOn_smoothAlphaPrime_of_isAlphaSmooth hα hf_smooth
    refine ⟨hS_conv, hS_lip, isSmoothExtensionOnBall_iff.mpr
      ⟨hS_conv.subset (subset_univ _) (convex_closedBall 0 R), hS_lip.isMLipschitzOn _,
        hS_smooth4.mono_set (closedBall_subset_closedBall (by linarith)), fun t ↦ ?_⟩,
      hS_smooth4, fun x _ ↦ by rw [hS_eq_f]; simp, fun x _ ↦ by rw [hS_eq_f]; simp⟩
    have hev := exact_smoothExtFt_eventuallyEq_at_zero hR hf_conv hf_smooth
      (fun j _ ↦ hraw j) (le_rfl : t ≤ t)
    have hzero_sm : ballSmoothedFun 0 (smoothExtFt 0 α xs raw t) = smoothExtFt 0 α xs raw t :=
      funext (ballSmoothedFun_zero_radius _)
    have hg_aff := (hasGradientAt_affine (f (xs t)) (gradient f (xs t)) (xs t) (xs t)).gradient
    rw [hS_eq_f, smoothExtPairs_def, smoothExtRadius_zero_left, hzero_sm]
    exact ⟨(hev.eq_of_nhds.trans (by simp)).symm, (hev.gradient_eq.trans hg_aff).symm⟩
  · set r : ℝ := smoothExtRadius η α; have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hη_pos hα)
    have hr_le_R : r ≤ R := by
      nlinarith [one_lt_sqrt_two.le, sqrt_two_mul_smoothExtRadius_le hR hα hη_half]
    set ε : ℝ := smoothExtShift η α (T + 1)
    have hε_eq : ε = 5 * η * ((T : ℝ) + 1) := by
      dsimp only [ε]; rw [smoothExtShift_eq_five_mul hη0 hα]; push_cast; ring
    have hε_nonneg : 0 ≤ ε := by rw [hε_eq]; positivity
    have hε_le : ε ≤ 2 * α * R ^ 2 := by rw [hε_eq]; nlinarith
    have hsqrt_ε : 2 * Real.sqrt (ε / α) ≤ 3 * R := by
      have hdiv : ε / α ≤ 2 * R ^ 2 := (div_le_iff₀ hα).mpr (by linarith)
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * R)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hbarS_11 (z : Euc d) (hz : z ∈ closedBall 0 (11 * R)) : f z - ε ≤ barS z ∧ barS z ≤ f z :=
      by rw [hbarS_eq]; exact ⟨le_max_right _ _, max_le (hFt_up11 z hz) (by linarith)⟩
    obtain ⟨hsmooth_raw, hlow_4R, -⟩ := lemma_smoothing_general (d := d) (h := barS) (f := f)
      (R_target := 4 * R) (R_grad := 5 * R) (R_outer := 11 * R)
      (by positivity) hα hε_nonneg hr_pos (by linarith) (by linarith) (by linarith)
      (hbarS_conv.subset (subset_univ _) (convex_closedBall 0 (11 * R)))
      (hf_conv.subset (subset_univ _) (convex_closedBall 0 (11 * R))) (hf_smooth.isAlphaSmoothOn _)
      (fun z hz ↦ abs_le.mpr ⟨by linarith [(hbarS_11 z hz).1], by linarith [(hbarS_11 z hz).2]⟩)
    have hS_smooth4 : IsAlphaSmoothOn (closedBall 0 (4 * R))
        (smoothAlphaPrime d T α) (smoothExtS η α f xs raw) := by
      rw [smoothExtS_def]; rwa [smoothing_param_eq_smoothAlphaPrime d T hα hη_pos] at hsmooth_raw
    have hsand (x : Euc d) (hx : x ∈ closedBall 0 R) :
        f x - 5 * η * ((T : ℝ) + 1) ≤ smoothExtS η α f xs raw x ∧
          smoothExtS η α f xs raw x ≤ f x + η / 2 := by
      have hl := hlow_4R x (closedBall_subset_closedBall (by linarith) hx)
      rw [hε_eq] at hl; refine ⟨hl, ?_⟩
      let gHigh (z : Euc d) : ℝ := ⟪gradient f x, z⟫_ℝ + (f x + η / 2 - ⟪gradient f x, x⟫_ℝ)
      have hhigh_eq : ballSmoothedFun r gHigh x = f x + η / 2 := by
        simpa [gHigh] using ballSmoothedFun_affine r (gradient f x)
          (f x + η / 2 - ⟪gradient f x, x⟫_ℝ) x
      have hgHigh_cont : Continuous gHigh :=
        (continuous_const.inner continuous_id).add continuous_const
      have hae : ∀ᵐ u ∂uniformBallMeasure (0 : Euc d) 1, barS (x + r • u) ≤ gHigh (x + r • u) := by
        filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : Euc d) 1] with u hu
        have hu1 : ‖u‖ ≤ 1 := by simpa using hu
        have hru : ‖r • u‖ ≤ r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          exact (mul_le_mul_of_nonneg_left hu1 hr_pos.le).trans_eq (mul_one r)
        have hxR : ‖x‖ ≤ R := by simpa [dist_zero_right] using hx
        have hz11 : x + r • u ∈ closedBall (0 : Euc d) (11 * R) := by
          rw [mem_closedBall, dist_zero_right]; linarith [norm_add_le x (r • u), hru.trans hr_le_R]
        have hf_ub := apply_le_add_inner_add_half_sq_of_isAlphaSmooth hf_smooth x (x + r • u)
        rw [add_sub_cancel_left] at hf_ub
        have hsq : ‖r • u‖ ^ 2 ≤ η / α :=
          (sq_le_sq' (by linarith [norm_nonneg (r • u)]) hru).trans_eq (sq_smoothExtRadius hη0 hα)
        have hquad : (α / 2) * ‖r • u‖ ^ 2 ≤ η / 2 :=
          (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hα.ne'])
        dsimp only [gHigh]; rw [inner_add_right]; linarith [(hbarS_11 (x + r • u) hz11).2]
      rw [smoothExtS_def]; change ballSmoothedFun r barS x ≤ f x + η / 2
      rw [← hhigh_eq, ballSmoothedFun_def, ballSmoothedFun_def]
      exact integral_mono_ae (integrable_shift_uniformBallMeasure hbarS_lip.continuous x r)
        (integrable_shift_uniformBallMeasure hgHigh_cont x r) hae
    refine ⟨hS_conv, hS_lip, isSmoothExtensionOnBall_iff.mpr
      ⟨hS_conv.subset (subset_univ _) (convex_closedBall 0 R), hS_lip.isMLipschitzOn _,
        hS_smooth4.mono_set (closedBall_subset_closedBall (by linarith)), fun t ↦ ?_⟩,
      hS_smooth4, hsand, fun x hx ↦ ?_⟩
    · have ht_le : t ≤ tLast := Nat.le_sub_one_of_lt t.isLt
      have hr_lt : r < Real.sqrt 2 * r := lt_mul_of_one_lt_left hr_pos one_lt_sqrt_two
      have hbar_ag (z : Euc d) (hz : z ∈ closedBall (xs t) (Real.sqrt 2 * r)) :
          barS z = smoothExtFt η α xs raw tLast z := by
        rw [hbarS_eq]; have hlow_z := hFt_low t ht_le z hz; rw [htLast_shift] at hlow_z
        exact max_eq_left hlow_z
      have hpair_eq := (hFt_prot t ht_le).2
      exact ⟨(ballSmoothedFun_eq_of_eqOn_closedBall hr_pos.le
          (fun z hz ↦ hbar_ag z (closedBall_subset_closedBall hr_lt.le hz))).trans
          (congrArg Prod.fst hpair_eq).symm,
        (gradient_ballSmoothedFun_eq_of_eqOn_closedBall hr_pos.le hr_lt hbar_ag).trans
          (congrArg Prod.snd hpair_eq).symm⟩
    · obtain ⟨h1, h2⟩ := hsand x hx; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global online smooth-convex extensibility from raw `η`-approximate pairs (`1 ≤ T`,
`η ≤ α * R ^ 2 / (5 * T)`). -/
theorem thm_smoothExt_of_approxPairs {f : Euc d → ℝ} {R M α η : ℝ} {xs : Fin T → Euc d}
    {raw : Fin T → FirstOrderPair d} (hT : 1 ≤ T) (hR : 0 < R) (hM : 0 ≤ M) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η ≤ α * R ^ 2 / (5 * (T : ℝ))) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : IsMLipschitz M f) (hf_smooth : IsAlphaSmooth α f)
    (hxs : ∀ t : Fin T, xs t ∈ closedBall 0 R)
    (hraw : ∀ t : Fin T, IsApproxFirstOrderPair f R η (xs t) (raw t)) :
    let pairs := smoothExtPairs η α xs raw
    (∀ s t : Fin T, xs s = xs t → pairs s = pairs t) ∧ ∃ S_glob : Euc d → ℝ,
      IsSmoothExtension (M + η / (2 * R)) (smoothAlphaPrime d T α) xs pairs S_glob ∧
      (∀ x ∈ closedBall 0 R, f x - 5 * η * ((T : ℝ) + 1) ≤ S_glob x ∧ S_glob x ≤ f x + η / 2) ∧
      (∀ x ∈ closedBall 0 R, |S_glob x - f x| ≤ 5 * η * ((T : ℝ) + 2)) := by
  obtain ⟨hS_conv, hS_lip, hS_ext_ball, hS_smooth4, hsand, hunif⟩ :=
    thm_smoothExt_onBall hT hR hM hα hη0 hη hf_conv hf_lip hf_smooth hxs hraw
  obtain ⟨-, -, -, hS_ext⟩ := isSmoothExtensionOnBall_iff.mp hS_ext_ball
  obtain ⟨S_glob, hglob_conv, hglob_lip, hglob_smooth, hglob_ag⟩ :=
    exists_global_isAlphaSmooth_isMLipschitz_extension hR (by positivity)
      (smoothAlphaPrime_nonneg hα.le) hS_conv hS_lip hS_smooth4
  have hext_glob (t : Fin T) : S_glob (xs t) = (smoothExtPairs η α xs raw t).1 ∧
      gradient S_glob (xs t) = (smoothExtPairs η α xs raw t).2 := by
    obtain ⟨hv, hg⟩ := hglob_ag (xs t) (hxs t); exact ⟨hv.trans (hS_ext t).1, hg.trans (hS_ext t).2⟩
  exact ⟨fun s t hst ↦ Prod.ext
      ((hext_glob s).1.symm.trans ((congrArg S_glob hst).trans (hext_glob t).1))
      ((hext_glob s).2.symm.trans ((congrArg (gradient S_glob) hst).trans (hext_glob t).2)),
    S_glob, isSmoothExtension_iff.mpr ⟨hglob_conv, hglob_lip, hglob_smooth, hext_glob⟩,
    fun x hx ↦ by rw [(hglob_ag x hx).1]; exact hsand x hx,
    fun x hx ↦ by rw [(hglob_ag x hx).1]; exact hunif x hx⟩

/-- Online first-order smooth-convex extensibility for an `η`-approximate first-order oracle on
`closedBall 0 R` (`1 ≤ T`, `η ≤ α * R ^ 2 / (5 * T)`). -/
theorem thm_smoothExt {f : Euc d → ℝ} {R M α η : ℝ} {xs : Fin T → Euc d}
    {oracle : Euc d → FirstOrderPair d} (hT : 1 ≤ T) (hR : 0 < R) (hM : 0 ≤ M) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η ≤ α * R ^ 2 / (5 * (T : ℝ))) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : IsMLipschitz M f) (hf_smooth : IsAlphaSmooth α f)
    (hxs : ∀ t : Fin T, xs t ∈ closedBall 0 R)
    (horacle : IsApproxFirstOrderOracleOn (closedBall 0 R) f R η oracle) :
    let pairs := smoothExtPairs η α xs (fun t ↦ oracle (xs t))
    (∀ s t : Fin T, xs s = xs t → pairs s = pairs t) ∧ ∃ S_glob : Euc d → ℝ,
      IsSmoothExtension (M + η / (2 * R)) (smoothAlphaPrime d T α) xs pairs S_glob ∧
      (∀ x ∈ closedBall 0 R, f x - 5 * η * ((T : ℝ) + 1) ≤ S_glob x ∧ S_glob x ≤ f x + η / 2) ∧
      (∀ x ∈ closedBall 0 R, |S_glob x - f x| ≤ 5 * η * ((T : ℝ) + 2)) :=
  thm_smoothExt_of_approxPairs hT hR hM hα hη0 hη hf_conv hf_lip hf_smooth hxs
    (fun t ↦ isApproxFirstOrderOracleOn_iff.mp horacle (xs t) (hxs t))

/-- Black-box Approximate-to-Exact optimization wrapper via `smoothExtFilter d T η α`. -/
def approxToExactSmoothAlg (η α : ℝ) (alg : FirstOrderAlg d T) : FirstOrderAlg d T :=
  alg.wrapOnline (smoothExtFilter d T η α)
theorem approxToExactSmoothAlg_def (η α : ℝ) (alg : FirstOrderAlg d T) :
    approxToExactSmoothAlg η α alg = alg.wrapOnline (smoothExtFilter d T η α) := by rfl

private lemma wrappedPairs_approxToExactSmoothAlg_eq (η α : ℝ) (alg : FirstOrderAlg d T)
    (oracle : Euc d → FirstOrderPair d) : alg.wrappedPairs (smoothExtFilter d T η α) oracle =
      smoothExtPairs η α ((approxToExactSmoothAlg η α alg).queriesWithOracle oracle)
        (fun j ↦ oracle ((approxToExactSmoothAlg η α alg).queriesWithOracle oracle j)) :=
  funext (alg.wrappedPairs_apply (smoothExtFilter d T η α) oracle)

/-- Infimum-based smooth transfer theorem on arbitrary nonempty `X ⊆ closedBall 0 R`. -/
theorem thm_smooth_main_sInf {X : Set (Euc d)} {f : Euc d → ℝ} {M α R η err : ℝ}
    {alg : FirstOrderAlg d T} {oracle : Euc d → FirstOrderPair d} (hX_ne : X.Nonempty)
    (hX_sub : X ⊆ closedBall 0 R) (hT : 1 ≤ T) (hR : 0 < R) (hM : 0 ≤ M) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η ≤ α * R ^ 2 / (5 * (T : ℝ))) (hq : QueriesInBall R alg)
    (halg : ∀ F, ConvexOn ℝ univ F → IsMLipschitz (M + η / (2 * R)) F →
      IsAlphaSmooth (smoothAlphaPrime d T α) F → BddBelow (F '' X) →
        ∀ exactOracle, IsExactFirstOrderOracle F exactOracle →
          alg.runWithOracle exactOracle ∈ X ∧ F (alg.runWithOracle exactOracle) ≤ optVal X F + err)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : IsMLipschitz M f) (hf_smooth : IsAlphaSmooth α f)
    (horacle : IsApproxFirstOrderOracleOn (closedBall 0 R) f R η oracle) :
    let xBar := (approxToExactSmoothAlg η α alg).runWithOracle oracle
    xBar ∈ X ∧ f xBar ≤ optVal X f + err + 5 * η * ((T : ℝ) + 2) := by
  have hxs (t : Fin T) : (approxToExactSmoothAlg η α alg).queriesWithOracle oracle t ∈
      closedBall 0 R := (hq.wrapOnline (smoothExtFilter d T η α)).queriesWithOracle_mem oracle t
  obtain ⟨-, S_glob, hS_ext, hsand, -⟩ :=
    thm_smoothExt hT hR hM hα hη0 hη hf_conv hf_lip hf_smooth hxs horacle
  obtain ⟨hS_conv, hS_lip, hS_smooth, hS_pairs⟩ := isSmoothExtension_iff.mp hS_ext
  obtain ⟨hS_diff, _⟩ := isAlphaSmooth_iff.mp hS_smooth
  let exactOracle (z : Euc d) : FirstOrderPair d := (S_glob z, gradient S_glob z)
  have hexact : IsExactFirstOrderOracle S_glob exactOracle := isExactFirstOrderOracle_iff.mpr
    fun z ↦ isExactFirstOrderPair_iff.mpr ⟨rfl, gradient_mem_hilbertSubdiff hS_conv (hS_diff z)⟩
  have hrun : (approxToExactSmoothAlg η α alg).runWithOracle oracle =
      alg.runWithOracle exactOracle :=
    alg.runWithOracle_wrapOnline_eq (smoothExtFilter d T η α) oracle exactOracle fun t ↦ by
      rw [wrappedPairs_approxToExactSmoothAlg_eq]; exact Prod.ext (hS_pairs t).1 (hS_pairs t).2
  have hbdd_S := (bddBelow_image_of_isCompact (isCompact_closedBall 0 R) hS_lip.continuous).mono
    (image_mono hX_sub)
  have hbdd_f := (bddBelow_image_of_isCompact (isCompact_closedBall 0 R) hf_lip.continuous).mono
    (image_mono hX_sub)
  obtain ⟨hxBar_mem, hS_xBar⟩ := halg S_glob hS_conv hS_lip hS_smooth hbdd_S exactOracle hexact
  rw [← hrun] at hxBar_mem hS_xBar
  have hopt_le : optVal X S_glob - η / 2 ≤ optVal X f := (le_optVal_iff hX_ne hbdd_f).mpr
    fun x hx ↦ by linarith [optVal_le_of_mem hbdd_S hx, (hsand x (hX_sub hx)).2]
  exact ⟨hxBar_mem, by linarith [(hsand _ (hX_sub hxBar_mem)).1]⟩

/-- Universal black-box transfer theorem for `α`-smooth `M`-Lipschitz convex optimization over
`InClassF1 X M α R` (`IsClosed X`, `X ⊆ closedBall 0 R`, `1 ≤ T`, `η ≤ α * R ^ 2 / (5 * T)`). -/
theorem thm_smooth_main {X : Set (Euc d)} {f : Euc d → ℝ} {M α R η err : ℝ}
    {alg : FirstOrderAlg d T} {oracle : Euc d → FirstOrderPair d} (hX_closed : IsClosed X)
    (hX_sub : X ⊆ closedBall 0 R) (hT : 1 ≤ T) (hR : 0 < R) (hM : 0 ≤ M) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η ≤ α * R ^ 2 / (5 * (T : ℝ))) (hq : QueriesInBall R alg)
    (halg : HasExactGuaranteeF1 X (M + η / (2 * R)) (smoothAlphaPrime d T α) R err alg)
    (hf : InClassF1 X M α R f)
    (horacle : IsApproxFirstOrderOracleOn (closedBall 0 R) f R η oracle) :
    let xBar := (approxToExactSmoothAlg η α alg).runWithOracle oracle
    xBar ∈ X ∧ f xBar ≤ optVal X f + err + 5 * η * ((T : ℝ) + 2) := by
  obtain ⟨hf_conv, hf_lip, hf_smooth, xStar, hxStar, _⟩ := inClassF1_iff.mp hf
  refine thm_smooth_main_sInf ⟨xStar, hxStar.1⟩ hX_sub hT hR hM hα hη0 hη hq
    (fun F hFc hFl hFs _ exactOracle hexact ↦ ?_) hf_conv hf_lip hf_smooth horacle
  obtain ⟨xStarF, hxStarF, hminF⟩ := ((isCompact_closedBall 0 R).of_isClosed_subset hX_closed
    hX_sub).exists_isMinOn ⟨xStar, hxStar.1⟩ hFl.continuous.continuousOn
  exact hasExactGuaranteeF1_iff.mp halg F
    (inClassF1_iff.mpr ⟨hFc, hFl, hFs, xStarF, ⟨hxStarF, hX_sub hxStarF⟩, hminF⟩)
    exactOracle (isExactFirstOrderOracle_iff.mp hexact)

/-- Specialization of `thm_smooth_main` to a global `η`-approximate first-order oracle. -/
theorem thm_smooth_main_of_isApproxFirstOrderOracle {X : Set (Euc d)} {f : Euc d → ℝ}
    {M α R η err : ℝ} {alg : FirstOrderAlg d T} {oracle : Euc d → FirstOrderPair d}
    (hX_closed : IsClosed X) (hX_sub : X ⊆ closedBall 0 R) (hT : 1 ≤ T) (hR : 0 < R) (hM : 0 ≤ M)
    (hα : 0 < α) (hη0 : 0 ≤ η) (hη : η ≤ α * R ^ 2 / (5 * (T : ℝ))) (hq : QueriesInBall R alg)
    (halg : HasExactGuaranteeF1 X (M + η / (2 * R)) (smoothAlphaPrime d T α) R err alg)
    (hf : InClassF1 X M α R f) (horacle : IsApproxFirstOrderOracle f R η oracle) :
    let xBar := (approxToExactSmoothAlg η α alg).runWithOracle oracle
    xBar ∈ X ∧ f xBar ≤ optVal X f + err + 5 * η * ((T : ℝ) + 2) :=
  thm_smooth_main hX_closed hX_sub hT hR hM hα hη0 hη hq halg hf
    (horacle.isApproxFirstOrderOracleOn _)

end SmoothTransferTheorems

/-! ### 4. Unconstrained (`X = Set.univ`) Counterexample and `d = 2` Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma norm_coord_le_euc2 (v : Euc 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases i
    · change (v 0) ^ 2 ≤ _; nlinarith [sq_nonneg (v 1)]
    · change (v 1) ^ 2 ≤ _; nlinarith [sq_nonneg (v 0)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg v))

private lemma exists_smooth_hinge_euc2 {a : ℝ} (ha : 0 < a) (i : Fin 2) (s : ℝ) :
    ∃ f : Euc 2 → ℝ, ConvexOn ℝ univ f ∧ IsMLipschitz a f ∧ IsAlphaSmooth a f ∧
      (∀ x : Euc 2, 0 ≤ f x) ∧ (∀ x : Euc 2, x i ≤ s → f x = 0 ∧ gradient f x = 0) ∧
      ∀ x : Euc 2, a * (x i - s - 1 / 2) ≤ f x := by
  let g (u : Euc 2) : ℝ := max 0 (a * (u i - s))
  have hg_conv : ConvexOn ℝ univ g := convexOn_univ_max (convexOn_const 0 convex_univ)
    ⟨convex_univ, fun x _ y _ p q _ _ hpq ↦ by
      simp only [smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
      nlinarith [show (p + q) * s = s by rw [hpq, one_mul]]⟩
  have hg_lip : IsMLipschitz a g :=
    (isMLipschitz_iff.mpr fun _ _ ↦ by simp only [sub_self, abs_zero]; positivity).max
      (isMLipschitz_iff.mpr fun x y ↦ by
        rw [show a * (x i - s) - a * (y i - s) = a * ((x - y) i) by
          change a * (x i - s) - a * (y i - s) = a * (x i - y i); ring, abs_mul,
          abs_of_nonneg ha.le]
        exact mul_le_mul_of_nonneg_left (norm_coord_le_euc2 (x - y) i) ha.le)
  let τ : ℝ≥0 := ⟨a⁻¹, inv_nonneg.mpr ha.le⟩; have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr ha)
  let φ (u : Euc 2) : EReal := (g u : EReal); have hφ := isProper_coe g
  have hconv := convex_epigraph_coe_of_convexOn hg_conv
  have hlsc := (continuous_coe_real_ereal.comp hg_lip.continuous).lowerSemicontinuous
  obtain ⟨hf_conv, hf_lip, hf_sm0, -, heq_all⟩ := moreauEnvelope_coe_props hg_conv hg_lip hτ
  have hf_sm : IsAlphaSmooth a (moreauEnvelope φ τ) := by
    rwa [show (τ : ℝ)⁻¹ = a from inv_inv a] at hf_sm0
  refine ⟨moreauEnvelope φ τ, hf_conv, hf_lip, hf_sm, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · linarith [heq_all x, le_max_left 0 (a * (proximalMap φ τ x i - s)),
      show 0 ≤ ‖x - proximalMap φ τ x‖ ^ 2 / (2 * (τ : ℝ)) by positivity]
  · have hgx : g x = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hx))
    have hp : proximalMap φ τ x = x := (proximalMap_eq_self_iff_forall_le hφ hconv hlsc hτ x).mpr
      fun z ↦ by simp only [EReal.coe_le_coe_iff, hgx]; exact le_max_left 0 _
    have hgrad := gradient_moreauEnvelope hφ hconv hlsc hτ x; rw [hp, sub_self, smul_zero] at hgrad
    have hx0 := heq_all x; rw [hp, hgx, sub_self, norm_zero] at hx0
    exact ⟨by simpa using hx0, hgrad⟩
  · let p := proximalMap φ τ x
    have heq : moreauEnvelope φ τ x = g p + ‖x - p‖ ^ 2 / (2 * a⁻¹) := heq_all x
    have hc := norm_coord_le_euc2 (x - p) i; rw [show (x - p) i = x i - p i from rfl] at hc
    have hdiv : (a / 2) * (x i - p i) ^ 2 ≤ ‖x - p‖ ^ 2 / (2 * a⁻¹) :=
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hc.trans (le_abs_self _)))
        (by positivity)).trans_eq (by field_simp [ha.ne'])
    nlinarith [le_max_right 0 (a * (p i - s)), sq_nonneg (x i - p i - 1)]

private lemma zero_output_bound_of_inClassF1 {X : Set (Euc 2)} {S : Euc 2 → ℝ} {M' α' : ℝ}
    (h0X : (0 : Euc 2) ∈ X) (hM' : 0 ≤ M') (hS : InClassF1 X M' α' 1 S) :
    (0 : Euc 2) ∈ X ∧ S 0 ≤ optVal X S + M' := by
  obtain ⟨_, hS_lip, _, xStar, ⟨hxStar_X, hxStar_ball⟩, hmin⟩ := inClassF1_iff.mp hS
  have hlip0 := (abs_le.mp (isMLipschitz_iff.mp hS_lip 0 xStar)).2; rw [zero_sub, norm_neg] at hlip0
  have hn : ‖xStar‖ ≤ 1 := by simpa [dist_zero_right] using hxStar_ball
  exact ⟨h0X, by nlinarith [optVal_eq_of_isMinOn hxStar_X hmin]⟩

/-- Counterexample on unconstrained `X = Set.univ` in dimension `d = 2` showing that omitting
`X ⊆ Metric.closedBall 0 R` invalidates `thm_smooth_main`. -/
theorem thm_smooth_main_counterexample_univ :
    ∃ (alg : FirstOrderAlg 2 1) (f : Euc 2 → ℝ) (oracle : Euc 2 → FirstOrderPair 2),
      IsClosed (univ : Set (Euc 2)) ∧ QueriesInBall 1 alg ∧
      HasExactGuaranteeF1 univ (10 + (1 / 10 : ℝ) / (2 * 1)) (smoothAlphaPrime 2 1 10) 1
        (201 / 20) alg ∧ InClassF1 univ 10 10 1 f ∧ IsApproxFirstOrderOracle f 1 (1 / 10) oracle ∧
      ¬ (let xBar := (approxToExactSmoothAlg (1 / 10) 10 alg).runWithOracle oracle;
        f xBar ≤ optVal univ f + 201 / 20 + 5 * (1 / 10 : ℝ) * ((1 : ℝ) + 2)) := by
  classical
  let e₀ : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let alg : FirstOrderAlg 2 1 :=
    { nextQuery := fun _ _ ↦ -e₀
      output := fun pairs ↦ if (pairs 0).2 = (1 / 20 : ℝ) • e₀ then (100 : ℝ) • e₀ else 0 }
  have hq : QueriesInBall 1 alg := queriesInBall_iff.mpr fun _ _ ↦ by
    rw [mem_closedBall, dist_zero_right, norm_neg, he₀_norm]
  have halg : HasExactGuaranteeF1 univ (10 + (1 / 10 : ℝ) / (2 * 1))
      (smoothAlphaPrime 2 1 10) 1 (201 / 20) alg := by
    refine hasExactGuaranteeF1_iff.mpr fun S hS exactOracle hexact ↦ ?_
    obtain ⟨hS_conv, _, hS_smooth, xStar, ⟨-, hxStar_ball⟩, hmin⟩ := inClassF1_iff.mp hS
    obtain ⟨hS_diff, _⟩ := isAlphaSmooth_iff.mp hS_smooth
    have hne_grad : (exactOracle (-e₀)).2 ≠ (1 / 20 : ℝ) • e₀ := fun hbad ↦ by
      have hgrad_bad : gradient S (-e₀) = (1 / 20 : ℝ) • e₀ := (eq_gradient_of_mem_hilbertSubdiff
        (hS_diff (-e₀)) (isExactFirstOrderPair_iff.mp (hexact (-e₀))).2) ▸ hbad
      rcases eq_or_ne xStar (-e₀) with rfl | hne_xStar
      · have h0_eq : (0 : Euc 2) = gradient S (-e₀) := eq_gradient_of_mem_hilbertSubdiff
          (hS_diff (-e₀)) (mem_hilbertSubdiff_iff.mpr fun z ↦ by
            simp only [inner_zero_left, add_zero]; exact hmin (mem_univ z))
        have hin0 : ⟪(0 : Euc 2), e₀⟫_ℝ = ⟪(1 / 20 : ℝ) • e₀, e₀⟫_ℝ :=
          congrArg (⟪·, e₀⟫_ℝ) (h0_eq.trans hgrad_bad)
        rw [inner_zero_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm] at hin0
        norm_num at hin0
      · have hn : ‖xStar‖ ≤ 1 := by simpa [dist_zero_right] using hxStar_ball
        have hc0 : -1 ≤ xStar 0 := (abs_le.mp ((norm_coord_le_euc2 xStar 0).trans hn)).1
        have hx0_gt : -1 < xStar 0 := lt_of_le_of_ne hc0 fun hx0_eq ↦ hne_xStar <| by
          have hsq : (xStar 0) ^ 2 + (xStar 1) ^ 2 ≤ 1 := by
            have h2 : ‖xStar‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg xStar]
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h2; exact h2
          rw [← hx0_eq] at hsq
          have hx1_eq := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (xStar 1)))
          ext i; fin_cases i <;> simp [e₀, ← hx0_eq, hx1_eq]
        have hsub_S := mem_hilbertSubdiff_iff.mp
          (gradient_mem_hilbertSubdiff hS_conv (hS_diff (-e₀))) xStar
        have hinner_pos : 0 < ⟪gradient S (-e₀), xStar - (-e₀)⟫_ℝ := by
          rw [hgrad_bad, real_inner_smul_left, inner_sub_right, inner_neg_right, sub_neg_eq_add,
            EuclideanSpace.inner_single_left, real_inner_self_eq_norm_sq, he₀_norm]
          simp only [conj_trivial, one_mul]; linarith
        linarith [isMinOn_iff.mp hmin (-e₀) (mem_univ (-e₀))]
    have hrun0 : alg.runWithOracle exactOracle = 0 := by
      rw [FirstOrderAlg.runWithOracle_def]; dsimp only [alg]
      have hr0 : alg.responsesWithOracle exactOracle 0 = exactOracle (-e₀) := by
        rw [FirstOrderAlg.responsesWithOracle_apply]; rfl
      rw [hr0]; exact ite_eq_right_iff.mpr fun h ↦ (hne_grad h).elim
    rw [hrun0, show (201 / 20 : ℝ) = 10 + (1 / 10 : ℝ) / (2 * 1) by norm_num]
    exact zero_output_bound_of_inClassF1 (mem_univ 0) (by norm_num) hS
  obtain ⟨f, hf_conv, hf_lip, hf_smooth, hf_nn, hf_zero, hf_lb⟩ :=
    exists_smooth_hinge_euc2 (by norm_num : (0 : ℝ) < 10) 0 0
  obtain ⟨hf0, -⟩ := hf_zero 0 (by simp)
  obtain ⟨hf_ne₀_val, hf_ne₀_grad⟩ := hf_zero (-e₀) (by simp [e₀])
  have hf_min0 : IsMinOn f univ 0 := isMinOn_iff.mpr fun x _ ↦ by rw [hf0]; exact hf_nn x
  have hf_class : InClassF1 univ 10 10 1 f := inClassF1_iff.mpr
    ⟨hf_conv, hf_lip, hf_smooth, 0, ⟨mem_univ 0, mem_closedBall_self zero_le_one⟩, hf_min0⟩
  let oracle (x : Euc 2) : FirstOrderPair 2 :=
    if x = -e₀ then (0, (1 / 20 : ℝ) • e₀) else (f x, gradient f x)
  have horacle : IsApproxFirstOrderOracle f 1 (1 / 10) oracle :=
    isApproxFirstOrderOracle_iff.mpr fun x ↦ by
      obtain ⟨hf_diff, _⟩ := isAlphaSmooth_iff.mp hf_smooth; dsimp only [oracle]; split_ifs with hx
      · subst hx; refine isApproxFirstOrderPair_iff.mpr ⟨by rw [hf_ne₀_val]; norm_num,
          0, hf_ne₀_grad ▸ gradient_mem_hilbertSubdiff hf_conv (hf_diff (-e₀)), ?_⟩
        rw [sub_zero, norm_smul, he₀_norm]; norm_num
      · exact (isExactFirstOrderPair_iff.mpr
          ⟨rfl, gradient_mem_hilbertSubdiff hf_conv (hf_diff x)⟩).isApproxFirstOrderPair
          zero_le_one (by norm_num)
  refine ⟨alg, f, oracle, isClosed_univ, hq, halg, hf_class, horacle, ?_⟩
  let wAlg := approxToExactSmoothAlg (1 / 10) 10 alg
  let xs := wAlg.queriesWithOracle oracle; let raw (j : Fin 1) := oracle (xs j)
  have hxs0 : xs 0 = -e₀ := rfl
  have hraw0 : raw 0 = (0, (1 / 20 : ℝ) • e₀) := by simp [raw, hxs0, oracle]
  set r0 := smoothExtRadius (1 / 10) 10; set Ft0 := smoothExtFt (1 / 10) 10 xs raw 0
  let c0 : ℝ := ⟪(1 / 20 : ℝ) • e₀, e₀⟫_ℝ - (smoothExtShift (1 / 10) 10 1 + 2 * (1 / 10))
  have hFt0 : Ft0 = fun z ↦ ⟪(1 / 20 : ℝ) • e₀, z⟫_ℝ + c0 := by
    ext z; rw [show Ft0 z = smoothExtFt (1 / 10) 10 xs raw ⟨0, zero_lt_one⟩ z from rfl,
      smoothExtFt_zero, show (⟨0, zero_lt_one⟩ : Fin 1) = 0 from rfl, hxs0, hraw0,
      sub_neg_eq_add, inner_add_right]; dsimp only [c0]; ring
  have hSm0 : ballSmoothedFun r0 Ft0 = Ft0 := by
    ext z; rw [hFt0]; exact ballSmoothedFun_affine r0 ((1 / 20 : ℝ) • e₀) c0 z
  have hxBar_eq : wAlg.runWithOracle oracle = (100 : ℝ) • e₀ := by
    have hg0 : (fun z ↦ ⟪(1 / 20 : ℝ) • e₀, z⟫_ℝ + c0) =
        fun z ↦ c0 + ⟪(1 / 20 : ℝ) • e₀, z - 0⟫_ℝ := by ext z; simp [sub_zero, add_comm]
    have hwrap0 : (alg.wrappedPairs (smoothExtFilter 2 1 (1 / 10) 10) oracle 0).2 =
        (1 / 20 : ℝ) • e₀ := by
      rw [wrappedPairs_approxToExactSmoothAlg_eq]
      change (smoothExtPairs (1 / 10) 10 xs raw 0).2 = (1 / 20 : ℝ) • e₀
      rw [smoothExtPairs_def, hxs0]; change gradient (ballSmoothedFun r0 Ft0) (-e₀) = _
      rw [hSm0, hFt0, hg0]; exact (hasGradientAt_affine c0 ((1 / 20 : ℝ) • e₀) 0 (-e₀)).gradient
    change alg.output (alg.wrappedPairs (smoothExtFilter 2 1 (1 / 10) 10) oracle) = (100 : ℝ) • e₀
    dsimp only [alg]; exact ite_eq_left_iff.mpr fun h ↦ (h hwrap0).elim
  have h100_coord : ((100 : ℝ) • e₀) 0 = 100 := by simp [e₀]
  have hf_100 : 995 ≤ f ((100 : ℝ) • e₀) := by linarith [hf_lb ((100 : ℝ) • e₀)]
  have hopt_f : optVal univ f = 0 := by rw [optVal_eq_of_isMinOn (mem_univ 0) hf_min0, hf0]
  dsimp only; change ¬ f (wAlg.runWithOracle oracle) ≤ _; rw [hxBar_eq, hopt_f]; linarith

/-- Non-degenerate `d = 2` intended-domain witness for `thm_smooth_main` on a closed bounded
nonconvex mixed-integer ground set `X = closedBall 0 1 ∩ {x | ∃ k : ℤ, x 0 = k}` (`T = 2`). -/
theorem thm_smooth_main_intended_domain_witness_d2 :
    ∃ (X : Set (Euc 2)) (f : Euc 2 → ℝ) (alg : FirstOrderAlg 2 2)
      (oracle : Euc 2 → FirstOrderPair 2),
      let M' : ℝ := 2 + (1 / 20 : ℝ) / (2 * 1)
      IsClosed X ∧ ¬ Convex ℝ X ∧ X ⊆ closedBall 0 1 ∧ QueriesInBall 1 alg ∧
      HasExactGuaranteeF1 X M' (smoothAlphaPrime 2 2 2) 1 M' alg ∧
      InClassF1 X 2 2 1 f ∧ (∃ x y : Euc 2, f x ≠ f y) ∧
      IsApproxFirstOrderOracleOn (closedBall 0 1) f 1 (1 / 20) oracle ∧
      ¬ IsExactFirstOrderOracle f oracle ∧
      (let xBar := (approxToExactSmoothAlg (1 / 20) 2 alg).runWithOracle oracle;
        xBar ∈ X ∧ f xBar ≤ optVal X f + M' + 5 * (1 / 20 : ℝ) * ((2 : ℝ) + 2)) := by
  let e₀ : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  let X : Set (Euc 2) := closedBall 0 1 ∩ {x : Euc 2 | ∃ k : ℤ, x 0 = k}
  have hZ : {x : Euc 2 | ∃ k : ℤ, x 0 = k} =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' range ((↑) : ℤ → ℝ) := by ext x; simp [eq_comm]
  have hX_closed : IsClosed X := isClosed_closedBall.inter
    (hZ ▸ Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have h0X : (0 : Euc 2) ∈ X := ⟨mem_closedBall_self zero_le_one, 0, by simp⟩
  have hX_not_conv : ¬ Convex ℝ X := fun hconv ↦ by
    have he0 : e₀ ∈ X := ⟨by rw [mem_closedBall, dist_zero_right, he₀_norm], 1, by simp [e₀]⟩
    obtain ⟨_, k, hk⟩ := hconv h0X he0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_zero, zero_add, WithLp.ofLp_smul, Pi.smul_apply, e₀, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at hk
    have hk_int : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 1 by linarith)
    omega
  obtain ⟨f, hf_conv, hf_lip, hf_smooth, hf_nn, hf_zero, hf_lb⟩ :=
    exists_smooth_hinge_euc2 zero_lt_two 1 (1 / 4)
  let c : Euc 2 := (1 / 4 : ℝ) • e₁; obtain ⟨hfc, -⟩ := hf_zero c (by simp [c, e₁])
  have hc_ball : c ∈ closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall, dist_zero_right]; dsimp only [c]; rw [norm_smul, he₁_norm]; norm_num
  have hf_class : InClassF1 X 2 2 1 f :=
    inClassF1_iff.mpr ⟨hf_conv, hf_lip, hf_smooth, c, ⟨⟨hc_ball, 0, by simp [c, e₁]⟩, hc_ball⟩,
      isMinOn_iff.mpr fun x _ ↦ by rw [hfc]; exact hf_nn x⟩
  have h2e_coord : ((2 : ℝ) • e₁) 1 = 2 := by simp [e₁]
  have hf_nonconst : f ((2 : ℝ) • e₁) ≠ f c := by linarith [hf_lb ((2 : ℝ) • e₁)]
  let alg : FirstOrderAlg 2 2 :=
    { nextQuery := fun t _ ↦ if t.val = 0 then 0 else (1 / 2 : ℝ) • e₁, output := fun _ ↦ 0 }
  have hq : QueriesInBall 1 alg := queriesInBall_iff.mpr fun _ t ↦ by
    dsimp only [alg]; split_ifs
    · exact mem_closedBall_self zero_le_one
    · rw [mem_closedBall, dist_zero_right, norm_smul, he₁_norm]; norm_num
  let M' : ℝ := 2 + (1 / 20 : ℝ) / (2 * 1)
  have halg : HasExactGuaranteeF1 X M' (smoothAlphaPrime 2 2 2) 1 M' alg :=
    hasExactGuaranteeF1_iff.mpr fun S hS _ _ ↦
      zero_output_bound_of_inClassF1 h0X (by dsimp only [M']; norm_num) hS
  let oracle (x : Euc 2) : FirstOrderPair 2 := (f x + 1 / 40, gradient f x + (1 / 80 : ℝ) • e₀)
  have horacle : IsApproxFirstOrderOracleOn (closedBall 0 1) f 1 (1 / 20) oracle := by
    obtain ⟨hf_diff, _⟩ := isAlphaSmooth_iff.mp hf_smooth
    refine isApproxFirstOrderOracleOn_iff.mpr fun x _ ↦ isApproxFirstOrderPair_iff.mpr
      ⟨by dsimp only [oracle]; norm_num, gradient f x,
        gradient_mem_hilbertSubdiff hf_conv (hf_diff x),
        by dsimp only [oracle]; rw [add_sub_cancel_left, norm_smul, he₀_norm]; norm_num⟩
  have hnot_exact : ¬ IsExactFirstOrderOracle f oracle := fun hex ↦ by
    have h0 := (isExactFirstOrderPair_iff.mp (isExactFirstOrderOracle_iff.mp hex 0)).1
    dsimp only [oracle] at h0; linarith
  have hmain := thm_smooth_main hX_closed inter_subset_left (by omega : 1 ≤ 2) zero_lt_one
    zero_le_two zero_lt_two (by norm_num) (by norm_num) hq halg hf_class horacle
  exact ⟨X, f, alg, oracle, hX_closed, hX_not_conv, inter_subset_left, hq, halg, hf_class,
    ⟨(2 : ℝ) • e₁, c, hf_nonconst⟩, horacle, hnot_exact, hmain⟩

end CounterexampleAndWitness

end Papers.arxiv_2406_00576
