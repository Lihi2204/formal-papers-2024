module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Papers.arxiv_2411_19494.FrenetComponents

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Dual Curves with Constant Curvature

Formalizes Section 3 ("Planar curves with constant curvature", `curves-dual-space.tex`,
lines 338–391) of Rafael López, *Differential geometry of curves in dual space*
(`arXiv:2411.19494v1`), proved under standard Lean axioms:

1. **Planar quarter-turn operator $J$ and dual curvature decomposition in $\mathbb{D}^2$**:
   counterclockwise $\pi/2$-rotation `EuclideanGeometry.rot90` on $\mathbb{R}^2$, planar Frenet
   formulas $\alpha''(s) = \pm \kappa_\alpha(s) J(\alpha'(s))$, angle integration
   $\alpha'(s) = (\cos \theta(s), \sin \theta(s))$, and the dual curvature decomposition
   $\kappa_\gamma(s) = \kappa_\alpha(s) + \varepsilon \langle \beta''(s), N_\alpha(s)\rangle
   = \kappa_\alpha(s) + \varepsilon \tilde{\lambda}'(s)$ for planar dual curves in `DualSpace 2`.
2. **Model planar spiral dual curves**: `planarCircleAlpha`, `planarSpiralBeta`, and
   `planarSpiralDualCurve`, including both algebraic expressions in `\eqref{p2}`, arc-length
   parametrization, and constant dual curvature $1/r + \varepsilon a$.
3. **Classification of planar dual curves with constant curvature**:
   `planar_const_dualCurvature_classification`, showing that every $C^3$ arc-length curve in
   $\mathbb{D}^2$ with constant dual curvature $k_1 + \varepsilon k_2$ ($k_1 > 0$) is congruent
   up to rigid motions of $\mathbb{R}^2$ to `planarSpiralDualCurve (k₁⁻¹) a b`.
4. **Arc-length reparametrization & log-aesthetic curvature**:
   `frenetCurvature_planarSpiralBeta_reparam`, proving that reparametrizing $\beta$ by arc length
   yields Frenet curvature $(r \sqrt{b^2 - 2 a s})^{-1}$ (slope $\mu = -1/2$).
5. **Non-uniqueness up to Euclidean congruence**:
   `planar_const_dualCurvature_not_congruent`, showing that `planarSpiralDualCurve 1 1 0` and
   `planarSpiralDualCurve 1 1 1` share constant dual curvature $1 + \varepsilon$ while their dual
   parts are not congruent by any rigid motion of $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2411_19494.hasDerivAt_rot90`, `Papers.arxiv_2411_19494.deriv_rot90`,
  `Papers.arxiv_2411_19494.eq_inner_rot90_smul_of_inner_eq_zero`,
  `Papers.arxiv_2411_19494.planar_unitSpeed_accel_decomp`,
  `Papers.arxiv_2411_19494.planar_unitSpeed_tangent_eq_cos_sin`,
  `Papers.arxiv_2411_19494.planar_dualPart_deriv_eq_rot90`,
  `Papers.arxiv_2411_19494.planar_dualCurvature_eq_rot90`,
  `Papers.arxiv_2411_19494.planar_dualCurvature_eq_principalNormal`.
- `Papers.arxiv_2411_19494.planarCircleAlpha`, `Papers.arxiv_2411_19494.planarSpiralBeta`,
  `Papers.arxiv_2411_19494.planarSpiralDualCurve`,
  `Papers.arxiv_2411_19494.planarSpiralBeta_eq_linearComb_deriv`,
  `Papers.arxiv_2411_19494.isArcLengthDualCurveOn_planarSpiralDualCurve`,
  `Papers.arxiv_2411_19494.dualCurvature_planarSpiralDualCurve`.
- `Papers.arxiv_2411_19494.planar_const_dualCurvature_classification`.
- `Papers.arxiv_2411_19494.planarSpiralArcLengthParam`,
  `Papers.arxiv_2411_19494.norm_deriv_planarSpiralBeta_reparam`,
  `Papers.arxiv_2411_19494.frenetCurvature_planarSpiralBeta_reparam`,
  `Papers.arxiv_2411_19494.planar_const_dualCurvature_not_congruent`.

## Source correspondence

- Section 3 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 349–390):
  `planarCircleAlpha` (`\eqref{p1}`), `planarSpiralBeta` (`\eqref{p2}`),
  `planar_const_dualCurvature_classification`,
  `frenetCurvature_planarSpiralBeta_reparam` (`\eqref{b2}`), and
  `planar_const_dualCurvature_not_congruent`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Quarter-Turn Rotation $J$ and Planar Unit-Speed Frenet Formulas -/

private lemma euclidean2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma hasDerivAt_vec2 {f₁ f₂ : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2)))
      (toLp 2 ![f₁', f₂']) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₁', f₂'] : EuclideanSpace ℝ (Fin 2)) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₁', f₂'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₁
  · exact h₂

private lemma contDiff_vec2 {k : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) :
    ContDiff ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2))) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂

private lemma contDiffOn_vec2 {k : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ} {I : Set ℝ}
    (h₁ : ContDiffOn ℝ k f₁ I) (h₂ : ContDiffOn ℝ k f₂ I) :
    ContDiffOn ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2))) I := by
  rw [contDiffOn_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂

theorem hasDerivAt_rot90 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ rot90 (f t)) (rot90 f') s := by
  simpa [Function.comp_def] using rot90CLM.hasFDerivAt.comp_hasDerivAt s hf

theorem deriv_rot90 {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun t ↦ rot90 (f t)) s = rot90 (deriv f s) :=
  (hasDerivAt_rot90 hf.hasDerivAt).deriv

/-- Any planar vector orthogonal to a unit vector `u` is a scalar multiple of `rot90 u`. -/
theorem eq_inner_rot90_smul_of_inner_eq_zero {u w : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (horth : ⟪w, u⟫ = 0) :
    w = ⟪w, rot90 u⟫ • rot90 u := by
  have h := eq_inner_smul_add_rot90_of_norm_eq_one hu w
  rwa [horth, zero_smul, zero_add] at h

/-- For a $C^2$ unit-speed planar curve $\alpha$ on an open interval $I$ with $\kappa_\alpha > 0$,
there exists a constant sign $\sigma \in \{1, -1\}$ such that
$\alpha''(s) = (\sigma \kappa_\alpha(s)) J(\alpha'(s))$ and
$N_\alpha(s) = \sigma J(\alpha'(s))$ on $I$. -/
theorem planar_unitSpeed_accel_decomp {α : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : Real.IsOpenInterval I) (hα : ContDiffOn ℝ 2 α I)
    (hspd : ∀ s ∈ I, ‖deriv α s‖ = 1) (hκ : ∀ s ∈ I, 0 < frenetCurvature α s) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ s ∈ I, ⟪deriv (deriv α) s, rot90 (deriv α s)⟫ = σ * frenetCurvature α s) ∧
      (∀ s ∈ I, deriv (deriv α) s = (σ * frenetCurvature α s) • rot90 (deriv α s)) ∧
      (∀ s ∈ I, principalNormal α s = σ • rot90 (deriv α s)) := by
  have hI_open : IsOpen I := hI.isOpen
  have hI_ne : I.Nonempty := hI.nonempty
  let g : ℝ → ℝ := fun s ↦ ⟪deriv (deriv α) s, rot90 (deriv α s)⟫
  have hd1 : ContDiffOn ℝ 1 (deriv α) I :=
    hα.deriv_of_isOpen hI_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2 : ContDiffOn ℝ 0 (deriv (deriv α)) I :=
    hd1.deriv_of_isOpen hI_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  have hg_cont : ContinuousOn g I :=
    hd2.continuousOn.inner
      ((rot90CLM.continuous.comp_continuousOn hd1.continuousOn).congr
        fun _ _ ↦ (rot90CLM_apply _).symm)
  have hunit_at : ∀ s ∈ I, ∀ᶠ u in 𝓝 s, ‖deriv α u‖ = 1 := fun s hs ↦
    Filter.eventually_of_mem (hI_open.mem_nhds hs) hspd
  have hacc_eq : ∀ s ∈ I, deriv (deriv α) s = g s • rot90 (deriv α s) := fun s hs ↦
    eq_inner_rot90_smul_of_inner_eq_zero (hspd s hs)
      (inner_deriv_deriv_of_unitSpeed (hα.contDiffAt (hI_open.mem_nhds hs)) (hunit_at s hs))
  have hg_sq : ∀ s ∈ I, g s ^ 2 = frenetCurvature α s ^ 2 := fun s hs ↦ by
    have hκs := frenetCurvature_of_unitSpeed (hα.contDiffAt (hI_open.mem_nhds hs)) (hunit_at s hs)
    rw [hκs, hacc_eq s hs, norm_smul, norm_rot90, hspd s hs, mul_one, Real.norm_eq_abs, sq_abs]
  have hg_ne : ∀ s ∈ I, g s ≠ 0 := fun s hs hg0 ↦ by
    have h := hg_sq s hs
    rw [hg0, zero_pow two_ne_zero] at h
    exact (pow_ne_zero 2 (hκ s hs).ne') h.symm
  have hconn : IsConnected (g '' I) :=
    (hI.convex.isConnected hI_ne).image g hg_cont
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hsign : (∀ s ∈ I, 0 < g s) ∨ (∀ s ∈ I, g s < 0) := by
    rcases lt_trichotomy (g s₀) 0 with hneg | hzero | hpos
    · right; intro s hs
      by_contra! hge
      have h0mem : (0 : ℝ) ∈ Icc (g s₀) (g s) := ⟨hneg.le, hge⟩
      obtain ⟨_, ⟨u, huI, rfl⟩, hu0⟩ := hconn.2.intermediate_value (f := id)
        (mem_image_of_mem g hs₀) (mem_image_of_mem g hs) continuousOn_id h0mem
      exact hg_ne u huI hu0
    · exact False.elim (hg_ne s₀ hs₀ hzero)
    · left; intro s hs
      by_contra! hle
      have h0mem : (0 : ℝ) ∈ Icc (g s) (g s₀) := ⟨hle, hpos.le⟩
      obtain ⟨_, ⟨u, huI, rfl⟩, hu0⟩ := hconn.2.intermediate_value (f := id)
        (mem_image_of_mem g hs) (mem_image_of_mem g hs₀) continuousOn_id h0mem
      exact hg_ne u huI hu0
  have hN_of_g : ∀ (σ : ℝ), (∀ s ∈ I, g s = σ * frenetCurvature α s) →
      ∀ s ∈ I, principalNormal α s = σ • rot90 (deriv α s) := by
    intro σ hgσ s hs
    have hαs := hα.contDiffAt (hI_open.mem_nhds hs)
    rw [principalNormal_def, curveNormalAccel_of_unitSpeed hαs (hunit_at s hs),
      ← frenetCurvature_of_unitSpeed hαs (hunit_at s hs), hacc_eq s hs, hgσ s hs, smul_smul]
    congr 1; field_simp [(hκ s hs).ne']
  rcases hsign with hpos | hneg
  · have hg1 : ∀ s ∈ I, g s = 1 * frenetCurvature α s := fun s hs ↦ by
      rw [one_mul]; nlinarith [hg_sq s hs, hpos s hs, hκ s hs]
    exact ⟨1, Or.inl rfl, hg1, fun s hs ↦ by rw [hacc_eq s hs, hg1 s hs], hN_of_g 1 hg1⟩
  · have hg2 : ∀ s ∈ I, g s = (-1) * frenetCurvature α s := fun s hs ↦ by
      nlinarith [hg_sq s hs, hneg s hs, hκ s hs]
    exact ⟨-1, Or.inr rfl, hg2, fun s hs ↦ by rw [hacc_eq s hs, hg2 s hs], hN_of_g (-1) hg2⟩

/-- If $\alpha''(s) = (\sigma \kappa_\alpha(s)) J(\alpha'(s))$ and
$\theta'(s) = \sigma \kappa_\alpha(s)$ on an open interval $I$ with
$\alpha'(s_0) = (\cos \theta(s_0), \sin \theta(s_0))$ at some $s_0 \in I$, then
$\alpha'(s) = (\cos \theta(s), \sin \theta(s))$ for all $s \in I$. -/
theorem planar_unitSpeed_tangent_eq_cos_sin {α : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    {θ : ℝ → ℝ} {σ : ℝ} {s₀ : ℝ}
    (hI : Real.IsOpenInterval I) (hα : ContDiffOn ℝ 2 α I) (hs₀ : s₀ ∈ I)
    (hα'' : ∀ s ∈ I, deriv (deriv α) s = (σ * frenetCurvature α s) • rot90 (deriv α s))
    (hθ : ∀ s ∈ I, HasDerivAt θ (σ * frenetCurvature α s) s)
    (hinit : deriv α s₀ = toLp 2 ![Real.cos (θ s₀), Real.sin (θ s₀)]) :
    ∀ s ∈ I, deriv α s = toLp 2 ![Real.cos (θ s), Real.sin (θ s)] := by
  have hI_open : IsOpen I := hI.isOpen
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ toLp 2 ![Real.cos (θ s), Real.sin (θ s)]
  have hu_has : ∀ s ∈ I, HasDerivAt u ((σ * frenetCurvature α s) • rot90 (u s)) s :=
    fun s hs ↦ by
      refine (hasDerivAt_vec2 ((Real.hasDerivAt_cos (θ s)).comp s (hθ s hs))
        ((Real.hasDerivAt_sin (θ s)).comp s (hθ s hs))).congr_deriv ?_
      ext i; fin_cases i <;> simp [u, rot90_def] <;> ring
  have hd1 : ContDiffOn ℝ 1 (deriv α) I :=
    hα.deriv_of_isOpen hI_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  let E : ℝ → ℝ := fun s ↦ ⟪deriv α s - u s, deriv α s - u s⟫
  have hE_deriv : ∀ s ∈ I, HasDerivAt E 0 s := fun s hs ↦ by
    have hdα_s : HasDerivAt (deriv α) ((σ * frenetCurvature α s) • rot90 (deriv α s)) s := by
      have hd_diff : DifferentiableAt ℝ (deriv α) s :=
        (hd1.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds hs)
      simpa [hα'' s hs] using hd_diff.hasDerivAt
    have hdiff_has : HasDerivAt (fun t ↦ deriv α t - u t)
        ((σ * frenetCurvature α s) • rot90 (deriv α s - u s)) s := by
      rw [rot90_sub, smul_sub]
      exact hdα_s.sub (hu_has s hs)
    refine (hdiff_has.inner ℝ hdiff_has).congr_deriv ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_rot90_self, inner_self_rot90]
    ring
  intro s hs
  have hEs : E s = E s₀ := openInterval_eq_of_hasDerivAt_zero hI hE_deriv hs hs₀
  have hE0 : E s₀ = 0 := by simp [E, u, hinit]
  dsimp [E] at hEs hE0
  rw [hE0, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hEs
  exact hEs

/-! ### 2. Planar Dual Curvature Decomposition in $\mathbb{D}^2$ -/

/-- For an arc-length planar dual curve $\gamma = \alpha + \varepsilon\beta$ in $\mathbb{D}^2$,
$\beta'(s) = \lambda(s) J(\alpha'(s))$ where $\lambda(s) = \langle \beta'(s), J(\alpha'(s))\rangle$.
-/
theorem planar_dualPart_deriv_eq_rot90 {γ : ℝ → DualSpace 2} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I) :
    deriv (dualPartCurve γ) s =
      ⟪deriv (dualPartCurve γ) s, rot90 (deriv (realPartCurve γ) s)⟫ •
        rot90 (deriv (realPartCurve γ) s) := by
  obtain ⟨hspd, horth⟩ := ((isArcLengthDualCurveOn_iff hI).mp harc).2 s hs
  rw [real_inner_comm] at horth
  exact eq_inner_rot90_smul_of_inner_eq_zero hspd horth

/-- Planar dual curvature decomposition in terms of $J(\alpha'(s))$: if
$\alpha''(s) = (\sigma \kappa_\alpha(s)) J(\alpha'(s))$ and
$\lambda(s) = \langle \beta'(s), J(\alpha'(s))\rangle$, then
$\kappa_\gamma(s) = \kappa_\alpha(s) + \varepsilon \sigma \lambda'(s)$. -/
theorem planar_dualCurvature_eq_rot90 {γ : ℝ → DualSpace 2} {I : Set ℝ} {s : ℝ} {σ : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) (hs : s ∈ I)
    (hκ : 0 < frenetCurvature (realPartCurve γ) s)
    (hN : principalNormal (realPartCurve γ) s = σ • rot90 (deriv (realPartCurve γ) s)) :
    dualCurvature γ s =
      TrivSqZeroExt.inl (frenetCurvature (realPartCurve γ) s) +
        TrivSqZeroExt.inr
          (σ * deriv (fun u ↦ ⟪deriv (dualPartCurve γ) u,
            rot90 (deriv (realPartCurve γ) u)⟫) s) := by
  let α := realPartCurve γ
  let β := dualPartCurve γ
  let lam : ℝ → ℝ := fun u ↦ ⟪deriv β u, rot90 (deriv α u)⟫
  change 0 < frenetCurvature α s at hκ
  change principalNormal α s = σ • rot90 (deriv α s) at hN
  have hα2 : ContDiffOn ℝ 2 α I := contDiffOn_realPartCurve hγ
  have hβ2 : ContDiffOn ℝ 2 β I := contDiffOn_dualPartCurve hγ
  have hdα_diff : DifferentiableAt ℝ (deriv α) s :=
    ((hα2.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds hs)
  have hdβ_diff : DifferentiableAt ℝ (deriv β) s :=
    ((hβ2.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds hs)
  have hlam_has : HasDerivAt lam
      (⟪deriv β s, rot90 (deriv (deriv α) s)⟫ +
        ⟪deriv (deriv β) s, rot90 (deriv α s)⟫) s :=
    hdβ_diff.hasDerivAt.inner ℝ (hasDerivAt_rot90 hdα_diff.hasDerivAt)
  have hunit : ∀ᶠ u in 𝓝 s, ‖deriv α u‖ = 1 :=
    Filter.eventually_of_mem (hI.mem_nhds hs) fun u hu ↦
      (((isArcLengthDualCurveOn_iff hI).mp harc).2 u hu).1
  have hα'' : deriv (deriv α) s =
      (frenetCurvature α s * σ) • rot90 (deriv α s) := by
    rw [principalNormal_def, curveNormalAccel_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hs)) hunit]
      at hN
    by_cases h0 : deriv (deriv α) s = 0
    · exfalso
      rw [frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hs)) hunit,
        h0, norm_zero] at hκ
      exact lt_irrefl 0 hκ
    · have hN' := congrArg (fun v ↦ ‖deriv (deriv α) s‖ • v) hN
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul, smul_smul] at hN'
      rw [hN', frenetCurvature_of_unitSpeed (hα2.contDiffAt (hI.mem_nhds hs)) hunit]
  have horth_s : ⟪deriv α s, deriv β s⟫ = 0 :=
    (((isArcLengthDualCurveOn_iff hI).mp harc).2 s hs).2
  have horth2 : ⟪deriv β s, rot90 (deriv (deriv α) s)⟫ = 0 := by
    rw [hα'', rot90_smul, rot90_rot90, smul_neg, inner_neg_right,
      real_inner_smul_right, real_inner_comm (deriv α s) (deriv β s), horth_s]
    ring
  rw [horth2, zero_add] at hlam_has
  rw [dualCurvature_eq_frenet hI hγ harc hs hκ, hN, real_inner_smul_right, hlam_has.deriv]

/-- Planar dual curvature decomposition in terms of $N_\alpha(s)$:
$\kappa_\gamma(s) = \kappa_\alpha(s) + \varepsilon \tilde{\lambda}'(s)$ where
$\tilde{\lambda}(s) = \langle \beta'(s), N_\alpha(s)\rangle$. -/
theorem planar_dualCurvature_eq_principalNormal {γ : ℝ → DualSpace 2} {I : Set ℝ} {s : ℝ}
    (hI : Real.IsOpenInterval I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I)
    (hs : s ∈ I) (hκ : ∀ u ∈ I, 0 < frenetCurvature (realPartCurve γ) u) :
    dualCurvature γ s =
      TrivSqZeroExt.inl (frenetCurvature (realPartCurve γ) s) +
        TrivSqZeroExt.inr
          (deriv (fun u ↦ ⟪deriv (dualPartCurve γ) u,
            principalNormal (realPartCurve γ) u⟫) s) := by
  have hI_open : IsOpen I := hI.isOpen
  have hspd : ∀ u ∈ I, ‖deriv (realPartCurve γ) u‖ = 1 := fun u hu ↦
    (((isArcLengthDualCurveOn_iff hI_open).mp harc).2 u hu).1
  obtain ⟨σ, _, _, _, hN_all⟩ :=
    planar_unitSpeed_accel_decomp hI (contDiffOn_realPartCurve hγ) hspd hκ
  have hev : (fun u ↦ ⟪deriv (dualPartCurve γ) u, principalNormal (realPartCurve γ) u⟫) =ᶠ[𝓝 s]
      fun u ↦ σ * ⟪deriv (dualPartCurve γ) u, rot90 (deriv (realPartCurve γ) u)⟫ := by
    filter_upwards [hI_open.mem_nhds hs] with u hu
    rw [hN_all u hu, real_inner_smul_right]
  rw [planar_dualCurvature_eq_rot90 hI_open hγ harc hs (hκ s hs) (hN_all s hs), hev.deriv_eq,
    deriv_const_mul_field]

/-! ### 3. Model Planar Spiral Dual Curves -/

/-- Circle of radius $r$ parametrized by arc length:
$\alpha(s) = r(\cos(s/r), \sin(s/r))$. -/
noncomputable def planarCircleAlpha (r s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r)]

/-- Spiral dual part:
$\beta(s) = -a r^2(\cos(s/r), \sin(s/r)) + r(a s + b)(-\sin(s/r), \cos(s/r))$. -/
noncomputable def planarSpiralBeta (r a b s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![-a * r ^ 2 * Real.cos (s / r) - r * (a * s + b) * Real.sin (s / r),
    -a * r ^ 2 * Real.sin (s / r) + r * (a * s + b) * Real.cos (s / r)]

/-- Model planar dual curve with constant dual curvature $1/r + \varepsilon a$:
$\gamma(s) = \alpha(s) + \varepsilon \beta(s) \in \mathbb{D}^2$. -/
noncomputable def planarSpiralDualCurve (r a b s : ℝ) : DualSpace 2 :=
  dualVec (planarCircleAlpha r s) (planarSpiralBeta r a b s)

lemma planarCircleAlpha_def (r s : ℝ) :
    planarCircleAlpha r s = toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r)] := by rfl

@[simp, grind =] lemma planarCircleAlpha_apply_zero (r s : ℝ) :
    (planarCircleAlpha r s).ofLp 0 = r * Real.cos (s / r) := by rfl

@[simp, grind =] lemma planarCircleAlpha_apply_one (r s : ℝ) :
    (planarCircleAlpha r s).ofLp 1 = r * Real.sin (s / r) := by rfl

lemma planarSpiralBeta_def (r a b s : ℝ) :
    planarSpiralBeta r a b s =
      toLp 2 ![-a * r ^ 2 * Real.cos (s / r) - r * (a * s + b) * Real.sin (s / r),
        -a * r ^ 2 * Real.sin (s / r) + r * (a * s + b) * Real.cos (s / r)] := by rfl

@[simp, grind =] lemma planarSpiralBeta_apply_zero (r a b s : ℝ) :
    (planarSpiralBeta r a b s).ofLp 0 =
      -a * r ^ 2 * Real.cos (s / r) - r * (a * s + b) * Real.sin (s / r) := by rfl

@[simp, grind =] lemma planarSpiralBeta_apply_one (r a b s : ℝ) :
    (planarSpiralBeta r a b s).ofLp 1 =
      -a * r ^ 2 * Real.sin (s / r) + r * (a * s + b) * Real.cos (s / r) := by rfl

lemma planarSpiralDualCurve_def (r a b s : ℝ) :
    planarSpiralDualCurve r a b s =
      dualVec (planarCircleAlpha r s) (planarSpiralBeta r a b s) := by rfl

@[simp, grind =] theorem realPartCurve_planarSpiralDualCurve (r a b : ℝ) :
    realPartCurve (planarSpiralDualCurve r a b) = planarCircleAlpha r := by
  ext s i; simp [realPartCurve_def, planarSpiralDualCurve_def]

@[simp, grind =] theorem dualPartCurve_planarSpiralDualCurve (r a b : ℝ) :
    dualPartCurve (planarSpiralDualCurve r a b) = planarSpiralBeta r a b := by
  ext s i; simp [dualPartCurve_def, planarSpiralDualCurve_def]

theorem contDiff_planarCircleAlpha (r : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (planarCircleAlpha r) := by
  have hdiv : ContDiff ℝ k (fun s : ℝ ↦ s / r) := contDiff_id.div_const r
  exact contDiff_vec2 (contDiff_const.mul (Real.contDiff_cos.comp hdiv))
    (contDiff_const.mul (Real.contDiff_sin.comp hdiv))

theorem contDiff_planarSpiralBeta (r a b : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (planarSpiralBeta r a b) := by
  have hdiv : ContDiff ℝ k (fun s : ℝ ↦ s / r) := contDiff_id.div_const r
  have hlin : ContDiff ℝ k (fun s : ℝ ↦ r * (a * s + b)) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact contDiff_vec2
    ((contDiff_const.mul (Real.contDiff_cos.comp hdiv)).sub
      (hlin.mul (Real.contDiff_sin.comp hdiv)))
    ((contDiff_const.mul (Real.contDiff_sin.comp hdiv)).add
      (hlin.mul (Real.contDiff_cos.comp hdiv)))

theorem contDiff_planarSpiralDualCurve (r a b : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (planarSpiralDualCurve r a b) :=
  contDiff_dualVec_iff.mpr ⟨contDiff_planarCircleAlpha r, contDiff_planarSpiralBeta r a b⟩

theorem deriv_planarCircleAlpha {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    deriv (planarCircleAlpha r) s = toLp 2 ![-Real.sin (s / r), Real.cos (s / r)] := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) s := (hasDerivAt_id s).div_const r
  have hc : HasDerivAt (fun t ↦ r * Real.cos (t / r)) (-Real.sin (s / r)) s := by
    refine (((Real.hasDerivAt_cos (s / r)).comp s hdiv).const_mul r).congr_deriv ?_
    field_simp [hr]
  have hs : HasDerivAt (fun t ↦ r * Real.sin (t / r)) (Real.cos (s / r)) s := by
    refine (((Real.hasDerivAt_sin (s / r)).comp s hdiv).const_mul r).congr_deriv ?_
    field_simp [hr]
  exact (hasDerivAt_vec2 hc hs).deriv

theorem deriv2_planarCircleAlpha {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    deriv (deriv (planarCircleAlpha r)) s =
      toLp 2 ![-(1 / r) * Real.cos (s / r), -(1 / r) * Real.sin (s / r)] := by
  rw [show deriv (planarCircleAlpha r) =
      fun t ↦ (toLp 2 ![-Real.sin (t / r), Real.cos (t / r)] : EuclideanSpace ℝ (Fin 2)) from
    funext (deriv_planarCircleAlpha hr)]
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) s := (hasDerivAt_id s).div_const r
  have hc : HasDerivAt (fun t ↦ -Real.sin (t / r)) (-(1 / r) * Real.cos (s / r)) s := by
    refine ((Real.hasDerivAt_sin (s / r)).comp s hdiv).neg.congr_deriv ?_; ring
  have hs : HasDerivAt (fun t ↦ Real.cos (t / r)) (-(1 / r) * Real.sin (s / r)) s := by
    refine ((Real.hasDerivAt_cos (s / r)).comp s hdiv).congr_deriv ?_; ring
  exact (hasDerivAt_vec2 hc hs).deriv

theorem norm_deriv_planarCircleAlpha {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    ‖deriv (planarCircleAlpha r) s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, deriv_planarCircleAlpha hr, euclidean2_inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
  linear_combination Real.sin_sq_add_cos_sq (s / r)

theorem frenetCurvature_planarCircleAlpha {r : ℝ} (hr : 0 < r) (s : ℝ) :
    frenetCurvature (planarCircleAlpha r) s = 1 / r := by
  rw [frenetCurvature_of_unitSpeed (contDiff_planarCircleAlpha r).contDiffAt
    (Filter.Eventually.of_forall (norm_deriv_planarCircleAlpha hr.ne'))]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, deriv2_planarCircleAlpha hr.ne', euclidean2_inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (1 / r ^ 2) * Real.sin_sq_add_cos_sq (s / r)

theorem principalNormal_planarCircleAlpha {r : ℝ} (hr : 0 < r) (s : ℝ) :
    principalNormal (planarCircleAlpha r) s = toLp 2 ![-Real.cos (s / r), -Real.sin (s / r)] := by
  rw [principalNormal_def, curveNormalAccel_of_unitSpeed (contDiff_planarCircleAlpha r).contDiffAt
    (Filter.Eventually.of_forall (norm_deriv_planarCircleAlpha hr.ne')),
    ← frenetCurvature_of_unitSpeed (contDiff_planarCircleAlpha r).contDiffAt
    (Filter.Eventually.of_forall (norm_deriv_planarCircleAlpha hr.ne')),
    frenetCurvature_planarCircleAlpha hr, deriv2_planarCircleAlpha hr.ne']
  ext i; fin_cases i <;> simp <;> field_simp [hr.ne']

/-- Decomposition of the spiral dual part in the moving frame $\{\alpha(s), \alpha'(s)\}$:
$\beta(s) = r(-a \alpha(s) + (a s + b) \alpha'(s))$. -/
theorem planarSpiralBeta_eq_linearComb_deriv {r : ℝ} (hr : r ≠ 0) (a b s : ℝ) :
    planarSpiralBeta r a b s =
      r • ((-a) • planarCircleAlpha r s + (a * s + b) • deriv (planarCircleAlpha r) s) := by
  rw [deriv_planarCircleAlpha hr]
  ext i; fin_cases i <;> simp [planarSpiralBeta_def, planarCircleAlpha_def] <;> ring

theorem deriv_planarSpiralBeta {r : ℝ} (hr : r ≠ 0) (a b s : ℝ) :
    deriv (planarSpiralBeta r a b) s =
      toLp 2 ![-(a * s + b) * Real.cos (s / r), -(a * s + b) * Real.sin (s / r)] := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) s := (hasDerivAt_id s).div_const r
  have hlin : HasDerivAt (fun t : ℝ ↦ r * (a * t + b)) (r * a) s := by
    refine (((hasDerivAt_id s).const_mul a).add_const b |>.const_mul r).congr_deriv ?_; ring
  have h0 : HasDerivAt
      (fun t ↦ -a * r ^ 2 * Real.cos (t / r) - r * (a * t + b) * Real.sin (t / r))
      (-(a * s + b) * Real.cos (s / r)) s := by
    have ha := ((Real.hasDerivAt_cos (s / r)).comp s hdiv).const_mul (-a * r ^ 2)
    have hb := hlin.mul ((Real.hasDerivAt_sin (s / r)).comp s hdiv)
    refine (ha.sub hb).congr_deriv ?_
    dsimp only [Function.comp_def]; field_simp [hr]; ring
  have h1 : HasDerivAt
      (fun t ↦ -a * r ^ 2 * Real.sin (t / r) + r * (a * t + b) * Real.cos (t / r))
      (-(a * s + b) * Real.sin (s / r)) s := by
    have ha := ((Real.hasDerivAt_sin (s / r)).comp s hdiv).const_mul (-a * r ^ 2)
    have hb := hlin.mul ((Real.hasDerivAt_cos (s / r)).comp s hdiv)
    refine (ha.add hb).congr_deriv ?_
    dsimp only [Function.comp_def]; field_simp [hr]; ring
  exact (hasDerivAt_vec2 h0 h1).deriv

theorem deriv2_planarSpiralBeta {r : ℝ} (hr : r ≠ 0) (a b s : ℝ) :
    deriv (deriv (planarSpiralBeta r a b)) s =
      toLp 2 ![-a * Real.cos (s / r) + ((a * s + b) / r) * Real.sin (s / r),
        -a * Real.sin (s / r) - ((a * s + b) / r) * Real.cos (s / r)] := by
  rw [show deriv (planarSpiralBeta r a b) = fun t ↦
      (toLp 2 ![-(a * t + b) * Real.cos (t / r), -(a * t + b) * Real.sin (t / r)] :
        EuclideanSpace ℝ (Fin 2)) from funext (deriv_planarSpiralBeta hr a b)]
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) s := (hasDerivAt_id s).div_const r
  have hlin : HasDerivAt (fun t : ℝ ↦ -(a * t + b)) (-a) s := by
    refine (((hasDerivAt_id s).const_mul a).add_const b).neg.congr_deriv ?_; ring
  have h0 : HasDerivAt (fun t ↦ -(a * t + b) * Real.cos (t / r))
      (-a * Real.cos (s / r) + ((a * s + b) / r) * Real.sin (s / r)) s := by
    refine (hlin.mul ((Real.hasDerivAt_cos (s / r)).comp s hdiv)).congr_deriv ?_
    dsimp only [Function.comp_def]; field_simp [hr]
  have h1 : HasDerivAt (fun t ↦ -(a * t + b) * Real.sin (t / r))
      (-a * Real.sin (s / r) - ((a * s + b) / r) * Real.cos (s / r)) s := by
    refine (hlin.mul ((Real.hasDerivAt_sin (s / r)).comp s hdiv)).congr_deriv ?_
    dsimp only [Function.comp_def]; field_simp [hr]; ring
  exact (hasDerivAt_vec2 h0 h1).deriv

theorem inner_deriv_planarCircleAlpha_planarSpiralBeta {r : ℝ} (hr : r ≠ 0) (a b s : ℝ) :
    ⟪deriv (planarCircleAlpha r) s, deriv (planarSpiralBeta r a b) s⟫ = 0 := by
  rw [deriv_planarCircleAlpha hr, deriv_planarSpiralBeta hr, euclidean2_inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- For $r \neq 0$, `planarSpiralDualCurve r a b` is parametrized by arc length on any `I`. -/
theorem isArcLengthDualCurveOn_planarSpiralDualCurve {r : ℝ} (hr : r ≠ 0) (a b : ℝ) (I : Set ℝ) :
    IsArcLengthDualCurveOn (planarSpiralDualCurve r a b) I := by
  rw [isArcLengthDualCurveOn_def_iff]
  refine ⟨(contDiff_planarSpiralDualCurve r a b).contDiffOn, fun s _ ↦ ?_⟩
  rw [dualInner_deriv_self_eq_one_iff
    ((contDiff_planarSpiralDualCurve r a b (k := 1)).differentiable one_ne_zero s),
    realPartCurve_planarSpiralDualCurve, dualPartCurve_planarSpiralDualCurve]
  exact ⟨norm_deriv_planarCircleAlpha hr s, inner_deriv_planarCircleAlpha_planarSpiralBeta hr a b s⟩

/-- For $r > 0$, `planarSpiralDualCurve r a b` has constant dual curvature $1/r + \varepsilon a$. -/
theorem dualCurvature_planarSpiralDualCurve {r : ℝ} (hr : 0 < r) (a b s : ℝ) :
    dualCurvature (planarSpiralDualCurve r a b) s =
      TrivSqZeroExt.inl (1 / r) + TrivSqZeroExt.inr a := by
  rw [dualCurvature_eq_frenet isOpen_univ (contDiff_planarSpiralDualCurve r a b).contDiffOn
    (isArcLengthDualCurveOn_planarSpiralDualCurve hr.ne' a b univ) (mem_univ s)
    (by rw [realPartCurve_planarSpiralDualCurve, frenetCurvature_planarCircleAlpha hr]; positivity),
    realPartCurve_planarSpiralDualCurve, dualPartCurve_planarSpiralDualCurve,
    frenetCurvature_planarCircleAlpha hr, principalNormal_planarCircleAlpha hr,
    deriv2_planarSpiralBeta hr.ne', euclidean2_inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  linear_combination a * Real.sin_sq_add_cos_sq (s / r)

/-! ### 4. Classification of Planar Dual Curves with Constant Curvature -/

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ₀ : ℝ, Real.cos θ₀ = x ∧ Real.sin θ₀ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have h1x2 : 1 - x ^ 2 = y ^ 2 := by linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    rw [Real.sin_arccos, h1x2, Real.sqrt_sq hy]
  · push Not at hy
    refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_neg, Real.sin_arccos, h1x2, ← neg_sq, Real.sqrt_sq (by linarith)]
      ring

private noncomputable def planarOrthoEquiv (θ₀ σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let c := Real.cos θ₀
  let s := Real.sin θ₀
  { toFun := fun v ↦ toLp 2 ![(σ * s) * v.ofLp 0 + c * v.ofLp 1,
      (-σ * c) * v.ofLp 0 + s * v.ofLp 1]
    invFun := fun w ↦ toLp 2 ![(σ * s) * w.ofLp 0 + (-σ * c) * w.ofLp 1,
      c * w.ofLp 0 + s * w.ofLp 1]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun v ↦ by
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
      rcases hσ with rfl | rfl <;> (ext i; fin_cases i)
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (v.ofLp 0) * hcs
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (v.ofLp 1) * hcs
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (v.ofLp 0) * hcs
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (v.ofLp 1) * hcs
    right_inv := fun w ↦ by
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
      rcases hσ with rfl | rfl <;> (ext i; fin_cases i)
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (w.ofLp 0) * hcs
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (w.ofLp 1) * hcs
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (w.ofLp 0) * hcs
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (w.ofLp 1) * hcs
    norm_map' := fun v ↦ by
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        euclidean2_inner_eq, euclidean2_inner_eq]
      rcases hσ with rfl | rfl <;>
        (simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
           Matrix.cons_val_zero, Matrix.cons_val_one];
         linear_combination (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) * hcs) }

private lemma planarOrthoEquiv_apply_tangent (θ₀ σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    planarOrthoEquiv θ₀ σ hσ (toLp 2 ![-Real.sin t, Real.cos t]) =
      toLp 2 ![Real.cos (θ₀ + σ * t), Real.sin (θ₀ + σ * t)] := by
  rcases hσ with rfl | rfl
  · ext i; fin_cases i
    · simp [planarOrthoEquiv, Real.cos_add]; ring
    · simp [planarOrthoEquiv, Real.sin_add]; ring
  · ext i; fin_cases i
    · simp [planarOrthoEquiv, Real.cos_add, Real.cos_neg, Real.sin_neg]; ring
    · simp [planarOrthoEquiv, Real.sin_add, Real.cos_neg, Real.sin_neg]; ring

private lemma planarOrthoEquiv_rot90 (θ₀ σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    planarOrthoEquiv θ₀ σ hσ (rot90 v) = σ • rot90 (planarOrthoEquiv θ₀ σ hσ v) := by
  rcases hσ with rfl | rfl <;> (ext i; fin_cases i)
  · simp only [Fin.zero_eta, Fin.isValue, planarOrthoEquiv, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, rot90_def]
    ring
  · simp only [Fin.mk_one, Fin.isValue, planarOrthoEquiv, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, rot90_def]
    ring
  · simp only [Fin.zero_eta, Fin.isValue, planarOrthoEquiv, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, rot90_def]
    ring
  · simp only [Fin.mk_one, Fin.isValue, planarOrthoEquiv, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, rot90_def]
    ring

/-- Let $\gamma : I \to \mathbb{D}^2$ be a $C^3$ arc-length planar dual curve on an open interval
$I$ with constant dual curvature $\kappa_\gamma(s) = k_1 + \varepsilon k_2$ where $k_1 > 0$.
Setting $r = k_1^{-1} > 0$, there exist $b \in \mathbb{R}$, an orthogonal linear isometry
$Q : \mathbb{R}^2 \simeq_{\mathrm{li}} \mathbb{R}^2$, and $p_0, q_0 \in \mathbb{R}^2$ such that for
all $s \in I$, $\alpha(s) = Q(\alpha_{\mathrm{model}}(s)) + p_0$ and
$\beta(s) = Q(\beta_{\mathrm{model}}(s)) + q_0$ with $a = k_2$. -/
theorem planar_const_dualCurvature_classification {γ : ℝ → DualSpace 2} {I : Set ℝ}
    {k₁ k₂ : ℝ} (hI : Real.IsOpenInterval I) (hγ : ContDiffOn ℝ 3 γ I)
    (harc : IsArcLengthDualCurveOn γ I) (hk₁ : 0 < k₁)
    (hκ : ∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl k₁ + TrivSqZeroExt.inr k₂) :
    ∃ (b : ℝ) (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (p₀ q₀ : EuclideanSpace ℝ (Fin 2)),
      ∀ s ∈ I,
        realPartCurve γ s = Q (planarCircleAlpha k₁⁻¹ s) + p₀ ∧
          dualPartCurve γ s = Q (planarSpiralBeta k₁⁻¹ k₂ b s) + q₀ := by
  have hI_open : IsOpen I := hI.isOpen
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  let α := realPartCurve γ
  let β := dualPartCurve γ
  let r : ℝ := k₁⁻¹
  have hr : 0 < r := inv_pos.mpr hk₁
  have hγ2 : ContDiffOn ℝ 2 γ I := hγ.of_le (by norm_num)
  have hα3 : ContDiffOn ℝ 3 α I := contDiffOn_realPartCurve hγ
  have hβ3 : ContDiffOn ℝ 3 β I := contDiffOn_dualPartCurve hγ
  have hα2 : ContDiffOn ℝ 2 α I := hα3.of_le (by norm_num)
  have hspd : ∀ s ∈ I, ‖deriv α s‖ = 1 := fun s hs ↦
    (((isArcLengthDualCurveOn_iff hI_open).mp harc).2 s hs).1
  have hκα_eq : ∀ s ∈ I, frenetCurvature α s = k₁ := fun s hs ↦ by
    have h1 := congrArg TrivSqZeroExt.fst (hκ s hs)
    rw [fst_dualCurvature hI_open hγ2 harc hs] at h1
    simpa using h1
  have hκα_pos : ∀ s ∈ I, 0 < frenetCurvature α s := fun s hs ↦ by
    rw [hκα_eq s hs]; exact hk₁
  obtain ⟨σ, hσ, _, hα'', hN⟩ := planar_unitSpeed_accel_decomp hI hα2 hspd hκα_pos
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hunit0 : (deriv α s₀).ofLp 0 ^ 2 + (deriv α s₀).ofLp 1 ^ 2 = 1 := by
    have h1 : ⟪deriv α s₀, deriv α s₀⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hspd s₀ hs₀, one_pow]
    rw [euclidean2_inner_eq] at h1; linarith [sq ((deriv α s₀).ofLp 0), sq ((deriv α s₀).ofLp 1)]
  obtain ⟨θ₀, hcos0, hsin0⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hunit0
  let φ₀ : ℝ := θ₀ - σ * (s₀ / r)
  let θ : ℝ → ℝ := fun s ↦ φ₀ + σ * (s / r)
  have hθ_deriv : ∀ s ∈ I, HasDerivAt θ (σ * frenetCurvature α s) s := fun s hs ↦ by
    have hd : HasDerivAt θ (0 + σ * (1 / r)) s :=
      (hasDerivAt_const s φ₀).add (((hasDerivAt_id s).div_const r).const_mul σ)
    refine hd.congr_deriv ?_
    rw [hκα_eq s hs]; dsimp [r]; field_simp [hk₁.ne']; ring
  have hinit : deriv α s₀ = toLp 2 ![Real.cos (θ s₀), Real.sin (θ s₀)] := by
    have hθs₀ : θ s₀ = θ₀ := by dsimp [θ, φ₀]; ring
    rw [hθs₀, hcos0, hsin0]
    ext i; fin_cases i <;> rfl
  have hdα_eq : ∀ s ∈ I, deriv α s = toLp 2 ![Real.cos (θ s), Real.sin (θ s)] :=
    planar_unitSpeed_tangent_eq_cos_sin hI hα2 hs₀ hα'' hθ_deriv hinit
  let Q := planarOrthoEquiv φ₀ σ hσ
  have hdα_Q : ∀ s ∈ I, deriv α s = Q (deriv (planarCircleAlpha r) s) := fun s hs ↦ by
    rw [hdα_eq s hs, deriv_planarCircleAlpha hr.ne', planarOrthoEquiv_apply_tangent]
  let lam : ℝ → ℝ := fun u ↦ ⟪deriv β u, rot90 (deriv α u)⟫
  have hdα1 : ContDiffOn ℝ 1 (deriv α) I :=
    hα2.deriv_of_isOpen hI_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdβ1 : ContDiffOn ℝ 1 (deriv β) I :=
    hβ3.deriv_of_isOpen hI_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)
  have hlam_diff : ∀ s ∈ I, DifferentiableAt ℝ lam s := fun s hs ↦
    ((hdβ1.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds hs)).inner ℝ
      (hasDerivAt_rot90
        ((hdα1.differentiableOn one_ne_zero).differentiableAt
          (hI_open.mem_nhds hs)).hasDerivAt).differentiableAt
  have hdlam : ∀ s ∈ I, deriv lam s = σ * k₂ := fun s hs ↦ by
    have h2 := congrArg TrivSqZeroExt.snd (hκ s hs)
    rw [planar_dualCurvature_eq_rot90 hI_open hγ2 harc hs (hκα_pos s hs) (hN s hs)] at h2
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      zero_add] at h2
    have hmul := congrArg (fun x ↦ σ * x) h2
    change σ * (σ * deriv lam s) = σ * k₂ at hmul
    rw [← mul_assoc, ← sq, hσ2, one_mul] at hmul
    exact hmul
  have hlam_lin : ∀ s ∈ I, lam s = lam s₀ + (σ * k₂) * (s - s₀) := fun s hs ↦ by
    have hc : lam s - (σ * k₂) * s = lam s₀ - (σ * k₂) * s₀ := by
      refine openInterval_eq_of_hasDerivAt_zero hI (f := fun u ↦ lam u - (σ * k₂) * u)
        (fun u hu ↦ ?_) hs hs₀
      have hl : HasDerivAt (fun x : ℝ ↦ (σ * k₂) * x) (σ * k₂) u := by
        simpa using (hasDerivAt_id u).const_mul (σ * k₂)
      exact ((hlam_diff u hu).hasDerivAt.sub hl).congr_deriv (by rw [hdlam u hu, sub_self])
    linarith
  let b : ℝ := σ * (lam s₀ - (σ * k₂) * s₀)
  have hlam_ab : ∀ s ∈ I, lam s = σ * (k₂ * s + b) := fun s hs ↦ by
    rw [hlam_lin s hs]
    change lam s₀ + (σ * k₂) * (s - s₀) = σ * (k₂ * s + σ * (lam s₀ - (σ * k₂) * s₀))
    rcases hσ with rfl | rfl <;> linarith
  have hdβ_Q : ∀ s ∈ I, deriv β s = Q (deriv (planarSpiralBeta r k₂ b) s) := fun s hs ↦ by
    have hβ_rot : deriv (planarSpiralBeta r k₂ b) s =
        (k₂ * s + b) • rot90 (deriv (planarCircleAlpha r) s) := by
      rw [deriv_planarSpiralBeta hr.ne', deriv_planarCircleAlpha hr.ne']
      ext i; fin_cases i <;> simp [rot90_def] <;> ring
    rw [planar_dualPart_deriv_eq_rot90 hI_open harc hs,
      show ⟪deriv β s, rot90 (deriv α s)⟫ = lam s from rfl, hlam_ab s hs, hdα_Q s hs,
      hβ_rot, map_smul, planarOrthoEquiv_rot90, smul_smul, mul_comm σ]
  let p₀ : EuclideanSpace ℝ (Fin 2) := α s₀ - Q (planarCircleAlpha r s₀)
  let q₀ : EuclideanSpace ℝ (Fin 2) := β s₀ - Q (planarSpiralBeta r k₂ b s₀)
  refine ⟨b, Q, p₀, q₀, fun s hs ↦ ⟨?_, ?_⟩⟩
  · have hconst : α s - Q (planarCircleAlpha r s) = α s₀ - Q (planarCircleAlpha r s₀) := by
      refine openInterval_eq_of_hasDerivAt_zero hI
        (f := fun u ↦ α u - Q (planarCircleAlpha r u)) (fun u hu ↦ ?_) hs hs₀
      have hα_u := ((hα2.differentiableOn (by norm_num)).differentiableAt
        (hI_open.mem_nhds hu)).hasDerivAt
      have hm_u := Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        ((contDiff_planarCircleAlpha r (k := 1)).differentiable one_ne_zero u).hasDerivAt
      refine (hα_u.sub hm_u).congr_deriv ?_
      change deriv α u - Q (deriv (planarCircleAlpha r) u) = 0
      rw [hdα_Q u hu, sub_self]
    change α s = Q (planarCircleAlpha r s) + p₀
    dsimp [p₀]; rw [← hconst, add_sub_cancel]
  · have hconst : β s - Q (planarSpiralBeta r k₂ b s) = β s₀ - Q (planarSpiralBeta r k₂ b s₀) := by
      refine openInterval_eq_of_hasDerivAt_zero hI
        (f := fun u ↦ β u - Q (planarSpiralBeta r k₂ b u)) (fun u hu ↦ ?_) hs hs₀
      have hβ_u := ((hβ3.differentiableOn (by norm_num)).differentiableAt
        (hI_open.mem_nhds hu)).hasDerivAt
      have hm_u := Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        ((contDiff_planarSpiralBeta r k₂ b (k := 1)).differentiable one_ne_zero u).hasDerivAt
      refine (hβ_u.sub hm_u).congr_deriv ?_
      change deriv β u - Q (deriv (planarSpiralBeta r k₂ b) u) = 0
      rw [hdβ_Q u hu, sub_self]
    change β s = Q (planarSpiralBeta r k₂ b s) + q₀
    dsimp [q₀]; rw [← hconst, add_sub_cancel]

/-! ### 5. Arc-Length Reparametrization, Log-Aesthetic Curvature & Euclidean Non-Uniqueness -/

/-- Arc-length reparametrization $\varphi(s) = -\frac{b + \sqrt{b^2 - 2 a s}}{a}$ of the spiral
dual part `planarSpiralBeta r a b` on $\{s \in \mathbb{R} \mid b^2 - 2 a s > 0\}$. -/
noncomputable def planarSpiralArcLengthParam (a b s : ℝ) : ℝ :=
  -(b + √(b ^ 2 - 2 * a * s)) / a

lemma planarSpiralArcLengthParam_def (a b s : ℝ) :
    planarSpiralArcLengthParam a b s = -(b + √(b ^ 2 - 2 * a * s)) / a := by rfl

private lemma hasDerivAt_planarSpiralArcLengthParam {a : ℝ} (ha : a ≠ 0) (b s : ℝ)
    (hs : 0 < b ^ 2 - 2 * a * s) :
    HasDerivAt (planarSpiralArcLengthParam a b) (1 / √(b ^ 2 - 2 * a * s)) s := by
  have hd : HasDerivAt (fun u : ℝ ↦ b ^ 2 - 2 * a * u) (-2 * a) s := by
    refine ((hasDerivAt_const s (b ^ 2)).sub ((hasDerivAt_id s).const_mul (2 * a))).congr_deriv ?_
    ring
  have hsq := hd.sqrt hs.ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ -(b + √(b ^ 2 - 2 * a * u)) / a)
      (-(0 + -2 * a / (2 * √(b ^ 2 - 2 * a * s))) / a) s :=
    (((hasDerivAt_const s b).add hsq).neg).div_const a
  refine h1.congr_deriv ?_
  have hw_ne : √(b ^ 2 - 2 * a * s) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [ha, hw_ne]; ring

private lemma deriv_planarSpiralBeta_reparam_eventuallyEq {r : ℝ} (hr : r ≠ 0)
    {a : ℝ} (ha : a ≠ 0) (b s : ℝ) (hs : 0 < b ^ 2 - 2 * a * s) :
    deriv (fun u ↦ planarSpiralBeta r a b (planarSpiralArcLengthParam a b u)) =ᶠ[𝓝 s]
      fun u ↦ toLp 2 ![Real.cos (planarSpiralArcLengthParam a b u / r),
        Real.sin (planarSpiralArcLengthParam a b u / r)] := by
  have hcont : ContinuousAt (fun u : ℝ ↦ b ^ 2 - 2 * a * u) s :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
  filter_upwards [hcont.eventually (Ioi_mem_nhds hs)] with u hu
  have hφ : HasDerivAt (planarSpiralArcLengthParam a b) (1 / √(b ^ 2 - 2 * a * u)) u :=
    hasDerivAt_planarSpiralArcLengthParam ha b u hu
  have hβ : HasDerivAt (planarSpiralBeta r a b) (deriv (planarSpiralBeta r a b)
      (planarSpiralArcLengthParam a b u)) (planarSpiralArcLengthParam a b u) :=
    ((contDiff_planarSpiralBeta r a b (k := 1)).differentiable one_ne_zero _).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ planarSpiralBeta r a b (planarSpiralArcLengthParam a b t))
      ((1 / √(b ^ 2 - 2 * a * u)) •
        deriv (planarSpiralBeta r a b) (planarSpiralArcLengthParam a b u)) u :=
    hβ.scomp u hφ
  rw [hcomp.deriv, deriv_planarSpiralBeta hr]
  have hw_ne : √(b ^ 2 - 2 * a * u) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hlin : -(a * planarSpiralArcLengthParam a b u + b) = √(b ^ 2 - 2 * a * u) := by
    dsimp [planarSpiralArcLengthParam]; field_simp [ha]; ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      hlin]
    field_simp [hw_ne]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, hlin]
    field_simp [hw_ne]

/-- The reparametrized spiral $\beta(\varphi(s))$ has unit speed $\|\tilde{\beta}'(s)\| = 1$
whenever $b^2 - 2 a s > 0$. -/
theorem norm_deriv_planarSpiralBeta_reparam {r : ℝ} (hr : r ≠ 0) {a : ℝ} (ha : a ≠ 0)
    (b s : ℝ) (hs : 0 < b ^ 2 - 2 * a * s) :
    ‖deriv (fun u ↦ planarSpiralBeta r a b (planarSpiralArcLengthParam a b u)) s‖ = 1 := by
  rw [(deriv_planarSpiralBeta_reparam_eventuallyEq hr ha b s hs).self_of_nhds]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, euclidean2_inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
  linear_combination Real.cos_sq_add_sin_sq (planarSpiralArcLengthParam a b s / r)

/-- The arc-length reparametrization $\tilde{\beta}(s) = \beta(\varphi(s))$ of
`planarSpiralBeta r a b` has Frenet curvature $\kappa_{\tilde{\beta}}(s) =
\frac{1}{r\sqrt{b^2 - 2 a s}}$ (a log-aesthetic curve of slope $\mu = -1/2$). -/
theorem frenetCurvature_planarSpiralBeta_reparam {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : a ≠ 0)
    (b s : ℝ) (hs : 0 < b ^ 2 - 2 * a * s) :
    frenetCurvature (fun u ↦ planarSpiralBeta r a b (planarSpiralArcLengthParam a b u)) s =
      1 / (r * √(b ^ 2 - 2 * a * s)) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ b ^ 2 - 2 * a * u) s :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
  have hev_pos : ∀ᶠ u in 𝓝 s, 0 < b ^ 2 - 2 * a * u := hcont.eventually (Ioi_mem_nhds hs)
  have hφ_cd : ContDiffAt ℝ 2 (planarSpiralArcLengthParam a b) s := by
    have h1 : ContDiffAt ℝ 2 (fun u : ℝ ↦ b ^ 2 - 2 * a * u) s :=
      (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
    exact ((contDiffAt_const.add (h1.sqrt hs.ne')).neg).div_const a
  have hβ_cd : ContDiffAt ℝ 2
      (fun u ↦ planarSpiralBeta r a b (planarSpiralArcLengthParam a b u)) s :=
    (contDiff_planarSpiralBeta r a b).contDiffAt.comp s hφ_cd
  have hunit : ∀ᶠ u in 𝓝 s,
      ‖deriv (fun t ↦ planarSpiralBeta r a b (planarSpiralArcLengthParam a b t)) u‖ = 1 :=
    hev_pos.mono fun u hu ↦ norm_deriv_planarSpiralBeta_reparam hr.ne' ha b u hu
  rw [frenetCurvature_of_unitSpeed hβ_cd hunit,
    (deriv_planarSpiralBeta_reparam_eventuallyEq hr.ne' ha b s hs).deriv_eq]
  have hφ_has := hasDerivAt_planarSpiralArcLengthParam ha b s hs
  have hdiv_has : HasDerivAt (fun u ↦ planarSpiralArcLengthParam a b u / r)
      (1 / (r * √(b ^ 2 - 2 * a * s))) s := by
    refine (hφ_has.div_const r).congr_deriv ?_; ring
  have hcos_has : HasDerivAt (fun u ↦ Real.cos (planarSpiralArcLengthParam a b u / r))
      (-(1 / (r * √(b ^ 2 - 2 * a * s))) *
        Real.sin (planarSpiralArcLengthParam a b s / r)) s := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_cos (planarSpiralArcLengthParam a b s / r)).comp s hdiv_has).congr_deriv
        (by ring)
  have hsin_has : HasDerivAt (fun u ↦ Real.sin (planarSpiralArcLengthParam a b u / r))
      ((1 / (r * √(b ^ 2 - 2 * a * s))) *
        Real.cos (planarSpiralArcLengthParam a b s / r)) s := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_sin (planarSpiralArcLengthParam a b s / r)).comp s hdiv_has).congr_deriv
        (by ring)
  rw [(hasDerivAt_vec2 hcos_has hsin_has).deriv]
  have hw_pos : 0 < √(b ^ 2 - 2 * a * s) := Real.sqrt_pos.mpr hs
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, euclidean2_inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (1 / (r * √(b ^ 2 - 2 * a * s)) ^ 2) *
    Real.sin_sq_add_cos_sq (planarSpiralArcLengthParam a b s / r)

/-- Dual curvature does not determine a planar dual curve up to Euclidean congruence:
`planarSpiralDualCurve 1 1 0` and `planarSpiralDualCurve 1 1 1` both have constant dual curvature
$1 + \varepsilon$, yet there is no rigid motion $(Q, q_0)$ of $\mathbb{R}^2$ carrying
`planarSpiralBeta 1 1 0` onto `planarSpiralBeta 1 1 1`. -/
theorem planar_const_dualCurvature_not_congruent :
    (∀ s : ℝ, dualCurvature (planarSpiralDualCurve 1 1 0) s =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) ∧
      (∀ s : ℝ, dualCurvature (planarSpiralDualCurve 1 1 1) s =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) ∧
      ¬ ∃ (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
          (q₀ : EuclideanSpace ℝ (Fin 2)),
        ∀ s : ℝ, planarSpiralBeta 1 1 1 s = Q (planarSpiralBeta 1 1 0 s) + q₀ := by
  refine ⟨fun s ↦ by simpa using dualCurvature_planarSpiralDualCurve zero_lt_one 1 0 s,
    fun s ↦ by simpa using dualCurvature_planarSpiralDualCurve zero_lt_one 1 1 s, ?_⟩
  rintro ⟨Q, q₀, hcongr⟩
  have hev : planarSpiralBeta 1 1 1 =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ Q (planarSpiralBeta 1 1 0 s) + q₀ :=
    Filter.Eventually.of_forall hcongr
  have hβ0_has :=
    ((contDiff_planarSpiralBeta 1 1 0 (k := 1)).differentiable one_ne_zero 0).hasDerivAt
  have hQ_deriv : deriv (fun s ↦ Q (planarSpiralBeta 1 1 0 s) + q₀) 0 =
      Q (deriv (planarSpiralBeta 1 1 0) 0) :=
    ((Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hβ0_has).add_const q₀).deriv
  have hd_eq : deriv (planarSpiralBeta 1 1 1) 0 = Q (deriv (planarSpiralBeta 1 1 0) 0) := by
    rw [hev.deriv_eq, hQ_deriv]
  have hnorm_eq : ‖deriv (planarSpiralBeta 1 1 1) 0‖ = ‖deriv (planarSpiralBeta 1 1 0) 0‖ := by
    rw [hd_eq, Q.norm_map]
  have h0 : deriv (planarSpiralBeta 1 1 0) 0 = 0 := by
    rw [deriv_planarSpiralBeta one_ne_zero]; ext i; fin_cases i <;> simp
  have h1 : deriv (planarSpiralBeta 1 1 1) 0 = toLp 2 ![-1, 0] := by
    rw [deriv_planarSpiralBeta one_ne_zero]; ext i; fin_cases i <;> simp
  rw [h0, h1, norm_zero] at hnorm_eq
  have h1_pos : (0 : ℝ) < ‖(toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))‖ :=
    norm_pos_iff.mpr fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  linarith

end Papers.arxiv_2411_19494
