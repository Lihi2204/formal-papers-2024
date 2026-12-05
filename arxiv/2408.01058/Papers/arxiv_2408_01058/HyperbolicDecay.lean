module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantanu Singh, Nikolaos Bekiaris-Liberis,
   "Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport
   Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow", arXiv:2408.01058,
   https://arxiv.org/abs/2408.01058v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2408_01058.QuadraticLyapunov

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.ODE.Gronwall

/-!
# Hyperbolic PDE Boundary Dissipation, Integration by Parts, and Grönwall $L^2$ Stability

This module proves the Leibniz time-differentiation rule, spatial integration by parts on $[0, L]$,
boundary flux nonpositivity, and Grönwall exponential $L^2$ stability estimate for $2 \times 2$
time-varying hetero-directional linear hyperbolic PDE systems on $[0, L] \times [0, \infty)$ in
Section IV-A of Singh and Bekiaris-Liberis (`arXiv:2408.01058v1`).

## Main declarations

- `Papers.arxiv_2408_01058.left_boundary_flux_nonpos`,
  `Papers.arxiv_2408_01058.right_boundary_flux_nonneg`: quadratic boundary flux inequalities
  at $x = 0$ and $x = L$.
- `Papers.arxiv_2408_01058.hasDerivWithinAt_lyapunovFunctional_pde_raw`,
  `Papers.arxiv_2408_01058.hasDerivWithinAt_lyapunovFunctional_ibp`: Leibniz differentiation on
  $[0, \infty)$ and spatial integration by parts on $[0, L]$ along $C^1$ solutions.
- `Papers.arxiv_2408_01058.derivWithin_lyapunovFunctional_le_neg_mul_spatialL2Norm_sq`,
  `Papers.arxiv_2408_01058.derivWithin_lyapunovFunctional_le_neg_div_mul`,
  `Papers.arxiv_2408_01058.lyapunovFunctional_le_exp_mul_init`,
  `Papers.arxiv_2408_01058.spatialL2Norm_le_sqrt_mul_exp_mul_init`: differential Lyapunov
  dissipation and exponential $L^2$ stability bounds.
- `Papers.arxiv_2408_01058.exists_nonzero_hyperbolic_lyapunov_decay_witness`: non-vacuity
  witness on a non-zero smooth travelling-wave eigenmode.

## Source correspondence

Corresponds to `BloodFlow_Lyapunov_Numerical_Analysis.tex`
(`arXiv:2408.01058v1`), Section IV-A, Proposition IV.1, eqs. (30)–(36).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01058

open MeasureTheory Set Filter Topology Matrix

/-! ### 1. Boundary Quadratic Flux Inequalities -/

/-- Left-boundary quadratic flux inequality: if $a_0 = -\Lambda_{2,0} / \Lambda_{1,0}$ and
$|\Lambda_{2,0}| / \Lambda_{1,0} \le p_2 / p_1$, then
$(p_1 \Lambda_{1,0} a_0^2 + p_2 \Lambda_{2,0}) e_{2,0}^2 \le 0$. -/
theorem left_boundary_flux_nonpos {p₁ p₂ Λ₁₀ Λ₂₀ a₀ e₂₀ : ℝ}
    (hp₁ : 0 < p₁) (hΛ₁₀ : 0 < Λ₁₀) (hΛ₂₀ : Λ₂₀ < 0)
    (ha₀ : a₀ = -Λ₂₀ / Λ₁₀) (hcond : |Λ₂₀| / Λ₁₀ ≤ p₂ / p₁) :
    (p₁ * Λ₁₀ * a₀ ^ 2 + p₂ * Λ₂₀) * e₂₀ ^ 2 ≤ 0 := by
  rw [abs_of_neg hΛ₂₀, div_le_div_iff₀ hΛ₁₀ hp₁] at hcond
  have hcoef : p₁ * Λ₁₀ * a₀ ^ 2 + p₂ * Λ₂₀ = (Λ₂₀ / Λ₁₀) * (p₁ * Λ₂₀ + p₂ * Λ₁₀) := by
    rw [ha₀]; field_simp [hΛ₁₀.ne']
  rw [hcoef]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hΛ₂₀.le hΛ₁₀.le) (by linarith))
    (sq_nonneg e₂₀)

/-- Right-boundary quadratic flux inequality: if
$e^{2 \mu L} \frac{p_2 |\Lambda_{2,L}|}{p_1 \Lambda_{1,L}} b_L^2 \le 1$, then
$0 \le (p_1 \Lambda_{1,L} e^{-\mu L} + p_2 \Lambda_{2,L} e^{\mu L} b_L^2) e_{1,L}^2$. -/
theorem right_boundary_flux_nonneg {L p₁ p₂ μ Λ₁L Λ₂L bL e₁L : ℝ}
    (hp₁ : 0 < p₁) (hΛ₁L : 0 < Λ₁L) (hΛ₂L : Λ₂L < 0)
    (hcond : Real.exp (2 * μ * L) * (p₂ * |Λ₂L| / (p₁ * Λ₁L)) * bL ^ 2 ≤ 1) :
    0 ≤ (p₁ * Λ₁L * Real.exp (-μ * L) + p₂ * Λ₂L * Real.exp (μ * L) * bL ^ 2) * e₁L ^ 2 := by
  rw [abs_of_neg hΛ₂L] at hcond
  have hpΛ : 0 < p₁ * Λ₁L := mul_pos hp₁ hΛ₁L
  have hcond' : Real.exp (2 * μ * L) * (p₂ * (-Λ₂L)) * bL ^ 2 / (p₁ * Λ₁L) ≤ 1 :=
    le_trans (le_of_eq (by ring)) hcond
  have hmul := mul_le_mul_of_nonneg_right ((div_le_one hpΛ).mp hcond') (Real.exp_pos (-μ * L)).le
  have hexp_prod : Real.exp (2 * μ * L) * Real.exp (-μ * L) = Real.exp (μ * L) := by
    rw [← Real.exp_add]; ring_nf
  have hrew : Real.exp (2 * μ * L) * (p₂ * (-Λ₂L)) * bL ^ 2 * Real.exp (-μ * L) =
      -p₂ * Λ₂L * Real.exp (μ * L) * bL ^ 2 :=
    calc Real.exp (2 * μ * L) * (p₂ * (-Λ₂L)) * bL ^ 2 * Real.exp (-μ * L)
        = -p₂ * Λ₂L * (Real.exp (2 * μ * L) * Real.exp (-μ * L)) * bL ^ 2 := by ring
      _ = -p₂ * Λ₂L * Real.exp (μ * L) * bL ^ 2 := by rw [hexp_prod]
  exact mul_nonneg (by linarith) (sq_nonneg e₁L)

/-! ### 2. Leibniz Differentiation and Spatial Integration by Parts on `[0, L] × [0, ∞)` -/

section StripPartials

private lemma uniqueDiffOn_strip {L : ℝ} (hL : 0 < L) :
    UniqueDiffOn ℝ (Set.Icc 0 L ×ˢ Set.Ici (0 : ℝ)) :=
  (uniqueDiffOn_Icc hL).prod (uniqueDiffOn_Ici 0)

private lemma hasDerivWithinAt_fst_slice {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L ×ˢ Set.Ici 0))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun y ↦ f (y, t))
      (fderivWithin ℝ f (Set.Icc 0 L ×ˢ Set.Ici 0) (x, t) (1, 0)) (Set.Icc 0 L) x :=
  ((hf.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt).comp_hasDerivWithinAt x
    ((hasDerivWithinAt_id x (Set.Icc 0 L)).prodMk (hasDerivWithinAt_const x (Set.Icc 0 L) t))
    fun _ hy ↦ Set.mk_mem_prod hy ht

private lemma hasDerivWithinAt_derivWithin_fst {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L ×ˢ Set.Ici 0))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun y ↦ f (y, t))
      (derivWithin (fun y ↦ f (y, t)) (Set.Icc 0 L) x) (Set.Icc 0 L) x := by
  rw [(hasDerivWithinAt_fst_slice hf hx ht).derivWithin (uniqueDiffOn_Icc hL x hx)]
  exact hasDerivWithinAt_fst_slice hf hx ht

private lemma continuousOn_derivWithin_fst {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L ×ˢ Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ f (y, p.2)) (Set.Icc 0 L) p.1)
      (Set.Icc 0 L ×ˢ Set.Ici 0) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_strip hL) le_rfl)).congr
    fun p hp ↦ (hasDerivWithinAt_fst_slice hf hp.1 hp.2).derivWithin (uniqueDiffOn_Icc hL p.1 hp.1)

private lemma hasDerivWithinAt_snd_slice {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L ×ˢ Set.Ici 0))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ f (x, τ))
      (fderivWithin ℝ f (Set.Icc 0 L ×ˢ Set.Ici 0) (x, t) (0, 1)) (Set.Ici 0) t :=
  ((hf.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt).comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t (Set.Ici 0) x).prodMk (hasDerivWithinAt_id t (Set.Ici 0)))
    fun _ hτ ↦ Set.mk_mem_prod hx hτ

private lemma hasDerivWithinAt_derivWithin_snd {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L ×ˢ Set.Ici 0))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ f (x, τ))
      (derivWithin (fun τ ↦ f (x, τ)) (Set.Ici 0) t) (Set.Ici 0) t := by
  rw [(hasDerivWithinAt_snd_slice hf hx ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact hasDerivWithinAt_snd_slice hf hx ht

private lemma continuousOn_derivWithin_snd {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L ×ˢ Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ f (p.1, τ)) (Set.Ici 0) p.2)
      (Set.Icc 0 L ×ˢ Set.Ici 0) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_strip hL) le_rfl)).congr
    fun p hp ↦ (hasDerivWithinAt_snd_slice hf hp.1 hp.2).derivWithin (uniqueDiffOn_Ici 0 p.2 hp.2)

private lemma hasDerivWithinAt_Ici_of_Icc_add_one {g : ℝ → ℝ} {g' t₀ : ℝ}
    (h : HasDerivWithinAt g g' (Set.Icc 0 (t₀ + 1)) t₀) :
    HasDerivWithinAt g g' (Set.Ici 0) t₀ := by
  have hnhds : 𝓝[Set.Icc 0 (t₀ + 1)] t₀ = 𝓝[Set.Ici 0] t₀ := by
    rw [← Set.Ici_inter_Iic]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)))
  rwa [hasDerivWithinAt_iff_isLittleO, ← hnhds, ← hasDerivWithinAt_iff_isLittleO]

private lemma slice_continuousOn {L t : ℝ} {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 L ×ˢ Set.Ici 0)) (ht : t ∈ Set.Ici 0) :
    ContinuousOn (fun x ↦ h (x, t)) (Set.Icc 0 L) :=
  hh.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩

private lemma continuousOn_quad_poly {s : Set ℝ} (p₁ p₂ μ : ℝ)
    {l₁ l₂ dl₁ dl₂ g₁₁ g₁₂ g₂₁ g₂₂ u₁ u₂ : ℝ → ℝ}
    (hl₁ : ContinuousOn l₁ s) (hl₂ : ContinuousOn l₂ s)
    (hdl₁ : ContinuousOn dl₁ s) (hdl₂ : ContinuousOn dl₂ s)
    (hg₁₁ : ContinuousOn g₁₁ s) (hg₁₂ : ContinuousOn g₁₂ s)
    (hg₂₁ : ContinuousOn g₂₁ s) (hg₂₂ : ContinuousOn g₂₂ s)
    (hu₁ : ContinuousOn u₁ s) (hu₂ : ContinuousOn u₂ s) :
    ContinuousOn (fun x ↦
      p₁ * Real.exp (-μ * x) * (2 * g₁₁ x + μ * l₁ x - dl₁ x) * u₁ x ^ 2 +
      2 * (p₁ * Real.exp (-μ * x) * g₁₂ x + p₂ * Real.exp (μ * x) * g₂₁ x) * u₁ x * u₂ x +
      p₂ * Real.exp (μ * x) * (2 * g₂₂ x - μ * l₂ x - dl₂ x) * u₂ x ^ 2) s := by fun_prop

private lemma continuousOn_transport_pair {s : Set ℝ} (p₁ p₂ μ : ℝ)
    {l₁ l₂ u₁ u₂ du₁ du₂ : ℝ → ℝ}
    (hl₁ : ContinuousOn l₁ s) (hl₂ : ContinuousOn l₂ s)
    (hu₁ : ContinuousOn u₁ s) (hu₂ : ContinuousOn u₂ s)
    (hdu₁ : ContinuousOn du₁ s) (hdu₂ : ContinuousOn du₂ s) :
    ContinuousOn (fun x ↦ p₁ * Real.exp (-μ * x) * u₁ x * (-l₁ x * du₁ x) +
      p₂ * Real.exp (μ * x) * u₂ x * (-l₂ x * du₂ x)) s := by fun_prop

private lemma continuousOn_coupling_quad {s : Set ℝ} (p₁ p₂ μ : ℝ)
    {g₁₁ g₁₂ g₂₁ g₂₂ u₁ u₂ : ℝ → ℝ}
    (hg₁₁ : ContinuousOn g₁₁ s) (hg₁₂ : ContinuousOn g₁₂ s)
    (hg₂₁ : ContinuousOn g₂₁ s) (hg₂₂ : ContinuousOn g₂₂ s)
    (hu₁ : ContinuousOn u₁ s) (hu₂ : ContinuousOn u₂ s) :
    ContinuousOn (fun x ↦ 2 * p₁ * Real.exp (-μ * x) * g₁₁ x * u₁ x ^ 2 +
      2 * (p₁ * Real.exp (-μ * x) * g₁₂ x + p₂ * Real.exp (μ * x) * g₂₁ x) * u₁ x * u₂ x +
      2 * p₂ * Real.exp (μ * x) * g₂₂ x * u₂ x ^ 2) s := by fun_prop

private lemma continuousOn_flux_expr {s : Set ℝ} (p₁ p₂ μ : ℝ) {l₁ l₂ u₁ u₂ : ℝ → ℝ}
    (hl₁ : ContinuousOn l₁ s) (hl₂ : ContinuousOn l₂ s)
    (hu₁ : ContinuousOn u₁ s) (hu₂ : ContinuousOn u₂ s) :
    ContinuousOn (fun x ↦ p₁ * Real.exp (-μ * x) * l₁ x * u₁ x ^ 2 +
      p₂ * Real.exp (μ * x) * l₂ x * u₂ x ^ 2) s := by fun_prop

private lemma continuousOn_flux_deriv_expr {s : Set ℝ} (p₁ p₂ μ : ℝ)
    {l₁ l₂ dl₁ dl₂ u₁ u₂ du₁ du₂ : ℝ → ℝ}
    (hl₁ : ContinuousOn l₁ s) (hl₂ : ContinuousOn l₂ s)
    (hdl₁ : ContinuousOn dl₁ s) (hdl₂ : ContinuousOn dl₂ s)
    (hu₁ : ContinuousOn u₁ s) (hu₂ : ContinuousOn u₂ s)
    (hdu₁ : ContinuousOn du₁ s) (hdu₂ : ContinuousOn du₂ s) :
    ContinuousOn (fun x ↦
      ((-μ * p₁ * Real.exp (-μ * x) * l₁ x + p₁ * Real.exp (-μ * x) * dl₁ x) * u₁ x ^ 2 +
        2 * p₁ * Real.exp (-μ * x) * l₁ x * u₁ x * du₁ x) +
      ((μ * p₂ * Real.exp (μ * x) * l₂ x + p₂ * Real.exp (μ * x) * dl₂ x) * u₂ x ^ 2 +
        2 * p₂ * Real.exp (μ * x) * l₂ x * u₂ x * du₂ x)) s := by fun_prop

private lemma hasDerivWithinAt_lyapunovFunctional_leibniz {L : ℝ} (p₁ p₂ μ : ℝ) {e₁ e₂ : ℝ × ℝ → ℝ}
    (hL : 0 < L) (he₁ : ContDiffOn ℝ 1 e₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (he₂ : ContDiffOn ℝ 1 e₂ (Set.Icc 0 L ×ˢ Set.Ici 0)) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt
      (fun τ ↦ lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, τ)) (fun x ↦ e₂ (x, τ)))
      (∫ x in (0 : ℝ)..L,
        (2 * p₁ * Real.exp (-μ * x) * e₁ (x, t) * derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) t +
         2 * p₂ * Real.exp (μ * x) * e₂ (x, t) * derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) t))
      (Set.Ici 0) t := by
  set S := Set.Icc 0 L ×ˢ Set.Ici (0 : ℝ); set T := t + 1
  have ht_nonneg : 0 ≤ t := ht
  have hsub : Set.Icc 0 L ×ˢ Set.Icc 0 T ⊆ S := Set.prod_mono Subset.rfl Set.Icc_subset_Ici_self
  set F : ℝ → ℝ → ℝ := fun x τ ↦
    p₁ * Real.exp (-μ * x) * e₁ (x, τ) ^ 2 + p₂ * Real.exp (μ * x) * e₂ (x, τ) ^ 2
  set Ft : ℝ → ℝ → ℝ := fun x τ ↦
    2 * p₁ * Real.exp (-μ * x) * e₁ (x, τ) * derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) τ +
      2 * p₂ * Real.exp (μ * x) * e₂ (x, τ) * derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) τ
  have ce₁ := he₁.continuousOn; have ce₂ := he₂.continuousOn
  have de₁ := continuousOn_derivWithin_snd hL he₁; have de₂ := continuousOn_derivWithin_snd hL he₂
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    (by dsimp [Function.uncurry, F]; fun_prop : ContinuousOn (Function.uncurry F) S).mono hsub
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Set.Icc 0 L ×ˢ Set.Icc 0 T) :=
    (by dsimp [Function.uncurry, Ft]; fun_prop : ContinuousOn (Function.uncurry Ft) S).mono hsub
  have hF_deriv : ∀ x ∈ Set.Icc 0 L, ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ F x s) (Ft x τ) (Set.Icc 0 T) τ := by
    intro x hx τ hτ
    have hd1 := (hasDerivWithinAt_derivWithin_snd he₁ hx hτ.1).mono
      (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)
    have hd2 := (hasDerivWithinAt_derivWithin_snd he₂ hx hτ.1).mono
      (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)
    have hsq1 : HasDerivWithinAt (fun s ↦ e₁ (x, s) ^ 2)
        (2 * e₁ (x, τ) * derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) τ) (Set.Icc 0 T) τ :=
      ((hd1.mul hd1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (e₁ (x, s)))
        (sq (e₁ (x, τ)))).congr_deriv (by ring)
    have hsq2 : HasDerivWithinAt (fun s ↦ e₂ (x, s) ^ 2)
        (2 * e₂ (x, τ) * derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) τ) (Set.Icc 0 T) τ :=
      ((hd2.mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (e₂ (x, s)))
        (sq (e₂ (x, τ)))).congr_deriv (by ring)
    exact ((hsq1.const_mul (p₁ * Real.exp (-μ * x))).add
      (hsq2.const_mul (p₂ * Real.exp (μ * x)))).congr_deriv (by dsimp [Ft]; ring)
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont hFt_cont hF_deriv ⟨le_rfl, hL.le⟩ ⟨ht_nonneg, by linarith⟩
    (Eventually.of_forall fun _ ↦ ⟨hL.le, le_rfl⟩) (hasDerivWithinAt_const t (Set.Icc 0 T) L)
  have hleib' : HasDerivWithinAt
      (fun τ ↦ lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, τ)) (fun x ↦ e₂ (x, τ)))
      (∫ x in (0 : ℝ)..L, Ft x t) (Set.Icc 0 T) t := by
    simpa only [← lyapunovFunctional_def, F] using hleib.congr_deriv (by ring)
  exact hasDerivWithinAt_Ici_of_Icc_add_one hleib'

private lemma continuousOn_dissipation_quadForm {L : ℝ} (p₁ p₂ μ : ℝ)
    {Λ₁ Λ₂ Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ e₁ e₂ : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hΛ₁ : ContDiffOn ℝ 1 Λ₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΛ₂ : ContDiffOn ℝ 1 Λ₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₁₁ : ContinuousOn Γ₁₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₁₂ : ContinuousOn Γ₁₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₂₁ : ContinuousOn Γ₂₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₂₂ : ContinuousOn Γ₂₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (he₁ : ContDiffOn ℝ 1 e₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (he₂ : ContDiffOn ℝ 1 e₂ (Set.Icc 0 L ×ˢ Set.Ici 0)) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    ContinuousOn (fun x ↦ ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
      (dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
        (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x)
        (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x)
        !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x *ᵥ ![e₁ (x, t), e₂ (x, t)]))
      (Set.Icc 0 L) := by
  refine (continuousOn_quad_poly p₁ p₂ μ
    (slice_continuousOn hΛ₁.continuousOn ht) (slice_continuousOn hΛ₂.continuousOn ht)
    (slice_continuousOn (continuousOn_derivWithin_fst hL hΛ₁) ht)
    (slice_continuousOn (continuousOn_derivWithin_fst hL hΛ₂) ht)
    (slice_continuousOn hΓ₁₁ ht) (slice_continuousOn hΓ₁₂ ht)
    (slice_continuousOn hΓ₂₁ ht) (slice_continuousOn hΓ₂₂ ht)
    (slice_continuousOn he₁.continuousOn ht) (slice_continuousOn he₂.continuousOn ht)).congr
    fun x _ ↦ ?_
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

end StripPartials

/-- Differentiation under the integral sign of `lyapunovFunctional` along $C^1$ solutions of the
linear $2 \times 2$ hyperbolic PDE on $[0, L] \times [0, \infty)$, before integration by parts. -/
theorem hasDerivWithinAt_lyapunovFunctional_pde_raw {L : ℝ} (p₁ p₂ μ : ℝ)
    {Λ₁ Λ₂ Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ e₁ e₂ : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hΛ₁ : ContinuousOn Λ₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΛ₂ : ContinuousOn Λ₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₁₁ : ContinuousOn Γ₁₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₁₂ : ContinuousOn Γ₁₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₂₁ : ContinuousOn Γ₂₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₂₂ : ContinuousOn Γ₂₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (he₁ : ContDiffOn ℝ 1 e₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (he₂ : ContDiffOn ℝ 1 e₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hpde₁ : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0,
      derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) t +
        Λ₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x +
        Γ₁₁ (x, t) * e₁ (x, t) + Γ₁₂ (x, t) * e₂ (x, t) = 0)
    (hpde₂ : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0,
      derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) t +
        Λ₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x +
        Γ₂₁ (x, t) * e₁ (x, t) + Γ₂₂ (x, t) * e₂ (x, t) = 0) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt
      (fun τ ↦ lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, τ)) (fun x ↦ e₂ (x, τ)))
      ((2 * ∫ x in (0 : ℝ)..L,
          ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ (lyapunovWeightMatrix p₁ p₂ μ x *ᵥ
            ![-Λ₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x,
              -Λ₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x])) -
        ∫ x in (0 : ℝ)..L,
          ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
            ((lyapunovWeightMatrix p₁ p₂ μ x * !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] +
              (!![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)])ᵀ *
                lyapunovWeightMatrix p₁ p₂ μ x) *ᵥ ![e₁ (x, t), e₂ (x, t)]))
      (Set.Ici 0) t := by
  refine (hasDerivWithinAt_lyapunovFunctional_leibniz p₁ p₂ μ hL he₁ he₂ ht).congr_deriv ?_
  set g₁ : ℝ → ℝ := fun x ↦ ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ (lyapunovWeightMatrix p₁ p₂ μ x *ᵥ
    ![-Λ₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x,
      -Λ₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x])
  set g₂ : ℝ → ℝ := fun x ↦ ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
    ((lyapunovWeightMatrix p₁ p₂ μ x * !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] +
      (!![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)])ᵀ *
        lyapunovWeightMatrix p₁ p₂ μ x) *ᵥ ![e₁ (x, t), e₂ (x, t)])
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 L) := by
    refine (continuousOn_transport_pair p₁ p₂ μ (slice_continuousOn hΛ₁ ht)
      (slice_continuousOn hΛ₂ ht) (slice_continuousOn he₁.continuousOn ht)
      (slice_continuousOn he₂.continuousOn ht)
      (slice_continuousOn (continuousOn_derivWithin_fst hL he₁) ht)
      (slice_continuousOn (continuousOn_derivWithin_fst hL he₂) ht)).congr fun x _ ↦ ?_
    simp [g₁, lyapunovWeightMatrix_def, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; ring
  have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 L) := by
    refine (continuousOn_coupling_quad p₁ p₂ μ (slice_continuousOn hΓ₁₁ ht)
      (slice_continuousOn hΓ₁₂ ht) (slice_continuousOn hΓ₂₁ ht) (slice_continuousOn hΓ₂₂ ht)
      (slice_continuousOn he₁.continuousOn ht) (slice_continuousOn he₂.continuousOn ht)).congr
      fun x _ ↦ ?_
    simp [g₂, lyapunovWeightMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; ring
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hg₁_cont.intervalIntegrable_of_Icc hL.le).const_mul 2)
      (hg₂_cont.intervalIntegrable_of_Icc hL.le)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hL.le] at hx
  have het₁ : derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) t =
      -Λ₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x -
      Γ₁₁ (x, t) * e₁ (x, t) - Γ₁₂ (x, t) * e₂ (x, t) := by linarith [hpde₁ x hx t ht]
  have het₂ : derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) t =
      -Λ₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x -
      Γ₂₁ (x, t) * e₁ (x, t) - Γ₂₂ (x, t) * e₂ (x, t) := by linarith [hpde₂ x hx t ht]
  simp [g₁, g₂, het₁, het₂, lyapunovWeightMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]; ring

/-- Exact Leibniz and spatial integration-by-parts identity for `lyapunovFunctional` along $C^1$
solutions of the linear $2 \times 2$ hyperbolic PDE on $[0, L] \times [0, \infty)$ ($0 < L$) with
boundary conditions $e_1(0, t) = -a(t) e_2(0, t)$ and $e_2(L, t) = -b(t) e_1(L, t)$. -/
theorem hasDerivWithinAt_lyapunovFunctional_ibp {L : ℝ} (p₁ p₂ μ : ℝ)
    {Λ₁ Λ₂ Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ e₁ e₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} (hL : 0 < L)
    (hΛ₁ : ContDiffOn ℝ 1 Λ₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΛ₂ : ContDiffOn ℝ 1 Λ₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₁₁ : ContinuousOn Γ₁₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₁₂ : ContinuousOn Γ₁₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₂₁ : ContinuousOn Γ₂₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hΓ₂₂ : ContinuousOn Γ₂₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (he₁ : ContDiffOn ℝ 1 e₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (he₂ : ContDiffOn ℝ 1 e₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
    (hpde₁ : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0,
      derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) t +
        Λ₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x +
        Γ₁₁ (x, t) * e₁ (x, t) + Γ₁₂ (x, t) * e₂ (x, t) = 0)
    (hpde₂ : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0,
      derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) t +
        Λ₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x +
        Γ₂₁ (x, t) * e₁ (x, t) + Γ₂₂ (x, t) * e₂ (x, t) = 0)
    (hbc₀ : ∀ t ∈ Set.Ici 0, e₁ (0, t) = -a t * e₂ (0, t))
    (hbcL : ∀ t ∈ Set.Ici 0, e₂ (L, t) = -b t * e₁ (L, t)) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt
      (fun τ ↦ lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, τ)) (fun x ↦ e₂ (x, τ)))
      ((p₁ * Λ₁ (0, t) * a t ^ 2 + p₂ * Λ₂ (0, t)) * e₂ (0, t) ^ 2 -
        (p₁ * Λ₁ (L, t) * Real.exp (-μ * L) + p₂ * Λ₂ (L, t) * Real.exp (μ * L) * b t ^ 2) *
          e₁ (L, t) ^ 2 -
        ∫ x in (0 : ℝ)..L, ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
          (dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
            (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x)
            (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x)
            !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x *ᵥ ![e₁ (x, t), e₂ (x, t)]))
      (Set.Ici 0) t := by
  refine (hasDerivWithinAt_lyapunovFunctional_leibniz p₁ p₂ μ hL he₁ he₂ ht).congr_deriv ?_
  set flux : ℝ → ℝ := fun x ↦
    p₁ * Real.exp (-μ * x) * Λ₁ (x, t) * e₁ (x, t) ^ 2 +
      p₂ * Real.exp (μ * x) * Λ₂ (x, t) * e₂ (x, t) ^ 2
  set flux' : ℝ → ℝ := fun x ↦
    ((-μ * p₁ * Real.exp (-μ * x) * Λ₁ (x, t) +
        p₁ * Real.exp (-μ * x) * derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x) * e₁ (x, t) ^ 2 +
      2 * p₁ * Real.exp (-μ * x) * Λ₁ (x, t) * e₁ (x, t) *
        derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x) +
    ((μ * p₂ * Real.exp (μ * x) * Λ₂ (x, t) +
        p₂ * Real.exp (μ * x) * derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x) * e₂ (x, t) ^ 2 +
      2 * p₂ * Real.exp (μ * x) * Λ₂ (x, t) * e₂ (x, t) *
        derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x)
  set rq : ℝ → ℝ := fun x ↦ ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
    (dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
      (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x)
      (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x)
      !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x *ᵥ ![e₁ (x, t), e₂ (x, t)])
  have hflux_cont : ContinuousOn flux (Set.Icc 0 L) :=
    continuousOn_flux_expr p₁ p₂ μ (slice_continuousOn hΛ₁.continuousOn ht)
      (slice_continuousOn hΛ₂.continuousOn ht) (slice_continuousOn he₁.continuousOn ht)
      (slice_continuousOn he₂.continuousOn ht)
  have hflux'_cont : ContinuousOn flux' (Set.Icc 0 L) :=
    continuousOn_flux_deriv_expr p₁ p₂ μ (slice_continuousOn hΛ₁.continuousOn ht)
      (slice_continuousOn hΛ₂.continuousOn ht)
      (slice_continuousOn (continuousOn_derivWithin_fst hL hΛ₁) ht)
      (slice_continuousOn (continuousOn_derivWithin_fst hL hΛ₂) ht)
      (slice_continuousOn he₁.continuousOn ht) (slice_continuousOn he₂.continuousOn ht)
      (slice_continuousOn (continuousOn_derivWithin_fst hL he₁) ht)
      (slice_continuousOn (continuousOn_derivWithin_fst hL he₂) ht)
  have hflux_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt flux (flux' x) x := by
    intro x hx
    have hx_Icc : x ∈ Set.Icc 0 L := Ioo_subset_Icc_self hx
    have hnhds : Set.Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hd_exp1 : HasDerivAt (fun y ↦ p₁ * Real.exp (-μ * y)) (-μ * p₁ * Real.exp (-μ * x)) x :=
      (((hasDerivAt_id' x).const_mul (-μ)).exp.const_mul p₁).congr_deriv (by ring)
    have hd_exp2 : HasDerivAt (fun y ↦ p₂ * Real.exp (μ * y)) (μ * p₂ * Real.exp (μ * x)) x :=
      (((hasDerivAt_id' x).const_mul μ).exp.const_mul p₂).congr_deriv (by ring)
    have hd_Λ₁ := (hasDerivWithinAt_derivWithin_fst hL hΛ₁ hx_Icc ht).hasDerivAt hnhds
    have hd_Λ₂ := (hasDerivWithinAt_derivWithin_fst hL hΛ₂ hx_Icc ht).hasDerivAt hnhds
    have hd_e₁ := (hasDerivWithinAt_derivWithin_fst hL he₁ hx_Icc ht).hasDerivAt hnhds
    have hd_e₂ := (hasDerivWithinAt_derivWithin_fst hL he₂ hx_Icc ht).hasDerivAt hnhds
    have hsq1 : HasDerivAt (fun y ↦ e₁ (y, t) ^ 2)
        (2 * e₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x) x :=
      ((hd_e₁.mul hd_e₁).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ sq (e₁ (y, t)))).congr_deriv (by ring)
    have hsq2 : HasDerivAt (fun y ↦ e₂ (y, t) ^ 2)
        (2 * e₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x) x :=
      ((hd_e₂.mul hd_e₂).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ sq (e₂ (y, t)))).congr_deriv (by ring)
    exact (((hd_exp1.mul hd_Λ₁).mul hsq1).add ((hd_exp2.mul hd_Λ₂).mul hsq2)).congr_deriv
      (by dsimp [flux']; ring)
  have hrq_cont := continuousOn_dissipation_quadForm p₁ p₂ μ hL hΛ₁ hΛ₂
    hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂ ht
  have hcongr : ∫ x in (0 : ℝ)..L,
      (2 * p₁ * Real.exp (-μ * x) * e₁ (x, t) * derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) t +
       2 * p₂ * Real.exp (μ * x) * e₂ (x, t) * derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) t) =
      ∫ x in (0 : ℝ)..L, ((-flux') x - rq x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL.le] at hx
    have het₁ : derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) t =
        -Λ₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x -
        Γ₁₁ (x, t) * e₁ (x, t) - Γ₁₂ (x, t) * e₂ (x, t) := by linarith [hpde₁ x hx t ht]
    have het₂ : derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) t =
        -Λ₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x -
        Γ₂₁ (x, t) * e₁ (x, t) - Γ₂₂ (x, t) * e₂ (x, t) := by linarith [hpde₂ x hx t ht]
    simp [flux', rq, het₁, het₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hint_neg : ∫ x in (0 : ℝ)..L, (-flux') x = -(flux L - flux 0) := by
    change ∫ x in (0 : ℝ)..L, -flux' x = -(flux L - flux 0)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
      hflux_cont hflux_deriv (hflux'_cont.intervalIntegrable_of_Icc hL.le)]
  rw [hcongr, intervalIntegral.integral_sub (hflux'_cont.intervalIntegrable_of_Icc hL.le).neg
    (hrq_cont.intervalIntegrable_of_Icc hL.le), hint_neg]
  have hflux0 : flux 0 = (p₁ * Λ₁ (0, t) * a t ^ 2 + p₂ * Λ₂ (0, t)) * e₂ (0, t) ^ 2 := by
    simp only [flux, hbc₀ t ht, mul_zero, Real.exp_zero, mul_one]; ring
  have hfluxL : flux L = (p₁ * Λ₁ (L, t) * Real.exp (-μ * L) +
      p₂ * Λ₂ (L, t) * Real.exp (μ * L) * b t ^ 2) * e₁ (L, t) ^ 2 := by
    simp only [flux, hbcL t ht]; ring
  linarith

/-! ### 3. Differential Lyapunov Dissipation and Exponential $L^2$ Stability -/

section HyperbolicDissipation

variable {L p₁ p₂ μ δ : ℝ} {Λ₁ Λ₂ Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ e₁ e₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ}
  (hL : 0 < L) (hp₁ : 0 < p₁)
  (hΛ₁ : ContDiffOn ℝ 1 Λ₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (hΛ₂ : ContDiffOn ℝ 1 Λ₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (hΛ₁_pos : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0, 0 < Λ₁ (x, t))
  (hΛ₂_neg : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0, Λ₂ (x, t) < 0)
  (hΓ₁₁ : ContinuousOn Γ₁₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (hΓ₁₂ : ContinuousOn Γ₁₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (hΓ₂₁ : ContinuousOn Γ₂₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (hΓ₂₂ : ContinuousOn Γ₂₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (he₁ : ContDiffOn ℝ 1 e₁ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (he₂ : ContDiffOn ℝ 1 e₂ (Set.Icc 0 L ×ˢ Set.Ici 0))
  (hpde₁ : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0,
    derivWithin (fun s ↦ e₁ (x, s)) (Set.Ici 0) t +
      Λ₁ (x, t) * derivWithin (fun y ↦ e₁ (y, t)) (Set.Icc 0 L) x +
      Γ₁₁ (x, t) * e₁ (x, t) + Γ₁₂ (x, t) * e₂ (x, t) = 0)
  (hpde₂ : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0,
    derivWithin (fun s ↦ e₂ (x, s)) (Set.Ici 0) t +
      Λ₂ (x, t) * derivWithin (fun y ↦ e₂ (y, t)) (Set.Icc 0 L) x +
      Γ₂₁ (x, t) * e₁ (x, t) + Γ₂₂ (x, t) * e₂ (x, t) = 0)
  (hbc₀ : ∀ t ∈ Set.Ici 0, e₁ (0, t) = -a t * e₂ (0, t))
  (hbcL : ∀ t ∈ Set.Ici 0, e₂ (L, t) = -b t * e₁ (L, t))
  (ha_eq : ∀ t ∈ Set.Ici 0, a t = -Λ₂ (0, t) / Λ₁ (0, t))
  (hcond₁ : ∀ t ∈ Set.Ici 0, |Λ₂ (0, t)| / Λ₁ (0, t) ≤ p₂ / p₁)
  (hcond₂ : ∀ t ∈ Set.Ici 0,
    Real.exp (2 * μ * L) * (p₂ * |Λ₂ (L, t)| / (p₁ * Λ₁ (L, t))) * b t ^ 2 ≤ 1)
  (hR_psd : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ici 0,
    (dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
      (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x)
      (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x)
      !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x -
      δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef)

include hL hp₁ hΛ₁ hΛ₂ hΛ₁_pos hΛ₂_neg hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂
  hpde₁ hpde₂ hbc₀ hbcL ha_eq hcond₁ hcond₂ hR_psd

/-- Differential Lyapunov dissipation inequality $\frac{\mathrm{d}\mathcal{V}}{\mathrm{d}t} \le
-\delta \|z(\cdot, t)\|_{L^2}^2$ on $[0, \infty)$. -/
theorem derivWithin_lyapunovFunctional_le_neg_mul_spatialL2Norm_sq {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin
        (fun τ ↦ lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, τ)) (fun x ↦ e₂ (x, τ)))
        (Set.Ici 0) t ≤
      -δ * spatialL2Norm L (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t)) ^ 2 := by
  have hibp := hasDerivWithinAt_lyapunovFunctional_ibp p₁ p₂ μ hL hΛ₁ hΛ₂
    hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂ hpde₁ hpde₂ hbc₀ hbcL ht
  rw [hibp.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hb₀ := left_boundary_flux_nonpos (e₂₀ := e₂ (0, t)) hp₁
    (hΛ₁_pos 0 ⟨le_rfl, hL.le⟩ t ht) (hΛ₂_neg 0 ⟨le_rfl, hL.le⟩ t ht) (ha_eq t ht) (hcond₁ t ht)
  have hbL := right_boundary_flux_nonneg (e₁L := e₁ (L, t)) hp₁
    (hΛ₁_pos L ⟨hL.le, le_rfl⟩ t ht) (hΛ₂_neg L ⟨hL.le, le_rfl⟩ t ht) (hcond₂ t ht)
  have he₁_s := slice_continuousOn he₁.continuousOn ht
  have he₂_s := slice_continuousOn he₂.continuousOn ht
  rw [spatialL2Norm_sq_eq_integral hL.le he₁_s he₂_s]
  have hrq_cont := continuousOn_dissipation_quadForm p₁ p₂ μ hL hΛ₁ hΛ₂
    hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂ ht
  have hint_bound : δ * ∫ x in (0 : ℝ)..L, (e₁ (x, t) ^ 2 + e₂ (x, t) ^ 2) ≤
      ∫ x in (0 : ℝ)..L, ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
        (dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
          (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x)
          (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x)
          !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x *ᵥ ![e₁ (x, t), e₂ (x, t)]) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le
      ((continuousOn_const.mul ((he₁_s.pow 2).add (he₂_s.pow 2))).intervalIntegrable_of_Icc hL.le)
      (hrq_cont.intervalIntegrable_of_Icc hL.le) fun x hx ↦ ?_
    have hpsd := (hR_psd x hx t ht).dotProduct_mulVec_nonneg ![e₁ (x, t), e₂ (x, t)]
    have hquad : star ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
        ((dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
          (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x)
          (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x)
          !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x -
          δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![e₁ (x, t), e₂ (x, t)]) =
        ![e₁ (x, t), e₂ (x, t)] ⬝ᵥ
          (dissipationMatrix p₁ p₂ μ (Λ₁ (x, t)) (Λ₂ (x, t))
            (derivWithin (fun y ↦ Λ₁ (y, t)) (Set.Icc 0 L) x)
            (derivWithin (fun y ↦ Λ₂ (y, t)) (Set.Icc 0 L) x)
            !![Γ₁₁ (x, t), Γ₁₂ (x, t); Γ₂₁ (x, t), Γ₂₂ (x, t)] x *ᵥ ![e₁ (x, t), e₂ (x, t)]) -
        δ * (e₁ (x, t) ^ 2 + e₂ (x, t) ^ 2) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct, Fin.sum_univ_two]; ring
    linarith
  linarith

/-- Proportional differential Lyapunov inequality $\frac{\mathrm{d}\mathcal{V}}{\mathrm{d}t} \le
-(\delta / M) \mathcal{V}(t)$ on $[0, \infty)$. -/
theorem derivWithin_lyapunovFunctional_le_neg_div_mul (hp₂ : 0 < p₂) (hδ : 0 ≤ δ)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin
        (fun τ ↦ lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, τ)) (fun x ↦ e₂ (x, τ)))
        (Set.Ici 0) t ≤
      -(δ / lyapunovMaxWeight L p₁ p₂ μ) *
        lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t)) := by
  have hd := derivWithin_lyapunovFunctional_le_neg_mul_spatialL2Norm_sq hL hp₁ hΛ₁ hΛ₂
    hΛ₁_pos hΛ₂_neg hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂ hpde₁ hpde₂ hbc₀ hbcL ha_eq hcond₁ hcond₂
    hR_psd ht
  have hV_upper := lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq
    (μ := μ) hL.le hp₁ hp₂ (slice_continuousOn he₁.continuousOn ht)
    (slice_continuousOn he₂.continuousOn ht)
  have hM_pos : 0 < lyapunovMaxWeight L p₁ p₂ μ := lyapunovMaxWeight_pos L p₂ μ hp₁
  have hmul := mul_le_mul_of_nonneg_left hV_upper (div_nonneg hδ hM_pos.le)
  have hcancel : (δ / lyapunovMaxWeight L p₁ p₂ μ) *
      (lyapunovMaxWeight L p₁ p₂ μ *
        spatialL2Norm L (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t)) ^ 2) =
      δ * spatialL2Norm L (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t)) ^ 2 := by
    field_simp [hM_pos.ne']
  linarith

/-- Grönwall exponential decay $\mathcal{V}(t) \le e^{-(\delta / M) t} \mathcal{V}(0)$ on
$[0, \infty)$. -/
theorem lyapunovFunctional_le_exp_mul_init (hp₂ : 0 < p₂) (hδ : 0 ≤ δ) {t : ℝ} (ht : 0 ≤ t) :
    lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t)) ≤
      Real.exp (-(δ / lyapunovMaxWeight L p₁ p₂ μ) * t) *
        lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, 0)) (fun x ↦ e₂ (x, 0)) := by
  set V : ℝ → ℝ := fun τ ↦ lyapunovFunctional L p₁ p₂ μ (fun x ↦ e₁ (x, τ)) (fun x ↦ e₂ (x, τ))
  set K : ℝ := -(δ / lyapunovMaxWeight L p₁ p₂ μ)
  have hhasDeriv : ∀ τ ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt V (derivWithin V (Set.Ici 0) τ) (Set.Ici 0) τ := fun τ hτ ↦ by
    have hibp := hasDerivWithinAt_lyapunovFunctional_ibp p₁ p₂ μ hL hΛ₁ hΛ₂
      hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂ hpde₁ hpde₂ hbc₀ hbcL hτ
    rwa [hibp.derivWithin (uniqueDiffOn_Ici 0 τ hτ)]
  have hV_Ici : ContinuousOn V (Set.Ici 0) := fun τ hτ ↦ (hhasDeriv τ hτ).continuousWithinAt
  have hright : ∀ τ ∈ Set.Ico 0 t,
      HasDerivWithinAt V (derivWithin V (Set.Ici 0) τ) (Set.Ici τ) τ := fun τ hτ ↦
    (hhasDeriv τ hτ.1).mono (Set.Ici_subset_Ici.mpr hτ.1)
  have hbound : ∀ τ ∈ Set.Ico 0 t, derivWithin V (Set.Ici 0) τ ≤ K * V τ + 0 := fun τ hτ ↦ by
    rw [add_zero]
    exact derivWithin_lyapunovFunctional_le_neg_div_mul hL hp₁ hΛ₁ hΛ₂
      hΛ₁_pos hΛ₂_neg hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂ hpde₁ hpde₂ hbc₀ hbcL ha_eq hcond₁ hcond₂
      hR_psd hp₂ hδ hτ.1
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (hV_Ici.mono Set.Icc_subset_Ici_self)
    (fun τ hτ _ hr ↦ (hright τ hτ).liminf_right_slope_le hr) le_rfl hbound t ⟨ht, le_rfl⟩
  rwa [sub_zero, gronwallBound_ε0, mul_comm] at hgron

/-- Exponential $L^2$ stability estimate
$\|z(\cdot, t)\|_{L^2} \le \sqrt{M / m}\,e^{-(\delta / (2 M)) t}\,\|z(\cdot, 0)\|_{L^2}$ for
$t \ge 0$. -/
theorem spatialL2Norm_le_sqrt_mul_exp_mul_init (hp₂ : 0 < p₂) (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    spatialL2Norm L (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t)) ≤
      Real.sqrt (lyapunovMaxWeight L p₁ p₂ μ / lyapunovMinWeight L p₁ p₂ μ) *
        Real.exp (-(δ / (2 * lyapunovMaxWeight L p₁ p₂ μ)) * t) *
        spatialL2Norm L (fun x ↦ e₁ (x, 0)) (fun x ↦ e₂ (x, 0)) := by
  set m := lyapunovMinWeight L p₁ p₂ μ; set M := lyapunovMaxWeight L p₁ p₂ μ
  set Nt := spatialL2Norm L (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t))
  set N0 := spatialL2Norm L (fun x ↦ e₁ (x, 0)) (fun x ↦ e₂ (x, 0))
  have hm : 0 < m := lyapunovMinWeight_pos L μ hp₁ hp₂
  have hM : 0 < M := lyapunovMaxWeight_pos L p₂ μ hp₁
  have hlow := lyapunovMinWeight_mul_spatialL2Norm_sq_le (μ := μ) hL.le hp₁ hp₂
    (slice_continuousOn he₁.continuousOn ht) (slice_continuousOn he₂.continuousOn ht)
  have hhigh := lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq
    (μ := μ) hL.le hp₁ hp₂ (slice_continuousOn he₁.continuousOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
    (slice_continuousOn he₂.continuousOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
  have hdecay := lyapunovFunctional_le_exp_mul_init hL hp₁ hΛ₁ hΛ₂
    hΛ₁_pos hΛ₂_neg hΓ₁₁ hΓ₁₂ hΓ₂₁ hΓ₂₂ he₁ he₂ hpde₁ hpde₂ hbc₀ hbcL ha_eq hcond₁ hcond₂
    hR_psd hp₂ hδ.le ht
  have hVt_le : m * Nt ^ 2 ≤ Real.exp (-(δ / M) * t) * (M * N0 ^ 2) :=
    hlow.trans (hdecay.trans (mul_le_mul_of_nonneg_left hhigh (Real.exp_pos _).le))
  have hNt_sq : Nt ^ 2 ≤ (M / m) * Real.exp (-(δ / M) * t) * N0 ^ 2 :=
    ((le_div_iff₀' hm).mpr hVt_le).trans_eq (by ring)
  set B := Real.sqrt (M / m) * Real.exp (-(δ / (2 * M)) * t) * N0
  have hN0_nonneg : 0 ≤ N0 := spatialL2Norm_nonneg L _ _
  have hB_nonneg : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = (M / m) * Real.exp (-(δ / M) * t) * N0 ^ 2 := by
    dsimp [B]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hexp_arg : ((2 : ℕ) : ℝ) * (-(δ / (2 * M)) * t) = -(δ / M) * t := by ring
    rw [hexp_arg]
  have hsq_le : Nt ^ 2 ≤ B ^ 2 := hNt_sq.trans_eq hB_sq.symm
  nlinarith [spatialL2Norm_nonneg L (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t))]

end HyperbolicDissipation

/-- Non-vacuity witness: explicit smooth non-zero travelling-wave eigenmode on
$[0, 1] \times [0, \infty)$ satisfying all PDE, boundary, and matrix dissipation hypotheses of
`spatialL2Norm_le_sqrt_mul_exp_mul_init` simultaneously. -/
theorem exists_nonzero_hyperbolic_lyapunov_decay_witness :
    ∃ (e₁ e₂ : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 1 e₁ (Set.Icc 0 1 ×ˢ Set.Ici 0) ∧
      ContDiffOn ℝ 1 e₂ (Set.Icc 0 1 ×ˢ Set.Ici 0) ∧
      0 < spatialL2Norm 1 (fun x ↦ e₁ (x, 0)) (fun x ↦ e₂ (x, 0)) ∧
      ∀ t : ℝ, 0 ≤ t →
        spatialL2Norm 1 (fun x ↦ e₁ (x, t)) (fun x ↦ e₂ (x, t)) ≤
          Real.sqrt (lyapunovMaxWeight 1 1 1 1 / lyapunovMinWeight 1 1 1 1) *
            Real.exp (-(Real.exp (-1) / (2 * lyapunovMaxWeight 1 1 1 1)) * t) *
            spatialL2Norm 1 (fun x ↦ e₁ (x, 0)) (fun x ↦ e₂ (x, 0)) := by
  set e₁ : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2 : ℝ) * Real.exp (p.1 / 2 - p.2)
  set e₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1 - p.2)
  have he₁_cd : ContDiff ℝ 1 e₁ := by unfold e₁; fun_prop
  have he₂_cd : ContDiff ℝ 1 e₂ := by unfold e₂; fun_prop
  have hN0_pos : 0 < spatialL2Norm 1 (fun x ↦ e₁ (x, 0)) (fun x ↦ e₂ (x, 0)) := by
    by_contra hle
    have hzero := le_antisymm (not_lt.mp hle) (spatialL2Norm_nonneg 1 _ _)
    have heq := (spatialL2Norm_eq_zero_iff_eq_zero_on one_pos
      (he₁_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (he₂_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn).mp hzero
    have h0 := (heq 0 ⟨le_rfl, zero_le_one⟩).2
    dsimp [e₂] at h0; linarith [Real.exp_pos (-0 - 0)]
  refine ⟨e₁, e₂, he₁_cd.contDiffOn, he₂_cd.contDiffOn, hN0_pos, fun t ht ↦ ?_⟩
  apply spatialL2Norm_le_sqrt_mul_exp_mul_init
    (L := 1) (p₁ := 1) (p₂ := 1) (μ := 1) (δ := Real.exp (-1))
    (Λ₁ := fun _ ↦ 2) (Λ₂ := fun _ ↦ -1)
    (Γ₁₁ := fun _ ↦ 0) (Γ₁₂ := fun _ ↦ 0) (Γ₂₁ := fun _ ↦ 0) (Γ₂₂ := fun _ ↦ 0)
    (a := fun _ ↦ 1 / 2) (b := fun _ ↦ 2 * Real.exp (-3 / 2))
    one_pos one_pos contDiffOn_const contDiffOn_const
    (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ _ ↦ by norm_num)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    he₁_cd.contDiffOn he₂_cd.contDiffOn
  · intro x hx τ hτ
    have hd_t : HasDerivWithinAt (fun s ↦ e₁ (x, s))
        (-(1 / 2 : ℝ) * Real.exp (x / 2 - τ) * (-1)) (Set.Ici 0) τ := by
      dsimp [e₁]
      exact ((((hasDerivAt_const τ (x / 2)).sub (hasDerivAt_id' τ)).exp.const_mul
        (-(1 / 2 : ℝ))).hasDerivWithinAt).congr_deriv (by dsimp; ring)
    have hd_x : HasDerivWithinAt (fun y ↦ e₁ (y, τ))
        (-(1 / 2 : ℝ) * Real.exp (x / 2 - τ) * (1 / 2)) (Set.Icc 0 1) x := by
      dsimp [e₁]
      exact (((((hasDerivAt_id' x).div_const 2).sub_const τ).exp.const_mul
        (-(1 / 2 : ℝ))).hasDerivWithinAt).congr_deriv (by ring)
    rw [hd_t.derivWithin (uniqueDiffOn_Ici 0 τ hτ),
      hd_x.derivWithin (uniqueDiffOn_Icc one_pos x hx)]; ring
  · intro x hx τ hτ
    have hd_t : HasDerivWithinAt (fun s ↦ e₂ (x, s))
        (Real.exp (-x - τ) * (-1)) (Set.Ici 0) τ := by
      dsimp [e₂]
      exact (((hasDerivAt_const τ (-x)).sub (hasDerivAt_id' τ)).exp.hasDerivWithinAt).congr_deriv
        (by dsimp; ring)
    have hd_x : HasDerivWithinAt (fun y ↦ e₂ (y, τ))
        (Real.exp (-x - τ) * (-1)) (Set.Icc 0 1) x := by
      dsimp [e₂]
      exact ((((hasDerivAt_id' x).neg).sub_const τ).exp.hasDerivWithinAt).congr_deriv (by dsimp)
    rw [hd_t.derivWithin (uniqueDiffOn_Ici 0 τ hτ),
      hd_x.derivWithin (uniqueDiffOn_Icc one_pos x hx)]; ring
  · intro τ _; simp [e₁, e₂]
  · intro τ _
    simp only [e₁, e₂]
    calc Real.exp (-1 - τ) = Real.exp ((-3 / 2 : ℝ) + (1 / 2 - τ)) := by ring_nf
      _ = Real.exp (-3 / 2) * Real.exp (1 / 2 - τ) := Real.exp_add _ _
      _ = -(2 * Real.exp (-3 / 2)) * (-(1 / 2) * Real.exp (1 / 2 - τ)) := by ring
  · intro _ _; norm_num
  · intro _ _; norm_num
  · intro _ _
    have hexp_prod : Real.exp (2 * 1 * 1) * (1 * |-1| / (1 * 2)) * (2 * Real.exp (-3 / 2)) ^ 2 =
        2 * Real.exp (-1) := by
      rw [abs_neg, abs_one, mul_pow, ← Real.exp_nat_mul]
      calc Real.exp (2 * 1 * 1) * (1 * 1 / (1 * 2)) * (2 ^ 2 * Real.exp (((2 : ℕ) : ℝ) * (-3 / 2)))
          = 2 * (Real.exp (2 * 1 * 1) * Real.exp (((2 : ℕ) : ℝ) * (-3 / 2))) := by norm_num; ring
        _ = 2 * Real.exp (2 * 1 * 1 + ((2 : ℕ) : ℝ) * (-3 / 2)) := by rw [← Real.exp_add]
        _ = 2 * Real.exp (-1) := by norm_num
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  · intro x hx _ _
    have hdx1 : derivWithin (fun _ : ℝ ↦ (2 : ℝ)) (Set.Icc 0 1) x = 0 :=
      (hasDerivWithinAt_const x (Set.Icc 0 1) (2 : ℝ)).derivWithin (uniqueDiffOn_Icc one_pos x hx)
    have hdx2 : derivWithin (fun _ : ℝ ↦ (-1 : ℝ)) (Set.Icc 0 1) x = 0 :=
      (hasDerivWithinAt_const x (Set.Icc 0 1) (-1 : ℝ)).derivWithin (uniqueDiffOn_Icc one_pos x hx)
    rw [hdx1, hdx2, posSemidef_sub_smul_one_iff_le_symmMinEig2
      (isSymm_dissipationMatrix 1 1 1 2 (-1) 0 0 !![(0 : ℝ), 0; 0, 0] x)]
    have hR_diag : dissipationMatrix 1 1 1 2 (-1) 0 0 !![(0 : ℝ), 0; 0, 0] x =
        Matrix.diagonal ![2 * Real.exp (-x), Real.exp x] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
    rw [hR_diag, symmMinEig2_diagonal]
    have hx_neg : (-1 : ℝ) ≤ -x := by linarith [hx.2]
    have hx_ge : (-1 : ℝ) ≤ x := by linarith [hx.1]
    exact le_min (by linarith [Real.exp_le_exp.mpr hx_neg, Real.exp_pos (-x)])
      (Real.exp_le_exp.mpr hx_ge)
  · exact one_pos
  · exact Real.exp_pos _
  · exact ht

end Papers.arxiv_2408_01058
