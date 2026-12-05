module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2412_11505.PrimalDual

import TauCeti.Analysis.Convex.Differentiability

/-!
# Primal-Dual Full Splitting for Linear Cone-Constrained Convex Optimization

Application of the Fast Reflected Forward–Backward primal-dual splitting algorithm to convex
optimization with linear cone constraints $\min f(x) + h(x)$ subject to $Ax - b \in -\mathcal{K}$.

## Main declarations

- `Papers.arxiv_2412_11505.conicLagrangian`: conic primal-dual Lagrangian
  $\mathcal{L}(x, \lambda) = f(x) + h(x) + \langle \lambda, Ax - b \rangle -
  \delta_{\mathcal{K}^*}(\lambda)$.
- `Papers.arxiv_2412_11505.IsConicKKT`: KKT optimality system for linear cone-constrained
  convex optimization, proved equivalent to saddle points via `isConicKKT_iff_isSaddlePoint`.
- `Papers.arxiv_2412_11505.proximalOp_charIndicator_properCone`: proximal operator of the
  characteristic indicator of a proper cone equals its metric projection.
- `Papers.arxiv_2412_11505.fastConic_convergence`: full splitting primal-dual algorithm for
  linear cone-constrained convex optimization (Algorithm 4, Theorem 3.4), including weak
  convergence and nonergodic $o(1/k)$ rates for velocities, KKT residuals, primal-dual gap,
  objective residual $|(f + h)(x_k) - (f + h)(x_*)|$, and complementarity
  $|\langle \lambda_k, Ax_k - b \rangle|$.

## Source correspondence

Anchored to `fastreflectedfb20251016.tex` (`arXiv:2412.11505`):
- Section 3.3: `conicLagrangian`, `IsConicKKT`,
  `isConicKKT_iff_isSaddlePoint`, `fastConic_convergence`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open Filter Real Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_11505

/-! ### Convex Optimization with Linear Cone Constraints (Section 3.3) -/

section ConicOptimization

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Conic primal-dual Lagrangian
$\mathcal{L}(x, \lambda) = f(x) + h(x) + \langle \lambda, Ax - b \rangle -
\delta_{\mathcal{K}^*}(\lambda)$. -/
noncomputable def conicLagrangian (f : X → EReal) (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (K : ProperCone ℝ Y) (x : X) (lam : Y) : EReal :=
  saddleFun f (VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set Y) : Set Y))
    (compositePhi h A b) x lam

omit [CompleteSpace X] in
/-- Definitional unfolding of `conicLagrangian`. -/
lemma conicLagrangian_def (f : X → EReal) (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (K : ProperCone ℝ Y) (x : X) (lam : Y) :
    conicLagrangian f h A b K x lam =
      saddleFun f (VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set Y) : Set Y))
        (compositePhi h A b) x lam := rfl

/-- KKT optimality system for linear cone-constrained convex optimization
$\min f(x) + h(x)$ s.t. $Ax - b \in -\mathcal{K}$:
$-(\nabla h(x_*) + A^* \lambda_*) \in \partial f(x_*)$ and
$Ax_* - b \in N_{\mathcal{K}^*}(\lambda_*)$. -/
def IsConicKKT (f : X → EReal) (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (K : ProperCone ℝ Y) (z : X × Y) : Prop :=
  -(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) ∈
      TauCeti.subdifferential (innerₗ X) f z.1 ∧
    A z.1 - b ∈ VariationalAnalysis.convexNormalCone
      (ProperCone.innerDual (K : Set Y) : Set Y) z.2

/-- Definitional unfolding of `IsConicKKT`. -/
lemma isConicKKT_def (f : X → EReal) (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (K : ProperCone ℝ Y) (z : X × Y) :
    IsConicKKT f h A b K z =
      (-(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) ∈
          TauCeti.subdifferential (innerₗ X) f z.1 ∧
        A z.1 - b ∈ VariationalAnalysis.convexNormalCone
          (ProperCone.innerDual (K : Set Y) : Set Y) z.2) := rfl

/-- Characterization of `IsConicKKT`. -/
@[simp, grind =] lemma isConicKKT_iff (f : X → EReal) (h : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (K : ProperCone ℝ Y) (z : X × Y) :
    IsConicKKT f h A b K z ↔
      -(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) ∈
          TauCeti.subdifferential (innerₗ X) f z.1 ∧
        A z.1 - b ∈ VariationalAnalysis.convexNormalCone
          (ProperCone.innerDual (K : Set Y) : Set Y) z.2 := Iff.rfl

/-- Proximal operator of the characteristic indicator of a closed convex cone `C` equals the
metric projection `C.proj`. -/
theorem proximalOp_charIndicator_properCone (C : ProperCone ℝ Y) {γ : ℝ} (hγ : 0 < γ)
    (z : Y) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator (C : Set Y))
      ⟨γ, hγ.le⟩ z = C.proj z := by
  have hprop :
      VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator (C : Set Y)) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨0, by simp⟩⟩
  have hconv : Convex ℝ {q : Y × ℝ | VariationalAnalysis.charIndicator (C : Set Y) q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr C.convex
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator (C : Set Y)) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr C.isClosed
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc
      (show (0 : ℝ≥0) < ⟨γ, hγ.le⟩ from hγ),
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine ⟨C.proj_mem z, fun y hy ↦ ?_⟩
  simp only [innerₗ_apply_apply, inner_smul_right, real_inner_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hγ).le (C.inner_sub_proj_le_zero hy)

omit [CompleteSpace Y] in
private lemma mem_convexNormalCone_properCone_properties (C : ProperCone ℝ Y)
    {lam v : Y} (hv : v ∈ VariationalAnalysis.convexNormalCone (C : Set Y) lam) :
    lam ∈ C ∧ ⟪lam, v⟫_ℝ = 0 ∧ ∀ μ ∈ C, ⟪μ, v⟫_ℝ ≤ 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hv
  have h0 := hv.2 0 C.zero_mem
  have h2 := hv.2 ((2 : ℝ) • lam) (C.smul_mem hv.1 zero_le_two)
  rw [zero_sub, inner_neg_right] at h0
  rw [show (2 : ℝ) • lam - lam = lam by module] at h2
  have horth : ⟪lam, v⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
  refine ⟨hv.1, horth, fun μ hμ ↦ ?_⟩
  have hadd := hv.2 (μ + lam) (C.add_mem hμ hv.1)
  rw [add_sub_cancel_right, real_inner_comm] at hadd
  exact hadd

/-- Equivalence between conic KKT solutions (`IsConicKKT`) and saddle points of
`conicLagrangian`. -/
theorem isConicKKT_iff_isSaddlePoint {f : X → EReal} {h : X → ℝ} (A : X →L[ℝ] Y) (b : Y)
    (K : ProperCone ℝ Y)
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h) (z : X × Y) :
    IsConicKKT f h A b K z ↔
      IsSaddlePoint f
        (VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set Y) : Set Y))
        (compositePhi h A b) z := by
  let Kstar := ProperCone.innerDual (K : Set Y)
  have hg_prop : VariationalAnalysis.IsProperPotential
      (VariationalAnalysis.charIndicator (Kstar : Set Y)) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨0, by simp⟩⟩
  have hg_conv : Convex ℝ
      {q : Y × ℝ | VariationalAnalysis.charIndicator (Kstar : Set Y) q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr Kstar.convex
  have hzero_iff := mem_zeroSet_saddle_iff_isSaddlePoint hf_prop hf_conv hg_prop hg_conv
    (fun lam x ↦ (hasGradientAt_compositePhi_x A b hh_diff x lam).differentiableAt)
    (fun x lam ↦ (hasGradientAt_compositePhi_y h A b x lam).differentiableAt)
    (convexOn_compositePhi_x A b hh_conv)
    (convexOn_neg_compositePhi_y h A b) z
  rw [← hzero_iff, MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  have hnorm_iff : ∀ v : Y,
      v ∈ TauCeti.subdifferential (innerₗ Y)
          (VariationalAnalysis.charIndicator (Kstar : Set Y)) z.2 ↔
        v ∈ VariationalAnalysis.convexNormalCone (Kstar : Set Y) z.2 := fun v ↦ by
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff,
      VariationalAnalysis.mem_convexNormalCone_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun μ _ ↦ by
      simp only [innerₗ_apply_apply, real_inner_comm]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (-(gradient h z.1 + ContinuousLinearMap.adjoint A z.2), A z.1 - b),
      ⟨hx, (hnorm_iff _).2 hy⟩, saddleGradOp (compositePhi h A b) (WithLp.toLp 2 z), rfl, ?_⟩
    have h1 :
        (WithLp.toLp 2 (-(gradient h z.1 + ContinuousLinearMap.adjoint A z.2), A z.1 - b) +
          saddleGradOp (compositePhi h A b) (WithLp.toLp 2 z)).fst = 0 := by
      rw [WithLp.add_fst, WithLp.toLp_fst, saddleGradOp_fst, WithLp.toLp_fst, WithLp.toLp_snd,
        gradX_compositePhi A b hh_diff]
      exact neg_add_cancel _
    have h2 :
        (WithLp.toLp 2 (-(gradient h z.1 + ContinuousLinearMap.adjoint A z.2), A z.1 - b) +
          saddleGradOp (compositePhi h A b) (WithLp.toLp 2 z)).snd = 0 := by
      rw [WithLp.add_snd, WithLp.toLp_snd, saddleGradOp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        gradY_compositePhi]
      exact add_neg_cancel _
    apply (WithLp.equiv 2 (X × Y)).injective
    ext
    · exact h1
    · exact h2
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    rw [mem_prodSubdiff_iff] at hu
    have hfst : u.fst + v.fst = 0 := by rw [← WithLp.add_fst, huv]; rfl
    have hsnd : u.snd + v.snd = 0 := by rw [← WithLp.add_snd, huv]; rfl
    have hv1 : v.fst = gradient h z.1 + ContinuousLinearMap.adjoint A z.2 := by
      rw [hv, saddleGradOp_fst, WithLp.toLp_fst, WithLp.toLp_snd, gradX_compositePhi A b hh_diff]
    have hv2 : v.snd = -(A z.1 - b) := by
      rw [hv, saddleGradOp_snd, WithLp.toLp_fst, WithLp.toLp_snd, gradY_compositePhi]
    have hu1 : u.fst = -(gradient h z.1 + ContinuousLinearMap.adjoint A z.2) :=
      eq_neg_of_add_eq_zero_left (hv1 ▸ hfst)
    have hu2 : u.snd = A z.1 - b := by
      rw [hv2, ← sub_eq_add_neg, sub_eq_zero] at hsnd; exact hsnd
    exact ⟨hu1 ▸ hu.1, (hnorm_iff _).1 (hu2 ▸ hu.2)⟩

/-- Weak convergence and nonergodic $o(1/k)$ rates of the conic primal-dual full splitting
algorithm for linear cone-constrained convex optimization $\min f(x) + h(x)$ subject to
$Ax - b \in -\mathcal{K}$. -/
theorem fastConic_convergence {f : X → EReal} {h : X → ℝ} (A : X →L[ℝ] Y) (b : Y)
    (K : ProperCone ℝ Y) (alpha c gamma L_h : ℝ)
    (halpha : 2 < alpha) (hc1 : alpha / 2 < c) (hc2 : c < alpha - 1)
    (hL_h : 0 ≤ L_h) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1 / (2 * Real.sqrt ((L_h + ‖A‖) ^ 2 + ‖A‖ ^ 2)))
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h)
    (hh_lip : ∀ x₁ x₂ : X, ‖gradient h x₁ - gradient h x₂‖ ≤ L_h * ‖x₁ - x₂‖)
    (x₀ y₁₀ w₁₀ : X) (lam₀ y₂₀ w₂₀ : Y) {xStar : X} {lamStar : Y}
    (hkkt : IsConicKKT f h A b K (xStar, lamStar)) :
    let Kstar := ProperCone.innerDual (K : Set Y)
    let p := mkCompositeFastRFBParams alpha c gamma L_h A halpha hc1 hc2
      hgamma_pos hgamma_lt
    let gInd := VariationalAnalysis.charIndicator (Kstar : Set Y)
    let Φ := compositePhi h A b
    let x := fastSaddle_x f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let lam := fastSaddle_lam f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let y₁ := fastSaddle_y1 f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let y₂ := fastSaddle_y2 f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let w₁ := fastSaddle_w1 f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let w₂ := fastSaddle_w2 f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let u := fastSaddle_u f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    let v := fastSaddle_v f gInd Φ p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
    (∀ k : ℕ, 1 ≤ k →
        y₁ k = x k + (1 - alpha / ((k : ℝ) + alpha)) • (x k - x (k - 1)) +
          (1 - c / ((k : ℝ) + alpha)) • (y₁ (k - 1) - x k) ∧
        y₂ k = lam k + (1 - alpha / ((k : ℝ) + alpha)) • (lam k - lam (k - 1)) +
          (1 - c / ((k : ℝ) + alpha)) • (y₂ (k - 1) - lam k) ∧
        w₁ k = y₁ k - (y₁ (k - 1) - x k) ∧
        w₂ k = y₂ k - (y₂ (k - 1) - lam k)) ∧
      (∀ k : ℕ,
        x (k + 1) = VariationalAnalysis.proximalOp f ⟨gamma, hgamma_pos.le⟩
          (y₁ k - gamma • gradient h (w₁ k) - gamma • ContinuousLinearMap.adjoint A (w₂ k)) ∧
        lam (k + 1) = Kstar.proj (y₂ k + gamma • (A (w₁ k) - b)) ∧
        u (k + 1) = gamma⁻¹ • y₁ k - gradient h (w₁ k) -
          ContinuousLinearMap.adjoint A (w₂ k) - gamma⁻¹ • x (k + 1) ∧
        v (k + 1) = gamma⁻¹ • y₂ k + A (w₁ k) - gamma⁻¹ • lam (k + 1) - b ∧
        u (k + 1) ∈ TauCeti.subdifferential (innerₗ X) f (x (k + 1)) ∧
        v (k + 1) ∈ VariationalAnalysis.convexNormalCone (Kstar : Set Y) (lam (k + 1))) ∧
      (∃ zHat : X × Y, IsConicKKT f h A b K zHat ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 (x k, lam k)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 zHat)))) ∧
      (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖lam k - lam (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖u k + gradient h (x k) + ContinuousLinearMap.adjoint A (lam k)‖) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖v k - A (x k) + b‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (∀ k : ℕ, 1 ≤ k →
        f (x k) ≠ ⊤ ∧ gInd (lam k) = 0 ∧ f xStar ≠ ⊤ ∧ gInd lamStar = 0 ∧
          conicLagrangian f h A b K (x k) lamStar -
              conicLagrangian f h A b K xStar (lam k) =
            ((((f (x k)).toReal + h (x k) + ⟪lamStar, A (x k) - b⟫_ℝ - (gInd lamStar).toReal) -
              ((f xStar).toReal + h xStar + ⟪lam k, A xStar - b⟫_ℝ -
                (gInd (lam k)).toReal) : ℝ) : EReal)) ∧
      (fun k : ℕ ↦
        ((f (x k)).toReal + h (x k) + ⟪lamStar, A (x k) - b⟫_ℝ - (gInd lamStar).toReal) -
          ((f xStar).toReal + h xStar + ⟪lam k, A xStar - b⟫_ℝ - (gInd (lam k)).toReal)) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ |((f (x k)).toReal + h (x k)) - ((f xStar).toReal + h xStar)|) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ |⟪lam k, A (x k) - b⟫_ℝ|) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  let Kstar := ProperCone.innerDual (K : Set Y)
  let p := mkCompositeFastRFBParams alpha c gamma L_h A halpha hc1 hc2
    hgamma_pos hgamma_lt
  let gInd := VariationalAnalysis.charIndicator (Kstar : Set Y)
  have hg_prop : VariationalAnalysis.IsProperPotential gInd :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨0, by simp [gInd]⟩⟩
  have hg_conv : Convex ℝ {q : Y × ℝ | gInd q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr Kstar.convex
  have hg_lsc : LowerSemicontinuous gInd :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr Kstar.isClosed
  have hdiff_x : ∀ lam : Y, Differentiable ℝ (fun x' ↦ compositePhi h A b (x', lam)) :=
    fun lam x ↦ (hasGradientAt_compositePhi_x A b hh_diff x lam).differentiableAt
  have hdiff_y : ∀ x : X, Differentiable ℝ (fun lam' ↦ compositePhi h A b (x, lam')) :=
    fun x lam ↦ (hasGradientAt_compositePhi_y h A b x lam).differentiableAt
  have hsaddle : IsSaddlePoint f gInd (compositePhi h A b) (xStar, lamStar) :=
    (isConicKKT_iff_isSaddlePoint A b K hf_prop hf_conv hh_conv hh_diff (xStar, lamStar)).1 hkkt
  obtain ⟨hconv, ho_dx, ho_dlam, ho_u, ho_v, _, hfin_gap, ho_gap⟩ :=
    fastSaddle_convergence p hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
      hdiff_x hdiff_y (convexOn_compositePhi_x A b hh_conv)
      (convexOn_neg_compositePhi_y h A b)
      (lipschitz_saddleGradOp_compositePhi A b hh_diff hL_h hh_lip)
      x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hsaddle
  let x := fastSaddle_x f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let lam := fastSaddle_lam f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let y₁ := fastSaddle_y1 f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let y₂ := fastSaddle_y2 f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let w₁ := fastSaddle_w1 f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let w₂ := fastSaddle_w2 f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let u := fastSaddle_u f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  let v := fastSaddle_v f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀
  have hyw : ∀ k : ℕ, 1 ≤ k →
      y₁ k = x k + (1 - alpha / ((k : ℝ) + alpha)) • (x k - x (k - 1)) +
        (1 - c / ((k : ℝ) + alpha)) • (y₁ (k - 1) - x k) ∧
      y₂ k = lam k + (1 - alpha / ((k : ℝ) + alpha)) • (lam k - lam (k - 1)) +
        (1 - c / ((k : ℝ) + alpha)) • (y₂ (k - 1) - lam k) ∧
      w₁ k = y₁ k - (y₁ (k - 1) - x k) ∧
      w₂ k = y₂ k - (y₂ (k - 1) - lam k) := fun k hk ↦
    ⟨fastSaddle_y1_at f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk,
      fastSaddle_y2_at f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk,
      fastSaddle_w1_at f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk,
      fastSaddle_w2_at f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hk⟩
  have heqns : ∀ k : ℕ,
      x (k + 1) = VariationalAnalysis.proximalOp f ⟨gamma, hgamma_pos.le⟩
        (y₁ k - gamma • gradient h (w₁ k) - gamma • ContinuousLinearMap.adjoint A (w₂ k)) ∧
      lam (k + 1) = Kstar.proj (y₂ k + gamma • (A (w₁ k) - b)) ∧
      u (k + 1) = gamma⁻¹ • y₁ k - gradient h (w₁ k) -
        ContinuousLinearMap.adjoint A (w₂ k) - gamma⁻¹ • x (k + 1) ∧
      v (k + 1) = gamma⁻¹ • y₂ k + A (w₁ k) - gamma⁻¹ • lam (k + 1) - b ∧
      u (k + 1) ∈ TauCeti.subdifferential (innerₗ X) f (x (k + 1)) ∧
      v (k + 1) ∈ VariationalAnalysis.convexNormalCone (Kstar : Set Y) (lam (k + 1)) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx := fastSaddle_x_succ (f := f) (g := gInd) (Φ := compositePhi h A b)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc k
      rw [gradX_compositePhi A b hh_diff, smul_add] at hx
      simpa only [x, y₁, w₁, w₂, p, mkCompositeFastRFBParams_gamma, sub_sub] using hx
    · have hl := fastSaddle_lam_succ (f := f) (g := gInd) (Φ := compositePhi h A b)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc k
      have hp_gamma : (⟨p.gamma, p.gamma_pos.le⟩ : ℝ≥0) = ⟨gamma, hgamma_pos.le⟩ := rfl
      rw [gradY_compositePhi, hp_gamma, proximalOp_charIndicator_properCone Kstar hgamma_pos] at hl
      exact hl
    · have hu := fastSaddle_u_succ f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k
      rw [gradX_compositePhi A b hh_diff] at hu
      simpa only [u, y₁, w₁, w₂, x, p, mkCompositeFastRFBParams_gamma, sub_sub] using hu
    · have hv := fastSaddle_v_succ f gInd (compositePhi h A b) p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ k
      rw [gradY_compositePhi] at hv
      dsimp only [v, y₂, w₁, lam, p] at hv ⊢
      rw [hv, mkCompositeFastRFBParams_gamma]; abel
    · exact fastSaddle_u_succ_mem (f := f) (g := gInd) (Φ := compositePhi h A b)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc k
    · have hvm := fastSaddle_v_succ_mem (f := f) (g := gInd) (Φ := compositePhi h A b)
        p x₀ y₁₀ w₁₀ lam₀ y₂₀ w₂₀ hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc k
      rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hvm
      rw [VariationalAnalysis.mem_convexNormalCone_iff]
      refine ⟨hvm.1, fun μ hμ ↦ ?_⟩
      have h1 := hvm.2 μ hμ
      rw [innerₗ_apply_apply, real_inner_comm] at h1
      exact h1
  have hM := isMaximalMonotone_prodSubdiff hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
  have hF_mono := isSetMonotone_saddleGradOp hdiff_x hdiff_y
    (convexOn_compositePhi_x A b hh_conv) (convexOn_neg_compositePhi_y h A b)
  let z₀ := WithLp.toLp 2 (x₀, lam₀)
  let y₀ := WithLp.toLp 2 (y₁₀, y₂₀)
  let w₀ := WithLp.toLp 2 (w₁₀, w₂₀)
  let zStar := WithLp.toLp 2 (xStar, lamStar)
  have hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (prodSubdiff f gInd)
        (MonotoneOperator.ofFun (saddleGradOp (compositePhi h A b)))) :=
    (mem_zeroSet_saddle_iff_isSaddlePoint hf_prop hf_conv hg_prop hg_conv
      hdiff_x hdiff_y (convexOn_compositePhi_x A b hh_conv)
      (convexOn_neg_compositePhi_y h A b) (xStar, lamStar)).2 hsaddle
  obtain ⟨hbdd, _⟩ := fastRFB_bounded_and_bigO_rates (prodSubdiff f gInd) p hM hF_mono
    (lipschitz_saddleGradOp_compositePhi A b hh_diff hL_h hh_lip) z₀ y₀ w₀ hzStar
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨R_z, hR_z⟩ := hbdd
  have hx_bd : ∀ k : ℕ, ‖x k - xStar‖ ≤ R_z + ‖xStar‖ := fun k ↦ by
    have hzk := hR_z _ (Set.mem_range_self k)
    have hfst : ‖x k‖ ≤ R_z := by
      have hsq : ‖(fastRFB_z (prodSubdiff f gInd) (saddleGradOp (compositePhi h A b)) p
          z₀ y₀ w₀ k).fst‖ ^ 2 ≤ ‖fastRFB_z (prodSubdiff f gInd)
          (saddleGradOp (compositePhi h A b)) p z₀ y₀ w₀ k‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖(fastRFB_z (prodSubdiff f gInd) (saddleGradOp (compositePhi h A b)) p
          z₀ y₀ w₀ k).snd‖]
      exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hzk
    exact (norm_sub_le _ _).trans (add_le_add hfst le_rfl)
  have hlam_bd : ∀ k : ℕ, ‖lam k‖ ≤ R_z := fun k ↦ by
    have hzk := hR_z _ (Set.mem_range_self k)
    have hsq : ‖(fastRFB_z (prodSubdiff f gInd) (saddleGradOp (compositePhi h A b)) p
        z₀ y₀ w₀ k).snd‖ ^ 2 ≤ ‖fastRFB_z (prodSubdiff f gInd)
        (saddleGradOp (compositePhi h A b)) p z₀ y₀ w₀ k‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖(fastRFB_z (prodSubdiff f gInd) (saddleGradOp (compositePhi h A b)) p
        z₀ y₀ w₀ k).fst‖]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hzk
  have ho_u' : (fun k : ℕ ↦ ‖u k + gradient h (x k) + ContinuousLinearMap.adjoint A (lam k)‖)
      =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    simpa only [gradX_compositePhi A b hh_diff, add_assoc] using ho_u
  have ho_v' : (fun k : ℕ ↦ ‖v k - A (x k) + b‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine ho_v.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    change ‖v k - gradY (compositePhi h A b) (x k) (lam k)‖ = ‖v k - A (x k) + b‖
    rw [gradY_compositePhi]
    congr 1
    abel
  have ho_comp : (fun k : ℕ ↦ |⟪lam k, A (x k) - b⟫_ℝ|) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine (Asymptotics.IsBigO.of_bound (max R_z 0) ?_).trans_isLittleO ho_v'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hvm := (heqns m).2.2.2.2.2
      have ⟨_, horth, _⟩ := mem_convexNormalCone_properCone_properties Kstar hvm
      have heq_in : ⟪lam (m + 1), A (x (m + 1)) - b⟫_ℝ =
          -⟪lam (m + 1), v (m + 1) - A (x (m + 1)) + b⟫_ℝ := by
        conv_rhs =>
          rw [show v (m + 1) - A (x (m + 1)) + b = v (m + 1) - (A (x (m + 1)) - b) by abel,
            inner_sub_right, horth, zero_sub, neg_neg]
      rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (norm_nonneg _), heq_in, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hlam_bd (m + 1)).trans (le_max_left _ _)) (norm_nonneg _))
  have ho_obj : (fun k : ℕ ↦ |((f (x k)).toReal + h (x k)) - ((f xStar).toReal + h xStar)|)
      =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    have hsum_o : (fun k : ℕ ↦
        (R_z + ‖xStar‖) * ‖u k + gradient h (x k) + ContinuousLinearMap.adjoint A (lam k)‖ +
          |⟪lam k, A (x k) - b⟫_ℝ| + ‖lamStar‖ * ‖v k - A (x k) + b‖) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
      ((ho_u'.const_mul_left (R_z + ‖xStar‖)).add ho_comp).add (ho_v'.const_mul_left ‖lamStar‖)
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hsum_o
    filter_upwards [eventually_ge_atTop 1] with k hk
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hum := (heqns m).2.2.2.2.1
      have hvm := (heqns m).2.2.2.2.2
      have hfx := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hum
      have ⟨_, hstar_orth, hstar_le⟩ := mem_convexNormalCone_properCone_properties Kstar hkkt.2
      have ⟨_, _, hv_le⟩ := mem_convexNormalCone_properCone_properties Kstar hvm
      have hsub_u := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hum hsaddle.1
      have hsub_star := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hkkt.1 hfx
      have hh_k := hh_conv.inner_gradient_sub_le (hh_diff (x (m + 1))) xStar
      have hh_s := hh_conv.inner_gradient_sub_le (hh_diff xStar) (x (m + 1))
      dsimp only at hstar_orth hstar_le hsub_u hsub_star
      simp only [innerₗ_apply_apply] at hsub_u hsub_star
      let Aadj := ContinuousLinearMap.adjoint A
      have hadj_k : ⟪Aadj (lam (m + 1)), x (m + 1) - xStar⟫_ℝ =
          ⟪lam (m + 1), A (x (m + 1)) - b⟫_ℝ - ⟪lam (m + 1), A xStar - b⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left, map_sub,
          show A (x (m + 1)) - A xStar = (A (x (m + 1)) - b) - (A xStar - b) by abel,
          inner_sub_right]
      have hadj_s : ⟪Aadj lamStar, x (m + 1) - xStar⟫_ℝ =
          ⟪lamStar, A (x (m + 1)) - b⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left, map_sub,
          show A (x (m + 1)) - A xStar = (A (x (m + 1)) - b) - (A xStar - b) by abel,
          inner_sub_right, hstar_orth, sub_zero]
      have hlam_k_mem := (heqns m).2.2.2.2.2
      rw [VariationalAnalysis.mem_convexNormalCone_iff] at hlam_k_mem
      have hk_xstar : ⟪lam (m + 1), A xStar - b⟫_ℝ ≤ 0 := hstar_le _ hlam_k_mem.1
      have hupper : ((f (x (m + 1))).toReal + h (x (m + 1))) - ((f xStar).toReal + h xStar) ≤
          (R_z + ‖xStar‖) * ‖u (m + 1) + gradient h (x (m + 1)) +
            Aadj (lam (m + 1))‖ + |⟪lam (m + 1), A (x (m + 1)) - b⟫_ℝ| := by
        have h1 : ((f (x (m + 1))).toReal + h (x (m + 1))) - ((f xStar).toReal + h xStar) ≤
            ⟪u (m + 1) + gradient h (x (m + 1)) + Aadj (lam (m + 1)), x (m + 1) - xStar⟫_ℝ -
              ⟪lam (m + 1), A (x (m + 1)) - b⟫_ℝ := by
          rw [inner_add_left, inner_add_left, hadj_k]
          have hrev_u : ⟪xStar - x (m + 1), u (m + 1)⟫_ℝ = -⟪u (m + 1), x (m + 1) - xStar⟫_ℝ := by
            rw [real_inner_comm (u (m + 1)) (xStar - x (m + 1)),
              show xStar - x (m + 1) = -(x (m + 1) - xStar) by abel, inner_neg_right]
          have hrev_g : ⟪gradient h (x (m + 1)), xStar - x (m + 1)⟫_ℝ =
              -⟪gradient h (x (m + 1)), x (m + 1) - xStar⟫_ℝ := by
            rw [show xStar - x (m + 1) = -(x (m + 1) - xStar) by abel, inner_neg_right]
          linarith
        have hcs1 :=
          (real_inner_le_norm (u (m + 1) + gradient h (x (m + 1)) + Aadj (lam (m + 1)))
            (x (m + 1) - xStar)).trans
            (mul_le_mul_of_nonneg_left (hx_bd (m + 1)) (norm_nonneg _))
        have hcs2 := neg_le_abs ⟪lam (m + 1), A (x (m + 1)) - b⟫_ℝ
        linarith
      have hlower : ((f xStar).toReal + h xStar) - ((f (x (m + 1))).toReal + h (x (m + 1))) ≤
          ‖lamStar‖ * ‖v (m + 1) - A (x (m + 1)) + b‖ := by
        have hlam_s_mem := hkkt.2
        rw [VariationalAnalysis.mem_convexNormalCone_iff] at hlam_s_mem
        have hv_s : ⟪lamStar, v (m + 1)⟫_ℝ ≤ 0 := hv_le lamStar hlam_s_mem.1
        rw [inner_neg_right, inner_add_right] at hsub_star
        have hdiff_id : ⟪lamStar, v (m + 1) - A (x (m + 1)) + b⟫_ℝ =
            ⟪lamStar, v (m + 1)⟫_ℝ - ⟪lamStar, A (x (m + 1)) - b⟫_ℝ := by
          rw [show v (m + 1) - A (x (m + 1)) + b = v (m + 1) - (A (x (m + 1)) - b) by abel,
            inner_sub_right]
        have hcs3 : -⟪lamStar, v (m + 1) - A (x (m + 1)) + b⟫_ℝ ≤
            ‖lamStar‖ * ‖v (m + 1) - A (x (m + 1)) + b‖ := by
          rw [← inner_neg_right]
          simpa only [norm_neg] using
            real_inner_le_norm lamStar (-(v (m + 1) - A (x (m + 1)) + b))
        rw [real_inner_comm (gradient h xStar) (x (m + 1) - xStar)] at hsub_star
        rw [real_inner_comm (ContinuousLinearMap.adjoint A lamStar)
          (x (m + 1) - xStar)] at hsub_star
        change (f xStar).toReal + -(⟪gradient h xStar, x (m + 1) - xStar⟫_ℝ +
          ⟪Aadj lamStar, x (m + 1) - xStar⟫_ℝ) ≤ (f (x (m + 1))).toReal at hsub_star
        linarith
      have hrz_nn : 0 ≤ R_z + ‖xStar‖ :=
        (norm_nonneg (x (m + 1) - xStar)).trans (hx_bd (m + 1))
      have htot_nn : 0 ≤ (R_z + ‖xStar‖) * ‖u (m + 1) + gradient h (x (m + 1)) +
            ContinuousLinearMap.adjoint A (lam (m + 1))‖ +
          |⟪lam (m + 1), A (x (m + 1)) - b⟫_ℝ| + ‖lamStar‖ * ‖v (m + 1) - A (x (m + 1)) + b‖ :=
        add_nonneg (add_nonneg (mul_nonneg hrz_nn (norm_nonneg _)) (abs_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [one_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg htot_nn]
      have h1_nn : 0 ≤ ‖lamStar‖ * ‖v (m + 1) - A (x (m + 1)) + b‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h2_nn : 0 ≤ (R_z + ‖xStar‖) * ‖u (m + 1) + gradient h (x (m + 1)) +
            ContinuousLinearMap.adjoint A (lam (m + 1))‖ +
          |⟪lam (m + 1), A (x (m + 1)) - b⟫_ℝ| :=
        add_nonneg (mul_nonneg hrz_nn (norm_nonneg _)) (abs_nonneg _)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hfin_conic : ∀ k : ℕ, 1 ≤ k →
      f (x k) ≠ ⊤ ∧ gInd (lam k) = 0 ∧ f xStar ≠ ⊤ ∧ gInd lamStar = 0 ∧
        conicLagrangian f h A b K (x k) lamStar -
            conicLagrangian f h A b K xStar (lam k) =
          ((((f (x k)).toReal + h (x k) + ⟪lamStar, A (x k) - b⟫_ℝ - (gInd lamStar).toReal) -
            ((f xStar).toReal + h xStar + ⟪lam k, A xStar - b⟫_ℝ -
              (gInd (lam k)).toReal) : ℝ) : EReal) := by
    intro k hk
    rcases k with _ | m
    · exact absurd hk (by omega)
    · obtain ⟨hfx, -, hgap⟩ := hfin_gap (m + 1) hk
      have hlam_mem : lam (m + 1) ∈ (Kstar : Set Y) :=
        ((VariationalAnalysis.mem_convexNormalCone_iff.mp (heqns m).2.2.2.2.2).1)
      have hstar_mem : lamStar ∈ (Kstar : Set Y) :=
        (VariationalAnalysis.mem_convexNormalCone_iff.mp hkkt.2).1
      refine ⟨hfx, ?_, hsaddle.1, ?_, ?_⟩
      · simpa only [gInd] using VariationalAnalysis.charIndicator_eq_zero_iff.mpr hlam_mem
      · simpa only [gInd] using VariationalAnalysis.charIndicator_eq_zero_iff.mpr hstar_mem
      · simpa only [conicLagrangian, compositePhi_apply, add_assoc] using hgap
  obtain ⟨zHat, hzHat_sad, hweak⟩ := hconv
  refine ⟨hyw, heqns, ⟨zHat, (isConicKKT_iff_isSaddlePoint A b K hf_prop hf_conv hh_conv hh_diff
    zHat).2 hzHat_sad, hweak⟩, ho_dx, ho_dlam, ho_u', ho_v', hfin_conic, ?_, ho_obj, ho_comp⟩
  simpa only [compositePhi_apply, add_assoc] using ho_gap

end ConicOptimization

end Papers.arxiv_2412_11505
