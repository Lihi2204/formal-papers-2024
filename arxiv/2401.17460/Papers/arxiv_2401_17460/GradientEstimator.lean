module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17460.GaussianChannel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Objective Smoothness, Adaptivity, and Second-Moment Bound of the 1P-ZOFL Estimator

This module formalizes the $L$-smoothness property of the global objective (Lemma 3
`\label{smooth}` in Section III), quadratic Taylor remainder bounds, $\mathcal{F}_k$-adaptivity
of the 1P-ZOFL iterates, conditional expectation disintegration under round independence, and the
uniform conditional second-moment bound $\mathbb{E}[\|g_k\|^2 \mid \mathcal{F}_k] \le c_2$
(Lemma 2 `\label{norm}`, Appendix B.2 `\label{norm-sq}`) of `arXiv:2401.17460v3`.

## Main results

* `Papers.arxiv_2401_17460.globalObjective_gradient_lipschitz`: Lipschitz continuity of
  $\nabla F$ with constant $L = N \beta_3$ (Lemma 3 `\label{smooth}`).
* `Papers.arxiv_2401_17460.globalObjective_descent_bound`: quadratic descent upper bound
  for $F(\theta - \alpha g)$.
* `Papers.arxiv_2401_17460.taylorRemainder_abs_le`: pointwise quadratic bound on the
  second-order Taylor remainder $r_{i,k}$.
* `Papers.arxiv_2401_17460.condExp_comp_of_indep`: conditional expectation disintegration for
  independent round innovations.
* `Papers.arxiv_2401_17460.zoflIterate_stronglyAdapted`: $\mathcal{F}_k$-adaptivity of
  $\theta_k$ and $\mathcal{F}_{k+1}$-measurability of $g_k$.
* `Papers.arxiv_2401_17460.condExp_gradientEstimate_norm_sq_le`,
  `Papers.arxiv_2401_17460.integral_gradientEstimate_norm_sq_le`,
  `Papers.arxiv_2401_17460.exists_gradNormSqBound`: conditional, unconditional, and
  existential second-moment bounds $\mathbb{E}[\|g_k\|^2 \mid \mathcal{F}_k] \le c_2$ and
  $\mathbb{E}[\|g_k\|^2] \le c_2$ (Lemma 2 `\label{norm}`).

## Source correspondence

Formalizes Section II-B, Section III, and Appendix B.2
(`\label{norm-sq}`, eq. `(9)` `\label{grdt_norm_1}`) of `1PZOFL.tex`
(`arXiv:2401.17460v3`).

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2401_17460

/-! ### Smoothness of the Objective and Quadratic Taylor Bounds -/

section Smoothness

variable {N d : ℕ}

private lemma gradient_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    gradient (fun z ↦ ∑ i ∈ s, g i z) x = ∑ i ∈ s, gradient (g i) x := by
  have hsum : HasGradientAt (fun z ↦ ∑ i ∈ s, g i z) (∑ i ∈ s, gradient (g i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasGradientAt.hasFDerivAt
  exact (hsum.unique (DifferentiableAt.fun_sum hg).hasGradientAt).symm

private lemma gradient_const_mul_fun (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hg : DifferentiableAt ℝ g x) :
    gradient (fun z ↦ c * g z) x = c • gradient g x := by
  have hmul : HasGradientAt (fun z ↦ c * g z) (c • gradient g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hg.hasGradientAt.hasFDerivAt.const_mul c
  exact (hmul.unique (hg.const_mul c).hasGradientAt).symm

/-- Gradient Lipschitz continuity for each local objective $F_i$:
$\|\nabla F_i(\theta) - \nabla F_i(\theta')\| \le \beta_3 \|\theta - \theta'\|$. -/
theorem localObjective_gradient_lipschitz
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)} {β₃ : ℝ}
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (i : Fin N) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (Fᵢ i) θ - gradient (Fᵢ i) θ'‖ ≤ β₃ * ‖θ - θ'‖ := by
  have hcont2 : ContDiff ℝ 2 (Fᵢ i) := hsmooth.2.2.1 i
  have hgrad_diff : Differentiable ℝ (gradient (Fᵢ i)) := by
    have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Fᵢ i)) :=
      (contDiff_succ_iff_fderiv.mp hcont2).2.2
    have hgrad_eq : gradient (Fᵢ i) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (Fᵢ i) x) :=
      rfl
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.differentiable).comp
      hfderiv.differentiable_one
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hgrad_diff.differentiableAt)
    (fun x _ ↦ hsmooth.2.2.2.1 i x) (Set.mem_univ θ') (Set.mem_univ θ)

/-- **Lemma 3**: Under Assumption 4, the global objective
$F = \sum_{i=1}^N F_i$ has $L$-Lipschitz gradient with $L = N \beta_3$:
$\|\nabla F(\theta) - \nabla F(\theta')\| \le (N \beta_3) \|\theta - \theta'\|$. -/
theorem globalObjective_gradient_lipschitz
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)} {β₃ : ℝ}
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F θ - gradient F θ'‖ ≤ ((N : ℝ) * β₃) * ‖θ - θ'‖ := by
  have hF_eq : F = fun x ↦ ∑ i : Fin N, Fᵢ i x := funext hsmooth.2.1
  have hdiff : ∀ i : Fin N, ∀ x, DifferentiableAt ℝ (Fᵢ i) x := fun i x ↦
    ((hsmooth.2.2.1 i).differentiable (by norm_num)).differentiableAt
  have hgrad_sum : ∀ x, gradient F x = ∑ i : Fin N, gradient (Fᵢ i) x := by
    intro x
    rw [hF_eq, gradient_finset_sum Finset.univ Fᵢ x fun i _ ↦ hdiff i x]
  rw [hgrad_sum θ, hgrad_sum θ', ← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin N, (gradient (Fᵢ i) θ - gradient (Fᵢ i) θ')‖
      ≤ ∑ i : Fin N, ‖gradient (Fᵢ i) θ - gradient (Fᵢ i) θ'‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, β₃ * ‖θ - θ'‖ :=
        Finset.sum_le_sum fun i _ ↦ localObjective_gradient_lipschitz hsmooth i θ θ'
    _ = ((N : ℝ) * β₃) * ‖θ - θ'‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Fundamental theorem of calculus along a line segment yields the quadratic Taylor upper bound
$|f(y) - f(x) - \langle \nabla f(x), y - x\rangle| \le \frac{L}{2} \|y - x\|^2$ for any
$L$-smooth function $f : \mathbb{R}^d \to \mathbb{R}$. -/
theorem abs_taylor_sub_le_of_lipschitz_gradient
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin d) := y - x
  let g : ℝ → ℝ := fun t ↦ f (x + t • u)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • u), u⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (gradient f (x + t • u))) (x + t • u) :=
      (hdiff (x + t • u)).hasGradientAt.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • u))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient f (x + t • u))) u) t :=
      hf.comp_hasDerivAt t hline
    simpa [g, g', InnerProductSpace.toDual_apply_apply] using hcomp
  have hcont_g' : Continuous g' := by
    have hgrad_cont : Continuous (gradient f) :=
      continuous_iff_continuousAt.mpr fun z ↦
        Metric.tendsto_nhds.mpr fun ε hε ↦ by
          by_cases hL : L ≤ 0
          · refine Filter.Eventually.of_forall fun w ↦ ?_
            have h0 : ‖gradient f w - gradient f z‖ ≤ 0 :=
              (hlip w z).trans (mul_nonpos_of_nonpos_of_nonneg hL (norm_nonneg _))
            exact lt_of_le_of_lt (by simpa [dist_eq_norm] using h0) hε
          · push Not at hL
            refine Metric.eventually_nhds_iff.mpr ⟨ε / L, div_pos hε hL, fun {w} hw ↦ ?_⟩
            rw [dist_eq_norm] at hw ⊢
            calc
              ‖gradient f w - gradient f z‖ ≤ L * ‖w - z‖ := hlip w z
              _ < L * (ε / L) := mul_lt_mul_of_pos_left hw hL
              _ = ε := mul_div_cancel₀ ε hL.ne'
    exact Continuous.inner
      (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, g' t = f y - f x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_g'.intervalIntegrable 0 1)
    simpa [g, u] using h
  have hdiff_int : f y - f x - ⟪gradient f x, u⟫_ℝ =
      ∫ t in (0 : ℝ)..1, (g' t - ⟪gradient f x, u⟫_ℝ) := by
    rw [intervalIntegral.integral_sub (hcont_g'.intervalIntegrable 0 1) intervalIntegrable_const,
      hftc, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hdiff_int]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖g' t - ⟪gradient f x, u⟫_ℝ‖ ≤ (L * ‖u‖ ^ 2) * t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc
      ‖⟪gradient f (x + t • u), u⟫_ℝ - ⟪gradient f x, u⟫_ℝ‖
        = ‖⟪gradient f (x + t • u) - gradient f x, u⟫_ℝ‖ := by rw [inner_sub_left]
      _ ≤ ‖gradient f (x + t • u) - gradient f x‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (L * ‖(x + t • u) - x‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
      _ = (L * (t * ‖u‖)) * ‖u‖ := by
          simp [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      _ = (L * ‖u‖ ^ 2) * t := by ring
  have hlin_int : ∫ t in (0 : ℝ)..1, (L * ‖u‖ ^ 2) * t = (L / 2) * ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  calc
    |∫ t in (0 : ℝ)..1, (g' t - ⟪gradient f x, u⟫_ℝ)|
      ≤ ∫ t in (0 : ℝ)..1, (L * ‖u‖ ^ 2) * t := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        have hint_lin : IntegrableOn (fun t : ℝ ↦ (L * ‖u‖ ^ 2) * t) (Set.Ioc 0 1) :=
          (continuous_const.mul continuous_id).integrableOn_Ioc
        simpa [Real.norm_eq_abs] using
          norm_integral_le_of_norm_le hint_lin
            (ae_restrict_of_forall_mem measurableSet_Ioc hbound)
    _ = (L / 2) * ‖u‖ ^ 2 := hlin_int

/-- Quadratic descent upper bound for the $L$-smooth global objective $F$ ($L = N \beta_3$):
$F(\theta - \alpha g) \le F(\theta) - \alpha \langle \nabla F(\theta), g\rangle +
\frac{\alpha^2 L}{2} \|g\|^2$. -/
theorem globalObjective_descent_bound
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)} {β₃ : ℝ}
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (θ g : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    F (θ - α • g) ≤
      F θ - α * ⟪gradient F θ, g⟫_ℝ + (α ^ 2 * ((N : ℝ) * β₃) / 2) * ‖g‖ ^ 2 := by
  have hF_eq : F = fun x ↦ ∑ i : Fin N, Fᵢ i x := funext hsmooth.2.1
  have hF_diff : Differentiable ℝ F := by
    rw [hF_eq]
    exact Differentiable.fun_sum fun i _ ↦ (hsmooth.2.2.1 i).differentiable (by norm_num)
  have hquad := abs_taylor_sub_le_of_lipschitz_gradient hF_diff
    (globalObjective_gradient_lipschitz hsmooth) θ (θ - α • g)
  have hle := (le_abs_self _).trans hquad
  have hsub : (θ - α • g) - θ = -(α • g) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hle
  linarith

/-- Uniform bound on each expected local loss under Assumption 3: $|F_i(\theta)| \le C$. -/
theorem abs_localObjective_le {S : Type*} [MeasurableSpace S]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hloss : LocalLossAssumption f D Fᵢ C) (i : Fin N) (θ : EuclideanSpace ℝ (Fin d)) :
    |Fᵢ i θ| ≤ C := by
  have : IsProbabilityMeasure (D i) := hloss.2.1 i
  rw [hloss.2.2.2.2.2 i θ, expectedLocalLoss_def, ← Real.norm_eq_abs]
  calc
    ‖∫ s, f i θ s ∂D i‖ ≤ ∫ s, ‖f i θ s‖ ∂D i := norm_integral_le_integral_norm _
    _ ≤ ∫ _s, C ∂D i :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const C)
          (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hloss.2.2.2.1 i θ s)
    _ = C := by simp

/-- Uniform bound on the global objective under Assumptions 3–4: $|F(\theta)| \le N C$. -/
theorem abs_globalObjective_le {S : Type*} [MeasurableSpace S]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)} {C β₃ : ℝ}
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (θ : EuclideanSpace ℝ (Fin d)) :
    |F θ| ≤ (N : ℝ) * C := by
  rw [hsmooth.2.1 θ, globalObjective_apply]
  calc
    |∑ i : Fin N, Fᵢ i θ| ≤ ∑ i : Fin N, |Fᵢ i θ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, C := Finset.sum_le_sum fun i _ ↦ abs_localObjective_le hloss i θ
    _ = (N : ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Uniform bound on the squared gradient norm of the global objective under Assumptions 3–4:
$\|\nabla F(\theta)\|^2 \le 4 N (N \beta_3) C$, obtained from the $L$-smooth descent inequality
with step $L^{-1}$ (`1PZOFL.tex`, Appendix C.2). -/
theorem norm_gradient_globalObjective_sq_le {S : Type*} [MeasurableSpace S]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)} {C β₃ : ℝ}
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F θ‖ ^ 2 ≤ 4 * (N : ℝ) * ((N : ℝ) * β₃) * C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hF0 : F = fun _ ↦ 0 := by
      funext x
      rw [hsmooth.2.1 x, globalObjective_apply]
      simp
    simp [hF0]
  · set L : ℝ := (N : ℝ) * β₃
    have hL : 0 < L := mul_pos (Nat.cast_pos.mpr hN) hsmooth.1
    have hdesc := globalObjective_descent_bound hsmooth θ (gradient F θ) L⁻¹
    have hmin : F θStar ≤ F (θ - L⁻¹ • gradient F θ) :=
      hsmooth.2.2.2.2 (Set.mem_univ _)
    have hgap : F θ - F θStar ≤ 2 * (N : ℝ) * C := by
      have h1 := (le_abs_self (F θ)).trans (abs_globalObjective_le hloss hsmooth θ)
      have h2 := (neg_le_abs (F θStar)).trans (abs_globalObjective_le hloss hsmooth θStar)
      linarith
    have hinner : ⟪gradient F θ, gradient F θ⟫_ℝ = ‖gradient F θ‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [hinner] at hdesc
    have hstep : (1 / (2 * L)) * ‖gradient F θ‖ ^ 2 ≤ F θ - F θStar := by
      have hcoef : L⁻¹ * ‖gradient F θ‖ ^ 2 - (L⁻¹ ^ 2 * L / 2) * ‖gradient F θ‖ ^ 2 =
          (1 / (2 * L)) * ‖gradient F θ‖ ^ 2 := by
        field_simp [hL.ne']
        ring
      linarith
    have hbound : (1 / (2 * L)) * ‖gradient F θ‖ ^ 2 ≤ 2 * (N : ℝ) * C :=
      hstep.trans hgap
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * L)
    have hcancel : 2 * L * ((1 / (2 * L)) * ‖gradient F θ‖ ^ 2) = ‖gradient F θ‖ ^ 2 := by
      field_simp [hL.ne']
    linarith

/-- Pointwise bound on the second-order Taylor remainder $r_{i,k}(\omega)$ of the normalized
local loss $\tilde{F}_i = F_i / \sigma_h^2$:
$|r_{i,k}(\omega)| \le \frac{\beta_3}{2 \sigma_h^2} \|\theta_k'(\omega) - \theta_k(\omega)\|^2$. -/
theorem taylorRemainder_abs_le {Ω : Type*}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)} {β₃ σ_h : ℝ}
    (hσ : 0 < σ_h)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : ℕ) (ω : Ω) :
    |taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω| ≤
      (β₃ / (2 * σ_h ^ 2)) * ‖perturbedModel σ_h γ h n Φ θ k ω - θ k ω‖ ^ 2 := by
  have hF_diff : Differentiable ℝ (Fᵢ i) :=
    (hsmooth.2.2.1 i).differentiable (by norm_num)
  have hnorm_diff : Differentiable ℝ (normalizedLocalLoss Fᵢ σ_h i) := by
    have heq : normalizedLocalLoss Fᵢ σ_h i = fun x ↦ (σ_h ^ 2)⁻¹ * Fᵢ i x := by
      ext x; simp [normalizedLocalLoss_apply, div_eq_inv_mul]
    rw [heq]; exact hF_diff.const_mul _
  have hgrad_norm : ∀ x, gradient (normalizedLocalLoss Fᵢ σ_h i) x =
      (σ_h ^ 2)⁻¹ • gradient (Fᵢ i) x := by
    intro x
    have heq : normalizedLocalLoss Fᵢ σ_h i = fun z ↦ (σ_h ^ 2)⁻¹ * Fᵢ i z := by
      ext z; simp [normalizedLocalLoss_apply, div_eq_inv_mul]
    rw [heq, gradient_const_mul_fun _ _ x (hF_diff x)]
  have hlip : ∀ x y, ‖gradient (normalizedLocalLoss Fᵢ σ_h i) x -
      gradient (normalizedLocalLoss Fᵢ σ_h i) y‖ ≤ (β₃ / σ_h ^ 2) * ‖x - y‖ := by
    intro x y
    rw [hgrad_norm x, hgrad_norm y, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ)), ← div_eq_inv_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (localObjective_gradient_lipschitz hsmooth i x y)
      (sq_nonneg σ_h)
  have hquad := abs_taylor_sub_le_of_lipschitz_gradient hnorm_diff hlip
    (θ k ω) (perturbedModel σ_h γ h n Φ θ k ω)
  rw [taylorRemainder_def]
  calc
    |normalizedLocalLoss Fᵢ σ_h i (perturbedModel σ_h γ h n Φ θ k ω) -
        normalizedLocalLoss Fᵢ σ_h i (θ k ω) -
        ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) (θ k ω),
          perturbedModel σ_h γ h n Φ θ k ω - θ k ω⟫_ℝ|
      ≤ (β₃ / σ_h ^ 2 / 2) * ‖perturbedModel σ_h γ h n Φ θ k ω - θ k ω‖ ^ 2 := hquad
    _ = (β₃ / (2 * σ_h ^ 2)) * ‖perturbedModel σ_h γ h n Φ θ k ω - θ k ω‖ ^ 2 := by ring

end Smoothness

/-! ### Conditional Expectation Disintegration and Iterate Adaptivity -/

section ConditionalDisintegration

/-- Disintegration of conditional expectation `P[fun ω ↦ φ (X ω) (Y ω) | m₂]` when `X` is
`m₂`-measurable and `Y` is `m₁`-measurable with `m₁` independent of `m₂`. -/
theorem condExp_comp_of_indep {Ω α β E : Type*}
    (m₁ m₂ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ P)
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[m₂] X) (hY : Measurable[m₁] Y)
    {φ : α → β → E} (hφ : StronglyMeasurable (Function.uncurry φ))
    (hint : Integrable (fun ω ↦ φ (X ω) (Y ω)) P) :
    P[fun ω ↦ φ (X ω) (Y ω) | m₂] =ᵐ[P] fun ω ↦ ∫ y, φ (X ω) y ∂(Measure.map Y P) := by
  have hX_mΩ : Measurable X := hX.mono hm₂ le_rfl
  have hY_mΩ : Measurable Y := hY.mono hm₁ le_rfl
  have hXY_ind : IndepFun X Y P :=
    (IndepFun_iff_Indep X Y P).mpr
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hX.comap_le) hY.comap_le).symm
  have hmap_prod : Measure.map (fun ω ↦ (X ω, Y ω)) P =
      (Measure.map X P).prod (Measure.map Y P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_mΩ.aemeasurable hY_mΩ.aemeasurable).mp hXY_ind
  have hint_prod : Integrable (Function.uncurry φ) ((Measure.map X P).prod (Measure.map Y P)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hφ.aestronglyMeasurable
      (hX_mΩ.prodMk hY_mΩ).aemeasurable).mpr hint
  have hsm_int : StronglyMeasurable (fun x : α ↦ ∫ y, φ x y ∂(Measure.map Y P)) :=
    hφ.integral_prod_right
  have hint_outer : Integrable (fun x : α ↦ ∫ y, φ x y ∂(Measure.map Y P)) (Measure.map X P) :=
    hint_prod.integral_prod_left
  have hint_rhs : Integrable (fun ω ↦ ∫ y, φ (X ω) y ∂(Measure.map Y P)) P :=
    (integrable_map_measure hsm_int.aestronglyMeasurable hX_mΩ.aemeasurable).mp hint_outer
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₂ hint
    (fun s _ _ ↦ hint_rhs.integrableOn) (fun s hs _ ↦ ?_)
    (hsm_int.comp_measurable hX).aestronglyMeasurable).symm
  let X' : Ω → ℝ × α := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, X ω)
  have hX' : Measurable[m₂] X' :=
    (@measurable_const _ _ _ m₂ (1 : ℝ)).indicator hs |>.prodMk hX
  have hX'_mΩ : Measurable X' := hX'.mono hm₂ le_rfl
  have hX'Y_ind : IndepFun X' Y P :=
    (IndepFun_iff_Indep X' Y P).mpr
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hX'.comap_le) hY.comap_le).symm
  have hmap_prod' : Measure.map (fun ω ↦ (X' ω, Y ω)) P =
      (Measure.map X' P).prod (Measure.map Y P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX'_mΩ.aemeasurable hY_mΩ.aemeasurable).mp hX'Y_ind
  let ψ : (ℝ × α) × β → E := fun p ↦ p.1.1 • φ p.1.2 p.2
  have hψ_sm : StronglyMeasurable ψ :=
    (measurable_fst.comp measurable_fst).stronglyMeasurable.smul
      (hφ.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hψ_eq : ∀ ω, ψ (X' ω, Y ω) = s.indicator (fun _ ↦ φ (X ω) (Y ω)) ω := by
    intro ω
    by_cases hω : ω ∈ s <;> simp [ψ, X', hω]
  have hint_ψ : Integrable (fun ω ↦ ψ (X' ω, Y ω)) P := by
    have heq : (fun ω ↦ ψ (X' ω, Y ω)) = s.indicator (fun ω ↦ φ (X ω) (Y ω)) := funext hψ_eq
    rw [heq]
    exact hint.indicator (hm₂ s hs)
  have hint_ψ_prod : Integrable ψ ((Measure.map X' P).prod (Measure.map Y P)) := by
    rw [← hmap_prod']
    exact (integrable_map_measure hψ_sm.aestronglyMeasurable
      (hX'_mΩ.prodMk hY_mΩ).aemeasurable).mpr hint_ψ
  have hlhs : ∫ ω in s, φ (X ω) (Y ω) ∂P =
      ∫ z, ψ z ∂((Measure.map X' P).prod (Measure.map Y P)) := by
    have h1 : ∫ ω in s, φ (X ω) (Y ω) ∂P = ∫ ω, ψ (X' ω, Y ω) ∂P := by
      rw [← integral_indicator (hm₂ s hs)]
      exact integral_congr_ae (ae_of_all P fun ω ↦ (hψ_eq ω).symm)
    rw [h1, ← hmap_prod',
      integral_map (hX'_mΩ.prodMk hY_mΩ).aemeasurable hψ_sm.aestronglyMeasurable]
  have hrhs : ∫ ω in s, (∫ y, φ (X ω) y ∂(Measure.map Y P)) ∂P =
      ∫ x' : ℝ × α, (∫ y, ψ (x', y) ∂(Measure.map Y P)) ∂(Measure.map X' P) := by
    rw [← integral_indicator (hm₂ s hs)]
    have hsm2 : StronglyMeasurable (fun x' : ℝ × α ↦ x'.1 • ∫ y, φ x'.2 y ∂(Measure.map Y P)) :=
      measurable_fst.stronglyMeasurable.smul (hsm_int.comp_measurable measurable_snd)
    have hind_eq : s.indicator (fun ω ↦ ∫ y, φ (X ω) y ∂(Measure.map Y P)) =
        fun ω ↦ (X' ω).1 • ∫ y, φ (X' ω).2 y ∂(Measure.map Y P) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [X', hω]
    rw [hind_eq, ← integral_map hX'_mΩ.aemeasurable hsm2.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
    simp only [ψ]
    rw [integral_smul]
  rw [hlhs, hrhs, integral_prod ψ hint_ψ_prod]

/-- Under `RoundIndependenceAssumption` and `LocalLossAssumption`, the 1P-ZOFL iterates
$\theta_k$ are strongly $\mathcal{F}_k$-measurable and the gradient estimates $g_k$ are strongly
$\mathcal{F}_{k+1}$-measurable. -/
theorem zoflIterate_stronglyAdapted {N d : ℕ} {S Ω : Type*}
    [MeasurableSpace S] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {C σ_h : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) :
    (∀ k, StronglyMeasurable[ℱ k] (θ k)) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (gradientEstimate f σ_h γ h n sData Φ θ k)) := by
  have hg_meas : ∀ k (ϑ : Ω → EuclideanSpace ℝ (Fin d)),
      StronglyMeasurable[ℱ (k + 1)] ϑ →
      StronglyMeasurable[ℱ (k + 1)] (gradientEstimate f σ_h γ h n sData Φ (fun _ ↦ ϑ) k) := by
    intro k ϑ hϑ
    have hu1 : Measurable[ℱ (k + 1)] (uplinkOneSignal σ_h h n k) := by
      have heq1 : uplinkOneSignal σ_h h n k =
          fun ω ↦ ∑ j : Fin N, (h j (2 * k) ω / σ_h ^ 2 + n j (2 * k) ω) :=
        funext (uplinkOneSignal_apply σ_h h n k)
      rw [heq1]
      refine Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun j _ ↦ ?_
      exact ((hind.2.2.2.1 k j).div_const (σ_h ^ 2)).add (hind.2.2.2.2.2.1 k j)
    have hθ' : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ ϑ ω + (γ k * uplinkOneSignal σ_h h n k ω) • Φ k ω) :=
      hϑ.add ((@measurable_const _ _ _ (ℱ (k + 1)) (γ k) |>.mul hu1).stronglyMeasurable.smul
        (hind.2.2.2.2.2.2.2.2.1 k).stronglyMeasurable)
    have hu2 : StronglyMeasurable[ℱ (k + 1)]
        (uplinkTwoSignal f σ_h γ h n sData Φ (fun _ ↦ ϑ) k) := by
      have heq2 : uplinkTwoSignal f σ_h γ h n sData Φ (fun _ ↦ ϑ) k =
          fun ω ↦ ∑ i : Fin N,
            (h i (2 * k + 1) ω *
                normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ ↦ ϑ) k ω)
                  (sData i (2 * k + 1) ω) +
              n i (2 * k + 1) ω) :=
        funext (uplinkTwoSignal_apply f σ_h γ h n sData Φ (fun _ ↦ ϑ) k)
      rw [heq2]
      have hterm : ∀ i : Fin N, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
          h i (2 * k + 1) ω *
            normalizedLoss f σ_h i (ϑ ω + (γ k * uplinkOneSignal σ_h h n k ω) • Φ k ω)
              (sData i (2 * k + 1) ω) +
            n i (2 * k + 1) ω) := by
        intro i
        have hf_comp : Measurable[ℱ (k + 1)]
            (fun ω ↦ f i (ϑ ω + (γ k * uplinkOneSignal σ_h h n k ω) • Φ k ω)
              (sData i (2 * k + 1) ω)) :=
          (hloss.2.2.1 i).comp (hθ'.measurable.prodMk (hind.2.2.2.2.2.2.2.1 k i))
        exact (((hind.2.2.2.2.1 k i).mul (hf_comp.div_const (σ_h ^ 2))).add
          (hind.2.2.2.2.2.2.1 k i)).stronglyMeasurable
      have hsum_eq : (fun ω ↦ ∑ i : Fin N,
          (h i (2 * k + 1) ω *
            normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ ↦ ϑ) k ω)
              (sData i (2 * k + 1) ω) +
            n i (2 * k + 1) ω)) =
          ∑ i : Fin N, fun ω ↦
            h i (2 * k + 1) ω *
              normalizedLoss f σ_h i (ϑ ω + (γ k * uplinkOneSignal σ_h h n k ω) • Φ k ω)
                (sData i (2 * k + 1) ω) +
              n i (2 * k + 1) ω := by
        ext ω
        simp [Finset.sum_apply, perturbedModel_apply]
      rw [hsum_eq]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hterm i
    exact hu2.smul (hind.2.2.2.2.2.2.2.2.1 k).stronglyMeasurable
  have hθ_adapted : ∀ k, StronglyMeasurable[ℱ k] (θ k) := by
    intro k
    induction k with
    | zero => rw [hiter.1]; exact hind.1
    | succ k ih =>
      have heq : θ (k + 1) = fun ω ↦ θ k ω - α k • gradientEstimate f σ_h γ h n sData Φ θ k ω :=
        funext (hiter.2 k)
      rw [heq]
      have hgk : StronglyMeasurable[ℱ (k + 1)] (gradientEstimate f σ_h γ h n sData Φ θ k) := by
        have hsame : gradientEstimate f σ_h γ h n sData Φ θ k =
            gradientEstimate f σ_h γ h n sData Φ (fun _ ↦ θ k) k := by
          ext ω; simp [gradientEstimate_apply, uplinkTwoSignal_apply, perturbedModel_apply]
        rw [hsame]
        exact hg_meas k (θ k) (ih.mono (ℱ.mono (Nat.le_succ k)))
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub (hgk.const_smul (α k))
  refine ⟨hθ_adapted, fun k ↦ ?_⟩
  have hsame : gradientEstimate f σ_h γ h n sData Φ θ k =
      gradientEstimate f σ_h γ h n sData Φ (fun _ ↦ θ k) k := by
    ext ω; simp [gradientEstimate_apply, uplinkTwoSignal_apply, perturbedModel_apply]
  rw [hsame]
  exact hg_meas k (θ k) ((hθ_adapted k).mono (ℱ.mono (Nat.le_succ k)))

end ConditionalDisintegration

/-! ### Second Moment Bound of the Gradient Estimator (Lemma 2) -/

section SecondMomentBound

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

private abbrev RoundInnovation (N d : ℕ) (S : Type*) : Type _ :=
  (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)

private noncomputable def roundInnovationRV
    (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    RoundInnovation N d S :=
  (fun i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω),
    fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
    Φ k ω,
    fun i ↦ sData i (2 * k + 1) ω)

private lemma measurable_roundInnovationRV
    (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable[MeasurableSpace.comap (roundInnovationRV h n sData Φ k) inferInstance]
      (roundInnovationRV h n sData Φ k) :=
  comap_measurable _

private noncomputable def gradEstKernel
    (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ) (γ_k : ℝ)
    (θ_val : EuclideanSpace ℝ (Fin d)) (y : RoundInnovation N d S) :
    EuclideanSpace ℝ (Fin d) :=
  let u1 := ∑ j : Fin N, ((y.1 j).1 / σ_h ^ 2 + (y.2.1 j).1)
  let θ' := θ_val + (γ_k * u1) • y.2.2.1
  let u2 := ∑ i : Fin N, ((y.1 i).2 * normalizedLoss f σ_h i θ' (y.2.2.2 i) + (y.2.1 i).2)
  u2 • y.2.2.1

private lemma stronglyMeasurable_gradEstKernel
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (σ_h γ_k : ℝ) :
    StronglyMeasurable (Function.uncurry (gradEstKernel f σ_h γ_k)) := by
  unfold Function.uncurry gradEstKernel
  have hu1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × RoundInnovation N d S ↦
      ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) :=
    Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun j _ ↦
      ((measurable_fst.comp
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).div_const _).add
        (measurable_fst.comp ((measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hphi : Measurable (fun p : EuclideanSpace ℝ (Fin d) × RoundInnovation N d S ↦
      p.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hθ' : Measurable (fun p : EuclideanSpace ℝ (Fin d) × RoundInnovation N d S ↦
      p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1) :=
    measurable_fst.add ((measurable_const.mul hu1).smul hphi)
  have hu2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × RoundInnovation N d S ↦
      ∑ i : Fin N, ((p.2.1 i).2 *
        normalizedLoss f σ_h i
          (p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1)
          (p.2.2.2.2 i) +
        (p.2.2.1 i).2)) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
    have hh2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × RoundInnovation N d S ↦
        (p.2.1 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    have hs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × RoundInnovation N d S ↦
        p.2.2.2.2 i) :=
      (measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hn2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × RoundInnovation N d S ↦
        (p.2.2.1 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact (hh2.mul (((hf i).comp (hθ'.prodMk hs)).div_const _)).add hn2
  exact (hu2.smul hphi).stronglyMeasurable

private lemma memLp_finset_sum_real {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, MemLp (g i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, g i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) := rfl
    simp [heq, MemLp.zero]
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : ∀ ω, ∑ i ∈ insert a s, g i ω = g a ω + ∑ i ∈ s, g i ω := fun ω ↦
      Finset.sum_insert ha
    simp_rw [heq]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma sq_sum_le_card_mul_sum_sq_fin {M : ℕ} (x : Fin M → ℝ) :
    (∑ i : Fin M, x i) ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, (x i) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin M) := (WithLp.equiv 2 (Fin M → ℝ)).symm (fun _ ↦ (1 : ℝ))
  let v : EuclideanSpace ℝ (Fin M) := (WithLp.equiv 2 (Fin M → ℝ)).symm x
  have hinner : ⟪u, v⟫_ℝ = ∑ i : Fin M, x i := by
    simp [u, v, PiLp.inner_apply]
  have hu_sq : ‖u‖ ^ 2 = (M : ℝ) := by
    simp [u, PiLp.norm_sq_eq_of_L2]
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin M, (x i) ^ 2 := by
    simp [v, PiLp.norm_sq_eq_of_L2]
  have hcs : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  calc
    (∑ i : Fin M, x i) ^ 2 = |⟪u, v⟫_ℝ| ^ 2 := by rw [hinner, sq_abs]
    _ ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
    _ = (M : ℝ) * ∑ i : Fin M, (x i) ^ 2 := by rw [hu_sq, hv_sq]

/-- Square-integrability (`MemLp _ 2 P`) of the gradient estimator $g_k$. -/
theorem gradientEstimate_memLp_two {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {C σ_h K_hh σ_n β₁ β₂ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ) :
    MemLp (gradientEstimate f σ_h γ h n sData Φ θ k) 2 P := by
  have hσ_pos : 0 < σ_h := hchan.1
  have hadapt := (zoflIterate_stronglyAdapted hloss hind hiter).2 k
  have hdom : ∀ ω, ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ≤
      ‖β₂ * ∑ i : Fin N, (|h i (2 * k + 1) ω| * (C / σ_h ^ 2) + |n i (2 * k + 1) ω|)‖ := by
    intro ω
    refine le_trans ?_ (le_abs_self _)
    rw [gradientEstimate_apply, norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul (hpert.2.2.2.1 k ω) ?_ (abs_nonneg _) hpert.2.1.le
    rw [uplinkTwoSignal_apply]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, normalizedLoss_apply, abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hloss.2.2.2.1 i _ _) (sq_nonneg σ_h)) (abs_nonneg _)
  have hdom_L2 : MemLp
      (fun ω ↦ β₂ * ∑ i : Fin N, (|h i (2 * k + 1) ω| * (C / σ_h ^ 2) + |n i (2 * k + 1) ω|))
      2 P := by
    refine MemLp.const_mul ?_ β₂
    exact memLp_finset_sum_real Finset.univ fun i _ ↦
      ((hchan.memLp_four i (2 * k + 1)).mono_exponent (by norm_num)).norm.mul_const (C / σ_h ^ 2)
        |>.add (hnoise.2.2.1 i (2 * k + 1)).norm
  exact hdom_L2.mono (hadapt.mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all P hdom)

private lemma indepFun_prod_left_of_indepFun_prod_right
    {Ω X Y Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X} {g : Ω → Y} {k : Ω → Z}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (h1 : IndepFun f (fun ω ↦ (g ω, k ω)) P)
    (h2 : IndepFun g k P) :
    IndepFun (fun ω ↦ (f ω, g ω)) k P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.prodMk hg).aemeasurable hk.aemeasurable]
  have hm1 := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable
    (hg.prodMk hk).aemeasurable).mp h1
  have hm2 := (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hk.aemeasurable).mp h2
  have hfg : Measure.map (fun ω ↦ (f ω, g ω)) P = (Measure.map f P).prod (Measure.map g P) := by
    have hm_proj : Measurable (fun p : X × Y × Z ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hmap_comp : Measure.map (fun ω ↦ (f ω, g ω)) P =
        Measure.map (fun p : X × Y × Z ↦ (p.1, p.2.1))
          (Measure.map (fun ω ↦ (f ω, (g ω, k ω))) P) :=
      (Measure.map_map hm_proj (hf.prodMk (hg.prodMk hk))).symm
    rw [hmap_comp, hm1]
    ext s hs
    rw [Measure.map_apply hm_proj hs, Measure.prod_apply hs, Measure.prod_apply (hm_proj hs)]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' ((fun p : X × Y × Z ↦ (p.1, p.2.1)) ⁻¹' s) =
        Prod.fst ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply measurable_fst (hs.preimage measurable_prodMk_left),
      hm2, Measure.map_fst_prod, measure_univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul]
  have hassoc : Measure.map (fun ω ↦ ((f ω, g ω), k ω)) P =
      Measure.map MeasurableEquiv.prodAssoc.symm
        (Measure.map (fun ω ↦ (f ω, (g ω, k ω))) P) :=
    (Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (hf.prodMk (hg.prodMk hk))).symm
  rw [hassoc, hm1, hm2, ← Measure.prodAssoc_prod,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
  simp [hfg]

/-- **Lemma 2 (`\label{norm}`, Appendix B.2 `\label{norm-sq}`)**: Under Assumptions 1–3, the
conditional expected squared norm of the gradient estimator satisfies
$\mathbb{E}[\|g_k\|^2 \mid \mathcal{F}_k] \le c_2 = \beta_2^2 N \big(\frac{N C^2}{\sigma_h^2} +
\sigma_n^2\big)$ almost surely. -/
theorem condExp_gradientEstimate_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {C σ_h K_hh σ_n β₁ β₂ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ) :
    P[fun ω ↦ ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun _ ↦ gradNormSqBound N β₂ C σ_h σ_n := by
  have hσ_pos : 0 < σ_h := hchan.1
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hg_L2 := gradientEstimate_memLp_two hnoise hpert hloss hchan hind hiter k
  have hRV_meas : Measurable (roundInnovationRV h n sData Φ k) :=
    (measurable_pi_iff.mpr fun i ↦ (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)).prodMk
      ((measurable_pi_iff.mpr fun i ↦ (hnoise.2.1 i _).prodMk (hnoise.2.1 i _)).prodMk
        ((hpert.2.2.1 k).prodMk (measurable_pi_iff.mpr fun i ↦ hind.2.1 i _)))
  let φ : EuclideanSpace ℝ (Fin d) → RoundInnovation N d S → ℝ :=
    fun θ_val y ↦ ‖gradEstKernel f σ_h (γ k) θ_val y‖ ^ 2
  have hφ_sm : StronglyMeasurable (Function.uncurry φ) :=
    ((stronglyMeasurable_gradEstKernel hloss.2.2.1 σ_h (γ k)).norm.pow 2)
  have hdisint := condExp_comp_of_indep
    (MeasurableSpace.comap (roundInnovationRV h n sData Φ k) inferInstance) (ℱ k)
    hRV_meas.comap_le (ℱ.le k)
    (hind.2.2.2.2.2.2.2.2.2.1 k)
    (hadapt.1 k).measurable (measurable_roundInnovationRV h n sData Φ k)
    hφ_sm hg_L2.norm.integrable_sq
  refine hdisint.trans_le (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hmap_int : ∫ y, φ (θ k ω) y ∂(Measure.map (roundInnovationRV h n sData Φ k) P) =
      ∫ ω', φ (θ k ω) (roundInnovationRV h n sData Φ k ω') ∂P :=
    integral_map hRV_meas.aemeasurable
      (hφ_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  rw [hmap_int]
  set θ_val : EuclideanSpace ℝ (Fin d) := θ k ω
  let A : Ω → ℝ := fun ω' ↦ ∑ i : Fin N,
    h i (2 * k + 1) ω' *
      normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
        (sData i (2 * k + 1) ω')
  let B : Ω → ℝ := fun ω' ↦ ∑ i : Fin N, n i (2 * k + 1) ω'
  have hA_meas : Measurable A := by
    unfold A
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hu1 : Measurable (uplinkOneSignal σ_h h n k) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((hchan.2.2.2.1 j _).div_const _).add (hnoise.2.1 j _)
    have hθ' : Measurable (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k) :=
      measurable_const.add ((measurable_const.mul hu1).smul (hpert.2.2.1 k))
    exact (hchan.2.2.2.1 i _).mul
      (((hloss.2.2.1 i).comp (hθ'.prodMk (hind.2.1 i _))).div_const _)
  have hA_bdd : ∀ ω', |A ω'| ≤ ∑ i : Fin N, |h i (2 * k + 1) ω'| * (C / σ_h ^ 2) := by
    intro ω'
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, normalizedLoss_apply, abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hloss.2.2.2.1 i _ _) (sq_nonneg σ_h)) (abs_nonneg _)
  have hA_L2 : MemLp A 2 P := by
    have hdom : MemLp (fun ω' ↦ ∑ i : Fin N, |h i (2 * k + 1) ω'| * (C / σ_h ^ 2)) 2 P :=
      memLp_finset_sum_real Finset.univ fun i _ ↦
        ((hchan.memLp_four i (2 * k + 1)).mono_exponent (by norm_num)).norm.mul_const _
    exact hdom.mono' hA_meas.aemeasurable.aestronglyMeasurable
      (ae_of_all P fun ω' ↦ (Real.norm_eq_abs _).trans_le (hA_bdd ω'))
  have hB_L2 : MemLp B 2 P :=
    memLp_finset_sum_real Finset.univ fun i _ ↦ hnoise.2.2.1 i (2 * k + 1)
  have hcross : ∫ ω', A ω' * B ω' ∂P = 0 := by
    have hsum_eq : (fun ω' ↦ A ω' * B ω') =
        fun ω' ↦ ∑ j : Fin N, A ω' * n j (2 * k + 1) ω' := by
      ext ω'; simp [B, Finset.mul_sum]
    rw [hsum_eq, integral_finset_sum_real (g := fun j ω' ↦ A ω' * n j (2 * k + 1) ω')
      Finset.univ fun j _ ↦ hA_L2.integrable_mul (hnoise.2.2.1 j (2 * k + 1))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    let X₁ : Ω → (Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S) :=
      fun ω' ↦ (fun i ↦ (h i (2 * k) ω', h i (2 * k + 1) ω'),
        Φ k ω', fun i ↦ sData i (2 * k + 1) ω')
    let X₂ : Ω → (Fin N → ℝ) := fun ω' i ↦ n i (2 * k) ω'
    let X₃ : Ω → ℝ := n j (2 * k + 1)
    have hX₁ : Measurable X₁ :=
      (measurable_pi_iff.mpr fun i ↦ (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)).prodMk
        ((hpert.2.2.1 k).prodMk (measurable_pi_iff.mpr fun i ↦ hind.2.1 i _))
    have hX₂ : Measurable X₂ := measurable_pi_iff.mpr fun i ↦ hnoise.2.1 i (2 * k)
    have hX₃ : Measurable X₃ := hnoise.2.1 j (2 * k + 1)
    have hX₁_ind_n : IndepFun X₁ (fun ω' i ↦ (n i (2 * k) ω', n i (2 * k + 1) ω')) P := by
      have h_hn : IndepFun (fun ω' i ↦ (h i (2 * k) ω', h i (2 * k + 1) ω'))
          (fun ω' ↦ ((Φ k ω', fun i ↦ sData i (2 * k + 1) ω'),
            fun i ↦ (n i (2 * k) ω', n i (2 * k + 1) ω'))) P :=
        (hind.2.2.2.2.2.2.2.2.2.2.1 k).comp measurable_id (measurable_snd.prodMk measurable_fst)
      have h_n_rest : IndepFun (fun ω' ↦ (Φ k ω', fun i ↦ sData i (2 * k + 1) ω'))
          (fun ω' i ↦ (n i (2 * k) ω', n i (2 * k + 1) ω')) P :=
        (hind.2.2.2.2.2.2.2.2.2.2.2.1 k).symm
      exact indepFun_prod_left_of_indepFun_prod_right
        (measurable_pi_iff.mpr fun i ↦ (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _))
        ((hpert.2.2.1 k).prodMk (measurable_pi_iff.mpr fun i ↦ hind.2.1 i _))
        (measurable_pi_iff.mpr fun i ↦ (hnoise.2.1 i _).prodMk (hnoise.2.1 i _))
        h_hn h_n_rest
    have h123 : IndepFun X₁ (fun ω' ↦ (X₂ ω', X₃ ω')) P :=
      hX₁_ind_n.comp measurable_id
        ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_snd.comp (measurable_pi_apply j)))
    have h23 : IndepFun X₂ X₃ P := by
      let S₁ : Finset (Fin N × ℕ) := Finset.univ.image fun i : Fin N ↦ (i, 2 * k)
      let S₂ : Finset (Fin N × ℕ) := {(j, 2 * k + 1)}
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hp1 hp2
        obtain ⟨i, rfl⟩ := hp1
        have h2 := congr_arg Prod.snd hp2
        simp only at h2
        omega
      have hind_s := hnoise.2.2.2.2.2.indepFun_finset S₁ S₂ hdisj
        fun p ↦ hnoise.2.1 p.1 p.2
      have hπ1 : Measurable (fun f : S₁ → ℝ ↦ fun i : Fin N ↦
          f ⟨(i, 2 * k), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hπ2 : Measurable (fun f : S₂ → ℝ ↦
          f ⟨(j, 2 * k + 1), Finset.mem_singleton.mpr rfl⟩) :=
        measurable_pi_apply _
      exact hind_s.comp hπ1 hπ2
    have h12_3 : IndepFun (fun ω' ↦ (X₁ ω', X₂ ω')) X₃ P :=
      indepFun_prod_left_of_indepFun_prod_right hX₁ hX₂ hX₃ h123 h23
    let gA : ((Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)) × (Fin N → ℝ) → ℝ :=
      fun q ↦ ∑ i : Fin N, (q.1.1 i).2 *
        normalizedLoss f σ_h i
          (θ_val + (γ k * ∑ r : Fin N, ((q.1.1 r).1 / σ_h ^ 2 + q.2 r)) • q.1.2.1)
          (q.1.2.2 i)
    have hgA_meas : Measurable gA := by
      unfold gA
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hu1 : Measurable (fun q : ((Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)) ×
          (Fin N → ℝ) ↦ ∑ r : Fin N, ((q.1.1 r).1 / σ_h ^ 2 + q.2 r)) :=
        Finset.measurable_sum Finset.univ fun r _ ↦
          ((measurable_fst.comp
            ((measurable_pi_apply r).comp (measurable_fst.comp measurable_fst))).div_const _).add
            ((measurable_pi_apply r).comp measurable_snd)
      have hphi : Measurable (fun q : ((Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)) ×
          (Fin N → ℝ) ↦ q.1.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hθ' : Measurable (fun q : ((Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)) ×
          (Fin N → ℝ) ↦
          θ_val + (γ k * ∑ r : Fin N, ((q.1.1 r).1 / σ_h ^ 2 + q.2 r)) • q.1.2.1) :=
        measurable_const.add ((measurable_const.mul hu1).smul hphi)
      have hs : Measurable (fun q : ((Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)) ×
          (Fin N → ℝ) ↦ q.1.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have hh2 : Measurable (fun q : ((Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)) ×
          (Fin N → ℝ) ↦ (q.1.1 i).2) :=
        measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
      exact hh2.mul (((hloss.2.2.1 i).comp (hθ'.prodMk hs)).div_const _)
    have hA_ind : IndepFun A (n j (2 * k + 1)) P := h12_3.comp hgA_meas measurable_id
    rw [hA_ind.integral_fun_mul_eq_mul_integral hA_L2.aestronglyMeasurable
      (hnoise.2.2.1 j (2 * k + 1)).aestronglyMeasurable, hnoise.2.2.2.1 j (2 * k + 1), mul_zero]
  have hB_sq : ∫ ω', B ω' ^ 2 ∂P = (N : ℝ) * σ_n ^ 2 := by
    have hsq_expand : ∀ ω', B ω' ^ 2 =
        ∑ i : Fin N, ((n i (2 * k + 1) ω') ^ 2 +
          ∑ j ∈ Finset.univ.erase i, n i (2 * k + 1) ω' * n j (2 * k + 1) ω') := by
      intro ω'
      simp only [B, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp_rw [hsq_expand]
    rw [integral_finset_sum_real
      (g := fun i ω' ↦ (n i (2 * k + 1) ω') ^ 2 +
        ∑ j ∈ Finset.univ.erase i, n i (2 * k + 1) ω' * n j (2 * k + 1) ω')
      Finset.univ fun i _ ↦
        (hnoise.2.2.1 i (2 * k + 1)).integrable_sq.add
          (integrable_finset_sum_real _ fun j _ ↦
            (hnoise.2.2.1 i (2 * k + 1)).integrable_mul (hnoise.2.2.1 j (2 * k + 1)))]
    have hterm : ∀ i : Fin N,
        ∫ ω', ((n i (2 * k + 1) ω') ^ 2 +
          ∑ j ∈ Finset.univ.erase i, n i (2 * k + 1) ω' * n j (2 * k + 1) ω') ∂P = σ_n ^ 2 := by
      intro i
      rw [integral_add
        (f := fun ω' ↦ (n i (2 * k + 1) ω') ^ 2)
        (g := fun ω' ↦ ∑ j ∈ Finset.univ.erase i, n i (2 * k + 1) ω' * n j (2 * k + 1) ω')
        (hnoise.2.2.1 i (2 * k + 1)).integrable_sq
        (integrable_finset_sum_real _ fun j _ ↦
          (hnoise.2.2.1 i (2 * k + 1)).integrable_mul (hnoise.2.2.1 j (2 * k + 1))),
        hnoise.2.2.2.2.1 i (2 * k + 1), integral_finset_sum_real
          (g := fun j ω' ↦ n i (2 * k + 1) ω' * n j (2 * k + 1) ω') _ fun j _ ↦
          (hnoise.2.2.1 i (2 * k + 1)).integrable_mul (hnoise.2.2.1 j (2 * k + 1))]
      have hoff : ∑ j ∈ Finset.univ.erase i,
          ∫ ω', n i (2 * k + 1) ω' * n j (2 * k + 1) ω' ∂P = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hij : (i, 2 * k + 1) ≠ (j, 2 * k + 1) := by
          intro heq
          exact (Finset.ne_of_mem_erase hj).symm (Prod.mk.inj heq).1
        have hind_ij := hnoise.2.2.2.2.2.indepFun hij
        rw [hind_ij.integral_fun_mul_eq_mul_integral
          (hnoise.2.2.1 i (2 * k + 1)).aestronglyMeasurable
          (hnoise.2.2.1 j (2 * k + 1)).aestronglyMeasurable,
          hnoise.2.2.2.1 i (2 * k + 1), zero_mul]
      rw [hoff, add_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA_sq : ∫ ω', A ω' ^ 2 ∂P ≤ (N : ℝ) * ((N : ℝ) * C ^ 2 / σ_h ^ 2) := by
    have hpw : ∀ ω', A ω' ^ 2 ≤
        ((N : ℝ) * (C / σ_h ^ 2) ^ 2) * ∑ i : Fin N, (h i (2 * k + 1) ω') ^ 2 := by
      intro ω'
      have hcs : A ω' ^ 2 ≤ (N : ℝ) * ∑ i : Fin N,
          (h i (2 * k + 1) ω' *
            normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
              (sData i (2 * k + 1) ω')) ^ 2 :=
        sq_sum_le_card_mul_sum_sq_fin fun i : Fin N ↦
          h i (2 * k + 1) ω' *
            normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
              (sData i (2 * k + 1) ω')
      refine hcs.trans ?_
      conv_rhs => rw [mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg N)
      rw [mul_pow, mul_comm ((C / σ_h ^ 2) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hloss_sq :
          |normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
            (sData i (2 * k + 1) ω')| ≤ C / σ_h ^ 2 := by
        rw [normalizedLoss_apply, abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
        exact div_le_div_of_nonneg_right (hloss.2.2.2.1 i _ _) (sq_nonneg σ_h)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hloss_sq 2
    have hint_rhs : Integrable
        (fun ω' ↦ ((N : ℝ) * (C / σ_h ^ 2) ^ 2) * ∑ i : Fin N, (h i (2 * k + 1) ω') ^ 2) P :=
      (integrable_finset_sum_real Finset.univ fun i _ ↦
        ((hchan.memLp_four i (2 * k + 1)).mono_exponent (by norm_num)).integrable_sq).const_mul _
    calc
      ∫ ω', A ω' ^ 2 ∂P
        ≤ ∫ ω', ((N : ℝ) * (C / σ_h ^ 2) ^ 2) * ∑ i : Fin N, (h i (2 * k + 1) ω') ^ 2 ∂P :=
          integral_mono hA_L2.integrable_sq hint_rhs hpw
      _ = ((N : ℝ) * (C / σ_h ^ 2) ^ 2) *
            ∑ i : Fin N, ∫ ω', (h i (2 * k + 1) ω') ^ 2 ∂P := by
          rw [integral_const_mul, integral_finset_sum_real
            (g := fun i ω' ↦ (h i (2 * k + 1) ω') ^ 2) Finset.univ fun i _ ↦
              ((hchan.memLp_four i (2 * k + 1)).mono_exponent (by norm_num)).integrable_sq]
      _ = ((N : ℝ) * (C / σ_h ^ 2) ^ 2) * ((N : ℝ) * σ_h ^ 2) := by
          simp_rw [hchan.integral_sq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (N : ℝ) * ((N : ℝ) * C ^ 2 / σ_h ^ 2) := by
          field_simp [hσ_pos.ne']
  have hphi_pw : ∀ ω',
      φ θ_val (roundInnovationRV h n sData Φ k ω') ≤ β₂ ^ 2 * (A ω' + B ω') ^ 2 := by
    intro ω'
    dsimp only [φ, gradEstKernel, roundInnovationRV, A, B]
    simp only [perturbedModel_apply, uplinkOneSignal_apply, Finset.sum_add_distrib]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hpert.2.2.2.1 k ω') 2) (sq_nonneg _)
  have hint_phi : Integrable (fun ω' ↦ φ θ_val (roundInnovationRV h n sData Φ k ω')) P := by
    refine ((hA_L2.add hB_L2).integrable_sq.const_mul (β₂ ^ 2)).mono' ?_
      (ae_of_all P fun ω' ↦ ?_)
    · exact ((hφ_sm.comp_measurable measurable_prodMk_left).comp_measurable
        hRV_meas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hphi_pw ω'
  have hAB_expand : ∫ ω', (A ω' + B ω') ^ 2 ∂P =
      ∫ ω', A ω' ^ 2 ∂P + ∫ ω', B ω' ^ 2 ∂P := by
    have hexp : ∀ ω', (A ω' + B ω') ^ 2 = (A ω' ^ 2 + B ω' ^ 2) + 2 * (A ω' * B ω') :=
      fun ω' ↦ by ring
    simp_rw [hexp]
    rw [integral_add (f := fun ω' ↦ A ω' ^ 2 + B ω' ^ 2) (g := fun ω' ↦ 2 * (A ω' * B ω'))
        (hA_L2.integrable_sq.add hB_L2.integrable_sq)
        ((hA_L2.integrable_mul hB_L2).const_mul 2),
      integral_add (f := fun ω' ↦ A ω' ^ 2) (g := fun ω' ↦ B ω' ^ 2)
        hA_L2.integrable_sq hB_L2.integrable_sq,
      integral_const_mul, hcross, mul_zero, add_zero]
  calc
    ∫ ω', φ θ_val (roundInnovationRV h n sData Φ k ω') ∂P
      ≤ ∫ ω', β₂ ^ 2 * (A ω' + B ω') ^ 2 ∂P :=
        integral_mono hint_phi ((hA_L2.add hB_L2).integrable_sq.const_mul _) hphi_pw
    _ = β₂ ^ 2 * (∫ ω', A ω' ^ 2 ∂P + ∫ ω', B ω' ^ 2 ∂P) := by
        rw [integral_const_mul, hAB_expand]
    _ ≤ β₂ ^ 2 * ((N : ℝ) * ((N : ℝ) * C ^ 2 / σ_h ^ 2) + (N : ℝ) * σ_n ^ 2) := by
        rw [hB_sq]
        exact mul_le_mul_of_nonneg_left (add_le_add_left hA_sq _) (sq_nonneg β₂)
    _ = gradNormSqBound N β₂ C σ_h σ_n := by
        rw [gradNormSqBound_def]; ring

/-- Unconditional second-moment bound $\mathbb{E}[\|g_k\|^2] \le c_2$ obtained by taking
expectations in `condExp_gradientEstimate_norm_sq_le`. -/
theorem integral_gradientEstimate_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {C σ_h K_hh σ_n β₁ β₂ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ) :
    ∫ ω, ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 ∂P ≤
      gradNormSqBound N β₂ C σ_h σ_n := by
  have hg_L2 := gradientEstimate_memLp_two hnoise hpert hloss hchan hind hiter k
  have hce := condExp_gradientEstimate_norm_sq_le hnoise hpert hloss hchan hind hiter k
  calc
    ∫ ω, ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 ∂P
      = ∫ ω, (P[fun ω' ↦ ‖gradientEstimate f σ_h γ h n sData Φ θ k ω'‖ ^ 2 | ℱ k]) ω ∂P :=
        (integral_condExp (ℱ.le k)).symm
    _ ≤ ∫ _ω, gradNormSqBound N β₂ C σ_h σ_n ∂P :=
        integral_mono_ae integrable_condExp (integrable_const _) hce
    _ = gradNormSqBound N β₂ C σ_h σ_n := by
        rw [integral_const, probReal_univ, one_smul]

/-- Strict positivity of `gradNormSqBound` when $N \ge 1$, $\beta_2 > 0$, $C > 0$, and
$\sigma_h > 0$. -/
lemma gradNormSqBound_pos [NeZero N] {β₂ C σ_h σ_n : ℝ}
    (hβ₂ : 0 < β₂) (hC : 0 < C) (hσ_h : 0 < σ_h) (hσ_n : 0 ≤ σ_n) :
    0 < gradNormSqBound N β₂ C σ_h σ_n := by
  rw [gradNormSqBound_def]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : 0 < (N : ℝ) * C ^ 2 / σ_h ^ 2 + σ_n ^ 2 :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos hN (sq_pos_of_pos hC)) (sq_pos_of_pos hσ_h))
      (pow_nonneg hσ_n 2)
  exact mul_pos (mul_pos (sq_pos_of_pos hβ₂) hN) h1

/-- **Lemma 2 (`\label{norm}`, existential form)**: Under Assumptions 1–3, for $N \ge 1$ there
exists a positive constant $c_2 > 0$ such that
$\mathbb{E}[\|g_k\|^2 \mid \mathcal{F}_k] \le c_2$ almost surely for all $k \in \mathbb{N}$. -/
theorem exists_gradNormSqBound [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {C σ_h K_hh σ_n β₁ β₂ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) :
    ∃ c₂ > 0, ∀ k : ℕ,
      P[fun ω ↦ ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂ :=
  ⟨gradNormSqBound N β₂ C σ_h σ_n,
    gradNormSqBound_pos hpert.2.1 hloss.1 hchan.1 hnoise.1,
    condExp_gradientEstimate_norm_sq_le hnoise hpert hloss hchan hind hiter⟩

end SecondMomentBound

end Papers.arxiv_2401_17460
