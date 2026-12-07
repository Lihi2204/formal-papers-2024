module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v3),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20124.MasterTheorem
public import Mathlib.MeasureTheory.Measure.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of Distributionally Robust Covariance Estimators

Analytical, shrinkage, condition-number, and strong-consistency properties of the
distributionally robust covariance estimator under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.tendsto_gammaDualEq_nhdsWithin_zero`,
  `Papers.arxiv_2405_20124.prop_nonlinear_equation_gamma_opt`,
  `Papers.arxiv_2405_20124.lem_gamma_star`: boundary limits and regularity of the dual
  residual $F(\gamma)$, and monotonicity of $\gamma^\star(\varepsilon)$ in $\varepsilon$.
- `Papers.arxiv_2405_20124.epsBar`, `Papers.arxiv_2405_20124.xStarExt`,
  `Papers.arxiv_2405_20124.prop_eigen_decreasing`: monotone shrinkage of
  $x^\star(\varepsilon)$ to $0$ on $[0, \bar{\varepsilon}]$ and Loewner sandwich
  $0 \preceq X^\star \preceq \widehat{\Sigma}$.
- `Papers.arxiv_2405_20124.lem_cond_decrease`,
  `Papers.arxiv_2405_20124.prop_condition`: generalized monotonicity of the eigenvalue map
  $s(\gamma, b)$ and condition number improvement $\kappa(X^\star) \le \kappa(\widehat{\Sigma})$.
- `Papers.arxiv_2405_20124.prop_consistency_deterministic`,
  `Papers.arxiv_2405_20124.prop_consistency`: deterministic and almost-sure strong consistency
  of $X^\star_n$ as $\widehat{\Sigma}_n \to \Sigma_0$ and $\varepsilon_n \to 0$.

## Source correspondence

- `main.tex` (Section 2.3 and Appendix C):
  Proposition `\label{prop:nonlinear_equation_gamma_opt}`, Lemma `\label{lem:gamma_star}`,
  Proposition `\label{prop:eigen_decreasing}`, Lemma `\label{lemma:cond_decrease}`,
  Proposition `\label{prop:condition}`, and Proposition `\label{prop:consistency}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20124

open Matrix Finset Filter Topology

section NonlinearEquationAndGammaMonotonicity

private lemma tendsto_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma tendsto_untopD_of_ne_top {α : Type*} {l : Filter α} {f : α → WithTop ℝ} {r : ℝ}
    (htend : Tendsto f l (𝓝 (r : WithTop ℝ))) (hfin : ∀ᶠ x in l, f x ≠ ⊤) :
    Tendsto (fun x ↦ (f x).untopD 0) l (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hmem : Set.Ioo ((r - δ : ℝ) : WithTop ℝ) ((r + δ : ℝ) : WithTop ℝ) ∈ 𝓝 (r : WithTop ℝ) :=
    Ioo_mem_nhds (WithTop.coe_lt_coe.mpr (by linarith)) (WithTop.coe_lt_coe.mpr (by linarith))
  filter_upwards [htend.eventually hmem, hfin] with x hx hne
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨y, hy⟩
  rw [← hy] at hx ⊢
  rw [WithTop.untopD_coe, Real.dist_eq, abs_lt]
  exact ⟨by linarith [WithTop.coe_lt_coe.mp hx.1], by linarith [WithTop.coe_lt_coe.mp hx.2]⟩

private lemma dReal_self_eq_zero {p : ℕ} {D : MatrixDiv p} {d : GenDiv}
    (hSpec : SpectralDivergence D d) (hp : 0 < p) {b : ℝ}
    (hb : 0 ≤ b) (hfin : d b b ≠ ⊤) : dReal d b b = 0 := by
  rw [dReal_def, (hSpec.d_eq_zero_iff hp hb hb hfin).mpr rfl]
  rfl

private lemma dReal_pos_of_mem_Ioo {p : ℕ} {D : MatrixDiv p} {d : GenDiv}
    (hSpec : SpectralDivergence D d) (hp : 0 < p) (hConv : GeneratorConvexSmooth d)
    {a b : ℝ} (hb : 0 < b) (ha : a ∈ Set.Ioo 0 b) : 0 < dReal d a b := by
  have hfin := hConv.finite_on_Ioc b hb a ⟨ha.1, ha.2.le⟩
  refine lt_of_le_of_ne (dReal_nonneg hSpec hp ha.1.le hb.le) fun hzero ↦ ha.2.ne ?_
  exact (hSpec.d_eq_zero_iff hp ha.1.le hb.le hfin).mp
    (by rw [← coe_dReal hfin, ← hzero, WithTop.coe_zero])

private lemma tendsto_withTop_add_nonneg {α : Type*} {l : Filter α} {f g : α → WithTop ℝ}
    {a b : WithTop ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hf_nn : ∀ᶠ x in l, 0 ≤ f x) (hg_nn : ∀ᶠ x in l, 0 ≤ g x) :
    Tendsto (fun x ↦ f x + g x) l (𝓝 (a + b)) := by
  cases a with
  | top =>
    rw [top_add]
    refine tendsto_order.mpr ⟨fun M hM ↦ ?_, fun _ hlt ↦ (not_lt_of_ge le_top hlt).elim⟩
    rcases M with _ | m
    · exact (lt_irrefl _ hM).elim
    · have hm : Set.Ioi (m : WithTop ℝ) ∈ 𝓝 (⊤ : WithTop ℝ) :=
        Ioi_mem_nhds (WithTop.coe_lt_top m)
      filter_upwards [hf.eventually hm, hg_nn] with x hx hgx
      exact lt_of_lt_of_le hx (le_add_of_nonneg_right hgx)
  | coe ra =>
    cases b with
    | top =>
      rw [add_top]
      refine tendsto_order.mpr ⟨fun M hM ↦ ?_, fun _ hlt ↦ (not_lt_of_ge le_top hlt).elim⟩
      rcases M with _ | m
      · exact (lt_irrefl _ hM).elim
      · have hm : Set.Ioi (m : WithTop ℝ) ∈ 𝓝 (⊤ : WithTop ℝ) :=
          Ioi_mem_nhds (WithTop.coe_lt_top m)
        filter_upwards [hg.eventually hm, hf_nn] with x hx hfx
        exact lt_of_lt_of_le hx (le_add_of_nonneg_left hfx)
    | coe rb =>
      rw [← WithTop.coe_add]
      have hfa : ∀ᶠ x in l, f x ≠ ⊤ := by
        have hmem : Set.Iio ((ra + 1 : ℝ) : WithTop ℝ) ∈ 𝓝 (ra : WithTop ℝ) :=
          Iio_mem_nhds (WithTop.coe_lt_coe.mpr (by linarith))
        filter_upwards [hf.eventually hmem] with x hx
        exact hx.ne_top
      have hgb : ∀ᶠ x in l, g x ≠ ⊤ := by
        have hmem : Set.Iio ((rb + 1 : ℝ) : WithTop ℝ) ∈ 𝓝 (rb : WithTop ℝ) :=
          Iio_mem_nhds (WithTop.coe_lt_coe.mpr (by linarith))
        filter_upwards [hg.eventually hmem] with x hx
        exact hx.ne_top
      have hr : Tendsto (fun x ↦ (f x).untopD 0 + (g x).untopD 0) l (𝓝 (ra + rb)) :=
        (tendsto_untopD_of_ne_top hf hfa).add (tendsto_untopD_of_ne_top hg hgb)
      refine (WithTop.continuous_coe.tendsto (ra + rb)).comp hr |>.congr' ?_
      filter_upwards [hfa, hgb] with x hfx hgx
      rcases WithTop.ne_top_iff_exists.mp hfx with ⟨rx, hrx⟩
      rcases WithTop.ne_top_iff_exists.mp hgx with ⟨ry, hry⟩
      simp [← hrx, ← hry]

private lemma tendsto_withTop_sum_nonneg {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → WithTop ℝ} {g : ι → WithTop ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i)))
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine tendsto_withTop_add_nonneg (hf i (mem_insert_self i s))
      (ih (fun j hj ↦ hf j (mem_insert_of_mem hj)) (fun j hj ↦ hf_nn j (mem_insert_of_mem hj)))
      (Filter.Eventually.of_forall (hf_nn i (mem_insert_self i s)))
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_nonneg fun j hj ↦
        hf_nn j (mem_insert_of_mem hj) x)

variable {p : ℕ} {D : MatrixDiv p} {d : GenDiv} {xhat : Fin p → ℝ} {ε : ℝ}

private lemma tendsto_d_eigenvalueMap_nhdsWithin_zero (hSpec : SpectralDivergence D d)
    (hp : 0 < p) (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i) (i : Fin p) :
    Tendsto (fun γ ↦ d (eigenvalueMap d γ (xhat i)) (xhat i)) (𝓝[>] 0) (𝓝 (d 0 (xhat i))) := by
  rcases eq_or_lt_of_le (hxhat_nn i) with hx0 | hx_pos
  · have hc : (fun γ ↦ d (eigenvalueMap d γ (xhat i)) (xhat i)) = fun _ ↦ d 0 (xhat i) := by
      ext γ; rw [← hx0, eigenvalueMap_zero_right]
    rw [hc]
    exact tendsto_const_nhds
  · refine (hSpec.continuousOn_first (xhat i) hx_pos 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).tendsto.comp
      ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_eigenvalueMap_nhdsWithin_zero hSpec hp hConv hx_pos)
      (Filter.Eventually.of_forall fun γ ↦ eigenvalueMap_nonneg d γ (xhat i))

/-- Right-hand limit at $\gamma \downarrow 0$ of the extended-real dual divergence sum
$\sum_{i=1}^p d(s(\gamma, \widehat{x}_i), \widehat{x}_i)$. -/
theorem tendsto_gammaDualEq_nhdsWithin_zero (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i) :
    Tendsto (gammaDualEq d xhat) (𝓝[>] 0) (𝓝 (∑ i, d 0 (xhat i))) := by
  rw [funext (gammaDualEq_apply d xhat)]
  refine tendsto_withTop_sum_nonneg Finset.univ
    (fun i _ ↦ tendsto_d_eigenvalueMap_nhdsWithin_zero hSpec hp hConv hxhat_nn i)
    fun i _ γ ↦ hSpec.d_nonneg hp (eigenvalueMap_nonneg d γ (xhat i)) (hxhat_nn i)

/-- Right-hand limit at $\gamma \downarrow 0$ of the real-valued dual residual $F(\gamma)$ when
$d(0, \widehat{x}_i) < \infty$ for all $i$. -/
theorem tendsto_gammaResidual_nhdsWithin_zero_of_ne_top (hSpec : SpectralDivergence D d)
    (hp : 0 < p) (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤) (ε : ℝ) (hfin : ∀ i, d 0 (xhat i) ≠ ⊤) :
    Tendsto (gammaResidual d xhat ε) (𝓝[>] 0) (𝓝 ((∑ i, dReal d 0 (xhat i)) - ε)) := by
  rw [funext (gammaResidual_apply d xhat ε)]
  refine (tendsto_sum_real Finset.univ fun i _ ↦ ?_).sub tendsto_const_nhds
  have ht := tendsto_d_eigenvalueMap_nhdsWithin_zero hSpec hp hConv hxhat_nn i
  rw [← coe_dReal (hfin i)] at ht
  refine tendsto_untopD_of_ne_top ht ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact d_eigenvalueMap_ne_top hSpec hConv hxhat_nn hdom hγ i

/-- Divergence to $+\infty$ of $F(\gamma)$ as $\gamma \downarrow 0$ when $d(0, \widehat{x}_i) =
\infty$ for some $i$. -/
theorem tendsto_gammaResidual_nhdsWithin_zero_of_exists_top (hSpec : SpectralDivergence D d)
    (hp : 0 < p) (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤) (ε : ℝ) (htop : ∃ i, d 0 (xhat i) = ⊤) :
    Tendsto (gammaResidual d xhat ε) (𝓝[>] 0) atTop := by
  obtain ⟨i₀, hi₀⟩ := htop
  have ht := tendsto_d_eigenvalueMap_nhdsWithin_zero hSpec hp hConv hxhat_nn i₀
  rw [hi₀] at ht
  rw [tendsto_atTop]
  intro M
  have hm : Set.Ioi ((M + ε : ℝ) : WithTop ℝ) ∈ 𝓝 (⊤ : WithTop ℝ) :=
    Ioi_mem_nhds (WithTop.coe_lt_top (M + ε))
  filter_upwards [ht.eventually hm, self_mem_nhdsWithin] with γ hγ_gt hγ_pos
  have hfin₀ := d_eigenvalueMap_ne_top hSpec hConv hxhat_nn hdom hγ_pos i₀
  have hlt : M + ε < dReal d (eigenvalueMap d γ (xhat i₀)) (xhat i₀) := by
    rw [← coe_dReal hfin₀, WithTop.coe_lt_coe] at hγ_gt
    exact hγ_gt
  have hle : dReal d (eigenvalueMap d γ (xhat i₀)) (xhat i₀) ≤
      ∑ i, dReal d (eigenvalueMap d γ (xhat i)) (xhat i) :=
    Finset.single_le_sum (fun i _ ↦ dReal_nonneg hSpec hp
      (eigenvalueMap_nonneg d γ (xhat i)) (hxhat_nn i)) (mem_univ i₀)
  rw [gammaResidual_apply]
  linarith

/-- Structural properties of the univariate dual equation $F(\gamma) = 0$: differentiability and
strict antitonicity on $(0, \infty)$, positivity of the limit as $\gamma \downarrow 0$, and
negativity of the limit as $\gamma \to \infty$. -/
theorem prop_nonlinear_equation_gamma_opt (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hReg : InputRegularity d xhat ε) :
    DifferentiableOn ℝ (gammaResidual d xhat ε) (Set.Ioi 0) ∧
    StrictAntiOn (gammaResidual d xhat ε) (Set.Ioi 0) ∧
    (Tendsto (gammaDualEq d xhat) (𝓝[>] 0) (𝓝 (∑ i, d 0 (xhat i))) ∧
      (ε : WithTop ℝ) < ∑ i, d 0 (xhat i)) ∧
    (((∀ i, d 0 (xhat i) ≠ ⊤) →
        Tendsto (gammaResidual d xhat ε) (𝓝[>] 0) (𝓝 ((∑ i, dReal d 0 (xhat i)) - ε)) ∧
        0 < (∑ i, dReal d 0 (xhat i)) - ε) ∧
      ((∃ i, d 0 (xhat i) = ⊤) → Tendsto (gammaResidual d xhat ε) (𝓝[>] 0) atTop)) ∧
    (Tendsto (gammaResidual d xhat ε) atTop (𝓝 (-ε)) ∧ -ε < 0) := by
  refine ⟨differentiableOn_gammaResidual_Ioi hSpec hConv ε hxhat_nn,
    strictAntiOn_gammaResidual_Ioi hSpec hConv hxhat_nn hReg,
    ⟨tendsto_gammaDualEq_nhdsWithin_zero hSpec hReg.pos_p hConv hxhat_nn, hReg.eps_lt_bar⟩,
    ⟨fun hfin ↦ ?_, fun htop ↦ tendsto_gammaResidual_nhdsWithin_zero_of_exists_top
      hSpec hReg.pos_p hConv hxhat_nn hReg.diag_dom ε htop⟩,
    tendsto_gammaResidual_atTop hSpec hConv ε hxhat_nn hReg.diag_dom,
    neg_lt_zero.mpr hReg.eps_pos⟩
  have hcoe : ((∑ i, dReal d 0 (xhat i) : ℝ) : WithTop ℝ) = ∑ i, d 0 (xhat i) := by
    rw [WithTop.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ coe_dReal (hfin i)
  have hpos : 0 < (∑ i, dReal d 0 (xhat i)) - ε := by
    have hb := hReg.eps_lt_bar
    rw [← hcoe, WithTop.coe_lt_coe] at hb
    linarith
  exact ⟨tendsto_gammaResidual_nhdsWithin_zero_of_ne_top hSpec hReg.pos_p hConv hxhat_nn
    hReg.diag_dom ε hfin, hpos⟩

/-- The unique positive dual root $\gamma^\star(\varepsilon)$ is non-increasing in the ambiguity
radius $\varepsilon \in (0, \bar{\varepsilon})$. -/
theorem lem_gamma_star (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂)
    (hε₂_bar : (ε₂ : WithTop ℝ) < ∑ i, d 0 (xhat i)) :
    optGamma d xhat ε₂ ≤ optGamma d xhat ε₁ := by
  have hReg₁ : InputRegularity d xhat ε₁ :=
    ⟨hdom, hε₁, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hε₁₂) hε₂_bar⟩
  have hReg₂ : InputRegularity d xhat ε₂ := ⟨hdom, lt_of_lt_of_le hε₁ hε₁₂, hε₂_bar⟩
  have hγ₁ : 0 < optGamma d xhat ε₁ := optGamma_pos hSpec hConv hxhat_nn hReg₁
  have hγ₂ : 0 < optGamma d xhat ε₂ := optGamma_pos hSpec hConv hxhat_nn hReg₂
  by_contra! hlt
  have hanti := strictAntiOn_gammaResidual_Ioi hSpec hConv hxhat_nn hReg₁ hγ₁ hγ₂ hlt
  have hspec₁ := optGamma_spec hSpec hConv hxhat_nn hReg₁
  have hspec₂ := optGamma_spec hSpec hConv hxhat_nn hReg₂
  simp_rw [gammaResidual_apply] at hanti hspec₁ hspec₂
  linarith

end NonlinearEquationAndGammaMonotonicity

section ShrinkageProperties

/-- Upper threshold $\bar{\varepsilon} = \sum_{i=1}^p d(0, \widehat{x}_i) \in \overline{\mathbb{R}}$
beyond which the ambiguity set contains the zero covariance matrix. -/
noncomputable def epsBar {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) : WithTop ℝ :=
  ∑ i, d 0 (xhat i)

theorem epsBar_def {p : ℕ} (d : GenDiv) :
    epsBar (p := p) d = fun xhat ↦ ∑ i, d 0 (xhat i) := by rfl

@[simp]
theorem epsBar_apply {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) :
    epsBar d xhat = ∑ i, d 0 (xhat i) := by rfl

/-- Extended optimal eigenvalue curve $x^\star(\varepsilon)$ on $[0, \bar{\varepsilon}]$, taking
$x^\star(0) = \widehat{x}$, $x^\star(\varepsilon)$ on $(0, \bar{\varepsilon})$, and $0$
otherwise. -/
noncomputable def xStarExt (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (i : Fin p) : ℝ :=
  if ε = 0 then xhat i
  else if 0 < ε ∧ (ε : WithTop ℝ) < epsBar d xhat then optVec d xhat ε i
  else 0

theorem xStarExt_def (d : GenDiv) {p : ℕ} :
    xStarExt (p := p) d = fun xhat (ε : ℝ) i ↦
      if ε = 0 then xhat i
      else if 0 < ε ∧ (ε : WithTop ℝ) < epsBar d xhat then optVec d xhat ε i
      else 0 := by rfl

@[simp]
theorem xStarExt_zero (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (i : Fin p) :
    xStarExt d xhat 0 i = xhat i := by
  simp [xStarExt]

theorem xStarExt_of_mem_Ioo (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : (ε : WithTop ℝ) < epsBar d xhat) (i : Fin p) :
    xStarExt d xhat ε i = optVec d xhat ε i := by
  rw [xStarExt, ite_eq_right_iff.mpr fun h ↦ absurd h hε_pos.ne',
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hε_pos, hε_lt⟩ h]

theorem xStarExt_of_epsBar (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_eq : (ε : WithTop ℝ) = epsBar d xhat) (i : Fin p) :
    xStarExt d xhat ε i = 0 := by
  rw [xStarExt, ite_eq_right_iff.mpr fun h ↦ absurd h hε_pos.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd hε_eq h.2.ne]

theorem xStarExt_nonneg (d : GenDiv) {p : ℕ} {xhat : Fin p → ℝ}
    (hxhat_nn : ∀ j, 0 ≤ xhat j) (ε : ℝ) (i : Fin p) : 0 ≤ xStarExt d xhat ε i := by
  rw [xStarExt]
  split_ifs
  · exact hxhat_nn i
  · exact optVec_nonneg d xhat ε i
  · exact le_rfl

theorem xStarExt_le (d : GenDiv) {p : ℕ} {xhat : Fin p → ℝ}
    (hxhat_nn : ∀ j, 0 ≤ xhat j) (ε : ℝ) (i : Fin p) : xStarExt d xhat ε i ≤ xhat i := by
  rw [xStarExt]
  split_ifs
  · exact le_rfl
  · exact optVec_le d ε hxhat_nn i
  · exact hxhat_nn i

variable {p : ℕ} {D : MatrixDiv p} {d : GenDiv} {Shat Vhat : Matrix (Fin p) (Fin p) ℝ}
  {xhat : Fin p → ℝ} {ε : ℝ}

/-- Monotonicity of each extended optimal eigenvalue $x^\star_i(\varepsilon)$ on
$[0, \bar{\varepsilon}]$. -/
theorem prop_eigen_decreasing_antitone (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ j, 0 ≤ xhat j)
    (hdom : ∀ j, d (xhat j) (xhat j) ≠ ⊤) (i : Fin p) :
    AntitoneOn (fun t ↦ xStarExt d xhat t i) {t | 0 ≤ t ∧ (t : WithTop ℝ) ≤ epsBar d xhat} := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁.1 hlt
    rcases eq_or_lt_of_le ht₂.2 with ht₂_eq | ht₂_lt
    · rw [xStarExt_of_epsBar d xhat ht₂_pos ht₂_eq]
      exact xStarExt_nonneg d hxhat_nn t₁ i
    · have ht₁_lt : (t₁ : WithTop ℝ) < epsBar d xhat :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) ht₂.2
      rw [xStarExt_of_mem_Ioo d xhat ht₂_pos ht₂_lt]
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
      · rw [xStarExt_zero]
        exact optVec_le d t₂ hxhat_nn i
      · rw [xStarExt_of_mem_Ioo d xhat ht₁_pos ht₁_lt, optVec_apply, optVec_apply]
        rcases eq_or_lt_of_le (hxhat_nn i) with hx0 | hx_pos
        · simp [← hx0]
        · have hγ_le := lem_gamma_star hSpec hConv hxhat_nn hdom ht₁_pos hle
            (by simpa [epsBar_apply] using ht₂_lt)
          have hReg₁ : InputRegularity d xhat t₁ :=
            ⟨hdom, ht₁_pos, by simpa [epsBar_apply] using ht₁_lt⟩
          have hReg₂ : InputRegularity d xhat t₂ :=
            ⟨hdom, ht₂_pos, by simpa [epsBar_apply] using ht₂_lt⟩
          exact (strictMonoOn_eigenvalueMap_Ici hSpec i.pos hConv hx_pos).monotoneOn
            (optGamma_pos hSpec hConv hxhat_nn hReg₂).le
            (optGamma_pos hSpec hConv hxhat_nn hReg₁).le hγ_le

private lemma exists_xStarExt_le_of_pos (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ j, 0 ≤ xhat j)
    (hdom : ∀ j, d (xhat j) (xhat j) ≠ ⊤) (hpos : ∃ j, 0 < xhat j)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ (ε₀ : WithTop ℝ) < epsBar d xhat ∧ xStarExt d xhat ε₀ i ≤ δ := by
  classical
  have hp : 0 < p := i.pos
  let S_pos : Finset (Fin p) := Finset.univ.filter (fun j ↦ 0 < xhat j)
  have hS_pos : S_pos.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hpos
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  let m_pos : ℝ := S_pos.inf' hS_pos xhat
  have hm_pos : 0 < m_pos := (Finset.lt_inf'_iff hS_pos).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
  let δ' : ℝ := min (m_pos / 2) (δ / ((p : ℝ) + 1))
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'_lt : ∀ j, 0 < xhat j → δ' < xhat j := fun j hj ↦ by
    have hjm : m_pos ≤ xhat j :=
      Finset.inf'_le xhat (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    linarith [min_le_left (m_pos / 2) (δ / ((p : ℝ) + 1))]
  let y : Fin p → ℝ := fun j ↦ if xhat j = 0 then 0 else δ'
  have hy_nn : ∀ j, 0 ≤ y j := fun j ↦ by dsimp [y]; split_ifs <;> [exact le_rfl; exact hδ'_pos.le]
  have hy_fin : ∀ j, d (y j) (xhat j) ≠ ⊤ := fun j ↦ by
    rcases eq_or_lt_of_le (hxhat_nn j) with hj0 | hj_pos
    · simp only [y, ← hj0, ↓reduceIte]; simpa [← hj0] using hdom j
    · simp only [y, hj_pos.ne', ↓reduceIte]
      exact hConv.finite_on_Ioc (xhat j) hj_pos δ' ⟨hδ'_pos, (hδ'_lt j hj_pos).le⟩
  let ε₀ : ℝ := ∑ j, dReal d (y j) (xhat j)
  have hε₀_coe : (ε₀ : WithTop ℝ) = ∑ j, d (y j) (xhat j) := by
    rw [WithTop.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ coe_dReal (hy_fin j)
  have hε₀_pos : 0 < ε₀ := by
    obtain ⟨j₀, hj₀⟩ := hpos
    have hterm_pos : 0 < dReal d (y j₀) (xhat j₀) := by
      simp only [y, hj₀.ne', ↓reduceIte]
      exact dReal_pos_of_mem_Ioo hSpec hp hConv hj₀ ⟨hδ'_pos, hδ'_lt j₀ hj₀⟩
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun j _ ↦
      dReal_nonneg hSpec hp (hy_nn j) (hxhat_nn j)) (mem_univ j₀))
  have hε₀_lt : (ε₀ : WithTop ℝ) < epsBar d xhat := by
    rw [epsBar_apply]
    obtain ⟨j₀, hj₀⟩ := hpos
    by_cases htop : ∃ j, d 0 (xhat j) = ⊤
    · obtain ⟨j₁, hj₁⟩ := htop
      rw [WithTop.sum_eq_top.mpr ⟨j₁, mem_univ j₁, hj₁⟩]
      exact WithTop.coe_lt_top ε₀
    · push Not at htop
      have hr : ∑ j, d 0 (xhat j) = ((∑ j, dReal d 0 (xhat j) : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_sum]
        exact sum_congr rfl fun j _ ↦ (coe_dReal (htop j)).symm
      rw [hr, WithTop.coe_lt_coe]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, mem_univ j₀, ?_⟩
      · rcases eq_or_lt_of_le (hxhat_nn j) with hj0 | hj_pos
        · simp [y, ← hj0]
        · simp only [y, hj_pos.ne', ↓reduceIte]
          have hδ'_fin : d δ' (xhat j) ≠ ⊤ := by simpa [y, hj_pos.ne'] using hy_fin j
          have hle_wt : d δ' (xhat j) ≤ d 0 (xhat j) :=
            (strictAntiOn_d_Icc hSpec hp hConv hj_pos ⟨le_rfl, hj_pos.le⟩
              ⟨hδ'_pos.le, (hδ'_lt j hj_pos).le⟩ hδ'_pos).le
          rw [← coe_dReal hδ'_fin, ← coe_dReal (htop j), WithTop.coe_le_coe] at hle_wt
          exact hle_wt
      · simp only [y, hj₀.ne', ↓reduceIte]
        have hδ'₀_fin : d δ' (xhat j₀) ≠ ⊤ := by simpa [y, hj₀.ne'] using hy_fin j₀
        have hlt_wt : d δ' (xhat j₀) < d 0 (xhat j₀) :=
          strictAntiOn_d_Icc hSpec hp hConv hj₀ ⟨le_rfl, hj₀.le⟩
            ⟨hδ'_pos.le, (hδ'_lt j₀ hj₀).le⟩ hδ'_pos
        rw [← coe_dReal hδ'₀_fin, ← coe_dReal (htop j₀), WithTop.coe_lt_coe] at hlt_wt
        exact hlt_wt
  have hReg₀ : InputRegularity d xhat ε₀ := ⟨hdom, hε₀_pos, by simpa [epsBar_apply] using hε₀_lt⟩
  have hy_feas : y ∈ VecFeasible d xhat ε₀ := ⟨hy_nn, hε₀_coe.symm.le⟩
  have hopt := (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg₀).mpr rfl
  have hnorm_le : euclidNormSq (optVec d xhat ε₀) ≤ euclidNormSq y := hopt.2 hy_feas
  have hy_norm : euclidNormSq y ≤ (p : ℝ) * δ' ^ 2 := by
    rw [euclidNormSq_def]
    calc ∑ j : Fin p, y j ^ 2 ≤ ∑ _j : Fin p, δ' ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          dsimp [y]; split_ifs <;> [simpa using sq_nonneg δ'; exact le_rfl]
      _ = (p : ℝ) * δ' ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hp_sq : (p : ℝ) * δ' ^ 2 ≤ δ ^ 2 := by
    have hδ'_le : δ' ≤ δ / ((p : ℝ) + 1) := min_le_right _ _
    have hsq : δ' ^ 2 ≤ (δ / ((p : ℝ) + 1)) ^ 2 := by nlinarith
    have hp_le : (p : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
    calc (p : ℝ) * δ' ^ 2 ≤ (p : ℝ) * (δ / ((p : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = (p : ℝ) / ((p : ℝ) + 1) ^ 2 * δ ^ 2 := by rw [div_pow]; ring
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr hp_le) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hcomp_sq : xStarExt d xhat ε₀ i ^ 2 ≤ δ ^ 2 := by
    rw [xStarExt_of_mem_Ioo d xhat hε₀_pos hε₀_lt]
    exact le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (optVec d xhat ε₀ j)) (mem_univ i))
      (hnorm_le.trans (hy_norm.trans hp_sq))
  exact ⟨ε₀, hε₀_pos, hε₀_lt, le_of_sq_le_sq hcomp_sq hδ.le⟩

private lemma exists_pos_of_epsBar_pos (hSpec : SpectralDivergence D d)
    (hdom : ∀ j, d (xhat j) (xhat j) ≠ ⊤) (hxhat_nn : ∀ j, 0 ≤ xhat j)
    (hbar_pos : (0 : WithTop ℝ) < epsBar d xhat) : ∃ j, 0 < xhat j := by
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [epsBar] at hbar_pos
    · exact hp
  by_contra! hle
  have hd0 : ∀ j, d 0 (xhat j) = 0 := fun j ↦ by
    have hj0 : xhat j = 0 := le_antisymm (hle j) (hxhat_nn j)
    have hdj := hdom j
    rw [hj0] at hdj ⊢
    exact (hSpec.d_eq_zero_iff hp le_rfl le_rfl hdj).mpr rfl
  simp [epsBar, Finset.sum_eq_zero fun j _ ↦ hd0 j] at hbar_pos

/-- Convergence $\lim_{\varepsilon \uparrow \bar{\varepsilon}} x^\star_i(\varepsilon) = 0$ when
$\bar{\varepsilon} \in (0, \infty)$. -/
theorem prop_eigen_decreasing_tendsto_finite (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ j, 0 ≤ xhat j)
    (hdom : ∀ j, d (xhat j) (xhat j) ≠ ⊤) {εbar : ℝ}
    (hεbar_eq : (εbar : WithTop ℝ) = epsBar d xhat) (hεbar_pos : 0 < εbar) (i : Fin p) :
    Tendsto (fun t ↦ xStarExt d xhat t i) (𝓝[<] εbar) (𝓝 0) := by
  have hbar_pos : (0 : WithTop ℝ) < epsBar d xhat :=
    hεbar_eq ▸ WithTop.coe_lt_coe.mpr hεbar_pos
  have hpos := exists_pos_of_epsBar_pos hSpec hdom hxhat_nn hbar_pos
  have hanti := prop_eigen_decreasing_antitone hSpec hConv hxhat_nn hdom i
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hle⟩ :=
    exists_xStarExt_le_of_pos hSpec hConv hxhat_nn hdom hpos (half_pos hδ) i
  have hε₀_lt_bar : ε₀ < εbar := WithTop.coe_lt_coe.mp (hε₀_lt.trans_eq hεbar_eq.symm)
  filter_upwards [Ico_mem_nhdsLT hε₀_lt_bar] with t ht
  have hmem₀ : ε₀ ∈ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) ≤ epsBar d xhat} :=
    ⟨hε₀_pos.le, hε₀_lt.le⟩
  have hmemt : t ∈ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) ≤ epsBar d xhat} :=
    ⟨le_trans hε₀_pos.le ht.1, hεbar_eq ▸ WithTop.coe_le_coe.mpr ht.2.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (xStarExt_nonneg d hxhat_nn t i)]
  exact lt_of_le_of_lt ((hanti hmem₀ hmemt ht.1).trans hle) (by linarith)

/-- Convergence $\lim_{\varepsilon \to \infty} x^\star_i(\varepsilon) = 0$ when
$\bar{\varepsilon} = \infty$. -/
theorem prop_eigen_decreasing_tendsto_top (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ j, 0 ≤ xhat j)
    (hdom : ∀ j, d (xhat j) (xhat j) ≠ ⊤) (hεbar_top : epsBar d xhat = ⊤) (i : Fin p) :
    Tendsto (fun t ↦ xStarExt d xhat t i) atTop (𝓝 0) := by
  have hbar_pos : (0 : WithTop ℝ) < epsBar d xhat := hεbar_top ▸ WithTop.coe_lt_top 0
  have hpos := exists_pos_of_epsBar_pos hSpec hdom hxhat_nn hbar_pos
  have hanti := prop_eigen_decreasing_antitone hSpec hConv hxhat_nn hdom i
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hle⟩ :=
    exists_xStarExt_le_of_pos hSpec hConv hxhat_nn hdom hpos (half_pos hδ) i
  filter_upwards [eventually_ge_atTop ε₀] with t ht
  have hmem₀ : ε₀ ∈ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) ≤ epsBar d xhat} :=
    ⟨hε₀_pos.le, hε₀_lt.le⟩
  have hmemt : t ∈ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) ≤ epsBar d xhat} :=
    ⟨le_trans hε₀_pos.le ht, hεbar_top ▸ le_top⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (xStarExt_nonneg d hxhat_nn t i)]
  exact lt_of_le_of_lt ((hanti hmem₀ hmemt ht).trans hle) (by linarith)

/-- Loewner shrinkage sandwich $0 \preceq X^\star \preceq \widehat{\Sigma}$ and shared eigenbasis
property for the optimal distributionally robust estimator. -/
theorem prop_eigen_decreasing_loewner (hMM : MinimaxProp D Shat ε)
    (hSpec : SpectralDivergence D d) (hReg : InputRegularity d xhat ε)
    (hConv : GeneratorConvexSmooth d) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hxhat_mono : Monotone xhat) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) :
    let Xstar := optMat d Vhat xhat ε
    IsPrimalOpt D Shat ε Xstar ∧ IsDualOpt D Shat ε Xstar ∧
    IsShrinkageEstimator Xstar Shat ∧ Xstar.PosSemidef ∧ (Shat - Xstar).PosSemidef := by
  refine ⟨(isPrimalOpt_iff_eq_optMat hMM hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg).mpr
      rfl,
    (isDualOpt_iff_eq_optMat hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg).mpr rfl,
    isShrinkageEstimator_optMat d ε hVhat hxhat_nn hShat_eq,
    optMat_posSemidef d Vhat xhat ε, ?_⟩
  have hdiff : Shat - optMat d Vhat xhat ε =
      Vhat * Matrix.diagonal (fun i ↦ xhat i - optVec d xhat ε i) * Vhatᵀ := by
    rw [hShat_eq, optMat_def]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  exact (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr
    (optVec_le d ε hxhat_nn i)).conjTranspose_mul_mul_same Vhatᵀ

/-- Shrinkage properties of the distributionally robust covariance estimator: monotone decay of
each eigenvalue $x^\star_i(\varepsilon)$ to $0$ on $[0, \bar{\varepsilon}]$, shared eigenbasis
with $\widehat{\Sigma}$, and Loewner bounds $0 \preceq X^\star \preceq \widehat{\Sigma}$. -/
theorem prop_eigen_decreasing (hMM : MinimaxProp D Shat ε)
    (hSpec : SpectralDivergence D d) (hReg : InputRegularity d xhat ε)
    (hConv : GeneratorConvexSmooth d) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hxhat_mono : Monotone xhat) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) :
    (∀ i : Fin p, AntitoneOn (fun t ↦ xStarExt d xhat t i)
      {t | 0 ≤ t ∧ (t : WithTop ℝ) ≤ epsBar d xhat}) ∧
    (∀ i : Fin p,
      (∀ εbar : ℝ, (εbar : WithTop ℝ) = epsBar d xhat →
        Tendsto (fun t ↦ xStarExt d xhat t i) (𝓝[<] εbar) (𝓝 0)) ∧
      (epsBar d xhat = ⊤ → Tendsto (fun t ↦ xStarExt d xhat t i) atTop (𝓝 0))) ∧
    IsPrimalOpt D Shat ε (optMat d Vhat xhat ε) ∧
    IsDualOpt D Shat ε (optMat d Vhat xhat ε) ∧
    IsShrinkageEstimator (optMat d Vhat xhat ε) Shat ∧
    (optMat d Vhat xhat ε).PosSemidef ∧
    (Shat - optMat d Vhat xhat ε).PosSemidef := by
  refine ⟨fun i ↦ prop_eigen_decreasing_antitone hSpec hConv hxhat_nn hReg.diag_dom i,
    fun i ↦ ⟨fun εbar hεbar ↦ ?_, fun htop ↦
      prop_eigen_decreasing_tendsto_top hSpec hConv hxhat_nn hReg.diag_dom htop i⟩,
    prop_eigen_decreasing_loewner hMM hSpec hReg hConv hVhat hxhat_mono hxhat_nn hShat_eq⟩
  have hεbar_pos : 0 < εbar := by
    have hlt := hReg.eps_lt_bar
    rw [← epsBar_apply, ← hεbar, WithTop.coe_lt_coe] at hlt
    linarith [hReg.eps_pos]
  exact prop_eigen_decreasing_tendsto_finite hSpec hConv hxhat_nn hReg.diag_dom hεbar hεbar_pos i

end ShrinkageProperties

section ConditionNumber

variable {p : ℕ} {D : MatrixDiv p} {d : GenDiv} {Shat Vhat : Matrix (Fin p) (Fin p) ℝ}
  {ε : ℝ}

private lemma strictMonoOn_foc_lhs {d : GenDiv} (hConv : GeneratorConvexSmooth d)
    {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    StrictMonoOn (fun a ↦ 2 * a + γ * deriv (fun x ↦ dReal d x b) a) (Set.Ioc 0 b) :=
  fun _ ha₁ _ ha₂ hlt ↦ by
    have hm := (hConv.convexOn_Ioc b hb).monotoneOn_deriv
      (fun _ hx ↦ differentiableAt_dReal hConv hb hx.1) ha₁ ha₂ hlt.le
    linarith [mul_le_mul_of_nonneg_left hm hγ.le]

/-- Generalized monotonicity of the shrinkage ratio $s(\gamma, b) / b$: under the second-order
differential inequality `GeneratorDiffIneq`, $b \mapsto s(\gamma, b) / b$ is non-increasing on
$(0, \infty)$. -/
theorem lem_cond_decrease_ratio (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) (hDiff : GeneratorDiffIneq d)
    {γ b₁ b₂ : ℝ} (hγ : 0 < γ) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) :
    eigenvalueMap d γ b₂ / b₂ ≤ eigenvalueMap d γ b₁ / b₁ := by
  rcases eq_or_lt_of_le hb₁₂ with rfl | _
  · exact le_rfl
  · have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb₁₂
    let r : ℝ := eigenvalueMap d γ b₂ / b₂
    have hm₂ := eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb₂
    have hr_pos : 0 < r := div_pos hm₂.1 hb₂
    have hr_lt : r < 1 := (div_lt_one hb₂).mpr hm₂.2
    let U : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
    have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioi
    let g : ℝ × ℝ → ℝ := fun q ↦ dReal d q.1 q.2
    have hg : ContDiffOn ℝ 2 g U := hDiff.contDiffOn_prod
    let g₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ g q (1, 0)
    have hg₁_cd : ContDiffOn ℝ 1 g₁ U := by
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
        hg.fderiv_of_isOpen hU (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact hfd.clm_apply contDiffOn_const
    have hg₁_eq : ∀ {a b : ℝ}, 0 < a → 0 < b → g₁ (a, b) = deriv (fun x ↦ dReal d x b) a := by
      intro a b ha hb
      have hdiff_g : DifferentiableAt ℝ g (a, b) :=
        ((hg.contDiffAt (hU.mem_nhds
          (Set.mem_prod.mpr ⟨Set.mem_Ioi.mpr ha, Set.mem_Ioi.mpr hb⟩))).differentiableAt
          (by decide))
      have hline : HasDerivAt (fun x : ℝ ↦ (x, b)) (1, 0) a :=
        (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
      exact (hdiff_g.hasFDerivAt.comp_hasDerivAt a hline).deriv.symm
    let φ : ℝ → ℝ := fun b ↦ b⁻¹ * g₁ (r * b, b)
    have hφ_deriv : ∀ b ∈ Set.Ioi 0, HasDerivAt φ
        (-b⁻¹ ^ 2 * g₁ (r * b, b) + b⁻¹ * (fderiv ℝ g₁ (r * b, b)) (r, 1)) b := by
      intro b hb
      have hrb : 0 < r * b := mul_pos hr_pos hb
      have hdiff_g₁ : DifferentiableAt ℝ g₁ (r * b, b) :=
        ((hg₁_cd.contDiffAt (hU.mem_nhds
          (Set.mem_prod.mpr ⟨Set.mem_Ioi.mpr hrb, hb⟩))).differentiableAt
          one_ne_zero)
      have hpath : HasDerivAt (fun t : ℝ ↦ (r * t, t)) (r, 1) b := by
        simpa only [mul_one] using ((hasDerivAt_id' b).const_mul r).prodMk (hasDerivAt_id' b)
      have hcomp : HasDerivAt (fun t : ℝ ↦ g₁ (r * t, t))
          ((fderiv ℝ g₁ (r * b, b)) (r, 1)) b :=
        hdiff_g₁.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (r * t, t)) b hpath
      simpa [Pi.mul_def, inv_pow] using
        (hasDerivAt_inv (Set.mem_Ioi.mp hb).ne').mul hcomp
    have hφ_nonneg : ∀ b ∈ interior (Set.Ioi 0), 0 ≤ deriv φ b := by
      intro b hb
      rw [interior_Ioi] at hb
      have hrb_pos : 0 < r * b := mul_pos hr_pos hb
      have hrb_lt : r * b < b := mul_lt_of_lt_one_left hb hr_lt
      have hdiff_g₁ : DifferentiableAt ℝ g₁ (r * b, b) :=
        ((hg₁_cd.contDiffAt (hU.mem_nhds
          (Set.mem_prod.mpr ⟨Set.mem_Ioi.mpr hrb_pos, hb⟩))).differentiableAt
          one_ne_zero)
      let L : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ g₁ (r * b, b)
      have hL_10 : L (1, 0) = deriv (fun x ↦ deriv (fun y ↦ dReal d y b) x) (r * b) := by
        have hline : HasDerivAt (fun x : ℝ ↦ (x, b)) (1, 0) (r * b) :=
          (hasDerivAt_id (r * b)).prodMk (hasDerivAt_const (r * b) b)
        have hderiv : deriv (fun x ↦ g₁ (x, b)) (r * b) = L (1, 0) := by
          simpa [Function.comp_def] using
            (hdiff_g₁.hasFDerivAt.comp_hasDerivAt (r * b) hline).deriv
        have hev : (fun x ↦ g₁ (x, b)) =ᶠ[𝓝 (r * b)] (fun x ↦ deriv (fun y ↦ dReal d y b) x) := by
          filter_upwards [Ioi_mem_nhds hrb_pos] with x hx
          exact hg₁_eq hx hb
        rw [← hderiv, hev.deriv_eq]
      have hL_01 : L (0, 1) = deriv (fun y ↦ deriv (fun x ↦ dReal d x y) (r * b)) b := by
        have hline : HasDerivAt (fun y : ℝ ↦ (r * b, y)) (0, 1) b :=
          (hasDerivAt_const b (r * b)).prodMk (hasDerivAt_id b)
        have hderiv : deriv (fun y ↦ g₁ (r * b, y)) b = L (0, 1) := by
          simpa [Function.comp_def] using
            (hdiff_g₁.hasFDerivAt.comp_hasDerivAt b hline).deriv
        have hev : (fun y ↦ g₁ (r * b, y)) =ᶠ[𝓝 b]
            (fun y ↦ deriv (fun x ↦ dReal d x y) (r * b)) := by
          filter_upwards [Ioi_mem_nhds hb] with y hy
          exact hg₁_eq hrb_pos hy
        rw [← hderiv, hev.deriv_eq]
      have hL_r1 : L (r, 1) = r * L (1, 0) + L (0, 1) := by
        have hsplit : (r, (1 : ℝ)) = r • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hsplit, L.map_add, L.map_smul, smul_eq_mul]
      have hineq := hDiff.diff_ineq (r * b) b hrb_pos hrb_lt
      rw [← hg₁_eq hrb_pos hb, ← hL_10, ← hL_01] at hineq
      rw [(hφ_deriv b hb).deriv, hL_r1]
      have hid : -b⁻¹ ^ 2 * g₁ (r * b, b) + b⁻¹ * (r * L (1, 0) + L (0, 1)) =
          b⁻¹ ^ 2 * (r * b * L (1, 0) + b * L (0, 1) - g₁ (r * b, b)) := by
        field_simp [hb.ne']
        ring
      rw [hid]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hineq)
    have hφ_cont : ContinuousOn φ (Set.Ioi 0) :=
      fun b hb ↦ (hφ_deriv b hb).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Ioi 0)) := fun b hb ↦ by
      rw [interior_Ioi] at hb
      exact (hφ_deriv b hb).differentiableAt.differentiableWithinAt
    have hφ_mono : MonotoneOn φ (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0) hφ_cont hφ_diff hφ_nonneg
    have hφ_le : φ b₁ ≤ φ b₂ := hφ_mono hb₁ hb₂ hb₁₂
    have hrb₁_pos : 0 < r * b₁ := mul_pos hr_pos hb₁
    have hrb₁_lt : r * b₁ < b₁ := mul_lt_of_lt_one_left hb₁ hr_lt
    have hfoc₂ := eigenvalueMap_foc hSpec hp hConv hγ hb₂
    have hrb₂ : r * b₂ = eigenvalueMap d γ b₂ := by simp [r, div_mul_cancel₀ _ hb₂.ne']
    have hφ₂ : φ b₂ = -(2 * r / γ) := by
      dsimp [φ]
      rw [hg₁_eq (mul_pos hr_pos hb₂) hb₂, hrb₂]
      have hd_eq : deriv (fun x ↦ dReal d x b₂) (eigenvalueMap d γ b₂) =
          -(2 * eigenvalueMap d γ b₂ / γ) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        field_simp [hγ.ne']
        linarith
      rw [hd_eq, ← hrb₂]
      field_simp [hb₂.ne', hγ.ne']
    have hφ₁ : φ b₁ = b₁⁻¹ * deriv (fun x ↦ dReal d x b₁) (r * b₁) := by
      dsimp [φ]; rw [hg₁_eq hrb₁_pos hb₁]
    rw [hφ₁, hφ₂] at hφ_le
    have hfoc_le : 2 * (r * b₁) + γ * deriv (fun x ↦ dReal d x b₁) (r * b₁) ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left hφ_le (mul_pos hγ hb₁).le
      have hl : γ * b₁ * (b₁⁻¹ * deriv (fun x ↦ dReal d x b₁) (r * b₁)) =
          γ * deriv (fun x ↦ dReal d x b₁) (r * b₁) := by field_simp [hb₁.ne']
      have hr_eq : γ * b₁ * -(2 * r / γ) = -(2 * (r * b₁)) := by field_simp [hγ.ne']
      rw [hl, hr_eq] at hm
      linarith
    have hm₁ := eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb₁
    have hfoc₁ := eigenvalueMap_foc hSpec hp hConv hγ hb₁
    have ha_le : r * b₁ ≤ eigenvalueMap d γ b₁ := by
      by_contra! hgt
      have hlt := strictMonoOn_foc_lhs hConv hγ hb₁ ⟨hm₁.1, hm₁.2.le⟩ ⟨hrb₁_pos, hrb₁_lt.le⟩ hgt
      linarith
    exact (le_div_iff₀ hb₁).mpr ha_le

/-- Generalized monotonicity of the eigenvalue map $s(\gamma, b)$ in the form
$s(\gamma, b_2) / s(\gamma, b_1) \le b_2 / b_1$ for $0 < b_1 \le b_2$. -/
theorem lem_cond_decrease (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) (hDiff : GeneratorDiffIneq d)
    {γ b₁ b₂ : ℝ} (hγ : 0 < γ) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) :
    eigenvalueMap d γ b₂ / eigenvalueMap d γ b₁ ≤ b₂ / b₁ := by
  have hs₁_pos : 0 < eigenvalueMap d γ b₁ := (eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb₁).1
  have hr := lem_cond_decrease_ratio hSpec hp hConv hDiff hγ hb₁ hb₁₂
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb₁₂
  rw [div_le_div_iff₀ hs₁_pos hb₁]
  rw [div_le_div_iff₀ hb₂ hb₁] at hr
  linarith

/-- Condition number reduction $\kappa(X^\star) \le \kappa(\widehat{\Sigma})$ for the optimal
covariance estimator in basis-diagonalized form. -/
theorem condNumber_optMat_le (hp : 0 < p) (hSpec : SpectralDivergence D d)
    (hShat : Shat.PosDef) (hReg : InputRegularity d (eigAsc hShat.1) ε)
    (hConv : GeneratorConvexSmooth d) (hDiff : GeneratorDiffIneq d)
    {Vhat : Matrix (Fin p) (Fin p) ℝ} (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hX_pd : (optMat d Vhat (eigAsc hShat.1) ε).PosDef) :
    condNumber hp hX_pd ≤ condNumber hp hShat := by
  have heig : eigAsc hX_pd.1 = optVec d (eigAsc hShat.1) ε :=
    eigAsc_optMat hSpec hConv hVhat (monotone_eigAsc hShat.1)
      (eigAsc_posSemidef_nonneg hShat.posSemidef) hReg hX_pd.1
  rw [condNumber_def, condNumber_def, heig, optVec_apply, optVec_apply]
  exact lem_cond_decrease hSpec hp hConv hDiff
    (optGamma_pos hSpec hConv (eigAsc_posSemidef_nonneg hShat.posSemidef) hReg)
    (eigAsc_posDef_pos hShat ⟨0, hp⟩)
    (monotone_eigAsc hShat.1 (Fin.mk_le_mk.mpr (Nat.zero_le (p - 1))))

/-- Under Assumptions 1–5 and positive definiteness $\widehat{\Sigma} \in \mathbb{S}_{++}^p$,
the unique optimal robust covariance estimator $X^\star$ is positive definite and improves the
condition number: $\kappa(X^\star) \le \kappa(\widehat{\Sigma})$. -/
theorem prop_condition (hp : 0 < p) (hMM : MinimaxProp D Shat ε)
    (hSpec : SpectralDivergence D d) (hShat : Shat.PosDef)
    (hReg : InputRegularity d (eigAsc hShat.1) ε) (hConv : GeneratorConvexSmooth d)
    (hDiff : GeneratorDiffIneq d) :
    (∃! X : Matrix (Fin p) (Fin p) ℝ, IsPrimalOpt D Shat ε X) ∧
    ∀ X, IsPrimalOpt D Shat ε X → ∃ hX : X.PosDef, condNumber hp hX ≤ condNumber hp hShat := by
  obtain ⟨Vhat, hVhat, hShat_eq⟩ := exists_orthogonal_spectral_asc hShat.1
  have hX_eq : ∀ X, IsPrimalOpt D Shat ε X ↔ X = optMat d Vhat (eigAsc hShat.1) ε := fun X ↦
    isPrimalOpt_iff_eq_optMat hMM hSpec hConv hVhat (monotone_eigAsc hShat.1)
      (eigAsc_posSemidef_nonneg hShat.posSemidef) hShat_eq hReg
  have hOpt_pd : (optMat d Vhat (eigAsc hShat.1) ε).PosDef :=
    optMat_posDef hSpec hConv hVhat (eigAsc_posDef_pos hShat) hReg
  refine ⟨⟨optMat d Vhat (eigAsc hShat.1) ε, (hX_eq _).mpr rfl, fun _ hX ↦ (hX_eq _).mp hX⟩,
    fun X hX ↦ ?_⟩
  obtain rfl := (hX_eq X).mp hX
  exact ⟨hOpt_pd, condNumber_optMat_le hp hSpec hShat hReg hConv hDiff hVhat hOpt_pd⟩

end ConditionNumber

section Consistency

open MeasureTheory

private lemma eigAsc_congr {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) : eigAsc hA = eigAsc hB := by
  subst h; rfl

private lemma tendsto_eigAsc_of_tendsto {p : ℕ} {Sigma0 : Matrix (Fin p) (Fin p) ℝ}
    (hSigma0 : Sigma0.IsHermitian) (Shat : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (hShat_tendsto : Tendsto Shat atTop (𝓝 Sigma0)) (i : Fin p) :
    ∀ h_seq : ℕ → Σ' A : Matrix (Fin p) (Fin p) ℝ, A.IsHermitian,
      (∀ᶠ n in atTop, (h_seq n).1 = Shat n) →
      Tendsto (fun n ↦ eigAsc (h_seq n).2 i) atTop (𝓝 (eigAsc hSigma0 i)) := by
  intro h_seq heq
  let A_sub : ℕ → {A : Matrix (Fin p) (Fin p) ℝ // A.IsHermitian} :=
    fun n ↦ ⟨(h_seq n).1, (h_seq n).2⟩
  let A0_sub : {A : Matrix (Fin p) (Fin p) ℝ // A.IsHermitian} := ⟨Sigma0, hSigma0⟩
  have hsub_tend : Tendsto A_sub atTop (𝓝 A0_sub) := by
    rw [tendsto_subtype_rng]
    exact hShat_tendsto.congr' (by filter_upwards [heq] with n hn; exact hn.symm)
  have hev : Tendsto (fun n ↦ (A_sub n).2.eigenvalues₀
      (Fin.cast (Fintype.card_fin p).symm (Fin.rev i))) atTop
      (𝓝 (A0_sub.2.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm (Fin.rev i)))) :=
    ((continuous_apply _).comp Matrix.continuous_eigenvalues₀).tendsto A0_sub |>.comp hsub_tend
  simpa only [eigAsc_def] using hev

private lemma tendsto_of_bounded_unique_cluster {x : ℕ → ℝ} {M L : ℝ}
    (hbound : ∀ᶠ n in atTop, x n ∈ Set.Icc 0 M)
    (hcluster : ∀ (φ : ℕ → ℕ) (c : ℝ), StrictMono φ →
      Tendsto (fun k ↦ x (φ k)) atTop (𝓝 c) → c ∈ Set.Icc 0 M → c = L) :
    Tendsto x atTop (𝓝 L) := by
  by_contra hnt
  rw [tendsto_nhds] at hnt
  push Not at hnt
  obtain ⟨U, hU_open, hU_mem, hnot⟩ := hnt
  have hfreq : ∃ᶠ n in atTop, x n ∉ U := Filter.not_eventually.mp hnot
  have hfreq_diff : ∃ᶠ n in atTop, x n ∈ Set.Icc 0 M \ U :=
    (hfreq.and_eventually hbound).mono fun n ⟨hnU, hnIcc⟩ ↦ ⟨hnIcc, hnU⟩
  have hmem_at : ∀ m : ℕ, ∃ n ≥ m, x n ∈ Set.Icc 0 M \ U :=
    Filter.frequently_atTop.mp hfreq_diff
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hmem_at 0))
    fun _ prev ↦ Classical.choose (hmem_at (prev + 1))
  have hψ_step : ∀ k, ψ k < ψ (k + 1) := fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hmem_at (ψ k + 1))).1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_step
  have hψ_mem : ∀ k, x (ψ k) ∈ Set.Icc 0 M \ U := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hmem_at 0)).2
    | succ k => exact (Classical.choose_spec (hmem_at (ψ k + 1))).2
  obtain ⟨c, hc_mem, χ, hχ_mono, hχ_tend⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := M)).diff hU_open).tendsto_subseq hψ_mem
  have hc_eq : c = L := hcluster (ψ ∘ χ) c (hψ_mono.comp hχ_mono) hχ_tend hc_mem.1
  exact hc_mem.2 (hc_eq ▸ hU_mem)

/-- Deterministic strong-consistency lemma: if $\widehat{\Sigma}_n \to \Sigma_0 \succ 0$ and
$\varepsilon_n \to 0$, and eventually $(\widehat{\Sigma}_n, \varepsilon_n, X^\star_n)$ satisfy
the problem assumptions and primal optimality, then $X^\star_n \to \Sigma_0$ and
$\|X^\star_n - \widehat{\Sigma}_n\|_{\mathrm{F}}^2 \to 0$. -/
theorem prop_consistency_deterministic {p : ℕ} {D : MatrixDiv p} {d : GenDiv}
    {Sigma0 : Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hSigma0 : Sigma0.PosDef)
    (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hcont : ContinuousOn (fun q : ℝ × ℝ ↦ d q.1 q.2) (Set.Ici 0 ×ˢ Set.Ioi 0))
    (Shat Xstar : ℕ → Matrix (Fin p) (Fin p) ℝ) (eps : ℕ → ℝ)
    (hShat_tendsto : Tendsto Shat atTop (𝓝 Sigma0))
    (heps_tendsto : Tendsto eps atTop (𝓝 0))
    (hAssu : ∀ᶠ n in atTop, ∃ hShat : (Shat n).PosSemidef,
      MinimaxProp D (Shat n) (eps n) ∧
      InputRegularity d (eigAsc hShat.1) (eps n) ∧
      IsPrimalOpt D (Shat n) (eps n) (Xstar n)) :
    Tendsto Xstar atTop (𝓝 Sigma0) ∧
      Tendsto (fun n ↦ frobNormSq (Xstar n - Sigma0)) atTop (𝓝 0) := by
  classical
  let psd_seq : ℕ → {A : Matrix (Fin p) (Fin p) ℝ // A.PosSemidef} := fun n ↦
    if h : (Shat n).PosSemidef then ⟨Shat n, h⟩ else ⟨Sigma0, hSigma0.posSemidef⟩
  let xhat_seq : ℕ → Fin p → ℝ := fun n ↦ eigAsc (psd_seq n).2.1
  let xstar_seq : ℕ → Fin p → ℝ := fun n ↦ optVec d (xhat_seq n) (eps n)
  have hev_eq : ∀ᶠ n in atTop, (psd_seq n).1 = Shat n := by
    filter_upwards [hAssu] with n ⟨hS, _⟩
    simp only [psd_seq, hS, ↓reduceDIte]
  have heig_tend : ∀ i : Fin p, Tendsto (fun n ↦ xhat_seq n i) atTop (𝓝 (eigAsc hSigma0.1 i)) :=
    fun i ↦ tendsto_eigAsc_of_tendsto hSigma0.1 Shat hShat_tendsto i
      (fun n ↦ ⟨(psd_seq n).1, (psd_seq n).2.1⟩) hev_eq
  have hxstar_tend : ∀ i : Fin p,
      Tendsto (fun n ↦ xstar_seq n i) atTop (𝓝 (eigAsc hSigma0.1 i)) := by
    intro i
    have hSigma0_i : 0 < eigAsc hSigma0.1 i := eigAsc_posDef_pos hSigma0 i
    let M : ℝ := eigAsc hSigma0.1 i + 1
    have hxhat_bound : ∀ᶠ n in atTop, xhat_seq n i ≤ M :=
      (heig_tend i).eventually (Iic_mem_nhds (by linarith : eigAsc hSigma0.1 i < M))
    have hxstar_bound : ∀ᶠ n in atTop, xstar_seq n i ∈ Set.Icc 0 M := by
      filter_upwards [hxhat_bound] with n hn
      exact ⟨optVec_nonneg d (xhat_seq n) (eps n) i,
        (optVec_le d (eps n) (eigAsc_posSemidef_nonneg (psd_seq n).2) i).trans hn⟩
    refine tendsto_of_bounded_unique_cluster hxstar_bound fun φ c hφ_mono hφ_tend hc_mem ↦ ?_
    have hxhat_φ : Tendsto (fun k ↦ xhat_seq (φ k) i) atTop (𝓝 (eigAsc hSigma0.1 i)) :=
      (heig_tend i).comp hφ_mono.tendsto_atTop
    have hpair_tend : Tendsto (fun k ↦ (xstar_seq (φ k) i, xhat_seq (φ k) i)) atTop
        (𝓝 (c, eigAsc hSigma0.1 i)) := hφ_tend.prodMk_nhds hxhat_φ
    have hpair_mem : ∀ᶠ k in atTop, (xstar_seq (φ k) i, xhat_seq (φ k) i) ∈
        Set.Ici 0 ×ˢ Set.Ioi 0 := by
      have hxhat_pos : ∀ᶠ k in atTop, 0 < xhat_seq (φ k) i :=
        hxhat_φ.eventually (Ioi_mem_nhds hSigma0_i)
      filter_upwards [hxhat_pos] with k hk
      exact ⟨optVec_nonneg d (xhat_seq (φ k)) (eps (φ k)) i, hk⟩
    have hd_tend : Tendsto (fun k ↦ d (xstar_seq (φ k) i) (xhat_seq (φ k) i)) atTop
        (𝓝 (d c (eigAsc hSigma0.1 i))) :=
      (hcont (c, eigAsc hSigma0.1 i) ⟨hc_mem.1, hSigma0_i⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_tend hpair_mem)
    have hAssu_φ : ∀ᶠ k in atTop,
        ∃ hShat : (Shat (φ k)).PosSemidef, MinimaxProp D (Shat (φ k)) (eps (φ k)) ∧
          InputRegularity d (eigAsc hShat.1) (eps (φ k)) ∧
          IsPrimalOpt D (Shat (φ k)) (eps (φ k)) (Xstar (φ k)) :=
      hφ_mono.tendsto_atTop.eventually hAssu
    have hd_le_eps : ∀ᶠ k in atTop,
        d (xstar_seq (φ k) i) (xhat_seq (φ k) i) ≤ (eps (φ k) : WithTop ℝ) := by
      filter_upwards [hAssu_φ] with k ⟨hS, _, hR, _⟩
      have hxhat_k : xhat_seq (φ k) = eigAsc hS.1 :=
        eigAsc_congr _ _ (by simp [psd_seq, hS])
      have hReg_k : InputRegularity d (xhat_seq (φ k)) (eps (φ k)) := hxhat_k ▸ hR
      have hdual := optGamma_dualEq hSpec hConv (eigAsc_posSemidef_nonneg (psd_seq (φ k)).2) hReg_k
      rw [gammaDualEq_apply] at hdual
      have hsum_le : d (xstar_seq (φ k) i) (xhat_seq (φ k) i) ≤
          ∑ j, d (xstar_seq (φ k) j) (xhat_seq (φ k) j) :=
        Finset.single_le_sum (fun j _ ↦ hSpec.d_nonneg hp
          (optVec_nonneg d (xhat_seq (φ k)) (eps (φ k)) j)
          (eigAsc_posSemidef_nonneg (psd_seq (φ k)).2 j)) (mem_univ i)
      exact hsum_le.trans (by simpa [xstar_seq] using hdual.le)
    have hd_nonneg : ∀ k, (0 : WithTop ℝ) ≤ d (xstar_seq (φ k) i) (xhat_seq (φ k) i) := fun k ↦
      hSpec.d_nonneg hp (optVec_nonneg d (xhat_seq (φ k)) (eps (φ k)) i)
        (eigAsc_posSemidef_nonneg (psd_seq (φ k)).2 i)
    have heps_φ : Tendsto (fun k ↦ (eps (φ k) : WithTop ℝ)) atTop (𝓝 (0 : WithTop ℝ)) :=
      (WithTop.continuous_coe.tendsto 0).comp (heps_tendsto.comp hφ_mono.tendsto_atTop)
    have hd_ge_zero : (0 : WithTop ℝ) ≤ d c (eigAsc hSigma0.1 i) :=
      ge_of_tendsto hd_tend (Filter.Eventually.of_forall hd_nonneg)
    have hd_le_zero : d c (eigAsc hSigma0.1 i) ≤ 0 :=
      le_of_tendsto_of_tendsto hd_tend heps_φ hd_le_eps
    have hd0 : d c (eigAsc hSigma0.1 i) = 0 := le_antisymm hd_le_zero hd_ge_zero
    have hne_top : d c (eigAsc hSigma0.1 i) ≠ ⊤ := by rw [hd0]; exact WithTop.coe_ne_top
    exact (hSpec.d_eq_zero_iff hp hc_mem.1 hSigma0_i.le hne_top).mp hd0
  have hfrob_diff : Tendsto (fun n ↦ frobNormSq (Xstar n - Shat n)) atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun n ↦ ∑ i, (xstar_seq n i - xhat_seq n i) ^ 2) atTop (𝓝 0) := by
      have hterm : ∀ i : Fin p, Tendsto (fun n ↦ (xstar_seq n i - xhat_seq n i) ^ 2) atTop
          (𝓝 0) := fun i ↦ by
        simpa using ((hxstar_tend i).sub (heig_tend i)).pow 2
      simpa using tendsto_sum_real Finset.univ fun i _ ↦ hterm i
    refine hsum_tend.congr' ?_
    filter_upwards [hAssu] with n ⟨hS, hMM, hR, hP⟩
    have hxhat_n : xhat_seq n = eigAsc hS.1 := eigAsc_congr _ _ (by simp [psd_seq, hS])
    have hxstar_n : xstar_seq n = optVec d (eigAsc hS.1) (eps n) := by simp [xstar_seq, hxhat_n]
    obtain ⟨V_n, hV_n, hS_spec⟩ := exists_orthogonal_spectral_asc hS.1
    have hX_eq := (isPrimalOpt_iff_eq_optMat hMM hSpec hConv hV_n (monotone_eigAsc hS.1)
      (eigAsc_posSemidef_nonneg hS) hS_spec hR).mp hP
    have hsub : Xstar n - Shat n =
        V_n * Matrix.diagonal (fun i ↦ xstar_seq n i - xhat_seq n i) * V_nᵀ := by
      rw [hX_eq, optMat_def, hxstar_n, hxhat_n]
      conv_lhs => rhs; rw [hS_spec]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
      congr 2
      ext j k
      by_cases hjk : j = k <;> simp [hjk]
    rw [hsub, frobNormSq_conj_orthogonal hV_n, frobNormSq_diagonal, euclidNormSq_def]
  have hentry_tend : ∀ i j : Fin p, Tendsto (fun n ↦ Xstar n i j) atTop (𝓝 (Sigma0 i j)) := by
    intro i j
    have hsq_tend : Tendsto (fun n ↦ (Xstar n i j - Shat n i j) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfrob_diff
        (fun n ↦ sq_nonneg _) fun n ↦ ?_
      simp_rw [frobNormSq_eq_sum_sq, Matrix.sub_apply]
      exact le_trans
        (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (Xstar n i j' - Shat n i j')) (mem_univ j))
        (Finset.single_le_sum (fun i' _ ↦
          Finset.sum_nonneg fun (j' : Fin p) _ ↦ sq_nonneg (Xstar n i' j' - Shat n i' j'))
          (mem_univ i))
    have hdiff_tend : Tendsto (fun n ↦ Xstar n i j - Shat n i j) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds] at hsq_tend ⊢
      intro δ hδ
      filter_upwards [hsq_tend (δ ^ 2) (sq_pos_of_pos hδ)] with n hn
      rw [Real.dist_eq, sub_zero] at hn ⊢
      rw [abs_of_nonneg (sq_nonneg _)] at hn
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hn hδ.le)
    have hShat_ij : Tendsto (fun n ↦ Shat n i j) atTop (𝓝 (Sigma0 i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hShat_tendsto) i)) j
    simpa using hdiff_tend.add hShat_ij
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry_tend i j, ?_⟩
  simp_rw [frobNormSq_eq_sum_sq, Matrix.sub_apply]
  have hsum0 : Tendsto (fun n ↦ ∑ i : Fin p, ∑ j : Fin p, (Xstar n i j - Sigma0 i j) ^ 2)
      atTop (𝓝 0) := by
    have hterm : ∀ i j : Fin p, Tendsto (fun n ↦ (Xstar n i j - Sigma0 i j) ^ 2) atTop (𝓝 0) :=
      fun i j ↦ by
        simpa using ((hentry_tend i j).sub (tendsto_const_nhds (x := Sigma0 i j))).pow 2
    simpa using tendsto_sum_real Finset.univ fun i _ ↦
      tendsto_sum_real Finset.univ fun j _ ↦ hterm i j
  exact hsum0

/-- Almost-sure strong consistency of the distributionally robust covariance estimator: if
$\widehat{\Sigma}_n \to \Sigma_0 \succ 0$ almost surely and $\varepsilon_n \to 0$, then
$X^\star_n \to \Sigma_0$ almost surely. -/
theorem prop_consistency {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {D : MatrixDiv p} {d : GenDiv} {Sigma0 : Matrix (Fin p) (Fin p) ℝ}
    (hp : 0 < p) (hSigma0 : Sigma0.PosDef) (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d)
    (hcont : ContinuousOn (fun q : ℝ × ℝ ↦ d q.1 q.2) (Set.Ici 0 ×ˢ Set.Ioi 0))
    (Shat Xstar : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ) (eps : ℕ → ℝ)
    (hShat_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Shat n ω) atTop (𝓝 Sigma0))
    (heps_tendsto : Tendsto eps atTop (𝓝 0))
    (hAssu : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ hShat : (Shat n ω).PosSemidef,
      MinimaxProp D (Shat n ω) (eps n) ∧
      InputRegularity d (eigAsc hShat.1) (eps n) ∧
      IsPrimalOpt D (Shat n ω) (eps n) (Xstar n ω)) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ Xstar n ω) atTop (𝓝 Sigma0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ frobNormSq (Xstar n ω - Sigma0)) atTop (𝓝 0)) := by
  have hboth : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Xstar n ω) atTop (𝓝 Sigma0) ∧
      Tendsto (fun n ↦ frobNormSq (Xstar n ω - Sigma0)) atTop (𝓝 0) := by
    filter_upwards [hShat_tendsto, hAssu] with ω hS_ω hA_ω
    exact prop_consistency_deterministic hp hSigma0 hSpec hConv hcont
      (fun n ↦ Shat n ω) (fun n ↦ Xstar n ω) eps hS_ω heps_tendsto hA_ω
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩

end Consistency

end Papers.arxiv_2405_20124
