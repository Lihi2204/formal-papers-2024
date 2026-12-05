module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.AlgorithmDescent
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convergence Analysis for the Cut-and-Project Algorithm

Sections 4.1–4.2 of `arXiv:2404.09776`: convergence to an inner-level feasible point (`lemmon`
and Theorem `\ref{convinner}`) and convergence to the unique outer-level optimal solution under
composite structural assumptions `(i)` and `(ii)` (Theorem `\ref{mainth1}`).

All declarations live strictly in `namespace Papers.arxiv_2404_09776` on canonical shared
`Mathlib`, `TauCeti`, and `PaperLib` carriers, using only standard Lean axioms.

## Main declarations

- **Sec. 4.1 (Feasible-point convergence)**: `exists_norm_le_bregmanSubdiff_of_tendsto`,
  `lemmon_eq`, `lemmon`, `lemmon_of_isCutProjectSeq`, `convinner_of_descent`, `convinner`.
- **Sec. 4.2 (Optimal-solution convergence)**: `convexOn_comp_continuousLinearMap`,
  `gradient_comp_continuousLinearMap`, `exists_eq_adjoint_of_isCutProjectSeq_comp`,
  `exists_norm_le_orthogonal_repr_of_adjoint`, `apply_eq_of_mem_optSet`, `mainth1_comp`,
  `mainth1`.

## Source correspondence (`N-LBreI.tex`, Sec. 4.1–4.2, L537–635)

- Lemma `\ref{lemmon}` (L539–561): `lemmon_eq`, `lemmon`, `lemmon_of_isCutProjectSeq`.
- Theorem `\ref{convinner}` (L563–581): `convinner_of_descent`, `convinner`.
- Theorem `\ref{mainth1}`, `\eqref{lin1}`–`\eqref{stc}` (L585–635): `apply_eq_of_mem_optSet`,
  `mainth1_comp`, `mainth1`.

## Formalization Notes

- In the proof of Theorem `\ref{convinner}` (`N-LBreI.tex`, L579), the descent inequality
  is written with `μ / (2 * L^2)` for both step-size regimes, whereas for a constant step size
  `c ∈ (0, 2 * μ / L)` the exact coefficient is `c / L - c^2 / (2 * μ) > 0`; the theorem
  statement itself holds unchanged.
- In the proof of Theorem `\ref{mainth1}` (`N-LBreI.tex`, L603), `\mathcal{A}` is a minor typo
  for `\mathcal{R}(A)` (`(ker A.adjoint)ᗮ`), and the hypothesis `A ≠ 0` (L586) is unneeded
  mathematically (retained in `mainth1` to match the paper statement 1-to-1; see also
  `mainth1_comp`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

/-! ### Section 4.1: Convergence to a Feasible Point -/

section FeasiblePointConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `{x k}` converges and `xStar k ∈ ∂ω(x k)` for a globally convex `ω : E → ℝ` on a
finite-dimensional space, then `{xStar k}` is norm-bounded. -/
theorem exists_norm_le_bregmanSubdiff_of_tendsto {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω)
    {x xStar : ℕ → E} {xLim : E} (hx_lim : Tendsto x atTop (𝓝 xLim))
    (hx_sub : ∀ k : ℕ, xStar k ∈ bregmanSubdiff ω (x k)) :
    ∃ R : ℝ, ∀ k : ℕ, ‖xStar k‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (Metric.isBounded_range_of_tendsto x hx_lim)
  let F : E → EReal := fun z ↦ (ω z : EReal)
  have hF_conv : Convex ℝ {p : E × ℝ | F p.1 ≤ (p.2 : EReal)} := by
    convert TauCeti.convexOn_iff_convex_epigraph_ite.mp hω using 3 with p
    simp [F]
  have hF_bot : ∀ z : E, F z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hdom : interior {z : E | F z ≠ ⊤} = Set.univ := by
    rw [show {z : E | F z ≠ ⊤} = Set.univ from by ext z; simp [F, EReal.coe_ne_top]]
    exact interior_univ
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hF_conv hF_bot
    (isCompact_closedBall (0 : E) R₀) (hdom ▸ subset_univ _)
  refine ⟨R, fun k ↦ hR (x k) (hR₀ ⟨k, rfl⟩) (xStar k) ?_⟩
  exact mem_bregmanSubdiff_iff_mem_subdifferential_coe.mp (hx_sub k)

/-- **Lemma `lemmon`** (with limit identification): if `x k → xLim`, `xStar k ∈ ∂ω(x k)`, and
`D_ω^{x*_k}(y, x_k) → d`, then there exists `xStarLim ∈ ∂ω(xLim)` with
`D_ω^{xStarLim}(y, xLim) = d` and `D_ω^{x*_k}(y, x_k) → D_ω^{xStarLim}(y, xLim)`. -/
theorem lemmon_eq {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    {x xStar : ℕ → E} {xLim y : E} {d : ℝ} (hx_lim : Tendsto x atTop (𝓝 xLim))
    (hx_sub : ∀ k : ℕ, xStar k ∈ bregmanSubdiff ω (x k))
    (hconv : Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k)) atTop (𝓝 d)) :
    ∃ xStarLim ∈ bregmanSubdiff ω xLim,
      bregmanDist ω xStarLim y xLim = d ∧
        Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k)) atTop
          (𝓝 (bregmanDist ω xStarLim y xLim)) := by
  have hω_conv : ConvexOn ℝ Set.univ ω := UniformConvexOn.convexOn hω (fun _ ↦ by positivity)
  have hω_cont : Continuous ω := continuousOn_univ.mp (hω_conv.continuousOn isOpen_univ)
  obtain ⟨R, hR⟩ := exists_norm_le_bregmanSubdiff_of_tendsto hω_conv hx_lim hx_sub
  obtain ⟨xStarLim, -, φ, hφ, hxStar_lim⟩ :=
    (isCompact_closedBall (0 : E) R).tendsto_subseq fun k ↦ mem_closedBall_zero_iff.mpr (hR k)
  have hconj := isGradientLipschitz_fenchelConj_of_strongConvexOn hμ hω
  have hgrad_lim : Tendsto (fun l : ℕ ↦ gradient (fenchelConj ω) (xStar (φ l))) atTop
      (𝓝 (gradient (fenchelConj ω) xStarLim)) :=
    (hconj.hasLipschitzGrad.continuous_grad.continuousAt.tendsto).comp hxStar_lim
  have hxφ_lim : Tendsto (fun l : ℕ ↦ x (φ l)) atTop (𝓝 xLim) := hx_lim.comp hφ.tendsto_atTop
  have hgrad_eq : gradient (fenchelConj ω) xStarLim = xLim := by
    have hgrad_seq : (fun l : ℕ ↦ gradient (fenchelConj ω) (xStar (φ l))) = fun l ↦ x (φ l) :=
      funext fun l ↦ (eq_gradient_fenchelConj_of_mem_bregmanSubdiff hμ hω (hx_sub (φ l))).symm
    rw [hgrad_seq] at hgrad_lim
    exact tendsto_nhds_unique hgrad_lim hxφ_lim
  have hxStarLim_sub : xStarLim ∈ bregmanSubdiff ω xLim := by
    rw [← hgrad_eq]
    exact mem_bregmanSubdiff_gradient_fenchelConj hμ hω xStarLim
  have hdist_sub : Tendsto (fun l : ℕ ↦ bregmanDist ω (xStar (φ l)) y (x (φ l))) atTop
      (𝓝 (bregmanDist ω xStarLim y xLim)) := by
    simp only [bregmanDist_apply]
    exact (tendsto_const_nhds.sub (hω_cont.continuousAt.tendsto.comp hxφ_lim)).sub
      (hxStar_lim.inner (tendsto_const_nhds.sub hxφ_lim))
  have hd_eq : bregmanDist ω xStarLim y xLim = d :=
    tendsto_nhds_unique hdist_sub (hconv.comp hφ.tendsto_atTop)
  exact ⟨xStarLim, hxStarLim_sub, hd_eq, hd_eq.symm ▸ hconv⟩

/-- **Lemma `lemmon`** (`N-LBreI.tex:539–545`): if `x k → xLim`, `xStar k ∈ ∂ω(x k)`, and
`D_ω^{x*_k}(y, x_k)` converges, then there exists `xStarLim ∈ ∂ω(xLim)` such that
`D_ω^{x*_k}(y, x_k) → D_ω^{xStarLim}(y, xLim)`. -/
theorem lemmon {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    {x xStar : ℕ → E} {xLim y : E} (hx_lim : Tendsto x atTop (𝓝 xLim))
    (hx_sub : ∀ k : ℕ, xStar k ∈ bregmanSubdiff ω (x k))
    (hconv : ∃ d : ℝ, Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k)) atTop (𝓝 d)) :
    ∃ xStarLim ∈ bregmanSubdiff ω xLim,
      Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k)) atTop
        (𝓝 (bregmanDist ω xStarLim y xLim)) :=
  let ⟨_, hd⟩ := hconv
  let ⟨xStarLim, hxStarLim, _, hlim⟩ := lemmon_eq hμ hω hx_lim hx_sub hd
  ⟨xStarLim, hxStarLim, hlim⟩

/-- Specialization of Lemma `lemmon` to any trajectory `(x, xStar)` generated by
Algorithm `\ref{ITS}`. -/
theorem lemmon_of_isCutProjectSeq {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {xLim y : E} (hx_lim : Tendsto x atTop (𝓝 xLim))
    (hconv : ∃ d : ℝ, Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k)) atTop (𝓝 d)) :
    ∃ xStarLim ∈ bregmanSubdiff ω xLim,
      Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k)) atTop
        (𝓝 (bregmanDist ω xStarLim y xLim)) :=
  lemmon hμ hω hx_lim (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq) hconv

/-- General inner-level convergence under optimal-set monotonicity of `D_ω^{x*_k}(y, x_k)` and a
positive gradient-norm descent step `δ * ‖∇f(x_k)‖^2 ≤ D_k - D_{k+1}` at some `y₀ ∈ optSet f`. -/
theorem convinner_of_descent {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hanti : ∀ y ∈ optSet f, Antitone fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k))
    (hdesc : ∃ y₀ ∈ optSet f, ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ,
      δ * ‖gradient f (x k)‖ ^ 2 ≤
        bregmanDist ω (xStar k) y₀ (x k) - bregmanDist ω (xStar (k + 1)) y₀ (x (k + 1))) :
    ∃ xLim ∈ optSet f, Tendsto x atTop (𝓝 xLim) := by
  obtain ⟨y₀, hy₀, δ, hδ, hstep⟩ := hdesc
  have hD_lim : ∀ y ∈ optSet f, ∃ d : ℝ,
      Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k)) atTop (𝓝 d) := fun y hy ↦
    ⟨⨅ k : ℕ, bregmanDist ω (xStar k) y (x k),
      tendsto_atTop_ciInf (hanti y hy) ⟨0, by
        rintro _ ⟨k, rfl⟩
        exact bregmanDist_nonneg_of_mem_subdiff ω
          (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k)⟩⟩
  obtain ⟨d₀, hd₀⟩ := hD_lim y₀ hy₀
  let R : ℝ := Real.sqrt (2 * bregmanDist ω (xStar 0) y₀ (x 0) / μ)
  have hx_mem : ∀ k : ℕ, x k ∈ Metric.closedBall y₀ R := fun k ↦ by
    have hge := bregmanDist_ge_half_mul_norm_sq hω
      (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k) (p := y₀)
    have hle : bregmanDist ω (xStar k) y₀ (x k) ≤ bregmanDist ω (xStar 0) y₀ (x 0) :=
      (hanti y₀ hy₀) (Nat.zero_le k)
    have hsq : ‖x k - y₀‖ ^ 2 ≤ 2 * bregmanDist ω (xStar 0) y₀ (x 0) / μ := by
      rw [norm_sub_rev]
      exact (le_div_iff₀ hμ).mpr (by linarith)
    exact mem_closedBall_iff_norm.mpr (Real.le_sqrt_of_sq_le hsq)
  obtain ⟨xHat, -, φ, hφ, hxφ⟩ := (isCompact_closedBall y₀ R).tendsto_subseq hx_mem
  have hgrad_sq_lim : Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) := by
    have hdiff_lim : Tendsto
        (fun k : ℕ ↦ bregmanDist ω (xStar k) y₀ (x k) -
          bregmanDist ω (xStar (k + 1)) y₀ (x (k + 1))) atTop (𝓝 (d₀ - d₀)) :=
      hd₀.sub ((tendsto_add_atTop_iff_nat 1).mpr hd₀)
    rw [sub_self] at hdiff_lim
    have hδ_lim : Tendsto (fun k : ℕ ↦ δ * ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
        (fun k ↦ mul_nonneg hδ.le (sq_nonneg _)) hstep
    simpa [hδ.ne'] using hδ_lim.const_mul δ⁻¹
  have hxHat_opt : xHat ∈ optSet f := by
    have h1 : Tendsto (fun l : ℕ ↦ ‖gradient f (x (φ l))‖ ^ 2) atTop (𝓝 0) :=
      hgrad_sq_lim.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun l : ℕ ↦ ‖gradient f (x (φ l))‖ ^ 2) atTop
        (𝓝 (‖gradient f xHat‖ ^ 2)) :=
      (((hL.hasLipschitzGrad.continuous_grad.norm.pow 2).continuousAt).tendsto).comp hxφ
    have hsq0 : ‖gradient f xHat‖ ^ 2 = 0 := tendsto_nhds_unique h2 h1
    have hgrad0 : gradient f xHat = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact (mem_optSet_iff_gradient_eq_zero_of_isGradientLipschitz hf hL xHat).mpr hgrad0
  obtain ⟨dHat, hdHat⟩ := hD_lim xHat hxHat_opt
  obtain ⟨xStarHat, -, hdist_eq, -⟩ := lemmon_eq hμ hω hxφ
    (fun l ↦ mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq (φ l))
    (hdHat.comp hφ.tendsto_atTop)
  rw [bregmanDist_self] at hdist_eq
  have hdHat0 : Tendsto (fun k : ℕ ↦ bregmanDist ω (xStar k) xHat (x k)) atTop (𝓝 0) :=
    hdist_eq ▸ hdHat
  have hnorm_sq_lim : Tendsto (fun k : ℕ ↦ ‖x k - xHat‖ ^ 2) atTop (𝓝 0) := by
    have hhalf_lim : Tendsto (fun k : ℕ ↦ μ / 2 * ‖x k - xHat‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdHat0
        (fun _ ↦ mul_nonneg (half_pos hμ).le (sq_nonneg _))
        (fun k ↦ by
          rw [norm_sub_rev]
          exact bregmanDist_ge_half_mul_norm_sq hω
            (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k) (p := xHat))
    simpa only [← mul_assoc, inv_mul_cancel₀ (half_pos hμ).ne', one_mul, mul_zero] using
      hhalf_lim.const_mul (μ / 2)⁻¹
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖x k - xHat‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k : ℕ ↦ √(‖x k - xHat‖ ^ 2)) atTop (𝓝 (√0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hnorm_sq_lim
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact ⟨xHat, hxHat_opt, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim⟩

/-- **Theorem `convinner` (Convergence to an inner-level solution, `N-LBreI.tex:563–565`)**:
for Algorithm `\ref{ITS}` with exact dual step sizes or a constant step size in `(0, 2 * μ / L)`,
the iterates `{x k}` converge to some point in `optSet f`. -/
theorem convinner {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty)
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : IsExactDualStepSeq ω L f t x xStar ∨
      ∃ c ∈ Set.Ioo 0 (2 * μ / L), ∀ k : ℕ, t k = c) :
    ∃ xLim ∈ optSet f, Tendsto x atTop (𝓝 xLim) := by
  have hanti : ∀ y ∈ optSet f, Antitone fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k) := by
    refine fun y hy ↦ antitone_bregmanDist_of_mem_optSet hμ hω hf hL hseq (fun k ↦ ?_) hy
    rcases hstep with hdual | ⟨c, hc, htc⟩
    · exact Or.inl (hdual k)
    · exact Or.inr (htc k ▸ Ioo_subset_Icc_self hc)
  obtain ⟨δ, hδ, hdesc⟩ := exists_pos_bregmanDist_descent_of_mem_optSet hμ hω hf hL hseq hstep
  obtain ⟨y₀, hy₀⟩ := hne
  exact convinner_of_descent hμ hω hf hL hseq hanti ⟨y₀, hy₀, δ, hδ, hdesc y₀ hy₀⟩

end FeasiblePointConvergence

/-! ### Section 4.2: Convergence to the Optimal Solution -/

section OptimalSolutionConvergence

/-- Precomposition with a continuous linear map preserves global convexity. -/
theorem convexOn_comp_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : F → ℝ} (hg : ConvexOn ℝ Set.univ g) (A : E →L[ℝ] F) :
    ConvexOn ℝ Set.univ (fun z : E ↦ g (A z)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa only [map_add, map_smul, smul_eq_mul] using
      hg.2 (mem_univ (A x)) (mem_univ (A y)) ha hb hab⟩

/-- Chain rule for gradients under a continuous linear map:
`∇(g ∘ A)(z) = A† (∇g(A z))`. -/
theorem gradient_comp_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) {g : F → ℝ} (hg : Differentiable ℝ g) (z : E) :
    gradient (fun u : E ↦ g (A u)) z = A.adjoint (gradient g (A z)) := by
  have hfd : HasFDerivAt (fun u : E ↦ g (A u))
      ((InnerProductSpace.toDual ℝ F (gradient g (A z))).comp A) z :=
    ((hg (A z)).hasGradientAt.hasFDerivAt).comp z A.hasFDerivAt
  have hfd' : HasFDerivAt (fun u : E ↦ g (A u)) (innerSL ℝ (A.adjoint (gradient g (A z)))) z := by
    change HasFDerivAt (fun u : E ↦ g (A u)) ((innerSL ℝ (gradient g (A z))).comp A) z at hfd
    rwa [ContinuousLinearMap.innerSL_apply_comp] at hfd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd').gradient

/-- Along Algorithm `\ref{ITS}` for `f = g ∘ A`, if `xStar 0 ∈ Set.range A.adjoint` then every
dual iterate `xStar k` lies in `Set.range A.adjoint` (`N-LBreI.tex:600`). -/
theorem exists_eq_adjoint_of_isCutProjectSeq_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {ω : E → ℝ} {A : E →L[ℝ] F} {g : F → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω (fun u ↦ g (A u)) t x xStar) (hg : Differentiable ℝ g)
    (hx0 : xStar 0 ∈ Set.range A.adjoint) :
    ∃ z : ℕ → F, ∀ k : ℕ, xStar k = A.adjoint (z k) := by
  obtain ⟨y₀, hy₀⟩ := hx0
  refine ⟨fun k ↦ y₀ - ∑ i ∈ Finset.range k, t i • gradient g (A (x i)), fun k ↦ ?_⟩
  rw [xStar_eq_sub_sum_range hseq k, ← hy₀, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, gradient_comp_continuousLinearMap A hg (x i)]

/-- Orthogonal-complement representation (`\mathcal{R}(A) = (ker A†)ᗮ`, `N-LBreI.tex:601–604`):
if `{xStar k}` is bounded and `xStar k = A†(z k)`, there exists `z₂ : ℕ → F` with `A†(z₂ k) =
xStar k` and `‖z₂ k‖ ≤ C` uniformly in `k`. -/
theorem exists_norm_le_orthogonal_repr_of_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (z : ℕ → F)
    (xStar : ℕ → E) (hxStar : ∀ k : ℕ, xStar k = A.adjoint (z k)) {R : ℝ}
    (hR : ∀ k : ℕ, ‖xStar k‖ ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ z₂ : ℕ → F, (∀ k : ℕ, A.adjoint (z₂ k) = xStar k) ∧
      ∀ k : ℕ, ‖z₂ k‖ ≤ C := by
  let K : Submodule ℝ F := LinearMap.ker (A.adjoint : F →ₗ[ℝ] E)
  have hdecomp : ∀ k : ℕ, ∃ w : F, w ∈ Kᗮ ∧ A.adjoint w = xStar k := fun k ↦ by
    obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := K.exists_add_mem_mem_orthogonal (z k)
    refine ⟨z₂, hz₂, ?_⟩
    have hz₁_zero : A.adjoint z₁ = 0 := LinearMap.mem_ker.mp hz₁
    calc
      A.adjoint z₂ = A.adjoint z₁ + A.adjoint z₂ := by rw [hz₁_zero, zero_add]
      _ = A.adjoint (z₁ + z₂) := (map_add _ _ _).symm
      _ = xStar k := by rw [← hsum, hxStar k]
  choose z₂ hz₂_mem hz₂_eq using hdecomp
  let T : ↥Kᗮ →ₗ[ℝ] E := (A.adjoint : F →ₗ[ℝ] E).comp Kᗮ.subtype
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hwK : (w : F) ∈ K := LinearMap.mem_ker.mpr hw
    have hinner : ⟪(w : F), (w : F)⟫_ℝ = 0 := w.2 (w : F) hwK
    exact Subtype.ext (inner_self_eq_zero.mp hinner)
  obtain ⟨C₀, -, hanti⟩ := T.exists_antilipschitzWith hker
  refine ⟨(C₀ : ℝ) * max R 0, mul_nonneg C₀.coe_nonneg (le_max_right R 0), z₂, hz₂_eq,
    fun k ↦ ?_⟩
  have hbound : ‖(⟨z₂ k, hz₂_mem k⟩ : ↥Kᗮ)‖ ≤ (C₀ : ℝ) * ‖T ⟨z₂ k, hz₂_mem k⟩‖ :=
    ZeroHomClass.bound_of_antilipschitz T hanti ⟨z₂ k, hz₂_mem k⟩
  have hT_eq : T ⟨z₂ k, hz₂_mem k⟩ = xStar k := hz₂_eq k
  rw [← Submodule.norm_coe, hT_eq] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left ((hR k).trans (le_max_left R 0)) C₀.coe_nonneg)

/-- Key invariance `\eqref{remain}` (`N-LBreI.tex:614`): under condition `(i)` or `(ii)`, `A` is
constant on `optSet (g ∘ A)`. -/
theorem apply_eq_of_mem_optSet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L : ℝ} (A : E →L[ℝ] F) {g : F → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_conv : ConvexOn ℝ Set.univ g) (hL : IsGradientLipschitz L (fun u : E ↦ g (A u)))
    (hcond : (Function.Surjective A ∧ ∃! yBar : F, IsMinOn g Set.univ yBar) ∨
      StrictConvexOn ℝ Set.univ g)
    {u v : E} (hu : u ∈ optSet (fun z : E ↦ g (A z)))
    (hv : v ∈ optSet (fun z : E ↦ g (A z))) :
    A u = A v := by
  have hf_conv : ConvexOn ℝ Set.univ (fun z : E ↦ g (A z)) :=
    convexOn_comp_continuousLinearMap hg_conv A
  have hgu : A.adjoint (gradient g (A u)) = 0 := by
    rw [← gradient_comp_continuousLinearMap A hg_diff u]
    exact (mem_optSet_iff_gradient_eq_zero_of_isGradientLipschitz hf_conv hL u).mp hu
  have hgv : A.adjoint (gradient g (A v)) = 0 := by
    rw [← gradient_comp_continuousLinearMap A hg_diff v]
    exact (mem_optSet_iff_gradient_eq_zero_of_isGradientLipschitz hf_conv hL v).mp hv
  rcases hcond with ⟨hsurj, yBar, -, huniq⟩ | hg_sc
  · have hadj_eq_zero : ∀ w : F, A.adjoint w = 0 → w = 0 := fun w hw ↦ by
      obtain ⟨e, he⟩ := hsurj w
      have h0 : ⟪w, w⟫_ℝ = 0 := by
        calc
          ⟪w, w⟫_ℝ = ⟪w, A e⟫_ℝ := by rw [he]
          _ = ⟪A.adjoint w, e⟫_ℝ := (A.adjoint_inner_left e w).symm
          _ = 0 := by rw [hw, inner_zero_left]
      exact inner_self_eq_zero.mp h0
    have hmin_u : IsMinOn g Set.univ (A u) :=
      (mem_optSet_iff_gradient_eq_zero hg_conv (hg_diff (A u))).mpr (hadj_eq_zero _ hgu)
    have hmin_v : IsMinOn g Set.univ (A v) :=
      (mem_optSet_iff_gradient_eq_zero hg_conv (hg_diff (A v))).mpr (hadj_eq_zero _ hgv)
    exact (huniq (A u) hmin_u).trans (huniq (A v) hmin_v).symm
  · by_contra hne
    have hfderiv : ∀ y ∈ Set.univ,
        HasFDerivWithinAt g (InnerProductSpace.toDual ℝ F (gradient g y)) Set.univ y :=
      fun y _ ↦ (hg_diff y).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
    have hpos :=
      ((strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt convex_univ hfderiv).mp
        hg_sc) (A u) (mem_univ (A u)) (A v) (mem_univ (A v)) hne
    have hzero :
        (InnerProductSpace.toDual ℝ F (gradient g (A u)) -
          InnerProductSpace.toDual ℝ F (gradient g (A v))) (A u - A v) = 0 := by
      calc
        (InnerProductSpace.toDual ℝ F (gradient g (A u)) -
            InnerProductSpace.toDual ℝ F (gradient g (A v))) (A u - A v)
          = ⟪gradient g (A u) - gradient g (A v), A (u - v)⟫_ℝ := by
              rw [sub_apply, InnerProductSpace.toDual_apply_apply,
                InnerProductSpace.toDual_apply_apply, ← inner_sub_left, map_sub]
        _ = ⟪A.adjoint (gradient g (A u) - gradient g (A v)), u - v⟫_ℝ :=
              (A.adjoint_inner_left (u - v) _).symm
        _ = 0 := by rw [map_sub, hgu, hgv, sub_self, inner_zero_left]
    linarith

/-- **Theorem `mainth1`** (composite form `fun z ↦ g (A z)`, without requiring `A ≠ 0`). -/
theorem mainth1_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {μ L : ℝ} {ω : E → ℝ} {A : E →L[ℝ] F} {g : F → ℝ}
    {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hcond : (Function.Surjective A ∧ ∃! yBar : F, IsMinOn g Set.univ yBar) ∨
      StrictConvexOn ℝ Set.univ g)
    (hL : IsGradientLipschitz L (fun z : E ↦ g (A z)))
    (hne : (optSet (fun z : E ↦ g (A z))).Nonempty)
    (hseq : IsCutProjectSeq ω (fun z : E ↦ g (A z)) t x xStar)
    (hx0 : xStar 0 ∈ Set.range A.adjoint)
    (hstep : IsExactDualStepSeq ω L (fun z : E ↦ g (A z)) t x xStar ∨
      ∃ c ∈ Set.Ioo 0 (2 * μ / L), ∀ k : ℕ, t k = c) :
    Tendsto x atTop (𝓝 (bilevelSol ω (fun z : E ↦ g (A z)))) := by
  have hf_conv : ConvexOn ℝ Set.univ (fun z : E ↦ g (A z)) :=
    convexOn_comp_continuousLinearMap hg_conv A
  obtain ⟨xLim, hxLim_opt, hxLim_tend⟩ := convinner hμ hω hf_conv hL hne hseq hstep
  let xBar : E := bilevelSol ω (fun z : E ↦ g (A z))
  have hxBar_opt : xBar ∈ optSet (fun z : E ↦ g (A z)) :=
    bilevelSol_mem_optSet hμ hω hf_conv hne
  have hA_eq : A xLim = A xBar :=
    apply_eq_of_mem_optSet A hg_diff hg_conv hL hcond hxLim_opt hxBar_opt
  have hω_conv : ConvexOn ℝ Set.univ ω := UniformConvexOn.convexOn hω (fun _ ↦ by positivity)
  have hω_cont : Continuous ω := continuousOn_univ.mp (hω_conv.continuousOn isOpen_univ)
  obtain ⟨R, hR⟩ := exists_norm_le_bregmanSubdiff_of_tendsto hω_conv hxLim_tend
    (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq)
  obtain ⟨z, hz⟩ := exists_eq_adjoint_of_isCutProjectSeq_comp hseq hg_diff hx0
  obtain ⟨C, -, z₂, hz₂_eq, hz₂_norm⟩ :=
    exists_norm_le_orthogonal_repr_of_adjoint A z xStar hz hR
  have hlin1 : ∀ k : ℕ, ω (x k) ≤ ω xBar + C * ‖A xBar - A (x k)‖ := fun k ↦ by
    have hsub := mem_bregmanSubdiff_iff.mp
      (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k) xBar
    have h1 : ω (x k) ≤ ω xBar - ⟪xStar k, xBar - x k⟫_ℝ := by linarith
    have h2 : ⟪xStar k, xBar - x k⟫_ℝ = ⟪z₂ k, A xBar - A (x k)⟫_ℝ := by
      rw [← hz₂_eq k, A.adjoint_inner_left, map_sub]
    have h3 : -⟪z₂ k, A xBar - A (x k)⟫_ℝ ≤ ‖z₂ k‖ * ‖A xBar - A (x k)‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-z₂ k) (A xBar - A (x k))
    have h4 : ‖z₂ k‖ * ‖A xBar - A (x k)‖ ≤ C * ‖A xBar - A (x k)‖ :=
      mul_le_mul_of_nonneg_right (hz₂_norm k) (norm_nonneg _)
    linarith
  have hω_lim : Tendsto (fun k : ℕ ↦ ω (x k)) atTop (𝓝 (ω xLim)) :=
    (hω_cont.continuousAt.tendsto).comp hxLim_tend
  have hrhs_lim : Tendsto (fun k : ℕ ↦ ω xBar + C * ‖A xBar - A (x k)‖) atTop (𝓝 (ω xBar)) := by
    have hA_cont : Tendsto (fun k : ℕ ↦ A (x k)) atTop (𝓝 (A xLim)) :=
      (A.continuous.continuousAt.tendsto).comp hxLim_tend
    have hA_lim : Tendsto (fun k : ℕ ↦ A xBar - A (x k)) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := A xBar)).sub hA_cont
      simpa only [hA_eq, sub_self] using hsub
    simpa only [norm_zero, mul_zero, add_zero] using
      (tendsto_const_nhds (x := ω xBar)).add ((tendsto_const_nhds (x := C)).mul hA_lim.norm)
  have hω_le : ω xLim ≤ ω xBar :=
    le_of_tendsto_of_tendsto hω_lim hrhs_lim (Eventually.of_forall hlin1)
  have hmin_xLim : IsBilevelSol ω (fun z : E ↦ g (A z)) xLim := by
    refine ⟨hxLim_opt, fun y hy ↦ ?_⟩
    exact hω_le.trans ((bilevelSol_isMinOn hμ hω hf_conv hne) hy)
  have hxLim_eq : xLim = xBar := (eq_bilevelSol_iff hμ hω hf_conv hne).mpr hmin_xLim
  dsimp only [xBar] at hxLim_eq
  exact hxLim_eq ▸ hxLim_tend

/-- **Theorem `mainth1` (Convergence to the optimal solution, `N-LBreI.tex:585–593`)**:
when `f(x) = g(Ax)` with `A ≠ 0`, differentiable convex `g` satisfying `(i)` or `(ii)`, and
Algorithm `\ref{ITS}` initialized with `x*₀ ∈ ∂ω(x₀) ∩ R(A†)` under exact dual steps or a
constant step size in `(0, 2 * μ / L)`, `{x k}` converges to the unique bilevel solution
`bilevelSol ω f`. -/
theorem mainth1 {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {μ L : ℝ} {ω f : E → ℝ} {A : E →L[ℝ] F} {g : F → ℝ}
    {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hf_eq : f = fun z : E ↦ g (A z)) (_hAne : A ≠ 0)
    (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hcond : (Function.Surjective A ∧ ∃! yBar : F, IsMinOn g Set.univ yBar) ∨
      StrictConvexOn ℝ Set.univ g)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty)
    (hseq : IsCutProjectSeq ω f t x xStar) (hx0 : xStar 0 ∈ Set.range A.adjoint)
    (hstep : IsExactDualStepSeq ω L f t x xStar ∨
      ∃ c ∈ Set.Ioo 0 (2 * μ / L), ∀ k : ℕ, t k = c) :
    Tendsto x atTop (𝓝 (bilevelSol ω f)) := by
  subst hf_eq
  exact mainth1_comp hμ hω hg_diff hg_conv hcond hL hne hseq hx0 hstep

end OptimalSolutionConvergence

end Papers.arxiv_2404_09776
