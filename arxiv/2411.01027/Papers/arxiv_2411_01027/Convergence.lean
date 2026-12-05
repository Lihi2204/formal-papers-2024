module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N Chaudhury, "On the
   Strong Convexity of PnP Regularization Using Linear Denoisers", arXiv:2411.01027 (v1),
   https://arxiv.org/abs/2411.01027v1, DOI: https://doi.org/10.1109/LSP.2024.3475913. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2411_01027.KernelDenoiser

import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Coercivity, Bolzano–Weierstrass Subsequential Convergence, and Theorem 4.1

This module formalizes Appendix 6.2 and the general convergence principle of Theorem 4.1
(`\label{thm:convg}`, Section 4) of Arghya Sinha and Kunal N. Chaudhury, *"On the Strong Convexity
of PnP Regularization Using Linear Denoisers"* (`arXiv:2411.01027v1`) using canonical
`PaperLib` carriers (`TauCeti.IsStrongConvexEReal`, `TauCeti.IsStronglyConvexWrt`,
`VariationalAnalysis.isStronglyQuasiconvexERealOn_of_isStronglyConvexWith`,
`TauCeti.IsNormCoercive`, and `EuclideanSpace.allOnes`).

## Main declarations

- `Papers.arxiv_2411_01027.isNormCoercive_of_isStrongConvexEReal`: every proper, lower
  semicontinuous, strongly convex extended-real functional (`TauCeti.IsStrongConvexEReal μ f`,
  `0 < μ`) on a `ProperSpace` real inner product space is norm-coercive (`TauCeti.IsNormCoercive`).
- `Papers.arxiv_2411_01027.tendsto_of_tendsto_obj` and
  `Papers.arxiv_2411_01027.tendsto_of_tendsto_obj_of_isStronglyConvexWrt` (Appendix 6.2):
  coercivity, Bolzano–Weierstrass compactness, lower semicontinuity, and minimizer uniqueness imply
  that objective convergence `f (u k) → f x*` forces iterate convergence `u k → x*`.
- `Papers.arxiv_2411_01027.thm_convg_symm` and `Papers.arxiv_2411_01027.thm_convg_kernel`
  (Theorem 4.1): existence and uniqueness of the minimizer of
  `\eqref{eq:recon}` and iterate convergence from objective convergence for symmetric and kernel
  denoisers, together with Corollary 3.1 and repaired Corollary 3.2 forward-model specializations
  (inpainting, deblurring, superresolution).

## Source correspondence

- `mansucript.tex`, Appendix 6.2 (lines 508–530): `isNormCoercive_of_isStrongConvexEReal`,
  `tendsto_of_tendsto_obj`, `tendsto_of_tendsto_obj_of_isStronglyConvexWrt`.
- `mansucript.tex`, Section 4, Theorem 4.1 (`\label{thm:convg}`, lines 430–433):
  `thm_convg_symm`, `thm_convg_symm_inpainting`, `thm_convg_symm_deblurring`,
  `thm_convg_symm_superresolution`, `thm_convg_kernel`, `thm_convg_kernel_inpainting`,
  `thm_convg_kernel_deblurring`, `thm_convg_kernel_superresolution`.

## Formalization Notes

- For kernel denoisers, `thm_convg_kernel_inpainting`, `thm_convg_kernel_deblurring`, and
  `thm_convg_kernel_superresolution` inherit the repaired irreducibility hypothesis
  `K.IsIrreducible` from Corollary 3.2 (`KernelDenoiser.lean`).
  See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped Matrix NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_01027

/-! ### Appendix 6.2: Coercivity and Iterate Convergence from Objective Convergence -/

section CoercivityAndSubsequentialConvergence

/-- Every proper, lower semicontinuous, strongly convex extended-real functional `f`
(`TauCeti.IsStrongConvexEReal μ f`, `0 < μ`) on a proper real inner product space `H` is
norm-coercive (`TauCeti.IsNormCoercive`). -/
theorem isNormCoercive_of_isStrongConvexEReal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {f : H → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) {μ : ℝ} (hμ : 0 < μ)
    (hsc : TauCeti.IsStrongConvexEReal μ f) :
    TauCeti.IsNormCoercive f := by
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have hsw : VariationalAnalysis.IsStronglyConvexWith μ
      (fun x ↦ f x + VariationalAnalysis.charIndicator Set.univ x) := by
    have heq : (fun x ↦ f x + VariationalAnalysis.charIndicator Set.univ x) = f := by
      ext x; simp
    rw [heq]
    exact (isStrongConvexEReal_iff_isStronglyConvexWith hprop.ne_bot).mp hsc
  have hsqc := PaperLib.VariationalAnalysis.isStronglyQuasiconvexERealOn_of_isStronglyConvexWith
    hμ.le hprop.ne_bot hsw
  have htwo := hsqc.isTwoSupercoerciveOn hμ isClosed_univ
    (hlsc.lowerSemicontinuousOn Set.univ) (fun y _ ↦ hprop.ne_bot y) ⟨x₀, mem_univ x₀, hx₀⟩
  exact TauCeti.isNormCoerciveOn_univ.mp htwo.isNormCoerciveOn

/-- Helper: if `f (u k)` is eventually finite (`≠ ⊤`), never `⊥`, `f xStar` is finite, and the real
parts `(f (u k)).toReal` converge to `(f xStar).toReal`, then `f (u k) → f xStar` in `EReal`. -/
theorem tendsto_ereal_of_eventually_ne_top_tendsto_toReal {α : Type*}
    {f : α → EReal} {u : ℕ → α} {xStar : α}
    (hbot : ∀ k, f (u k) ≠ ⊥) (hev : ∀ᶠ k in atTop, f (u k) ≠ ⊤)
    (hx_bot : f xStar ≠ ⊥) (hx_top : f xStar ≠ ⊤)
    (hreal : Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f xStar).toReal)) :
    Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f xStar)) := by
  have hcoe : Tendsto (fun k ↦ ((f (u k)).toReal : EReal)) atTop (𝓝 ((f xStar).toReal : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  rw [EReal.coe_toReal hx_top hx_bot] at hcoe
  refine hcoe.congr' ?_
  filter_upwards [hev, Eventually.of_forall hbot] with k hk_top hk_bot
  exact EReal.coe_toReal hk_top hk_bot

/-- **Appendix 6.2 (Coercivity, Bolzano–Weierstrass, and LSC iterate convergence)**:
if `f : H → EReal` (`[ProperSpace H]`) is proper, lower semicontinuous, and `μ`-strongly convex
(`μ > 0`) with global minimizer `xStar`, then any sequence `u : ℕ → H` satisfying objective
convergence `f (u k) → f xStar` converges to `xStar`. -/
theorem tendsto_of_tendsto_obj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {f : H → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) {μ : ℝ} (hμ : 0 < μ)
    (hsc : TauCeti.IsStrongConvexEReal μ f)
    {xStar : H} (hmin : IsMinOn f Set.univ xStar)
    {u : ℕ → H} (hobj : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f xStar))) :
    Tendsto u atTop (𝓝 xStar) := by
  have hcoerc : TauCeti.IsNormCoercive f :=
    isNormCoercive_of_isStrongConvexEReal hprop hlsc hμ hsc
  rw [TauCeti.isNormCoercive_iff] at hcoerc
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have hfx_top : f xStar ≠ ⊤ := ne_top_of_le_ne_top hx₀ (hmin (mem_univ x₀))
  have hfx_bot : f xStar ≠ ⊥ := hprop.ne_bot xStar
  set ν : ℝ := (f xStar).toReal
  have hlt_top : f xStar < ((ν + 1 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hfx_top hfx_bot, EReal.coe_lt_coe_iff]
    exact lt_add_one ν
  have hev_lt : ∀ᶠ k in atTop, f (u k) < ((ν + 1 : ℝ) : EReal) :=
    hobj (Iio_mem_nhds hlt_top)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_lt
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).mp (hcoerc (ν + 1))
  have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  set R₂ : ℝ := Finset.sup' (Finset.range (K + 1)) hne (fun k ↦ dist (u k) 0)
  set R : ℝ := max R₁ R₂
  have hu_ball : ∀ k : ℕ, u k ∈ Metric.closedBall (0 : H) R := by
    intro k
    rcases le_or_gt K k with hKk | hkK
    · have hmem : u k ∈ {x : H | f x ≤ ((ν + 1 : ℝ) : EReal)} := (hK k hKk).le
      exact Metric.closedBall_subset_closedBall (le_max_left R₁ R₂) (hR₁ hmem)
    · have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (hkK.trans (Nat.lt_succ_self K))
      have hdist : dist (u k) 0 ≤ R₂ := Finset.le_sup' (fun j ↦ dist (u j) 0) hmem
      exact Metric.mem_closedBall.mpr (hdist.trans (le_max_right R₁ R₂))
  have hcomp : IsCompact (Metric.closedBall (0 : H) R) := isCompact_closedBall (0 : H) R
  obtain ⟨_, _, hxStar_uniq⟩ := existsUnique_isMinOn_of_isStrongConvexEReal hprop hlsc hμ hsc
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨xBar, _, ms, hms_mono, hms_lim⟩ := hcomp.tendsto_subseq (fun m ↦ hu_ball (ns m))
  refine ⟨ms, ?_⟩
  have hcomp_atTop : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms_mono.tendsto_atTop
  have hobj_sub : Tendsto (fun m ↦ f (u (ns (ms m)))) atTop (𝓝 (f xStar)) :=
    hobj.comp hcomp_atTop
  have hfxBar_le : f xBar ≤ f xStar := by
    by_contra hnot
    have hlt : f xStar < f xBar := lt_of_not_ge hnot
    obtain ⟨q, hxq, hqxBar⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hev1 : ∀ᶠ m in atTop, (q : EReal) < f (u (ns (ms m))) :=
      hms_lim ((hlsc.isOpen_preimage (q : EReal)).mem_nhds hqxBar)
    have hev2 : ∀ᶠ m in atTop, f (u (ns (ms m))) < (q : EReal) :=
      hobj_sub (Iio_mem_nhds hxq)
    obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
    exact lt_asymm hm1 hm2
  have hmin_xBar : IsMinOn f Set.univ xBar := fun y hy ↦ hfxBar_le.trans (hmin hy)
  have hxBar_eq : xBar = xStar :=
    (hxStar_uniq xBar hmin_xBar).trans (hxStar_uniq xStar hmin).symm
  rwa [← hxBar_eq]

/-- **Appendix 6.2 (`M`-weighted version)**: for any positive-definite metric matrix `M` and
proper LSC functional `f` satisfying `μ`-strong convexity (`μ > 0`) in `Matrix.weightedNorm M`,
objective convergence `f (u k) → f xStar` forces iterate convergence `u k → xStar`. -/
theorem tendsto_of_tendsto_obj_of_isStronglyConvexWrt
    {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) {μ : ℝ} (hμ : 0 < μ)
    (hsc : TauCeti.IsStronglyConvexWrt {x | f x ≠ ⊤} (Matrix.weightedNorm M) μ
      (fun x ↦ (f x).toReal))
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn f Set.univ xStar)
    {u : ℕ → EuclideanSpace ℝ (Fin n)} (hobj : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f xStar))) :
    Tendsto u atTop (𝓝 xStar) := by
  let A : Matrix (Fin n) (Fin n) ℝ := hM.posSemidef.choleskyLower
  have hAT : Aᵀ * A = M := hM.posSemidef.transpose_choleskyLower_mul_self
  have hunit : IsUnit A := Matrix.isUnit_choleskyLower_of_posDef hM
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  let e := A.toEuclideanCLE hdet
  let g : EuclideanSpace ℝ (Fin n) → EReal := fun y ↦ f (A⁻¹.toEuclideanLin y)
  have hg_eq : g = f ∘ e.symm := funext fun y ↦ by
    simp only [g, Function.comp_apply, e, Matrix.toEuclideanCLE_symm_apply]
  have hg_prop : VariationalAnalysis.IsProperPotential g := by
    refine ⟨fun y ↦ hprop.ne_bot _, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
    exact ⟨e x₀, by
      simpa only [hg_eq, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hx₀⟩
  have hg_lsc : LowerSemicontinuous g := by
    rw [hg_eq]
    exact fun y ↦ (hlsc (e.symm y)).comp e.symm.continuousAt
  have hg_sc : TauCeti.IsStrongConvexEReal μ g :=
    (isStronglyConvexWrt_weightedNorm_iff_isStrongConvexEReal_comp_inv hAT hunit
      hprop.ne_bot).mp hsc
  have hg_min : IsMinOn g Set.univ (e xStar) := fun z _ ↦ by
    change g (e xStar) ≤ g z
    rw [hg_eq, Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact hmin (mem_univ (e.symm z))
  have hg_obj : Tendsto (fun k ↦ g (e (u k))) atTop (𝓝 (g (e xStar))) := by
    have h1 : (fun k ↦ g (e (u k))) = fun k ↦ f (u k) := funext fun k ↦ by
      simp only [hg_eq, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have h2 : g (e xStar) = f xStar := by
      simp only [hg_eq, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    rwa [h1, h2]
  have heu : Tendsto (fun k ↦ e (u k)) atTop (𝓝 (e xStar)) :=
    tendsto_of_tendsto_obj hg_prop hg_lsc hμ hg_sc hg_min hg_obj
  have hu_eq : u = fun k ↦ e.symm (e (u k)) :=
    funext fun k ↦ (e.symm_apply_apply (u k)).symm
  rw [hu_eq, ← e.symm_apply_apply xStar]
  exact e.symm.continuous.continuousAt.tendsto.comp heu

end CoercivityAndSubsequentialConvergence

/-! ### Theorem 4.1: General Objective-to-Iterate Convergence -/

section Theorem41General

variable {m n : ℕ}

/-- Unique minimizer existence for `symmPnPObj A b W lam` under `N(A) ∩ fix(W) = {0}`. -/
theorem existsUnique_isMinOn_symmPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - W).toEuclideanLin = ⊥) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (symmPnPObj A b W lam) Set.univ xStar := by
  obtain ⟨μ, hμ, hsc⟩ := (exists_isStrongConvexEReal_symmPnPObj_iff A b hW hlam).mpr hker
  exact existsUnique_isMinOn_of_isStrongConvexEReal
    (isProperPotential_symmPnPObj A b W hlam)
    (lowerSemicontinuous_symmPnPObj A b W hlam) hμ hsc

/-- **Theorem 4.1 (`\label{thm:convg}`, symmetric denoiser general form)**:
for `W ∈ 𝕊ⁿ`, `σ(W) ⊂ [0, 1]`, `λ > 0`, and `N(A) ∩ fix(W) = {0}`, `ℓ_A + λ φ_W` admits a unique
global minimizer `x*`, and every sequence `{x_k}` achieving objective convergence
`symmPnPObj A b W lam (x_k) → symmPnPObj A b W lam x*` satisfies `x_k → x*`. -/
theorem thm_convg_symm (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - W).toEuclideanLin = ⊥) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (symmPnPObj A b W lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ symmPnPObj A b W lam (u k)) atTop
            (𝓝 (symmPnPObj A b W lam xStar)) →
          Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨μ, hμ, hsc⟩ := (exists_isStrongConvexEReal_symmPnPObj_iff A b hW hlam).mpr hker
  exact ⟨existsUnique_isMinOn_of_isStrongConvexEReal (isProperPotential_symmPnPObj A b W hlam)
      (lowerSemicontinuous_symmPnPObj A b W hlam) hμ hsc,
    fun hmin _ hobj ↦ tendsto_of_tendsto_obj (isProperPotential_symmPnPObj A b W hlam)
      (lowerSemicontinuous_symmPnPObj A b W hlam) hμ hsc hmin hobj⟩

/-- **Theorem 4.1 (`\label{thm:convg}`, symmetric denoiser + Corollary 3.1 general forward model)**:
when `W ∈ 𝕊ⁿ₊` is stochastic and irreducible and `A e ≠ 0`, `ℓ_A + λ φ_W` has a
unique minimizer `x*`, and objective convergence forces `x_k → x*`. -/
theorem thm_convg_symm_of_isIrreducible
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (symmPnPObj A b W lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ symmPnPObj A b W lam (u k)) atTop
            (𝓝 (symmPnPObj A b W lam xStar)) →
          Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨μ, hμ, hsc⟩ :=
    exists_isStrongConvexEReal_symmPnPObj_of_isIrreducible_of_allOnes_ne_zero hAe b hPSD hIrr
      hStoch hlam
  exact ⟨existsUnique_isMinOn_of_isStrongConvexEReal
      (isProperPotential_symmPnPObj A b W hlam) (lowerSemicontinuous_symmPnPObj A b W hlam)
      hμ hsc,
    fun hmin _ hobj ↦ tendsto_of_tendsto_obj (isProperPotential_symmPnPObj A b W hlam)
      (lowerSemicontinuous_symmPnPObj A b W hlam) hμ hsc hmin hobj⟩

/-- **Theorem 4.1 (`\label{thm:convg}`, symmetric denoiser + inpainting)**. -/
theorem thm_convg_symm_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (symmPnPObj A b W lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ symmPnPObj A b W lam (u k)) atTop
            (𝓝 (symmPnPObj A b W lam xStar)) →
          Tendsto u atTop (𝓝 xStar) :=
  thm_convg_symm_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hlam

/-- **Theorem 4.1 (`\label{thm:convg}`, symmetric denoiser + deblurring)**. -/
theorem thm_convg_symm_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (symmPnPObj A b W lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ symmPnPObj A b W lam (u k)) atTop
            (𝓝 (symmPnPObj A b W lam xStar)) →
          Tendsto u atTop (𝓝 xStar) :=
  thm_convg_symm_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hlam

/-- **Theorem 4.1 (`\label{thm:convg}`, symmetric denoiser + superresolution)**. -/
theorem thm_convg_symm_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (symmPnPObj A b W lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ symmPnPObj A b W lam (u k)) atTop
            (𝓝 (symmPnPObj A b W lam xStar)) →
          Tendsto u atTop (𝓝 xStar) :=
  thm_convg_symm_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hlam

/-- Unique minimizer existence for `kernelPnPObj A b K lam` under `N(A) ∩ fix(D⁻¹ K) = {0}`. -/
theorem existsUnique_isMinOn_kernelPnPObj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - kernelDenoiser K).toEuclideanLin =
      ⊥) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (kernelPnPObj A b K lam) Set.univ xStar := by
  obtain ⟨μ, hμ, hsc⟩ := (exists_isStronglyConvexWrt_kernelPnPObj_iff A b hK hlam).mpr hker
  exact existsUnique_isMinOn_of_isStronglyConvexWrt hK.posDef_kernelNormDiag
    (isProperPotential_kernelPnPObj A b K hlam) (hK.lowerSemicontinuous_kernelPnPObj A b hlam)
    hμ hsc

/-- **Theorem 4.1 (`\label{thm:convg}`, kernel denoiser general form)**:
for a kernel matrix `K`, `λ > 0`, and `N(A) ∩ fix(D⁻¹ K) = {0}`, `ℓ_A + λ φ_W` admits a unique
global minimizer `x*`, and every sequence `{x_k}` achieving objective convergence
`kernelPnPObj A b K lam (x_k) → kernelPnPObj A b K lam x*` satisfies `x_k → x*`. -/
theorem thm_convg_kernel (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - kernelDenoiser K).toEuclideanLin =
      ⊥) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (kernelPnPObj A b K lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ kernelPnPObj A b K lam (u k)) atTop
            (𝓝 (kernelPnPObj A b K lam xStar)) →
          Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨μ, hμ, hsc⟩ := (exists_isStronglyConvexWrt_kernelPnPObj_iff A b hK hlam).mpr hker
  exact ⟨existsUnique_isMinOn_of_isStronglyConvexWrt hK.posDef_kernelNormDiag
      (isProperPotential_kernelPnPObj A b K hlam) (hK.lowerSemicontinuous_kernelPnPObj A b hlam)
      hμ hsc,
    fun hmin _ hobj ↦ tendsto_of_tendsto_obj_of_isStronglyConvexWrt
      hK.posDef_kernelNormDiag (isProperPotential_kernelPnPObj A b K hlam)
      (hK.lowerSemicontinuous_kernelPnPObj A b hlam) hμ hsc hmin hobj⟩

/-- **Theorem 4.1 (`\label{thm:convg}`, kernel denoiser + repaired Corollary 3.2 forward model)**:
when `K` is an irreducible kernel matrix and `A e ≠ 0`, `ℓ_A + λ φ_W` has a unique minimizer `x*`,
and objective convergence forces `x_k → x*`. -/
theorem thm_convg_kernel_of_isIrreducible
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (kernelPnPObj A b K lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ kernelPnPObj A b K lam (u k)) atTop
            (𝓝 (kernelPnPObj A b K lam xStar)) →
          Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨μ, hμ, hsc⟩ :=
    exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero hAe b hK hIrr
      hlam
  exact ⟨existsUnique_isMinOn_of_isStronglyConvexWrt hK.posDef_kernelNormDiag
      (isProperPotential_kernelPnPObj A b K hlam)
      (hK.lowerSemicontinuous_kernelPnPObj A b hlam) hμ hsc,
    fun hmin _ hobj ↦ tendsto_of_tendsto_obj_of_isStronglyConvexWrt
      hK.posDef_kernelNormDiag (isProperPotential_kernelPnPObj A b K hlam)
      (hK.lowerSemicontinuous_kernelPnPObj A b hlam) hμ hsc hmin hobj⟩

/-- **Theorem 4.1 (`\label{thm:convg}`, kernel denoiser + inpainting, repaired)**. -/
theorem thm_convg_kernel_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (kernelPnPObj A b K lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ kernelPnPObj A b K lam (u k)) atTop
            (𝓝 (kernelPnPObj A b K lam xStar)) →
          Tendsto u atTop (𝓝 xStar) :=
  thm_convg_kernel_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hlam

/-- **Theorem 4.1 (`\label{thm:convg}`, kernel denoiser + deblurring, repaired)**. -/
theorem thm_convg_kernel_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (kernelPnPObj A b K lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ kernelPnPObj A b K lam (u k)) atTop
            (𝓝 (kernelPnPObj A b K lam xStar)) →
          Tendsto u atTop (𝓝 xStar) :=
  thm_convg_kernel_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hlam

/-- **Theorem 4.1 (`\label{thm:convg}`, kernel denoiser + superresolution, repaired)**. -/
theorem thm_convg_kernel_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsKernelMatrix K)
    (hIrr : K.IsIrreducible) {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (kernelPnPObj A b K lam) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (kernelPnPObj A b K lam) Set.univ xStar →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto (fun k ↦ kernelPnPObj A b K lam (u k)) atTop
            (𝓝 (kernelPnPObj A b K lam xStar)) →
          Tendsto u atTop (𝓝 xStar) :=
  thm_convg_kernel_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hK hIrr hlam

end Theorem41General

end Papers.arxiv_2411_01027
