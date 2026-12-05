module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2402_05708.Defs

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# General Consistency Conditions in Misspecified Nuisance Models

This module formalizes strict concavity of expected log-likelihoods, Proposition 1.1
(`propConsistency`), parameter-cut orthogonality, local-orthogonality and literal-biconditional
counterexamples, and the second-nuisance extension from Battey and Reid
(`arXiv:2402.05708`, §1.1 and Appendix A.1).

## Main declarations

- `strictConcaveOn_integral_of_pos_measure`, `strictConcaveOn_integral`,
  `eq_of_strictConcaveOn_hasFDerivAt_zero`: strict concavity of expected log-likelihoods and
  uniqueness of critical points.
- `propConsistency_part1`, `propConsistency_part2_const_iff_orthog`,
  `propConsistency_part2_of_unbiased`, `propConsistency_part2_of_orthog`,
  `propConsistency_literal_biconditional_counterexample`,
  `local_orthogonality_insufficient_counterexample`, `hasParameterCut_isGlobalMOrthogonal`,
  `propConsistency_second_nuisance`, `propConsistency_second_nuisance_orthog_iff`: Proposition 1.1,
  local and literal-biconditional counterexamples, parameter cuts, and second-nuisance extension.

## Source correspondence

- `main.tex:165-185`, `222`, `670-695`: `propConsistency_*`,
  `local_orthogonality_insufficient_counterexample`, `hasParameterCut_isGlobalMOrthogonal`,
  `propConsistency_second_nuisance`, `propConsistency_second_nuisance_orthog_iff`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory Set Filter
open scoped Topology

public section

/-! ### Strict concavity of expected log-likelihoods and unique critical points -/

section StrictConcavity

variable {E F 𝒴 : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Strict concavity of the expected log-likelihood on `Ψ ×ˢ Λ` when the integrand is concave
`μ`-a.e. and strictly concave on a set of positive `μ`-measure. -/
theorem strictConcaveOn_integral_of_pos_measure [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ : E → F → 𝒴 → ℝ} {Ψ : Set E} {Λ : Set F}
    (hΨ : Convex ℝ Ψ) (hΛ : Convex ℝ Λ)
    (hconc : ∀ᵐ y ∂μ, ConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ℓ p.1 p.2 y))
    (hpos : 0 < μ {y | StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ℓ p.1 p.2 y)})
    (hint : ∀ p ∈ Ψ ×ˢ Λ, Integrable (fun y ↦ ℓ p.1 p.2 y) μ) :
    StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ∫ y, ℓ p.1 p.2 y ∂μ) := by
  refine ⟨hΨ.prod hΛ, fun p₁ hp₁ p₂ hp₂ hp a b ha hb hab ↦ ?_⟩
  have hp_mem : a • p₁ + b • p₂ ∈ Ψ ×ˢ Λ := (hΨ.prod hΛ) hp₁ hp₂ ha.le hb.le hab
  let g : 𝒴 → ℝ := fun y ↦ ℓ (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 y -
    (a * ℓ p₁.1 p₁.2 y + b * ℓ p₂.1 p₂.2 y)
  have ha_int : Integrable (fun y ↦ a * ℓ p₁.1 p₁.2 y) μ := (hint p₁ hp₁).const_mul a
  have hb_int : Integrable (fun y ↦ b * ℓ p₂.1 p₂.2 y) μ := (hint p₂ hp₂).const_mul b
  have hab_int : Integrable (fun y ↦ a * ℓ p₁.1 p₁.2 y + b * ℓ p₂.1 p₂.2 y) μ :=
    ha_int.add hb_int
  have hg_int : Integrable g μ := (hint _ hp_mem).sub hab_int
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [hconc] with y hy
    simpa [g, smul_eq_mul, sub_nonneg] using hy.2 hp₁ hp₂ ha.le hb.le hab
  have hsub : {y | StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ℓ p.1 p.2 y)} ⊆
      Function.support g := fun y hy ↦ by
    have hlt := hy.2 hp₁ hp₂ hp ha hb hab
    have hpos_g : 0 < ℓ (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 y -
        (a * ℓ p₁.1 p₁.2 y + b * ℓ p₂.1 p₂.2 y) := by simpa [smul_eq_mul, sub_pos] using hlt
    exact hpos_g.ne'
  have hpos_g : 0 < ∫ y, g y ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int).mpr
      (hpos.trans_le (measure_mono hsub))
  have h_eq : ∫ y, g y ∂μ = ∫ y, ℓ (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 y ∂μ -
      (a * ∫ y, ℓ p₁.1 p₁.2 y ∂μ + b * ∫ y, ℓ p₂.1 p₂.2 y ∂μ) := by
    change ∫ y, ℓ (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 y -
        (a * ℓ p₁.1 p₁.2 y + b * ℓ p₂.1 p₂.2 y) ∂μ = _
    rw [integral_sub (hint _ hp_mem) hab_int, integral_add ha_int hb_int,
      integral_const_mul, integral_const_mul]
  rw [h_eq, sub_pos] at hpos_g
  simpa [smul_eq_mul] using hpos_g

/-- Strict concavity of the expected log-likelihood on `Ψ ×ˢ Λ` for a nonzero measure `μ` when
the integrand is strictly concave `μ`-a.e. -/
theorem strictConcaveOn_integral [MeasurableSpace 𝒴] {μ : Measure 𝒴} [NeZero μ]
    {ℓ : E → F → 𝒴 → ℝ} {Ψ : Set E} {Λ : Set F}
    (hΨ : Convex ℝ Ψ) (hΛ : Convex ℝ Λ)
    (hstrict : ∀ᵐ y ∂μ, StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ℓ p.1 p.2 y))
    (hint : ∀ p ∈ Ψ ×ˢ Λ, Integrable (fun y ↦ ℓ p.1 p.2 y) μ) :
    StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ∫ y, ℓ p.1 p.2 y ∂μ) := by
  let S : Set 𝒴 := {y | StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ℓ p.1 p.2 y)}
  have hpos : 0 < μ S := by
    rw [pos_iff_ne_zero]
    intro hμ0
    have hc : μ Sᶜ = 0 := ae_iff.mp hstrict
    have huniv : μ Set.univ = 0 := by
      have hle := measure_union_le (μ := μ) S Sᶜ
      rw [Set.union_compl_self, hμ0, hc, add_zero] at hle
      exact le_antisymm hle bot_le
    exact (Measure.measure_univ_pos.mpr (NeZero.ne μ)).ne' huniv
  exact strictConcaveOn_integral_of_pos_measure hΨ hΛ
    (hstrict.mono fun _ hy ↦ hy.concaveOn) hpos hint

/-- A strictly concave function on a convex set `s` has at most one critical point in `s`. -/
theorem eq_of_strictConcaveOn_hasFDerivAt_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {s : Set G} {f : G → ℝ} {x y : G}
    (hf : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : HasFDerivAt f (0 : G →L[ℝ] ℝ) x) (hfy : HasFDerivAt f (0 : G →L[ℝ] ℝ) y) :
    x = y :=
  hf.eq_of_isMaxOn (ConcaveOn.isMaxOn_of_hasFDerivAt_zero hf.concaveOn hx hfx)
    (ConcaveOn.isMaxOn_of_hasFDerivAt_zero hf.concaveOn hy hfy) hx hy

private lemma strictConcaveOn_fst_of_prod {L : E × F → ℝ} {Ψ : Set E} {Λ : Set F} {lam : F}
    (hL : StrictConcaveOn ℝ (Ψ ×ˢ Λ) L) (hlam : lam ∈ Λ) :
    StrictConcaveOn ℝ Ψ (fun ψ ↦ L (ψ, lam)) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · have hmem := hL.1 (Set.mk_mem_prod hx hlam) (Set.mk_mem_prod hy hlam) ha hb hab
    simpa [Convex.combo_self hab] using hmem.1
  · have hne : (x, lam) ≠ (y, lam) := fun h ↦ hxy (congrArg Prod.fst h)
    simpa [Convex.combo_self hab] using
      hL.2 (Set.mk_mem_prod hx hlam) (Set.mk_mem_prod hy hlam) hne ha hb hab

private lemma strictConcaveOn_snd_of_prod {L : E × F → ℝ} {Ψ : Set E} {Λ : Set F} {ψ : E}
    (hL : StrictConcaveOn ℝ (Ψ ×ˢ Λ) L) (hψ : ψ ∈ Ψ) :
    StrictConcaveOn ℝ Λ (fun lam ↦ L (ψ, lam)) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · have hmem := hL.1 (Set.mk_mem_prod hψ hx) (Set.mk_mem_prod hψ hy) ha hb hab
    simpa [Convex.combo_self hab] using hmem.2
  · have hne : (ψ, x) ≠ (ψ, y) := fun h ↦ hxy (congrArg Prod.snd h)
    simpa [Convex.combo_self hab] using
      hL.2 (Set.mk_mem_prod hψ hx) (Set.mk_mem_prod hψ hy) hne ha hb hab

end StrictConcavity

/-! ### Proposition 1.1 (`propConsistency`), parameter cuts, and counterexamples -/

section PropConsistency

variable {E F G 𝒴 : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [MeasurableSpace 𝒴]

/-- General consistency (`propConsistency`), part 1: under strict concavity of the expected
log-likelihood on `Ψ ×ˢ Λ` and score limit `(ψ₀, lam₀)`, we have `ψ₀ = ψStar` if and only if
the `ψ`-score at `(ψStar, lam₀)` has zero expectation under `μ`. -/
theorem propConsistency_part1 {μ : Measure 𝒴} {ℓ : E → F → 𝒴 → ℝ}
    {Ψ : Set E} {Λ : Set F} {ψ₀ ψStar : E} {lam₀ : F}
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : E × F ↦ ∫ y, ℓ p.1 p.2 y ∂μ))
    (hlim : IsScoreLimit μ ℓ Ψ Λ ψ₀ lam₀) (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂μ)
      (expectedScorePsi μ ℓ ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂μ)
      (expectedScorePsi μ ℓ ψStar lam₀) ψStar) :
    ψ₀ = ψStar ↔ expectedScorePsi μ ℓ ψStar lam₀ = 0 := by
  rw [isScoreLimit_iff] at hlim
  rcases hlim with ⟨hψ₀, hlam₀, hscore₀, _⟩
  refine ⟨fun h ↦ h ▸ hscore₀, fun hscoreStar ↦ ?_⟩
  rw [hscore₀] at hderiv₀
  rw [hscoreStar] at hderivStar
  exact eq_of_strictConcaveOn_hasFDerivAt_zero (strictConcaveOn_fst_of_prod hstrict hlam₀)
    hψ₀ hψStar hderiv₀ hderivStar

/-- General consistency (`propConsistency`), part 2 (constant-score characterization): on an open
convex nuisance set `Λ` with `lam₀ ∈ Λ` and differentiation under expectation, the expected
`ψ`-score at `ψStar` is constant over `Λ` if and only if `ψStar` is locally `m`-orthogonal
to `Λ`. -/
theorem propConsistency_part2_const_iff_orthog {μ : Measure 𝒴} {ℓ : E → F → 𝒴 → ℝ}
    {ψStar : E} {Λ : Set F} {lam₀ : F}
    (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hlam₀ : lam₀ ∈ Λ)
    (hderiv : ∀ lam ∈ Λ, HasFDerivAt (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam')
      (expectedCrossDeriv μ ℓ ψStar lam) lam) :
    (∀ lam ∈ Λ, expectedScorePsi μ ℓ ψStar lam = expectedScorePsi μ ℓ ψStar lam₀) ↔
      IsLocalMOrthogonalPsi μ ℓ ψStar Λ := by
  rw [isLocalMOrthogonalPsi_iff]
  constructor
  · intro hconst lam hlam
    rw [isMOrthogonalAt_iff]
    have hev : (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam') =ᶠ[𝓝 lam]
        fun _ ↦ expectedScorePsi μ ℓ ψStar lam₀ :=
      Filter.eventually_of_mem (hΛ_open.mem_nhds hlam) hconst
    exact ((hderiv lam hlam).congr_of_eventuallyEq hev.symm).unique
      (hasFDerivAt_const (expectedScorePsi μ ℓ ψStar lam₀) lam)
  · intro horth lam hlam
    have hdiff : DifferentiableOn ℝ (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam') Λ :=
      fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
    have hzero : Λ.EqOn (fderiv ℝ (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam')) 0 := by
      intro x hx
      rw [(hderiv x hx).fderiv]
      exact (isMOrthogonalAt_iff _ _ _ _).mp (horth x hx)
    exact hΛ_open.is_const_of_fderiv_eq_zero hΛ_conv.isPreconnected hdiff hzero hlam hlam₀

/-- General consistency (`propConsistency`), part 2 under unbiasedness at `lam₀`: assuming
`expectedScorePsi μ ℓ ψStar lam₀ = 0`, uniform vanishing on `Λ` is equivalent to local
`m`-orthogonality `ψStar ⊥_m Λ`. -/
theorem propConsistency_part2_of_unbiased {μ : Measure 𝒴} {ℓ : E → F → 𝒴 → ℝ}
    {ψStar : E} {Λ : Set F} {lam₀ : F}
    (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hlam₀ : lam₀ ∈ Λ)
    (hderiv : ∀ lam ∈ Λ, HasFDerivAt (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam')
      (expectedCrossDeriv μ ℓ ψStar lam) lam)
    (hunbiased : expectedScorePsi μ ℓ ψStar lam₀ = 0) :
    (∀ lam ∈ Λ, expectedScorePsi μ ℓ ψStar lam = 0) ↔ IsLocalMOrthogonalPsi μ ℓ ψStar Λ := by
  simpa [hunbiased] using propConsistency_part2_const_iff_orthog hΛ_open hΛ_conv hlam₀ hderiv

/-- General consistency (`propConsistency`), part 2 under local orthogonality: assuming
`ψStar ⊥_m Λ`, unbiasedness at `lam₀` is equivalent to uniform unbiasedness over `Λ`. -/
theorem propConsistency_part2_of_orthog {μ : Measure 𝒴} {ℓ : E → F → 𝒴 → ℝ}
    {ψStar : E} {Λ : Set F} {lam₀ : F}
    (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hlam₀ : lam₀ ∈ Λ)
    (hderiv : ∀ lam ∈ Λ, HasFDerivAt (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam')
      (expectedCrossDeriv μ ℓ ψStar lam) lam)
    (horth : IsLocalMOrthogonalPsi μ ℓ ψStar Λ) :
    expectedScorePsi μ ℓ ψStar lam₀ = 0 ↔
      ∀ lam ∈ Λ, expectedScorePsi μ ℓ ψStar lam = 0 := by
  have hconst := (propConsistency_part2_const_iff_orthog hΛ_open hΛ_conv hlam₀ hderiv).mpr horth
  exact ⟨fun h0 lam hlam ↦ (hconst lam hlam).trans h0, fun hAll ↦ hAll lam₀ hlam₀⟩

/-- A parameter cut on `Ψ × Λ` implies global `m`-orthogonality `Ψ ⊥_m Λ` for any `μ`. -/
theorem hasParameterCut_isGlobalMOrthogonal {μ : Measure 𝒴} {ℓ : E → F → 𝒴 → ℝ}
    {Ψ : Set E} {Λ : Set F} (hcut : HasParameterCut ℓ Ψ Λ) :
    IsGlobalMOrthogonal μ ℓ Ψ Λ := by
  rw [isGlobalMOrthogonal_iff]
  rw [hasParameterCut_iff] at hcut
  intro ψ hψ lam hlam
  rw [isMOrthogonalAt_iff, expectedCrossDeriv_def]
  simp_rw [hcut ψ hψ lam hlam, integral_zero]

private lemma fderiv_eq_smul_one {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    fderiv ℝ f x = f' • (1 : ℝ →L[ℝ] ℝ) := by
  rw [hf.hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [smul_eq_mul, mul_comm]

private lemma hasDerivAt_quad_psi (ψ lam : ℝ) :
    HasDerivAt (fun ψ' : ℝ ↦ -(ψ' - 1) ^ 2 - lam ^ 2 + ψ' * lam)
      (-2 * (ψ - 1) + lam) ψ := by
  have h1 := (((hasDerivAt_id' ψ).sub_const 1).fun_pow 2).fun_neg
  have h2 := hasDerivAt_const ψ (lam ^ 2)
  have h3 := (hasDerivAt_id' ψ).mul_const lam
  exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by ring)

private lemma hasDerivAt_quad_lam (ψ lam : ℝ) :
    HasDerivAt (fun lam' : ℝ ↦ -(ψ - 1) ^ 2 - lam' ^ 2 + ψ * lam')
      (-2 * lam + ψ) lam := by
  have h1 := (hasDerivAt_const lam (-(ψ - 1) ^ 2)).fun_sub ((hasDerivAt_id' lam).fun_pow 2)
  have h2 := (hasDerivAt_id' lam).const_mul ψ
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- Counterexample showing that the unguarded literal biconditional reading `(A ↔ B) ↔ C` of
`propConsistency` fails when `A` (`expectedScorePsi μ ℓ ψStar lam₀ = 0`) is false, even for a
strictly concave quadratic log-likelihood. -/
theorem propConsistency_literal_biconditional_counterexample :
    let ℓ : ℝ → ℝ → Unit → ℝ := fun ψ lam _ ↦ -(ψ - 1) ^ 2 - lam ^ 2 + ψ * lam
    let μ : Measure Unit := Measure.dirac ()
    let ψStar : ℝ := 0
    let ψ₀ : ℝ := 4 / 3
    let lam₀ : ℝ := 2 / 3
    StrictConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ ∫ y, ℓ p.1 p.2 y ∂μ) ∧
    IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀ ∧
    ¬ ((expectedScorePsi μ ℓ ψStar lam₀ = 0 ↔
        ∀ lam : ℝ, expectedScorePsi μ ℓ ψStar lam = 0) ↔
      IsLocalMOrthogonalPsi μ ℓ ψStar Set.univ) := by
  intro ℓ μ ψStar ψ₀ lam₀
  have hint : ∀ x₁ x₂ : ℝ, ∫ y, ℓ x₁ x₂ y ∂μ = -(x₁ - 1) ^ 2 - x₂ ^ 2 + x₁ * x₂ :=
    fun x₁ x₂ ↦ integral_dirac (fun y ↦ ℓ x₁ x₂ y) ()
  have hsc : StrictConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ ∫ y, ℓ p.1 p.2 y ∂μ) := by
    refine ⟨convex_univ, fun p₁ _ p₂ _ hp a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, hint]
    set d₁ := p₁.1 - p₂.1
    set d₂ := p₁.2 - p₂.2
    have hsq : 0 < (d₁ - d₂ / 2) ^ 2 + 3 / 4 * d₂ ^ 2 := by
      by_cases hd₂ : d₂ = 0
      · have hd₁ : d₁ ≠ 0 := fun h ↦ hp (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp hd₂))
        have hsq1 : (d₁ - d₂ / 2) ^ 2 = d₁ ^ 2 := by rw [hd₂]; ring
        rw [hsq1]; positivity
      · positivity
    have hpos : 0 < a * b * ((d₁ - d₂ / 2) ^ 2 + 3 / 4 * d₂ ^ 2) := mul_pos (mul_pos ha hb) hsq
    have hid : -(a * p₁.1 + b * p₂.1 - 1) ^ 2 - (a * p₁.2 + b * p₂.2) ^ 2 +
          (a * p₁.1 + b * p₂.1) * (a * p₁.2 + b * p₂.2) -
          (a * (-(p₁.1 - 1) ^ 2 - p₁.2 ^ 2 + p₁.1 * p₁.2) +
            b * (-(p₂.1 - 1) ^ 2 - p₂.2 ^ 2 + p₂.1 * p₂.2)) =
        a * b * ((d₁ - d₂ / 2) ^ 2 + 3 / 4 * d₂ ^ 2) := by
      have ha' : a = 1 - b := eq_sub_of_add_eq hab
      subst ha'; dsimp [d₁, d₂]; ring
    linarith
  have hpsi_val : ∀ ψ lam : ℝ,
      expectedScorePsi μ ℓ ψ lam = (-2 * (ψ - 1) + lam) • (1 : ℝ →L[ℝ] ℝ) := fun ψ lam ↦ by
    rw [expectedScorePsi_def, integral_dirac (fun y ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam y) ψ) ()]
    exact fderiv_eq_smul_one (hasDerivAt_quad_psi ψ lam)
  have hlam_val : ∀ ψ lam : ℝ,
      expectedScoreLambda μ ℓ ψ lam = (-2 * lam + ψ) • (1 : ℝ →L[ℝ] ℝ) := fun ψ lam ↦ by
    rw [expectedScoreLambda_def, integral_dirac (fun y ↦ fderiv ℝ (fun lam' ↦ ℓ ψ lam' y) lam) ()]
    exact fderiv_eq_smul_one (hasDerivAt_quad_lam ψ lam)
  have hlim : IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀ := by
    rw [isScoreLimit_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
    · rw [hpsi_val]; ext1; simp [ψ₀, lam₀]; norm_num
    · rw [hlam_val]; ext1; simp [ψ₀, lam₀]; norm_num
  have hA : ¬ expectedScorePsi μ ℓ ψStar lam₀ = 0 := by
    rw [hpsi_val]
    intro h
    have hv := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
    simp [ψStar, lam₀] at hv; norm_num at hv
  have hB : ¬ ∀ lam : ℝ, expectedScorePsi μ ℓ ψStar lam = 0 := fun h ↦ by
    have hv := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (h 0)
    rw [hpsi_val] at hv
    simp [ψStar] at hv
  have hC : ¬ IsLocalMOrthogonalPsi μ ℓ ψStar Set.univ := by
    intro h
    have h0 := (isLocalMOrthogonalPsi_iff _ _ _ _).mp h 0 (Set.mem_univ _)
    rw [isMOrthogonalAt_iff, expectedCrossDeriv_def, integral_dirac] at h0
    have hfd_psi : ∀ lam' : ℝ, fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' ()) ψStar =
        (-2 * (ψStar - 1) + lam') • (1 : ℝ →L[ℝ] ℝ) := fun lam' ↦
      fderiv_eq_smul_one (hasDerivAt_quad_psi ψStar lam')
    have hderiv_cross : HasDerivAt (fun lam' : ℝ ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' ()) ψStar)
        ((1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) 0 := by
      simp_rw [hfd_psi]
      exact ((hasDerivAt_id (0 : ℝ)).const_add (-2 * (ψStar - 1))).smul_const (1 : ℝ →L[ℝ] ℝ)
    rw [hderiv_cross.hasFDerivAt.fderiv] at h0
    have hv := congrArg (fun L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) ↦ L 1 1) h0
    simp at hv
  exact ⟨hsc, hlim,
    fun hiff ↦ hC (hiff.mp ⟨fun h ↦ False.elim (hA h), fun h ↦ False.elim (hB h)⟩)⟩

private lemma arctan_line_hasDerivAt (p v : ℝ × ℝ) (t : ℝ) :
    let ψ := p.1 + t * v.1
    let lam := p.2 + t * v.2
    HasDerivAt (fun s ↦ -10 * (p.1 + s * v.1) ^ 2 - 10 * (p.2 + s * v.2 - 1) ^ 2 +
        Real.arctan (p.1 + s * v.1) * ((p.2 + s * v.2) ^ 2 / (1 + (p.2 + s * v.2) ^ 2)))
      (-20 * ψ * v.1 - 20 * (lam - 1) * v.2 +
        (v.1 / (1 + ψ ^ 2)) * (lam ^ 2 / (1 + lam ^ 2)) +
        Real.arctan ψ * (2 * lam * v.2 / (1 + lam ^ 2) ^ 2)) t := by
  intro ψ lam
  have hψ : HasDerivAt (fun s ↦ p.1 + s * v.1) v.1 t :=
    (((hasDerivAt_id' t).mul_const v.1).const_add p.1).congr_deriv (one_mul v.1)
  have hlam : HasDerivAt (fun s ↦ p.2 + s * v.2) v.2 t :=
    (((hasDerivAt_id' t).mul_const v.2).const_add p.2).congr_deriv (one_mul v.2)
  have hψ2 : HasDerivAt (fun s ↦ (p.1 + s * v.1) ^ 2) (2 * ψ * v.1) t := by
    have h := hψ.fun_pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    exact h
  have hlam1_2 : HasDerivAt (fun s ↦ (p.2 + s * v.2 - 1) ^ 2) (2 * (lam - 1) * v.2) t := by
    have h := (hlam.sub_const 1).fun_pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    exact h
  have h1 : HasDerivAt (fun s ↦ -10 * (p.1 + s * v.1) ^ 2) (-20 * ψ * v.1) t :=
    (hψ2.const_mul (-10 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ 10 * (p.2 + s * v.2 - 1) ^ 2) (20 * (lam - 1) * v.2) t :=
    (hlam1_2.const_mul (10 : ℝ)).congr_deriv (by ring)
  have harc : HasDerivAt (fun s ↦ Real.arctan (p.1 + s * v.1)) (v.1 / (1 + ψ ^ 2)) t := by
    have h : HasDerivAt (Real.arctan ∘ fun s ↦ p.1 + s * v.1) ((1 / (1 + ψ ^ 2)) * v.1) t :=
      (Real.hasDerivAt_arctan ψ).comp t hψ
    change HasDerivAt (fun s ↦ Real.arctan (p.1 + s * v.1)) ((1 / (1 + ψ ^ 2)) * v.1) t at h
    exact h.congr_deriv (by ring)
  have hlam2 : HasDerivAt (fun s ↦ (p.2 + s * v.2) ^ 2) (2 * lam * v.2) t := by
    have h := hlam.fun_pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    exact h
  have hden : 1 + lam ^ 2 ≠ 0 := by positivity
  have hfrac : HasDerivAt (fun s ↦ (p.2 + s * v.2) ^ 2 / (1 + (p.2 + s * v.2) ^ 2))
      (2 * lam * v.2 / (1 + lam ^ 2) ^ 2) t :=
    (hlam2.fun_div (hlam2.const_add (1 : ℝ)) hden).congr_deriv (by ring)
  exact ((h1.fun_sub h2).fun_add (harc.fun_mul hfrac)).congr_deriv (by ring)

private lemma arctan_line_deriv_hasDerivAt (p v : ℝ × ℝ) (t : ℝ) :
    let ψ := p.1 + t * v.1
    let lam := p.2 + t * v.2
    HasDerivAt (fun s ↦
        -20 * (p.1 + s * v.1) * v.1 - 20 * (p.2 + s * v.2 - 1) * v.2 +
        (v.1 / (1 + (p.1 + s * v.1) ^ 2)) *
          ((p.2 + s * v.2) ^ 2 / (1 + (p.2 + s * v.2) ^ 2)) +
        Real.arctan (p.1 + s * v.1) *
          (2 * (p.2 + s * v.2) * v.2 / (1 + (p.2 + s * v.2) ^ 2) ^ 2))
      (-20 * v.1 ^ 2 - 20 * v.2 ^ 2 +
        (-2 * ψ * v.1 ^ 2 / (1 + ψ ^ 2) ^ 2) * (lam ^ 2 / (1 + lam ^ 2)) +
        2 * (v.1 / (1 + ψ ^ 2)) * (2 * lam * v.2 / (1 + lam ^ 2) ^ 2) +
        Real.arctan ψ * (2 * (1 - 3 * lam ^ 2) * v.2 ^ 2 / (1 + lam ^ 2) ^ 3)) t := by
  intro ψ lam
  have hψ : HasDerivAt (fun s ↦ p.1 + s * v.1) v.1 t :=
    (((hasDerivAt_id' t).mul_const v.1).const_add p.1).congr_deriv (one_mul v.1)
  have hlam : HasDerivAt (fun s ↦ p.2 + s * v.2) v.2 t :=
    (((hasDerivAt_id' t).mul_const v.2).const_add p.2).congr_deriv (one_mul v.2)
  have hψ2 : HasDerivAt (fun s ↦ (p.1 + s * v.1) ^ 2) (2 * ψ * v.1) t := by
    have h := hψ.fun_pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    exact h
  have hlam2 : HasDerivAt (fun s ↦ (p.2 + s * v.2) ^ 2) (2 * lam * v.2) t := by
    have h := hlam.fun_pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    exact h
  have hdenψ : 1 + ψ ^ 2 ≠ 0 := by positivity
  have hdenlam : 1 + lam ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s ↦ -20 * (p.1 + s * v.1) * v.1) (-20 * v.1 ^ 2) t :=
    ((hψ.const_mul (-20 : ℝ)).mul_const v.1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ 20 * (p.2 + s * v.2 - 1) * v.2) (20 * v.2 ^ 2) t :=
    (((hlam.sub_const 1).const_mul (20 : ℝ)).mul_const v.2).congr_deriv (by ring)
  have ha : HasDerivAt (fun s ↦ v.1 / (1 + (p.1 + s * v.1) ^ 2))
      (-2 * ψ * v.1 ^ 2 / (1 + ψ ^ 2) ^ 2) t :=
    ((hasDerivAt_const t v.1).fun_div (hψ2.const_add (1 : ℝ)) hdenψ).congr_deriv (by ring)
  have hb : HasDerivAt (fun s ↦ (p.2 + s * v.2) ^ 2 / (1 + (p.2 + s * v.2) ^ 2))
      (2 * lam * v.2 / (1 + lam ^ 2) ^ 2) t :=
    (hlam2.fun_div (hlam2.const_add (1 : ℝ)) hdenlam).congr_deriv (by ring)
  have harc : HasDerivAt (fun s ↦ Real.arctan (p.1 + s * v.1)) (v.1 / (1 + ψ ^ 2)) t := by
    have h : HasDerivAt (Real.arctan ∘ fun s ↦ p.1 + s * v.1) ((1 / (1 + ψ ^ 2)) * v.1) t :=
      (Real.hasDerivAt_arctan ψ).comp t hψ
    change HasDerivAt (fun s ↦ Real.arctan (p.1 + s * v.1)) ((1 / (1 + ψ ^ 2)) * v.1) t at h
    exact h.congr_deriv (by ring)
  have hden2 : HasDerivAt (fun s ↦ (1 + (p.2 + s * v.2) ^ 2) ^ 2)
      (2 * (1 + lam ^ 2) * (2 * lam * v.2)) t := by
    have h := (hlam2.const_add (1 : ℝ)).fun_pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    exact h
  have hc : HasDerivAt (fun s ↦ 2 * (p.2 + s * v.2) * v.2 / (1 + (p.2 + s * v.2) ^ 2) ^ 2)
      (2 * (1 - 3 * lam ^ 2) * v.2 ^ 2 / (1 + lam ^ 2) ^ 3) t :=
    (((hlam.const_mul (2 : ℝ)).mul_const v.2).fun_div hden2 (pow_ne_zero 2 hdenlam)).congr_deriv
      (by field_simp [hdenlam]; ring)
  exact (((h1.fun_sub h2).fun_add (ha.fun_mul hb)).fun_add (harc.fun_mul hc)).congr_deriv
    (by ring)

private lemma two_mul_div_one_add_sq_abs_le_one (x : ℝ) :
    |2 * x / (1 + x ^ 2) ^ 2| ≤ 1 := by
  have hd : 0 < (1 + x ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hd, div_le_one hd, abs_mul, abs_two]
  nlinarith [sq_nonneg (1 - |x|), sq_abs x, sq_nonneg x]

private lemma arctan_second_deriv_neg {ψ lam v₁ v₂ : ℝ} (hv : (v₁, v₂) ≠ (0, 0)) :
    -20 * v₁ ^ 2 - 20 * v₂ ^ 2 +
      (-2 * ψ * v₁ ^ 2 / (1 + ψ ^ 2) ^ 2) * (lam ^ 2 / (1 + lam ^ 2)) +
      2 * (v₁ / (1 + ψ ^ 2)) * (2 * lam * v₂ / (1 + lam ^ 2) ^ 2) +
      Real.arctan ψ * (2 * (1 - 3 * lam ^ 2) * v₂ ^ 2 / (1 + lam ^ 2) ^ 3) < 0 := by
  have h1ψ : 1 ≤ 1 + ψ ^ 2 := by linarith [sq_nonneg ψ]
  have hfrac_le : lam ^ 2 / (1 + lam ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [sq_nonneg lam]
  have hfrac_abs : |lam ^ 2 / (1 + lam ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact hfrac_le
  have hb1 : |(-2 * ψ / (1 + ψ ^ 2) ^ 2) * (lam ^ 2 / (1 + lam ^ 2))| ≤ 1 := by
    have ha : |(-2 * ψ) / (1 + ψ ^ 2) ^ 2| ≤ 1 := by
      simpa [neg_div, abs_neg] using two_mul_div_one_add_sq_abs_le_one ψ
    calc |(-2 * ψ / (1 + ψ ^ 2) ^ 2) * (lam ^ 2 / (1 + lam ^ 2))|
        = |(-2 * ψ) / (1 + ψ ^ 2) ^ 2| * |lam ^ 2 / (1 + lam ^ 2)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul ha hfrac_abs (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have ht1 : (-2 * ψ * v₁ ^ 2 / (1 + ψ ^ 2) ^ 2) * (lam ^ 2 / (1 + lam ^ 2)) ≤ v₁ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb1) (sq_nonneg v₁)
    linarith [show (-2 * ψ * v₁ ^ 2 / (1 + ψ ^ 2) ^ 2) * (lam ^ 2 / (1 + lam ^ 2)) =
      ((-2 * ψ / (1 + ψ ^ 2) ^ 2) * (lam ^ 2 / (1 + lam ^ 2))) * v₁ ^ 2 by ring]
  have hb2 : |(1 / (1 + ψ ^ 2)) * (2 * lam / (1 + lam ^ 2) ^ 2)| ≤ 1 := by
    have ha : |1 / (1 + ψ ^ 2)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; exact h1ψ
    rw [abs_mul]
    exact (mul_le_mul ha (two_mul_div_one_add_sq_abs_le_one lam) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have ht2 : 2 * (v₁ / (1 + ψ ^ 2)) * (2 * lam * v₂ / (1 + lam ^ 2) ^ 2) ≤ v₁ ^ 2 + v₂ ^ 2 := by
    set c := (1 / (1 + ψ ^ 2)) * (2 * lam / (1 + lam ^ 2) ^ 2)
    have hcv : c * (v₁ * v₂) ≤ |v₁| * |v₂| := by
      calc c * (v₁ * v₂) ≤ |c * (v₁ * v₂)| := le_abs_self _
        _ = |c| * (|v₁| * |v₂|) := by rw [abs_mul c (v₁ * v₂), abs_mul v₁ v₂]
        _ ≤ 1 * (|v₁| * |v₂|) := mul_le_mul_of_nonneg_right hb2 (by positivity)
        _ = |v₁| * |v₂| := one_mul _
    have hsq : 2 * (|v₁| * |v₂|) ≤ v₁ ^ 2 + v₂ ^ 2 := by
      nlinarith [sq_nonneg (|v₁| - |v₂|), sq_abs v₁, sq_abs v₂]
    linarith [show 2 * (v₁ / (1 + ψ ^ 2)) * (2 * lam * v₂ / (1 + lam ^ 2) ^ 2) =
      2 * (c * (v₁ * v₂)) by dsimp [c]; ring]
  have hb3 : |Real.arctan ψ * (2 * (1 - 3 * lam ^ 2) / (1 + lam ^ 2) ^ 3)| ≤ 12 := by
    have ha : |Real.arctan ψ| ≤ 2 := by
      rw [abs_le]; have := Real.pi_lt_four
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan ψ, Real.arctan_lt_pi_div_two ψ]
    have hden3 : 0 < (1 + lam ^ 2) ^ 3 := by positivity
    have hb : |2 * (1 - 3 * lam ^ 2) / (1 + lam ^ 2) ^ 3| ≤ 6 := by
      rw [abs_div, abs_of_pos hden3, div_le_iff₀ hden3, abs_mul, abs_two]
      have hnum : |1 - 3 * lam ^ 2| ≤ 3 * (1 + lam ^ 2) := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg lam]
      have hcube : 6 * (1 + lam ^ 2) ≤ 6 * (1 + lam ^ 2) ^ 3 := by nlinarith [sq_nonneg lam]
      linarith
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have ht3 : Real.arctan ψ * (2 * (1 - 3 * lam ^ 2) * v₂ ^ 2 / (1 + lam ^ 2) ^ 3) ≤
      12 * v₂ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb3) (sq_nonneg v₂)
    linarith [show Real.arctan ψ * (2 * (1 - 3 * lam ^ 2) * v₂ ^ 2 / (1 + lam ^ 2) ^ 3) =
      (Real.arctan ψ * (2 * (1 - 3 * lam ^ 2) / (1 + lam ^ 2) ^ 3)) * v₂ ^ 2 by ring]
  have hv_pos : 0 < 18 * v₁ ^ 2 + 7 * v₂ ^ 2 := by
    by_cases hv₁ : v₁ = 0
    · have hv₂ : v₂ ≠ 0 := fun h ↦ hv (Prod.ext hv₁ h)
      rw [hv₁, zero_pow two_ne_zero, mul_zero, zero_add]
      positivity
    · positivity
  linarith

/-- Counterexample (`main.tex:176-179`) showing that local `m`-orthogonality at a single point
`lam' = 0` together with `expectedScorePsi μ ℓ ψStar lam' = 0` is insufficient for consistency
`ψ₀ = ψStar`, even for a globally strictly concave log-likelihood. -/
theorem local_orthogonality_insufficient_counterexample :
    let ℓ : ℝ → ℝ → Unit → ℝ := fun ψ lam _ ↦
      -10 * ψ ^ 2 - 10 * (lam - 1) ^ 2 + Real.arctan ψ * (lam ^ 2 / (1 + lam ^ 2))
    let μ : Measure Unit := Measure.dirac ()
    StrictConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ ∫ y, ℓ p.1 p.2 y ∂μ) ∧
    expectedScorePsi μ ℓ 0 0 = 0 ∧
    IsMOrthogonalAt μ ℓ 0 0 ∧
    (∃ ψ₀ lam₀ : ℝ, IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀) ∧
    (∀ ψ₀ lam₀ : ℝ, IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀ → ψ₀ ≠ 0) := by
  intro ℓ μ
  have hint : ∀ x₁ x₂ : ℝ, ∫ y, ℓ x₁ x₂ y ∂μ = ℓ x₁ x₂ () :=
    fun x₁ x₂ ↦ integral_dirac (fun y ↦ ℓ x₁ x₂ y) ()
  have hsc : StrictConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ ∫ y, ℓ p.1 p.2 y ∂μ) := by
    refine ⟨convex_univ, fun p₁ _ p₂ _ hp a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, hint]
    set v := p₂ - p₁
    have hv : v ≠ (0, 0) := sub_ne_zero.mpr hp.symm
    let φ : ℝ → ℝ := fun s ↦ ℓ (p₁.1 + s * v.1) (p₁.2 + s * v.2) ()
    let φ' : ℝ → ℝ := fun s ↦
      -20 * (p₁.1 + s * v.1) * v.1 - 20 * (p₁.2 + s * v.2 - 1) * v.2 +
      (v.1 / (1 + (p₁.1 + s * v.1) ^ 2)) * ((p₁.2 + s * v.2) ^ 2 / (1 + (p₁.2 + s * v.2) ^ 2)) +
      Real.arctan (p₁.1 + s * v.1) *
        (2 * (p₁.2 + s * v.2) * v.2 / (1 + (p₁.2 + s * v.2) ^ 2) ^ 2)
    have h1 : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ arctan_line_hasDerivAt p₁ v s
    have hanti : StrictAnti (deriv φ) := by
      rw [show deriv φ = φ' from funext fun s ↦ (h1 s).deriv]
      refine strictAnti_of_deriv_neg fun s ↦ ?_
      rw [(arctan_line_deriv_hasDerivAt p₁ v s).deriv]
      exact arctan_second_deriv_neg (by simpa [Prod.ext_iff] using hv)
    have hsc_φ := hanti.strictConcaveOn_univ_of_deriv
      (continuous_iff_continuousAt.mpr fun s ↦ (h1 s).continuousAt)
    have hlt := hsc_φ.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
    have hφ0 : φ 0 = ℓ p₁.1 p₁.2 () := by simp [φ]
    have hφ1 : φ 1 = ℓ p₂.1 p₂.2 () := by simp [φ, v]
    have hφb : φ b = ℓ (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) () := by
      have ha' : a = 1 - b := eq_sub_of_add_eq hab
      simp only [φ, v, Prod.fst_sub, Prod.snd_sub]
      rw [ha']; ring_nf
    have hcomb : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    rw [hcomb, hφb, hφ0, hφ1] at hlt
    simpa [smul_eq_mul] using hlt
  have hpsi_deriv : ∀ ψ lam : ℝ, HasDerivAt (fun ψ' : ℝ ↦ ℓ ψ' lam ())
      (-20 * ψ + (1 / (1 + ψ ^ 2)) * (lam ^ 2 / (1 + lam ^ 2))) ψ := fun ψ lam ↦ by
    have h1 := (((hasDerivAt_id' ψ).fun_pow 2).const_mul (-10 : ℝ)).sub_const
      (10 * (lam - 1) ^ 2)
    have h2 := (Real.hasDerivAt_arctan ψ).mul_const (lam ^ 2 / (1 + lam ^ 2))
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hlam_deriv : ∀ ψ lam : ℝ, HasDerivAt (fun lam' : ℝ ↦ ℓ ψ lam' ())
      (-20 * (lam - 1) + Real.arctan ψ * (2 * lam / (1 + lam ^ 2) ^ 2)) lam := fun ψ lam ↦ by
    have h1 := (hasDerivAt_const lam (-10 * ψ ^ 2)).fun_sub
      ((((hasDerivAt_id' lam).sub_const 1).fun_pow 2).const_mul (10 : ℝ))
    have hq := ((hasDerivAt_id' lam).fun_pow 2).fun_div
      ((hasDerivAt_const lam (1 : ℝ)).fun_add ((hasDerivAt_id' lam).fun_pow 2)) (by positivity)
    exact (h1.fun_add (hq.const_mul (Real.arctan ψ))).congr_deriv (by field_simp; ring)
  have hpsi_val : ∀ ψ lam : ℝ, expectedScorePsi μ ℓ ψ lam =
      (-20 * ψ + (1 / (1 + ψ ^ 2)) * (lam ^ 2 / (1 + lam ^ 2))) • (1 : ℝ →L[ℝ] ℝ) :=
    fun ψ lam ↦ by
      rw [expectedScorePsi_def, integral_dirac (fun y ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam y) ψ) ()]
      exact fderiv_eq_smul_one (hpsi_deriv ψ lam)
  have hlam_val : ∀ ψ lam : ℝ, expectedScoreLambda μ ℓ ψ lam =
      (-20 * (lam - 1) + Real.arctan ψ * (2 * lam / (1 + lam ^ 2) ^ 2)) • (1 : ℝ →L[ℝ] ℝ) :=
    fun ψ lam ↦ by
      rw [expectedScoreLambda_def,
        integral_dirac (fun y ↦ fderiv ℝ (fun lam' ↦ ℓ ψ lam' y) lam) ()]
      exact fderiv_eq_smul_one (hlam_deriv ψ lam)
  have hscore00 : expectedScorePsi μ ℓ 0 0 = 0 := by rw [hpsi_val]; ext1; simp
  have horth00 : IsMOrthogonalAt μ ℓ 0 0 := by
    rw [isMOrthogonalAt_iff, expectedCrossDeriv_def, integral_dirac]
    have hfd : ∀ lam' : ℝ, fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' ()) 0 =
        (lam' ^ 2 / (1 + lam' ^ 2)) • (1 : ℝ →L[ℝ] ℝ) := fun lam' ↦ by
      simpa using fderiv_eq_smul_one (hpsi_deriv 0 lam')
    have hq : HasDerivAt (fun lam' : ℝ ↦ lam' ^ 2 / (1 + lam' ^ 2)) 0 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).fun_div
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_pow 2))
        (by positivity)
      simpa using h
    have hderiv0 : HasDerivAt (fun lam' : ℝ ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' ()) 0) 0 0 := by
      simp_rw [hfd]
      simpa using hq.smul_const (1 : ℝ →L[ℝ] ℝ)
    simpa using hderiv0.hasFDerivAt.fderiv
  have hex : ∃ ψ₀ lam₀ : ℝ, IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀ := by
    let F : ℝ × ℝ → ℝ := fun p ↦ ℓ p.1 p.2 ()
    have hF_cont : Continuous F := by dsimp [F, ℓ]; fun_prop (disch := intro p; positivity)
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := isCompact_closedBall ((0 : ℝ), (1 : ℝ)) 1 |>.exists_isMaxOn
      ⟨(0, 1), Metric.mem_closedBall_self zero_le_one⟩ hF_cont.continuousOn
    have hp₀_ball : p₀ ∈ Metric.ball ((0 : ℝ), (1 : ℝ)) 1 := by
      by_contra hnot
      rw [Metric.mem_closedBall] at hp₀_mem
      rw [Metric.mem_ball, not_lt] at hnot
      have hdist : max |p₀.1 - 0| |p₀.2 - 1| = 1 := by
        simpa [Prod.dist_eq, Real.dist_eq] using le_antisymm hp₀_mem hnot
      have hnorm : 1 ≤ p₀.1 ^ 2 + (p₀.2 - 1) ^ 2 := by
        rcases max_eq_iff.mp hdist with ⟨h1, _⟩ | ⟨h2, _⟩
        · simp only [sub_zero] at h1; nlinarith [sq_abs p₀.1, sq_nonneg (p₀.2 - 1)]
        · nlinarith [sq_abs (p₀.2 - 1), sq_nonneg p₀.1]
      have harc : Real.arctan p₀.1 ≤ 2 := by
        have := Real.pi_lt_four; linarith [Real.arctan_lt_pi_div_two p₀.1]
      have hfrac_nn : 0 ≤ p₀.2 ^ 2 / (1 + p₀.2 ^ 2) := by positivity
      have hfrac_le : p₀.2 ^ 2 / (1 + p₀.2 ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [sq_nonneg p₀.2]
      have hprod : Real.arctan p₀.1 * (p₀.2 ^ 2 / (1 + p₀.2 ^ 2)) ≤ 2 :=
        (mul_le_mul_of_nonneg_right harc hfrac_nn).trans (by linarith)
      have hF01 : F (0, 1) = 0 := by simp [F, ℓ]
      have hmax01 : F (0, 1) ≤ F p₀ := hp₀_max (Metric.mem_closedBall_self zero_le_one)
      have hF_eq : F p₀ = -10 * (p₀.1 ^ 2 + (p₀.2 - 1) ^ 2) +
          Real.arctan p₀.1 * (p₀.2 ^ 2 / (1 + p₀.2 ^ 2)) := by dsimp [F, ℓ]; ring
      linarith
    have hloc : IsLocalMax F p₀ := hp₀_max.isLocalMax (Metric.closedBall_mem_nhds_of_mem hp₀_ball)
    have hL₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ := hasFDerivAt_fst
    have hL₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := hasFDerivAt_snd
    have hfd_p₀ : HasFDerivAt F
        (((-20 * p₀.1 + (1 / (1 + p₀.1 ^ 2)) * (p₀.2 ^ 2 / (1 + p₀.2 ^ 2))) •
            (1 : ℝ →L[ℝ] ℝ)).coprod
          ((-20 * (p₀.2 - 1) + Real.arctan p₀.1 * (2 * p₀.2 / (1 + p₀.2 ^ 2) ^ 2)) •
            (1 : ℝ →L[ℝ] ℝ))) p₀ := by
      have hA :=
        (((hasDerivAt_id' p₀.1).fun_pow 2).const_mul (-10 : ℝ)).comp_hasFDerivAt p₀ hL₁
      have hB :=
        ((((hasDerivAt_id' p₀.2).sub_const 1).fun_pow 2).const_mul (10 : ℝ)).comp_hasFDerivAt
          p₀ hL₂
      have hArc := (Real.hasDerivAt_arctan p₀.1).comp_hasFDerivAt p₀ hL₁
      have hq : HasDerivAt (fun lam' : ℝ ↦ lam' ^ 2 / (1 + lam' ^ 2))
          (2 * p₀.2 / (1 + p₀.2 ^ 2) ^ 2) p₀.2 := by
        have h := ((hasDerivAt_id' p₀.2).fun_pow 2).fun_div
          ((hasDerivAt_const p₀.2 (1 : ℝ)).fun_add ((hasDerivAt_id' p₀.2).fun_pow 2))
          (by positivity)
        exact h.congr_deriv (by field_simp; ring)
      have hFrac := hq.comp_hasFDerivAt p₀ hL₂
      refine ((hA.fun_sub hB).fun_add (hArc.fun_mul hFrac)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp
      ring
    have hzero := hloc.hasFDerivAt_eq_zero hfd_p₀
    refine ⟨p₀.1, p₀.2, ?_⟩
    rw [isScoreLimit_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
    · rw [hpsi_val]
      have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L.comp (.inl ℝ ℝ ℝ)) hzero
      simpa [ContinuousLinearMap.coprod_comp_inl] using h
    · rw [hlam_val]
      have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L.comp (.inr ℝ ℝ ℝ)) hzero
      simpa [ContinuousLinearMap.coprod_comp_inr] using h
  have hne : ∀ ψ₀ lam₀ : ℝ, IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀ → ψ₀ ≠ 0 := by
    intro ψ₀ lam₀ hlim h0
    rw [isScoreLimit_iff] at hlim
    rcases hlim with ⟨_, _, hpsi, hlam⟩
    rw [h0, hpsi_val] at hpsi
    have hv : lam₀ ^ 2 / (1 + lam₀ ^ 2) = 0 := by
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hpsi
    have hlam0 : lam₀ = 0 := by
      have hden : (1 + lam₀ ^ 2 : ℝ) ≠ 0 := by positivity
      simpa [hden] using hv
    rw [h0, hlam0, hlam_val] at hlam
    have hv2 : (20 : ℝ) = 0 := by
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hlam
    norm_num at hv2
  exact ⟨hsc, hscore00, horth00, hex, hne⟩

/-- Second-nuisance extension of general consistency (`propConsistency`): with a second nuisance
parameter `ν ∈ 𝒩` satisfying `ψStar ⊥_m 𝒩` and `ψStar ⊥_m Λ`, consistency `ψ₀ = ψStar` is
equivalent to uniform vanishing of the `ψ`-score over `(lam, nu) ∈ Λ ×ˢ 𝒩`. -/
theorem propConsistency_second_nuisance {μ : Measure 𝒴} {ℓ₃ : E → F → G → 𝒴 → ℝ}
    {Ψ : Set E} {Λ : Set F} {𝒩 : Set G} {ψ₀ ψStar : E} {lam₀ : F} {nu₀ : G}
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ (Λ ×ˢ 𝒩))
      (fun p : E × F × G ↦ ∫ y, ℓ₃ p.1 p.2.1 p.2.2 y ∂μ))
    (hlim : IsScoreLimit μ (fun ψ (p : F × G) y ↦ ℓ₃ ψ p.1 p.2 y) Ψ (Λ ×ˢ 𝒩) ψ₀ (lam₀, nu₀))
    (hψStar : ψStar ∈ Ψ)
    (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hlam₀ : lam₀ ∈ Λ)
    (h𝒩_open : IsOpen 𝒩) (h𝒩_conv : Convex ℝ 𝒩) (hnu₀ : nu₀ ∈ 𝒩)
    (hderiv₀ : HasFDerivAt (fun ψ' ↦ ∫ y, ℓ₃ ψ' lam₀ nu₀ y ∂μ)
      (expectedScorePsi μ (fun ψ (p : F × G) y ↦ ℓ₃ ψ p.1 p.2 y) ψ₀ (lam₀, nu₀)) ψ₀)
    (hderivStar : HasFDerivAt (fun ψ' ↦ ∫ y, ℓ₃ ψ' lam₀ nu₀ y ∂μ)
      (expectedScorePsi μ (fun ψ (p : F × G) y ↦ ℓ₃ ψ p.1 p.2 y) ψStar (lam₀, nu₀)) ψStar)
    (hderiv_lam : ∀ lam ∈ Λ, HasFDerivAt
      (fun lam' ↦ expectedScorePsi μ (fun ψ lam'' y ↦ ℓ₃ ψ lam'' nu₀ y) ψStar lam')
      (expectedCrossDeriv μ (fun ψ lam'' y ↦ ℓ₃ ψ lam'' nu₀ y) ψStar lam) lam)
    (hderiv_nu : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩, HasFDerivAt
      (fun nu' ↦ expectedScorePsi μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu')
      (expectedCrossDeriv μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu) nu)
    (horth_lam : IsLocalMOrthogonalPsi μ (fun ψ lam y ↦ ℓ₃ ψ lam nu₀ y) ψStar Λ)
    (horth_nu : ∀ lam ∈ Λ, IsLocalMOrthogonalPsi μ (fun ψ nu y ↦ ℓ₃ ψ lam nu y) ψStar 𝒩) :
    ψ₀ = ψStar ↔ ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      expectedScorePsi μ (fun ψ (p : F × G) y ↦ ℓ₃ ψ p.1 p.2 y) ψStar (lam, nu) = 0 := by
  have hpart1 := propConsistency_part1 hstrict hlim hψStar hderiv₀ hderivStar
  have hconst_lam := (propConsistency_part2_const_iff_orthog hΛ_open hΛ_conv hlam₀
    hderiv_lam).mpr horth_lam
  have hconst_nu : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      expectedScorePsi μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu =
      expectedScorePsi μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu₀ := fun lam hlam ↦
    (propConsistency_part2_const_iff_orthog h𝒩_open h𝒩_conv hnu₀ (hderiv_nu lam hlam)).mpr
      (horth_nu lam hlam)
  rw [hpart1]
  constructor
  · intro h0 lam hlam nu hnu
    have h1 := hconst_nu lam hlam nu hnu
    have h2 := hconst_lam lam hlam
    simp only [expectedScorePsi_def] at h0 h1 h2 ⊢
    exact h1.trans (h2.trans h0)
  · intro hAll
    exact hAll lam₀ hlam₀ nu₀ hnu₀

/-- Second-nuisance orthogonality characterization (`propConsistency`, `main.tex:172-174`,
`222`): under openness and convexity of `Λ` and `𝒩`, differentiation under expectation, and
unbiasedness at `(lam₀, nu₀)`, uniform vanishing of the `ψ`-score over `(lam, nu) ∈ Λ ×ˢ 𝒩` holds
if and only if `ψStar ⊥_m Λ` at `nu₀` and `ψStar ⊥_m 𝒩` for every `lam ∈ Λ`. -/
theorem propConsistency_second_nuisance_orthog_iff {μ : Measure 𝒴} {ℓ₃ : E → F → G → 𝒴 → ℝ}
    {Λ : Set F} {𝒩 : Set G} {ψStar : E} {lam₀ : F} {nu₀ : G}
    (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hlam₀ : lam₀ ∈ Λ)
    (h𝒩_open : IsOpen 𝒩) (h𝒩_conv : Convex ℝ 𝒩) (hnu₀ : nu₀ ∈ 𝒩)
    (hderiv_lam : ∀ lam ∈ Λ, HasFDerivAt
      (fun lam' ↦ expectedScorePsi μ (fun ψ lam'' y ↦ ℓ₃ ψ lam'' nu₀ y) ψStar lam')
      (expectedCrossDeriv μ (fun ψ lam'' y ↦ ℓ₃ ψ lam'' nu₀ y) ψStar lam) lam)
    (hderiv_nu : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩, HasFDerivAt
      (fun nu' ↦ expectedScorePsi μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu')
      (expectedCrossDeriv μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu) nu)
    (hunbiased : expectedScorePsi μ (fun ψ (p : F × G) y ↦ ℓ₃ ψ p.1 p.2 y) ψStar (lam₀, nu₀) = 0) :
    (∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      expectedScorePsi μ (fun ψ (p : F × G) y ↦ ℓ₃ ψ p.1 p.2 y) ψStar (lam, nu) = 0) ↔
      IsLocalMOrthogonalPsi μ (fun ψ lam y ↦ ℓ₃ ψ lam nu₀ y) ψStar Λ ∧
        ∀ lam ∈ Λ, IsLocalMOrthogonalPsi μ (fun ψ nu y ↦ ℓ₃ ψ lam nu y) ψStar 𝒩 := by
  have hunbiased' : expectedScorePsi μ (fun ψ lam'' y ↦ ℓ₃ ψ lam'' nu₀ y) ψStar lam₀ = 0 := by
    simpa only [expectedScorePsi_def] using hunbiased
  have hlam_iff := propConsistency_part2_of_unbiased hΛ_open hΛ_conv hlam₀ hderiv_lam hunbiased'
  constructor
  · intro hAll
    refine ⟨hlam_iff.mp fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · simpa only [expectedScorePsi_def] using hAll lam hlam nu₀ hnu₀
    · have h0 : expectedScorePsi μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu₀ = 0 := by
        simpa only [expectedScorePsi_def] using hAll lam hlam nu₀ hnu₀
      refine (propConsistency_part2_of_unbiased h𝒩_open h𝒩_conv hnu₀ (hderiv_nu lam hlam)
        h0).mp fun nu hnu ↦ ?_
      simpa only [expectedScorePsi_def] using hAll lam hlam nu hnu
  · rintro ⟨horth_lam, horth_nu⟩ lam hlam nu hnu
    have hlam0 : expectedScorePsi μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu₀ = 0 := by
      have h := hlam_iff.mpr horth_lam lam hlam
      simpa only [expectedScorePsi_def] using h
    have hres := (propConsistency_part2_of_unbiased h𝒩_open h𝒩_conv hnu₀ (hderiv_nu lam hlam)
      hlam0).mpr (horth_nu lam hlam) nu hnu
    simpa only [expectedScorePsi_def] using hres

end PropConsistency

end

end Papers.arxiv_2402_05708
