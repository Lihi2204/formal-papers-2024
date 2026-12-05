module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_19587.Spaces

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Probability.LogSobolev.BakryEmery
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Marginal Likelihood, Strong Log-Concavity, Optimizers, and Collective Potential

Marginal likelihood `k(θ)`, Prékopa–Leindler strong log-concavity, unique optimizers
(`marginalMaximizer`, `jointMinimizer`, `rescaledJointMinimizer`), and the rescaled `N`-particle
collective potential `tIplaPhi` for Tim Johnston, Nikolaos Makras, and Sotirios Sabanis,
*Taming the Interacting Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.marginalLikelihood`,
  `Papers.arxiv_2403_19587.marginalLikelihood_pos`,
  `Papers.arxiv_2403_19587.strongConvexOn_neg_log_marginalLikelihood`.
* `Papers.arxiv_2403_19587.marginalMaximizer`,
  `Papers.arxiv_2403_19587.isMaxOn_marginalMaximizer`,
  `Papers.arxiv_2403_19587.eq_marginalMaximizer_of_isMaxOn`.
* `Papers.arxiv_2403_19587.jointMinimizer`,
  `Papers.arxiv_2403_19587.isMinOn_jointMinimizer`,
  `Papers.arxiv_2403_19587.eq_jointMinimizer_of_isMinOn`,
  `Papers.arxiv_2403_19587.gradient_jointMinimizer_eq_zero`,
  `Papers.arxiv_2403_19587.rescaledJointMinimizer`.
* `Papers.arxiv_2403_19587.tIplaPhi`, `Papers.arxiv_2403_19587.contDiff_tIplaPhi`,
  `Papers.arxiv_2403_19587.gradient_tIplaPhi`,
  `Papers.arxiv_2403_19587.strongConvexOn_tIplaPhi`,
  `Papers.arxiv_2403_19587.isMinOn_tIplaPhi_rescaledJointMinimizer`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 1.1 & 2.1 (lines 124–143): `marginalLikelihood`.
  * Section 3 & Proposition 2 (`\label{Prop2}`, line 248):
    `strongConvexOn_neg_log_marginalLikelihood`, `marginalMaximizer`, `jointMinimizer`.
  * Section 3.2 & `\label{Proof3}` (line 1146): `rescaledJointMinimizer`, `tIplaPhi`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace

namespace Papers.arxiv_2403_19587

section MarginalLikelihoodAndOptimizers

variable {dθ dx : ℕ}

/-- Marginal likelihood `k(θ) = ∫ exp (-U (θ, x)) dx` over the latent Euclidean space. -/
def marginalLikelihood (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin dx), Real.exp (-U (tIplaPair θ x))

/-- Definitional formula for `marginalLikelihood`. -/
theorem marginalLikelihood_def (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    marginalLikelihood U θ = ∫ x : EuclideanSpace ℝ (Fin dx), Real.exp (-U (tIplaPair θ x)) := rfl

private lemma continuous_of_strongConvexOn_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : E → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) : Continuous U := by
  have hconv := strongConvexOn_iff_convex.mp hU
  have heq : U = fun x : E ↦ (U x - μ / 2 * ‖x‖ ^ 2) + μ / 2 * ‖x‖ ^ 2 := by ext x; ring
  rw [heq]
  exact (continuousOn_univ.mp (hconv.continuousOn isOpen_univ)).add
    (continuous_const.mul (continuous_norm.pow 2))

/-- Fix `θ` and restrict a `μ`-strongly convex potential `U` to the latent `x`-slice. -/
theorem strongConvexOn_tIplaPair_right {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (θ : EuclideanSpace ℝ (Fin dθ)) :
    StrongConvexOn Set.univ μ (fun x : EuclideanSpace ℝ (Fin dx) ↦ U (tIplaPair θ x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpair : tIplaPair θ (a • x + b • y) = a • tIplaPair θ x + b • tIplaPair θ y := by
    rw [show θ = a • θ + b • θ from by rw [← add_smul, hab, one_smul], tIplaPair_add,
      tIplaPair_smul, tIplaPair_smul]; simp [← add_smul, hab]
  have hnorm : ‖tIplaPair θ x - tIplaPair θ y‖ = ‖x - y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← tIplaPair_sub, sub_self, norm_sq_tIplaPair, norm_zero, zero_pow two_ne_zero, zero_add])
  simpa only [← hpair, hnorm] using hU.2 (mem_univ (tIplaPair θ x)) (mem_univ (tIplaPair θ y))
    ha hb hab

/-- Integrability of `x ↦ Real.exp (-U (tIplaPair θ x))` under global strong convexity of `U`. -/
theorem integrable_exp_neg_tIplaPair {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin dx) ↦ Real.exp (-U (tIplaPair θ x))) volume :=
  MeasureTheory.Measure.integrable_exp_neg_of_strongConvexOn
    (strongConvexOn_tIplaPair_right hU θ) hμ

/-- Positivity of `marginalLikelihood U θ` when `U` is `μ`-strongly convex with `0 < μ`. -/
theorem marginalLikelihood_pos {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    0 < marginalLikelihood U θ := by
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin dx))) ≠ 0 := by
    by_cases hdx : dx = 0
    · subst hdx; rw [_root_.volume_euclideanSpace_eq_dirac]; exact NeZero.ne _
    · have : Nonempty (Fin dx) := ⟨⟨0, Nat.pos_of_ne_zero hdx⟩⟩
      intro h0; exact IsOpen.measure_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin dx)))
        isOpen_univ Set.univ_nonempty (by simp [h0])
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin dx))) := ⟨hne⟩
  exact integral_exp_pos (integrable_exp_neg_tIplaPair hU hμ θ)

/-- Strong convexity of `-Real.log (marginalLikelihood U ·)` under `StrongConvexOn Set.univ μ U`
(`0 < μ`), proved via Prékopa–Leindler marginalization. -/
theorem strongConvexOn_neg_log_marginalLikelihood
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    StrongConvexOn Set.univ μ (fun θ ↦ -Real.log (marginalLikelihood U θ)) := by
  let W : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ := fun v ↦ U v - (μ / 2) * ‖v‖ ^ 2
  have hW_conv := strongConvexOn_iff_convex.mp hU
  let φ : EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dx) → ℝ :=
    fun p ↦ W (tIplaPair p.1 p.2) + (μ / 2) * ‖p.2‖ ^ 2
  have hφ_eq (θ : EuclideanSpace ℝ (Fin dθ)) (x : EuclideanSpace ℝ (Fin dx)) :
      φ (θ, x) = U (tIplaPair θ x) - (μ / 2) * ‖θ‖ ^ 2 := by
    dsimp only [φ, W]; rw [norm_sq_tIplaPair]; ring
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ConvexOn.add ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
      simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, tIplaPair_add,
        tIplaPair_smul] using hW_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩ ?_
    have hsq := ((convexOn_norm (E := EuclideanSpace ℝ (Fin dx)) convex_univ).pow
      (fun (_ : EuclideanSpace ℝ (Fin dx)) _ ↦ norm_nonneg _) 2).smul (by positivity : 0 ≤ μ / 2)
    exact ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
      simpa using hsq.2 (mem_univ p.2) (mem_univ q.2) ha hb hab⟩
  have hφ_cont : Continuous φ := by
    rw [show φ = fun p ↦ U (tIplaPair p.1 p.2) - (μ / 2) * ‖p.1‖ ^ 2 from
      funext fun p ↦ hφ_eq p.1 p.2]
    exact ((continuous_of_strongConvexOn_univ hU).comp continuous_tIplaPair_prod).sub
      (continuous_const.mul (continuous_fst.norm.pow 2))
  let F : EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dx) → ENNReal :=
    fun p ↦ ENNReal.ofReal (Real.exp (-φ p))
  have hmarg_lc : TauCeti.LogConcave (fun θ ↦ ∫⁻ x, F (θ, x) ∂volume) :=
    (TauCeti.logConcave_ofReal_exp_iff.mpr hφ_conv.neg).lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin dx)) h0 h1)
      (Real.continuous_exp.comp hφ_cont.neg).measurable.ennreal_ofReal
  let g : EuclideanSpace ℝ (Fin dθ) → ℝ := fun θ ↦ ∫ x, Real.exp (-φ (θ, x)) ∂volume
  have hg_int (θ : EuclideanSpace ℝ (Fin dθ)) :
      Integrable (fun x : EuclideanSpace ℝ (Fin dx) ↦ Real.exp (-φ (θ, x))) volume := by
    rw [show (fun x ↦ Real.exp (-φ (θ, x))) =
        fun x ↦ Real.exp ((μ / 2) * ‖θ‖ ^ 2) * Real.exp (-U (tIplaPair θ x)) from
      funext fun x ↦ by rw [hφ_eq, ← Real.exp_add]; congr 1; ring]
    exact (integrable_exp_neg_tIplaPair hU hμ θ).const_mul _
  have hmarg_eq (θ : EuclideanSpace ℝ (Fin dθ)) :
      marginalLikelihood U θ = Real.exp (-(μ / 2) * ‖θ‖ ^ 2) * g θ := by
    rw [marginalLikelihood_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [hφ_eq, ← Real.exp_add]; congr 1; ring)
  have hg_pos (θ : EuclideanSpace ℝ (Fin dθ)) : 0 < g θ := by
    have hm := marginalLikelihood_pos hU hμ θ; rw [hmarg_eq θ] at hm
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hm
  have hlog_conc : ConcaveOn ℝ Set.univ (fun θ ↦ Real.log (g θ)) := by
    refine TauCeti.logConcave_ofReal_exp_iff.mp ?_
    rw [show (fun θ ↦ ENNReal.ofReal (Real.exp (Real.log (g θ)))) =
        fun θ ↦ ∫⁻ x, F (θ, x) ∂volume from funext fun θ ↦ by
      rw [Real.exp_log (hg_pos θ)]
      exact ofReal_integral_eq_lintegral_ofReal (hg_int θ) (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hmarg_lc
  rw [strongConvexOn_iff_convex, show (fun θ : EuclideanSpace ℝ (Fin dθ) ↦
      -Real.log (marginalLikelihood U θ) - μ / 2 * ‖θ‖ ^ 2) = fun θ ↦ -Real.log (g θ) from
    funext fun θ ↦ by
      rw [hmarg_eq θ, Real.log_mul (Real.exp_pos _).ne' (hg_pos θ).ne', Real.log_exp]; ring]
  exact hlog_conc.neg

/-- Unique global maximizer `θ^*` of `marginalLikelihood U` when `U` is `μ`-strongly convex for
some `μ > 0`, defaulting to `0` otherwise. -/
def marginalMaximizer (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    EuclideanSpace ℝ (Fin dθ) := by
  classical
  exact if h : (∃ μ > 0, StrongConvexOn Set.univ μ U) ∧
      ∃ θ, IsMinOn (fun η ↦ -Real.log (marginalLikelihood U η)) Set.univ θ
    then h.2.choose else 0

/-- If `U` is not globally strongly convex with positive modulus, `marginalMaximizer U = 0`. -/
theorem marginalMaximizer_eq_zero_of_not {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    (h : ¬ ∃ μ > 0, StrongConvexOn Set.univ μ U) : marginalMaximizer U = 0 := by
  classical
  rw [marginalMaximizer, dite_eq_right_iff]; intro ⟨hex, _⟩; exact absurd hex h

/-- `marginalMaximizer U` minimizes `-Real.log (marginalLikelihood U ·)` when `U` is `μ`-strongly
convex with `0 < μ`. -/
theorem isMinOn_neg_log_marginalLikelihood_marginalMaximizer
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    IsMinOn (fun θ ↦ -Real.log (marginalLikelihood U θ)) Set.univ (marginalMaximizer U) := by
  classical
  have hex : (∃ μ' > 0, StrongConvexOn Set.univ μ' U) ∧
      ∃ θ, IsMinOn (fun η ↦ -Real.log (marginalLikelihood U η)) Set.univ θ :=
    ⟨⟨μ, hμ, hU⟩, (existsUnique_isMinOn_of_strongConvexOn hμ
      (strongConvexOn_neg_log_marginalLikelihood hU hμ)).exists⟩
  rw [marginalMaximizer, dite_eq_left hex]; exact hex.2.choose_spec

/-- `marginalMaximizer U` globally maximizes `marginalLikelihood U` when `U` is `μ`-strongly
convex with `0 < μ`. -/
theorem isMaxOn_marginalMaximizer {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    IsMaxOn (marginalLikelihood U) Set.univ (marginalMaximizer U) := by
  intro θ _
  have hmin := isMinOn_neg_log_marginalLikelihood_marginalMaximizer hU hμ (mem_univ θ)
  change -Real.log (marginalLikelihood U (marginalMaximizer U)) ≤
    -Real.log (marginalLikelihood U θ) at hmin
  exact (Real.log_le_log_iff (marginalLikelihood_pos hU hμ θ)
    (marginalLikelihood_pos hU hμ (marginalMaximizer U))).mp (by linarith)

/-- Uniqueness of the global maximizer of `marginalLikelihood U` under strong convexity. -/
theorem eq_marginalMaximizer_of_isMaxOn {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) {θ : EuclideanSpace ℝ (Fin dθ)}
    (hmax : IsMaxOn (marginalLikelihood U) Set.univ θ) : θ = marginalMaximizer U := by
  have hmin1 : IsMinOn (fun η ↦ -Real.log (marginalLikelihood U η)) Set.univ θ := fun η _ ↦ by
    have hlog := (Real.log_le_log_iff (marginalLikelihood_pos hU hμ η)
      (marginalLikelihood_pos hU hμ θ)).mpr (hmax (mem_univ η))
    change -Real.log (marginalLikelihood U θ) ≤ -Real.log (marginalLikelihood U η); linarith
  have hmin2 := isMinOn_neg_log_marginalLikelihood_marginalMaximizer hU hμ
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hμ (strongConvexOn_neg_log_marginalLikelihood hU hμ)
  exact (huniq θ hmin1).trans (huniq (marginalMaximizer U) hmin2).symm

/-- Unique global minimizer `v^*` of `U` when `U` is `μ`-strongly convex for some `μ > 0`,
defaulting to `0` otherwise. -/
def jointMinimizer (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) := by
  classical
  exact if h : (∃ μ > 0, StrongConvexOn Set.univ μ U) ∧ ∃ v, IsMinOn U Set.univ v
    then h.2.choose else 0

/-- If `U` is not globally strongly convex with positive modulus, `jointMinimizer U = 0`. -/
theorem jointMinimizer_eq_zero_of_not {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    (h : ¬ ∃ μ > 0, StrongConvexOn Set.univ μ U) : jointMinimizer U = 0 := by
  classical
  rw [jointMinimizer, dite_eq_right_iff]; intro ⟨hex, _⟩; exact absurd hex h

/-- `jointMinimizer U` is a global minimizer of `U` when `U` is `μ`-strongly convex (`0 < μ`). -/
theorem isMinOn_jointMinimizer {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    IsMinOn U Set.univ (jointMinimizer U) := by
  classical
  have hex : (∃ μ' > 0, StrongConvexOn Set.univ μ' U) ∧ ∃ v, IsMinOn U Set.univ v :=
    ⟨⟨μ, hμ, hU⟩, (existsUnique_isMinOn_of_strongConvexOn hμ hU).exists⟩
  rw [jointMinimizer, dite_eq_left hex]; exact hex.2.choose_spec

/-- Uniqueness of the global minimizer of `U` under strong convexity. -/
theorem eq_jointMinimizer_of_isMinOn {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ)
    {v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)} (hmin : IsMinOn U Set.univ v) :
    v = jointMinimizer U := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hU
  exact (huniq v hmin).trans (huniq (jointMinimizer U) (isMinOn_jointMinimizer hU hμ)).symm

/-- The gradient of a differentiable `μ`-strongly convex potential `U` vanishes at
`jointMinimizer U`. -/
theorem gradient_jointMinimizer_eq_zero {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) (hd : Differentiable ℝ U) :
    gradient U (jointMinimizer U) = 0 := by
  have hloc : IsLocalMin U (jointMinimizer U) :=
    Filter.Eventually.of_forall fun v ↦ isMinOn_jointMinimizer hU hμ (mem_univ v)
  have hfd : fderiv ℝ U (jointMinimizer U) = 0 :=
    hloc.hasFDerivAt_eq_zero (hd (jointMinimizer U)).hasFDerivAt
  rw [gradient, hfd, map_zero]

/-- Rescaled joint minimizer `z^*` replicating the `x`-component of `jointMinimizer U` across
`N` particles. -/
def rescaledJointMinimizer (N : ℕ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) :=
  tIplaRescale N
    (tIplaState (tIplaPairTheta (jointMinimizer U)) (fun _ ↦ tIplaPairX (jointMinimizer U)))

/-- Definitional formula for `rescaledJointMinimizer`. -/
theorem rescaledJointMinimizer_def (N : ℕ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    rescaledJointMinimizer N U = tIplaRescale N (tIplaState (tIplaPairTheta (jointMinimizer U))
      (fun _ ↦ tIplaPairX (jointMinimizer U))) := rfl

/-- Parameter component of `rescaledJointMinimizer N U`. -/
@[simp, grind =] theorem tIplaStateTheta_rescaledJointMinimizer (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    tIplaStateTheta (rescaledJointMinimizer N U) = tIplaPairTheta (jointMinimizer U) := by
  simp [rescaledJointMinimizer_def]

/-- Particle `i` component of `rescaledJointMinimizer N U`. -/
@[simp, grind =] theorem tIplaStateParticle_rescaledJointMinimizer (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) (i : Fin N) :
    tIplaStateParticle (rescaledJointMinimizer N U) i =
      (Real.sqrt N)⁻¹ • tIplaPairX (jointMinimizer U) := by simp [rescaledJointMinimizer_def]

/-- Unrescaling `rescaledJointMinimizer N U` yields `jointMinimizer U` at every particle pair when
`0 < N`. -/
theorem tIplaStatePair_tIplaUnrescale_rescaledJointMinimizer {N : ℕ} (hN : 0 < N)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) (i : Fin N) :
    tIplaStatePair (tIplaUnrescale N (rescaledJointMinimizer N U)) i = jointMinimizer U := by
  rw [rescaledJointMinimizer_def, tIplaUnrescale_tIplaRescale hN, tIplaStatePair_tIplaState,
    tIplaPair_tIplaPairTheta_tIplaPairX]

end MarginalLikelihoodAndOptimizers

/-! ### Collective `N`-particle rescaled potential -/

section CollectivePotential

variable {dθ dx N : ℕ}

/-- Collective `N`-particle potential `Φ_N(z) = ∑ i, U (θ, √N z^i)` on the rescaled state space
`EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))`. -/
def tIplaPhi (N : ℕ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) : ℝ :=
  ∑ i : Fin N, U (tIplaStatePair (tIplaUnrescale N z) i)

/-- Definitional formula for `tIplaPhi`. -/
theorem tIplaPhi_def (N : ℕ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaPhi N U z = ∑ i : Fin N, U (tIplaStatePair (tIplaUnrescale N z) i) := rfl

/-- Regularity preservation for `tIplaPhi`: `ContDiff ℝ n U → ContDiff ℝ n (tIplaPhi N U)`. -/
theorem contDiff_tIplaPhi {n : WithTop ℕ∞} {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    (hU : ContDiff ℝ n U) : ContDiff ℝ n (tIplaPhi (N := N) U) := by
  rw [show tIplaPhi (N := N) U = fun z ↦
      ∑ i : Fin N, U ((tIplaStatePairCLM dθ dx N i).comp (tIplaUnrescale N) z) from rfl]
  exact ContDiff.sum fun i _ ↦
    hU.comp ((tIplaStatePairCLM dθ dx N i).comp (tIplaUnrescale N)).contDiff

/-- Exact gradient of the collective potential `tIplaPhi N U` when `U` is differentiable. -/
theorem gradient_tIplaPhi {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : Differentiable ℝ U)
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    gradient (tIplaPhi N U) z = tIplaState
      (∑ i : Fin N, tIplaPairTheta (gradient U (tIplaStatePair (tIplaUnrescale N z) i)))
      (fun i ↦ Real.sqrt N •
        tIplaPairX (gradient U (tIplaStatePair (tIplaUnrescale N z) i))) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (tIplaPhi N U)
      (∑ i : Fin N, (fderiv ℝ U (tIplaStatePair (tIplaUnrescale N z) i)).comp
        ((tIplaStatePairCLM dθ dx N i).comp (tIplaUnrescale N))) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact (hU (tIplaStatePair (tIplaUnrescale N z) i)).hasFDerivAt.comp z
      ((tIplaStatePairCLM dθ dx N i).comp (tIplaUnrescale N)).hasFDerivAt
  refine hsum.congr_fderiv ?_; ext h
  have hfderiv (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
      fderiv ℝ U v = InnerProductSpace.toDual ℝ _ (gradient U v) :=
    (hasGradientAt_iff_hasFDerivAt.mp (hU v).hasGradientAt).fderiv
  simp only [sum_apply, ContinuousLinearMap.comp_apply, hfderiv,
    InnerProductSpace.toDual_apply_apply, tIplaStatePairCLM_apply]
  change ∑ i : Fin N, ⟪gradient U (tIplaStatePair (tIplaUnrescale N z) i),
      tIplaStatePair (tIplaUnrescale N h) i⟫_ℝ = _
  simp_rw [inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaStatePair,
    tIplaPairX_tIplaStatePair, tIplaStateTheta_tIplaUnrescale, tIplaStateParticle_tIplaUnrescale,
    Finset.sum_add_distrib, ← sum_inner, real_inner_smul_right, ← real_inner_smul_left]
  rw [inner_tIplaState_eq, tIplaStateTheta_tIplaState]
  congr 1

private lemma sum_norm_sq_tIplaStatePair_tIplaUnrescale (N : ℕ)
    (w : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    ∑ i : Fin N, ‖tIplaStatePair (tIplaUnrescale N w) i‖ ^ 2 = (N : ℝ) * ‖w‖ ^ 2 := by
  have hpt (i : Fin N) : ‖tIplaStatePair (tIplaUnrescale N w) i‖ ^ 2 =
      ‖tIplaStateTheta w‖ ^ 2 + (N : ℝ) * ‖tIplaStateParticle w i‖ ^ 2 := by
    rw [tIplaStatePair_def, norm_sq_tIplaPair, tIplaStateTheta_tIplaUnrescale,
      tIplaStateParticle_tIplaUnrescale, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, norm_sq_tIplaState_eq]; ring

/-- If `U` is `μ`-strongly convex, then `tIplaPhi N U` is `(N * μ)`-strongly convex on `univ`. -/
theorem strongConvexOn_tIplaPhi {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) :
    StrongConvexOn Set.univ ((N : ℝ) * μ) (tIplaPhi (N := N) U) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let L (i : Fin N) := (tIplaStatePairCLM dθ dx N i).comp (tIplaUnrescale N)
  have hterm (i : Fin N) : U (L i (a • z₁ + b • z₂)) ≤
      a * U (L i z₁) + b * U (L i z₂) - a * b * (μ / 2) * ‖L i (z₁ - z₂)‖ ^ 2 := by
    have h0 := hU.2 (mem_univ (L i z₁)) (mem_univ (L i z₂)) ha hb hab
    simp only [smul_eq_mul, mul_assoc] at h0 ⊢
    simpa only [map_add, map_smul, map_sub] using h0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    L, ContinuousLinearMap.comp_apply, tIplaStatePairCLM_apply,
    sum_norm_sq_tIplaStatePair_tIplaUnrescale] at hsum
  refine hsum.trans_eq ?_; simp only [tIplaPhi_def]; ring

/-- When `0 < N` and `0 < μ`, `rescaledJointMinimizer N U` minimizes `tIplaPhi N U`. -/
theorem isMinOn_tIplaPhi_rescaledJointMinimizer {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    {μ : ℝ} (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    IsMinOn (tIplaPhi N U) Set.univ (rescaledJointMinimizer N U) := by
  intro z _
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [tIplaStatePair_tIplaUnrescale_rescaledJointMinimizer hN]
  exact isMinOn_jointMinimizer hU hμ (mem_univ _)

end CollectivePotential

end Papers.arxiv_2403_19587

end
end
