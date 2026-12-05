module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v1), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.WeakStarEpigraph
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2408_02701.Defs

import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Fenchel–Rockafellar Appendix Duality and Extremality for HFPD-OT

Formalizes the infinite-dimensional convex-duality framework, Rockafellar integral functional
conjugacy, three-multiplier Lagrangian duality, scalar normalization-multiplier elimination, and
normal-cone extremality conditions from the strong-duality derivation of Hierarchical Fully
Probabilistic Design for Optimal Transport (`arXiv:2408.02701v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02701.isCompact_univ_probabilityMeasure_prod`,
  `Papers.arxiv_2408_02701.compactSpace_probabilityMeasure_prod`,
  `Papers.arxiv_2408_02701.hierarchicalRieszMarkovEquiv`,
  `Papers.arxiv_2408_02701.hierarchicalRieszMarkovEquiv_symm_ofMeasure`: weak-$*$ compactness of
  `ProbabilityMeasure (ΩX × ΩY)` and the hierarchical Riesz–Markov–Kakutani isometric equivalence
  `StrongDual ℝ C(ProbabilityMeasure (ΩX × ΩY), ℝ) ≃ₗᵢ[ℝ]
  RadonSignedMeasure (ProbabilityMeasure (ΩX × ΩY))`.
* `Papers.arxiv_2408_02701.weakDualAdjointCLM`,
  `Papers.arxiv_2408_02701.fenchel_rockafellar_weakDual_max_eq_iInf`: general repaired
  Fenchel–Rockafellar strong duality theorem on topologically paired dual spaces
  `(WeakDual ℝ U, U)` and `(WeakDual ℝ Y, Y)`.
* `Papers.arxiv_2408_02701.momentOperator`, `Papers.arxiv_2408_02701.momentAdjoint`,
  `Papers.arxiv_2408_02701.momentAdjointCLM`, `Papers.arxiv_2408_02701.dualMomentOperatorCLM`,
  `Papers.arxiv_2408_02701.integral_momentAdjoint`: three-component moment-and-mass operator and
  its continuous-function adjoint.
* `Papers.arxiv_2408_02701.boxConstraintIndicator`,
  `Papers.arxiv_2408_02701.coneConstraintIndicator`,
  `Papers.arxiv_2408_02701.fenchelConjugate_boxConstraintIndicator`,
  `Papers.arxiv_2408_02701.fenchelConjugate_coneConstraintIndicator`: indicator functionals of
  `[0, η] × [0, ζ] × {1}` and `(-∞, η] × (-∞, ζ] × {1}` and their Legendre–Fenchel conjugates.
* `Papers.arxiv_2408_02701.gibbsPointwiseIntegrand`,
  `Papers.arxiv_2408_02701.fenchelConjugate_gibbsPointwiseIntegrand`,
  `Papers.arxiv_2408_02701.integralGibbsFunctional`,
  `Papers.arxiv_2408_02701.continuous_integralGibbsFunctional`,
  `Papers.arxiv_2408_02701.three_multiplier_strong_duality`,
  `Papers.arxiv_2408_02701.three_multiplier_strong_duality_nonneg`: pointwise Gibbs integrand
  conjugacy, uniform-norm continuity of the integral functional, and three-multiplier strong
  duality.
* `Papers.arxiv_2408_02701.threeMultiplierSlice`,
  `Papers.arxiv_2408_02701.isGreatest_three_multiplier_slice`,
  `Papers.arxiv_2408_02701.threeMultiplierSlice_at_log_inv_paperNormalizer`: exact maximization
  in `λ₃` and reconciliation between `repairedDualObjective` and `paperDualObjective`.
* `Papers.arxiv_2408_02701.box2DIndicator`, `Papers.arxiv_2408_02701.normalConeBox`,
  `Papers.arxiv_2408_02701.subdifferential_box2DIndicator_eq_normalConeBox`,
  `Papers.arxiv_2408_02701.subdifferential_integralGibbsFunctional_eq_singleton`: normal-cone
  subdifferential characterization, complementary slackness, and Gibbs subgradient uniqueness.

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v1`, lines 1170–1328):
* Lines 1173–1180 (weak-$*$ compactness and hierarchical Riesz–Markov–Kakutani duality):
  `isCompact_univ_probabilityMeasure_prod`, `compactSpace_probabilityMeasure_prod`,
  `radonSignedMeasure_duality_pairing`, `hierarchicalRieszMarkovEquiv`,
  `hierarchicalRieszMarkovEquiv_symm_ofMeasure`.
* `\label{theo:fenchel_rockaff}`, `\label{eq:strong_duality_theorem}` (lines 1205–1212):
  `weakDualAdjointCLM`, `fenchel_rockafellar_weakDual_max_eq_iInf`.
* `\label{eq:linear_map}`, `\label{eq:unconstrained_primal}`
  (lines 1182–1259): `momentOperator`, `momentAdjoint`, `integral_momentAdjoint`,
  `momentAdjointCLM`, `dualMomentOperatorCLM`, `boxConstraintIndicator`,
  `coneConstraintIndicator`, `fenchelConjugate_boxConstraintIndicator`,
  `fenchelConjugate_coneConstraintIndicator`.
* `\label{LF_Integral}`, `\label{dual_final}` (lines 1261–1301): `gibbsPointwiseIntegrand`,
  `convexOn_gibbsPointwiseIntegrand`, `fenchelConjugate_gibbsPointwiseIntegrand`,
  `integralGibbsFunctional`, `convexOn_integralGibbsFunctional`,
  `continuous_integralGibbsFunctional`, `biconjugate_integralGibbsFunctional`,
  `three_multiplier_strong_duality`, `three_multiplier_strong_duality_nonneg`,
  `threeMultiplierSlice`, `isGreatest_three_multiplier_slice`,
  `threeMultiplierSlice_at_log_inv_paperNormalizer`.
* `\label{diff_two}` (lines 1303–1327): `subdifferential_integralGibbsFunctional_eq_singleton`,
  `box2DIndicator`, `normalConeBox`, `subdifferential_box2DIndicator_eq_normalConeBox`,
  `neg_mem_normalConeBox_add_nonneg`, `neg_mem_normalConeBox_coord_nonneg`,
  `mem_normalConeBox_complementary_slackness`.

## Formalization Notes

* In `\label{theo:fenchel_rockaff}` and `\label{eq:strong_duality_theorem}`, continuity of `f*` at
  `O*(y*)` guarantees attainment of `\max_{x ∈ E}` on the left-hand side equal to the infimum
  `⨅ y*` on the right-hand side (`fenchel_rockafellar_weakDual_max_eq_iInf`), whereas `\min_{y*}`
  need not be attained without symmetric dual qualification.
* For `g₀ = 1_{[0, η]} + 1_{[0, ζ]} + 1_{{1}}` (`0 ≤ η`, `0 ≤ ζ`), the exact Fenchel conjugate on
  `ℝ³` is `max(λ₁ η, 0) + max(λ₂ ζ, 0) + λ₃` (`fenchelConjugate_boxConstraintIndicator`),
  agreeing with `λ₁ η + λ₂ ζ + λ₃` on `0 ≤ λ₁, 0 ≤ λ₂` while `coneConstraintIndicator` gives `⊤`
  outside `0 ≤ λ₁, 0 ≤ λ₂`; when `0 ≤ r₁, 0 ≤ r₂`, restricting `\label{dual_final}` to
  `0 ≤ λ₁, 0 ≤ λ₂` preserves the dual supremum (`three_multiplier_strong_duality_nonneg`).
* Substituting `λ₃^o = log I_val` into `\label{dual_final}` contributes `-exp(-λ₃^o) * I_val = -1`
  and yields `log(I_val⁻¹) - 1 - λ₁ η - λ₂ ζ = repairedDualObjective = paperDualObjective - 1`
  (`isGreatest_three_multiplier_slice`, `threeMultiplierSlice_at_log_inv_paperNormalizer`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Weak-star compactness and hierarchical Riesz–Markov–Kakutani duality -/

section HierarchicalRieszMarkov

/-- Weak-$*$ compactness of `Set.univ : Set (ProbabilityMeasure (ΩX × ΩY))` on compact Hausdorff
Borel product spaces. -/
theorem isCompact_univ_probabilityMeasure_prod {ΩX ΩY : Type*}
    [TopologicalSpace ΩX] [CompactSpace ΩX] [T2Space ΩX] [MeasurableSpace ΩX]
    [TopologicalSpace ΩY] [CompactSpace ΩY] [T2Space ΩY] [MeasurableSpace ΩY]
    [BorelSpace (ΩX × ΩY)] :
    IsCompact (Set.univ : Set (ProbabilityMeasure (ΩX × ΩY))) :=
  Dynamics.isCompact_probabilityMeasure_univ

/-- Weak-$*$ `CompactSpace` structure on `ProbabilityMeasure (ΩX × ΩY)` for compact Hausdorff
spaces `ΩX` and `ΩY` with Borel product measurable structure. -/
theorem compactSpace_probabilityMeasure_prod {ΩX ΩY : Type*}
    [TopologicalSpace ΩX] [CompactSpace ΩX] [T2Space ΩX] [MeasurableSpace ΩX]
    [TopologicalSpace ΩY] [CompactSpace ΩY] [T2Space ΩY] [MeasurableSpace ΩY]
    [BorelSpace (ΩX × ΩY)] :
    CompactSpace (ProbabilityMeasure (ΩX × ΩY)) :=
  isCompact_univ_iff.mp isCompact_univ_probabilityMeasure_prod

local instance instCompactSpaceProbabilityMeasureProd {ΩX ΩY : Type*}
    [TopologicalSpace ΩX] [CompactSpace ΩX] [T2Space ΩX] [MeasurableSpace ΩX]
    [TopologicalSpace ΩY] [CompactSpace ΩY] [T2Space ΩY] [MeasurableSpace ΩY]
    [BorelSpace (ΩX × ΩY)] : CompactSpace (ProbabilityMeasure (ΩX × ΩY)) :=
  compactSpace_probabilityMeasure_prod

/-- Canonical Riesz–Markov–Kakutani duality pairing identity `<f, S> = ∫ f dS` for any finite
measure `S` on a compact metric Borel space `K`. -/
theorem radonSignedMeasure_duality_pairing {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (S : Measure K) [IsFiniteMeasure S] (f : C(K, ℝ)) :
    (RadonSignedMeasure.ofMeasure S).toContinuousMapDual f = ∫ π, f π ∂S ∧
      (signedRieszMarkovEquiv (K := K)).symm (RadonSignedMeasure.ofMeasure S) f = ∫ π, f π ∂S :=
  ⟨RadonSignedMeasure.toContinuousMapDual_ofMeasure S f,
    signedRieszMarkovEquiv_symm_ofMeasure S f⟩

/-- Hierarchical Riesz–Markov–Kakutani linear isometric equivalence identifying the continuous
dual of `C(ProbabilityMeasure (ΩX × ΩY), ℝ)` with
`RadonSignedMeasure (ProbabilityMeasure (ΩX × ΩY))` on compact metric Borel spaces `ΩX` and
`ΩY`. -/
def hierarchicalRieszMarkovEquiv (ΩX ΩY : Type*)
    [MetricSpace ΩX] [CompactSpace ΩX] [MeasurableSpace ΩX] [BorelSpace ΩX]
    [MetricSpace ΩY] [CompactSpace ΩY] [MeasurableSpace ΩY] [BorelSpace ΩY] :
    StrongDual ℝ C(ProbabilityMeasure (ΩX × ΩY), ℝ) ≃ₗᵢ[ℝ]
      RadonSignedMeasure (ProbabilityMeasure (ΩX × ΩY)) := by
  let _ : MetricSpace (ProbabilityMeasure (ΩX × ΩY)) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ΩX × ΩY))
  exact signedRieszMarkovEquiv (K := ProbabilityMeasure (ΩX × ΩY))

/-- Canonical hierarchical duality pairing `<f, S> = ∫ f(π) dS(π)` on
`ProbabilityMeasure (ΩX × ΩY)` for any finite hyperprior `S`. -/
@[simp]
theorem hierarchicalRieszMarkovEquiv_symm_ofMeasure {ΩX ΩY : Type*}
    [MetricSpace ΩX] [CompactSpace ΩX] [MeasurableSpace ΩX] [BorelSpace ΩX]
    [MetricSpace ΩY] [CompactSpace ΩY] [MeasurableSpace ΩY] [BorelSpace ΩY]
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S]
    (f : C(ProbabilityMeasure (ΩX × ΩY), ℝ)) :
    (hierarchicalRieszMarkovEquiv ΩX ΩY).symm (RadonSignedMeasure.ofMeasure S) f =
      ∫ π, f π ∂S := by
  let _ : MetricSpace (ProbabilityMeasure (ΩX × ΩY)) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ΩX × ΩY))
  exact signedRieszMarkovEquiv_symm_ofMeasure S f

end HierarchicalRieszMarkov

/-! ### 2. Repaired Fenchel–Rockafellar strong duality on paired spaces -/

section RepairedFenchelRockafellar

/-- Weak-$*$ continuous transpose `O : WeakDual ℝ U →L[ℝ] WeakDual ℝ Y` of a continuous linear
operator `Ostar : Y →L[ℝ] U`, satisfying `(weakDualAdjointCLM Ostar x) y = x (Ostar y)`. -/
def weakDualAdjointCLM {Y U : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] (Ostar : Y →L[ℝ] U) :
    WeakDual ℝ U →L[ℝ] WeakDual ℝ Y where
  toFun x := StrongDual.toWeakDual (x.toStrongDual.comp Ostar)
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  cont := WeakDual.continuous_of_continuous_eval fun y ↦ WeakDual.eval_continuous (Ostar y)

theorem weakDualAdjointCLM_def {Y U : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] (Ostar : Y →L[ℝ] U) :
    (weakDualAdjointCLM Ostar : WeakDual ℝ U → WeakDual ℝ Y) =
      fun x ↦ StrongDual.toWeakDual (x.toStrongDual.comp Ostar) := by rfl

@[simp]
theorem weakDualAdjointCLM_apply {Y U : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] (Ostar : Y →L[ℝ] U)
    (x : WeakDual ℝ U) (y : Y) :
    weakDualAdjointCLM Ostar x y = x (Ostar y) := by rfl

/-- Repaired Fenchel–Rockafellar duality theorem on topologically paired dual spaces
`(WeakDual ℝ U, U)` and `(WeakDual ℝ Y, Y)`: if `f : WeakDual ℝ U → EReal` and
`g : WeakDual ℝ Y → EReal` are proper, weak-$*$ lower semicontinuous, and convex, and there exists
`y₀ : Y` in the effective domain of `g*` such that `f*` is finite and continuous at `Ostar y₀`,
then `x ↦ -f (-x) - g (O x)` attains its maximum over `WeakDual ℝ U` and that maximum equals
`⨅ y : Y, (f* (Ostar y) + g* y)`. -/
theorem fenchel_rockafellar_weakDual_max_eq_iInf {Y U : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [ContinuousSMul ℝ U]
    (Ostar : Y →L[ℝ] U) {f : WeakDual ℝ U → EReal} {g : WeakDual ℝ Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_conv : Convex ℝ {p : WeakDual ℝ U × ℝ | f p.1 ≤ p.2})
    (hg_conv : Convex ℝ {q : WeakDual ℝ Y × ℝ | g q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hqual : ∃ y₀ : Y, TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ Y) g y₀ ≠ ⊤ ∧
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ U) f (Ostar y₀) ≠ ⊤ ∧
      ContinuousAt (TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ U) f) (Ostar y₀)) :
    IsGreatest
      (Set.range fun x : WeakDual ℝ U ↦ -f (-x) - g (weakDualAdjointCLM Ostar x))
      (⨅ y : Y, (TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ U) f (Ostar y) +
        TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ Y) g y)) := by
  set fstar := TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ U) f
  set gstar := TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ Y) g
  have hf_biconj :
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ U).flip fstar = f :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_weakDual_eq hf_conv hf_lsc hf_prop.ne_bot
  have hg_biconj :
      TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ Y).flip gstar = g :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_weakDual_eq hg_conv hg_lsc hg_prop.ne_bot
  obtain ⟨xf₀, hxf₀⟩ := hf_prop.exists_ne_top
  obtain ⟨xg₀, hxg₀⟩ := hg_prop.exists_ne_top
  have hfstar_bot : ∀ u, fstar u ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hxf₀
  have hgstar_bot : ∀ y, gstar y ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hxg₀
  have hfstar_conv : Convex ℝ {q : U × ℝ | fstar q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_fenchelConjugate _ f
  have hgstar_conv : Convex ℝ {p : Y × ℝ | gstar p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate _ g
  have hadj (y : Y) (x : WeakDual ℝ U) :
      (TauCeti.weakDualPairing ℝ Y).flip y (weakDualAdjointCLM Ostar x) =
        (TauCeti.weakDualPairing ℝ U).flip (Ostar y) x := by
    rw [TauCeti.weakDualPairing_flip_apply, TauCeti.weakDualPairing_flip_apply,
      weakDualAdjointCLM_apply]
  have hweak : ∀ x : WeakDual ℝ U, -f (-x) - g (weakDualAdjointCLM Ostar x) ≤
      ⨅ y : Y, (fstar (Ostar y) + gstar y) := fun x ↦ by
    rcases eq_or_ne (f (-x)) ⊤ with hfx | hfx
    · rw [hfx]; simp [EReal.bot_sub]
    rcases eq_or_ne (g (weakDualAdjointCLM Ostar x)) ⊤ with hgx | hgx
    · rw [hgx, EReal.sub_top]; exact bot_le
    have hfx' : TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ U).flip fstar (-x) ≠ ⊤ := by
      rwa [hf_biconj]
    have hgx' : TauCeti.fenchelConjugate (TauCeti.weakDualPairing ℝ Y).flip gstar
        (weakDualAdjointCLM Ostar x) ≠ ⊤ := by rwa [hg_biconj]
    have hw := TauCeti.weak_fenchel_duality_le_iInf
      (TauCeti.weakDualPairing ℝ Y).flip (TauCeti.weakDualPairing ℝ U).flip
      Ostar.toLinearMap (weakDualAdjointCLM Ostar).toLinearMap hadj hgstar_bot hfstar_bot
      hgx' hfx'
    rw [hf_biconj, hg_biconj] at hw
    have hcomm : (⨅ y : Y, (gstar y + fstar (Ostar y))) = ⨅ y : Y, (fstar (Ostar y) + gstar y) :=
      iInf_congr fun y ↦ add_comm _ _
    have hsub : -g (weakDualAdjointCLM Ostar x) - f (-x) =
        -f (-x) - g (weakDualAdjointCLM Ostar x) := by
      rw [← EReal.coe_toReal hfx (hf_prop.ne_bot (-x)),
        ← EReal.coe_toReal hgx (hg_prop.ne_bot _)]
      norm_cast; ring
    change -g (weakDualAdjointCLM Ostar x) - f (-x) ≤ ⨅ y : Y, (gstar y + fstar (Ostar y)) at hw
    rwa [hcomm, hsub] at hw
  rcases eq_or_ne (⨅ y : Y, (fstar (Ostar y) + gstar y)) ⊥ with hbot | hnbot
  · refine ⟨⟨0, ?_⟩, ?_⟩
    · exact le_antisymm (hbot ▸ hweak 0) (hbot ▸ bot_le)
    · rintro _ ⟨x, rfl⟩; exact hweak x
  · obtain ⟨y₀, hy₀g, hy₀f, hcont⟩ := hqual
    set r₀ := (fstar (Ostar y₀)).toReal
    have hr₀ : fstar (Ostar y₀) = (r₀ : EReal) :=
      (EReal.coe_toReal hy₀f (hfstar_bot (Ostar y₀))).symm
    have hev : ∀ᶠ u in 𝓝 (Ostar y₀), fstar u ≤ ((r₀ + 1 : ℝ) : EReal) := by
      have hlt : fstar (Ostar y₀) < ((r₀ + 1 : ℝ) : EReal) := by
        rw [hr₀, EReal.coe_lt_coe_iff]; linarith
      exact (hcont.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hu ↦ hu.le
    have hnbot' : (⨅ y : Y, (gstar y + fstar (Ostar y))) ≠ ⊥ := by
      rwa [show (⨅ y : Y, (gstar y + fstar (Ostar y))) =
        ⨅ y : Y, (fstar (Ostar y) + gstar y) from iInf_congr fun y ↦ add_comm _ _]
    obtain ⟨_, ⟨ψ, hψg, hψf, hgap⟩, -⟩ := TauCeti.fenchel_rockafellar_duality Ostar
      hgstar_conv hfstar_conv hgstar_bot hfstar_bot ⟨y₀, hy₀g, hy₀f, r₀ + 1, hev⟩ hnbot'
    let x₀ : WeakDual ℝ U := StrongDual.toWeakDual ψ
    have hx₀_f : TauCeti.fenchelConjugate (topDualPairing ℝ U).flip fstar (-ψ) = f (-x₀) := by
      have h1 : StrongDual.toWeakDual (-ψ) = -x₀ := map_neg StrongDual.toWeakDual ψ
      rw [← TauCeti.fenchelConjugate_weakDualPairing_flip_toWeakDual, h1, hf_biconj]
    have hx₀_g : TauCeti.fenchelConjugate (topDualPairing ℝ Y).flip gstar (ψ.comp Ostar) =
        g (weakDualAdjointCLM Ostar x₀) := by
      have h2 : StrongDual.toWeakDual (ψ.comp Ostar) = weakDualAdjointCLM Ostar x₀ :=
        DFunLike.ext _ _ fun _ ↦ rfl
      rw [← TauCeti.fenchelConjugate_weakDualPairing_flip_toWeakDual, h2, hg_biconj]
    rw [hx₀_f] at hgap hψf
    rw [hx₀_g] at hgap hψg
    have hsub : -g (weakDualAdjointCLM Ostar x₀) - f (-x₀) =
        -f (-x₀) - g (weakDualAdjointCLM Ostar x₀) := by
      rw [← EReal.coe_toReal hψf (hf_prop.ne_bot (-x₀)),
        ← EReal.coe_toReal hψg (hg_prop.ne_bot _)]
      norm_cast; ring
    have hcomm : (⨅ y : Y, (gstar y + fstar (Ostar y))) = ⨅ y : Y, (fstar (Ostar y) + gstar y) :=
      iInf_congr fun y ↦ add_comm _ _
    refine ⟨⟨x₀, by dsimp only; rw [← hsub, ← hgap, hcomm]⟩, ?_⟩
    rintro _ ⟨x, rfl⟩; exact hweak x

end RepairedFenchelRockafellar

/-! ### 3. Linear moment operator, constraint indicators, and Legendre–Fenchel conjugates -/

section MomentAndIndicators

/-- Three-component primal moment-and-mass map
`(∫ r₁ dS, ∫ r₂ dS, S.real Set.univ) : Fin 3 → ℝ` on a measurable space `Θ`. -/
def momentOperator {Θ : Type*} [MeasurableSpace Θ] (r₁ r₂ : Θ → ℝ) (S : Measure Θ) : Fin 3 → ℝ :=
  ![∫ π, r₁ π ∂S, ∫ π, r₂ π ∂S, S.real Set.univ]

theorem momentOperator_def {Θ : Type*} [MeasurableSpace Θ] (r₁ r₂ : Θ → ℝ) (S : Measure Θ) :
    momentOperator r₁ r₂ S = ![∫ π, r₁ π ∂S, ∫ π, r₂ π ∂S, S.real Set.univ] := by rfl

/-- Adjoint linear combination `λ₁ r₁(π) + λ₂ r₂(π) + λ₃` of the two KL moment functions and the
constant normalization constraint. -/
def momentAdjoint {Θ : Type*} (r₁ r₂ : Θ → ℝ) (lam : Fin 3 → ℝ) (π : Θ) : ℝ :=
  lam 0 * r₁ π + lam 1 * r₂ π + lam 2

theorem momentAdjoint_def {Θ : Type*} (r₁ r₂ : Θ → ℝ) (lam : Fin 3 → ℝ) (π : Θ) :
    momentAdjoint r₁ r₂ lam π = lam 0 * r₁ π + lam 1 * r₂ π + lam 2 := by rfl

@[simp]
theorem momentAdjoint_neg {Θ : Type*} (r₁ r₂ : Θ → ℝ) (lam : Fin 3 → ℝ) (π : Θ) :
    momentAdjoint r₁ r₂ (-lam) π = -(momentAdjoint r₁ r₂ lam π) := by
  simp only [momentAdjoint_def, Pi.neg_apply]; ring

/-- Adjointness identity `<S, O*(λ)> = <O(S), λ>` for integrable moment functions `r₁, r₂` under a
finite measure `S`. -/
theorem integral_momentAdjoint {Θ : Type*} [MeasurableSpace Θ] {r₁ r₂ : Θ → ℝ} {S : Measure Θ}
    [IsFiniteMeasure S] (hr₁ : Integrable r₁ S) (hr₂ : Integrable r₂ S) (lam : Fin 3 → ℝ) :
    (∫ π, momentAdjoint r₁ r₂ lam π ∂S) =
      lam 0 * (∫ π, r₁ π ∂S) + lam 1 * (∫ π, r₂ π ∂S) + lam 2 * S.real Set.univ := by
  have h1 : Integrable (fun π ↦ lam 0 * r₁ π) S := hr₁.const_mul (lam 0)
  have h2 : Integrable (fun π ↦ lam 1 * r₂ π) S := hr₂.const_mul (lam 1)
  have h12 : Integrable (fun π ↦ lam 0 * r₁ π + lam 1 * r₂ π) S := h1.add h2
  have h3 : Integrable (fun _ : Θ ↦ lam 2) S := integrable_const (lam 2)
  simp only [momentAdjoint_def]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, mul_comm (S.real Set.univ) (lam 2)]

/-- Dot-product form of the moment adjointness identity:
`∫ momentAdjoint r₁ r₂ lam ∂S = lam ⬝ᵥ momentOperator r₁ r₂ S`. -/
theorem integral_momentAdjoint_eq_dotProduct {Θ : Type*} [MeasurableSpace Θ] {r₁ r₂ : Θ → ℝ}
    {S : Measure Θ} [IsFiniteMeasure S] (hr₁ : Integrable r₁ S) (hr₂ : Integrable r₂ S)
    (lam : Fin 3 → ℝ) :
    (∫ π, momentAdjoint r₁ r₂ lam π ∂S) = lam ⬝ᵥ momentOperator r₁ r₂ S := by
  rw [integral_momentAdjoint hr₁ hr₂ lam]
  simp [momentOperator_def, dotProduct, Fin.sum_univ_three]

/-- Continuous linear adjoint map `(Fin 3 → ℝ) →L[ℝ] C(K, ℝ)` sending `lam` to the continuous
function `π ↦ lam 0 * r₁ π + lam 1 * r₂ π + lam 2`. -/
def momentAdjointCLM {K : Type*} [TopologicalSpace K] [CompactSpace K] (r₁ r₂ : C(K, ℝ)) :
    (Fin 3 → ℝ) →L[ℝ] C(K, ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).smulRight r₁ +
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).smulRight r₂ +
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).smulRight (1 : C(K, ℝ))

theorem momentAdjointCLM_def {K : Type*} [TopologicalSpace K] [CompactSpace K] (r₁ r₂ : C(K, ℝ)) :
    momentAdjointCLM r₁ r₂ =
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).smulRight r₁ +
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).smulRight r₂ +
        (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).smulRight (1 : C(K, ℝ)) := by rfl

@[simp]
theorem momentAdjointCLM_apply_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (r₁ r₂ : C(K, ℝ)) (lam : Fin 3 → ℝ) (π : K) :
    momentAdjointCLM r₁ r₂ lam π = momentAdjoint r₁ r₂ lam π := by
  simp [momentAdjointCLM_def, momentAdjoint_def]

/-- Continuous linear moment evaluation map `StrongDual ℝ C(K, ℝ) →L[ℝ] (Fin 3 → ℝ)` sending a
dual functional `ψ` to `![ψ r₁, ψ r₂, ψ 1]`. -/
def dualMomentOperatorCLM {K : Type*} [TopologicalSpace K] [CompactSpace K] (r₁ r₂ : C(K, ℝ)) :
    StrongDual ℝ C(K, ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.cases (ContinuousLinearMap.apply ℝ ℝ r₁)
      (Fin.cases (ContinuousLinearMap.apply ℝ ℝ r₂)
        (Fin.cases (ContinuousLinearMap.apply ℝ ℝ (1 : C(K, ℝ))) Fin.rec0)) i

theorem dualMomentOperatorCLM_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (r₁ r₂ : C(K, ℝ)) (ψ : StrongDual ℝ C(K, ℝ)) :
    dualMomentOperatorCLM r₁ r₂ ψ = ![ψ r₁, ψ r₂, ψ (1 : C(K, ℝ))] := by
  ext i; fin_cases i <;> rfl

/-- Exact duality pairing identity `ψ (momentAdjointCLM r₁ r₂ lam) = lam ⬝ᵥ O(ψ)` on
`StrongDual ℝ C(K, ℝ)`. -/
theorem dualMomentOperatorCLM_adjoint {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (r₁ r₂ : C(K, ℝ)) (ψ : StrongDual ℝ C(K, ℝ)) (lam : Fin 3 → ℝ) :
    ψ (momentAdjointCLM r₁ r₂ lam) = lam ⬝ᵥ dualMomentOperatorCLM r₁ r₂ ψ := by
  simp [momentAdjointCLM_def, dualMomentOperatorCLM_def, dotProduct, Fin.sum_univ_three]

/-- Extended-real box indicator `1_{[0, η]}(z₀) + 1_{[0, ζ]}(z₁) + 1_{{1}}(z₂)` on `Fin 3 → ℝ`. -/
def boxConstraintIndicator (η ζ : ℝ) (z : Fin 3 → ℝ) : EReal :=
  if z 0 ∈ Set.Icc 0 η ∧ z 1 ∈ Set.Icc 0 ζ ∧ z 2 = 1 then 0 else ⊤

theorem boxConstraintIndicator_def (η ζ : ℝ) (z : Fin 3 → ℝ) :
    boxConstraintIndicator η ζ z =
      if z 0 ∈ Set.Icc 0 η ∧ z 1 ∈ Set.Icc 0 ζ ∧ z 2 = 1 then 0 else ⊤ := by rfl

/-- Extended-real one-sided cone indicator `1_{(-∞, η]}(z₀) + 1_{(-∞, ζ]}(z₁) + 1_{{1}}(z₂)` on
`Fin 3 → ℝ`. -/
def coneConstraintIndicator (η ζ : ℝ) (z : Fin 3 → ℝ) : EReal :=
  if z 0 ≤ η ∧ z 1 ≤ ζ ∧ z 2 = 1 then 0 else ⊤

theorem coneConstraintIndicator_def (η ζ : ℝ) (z : Fin 3 → ℝ) :
    coneConstraintIndicator η ζ z =
      if z 0 ≤ η ∧ z 1 ≤ ζ ∧ z 2 = 1 then 0 else ⊤ := by rfl

/-- Exact Legendre–Fenchel conjugate of `boxConstraintIndicator η ζ` under the standard
dot-product pairing on `Fin 3 → ℝ` when `0 ≤ η` and `0 ≤ ζ`:
`g₀*(λ) = max (λ₀ * η) 0 + max (λ₁ * ζ) 0 + λ₂`. -/
theorem fenchelConjugate_boxConstraintIndicator {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (lam : Fin 3 → ℝ) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (boxConstraintIndicator η ζ) lam =
      ((max (lam 0 * η) 0 + max (lam 1 * ζ) 0 + lam 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le _ fun z ↦ ?_
    rw [boxConstraintIndicator_def]
    split_ifs with hz
    · rcases hz with ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩, hz2⟩
      simp only [sub_zero, dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_three, hz2,
        one_mul, EReal.coe_le_coe_iff]
      have h0 : z 0 * lam 0 ≤ max (lam 0 * η) 0 := by
        rcases le_total 0 (lam 0) with hl0 | hl0
        · exact (mul_le_mul_of_nonneg_right hz0_hi hl0).trans
            (by rw [mul_comm]; exact le_max_left _ _)
        · exact (mul_nonpos_of_nonneg_of_nonpos hz0_lo hl0).trans (le_max_right _ _)
      have h1 : z 1 * lam 1 ≤ max (lam 1 * ζ) 0 := by
        rcases le_total 0 (lam 1) with hl1 | hl1
        · exact (mul_le_mul_of_nonneg_right hz1_hi hl1).trans
            (by rw [mul_comm]; exact le_max_left _ _)
        · exact (mul_nonpos_of_nonneg_of_nonpos hz1_lo hl1).trans (le_max_right _ _)
      linarith
    · rw [EReal.sub_top]; exact bot_le
  · let z_opt : Fin 3 → ℝ := ![if 0 ≤ lam 0 then η else 0, if 0 ≤ lam 1 then ζ else 0, 1]
    have hz_feas : z_opt 0 ∈ Set.Icc 0 η ∧ z_opt 1 ∈ Set.Icc 0 ζ ∧ z_opt 2 = 1 := by
      refine ⟨?_, ?_, rfl⟩
      · dsimp [z_opt]; split_ifs <;> exact ⟨by positivity, by linarith⟩
      · dsimp [z_opt]; split_ifs <;> exact ⟨by positivity, by linarith⟩
    have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ℝ ℝ) (boxConstraintIndicator η ζ)
      z_opt lam
    rw [boxConstraintIndicator_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz_feas h),
      sub_zero] at hle
    refine le_trans ?_ hle
    obtain ⟨hz0, hz1, hz2⟩ : (z_opt 0 = if 0 ≤ lam 0 then η else 0) ∧
        (z_opt 1 = if 0 ≤ lam 1 then ζ else 0) ∧ z_opt 2 = 1 := ⟨rfl, rfl, rfl⟩
    simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_three, EReal.coe_le_coe_iff,
      hz0, hz1, hz2, one_mul]
    have h0 : max (lam 0 * η) 0 ≤ (if 0 ≤ lam 0 then η else 0) * lam 0 := by
      split_ifs with hl0
      · rw [mul_comm]; exact max_le le_rfl (mul_nonneg hη hl0)
      · push Not at hl0
        rw [zero_mul]; exact max_le (mul_nonpos_of_nonpos_of_nonneg hl0.le hη) le_rfl
    have h1 : max (lam 1 * ζ) 0 ≤ (if 0 ≤ lam 1 then ζ else 0) * lam 1 := by
      split_ifs with hl1
      · rw [mul_comm]; exact max_le le_rfl (mul_nonneg hζ hl1)
      · push Not at hl1
        rw [zero_mul]; exact max_le (mul_nonpos_of_nonpos_of_nonneg hl1.le hζ) le_rfl
    linarith

/-- On the nonnegative orthant `0 ≤ lam 0` and `0 ≤ lam 1` (with `0 ≤ η`, `0 ≤ ζ`), the conjugate
of `boxConstraintIndicator η ζ` simplifies to `lam 0 * η + lam 1 * ζ + lam 2`. -/
theorem fenchelConjugate_boxConstraintIndicator_of_nonneg {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    {lam : Fin 3 → ℝ} (hl0 : 0 ≤ lam 0) (hl1 : 0 ≤ lam 1) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (boxConstraintIndicator η ζ) lam =
      ((lam 0 * η + lam 1 * ζ + lam 2 : ℝ) : EReal) := by
  rw [fenchelConjugate_boxConstraintIndicator hη hζ lam,
    max_eq_left (mul_nonneg hl0 hη), max_eq_left (mul_nonneg hl1 hζ)]

/-- Exact Legendre–Fenchel conjugate of `coneConstraintIndicator η ζ` on `Fin 3 → ℝ`: finite and
equal to `lam 0 * η + lam 1 * ζ + lam 2` when `0 ≤ lam 0 ∧ 0 ≤ lam 1`, and `⊤` otherwise. -/
theorem fenchelConjugate_coneConstraintIndicator (η ζ : ℝ) (lam : Fin 3 → ℝ) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (coneConstraintIndicator η ζ) lam =
      if 0 ≤ lam 0 ∧ 0 ≤ lam 1 then ((lam 0 * η + lam 1 * ζ + lam 2 : ℝ) : EReal) else ⊤ := by
  split_ifs with hlam
  · rcases hlam with ⟨hl0, hl1⟩
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le _ fun z ↦ ?_
      rw [coneConstraintIndicator_def]
      split_ifs with hz
      · rcases hz with ⟨hz0, hz1, hz2⟩
        simp only [sub_zero, dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_three, hz2,
          one_mul, EReal.coe_le_coe_iff]
        linarith [mul_le_mul_of_nonneg_right hz0 hl0, mul_le_mul_of_nonneg_right hz1 hl1]
      · rw [EReal.sub_top]; exact bot_le
    · let z_opt : Fin 3 → ℝ := ![η, ζ, 1]
      have hz_feas : z_opt 0 ≤ η ∧ z_opt 1 ≤ ζ ∧ z_opt 2 = 1 := ⟨le_rfl, le_rfl, rfl⟩
      have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ℝ ℝ)
        (coneConstraintIndicator η ζ) z_opt lam
      rw [coneConstraintIndicator_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz_feas h),
        sub_zero] at hle
      refine le_trans ?_ hle
      obtain ⟨hz0, hz1, hz2⟩ : z_opt 0 = η ∧ z_opt 1 = ζ ∧ z_opt 2 = 1 := ⟨rfl, rfl, rfl⟩
      simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_three,
        EReal.coe_le_coe_iff, hz0, hz1, hz2, one_mul]
      linarith
  · rw [EReal.eq_top_iff_forall_lt]; intro r
    by_cases hl0 : 0 ≤ lam 0
    · have hl1 : lam 1 < 0 := lt_of_not_ge fun h1 ↦ hlam ⟨hl0, h1⟩
      let b := (r + 1 - lam 0 * η - lam 2) / lam 1
      let t := min ζ b
      let z : Fin 3 → ℝ := ![η, t, 1]
      have hz : z 0 ≤ η ∧ z 1 ≤ ζ ∧ z 2 = 1 := ⟨le_rfl, min_le_left _ _, rfl⟩
      have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ℝ ℝ)
        (coneConstraintIndicator η ζ) z lam
      rw [coneConstraintIndicator_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h), sub_zero] at hle
      refine lt_of_lt_of_le ?_ hle
      obtain ⟨hz0, hz1, hz2⟩ : z 0 = η ∧ z 1 = t ∧ z 2 = 1 := ⟨rfl, rfl, rfl⟩
      simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_three,
        EReal.coe_lt_coe_iff, hz0, hz1, hz2, one_mul]
      have ht : t * lam 1 ≥ r + 1 - lam 0 * η - lam 2 := by
        have hm := mul_le_mul_of_nonpos_right (min_le_right ζ b) hl1.le
        rwa [div_mul_cancel₀ _ hl1.ne] at hm
      linarith
    · push Not at hl0
      let b := (r + 1 - lam 1 * ζ - lam 2) / lam 0
      let t := min η b
      let z : Fin 3 → ℝ := ![t, ζ, 1]
      have hz : z 0 ≤ η ∧ z 1 ≤ ζ ∧ z 2 = 1 := ⟨min_le_left _ _, le_rfl, rfl⟩
      have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ℝ ℝ)
        (coneConstraintIndicator η ζ) z lam
      rw [coneConstraintIndicator_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h), sub_zero] at hle
      refine lt_of_lt_of_le ?_ hle
      obtain ⟨hz0, hz1, hz2⟩ : z 0 = t ∧ z 1 = ζ ∧ z 2 = 1 := ⟨rfl, rfl, rfl⟩
      simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_three,
        EReal.coe_lt_coe_iff, hz0, hz1, hz2, one_mul]
      have ht : t * lam 0 ≥ r + 1 - lam 1 * ζ - lam 2 := by
        have hm := mul_le_mul_of_nonpos_right (min_le_right η b) hl0.le
        rwa [div_mul_cancel₀ _ hl0.ne] at hm
      linarith

private lemma isProper_boxConstraintIndicator {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ) :
    TauCeti.IsProper (boxConstraintIndicator η ζ) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun z ↦ by rw [boxConstraintIndicator_def]; split_ifs <;> simp, ![0, 0, 1], ?_⟩
  have h : (0 : ℝ) ∈ Set.Icc 0 η ∧ (0 : ℝ) ∈ Set.Icc 0 ζ ∧ (1 : ℝ) = 1 :=
    ⟨⟨le_rfl, hη⟩, ⟨le_rfl, hζ⟩, rfl⟩
  simp [boxConstraintIndicator_def, h]

private lemma convex_epigraph_boxConstraintIndicator (η ζ : ℝ) :
    Convex ℝ {p : (Fin 3 → ℝ) × ℝ | boxConstraintIndicator η ζ p.1 ≤ p.2} := by
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  change boxConstraintIndicator η ζ x ≤ r at hxr
  change boxConstraintIndicator η ζ y ≤ s at hys
  change boxConstraintIndicator η ζ (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
  rw [boxConstraintIndicator_def] at hxr hys ⊢
  split_ifs at hxr with hx
  · split_ifs at hys with hy
    · have hcomb : (a • x + b • y) 0 ∈ Set.Icc 0 η ∧ (a • x + b • y) 1 ∈ Set.Icc 0 ζ ∧
          (a • x + b • y) 2 = 1 :=
        ⟨(convex_Icc 0 η) hx.1 hy.1 ha hb hab, (convex_Icc 0 ζ) hx.2.1 hy.2.1 ha hb hab,
          by simp [hx.2.2, hy.2.2, hab]⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcomb h)]
      have hr : 0 ≤ r := EReal.coe_nonneg.mp hxr
      have hs : 0 ≤ s := EReal.coe_nonneg.mp hys
      exact EReal.coe_nonneg.mpr (by positivity)
    · exact absurd (top_le_iff.mp hys) (EReal.coe_ne_top s)
  · exact absurd (top_le_iff.mp hxr) (EReal.coe_ne_top r)

private lemma lowerSemicontinuous_boxConstraintIndicator (η ζ : ℝ) :
    LowerSemicontinuous (boxConstraintIndicator η ζ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  let C : Set (Fin 3 → ℝ) := {z | z 0 ∈ Set.Icc 0 η ∧ z 1 ∈ Set.Icc 0 ζ ∧ z 2 = 1}
  have hC : IsClosed C := (isClosed_Icc.preimage (continuous_apply 0)).inter
    ((isClosed_Icc.preimage (continuous_apply 1)).inter
      (isClosed_eq (continuous_apply 2) continuous_const))
  induction y with
  | bot =>
    convert isClosed_empty; ext z; simp [boxConstraintIndicator_def]; split_ifs <;> simp
  | top =>
    convert isClosed_univ; ext z; simp
  | coe r =>
    by_cases hr : 0 ≤ r
    · convert hC; ext z; simp only [Set.mem_preimage, Set.mem_Iic, boxConstraintIndicator_def]
      split_ifs with hz
      · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_nonneg.mpr hr⟩
      · exact ⟨fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top r), fun h ↦ absurd h hz⟩
    · convert isClosed_empty; ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
        boxConstraintIndicator_def]
      split_ifs
      · exact not_le.mpr (EReal.coe_neg'.mpr (lt_of_not_ge hr))
      · simp

private lemma biconjugate_boxConstraintIndicator {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ)
      (TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (boxConstraintIndicator η ζ)) =
      boxConstraintIndicator η ζ := by
  let B₀ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ
  have hflip : B₀.flip = B₀ := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ dotProduct_comm y x
  have hb := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := B₀) (fun ℓ ↦ ?_)
    (convex_epigraph_boxConstraintIndicator η ζ)
    (lowerSemicontinuous_boxConstraintIndicator η ζ)
    (isProper_boxConstraintIndicator hη hζ).ne_bot
  · rwa [hflip] at hb
  · refine ⟨![ℓ (Pi.single 0 1), ℓ (Pi.single 1 1), ℓ (Pi.single 2 1)], fun x ↦ ?_⟩
    have hx : x = x 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
        x 1 • Pi.single (1 : Fin 3) (1 : ℝ) + x 2 • Pi.single (2 : Fin 3) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hx]
    simp [B₀, map_add, map_smul, dotProduct, Fin.sum_univ_three]

end MomentAndIndicators

/-! ### 4. Pointwise Gibbs integrand, Rockafellar integral functional, and 3-multiplier duality -/

section RockafellarIntegralAndThreeMultiplier

/-- Pointwise shifted Gibbs integrand `f(s_tilde, u) = s_tilde * exp(u - 1)`. -/
def gibbsPointwiseIntegrand (s_tilde u : ℝ) : ℝ :=
  s_tilde * Real.exp (u - 1)

theorem gibbsPointwiseIntegrand_def (s_tilde u : ℝ) :
    gibbsPointwiseIntegrand s_tilde u = s_tilde * Real.exp (u - 1) := by rfl

/-- Convexity of `u ↦ gibbsPointwiseIntegrand s_tilde u` on `ℝ` for `0 ≤ s_tilde`. -/
theorem convexOn_gibbsPointwiseIntegrand {s_tilde : ℝ} (hs : 0 ≤ s_tilde) :
    ConvexOn ℝ Set.univ (gibbsPointwiseIntegrand s_tilde) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [gibbsPointwiseIntegrand_def, smul_eq_mul]
  have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linear_combination hab
  rw [hlin]
  have hexp := convexOn_exp.2 (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) ha hb hab
  simp only [smul_eq_mul] at hexp
  calc s_tilde * Real.exp (a * (x - 1) + b * (y - 1))
      ≤ s_tilde * (a * Real.exp (x - 1) + b * Real.exp (y - 1)) :=
        mul_le_mul_of_nonneg_left hexp hs
    _ = a * (s_tilde * Real.exp (x - 1)) + b * (s_tilde * Real.exp (y - 1)) := by ring

/-- Pointwise Fenchel–Young inequality for `gibbsPointwiseIntegrand` at `0 < s_tilde` and `0 < s`,
with strict inequality whenever `u ≠ 1 + Real.log (s / s_tilde)`. -/
theorem gibbsPointwise_legendre_le {s_tilde s : ℝ} (hst : 0 < s_tilde) (hs : 0 < s) (u : ℝ) :
    u * s - gibbsPointwiseIntegrand s_tilde u ≤ s * Real.log (s / s_tilde) ∧
      (u * s - gibbsPointwiseIntegrand s_tilde u = s * Real.log (s / s_tilde) ↔
        u = 1 + Real.log (s / s_tilde)) := by
  set u₀ := 1 + Real.log (s / s_tilde)
  have hdiv : 0 < s / s_tilde := div_pos hs hst
  have hexp_eq : gibbsPointwiseIntegrand s_tilde u = s * Real.exp (u - u₀) := by
    rw [gibbsPointwiseIntegrand_def]
    have hsplit : u - 1 = (u - u₀) + Real.log (s / s_tilde) := by dsimp [u₀]; ring
    rw [hsplit, Real.exp_add, Real.exp_log hdiv]
    field_simp [hst.ne']
  have hle_exp := Real.add_one_le_exp (u - u₀)
  have hmul := mul_le_mul_of_nonneg_left hle_exp hs.le
  have hident : s * Real.log (s / s_tilde) = (u₀ - 1) * s := by dsimp [u₀]; ring
  refine ⟨by rw [hexp_eq, hident]; linarith, ⟨fun heq ↦ ?_, fun hu ↦ ?_⟩⟩
  · by_contra hne
    have hlt := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr hne)) hs
    rw [hexp_eq, hident] at heq
    linarith
  · rw [hexp_eq, hu, sub_self, Real.exp_zero, mul_one, hident]
    ring

/-- For `0 < s_tilde` and `0 < s`, the Legendre–Fenchel supremum of `gibbsPointwiseIntegrand` is
`s * log (s / s_tilde)`, uniquely attained at `u = 1 + log (s / s_tilde)`. -/
theorem iSup_gibbsPointwiseIntegrand_of_pos {s_tilde s : ℝ} (hst : 0 < s_tilde) (hs : 0 < s) :
    (⨆ u : ℝ, ((u * s - gibbsPointwiseIntegrand s_tilde u : ℝ) : EReal)) =
      ((s * Real.log (s / s_tilde) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun u ↦ EReal.coe_le_coe_iff.mpr
      (gibbsPointwise_legendre_le hst hs u).1) ?_
  let u₀ := 1 + Real.log (s / s_tilde)
  have heq := (gibbsPointwise_legendre_le hst hs u₀).2.mpr rfl
  exact heq ▸ le_iSup (fun u : ℝ ↦ ((u * s - gibbsPointwiseIntegrand s_tilde u : ℝ) : EReal)) u₀

/-- For `0 < s_tilde` and `s = 0`, the Legendre–Fenchel supremum of `gibbsPointwiseIntegrand`
equals `0`. -/
theorem iSup_gibbsPointwiseIntegrand_zero {s_tilde : ℝ} (hst : 0 < s_tilde) :
    (⨆ u : ℝ, ((u * 0 - gibbsPointwiseIntegrand s_tilde u : ℝ) : EReal)) = 0 := by
  refine le_antisymm (iSup_le fun u ↦ ?_) ?_
  · rw [mul_zero, zero_sub, gibbsPointwiseIntegrand_def]
    exact EReal.coe_nonpos.mpr (neg_nonpos.mpr (mul_nonneg hst.le (Real.exp_pos _).le))
  · refine le_of_forall_lt fun c hc ↦ ?_
    induction c with
    | bot =>
      exact (EReal.bot_lt_coe _).trans_le
        (le_iSup (fun v : ℝ ↦ ((v * 0 - gibbsPointwiseIntegrand s_tilde v : ℝ) : EReal)) 0)
    | top => exact absurd hc (not_lt.mpr le_top)
    | coe r =>
      have hr_neg : r < 0 := EReal.coe_neg'.mp hc
      let u := 1 + Real.log ((-r / 2) / s_tilde)
      have hpos : 0 < (-r / 2) / s_tilde := div_pos (by linarith) hst
      have hval : u * 0 - gibbsPointwiseIntegrand s_tilde u = r / 2 := by
        rw [mul_zero, zero_sub, gibbsPointwiseIntegrand_def, add_sub_cancel_left,
          Real.exp_log hpos, mul_div_cancel₀ _ hst.ne']
        ring
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : r < r / 2)) ?_
      exact hval ▸
        le_iSup (fun v : ℝ ↦ ((v * 0 - gibbsPointwiseIntegrand s_tilde v : ℝ) : EReal)) u

/-- For `0 < s_tilde` and `s < 0`, the Legendre–Fenchel supremum of `gibbsPointwiseIntegrand`
equals `⊤`. -/
theorem iSup_gibbsPointwiseIntegrand_of_neg {s_tilde s : ℝ} (hst : 0 < s_tilde) (hs : s < 0) :
    (⨆ u : ℝ, ((u * s - gibbsPointwiseIntegrand s_tilde u : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  let u := min 0 ((max M 0 + s_tilde + 1) / s)
  have hu_nonpos : u ≤ 0 := min_le_left _ _
  have hexp_le : gibbsPointwiseIntegrand s_tilde u ≤ s_tilde := by
    rw [gibbsPointwiseIntegrand_def]
    exact mul_le_of_le_one_right hst.le (Real.exp_le_one_iff.mpr (by linarith))
  have hus_ge : max M 0 + s_tilde + 1 ≤ u * s := by
    have hmin : u ≤ (max M 0 + s_tilde + 1) / s := min_le_right _ _
    have hm := mul_le_mul_of_nonpos_right hmin hs.le
    rwa [div_mul_cancel₀ _ hs.ne] at hm
  have hM_lt : M < u * s - gibbsPointwiseIntegrand s_tilde u := by
    linarith [le_max_left M 0]
  exact (EReal.coe_lt_coe_iff.mpr hM_lt).trans_le
    (le_iSup (fun v : ℝ ↦ ((v * s - gibbsPointwiseIntegrand s_tilde v : ℝ) : EReal)) u)

/-- Complete Fenchel conjugate of `u ↦ gibbsPointwiseIntegrand s_tilde u` on `ℝ` for `0 < s_tilde`
across all `s : ℝ`. -/
theorem fenchelConjugate_gibbsPointwiseIntegrand {s_tilde : ℝ} (hst : 0 < s_tilde) (s : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun u : ℝ ↦ (gibbsPointwiseIntegrand s_tilde u : EReal)) s =
      if 0 < s then ((s * Real.log (s / s_tilde) : ℝ) : EReal)
      else if s = 0 then 0 else ⊤ := by
  rw [TauCeti.fenchelConjugate_apply]
  have heq : (⨆ u : ℝ, ((LinearMap.mul ℝ ℝ u s : EReal) -
      (gibbsPointwiseIntegrand s_tilde u : EReal))) =
      ⨆ u : ℝ, ((u * s - gibbsPointwiseIntegrand s_tilde u : ℝ) : EReal) :=
    iSup_congr fun u ↦ by rw [LinearMap.mul_apply', ← EReal.coe_sub]
  rw [heq]
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    exact iSup_gibbsPointwiseIntegrand_of_pos hst hs
  · simp only [lt_irrefl, ite_false, ite_true]
    exact iSup_gibbsPointwiseIntegrand_zero hst
  · have h1 : ¬ 0 < s := not_lt.mpr hs.le
    have h2 : s ≠ 0 := hs.ne
    simp only [h1, ite_false, h2]
    exact iSup_gibbsPointwiseIntegrand_of_neg hst hs

/-- Rockafellar integral functional `I_f(u) = ∫ exp(u(π) - 1) dμ_tilde(π)` on `C(K, ℝ)`. -/
def integralGibbsFunctional {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (μ_tilde : Measure K) (u : C(K, ℝ)) : ℝ :=
  ∫ π, Real.exp (u π - 1) ∂μ_tilde

theorem integralGibbsFunctional_def {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (μ_tilde : Measure K) (u : C(K, ℝ)) :
    integralGibbsFunctional μ_tilde u = ∫ π, Real.exp (u π - 1) ∂μ_tilde := by rfl

private lemma integrable_continuousMap_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde]
    (g : C(K, ℝ)) :
    Integrable g μ_tilde :=
  g.continuous.integrable_of_hasCompactSupport (.of_compactSpace g)

private lemma integrable_exp_sub_one {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde]
    (u : C(K, ℝ)) :
    Integrable (fun π : K ↦ Real.exp (u π - 1)) μ_tilde := by
  let g : C(K, ℝ) := ⟨fun π ↦ Real.exp (u π - 1), by fun_prop⟩
  exact integrable_continuousMap_compact μ_tilde g

/-- Convexity of `integralGibbsFunctional μ_tilde` on `C(K, ℝ)` for any finite measure `μ_tilde`
on a compact space `K`. -/
theorem convexOn_integralGibbsFunctional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde] :
    ConvexOn ℝ Set.univ (integralGibbsFunctional μ_tilde) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [integralGibbsFunctional_def]
  have hu := integrable_exp_sub_one μ_tilde u
  have hv := integrable_exp_sub_one μ_tilde v
  have huv := integrable_exp_sub_one μ_tilde (a • u + b • v)
  calc ∫ π, Real.exp ((a • u + b • v) π - 1) ∂μ_tilde
      ≤ ∫ π, (a * Real.exp (u π - 1) + b * Real.exp (v π - 1)) ∂μ_tilde := by
        refine integral_mono huv ((hu.const_mul a).add (hv.const_mul b)) fun π ↦ ?_
        have h := (convexOn_gibbsPointwiseIntegrand zero_le_one).2
          (Set.mem_univ (u π)) (Set.mem_univ (v π)) ha hb hab
        simpa [gibbsPointwiseIntegrand_def, smul_eq_mul] using h
    _ = a • ∫ π, Real.exp (u π - 1) ∂μ_tilde + b • ∫ π, Real.exp (v π - 1) ∂μ_tilde := by
        rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul,
          integral_const_mul]; rfl

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, max_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, max_eq_right hab,
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have h1 : 1 + (a - b) ≤ Real.exp (a - b) := by linarith [Real.add_one_le_exp (a - b)]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
  have hprod : Real.exp b * Real.exp (a - b) = Real.exp a := by
    rw [← Real.exp_add]; ring_nf
  rw [mul_add, mul_one, hprod] at h2
  linarith

/-- Uniform-norm continuity of `integralGibbsFunctional μ_tilde` everywhere on `C(K, ℝ)`. -/
theorem continuous_integralGibbsFunctional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde] :
    Continuous (integralGibbsFunctional μ_tilde) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L := Real.exp (‖u₀‖ + 1) * (μ_tilde.real Set.univ + 1)
  have hμ_nn : 0 ≤ μ_tilde.real Set.univ := measureReal_nonneg
  have hL_pos : 0 < L := mul_pos (Real.exp_pos _) (by linarith)
  refine ⟨min 1 (ε / (2 * L)), lt_min zero_lt_one (div_pos hε (by positivity)), fun {u} hu ↦ ?_⟩
  have hu1 : dist u u₀ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have huε : dist u u₀ < ε / (2 * L) := lt_of_lt_of_le hu (min_le_right _ _)
  rw [dist_eq_norm] at hu1 huε ⊢
  rw [integralGibbsFunctional_def, integralGibbsFunctional_def,
    ← integral_sub (integrable_exp_sub_one μ_tilde u) (integrable_exp_sub_one μ_tilde u₀)]
  have hbd : ∀ π : K, ‖Real.exp (u π - 1) - Real.exp (u₀ π - 1)‖ ≤
      Real.exp (‖u₀‖ + 1) * ‖u - u₀‖ := fun π ↦ by
    rw [Real.norm_eq_abs]
    have hdiff : |u π - u₀ π| ≤ ‖u - u₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (u - u₀) π
    have hu_norm : u π - 1 ≤ ‖u₀‖ + 1 := by
      have h0 : u₀ π ≤ ‖u₀‖ := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u₀ π)
      have hd : u π - u₀ π ≤ |u π - u₀ π| := le_abs_self _
      linarith
    have hu₀_norm : u₀ π - 1 ≤ ‖u₀‖ + 1 := by
      have h0 : u₀ π ≤ ‖u₀‖ := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u₀ π)
      linarith
    have hmax : max (u π - 1) (u₀ π - 1) ≤ ‖u₀‖ + 1 := max_le hu_norm hu₀_norm
    have hsub_eq : (u π - 1) - (u₀ π - 1) = u π - u₀ π := by ring
    calc |Real.exp (u π - 1) - Real.exp (u₀ π - 1)|
        ≤ Real.exp (max (u π - 1) (u₀ π - 1)) * |(u π - 1) - (u₀ π - 1)| :=
          abs_exp_sub_exp_le _ _
      _ ≤ Real.exp (‖u₀‖ + 1) * ‖u - u₀‖ := by
          rw [hsub_eq]
          exact mul_le_mul (Real.exp_le_exp.mpr hmax) hdiff (abs_nonneg _) (Real.exp_pos _).le
  have hint_le :=
    norm_integral_le_of_norm_le_const (μ := μ_tilde) (Filter.Eventually.of_forall hbd)
  have hmul_le : Real.exp (‖u₀‖ + 1) * ‖u - u₀‖ * μ_tilde.real Set.univ ≤ L * ‖u - u₀‖ := by
    dsimp [L]
    nlinarith [Real.exp_pos (‖u₀‖ + 1), norm_nonneg (u - u₀)]
  have hlt : L * ‖u - u₀‖ < ε := by
    have := (lt_div_iff₀' (show (0 : ℝ) < 2 * L by positivity)).mp huε
    linarith
  exact (hint_le.trans hmul_le).trans_lt hlt

/-- Biconjugate involution `I_f** = I_f` of `integralGibbsFunctional μ_tilde` on the Banach space
`C(K, ℝ)` via the Fenchel–Moreau theorem. -/
theorem biconjugate_integralGibbsFunctional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde]
    (u : C(K, ℝ)) :
    TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ))
      (TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip
        (fun v : C(K, ℝ) ↦ (integralGibbsFunctional μ_tilde v : EReal))) u =
      (integralGibbsFunctional μ_tilde u : EReal) := by
  let gE : C(K, ℝ) → EReal := fun v ↦ (integralGibbsFunctional μ_tilde v : EReal)
  have hg_conv : Convex ℝ {q : C(K, ℝ) × ℝ | gE q.1 ≤ q.2} := by
    have heq : gE = fun v : C(K, ℝ) ↦
        if v ∈ (Set.univ : Set C(K, ℝ)) then (integralGibbsFunctional μ_tilde v : EReal) else ⊤ :=
      funext fun v ↦ by simp [gE]
    rw [heq, ← TauCeti.convexOn_iff_convex_epigraph_ite]
    exact convexOn_integralGibbsFunctional μ_tilde
  have hg_lsc : LowerSemicontinuous gE :=
    (continuous_coe_real_ereal.comp
      (continuous_integralGibbsFunctional μ_tilde)).lowerSemicontinuous
  have hb := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (B := (topDualPairing ℝ C(K, ℝ)).flip) (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hg_conv hg_lsc
    (fun v ↦ EReal.coe_ne_bot _)
  simpa only [LinearMap.flip_flip, gE] using congrFun hb u

/-- Three-multiplier Fenchel–Rockafellar strong duality for `integralGibbsFunctional` and
`boxConstraintIndicator`: when `0 ≤ η`, `0 ≤ ζ`, and a feasible continuous-dual element exists
with finite conjugate entropy, the constrained primal minimum over `StrongDual ℝ C(K, ℝ)` is
attained and equals the three-multiplier dual supremum over `Fin 3 → ℝ`. -/
theorem three_multiplier_strong_duality {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde]
    (r₁ r₂ : C(K, ℝ)) {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hfeas : ∃ S₀ : StrongDual ℝ C(K, ℝ),
      TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip
        (fun u ↦ (integralGibbsFunctional μ_tilde u : EReal)) S₀ ≠ ⊤ ∧
      boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S₀) = 0) :
    ∃ S_opt : StrongDual ℝ C(K, ℝ),
      IsLeast (Set.range fun S : StrongDual ℝ C(K, ℝ) ↦
        TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip
          (fun u ↦ (integralGibbsFunctional μ_tilde u : EReal)) S +
          boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S))
        (TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip
          (fun u ↦ (integralGibbsFunctional μ_tilde u : EReal)) S_opt +
          boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S_opt)) ∧
      TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip
        (fun u ↦ (integralGibbsFunctional μ_tilde u : EReal)) S_opt +
        boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S_opt) =
        ⨆ lam : Fin 3 → ℝ,
          ((-(integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam)) +
            max (lam 0 * η) 0 + max (lam 1 * ζ) 0 + lam 2) : ℝ) : EReal) := by
  let A : (Fin 3 → ℝ) →L[ℝ] C(K, ℝ) := -(momentAdjointCLM r₁ r₂)
  let fE : (Fin 3 → ℝ) → EReal :=
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (boxConstraintIndicator η ζ)
  let gG : C(K, ℝ) → EReal := fun u ↦ (integralGibbsFunctional μ_tilde u : EReal)
  have hfE_eq (lam : Fin 3 → ℝ) :
      fE lam = ((max (lam 0 * η) 0 + max (lam 1 * ζ) 0 + lam 2 : ℝ) : EReal) :=
    fenchelConjugate_boxConstraintIndicator hη hζ lam
  have hf_conv : Convex ℝ {p : (Fin 3 → ℝ) × ℝ | fE p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate _ _
  have hg_conv : Convex ℝ {q : C(K, ℝ) × ℝ | gG q.1 ≤ q.2} := by
    have heq : gG = fun v : C(K, ℝ) ↦
        if v ∈ (Set.univ : Set C(K, ℝ)) then (integralGibbsFunctional μ_tilde v : EReal) else ⊤ :=
      funext fun v ↦ by simp [gG]
    rw [heq, ← TauCeti.convexOn_iff_convex_epigraph_ite]
    exact convexOn_integralGibbsFunctional μ_tilde
  have hf_bot : ∀ lam, fE lam ≠ ⊥ := fun lam ↦ by rw [hfE_eq]; exact EReal.coe_ne_bot _
  have hg_bot : ∀ u, gG u ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hqual : ∃ x₀ : Fin 3 → ℝ, fE x₀ ≠ ⊤ ∧ gG (A x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (A x₀), gG w ≤ M := by
    refine ⟨0, by rw [hfE_eq]; exact EReal.coe_ne_top _, EReal.coe_ne_top _,
      integralGibbsFunctional μ_tilde (A 0) + 1, ?_⟩
    have hcont := (continuous_integralGibbsFunctional μ_tilde).continuousAt (x := A 0)
    exact (hcont.eventually (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun w hw ↦
      EReal.coe_le_coe_iff.mpr hw.le
  have hfstar_comp (ψ : StrongDual ℝ C(K, ℝ)) :
      TauCeti.fenchelConjugate (topDualPairing ℝ (Fin 3 → ℝ)).flip fE (ψ.comp A) =
        boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ (-ψ)) := by
    rw [TauCeti.fenchelConjugate_apply]
    have hpair (lam : Fin 3 → ℝ) :
        ((topDualPairing ℝ (Fin 3 → ℝ)).flip lam (ψ.comp A) : EReal) =
          (dotProductBilin ℝ ℝ lam (dualMomentOperatorCLM r₁ r₂ (-ψ)) : EReal) := by
      congr 1
      change ψ (-(momentAdjointCLM r₁ r₂ lam)) = lam ⬝ᵥ dualMomentOperatorCLM r₁ r₂ (-ψ)
      rw [map_neg, ← neg_apply, dualMomentOperatorCLM_adjoint]
    simp_rw [hpair]
    rw [← TauCeti.fenchelConjugate_apply, ← congrFun (biconjugate_boxConstraintIndicator hη hζ) _]
  obtain ⟨S₀, hS₀_top, hS₀_box⟩ := hfeas
  have hμ_bot : (⨅ lam : Fin 3 → ℝ, (fE lam + gG (A lam))) ≠ ⊥ := by
    have hadj (lam : Fin 3 → ℝ) (φ : StrongDual ℝ C(K, ℝ)) :
        (topDualPairing ℝ (Fin 3 → ℝ)).flip lam ((A.precomp ℝ).toLinearMap φ) =
          (topDualPairing ℝ C(K, ℝ)).flip (A.toLinearMap lam) φ := rfl
    have hf0 : TauCeti.fenchelConjugate (topDualPairing ℝ (Fin 3 → ℝ)).flip fE
        ((-S₀).comp A) ≠ ⊤ := by
      rw [hfstar_comp, neg_neg, hS₀_box]; exact EReal.coe_ne_top 0
    have hg0 : TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip gG (-(-S₀)) ≠ ⊤ := by
      rwa [neg_neg]
    have hle := TauCeti.weak_fenchel_duality_le_iInf
      (topDualPairing ℝ (Fin 3 → ℝ)).flip (topDualPairing ℝ C(K, ℝ)).flip
      A.toLinearMap (A.precomp ℝ).toLinearMap hadj hf_bot hg_bot hf0 hg0
    have hlhs_nbot :
        -TauCeti.fenchelConjugate (topDualPairing ℝ (Fin 3 → ℝ)).flip fE ((-S₀).comp A) -
          TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip gG (-(-S₀)) ≠ ⊥ := by
      rw [hfstar_comp, neg_neg, hS₀_box, neg_zero, zero_sub, ne_eq, EReal.neg_eq_bot_iff]
      exact hS₀_top
    exact fun hb ↦ hlhs_nbot (le_bot_iff.mp (hb ▸ hle))
  obtain ⟨hμ_top, ⟨ψ, hψf, hψg, hgap⟩, hgreat⟩ :=
    TauCeti.fenchel_rockafellar_duality A hf_conv hg_conv hf_bot hg_bot hqual hμ_bot
  let S_opt : StrongDual ℝ C(K, ℝ) := -ψ
  have hS_box : boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S_opt) = 0 := by
    rw [hfstar_comp] at hψf
    change boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S_opt) ≠ ⊤ at hψf
    rw [boxConstraintIndicator_def] at hψf ⊢; split_ifs at hψf ⊢ with h <;> simp_all
  have hprim_bot (S : StrongDual ℝ C(K, ℝ)) :
      TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip gG S ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ C(K, ℝ)).flip
      (f := gG) (x := 0) (EReal.coe_ne_top _) S
  have hgap_neg :
      TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip gG S_opt +
        boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S_opt) =
        -(⨅ lam : Fin 3 → ℝ, (fE lam + gG (A lam))) := by
    rw [hfstar_comp] at hgap
    rw [hgap, show -ψ = S_opt from rfl, hS_box, add_zero, neg_zero, zero_sub, neg_neg]
  have hiInf_neg :
      -(⨅ lam : Fin 3 → ℝ, (fE lam + gG (A lam))) =
        ⨆ lam : Fin 3 → ℝ,
          ((-(integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam)) +
            max (lam 0 * η) 0 + max (lam 1 * ζ) 0 + lam 2) : ℝ) : EReal) := by
    have hneg_iInf : -(⨅ lam : Fin 3 → ℝ, (fE lam + gG (A lam))) =
        ⨆ lam : Fin 3 → ℝ, -(fE lam + gG (A lam)) :=
      le_antisymm
        (EReal.neg_le.mpr (le_iInf fun lam ↦
          EReal.neg_le.mpr (le_iSup (fun w ↦ -(fE w + gG (A w))) lam)))
        (iSup_le fun lam ↦ EReal.neg_le_neg_iff.mpr (iInf_le _ lam))
    rw [hneg_iInf]
    refine iSup_congr fun lam ↦ ?_
    have hA : A lam = momentAdjointCLM r₁ r₂ (-lam) := by
      change -(momentAdjointCLM r₁ r₂ lam) = momentAdjointCLM r₁ r₂ (-lam); rw [map_neg]
    rw [hfE_eq, show gG (A lam) = (integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam))
      : EReal) by rw [← hA], ← EReal.coe_add, ← EReal.coe_neg]
    congr 1; ring
  refine ⟨S_opt, ⟨⟨S_opt, rfl⟩, ?_⟩, hgap_neg.trans hiInf_neg⟩
  rintro _ ⟨S, rfl⟩
  change TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip gG S_opt +
      boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S_opt) ≤
    TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip gG S +
      boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S)
  rcases eq_or_ne (TauCeti.fenchelConjugate (topDualPairing ℝ C(K, ℝ)).flip gG S) ⊤ with hSt | hSt
  · rw [hSt, EReal.top_add_of_ne_bot (by rw [boxConstraintIndicator_def]; split_ifs <;> simp)]
    exact le_top
  rcases eq_or_ne (boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S)) ⊤ with hSb | hSb
  · rw [hSb, EReal.add_top_of_ne_bot (hprim_bot S)]; exact le_top
  have hSb0 : boxConstraintIndicator η ζ (dualMomentOperatorCLM r₁ r₂ S) = 0 := by
    rw [boxConstraintIndicator_def] at hSb ⊢; split_ifs at hSb ⊢ with h <;> simp_all
  have hmem := hgreat.2 ⟨-S, ⟨by rw [hfstar_comp, neg_neg, hSb0]; exact EReal.coe_ne_top 0,
    by rwa [neg_neg]⟩, rfl⟩
  dsimp only at hmem
  rw [hfstar_comp, neg_neg, hSb0, neg_zero, zero_sub] at hmem
  have hneg := EReal.neg_le_neg_iff.mpr hmem
  rw [neg_neg, ← hgap_neg] at hneg
  rwa [hSb0, add_zero]

/-- Nonnegative-orthant reduction of the three-multiplier dual supremum: whenever `0 ≤ r₁` and
`0 ≤ r₂` pointwise (as holds for marginal KL divergences) and `0 ≤ η`, `0 ≤ ζ`, restricting
`lam : Fin 3 → ℝ` to `0 ≤ lam 0 ∧ 0 ≤ lam 1` leaves the three-multiplier supremum unchanged and
replaces `max (lam 0 * η) 0 + max (lam 1 * ζ) 0 + lam 2` with `lam 0 * η + lam 1 * ζ + lam 2`. -/
theorem three_multiplier_strong_duality_nonneg {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde]
    {r₁ r₂ : C(K, ℝ)} (hr₁ : ∀ π, 0 ≤ r₁ π) (hr₂ : ∀ π, 0 ≤ r₂ π)
    {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ) :
    (⨆ lam : Fin 3 → ℝ,
      ((-(integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam)) +
        max (lam 0 * η) 0 + max (lam 1 * ζ) 0 + lam 2) : ℝ) : EReal)) =
      ⨆ (lam : Fin 3 → ℝ) (_ : 0 ≤ lam 0 ∧ 0 ≤ lam 1),
        ((-(integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam)) +
          lam 0 * η + lam 1 * ζ + lam 2) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun lam ↦ ?_) (iSup₂_le fun lam ⟨hl0, hl1⟩ ↦ ?_)
  · let lam_pos : Fin 3 → ℝ := ![max (lam 0) 0, max (lam 1) 0, lam 2]
    have hpos : 0 ≤ lam_pos 0 ∧ 0 ≤ lam_pos 1 := ⟨le_max_right _ _, le_max_right _ _⟩
    obtain ⟨hlp0, hlp1, hlp2⟩ : lam_pos 0 = max (lam 0) 0 ∧
        lam_pos 1 = max (lam 1) 0 ∧ lam_pos 2 = lam 2 := ⟨rfl, rfl, rfl⟩
    have hmax0 : max (lam 0 * η) 0 = lam_pos 0 * η := by
      rw [hlp0]; rcases le_total 0 (lam 0) with h0 | h0
      · rw [max_eq_left h0, max_eq_left (mul_nonneg h0 hη)]
      · rw [max_eq_right h0, zero_mul, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h0 hη)]
    have hmax1 : max (lam 1 * ζ) 0 = lam_pos 1 * ζ := by
      rw [hlp1]; rcases le_total 0 (lam 1) with h1 | h1
      · rw [max_eq_left h1, max_eq_left (mul_nonneg h1 hζ)]
      · rw [max_eq_right h1, zero_mul, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h1 hζ)]
    have hint_le : integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam_pos)) ≤
        integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam)) := by
      rw [integralGibbsFunctional_def, integralGibbsFunctional_def]
      refine integral_mono (integrable_exp_sub_one μ_tilde _)
        (integrable_exp_sub_one μ_tilde _) fun π ↦ Real.exp_le_exp.mpr ?_
      simp only [momentAdjointCLM_apply_apply, momentAdjoint_def, Pi.neg_apply, hlp0, hlp1, hlp2]
      nlinarith [le_max_left (lam 0) 0, le_max_left (lam 1) 0, hr₁ π, hr₂ π]
    have hval_le : ((-(integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam)) +
        max (lam 0 * η) 0 + max (lam 1 * ζ) 0 + lam 2) : ℝ) : EReal) ≤
        ((-(integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam_pos)) +
          lam_pos 0 * η + lam_pos 1 * ζ + lam_pos 2) : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff, hmax0, hmax1, hlp2]; linarith
    exact hval_le.trans (le_iSup₂_of_le lam_pos hpos le_rfl)
  · rw [← max_eq_left (mul_nonneg hl0 hη), ← max_eq_left (mul_nonneg hl1 hζ)]
    exact le_iSup (fun w : Fin 3 → ℝ ↦
      ((-(integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-w)) +
        max (w 0 * η) 0 + max (w 1 * ζ) 0 + w 2) : ℝ) : EReal)) lam

end RockafellarIntegralAndThreeMultiplier

/-! ### 5. Elimination of the third multiplier `λ₃` and dual offset reconciliation -/

section EliminateLambdaThree

/-- One-dimensional slice `-exp(-λ₃) * I_val - λ₁ * η - λ₂ * ζ - λ₃` of the three-multiplier dual
objective for fixed `(λ₁, λ₂)` and unnormalized partition integral `I_val`. -/
def threeMultiplierSlice (I_val η ζ lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  -Real.exp (-lam₃) * I_val - lam₁ * η - lam₂ * ζ - lam₃

theorem threeMultiplierSlice_def (I_val η ζ lam₁ lam₂ lam₃ : ℝ) :
    threeMultiplierSlice I_val η ζ lam₁ lam₂ lam₃ =
      -Real.exp (-lam₃) * I_val - lam₁ * η - lam₂ * ζ - lam₃ := by rfl

/-- Exact factorization of the three-multiplier dual objective into `threeMultiplierSlice`. -/
theorem integralGibbsFunctional_eq_threeMultiplierSlice {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] (μ_tilde : Measure K) (r₁ r₂ : C(K, ℝ)) (η ζ : ℝ)
    (lam : Fin 3 → ℝ) :
    -integralGibbsFunctional μ_tilde (momentAdjointCLM r₁ r₂ (-lam)) -
      lam 0 * η - lam 1 * ζ - lam 2 =
      threeMultiplierSlice
        (∫ π, Real.exp (-lam 0 * r₁ π - lam 1 * r₂ π - 1) ∂μ_tilde)
        η ζ (lam 0) (lam 1) (lam 2) := by
  rw [integralGibbsFunctional_def, threeMultiplierSlice_def]
  have hfact : (fun π : K ↦ Real.exp (momentAdjointCLM r₁ r₂ (-lam) π - 1)) =
      fun π : K ↦ Real.exp (-lam 2) * Real.exp (-lam 0 * r₁ π - lam 1 * r₂ π - 1) := by
    ext π
    rw [momentAdjointCLM_apply_apply, momentAdjoint_def, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply,
      ← Real.exp_add]
    congr 1; ring
  rw [hfact, integral_const_mul]
  ring

/-- Exact global maximization and strict uniqueness for `threeMultiplierSlice`: for `0 < I_val`,
`λ₃ ↦ threeMultiplierSlice I_val η ζ lam₁ lam₂ λ₃` attains its unique global maximum at
`λ₃ = Real.log I_val`, with maximum value `Real.log (I_val⁻¹) - 1 - lam₁ * η - lam₂ * ζ`. -/
theorem isGreatest_three_multiplier_slice {I_val : ℝ} (hI : 0 < I_val) (η ζ lam₁ lam₂ : ℝ) :
    threeMultiplierSlice I_val η ζ lam₁ lam₂ (Real.log I_val) =
        Real.log (I_val⁻¹) - 1 - lam₁ * η - lam₂ * ζ ∧
      IsGreatest (Set.range (threeMultiplierSlice I_val η ζ lam₁ lam₂))
        (Real.log (I_val⁻¹) - 1 - lam₁ * η - lam₂ * ζ) ∧
      ∀ lam₃ : ℝ, lam₃ ≠ Real.log I_val →
        threeMultiplierSlice I_val η ζ lam₁ lam₂ lam₃ <
          Real.log (I_val⁻¹) - 1 - lam₁ * η - lam₂ * ζ := by
  have hval : threeMultiplierSlice I_val η ζ lam₁ lam₂ (Real.log I_val) =
      Real.log (I_val⁻¹) - 1 - lam₁ * η - lam₂ * ζ := by
    rw [threeMultiplierSlice_def, Real.exp_neg, Real.exp_log hI, Real.log_inv]
    field_simp [hI.ne']
    ring
  have hprod (lam₃ : ℝ) : Real.exp (-lam₃) * I_val = Real.exp (Real.log I_val - lam₃) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hI, mul_comm]
  refine ⟨hval, ⟨⟨Real.log I_val, hval⟩, ?_⟩, fun lam₃ hne ↦ ?_⟩
  · rintro _ ⟨lam₃, rfl⟩
    rw [threeMultiplierSlice_def, neg_mul, hprod, Real.log_inv]
    linarith [Real.add_one_le_exp (Real.log I_val - lam₃)]
  · rw [threeMultiplierSlice_def, neg_mul, hprod, Real.log_inv]
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne.symm)
    linarith

/-- Reconciling `threeMultiplierSlice` at `I_val = (paperNormalizer S_I π_I μ₀ ν₀ lam)⁻¹` with
`repairedDualObjective` and `paperDualObjective` when `0 < gibbsPartitionIntegral`: the exact
maximum over `λ₃` equals `repairedDualObjective`, which equals `paperDualObjective - 1`. -/
theorem threeMultiplierSlice_at_log_inv_paperNormalizer {ΩX ΩY : Type*}
    [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))}
    {π_I : Measure (ΩX × ΩY)} {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}
    (η ζ : ℝ) {lam : Fin 2 → ℝ≥0} (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    threeMultiplierSlice (paperNormalizer S_I π_I μ₀ ν₀ lam)⁻¹ η ζ (lam 0) (lam 1)
        (Real.log (paperNormalizer S_I π_I μ₀ ν₀ lam)⁻¹) =
      repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam ∧
      repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam =
        paperDualObjective S_I π_I μ₀ ν₀ η ζ lam - 1 := by
  have hN_pos : 0 < paperNormalizer S_I π_I μ₀ ν₀ lam := by
    rw [paperNormalizer_eq_exp_one_mul_inv]
    exact mul_pos (Real.exp_pos 1) (inv_pos.mpr hZ)
  have hI_pos : 0 < (paperNormalizer S_I π_I μ₀ ν₀ lam)⁻¹ := inv_pos.mpr hN_pos
  have hmax := (isGreatest_three_multiplier_slice hI_pos η ζ (lam 0) (lam 1)).1
  have hrel := paperDualObjective_eq_repairedDualObjective_add_one (η := η) (ζ := ζ) hZ
  rw [hmax, inv_inv]
  rw [paperDualObjective_def] at hrel ⊢
  exact ⟨by linarith, by linarith⟩

end EliminateLambdaThree

/-! ### 6. Subgradient uniqueness, normal cone of the box, and extremality conditions -/

section NormalConeAndExtremality

private lemma exp_sub_one_sub_le_two_sq {z : ℝ} (hz : |z| ≤ 1 / 2) :
    Real.exp z - 1 - z ≤ 2 * z ^ 2 := by
  have hnonneg : 0 ≤ Real.exp z - 1 - z := by linarith [Real.add_one_le_exp z]
  have hz_le : z ≤ 1 / 2 := (le_abs_self z).trans hz
  have hprod : (1 - z) * Real.exp z ≤ 1 := by
    have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    calc (1 - z) * Real.exp z ≤ Real.exp (-z) * Real.exp z :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos z).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- Continuous dual functional `h ↦ ∫ h(π) exp(u(π) - 1) dμ_tilde(π)` representing the Fréchet
gradient of `integralGibbsFunctional μ_tilde` at `u : C(K, ℝ)`. -/
def gibbsSubgradientDual {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde] (u : C(K, ℝ)) :
    StrongDual ℝ C(K, ℝ) :=
  let w : C(K, ℝ) := ⟨fun π ↦ Real.exp (u π - 1), by fun_prop⟩
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ π, h π * w π ∂μ_tilde
      map_add' := fun h₁ h₂ ↦ by
        have i₁ := integrable_continuousMap_compact μ_tilde (h₁ * w)
        have i₂ := integrable_continuousMap_compact μ_tilde (h₂ * w)
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add i₁ i₂
      map_smul' := fun c h ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          integral_const_mul] }
    (‖w‖ * μ_tilde.real Set.univ)
    fun h ↦ by
      have hbd : ∀ π : K, ‖h π * w π‖ ≤ ‖h‖ * ‖w‖ := fun π ↦ by
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm h π)
          (ContinuousMap.norm_coe_le_norm w π) (norm_nonneg _) (norm_nonneg _)
      calc ‖∫ π, h π * w π ∂μ_tilde‖
          ≤ (‖h‖ * ‖w‖) * μ_tilde.real Set.univ :=
            norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbd)
        _ = ‖w‖ * μ_tilde.real Set.univ * ‖h‖ := by ring

@[simp]
theorem gibbsSubgradientDual_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde]
    (u h : C(K, ℝ)) :
    gibbsSubgradientDual μ_tilde u h = ∫ π, h π * Real.exp (u π - 1) ∂μ_tilde := by rfl

/-- Subdifferential of `integralGibbsFunctional μ_tilde` on `C(K, ℝ)` reduces everywhere to the
singleton `{gibbsSubgradientDual μ_tilde u}` corresponding to the tilted Gibbs measure
`exp(u(π) - 1) dμ_tilde(π)`. -/
theorem subdifferential_integralGibbsFunctional_eq_singleton {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ_tilde : Measure K) [IsFiniteMeasure μ_tilde] (u : C(K, ℝ)) :
    TauCeti.subdifferential (topDualPairing ℝ C(K, ℝ)).flip
      (fun v : C(K, ℝ) ↦ (integralGibbsFunctional μ_tilde v : EReal)) u =
      {gibbsSubgradientDual μ_tilde u} := by
  let w : C(K, ℝ) := ⟨fun π ↦ Real.exp (u π - 1), by fun_prop⟩
  ext ψ
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  simp only [LinearMap.flip_apply, topDualPairing_apply]
  refine ⟨fun hsub ↦ ?_, fun hψ v ↦ ?_⟩
  · ext h
    rw [gibbsSubgradientDual_apply]
    by_contra hne
    set δ := |ψ h - ∫ π, h π * Real.exp (u π - 1) ∂μ_tilde|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    let C_quad := 2 * (‖h‖ + 1) ^ 2 * ‖w‖ * (μ_tilde.real Set.univ + 1)
    have hC_pos : 0 < C_quad := by
      dsimp [C_quad]
      have hw_pos : 0 < ‖w‖ := by
        rcases isEmpty_or_nonempty K with hE | hneK
        · exfalso
          have h0 : h = 0 := by ext π; exact hE.elim π
          exact hne (by simp [h0])
        · obtain ⟨π₀⟩ := hneK
          exact (Real.exp_pos (u π₀ - 1)).trans_le
            ((le_abs_self (w π₀)).trans
              (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm w π₀))
      have hμ_nn : 0 ≤ μ_tilde.real Set.univ := measureReal_nonneg
      have hμ1 : 0 < μ_tilde.real Set.univ + 1 := by linarith
      positivity
    let t := min (1 / (2 * (‖h‖ + 1))) (δ / (2 * C_quad))
    have ht_pos : 0 < t := lt_min (div_pos one_pos (by positivity))
      (div_pos hδ_pos (by positivity))
    let sgn : ℝ := if 0 ≤ ψ h - ∫ π, h π * Real.exp (u π - 1) ∂μ_tilde then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : sgn * (ψ h - ∫ π, h π * Real.exp (u π - 1) ∂μ_tilde) = δ := by
      dsimp [sgn, δ]
      split_ifs with hs
      · rw [abs_of_nonneg hs, one_mul]
      · rw [abs_of_neg (lt_of_not_ge hs)]; ring
    let v : C(K, ℝ) := u + (t * sgn) • h
    have hineq := hsub v
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, integralGibbsFunctional_def,
      integralGibbsFunctional_def] at hineq
    have hint_u := integrable_exp_sub_one μ_tilde u
    have hint_v := integrable_exp_sub_one μ_tilde v
    have hint_vu : Integrable (fun π : K ↦ Real.exp (v π - 1) - Real.exp (u π - 1)) μ_tilde :=
      hint_v.sub hint_u
    have hint_hw : Integrable (fun π : K ↦ (t * sgn) * (h π * Real.exp (u π - 1))) μ_tilde :=
      (integrable_continuousMap_compact μ_tilde (h * w)).const_mul (t * sgn)
    have hrem : (∫ π, Real.exp (v π - 1) ∂μ_tilde) - (∫ π, Real.exp (u π - 1) ∂μ_tilde) -
        (t * sgn) * (∫ π, h π * Real.exp (u π - 1) ∂μ_tilde) ≤ t ^ 2 * C_quad := by
      rw [← integral_const_mul, ← integral_sub hint_v hint_u,
        ← integral_sub hint_vu hint_hw]
      have hpt : ∀ π : K, Real.exp (v π - 1) - Real.exp (u π - 1) -
          (t * sgn) * (h π * Real.exp (u π - 1)) ≤
          2 * t ^ 2 * (‖h‖ + 1) ^ 2 * ‖w‖ := fun π ↦ by
        have hsplit : v π - 1 = (u π - 1) + (t * sgn * h π) := by
          change u π + (t * sgn) * h π - 1 = _; ring
        have hh : |h π| ≤ ‖h‖ + 1 :=
          ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm h π)).trans (by linarith)
        have hz_abs : |t * sgn * h π| ≤ 1 / 2 := by
          rw [abs_mul, abs_mul, abs_of_pos ht_pos, hsgn_abs, mul_one]
          calc t * |h π| ≤ (1 / (2 * (‖h‖ + 1))) * (‖h‖ + 1) :=
                mul_le_mul (min_le_left _ _) hh (abs_nonneg _) (by positivity)
            _ = 1 / 2 := by field_simp [show (‖h‖ + 1 : ℝ) ≠ 0 by positivity]
        have hq := exp_sub_one_sub_le_two_sq hz_abs
        have hw_le : Real.exp (u π - 1) ≤ ‖w‖ := (le_abs_self (w π)).trans
          (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm w π)
        have hh_sq : (h π) ^ 2 ≤ (‖h‖ + 1) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
        rw [hsplit, Real.exp_add]
        have h1 : Real.exp (u π - 1) * (Real.exp (t * sgn * h π) - 1 - t * sgn * h π) ≤
            Real.exp (u π - 1) * (2 * (t * sgn * h π) ^ 2) :=
          mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
        have h2 : (t * sgn * h π) ^ 2 = t ^ 2 * (h π) ^ 2 := by
          calc (t * sgn * h π) ^ 2 = t ^ 2 * sgn ^ 2 * (h π) ^ 2 := by ring
            _ = t ^ 2 * (h π) ^ 2 := by rw [hsgn_sq, mul_one]
        rw [h2] at h1
        have h3 : Real.exp (u π - 1) * (2 * (t ^ 2 * (h π) ^ 2)) ≤
            ‖w‖ * (2 * (t ^ 2 * (‖h‖ + 1) ^ 2)) :=
          mul_le_mul hw_le
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hh_sq (sq_nonneg t)) zero_le_two)
            (by positivity) (norm_nonneg w)
        linarith
      calc ∫ π, (Real.exp (v π - 1) - Real.exp (u π - 1) -
              (t * sgn) * (h π * Real.exp (u π - 1))) ∂μ_tilde
          ≤ ∫ _ : K, (2 * t ^ 2 * (‖h‖ + 1) ^ 2 * ‖w‖) ∂μ_tilde :=
            integral_mono (hint_vu.sub hint_hw) (integrable_const _) hpt
        _ = (2 * t ^ 2 * (‖h‖ + 1) ^ 2 * ‖w‖) * μ_tilde.real Set.univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ t ^ 2 * C_quad := by
            have hdiff_nn : 0 ≤ 2 * t ^ 2 * (‖h‖ + 1) ^ 2 * ‖w‖ := by positivity
            have heq_diff : t ^ 2 * C_quad -
                (2 * t ^ 2 * (‖h‖ + 1) ^ 2 * ‖w‖) * μ_tilde.real Set.univ =
                2 * t ^ 2 * (‖h‖ + 1) ^ 2 * ‖w‖ := by
              dsimp [C_quad]; ring
            linarith
    have ht_δ : t * δ ≤ t ^ 2 * C_quad := by
      have h1 : t * (sgn * (ψ h - ∫ π, h π * Real.exp (u π - 1) ∂μ_tilde)) ≤
          (∫ π, Real.exp (v π - 1) ∂μ_tilde) - (∫ π, Real.exp (u π - 1) ∂μ_tilde) -
            (t * sgn) * (∫ π, h π * Real.exp (u π - 1) ∂μ_tilde) := by
        linarith
      rw [hsgn_mul] at h1
      exact h1.trans hrem
    have hdiv_le : δ ≤ t * C_quad := by nlinarith [ht_pos]
    have ht2 : t ≤ δ / (2 * C_quad) := min_le_right _ _
    have hmul2 : t * C_quad ≤ δ / 2 := by
      have hm := mul_le_mul_of_nonneg_right ht2 hC_pos.le
      have hsimp : (δ / (2 * C_quad)) * C_quad = δ / 2 := by field_simp [hC_pos.ne']
      rwa [hsimp] at hm
    linarith
  · subst hψ
    rw [gibbsSubgradientDual_apply, integralGibbsFunctional_def, integralGibbsFunctional_def]
    have hint1 := integrable_exp_sub_one μ_tilde u
    have hint2 : Integrable (fun π : K ↦ (v - u) π * Real.exp (u π - 1)) μ_tilde :=
      integrable_continuousMap_compact μ_tilde ((v - u) * w)
    rw [← integral_add hint1 hint2]
    refine integral_mono (hint1.add hint2) (integrable_exp_sub_one μ_tilde v) fun π ↦ ?_
    change Real.exp (u π - 1) + (v π - u π) * Real.exp (u π - 1) ≤ Real.exp (v π - 1)
    have hsplit : v π - 1 = (u π - 1) + (v π - u π) := by ring
    rw [hsplit, Real.exp_add]
    have hle := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v π - u π))
      (Real.exp_pos (u π - 1)).le
    linarith

/-- Two-dimensional box indicator `1_{[0, η]}(o₀) + 1_{[0, ζ]}(o₁)` on `Fin 2 → ℝ`. -/
def box2DIndicator (η ζ : ℝ) (o : Fin 2 → ℝ) : EReal :=
  if o 0 ∈ Set.Icc 0 η ∧ o 1 ∈ Set.Icc 0 ζ then 0 else ⊤

theorem box2DIndicator_def (η ζ : ℝ) (o : Fin 2 → ℝ) :
    box2DIndicator η ζ o = if o 0 ∈ Set.Icc 0 η ∧ o 1 ∈ Set.Icc 0 ζ then 0 else ⊤ := by rfl

/-- Normal cone `N_Q(o)` to `[0, η] × [0, ζ]` at `o : Fin 2 → ℝ`. -/
def normalConeBox (η ζ : ℝ) (o : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  { v | ∀ x : Fin 2 → ℝ, x 0 ∈ Set.Icc 0 η → x 1 ∈ Set.Icc 0 ζ →
    v 0 * (x 0 - o 0) + v 1 * (x 1 - o 1) ≤ 0 }

theorem normalConeBox_def (η ζ : ℝ) (o : Fin 2 → ℝ) :
    normalConeBox η ζ o =
      { v | ∀ x : Fin 2 → ℝ, x 0 ∈ Set.Icc 0 η → x 1 ∈ Set.Icc 0 ζ →
        v 0 * (x 0 - o 0) + v 1 * (x 1 - o 1) ≤ 0 } := by rfl

@[simp]
theorem mem_normalConeBox_iff {η ζ : ℝ} {o v : Fin 2 → ℝ} :
    v ∈ normalConeBox η ζ o ↔
      ∀ x : Fin 2 → ℝ, x 0 ∈ Set.Icc 0 η → x 1 ∈ Set.Icc 0 ζ →
        v 0 * (x 0 - o 0) + v 1 * (x 1 - o 1) ≤ 0 := by rfl

/-- For any feasible moment vector `o ∈ [0, η] × [0, ζ]`, the subdifferential of `box2DIndicator`
at `o` coincides with `normalConeBox η ζ o`. -/
theorem subdifferential_box2DIndicator_eq_normalConeBox {η ζ : ℝ} {o : Fin 2 → ℝ}
    (ho0 : o 0 ∈ Set.Icc 0 η) (ho1 : o 1 ∈ Set.Icc 0 ζ) :
    TauCeti.subdifferential (dotProductBilin ℝ ℝ) (box2DIndicator η ζ) o =
      normalConeBox η ζ o := by
  classical
  ext v
  let Ω : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z 0 ∈ Set.Icc 0 η ∧ z 1 ∈ Set.Icc 0 ζ}
  have ho : o ∈ Ω := ⟨ho0, ho1⟩
  have heq : box2DIndicator η ζ = fun x : Fin 2 → ℝ ↦
      if x ∈ Ω then ((0 : ℝ) : EReal) else ⊤ := funext fun x ↦ by simp [box2DIndicator_def, Ω]
  rw [heq, TauCeti.mem_subdifferential_ite_iff (dotProductBilin ℝ ℝ) ho, mem_normalConeBox_iff]
  refine ⟨fun h x hx0 hx1 ↦ ?_, fun h x ⟨hx0, hx1⟩ ↦ ?_⟩
  · have h1 := h x ⟨hx0, hx1⟩
    simp only [zero_add, dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_two,
      Pi.sub_apply] at h1
    linarith
  · have h1 := h x hx0 hx1
    simp only [zero_add, dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    linarith

/-- Plugging the upper corner `x = ![η, ζ]` into `![-lam₁, -lam₂] ∈ normalConeBox η ζ o` yields
`0 ≤ lam₁ * (η - o 0) + lam₂ * (ζ - o 1)`. -/
theorem neg_mem_normalConeBox_add_nonneg {η ζ lam₁ lam₂ : ℝ} {o : Fin 2 → ℝ}
    (ho0 : o 0 ∈ Set.Icc 0 η) (ho1 : o 1 ∈ Set.Icc 0 ζ)
    (hmem : ![-lam₁, -lam₂] ∈ normalConeBox η ζ o) :
    0 ≤ lam₁ * (η - o 0) + lam₂ * (ζ - o 1) := by
  have hη : 0 ≤ η := ho0.1.trans ho0.2
  have hζ : 0 ≤ ζ := ho1.1.trans ho1.2
  have h := hmem ![η, ζ] ⟨hη, le_rfl⟩ ⟨hζ, le_rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

/-- Coordinatewise plugs `x = ![η, o 1]` and `x = ![o 0, ζ]` for `![-lam₁, -lam₂] ∈ normalConeBox`
yield `0 ≤ lam₁ * (η - o 0)` and `0 ≤ lam₂ * (ζ - o 1)` (hence `0 ≤ lam₁` when `o 0 < η`,
`0 ≤ lam₂` when `o 1 < ζ`, and `lam₁ = 0` when `o 0 ∈ Set.Ioo 0 η`). -/
theorem neg_mem_normalConeBox_coord_nonneg {η ζ lam₁ lam₂ : ℝ} {o : Fin 2 → ℝ}
    (ho0 : o 0 ∈ Set.Icc 0 η) (ho1 : o 1 ∈ Set.Icc 0 ζ)
    (hmem : ![-lam₁, -lam₂] ∈ normalConeBox η ζ o) :
    0 ≤ lam₁ * (η - o 0) ∧ 0 ≤ lam₂ * (ζ - o 1) ∧
      (o 0 < η → 0 ≤ lam₁) ∧ (o 1 < ζ → 0 ≤ lam₂) ∧
      (o 0 ∈ Set.Ioo 0 η → lam₁ = 0) ∧ (o 1 ∈ Set.Ioo 0 ζ → lam₂ = 0) := by
  have hη : 0 ≤ η := ho0.1.trans ho0.2
  have hζ : 0 ≤ ζ := ho1.1.trans ho1.2
  have h1 := hmem ![η, o 1] ⟨hη, le_rfl⟩ ho1
  have h2 := hmem ![o 0, ζ] ho0 ⟨hζ, le_rfl⟩
  have h1_0 := hmem ![0, o 1] ⟨le_rfl, hη⟩ ho1
  have h2_0 := hmem ![o 0, 0] ho0 ⟨le_rfl, hζ⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero,
    add_zero, zero_add, zero_sub] at h1 h2 h1_0 h2_0
  have hc1 : 0 ≤ lam₁ * (η - o 0) := by linarith
  have hc2 : 0 ≤ lam₂ * (ζ - o 1) := by linarith
  have hs1 : o 0 < η → 0 ≤ lam₁ := fun hlt ↦ nonneg_of_mul_nonneg_left hc1 (sub_pos.mpr hlt)
  have hs2 : o 1 < ζ → 0 ≤ lam₂ := fun hlt ↦ nonneg_of_mul_nonneg_left hc2 (sub_pos.mpr hlt)
  refine ⟨hc1, hc2, hs1, hs2, fun ⟨hgt, hlt⟩ ↦ ?_, fun ⟨hgt, hlt⟩ ↦ ?_⟩
  · have hle : lam₁ ≤ 0 := nonpos_of_mul_nonpos_left (by linarith : lam₁ * o 0 ≤ 0) hgt
    exact le_antisymm hle (hs1 hlt)
  · have hle : lam₂ ≤ 0 := nonpos_of_mul_nonpos_left (by linarith : lam₂ * o 1 ≤ 0) hgt
    exact le_antisymm hle (hs2 hlt)

/-- Complementary slackness and multiplier nonnegativity for
`![lam₁, lam₂] ∈ normalConeBox η ζ o`: plugging `![0, o 1]` gives `0 ≤ lam₁ * o 0` (hence
`0 ≤ lam₁` when `0 < o 0` and exact complementary slackness `lam₁ * (η - o 0) = 0`), and
`lam₁ = 0` when `o 0 ∈ Set.Ioo 0 η`. -/
theorem mem_normalConeBox_complementary_slackness {η ζ lam₁ lam₂ : ℝ} {o : Fin 2 → ℝ}
    (ho0 : o 0 ∈ Set.Icc 0 η) (ho1 : o 1 ∈ Set.Icc 0 ζ)
    (hmem : ![lam₁, lam₂] ∈ normalConeBox η ζ o) :
    0 ≤ lam₁ * o 0 ∧ 0 ≤ lam₂ * o 1 ∧
      lam₁ * (η - o 0) ≤ 0 ∧ lam₂ * (ζ - o 1) ≤ 0 ∧
      (0 < o 0 → 0 ≤ lam₁ ∧ lam₁ * (η - o 0) = 0) ∧
      (0 < o 1 → 0 ≤ lam₂ ∧ lam₂ * (ζ - o 1) = 0) ∧
      (o 0 ∈ Set.Ioo 0 η → lam₁ = 0) ∧ (o 1 ∈ Set.Ioo 0 ζ → lam₂ = 0) := by
  have hη : 0 ≤ η := ho0.1.trans ho0.2
  have hζ : 0 ≤ ζ := ho1.1.trans ho1.2
  have h1_0 := hmem ![0, o 1] ⟨le_rfl, hη⟩ ho1
  have h2_0 := hmem ![o 0, 0] ho0 ⟨le_rfl, hζ⟩
  have h1_η := hmem ![η, o 1] ⟨hη, le_rfl⟩ ho1
  have h2_ζ := hmem ![o 0, ζ] ho0 ⟨hζ, le_rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero,
    add_zero, zero_add, zero_sub] at h1_0 h2_0 h1_η h2_ζ
  have hp1 : 0 ≤ lam₁ * o 0 := by linarith
  have hp2 : 0 ≤ lam₂ * o 1 := by linarith
  have hn1 : lam₁ * (η - o 0) ≤ 0 := by linarith
  have hn2 : lam₂ * (ζ - o 1) ≤ 0 := by linarith
  have hcs1 : 0 < o 0 → 0 ≤ lam₁ ∧ lam₁ * (η - o 0) = 0 := fun hpos ↦ by
    have hl : 0 ≤ lam₁ := nonneg_of_mul_nonneg_left hp1 hpos
    exact ⟨hl, le_antisymm hn1 (mul_nonneg hl (sub_nonneg.mpr ho0.2))⟩
  have hcs2 : 0 < o 1 → 0 ≤ lam₂ ∧ lam₂ * (ζ - o 1) = 0 := fun hpos ↦ by
    have hl : 0 ≤ lam₂ := nonneg_of_mul_nonneg_left hp2 hpos
    exact ⟨hl, le_antisymm hn2 (mul_nonneg hl (sub_nonneg.mpr ho1.2))⟩
  refine ⟨hp1, hp2, hn1, hn2, hcs1, hcs2, fun ⟨hgt, hlt⟩ ↦ ?_, fun ⟨hgt, hlt⟩ ↦ ?_⟩
  · exact (mul_eq_zero.mp (hcs1 hgt).2).resolve_right (sub_ne_zero.mpr hlt.ne')
  · exact (mul_eq_zero.mp (hcs2 hgt).2).resolve_right (sub_ne_zero.mpr hlt.ne')

end NormalConeAndExtremality

end Papers.arxiv_2408_02701
