module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hladký, Daniel Iľkovič, Jared León,
   Xichao Shu, "On Cospectral Graphons", arXiv:2411.13229v2, https://arxiv.org/abs/2411.13229v2,
   DOI: https://doi.org/10.37236/13768. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.Approximation
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Papers.arxiv_2411_13229.Defs

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Cospectral Inapproximability of Graphons

This module formalizes Section 4 (together with the positive cycle-continuity inheritance principle
from Section 1 and the finite-graph trace-cycle bridge from Sections 1--2) of *On cospectral
graphons* (`arXiv:2411.13229`, 2026-01-09, EJC DOI `10.37236/13768`):

1. **Hladký--Hng fractional isomorphism approximation**:
   - Simultaneous finite fractionally isomorphic graph approximation (`thm_hladky_hng_general`,
     `thm_hladky_hng`) proved unconditionally under standard Lean axioms.
2. **Preparatory cut-distance inequality and `{0, 1}`-valued non-approximation**:
   - Measure-preserving pullback invariance and rectangle bound $S = T = [0, 1]$ against the cut
     norm (`integral_sub_eq_and_le_cutNorm_of_measurePreserving`).
   - Cut-distance $L^1$-comparison inequalities (`graphonL1Norm_sub_le_cutDist`,
     `integral_sub_le_cutDist`, `sub_cutDist_le_graphonL1Norm`, `graphonL1Norm_le_add_cutDist`)
     and Parseval incompatibility for $\{0, 1\}$-valued approximations of graphons with distinct
     $L^1$-norms (`prop_dist_norm_not_approx_general`, `prop_dist_norm_not_approx_of_ne`,
     `prop_dist_norm_not_approx`).
3. **Finite-graph cospectrality and limit inheritance**:
   - Identification of cycle homomorphism density $t(C_k, W_G)$ ($k \ge 3$) with
     $\mathrm{tr}(A_G^k) / n^k$ (`homDensity_cycleGraph_finiteGraphGraphon_eq_trace`).
   - Lifting of finite-graph cospectrality `G.AreCospectral H` to graphon cospectrality
     `AreCospectral (finiteGraphGraphon G) (finiteGraphGraphon H)`
     (`areCospectral_finiteGraphGraphon_of_areCospectral`) and passage to cut-distance limits
     (`areCospectral_of_tendsto_cutDist`, `areCospectral_of_tendstoGraphSequence`).
4. **Explicit cospectral inapproximable pair on $[0, 1]^2$**:
   - Construction of $U \equiv 1 / 2$ (`constHalfGraphon`) and
     $W(x, y) = \mathbf{1}_{[0, 1/2]}(x)\,\mathbf{1}_{[0, 1/2]}(y)$ (`topLeftQuarterGraphon`),
     verification of the rank-one eigenvector $\mathbf{1}_{[0, 1/2]} \in L^2([0, 1])$
     (`indicatorHalfLp`, `integralCLM_topLeftQuarterGraphon_apply`,
     `integralCLM_topLeftQuarterGraphon_indicatorHalfLp`,
     `integralCLM_topLeftQuarterGraphon_eq_zero_of_mem_orthogonal`), spectral multiplicities
     `specMult = {1/2 : 1}`, $L^1$-norms $1/2 \neq 1/4$, and eventual non-cospectrality of any
     converging finite-graph sequences (`thm_cospectralinaproximable`).
5. **Open problem and intended-domain non-vacuity witnesses**:
   - Predicate `CanBeCospectrallyApproximated` and the open equal-$L^1$ cospectral
     inapproximability problem `equalL1CospectralInapproximabilityProblem`, together with negative
     and positive witnesses (`not_canBeCospectrallyApproximated_constHalf_topLeftQuarter`,
     `exists_tendstoGraphSequence`, `canBeCospectrallyApproximated_self`, and the explicit
     deterministic sequence `halfCliqueGraph` converging to `topLeftQuarterGraphon`).

## Main declarations

- `Papers.«arxiv-2411.13229».thm_hladky_hng_general`,
  `Papers.«arxiv-2411.13229».thm_hladky_hng`.
- `Papers.«arxiv-2411.13229».integral_sub_eq_and_le_cutNorm_of_measurePreserving`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_sub_le_cutDist`,
  `Papers.«arxiv-2411.13229».integral_sub_le_cutDist`,
  `Papers.«arxiv-2411.13229».sub_cutDist_le_graphonL1Norm`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_le_add_cutDist`,
  `Papers.«arxiv-2411.13229».prop_dist_norm_not_approx_general`,
  `Papers.«arxiv-2411.13229».prop_dist_norm_not_approx_of_ne`,
  `Papers.«arxiv-2411.13229».prop_dist_norm_not_approx`.
- `Papers.«arxiv-2411.13229».homDensity_cycleGraph_finiteGraphGraphon_eq_trace`,
  `Papers.«arxiv-2411.13229».areCospectral_finiteGraphGraphon_of_areCospectral`,
  `Papers.«arxiv-2411.13229».areCospectral_of_tendsto_cutDist`,
  `Papers.«arxiv-2411.13229».areCospectral_of_tendstoGraphSequence`.
- `Papers.«arxiv-2411.13229».constHalfGraphon`,
  `Papers.«arxiv-2411.13229».topLeftQuarterGraphon`,
  `Papers.«arxiv-2411.13229».indicatorHalfLp`,
  `Papers.«arxiv-2411.13229».specMult_constHalfGraphon`,
  `Papers.«arxiv-2411.13229».specMult_topLeftQuarterGraphon`,
  `Papers.«arxiv-2411.13229».areCospectral_constHalf_topLeftQuarter`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_constHalfGraphon`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_topLeftQuarterGraphon`,
  `Papers.«arxiv-2411.13229».thm_cospectralinaproximable`.
- `Papers.«arxiv-2411.13229».CanBeCospectrallyApproximated`,
  `Papers.«arxiv-2411.13229».equalL1CospectralInapproximabilityProblem`,
  `Papers.«arxiv-2411.13229».not_canBeCospectrallyApproximated_constHalf_topLeftQuarter`,
  `Papers.«arxiv-2411.13229».exists_tendstoGraphSequence`,
  `Papers.«arxiv-2411.13229».exists_tendstoGraphSequence_constHalf`,
  `Papers.«arxiv-2411.13229».exists_tendstoGraphSequence_topLeftQuarter`,
  `Papers.«arxiv-2411.13229».canBeCospectrallyApproximated_self`,
  `Papers.«arxiv-2411.13229».halfCliqueGraph`,
  `Papers.«arxiv-2411.13229».tendstoGraphSequence_halfCliqueGraph`.

## Source correspondence

- `main.tex` (`arXiv:2411.13229`, 2026-01-09):
  - Section `\label{sec:Intro}` (cycle-trace relation $\hom(C_k, G) = \mathrm{tr}(A_G^k)$ and
    inheritance of cospectrality under graph sequence convergence):
    `homDensity_cycleGraph_finiteGraphGraphon_eq_trace`,
    `areCospectral_finiteGraphGraphon_of_areCospectral`,
    `areCospectral_of_tendsto_cutDist`, `areCospectral_of_tendstoGraphSequence`.
  - Section 4, cited Theorem 4 (Hladký--Hng fractional isomorphism approximation):
    `thm_hladky_hng_general`, `thm_hladky_hng`.
  - Section 4, Theorem `\label{thm:cospectralinaproximable}` and eigenvector discussion:
    `constHalfGraphon`, `topLeftQuarterGraphon`, `indicatorHalfLp`,
    `specMult_constHalfGraphon`, `specMult_topLeftQuarterGraphon`,
    `areCospectral_constHalf_topLeftQuarter`, `thm_cospectralinaproximable`.
  - Section 4, Proposition `\label{prop:dist_norm_not_approx}` and `\eqref{eq:prerp}`:
    `integral_sub_eq_and_le_cutNorm_of_measurePreserving`,
    `graphonL1Norm_sub_le_cutDist`, `integral_sub_le_cutDist`,
    `prop_dist_norm_not_approx_general`, `prop_dist_norm_not_approx_of_ne`,
    `prop_dist_norm_not_approx`.
  - Section 4, Problem (equal-$L^1$ cospectral inapproximability):
    `CanBeCospectrallyApproximated`, `equalL1CospectralInapproximabilityProblem`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.DenseGraphLimits DenseGraphLimits

open scoped ENNReal InnerProductSpace Submodule Topology unitInterval

namespace Papers.arxiv_2411_13229

/-! ### 0. Hladký--Hng fractional isomorphism approximation -/

section HladkyHng

/-- **Hladký--Hng theorem (general probability carriers)**: if two graphons `U` and `W` are
fractionally isomorphic, then there exist sequences of finite simple graphs `G n` and `H n` on
the same vertex set `Fin (v n)` converging to `U` and `W` respectively such that `G n` and `H n`
are fractionally isomorphic for every `n`. -/
theorem thm_hladky_hng_general
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (hUW : AreFractionallyIsomorphic U W) :
    ∃ (v : ℕ → ℕ) (G H : ∀ n : ℕ, SimpleGraph (Fin (v n)))
      (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
      TendstoGraphSequence G U ∧ TendstoGraphSequence H W ∧
        ∀ n : ℕ, (G n).AreFractionallyIsomorphic (H n) := by
  obtain ⟨v, G, H, instG, instH, hv, hGU, hHW, hGH⟩ := hUW.exists_tendsto_graphs
  exact ⟨v, G, H, instG, instH,
    (tendstoGraphSequence_iff G U).2 ⟨hGU, hv⟩,
    (tendstoGraphSequence_iff H W).2 ⟨hHW, hv⟩,
    hGH⟩

/-- **Hladký--Hng theorem on `[0, 1]^2`**: if two graphons `U` and `W` on `([0, 1], volume)` are
fractionally isomorphic, then there exist sequences of fractionally isomorphic finite simple graphs
converging to `U` and `W` respectively. -/
theorem thm_hladky_hng {U W : Graphon I (volume : Measure I)}
    (hUW : AreFractionallyIsomorphic U W) :
    ∃ (v : ℕ → ℕ) (G H : ∀ n : ℕ, SimpleGraph (Fin (v n)))
      (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
      TendstoGraphSequence G U ∧ TendstoGraphSequence H W ∧
        ∀ n : ℕ, (G n).AreFractionallyIsomorphic (H n) :=
  thm_hladky_hng_general hUW

end HladkyHng

/-! ### 1. Preparatory cut-distance inequalities and `{0, 1}`-valued non-approximation -/

section DistNormNotApprox

/-- For graphons $U, U'$ on $([0, 1], \mathrm{volume})$ and any measure-preserving map
$\varphi \colon [0, 1] \to [0, 1]$, pulling $U$ back along $\varphi$ preserves the integral of
$U - U'$ and bounds it above by the cut norm $d_\square(U^\varphi, U')$ via the rectangle choice
$S = T = [0, 1]$. -/
theorem integral_sub_eq_and_le_cutNorm_of_measurePreserving
    (U U' : Graphon I (volume : Measure I)) {φ : I → I}
    (hφ : MeasurePreserving φ (volume : Measure I) (volume : Measure I)) :
    (∫ p : I × I, (U p.1 p.2 - U' p.1 p.2) ∂((volume : Measure I).prod volume) =
        ∫ p : I × I, ((U.comap φ hφ.measurable volume) p.1 p.2 - U' p.1 p.2)
          ∂((volume : Measure I).prod volume)) ∧
      ∫ p : I × I, ((U.comap φ hφ.measurable volume) p.1 p.2 - U' p.1 p.2)
          ∂((volume : Measure I).prod volume) ≤
        cutNorm (volume : Measure I)
          ((U.comap φ hφ.measurable volume).toSymmKernel - U'.toSymmKernel) := by
  let Uφ : Graphon I (volume : Measure I) := U.comap φ hφ.measurable volume
  have hintU : Integrable (fun p : I × I ↦ U p.1 p.2) ((volume : Measure I).prod volume) :=
    integrable_edge_integrand U
  have hintU' : Integrable (fun p : I × I ↦ U' p.1 p.2) ((volume : Measure I).prod volume) :=
    integrable_edge_integrand U'
  have hintUφ : Integrable (fun p : I × I ↦ Uφ p.1 p.2) ((volume : Measure I).prod volume) :=
    integrable_edge_integrand Uφ
  have hcomp :
      ∫ p : I × I, Uφ p.1 p.2 ∂((volume : Measure I).prod volume) =
        ∫ p : I × I, U p.1 p.2 ∂((volume : Measure I).prod volume) := by
    rw [← homDensity_top_fin_two Uφ, ← homDensity_top_fin_two U]
    exact homDensity_comap (⊤ : SimpleGraph (Fin 2)) U hφ
  refine ⟨?_, ?_⟩
  · rw [integral_sub hintU hintU', integral_sub hintUφ hintU', hcomp]
  · let K : SymmKernel I (volume : Measure I) := Uφ.toSymmKernel - U'.toSymmKernel
    have hrect :
        ∫ p : I × I, (Uφ p.1 p.2 - U' p.1 p.2) ∂((volume : Measure I).prod volume) =
          K.rectIntegral volume Set.univ Set.univ := by
      rw [K.rectIntegral_univ_univ]
      rfl
    rw [hrect]
    exact (le_abs_self _).trans (abs_rectIntegral_le_cutNorm volume K Set.univ Set.univ)

/-- Cross-carrier $L^1$ difference bound: $\|U\|_1 - \|U'\|_1 \le \delta_\square(U, U')$. -/
theorem graphonL1Norm_sub_le_cutDist
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (U' : Graphon Ω₂ μ₂) :
    graphonL1Norm U - graphonL1Norm U' ≤ cutDist U U' :=
  (le_abs_self _).trans (abs_graphonL1Norm_sub_le_cutDist U U')

/-- Preparatory cut-distance integral inequality on $([0, 1], \mathrm{volume})$:
$\int_{[0, 1]^2} (U(x, y) - U'(x, y))\,dx\,dy \le \delta_\square(U, U')$. -/
theorem integral_sub_le_cutDist (U U' : Graphon I (volume : Measure I)) :
    ∫ p : I × I, (U p.1 p.2 - U' p.1 p.2) ∂((volume : Measure I).prod volume) ≤
      cutDist U U' := by
  rw [integral_sub (integrable_edge_integrand U) (integrable_edge_integrand U'),
    ← graphonL1Norm_eq_integral U, ← graphonL1Norm_eq_integral U']
  exact graphonL1Norm_sub_le_cutDist U U'

/-- Lower bound on the $L^1$-norm of an approximating graphon:
$\|U\|_1 - \delta_\square(U, U') \le \|U'\|_1$. -/
theorem sub_cutDist_le_graphonL1Norm
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (U' : Graphon Ω₂ μ₂) :
    graphonL1Norm U - cutDist U U' ≤ graphonL1Norm U' := by
  linarith [graphonL1Norm_sub_le_cutDist U U']

/-- Upper bound on the $L^1$-norm of an approximating graphon:
$\|W'\|_1 \le \|W\|_1 + \delta_\square(W, W')$. -/
theorem graphonL1Norm_le_add_cutDist
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (W : Graphon Ω₁ μ₁) (W' : Graphon Ω₂ μ₂) :
    graphonL1Norm W' ≤ graphonL1Norm W + cutDist W W' := by
  have h := graphonL1Norm_sub_le_cutDist W' W
  rw [cutDist_comm] at h
  linarith

/-- Cross-carrier non-cospectrality of almost-everywhere $\{0, 1\}$-valued approximations to two
graphons $U$ and $W$ at cut distance strictly below $(\|U\|_1 - \|W\|_1) / 2$. -/
theorem prop_dist_norm_not_approx_general
    {Ω₁ Ω₂ Ω₁' Ω₂' : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂']
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₁' : Measure Ω₁'} {μ₂' : Measure Ω₂'}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₁'] [IsProbabilityMeasure μ₂']
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) (U' : Graphon Ω₁' μ₁') (W' : Graphon Ω₂' μ₂')
    (hU' : ∀ᵐ p : Ω₁' × Ω₁' ∂(μ₁'.prod μ₁'), U' p.1 p.2 = 0 ∨ U' p.1 p.2 = 1)
    (hW' : ∀ᵐ p : Ω₂' × Ω₂' ∂(μ₂'.prod μ₂'), W' p.1 p.2 = 0 ∨ W' p.1 p.2 = 1)
    (hdU : cutDist U U' < (graphonL1Norm U - graphonL1Norm W) / 2)
    (hdW : cutDist W W' < (graphonL1Norm U - graphonL1Norm W) / 2) :
    ¬ AreCospectral U' W' := by
  have hU'_l2 : graphonL1Norm U - cutDist U U' ≤ l2sq μ₁' U'.toSymmKernel := by
    rw [l2sq_eq_graphonL1Norm_of_ae_zero_one U' hU']
    exact sub_cutDist_le_graphonL1Norm U U'
  have hW'_l2 : l2sq μ₂' W'.toSymmKernel ≤ graphonL1Norm W + cutDist W W' := by
    rw [l2sq_eq_graphonL1Norm_of_ae_zero_one W' hW']
    exact graphonL1Norm_le_add_cutDist W W'
  have hlt : l2sq μ₂' W'.toSymmKernel < l2sq μ₁' U'.toSymmKernel := by
    linarith
  intro hcospec
  exact hlt.ne hcospec.symm.l2sq_eq

/-- Symmetric cross-carrier non-cospectrality for graphons with distinct $L^1$-norms: any two
almost-everywhere $\{0, 1\}$-valued graphons within $|\|U\|_1 - \|W\|_1| / 2$ of $U$ and $W$
($\|U\|_1 \neq \|W\|_1$) are not cospectral. -/
theorem prop_dist_norm_not_approx_of_ne
    {Ω₁ Ω₂ Ω₁' Ω₂' : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂']
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₁' : Measure Ω₁'} {μ₂' : Measure Ω₂'}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₁'] [IsProbabilityMeasure μ₂']
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) (U' : Graphon Ω₁' μ₁') (W' : Graphon Ω₂' μ₂')
    (hL1 : graphonL1Norm U ≠ graphonL1Norm W)
    (hU' : ∀ᵐ p : Ω₁' × Ω₁' ∂(μ₁'.prod μ₁'), U' p.1 p.2 = 0 ∨ U' p.1 p.2 = 1)
    (hW' : ∀ᵐ p : Ω₂' × Ω₂' ∂(μ₂'.prod μ₂'), W' p.1 p.2 = 0 ∨ W' p.1 p.2 = 1)
    (hdU : cutDist U U' < |graphonL1Norm U - graphonL1Norm W| / 2)
    (hdW : cutDist W W' < |graphonL1Norm U - graphonL1Norm W| / 2) :
    ¬ AreCospectral U' W' := by
  rcases lt_or_gt_of_ne hL1 with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hdU hdW
    intro hcospec
    exact prop_dist_norm_not_approx_general W U W' U' hW' hU' hdW hdU hcospec.symm
  · rw [abs_of_pos (sub_pos.2 hgt)] at hdU hdW
    exact prop_dist_norm_not_approx_general U W U' W' hU' hW' hdU hdW

/-- Two $\{0, 1\}$-valued graphons $U', W'$ on $[0, 1]^2$ within cut distance
$(\|U\|_1 - \|W\|_1) / 2$ of graphons $U, W$ satisfying $\|W\|_1 < \|U\|_1$ cannot be cospectral.
-/
theorem prop_dist_norm_not_approx (U W U' W' : Graphon I (volume : Measure I))
    (hL1 : graphonL1Norm W < graphonL1Norm U)
    (hU' : IsZeroOneValued U') (hW' : IsZeroOneValued W')
    (hdU : cutDist U U' < (graphonL1Norm U - graphonL1Norm W) / 2)
    (hdW : cutDist W W' < (graphonL1Norm U - graphonL1Norm W) / 2) :
    ¬ AreCospectral U' W' := by
  have habs : |graphonL1Norm U - graphonL1Norm W| = graphonL1Norm U - graphonL1Norm W :=
    abs_of_pos (sub_pos.2 hL1)
  exact prop_dist_norm_not_approx_of_ne U W U' W' hL1.ne'
    (ae_of_all _ fun p ↦ (isZeroOneValued_iff U').1 hU' p.1 p.2)
    (ae_of_all _ fun p ↦ (isZeroOneValued_iff W').1 hW' p.1 p.2)
    (habs.symm ▸ hdU) (habs.symm ▸ hdW)

end DistNormNotApprox

/-! ### 2. Finite-graph cospectrality to graphon cospectrality and limit inheritance -/

section FiniteGraphCospectrality

private lemma pathChain_finiteGraphGraphonOnFin {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∀ (m : ℕ) (i j : Fin n),
      (finiteGraphGraphonOnFin G).toSymmKernel.pathChain m i j =
        ((G.adjMatrix ℝ) ^ (m + 1)) i j / (n : ℝ) ^ m
  | 0, i, j => by
    simp [SymmKernel.pathChain_zero, finiteGraphGraphonOnFin_apply, SimpleGraph.adjMatrix_apply]
  | m + 1, i, j => by
    let K := (finiteGraphGraphonOnFin G).toSymmKernel
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    rw [SymmKernel.pathChain_succ, TauCeti.Probability.integral_uniformOn_univ,
      Fintype.card_fin, smul_eq_mul]
    have hsum :
        (∑ z : Fin n, K i z * K.pathChain m z j) =
          (((G.adjMatrix ℝ) ^ (m + 2)) i j) / (n : ℝ) ^ m := by
      calc
        (∑ z : Fin n, K i z * K.pathChain m z j)
            = ∑ z : Fin n,
                G.adjMatrix ℝ i z * (((G.adjMatrix ℝ) ^ (m + 1)) z j / (n : ℝ) ^ m) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [pathChain_finiteGraphGraphonOnFin G m z j]
              congr 1
              simp [K, finiteGraphGraphonOnFin_apply, SimpleGraph.adjMatrix_apply]
        _ = (∑ z : Fin n, G.adjMatrix ℝ i z * ((G.adjMatrix ℝ) ^ (m + 1)) z j) /
              (n : ℝ) ^ m := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun z _ ↦ (mul_div_assoc _ _ _).symm
        _ = ((G.adjMatrix ℝ * (G.adjMatrix ℝ) ^ (m + 1)) i j) / (n : ℝ) ^ m := by
              rw [Matrix.mul_apply]
        _ = (((G.adjMatrix ℝ) ^ (m + 2)) i j) / (n : ℝ) ^ m := by
              rw [← pow_succ']
    rw [hsum]
    field_simp [hn]
    ring

/-- For a nonempty finite simple graph $G$ on `Fin n` and every cycle length $k \ge 3$, the cycle
homomorphism density of its step graphon $W_G$ equals $\mathrm{tr}(A_G^k) / n^k$. -/
theorem homDensity_cycleGraph_finiteGraphGraphon_eq_trace {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    homDensity (SimpleGraph.cycleGraph k) (finiteGraphGraphon G) =
      ((G.adjMatrix ℝ) ^ k).trace / (n : ℝ) ^ k := by
  have : NeZero n := ⟨hn.ne'⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hcospec : AreCospectral (finiteGraphGraphon G) (finiteGraphGraphonOnFin G) := by
    rw [finiteGraphGraphon_eq_comap G]
    exact areCospectral_comap (finiteGraphGraphonOnFin G)
      TauCeti.unitInterval.measurePreserving_cellFin
  rw [hcospec.homDensity_cycleGraph_eq hk]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  let K := (finiteGraphGraphonOnFin G).toSymmKernel
  rw [← kernelHomDensity_toSymmKernel, kernelHomDensity_cycleGraph_eq_inner_iteratedKernelL2 K m,
    K.inner_toLp_iteratedKernelL2_eq_integral_pathChain (m + 1)]
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, K i j * K.pathChain (m + 1) i j) =
        ((G.adjMatrix ℝ) ^ (m + 3)).trace / (n : ℝ) ^ (m + 1) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, K i j * K.pathChain (m + 1) i j)
          = ∑ i : Fin n, ∑ j : Fin n,
              G.adjMatrix ℝ i j * (((G.adjMatrix ℝ) ^ (m + 2)) j i / (n : ℝ) ^ (m + 1)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [K.pathChain_symm (m + 1) i j, pathChain_finiteGraphGraphonOnFin G (m + 1) j i]
            congr 1
            simp [K, finiteGraphGraphonOnFin_apply, SimpleGraph.adjMatrix_apply]
      _ = (∑ i : Fin n, ∑ j : Fin n, G.adjMatrix ℝ i j * ((G.adjMatrix ℝ) ^ (m + 2)) j i) /
            (n : ℝ) ^ (m + 1) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
      _ = (∑ i : Fin n, (G.adjMatrix ℝ * (G.adjMatrix ℝ) ^ (m + 2)) i i) /
            (n : ℝ) ^ (m + 1) := by
            simp_rw [Matrix.mul_apply]
      _ = ((G.adjMatrix ℝ) ^ (m + 3)).trace / (n : ℝ) ^ (m + 1) := by
            rw [← pow_succ', Matrix.trace]
            rfl
  rw [hsum]
  field_simp [hnR]
  ring

/-- Cospectral finite simple graphs induce cospectral graphons on $([0, 1], \mathrm{volume})$. -/
theorem areCospectral_finiteGraphGraphon_of_areCospectral {v w : ℕ}
    {G : SimpleGraph (Fin v)} {H : SimpleGraph (Fin w)}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.AreCospectral H) :
    AreCospectral (finiteGraphGraphon G) (finiteGraphGraphon H) := by
  have hcard : v = w := by simpa using h.card_eq
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · subst hcard
    rw [finiteGraphGraphon_eq_const_zero G, finiteGraphGraphon_eq_const_zero H]
    exact AreCospectral.refl _
  · have hw : 0 < w := hcard ▸ hv
    rw [areCospectral_def]
    intro k hk
    rw [homDensity_cycleGraph_finiteGraphGraphon_eq_trace hv G hk,
      homDensity_cycleGraph_finiteGraphGraphon_eq_trace hw H hk,
      h.trace_adjMatrix_pow_eq k, hcard]

/-- Continuity inheritance of cospectrality along cut-distance-convergent graphon sequences: if
$\delta_\square(U_n, U) \to 0$, $\delta_\square(W_n, W) \to 0$, and $U_n, W_n$ are eventually
cospectral, then $U$ and $W$ are cospectral. -/
theorem areCospectral_of_tendsto_cutDist
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Ω₁' Ω₂' : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁' n)] [∀ n, MeasurableSpace (Ω₂' n)]
    {μ₁' : ∀ n, Measure (Ω₁' n)} {μ₂' : ∀ n, Measure (Ω₂' n)}
    [∀ n, IsProbabilityMeasure (μ₁' n)] [∀ n, IsProbabilityMeasure (μ₂' n)]
    {Useq : ∀ n, Graphon (Ω₁' n) (μ₁' n)} {Wseq : ∀ n, Graphon (Ω₂' n) (μ₂' n)}
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (hU : Tendsto (fun n ↦ cutDist (Useq n) U) atTop (𝓝 0))
    (hW : Tendsto (fun n ↦ cutDist (Wseq n) W) atTop (𝓝 0))
    (hcospec : ∀ᶠ n in atTop, AreCospectral (Useq n) (Wseq n)) :
    AreCospectral U W := by
  rw [areCospectral_def]
  intro k hk
  let c : ℝ := ((SimpleGraph.cycleGraph k).edgeFinset.card : ℝ)
  have htU : Tendsto (fun n ↦ homDensity (SimpleGraph.cycleGraph k) (Useq n)) atTop
      (𝓝 (homDensity (SimpleGraph.cycleGraph k) U)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hU.const_mul c)
    rw [Real.norm_eq_abs]
    exact abs_homDensity_sub_le_cutDist (SimpleGraph.cycleGraph k) (Useq n) U
  have htW : Tendsto (fun n ↦ homDensity (SimpleGraph.cycleGraph k) (Wseq n)) atTop
      (𝓝 (homDensity (SimpleGraph.cycleGraph k) W)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hW.const_mul c)
    rw [Real.norm_eq_abs]
    exact abs_homDensity_sub_le_cutDist (SimpleGraph.cycleGraph k) (Wseq n) W
  have heq :
      (fun n ↦ homDensity (SimpleGraph.cycleGraph k) (Useq n)) =ᶠ[atTop]
        fun n ↦ homDensity (SimpleGraph.cycleGraph k) (Wseq n) :=
    hcospec.mono fun n hn ↦ hn.homDensity_cycleGraph_eq hk
  exact tendsto_nhds_unique (htU.congr' heq) htW

/-- If finite-graph sequences $(G_n)_n$ and $(H_n)_n$ converge to graphons $U$ and $W$ and
$G_n, H_n$ are eventually cospectral, then $U$ and $W$ are cospectral. -/
theorem areCospectral_of_tendstoGraphSequence
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {v w : ℕ → ℕ} {G : ∀ n : ℕ, SimpleGraph (Fin (v n))}
    {H : ∀ n : ℕ, SimpleGraph (Fin (w n))}
    [∀ n : ℕ, DecidableRel (G n).Adj] [∀ n : ℕ, DecidableRel (H n).Adj]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (hG : TendstoGraphSequence G U) (hH : TendstoGraphSequence H W)
    (hcospec : ∀ᶠ n in atTop, (G n).AreCospectral (H n)) :
    AreCospectral U W :=
  areCospectral_of_tendsto_cutDist ((tendstoGraphSequence_iff G U).1 hG).1
    ((tendstoGraphSequence_iff H W).1 hH).1
    (hcospec.mono fun _ hn ↦ areCospectral_finiteGraphGraphon_of_areCospectral hn)

end FiniteGraphCospectrality

/-! ### 3. Explicit inapproximable cospectral pair on `[0, 1]^2` -/

section ExplicitInapproximablePair

private def halfUnit : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := rfl

private lemma mem_Iic_halfUnit_iff (x : I) : x ∈ Set.Iic halfUnit ↔ (x : ℝ) ≤ 1 / 2 :=
  Subtype.coe_le_coe.symm

private lemma volume_real_Iic_halfUnit : (volume : Measure I).real (Set.Iic halfUnit) = 1 / 2 := by
  rw [measureReal_def, unitInterval.volume_Iic, coe_halfUnit, ENNReal.toReal_ofReal (by norm_num)]

/-- The constant half-density graphon $U(x, y) = 1 / 2$ on $([0, 1], \mathrm{volume})$. -/
def constHalfGraphon : Graphon I (volume : Measure I) :=
  Graphon.const volume ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `Papers.«arxiv-2411.13229».constHalfGraphon`. -/
theorem constHalfGraphon_def :
    constHalfGraphon = Graphon.const volume ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [constHalfGraphon]

@[simp]
theorem constHalfGraphon_apply (x y : I) : constHalfGraphon x y = 1 / 2 := by
  rw [constHalfGraphon_def, Graphon.const_apply]

/-- The top-left quarter-square graphon
$W(x, y) = \mathbf{1}_{x \in [0, 1/2]} \cdot \mathbf{1}_{y \in [0, 1/2]}$ on
$([0, 1], \mathrm{volume})$. -/
def topLeftQuarterGraphon : Graphon I (volume : Measure I) where
  toFun x y := if (x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2 then 1 else 0
  symm' x y := by simp only [and_comm]
  meas' := by
    have hset : MeasurableSet {p : I × I | (p.1 : ℝ) ≤ 1 / 2 ∧ (p.2 : ℝ) ≤ 1 / 2} :=
      ((isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).measurableSet
    exact Measurable.ite hset measurable_const measurable_const
  bdd' := ⟨1, fun x y ↦ by split_ifs <;> norm_num⟩
  mem01' x y := by split_ifs <;> simp

/-- Definitional unfolding of `Papers.«arxiv-2411.13229».topLeftQuarterGraphon`. -/
theorem topLeftQuarterGraphon_def (x y : I) :
    topLeftQuarterGraphon x y = if (x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2 then 1 else 0 := by
  rw [topLeftQuarterGraphon]
  rfl

@[simp]
theorem topLeftQuarterGraphon_apply (x y : I) :
    topLeftQuarterGraphon x y = if (x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2 then 1 else 0 :=
  topLeftQuarterGraphon_def x y

/-- Product-of-indicators representation
$W(x, y) = \mathbf{1}_{[0, 1/2]}(x)\,\mathbf{1}_{[0, 1/2]}(y)$ on $[0, 1]^2$. -/
theorem topLeftQuarterGraphon_eq_indicator_mul (x y : I) :
    topLeftQuarterGraphon x y =
      (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (x : ℝ) *
        (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y : ℝ) := by
  rw [topLeftQuarterGraphon_apply, Set.indicator_apply, Set.indicator_apply]
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hy0 : 0 ≤ (y : ℝ) := y.2.1
  by_cases hx : (x : ℝ) ≤ 1 / 2 <;> by_cases hy : (y : ℝ) ≤ 1 / 2
  · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx0, hx⟩, ite_eq_left ⟨hy0, hy⟩]; simp
  · rw [ite_eq_right (not_and_of_not_right _ hy), ite_eq_left ⟨hx0, hx⟩,
      ite_eq_right (fun h ↦ hy h.2), mul_zero]
  · rw [ite_eq_right (not_and_of_not_left _ hx), ite_eq_right (fun h ↦ hx h.2), zero_mul]
  · rw [ite_eq_right (not_and_of_not_left _ hx), ite_eq_right (fun h ↦ hx h.2), zero_mul]

private lemma topLeftQuarterGraphon_eq_indicator_Iic_mul (x y : I) :
    topLeftQuarterGraphon x y =
      (Set.Iic halfUnit).indicator 1 x * (Set.Iic halfUnit).indicator 1 y := by
  rw [topLeftQuarterGraphon_apply, Set.indicator_apply, Set.indicator_apply]
  by_cases hx : (x : ℝ) ≤ 1 / 2 <;> by_cases hy : (y : ℝ) ≤ 1 / 2
  · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ((mem_Iic_halfUnit_iff x).2 hx),
      ite_eq_left ((mem_Iic_halfUnit_iff y).2 hy)]; simp
  · rw [ite_eq_right (not_and_of_not_right _ hy), ite_eq_left ((mem_Iic_halfUnit_iff x).2 hx),
      ite_eq_right (fun h ↦ hy ((mem_Iic_halfUnit_iff y).1 h)), mul_zero]
  · rw [ite_eq_right (not_and_of_not_left _ hx),
      ite_eq_right (fun h ↦ hx ((mem_Iic_halfUnit_iff x).1 h)), zero_mul]
  · rw [ite_eq_right (not_and_of_not_left _ hx),
      ite_eq_right (fun h ↦ hx ((mem_Iic_halfUnit_iff x).1 h)), zero_mul]

/-- The graphon `topLeftQuarterGraphon` is $\{0, 1\}$-valued. -/
theorem isZeroOneValued_topLeftQuarterGraphon : IsZeroOneValued topLeftQuarterGraphon := by
  rw [isZeroOneValued_iff]
  intro x y
  rw [topLeftQuarterGraphon_apply]
  split_ifs <;> simp

/-- Nonzero spectral multiplicity of `constHalfGraphon`: multiplicity $1$ at $1 / 2$ and $0$
elsewhere. -/
theorem specMult_constHalfGraphon (r : ℝ) :
    constHalfGraphon.toSymmKernel.specMult r = if r = 1 / 2 then 1 else 0 := by
  rw [constHalfGraphon_def]
  exact SymmKernel.specMult_const_half volume r

/-- The $L^2([0, 1])$ equivalence class of the indicator function $\mathbf{1}_{[0, 1/2]}$. -/
def indicatorHalfLp : Lp ℝ 2 (volume : Measure I) :=
  indicatorConstLp 2 (measurableSet_Iic : MeasurableSet (Set.Iic halfUnit))
    (measure_ne_top volume _) (1 : ℝ)

private lemma coeFn_indicatorHalfLp :
    (indicatorHalfLp : I → ℝ) =ᵐ[volume] (Set.Iic halfUnit).indicator 1 :=
  indicatorConstLp_coeFn

private lemma inner_indicatorHalfLp_eq (f : Lp ℝ 2 (volume : Measure I)) :
    ⟪indicatorHalfLp, f⟫_ℝ =
      ∫ y : I, (Set.Iic halfUnit).indicator 1 y * f y ∂(volume : Measure I) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorHalfLp] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared $L^2$-inner-product norm of `indicatorHalfLp`:
$\langle \mathbf{1}_{[0, 1/2]}, \mathbf{1}_{[0, 1/2]} \rangle_{L^2([0, 1])} = 1 / 2$. -/
theorem inner_indicatorHalfLp_self : ⟪indicatorHalfLp, indicatorHalfLp⟫_ℝ = 1 / 2 := by
  rw [inner_indicatorHalfLp_eq]
  have hae :
      (fun y : I ↦ (Set.Iic halfUnit).indicator (1 : I → ℝ) y * indicatorHalfLp y) =ᵐ[volume]
        indicatorHalfLp := by
    filter_upwards [coeFn_indicatorHalfLp] with y hy
    rw [hy]
    by_cases hmem : y ∈ Set.Iic halfUnit <;> simp [Set.indicator, hmem]
  rw [integral_congr_ae hae, indicatorHalfLp, integral_indicatorConstLp, volume_real_Iic_halfUnit,
    smul_eq_mul, mul_one]

/-- The $L^2([0, 1])$ class `indicatorHalfLp` of $\mathbf{1}_{[0, 1/2]}$ is nonzero. -/
theorem indicatorHalfLp_ne_zero : indicatorHalfLp ≠ 0 := by
  intro h0
  have h := inner_indicatorHalfLp_self
  rw [h0, inner_zero_left] at h
  norm_num at h

/-- Rank-one integral operator action of `topLeftQuarterGraphon`: for every $f \in L^2([0, 1])$,
$T_W f = \langle \mathbf{1}_{[0, 1/2]}, f \rangle_{L^2([0, 1])} \cdot \mathbf{1}_{[0, 1/2]}$. -/
theorem integralCLM_topLeftQuarterGraphon_apply (f : Lp ℝ 2 (volume : Measure I)) :
    topLeftQuarterGraphon.toSymmKernel.integralCLM f =
      ⟪indicatorHalfLp, f⟫_ℝ • indicatorHalfLp := by
  refine topLeftQuarterGraphon.toSymmKernel.integralCLM_eq_iff.2 ?_
  have hint : ∀ x : I,
      ∫ y : I, topLeftQuarterGraphon.toSymmKernel x y * f y ∂(volume : Measure I) =
        ⟪indicatorHalfLp, f⟫_ℝ * (Set.Iic halfUnit).indicator 1 x := fun x ↦ by
    have hxy : ∀ y : I,
        topLeftQuarterGraphon.toSymmKernel x y * f y =
          (Set.Iic halfUnit).indicator 1 x * ((Set.Iic halfUnit).indicator 1 y * f y) :=
      fun y ↦ by
        change topLeftQuarterGraphon x y * f y = _
        rw [topLeftQuarterGraphon_eq_indicator_Iic_mul, mul_assoc]
    simp_rw [hxy, integral_const_mul, ← inner_indicatorHalfLp_eq, mul_comm]
  filter_upwards [Lp.coeFn_smul ⟪indicatorHalfLp, f⟫_ℝ indicatorHalfLp,
    coeFn_indicatorHalfLp] with x hx_smul hx_ind
  rw [hint x, hx_smul, Pi.smul_apply, hx_ind, smul_eq_mul]

/-- The indicator $\mathbf{1}_{[0, 1/2]}$ is an eigenvector of `topLeftQuarterGraphon` with
eigenvalue $1 / 2$. -/
theorem integralCLM_topLeftQuarterGraphon_indicatorHalfLp :
    topLeftQuarterGraphon.toSymmKernel.integralCLM indicatorHalfLp =
      (1 / 2 : ℝ) • indicatorHalfLp := by
  rw [integralCLM_topLeftQuarterGraphon_apply, inner_indicatorHalfLp_self]

/-- Every $f \in L^2([0, 1])$ orthogonal to $\mathbf{1}_{[0, 1/2]}$ lies in the kernel of the
integral operator of `topLeftQuarterGraphon`. -/
theorem integralCLM_topLeftQuarterGraphon_eq_zero_of_mem_orthogonal
    {f : Lp ℝ 2 (volume : Measure I)} (hf : f ∈ (ℝ ∙ indicatorHalfLp)ᗮ) :
    topLeftQuarterGraphon.toSymmKernel.integralCLM f = 0 := by
  have horth : ⟪indicatorHalfLp, f⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hf
  rw [integralCLM_topLeftQuarterGraphon_apply, horth, zero_smul]

/-- Nonzero spectral multiplicity of `topLeftQuarterGraphon`: multiplicity $1$ at $1 / 2$ and $0$
elsewhere. -/
theorem specMult_topLeftQuarterGraphon (r : ℝ) :
    topLeftQuarterGraphon.toSymmKernel.specMult r = if r = 1 / 2 then 1 else 0 := by
  let K := topLeftQuarterGraphon.toSymmKernel
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [SymmKernel.specMult_zero, ite_eq_right (by norm_num)]
  · by_cases hr : r = 1 / 2
    · subst hr
      rw [ite_eq_left rfl, K.specMult_of_ne_zero (by norm_num)]
      have heig :
          Module.End.eigenspace (K.integralCLM : Module.End ℝ (Lp ℝ 2 (volume : Measure I)))
              (1 / 2) =
            (ℝ ∙ indicatorHalfLp) := by
        refine le_antisymm (fun u hu ↦ ?_) ?_
        · have hu_eq : K.integralCLM u = (1 / 2 : ℝ) • u := Module.End.mem_eigenspace_iff.1 hu
          rw [integralCLM_topLeftQuarterGraphon_apply] at hu_eq
          have hu_span : u = (2 * ⟪indicatorHalfLp, u⟫_ℝ) • indicatorHalfLp := by
            calc u = (2 : ℝ) • ((1 / 2 : ℝ) • u) := by rw [smul_smul]; norm_num
              _ = (2 : ℝ) • (⟪indicatorHalfLp, u⟫_ℝ • indicatorHalfLp) := by rw [← hu_eq]
              _ = (2 * ⟪indicatorHalfLp, u⟫_ℝ) • indicatorHalfLp := by rw [smul_smul]
          rw [hu_span]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
          exact integralCLM_topLeftQuarterGraphon_indicatorHalfLp
      rw [heig, finrank_span_singleton indicatorHalfLp_ne_zero]
    · rw [ite_eq_right hr, K.specMult_eq_zero_iff]
      refine Or.inr ((Submodule.eq_bot_iff _).2 fun u hu ↦ ?_)
      have hu_eig : K.integralCLM u = r • u := Module.End.mem_eigenspace_iff.1 hu
      let a : ℝ := r⁻¹ * ⟪indicatorHalfLp, u⟫_ℝ
      have hu_span : u = a • indicatorHalfLp := by
        calc u = r⁻¹ • (r • u) := by rw [inv_smul_smul₀ hr0]
          _ = r⁻¹ • (K.integralCLM u) := by rw [← hu_eig]
          _ = r⁻¹ • (⟪indicatorHalfLp, u⟫_ℝ • indicatorHalfLp) := by
              rw [integralCLM_topLeftQuarterGraphon_apply]
          _ = a • indicatorHalfLp := by rw [smul_smul]
      have hdiff : (a * (1 / 2 - r)) • indicatorHalfLp = 0 := by
        have h1 : K.integralCLM (a • indicatorHalfLp) = (a * (1 / 2)) • indicatorHalfLp := by
          rw [map_smul, integralCLM_topLeftQuarterGraphon_indicatorHalfLp, smul_smul]
        have h2 : K.integralCLM (a • indicatorHalfLp) = (a * r) • indicatorHalfLp := by
          calc K.integralCLM (a • indicatorHalfLp) = K.integralCLM u := by rw [← hu_span]
            _ = r • u := hu_eig
            _ = r • (a • indicatorHalfLp) := by rw [hu_span]
            _ = (a * r) • indicatorHalfLp := by rw [smul_smul, mul_comm]
        rw [mul_sub, sub_smul, ← h1, h2, sub_self]
      rcases smul_eq_zero.1 hdiff with ha_mul | hind_zero
      · rcases mul_eq_zero.1 ha_mul with ha0 | hrr
        · rw [hu_span, ha0, zero_smul]
        · exact absurd (sub_eq_zero.1 hrr).symm hr
      · exact absurd hind_zero indicatorHalfLp_ne_zero

/-- The constant half-density graphon `constHalfGraphon` and the quarter-square graphon
`topLeftQuarterGraphon` are cospectral. -/
theorem areCospectral_constHalf_topLeftQuarter :
    AreCospectral constHalfGraphon topLeftQuarterGraphon := by
  rw [areCospectral_iff_specMult_eq]
  ext r
  rw [specMult_constHalfGraphon, specMult_topLeftQuarterGraphon]

/-- The $L^1$-norm of `constHalfGraphon` equals $1 / 2$. -/
theorem graphonL1Norm_constHalfGraphon : graphonL1Norm constHalfGraphon = 1 / 2 := by
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [graphonL1Norm_eq_homDensity_top_fin_two, constHalfGraphon_def, homDensity_const, hcard]
  norm_num

/-- The $L^1$-norm of `topLeftQuarterGraphon` equals $1 / 4$. -/
theorem graphonL1Norm_topLeftQuarterGraphon : graphonL1Norm topLeftQuarterGraphon = 1 / 4 := by
  rw [← isZeroOneValued_topLeftQuarterGraphon.l2sq_eq_graphonL1Norm,
    areCospectral_constHalf_topLeftQuarter.symm.l2sq_eq, constHalfGraphon_def,
    l2sq_const_half volume]

/-- Cospectral inapproximability on $[0, 1]^2$: `constHalfGraphon` and `topLeftQuarterGraphon` are
cospectral graphons with common nonzero spectrum $\{1 / 2\}$ (multiplicity $1$), yet for any two
graph sequences $(G_n)_n \to U$ and $(H_n)_n \to W$ in cut distance, $G_n$ and $H_n$ are not
cospectral for all sufficiently large $n$. -/
theorem thm_cospectralinaproximable :
    AreCospectral constHalfGraphon topLeftQuarterGraphon ∧
    (∀ r : ℝ, constHalfGraphon.toSymmKernel.specMult r = if r = 1 / 2 then 1 else 0) ∧
    (∀ r : ℝ, topLeftQuarterGraphon.toSymmKernel.specMult r = if r = 1 / 2 then 1 else 0) ∧
    ∀ {v w : ℕ → ℕ} (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
      (H : ∀ n : ℕ, SimpleGraph (Fin (w n)))
      [∀ n : ℕ, DecidableRel (G n).Adj] [∀ n : ℕ, DecidableRel (H n).Adj],
      TendstoGraphSequence G constHalfGraphon →
      TendstoGraphSequence H topLeftQuarterGraphon →
      ∀ᶠ n in atTop, ¬ (G n).AreCospectral (H n) := by
  refine ⟨areCospectral_constHalf_topLeftQuarter, specMult_constHalfGraphon,
    specMult_topLeftQuarterGraphon, ?_⟩
  intro v w G H _ _ hG hH
  have hL1 : graphonL1Norm topLeftQuarterGraphon < graphonL1Norm constHalfGraphon := by
    rw [graphonL1Norm_topLeftQuarterGraphon, graphonL1Norm_constHalfGraphon]
    norm_num
  let ε : ℝ := (graphonL1Norm constHalfGraphon - graphonL1Norm topLeftQuarterGraphon) / 2
  have hε : 0 < ε := half_pos (sub_pos.2 hL1)
  have hevG : ∀ᶠ n in atTop, cutDist (finiteGraphGraphon (G n)) constHalfGraphon < ε :=
    ((tendstoGraphSequence_iff G constHalfGraphon).1 hG).1.eventually (Iio_mem_nhds hε)
  have hevH : ∀ᶠ n in atTop, cutDist (finiteGraphGraphon (H n)) topLeftQuarterGraphon < ε :=
    ((tendstoGraphSequence_iff H topLeftQuarterGraphon).1 hH).1.eventually (Iio_mem_nhds hε)
  refine (hevG.and hevH).mono fun n ⟨hnG, hnH⟩ hcospec ↦ ?_
  rw [cutDist_comm] at hnG hnH
  exact prop_dist_norm_not_approx constHalfGraphon topLeftQuarterGraphon
    (finiteGraphGraphon (G n)) (finiteGraphGraphon (H n)) hL1
    (isZeroOneValued_finiteGraphGraphon (G n)) (isZeroOneValued_finiteGraphGraphon (H n))
    hnG hnH (areCospectral_finiteGraphGraphon_of_areCospectral hcospec)

end ExplicitInapproximablePair

/-! ### 4. Open problem and intended-domain non-vacuity witnesses -/

section OpenProblemAndWitnesses

/-- Two graphons $U$ and $W$ on $([0, 1], \mathrm{volume})$ **can be cospectrally approximated** if
there exist sequences $(G_n)_n$ and $(H_n)_n$ of finite simple graphs converging to $U$ and $W$
respectively such that $G_n$ and $H_n$ are cospectral for every $n$. -/
def CanBeCospectrallyApproximated (U W : Graphon I (volume : Measure I)) : Prop :=
  ∃ (v w : ℕ → ℕ) (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
    (H : ∀ n : ℕ, SimpleGraph (Fin (w n)))
    (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
    TendstoGraphSequence G U ∧ TendstoGraphSequence H W ∧
      ∀ n : ℕ, (G n).AreCospectral (H n)

/-- Definitional unfolding of `Papers.«arxiv-2411.13229».CanBeCospectrallyApproximated`. -/
theorem canBeCospectrallyApproximated_def (U W : Graphon I (volume : Measure I)) :
    CanBeCospectrallyApproximated U W ↔
      ∃ (v w : ℕ → ℕ) (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
        (H : ∀ n : ℕ, SimpleGraph (Fin (w n)))
        (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
        TendstoGraphSequence G U ∧ TendstoGraphSequence H W ∧
          ∀ n : ℕ, (G n).AreCospectral (H n) := by
  rw [CanBeCospectrallyApproximated]

@[simp]
theorem canBeCospectrallyApproximated_iff (U W : Graphon I (volume : Measure I)) :
    CanBeCospectrallyApproximated U W ↔
      ∃ (v w : ℕ → ℕ) (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
        (H : ∀ n : ℕ, SimpleGraph (Fin (w n)))
        (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
        TendstoGraphSequence G U ∧ TendstoGraphSequence H W ∧
          ∀ n : ℕ, (G n).AreCospectral (H n) :=
  canBeCospectrallyApproximated_def U W

/-- Since cospectral finite graphs have equal vertex counts, `CanBeCospectrallyApproximated U W` is
equivalent to existence of equal-order sequences `G, H : ∀ n, SimpleGraph (Fin (v n))`. -/
theorem canBeCospectrallyApproximated_iff_eq_order (U W : Graphon I (volume : Measure I)) :
    CanBeCospectrallyApproximated U W ↔
      ∃ (v : ℕ → ℕ) (G H : ∀ n : ℕ, SimpleGraph (Fin (v n)))
        (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
        TendstoGraphSequence G U ∧ TendstoGraphSequence H W ∧
          ∀ n : ℕ, (G n).AreCospectral (H n) := by
  rw [canBeCospectrallyApproximated_def]
  constructor
  · rintro ⟨v, w, G, H, instG, instH, hG, hH, hcospec⟩
    have hvw : v = w := funext fun n ↦ by simpa using (hcospec n).card_eq
    subst hvw
    exact ⟨v, G, H, instG, instH, hG, hH, hcospec⟩
  · rintro ⟨v, G, H, instG, instH, hG, hH, hcospec⟩
    exact ⟨v, v, G, H, instG, instH, hG, hH, hcospec⟩

/-- Any two graphons that can be cospectrally approximated are cospectral. -/
theorem CanBeCospectrallyApproximated.areCospectral {U W : Graphon I (volume : Measure I)}
    (h : CanBeCospectrallyApproximated U W) : AreCospectral U W := by
  rw [canBeCospectrallyApproximated_def] at h
  rcases h with ⟨v, w, G, H, _, _, hG, hH, hcospec⟩
  exact areCospectral_of_tendstoGraphSequence hG hH (Eventually.of_forall hcospec)

/-- Open problem on equal-$L^1$ cospectral inapproximability: whether there exist two cospectral
graphons $U, W$ on $[0, 1]^2$ with $\|U\|_1 = \|W\|_1$ that cannot be cospectrally approximated by
finite simple graphs. -/
def equalL1CospectralInapproximabilityProblem : Prop :=
  ∃ U W : Graphon I (volume : Measure I),
    AreCospectral U W ∧ graphonL1Norm U = graphonL1Norm W ∧
      ¬ CanBeCospectrallyApproximated U W

/-- Definitional unfolding of
`Papers.«arxiv-2411.13229».equalL1CospectralInapproximabilityProblem`. -/
theorem equalL1CospectralInapproximabilityProblem_def :
    equalL1CospectralInapproximabilityProblem ↔
      ∃ U W : Graphon I (volume : Measure I),
        AreCospectral U W ∧ graphonL1Norm U = graphonL1Norm W ∧
          ¬ CanBeCospectrallyApproximated U W := by
  rw [equalL1CospectralInapproximabilityProblem]

@[simp]
theorem equalL1CospectralInapproximabilityProblem_iff :
    equalL1CospectralInapproximabilityProblem ↔
      ∃ U W : Graphon I (volume : Measure I),
        AreCospectral U W ∧ graphonL1Norm U = graphonL1Norm W ∧
          ¬ CanBeCospectrallyApproximated U W :=
  equalL1CospectralInapproximabilityProblem_def

/-- Negative witness for `CanBeCospectrallyApproximated`: `constHalfGraphon` and
`topLeftQuarterGraphon` are cospectral yet cannot be cospectrally approximated. -/
theorem not_canBeCospectrallyApproximated_constHalf_topLeftQuarter :
    AreCospectral constHalfGraphon topLeftQuarterGraphon ∧
      ¬ CanBeCospectrallyApproximated constHalfGraphon topLeftQuarterGraphon := by
  refine ⟨areCospectral_constHalf_topLeftQuarter, ?_⟩
  rw [canBeCospectrallyApproximated_def]
  rintro ⟨v, w, G, H, _, _, hG, hH, hcospec⟩
  have hev := thm_cospectralinaproximable.2.2.2 G H hG hH
  have hfalse : ∀ᶠ _ : ℕ in atTop, False := hev.mono fun n hn ↦ hn (hcospec n)
  exact absurd (eventually_false_iff_eq_bot.1 hfalse) atTop_neBot.ne

/-- Every graphon $W$ on a probability space admits a sequence of finite simple graphs converging
to $W$ in cut distance with vertex count tending to infinity. -/
theorem exists_tendstoGraphSequence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Graphon Ω μ) :
    ∃ (v : ℕ → ℕ) (G : ∀ n : ℕ, SimpleGraph (Fin (v n))), TendstoGraphSequence G W := by
  obtain ⟨v, G, _, hv, hG⟩ := exists_tendsto_graphs_self W
  exact ⟨v, G, (tendstoGraphSequence_iff G W).2 ⟨hG, hv⟩⟩

/-- Existence of a sequence of finite simple graphs converging to `constHalfGraphon`. -/
theorem exists_tendstoGraphSequence_constHalf :
    ∃ (v : ℕ → ℕ) (G : ∀ n : ℕ, SimpleGraph (Fin (v n))),
      TendstoGraphSequence G constHalfGraphon :=
  exists_tendstoGraphSequence constHalfGraphon

/-- Existence of a sequence of finite simple graphs converging to `topLeftQuarterGraphon`. -/
theorem exists_tendstoGraphSequence_topLeftQuarter :
    ∃ (v : ℕ → ℕ) (G : ∀ n : ℕ, SimpleGraph (Fin (v n))),
      TendstoGraphSequence G topLeftQuarterGraphon :=
  exists_tendstoGraphSequence topLeftQuarterGraphon

/-- Positive witness for `CanBeCospectrallyApproximated`: every graphon on
$([0, 1], \mathrm{volume})$ can be cospectrally approximated with itself. -/
theorem canBeCospectrallyApproximated_self (W : Graphon I (volume : Measure I)) :
    CanBeCospectrallyApproximated W W := by
  classical
  obtain ⟨v, G, hG⟩ := exists_tendstoGraphSequence W
  rw [canBeCospectrallyApproximated_def]
  exact ⟨v, v, G, G, inferInstance, inferInstance, hG, hG,
    fun n ↦ SimpleGraph.AreCospectral.refl (G n)⟩

/-- Explicit deterministic graph on `Fin (2 * (n + 1))` placing a clique on the first `n + 1`
vertices and leaving the remaining `n + 1` vertices isolated. -/
def halfCliqueGraph (n : ℕ) : SimpleGraph (Fin (2 * (n + 1))) where
  Adj i j := i ≠ j ∧ (i : ℕ) < n + 1 ∧ (j : ℕ) < n + 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem halfCliqueGraph_adj (n : ℕ) (i j : Fin (2 * (n + 1))) :
    (halfCliqueGraph n).Adj i j ↔ i ≠ j ∧ (i : ℕ) < n + 1 ∧ (j : ℕ) < n + 1 := by
  rw [halfCliqueGraph]

private lemma finiteGraphGraphon_halfCliqueGraph_le (n : ℕ) (x y : I) :
    finiteGraphGraphon (halfCliqueGraph n) x y ≤ topLeftQuarterGraphon x y := by
  classical
  have hm : 0 < 2 * (n + 1) := by positivity
  rw [finiteGraphGraphon_apply_fin (halfCliqueGraph n) hm x y, topLeftQuarterGraphon_apply]
  split_ifs with hadj hxy
  · exact le_rfl
  · exfalso
    apply hxy
    rw [halfCliqueGraph_adj] at hadj
    rcases hadj with ⟨_, hix, hiy⟩
    have hx1 : ((TauCeti.unitInterval.cellIdx (2 * (n + 1)) x : ℝ) + 1) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hix
    have hy1 : ((TauCeti.unitInterval.cellIdx (2 * (n + 1)) y : ℝ) + 1) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hiy
    have hx_le : (x : ℝ) ≤ 1 / 2 := by
      calc (x : ℝ)
          ≤ ((TauCeti.unitInterval.cellIdx (2 * (n + 1)) x : ℝ) + 1) / (2 * (n + 1) : ℕ) :=
            TauCeti.unitInterval.le_cellIdx_add_one_div hm x
        _ ≤ (n + 1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
            push_cast
            exact div_le_div_of_nonneg_right hx1 (by positivity)
        _ = 1 / 2 := by
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn1]
    have hy_le : (y : ℝ) ≤ 1 / 2 := by
      calc (y : ℝ)
          ≤ ((TauCeti.unitInterval.cellIdx (2 * (n + 1)) y : ℝ) + 1) / (2 * (n + 1) : ℕ) :=
            TauCeti.unitInterval.le_cellIdx_add_one_div hm y
        _ ≤ (n + 1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
            push_cast
            exact div_le_div_of_nonneg_right hy1 (by positivity)
        _ = 1 / 2 := by
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn1]
    exact ⟨hx_le, hy_le⟩
  · exact zero_le_one
  · exact le_rfl

private lemma graphonL1Norm_halfCliqueGraph (n : ℕ) :
    graphonL1Norm (finiteGraphGraphon (halfCliqueGraph n)) = (n : ℝ) / (4 * ((n : ℝ) + 1)) := by
  classical
  let m : ℕ := 2 * (n + 1)
  have hm : 0 < m := by positivity
  have : NeZero m := ⟨hm.ne'⟩
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [graphonL1Norm_eq_homDensity_top_fin_two, finiteGraphGraphon_eq_comap (halfCliqueGraph n),
    homDensity_comap (⊤ : SimpleGraph (Fin 2)) (finiteGraphGraphonOnFin (halfCliqueGraph n))
      TauCeti.unitInterval.measurePreserving_cellFin,
    homDensity_top_fin_two_eq_integral_integral]
  simp_rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, finiteGraphGraphonOnFin_apply]
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < n + 1
  have hle : n + 1 ≤ m := by omega
  have hS_eq : S = (Finset.univ : Finset (Fin (n + 1))).map (Fin.castLEEmb hle) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hi ↦ ⟨⟨i, hi⟩, by ext; rfl⟩, ?_⟩
    rintro ⟨k, rfl⟩
    exact k.2
  have hS_card : S.card = n + 1 := by
    rw [hS_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hinner : ∀ i : Fin m,
      (∑ j : Fin m, if (halfCliqueGraph n).Adj i j then (1 : ℝ) else 0) =
        if i ∈ S then (n : ℝ) else 0 := fun i ↦ by
    by_cases hi : i ∈ S
    · have hi_lt : (i : ℕ) < n + 1 := (Finset.mem_filter.1 hi).2
      have hfilter :
          (Finset.univ.filter fun j : Fin m ↦ (halfCliqueGraph n).Adj i j) = S.erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S,
          halfCliqueGraph_adj]
        exact ⟨fun h ↦ ⟨h.1.symm, h.2.2⟩, fun h ↦ ⟨h.1.symm, hi_lt, h.2⟩⟩
      rw [ite_eq_left hi, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem hi, hS_card, Nat.add_sub_cancel]
    · have hi_nlt : ¬ (i : ℕ) < n + 1 := fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hadj ↦ hi_nlt ?_
      exact ((halfCliqueGraph_adj n i j).1 hadj).2.1
  have houter :
      (∑ x : Fin (2 * (n + 1)), ∑ y : Fin (2 * (n + 1)),
        if (halfCliqueGraph n).Adj x y then (1 : ℝ) else 0) = ((n : ℝ) + 1) * n := by
    have h1 :
        (∑ x : Fin (2 * (n + 1)), ∑ y : Fin (2 * (n + 1)),
          if (halfCliqueGraph n).Adj x y then (1 : ℝ) else 0) =
          ∑ i : Fin m, if i ∈ S then (n : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦
        (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl).trans (hinner i)
    have hfilterS : Finset.univ.filter (fun i : Fin m ↦ i ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, ← Finset.sum_filter, hfilterS, Finset.sum_const, nsmul_eq_mul, hS_card]
    push_cast
    ring
  calc
    ((2 * (n + 1) : ℕ) : ℝ)⁻¹ *
        (((2 * (n + 1) : ℕ) : ℝ)⁻¹ *
          ∑ x : Fin (2 * (n + 1)), ∑ y : Fin (2 * (n + 1)),
            @ite ℝ ((halfCliqueGraph n).Adj x y) (Classical.propDecidable _) 1 0)
      = ((2 * (n + 1) : ℕ) : ℝ)⁻¹ * (((2 * (n + 1) : ℕ) : ℝ)⁻¹ * (((n : ℝ) + 1) * n)) := by
        congr 2
    _ = (n : ℝ) / (4 * ((n : ℝ) + 1)) := by
        push_cast
        field_simp [hn1]
        ring

/-- Explicit deterministic convergence witness: the half-clique graph sequence `halfCliqueGraph`
converges to `topLeftQuarterGraphon` in cut distance. -/
theorem tendstoGraphSequence_halfCliqueGraph :
    TendstoGraphSequence halfCliqueGraph topLeftQuarterGraphon := by
  rw [tendstoGraphSequence_iff]
  refine ⟨?_, ?_⟩
  · have hbound : ∀ n : ℕ,
        cutDist (finiteGraphGraphon (halfCliqueGraph n)) topLeftQuarterGraphon ≤
          1 / (4 * ((n : ℝ) + 1)) := fun n ↦ by
      let Wₙ := finiteGraphGraphon (halfCliqueGraph n)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hcd : cutDist Wₙ topLeftQuarterGraphon ≤
          ∫ p : I × I, |(Wₙ.toSymmKernel - topLeftQuarterGraphon.toSymmKernel) p.1 p.2|
            ∂((volume : Measure I).prod volume) :=
        (cutDist_le_cutNorm_sub Wₙ topLeftQuarterGraphon).trans
          (cutNorm_le_integral_abs volume (Wₙ.toSymmKernel - topLeftQuarterGraphon.toSymmKernel))
      have hint_eq :
          (∫ p : I × I, |(Wₙ.toSymmKernel - topLeftQuarterGraphon.toSymmKernel) p.1 p.2|
              ∂((volume : Measure I).prod volume)) =
            graphonL1Norm topLeftQuarterGraphon - graphonL1Norm Wₙ := by
        have hp : ∀ p : I × I,
            |(Wₙ.toSymmKernel - topLeftQuarterGraphon.toSymmKernel) p.1 p.2| =
              topLeftQuarterGraphon p.1 p.2 - Wₙ p.1 p.2 := fun p ↦ by
          change |Wₙ p.1 p.2 - topLeftQuarterGraphon p.1 p.2| = _
          rw [abs_sub_comm, abs_of_nonneg
            (sub_nonneg.2 (finiteGraphGraphon_halfCliqueGraph_le n p.1 p.2))]
        simp_rw [hp]
        rw [integral_sub (integrable_edge_integrand topLeftQuarterGraphon)
          (integrable_edge_integrand Wₙ), ← graphonL1Norm_eq_integral,
          ← graphonL1Norm_eq_integral]
      refine hcd.trans_eq ?_
      rw [hint_eq, graphonL1Norm_topLeftQuarterGraphon, graphonL1Norm_halfCliqueGraph]
      field_simp [hn1]
      ring
    have htend : Tendsto (fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      have hmul := hinv.const_mul (1 / 4 : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr fun n ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
    exact squeeze_zero (fun n ↦ cutDist_nonneg _ _) hbound htend
  · exact tendsto_atTop_mono (fun n : ℕ ↦ by dsimp only [id]; omega) tendsto_id

end OpenProblemAndWitnesses

end Papers.arxiv_2411_13229
