module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.ChangeOfVariables
public import Papers.arxiv_2410_00278.GreenKubo

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance

/-!
# Half-Einstein Estimator Decomposition Carriers, Replica Scaling, and Kernel Calculus

This module defines the single-path half-Einstein decomposition terms from the proof of
Proposition 2.6 in `arXiv:2410.00278v1` (*Neural network approaches for variance reduction in
fluctuation formulas* by G. A. Pavliotis, R. Spacek, G. Stoltz, and U. Vaes), proves exact
$K$-replica expectation and variance reduction to the single-path functional, and provides the
$C^1$/$C^2([0, 1])$ kernel calculus, deterministic Fubini integration-by-parts identities, and
strong predictability lemmas for parameter-dependent interval integrals:

1. **Single-path decomposition carriers (`\eqref{eq:estimator}`, `\eqref{eq:HE_est_proof}`,
   `\eqref{eq:var_sqr_split}`)**:
   `heSingle`, static term `heStaticTerm` ($A_T$), inner Brownian martingale `heMartingaleInner`
   ($N_S$), its pathwise-continuous strongly predictable stochastic-Fubini representation
   `heMartingaleInnerCont` ($\widetilde{N}_{T, S}$), outer martingale `heMartingaleTerm` ($M_T$),
   first-order remainder `heRemA` ($R_{T, 1}$), second-order remainder `heRemB` ($R_{T, 2}$), and
   combined non-martingale part `heNonMartingale`.
2. **$K$-replica expectation and variance scaling (`main.tex`, line 829)**:
   `integral_heEstimator_eq_heSingle` and `variance_heEstimator_eq_heSingle`, reducing
   $\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}]$ and
   $\mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T})$ to `heSingle`.
3. **Deterministic kernel calculus and strong predictability**:
   `clampUnit` extension on $[0, 1]$, `derivWithin` fundamental theorem of calculus on $[0, 1]$,
   deterministic Fubini and integration-by-parts identities (`conv_eq_fubini_and_ibp`), continuity
   of kernel convolutions (`continuousOn_conv_Icc`), and raw-filtration strong predictability of
   kernel interval integrals (`isStronglyPredictable_intervalIntegral_kernel`).

## Main declarations

* `Papers.«arxiv-2410.00278».heSingle`, `Papers.«arxiv-2410.00278».heStaticTerm`
* `Papers.«arxiv-2410.00278».heMartingaleInner`,
  `Papers.«arxiv-2410.00278».heMartingaleInnerCont`,
  `Papers.«arxiv-2410.00278».heMartingaleTerm`
* `Papers.«arxiv-2410.00278».heRemA`, `Papers.«arxiv-2410.00278».heRemB`,
  `Papers.«arxiv-2410.00278».heNonMartingale`
* `Papers.«arxiv-2410.00278».integral_heEstimator_eq_heSingle`,
  `Papers.«arxiv-2410.00278».variance_heEstimator_eq_heSingle`
* `Papers.«arxiv-2410.00278».conv_eq_fubini_and_ibp`,
  `Papers.«arxiv-2410.00278».continuousOn_conv_Icc`,
  `Papers.«arxiv-2410.00278».isStronglyPredictable_intervalIntegral_kernel`

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 2, proof of Proposition 2.6
  (`\label{prop:var_standard_HE}`, lines 828–915 and 954–957; `\eqref{eq:estimator}`,
  `\eqref{eq:HE_est_proof}`, `\eqref{eq:var_sqr_split}`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

section Definitions

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Single-path generalized half-Einstein functional
$\widehat{\rho}^{\mathrm{HE}}_{1, T} = \frac{1}{T}\int_0^T \int_0^t
w\bigl(\frac{t - s}{T}\bigr) f(X_s) g(X_t)\,\mathrm{d}s\,\mathrm{d}t$. -/
def heSingle (D : StationaryItoDiffusion μ ℱ W P) (w : ℝ → ℝ) (f g : 𝒳 → ℝ)
    (T : ℝ) (ω : Ω) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
    w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)

lemma heSingle_def (D : StationaryItoDiffusion μ ℱ W P) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (T : ℝ) :
    heSingle D w f g T = fun ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω) := by
  rfl

@[simp, grind =]
lemma heSingle_apply (D : StationaryItoDiffusion μ ℱ W P) (w : ℝ → ℝ) (f g : 𝒳 → ℝ)
    (T : ℝ) (ω : Ω) :
    heSingle D w f g T ω = T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω) := by
  rfl

/-- Static ergodic average term $A_T = w(0) \int_0^T G(X_t) f(X_t)\,\mathrm{d}t$ in the
half-Einstein decomposition. -/
def heStaticTerm (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  w 0 * ∫ t in (0 : ℝ)..T,
    (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
      (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj t.toNNReal ω)

lemma heStaticTerm_def (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) :
    heStaticTerm D hdec hf hg w T = fun ω ↦ w 0 * ∫ t in (0 : ℝ)..T,
      (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
        (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj t.toNNReal ω) := by
  rfl

@[simp, grind =]
lemma heStaticTerm_apply (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    heStaticTerm D hdec hf hg w T ω = w 0 * ∫ t in (0 : ℝ)..T,
      (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
        (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj t.toNNReal ω) := by
  rfl

/-- Inner Brownian Itô integral $N_S = \int_0^S w\bigl(\frac{S - s}{T}\bigr)
\nabla F(X_s)^\mathsf{T}\sigma(X_s)\,\mathrm{d}W_s$. -/
def heMartingaleInner (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (S : ℝ≥0) (ω : Ω) : ℝ :=
  indepMultiIto D.isFilteredIndepPreBrownian
    (fun k s ω' ↦ (if s ≤ S then w (((S : ℝ) - (s : ℝ)) / T) else 0) *
      (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω')) S ω

lemma heMartingaleInner_def (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (w : ℝ → ℝ) (T : ℝ) (S : ℝ≥0) :
    heMartingaleInner D hdec hf w T S =
      indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω' ↦ (if s ≤ S then w (((S : ℝ) - (s : ℝ)) / T) else 0) *
          (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω')) S := by
  rfl

@[simp, grind =]
lemma heMartingaleInner_apply (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (w : ℝ → ℝ) (T : ℝ) (S : ℝ≥0) (ω : Ω) :
    heMartingaleInner D hdec hf w T S ω =
      indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω' ↦ (if s ≤ S then w (((S : ℝ) - (s : ℝ)) / T) else 0) *
          (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω')) S ω := by
  rfl

/-- Pathwise-continuous strongly predictable stochastic-Fubini version
$\widetilde{N}_{T, S} = w(0) M_F(S) + T^{-1} \int_0^S w'\bigl(\frac{S - s}{T}\bigr) M_F(s)\,
\mathrm{d}s$ of `heMartingaleInner`, using `derivWithin w (Icc 0 1)`. -/
def heMartingaleInnerCont (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (S : ℝ≥0) (ω : Ω) : ℝ :=
  w 0 * indepMultiIto D.isFilteredIndepPreBrownian
      (fun k s ω' ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω')) S ω +
    T⁻¹ * ∫ s in (0 : ℝ)..(S : ℝ),
      derivWithin w (Icc 0 1) (((S : ℝ) - s) / T) *
        indepMultiIto D.isFilteredIndepPreBrownian
          (fun k u ω' ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj u ω'))
          s.toNNReal ω

lemma heMartingaleInnerCont_def (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (w : ℝ → ℝ) (T : ℝ) :
    heMartingaleInnerCont D hdec hf w T = fun S ω ↦
      w 0 * indepMultiIto D.isFilteredIndepPreBrownian
          (fun k s ω' ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω')) S ω +
        T⁻¹ * ∫ s in (0 : ℝ)..(S : ℝ),
          derivWithin w (Icc 0 1) (((S : ℝ) - s) / T) *
            indepMultiIto D.isFilteredIndepPreBrownian
              (fun k u ω' ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj u ω'))
              s.toNNReal ω := by
  rfl

@[simp, grind =]
lemma heMartingaleInnerCont_apply (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (w : ℝ → ℝ) (T : ℝ) (S : ℝ≥0) (ω : Ω) :
    heMartingaleInnerCont D hdec hf w T S ω =
      w 0 * indepMultiIto D.isFilteredIndepPreBrownian
          (fun k s ω' ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω')) S ω +
        T⁻¹ * ∫ s in (0 : ℝ)..(S : ℝ),
          derivWithin w (Icc 0 1) (((S : ℝ) - s) / T) *
            indepMultiIto D.isFilteredIndepPreBrownian
              (fun k u ω' ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj u ω'))
              s.toNNReal ω := by
  rfl

/-- Dominant outer Brownian martingale term $M_T = \int_0^T \widetilde{N}_{T, t}\,
\nabla G(X_t)^\mathsf{T}\sigma(X_t)\,\mathrm{d}W_t$. -/
def heMartingaleTerm (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  indepMultiIto D.isFilteredIndepPreBrownian
    (fun k t ω' ↦ (if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω' else 0) *
      (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω')) T.toNNReal ω

lemma heMartingaleTerm_def (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) :
    heMartingaleTerm D hdec hf hg w T =
      indepMultiIto D.isFilteredIndepPreBrownian
        (fun k t ω' ↦ (if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω' else 0) *
          (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω')) T.toNNReal := by
  rfl

@[simp, grind =]
lemma heMartingaleTerm_apply (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    heMartingaleTerm D hdec hf hg w T ω =
      indepMultiIto D.isFilteredIndepPreBrownian
        (fun k t ω' ↦ (if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω' else 0) *
          (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω')) T.toNNReal ω := by
  rfl

/-- First-order remainder $R_{T, 1} = \mathrm{Aterm} + \mathrm{Bterm} + \mathrm{Cterm}$ in the
half-Einstein Itô integration-by-parts decomposition. -/
def heRemA (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  let F := D.poissonSol hdec hf.to_two
  let G := D.poissonSol hdec hg.to_two
  (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω) *
      (w 0 * (F : Lp ℝ 2 μ) (D.traj T.toNNReal ω) - w 1 * (F : Lp ℝ 2 μ) (D.traj 0 ω)) -
    (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω) * heMartingaleInner D hdec hf w T T.toNNReal ω -
    indepMultiIto D.isFilteredIndepPreBrownian
      (fun k t ω' ↦
        (if (t : ℝ) ≤ T then
          w 0 * (F : Lp ℝ 2 μ) (D.traj t ω') - w ((t : ℝ) / T) * (F : Lp ℝ 2 μ) (D.traj 0 ω')
        else 0) * (D.diffGrad G k) (D.traj t ω')) T.toNNReal ω

lemma heRemA_def (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) :
    heRemA D hdec hf hg w T = fun ω ↦
      let F := D.poissonSol hdec hf.to_two
      let G := D.poissonSol hdec hg.to_two
      (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω) *
          (w 0 * (F : Lp ℝ 2 μ) (D.traj T.toNNReal ω) - w 1 * (F : Lp ℝ 2 μ) (D.traj 0 ω)) -
        (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω) * heMartingaleInner D hdec hf w T T.toNNReal ω -
        indepMultiIto D.isFilteredIndepPreBrownian
          (fun k t ω' ↦
            (if (t : ℝ) ≤ T then
              w 0 * (F : Lp ℝ 2 μ) (D.traj t ω') -
                w ((t : ℝ) / T) * (F : Lp ℝ 2 μ) (D.traj 0 ω')
            else 0) * (D.diffGrad G k) (D.traj t ω')) T.toNNReal ω := by
  rfl

@[simp, grind =]
lemma heRemA_apply (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    heRemA D hdec hf hg w T ω =
      ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj T.toNNReal ω) *
          (w 0 * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj T.toNNReal ω) -
            w 1 * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj 0 ω)) -
        (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj T.toNNReal ω) *
          heMartingaleInner D hdec hf w T T.toNNReal ω -
        indepMultiIto D.isFilteredIndepPreBrownian
          (fun k t ω' ↦
            (if (t : ℝ) ≤ T then
              w 0 * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj t ω') -
                w ((t : ℝ) / T) * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj 0 ω')
            else 0) * (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω'))
          T.toNNReal ω) := by
  rfl

/-- Second-order remainder $R_{T, 2} = \mathrm{Dterm} + \mathrm{Eterm} + \mathrm{Fterm}$ in the
half-Einstein Itô integration-by-parts decomposition, expressed using `derivWithin w (Icc 0 1)`.
-/
def heRemB (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  let F := D.poissonSol hdec hf.to_two
  let G := D.poissonSol hdec hg.to_two
  let w₁ := derivWithin w (Icc 0 1)
  (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω) *
      (∫ s in (0 : ℝ)..T, w₁ ((T - s) / T) * (F : Lp ℝ 2 μ) (D.traj s.toNNReal ω)) +
    (∫ t in (0 : ℝ)..T, (G : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
      (∫ s in (0 : ℝ)..t,
        w₁ ((t - s) / T) * (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj s.toNNReal ω))) -
    indepMultiIto D.isFilteredIndepPreBrownian
      (fun k t ω' ↦
        (if (t : ℝ) ≤ T then
          ∫ s in (0 : ℝ)..(t : ℝ),
            w₁ (((t : ℝ) - s) / T) * (F : Lp ℝ 2 μ) (D.traj s.toNNReal ω')
        else 0) * (D.diffGrad G k) (D.traj t ω')) T.toNNReal ω

lemma heRemB_def (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) :
    heRemB D hdec hf hg w T = fun ω ↦
      let F := D.poissonSol hdec hf.to_two
      let G := D.poissonSol hdec hg.to_two
      let w₁ := derivWithin w (Icc 0 1)
      (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω) *
          (∫ s in (0 : ℝ)..T, w₁ ((T - s) / T) * (F : Lp ℝ 2 μ) (D.traj s.toNNReal ω)) +
        (∫ t in (0 : ℝ)..T, (G : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
          (∫ s in (0 : ℝ)..t,
            w₁ ((t - s) / T) * (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj s.toNNReal ω))) -
        indepMultiIto D.isFilteredIndepPreBrownian
          (fun k t ω' ↦
            (if (t : ℝ) ≤ T then
              ∫ s in (0 : ℝ)..(t : ℝ),
                w₁ (((t : ℝ) - s) / T) * (F : Lp ℝ 2 μ) (D.traj s.toNNReal ω')
            else 0) * (D.diffGrad G k) (D.traj t ω')) T.toNNReal ω := by
  rfl

@[simp, grind =]
lemma heRemB_apply (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    heRemB D hdec hf hg w T ω =
      ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj T.toNNReal ω) *
          (∫ s in (0 : ℝ)..T, derivWithin w (Icc 0 1) ((T - s) / T) *
            (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj s.toNNReal ω)) +
        (∫ t in (0 : ℝ)..T,
          (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
            (∫ s in (0 : ℝ)..t, derivWithin w (Icc 0 1) ((t - s) / T) *
              (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj s.toNNReal ω))) -
        indepMultiIto D.isFilteredIndepPreBrownian
          (fun k t ω' ↦
            (if (t : ℝ) ≤ T then
              ∫ s in (0 : ℝ)..(t : ℝ), derivWithin w (Icc 0 1) (((t : ℝ) - s) / T) *
                (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj s.toNNReal ω')
            else 0) * (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω'))
          T.toNNReal ω) := by
  rfl

/-- Combined non-martingale part $T^{-1} A_T + T^{-1} R_{T, 1} + T^{-2} R_{T, 2}$ of the
single-replica half-Einstein estimator. -/
def heNonMartingale (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  T⁻¹ * heStaticTerm D hdec hf hg w T ω +
    T⁻¹ * heRemA D hdec hf hg w T ω +
    (T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω

lemma heNonMartingale_def (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) :
    heNonMartingale D hdec hf hg w T = fun ω ↦
      T⁻¹ * heStaticTerm D hdec hf hg w T ω +
        T⁻¹ * heRemA D hdec hf hg w T ω +
        (T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω := by
  rfl

@[simp, grind =]
lemma heNonMartingale_apply (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (w : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    heNonMartingale D hdec hf hg w T ω =
      T⁻¹ * heStaticTerm D hdec hf hg w T ω +
        T⁻¹ * heRemA D hdec hf hg w T ω +
        (T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω := by
  rfl

end Definitions

section ReplicaScaling

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Expectation of the $K$-replica half-Einstein estimator equals the single-path expectation of
`heSingle` for $K \ge 1$ i.i.d. replicas. -/
theorem integral_heEstimator_eq_heSingle {D : StationaryItoDiffusion μ ℱ W P}
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} {f g : 𝒳 → ℝ} {T : ℝ} (hint : Integrable (heSingle D w f g T) P) :
    ∫ ω, heEstimator X w f g T ω ∂P_rep = ∫ ω, heSingle D w f g T ω ∂P := by
  have heq : heEstimator X w f g T = fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (X k s.toNNReal ω) * g (X k t.toNNReal ω) := by
    ext ω
    rw [heEstimator_apply, mul_inv, mul_comm T⁻¹, mul_assoc, Finset.mul_sum]
  rw [heq]
  exact hrep.integral_avg_eq
    (Ψ := fun Z ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f (Z s.toNNReal ω) * g (Z t.toNNReal ω))
    hint (fun _ hX _ _ ↦ by simp only [heSingle_apply, hX])

/-- Variance of the $K$-replica half-Einstein estimator scales as $K^{-1}$ times the single-path
variance of `heSingle`. -/
theorem variance_heEstimator_eq_heSingle {D : StationaryItoDiffusion μ ℱ W P}
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} {f g : 𝒳 → ℝ} {T : ℝ} (hmem : MemLp (heSingle D w f g T) 2 P) :
    variance (heEstimator X w f g T) P_rep = (K : ℝ)⁻¹ * variance (heSingle D w f g T) P := by
  have heq : heEstimator X w f g T = fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (X k s.toNNReal ω) * g (X k t.toNNReal ω) := by
    ext ω
    rw [heEstimator_apply, mul_inv, mul_comm T⁻¹, mul_assoc, Finset.mul_sum]
  rw [heq]
  exact hrep.variance_avg_eq
    (Ψ := fun Z ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f (Z s.toNNReal ω) * g (Z t.toNNReal ω))
    hmem (fun _ hX _ _ ↦ by simp only [heSingle_apply, hX])

end ReplicaScaling

/-! ### 2. $C^1$/$C^2([0, 1])$ kernel calculus, deterministic Fubini IBP, and predictability -/

section CalculusAndPredictability

/-- Clamping map $x \mapsto \max(0, \min(1, x))$ onto $[0, 1]$, extending continuous kernels on
$[0, 1]$ globally to $\mathbb{R}$. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clampUnit_def : clampUnit = fun x : ℝ ↦ max 0 (min 1 x) := by rfl

@[simp, grind =]
lemma clampUnit_apply (x : ℝ) : clampUnit x = max 0 (min 1 x) := by rfl

/-- Global continuity of `clampUnit`. -/
lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Range containment `clampUnit x ∈ Icc 0 1` for every real `x`. -/
lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Identity property `clampUnit x = x` for `x ∈ Icc 0 1`. -/
lemma clampUnit_eq_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clampUnit x = x := by
  simp only [clampUnit_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Continuity on $\mathbb{R}$ of the clamped composition `fun x ↦ φ (clampUnit x)`. -/
lemma continuous_comp_clampUnit {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    Continuous (fun x ↦ φ (clampUnit x)) :=
  hφ.comp_continuous continuous_clampUnit clampUnit_mem_Icc

/-- Uniform nonnegative bound on $\mathbb{R}$ for `fun x ↦ φ (clampUnit x)` when
$\varphi \in C^0([0, 1])$. -/
lemma exists_nonneg_bound_Icc {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |φ (clampUnit x)| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  have hle := hM₀ (clampUnit x) (clampUnit_mem_Icc x)
  rw [Real.norm_eq_abs] at hle
  exact hle.trans (le_max_left _ _)

/-- Regularity `ContDiffOn ℝ 1 (derivWithin w (Icc 0 1)) (Icc 0 1)` for `w ∈ C^2([0, 1])`. -/
lemma contDiffOn_one_derivWithin_Icc {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) :
    ContDiffOn ℝ 1 (derivWithin w (Icc 0 1)) (Icc 0 1) := by
  have h2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) w (Icc 0 1) := hw
  exact ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h2).2.2

/-- Continuity on $[0, 1]$ of `derivWithin φ (Icc 0 1)` for `φ ∈ C^1([0, 1])`. -/
lemma continuousOn_derivWithin_Icc {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1)) :
    ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
  hφ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- Fundamental theorem of calculus for
`T⁻¹ * ∫ s in a..b, derivWithin φ (Icc 0 1) ((b - s) / T)` on `0 ≤ a ≤ b ≤ T`. -/
lemma integral_derivWithin_sub_left {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1))
    {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    T⁻¹ * (∫ s in a..b, derivWithin φ (Icc 0 1) ((b - s) / T)) = φ ((b - a) / T) - φ 0 := by
  have hφ' : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) := continuousOn_derivWithin_Icc hφ
  have hdiff : DifferentiableOn ℝ φ (Icc 0 1) := hφ.differentiableOn one_ne_zero
  have hmap : MapsTo (fun s ↦ (b - s) / T) (Icc a b) (Icc 0 1) := fun s hs ↦
    ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le, (div_le_one hT).mpr (by linarith [hs.1, ha, hb])⟩
  let g : ℝ → ℝ := fun s ↦ -φ ((b - s) / T)
  let g' : ℝ → ℝ := fun s ↦ T⁻¹ * derivWithin φ (Icc 0 1) ((b - s) / T)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hφ.continuousOn.comp ((continuous_const.sub continuous_id).div_const T).continuousOn hmap).neg
  have hg'_int : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((continuousOn_const.mul (hφ'.comp
        ((continuous_const.sub continuous_id).div_const T).continuousOn hmap)).integrableOn_Icc)
  have hder : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x := fun x hx ↦ by
    have hx_in : (b - x) / T ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hx.2) hT, (div_lt_one hT).mpr (by linarith [hx.1, ha, hb])⟩
    have hd1 : HasDerivAt φ (derivWithin φ (Icc 0 1) ((b - x) / T)) ((b - x) / T) :=
      (hdiff _ ⟨hx_in.1.le, hx_in.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx_in.1 hx_in.2)
    have hd2 : HasDerivAt (fun s ↦ (b - s) / T) (-T⁻¹) x := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_const x b).sub (hasDerivAt_id x)).mul_const T⁻¹)
    exact ((hd1.comp x hd2).neg.congr_deriv (by dsimp only [g']; ring)).hasDerivWithinAt
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hg_cont hder hg'_int]
  simp only [g, sub_self, zero_div]; ring

/-- Fundamental theorem of calculus for
`T⁻¹ * ∫ u in a..b, derivWithin φ (Icc 0 1) ((u - a) / T)` on `0 ≤ a ≤ b ≤ T`. -/
lemma integral_derivWithin_sub_right {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1))
    {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    T⁻¹ * (∫ u in a..b, derivWithin φ (Icc 0 1) ((u - a) / T)) = φ ((b - a) / T) - φ 0 := by
  have hφ' : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) := continuousOn_derivWithin_Icc hφ
  have hdiff : DifferentiableOn ℝ φ (Icc 0 1) := hφ.differentiableOn one_ne_zero
  have hmap : MapsTo (fun u ↦ (u - a) / T) (Icc a b) (Icc 0 1) := fun u hu ↦
    ⟨div_nonneg (sub_nonneg.mpr hu.1) hT.le, (div_le_one hT).mpr (by linarith [hu.2, ha, hb])⟩
  let g : ℝ → ℝ := fun u ↦ φ ((u - a) / T)
  let g' : ℝ → ℝ := fun u ↦ T⁻¹ * derivWithin φ (Icc 0 1) ((u - a) / T)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hφ.continuousOn.comp ((continuous_id.sub continuous_const).div_const T).continuousOn hmap
  have hg'_int : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((continuousOn_const.mul (hφ'.comp
        ((continuous_id.sub continuous_const).div_const T).continuousOn hmap)).integrableOn_Icc)
  have hder : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x := fun x hx ↦ by
    have hx_in : (x - a) / T ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hx.1) hT, (div_lt_one hT).mpr (by linarith [hx.2, ha, hb])⟩
    have hd1 : HasDerivAt φ (derivWithin φ (Icc 0 1) ((x - a) / T)) ((x - a) / T) :=
      (hdiff _ ⟨hx_in.1.le, hx_in.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx_in.1 hx_in.2)
    have hd2 : HasDerivAt (fun u ↦ (u - a) / T) T⁻¹ x := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id x).sub (hasDerivAt_const x a)).mul_const T⁻¹)
    exact ((hd1.comp x hd2).congr_deriv (by dsimp only [g']; ring)).hasDerivWithinAt
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hg_cont hder hg'_int]
  simp only [g, sub_self, zero_div]

/-- Deterministic Fubini triangle identity on $[0, t]$ (`0 ≤ t ≤ T`, `0 < T`) for $C^1([0, 1])$
weights: $\int_0^t \varphi\bigl(\frac{t - s}{T}\bigr) h(s)\,\mathrm{d}s =
\int_0^t \bigl(\varphi(0) h(u) + T^{-1}\int_0^u \varphi'\bigl(\frac{u - s}{T}\bigr) h(s)\,
\mathrm{d}s\bigr)\,\mathrm{d}u$ and
$= \varphi(0)\int_0^t h(s)\,\mathrm{d}s + T^{-1}\int_0^t \varphi'\bigl(\frac{t - u}{T}\bigr)
\bigl(\int_0^u h(s)\,\mathrm{d}s\bigr)\,\mathrm{d}u$. -/
lemma conv_eq_fubini_and_ibp {φ h : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1))
    {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (htT : t ≤ T) (hh : IntegrableOn h (Icc 0 T) volume) :
    ((∫ s in (0 : ℝ)..t, φ ((t - s) / T) * h s) =
      ∫ u in (0 : ℝ)..t,
        (φ 0 * h u + T⁻¹ * ∫ s in (0 : ℝ)..u, derivWithin φ (Icc 0 1) ((u - s) / T) * h s)) ∧
    ((∫ s in (0 : ℝ)..t, φ ((t - s) / T) * h s) =
      φ 0 * (∫ s in (0 : ℝ)..t, h s) +
        T⁻¹ * ∫ u in (0 : ℝ)..t,
          derivWithin φ (Icc 0 1) ((t - u) / T) * (∫ s in (0 : ℝ)..u, h s)) := by
  let φ₁ := derivWithin φ (Icc 0 1)
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 1) := continuousOn_derivWithin_Icc hφ
  obtain ⟨M₁, _, hM₁⟩ := exists_nonneg_bound_Icc hφ₁_cont
  have hh_t : IntegrableOn h (Ioc 0 t) volume :=
    hh.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT))
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ φ₁ (clampUnit ((p.1 - p.2) / T)) * h p.2
  have hK_int : Integrable K (ν.prod ν) := by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ φ₁ (clampUnit ((p.1 - p.2) / T)) * h p.2) (ν.prod ν) :=
      (((continuous_comp_clampUnit hφ₁_cont).comp
        ((continuous_fst.sub continuous_snd).div_const T)).aestronglyMeasurable).mul
        (hh_t.comp_snd ν).aestronglyMeasurable
    refine (((hh_t.comp_snd ν).norm.const_mul M₁).mono' hm (.of_forall fun p ↦ ?_)).indicator
      hS_meas
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₁ _) (abs_nonneg _)
  have hprod_left : (∫ u, (∫ s, K (u, s) ∂ν) ∂ν) =
      ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, φ₁ ((u - s) / T) * h s := by
    rw [intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [← integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hu.1.le,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioo 0 u
    · have hs_ioc : s ∈ Ioc 0 t := ⟨hs.1, hs.2.le.trans hu.2⟩
      have hmem : (u - s) / T ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs.2.le) hT.le,
          (div_le_one hT).mpr (by linarith [hs.1, hu.2, htT])⟩
      rw [indicator_of_mem hs_ioc, indicator_of_mem hs]
      dsimp only [K]
      rw [indicator_of_mem (show (u, s) ∈ S from hs.2), clampUnit_eq_of_mem hmem]
    · rw [indicator_of_notMem hs]
      by_cases hs_ioc : s ∈ Ioc 0 t
      · rw [indicator_of_mem hs_ioc]
        dsimp only [K]
        rw [indicator_of_notMem (show (u, s) ∉ S from fun hlt ↦ hs ⟨hs_ioc.1, hlt⟩)]
      · rw [indicator_of_notMem hs_ioc]
  have hh_iiv : IntervalIntegrable h volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr hh_t
  have hphi_int : IntervalIntegrable (fun s ↦ φ ((t - s) / T) * h s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    obtain ⟨M₀, _, hM₀⟩ := exists_nonneg_bound_Icc hφ.continuousOn
    have hmap : MapsTo (fun s ↦ (t - s) / T) (Ioc 0 t) (Icc 0 1) := fun s hs ↦
      ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le, (div_le_one hT).mpr (by linarith [hs.1, htT])⟩
    have hm : AEStronglyMeasurable (fun s ↦ φ ((t - s) / T) * h s) ν :=
      ((hφ.continuousOn.comp ((continuous_const.sub continuous_id).div_const T).continuousOn
        hmap).aestronglyMeasurable measurableSet_Ioc).mul hh_t.aestronglyMeasurable
    refine (hh_t.norm.const_mul M₀).mono' hm
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hc : clampUnit ((t - s) / T) = (t - s) / T := clampUnit_eq_of_mem (hmap hs)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, ← hc]
    exact mul_le_mul_of_nonneg_right (hM₀ _) (abs_nonneg _)
  have hprod_right : T⁻¹ * (∫ s, (∫ u, K (u, s) ∂ν) ∂ν) =
      (∫ s in (0 : ℝ)..t, φ ((t - s) / T) * h s) - φ 0 * ∫ s in (0 : ℝ)..t, h s := by
    have hinner : (∫ s, (∫ u, K (u, s) ∂ν) ∂ν) =
        ∫ s in (0 : ℝ)..t, (∫ u in s..t, φ₁ ((u - s) / T)) * h s := by
      rw [intervalIntegral.integral_of_le ht0]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hs.2,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioc s t
      · have hu_ioc : u ∈ Ioc 0 t := ⟨hs.1.trans hu.1, hu.2⟩
        have hmem : (u - s) / T ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hu.1.le) hT.le,
            (div_le_one hT).mpr (by linarith [hs.1, hu.2, htT])⟩
        rw [indicator_of_mem hu_ioc, indicator_of_mem hu]
        dsimp only [K]
        rw [indicator_of_mem (show (u, s) ∈ S from hu.1), clampUnit_eq_of_mem hmem]
      · rw [indicator_of_notMem hu]
        by_cases hu_ioc : u ∈ Ioc 0 t
        · rw [indicator_of_mem hu_ioc]
          dsimp only [K]
          rw [indicator_of_notMem (show (u, s) ∉ S from fun hlt ↦ hu ⟨hlt, hu_ioc.2⟩)]
        · rw [indicator_of_notMem hu_ioc]
    rw [hinner, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hphi_int (hh_iiv.const_mul (φ 0))]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht0] at hs
    rw [← mul_assoc, integral_derivWithin_sub_right hφ hT hs.1.le hs.2 htT, sub_mul]
  have hfub : (∫ u, (∫ s, K (u, s) ∂ν) ∂ν) = ∫ s, (∫ u, K (u, s) ∂ν) ∂ν :=
    (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
  have hpart1 : (∫ s in (0 : ℝ)..t, φ ((t - s) / T) * h s) =
      ∫ u in (0 : ℝ)..t, (φ 0 * h u + T⁻¹ * ∫ s in (0 : ℝ)..u, φ₁ ((u - s) / T) * h s) := by
    have hinner_iiv : IntervalIntegrable
        (fun u ↦ T⁻¹ * ∫ s in (0 : ℝ)..u, φ₁ ((u - s) / T) * h s) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
      refine (hK_int.integral_prod_left.const_mul T⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      congr 1
      rw [← integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hu.1.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo 0 u
      · have hs_ioc : s ∈ Ioc 0 t := ⟨hs.1, hs.2.le.trans hu.2⟩
        have hmem : (u - s) / T ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hs.2.le) hT.le,
            (div_le_one hT).mpr (by linarith [hs.1, hu.2, htT])⟩
        rw [indicator_of_mem hs_ioc, indicator_of_mem hs]
        dsimp only [K]
        rw [indicator_of_mem (show (u, s) ∈ S from hs.2), clampUnit_eq_of_mem hmem]
      · rw [indicator_of_notMem hs]
        by_cases hs_ioc : s ∈ Ioc 0 t
        · rw [indicator_of_mem hs_ioc]
          dsimp only [K]
          rw [indicator_of_notMem (show (u, s) ∉ S from fun hlt ↦ hs ⟨hs_ioc.1, hlt⟩)]
        · rw [indicator_of_notMem hs_ioc]
    rw [intervalIntegral.integral_add (hh_iiv.const_mul (φ 0)) hinner_iiv,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hprod_left, hfub, hprod_right]
    ring
  refine ⟨hpart1, ?_⟩
  let K₂ : ℝ × ℝ → ℝ := S.indicator fun p ↦ φ₁ (clampUnit ((t - p.1) / T)) * h p.2
  have hK₂_int : Integrable K₂ (ν.prod ν) := by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ φ₁ (clampUnit ((t - p.1) / T)) * h p.2) (ν.prod ν) :=
      (((continuous_comp_clampUnit hφ₁_cont).comp
        ((continuous_const.sub continuous_fst).div_const T)).aestronglyMeasurable).mul
        (hh_t.comp_snd ν).aestronglyMeasurable
    refine (((hh_t.comp_snd ν).norm.const_mul M₁).mono' hm (.of_forall fun p ↦ ?_)).indicator
      hS_meas
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₁ _) (abs_nonneg _)
  have hK₂_left : (∫ u, (∫ s, K₂ (u, s) ∂ν) ∂ν) =
      ∫ u in (0 : ℝ)..t, φ₁ ((t - u) / T) * ∫ s in (0 : ℝ)..u, h s := by
    rw [intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hmem : (t - u) / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hu.2) hT.le, (div_le_one hT).mpr (by linarith [hu.1, htT])⟩
    rw [← intervalIntegral.integral_const_mul, ← integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioo 0 u
    · have hs_ioc : s ∈ Ioc 0 t := ⟨hs.1, hs.2.le.trans hu.2⟩
      rw [indicator_of_mem hs_ioc, indicator_of_mem hs]
      dsimp only [K₂]
      rw [indicator_of_mem (show (u, s) ∈ S from hs.2), clampUnit_eq_of_mem hmem]
    · rw [indicator_of_notMem hs]
      by_cases hs_ioc : s ∈ Ioc 0 t
      · rw [indicator_of_mem hs_ioc]
        dsimp only [K₂]
        rw [indicator_of_notMem (show (u, s) ∉ S from fun hlt ↦ hs ⟨hs_ioc.1, hlt⟩)]
      · rw [indicator_of_notMem hs_ioc]
  have hK₂_right : T⁻¹ * (∫ s, (∫ u, K₂ (u, s) ∂ν) ∂ν) =
      (∫ s in (0 : ℝ)..t, φ ((t - s) / T) * h s) - φ 0 * ∫ s in (0 : ℝ)..t, h s := by
    have hinner : (∫ s, (∫ u, K₂ (u, s) ∂ν) ∂ν) =
        ∫ s in (0 : ℝ)..t, (∫ u in s..t, φ₁ ((t - u) / T)) * h s := by
      rw [intervalIntegral.integral_of_le ht0]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hs.2,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioc s t
      · have hmem : (t - u) / T ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hu.2) hT.le,
            (div_le_one hT).mpr (by linarith [hs.1, hu.1, htT])⟩
        have hu_ioc : u ∈ Ioc 0 t := ⟨hs.1.trans hu.1, hu.2⟩
        rw [indicator_of_mem hu_ioc, indicator_of_mem hu]
        dsimp only [K₂]
        rw [indicator_of_mem (show (u, s) ∈ S from hu.1), clampUnit_eq_of_mem hmem]
      · rw [indicator_of_notMem hu]
        by_cases hu_ioc : u ∈ Ioc 0 t
        · rw [indicator_of_mem hu_ioc]
          dsimp only [K₂]
          rw [indicator_of_notMem (show (u, s) ∉ S from fun hlt ↦ hu ⟨hlt, hu_ioc.2⟩)]
        · rw [indicator_of_notMem hu_ioc]
    rw [hinner, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hphi_int (hh_iiv.const_mul (φ 0))]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht0] at hs
    rw [← mul_assoc, integral_derivWithin_sub_left hφ hT hs.1.le hs.2 htT, sub_mul]
  have hfub₂ : (∫ u, (∫ s, K₂ (u, s) ∂ν) ∂ν) = ∫ s, (∫ u, K₂ (u, s) ∂ν) ∂ν :=
    (integral_prod K₂ hK₂_int).symm.trans (integral_prod_symm K₂ hK₂_int)
  have hK₂_scaled := congrArg (T⁻¹ * ·) (hK₂_left.symm.trans hfub₂)
  dsimp only [φ₁] at hK₂_scaled
  linarith [hK₂_scaled, hK₂_right]

/-- Continuity on $[0, T]$ of $t \mapsto \int_0^t \varphi\bigl(\frac{t - s}{T}\bigr) h(s)\,
\mathrm{d}s$ for $\varphi \in C^0([0, 1])$ and $h \in L^1([0, T])$. -/
lemma continuousOn_conv_Icc {φ h : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {T : ℝ} (hT : 0 < T) (hh : IntegrableOn h (Icc 0 T) volume) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, φ ((t - s) / T) * h s) (Icc 0 T) := by
  let ψ : ℝ → ℝ := fun v ↦ φ (clampUnit v)
  have hψ_cont : Continuous ψ := continuous_comp_clampUnit hφ
  obtain ⟨M, hM_nn, hM⟩ := exists_nonneg_bound_Icc hφ
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hh_ν : Integrable h ν := hh.mono_set Ioc_subset_Icc_self
  have heq_on : EqOn (fun t : ℝ ↦ ∫ s, (Ioc 0 t).indicator (fun s ↦ ψ ((t - s) / T) * h s) s ∂ν)
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, φ ((t - s) / T) * h s) (Icc 0 T) := fun t ht ↦ by
    dsimp only
    conv_rhs =>
      rw [intervalIntegral.integral_of_le ht.1,
        show volume.restrict (Ioc 0 t) = ν.restrict (Ioc 0 t) by
          rw [Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)],
        ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc 0 t
    · have hmem : (t - s) / T ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le, (div_le_one hT).mpr (by linarith [hs.1, ht.2])⟩
      rw [indicator_of_mem hs, indicator_of_mem hs]
      dsimp only [ψ]
      rw [clampUnit_eq_of_mem hmem]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
  refine ContinuousOn.congr ?_ heq_on.symm
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u t₀ hut ↦ ?_
  have hut_val : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hut
  refine tendsto_integral_of_dominated_convergence (fun s ↦ M * ‖h s‖)
    (fun n ↦ (((hψ_cont.comp
      ((continuous_const.sub continuous_id).div_const T)).aestronglyMeasurable).mul
      hh_ν.aestronglyMeasurable).indicator measurableSet_Ioc)
    (hh_ν.norm.const_mul M)
    (fun n ↦ .of_forall fun s ↦ ?_) ?_
  · by_cases hs : s ∈ Ioc 0 (u n : ℝ)
    · rw [indicator_of_mem hs, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · rw [indicator_of_notMem hs, norm_zero]
      exact mul_nonneg hM_nn (norm_nonneg _)
  · have hne_t₀ : ∀ᵐ s ∂ν, s ≠ (t₀ : ℝ) := by
      have hsing : {s : ℝ | ¬s ≠ (t₀ : ℝ)} = {(t₀ : ℝ)} := by ext; simp
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc, hsing]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    filter_upwards [hne_t₀, ae_restrict_mem measurableSet_Ioc] with s hs_ne hs_mem
    rcases lt_trichotomy s (t₀ : ℝ) with hlt | rfl | hgt
    · rw [indicator_of_mem (show s ∈ Ioc 0 (t₀ : ℝ) from ⟨hs_mem.1, hlt.le⟩)]
      refine ((hψ_cont.continuousAt.tendsto.comp
        ((hut_val.sub_const s).div_const T)).mul_const (h s)).congr' ?_
      filter_upwards [hut_val.eventually (eventually_gt_nhds hlt)] with n hn
      rw [indicator_of_mem (show s ∈ Ioc 0 (u n : ℝ) from ⟨hs_mem.1, hn.le⟩)]; rfl
    · exact absurd rfl hs_ne
    · rw [indicator_of_notMem (fun (h : s ∈ Ioc 0 (t₀ : ℝ)) ↦ not_lt_of_ge h.2 hgt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hut_val.eventually (eventually_lt_nhds hgt)] with n hn
      rw [indicator_of_notMem (fun (h : s ∈ Ioc 0 (u n : ℝ)) ↦ not_lt_of_ge h.2 hn)]

/-- Any parameter-dependent interval integral
$(t, \omega) \mapsto \int_0^t K(t, s) H_{s_+}(\omega)\,\mathrm{d}s$ of a strongly predictable real
process $H$ against a jointly measurable kernel $K : \mathbb{R}_{\ge 0} \times \mathbb{R} \to
\mathbb{R}$ is strongly predictable on any raw filtration $\mathcal{F}$. -/
lemma isStronglyPredictable_intervalIntegral_kernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {K : ℝ≥0 × ℝ → ℝ} (hK : Measurable K)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), K (t, s) * H s.toNNReal ω) := by
  let mpred : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let mprod : MeasurableSpace (ℝ × (ℝ≥0 × Ω)) :=
    @MeasurableSpace.prod ℝ (ℝ≥0 × Ω) Real.measurableSpace mpred
  have hfst_pred : @Measurable (ℝ≥0 × Ω) ℝ≥0 mpred _ Prod.fst := ℱ.measurable_fst_predictable
  have hq1 : @Measurable (ℝ × (ℝ≥0 × Ω)) ℝ mprod _ Prod.fst :=
    @measurable_fst ℝ (ℝ≥0 × Ω) Real.measurableSpace mpred
  have hq21 : @Measurable (ℝ × (ℝ≥0 × Ω)) ℝ≥0 mprod _ (fun q ↦ q.2.1) :=
    hfst_pred.comp (@measurable_snd ℝ (ℝ≥0 × Ω) Real.measurableSpace mpred)
  let S : Set (ℝ × (ℝ≥0 × Ω)) := {q | 0 < q.1 ∧ q.1 < (q.2.1 : ℝ)}
  have hS_meas : MeasurableSet[mprod] S :=
    (measurableSet_lt measurable_const hq1).inter
      (measurableSet_lt hq1 (NNReal.continuous_coe.measurable.comp hq21))
  let Φ : ℝ × (ℝ≥0 × Ω) → ℝ≥0 × Ω := fun q ↦ (q.1.toNNReal, q.2.2)
  have hgen : ∀ E : Set (ℝ≥0 × Ω), MeasurableSet[mpred] E →
      MeasurableSet[mprod] (S ∩ Φ ⁻¹' E) := by
    intro E hE
    refine MeasurableSpace.generateFrom_induction
      ({s | ∃ A, MeasurableSet[ℱ ⊥] A ∧ s = {⊥} ×ˢ A} ∪
        {s | ∃ i A, MeasurableSet[ℱ i] A ∧ s = Set.Ioi i ×ˢ A})
      (fun E _ ↦ MeasurableSet[mprod] (S ∩ Φ ⁻¹' E))
      ?_ ?_ ?_ ?_ E hE
    · rintro E (⟨A, _, rfl⟩ | ⟨i, A, hA, rfl⟩) _
      · have hemp : S ∩ Φ ⁻¹' ({⊥} ×ˢ A) = ∅ := by
          ext ⟨s, t, ω⟩
          simp only [S, Φ, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod,
            mem_singleton_iff, bot_eq_zero, Real.toNNReal_eq_zero, mem_empty_iff_false,
            iff_false, not_and]
          intro ⟨hs0, _⟩ hsle _
          linarith
        rw [hemp]
        exact MeasurableSet.empty
      · have hIoi_pred : MeasurableSet[mpred] (Set.Ioi i ×ˢ A) :=
          MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨i, A, hA, rfl⟩)
        have heq : S ∩ Φ ⁻¹' (Set.Ioi i ×ˢ A) =
            (S ∩ {q | (i : ℝ) < q.1}) ∩ (Prod.snd ⁻¹' (Set.Ioi i ×ˢ A)) := by
          ext ⟨s, t, ω⟩
          simp only [S, Φ, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioi]
          constructor
          · rintro ⟨⟨hs0, hst⟩, his, hω⟩
            have his' : (i : ℝ) < s := by
              have h := NNReal.coe_lt_coe.mpr his
              rwa [Real.coe_toNNReal s hs0.le] at h
            exact ⟨⟨⟨hs0, hst⟩, his'⟩, NNReal.coe_lt_coe.mp (his'.trans hst), hω⟩
          · rintro ⟨⟨⟨hs0, hst⟩, his⟩, _, hω⟩
            refine ⟨⟨hs0, hst⟩, ?_, hω⟩
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs0.le]
            exact his
        rw [heq]
        exact (hS_meas.inter (measurableSet_lt measurable_const hq1)).inter
          ((@measurable_snd ℝ (ℝ≥0 × Ω) Real.measurableSpace mpred) hIoi_pred)
    · simp only [preimage_empty, inter_empty, MeasurableSet.empty]
    · intro B _ hB
      have hdiff : S ∩ Φ ⁻¹' Bᶜ = S \ (S ∩ Φ ⁻¹' B) := by
        ext q; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff]; tauto
      rw [hdiff]
      exact hS_meas.diff hB
    · intro g _ hg
      rw [preimage_iUnion, inter_iUnion]
      exact MeasurableSet.iUnion hg
  have hH_meas : @Measurable (ℝ≥0 × Ω) ℝ mpred _ (Function.uncurry H) := hH.measurable
  let ψH : ℝ × (ℝ≥0 × Ω) → ℝ := S.indicator fun q ↦ H q.1.toNNReal q.2.2
  have hψH_meas : @Measurable (ℝ × (ℝ≥0 × Ω)) ℝ mprod _ ψH := by
    intro B hB
    by_cases h0 : (0 : ℝ) ∈ B
    · have hpre : ψH ⁻¹' B = (S ∩ Φ ⁻¹' (Function.uncurry H ⁻¹' B)) ∪ Sᶜ := by
        ext q
        by_cases hq : q ∈ S <;> simp [ψH, Φ, hq, h0]
      rw [hpre]
      exact (hgen _ (hH_meas hB)).union hS_meas.compl
    · have hpre : ψH ⁻¹' B = S ∩ Φ ⁻¹' (Function.uncurry H ⁻¹' B) := by
        ext q
        by_cases hq : q ∈ S <;> simp [ψH, Φ, hq, h0]
      rw [hpre]
      exact hgen _ (hH_meas hB)
  have hK_prod : @Measurable (ℝ × (ℝ≥0 × Ω)) ℝ mprod _ (fun q ↦ K (q.2.1, q.1)) :=
    hK.comp (hq21.prodMk hq1)
  let F : ℝ → (ℝ≥0 × Ω) → ℝ := fun s p ↦
    if 0 < s ∧ s < (p.1 : ℝ) then K (p.1, s) * H s.toNNReal p.2 else 0
  have hF_unc : Function.uncurry F = fun q ↦ K (q.2.1, q.1) * ψH q := by
    ext ⟨s, t, ω⟩
    by_cases h : 0 < s ∧ s < (t : ℝ) <;> simp [F, ψH, S, h]
  have hF_sm : @StronglyMeasurable (ℝ × (ℝ≥0 × Ω)) ℝ _ mprod (Function.uncurry F) := by
    let : MeasurableSpace (ℝ × (ℝ≥0 × Ω)) := mprod
    rw [hF_unc]
    exact (hK_prod.mul hψH_meas).stronglyMeasurable
  let : MeasurableSpace (ℝ≥0 × Ω) := mpred
  have hint_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ∫ s : ℝ, F s p) :=
    hF_sm.integral_prod_left
  have hint_eq : (fun p : ℝ≥0 × Ω ↦ ∫ s : ℝ, F s p) =
      Function.uncurry (fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), K (t, s) * H s.toNNReal ω) := by
    ext ⟨t, ω⟩
    simp only [Function.uncurry, intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioo (0 : ℝ) (t : ℝ)
    · rw [indicator_of_mem hs]
      simp [F, mem_Ioo.mp hs]
    · rw [indicator_of_notMem hs]
      simp [F, show ¬(0 < s ∧ s < (t : ℝ)) from fun h ↦ hs h]
  change StronglyMeasurable[mpred] _
  rwa [← hint_eq]

end CalculusAndPredictability

end Papers.arxiv_2410_00278

end
end
