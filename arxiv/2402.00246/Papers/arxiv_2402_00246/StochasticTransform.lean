module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert C. Soewongsono, Michael J. Landis,
   "A Diffusion-Based Approach for Simulating Forward-in-Time State-Dependent Speciation and
   Extinction Dynamics", arXiv:2402.00246 (v2), https://arxiv.org/abs/2402.00246. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00246.Defs
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Stochastic Process Transformations and ClaSSE Diffusion Moments

Formalization of one-dimensional and multivariate stochastic process transformations, discrete
single-step ClaSSE jump-measure moments and their infinitesimal $\Delta t \to 0^+$ limits,
relative state-frequency diffusion parameters, and the binary-state BiSSE specialization
(`arXiv:2402.00246v2`, Sections 2.2–2.3 and Appendices 8.1–8.3) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_00246.twiceDiffDomain`,
  `Papers.arxiv_2402_00246.diffusionGenerator_comp_twiceDiff`,
  `Papers.arxiv_2402_00246.ito_transformation_formula`,
  `Papers.arxiv_2402_00246.ito_transformation_isItoProcess`: twice-differentiable chain rule,
  Stroock–Varadhan martingale-problem intertwining, and pathwise Brownian Itô process formula for
  monotone transformations $Y = g(Z)$.
* `Papers.arxiv_2402_00246.multivariateDiffusionGenerator_speciesTotalCount`,
  `Papers.arxiv_2402_00246.two_mul_bilinearCarreDuChamp_speciesTotalCount`,
  `Papers.arxiv_2402_00246.stochastic_transform_mean_variance_on`,
  `Papers.arxiv_2402_00246.stochastic_transform_mean_variance`,
  `Papers.arxiv_2402_00246.eq1_second_partial_zero_of_nontrivial`: total-count generator
  identities, general $C^2$ multivariate infinitesimal mean and variance formulas for independent
  coordinates, and Cauchy separability rigidity of additive decompositions.
* `Papers.arxiv_2402_00246.isProbabilityMeasure_jumpStepMeasure`,
  `Papers.arxiv_2402_00246.jumpStepMeasure_real_add_one`,
  `Papers.arxiv_2402_00246.jumpStepMeasure_real_sub_one`,
  `Papers.arxiv_2402_00246.jumpStepMeasure_real_self`,
  `Papers.arxiv_2402_00246.integral_id_jumpStepMeasure`,
  `Papers.arxiv_2402_00246.integral_sq_jumpStepMeasure`,
  `Papers.arxiv_2402_00246.integral_sub_sq_jumpStepMeasure`,
  `Papers.arxiv_2402_00246.infinitesimal_mean_variance_count`,
  `Papers.arxiv_2402_00246.classe_infinitesimal_mean_variance`: discrete birth-death step
  measure moments and $\Delta t \to 0^+$ infinitesimal mean and variance limits.
* `Papers.arxiv_2402_00246.coordPartial_stateFrequency_self`,
  `Papers.arxiv_2402_00246.coordPartial_stateFrequency_ne`,
  `Papers.arxiv_2402_00246.coordPartial_twice_stateFrequency_self`,
  `Papers.arxiv_2402_00246.coordPartial_twice_stateFrequency_ne`,
  `Papers.arxiv_2402_00246.contDiffOn_stateFrequency`,
  `Papers.arxiv_2402_00246.stateFrequency_infinitesimal_mean_variance`,
  `Papers.arxiv_2402_00246.bisseStepProbs`, `Papers.arxiv_2402_00246.bisseCountMean`,
  `Papers.arxiv_2402_00246.bisseCountVariance`,
  `Papers.arxiv_2402_00246.bisseCountMean_state_one`,
  `Papers.arxiv_2402_00246.bisseCountVariance_state_one`,
  `Papers.arxiv_2402_00246.bisseCountMean_state_two`,
  `Papers.arxiv_2402_00246.bisseCountVariance_state_two`,
  `Papers.arxiv_2402_00246.bisse_infinitesimal_mean_variance`: partial derivatives and
  infinitesimal diffusion parameters of relative state frequencies $\Pi_i = N_i / N$, together
  with the binary-state BiSSE specialization on `Fin 2`.

## Source correspondence

* `main.tex`, Section 2.2 (`\label{sec:transform}`, lines 126–168)
  and Appendix 8.1 (`\label{subsec::stochtrans}`, lines 1215–1235):
  Theorem 1 and Lemma 1 (`\label{lemma::stochtrans}`, Eqs. `\label{eq1}`).
* `main.tex`, Section 2.3 (`\label{subsec::classe}`, lines 179–284)
  and Appendices 8.2–8.3 (`\label{subsec::geosseNpar}`,
  lines 1236–1314): Eq. `\label{eq:transition}`, Lemma 2, Lemma 3, and BiSSE specialization
  (Eqs. (8)–(9)).

## Formalization Notes

In Section 2.2 Eq. `\label{eq1}` (lines 143–148) and Appendix 8.1 (lines 1218–1234) of
`arXiv:2402.00246v2`, writing $X$ simultaneously as $g(\sum_i n_i)$ and $\sum_i h(n_i)$ forces
$h'' \equiv 0$ when $|S| \ge 2$ (`eq1_second_partial_zero_of_nontrivial`) and excludes
$\Pi_i(n) = n_i / \sum_j n_j$. We prove Eqs. `\label{eq::itomean}`–`\label{eq::itovariance}` for
arbitrary $C^2$ observables $X$ (`stochastic_transform_mean_variance_on`,
`stochastic_transform_mean_variance`) so the application to $\Pi_i$ holds directly.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_00246

/-! ### 1. One-Dimensional Itô Transformation Formula -/

section OneDimensionalTransform

/-- Observable domain $\{f : \mathbb{R} \to \mathbb{R} \mid f \text{ and } f' \text{ are
differentiable on } \mathbb{R}\}$ of globally twice-differentiable real functions. -/
def twiceDiffDomain : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | Differentiable ℝ f ∧ Differentiable ℝ (deriv f)}

lemma twiceDiffDomain_def :
    twiceDiffDomain = {f : ℝ → ℝ | Differentiable ℝ f ∧ Differentiable ℝ (deriv f)} := by rfl

@[simp]
lemma mem_twiceDiffDomain_iff (f : ℝ → ℝ) :
    f ∈ twiceDiffDomain ↔ Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by rfl

private lemma injective_of_strictMono_or_strictAnti {g : ℝ → ℝ}
    (hmono : StrictMono g ∨ StrictAnti g) : Function.Injective g :=
  hmono.elim StrictMono.injective StrictAnti.injective

/-- Twice-differentiable chain rule for `ProbabilityTheory.diffusionGenerator`. -/
theorem diffusionGenerator_comp_twiceDiff (μ σSq : ℝ → ℝ) {g f : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hdg : Differentiable ℝ (deriv g))
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f)) (z : ℝ) :
    diffusionGenerator μ σSq (f ∘ g) z =
      (μ z * deriv g z + (1 / 2 : ℝ) * σSq z * deriv (deriv g) z) * deriv f (g z) +
        (1 / 2 : ℝ) * (σSq z * (deriv g z) ^ 2) * deriv (deriv f) (g z) := by
  have hd1 : deriv (f ∘ g) = fun x ↦ deriv f (g x) * deriv g x :=
    funext fun x ↦ deriv_comp x (hf (g x)) (hg x)
  have hd_comp : DifferentiableAt ℝ (fun x ↦ deriv f (g x)) z := (hdf (g z)).comp z (hg z)
  have hd2 : deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * (deriv g z) ^ 2 + deriv f (g z) * deriv (deriv g) z := by
    rw [hd1, deriv_fun_mul hd_comp (hdg z),
      show deriv (fun x ↦ deriv f (g x)) z = deriv (deriv f) (g z) * deriv g z from
        deriv_comp z (hdf (g z)) (hg z)]; ring
  rw [diffusionGenerator_apply, deriv_comp z (hf (g z)) (hg z), hd2]; ring

private lemma comp_mem_twiceDiffDomain {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hdg : Differentiable ℝ (deriv g))
    ⦃f : ℝ → ℝ⦄ (hf : f ∈ twiceDiffDomain) : f ∘ g ∈ twiceDiffDomain := by
  rw [mem_twiceDiffDomain_iff] at hf ⊢
  have hd1 : deriv (f ∘ g) = fun x ↦ deriv f (g x) * deriv g x :=
    funext fun x ↦ deriv_comp x (hf.1 (g x)) (hg x)
  exact ⟨hf.1.comp hg, hd1 ▸ (hf.2.comp hg).mul hdg⟩

/-- Evaluation of `transformedDrift` at $y = g(z)$ for a strictly monotone function $g$. -/
theorem transformedDrift_comp_self (μ σSq : ℝ → ℝ) {g : ℝ → ℝ}
    (hmono : StrictMono g ∨ StrictAnti g) (z : ℝ) :
    transformedDrift μ σSq g (g z) =
      μ z * deriv g z + (1 / 2 : ℝ) * σSq z * deriv (deriv g) z := by
  rw [transformedDrift_apply,
    Function.leftInverse_invFun (injective_of_strictMono_or_strictAnti hmono) z]

/-- Evaluation of `transformedVariance` at $y = g(z)$ for a strictly monotone function $g$. -/
theorem transformedVariance_comp_self (σSq : ℝ → ℝ) {g : ℝ → ℝ}
    (hmono : StrictMono g ∨ StrictAnti g) (z : ℝ) :
    transformedVariance σSq g (g z) = σSq z * (deriv g z) ^ 2 := by
  rw [transformedVariance_apply,
    Function.leftInverse_invFun (injective_of_strictMono_or_strictAnti hmono) z]

universe u in
/-- One-dimensional Itô transformation formula for strictly monotone twice-differentiable maps
$g : \mathbb{R} \to \mathbb{R}$: evaluates `transformedDrift` and `transformedVariance` at
$y = g(z)$, proves generator intertwining on `twiceDiffDomain`, and pushes Stroock–Varadhan
martingale-problem solutions $Z$ forward to $Y_t = g(Z_t)$. -/
theorem ito_transformation_formula (μ σSq : ℝ → ℝ) {g : ℝ → ℝ}
    (hmono : StrictMono g ∨ StrictAnti g)
    (hg : Differentiable ℝ g) (hdg : Differentiable ℝ (deriv g)) :
    (∀ z : ℝ, transformedDrift μ σSq g (g z) =
        μ z * deriv g z + (1 / 2 : ℝ) * σSq z * deriv (deriv g) z) ∧
      (∀ z : ℝ, transformedVariance σSq g (g z) = σSq z * (deriv g z) ^ 2) ∧
      (∀ ⦃f : ℝ → ℝ⦄, f ∈ twiceDiffDomain →
        diffusionGenerator μ σSq (f ∘ g) =
          diffusionGenerator (transformedDrift μ σSq g) (transformedVariance σSq g) f ∘ g) ∧
      (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
          {Z : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        IsMartingaleProblemSolution (diffusionGenerator μ σSq) twiceDiffDomain ℱ Z P →
          IsMartingaleProblemSolution
            (diffusionGenerator (transformedDrift μ σSq g) (transformedVariance σSq g))
            twiceDiffDomain ℱ (fun t ω ↦ g (Z t ω)) P) := by
  have hinter : ∀ ⦃f : ℝ → ℝ⦄, f ∈ twiceDiffDomain →
      diffusionGenerator μ σSq (f ∘ g) =
        diffusionGenerator (transformedDrift μ σSq g) (transformedVariance σSq g) f ∘ g := by
    intro f hf; rw [mem_twiceDiffDomain_iff] at hf; ext z
    rw [Function.comp_apply, diffusionGenerator_comp_twiceDiff μ σSq hg hdg hf.1 hf.2 z,
      diffusionGenerator_apply, transformedDrift_comp_self μ σSq hmono z,
      transformedVariance_comp_self σSq hmono z]
  exact ⟨transformedDrift_comp_self μ σSq hmono, transformedVariance_comp_self σSq hmono,
    hinter, fun hZ ↦ hZ.map g (comp_mem_twiceDiffDomain hg hdg) hinter⟩

/-- Pathwise Brownian Itô process version of the monotone transformation formula for
$g \in C^2(\mathbb{R})$. -/
theorem ito_transformation_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W Z : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (μ σ : ℝ → ℝ) {g : ℝ → ℝ}
    (hZ : IsItoProcess ℱ W P Z (fun t ω ↦ μ (Z t ω)) (fun t ω ↦ σ (Z t ω)))
    (hmono : StrictMono g ∨ StrictAnti g) (hg : ContDiff ℝ 2 g) :
    IsItoProcess ℱ W P (fun t ω ↦ g (Z t ω))
      (fun t ω ↦ transformedDrift μ (fun z ↦ (σ z) ^ 2) g (g (Z t ω)))
      (fun t ω ↦ deriv g (Z t ω) * σ (Z t ω)) ∧
      ∀ (t : ℝ≥0) (ω : Ω),
        (deriv g (Z t ω) * σ (Z t ω)) ^ 2 =
          transformedVariance (fun z ↦ (σ z) ^ 2) g (g (Z t ω)) := by
  have hcomp := hZ.comp_contDiff hg
  have hdrift : (fun (t : ℝ≥0) (ω : Ω) ↦ deriv g (Z t ω) * μ (Z t ω) +
      (1 / 2) * deriv (deriv g) (Z t ω) * (σ (Z t ω)) ^ 2) =
      fun t ω ↦ transformedDrift μ (fun z ↦ (σ z) ^ 2) g (g (Z t ω)) := by
    ext t ω; rw [transformedDrift_comp_self μ (fun z ↦ (σ z) ^ 2) hmono (Z t ω)]; ring
  refine ⟨hdrift ▸ hcomp, fun t ω ↦ ?_⟩
  rw [transformedVariance_comp_self (fun z ↦ (σ z) ^ 2) hmono (Z t ω)]; ring

end OneDimensionalTransform

/-! ### 2. Multivariate Stochastic Transformations for Independent Coordinates -/

section MultivariateTransform

private lemma speciesTotalCount_update {S : Type*} [Fintype S] [DecidableEq S]
    (n : S → ℝ) (i : S) (t : ℝ) :
    speciesTotalCount (Function.update n i t) = t + (speciesTotalCount n - n i) := by
  rw [speciesTotalCount_apply, speciesTotalCount_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) t n]
  ring

private lemma coordPartial_speciesTotalCount {S : Type*} [Fintype S] [DecidableEq S]
    (i : S) (n : S → ℝ) : coordPartial i speciesTotalCount n = 1 := by
  rw [coordPartial_eq_deriv_update,
    show (fun t : ℝ ↦ speciesTotalCount (Function.update n i t)) =
      fun t : ℝ ↦ t + (speciesTotalCount n - n i) from funext (speciesTotalCount_update n i)]
  exact ((hasDerivAt_id (n i)).add_const _).deriv

private lemma contDiff_two_speciesTotalCount {S : Type*} [Fintype S] :
    ContDiff ℝ 2 (speciesTotalCount (S := S)) := by
  rw [speciesTotalCount_def]
  exact ContDiff.sum fun j _ ↦ contDiff_apply ℝ (fun _ : S ↦ ℝ) j

/-- Action of the independent-coordinate multivariate diffusion generator on `speciesTotalCount`
equals the sum of coordinate drifts $\sum_{i \in S} \mu_i$. -/
theorem multivariateDiffusionGenerator_speciesTotalCount {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) (n : S → ℝ) :
    multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)) speciesTotalCount n =
      ∑ i : S, μ n i := by
  have h1 : ∀ j : S, coordPartial j (speciesTotalCount (S := S)) = fun _ ↦ 1 :=
    fun j ↦ funext (coordPartial_speciesTotalCount j)
  rw [multivariateDiffusionGenerator_apply]
  simp_rw [h1, coordPartial_const, mul_one, mul_zero, Finset.sum_const_zero, mul_zero, add_zero]

/-- Twice the diagonal carré du champ of `speciesTotalCount` under independent coordinates equals
the sum of coordinate variances $\sum_{i \in S} \sigma_i^2$. -/
theorem two_mul_bilinearCarreDuChamp_speciesTotalCount {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) (n : S → ℝ) :
    2 * bilinearCarreDuChamp
        (multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)))
        speciesTotalCount speciesTotalCount n =
      ∑ i : S, σSq n i := by
  rw [bilinearCarreDuChamp_multivariateDiffusionGenerator_self μ
    (fun m ↦ Matrix.diagonal (σSq m)) contDiff_two_speciesTotalCount n]
  simp_rw [coordPartial_speciesTotalCount, mul_one, Matrix.diagonal_apply, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma coordPartial_congr_nhds {S : Type*} [DecidableEq S] (i : S)
    {f₁ f₂ : (S → ℝ) → ℝ} {x : S → ℝ} (h : f₁ =ᶠ[𝓝 x] f₂) :
    coordPartial i f₁ x = coordPartial i f₂ x := by
  rw [coordPartial_apply, coordPartial_apply, lineDeriv, lineDeriv]
  have hcont : Continuous (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 x) := by
    simpa using hcont.tendsto 0
  exact (h.comp_tendsto htend).deriv_eq

private lemma coordPartial_mul_at {S : Type*} [DecidableEq S] (i : S)
    {f g : (S → ℝ) → ℝ} {x : S → ℝ}
    (hf : LineDifferentiableAt ℝ f x (Pi.single i 1))
    (hg : LineDifferentiableAt ℝ g x (Pi.single i 1)) :
    coordPartial i (fun y ↦ f y * g y) x =
      coordPartial i f x * g x + f x * coordPartial i g x :=
  vecFieldAct_mul_of_lineDifferentiableAt (fun _ ↦ Pi.single i 1) hf hg

private lemma differentiableAt_coordPartial_of_contDiffOn {S : Type*} [Fintype S] [DecidableEq S]
    (j : S) {X : (S → ℝ) → ℝ} {U : Set (S → ℝ)} (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    {n : S → ℝ} (hn : n ∈ U) : DifferentiableAt ℝ (coordPartial j X) n := by
  have hdf_cd : ContDiffOn ℝ 1 (fderivWithin ℝ X U) U :=
    hX.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (fderivWithin ℝ X U) n :=
    (hdf_cd.contDiffAt (hU.mem_nhds hn)).differentiableAt one_ne_zero
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : S → ℝ)
  have heval_diff : DifferentiableAt ℝ (fun y ↦ L (fderivWithin ℝ X U y)) n :=
    (L.differentiableAt (x := fderivWithin ℝ X U n)).comp n hdf_diff
  refine heval_diff.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hn] with y hy
  have hdy : DifferentiableAt ℝ X y :=
    (hX.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  rw [coordPartial_apply, hdy.lineDeriv_eq_fderiv,
    fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hy) hdy]; rfl

private lemma multivariateDiffusionGenerator_diag_eq_mean {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) (X : (S → ℝ) → ℝ) (n : S → ℝ) :
    multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)) X n =
      multivariateTransformedMean μ σSq X n := by
  rw [multivariateDiffusionGenerator_apply, multivariateTransformedMean_apply]
  have hdiag : ∀ i : S,
      (∑ j : S, Matrix.diagonal (σSq n) i j * coordPartial i (coordPartial j X) n) =
        coordPartial i (coordPartial i X) n * σSq n i := fun i ↦ by
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
  simp only [hdiag]
  rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]

/-- Local $C^2$ multivariate stochastic transformation formulas on an open domain
$U \subseteq (S \to \mathbb{R})$ for independent coordinates. -/
theorem stochastic_transform_mean_variance_on {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) {X : (S → ℝ) → ℝ} {U : Set (S → ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) {n : S → ℝ} (hn : n ∈ U) :
    multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)) X n =
        multivariateTransformedMean μ σSq X n ∧
      2 * bilinearCarreDuChamp
          (multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m))) X X n =
        multivariateTransformedVariance σSq X n ∧
      ∀ ⦃f : ℝ → ℝ⦄, ContDiff ℝ 2 f →
        multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)) (f ∘ X) n =
          multivariateTransformedMean μ σSq X n * deriv f (X n) +
            (1 / 2 : ℝ) * multivariateTransformedVariance σSq X n * deriv (deriv f) (X n) := by
  have hdX : ∀ y ∈ U, DifferentiableAt ℝ X y :=
    fun y hy ↦ (hX.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  have hd_cp : ∀ j : S, DifferentiableAt ℝ (coordPartial j X) n :=
    fun j ↦ differentiableAt_coordPartial_of_contDiffOn j hU hX hn
  refine ⟨multivariateDiffusionGenerator_diag_eq_mean μ σSq X n, ?_, ?_⟩
  · have hsq1 : ∀ i : S, coordPartial i (X * X) =ᶠ[𝓝 n] fun y ↦ 2 * X y * coordPartial i X y := by
      intro i; filter_upwards [hU.mem_nhds hn] with y hy
      have hm := coordPartial_mul_at i (hdX y hy).lineDifferentiableAt
        (hdX y hy).lineDifferentiableAt
      change coordPartial i (X * X) y = _ at hm; rw [hm]; ring
    have hsq2 : ∀ i : S, coordPartial i (coordPartial i (X * X)) n =
        2 * (coordPartial i X n) ^ 2 + 2 * X n * coordPartial i (coordPartial i X) n := fun i ↦ by
      rw [coordPartial_congr_nhds i (hsq1 i),
        show (fun y ↦ 2 * X y * coordPartial i X y) = fun y ↦ (2 * X y) * coordPartial i X y
          from rfl,
        coordPartial_mul_at i ((hdX n hn).const_mul 2).lineDifferentiableAt
          (hd_cp i).lineDifferentiableAt,
        coordPartial_eq_deriv_update i (fun y ↦ 2 * X y), deriv_const_mul_field 2,
        ← coordPartial_eq_deriv_update]; ring
    rw [bilinearCarreDuChamp_apply,
      multivariateDiffusionGenerator_diag_eq_mean μ σSq (X * X) n,
      multivariateDiffusionGenerator_diag_eq_mean μ σSq X n,
      multivariateTransformedMean_apply, multivariateTransformedMean_apply,
      multivariateTransformedVariance_apply]
    simp_rw [fun i ↦ (hsq1 i).self_of_nhds, hsq2]
    have hs1 : (∑ i : S, 2 * X n * coordPartial i X n * μ n i) =
        2 * X n * ∑ i : S, coordPartial i X n * μ n i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ i : S, (2 * (coordPartial i X n) ^ 2 +
          2 * X n * coordPartial i (coordPartial i X) n) * σSq n i) =
        2 * (∑ i : S, (coordPartial i X n) ^ 2 * σSq n i) +
          2 * X n * ∑ i : S, coordPartial i (coordPartial i X) n * σSq n i := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2]; ring
  · intro f hf
    have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
    have hd2f : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
    have hcomp_line : ∀ (g : ℝ → ℝ) (hg : Differentiable ℝ g) (i : S) {y : S → ℝ},
        y ∈ U → coordPartial i (g ∘ X) y = deriv g (X y) * coordPartial i X y := by
      intro g hg i y hy
      rw [coordPartial_apply, coordPartial_apply, lineDeriv, lineDeriv]
      have h0 : y + (0 : ℝ) • Pi.single i (1 : ℝ) = y := by simp
      rw [show (fun t : ℝ ↦ (g ∘ X) (y + t • Pi.single i 1)) =
          g ∘ fun t : ℝ ↦ X (y + t • Pi.single i 1) from rfl,
        deriv_comp (0 : ℝ) (h0.symm ▸ hg (X y)) (hdX y hy).lineDifferentiableAt, h0]
    have hc1 : ∀ i : S, coordPartial i (f ∘ X) =ᶠ[𝓝 n]
        fun y ↦ deriv f (X y) * coordPartial i X y := fun i ↦ by
      filter_upwards [hU.mem_nhds hn] with y hy using hcomp_line f hdf i hy
    have hc2 : ∀ i : S, coordPartial i (coordPartial i (f ∘ X)) n =
        deriv (deriv f) (X n) * (coordPartial i X n) ^ 2 +
          deriv f (X n) * coordPartial i (coordPartial i X) n := fun i ↦ by
      rw [coordPartial_congr_nhds i (hc1 i),
        show (fun y ↦ deriv f (X y) * coordPartial i X y) =
          fun y ↦ (deriv f ∘ X) y * coordPartial i X y from rfl,
        coordPartial_mul_at i ((hd2f (X n)).comp n (hdX n hn)).lineDifferentiableAt
          (hd_cp i).lineDifferentiableAt,
        hcomp_line (deriv f) hd2f i hn]; dsimp only [Function.comp_apply]; ring
    rw [multivariateDiffusionGenerator_diag_eq_mean μ σSq (f ∘ X) n,
      multivariateTransformedMean_apply, multivariateTransformedMean_apply,
      multivariateTransformedVariance_apply]
    simp_rw [fun i ↦ (hc1 i).self_of_nhds, hc2]
    have hs1 : (∑ i : S, deriv f (X n) * coordPartial i X n * μ n i) =
        deriv f (X n) * ∑ i : S, coordPartial i X n * μ n i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ i : S, (deriv (deriv f) (X n) * (coordPartial i X n) ^ 2 +
          deriv f (X n) * coordPartial i (coordPartial i X) n) * σSq n i) =
        deriv (deriv f) (X n) * (∑ i : S, (coordPartial i X n) ^ 2 * σSq n i) +
          deriv f (X n) * ∑ i : S, coordPartial i (coordPartial i X) n * σSq n i := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2]; ring

/-- Global $C^2$ multivariate stochastic transformation formulas for independent coordinates. -/
theorem stochastic_transform_mean_variance {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) {X : (S → ℝ) → ℝ} (hX : ContDiff ℝ 2 X) (n : S → ℝ) :
    multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)) X n =
        multivariateTransformedMean μ σSq X n ∧
      2 * bilinearCarreDuChamp
          (multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m))) X X n =
        multivariateTransformedVariance σSq X n ∧
      ∀ ⦃f : ℝ → ℝ⦄, ContDiff ℝ 2 f →
        multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)) (f ∘ X) n =
          multivariateTransformedMean μ σSq X n * deriv f (X n) +
            (1 / 2 : ℝ) * multivariateTransformedVariance σSq X n * deriv (deriv f) (X n) :=
  stochastic_transform_mean_variance_on μ σSq isOpen_univ hX.contDiffOn (mem_univ n)

/-- Cauchy separability rigidity on state spaces with at least two distinct elements $i \neq j$:
if $h : \mathbb{R} \to \mathbb{R}$ is differentiable and $\sum_{k \in S} h(n_k) = g(\sum_{k \in S}
n_k)$ for all $n$, then $h''(x) = 0$ and $h(x) = h(0) + h'(0) x$ for all $x \in \mathbb{R}$. -/
theorem eq1_second_partial_zero_of_nontrivial {S : Type*} [Fintype S] {i j : S} (hij : i ≠ j)
    {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hsep : ∃ g : ℝ → ℝ, ∀ n : S → ℝ, g (∑ k : S, n k) = ∑ k : S, h (n k)) :
    (∀ x : ℝ, deriv (deriv h) x = 0) ∧ ∀ x : ℝ, h x = h 0 + deriv h 0 * x := by
  classical
  obtain ⟨g, hg⟩ := hsep
  have hderiv_const : ∀ x : ℝ, deriv h x = deriv h 0 := fun x ↦ by
    let m : ℝ → S → ℝ := fun t k ↦ if k = i then x + t else if k = j then -t else 0
    let rest : Finset S := (Finset.univ.erase j).erase i
    have hi_erase : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hsum_univ : ∀ f : S → ℝ, ∑ k : S, f k = f j + (f i + ∑ k ∈ rest, f k) := fun f ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_erase]
    have hm_sum : ∀ t : ℝ, ∑ k : S, m t k = x := fun t ↦ by
      rw [hsum_univ]
      have h0 : ∑ k ∈ rest, m t k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [m, hki, hkj]
      simp only [m, hij.symm, ↓reduceIte, h0]; ring
    have hm_hsum : ∀ t : ℝ, ∑ k : S, h (m t k) =
        h (-t) + (h (x + t) + ∑ _k ∈ rest, h 0) := fun t ↦ by
      rw [hsum_univ]
      have h0 : ∑ k ∈ rest, h (m t k) = ∑ _k ∈ rest, h 0 := Finset.sum_congr rfl fun k hk ↦ by
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [m, hki, hkj]
      simp [m, hij.symm, h0]
    have hconst : (fun t : ℝ ↦ h (-t) + (h (x + t) + ∑ _k ∈ rest, h 0)) = fun _ ↦ g x := by
      ext t; rw [← hm_hsum t, ← hg (m t), hm_sum t]
    have hd1 : HasDerivAt (fun t : ℝ ↦ h (-t)) (deriv h (-0) * (-1)) 0 :=
      (hh (-0)).hasDerivAt.comp 0 (hasDerivAt_id' 0).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ h (x + t) + ∑ _k ∈ rest, h 0)
        (deriv h (x + 0) * (0 + 1)) 0 :=
      ((hh (x + 0)).hasDerivAt.comp 0 ((hasDerivAt_const 0 x).fun_add (hasDerivAt_id' 0))).add_const
        _
    have heq : deriv h (-0) * (-1) + deriv h (x + 0) * (0 + 1) = 0 :=
      (hconst ▸ hd1.fun_add hd2).unique (hasDerivAt_const 0 (g x))
    simp only [neg_zero, add_zero, zero_add, mul_one] at heq; linarith
  have hd_eq : deriv h = fun _ ↦ deriv h 0 := funext hderiv_const
  refine ⟨fun x ↦ by rw [hd_eq, deriv_const], fun x ↦ ?_⟩
  have hdiff_zero : ∀ y : ℝ, deriv (fun z : ℝ ↦ h z - deriv h 0 * z) y = 0 := fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ h z - deriv h 0 * z) (deriv h y - deriv h 0 * 1) y :=
      (hh y).hasDerivAt.fun_sub ((hasDerivAt_id' y).const_mul (deriv h 0))
    rw [hd.deriv, hderiv_const y, mul_one, sub_self]
  have hsub := is_const_of_deriv_eq_zero (f := fun z : ℝ ↦ h z - deriv h 0 * z)
    (hh.fun_sub (differentiable_fun_id.const_mul _)) hdiff_zero x 0
  linarith

end MultivariateTransform

/-! ### 3. Single-Step ClaSSE Jump Measure and Infinitesimal Moments -/

section JumpStepMoments

private lemma dirac_singleton_apply (a b : ℝ) :
    Measure.dirac a ({b} : Set ℝ) = if a = b then 1 else 0 := by
  rw [Measure.dirac_apply' a (measurableSet_singleton b)]
  by_cases h : a = b <;> simp [h]

/-- Under nonnegative event rates and $\Delta t \ge 0$ with
$(\mathbb{P}_i^+ + \mathbb{P}_i^-) \Delta t \le 1$, `jumpStepMeasure` is a probability measure. -/
theorem isProbabilityMeasure_jumpStepMeasure (n : ℝ) {pPlus pMinus dt : ℝ}
    (hdt : 0 ≤ dt) (hpPlus : 0 ≤ pPlus) (hpMinus : 0 ≤ pMinus)
    (hsum : (pPlus + pMinus) * dt ≤ 1) :
    IsProbabilityMeasure (jumpStepMeasure n pPlus pMinus dt) := by
  refine ⟨?_⟩
  have ha : 0 ≤ pPlus * dt := mul_nonneg hpPlus hdt
  have hb : 0 ≤ pMinus * dt := mul_nonneg hpMinus hdt
  have hc : 0 ≤ 1 - (pPlus + pMinus) * dt := sub_nonneg.mpr hsum
  rw [jumpStepMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc,
    show pPlus * dt + pMinus * dt + (1 - (pPlus + pMinus) * dt) = 1 by ring, ENNReal.ofReal_one]

/-- Single-step gain probability
`(jumpStepMeasure n pPlus pMinus dt).real {n + 1} = pPlus * dt`. -/
theorem jumpStepMeasure_real_add_one (n : ℝ) {pPlus pMinus dt : ℝ}
    (hdt : 0 ≤ dt) (hpPlus : 0 ≤ pPlus) :
    (jumpStepMeasure n pPlus pMinus dt).real {n + 1} = pPlus * dt := by
  have h1 : n - 1 ≠ n + 1 := by linarith
  have h2 : n ≠ n + 1 := by linarith
  rw [Measure.real_def, jumpStepMeasure_def]
  simp only [add_apply, smul_apply, dirac_singleton_apply, ↓reduceIte, h1, h2,
    smul_eq_mul, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal (mul_nonneg hpPlus hdt)

/-- Single-step loss probability
`(jumpStepMeasure n pPlus pMinus dt).real {n - 1} = pMinus * dt`. -/
theorem jumpStepMeasure_real_sub_one (n : ℝ) {pPlus pMinus dt : ℝ}
    (hdt : 0 ≤ dt) (hpMinus : 0 ≤ pMinus) :
    (jumpStepMeasure n pPlus pMinus dt).real {n - 1} = pMinus * dt := by
  have h1 : n + 1 ≠ n - 1 := by linarith
  have h2 : n ≠ n - 1 := by linarith
  rw [Measure.real_def, jumpStepMeasure_def]
  simp only [add_apply, smul_apply, dirac_singleton_apply, ↓reduceIte, h1, h2,
    smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
  exact ENNReal.toReal_ofReal (mul_nonneg hpMinus hdt)

/-- Single-step stasis probability
`(jumpStepMeasure n pPlus pMinus dt).real {n} = 1 - (pPlus + pMinus) * dt`. -/
theorem jumpStepMeasure_real_self (n : ℝ) {pPlus pMinus dt : ℝ}
    (hsum : (pPlus + pMinus) * dt ≤ 1) :
    (jumpStepMeasure n pPlus pMinus dt).real {n} = 1 - (pPlus + pMinus) * dt := by
  have h1 : n + 1 ≠ n := by linarith
  have h2 : n - 1 ≠ n := by linarith
  rw [Measure.real_def, jumpStepMeasure_def]
  simp only [add_apply, smul_apply, dirac_singleton_apply, ↓reduceIte, h1, h2,
    smul_eq_mul, mul_one, mul_zero, zero_add]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hsum)

private lemma integral_jumpStepMeasure (n : ℝ) {pPlus pMinus dt : ℝ}
    (hdt : 0 ≤ dt) (hpPlus : 0 ≤ pPlus) (hpMinus : 0 ≤ pMinus)
    (hsum : (pPlus + pMinus) * dt ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(jumpStepMeasure n pPlus pMinus dt) =
      f (n + 1) * (pPlus * dt) + f (n - 1) * (pMinus * dt) +
        f n * (1 - (pPlus + pMinus) * dt) := by
  have hi_dirac : ∀ (a w : ℝ), Integrable f (ENNReal.ofReal w • Measure.dirac a) := fun a _ ↦
    (integrable_dirac (a := a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [jumpStepMeasure_def,
    integral_add_measure ((hi_dirac _ _).add_measure (hi_dirac _ _)) (hi_dirac _ _),
    integral_add_measure (hi_dirac _ _) (hi_dirac _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (mul_nonneg hpPlus hdt),
    ENNReal.toReal_ofReal (mul_nonneg hpMinus hdt),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hsum)]
  ring

/-- Conditional first moment of `jumpStepMeasure`. -/
theorem integral_id_jumpStepMeasure (n : ℝ) {pPlus pMinus dt : ℝ}
    (hdt : 0 ≤ dt) (hpPlus : 0 ≤ pPlus) (hpMinus : 0 ≤ pMinus)
    (hsum : (pPlus + pMinus) * dt ≤ 1) :
    ∫ x, x ∂(jumpStepMeasure n pPlus pMinus dt) = n + (pPlus - pMinus) * dt := by
  rw [integral_jumpStepMeasure n hdt hpPlus hpMinus hsum fun x ↦ x]; ring

/-- Conditional second moment of `jumpStepMeasure`. -/
theorem integral_sq_jumpStepMeasure (n : ℝ) {pPlus pMinus dt : ℝ}
    (hdt : 0 ≤ dt) (hpPlus : 0 ≤ pPlus) (hpMinus : 0 ≤ pMinus)
    (hsum : (pPlus + pMinus) * dt ≤ 1) :
    ∫ x, x ^ 2 ∂(jumpStepMeasure n pPlus pMinus dt) =
      (n + 1) ^ 2 * (pPlus * dt) + (n - 1) ^ 2 * (pMinus * dt) +
        n ^ 2 * (1 - (pPlus + pMinus) * dt) :=
  integral_jumpStepMeasure n hdt hpPlus hpMinus hsum fun x ↦ x ^ 2

/-- Conditional squared-increment moment of `jumpStepMeasure` and its second-moment expansion. -/
theorem integral_sub_sq_jumpStepMeasure (n : ℝ) {pPlus pMinus dt : ℝ}
    (hdt : 0 ≤ dt) (hpPlus : 0 ≤ pPlus) (hpMinus : 0 ≤ pMinus)
    (hsum : (pPlus + pMinus) * dt ≤ 1) :
    ∫ x, (x - n) ^ 2 ∂(jumpStepMeasure n pPlus pMinus dt) = (pPlus + pMinus) * dt ∧
      ∫ x, (x - n) ^ 2 ∂(jumpStepMeasure n pPlus pMinus dt) =
        (∫ x, x ^ 2 ∂(jumpStepMeasure n pPlus pMinus dt)) -
          2 * n * (∫ x, x ∂(jumpStepMeasure n pPlus pMinus dt)) + n ^ 2 := by
  have hinc : ∫ x, (x - n) ^ 2 ∂(jumpStepMeasure n pPlus pMinus dt) = (pPlus + pMinus) * dt := by
    rw [integral_jumpStepMeasure n hdt hpPlus hpMinus hsum fun x ↦ (x - n) ^ 2]; ring
  refine ⟨hinc, ?_⟩
  rw [hinc, integral_sq_jumpStepMeasure n hdt hpPlus hpMinus hsum,
    integral_id_jumpStepMeasure n hdt hpPlus hpMinus hsum]; ring

/-- Infinitesimal mean $\mu_i = \mathbb{P}_i^+ - \mathbb{P}_i^-$ and variance
$\sigma_i^2 = \mathbb{P}_i^+ + \mathbb{P}_i^-$ as $\Delta t \to 0^+$ limits of `jumpStepMeasure`. -/
theorem infinitesimal_mean_variance_count (n : ℝ) {pPlus pMinus : ℝ}
    (hpPlus : 0 ≤ pPlus) (hpMinus : 0 ≤ pMinus) :
    Tendsto (fun dt ↦ ((∫ x, x ∂jumpStepMeasure n pPlus pMinus dt) - n) / dt)
        (nhdsWithin 0 (Ioi 0)) (nhds (pPlus - pMinus)) ∧
      Tendsto (fun dt ↦ (∫ x, (x - n) ^ 2 ∂jumpStepMeasure n pPlus pMinus dt) / dt)
        (nhdsWithin 0 (Ioi 0)) (nhds (pPlus + pMinus)) := by
  have hsmall : ∀ᶠ dt : ℝ in nhdsWithin 0 (Ioi 0),
      0 < dt ∧ (pPlus + pMinus) * dt ≤ 1 := by
    have hcont : Continuous (fun dt : ℝ ↦ (pPlus + pMinus) * dt) := by fun_prop
    have hlt1 : ∀ᶠ dt : ℝ in nhds 0, (pPlus + pMinus) * dt < 1 :=
      (hcont.tendsto' 0 0 (mul_zero _)).eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1.filter_mono nhdsWithin_le_nhds] with dt hdt hlt
    exact ⟨hdt, hlt.le⟩
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [hsmall] with dt ⟨hdt, hsum⟩
    rw [integral_id_jumpStepMeasure n hdt.le hpPlus hpMinus hsum]
    field_simp [hdt.ne']; ring
  · filter_upwards [hsmall] with dt ⟨hdt, hsum⟩
    rw [(integral_sub_sq_jumpStepMeasure n hdt.le hpPlus hpMinus hsum).1,
      mul_div_cancel_right₀ _ hdt.ne']

/-- ClaSSE event-rate decomposition of the $\Delta t \to 0^+$ infinitesimal mean and variance. -/
theorem classe_infinitesimal_mean_variance (n : ℝ) (r : ClaSSEStepProbs)
    (hGain : 0 ≤ r.totalGainProb) (hLoss : 0 ≤ r.totalLossProb) :
    let step : ℝ → ClaSSEStepProbs := fun dt ↦
      ⟨r.specGain * dt, r.extGain * dt, r.anaGain * dt,
        r.specLoss * dt, r.extLoss * dt, r.anaLoss * dt⟩
    Tendsto (fun dt ↦
        ((∫ x, x ∂jumpStepMeasure n
            ((step dt).totalGainProb / dt) ((step dt).totalLossProb / dt) dt) - n) / dt)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((r.specGain + r.extGain + r.anaGain) - (r.specLoss + r.extLoss + r.anaLoss))) ∧
      Tendsto (fun dt ↦
        (∫ x, (x - n) ^ 2 ∂jumpStepMeasure n
            ((step dt).totalGainProb / dt) ((step dt).totalLossProb / dt) dt) / dt)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((r.specGain + r.extGain + r.anaGain) + (r.specLoss + r.extLoss + r.anaLoss))) := by
  intro step
  have hbase := infinitesimal_mean_variance_count n hGain hLoss
  have hg : ∀ {dt : ℝ}, dt ≠ 0 → (step dt).totalGainProb / dt = r.totalGainProb := fun {dt} hdt ↦ by
    simp only [step, ClaSSEStepProbs.totalGainProb_apply]; field_simp [hdt]
  have hl : ∀ {dt : ℝ}, dt ≠ 0 → (step dt).totalLossProb / dt = r.totalLossProb := fun {dt} hdt ↦ by
    simp only [step, ClaSSEStepProbs.totalLossProb_apply]; field_simp [hdt]
  rw [← r.totalGainProb_apply, ← r.totalLossProb_apply]
  refine ⟨hbase.1.congr' ?_, hbase.2.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt); rw [hg hdt.ne', hl hdt.ne']
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt); rw [hg hdt.ne', hl hdt.ne']

end JumpStepMoments

/-! ### 4. State-Frequency Diffusion Parameters and BiSSE Specialization -/

section StateFrequencyAndBiSSE

/-- Diagonal first partial derivative $\frac{\partial \Pi_i}{\partial n_i}(n) =
\frac{1 - \Pi_i(n)}{N(n)}$ of `stateFrequency` when $N(n) \neq 0$. -/
theorem coordPartial_stateFrequency_self {S : Type*} [Fintype S] [DecidableEq S]
    (i : S) {n : S → ℝ} (hN : speciesTotalCount n ≠ 0) :
    coordPartial i (fun m ↦ stateFrequency m i) n =
      (1 - stateFrequency n i) / speciesTotalCount n := by
  rw [coordPartial_eq_deriv_update]
  let c : ℝ := speciesTotalCount n - n i
  have hnc : n i + c = speciesTotalCount n := by dsimp [c]; ring
  have heq : (fun t : ℝ ↦ stateFrequency (Function.update n i t) i) =
      fun t : ℝ ↦ t / (t + c) := funext fun t ↦ by
    rw [stateFrequency_apply, Function.update_self, speciesTotalCount_update]
  have hd : HasDerivAt (fun t : ℝ ↦ t / (t + c))
      ((1 * (n i + c) - n i * 1) / (n i + c) ^ 2) (n i) :=
    (hasDerivAt_id (n i)).div (by simpa using (hasDerivAt_id (n i)).add_const c) (hnc ▸ hN)
  rw [heq, hd.deriv, hnc, stateFrequency_apply]; field_simp [hN]

/-- Off-diagonal first partial derivative $\frac{\partial \Pi_i}{\partial n_j}(n) =
-\frac{\Pi_i(n)}{N(n)}$ of `stateFrequency` for $j \neq i$ when $N(n) \neq 0$. -/
theorem coordPartial_stateFrequency_ne {S : Type*} [Fintype S] [DecidableEq S]
    {i j : S} (hj : j ≠ i) {n : S → ℝ} (hN : speciesTotalCount n ≠ 0) :
    coordPartial j (fun m ↦ stateFrequency m i) n =
      -stateFrequency n i / speciesTotalCount n := by
  rw [coordPartial_eq_deriv_update]
  let c : ℝ := speciesTotalCount n - n j
  have hnc : n j + c = speciesTotalCount n := by dsimp [c]; ring
  have heq : (fun t : ℝ ↦ stateFrequency (Function.update n j t) i) =
      fun t : ℝ ↦ n i / (t + c) := funext fun t ↦ by
    rw [stateFrequency_apply, Function.update_of_ne hj.symm, speciesTotalCount_update]
  have hd : HasDerivAt (fun t : ℝ ↦ n i / (t + c))
      ((0 * (n j + c) - n i * 1) / (n j + c) ^ 2) (n j) :=
    (hasDerivAt_const (n j) (n i)).div (by simpa using (hasDerivAt_id (n j)).add_const c) (hnc ▸ hN)
  rw [heq, hd.deriv, hnc, stateFrequency_apply]; field_simp [hN]; ring

/-- Diagonal second partial derivative $\frac{\partial^2 \Pi_i}{\partial n_i^2}(n) =
-\frac{2(1 - \Pi_i(n))}{N(n)^2}$ of `stateFrequency` when $N(n) \neq 0$. -/
theorem coordPartial_twice_stateFrequency_self {S : Type*} [Fintype S] [DecidableEq S]
    (i : S) {n : S → ℝ} (hN : speciesTotalCount n ≠ 0) :
    coordPartial i (coordPartial i (fun m ↦ stateFrequency m i)) n =
      -2 * (1 - stateFrequency n i) / (speciesTotalCount n) ^ 2 := by
  rw [coordPartial_eq_deriv_update]
  let c : ℝ := speciesTotalCount n - n i
  have hnc : n i + c = speciesTotalCount n := by dsimp [c]; ring
  have hopen : IsOpen {t : ℝ | t + c ≠ 0} :=
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  have hev : (fun t : ℝ ↦ coordPartial i (fun m ↦ stateFrequency m i) (Function.update n i t)) =ᶠ[
      nhds (n i)] fun t : ℝ ↦ c / (t + c) ^ 2 := by
    filter_upwards [hopen.mem_nhds (show n i + c ≠ 0 by rwa [hnc])] with t (ht : t + c ≠ 0)
    have htN : speciesTotalCount (Function.update n i t) ≠ 0 := by rwa [speciesTotalCount_update]
    rw [coordPartial_stateFrequency_self i htN, stateFrequency_apply, Function.update_self,
      speciesTotalCount_update]
    change (1 - t / (t + c)) / (t + c) = c / (t + c) ^ 2
    field_simp [ht]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 (n i) := (hasDerivAt_id' (n i)).add_const c
  have hd_denom : HasDerivAt (fun t : ℝ ↦ (t + c) * (t + c))
      (1 * (n i + c) + (n i + c) * 1) (n i) := h1.fun_mul h1
  have hsq : (fun t : ℝ ↦ c / (t + c) ^ 2) = fun t : ℝ ↦ c / ((t + c) * (t + c)) :=
    funext fun _ ↦ by ring
  have hd : HasDerivAt (fun t : ℝ ↦ c / ((t + c) * (t + c)))
      ((0 * ((n i + c) * (n i + c)) - c * (1 * (n i + c) + (n i + c) * 1)) /
        ((n i + c) * (n i + c)) ^ 2) (n i) :=
    (hasDerivAt_const (n i) c).div hd_denom (mul_ne_zero (hnc ▸ hN) (hnc ▸ hN))
  rw [hev.deriv_eq, hsq, hd.deriv, hnc, stateFrequency_apply]; field_simp [hN]; ring

/-- Off-diagonal unmixed second partial derivative $\frac{\partial^2 \Pi_i}{\partial n_j^2}(n) =
\frac{2 \Pi_i(n)}{N(n)^2}$ of `stateFrequency` for $j \neq i$ when $N(n) \neq 0$. -/
theorem coordPartial_twice_stateFrequency_ne {S : Type*} [Fintype S] [DecidableEq S]
    {i j : S} (hj : j ≠ i) {n : S → ℝ} (hN : speciesTotalCount n ≠ 0) :
    coordPartial j (coordPartial j (fun m ↦ stateFrequency m i)) n =
      2 * stateFrequency n i / (speciesTotalCount n) ^ 2 := by
  rw [coordPartial_eq_deriv_update]
  let c : ℝ := speciesTotalCount n - n j
  have hnc : n j + c = speciesTotalCount n := by dsimp [c]; ring
  have hopen : IsOpen {t : ℝ | t + c ≠ 0} :=
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  have hev : (fun t : ℝ ↦ coordPartial j (fun m ↦ stateFrequency m i) (Function.update n j t)) =ᶠ[
      nhds (n j)] fun t : ℝ ↦ -n i / (t + c) ^ 2 := by
    filter_upwards [hopen.mem_nhds (show n j + c ≠ 0 by rwa [hnc])] with t (ht : t + c ≠ 0)
    have htN : speciesTotalCount (Function.update n j t) ≠ 0 := by rwa [speciesTotalCount_update]
    rw [coordPartial_stateFrequency_ne hj htN, stateFrequency_apply,
      Function.update_of_ne hj.symm, speciesTotalCount_update]
    change -(n i / (t + c)) / (t + c) = -n i / (t + c) ^ 2
    field_simp [ht]
  have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 (n j) := (hasDerivAt_id' (n j)).add_const c
  have hd_denom : HasDerivAt (fun t : ℝ ↦ (t + c) * (t + c))
      (1 * (n j + c) + (n j + c) * 1) (n j) := h1.fun_mul h1
  have hsq : (fun t : ℝ ↦ -n i / (t + c) ^ 2) = fun t : ℝ ↦ -n i / ((t + c) * (t + c)) :=
    funext fun _ ↦ by ring
  have hd : HasDerivAt (fun t : ℝ ↦ -n i / ((t + c) * (t + c)))
      ((0 * ((n j + c) * (n j + c)) - (-n i) * (1 * (n j + c) + (n j + c) * 1)) /
        ((n j + c) * (n j + c)) ^ 2) (n j) :=
    (hasDerivAt_const (n j) (-n i)).div hd_denom (mul_ne_zero (hnc ▸ hN) (hnc ▸ hN))
  rw [hev.deriv_eq, hsq, hd.deriv, hnc, stateFrequency_apply]; field_simp [hN]; ring

/-- Openness of the non-extinction state locus $\{m : S \to \mathbb{R} \mid N(m) \neq 0\}$. -/
theorem isOpen_speciesTotalCount_ne_zero {S : Type*} [Fintype S] :
    IsOpen {m : S → ℝ | speciesTotalCount m ≠ 0} :=
  isOpen_ne_fun contDiff_two_speciesTotalCount.continuous continuous_const

/-- Smoothness (`ContDiffOn ℝ 2`) of `stateFrequency` on `{m | speciesTotalCount m ≠ 0}`. -/
theorem contDiffOn_stateFrequency {S : Type*} [Fintype S] (i : S) :
    ContDiffOn ℝ 2 (fun m : S → ℝ ↦ stateFrequency m i)
      {m : S → ℝ | speciesTotalCount m ≠ 0} := by
  rw [show (fun m : S → ℝ ↦ stateFrequency m i) = fun m ↦ m i / speciesTotalCount m from
    funext fun m ↦ stateFrequency_apply m i]
  exact ((contDiff_apply ℝ (fun _ : S ↦ ℝ) i).of_le le_top).contDiffOn.div
    contDiff_two_speciesTotalCount.contDiffOn fun _ hm ↦ hm

/-- Relative state frequencies sum to $1$ whenever the total species count is nonzero. -/
theorem sum_stateFrequency {S : Type*} [Fintype S] {n : S → ℝ} (hN : speciesTotalCount n ≠ 0) :
    ∑ i : S, stateFrequency n i = 1 := by
  simp_rw [stateFrequency_apply, ← Finset.sum_div, ← speciesTotalCount_apply]
  exact div_self hN

/-- Infinitesimal mean, infinitesimal variance, carré du champ, and composite diffusion generator
formulas for `stateFrequency` on the non-extinction locus $N(n) \neq 0$. -/
theorem stateFrequency_infinitesimal_mean_variance {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) (i : S) {n : S → ℝ} (hN : speciesTotalCount n ≠ 0) :
    multivariateTransformedMean μ σSq (fun m ↦ stateFrequency m i) n =
        (1 / speciesTotalCount n) * (μ n i - σSq n i / speciesTotalCount n) +
          (stateFrequency n i / speciesTotalCount n) *
            ∑ j : S, (-μ n j + σSq n j / speciesTotalCount n) ∧
      multivariateTransformedVariance σSq (fun m ↦ stateFrequency m i) n =
        (σSq n i / (speciesTotalCount n) ^ 2) * (1 - 2 * stateFrequency n i) +
          (stateFrequency n i / speciesTotalCount n) ^ 2 * ∑ j : S, σSq n j ∧
      2 * bilinearCarreDuChamp
          (multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m)))
          (fun m ↦ stateFrequency m i) (fun m ↦ stateFrequency m i) n =
        (σSq n i / (speciesTotalCount n) ^ 2) * (1 - 2 * stateFrequency n i) +
          (stateFrequency n i / speciesTotalCount n) ^ 2 * ∑ j : S, σSq n j ∧
      ∀ ⦃f : ℝ → ℝ⦄, ContDiff ℝ 2 f →
        multivariateDiffusionGenerator μ (fun m ↦ Matrix.diagonal (σSq m))
            (f ∘ fun m ↦ stateFrequency m i) n =
          multivariateTransformedMean μ σSq (fun m ↦ stateFrequency m i) n *
              deriv f (stateFrequency n i) +
            (1 / 2 : ℝ) * multivariateTransformedVariance σSq (fun m ↦ stateFrequency m i) n *
              deriv (deriv f) (stateFrequency n i) := by
  have hgen := stochastic_transform_mean_variance_on μ σSq
    isOpen_speciesTotalCount_ne_zero (contDiffOn_stateFrequency i) hN
  have hmean : multivariateTransformedMean μ σSq (fun m ↦ stateFrequency m i) n =
      (1 / speciesTotalCount n) * (μ n i - σSq n i / speciesTotalCount n) +
        (stateFrequency n i / speciesTotalCount n) *
          ∑ j : S, (-μ n j + σSq n j / speciesTotalCount n) := by
    rw [multivariateTransformedMean_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ -μ n j + σSq n j / speciesTotalCount n)
        (Finset.mem_univ i),
      coordPartial_stateFrequency_self i hN, coordPartial_twice_stateFrequency_self i hN]
    have hs1 : ∑ j ∈ Finset.univ.erase i,
          coordPartial j (fun m ↦ stateFrequency m i) n * μ n j =
        ∑ j ∈ Finset.univ.erase i, (-stateFrequency n i / speciesTotalCount n) * μ n j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [coordPartial_stateFrequency_ne (Finset.ne_of_mem_erase hj) hN]
    have hs2 : ∑ j ∈ Finset.univ.erase i,
          coordPartial j (coordPartial j (fun m ↦ stateFrequency m i)) n * σSq n j =
        ∑ j ∈ Finset.univ.erase i,
          (2 * stateFrequency n i / (speciesTotalCount n) ^ 2) * σSq n j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [coordPartial_twice_stateFrequency_ne (Finset.ne_of_mem_erase hj) hN]
    rw [hs1, hs2]
    have hcomb : (stateFrequency n i / speciesTotalCount n) *
          ∑ j ∈ Finset.univ.erase i, (-μ n j + σSq n j / speciesTotalCount n) =
        (∑ j ∈ Finset.univ.erase i, (-stateFrequency n i / speciesTotalCount n) * μ n j) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i,
            (2 * stateFrequency n i / (speciesTotalCount n) ^ 2) * σSq n j := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hcomb, show (1 / speciesTotalCount n) * (μ n i - σSq n i / speciesTotalCount n) +
      (stateFrequency n i / speciesTotalCount n) * (-μ n i + σSq n i / speciesTotalCount n) =
      ((1 - stateFrequency n i) / speciesTotalCount n) * μ n i +
        (1 / 2 : ℝ) * (-2 * (1 - stateFrequency n i) / (speciesTotalCount n) ^ 2) * σSq n i
      by ring]
  have hvar : multivariateTransformedVariance σSq (fun m ↦ stateFrequency m i) n =
      (σSq n i / (speciesTotalCount n) ^ 2) * (1 - 2 * stateFrequency n i) +
        (stateFrequency n i / speciesTotalCount n) ^ 2 * ∑ j : S, σSq n j := by
    rw [multivariateTransformedVariance_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ σSq n j) (Finset.mem_univ i),
      coordPartial_stateFrequency_self i hN]
    have hs : ∑ j ∈ Finset.univ.erase i,
          (coordPartial j (fun m ↦ stateFrequency m i) n) ^ 2 * σSq n j =
        (stateFrequency n i / speciesTotalCount n) ^ 2 *
          ∑ j ∈ Finset.univ.erase i, σSq n j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [coordPartial_stateFrequency_ne (Finset.ne_of_mem_erase hj) hN]; ring
    rw [hs]; ring
  exact ⟨hmean, hvar, hgen.2.1.trans hvar, hgen.2.2⟩

/-- ClaSSE step event probabilities $(S_i^+, E_i^+, Q_i^+, S_i^-, E_i^-, Q_i^-)$ over $\Delta t$
for a binary-state BiSSE system on `Fin 2` ($0$ for trait $1$, $1$ for trait $2$). -/
def bisseStepProbs (r : BiSSERates) (N : Fin 2 → ℝ) (dt : ℝ) : Fin 2 → ClaSSEStepProbs
  | 0 => ⟨r.lam1 * N 0 * dt, 0, r.q21 * N 1 * dt, 0, r.mu1 * N 0 * dt, r.q12 * N 0 * dt⟩
  | 1 => ⟨r.lam2 * N 1 * dt, 0, r.q12 * N 0 * dt, 0, r.mu2 * N 1 * dt, r.q21 * N 1 * dt⟩

@[simp]
lemma bisseStepProbs_zero (r : BiSSERates) (N : Fin 2 → ℝ) (dt : ℝ) :
    bisseStepProbs r N dt 0 =
      ⟨r.lam1 * N 0 * dt, 0, r.q21 * N 1 * dt, 0, r.mu1 * N 0 * dt, r.q12 * N 0 * dt⟩ := by rfl

@[simp]
lemma bisseStepProbs_one (r : BiSSERates) (N : Fin 2 → ℝ) (dt : ℝ) :
    bisseStepProbs r N dt 1 =
      ⟨r.lam2 * N 1 * dt, 0, r.q12 * N 0 * dt, 0, r.mu2 * N 1 * dt, r.q21 * N 1 * dt⟩ := by rfl

/-- BiSSE count infinitesimal mean $\mu_i(N) = \mathbb{P}_i^+(N) - \mathbb{P}_i^-(N)$ on `Fin 2`. -/
def bisseCountMean (r : BiSSERates) (N : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (bisseStepProbs r N 1 i).totalGainProb - (bisseStepProbs r N 1 i).totalLossProb

lemma bisseCountMean_def (r : BiSSERates) (N : Fin 2 → ℝ) :
    bisseCountMean r N =
      fun i ↦ (bisseStepProbs r N 1 i).totalGainProb - (bisseStepProbs r N 1 i).totalLossProb := by
  rfl

@[simp]
lemma bisseCountMean_apply (r : BiSSERates) (N : Fin 2 → ℝ) (i : Fin 2) :
    bisseCountMean r N i =
      (bisseStepProbs r N 1 i).totalGainProb - (bisseStepProbs r N 1 i).totalLossProb := by rfl

/-- BiSSE count infinitesimal variance $\sigma_i^2(N) = \mathbb{P}_i^+(N) + \mathbb{P}_i^-(N)$ on
`Fin 2`. -/
def bisseCountVariance (r : BiSSERates) (N : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (bisseStepProbs r N 1 i).totalGainProb + (bisseStepProbs r N 1 i).totalLossProb

lemma bisseCountVariance_def (r : BiSSERates) (N : Fin 2 → ℝ) :
    bisseCountVariance r N =
      fun i ↦ (bisseStepProbs r N 1 i).totalGainProb + (bisseStepProbs r N 1 i).totalLossProb := by
  rfl

@[simp]
lemma bisseCountVariance_apply (r : BiSSERates) (N : Fin 2 → ℝ) (i : Fin 2) :
    bisseCountVariance r N i =
      (bisseStepProbs r N 1 i).totalGainProb + (bisseStepProbs r N 1 i).totalLossProb := by rfl

/-- Explicit BiSSE infinitesimal drift $\mu_1 = (\lambda_1 - \mu_1 - q_{12}) N_1 + q_{21} N_2$ for
trait state $1$ (`0 : Fin 2`). -/
theorem bisseCountMean_state_one (r : BiSSERates) (N : Fin 2 → ℝ) :
    bisseCountMean r N 0 = (r.lam1 - r.mu1 - r.q12) * N 0 + r.q21 * N 1 := by
  simp only [bisseCountMean_apply, bisseStepProbs_zero, ClaSSEStepProbs.totalGainProb_apply,
    ClaSSEStepProbs.totalLossProb_apply]; ring

/-- Explicit BiSSE infinitesimal variance
$\sigma_1^2 = (\lambda_1 + \mu_1 + q_{12}) N_1 + q_{21} N_2$ for trait state $1$ (`0 : Fin 2`). -/
theorem bisseCountVariance_state_one (r : BiSSERates) (N : Fin 2 → ℝ) :
    bisseCountVariance r N 0 = (r.lam1 + r.mu1 + r.q12) * N 0 + r.q21 * N 1 := by
  simp only [bisseCountVariance_apply, bisseStepProbs_zero, ClaSSEStepProbs.totalGainProb_apply,
    ClaSSEStepProbs.totalLossProb_apply]; ring

/-- Explicit BiSSE infinitesimal drift $\mu_2 = (\lambda_2 - \mu_2 - q_{21}) N_2 + q_{12} N_1$ for
trait state $2$ (`1 : Fin 2`). -/
theorem bisseCountMean_state_two (r : BiSSERates) (N : Fin 2 → ℝ) :
    bisseCountMean r N 1 = (r.lam2 - r.mu2 - r.q21) * N 1 + r.q12 * N 0 := by
  simp only [bisseCountMean_apply, bisseStepProbs_one, ClaSSEStepProbs.totalGainProb_apply,
    ClaSSEStepProbs.totalLossProb_apply]; ring

/-- Explicit BiSSE infinitesimal variance
$\sigma_2^2 = (\lambda_2 + \mu_2 + q_{21}) N_2 + q_{12} N_1$ for trait state $2$ (`1 : Fin 2`). -/
theorem bisseCountVariance_state_two (r : BiSSERates) (N : Fin 2 → ℝ) :
    bisseCountVariance r N 1 = (r.lam2 + r.mu2 + r.q21) * N 1 + r.q12 * N 0 := by
  simp only [bisseCountVariance_apply, bisseStepProbs_one, ClaSSEStepProbs.totalGainProb_apply,
    ClaSSEStepProbs.totalLossProb_apply]; ring

/-- Infinitesimal $\Delta t \to 0^+$ mean and variance limits for the BiSSE transition measure on
`Fin 2`. -/
theorem bisse_infinitesimal_mean_variance (r : BiSSERates) (N : Fin 2 → ℝ) (i : Fin 2)
    (hGain : 0 ≤ (bisseStepProbs r N 1 i).totalGainProb)
    (hLoss : 0 ≤ (bisseStepProbs r N 1 i).totalLossProb) :
    Tendsto (fun dt ↦
        ((∫ x, x ∂jumpStepMeasure (N i)
            ((bisseStepProbs r N dt i).totalGainProb / dt)
            ((bisseStepProbs r N dt i).totalLossProb / dt) dt) - N i) / dt)
        (nhdsWithin 0 (Ioi 0)) (nhds (bisseCountMean r N i)) ∧
      Tendsto (fun dt ↦
        (∫ x, (x - N i) ^ 2 ∂jumpStepMeasure (N i)
            ((bisseStepProbs r N dt i).totalGainProb / dt)
            ((bisseStepProbs r N dt i).totalLossProb / dt) dt) / dt)
        (nhdsWithin 0 (Ioi 0)) (nhds (bisseCountVariance r N i)) := by
  have hc := classe_infinitesimal_mean_variance (N i) (bisseStepProbs r N 1 i) hGain hLoss
  have heq : ∀ dt : ℝ,
      (⟨(bisseStepProbs r N 1 i).specGain * dt, (bisseStepProbs r N 1 i).extGain * dt,
        (bisseStepProbs r N 1 i).anaGain * dt, (bisseStepProbs r N 1 i).specLoss * dt,
        (bisseStepProbs r N 1 i).extLoss * dt, (bisseStepProbs r N 1 i).anaLoss * dt⟩ :
        ClaSSEStepProbs) = bisseStepProbs r N dt i := fun dt ↦ by
    fin_cases i <;> simp [mul_one, mul_assoc]
  dsimp only at hc
  simp_rw [heq] at hc
  rwa [← ClaSSEStepProbs.totalGainProb_apply, ← ClaSSEStepProbs.totalLossProb_apply,
    ← bisseCountMean_apply, ← bisseCountVariance_apply] at hc

end StateFrequencyAndBiSSE

end Papers.arxiv_2402_00246
