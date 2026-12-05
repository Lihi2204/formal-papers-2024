module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Apurva Dhingra, Ankur A. Kulkarni,
"Revisiting Common Randomness, No-signaling and Information Structure in Decentralized Control",
arXiv:2402.16862 (v1), https://arxiv.org/abs/2402.16862v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2402_16862/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2402_16862.OneWayCommunication

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Measure-Theoretic and Conditional Mutual Information Characterizations of No-Signaling

This module formalizes the measure-theoretic conditional probability (`ProbabilityTheory.cond`) and
conditional mutual information (`InformationTheory.condMutualInfoRVReal`) formulations of the
no-signaling condition (`\label{eq:ananthcommon}`, Section 2.3) and of Proposition 5.1
(`\label{eq:posterior}`, Section 5) in Dhingra and Kulkarni, *Revisiting Common Randomness,
No-signaling and Information Structure in Decentralized Control* (`arXiv:2402.16862v1`), proved
under standard Lean axioms.

Given an observation prior `μ : PMF (A × B)` and a bipartite decision kernel
`κ : BipartiteKernel A B X Y`, we construct the canonical 4-variable joint distribution
`jointPMF μ κ : PMF ((X × Y) × (A × B))` and prove on `(jointPMF μ κ).toMeasure`:
- **Anantharam–Borkar conditional mutual information characterization**
  (`condMutualInfoRVReal_eq_zero_iff_isNoSignalingStrategy`): under any full-support prior `μ`,
  $I(X; B \mid A) = 0 \wedge I(Y; A \mid B) = 0$ if and only if `κ.toStrategy` is no-signaling.
- **Measure-theoretic posterior characterization**
  (`isNoSignalingStrategy_toStrategy_iff_cond_real_eq`): under any full-support prior `μ`,
  `κ.toStrategy` is no-signaling if and only if Mathlib's conditional probability `P[|...]`
  satisfies $P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$ whenever $P(B = b, Y = y) \neq 0$
  and $P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$ whenever $P(A = a, X = x) \neq 0$.
- **Posterior conditional mutual information characterization**
  (`condMutualInfoRVReal_obs_act_eq_zero_iff_isNoSignalingStrategy`): under any full-support prior
  `μ`, $I(A; Y \mid B) = 0 \wedge I(B; X \mid A) = 0$ if and only if `κ.toStrategy` is
  no-signaling.
- **Intended-domain benchmarks on `Fin 2`** (`uniformBinaryPMF`,
  `condMutualInfoRVReal_binaryCounterexampleKernel_eq_zero`,
  `condMutualInfoRVReal_obs_act_binaryCounterexampleKernel_eq_zero`,
  `condMutualInfoRVReal_swapObservationKernel_ne_zero`).

## Main declarations
- `Papers.arxiv_2402_16862.jointPMF`, `Papers.arxiv_2402_16862.obsA`,
  `Papers.arxiv_2402_16862.obsB`, `Papers.arxiv_2402_16862.actX`,
  `Papers.arxiv_2402_16862.actY`, `Papers.arxiv_2402_16862.pmfToPrior`.
- `Papers.arxiv_2402_16862.condMutualInfoRVReal_actX_obsB_obsA_eq_zero_iff`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_actY_obsA_obsB_eq_zero_iff`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_eq_zero_iff_isNoSignalingStrategy`.
- `Papers.arxiv_2402_16862.cond_obsB_real_obsA`, `Papers.arxiv_2402_16862.cond_obsA_real_obsB`,
  `Papers.arxiv_2402_16862.cond_obsB_actY_real_obsA`,
  `Papers.arxiv_2402_16862.cond_obsA_actX_real_obsB`,
  `Papers.arxiv_2402_16862.isNoSignalingStrategy_toStrategy_iff_cond_real_eq`.
- `Papers.arxiv_2402_16862.condMutualInfoRVReal_obsA_actY_obsB_eq_zero_iff`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_obsB_actX_obsA_eq_zero_iff`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_obs_act_eq_zero_iff_isPosteriorInvariant`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_obs_act_eq_zero_iff_isNoSignalingStrategy`.
- `Papers.arxiv_2402_16862.uniformBinaryPMF`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_binaryCounterexampleKernel_eq_zero`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_obs_act_binaryCounterexampleKernel_eq_zero`,
  `Papers.arxiv_2402_16862.condMutualInfoRVReal_swapObservationKernel_ne_zero`.

## Source correspondence
In `Active_CR_SCL_Version2.tex` of `arXiv:2402.16862v1`:
- Section 2.3 (`\label{eq:ananthcommon}`, lines 256–264): `jointPMF`, `obsA`, `obsB`, `actX`,
  `actY`, `condMutualInfoRVReal_actX_obsB_obsA_eq_zero_iff`,
  `condMutualInfoRVReal_actY_obsA_obsB_eq_zero_iff`,
  `condMutualInfoRVReal_eq_zero_iff_isNoSignalingStrategy`.
- Section 5, Proposition 5.1 and discussion (`\label{sec:ns}`,
  lines 309–334): `pmfToPrior`, `isObservationPrior_pmfToPrior`,
  `isStrictlyPositivePrior_pmfToPrior`, `cond_obsB_real_obsA`, `cond_obsA_real_obsB`,
  `cond_obsB_actY_real_obsA`, `cond_obsA_actX_real_obsB`,
  `isNoSignalingStrategy_toStrategy_iff_cond_real_eq`,
  `condMutualInfoRVReal_obsA_actY_obsB_eq_zero_iff`,
  `condMutualInfoRVReal_obsB_actX_obsA_eq_zero_iff`,
  `condMutualInfoRVReal_obs_act_eq_zero_iff_isPosteriorInvariant`,
  `condMutualInfoRVReal_obs_act_eq_zero_iff_isNoSignalingStrategy`,
  `uniformBinaryPMF`, `condMutualInfoRVReal_binaryCounterexampleKernel_eq_zero`,
  `condMutualInfoRVReal_obs_act_binaryCounterexampleKernel_eq_zero`,
  `condMutualInfoRVReal_swapObservationKernel_ne_zero`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_16862

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set

variable {A B X Y : Type*}

/-! ### Induced 4-Variable Joint `PMF` and Random-Variable Projections -/

/-- The canonical 4-variable joint `PMF` on $(X \times Y) \times (A \times B)$ induced by an
observation prior `μ : PMF (A × B)` and a bipartite strategy kernel `κ : BipartiteKernel A B X Y`,
assigning probability mass $\mu(a, b) \kappa(x, y \mid a, b)$ to $((x, y), (a, b))$. -/
def jointPMF [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y) : PMF ((X × Y) × (A × B)) :=
  PMF.ofFintype (fun ω : (X × Y) × (A × B) ↦ μ ω.2 * κ ω.2.1 ω.2.2 ω.1) (by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ ab : A × B,
        (∑ xy : X × Y, μ ab * κ ab.1 ab.2 xy) = μ ab := fun ab ↦ by
      rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (κ ab.1 ab.2).tsum_coe, mul_one]
    simp_rw [hinner]
    exact (tsum_fintype _).symm.trans μ.tsum_coe)

/-- Definitional unfolding of `jointPMF`. -/
lemma jointPMF_def [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y) :
    jointPMF μ κ = PMF.ofFintype (fun ω : (X × Y) × (A × B) ↦ μ ω.2 * κ ω.2.1 ω.2.2 ω.1) (by
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ ab : A × B,
          (∑ xy : X × Y, μ ab * κ ab.1 ab.2 xy) = μ ab := fun ab ↦ by
        rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (κ ab.1 ab.2).tsum_coe, mul_one]
      simp_rw [hinner]
      exact (tsum_fintype _).symm.trans μ.tsum_coe) := by rfl

/-- Pointwise evaluation of `jointPMF μ κ`. -/
@[simp, grind =]
theorem jointPMF_apply [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y) (ω : (X × Y) × (A × B)) :
    jointPMF μ κ ω = μ ω.2 * κ ω.2.1 ω.2.2 ω.1 :=
  PMF.ofFintype_apply _ ω

/-- First observation coordinate projection $A : (X \times Y) \times (A \times B) \to A$. -/
def obsA (ω : (X × Y) × (A × B)) : A := ω.2.1

/-- Second observation coordinate projection $B : (X \times Y) \times (A \times B) \to B$. -/
def obsB (ω : (X × Y) × (A × B)) : B := ω.2.2

/-- First action coordinate projection $X : (X \times Y) \times (A \times B) \to X$. -/
def actX (ω : (X × Y) × (A × B)) : X := ω.1.1

/-- Second action coordinate projection $Y : (X \times Y) \times (A \times B) \to Y$. -/
def actY (ω : (X × Y) × (A × B)) : Y := ω.1.2

/-- Evaluation of `obsA`. -/
@[simp, grind =] theorem obsA_apply (ω : (X × Y) × (A × B)) : obsA ω = ω.2.1 := by rfl
/-- Evaluation of `obsB`. -/
@[simp, grind =] theorem obsB_apply (ω : (X × Y) × (A × B)) : obsB ω = ω.2.2 := by rfl
/-- Evaluation of `actX`. -/
@[simp, grind =] theorem actX_apply (ω : (X × Y) × (A × B)) : actX ω = ω.1.1 := by rfl
/-- Evaluation of `actY`. -/
@[simp, grind =] theorem actY_apply (ω : (X × Y) × (A × B)) : actY ω = ω.1.2 := by rfl

/-- Convert a probability mass function `μ : PMF (A × B)` on $A \times B$ to its real-valued
observation prior table `A → B → ℝ`. -/
def pmfToPrior (μ : PMF (A × B)) (a : A) (b : B) : ℝ :=
  (μ (a, b)).toReal

/-- Definitional unfolding of `pmfToPrior`. -/
lemma pmfToPrior_def (μ : PMF (A × B)) :
    pmfToPrior μ = fun a b ↦ (μ (a, b)).toReal := by rfl

/-- Evaluation of `pmfToPrior`. -/
@[simp, grind =]
theorem pmfToPrior_apply (μ : PMF (A × B)) (a : A) (b : B) :
    pmfToPrior μ a b = (μ (a, b)).toReal := by rfl

/-- The real observation table `pmfToPrior μ` of any `μ : PMF (A × B)` is a valid observation
prior. -/
theorem isObservationPrior_pmfToPrior [Fintype A] [Fintype B] (μ : PMF (A × B)) :
    IsObservationPrior (pmfToPrior μ) := by
  refine isObservationPrior_iff.mpr ⟨fun a b ↦ ENNReal.toReal_nonneg, ?_⟩
  exact (Fintype.sum_prod_type fun ab : A × B ↦ (μ ab).toReal).symm.trans
    (PMF.sum_toReal_eq_one μ)

/-- If `μ : PMF (A × B)` has full support (`∀ a b, μ (a, b) ≠ 0`), then `pmfToPrior μ` is a
strictly positive observation prior. -/
theorem isStrictlyPositivePrior_pmfToPrior [Fintype A] [Fintype B]
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) :
    IsStrictlyPositivePrior (pmfToPrior μ) :=
  isStrictlyPositivePrior_iff.mpr ⟨isObservationPrior_pmfToPrior μ,
    fun a b ↦ ENNReal.toReal_pos (hμ a b) (μ.apply_ne_top (a, b))⟩

section DiscreteMeasureCharacterizations

variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma toMeasure_real_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (S : Set Ω) [DecidablePred (· ∈ S)] :
    p.toMeasure.real S = ∑ ω : Ω, if ω ∈ S then (p ω).toReal else 0 := by
  rw [Measure.real, p.toMeasure_apply_fintype S,
    ENNReal.toReal_sum fun ω _ ↦ by
      by_cases hω : ω ∈ S <;> simp [Set.indicator, hω, p.apply_ne_top ω]]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ S <;> simp [Set.indicator, hω]

private lemma jointPMF_real_obsA (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y) (a : A) :
    (jointPMF μ κ).toMeasure.real (obsA ⁻¹' {a}) = priorA (pmfToPrior μ) a := by
  classical
  rw [toMeasure_real_eq_sum, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type, Set.mem_preimage, Set.mem_singleton_iff,
    obsA_apply, jointPMF_apply, ENNReal.toReal_mul]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
    (fun ha ↦ (ha (Finset.mem_univ a)).elim), priorA_apply]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  simp only [↓reduceIte, ← Finset.mul_sum, ← BipartiteKernel.toStrategy_apply, pmfToPrior_apply]
  rw [κ.isBipartiteStrategy_toStrategy.sum_eq_one a b', mul_one]

private lemma jointPMF_real_obsB (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y) (b : B) :
    (jointPMF μ κ).toMeasure.real (obsB ⁻¹' {b}) = priorB (pmfToPrior μ) b := by
  classical
  rw [toMeasure_real_eq_sum, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type, Set.mem_preimage, Set.mem_singleton_iff,
    obsB_apply, jointPMF_apply, ENNReal.toReal_mul]
  rw [priorB_apply]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
    (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
  simp only [↓reduceIte, ← Finset.mul_sum, ← BipartiteKernel.toStrategy_apply, pmfToPrior_apply]
  rw [κ.isBipartiteStrategy_toStrategy.sum_eq_one a' b, mul_one]

private lemma jointPMF_real_obsB_obsA (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (b : B) (a : A) :
    (jointPMF μ κ).toMeasure.real (obsB ⁻¹' {b} ∩ obsA ⁻¹' {a}) = pmfToPrior μ a b := by
  classical
  rw [toMeasure_real_eq_sum, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    obsB_apply, obsA_apply, jointPMF_apply, ENNReal.toReal_mul]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
    (fun ha ↦ (ha (Finset.mem_univ a)).elim),
    Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
  simp only [and_self, ↓reduceIte, ← Finset.mul_sum, ← BipartiteKernel.toStrategy_apply,
    pmfToPrior_apply]
  rw [κ.isBipartiteStrategy_toStrategy.sum_eq_one a b, mul_one]

private lemma jointPMF_real_obsA_obsB (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (a : A) (b : B) :
    (jointPMF μ κ).toMeasure.real (obsA ⁻¹' {a} ∩ obsB ⁻¹' {b}) = pmfToPrior μ a b := by
  rw [Set.inter_comm]
  exact jointPMF_real_obsB_obsA μ κ b a

private lemma jointPMF_real_actX_obsB_obsA (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (x : X) (b : B) (a : A) :
    (jointPMF μ κ).toMeasure.real (actX ⁻¹' {x} ∩ (obsB ⁻¹' {b} ∩ obsA ⁻¹' {a})) =
      pmfToPrior μ a b * marginalX κ.toStrategy a b x := by
  classical
  rw [toMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    actX_apply, obsB_apply, obsA_apply, jointPMF_apply, ENNReal.toReal_mul]
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'])
    (fun hx ↦ (hx (Finset.mem_univ x)).elim), marginalX_apply, pmfToPrior_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
    (fun ha ↦ (ha (Finset.mem_univ a)).elim),
    Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
  simp [BipartiteKernel.toStrategy_apply]

private lemma jointPMF_real_actX_obsA (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (x : X) (a : A) :
    (jointPMF μ κ).toMeasure.real (actX ⁻¹' {x} ∩ obsA ⁻¹' {a}) =
      jointAX (pmfToPrior μ) κ.toStrategy a x := by
  classical
  rw [toMeasure_real_eq_sum, Fintype.sum_prod_type_right, jointAX_apply]
  simp_rw [Fintype.sum_prod_type, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    actX_apply, obsA_apply, jointPMF_apply, ENNReal.toReal_mul]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
    (fun ha ↦ (ha (Finset.mem_univ a)).elim)]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'])
    (fun hx ↦ (hx (Finset.mem_univ x)).elim), marginalX_apply, pmfToPrior_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [BipartiteKernel.toStrategy_apply]

private lemma jointPMF_real_obsA_actX (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (a : A) (x : X) :
    (jointPMF μ κ).toMeasure.real (obsA ⁻¹' {a} ∩ actX ⁻¹' {x}) =
      jointAX (pmfToPrior μ) κ.toStrategy a x := by
  rw [Set.inter_comm]
  exact jointPMF_real_actX_obsA μ κ x a

private lemma jointPMF_real_actY_obsA_obsB (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (y : Y) (a : A) (b : B) :
    (jointPMF μ κ).toMeasure.real (actY ⁻¹' {y} ∩ (obsA ⁻¹' {a} ∩ obsB ⁻¹' {b})) =
      pmfToPrior μ a b * marginalY κ.toStrategy a b y := by
  classical
  rw [toMeasure_real_eq_sum, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    actY_apply, obsA_apply, obsB_apply, jointPMF_apply, ENNReal.toReal_mul]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
    (fun ha ↦ (ha (Finset.mem_univ a)).elim),
    Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim), marginalY_apply, pmfToPrior_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'])
    (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
  simp [BipartiteKernel.toStrategy_apply]

private lemma jointPMF_real_actY_obsB (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (y : Y) (b : B) :
    (jointPMF μ κ).toMeasure.real (actY ⁻¹' {y} ∩ obsB ⁻¹' {b}) =
      jointBY (pmfToPrior μ) κ.toStrategy b y := by
  classical
  rw [toMeasure_real_eq_sum, Fintype.sum_prod_type_right, jointBY_apply]
  simp_rw [Fintype.sum_prod_type, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    actY_apply, obsB_apply, jointPMF_apply, ENNReal.toReal_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
    (fun hb ↦ (hb (Finset.mem_univ b)).elim), marginalY_apply, pmfToPrior_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'])
    (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
  simp [BipartiteKernel.toStrategy_apply]

private lemma jointPMF_real_obsB_actY (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (b : B) (y : Y) :
    (jointPMF μ κ).toMeasure.real (obsB ⁻¹' {b} ∩ actY ⁻¹' {y}) =
      jointBY (pmfToPrior μ) κ.toStrategy b y := by
  rw [Set.inter_comm]
  exact jointPMF_real_actY_obsB μ κ y b

private lemma jointPMF_real_obsB_actY_obsA (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (b : B) (y : Y) (a : A) :
    (jointPMF μ κ).toMeasure.real ((obsB ⁻¹' {b} ∩ actY ⁻¹' {y}) ∩ obsA ⁻¹' {a}) =
      pmfToPrior μ a b * marginalY κ.toStrategy a b y := by
  have heq : ((obsB ⁻¹' {b} ∩ actY ⁻¹' {y}) ∩ obsA ⁻¹' {a} : Set ((X × Y) × (A × B))) =
      actY ⁻¹' {y} ∩ (obsA ⁻¹' {a} ∩ obsB ⁻¹' {b}) := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [heq]
  exact jointPMF_real_actY_obsA_obsB μ κ y a b

private lemma jointPMF_real_obsA_actX_obsB (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (a : A) (x : X) (b : B) :
    (jointPMF μ κ).toMeasure.real ((obsA ⁻¹' {a} ∩ actX ⁻¹' {x}) ∩ obsB ⁻¹' {b}) =
      pmfToPrior μ a b * marginalX κ.toStrategy a b x := by
  have heq : ((obsA ⁻¹' {a} ∩ actX ⁻¹' {x}) ∩ obsB ⁻¹' {b} : Set ((X × Y) × (A × B))) =
      actX ⁻¹' {x} ∩ (obsB ⁻¹' {b} ∩ obsA ⁻¹' {a}) := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [heq]
  exact jointPMF_real_actX_obsB_obsA μ κ x b a

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (ν[|s]).real t = ν.real (s ∩ t) / ν.real s := by
  rw [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, div_eq_inv_mul]

/-! ### Section 2.3: Conditional Mutual Information Characterization of No-Signaling -/

/-- Under any full-support observation prior $\mu$, the conditional mutual information
$I(X; B \mid A)$ vanishes if and only if the first-agent marginal $P(X \mid A, B)$ is independent
of $B$. -/
theorem condMutualInfoRVReal_actX_obsB_obsA_eq_zero_iff
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    condMutualInfoRVReal actX obsB obsA (jointPMF μ κ).toMeasure = 0 ↔
      ∀ a b b' x, marginalX κ.toStrategy a b x = marginalX κ.toStrategy a b' x := by
  rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  simp_rw [jointPMF_real_actX_obsB_obsA, jointPMF_real_obsA, jointPMF_real_actX_obsA,
    jointPMF_real_obsB_obsA, priorA_apply, jointAX_apply]
  have hp := isStrictlyPositivePrior_pmfToPrior hμ
  constructor
  · intro h a b b' x
    have hb := h x b a
    have hb' := h x b' a
    have hsum_pos : 0 < ∑ b'' : B, pmfToPrior μ a b'' :=
      priorA_apply (pmfToPrior μ) a ▸ hp.priorA_pos a
    have h1 : marginalX κ.toStrategy a b x * (∑ b'' : B, pmfToPrior μ a b'') =
        ∑ b'' : B, pmfToPrior μ a b'' * marginalX κ.toStrategy a b'' x :=
      mul_left_cancel₀ (hp.ne_zero a b) (by linarith)
    have h2 : marginalX κ.toStrategy a b' x * (∑ b'' : B, pmfToPrior μ a b'') =
        ∑ b'' : B, pmfToPrior μ a b'' * marginalX κ.toStrategy a b'' x :=
      mul_left_cancel₀ (hp.ne_zero a b') (by linarith)
    exact mul_right_cancel₀ hsum_pos.ne' (h1.trans h2.symm)
  · intro h x b a
    have hsum : (∑ b' : B, pmfToPrior μ a b' * marginalX κ.toStrategy a b' x) =
        (∑ b' : B, pmfToPrior μ a b') * marginalX κ.toStrategy a b x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b' _ ↦ by rw [h a b' b x]
    rw [hsum]
    ring

/-- Under any full-support observation prior $\mu$, the conditional mutual information
$I(Y; A \mid B)$ vanishes if and only if the second-agent marginal $P(Y \mid A, B)$ is independent
of $A$. -/
theorem condMutualInfoRVReal_actY_obsA_obsB_eq_zero_iff
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    condMutualInfoRVReal actY obsA obsB (jointPMF μ κ).toMeasure = 0 ↔
      ∀ a a' b y, marginalY κ.toStrategy a b y = marginalY κ.toStrategy a' b y := by
  rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  simp_rw [jointPMF_real_actY_obsA_obsB, jointPMF_real_obsB, jointPMF_real_actY_obsB,
    jointPMF_real_obsA_obsB, priorB_apply, jointBY_apply]
  have hp := isStrictlyPositivePrior_pmfToPrior hμ
  constructor
  · intro h a a' b y
    have ha := h y a b
    have ha' := h y a' b
    have hsum_pos : 0 < ∑ a'' : A, pmfToPrior μ a'' b :=
      priorB_apply (pmfToPrior μ) b ▸ hp.priorB_pos b
    have h1 : marginalY κ.toStrategy a b y * (∑ a'' : A, pmfToPrior μ a'' b) =
        ∑ a'' : A, pmfToPrior μ a'' b * marginalY κ.toStrategy a'' b y :=
      mul_left_cancel₀ (hp.ne_zero a b) (by linarith)
    have h2 : marginalY κ.toStrategy a' b y * (∑ a'' : A, pmfToPrior μ a'' b) =
        ∑ a'' : A, pmfToPrior μ a'' b * marginalY κ.toStrategy a'' b y :=
      mul_left_cancel₀ (hp.ne_zero a' b) (by linarith)
    exact mul_right_cancel₀ hsum_pos.ne' (h1.trans h2.symm)
  · intro h y a b
    have hsum : (∑ a' : A, pmfToPrior μ a' b * marginalY κ.toStrategy a' b y) =
        (∑ a' : A, pmfToPrior μ a' b) * marginalY κ.toStrategy a b y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a' _ ↦ by rw [h a' a b y]
    rw [hsum]
    ring

/-- Under any full-support observation prior $\mu : \mathrm{PMF}(A \times B)$, the conditional
mutual informations $I(X; B \mid A)$ and $I(Y; A \mid B)$ both vanish if and only if
$\kappa.\mathrm{toStrategy}$ is a no-signaling strategy. -/
theorem condMutualInfoRVReal_eq_zero_iff_isNoSignalingStrategy
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    condMutualInfoRVReal actX obsB obsA (jointPMF μ κ).toMeasure = 0 ∧
      condMutualInfoRVReal actY obsA obsB (jointPMF μ κ).toMeasure = 0 ↔
      IsNoSignalingStrategy κ.toStrategy := by
  rw [condMutualInfoRVReal_actX_obsB_obsA_eq_zero_iff hμ κ,
    condMutualInfoRVReal_actY_obsA_obsB_eq_zero_iff hμ κ, isNoSignalingStrategy_iff,
    and_iff_right κ.isBipartiteStrategy_toStrategy]

/-! ### Section 5: Measure-Theoretic Posterior Probability and Mutual Information -/

/-- The measure-theoretic conditional probability `((jointPMF μ κ).toMeasure[|obsB ⁻¹' {b}]).real`
of `obsA ⁻¹' {a}` equals `priorAGivenB (pmfToPrior μ) a b`. -/
theorem cond_obsB_real_obsA (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y) (a : A) (b : B) :
    ((jointPMF μ κ).toMeasure[|obsB ⁻¹' {b}]).real (obsA ⁻¹' {a}) =
      priorAGivenB (pmfToPrior μ) a b := by
  rw [cond_real_apply _ (Measurable.of_discrete (measurableSet_singleton b)),
    jointPMF_real_obsB, jointPMF_real_obsB_obsA, priorAGivenB_apply]

/-- The measure-theoretic conditional probability `((jointPMF μ κ).toMeasure[|obsA ⁻¹' {a}]).real`
of `obsB ⁻¹' {b}` equals `priorBGivenA (pmfToPrior μ) b a`. -/
theorem cond_obsA_real_obsB (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y) (b : B) (a : A) :
    ((jointPMF μ κ).toMeasure[|obsA ⁻¹' {a}]).real (obsB ⁻¹' {b}) =
      priorBGivenA (pmfToPrior μ) b a := by
  rw [cond_real_apply _ (Measurable.of_discrete (measurableSet_singleton a)),
    jointPMF_real_obsA, jointPMF_real_obsA_obsB, priorBGivenA_apply]

/-- The measure-theoretic conditional probability
`((jointPMF μ κ).toMeasure[|obsB ⁻¹' {b} ∩ actY ⁻¹' {y}]).real` of `obsA ⁻¹' {a}` equals the
posterior distribution `posteriorAGivenBY (pmfToPrior μ) κ.toStrategy a b y`. -/
theorem cond_obsB_actY_real_obsA (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (a : A) (b : B) (y : Y) :
    ((jointPMF μ κ).toMeasure[|obsB ⁻¹' {b} ∩ actY ⁻¹' {y}]).real (obsA ⁻¹' {a}) =
      posteriorAGivenBY (pmfToPrior μ) κ.toStrategy a b y := by
  rw [cond_real_apply _ ((Measurable.of_discrete (measurableSet_singleton b)).inter
      (Measurable.of_discrete (measurableSet_singleton y))),
    jointPMF_real_obsB_actY, jointPMF_real_obsB_actY_obsA, posteriorAGivenBY_apply]

/-- The measure-theoretic conditional probability
`((jointPMF μ κ).toMeasure[|obsA ⁻¹' {a} ∩ actX ⁻¹' {x}]).real` of `obsB ⁻¹' {b}` equals the
posterior distribution `posteriorBGivenAX (pmfToPrior μ) κ.toStrategy b a x`. -/
theorem cond_obsA_actX_real_obsB (μ : PMF (A × B)) (κ : BipartiteKernel A B X Y)
    (b : B) (a : A) (x : X) :
    ((jointPMF μ κ).toMeasure[|obsA ⁻¹' {a} ∩ actX ⁻¹' {x}]).real (obsB ⁻¹' {b}) =
      posteriorBGivenAX (pmfToPrior μ) κ.toStrategy b a x := by
  rw [cond_real_apply _ ((Measurable.of_discrete (measurableSet_singleton a)).inter
      (Measurable.of_discrete (measurableSet_singleton x))),
    jointPMF_real_obsA_actX, jointPMF_real_obsA_actX_obsB, posteriorBGivenAX_apply]

/-- Under any full-support observation prior `μ : PMF (A × B)`, the strategy `κ.toStrategy` of a
bipartite kernel `κ` is no-signaling if and only if for the joint probability measure
`P = (jointPMF μ κ).toMeasure`, the conditional probability of `{A = a}` given `{B = b, Y = y}`
equals the conditional probability of `{A = a}` given `{B = b}` whenever $P(B = b, Y = y) \neq 0$,
and the conditional probability of `{B = b}` given `{A = a, X = x}` equals the conditional
probability of `{B = b}` given `{A = a}` whenever $P(A = a, X = x) \neq 0$. -/
theorem isNoSignalingStrategy_toStrategy_iff_cond_real_eq
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    IsNoSignalingStrategy κ.toStrategy ↔
      (∀ a b y, (jointPMF μ κ).toMeasure.real (obsB ⁻¹' {b} ∩ actY ⁻¹' {y}) ≠ 0 →
        ((jointPMF μ κ).toMeasure[|obsB ⁻¹' {b} ∩ actY ⁻¹' {y}]).real (obsA ⁻¹' {a}) =
          ((jointPMF μ κ).toMeasure[|obsB ⁻¹' {b}]).real (obsA ⁻¹' {a})) ∧
      (∀ a b x, (jointPMF μ κ).toMeasure.real (obsA ⁻¹' {a} ∩ actX ⁻¹' {x}) ≠ 0 →
        ((jointPMF μ κ).toMeasure[|obsA ⁻¹' {a} ∩ actX ⁻¹' {x}]).real (obsB ⁻¹' {b}) =
          ((jointPMF μ κ).toMeasure[|obsA ⁻¹' {a}]).real (obsB ⁻¹' {b})) := by
  rw [isNoSignalingStrategy_iff_isPosteriorInvariant (isStrictlyPositivePrior_pmfToPrior hμ)
      κ.isBipartiteStrategy_toStrategy, isPosteriorInvariant_iff]
  simp_rw [cond_obsB_actY_real_obsA, cond_obsB_real_obsA, cond_obsA_actX_real_obsB,
    cond_obsA_real_obsB, jointPMF_real_obsB_actY, jointPMF_real_obsA_actX]

/-- Under any full-support observation prior $\mu$, the conditional mutual information
$I(A; Y \mid B)$ vanishes if and only if the posterior condition
$P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$ holds whenever $P(B = b, Y = y) \neq 0$. -/
theorem condMutualInfoRVReal_obsA_actY_obsB_eq_zero_iff
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    condMutualInfoRVReal obsA actY obsB (jointPMF μ κ).toMeasure = 0 ↔
      ∀ a b y, jointBY (pmfToPrior μ) κ.toStrategy b y ≠ 0 →
        posteriorAGivenBY (pmfToPrior μ) κ.toStrategy a b y =
          priorAGivenB (pmfToPrior μ) a b := by
  rw [condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    condMutualInfoRVReal_actY_obsA_obsB_eq_zero_iff hμ κ,
    marginalY_eq_iff_posteriorAGivenBY_eq (isStrictlyPositivePrior_pmfToPrior hμ)
      κ.isBipartiteStrategy_toStrategy]

/-- Under any full-support observation prior $\mu$, the conditional mutual information
$I(B; X \mid A)$ vanishes if and only if the posterior condition
$P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$ holds whenever $P(A = a, X = x) \neq 0$. -/
theorem condMutualInfoRVReal_obsB_actX_obsA_eq_zero_iff
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    condMutualInfoRVReal obsB actX obsA (jointPMF μ κ).toMeasure = 0 ↔
      ∀ a b x, jointAX (pmfToPrior μ) κ.toStrategy a x ≠ 0 →
        posteriorBGivenAX (pmfToPrior μ) κ.toStrategy b a x =
          priorBGivenA (pmfToPrior μ) b a := by
  rw [condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    condMutualInfoRVReal_actX_obsB_obsA_eq_zero_iff hμ κ,
    marginalX_eq_iff_posteriorBGivenAX_eq (isStrictlyPositivePrior_pmfToPrior hμ)
      κ.isBipartiteStrategy_toStrategy]

/-- Under any full-support observation prior $\mu : \mathrm{PMF}(A \times B)$, the posterior
conditional mutual informations $I(A; Y \mid B)$ and $I(B; X \mid A)$ both vanish if and only if
$\kappa.\mathrm{toStrategy}$ is posterior-invariant. -/
theorem condMutualInfoRVReal_obs_act_eq_zero_iff_isPosteriorInvariant
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    condMutualInfoRVReal obsA actY obsB (jointPMF μ κ).toMeasure = 0 ∧
      condMutualInfoRVReal obsB actX obsA (jointPMF μ κ).toMeasure = 0 ↔
      IsPosteriorInvariant (pmfToPrior μ) κ.toStrategy := by
  rw [condMutualInfoRVReal_obsA_actY_obsB_eq_zero_iff hμ κ,
    condMutualInfoRVReal_obsB_actX_obsA_eq_zero_iff hμ κ, isPosteriorInvariant_iff]

/-- Under any full-support observation prior $\mu : \mathrm{PMF}(A \times B)$, the posterior
conditional mutual informations $I(A; Y \mid B)$ and $I(B; X \mid A)$ both vanish if and only if
$\kappa.\mathrm{toStrategy}$ is a no-signaling strategy. -/
theorem condMutualInfoRVReal_obs_act_eq_zero_iff_isNoSignalingStrategy
    {μ : PMF (A × B)} (hμ : ∀ a b, μ (a, b) ≠ 0) (κ : BipartiteKernel A B X Y) :
    condMutualInfoRVReal obsA actY obsB (jointPMF μ κ).toMeasure = 0 ∧
      condMutualInfoRVReal obsB actX obsA (jointPMF μ κ).toMeasure = 0 ↔
      IsNoSignalingStrategy κ.toStrategy := by
  rw [condMutualInfoRVReal_obs_act_eq_zero_iff_isPosteriorInvariant hμ κ,
    isNoSignalingStrategy_iff_isPosteriorInvariant (isStrictlyPositivePrior_pmfToPrior hμ)
      κ.isBipartiteStrategy_toStrategy]

end DiscreteMeasureCharacterizations

/-! ### Concrete Intended-Domain `PMF` Benchmarks on `Fin 2` -/

/-- The uniform observation prior `PMF` on `Fin 2 × Fin 2`, assigning mass `1 / 4` to every pair
`(a, b)`. -/
def uniformBinaryPMF : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun _ ↦ ((1 / 4 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 4 : ℝ≥0) + 1 / 4 + (1 / 4 + 1 / 4) = 1))

/-- Every observation pair `(a, b) : Fin 2 × Fin 2` has nonzero mass under `uniformBinaryPMF`. -/
theorem uniformBinaryPMF_ne_zero (a b : Fin 2) : uniformBinaryPMF (a, b) ≠ 0 := by
  simp [uniformBinaryPMF, PMF.ofFintype_apply]

/-- Converting `uniformBinaryPMF` via `pmfToPrior` yields `uniformBinaryPrior`. -/
theorem pmfToPrior_uniformBinaryPMF : pmfToPrior uniformBinaryPMF = uniformBinaryPrior := by
  funext a b
  simp [pmfToPrior_apply, uniformBinaryPMF, PMF.ofFintype_apply, uniformBinaryPrior_apply]

/-- `PMF`-valued bipartite kernel representing `binaryCounterexampleStrategy`. -/
def binaryCounterexampleKernel : BipartiteKernel (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  isBipartiteStrategy_binaryCounterexampleStrategy.toKernel

/-- Forward conditional mutual informations $I(X; B \mid A)$ and $I(Y; A \mid B)$ both vanish for
`binaryCounterexampleKernel` under `uniformBinaryPMF`. -/
theorem condMutualInfoRVReal_binaryCounterexampleKernel_eq_zero :
    condMutualInfoRVReal actX obsB obsA
        (jointPMF uniformBinaryPMF binaryCounterexampleKernel).toMeasure = 0 ∧
      condMutualInfoRVReal actY obsA obsB
        (jointPMF uniformBinaryPMF binaryCounterexampleKernel).toMeasure = 0 := by
  rw [condMutualInfoRVReal_eq_zero_iff_isNoSignalingStrategy uniformBinaryPMF_ne_zero]
  simpa [binaryCounterexampleKernel] using isNoSignalingStrategy_binaryCounterexampleStrategy

/-- Posterior conditional mutual informations $I(A; Y \mid B)$ and $I(B; X \mid A)$ both vanish
for `binaryCounterexampleKernel` under `uniformBinaryPMF`. -/
theorem condMutualInfoRVReal_obs_act_binaryCounterexampleKernel_eq_zero :
    condMutualInfoRVReal obsA actY obsB
        (jointPMF uniformBinaryPMF binaryCounterexampleKernel).toMeasure = 0 ∧
      condMutualInfoRVReal obsB actX obsA
        (jointPMF uniformBinaryPMF binaryCounterexampleKernel).toMeasure = 0 := by
  rw [condMutualInfoRVReal_obs_act_eq_zero_iff_isNoSignalingStrategy uniformBinaryPMF_ne_zero]
  simpa [binaryCounterexampleKernel] using isNoSignalingStrategy_binaryCounterexampleStrategy

/-- `PMF`-valued bipartite kernel representing the signaling `swapObservationStrategy`. -/
def swapObservationKernel : BipartiteKernel (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  isBipartiteStrategy_swapObservationStrategy.toKernel

/-- Negative benchmark: for the signaling `swapObservationKernel`, the conditional mutual
information pair $(I(X; B \mid A), I(Y; A \mid B))$ does not vanish under `uniformBinaryPMF`. -/
theorem condMutualInfoRVReal_swapObservationKernel_ne_zero :
    ¬ (condMutualInfoRVReal actX obsB obsA
          (jointPMF uniformBinaryPMF swapObservationKernel).toMeasure = 0 ∧
        condMutualInfoRVReal actY obsA obsB
          (jointPMF uniformBinaryPMF swapObservationKernel).toMeasure = 0) := by
  rw [condMutualInfoRVReal_eq_zero_iff_isNoSignalingStrategy uniformBinaryPMF_ne_zero]
  simp only [swapObservationKernel, IsBipartiteStrategy.toStrategy_toKernel]
  exact not_isNoSignalingStrategy_swapObservationStrategy

end Papers.arxiv_2402_16862
