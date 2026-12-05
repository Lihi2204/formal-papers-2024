module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.Defs
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Longitudinal Causal Estimands, Influence Functions, and Nested Equivalence

Backward iterated $g$-formula regressions (`bSeq`, `gFormulaMean`), propensity products
(`propensityFactor`, `lambdaProd`, `ipwEstimand`), influence functions (`paperEIF`, `trueWeight`,
`trueEIF`, `contrastEIF`, `asymptoticVariance`), sufficiency predicates (`IsSeqCondExchangeable`,
`IsSufficientDfn1`, `IsSufficientDfn2GFormula`, `IsSufficientDfn2IPW`), and proofs under standard
Lean axioms that for nested adjustment sets (`IsNestedAdjSet`) under positivity, `trueWeight`
agrees a.e. with `1_{fullTrtPrefixEvent} / lambdaProd`, `trueEIF =ᵐ[P] paperEIF`, and
`ipwEstimand = gFormulaMean`.

## Main declarations

- `Papers.«arxiv-2410.01000».bSeq`, `Papers.«arxiv-2410.01000».gFormulaMean`,
  `Papers.«arxiv-2410.01000».propensityFactor`, `Papers.«arxiv-2410.01000».lambdaProd`,
  `Papers.«arxiv-2410.01000».ipwEstimand`
- `Papers.«arxiv-2410.01000».paperEIF`, `Papers.«arxiv-2410.01000».trueWeight`,
  `Papers.«arxiv-2410.01000».trueEIF`, `Papers.«arxiv-2410.01000».causalContrast`,
  `Papers.«arxiv-2410.01000».contrastEIF`, `Papers.«arxiv-2410.01000».asymptoticVariance`
- `Papers.«arxiv-2410.01000».IsSeqCondExchangeable`, `Papers.«arxiv-2410.01000».IsSufficientDfn1`,
  `Papers.«arxiv-2410.01000».IsSufficientDfn2GFormula`,
  `Papers.«arxiv-2410.01000».IsSufficientDfn2IPW`
- `Papers.«arxiv-2410.01000».IsNestedAdjSet.trueWeight_ae_eq`,
  `Papers.«arxiv-2410.01000».IsNestedAdjSet.trueEIF_ae_eq_paperEIF`,
  `Papers.«arxiv-2410.01000».IsNestedAdjSet.ipwEstimand_eq_gFormulaMean`,
  `Papers.«arxiv-2410.01000».gFormulaMean_eq_of_isSeqCondExchangeable`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–4:
- Section 2 (`\label{dfn1}`, `\label{eq:id1}`): `IsSeqCondExchangeable`, `IsSufficientDfn1`,
  `causalContrast`, `gFormulaMean_eq_of_isSeqCondExchangeable`.
- Section 3 (`\label{dfn2}`, `\label{eq:id2}`): `IsSufficientDfn2GFormula`, `IsSufficientDfn2IPW`.
- Section 4: `bSeq`, `gFormulaMean`, `propensityFactor`, `lambdaProd`, `ipwEstimand`, `paperEIF`,
  `trueWeight`, `trueEIF`, `contrastEIF`, `asymptoticVariance`,
  `IsNestedAdjSet.trueEIF_ae_eq_paperEIF`, `IsNestedAdjSet.ipwEstimand_eq_gFormulaMean`.

## Formalization notes

None in this module; non-nested discrepancies between `ipwEstimand` / `paperEIF` and
`gFormulaMean` / `trueEIF` are proved in `ConcreteExamples.lean` and `ExclusionVariance.lean`.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 1. Iterated $g$-Formula, Propensity Factors, IPW, and Influence Functions -/

section EstimandsAndInfluenceFunctions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℕ} {α : Fin (p + 1) → Type*}

/-- Backward iterated conditional expectation sequence $b_{a_k}(\mathbf{Z}_k; P)$ defined by
reverse recursion: `Y` at `k ≥ p + 1`, and `condExpOnEvent P (mC ⟨k, hk⟩) (activeStepEvent A S a
⟨k, hk⟩) (bSeq ... (k + 1))` at `k ≤ p`. -/
noncomputable def bSeq (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) : ℕ → Ω → ℝ
  | k =>
    if hk : k < p + 1 then
      condExpOnEvent P (mC ⟨k, hk⟩) (activeStepEvent A S a ⟨k, hk⟩)
        (bSeq P A Y mC S a (k + 1))
    else Y
termination_by k => p + 1 - k

@[simp, grind =]
lemma bSeq_last (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) :
    bSeq P A Y mC S a (p + 1) = Y := by
  rw [bSeq]; simp

lemma bSeq_eq_condExpOnEvent (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) {k : ℕ} (hk : k < p + 1) :
    bSeq P A Y mC S a k =
      condExpOnEvent P (mC ⟨k, hk⟩) (activeStepEvent A S a ⟨k, hk⟩)
        (bSeq P A Y mC S a (k + 1)) := by
  conv_lhs => rw [bSeq]
  simp [hk]

lemma bSeq_fin_eq (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    bSeq P A Y mC S a k.1 =
      condExpOnEvent P (mC k) (activeStepEvent A S a k) (bSeq P A Y mC S a (k.1 + 1)) := by
  simpa using bSeq_eq_condExpOnEvent P A Y mC S a k.2

lemma bSeq_p_eq (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) :
    bSeq P A Y mC S a p =
      condExpOnEvent P (mC ⟨p, Nat.lt_succ_self p⟩)
        (activeStepEvent A S a ⟨p, Nat.lt_succ_self p⟩) Y := by
  rw [bSeq_eq_condExpOnEvent P A Y mC S a (Nat.lt_succ_self p), bSeq_last]

/-- For every `k < p + 1`, `bSeq ... k` is strongly measurable with respect to `mC ⟨k, hk⟩`. -/
theorem stronglyMeasurable_bSeq (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) {k : ℕ} (hk : k < p + 1) :
    StronglyMeasurable[mC ⟨k, hk⟩] (bSeq P A Y mC S a k) := by
  rw [bSeq_eq_condExpOnEvent P A Y mC S a hk]
  exact stronglyMeasurable_condExpOnEvent P (mC ⟨k, hk⟩) _ _

/-- Iterated $g$-formula counterfactual-mean functional $\int b_{a_0}(\mathbf{Z}_0; P)\,dP$. -/
noncomputable def gFormulaMean (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) : ℝ :=
  ∫ ω, bSeq P A Y mC S a 0 ω ∂P

lemma gFormulaMean_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) :
    gFormulaMean P A Y mC S a = ∫ ω, bSeq P A Y mC S a 0 ω ∂P := by rfl

/-- Step-$k$ propensity factor $\pi_{a_k}(\mathbf{Z}_k; P) =
P(A_k = a_k \mid \mathbf{Z}_k(\bar{a}_{k-1}))$, written as the Radon–Nikodym ratio
`P[1_{activeStepEvent} | mC k] / P[1_{activePastEvent} | mC k]`. -/
noncomputable def propensityFactor (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) : Ω → ℝ :=
  P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] /
    P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k]

lemma propensityFactor_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    propensityFactor P A mC S a k =
      P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] /
        P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] := by rfl

@[simp, grind =]
lemma propensityFactor_apply (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) (ω : Ω) :
    propensityFactor P A mC S a k ω =
      P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω /
        P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω := by rfl

/-- `propensityFactor` is strongly measurable with respect to `mC k`. -/
theorem stronglyMeasurable_propensityFactor (P : Measure Ω)
    (A : ∀ k : Fin (p + 1), Ω → α k) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    StronglyMeasurable[mC k] (propensityFactor P A mC S a k) :=
  ((stronglyMeasurable_condExp (μ := P) (m := mC k)).measurable.div
    (stronglyMeasurable_condExp (μ := P) (m := mC k)).measurable).stronglyMeasurable

/-- `propensityFactor` equals `condExpOnEvent` of the step indicator given `activePastEvent`
and `mC k`. -/
lemma propensityFactor_eq_condExpOnEvent (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    propensityFactor P A mC S a k =
      condExpOnEvent P (mC k) (activePastEvent A S a k)
        ({ω | A k ω = a k}.indicator fun _ ↦ (1 : ℝ)) := by
  have hind : (activePastEvent A S a k).indicator ({ω | A k ω = a k}.indicator fun _ ↦ (1 : ℝ)) =
      (activeStepEvent A S a k).indicator fun _ ↦ (1 : ℝ) := by
    rw [activeStepEvent_def, Set.inter_comm]
    exact Set.indicator_indicator (activePastEvent A S a k) {ω | A k ω = a k} (fun _ ↦ (1 : ℝ))
  rw [propensityFactor_def, condExpOnEvent_def, hind]

/-- Cumulative propensity product $\lambda_{\bar{a}_{k-1}}(\bar{\mathbf{Z}}_{k-1}; P) =
\prod_{j < k} \pi_{a_j}(\mathbf{Z}_j; P)$. -/
noncomputable def lambdaProd (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : ℕ) (ω : Ω) : ℝ :=
  ∏ j : Fin (p + 1), if (j : ℕ) < k then propensityFactor P A mC S a j ω else 1

lemma lambdaProd_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : ℕ) :
    lambdaProd P A mC S a k = fun ω ↦
      ∏ j : Fin (p + 1), if (j : ℕ) < k then propensityFactor P A mC S a j ω else 1 := by rfl

@[simp]
lemma lambdaProd_zero (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) :
    lambdaProd P A mC S a 0 = fun _ ↦ 1 := by
  ext ω; simp [lambdaProd_def]

lemma lambdaProd_succ (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) {k : ℕ} (hk : k < p + 1) (ω : Ω) :
    lambdaProd P A mC S a (k + 1) ω =
      lambdaProd P A mC S a k ω * propensityFactor P A mC S a ⟨k, hk⟩ ω := by
  classical
  simp only [lambdaProd_def]
  have hsplit : ∀ j : Fin (p + 1),
      (if (j : ℕ) < k + 1 then propensityFactor P A mC S a j ω else 1) =
        (if (j : ℕ) < k then propensityFactor P A mC S a j ω else 1) *
          (if j = ⟨k, hk⟩ then propensityFactor P A mC S a ⟨k, hk⟩ ω else 1) := by
    intro j
    by_cases hj : j = ⟨k, hk⟩
    · subst hj; simp
    · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      have hlt : (j.1 < k + 1) ↔ (j.1 < k) := by omega
      simp [hj, hlt]
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Under nestedness, `lambdaProd ... k` is strongly measurable with respect to `mC r` whenever
every `j < k` satisfies `j ≤ r`. -/
theorem stronglyMeasurable_lambdaProd_of_nested (P : Measure Ω)
    (A : ∀ k : Fin (p + 1), Ω → α k) {mC : Fin (p + 1) → MeasurableSpace Ω}
    {S : Fin (p + 1) → Finset (Fin (p + 1))} (hnest : IsNestedAdjSet mC S)
    (a : ∀ k : Fin (p + 1), α k) (k : ℕ) (r : Fin (p + 1))
    (hkr : ∀ j : Fin (p + 1), j.1 < k → j ≤ r) :
    StronglyMeasurable[mC r] (lambdaProd P A mC S a k) := by
  classical
  rw [lambdaProd_def]
  refine (Finset.measurable_fun_prod (Finset.univ : Finset (Fin (p + 1)))
    fun j _ ↦ ?_).stronglyMeasurable
  by_cases hj : j.1 < k
  · simp only [hj, ite_true]
    exact ((stronglyMeasurable_propensityFactor P A mC S a j).mono
      (hnest.mC_mono (hkr j hj))).measurable
  · simp only [hj, ite_false]
    exact measurable_const

/-- IPW counterfactual-mean functional
$\mathbb{E}_P[I_{\bar{a}}(\bar{A}) Y / \lambda_{\bar{a}_p}(\bar{Z}_p; P)]$. -/
noncomputable def ipwEstimand (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) : ℝ :=
  ∫ ω, ((fullTrtPrefixEvent A a (p + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
    lambdaProd P A mC S a (p + 1) ω) * Y ω ∂P

lemma ipwEstimand_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) :
    ipwEstimand P A Y mC S a =
      ∫ ω, ((fullTrtPrefixEvent A a (p + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a (p + 1) ω) * Y ω ∂P := by rfl

/-- Influence function $\psi_{P,\mathbf{a}}(\mathbf{Z}; \mathcal{G})$ as stated in Section 4 of
the paper, with parameter `chi` representing $\chi_{\mathbf{a}}(P; \mathcal{G}) =
b_{a_{-1}}(\mathbf{Z}_{-1}; P)$. -/
noncomputable def paperEIF (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (ω : Ω) : ℝ :=
  ((fullTrtPrefixEvent A a (p + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
      lambdaProd P A mC S a (p + 1) ω) * (Y ω - bSeq P A Y mC S a p ω) +
    ∑ k : Fin (p + 1),
      ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a k.1 ω) *
          (bSeq P A Y mC S a k.1 ω -
            if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω)

lemma paperEIF_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) :
    paperEIF P A Y mC S a chi = fun ω ↦
      ((fullTrtPrefixEvent A a (p + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
          lambdaProd P A mC S a (p + 1) ω) * (Y ω - bSeq P A Y mC S a p ω) +
        ∑ k : Fin (p + 1),
          ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
            lambdaProd P A mC S a k.1 ω) *
              (bSeq P A Y mC S a k.1 ω -
                if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω) := by rfl

/-- Recursive Riesz representer weight `trueWeight` for general (possibly non-nested) adjustment
sets: `0 ↦ 1`, and at `k + 1`, `P[trueWeight k | mC ⟨k, hk⟩] * 1_{activeStepEvent k} /
P[1_{activeStepEvent k} | mC ⟨k, hk⟩]`. -/
noncomputable def trueWeight (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 =>
    if hk : k < p + 1 then
      fun ω ↦ P[trueWeight P A mC S a k | mC ⟨k, hk⟩] ω *
        (activeStepEvent A S a ⟨k, hk⟩).indicator (fun _ ↦ (1 : ℝ)) ω /
        P[(activeStepEvent A S a ⟨k, hk⟩).indicator (fun _ ↦ (1 : ℝ)) | mC ⟨k, hk⟩] ω
    else trueWeight P A mC S a k

@[simp]
lemma trueWeight_zero (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) :
    trueWeight P A mC S a 0 = fun _ ↦ 1 := by rfl

lemma trueWeight_succ (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) {k : ℕ} (hk : k < p + 1) :
    trueWeight P A mC S a (k + 1) = fun ω ↦
      P[trueWeight P A mC S a k | mC ⟨k, hk⟩] ω *
        (activeStepEvent A S a ⟨k, hk⟩).indicator (fun _ ↦ (1 : ℝ)) ω /
        P[(activeStepEvent A S a ⟨k, hk⟩).indicator (fun _ ↦ (1 : ℝ)) | mC ⟨k, hk⟩] ω := by
  rw [trueWeight]; simp [hk]

/-- True nonparametric efficient influence function `trueEIF` built from `trueWeight`, which
coincides with `paperEIF` for nested adjustment sets and differs in general when non-nested
past-treatment exclusions occur. -/
noncomputable def trueEIF (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (ω : Ω) : ℝ :=
  trueWeight P A mC S a (p + 1) ω * (Y ω - bSeq P A Y mC S a p ω) +
    ∑ k : Fin (p + 1),
      trueWeight P A mC S a k.1 ω *
        (bSeq P A Y mC S a k.1 ω -
          if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω)

lemma trueEIF_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) :
    trueEIF P A Y mC S a chi = fun ω ↦
      trueWeight P A mC S a (p + 1) ω * (Y ω - bSeq P A Y mC S a p ω) +
        ∑ k : Fin (p + 1),
          trueWeight P A mC S a k.1 ω *
            (bSeq P A Y mC S a k.1 ω -
              if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω) := by rfl

/-- Linear causal contrast $\sum_{a} c_a f(a)$. -/
def causalContrast {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ a : ι, c a * f a

lemma causalContrast_def {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → ℝ) :
    causalContrast c f = ∑ a : ι, c a * f a := by rfl

/-- Efficient influence function for a linear causal contrast $\sum_a c_a \psi_a$. -/
def contrastEIF {ι : Type*} [Fintype ι] (c : ι → ℝ) (ψ : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ a : ι, c a * ψ a ω

lemma contrastEIF_def {ι : Type*} [Fintype ι] (c : ι → ℝ) (ψ : ι → Ω → ℝ) :
    contrastEIF c ψ = fun ω ↦ ∑ a : ι, c a * ψ a ω := by rfl

@[simp, grind =]
lemma contrastEIF_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (ψ : ι → Ω → ℝ) (ω : Ω) :
    contrastEIF c ψ ω = ∑ a : ι, c a * ψ a ω := by rfl

/-- Sequential conditional exchangeability $Y^{\mathbf{a}} \perp A_k \mid \bar{A}_{k-1},
\bar{Z}_k$ for Definition 1. -/
def IsSeqCondExchangeable [∀ k, MeasurableSpace (α k)] (P : Measure Ω)
    (A : ∀ k : Fin (p + 1), Ω → α k) (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) : Prop :=
  ∀ (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)),
    SubsigmaCondIndep
      (cumulCovSigma mC k ⊔ pastTrtSigma A (cumulPastTrt k) k)
      (MeasurableSpace.comap (Ycf a) inferInstance)
      (MeasurableSpace.comap (A k) inferInstance) P

lemma isSeqCondExchangeable_def [∀ k, MeasurableSpace (α k)] (P : Measure Ω)
    (A : ∀ k : Fin (p + 1), Ω → α k) (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) :
    IsSeqCondExchangeable P A Ycf mC =
      (∀ (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)),
        SubsigmaCondIndep
          (cumulCovSigma mC k ⊔ pastTrtSigma A (cumulPastTrt k) k)
          (MeasurableSpace.comap (Ycf a) inferInstance)
          (MeasurableSpace.comap (A k) inferInstance) P) := by rfl

/-- Sufficiency according to Definition 1: both the cumulative $g$-formula and cumulative IPW
functional identify $\mathbb{E}_P[Y^{\mathbf{a}}]$ for all treatment regimes `a`. -/
def IsSufficientDfn1 (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ) (mC : Fin (p + 1) → MeasurableSpace Ω) : Prop :=
  ∀ a : ∀ k : Fin (p + 1), α k,
    gFormulaMean P A Y (cumulCovSigma mC) cumulPastTrt a = (∫ ω, Ycf a ω ∂P) ∧
      ipwEstimand P A Y (cumulCovSigma mC) cumulPastTrt a = (∫ ω, Ycf a ω ∂P)

lemma isSufficientDfn1_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ) (mC : Fin (p + 1) → MeasurableSpace Ω) :
    IsSufficientDfn1 P A Y Ycf mC =
      (∀ a : ∀ k : Fin (p + 1), α k,
        gFormulaMean P A Y (cumulCovSigma mC) cumulPastTrt a = (∫ ω, Ycf a ω ∂P) ∧
          ipwEstimand P A Y (cumulCovSigma mC) cumulPastTrt a = (∫ ω, Ycf a ω ∂P)) := by rfl

/-- $g$-formula sufficiency according to Definition 2: `gFormulaMean P A Y mC S a = ∫ Ycf a ∂P`
for all treatment regimes `a`. -/
def IsSufficientDfn2GFormula (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) : Prop :=
  ∀ a : ∀ k : Fin (p + 1), α k, gFormulaMean P A Y mC S a = ∫ ω, Ycf a ω ∂P

lemma isSufficientDfn2GFormula_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) :
    IsSufficientDfn2GFormula P A Y Ycf mC S =
      (∀ a : ∀ k : Fin (p + 1), α k, gFormulaMean P A Y mC S a = ∫ ω, Ycf a ω ∂P) := by rfl

/-- IPW sufficiency according to Definition 2: `ipwEstimand P A Y mC S a = ∫ Ycf a ∂P` for all
treatment regimes `a`. -/
def IsSufficientDfn2IPW (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) : Prop :=
  ∀ a : ∀ k : Fin (p + 1), α k, ipwEstimand P A Y mC S a = ∫ ω, Ycf a ω ∂P

lemma isSufficientDfn2IPW_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) :
    IsSufficientDfn2IPW P A Y Ycf mC S =
      (∀ a : ∀ k : Fin (p + 1), α k, ipwEstimand P A Y mC S a = ∫ ω, Ycf a ω ∂P) := by rfl

/-- Nonparametric asymptotic efficiency variance $\mathrm{Var}_P(\psi)$ associated with an
influence function `ψ`. -/
noncomputable def asymptoticVariance (P : Measure Ω) (ψ : Ω → ℝ) : ℝ :=
  ProbabilityTheory.variance ψ P

lemma asymptoticVariance_def (P : Measure Ω) (ψ : Ω → ℝ) :
    asymptoticVariance P ψ = ProbabilityTheory.variance ψ P := by rfl

end EstimandsAndInfluenceFunctions

/-! ### 2. Nested-Set Equivalence and Sequential Exchangeability Identification -/

section NestedEquivalence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℕ} {α : Fin (p + 1) → Type*}

/-- If `P[1_{activeStepEvent k} | mC k] ≠ 0` a.e., then `P[1_{activePastEvent k} | mC k] ≠ 0`
a.e. -/
theorem condExp_activePast_ne_zero_of_activeStep {P : Measure Ω} [IsFiniteMeasure P]
    [∀ k, MeasurableSpace (α k)] [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1))
    (hpos_step :
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0) :
    ∀ᵐ ω ∂P, P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0 := by
  have hstep_nn :
      0 ≤ᵐ[P] P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hle :
      (activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) ≤
        (activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) := by
    intro ω
    by_cases hmem : ω ∈ activeStepEvent A S a k
    · have hpast : ω ∈ activePastEvent A S a k :=
        activeStepEvent_subset_activePastEvent A S a k hmem
      simp [hmem, hpast]
    · simp only [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hce_le :
      P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ≤ᵐ[P]
        P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] :=
    condExp_mono ((integrable_const 1).indicator (measurableSet_activeStepEvent hA S a k))
      ((integrable_const 1).indicator (measurableSet_activePastEvent hA S a k))
      (Filter.Eventually.of_forall hle)
  filter_upwards [hpos_step, hstep_nn, hce_le] with ω hne h0 h1
  have hpos : 0 < P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω :=
    lt_of_le_of_ne h0 hne.symm
  exact (lt_of_lt_of_le hpos h1).ne'

/-- Under `IsNestedAdjSet mC S` and positivity of step propensities, the recursive weight
`trueWeight ... k` agrees `P`-a.e. with `1_{fullTrtPrefixEvent k} / lambdaProd k` for all
`k ≤ p + 1`. -/
theorem IsNestedAdjSet.trueWeight_ae_eq {P : Measure Ω} [IsFiniteMeasure P]
    [∀ k, MeasurableSpace (α k)] [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest : IsNestedAdjSet mC S) (a : ∀ k : Fin (p + 1), α k)
    (hpos_step : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0)
    (hint_lam : ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a k.1 ω) P) :
    ∀ k : ℕ, k ≤ p + 1 →
      trueWeight P A mC S a k =ᵐ[P]
        fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
          lambdaProd P A mC S a k ω := by
  intro k hk
  induction k with
  | zero =>
    filter_upwards with ω
    simp [trueWeight_zero, fullTrtPrefixEvent_zero, lambdaProd_zero]
  | succ k ih =>
    have hk_lt : k < p + 1 := Nat.lt_of_succ_le hk
    let kf : Fin (p + 1) := ⟨k, hk_lt⟩
    have ih_k := ih (Nat.le_of_lt hk_lt)
    have hlam_sm : StronglyMeasurable[mC kf] (lambdaProd P A mC S a k) :=
      stronglyMeasurable_lambdaProd_of_nested P A hnest a k kf
        fun j hj ↦ Fin.le_def.mpr (Nat.le_of_lt hj)
    have hinv_sm : StronglyMeasurable[mC kf] (fun ω ↦ (lambdaProd P A mC S a k ω)⁻¹) :=
      hlam_sm.measurable.inv.stronglyMeasurable
    have hact_eq : activeStepEvent A S a kf = fullTrtPrefixEvent A a (k + 1) :=
      hnest.activeStepEvent_eq A a kf
    have hpast_eq : activePastEvent A S a kf = fullTrtPrefixEvent A a k :=
      hnest.activePastEvent_eq A a kf
    have hpref_int : Integrable (fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a k ω) P := hint_lam kf
    have hce_ih : P[trueWeight P A mC S a k | mC kf] =ᵐ[P]
        P[fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
          lambdaProd P A mC S a k ω | mC kf] := condExp_congr_ae ih_k
    have hdiv_eq : (fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a k ω) =
        (fun ω ↦ (lambdaProd P A mC S a k ω)⁻¹) *
          (activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; rw [hpast_eq, Pi.mul_apply, div_eq_inv_mul, mul_comm]
    have hint_one : Integrable ((activePastEvent A S a kf).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const 1).indicator (measurableSet_activePastEvent hA S a kf)
    have hpull : P[(fun ω ↦ (lambdaProd P A mC S a k ω)⁻¹) *
          (activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] =ᵐ[P]
        (fun ω ↦ (lambdaProd P A mC S a k ω)⁻¹) *
          P[(activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] :=
      condExp_mul_of_stronglyMeasurable_left hinv_sm (hdiv_eq ▸ hpref_int) hint_one
    have hce_w : P[trueWeight P A mC S a k | mC kf] =ᵐ[P]
        fun ω ↦ (lambdaProd P A mC S a k ω)⁻¹ *
          P[(activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω := by
      filter_upwards [hce_ih, hpull] with ω h1 h2
      rw [h1, hdiv_eq, h2, Pi.mul_apply]
    have hpos_past := condExp_activePast_ne_zero_of_activeStep hA mC S a kf (hpos_step kf)
    filter_upwards [hce_w, hpos_past, hpos_step kf] with ω hceω hpastω hstepω
    rw [trueWeight_succ P A mC S a hk_lt, lambdaProd_succ P A mC S a hk_lt,
      propensityFactor_apply]
    change P[trueWeight P A mC S a k | mC kf] ω *
        (activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) ω /
        P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω =
      (fullTrtPrefixEvent A a (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
        (lambdaProd P A mC S a k ω *
          (P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω /
            P[(activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω))
    rw [hceω, hact_eq]
    by_cases hmem : ω ∈ fullTrtPrefixEvent A a (k + 1)
    · simp only [Set.indicator_of_mem hmem, mul_one]
      field_simp
    · simp [Set.indicator_of_notMem hmem]

/-- Under `IsNestedAdjSet mC S`, `trueEIF =ᵐ[P] paperEIF`. -/
theorem IsNestedAdjSet.trueEIF_ae_eq_paperEIF {P : Measure Ω} [IsFiniteMeasure P]
    [∀ k, MeasurableSpace (α k)] [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest : IsNestedAdjSet mC S) (Y : Ω → ℝ) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hpos_step : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0)
    (hint_lam : ∀ k : Fin (p + 1),
      Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a k.1 ω) P) :
    trueEIF P A Y mC S a chi =ᵐ[P] paperEIF P A Y mC S a chi := by
  have hw := hnest.trueWeight_ae_eq hA a hpos_step hint_lam
  have hterm : ∀ k : Fin (p + 1),
      trueWeight P A mC S a k.1 =ᵐ[P]
        fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
          lambdaProd P A mC S a k.1 ω := fun k ↦ hw k.1 (Nat.le_of_lt k.2)
  have hlast := hw (p + 1) le_rfl
  filter_upwards [hlast, ae_all_iff.mpr hterm] with ω hωlast hωterm
  simp only [trueEIF, paperEIF]
  rw [hωlast]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hωterm k]

/-- Under `IsNestedAdjSet mC S`, step positivity, and integrability of the weighted step
regressions, the IPW estimand equals the iterated $g$-formula mean:
`ipwEstimand = gFormulaMean`. -/
theorem IsNestedAdjSet.ipwEstimand_eq_gFormulaMean {P : Measure Ω} [IsFiniteMeasure P]
    [∀ k, MeasurableSpace (α k)] [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    {S : Fin (p + 1) → Finset (Fin (p + 1))} (hnest : IsNestedAdjSet mC S)
    {Y : Ω → ℝ} (a : ∀ k : Fin (p + 1), α k)
    (hb_int : ∀ k : Fin (p + 1),
      Integrable ((activeStepEvent A S a k).indicator (bSeq P A Y mC S a (k.1 + 1))) P)
    (hwb_int : ∀ k : ℕ, k ≤ p + 1 →
      Integrable (fun ω ↦ ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a k ω) * bSeq P A Y mC S a k ω) P)
    (hpos_step : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0) :
    ipwEstimand P A Y mC S a = gFormulaMean P A Y mC S a := by
  suffices hstep : ∀ k : ℕ, k ≤ p + 1 →
      ∫ ω, ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
        lambdaProd P A mC S a k ω) * bSeq P A Y mC S a k ω ∂P =
      ∫ ω, bSeq P A Y mC S a 0 ω ∂P by
    simpa [ipwEstimand_def, gFormulaMean_def, bSeq_last] using hstep (p + 1) le_rfl
  intro k hk
  induction k with
  | zero =>
    simp [fullTrtPrefixEvent_zero, lambdaProd_zero]
  | succ k ih =>
    have hk_lt : k < p + 1 := Nat.lt_of_succ_le hk
    let kf : Fin (p + 1) := ⟨k, hk_lt⟩
    have hact_eq : activeStepEvent A S a kf = fullTrtPrefixEvent A a (k + 1) :=
      hnest.activeStepEvent_eq A a kf
    have hpast_eq : activePastEvent A S a kf = fullTrtPrefixEvent A a k :=
      hnest.activePastEvent_eq A a kf
    let w : Ω → ℝ := fun ω ↦
      (lambdaProd P A mC S a k ω)⁻¹ *
        (P[(activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω /
          P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω)
    have hlam_sm : StronglyMeasurable[mC kf] (lambdaProd P A mC S a k) :=
      stronglyMeasurable_lambdaProd_of_nested P A hnest a k kf
        fun j hj ↦ Fin.le_def.mpr (Nat.le_of_lt hj)
    have hw_sm : StronglyMeasurable[mC kf] w :=
      (hlam_sm.measurable.inv.mul
        ((stronglyMeasurable_condExp (μ := P) (m := mC kf)).measurable.div
          (stronglyMeasurable_condExp (μ := P) (m := mC kf)).measurable)).stronglyMeasurable
    have hpos_past := condExp_activePast_ne_zero_of_activeStep hA mC S a kf (hpos_step kf)
    have hlhs_ae :
        (fun ω ↦ ((fullTrtPrefixEvent A a (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
            lambdaProd P A mC S a (k + 1) ω) * bSeq P A Y mC S a (k + 1) ω) =ᵐ[P]
          w * (activeStepEvent A S a kf).indicator (bSeq P A Y mC S a (k + 1)) := by
      filter_upwards [hpos_past, hpos_step kf] with ω hpastω hstepω
      rw [Pi.mul_apply, ← hact_eq, lambdaProd_succ P A mC S a hk_lt, propensityFactor_apply]
      change ((activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) ω /
          (lambdaProd P A mC S a k ω *
            (P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω /
              P[(activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω))) *
          bSeq P A Y mC S a (k + 1) ω = _
      by_cases hmem : ω ∈ activeStepEvent A S a kf
      · simp only [Set.indicator_of_mem hmem, w]
        field_simp [hpastω, hstepω]
      · simp [Set.indicator_of_notMem hmem]
    have hlhs_int : Integrable
        (w * (activeStepEvent A S a kf).indicator (bSeq P A Y mC S a (k + 1))) P :=
      (hwb_int (k + 1) hk).congr hlhs_ae
    have hpull_l :
        P[w * (activeStepEvent A S a kf).indicator (bSeq P A Y mC S a (k + 1)) | mC kf] =ᵐ[P]
          w * P[(activeStepEvent A S a kf).indicator (bSeq P A Y mC S a (k + 1)) | mC kf] :=
      condExp_mul_of_stronglyMeasurable_left hw_sm hlhs_int (hb_int kf)
    have hcancel_b := condExp_indicator_one_mul_condExpOnEvent (hmC kf)
      (measurableSet_activeStepEvent hA S a kf) (hb_int kf)
    have hb_kf_eq : bSeq P A Y mC S a k =
        condExpOnEvent P (mC kf) (activeStepEvent A S a kf)
          (bSeq P A Y mC S a (k + 1)) :=
      bSeq_eq_condExpOnEvent P A Y mC S a hk_lt
    let g : Ω → ℝ := fun ω ↦ (lambdaProd P A mC S a k ω)⁻¹ * bSeq P A Y mC S a k ω
    have hg_sm : StronglyMeasurable[mC kf] g :=
      (hlam_sm.measurable.inv.mul
        (stronglyMeasurable_bSeq P A Y mC S a hk_lt).measurable).stronglyMeasurable
    have hrhs_eq :
        (fun ω ↦ ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
            lambdaProd P A mC S a k ω) * bSeq P A Y mC S a k ω) =
          g * (activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      rw [Pi.mul_apply, hpast_eq]
      by_cases hmem : ω ∈ fullTrtPrefixEvent A a k
      · simp only [Set.indicator_of_mem hmem, one_div, g]; ring
      · simp [Set.indicator_of_notMem hmem]
    have hrhs_int : Integrable (g * (activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ))) P :=
      hrhs_eq ▸ hwb_int k (Nat.le_of_lt hk_lt)
    have hpull_r :
        P[g * (activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] =ᵐ[P]
          g * P[(activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] :=
      condExp_mul_of_stronglyMeasurable_left hg_sm hrhs_int
        ((integrable_const 1).indicator (measurableSet_activePastEvent hA S a kf))
    have hce_eq :
        P[w * (activeStepEvent A S a kf).indicator (bSeq P A Y mC S a (k + 1)) | mC kf] =ᵐ[P]
          P[g * (activePastEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] := by
      filter_upwards [hpull_l, hcancel_b, hpull_r, hpos_step kf] with ω hl hcan hr hstepω
      rw [hl, Pi.mul_apply, ← hcan, ← hb_kf_eq, Pi.mul_apply, hr, Pi.mul_apply]
      simp only [w, g]
      field_simp [hstepω]
    have hint_eq :
        ∫ ω, ((fullTrtPrefixEvent A a (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
            lambdaProd P A mC S a (k + 1) ω) * bSeq P A Y mC S a (k + 1) ω ∂P =
          ∫ ω, ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
            lambdaProd P A mC S a k ω) * bSeq P A Y mC S a k ω ∂P := by
      calc ∫ ω, ((fullTrtPrefixEvent A a (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
              lambdaProd P A mC S a (k + 1) ω) * bSeq P A Y mC S a (k + 1) ω ∂P
          = ∫ ω, (w * (activeStepEvent A S a kf).indicator
              (bSeq P A Y mC S a (k + 1))) ω ∂P := integral_congr_ae hlhs_ae
        _ = ∫ ω, P[w * (activeStepEvent A S a kf).indicator
              (bSeq P A Y mC S a (k + 1)) | mC kf] ω ∂P := (integral_condExp (hmC kf)).symm
        _ = ∫ ω, P[g * (activePastEvent A S a kf).indicator
              (fun _ ↦ (1 : ℝ)) | mC kf] ω ∂P := integral_congr_ae hce_eq
        _ = ∫ ω, (g * (activePastEvent A S a kf).indicator
              (fun _ ↦ (1 : ℝ))) ω ∂P := integral_condExp (hmC kf)
        _ = ∫ ω, ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
              lambdaProd P A mC S a k ω) * bSeq P A Y mC S a k ω ∂P := by rw [hrhs_eq]
    exact hint_eq.trans (ih (Nat.le_of_lt hk_lt))

/-- **Identification via sequential conditional exchangeability** (Section 2, Robins' $g$-formula):
under consistency (`Y = Y^a` on `{A = a}`), sequential conditional exchangeability
(`IsSeqCondExchangeable`), and positivity of cumulative treatment regimes, the iterated
$g$-formula functional on `(cumulCovSigma mC, cumulPastTrt)` identifies $\mathbb{E}_P[Y^a]$. -/
theorem gFormulaMean_eq_of_isSeqCondExchangeable {P : Measure Ω} [IsProbabilityMeasure P]
    [∀ k, MeasurableSpace (α k)] [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {Y : Ω → ℝ} {Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ}
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (hExch : IsSeqCondExchangeable P A Ycf mC) (a : ∀ k : Fin (p + 1), α k)
    (hYcf_meas : Measurable (Ycf a)) (hYcf_int : Integrable (Ycf a) P)
    (hcons : ∀ᵐ ω ∂P, ω ∈ fullTrtPrefixEvent A a (p + 1) → Y ω = Ycf a ω)
    (hpos : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A cumulPastTrt a k).indicator (fun _ ↦ (1 : ℝ)) |
        cumulCovSigma mC k] ω ≠ 0) :
    gFormulaMean P A Y (cumulCovSigma mC) cumulPastTrt a = ∫ ω, Ycf a ω ∂P := by
  let M : Fin (p + 1) → MeasurableSpace Ω := cumulCovSigma mC
  have hnest : IsNestedAdjSet M cumulPastTrt := isNestedAdjSet_cumulCovSigma mC
  have hM_le : ∀ k, M k ≤ mΩ := fun k ↦ cumulCovSigma_le hmC k
  have hYcf_sm : StronglyMeasurable[MeasurableSpace.comap (Ycf a) inferInstance] (Ycf a) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hstep : ∀ k : Fin (p + 1),
      bSeq P A Y M cumulPastTrt a k.1 =ᵐ[P]
        condExpOnEvent P (M k) (activePastEvent A cumulPastTrt a k) (Ycf a) := by
    intro k
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ k.2)
    induction d generalizing k with
    | zero =>
      have hkp : k = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simpa using hd.symm)
      subst hkp
      have hact_eq : activeStepEvent A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩ =
          fullTrtPrefixEvent A a (p + 1) := hnest.activeStepEvent_eq A a ⟨p, Nat.lt_succ_self p⟩
      have hind_eq : (activeStepEvent A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩).indicator Y =ᵐ[P]
          (activeStepEvent A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩).indicator (Ycf a) := by
        filter_upwards [hcons] with ω hω
        by_cases hmem : ω ∈ activeStepEvent A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩
        · simp [Set.indicator_of_mem hmem, hω (hact_eq ▸ hmem)]
        · simp [Set.indicator_of_notMem hmem]
      rw [bSeq_p_eq]
      refine (condExpOnEvent_congr_ae_indicator _ _ hind_eq).trans ?_
      have hswap : activeStepEvent A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩ =
          activePastEvent A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩ ∩
            (A ⟨p, Nat.lt_succ_self p⟩ ⁻¹' {a ⟨p, Nat.lt_succ_self p⟩}) := by
        rw [activeStepEvent_def, Set.inter_comm]; rfl
      rw [hswap]
      have h := condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep (hM_le ⟨p, Nat.lt_succ_self p⟩)
        bot_le (pastTrtSigma_le hA (cumulPastTrt ⟨p, Nat.lt_succ_self p⟩) ⟨p, Nat.lt_succ_self p⟩)
        (hA ⟨p, Nat.lt_succ_self p⟩).comap_le hYcf_meas.comap_le
        (measurableSet_pastTrtSigma_activePastEvent A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩)
        (fun _ ht ↦ activePastEvent_atom A cumulPastTrt a ⟨p, Nat.lt_succ_self p⟩ ht)
        ((le_sup_right : MeasurableSpace.comap (A ⟨p, Nat.lt_succ_self p⟩) inferInstance ≤
            ⊥ ⊔ MeasurableSpace.comap (A ⟨p, Nat.lt_succ_self p⟩) inferInstance) _
          ⟨{a ⟨p, Nat.lt_succ_self p⟩}, measurableSet_singleton _, rfl⟩)
        hYcf_sm hYcf_int (by simpa using hExch a ⟨p, Nat.lt_succ_self p⟩)
        (by simpa [M, ← hswap] using hpos ⟨p, Nat.lt_succ_self p⟩)
      simpa using h
    | succ d ih =>
      have hk_lt : k.1 + 1 < p + 1 := by omega
      let k' : Fin (p + 1) := ⟨k.1 + 1, hk_lt⟩
      have ih_k' : bSeq P A Y M cumulPastTrt a (k.1 + 1) =ᵐ[P]
          condExpOnEvent P (M k') (activePastEvent A cumulPastTrt a k') (Ycf a) :=
        ih k' (by simp [k']; omega)
      have hact_eq : activeStepEvent A cumulPastTrt a k = activePastEvent A cumulPastTrt a k' := by
        rw [hnest.activeStepEvent_eq, hnest.activePastEvent_eq]
      have hM_le_k' : M k ≤ M k' := cumulCovSigma_mono mC (Fin.le_def.mpr (Nat.le_succ k.1))
      have hce_inner : condExpOnEvent P (M k) (activeStepEvent A cumulPastTrt a k)
            (bSeq P A Y M cumulPastTrt a (k.1 + 1)) =ᵐ[P]
          condExpOnEvent P (M k) (activeStepEvent A cumulPastTrt a k) (Ycf a) := by
        refine (condExpOnEvent_congr_ae _ _ ih_k').trans ?_
        have hce_eq : P[(activeStepEvent A cumulPastTrt a k).indicator
              (condExpOnEvent P (M k') (activePastEvent A cumulPastTrt a k') (Ycf a)) | M k] =ᵐ[P]
            P[(activeStepEvent A cumulPastTrt a k).indicator (Ycf a) | M k] := by
          rw [hact_eq]
          calc P[(activePastEvent A cumulPastTrt a k').indicator
                  (condExpOnEvent P (M k') (activePastEvent A cumulPastTrt a k') (Ycf a)) | M k]
              =ᵐ[P] P[P[(activePastEvent A cumulPastTrt a k').indicator
                  (condExpOnEvent P (M k') (activePastEvent A cumulPastTrt a k') (Ycf a)) |
                  M k'] | M k] := (condExp_condExp_of_le hM_le_k' (hM_le k')).symm
            _ =ᵐ[P] P[P[(activePastEvent A cumulPastTrt a k').indicator (Ycf a) | M k'] | M k] :=
                condExp_congr_ae (condExp_indicator_condExpOnEvent (hM_le k')
                  (measurableSet_activePastEvent hA cumulPastTrt a k')
                  (hYcf_int.indicator (measurableSet_activePastEvent hA cumulPastTrt a k')))
            _ =ᵐ[P] P[(activePastEvent A cumulPastTrt a k').indicator (Ycf a) | M k] :=
                condExp_condExp_of_le hM_le_k' (hM_le k')
        filter_upwards [hce_eq] with ω hω
        rw [condExpOnEvent_apply, condExpOnEvent_apply, hω]
      rw [bSeq_fin_eq]
      refine hce_inner.trans ?_
      have hswap : activeStepEvent A cumulPastTrt a k =
          activePastEvent A cumulPastTrt a k ∩ (A k ⁻¹' {a k}) := by
        rw [activeStepEvent_def, Set.inter_comm]; rfl
      rw [hswap]
      have h := condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep (hM_le k)
        bot_le (pastTrtSigma_le hA (cumulPastTrt k) k) (hA k).comap_le hYcf_meas.comap_le
        (measurableSet_pastTrtSigma_activePastEvent A cumulPastTrt a k)
        (fun _ ht ↦ activePastEvent_atom A cumulPastTrt a k ht)
        ((le_sup_right : MeasurableSpace.comap (A k) inferInstance ≤
            ⊥ ⊔ MeasurableSpace.comap (A k) inferInstance) _
          ⟨{a k}, measurableSet_singleton _, rfl⟩)
        hYcf_sm hYcf_int (by simpa using hExch a k) (by simpa [M, ← hswap] using hpos k)
      simpa using h
  have h0 : bSeq P A Y (cumulCovSigma mC) cumulPastTrt a 0 =ᵐ[P] P[Ycf a | M 0] := by
    have h0' := hstep 0
    rw [activePastEvent_zero, condExpOnEvent_univ (hM_le 0)] at h0'
    simpa [M] using h0'
  rw [gFormulaMean_def, integral_congr_ae h0, integral_condExp (hM_le 0)]

end NestedEquivalence

end Papers.arxiv_2410_01000
