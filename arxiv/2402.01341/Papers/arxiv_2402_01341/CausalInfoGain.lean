module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco N. F. Q. Simoes, Mehdi Dastani,
   Thijs van Ommen, "Fundamental Properties of Causal Entropy and Information Gain",
   arXiv:2402.01341 (v2), https://arxiv.org/abs/2402.01341. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01341.CausalEntropy

/-!
# Causal Information Gain, Conditional Information Gain, and Post-Intervention Mutual Information

Formalization of `def:Ic`, `def:cond-info-gain`, `def:post-int-mutual-info`, the no-total-effect
vanishing property (Section 4.1), the chain rule `prop:chain-rule-Ic`, and `prop:mic-is-average-mi`
(Sections 2.2 and 4 of `arXiv:2402.01341v2`).

## Main declarations
- `Papers.arxiv_2402_01341.causalInfoGain`
- `Papers.arxiv_2402_01341.condCausalInfoGain`
- `Papers.arxiv_2402_01341.postIntMutualInfo`
- `Papers.arxiv_2402_01341.causalInfoGain_pi_fin_eq`
- `Papers.arxiv_2402_01341.postIntMutualInfo_eq_expectation`
- `Papers.arxiv_2402_01341.postIntMutualInfo_nonneg`
- `Papers.arxiv_2402_01341.causalInfoGain_eq_zero_of_not_hasTotalCausalEffect`
- `Papers.arxiv_2402_01341.causalInfoGain_eq_zero_of_not_reachable`

## Source correspondence
`clear24_article.tex` (`arXiv:2402.01341v2`):
- `def:Ic` (L270): `causalInfoGain`.
- No total effect implies `I_c = 0` (L545):
  `causalInfoGain_eq_zero_of_not_hasTotalCausalEffect`,
  `causalInfoGain_eq_zero_of_not_reachable`.
- `def:cond-info-gain` (L606): `condCausalInfoGain`.
- `prop:chain-rule-Ic` (L619, L1164): `causalInfoGain_pi_fin_eq`.
- `def:post-int-mutual-info` (L684): `postIntMutualInfo`.
- `prop:mic-is-average-mi` (L697, L1179): `postIntMutualInfo_eq_expectation`,
  `postIntMutualInfo_nonneg`.

## Formalization Notes
None in this module (counterexamples to negativity and non-monotonicity along causal chains are
formalized in `Examples.lean`).
-/

namespace Papers.arxiv_2402_01341

open Function MeasureTheory ProbabilityTheory InformationTheory Relation
open scoped BigOperators ENNReal NNReal

section CausalInfoGain

universe u v

variable {V : Type u} [Fintype V] {α : V → Type v} [∀ v, Fintype (α v)]
  {β : V → Type v} [∀ v, Fintype (β v)]

@[expose] public section

/-- Causal information gain `I_c(Y | do(X ~ X')) = H(Y) - H_c(Y | do(X ~ X'))` (`def:Ic`) in bits,
comparing the observational entropy of `Y` against its causal entropy under intervention protocol
`q : PMF (α X)`. -/
noncomputable def causalInfoGain (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) : ℝ :=
  bitPMFEntropy (scm.entailedMapPMF Y) - causalEntropy scm X q Y

lemma causalInfoGain_def (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) :
    causalInfoGain scm X q Y = bitPMFEntropy (scm.entailedMapPMF Y) - causalEntropy scm X q Y :=
  rfl

/-- Conditional causal information gain
`I_c(Y | Z, do(X ~ X')) = H(Y | Z) - H_c(Y | Z, do(X ~ X'))` (`def:cond-info-gain`) in bits,
comparing observational conditional entropy `H(Y | Z)` with conditional causal entropy after
intervening on `X`. -/
noncomputable def condCausalInfoGain (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) : ℝ :=
  bitCondEntropy scm.entailedJointPMF Y Z - condCausalEntropy scm X q Y Z

lemma condCausalInfoGain_def (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    condCausalInfoGain scm X q Y Z =
      bitCondEntropy scm.entailedJointPMF Y Z - condCausalEntropy scm X q Y Z :=
  rfl

/-- Post-intervention mutual information
`MI_c(Y | Z, do(X ~ X')) = H_c(Y | do(X ~ X')) - H_c(Y | Z, do(X ~ X'))`
(`def:post-int-mutual-info`) in bits. -/
noncomputable def postIntMutualInfo (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) : ℝ :=
  causalEntropy scm X q Y - condCausalEntropy scm X q Y Z

lemma postIntMutualInfo_def (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    postIntMutualInfo scm X q Y Z = causalEntropy scm X q Y - condCausalEntropy scm X q Y Z :=
  rfl

/-- `prop:chain-rule-Ic`: Chain rule for causal information gain:
`I_c(Y_0, ..., Y_{n-1} | do(X ~ X')) = ∑ i, I_c(Y_i | Y_0, ..., Y_{i-1}, do(X ~ X'))`. -/
theorem causalInfoGain_pi_fin_eq (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {n : ℕ} {γ : Fin n → Type*} [∀ k, Fintype (γ k)]
    (Y : ∀ k : Fin n, (∀ v, α v) → γ k) :
    causalInfoGain scm X q (fun ω (k : Fin n) ↦ Y k ω) =
      ∑ k : Fin n, condCausalInfoGain scm X q (Y k)
        (fun ω (j : Fin k.val) ↦ Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) := by
  rw [causalInfoGain_def, DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy,
    bitRVEntropy_pi_fin, causalEntropy_pi_fin_eq, ← Finset.sum_sub_distrib]
  rfl

/-- `prop:mic-is-average-mi`: Post-intervention mutual information equals the expected mutual
information under atomic interventions:
`MI_c(Y | Z, do(X ~ X')) = E_{x ~ q}[I(Y ; Z | do(X = x))]`. -/
theorem postIntMutualInfo_eq_expectation (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    postIntMutualInfo scm X q Y Z =
      ∑ x : α X, (q x).toReal *
        bitMutualInfo (scm.atomicIntervene X x).entailedJointPMF Y Z := by
  rw [postIntMutualInfo_def, causalEntropy_def, condCausalEntropy_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [atomicCondCausalEntropy_def, bitMutualInfo_def, bitRVEntropy_eq_bitPMFEntropy,
    ← DiscreteSCM.entailedMapPMF_def, mul_sub]

/-- Nonnegativity of `postIntMutualInfo` (from `prop:cond-reduces-hc` / `prop:mic-is-average-mi`).
-/
theorem postIntMutualInfo_nonneg (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    0 ≤ postIntMutualInfo scm X q Y Z :=
  sub_nonneg.mpr (condCausalEntropy_le_causalEntropy scm X q Y Z)

/-- Absence of total causal effect from `X` to `Y` implies zero causal information gain
`I_c(Y | do(X ~ X')) = 0` for every intervention protocol `q` (Section 4.1, L545). -/
theorem causalInfoGain_eq_zero_of_not_hasTotalCausalEffect (scm : DiscreteSCM V α β)
    {X Y : V} (q : PMF (α X)) (hno : ¬ scm.HasTotalCausalEffect X Y) :
    causalInfoGain scm X q (fun ω ↦ ω Y) = 0 := by
  have heq_pmf : ∀ x : α X, (scm.atomicIntervene X x).entailedVarPMF Y = scm.entailedVarPMF Y := by
    intro x
    by_contra hne
    exact hno ⟨x, hne⟩
  have hqsum : (∑ x : α X, (q x).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ ↦ q.apply_ne_top x)]
    simpa [tsum_fintype] using congrArg ENNReal.toReal q.tsum_coe
  rw [causalInfoGain_def, causalEntropy_def]
  change bitPMFEntropy (scm.entailedVarPMF Y) -
      ∑ x : α X, (q x).toReal * bitPMFEntropy ((scm.atomicIntervene X x).entailedVarPMF Y) = 0
  simp_rw [heq_pmf, ← Finset.sum_mul, hqsum, one_mul, sub_self]

/-- Graph-reachability criterion (Section 4.1): if `Y` is not reachable from `X` in `scm.graph`,
then `I_c(Y | do(X ~ X')) = 0` for every intervention protocol `q`. -/
theorem causalInfoGain_eq_zero_of_not_reachable (scm : DiscreteSCM V α β)
    {X Y : V} (q : PMF (α X)) (hreach : ¬ ReflTransGen scm.graph.Adj X Y) :
    causalInfoGain scm X q (fun ω ↦ ω Y) = 0 :=
  causalInfoGain_eq_zero_of_not_hasTotalCausalEffect scm q
    (scm.not_hasTotalCausalEffect_of_not_reachable hreach)

end

end CausalInfoGain

end Papers.arxiv_2402_01341
