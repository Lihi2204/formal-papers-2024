module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Submodular Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2405.10930 (v1), https://arxiv.org/abs/2405.10930. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Hypothesis-Testing Observation Model and Observationally Equivalent Sets

Formalizes the finite-hypothesis, multi-source Bayesian observation model and observationally
equivalent hypothesis sets of Bhargav, Ghasemi, and Sundaram, *"Submodular Information Selection
for Hypothesis Testing with Misclassification Penalties"* (`arXiv:2405.10930v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_10930.jointLikelihood`, `Papers.arxiv_2405_10930.jointMeasure`:
  joint observation likelihood and product probability measure for a subset of information sources.
* `Papers.arxiv_2405_10930.klDivHyp`, `Papers.arxiv_2405_10930.klDivReal`,
  `Papers.arxiv_2405_10930.klDivReal_eq_sum_log`: Kullback–Leibler divergence between hypothesis
  joint likelihoods and its finite log-ratio formula.
* `Papers.arxiv_2405_10930.obsEquivSet`,
  `Papers.arxiv_2405_10930.mem_obsEquivSet_iff_forall_likelihood_eq`,
  `Papers.arxiv_2405_10930.obsEquivSet_eq_biInter`: observationally equivalent hypothesis set
  $F_\theta(\mathcal{I})$, its likelihood-equality characterization, and its singleton-intersection
  decomposition.
* `Papers.arxiv_2405_10930.obsSampleSpace`, `Papers.arxiv_2405_10930.obsMeasure`,
  `Papers.arxiv_2405_10930.projObs`, `Papers.arxiv_2405_10930.iIndepFun_projObs`,
  `Papers.arxiv_2405_10930.integral_comp_projObs_eq_sum`: infinite-horizon i.i.d. sample space
  and coordinate observation projections.

## Source correspondence

* `main.tex` Section 2:
  - Assumption 1 (`main.tex:87`), joint likelihood (`main.tex:90`), and product measure
    $\mathbb{P}^{\theta_p}$ (`main.tex:100`).
  - Definition 1 (`main.tex:110-115`), Equation `\label{eq:obs_eq_set}` (`main.tex:120-122`), and
    Equation `\label{eq: obs_eq_intersect}` (`main.tex:125-128`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_10930

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

section JointLikelihood

variable {Θ D : Type*} {O : D → Type*}

/-- Joint likelihood $\ell_{\mathcal{I}}(o_{\mathcal{I}} \mid \theta) = \prod_{i \in \mathcal{I}}
\ell_i(o_i \mid \theta)$ of a joint observation profile `o` over a finite subset `I` of sources
under hypothesis `θ`. -/
noncomputable def jointLikelihood (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ)
    (o : ∀ i : I, O i) : ℝ :=
  ∏ i : I, (ℓ i.1 θ (o i)).toReal

/-- Definitional formula for `jointLikelihood`. -/
theorem jointLikelihood_def (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ)
    (o : ∀ i : I, O i) :
    jointLikelihood ℓ I θ o = ∏ i : I, (ℓ i.1 θ (o i)).toReal :=
  rfl

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have htsum : ∑ x : α, p x = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- Every joint likelihood is nonnegative. -/
theorem jointLikelihood_nonneg (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ)
    (o : ∀ i : I, O i) : 0 ≤ jointLikelihood ℓ I θ o :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Under strictly positive source likelihoods, every joint likelihood is strictly positive. -/
theorem jointLikelihood_pos {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (I : Finset D) (θ : Θ) (o : ∀ i : I, O i) :
    0 < jointLikelihood ℓ I θ o :=
  Finset.prod_pos fun i _ ↦ hℓ i.1 θ (o i)

/-- Over an empty set of sources, the joint likelihood equals `1`. -/
@[simp]
theorem jointLikelihood_empty (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ)
    (o : ∀ i : (∅ : Finset D), O i) :
    jointLikelihood ℓ ∅ θ o = 1 := by
  simp [jointLikelihood_def]

/-- Over a finite source set `I`, the joint likelihood sums to `1` across all joint observation
profiles `o : ∀ i : I, O i`. -/
theorem sum_jointLikelihood_eq_one [∀ i, Finite (O i)] (ℓ : (i : D) → Θ → PMF (O i))
    (I : Finset D) (θ : Θ) :
    let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
    ∑ o : (∀ i : I, O i), jointLikelihood ℓ I θ o = 1 := by
  classical
  let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
  let _ : ∀ i, Fintype (O i) := fun i ↦ Fintype.ofFinite (O i)
  calc
    ∑ o : (∀ i : I, O i), jointLikelihood ℓ I θ o
        = ∑ o : (∀ i : I, O i), ∏ i : I, (ℓ i.1 θ (o i)).toReal := rfl
    _ = ∏ i : I, ∑ x : O i.1, (ℓ i.1 θ x).toReal := by
          convert (Fintype.prod_sum (fun (i : I) (x : O i.1) ↦ (ℓ i.1 θ x).toReal)).symm
    _ = 1 := Finset.prod_eq_one fun i _ ↦ sum_pmf_toReal_eq_one (ℓ i.1 θ)

end JointLikelihood

section JointMeasureAndKL

variable {Θ D : Type*} {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Product probability measure $\ell_{\mathcal{I}}(\cdot \mid \theta)$ on the joint observation
space `∀ i : I, O i` induced by the source likelihood PMFs. -/
noncomputable def jointMeasure (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ) :
    Measure (∀ i : I, O i) :=
  Measure.pi fun i : I ↦ (ℓ i.1 θ).toMeasure

/-- Definitional formula for `jointMeasure`. -/
theorem jointMeasure_def (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ) :
    jointMeasure ℓ I θ = Measure.pi fun i : I ↦ (ℓ i.1 θ).toMeasure :=
  rfl

/-- `jointMeasure ℓ I θ` is a probability measure. -/
scoped instance instIsProbabilityMeasureJointMeasure (ℓ : (i : D) → Θ → PMF (O i))
    (I : Finset D) (θ : Θ) : IsProbabilityMeasure (jointMeasure ℓ I θ) := by
  rw [jointMeasure_def]
  infer_instance

/-- On a finite source set `I`, the measure of a singleton `{o}` under `jointMeasure ℓ I θ` equals
`ENNReal.ofReal (jointLikelihood ℓ I θ o)`. -/
theorem jointMeasure_singleton [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ) (o : ∀ i : I, O i) :
    jointMeasure ℓ I θ {o} = ENNReal.ofReal (jointLikelihood ℓ I θ o) := by
  rw [jointMeasure_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  have hfac : ∀ i : I, (ℓ i.1 θ).toMeasure {o i} = ENNReal.ofReal ((ℓ i.1 θ (o i)).toReal) :=
    fun i ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        ENNReal.ofReal_toReal ((ℓ i.1 θ).apply_ne_top _)]
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg), jointLikelihood_def]

/-- On a finite source set `I`, the real singleton mass `(jointMeasure ℓ I θ).real {o}` equals
`jointLikelihood ℓ I θ o`. -/
theorem jointMeasure_real_singleton [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ) (o : ∀ i : I, O i) :
    (jointMeasure ℓ I θ).real {o} = jointLikelihood ℓ I θ o := by
  rw [Measure.real, jointMeasure_singleton,
    ENNReal.toReal_ofReal (jointLikelihood_nonneg ℓ I θ o)]

/-- Under positive likelihoods, `jointMeasure ℓ I θ` assigns nonzero mass to every singleton. -/
theorem jointMeasure_singleton_ne_zero [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (I : Finset D) (θ : Θ) (o : ∀ i : I, O i) :
    jointMeasure ℓ I θ {o} ≠ 0 := by
  rw [jointMeasure_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact jointLikelihood_pos hℓ I θ o

/-- Extended-real Kullback–Leibler divergence
$D_{\mathrm{KL}}(\ell_{\mathcal{I}}(\cdot \mid \theta_1) \Vert
\ell_{\mathcal{I}}(\cdot \mid \theta_2))$
between the joint observation distributions of two hypotheses over source subset `I`. -/
noncomputable def klDivHyp (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ₁ θ₂ : Θ) : ℝ≥0∞ :=
  InformationTheory.klDiv (jointMeasure ℓ I θ₁) (jointMeasure ℓ I θ₂)

/-- Real-valued Kullback–Leibler divergence between the joint observation distributions of `θ₁`
and `θ₂` over source subset `I`. -/
noncomputable def klDivReal (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ₁ θ₂ : Θ) : ℝ :=
  (klDivHyp ℓ I θ₁ θ₂).toReal

/-- Definitional formula for `klDivHyp`. -/
theorem klDivHyp_def (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ₁ θ₂ : Θ) :
    klDivHyp ℓ I θ₁ θ₂ =
      InformationTheory.klDiv (jointMeasure ℓ I θ₁) (jointMeasure ℓ I θ₂) :=
  rfl

/-- Definitional formula for `klDivReal`. -/
theorem klDivReal_def (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ₁ θ₂ : Θ) :
    klDivReal ℓ I θ₁ θ₂ = (klDivHyp ℓ I θ₁ θ₂).toReal :=
  rfl

/-- `klDivReal` is always nonnegative. -/
theorem klDivReal_nonneg (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ₁ θ₂ : Θ) :
    0 ≤ klDivReal ℓ I θ₁ θ₂ :=
  ENNReal.toReal_nonneg

/-- The KL divergence of a hypothesis joint distribution with itself vanishes. -/
@[simp]
theorem klDivHyp_self (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ) :
    klDivHyp ℓ I θ θ = 0 := by
  simp [klDivHyp_def]

/-- The real KL divergence of a hypothesis joint distribution with itself vanishes. -/
@[simp]
theorem klDivReal_self (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ : Θ) :
    klDivReal ℓ I θ θ = 0 := by
  simp [klDivReal_def]

/-- Under positive source likelihoods and finite observation spaces, `klDivHyp ℓ I θ₁ θ₂` equals
the `ENNReal.ofReal` of the finite log-likelihood ratio sum. -/
theorem klDivHyp_eq_ofReal_sum_log [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (I : Finset D) (θ₁ θ₂ : Θ) :
    let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
    klDivHyp ℓ I θ₁ θ₂ = ENNReal.ofReal (∑ o : (∀ i : I, O i),
      jointLikelihood ℓ I θ₁ o *
        Real.log (jointLikelihood ℓ I θ₁ o / jointLikelihood ℓ I θ₂ o)) := by
  let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
  rw [klDivHyp_def,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton (jointMeasure_singleton_ne_zero hℓ I θ₂)]
  have huniv1 : (jointMeasure ℓ I θ₁).real Set.univ = 1 := by simp [Measure.real]
  have huniv2 : (jointMeasure ℓ I θ₂).real Set.univ = 1 := by simp [Measure.real]
  rw [huniv1, huniv2]
  simp_rw [jointMeasure_real_singleton]
  ring_nf

/-- Under positive source likelihoods and finite observation spaces, `klDivHyp ℓ I θ₁ θ₂` is
finite. -/
theorem klDivHyp_ne_top [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (I : Finset D) (θ₁ θ₂ : Θ) :
    klDivHyp ℓ I θ₁ θ₂ ≠ ⊤ := by
  rw [klDivHyp_eq_ofReal_sum_log hℓ]
  exact ENNReal.ofReal_ne_top

/-- Under positive source likelihoods and finite observation spaces, `klDivReal ℓ I θ₁ θ₂` equals
$\sum_{o \in \mathcal{O}_{\mathcal{I}}} \ell_{\mathcal{I}}(o \mid \theta_1)
\log \frac{\ell_{\mathcal{I}}(o \mid \theta_1)}{\ell_{\mathcal{I}}(o \mid \theta_2)}$. -/
theorem klDivReal_eq_sum_log [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (I : Finset D) (θ₁ θ₂ : Θ) :
    let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
    klDivReal ℓ I θ₁ θ₂ = ∑ o : (∀ i : I, O i),
      jointLikelihood ℓ I θ₁ o *
        Real.log (jointLikelihood ℓ I θ₁ o / jointLikelihood ℓ I θ₂ o) := by
  let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
  have hnonneg : 0 ≤ ∑ o : (∀ i : I, O i),
      jointLikelihood ℓ I θ₁ o *
        Real.log (jointLikelihood ℓ I θ₁ o / jointLikelihood ℓ I θ₂ o) := by
    have hpt : ∀ o : (∀ i : I, O i),
        jointLikelihood ℓ I θ₁ o - jointLikelihood ℓ I θ₂ o ≤
          jointLikelihood ℓ I θ₁ o *
            Real.log (jointLikelihood ℓ I θ₁ o / jointLikelihood ℓ I θ₂ o) := by
      intro o
      have hp₁ := jointLikelihood_pos hℓ I θ₁ o
      have hp₂ := jointLikelihood_pos hℓ I θ₂ o
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp₂ hp₁)
      rw [Real.log_div hp₂.ne' hp₁.ne'] at hlog
      have hlog' : 1 - jointLikelihood ℓ I θ₂ o / jointLikelihood ℓ I θ₁ o ≤
          Real.log (jointLikelihood ℓ I θ₁ o / jointLikelihood ℓ I θ₂ o) := by
        rw [Real.log_div hp₁.ne' hp₂.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog' hp₁.le
      have hleft : jointLikelihood ℓ I θ₁ o *
          (1 - jointLikelihood ℓ I θ₂ o / jointLikelihood ℓ I θ₁ o) =
          jointLikelihood ℓ I θ₁ o - jointLikelihood ℓ I θ₂ o := by
        field_simp [hp₁.ne']
      linarith
    have hsum := Finset.sum_le_sum fun o (_ : o ∈ (Finset.univ : Finset (∀ i : I, O i))) ↦ hpt o
    rw [Finset.sum_sub_distrib, sum_jointLikelihood_eq_one, sum_jointLikelihood_eq_one,
      sub_self] at hsum
    exact hsum
  rw [klDivReal_def, klDivHyp_eq_ofReal_sum_log hℓ, ENNReal.toReal_ofReal hnonneg]

/-- `klDivHyp ℓ I θ₁ θ₂ = 0` iff `θ₁` and `θ₂` induce identical joint likelihoods on `I`. -/
theorem klDivHyp_eq_zero_iff [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (θ₁ θ₂ : Θ) :
    klDivHyp ℓ I θ₁ θ₂ = 0 ↔
      ∀ o : (∀ i : I, O i), jointLikelihood ℓ I θ₁ o = jointLikelihood ℓ I θ₂ o := by
  rw [klDivHyp_def, InformationTheory.klDiv_eq_zero_iff]
  constructor
  · intro h o
    have hs := congrArg (fun μ ↦ μ.real {o}) h
    simpa only [jointMeasure_real_singleton] using hs
  · intro h
    refine Measure.ext_of_singleton fun o ↦ ?_
    rw [jointMeasure_singleton, jointMeasure_singleton, h o]

/-- `klDivReal ℓ I θ₁ θ₂ = 0` iff `θ₁` and `θ₂` induce identical joint likelihoods on `I`. -/
theorem klDivReal_eq_zero_iff [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (I : Finset D) (θ₁ θ₂ : Θ) :
    klDivReal ℓ I θ₁ θ₂ = 0 ↔
      ∀ o : (∀ i : I, O i), jointLikelihood ℓ I θ₁ o = jointLikelihood ℓ I θ₂ o := by
  rw [klDivReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (klDivHyp_ne_top hℓ I θ₁ θ₂),
    klDivHyp_eq_zero_iff]

end JointMeasureAndKL

section ObsEquivSet

variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Observationally equivalent set
$F_\theta(\mathcal{I}) = \{\theta_i \in \Theta \mid
D_{\mathrm{KL}}(\ell_{\mathcal{I}}(\cdot \mid \theta_i) \Vert
\ell_{\mathcal{I}}(\cdot \mid \theta)) = 0\}$
of hypotheses indistinguishable from `θ` using the information sources in `I`. -/
noncomputable def obsEquivSet (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) (I : Finset D) : Finset Θ :=
  by classical exact Finset.univ.filter fun θ' ↦ klDivHyp ℓ I θ' θ = 0

/-- Membership characterization of `obsEquivSet`. -/
@[simp, grind =]
theorem mem_obsEquivSet_iff (ℓ : (i : D) → Θ → PMF (O i)) (θ θ' : Θ) (I : Finset D) :
    θ' ∈ obsEquivSet ℓ θ I ↔ klDivHyp ℓ I θ' θ = 0 := by
  classical
  simp [obsEquivSet]

/-- Every hypothesis belongs to its own observationally equivalent set:
`θ ∈ obsEquivSet ℓ θ I`. -/
theorem self_mem_obsEquivSet (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) (I : Finset D) :
    θ ∈ obsEquivSet ℓ θ I := by
  simp

/-- The observationally equivalent set `obsEquivSet ℓ θ I` is always nonempty. -/
theorem obsEquivSet_nonempty (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) (I : Finset D) :
    (obsEquivSet ℓ θ I).Nonempty :=
  ⟨θ, self_mem_obsEquivSet ℓ θ I⟩

/-- Equivalence of `obsEquivSet` with pointwise equality of joint likelihoods across all joint
observations `o : ∀ i : I, O i`. -/
theorem mem_obsEquivSet_iff_forall_likelihood_eq [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] (ℓ : (i : D) → Θ → PMF (O i))
    (θ θ' : Θ) (I : Finset D) :
    θ' ∈ obsEquivSet ℓ θ I ↔
      ∀ o : (∀ i : I, O i), jointLikelihood ℓ I θ' o = jointLikelihood ℓ I θ o := by
  rw [mem_obsEquivSet_iff, klDivHyp_eq_zero_iff]

/-- Symmetry of observational equivalence:
`θ' ∈ obsEquivSet ℓ θ I ↔ θ ∈ obsEquivSet ℓ θ' I`. -/
theorem obsEquivSet_symm [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (θ θ' : Θ) (I : Finset D) :
    θ' ∈ obsEquivSet ℓ θ I ↔ θ ∈ obsEquivSet ℓ θ' I := by
  rw [mem_obsEquivSet_iff_forall_likelihood_eq, mem_obsEquivSet_iff_forall_likelihood_eq]
  exact forall_congr' fun _ ↦ eq_comm

/-- For any hypothesis `θ' ∉ obsEquivSet ℓ θ I`, the KL divergence `klDivReal ℓ I θ θ'` is
strictly positive. -/
theorem klDivReal_pos_of_not_mem_obsEquivSet [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {θ θ' : Θ} {I : Finset D}
    (hnot : θ' ∉ obsEquivSet ℓ θ I) :
    0 < klDivReal ℓ I θ θ' := by
  refine lt_of_le_of_ne (klDivReal_nonneg ℓ I θ θ') (Ne.symm fun h0 ↦ hnot ?_)
  rw [obsEquivSet_symm, mem_obsEquivSet_iff_forall_likelihood_eq]
  exact (klDivReal_eq_zero_iff hℓ I θ θ').mp h0

/-- When no information sources are selected (`I = ∅`), all hypotheses are observationally
equivalent: `obsEquivSet ℓ θ ∅ = Finset.univ`. -/
@[simp]
theorem obsEquivSet_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) :
    obsEquivSet ℓ θ ∅ = Finset.univ := by
  ext θ'
  rw [mem_obsEquivSet_iff_forall_likelihood_eq]
  simp

omit [Fintype Θ] [∀ i, MeasurableSpace (O i)] in
private lemma single_source_likelihood_eq_of_forall [∀ i, Finite (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {I : Finset D} {θ θ' : Θ}
    (heq : ∀ o : (∀ j : I, O j), jointLikelihood ℓ I θ' o = jointLikelihood ℓ I θ o)
    (i : I) (x : O i.1) :
    (ℓ i.1 θ' x).toReal = (ℓ i.1 θ x).toReal := by
  classical
  let _ : Fintype (O i.1) := Fintype.ofFinite (O i.1)
  let base : ∀ j : I, O j.1 := fun j ↦ Classical.choose (ℓ j.1 θ).support_nonempty
  have hratio : ∀ y : O i.1,
      (ℓ i.1 θ' y).toReal / (ℓ i.1 θ' (base i)).toReal =
        (ℓ i.1 θ y).toReal / (ℓ i.1 θ (base i)).toReal := by
    intro y
    have hupd := heq (Function.update base i y)
    have hprod_upd : ∀ ψ : Θ, jointLikelihood ℓ I ψ (Function.update base i y) *
        (ℓ i.1 ψ (base i)).toReal =
        jointLikelihood ℓ I ψ base * (ℓ i.1 ψ y).toReal := by
      intro ψ
      simp only [jointLikelihood_def]
      rw [← Finset.mul_prod_erase Finset.univ
          (fun j : I ↦ (ℓ j.1 ψ (Function.update base i y j)).toReal) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j : I ↦ (ℓ j.1 ψ (base j)).toReal) (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hrest :
          ∏ j ∈ Finset.univ.erase i, (ℓ j.1 ψ (Function.update base i y j)).toReal =
            ∏ j ∈ Finset.univ.erase i, (ℓ j.1 ψ (base j)).toReal := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]
      ring
    have h1 := hprod_upd θ'
    have h2 := hprod_upd θ
    have hbase_i' : (ℓ i.1 θ' (base i)).toReal ≠ 0 := (hℓ i.1 θ' (base i)).ne'
    have hbase_i : (ℓ i.1 θ (base i)).toReal ≠ 0 := (hℓ i.1 θ (base i)).ne'
    have hju : jointLikelihood ℓ I θ (Function.update base i y) ≠ 0 :=
      (jointLikelihood_pos hℓ I θ _).ne'
    have hmul_ju :
        jointLikelihood ℓ I θ (Function.update base i y) *
            ((ℓ i.1 θ' y).toReal * (ℓ i.1 θ (base i)).toReal) =
          jointLikelihood ℓ I θ (Function.update base i y) *
            ((ℓ i.1 θ y).toReal * (ℓ i.1 θ' (base i)).toReal) := by
      rw [hupd, heq base] at h1
      calc
        jointLikelihood ℓ I θ (Function.update base i y) *
            ((ℓ i.1 θ' y).toReal * (ℓ i.1 θ (base i)).toReal)
            = (jointLikelihood ℓ I θ (Function.update base i y) * (ℓ i.1 θ (base i)).toReal) *
                (ℓ i.1 θ' y).toReal := by ring
        _ = (jointLikelihood ℓ I θ base * (ℓ i.1 θ y).toReal) * (ℓ i.1 θ' y).toReal := by
              rw [h2]
        _ = (jointLikelihood ℓ I θ base * (ℓ i.1 θ' y).toReal) * (ℓ i.1 θ y).toReal := by ring
        _ = (jointLikelihood ℓ I θ (Function.update base i y) *
                (ℓ i.1 θ' (base i)).toReal) * (ℓ i.1 θ y).toReal := by rw [← h1]
        _ = jointLikelihood ℓ I θ (Function.update base i y) *
              ((ℓ i.1 θ y).toReal * (ℓ i.1 θ' (base i)).toReal) := by ring
    exact (div_eq_div_iff hbase_i' hbase_i).mpr (mul_left_cancel₀ hju hmul_ju)
  have hsum : (∑ y : O i.1, (ℓ i.1 θ' y).toReal) / (ℓ i.1 θ' (base i)).toReal =
      (∑ y : O i.1, (ℓ i.1 θ y).toReal) / (ℓ i.1 θ (base i)).toReal := by
    simp_rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ ↦ hratio y
  rw [sum_pmf_toReal_eq_one, sum_pmf_toReal_eq_one, one_div, one_div, inv_inj] at hsum
  have hx := hratio x
  rw [hsum] at hx
  exact (div_left_inj₀ (hℓ i.1 θ (base i)).ne').mp hx

/-- Singleton-intersection decomposition of the observationally equivalent set:
$\theta' \in F_\theta(\mathcal{I}) \iff \forall i \in \mathcal{I},\;
\theta' \in F_\theta(\{i\})$. -/
theorem obsEquivSet_eq_biInter [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (θ : Θ) (I : Finset D) :
    ∀ θ' : Θ, θ' ∈ obsEquivSet ℓ θ I ↔ ∀ i ∈ I, θ' ∈ obsEquivSet ℓ θ {i} := by
  intro θ'
  rw [mem_obsEquivSet_iff_forall_likelihood_eq]
  simp_rw [mem_obsEquivSet_iff_forall_likelihood_eq]
  constructor
  · intro h i hi o
    have hsingle :=
      single_source_likelihood_eq_of_forall hℓ h ⟨i, hi⟩ (o ⟨i, Finset.mem_singleton_self i⟩)
    rw [jointLikelihood_def, jointLikelihood_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : j = ⟨i, Finset.mem_singleton_self i⟩ :=
      Subtype.ext (Finset.mem_singleton.mp j.2)
    subst hj
    exact hsingle
  · intro h o
    rw [jointLikelihood_def, jointLikelihood_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    let o_single : ∀ k : ({j.1} : Finset D), O k.1 := fun k ↦
      (Finset.mem_singleton.mp k.2).symm ▸ o j
    have hs := h j.1 j.2 o_single
    rw [jointLikelihood_def, jointLikelihood_def] at hs
    have hprod : ∀ ψ : Θ,
        (∏ k : ({j.1} : Finset D), (ℓ k.1 ψ (o_single k)).toReal) =
          (ℓ j.1 ψ (o j)).toReal := by
      intro ψ
      let j₀ : ({j.1} : Finset D) := ⟨j.1, Finset.mem_singleton_self j.1⟩
      have huniv : (Finset.univ : Finset ({j.1} : Finset D)) = {j₀} := by
        ext k
        simp [j₀, Subtype.ext_iff, Finset.mem_singleton.mp k.2]
      rw [huniv, Finset.prod_singleton]
    rwa [hprod θ', hprod θ] at hs

/-- Observationally equivalent sets are antitone in the selected source subset:
`I ⊆ J → obsEquivSet ℓ θ J ⊆ obsEquivSet ℓ θ I`. -/
theorem obsEquivSet_anti [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (θ : Θ) {I J : Finset D} (hIJ : I ⊆ J) :
    obsEquivSet ℓ θ J ⊆ obsEquivSet ℓ θ I := by
  intro θ' hθ'
  rw [obsEquivSet_eq_biInter hℓ] at hθ' ⊢
  exact fun i hi ↦ hθ' i (hIJ hi)

/-- Union-intersection identity for observationally equivalent sets:
`obsEquivSet ℓ θ (I ∪ J) = obsEquivSet ℓ θ I ∩ obsEquivSet ℓ θ J`. -/
theorem obsEquivSet_union [DecidableEq Θ] [DecidableEq D] [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (θ : Θ) (I J : Finset D) :
    obsEquivSet ℓ θ (I ∪ J) = obsEquivSet ℓ θ I ∩ obsEquivSet ℓ θ J := by
  ext θ'
  rw [Finset.mem_inter, obsEquivSet_eq_biInter hℓ, obsEquivSet_eq_biInter hℓ,
    obsEquivSet_eq_biInter hℓ]
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (Finset.mem_union_left J hi),
      fun i hi ↦ h i (Finset.mem_union_right I hi)⟩
  · rintro ⟨hI, hJ⟩ i hi
    rcases Finset.mem_union.mp hi with hiI | hiJ
    · exact hI i hiI
    · exact hJ i hiJ

/-- Insertion-intersection identity for observationally equivalent sets:
`obsEquivSet ℓ θ (insert i I) = obsEquivSet ℓ θ {i} ∩ obsEquivSet ℓ θ I`. -/
theorem obsEquivSet_insert [DecidableEq Θ] [DecidableEq D] [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (θ : Θ) (i : D) (I : Finset D) :
    obsEquivSet ℓ θ (insert i I) = obsEquivSet ℓ θ {i} ∩ obsEquivSet ℓ θ I := by
  rw [← Finset.singleton_union, obsEquivSet_union hℓ]

/-- Explicit `Finset.inf` formulation of observational equivalence intersection:
$F_\theta(\mathcal{I}) = \bigcap_{i \in \mathcal{I}} F_\theta(\{i\})$ (with $F_\theta(\emptyset) =
\Theta$). -/
theorem obsEquivSet_eq_inf [DecidableEq Θ] [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (θ : Θ) (I : Finset D) :
    obsEquivSet ℓ θ I = I.inf fun i ↦ obsEquivSet ℓ θ {i} := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I' _ ih =>
    rw [Finset.inf_insert, ← ih]
    exact obsEquivSet_insert hℓ θ i I'

omit [Fintype Θ] [∀ i, MeasurableSpace (O i)] in
/-- Existence of a finite positive single-source log-likelihood ratio bound $L \in (0, \infty)$:
on finite `Θ`, `D`, and `O i`, there exists `0 < L` bounding
`|Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)|` uniformly over all `i`, `θ₁`, `θ₂`,
and `x`. -/
theorem exists_pos_logLikelihoodRatio_bound [Finite Θ] [Finite D] [∀ i, Finite (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (i : D) (θ₁ θ₂ : Θ) (x : O i),
        |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L := by
  classical
  let _ : Fintype Θ := Fintype.ofFinite Θ
  let _ : Fintype D := Fintype.ofFinite D
  let _ : ∀ i, Fintype (O i) := fun i ↦ Fintype.ofFinite (O i)
  let idx := Sigma fun i : D ↦ O i × Θ × Θ
  let val : idx → ℝ := fun s ↦
    |Real.log ((ℓ s.1 s.2.2.1 s.2.1).toReal / (ℓ s.1 s.2.2.2 s.2.1).toReal)|
  refine ⟨1 + ∑ s : idx, val s, ?_, fun i θ₁ θ₂ x ↦ ?_⟩
  · have hsum : 0 ≤ ∑ s : idx, val s := Finset.sum_nonneg fun s _ ↦ abs_nonneg _
    linarith
  · have hle : val ⟨i, (x, θ₁, θ₂)⟩ ≤ ∑ s : idx, val s :=
      Finset.single_le_sum (fun s _ ↦ abs_nonneg _) (Finset.mem_univ _)
    change |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ ∑ s : idx, val s at hle
    linarith

end ObsEquivSet

section SampleSpace

variable {Θ D : Type*} {O : D → Type*}

/-- Infinite-horizon observation sample space
$\Omega = \prod_{t=0}^{\infty} \prod_{i \in \mathcal{D}} O_i$. -/
abbrev obsSampleSpace (D : Type*) (O : D → Type*) : Type _ :=
  ℕ → ∀ i : D, O i

/-- Coordinate projection extracting the joint observation of subset `I` at time step `k : ℕ`. -/
def projObs (I : Finset D) (k : ℕ) (ω : obsSampleSpace D O) : ∀ i : I, O i :=
  fun i ↦ ω k i.1

/-- Definitional formula for `projObs`. -/
theorem projObs_def (I : Finset D) (k : ℕ) (ω : obsSampleSpace D O) :
    projObs I k ω = fun i : I ↦ ω k i.1 :=
  rfl

variable [∀ i, MeasurableSpace (O i)]

/-- `projObs I k` is measurable. -/
@[fun_prop]
theorem measurable_projObs (I : Finset D) (k : ℕ) :
    Measurable (projObs (D := D) (O := O) I k) := by
  unfold projObs
  fun_prop

variable [Fintype D]

/-- Single-step joint product measure over all sources in `D` under hypothesis `θ`. -/
noncomputable def stepMeasure (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) :
    Measure (∀ i : D, O i) :=
  Measure.pi fun i : D ↦ (ℓ i θ).toMeasure

/-- Definitional formula for `stepMeasure`. -/
theorem stepMeasure_def (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) :
    stepMeasure ℓ θ = Measure.pi fun i : D ↦ (ℓ i θ).toMeasure :=
  rfl

/-- `stepMeasure ℓ θ` is a probability measure. -/
scoped instance instIsProbabilityMeasureStepMeasure (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) :
    IsProbabilityMeasure (stepMeasure ℓ θ) := by
  rw [stepMeasure_def]
  infer_instance

/-- Infinite-horizon i.i.d. product probability measure
$\mathbb{P}^{\theta} = \prod_{t=0}^{\infty} \ell(\cdot \mid \theta)$ on `obsSampleSpace D O`. -/
noncomputable def obsMeasure (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) :
    Measure (obsSampleSpace D O) :=
  Measure.infinitePi fun _ : ℕ ↦ stepMeasure ℓ θ

/-- Definitional formula for `obsMeasure`. -/
theorem obsMeasure_def (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) :
    obsMeasure ℓ θ = Measure.infinitePi fun _ : ℕ ↦ stepMeasure ℓ θ :=
  rfl

/-- `obsMeasure ℓ θ` is a probability measure. -/
scoped instance instIsProbabilityMeasureObsMeasure (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) :
    IsProbabilityMeasure (obsMeasure ℓ θ) := by
  rw [obsMeasure_def]
  infer_instance

/-- Under `obsMeasure ℓ θ`, the observation processes `(projObs I k)_{k : ℕ}` are mutually
independent. -/
theorem iIndepFun_projObs (ℓ : (i : D) → Θ → PMF (O i)) (θ : Θ) (I : Finset D) :
    ProbabilityTheory.iIndepFun (projObs (D := D) (O := O) I) (obsMeasure ℓ θ) := by
  rw [obsMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (X := fun _ (x : ∀ i : D, O i) (j : I) ↦ x j.1)
    (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Pushing `obsMeasure ℓ θ` forward along `projObs I k` yields `jointMeasure ℓ I θ`. -/
theorem map_projObs_eq_jointMeasure (ℓ : (i : D) → Θ → PMF (O i))
    (θ : Θ) (I : Finset D) (k : ℕ) :
    (obsMeasure ℓ θ).map (projObs (D := D) (O := O) I k) = jointMeasure ℓ I θ := by
  classical
  let restr : (∀ i : D, O i) → (∀ i : I, O i) := fun x i ↦ x i.1
  have hcomp : projObs (D := D) (O := O) I k = restr ∘ (fun ω : obsSampleSpace D O ↦ ω k) := rfl
  have hrestr : Measurable restr := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  rw [hcomp, ← Measure.map_map hrestr (measurable_pi_apply k), obsMeasure_def,
    Measure.infinitePi_map_eval, stepMeasure_def, jointMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hrestr (.univ_pi hs)]
  let t : (i : D) → Set (O i) := fun i ↦ if hi : i ∈ I then s ⟨i, hi⟩ else Set.univ
  have hpre : restr ⁻¹' (Set.univ.pi s) = (Set.univ : Set D).pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Subtype.forall,
      restr, t]
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · exact Set.mem_univ _
    · intro h i hi
      have hxi := h i
      simp only [hi, ↓reduceDIte] at hxi
      exact hxi
  rw [hpre, Measure.pi_pi]
  have hsub : ∏ i : D, (ℓ i θ).toMeasure (t i) =
      ∏ i ∈ I, (ℓ i θ).toMeasure (t i) := by
    refine (Finset.prod_subset (Finset.subset_univ I) fun i _ hi ↦ ?_).symm
    simp [t, hi, measure_univ]
  rw [hsub, ← Finset.prod_coe_sort I (fun i ↦ (ℓ i θ).toMeasure (t i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [t, i.2]

/-- Under `obsMeasure ℓ θ`, all time steps `k : ℕ` have the same distribution as step `0`. -/
theorem identDistrib_projObs (ℓ : (i : D) → Θ → PMF (O i))
    (θ : Θ) (I : Finset D) (k : ℕ) :
    ProbabilityTheory.IdentDistrib (projObs (D := D) (O := O) I k)
      (projObs (D := D) (O := O) I 0) (obsMeasure ℓ θ) (obsMeasure ℓ θ) where
  aemeasurable_fst := (measurable_projObs I k).aemeasurable
  aemeasurable_snd := (measurable_projObs I 0).aemeasurable
  map_eq := by rw [map_projObs_eq_jointMeasure, map_projObs_eq_jointMeasure]

/-- On a finite source set `I`, the expectation of `φ ∘ projObs I k` under `obsMeasure ℓ θ`
equals the finite expectation sum
$\sum_{o \in \mathcal{O}_{\mathcal{I}}} \ell_{\mathcal{I}}(o \mid \theta) \varphi(o)$. -/
theorem integral_comp_projObs_eq_sum [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] (ℓ : (i : D) → Θ → PMF (O i))
    (θ : Θ) (I : Finset D) (k : ℕ) (φ : (∀ i : I, O i) → ℝ) :
    let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
    ∫ ω, φ (projObs (D := D) (O := O) I k ω) ∂(obsMeasure ℓ θ) =
      ∑ o : (∀ i : I, O i), jointLikelihood ℓ I θ o * φ o := by
  let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
  have haesm : AEStronglyMeasurable φ ((obsMeasure ℓ θ).map (projObs I k)) :=
    (Measurable.of_discrete (f := φ)).aestronglyMeasurable
  rw [← integral_map (measurable_projObs I k).aemeasurable haesm,
    map_projObs_eq_jointMeasure, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [smul_eq_mul, jointMeasure_real_singleton]

end SampleSpace

end Papers.arxiv_2405_10930
