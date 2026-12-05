module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Rayanne A. Luke, Anthony
   J. Kearsley, "Prevalence estimation methods for time-dependent antibody kinetics of infected
   and vaccinated individuals: a graph-theoretic approach", arXiv:2404.09059 (v1),
   https://arxiv.org/abs/2404.09059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09059.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Optimal Time-Dependent Classification Domains

Formalization of Appendix C (`sec:classif`, lines 913--969) of `arXiv:2404.09059v1`:
class-conditional set measures $\mu_N, \mu_{\mathcal{I}'}, \mu_{\mathcal{V}'}$, valid 3-class
classification partitions up to measure-zero overlaps, single-step and cumulative
prevalence-weighted misclassification loss $\mathscr{L}$ and $\mathscr{L}_\tau$, pointwise
bayes-optimal decision domains $(D_N^\star(T), D_{\mathcal{I}'}^\star(T),
D_{\mathcal{V}'}^\star(T))$, and optimality theorems under the zero-boundary-tie condition.

## Main declarations

- `Papers.«arxiv-2404.09059».classMeasure`: class-conditional probability measure
  $\mu_J(X) = \int_X p_J(\mathbf{r}) \, d\mu(\mathbf{r})$.
- `Papers.«arxiv-2404.09059».IsValidClassifPartition`: measurability, full class-conditional
  coverage ($\mu_J(\cup_D) = 1$), and zero overlap ($\mu_J(D_L \cap D_K) = 0$ for $L \neq K$).
- `Papers.«arxiv-2404.09059».classifLoss`, `Papers.«arxiv-2404.09059».cumClassifLoss`:
  single-step and cumulative prevalence-weighted misclassification rates.
- `Papers.«arxiv-2404.09059».optNaiveDomain`,
  `Papers.«arxiv-2404.09059».optInfectedDomain`,
  `Papers.«arxiv-2404.09059».optVaccinatedDomain`,
  `Papers.«arxiv-2404.09059».classifTieSet`: pointwise maximum weighted-density decision domains
  and the tie set where no single class strictly dominates.
- `Papers.«arxiv-2404.09059».isValidClassifPartition_opt`,
  `Papers.«arxiv-2404.09059».classifLoss_opt_le`,
  `Papers.«arxiv-2404.09059».cumClassifLoss_opt_le`: validity and global optimality of the
  pointwise Bayes-optimal domains at a single step and summed over $T \in \{0, \dots, \tau\}$.

## Source correspondence

- `main.tex`, Appendix C (`sec:classif`, Eqs. `eq:rule1`--`eq:rule2`,
  `eq:opt_pw`, `eq:loss`, and surrounding display equations on lines 928--968).
-/

public section

namespace Papers.arxiv_2404_09059

open MeasureTheory Finset Set

/-! ### Class-conditional measures and valid classification partitions -/

/-- Class-conditional probability measure $\mu_J(X) = \int_X p_J(\mathbf{r}) \, d\mu(\mathbf{r})$
of a measurable subset $X \subseteq \Omega$ with respect to density $p_J$. -/
noncomputable def classMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → ℝ) (X : Set Ω) : ℝ :=
  ∫ r in X, p r ∂μ

theorem classMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → ℝ) (X : Set Ω) :
    classMeasure μ p X = ∫ r in X, p r ∂μ := by
  unfold classMeasure; rfl

@[simp]
theorem classMeasure_empty {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    classMeasure μ p ∅ = 0 := by
  rw [classMeasure_def, setIntegral_empty]

theorem classMeasure_univ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    classMeasure μ p Set.univ = ∫ r, p r ∂μ := by
  rw [classMeasure_def, setIntegral_univ]

theorem classMeasure_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → ℝ} {X : Set Ω} (hX : MeasurableSet X) (hp : Integrable p μ) :
    classMeasure μ p Xᶜ = (∫ r, p r ∂μ) - classMeasure μ p X := by
  rw [classMeasure_def, classMeasure_def, setIntegral_compl hX hp]

theorem classMeasure_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : Ω → ℝ} (hp : ∀ r, 0 ≤ p r) (X : Set Ω) :
    0 ≤ classMeasure μ p X := by
  rw [classMeasure_def]
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hp)

private lemma setIntegral_union_add_inter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ r in A ∪ B, f r ∂μ) + (∫ r in A ∩ B, f r ∂μ) =
      (∫ r in A, f r ∂μ) + (∫ r in B, f r ∂μ) := by
  have hunion : A ∪ B = A ∪ (B \ A) := Set.union_sdiff_self.symm
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hsdiff : MeasurableSet (B \ A) := hB.diff hA
  have hinter : B ∩ A = A ∩ B := Set.inter_comm B A
  rw [hunion, setIntegral_union hdisj hsdiff hf.integrableOn hf.integrableOn,
    ← hinter, add_assoc, add_comm (∫ r in B \ A, f r ∂μ),
    integral_inter_add_sdiff hA hf.integrableOn]

private lemma setIntegral_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hf_nonneg : ∀ r, 0 ≤ f r)
    {S : Set Ω} (hS : MeasurableSet S) :
    ∫ r in S, f r ∂μ ≤ ∫ r, f r ∂μ := by
  rw [← integral_indicator hS]
  refine integral_mono (hf.indicator hS) hf fun r ↦ ?_
  by_cases hr : r ∈ S <;> simp [hr, hf_nonneg r]

/-- Validity predicate for a 3-class classification partition $(D_N, D_{\mathcal{I}'},
D_{\mathcal{V}'})$ at a single time step (Eqs. `eq:rule1`--`eq:rule2` of `arXiv:2404.09059v1`):
measurability of each domain, unit class-conditional mass on $D_N \cup D_{\mathcal{I}'} \cup
D_{\mathcal{V}'}$ for every class density, and zero class-conditional mass on all pairwise
intersections. -/
structure IsValidClassifPartition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (pN pI pV : Ω → ℝ) (D_N D_I D_V : Set Ω) : Prop where
  measurable_N : MeasurableSet D_N
  measurable_I : MeasurableSet D_I
  measurable_V : MeasurableSet D_V
  union_N : classMeasure μ pN (D_N ∪ D_I ∪ D_V) = 1
  union_I : classMeasure μ pI (D_N ∪ D_I ∪ D_V) = 1
  union_V : classMeasure μ pV (D_N ∪ D_I ∪ D_V) = 1
  inter_NI_N : classMeasure μ pN (D_N ∩ D_I) = 0
  inter_NV_N : classMeasure μ pN (D_N ∩ D_V) = 0
  inter_IV_N : classMeasure μ pN (D_I ∩ D_V) = 0
  inter_NI_I : classMeasure μ pI (D_N ∩ D_I) = 0
  inter_NV_I : classMeasure μ pI (D_N ∩ D_V) = 0
  inter_IV_I : classMeasure μ pI (D_I ∩ D_V) = 0
  inter_NI_V : classMeasure μ pV (D_N ∩ D_I) = 0
  inter_NV_V : classMeasure μ pV (D_N ∩ D_V) = 0
  inter_IV_V : classMeasure μ pV (D_I ∩ D_V) = 0

/-- Every exact measurable 3-partition of $\Omega$ is a valid classification partition with
respect to any three normalized densities. -/
theorem MeasurablePartition3.isValidClassifPartition {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D_N D_I D_V : Set Ω} (hp : MeasurablePartition3 Ω D_N D_I D_V)
    {pN pI pV : Ω → ℝ}
    (hpN1 : ∫ r, pN r ∂μ = 1) (hpI1 : ∫ r, pI r ∂μ = 1) (hpV1 : ∫ r, pV r ∂μ = 1) :
    IsValidClassifPartition μ pN pI pV D_N D_I D_V where
  measurable_N := hp.measurable_D₁
  measurable_I := hp.measurable_D₂
  measurable_V := hp.measurable_D₃
  union_N := by rw [hp.union_eq, classMeasure_univ, hpN1]
  union_I := by rw [hp.union_eq, classMeasure_univ, hpI1]
  union_V := by rw [hp.union_eq, classMeasure_univ, hpV1]
  inter_NI_N := by rw [hp.disjoint_12.inter_eq, classMeasure_empty]
  inter_NV_N := by rw [hp.disjoint_13.inter_eq, classMeasure_empty]
  inter_IV_N := by rw [hp.disjoint_23.inter_eq, classMeasure_empty]
  inter_NI_I := by rw [hp.disjoint_12.inter_eq, classMeasure_empty]
  inter_NV_I := by rw [hp.disjoint_13.inter_eq, classMeasure_empty]
  inter_IV_I := by rw [hp.disjoint_23.inter_eq, classMeasure_empty]
  inter_NI_V := by rw [hp.disjoint_12.inter_eq, classMeasure_empty]
  inter_NV_V := by rw [hp.disjoint_13.inter_eq, classMeasure_empty]
  inter_IV_V := by rw [hp.disjoint_23.inter_eq, classMeasure_empty]

/-! ### Prevalence-weighted misclassification loss -/

/-- Single-step prevalence-weighted misclassification rate $\mathscr{L}(D_N, D_{\mathcal{I}'},
D_{\mathcal{V}'}) = q_N \mu_N(D_N^c) + q_{\mathcal{I}'} \mu_{\mathcal{I}'}(D_{\mathcal{I}'}^c) +
q_{\mathcal{V}'} \mu_{\mathcal{V}'}(D_{\mathcal{V}'}^c)$ (Appendix C of `arXiv:2404.09059v1`). -/
noncomputable def classifLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) (D_N D_I D_V : Set Ω) : ℝ :=
  qN * classMeasure μ pN D_Nᶜ + qI * classMeasure μ pI D_Iᶜ + qV * classMeasure μ pV D_Vᶜ

theorem classifLoss_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) (D_N D_I D_V : Set Ω) :
    classifLoss μ qN qI qV pN pI pV D_N D_I D_V =
      qN * classMeasure μ pN D_Nᶜ + qI * classMeasure μ pI D_Iᶜ + qV * classMeasure μ pV D_Vᶜ := by
  unfold classifLoss; rfl

theorem classifLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {qN qI qV : ℝ} (hqN : 0 ≤ qN) (hqI : 0 ≤ qI) (hqV : 0 ≤ qV)
    {pN pI pV : Ω → ℝ}
    (hpN : ∀ r, 0 ≤ pN r) (hpI : ∀ r, 0 ≤ pI r) (hpV : ∀ r, 0 ≤ pV r)
    (D_N D_I D_V : Set Ω) :
    0 ≤ classifLoss μ qN qI qV pN pI pV D_N D_I D_V := by
  rw [classifLoss_def]
  have h1 : 0 ≤ qN * classMeasure μ pN D_Nᶜ := mul_nonneg hqN (classMeasure_nonneg μ hpN _)
  have h2 : 0 ≤ qI * classMeasure μ pI D_Iᶜ := mul_nonneg hqI (classMeasure_nonneg μ hpI _)
  have h3 : 0 ≤ qV * classMeasure μ pV D_Vᶜ := mul_nonneg hqV (classMeasure_nonneg μ hpV _)
  linarith

/-- Expressing the misclassification rate as $(q_N + q_{\mathcal{I}'} + q_{\mathcal{V}'})$ minus
the total weighted correct-classification integral. -/
theorem classifLoss_eq_sub_correct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN_int : Integrable pN μ) (hpI_int : Integrable pI μ) (hpV_int : Integrable pV μ)
    (hpN_one : ∫ r, pN r ∂μ = 1) (hpI_one : ∫ r, pI r ∂μ = 1) (hpV_one : ∫ r, pV r ∂μ = 1)
    {D_N D_I D_V : Set Ω}
    (hDN : MeasurableSet D_N) (hDI : MeasurableSet D_I) (hDV : MeasurableSet D_V) :
    classifLoss μ qN qI qV pN pI pV D_N D_I D_V =
      (qN + qI + qV) -
        ((∫ r in D_N, qN * pN r ∂μ) + (∫ r in D_I, qI * pI r ∂μ) +
          (∫ r in D_V, qV * pV r ∂μ)) := by
  rw [classifLoss_def, classMeasure_compl hDN hpN_int, classMeasure_compl hDI hpI_int,
    classMeasure_compl hDV hpV_int, hpN_one, hpI_one, hpV_one,
    classMeasure_def, classMeasure_def, classMeasure_def,
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- Cumulative prevalence-weighted misclassification loss
$\mathscr{L}_\tau(\mathbf{D}_N, \mathbf{D}_{\mathcal{I}'}, \mathbf{D}_{\mathcal{V}'}) =
\sum_{T = 0}^\tau \mathscr{L}(D_N(T), D_{\mathcal{I}'}(T), D_{\mathcal{V}'}(T))$
(Eq. `eq:loss` of `arXiv:2404.09059v1`). -/
noncomputable def cumClassifLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (qN qI qV : ℕ → ℝ) (pN : Ω → ℝ) (pI pV : Ω → ℕ → ℝ)
    (D_N D_I D_V : ℕ → Set Ω) (τ : ℕ) : ℝ :=
  ∑ T ∈ Finset.range (τ + 1),
    classifLoss μ (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T)
      (D_N T) (D_I T) (D_V T)

theorem cumClassifLoss_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (qN qI qV : ℕ → ℝ) (pN : Ω → ℝ) (pI pV : Ω → ℕ → ℝ)
    (D_N D_I D_V : ℕ → Set Ω) (τ : ℕ) :
    cumClassifLoss μ qN qI qV pN pI pV D_N D_I D_V τ =
      ∑ T ∈ Finset.range (τ + 1),
        classifLoss μ (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T)
          (D_N T) (D_I T) (D_V T) := by
  unfold cumClassifLoss; rfl

@[simp]
theorem cumClassifLoss_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (qN qI qV : ℕ → ℝ) (pN : Ω → ℝ) (pI pV : Ω → ℕ → ℝ)
    (D_N D_I D_V : ℕ → Set Ω) :
    cumClassifLoss μ qN qI qV pN pI pV D_N D_I D_V 0 =
      classifLoss μ (qN 0) (qI 0) (qV 0) pN (fun r ↦ pI r 0) (fun r ↦ pV r 0)
        (D_N 0) (D_I 0) (D_V 0) := by
  simp [cumClassifLoss_def]

theorem cumClassifLoss_succ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (qN qI qV : ℕ → ℝ) (pN : Ω → ℝ) (pI pV : Ω → ℕ → ℝ)
    (D_N D_I D_V : ℕ → Set Ω) (τ : ℕ) :
    cumClassifLoss μ qN qI qV pN pI pV D_N D_I D_V (τ + 1) =
      cumClassifLoss μ qN qI qV pN pI pV D_N D_I D_V τ +
        classifLoss μ (qN (τ + 1)) (qI (τ + 1)) (qV (τ + 1))
          pN (fun r ↦ pI r (τ + 1)) (fun r ↦ pV r (τ + 1))
          (D_N (τ + 1)) (D_I (τ + 1)) (D_V (τ + 1)) := by
  simp [cumClassifLoss_def, sum_range_succ]

theorem cumClassifLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {qN qI qV : ℕ → ℝ}
    (hqN : ∀ T, 0 ≤ qN T) (hqI : ∀ T, 0 ≤ qI T) (hqV : ∀ T, 0 ≤ qV T)
    {pN : Ω → ℝ} {pI pV : Ω → ℕ → ℝ}
    (hpN : ∀ r, 0 ≤ pN r) (hpI : ∀ r T, 0 ≤ pI r T) (hpV : ∀ r T, 0 ≤ pV r T)
    (D_N D_I D_V : ℕ → Set Ω) (τ : ℕ) :
    0 ≤ cumClassifLoss μ qN qI qV pN pI pV D_N D_I D_V τ := by
  rw [cumClassifLoss_def]
  exact Finset.sum_nonneg fun T _ ↦
    classifLoss_nonneg μ (hqN T) (hqI T) (hqV T) hpN (fun r ↦ hpI r T) (fun r ↦ hpV r T) _ _ _

/-! ### Pointwise Bayes-optimal classification domains and boundary tie set -/

/-- Pointwise Bayes-optimal naive classification domain $D_N^\star(T)$ (Eq. `eq:opt_pw` of
`arXiv:2404.09059v1`). -/
def optNaiveDomain {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) : Set Ω :=
  {r | qN * pN r > qI * pI r} ∩ {r | qN * pN r > qV * pV r}

/-- Pointwise Bayes-optimal previously-infected classification domain $D_{\mathcal{I}'}^\star(T)$
(Eq. `eq:opt_pw` of `arXiv:2404.09059v1`). -/
def optInfectedDomain {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) : Set Ω :=
  {r | qI * pI r > qN * pN r} ∩ {r | qI * pI r > qV * pV r}

/-- Pointwise Bayes-optimal previously-vaccinated classification domain $D_{\mathcal{V}'}^\star(T)$
(Eq. `eq:opt_pw` of `arXiv:2404.09059v1`). -/
def optVaccinatedDomain {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) : Set Ω :=
  {r | qV * pV r > qN * pN r} ∩ {r | qV * pV r > qI * pI r}

/-- Boundary tie set of points $\mathbf{r} \in \Omega$ where no single weighted class density
strictly exceeds the other two (Appendix C, line 941 of `arXiv:2404.09059v1`). -/
def classifTieSet {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) : Set Ω :=
  (optNaiveDomain qN qI qV pN pI pV ∪
    optInfectedDomain qN qI qV pN pI pV ∪
    optVaccinatedDomain qN qI qV pN pI pV)ᶜ

theorem optNaiveDomain_def {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) :
    optNaiveDomain qN qI qV pN pI pV =
      {r | qN * pN r > qI * pI r} ∩ {r | qN * pN r > qV * pV r} := by
  unfold optNaiveDomain; rfl

theorem optInfectedDomain_def {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) :
    optInfectedDomain qN qI qV pN pI pV =
      {r | qI * pI r > qN * pN r} ∩ {r | qI * pI r > qV * pV r} := by
  unfold optInfectedDomain; rfl

theorem optVaccinatedDomain_def {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) :
    optVaccinatedDomain qN qI qV pN pI pV =
      {r | qV * pV r > qN * pN r} ∩ {r | qV * pV r > qI * pI r} := by
  unfold optVaccinatedDomain; rfl

theorem classifTieSet_def {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) :
    classifTieSet qN qI qV pN pI pV =
      (optNaiveDomain qN qI qV pN pI pV ∪
        optInfectedDomain qN qI qV pN pI pV ∪
        optVaccinatedDomain qN qI qV pN pI pV)ᶜ := by
  unfold classifTieSet; rfl

@[simp]
theorem mem_optNaiveDomain_iff {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) (r : Ω) :
    r ∈ optNaiveDomain qN qI qV pN pI pV ↔
      qI * pI r < qN * pN r ∧ qV * pV r < qN * pN r := by
  rw [optNaiveDomain_def]; rfl

@[simp]
theorem mem_optInfectedDomain_iff {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) (r : Ω) :
    r ∈ optInfectedDomain qN qI qV pN pI pV ↔
      qN * pN r < qI * pI r ∧ qV * pV r < qI * pI r := by
  rw [optInfectedDomain_def]; rfl

@[simp]
theorem mem_optVaccinatedDomain_iff {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) (r : Ω) :
    r ∈ optVaccinatedDomain qN qI qV pN pI pV ↔
      qN * pN r < qV * pV r ∧ qI * pI r < qV * pV r := by
  rw [optVaccinatedDomain_def]; rfl

/-- Equivalent characterization of `classifTieSet`: a point belongs to the tie set if and only if
the maximum weighted class density is attained by at least two distinct classes. -/
theorem mem_classifTieSet_iff {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) (r : Ω) :
    r ∈ classifTieSet qN qI qV pN pI pV ↔
      (qN * pN r = qI * pI r ∧ qV * pV r ≤ qN * pN r) ∨
        (qN * pN r = qV * pV r ∧ qI * pI r ≤ qN * pN r) ∨
        (qI * pI r = qV * pV r ∧ qN * pN r ≤ qI * pI r) := by
  rw [classifTieSet_def, Set.mem_compl_iff, Set.mem_union, Set.mem_union,
    mem_optNaiveDomain_iff, mem_optInfectedDomain_iff, mem_optVaccinatedDomain_iff]
  constructor
  · intro h
    by_cases hNI : qN * pN r = qI * pI r
    · by_cases hV : qV * pV r ≤ qN * pN r
      · exact Or.inl ⟨hNI, hV⟩
      · exfalso; apply h; right; constructor <;> linarith
    · by_cases hNV : qN * pN r = qV * pV r
      · by_cases hI : qI * pI r ≤ qN * pN r
        · exact Or.inr (Or.inl ⟨hNV, hI⟩)
        · exfalso; apply h; left; right; constructor <;> linarith
      · by_cases hIV : qI * pI r = qV * pV r
        · by_cases hN : qN * pN r ≤ qI * pI r
          · exact Or.inr (Or.inr ⟨hIV, hN⟩)
          · exfalso; apply h; left; left; constructor <;> linarith
        · exfalso; apply h
          rcases lt_or_gt_of_ne hNI with h1 | h1
          · rcases lt_or_gt_of_ne hIV with h2 | h2
            · right; constructor <;> linarith
            · left; right; constructor <;> linarith
          · rcases lt_or_gt_of_ne hNV with h2 | h2
            · right; constructor <;> linarith
            · left; left; constructor <;> linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _⟩) <;> linarith

theorem measurableSet_optNaiveDomain {Ω : Type*} [MeasurableSpace Ω]
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN : Measurable pN) (hpI : Measurable pI) (hpV : Measurable pV) :
    MeasurableSet (optNaiveDomain qN qI qV pN pI pV) := by
  rw [optNaiveDomain_def]
  exact (measurableSet_lt (hpI.const_mul qI) (hpN.const_mul qN)).inter
    (measurableSet_lt (hpV.const_mul qV) (hpN.const_mul qN))

theorem measurableSet_optInfectedDomain {Ω : Type*} [MeasurableSpace Ω]
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN : Measurable pN) (hpI : Measurable pI) (hpV : Measurable pV) :
    MeasurableSet (optInfectedDomain qN qI qV pN pI pV) := by
  rw [optInfectedDomain_def]
  exact (measurableSet_lt (hpN.const_mul qN) (hpI.const_mul qI)).inter
    (measurableSet_lt (hpV.const_mul qV) (hpI.const_mul qI))

theorem measurableSet_optVaccinatedDomain {Ω : Type*} [MeasurableSpace Ω]
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN : Measurable pN) (hpI : Measurable pI) (hpV : Measurable pV) :
    MeasurableSet (optVaccinatedDomain qN qI qV pN pI pV) := by
  rw [optVaccinatedDomain_def]
  exact (measurableSet_lt (hpN.const_mul qN) (hpV.const_mul qV)).inter
    (measurableSet_lt (hpI.const_mul qI) (hpV.const_mul qV))

theorem measurableSet_classifTieSet {Ω : Type*} [MeasurableSpace Ω]
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN : Measurable pN) (hpI : Measurable pI) (hpV : Measurable pV) :
    MeasurableSet (classifTieSet qN qI qV pN pI pV) := by
  rw [classifTieSet_def]
  exact ((measurableSet_optNaiveDomain qN qI qV hpN hpI hpV).union
    (measurableSet_optInfectedDomain qN qI qV hpN hpI hpV)).union
    (measurableSet_optVaccinatedDomain qN qI qV hpN hpI hpV) |>.compl

theorem disjoint_optNaive_optInfected {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) :
    Disjoint (optNaiveDomain qN qI qV pN pI pV) (optInfectedDomain qN qI qV pN pI pV) := by
  rw [Set.disjoint_left]
  intro r hN hI
  rw [mem_optNaiveDomain_iff] at hN
  rw [mem_optInfectedDomain_iff] at hI
  linarith

theorem disjoint_optNaive_optVaccinated {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) :
    Disjoint (optNaiveDomain qN qI qV pN pI pV) (optVaccinatedDomain qN qI qV pN pI pV) := by
  rw [Set.disjoint_left]
  intro r hN hV
  rw [mem_optNaiveDomain_iff] at hN
  rw [mem_optVaccinatedDomain_iff] at hV
  linarith

theorem disjoint_optInfected_optVaccinated {Ω : Type*} (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) :
    Disjoint (optInfectedDomain qN qI qV pN pI pV) (optVaccinatedDomain qN qI qV pN pI pV) := by
  rw [Set.disjoint_left]
  intro r hI hV
  rw [mem_optInfectedDomain_iff] at hI
  rw [mem_optVaccinatedDomain_iff] at hV
  linarith

/-! ### Single-step validity and Bayes optimality -/

private lemma classMeasure_opt_union_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (qN qI qV : ℝ) {pN pI pV p : Ω → ℝ}
    (hpN_meas : Measurable pN) (hpI_meas : Measurable pI) (hpV_meas : Measurable pV)
    (hp_int : Integrable p μ) (hp_one : ∫ r, p r ∂μ = 1)
    (htie : μ (classifTieSet qN qI qV pN pI pV) = 0) :
    classMeasure μ p
      (optNaiveDomain qN qI qV pN pI pV ∪
        optInfectedDomain qN qI qV pN pI pV ∪
        optVaccinatedDomain qN qI qV pN pI pV) = 1 := by
  set U := optNaiveDomain qN qI qV pN pI pV ∪
    optInfectedDomain qN qI qV pN pI pV ∪
    optVaccinatedDomain qN qI qV pN pI pV
  have hU_meas : MeasurableSet U :=
    ((measurableSet_optNaiveDomain qN qI qV hpN_meas hpI_meas hpV_meas).union
      (measurableSet_optInfectedDomain qN qI qV hpN_meas hpI_meas hpV_meas)).union
      (measurableSet_optVaccinatedDomain qN qI qV hpN_meas hpI_meas hpV_meas)
  have hUc : Uᶜ = classifTieSet qN qI qV pN pI pV := by
    rw [classifTieSet_def]
  have hzero : ∫ r in Uᶜ, p r ∂μ = 0 := by
    rw [hUc, Measure.restrict_eq_zero.mpr htie, integral_zero_measure]
  have hcompl := setIntegral_compl hU_meas hp_int
  rw [classMeasure_def]
  linarith

/-- Under the zero-boundary-tie assumption $\mu(\text{classifTieSet}) = 0$, the pointwise
Bayes-optimal domains $(D_N^\star, D_{\mathcal{I}'}^\star, D_{\mathcal{V}'}^\star)$ form a
valid classification partition (Eqs. `eq:rule1`--`eq:rule2` of `arXiv:2404.09059v1`). -/
theorem isValidClassifPartition_opt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN_meas : Measurable pN) (hpI_meas : Measurable pI) (hpV_meas : Measurable pV)
    (hpN_int : Integrable pN μ) (hpI_int : Integrable pI μ) (hpV_int : Integrable pV μ)
    (hpN_one : ∫ r, pN r ∂μ = 1) (hpI_one : ∫ r, pI r ∂μ = 1) (hpV_one : ∫ r, pV r ∂μ = 1)
    (htie : μ (classifTieSet qN qI qV pN pI pV) = 0) :
    IsValidClassifPartition μ pN pI pV
      (optNaiveDomain qN qI qV pN pI pV)
      (optInfectedDomain qN qI qV pN pI pV)
      (optVaccinatedDomain qN qI qV pN pI pV) where
  measurable_N := measurableSet_optNaiveDomain qN qI qV hpN_meas hpI_meas hpV_meas
  measurable_I := measurableSet_optInfectedDomain qN qI qV hpN_meas hpI_meas hpV_meas
  measurable_V := measurableSet_optVaccinatedDomain qN qI qV hpN_meas hpI_meas hpV_meas
  union_N := classMeasure_opt_union_eq_one qN qI qV hpN_meas hpI_meas hpV_meas hpN_int hpN_one htie
  union_I := classMeasure_opt_union_eq_one qN qI qV hpN_meas hpI_meas hpV_meas hpI_int hpI_one htie
  union_V := classMeasure_opt_union_eq_one qN qI qV hpN_meas hpI_meas hpV_meas hpV_int hpV_one htie
  inter_NI_N := by
    rw [(disjoint_optNaive_optInfected qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_NV_N := by
    rw [(disjoint_optNaive_optVaccinated qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_IV_N := by
    rw [(disjoint_optInfected_optVaccinated qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_NI_I := by
    rw [(disjoint_optNaive_optInfected qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_NV_I := by
    rw [(disjoint_optNaive_optVaccinated qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_IV_I := by
    rw [(disjoint_optInfected_optVaccinated qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_NI_V := by
    rw [(disjoint_optNaive_optInfected qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_NV_V := by
    rw [(disjoint_optNaive_optVaccinated qN qI qV pN pI pV).inter_eq, classMeasure_empty]
  inter_IV_V := by
    rw [(disjoint_optInfected_optVaccinated qN qI qV pN pI pV).inter_eq, classMeasure_empty]

private noncomputable def maxWeightedDensity {Ω : Type*}
    (qN qI qV : ℝ) (pN pI pV : Ω → ℝ) (r : Ω) : ℝ :=
  max (qN * pN r) (max (qI * pI r) (qV * pV r))

private lemma integrable_maxWeightedDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN_int : Integrable pN μ) (hpI_int : Integrable pI μ) (hpV_int : Integrable pV μ) :
    Integrable (maxWeightedDensity qN qI qV pN pI pV) μ :=
  (hpN_int.const_mul qN).sup ((hpI_int.const_mul qI).sup (hpV_int.const_mul qV))

private lemma maxWeightedDensity_nonneg {Ω : Type*}
    {qN qI qV : ℝ} (hqN : 0 ≤ qN)
    {pN pI pV : Ω → ℝ} (hpN_nonneg : ∀ r, 0 ≤ pN r) (r : Ω) :
    0 ≤ maxWeightedDensity qN qI qV pN pI pV r :=
  le_trans (mul_nonneg hqN (hpN_nonneg r)) (le_max_left _ _)

private lemma maxWeightedDensity_le_sum {Ω : Type*}
    {qN qI qV : ℝ} (hqN : 0 ≤ qN) (hqI : 0 ≤ qI) (hqV : 0 ≤ qV)
    {pN pI pV : Ω → ℝ}
    (hpN_nonneg : ∀ r, 0 ≤ pN r) (hpI_nonneg : ∀ r, 0 ≤ pI r) (hpV_nonneg : ∀ r, 0 ≤ pV r)
    (r : Ω) :
    maxWeightedDensity qN qI qV pN pI pV r ≤ qN * pN r + qI * pI r + qV * pV r := by
  have h1 : 0 ≤ qN * pN r := mul_nonneg hqN (hpN_nonneg r)
  have h2 : 0 ≤ qI * pI r := mul_nonneg hqI (hpI_nonneg r)
  have h3 : 0 ≤ qV * pV r := mul_nonneg hqV (hpV_nonneg r)
  unfold maxWeightedDensity
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Closed-form expression for the optimal single-step misclassification rate in terms of the
pointwise maximum weighted class density. -/
theorem classifLoss_opt_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (qN qI qV : ℝ) {pN pI pV : Ω → ℝ}
    (hpN_meas : Measurable pN) (hpI_meas : Measurable pI) (hpV_meas : Measurable pV)
    (hpN_int : Integrable pN μ) (hpI_int : Integrable pI μ) (hpV_int : Integrable pV μ)
    (hpN_one : ∫ r, pN r ∂μ = 1) (hpI_one : ∫ r, pI r ∂μ = 1) (hpV_one : ∫ r, pV r ∂μ = 1)
    (htie : μ (classifTieSet qN qI qV pN pI pV) = 0) :
    classifLoss μ qN qI qV pN pI pV
      (optNaiveDomain qN qI qV pN pI pV)
      (optInfectedDomain qN qI qV pN pI pV)
      (optVaccinatedDomain qN qI qV pN pI pV) =
      (qN + qI + qV) -
        ∫ r, max (qN * pN r) (max (qI * pI r) (qV * pV r)) ∂μ := by
  set DN := optNaiveDomain qN qI qV pN pI pV
  set DI := optInfectedDomain qN qI qV pN pI pV
  set DV := optVaccinatedDomain qN qI qV pN pI pV
  set M := maxWeightedDensity qN qI qV pN pI pV
  have hDN : MeasurableSet DN := measurableSet_optNaiveDomain qN qI qV hpN_meas hpI_meas hpV_meas
  have hDI : MeasurableSet DI := measurableSet_optInfectedDomain qN qI qV hpN_meas hpI_meas hpV_meas
  have hDV : MeasurableSet DV :=
    measurableSet_optVaccinatedDomain qN qI qV hpN_meas hpI_meas hpV_meas
  have hM_int : Integrable M μ := integrable_maxWeightedDensity qN qI qV hpN_int hpI_int hpV_int
  have h_eqN : ∫ r in DN, qN * pN r ∂μ = ∫ r in DN, M r ∂μ := by
    refine setIntegral_congr_fun hDN fun r hr ↦ ?_
    rw [mem_optNaiveDomain_iff] at hr
    unfold M maxWeightedDensity
    rw [max_eq_left (max_le (le_of_lt hr.1) (le_of_lt hr.2))]
  have h_eqI : ∫ r in DI, qI * pI r ∂μ = ∫ r in DI, M r ∂μ := by
    refine setIntegral_congr_fun hDI fun r hr ↦ ?_
    rw [mem_optInfectedDomain_iff] at hr
    unfold M maxWeightedDensity
    rw [max_eq_left (le_of_lt hr.2), max_eq_right (le_of_lt hr.1)]
  have h_eqV : ∫ r in DV, qV * pV r ∂μ = ∫ r in DV, M r ∂μ := by
    refine setIntegral_congr_fun hDV fun r hr ↦ ?_
    rw [mem_optVaccinatedDomain_iff] at hr
    unfold M maxWeightedDensity
    rw [max_eq_right (le_of_lt hr.2), max_eq_right (le_of_lt hr.1)]
  have h12_3 : Disjoint (DN ∪ DI) DV :=
    Set.disjoint_union_left.mpr
      ⟨disjoint_optNaive_optVaccinated qN qI qV pN pI pV,
        disjoint_optInfected_optVaccinated qN qI qV pN pI pV⟩
  have h_union :
      (∫ r in DN, M r ∂μ) + (∫ r in DI, M r ∂μ) + (∫ r in DV, M r ∂μ) =
        ∫ r in DN ∪ DI ∪ DV, M r ∂μ := by
    rw [← setIntegral_union (disjoint_optNaive_optInfected qN qI qV pN pI pV) hDI
        hM_int.integrableOn hM_int.integrableOn,
      ← setIntegral_union h12_3 hDV hM_int.integrableOn hM_int.integrableOn]
  have hUc : (DN ∪ DI ∪ DV)ᶜ = classifTieSet qN qI qV pN pI pV := by
    rw [classifTieSet_def]
  have hzero : ∫ r in (DN ∪ DI ∪ DV)ᶜ, M r ∂μ = 0 := by
    rw [hUc, Measure.restrict_eq_zero.mpr htie, integral_zero_measure]
  have h_full : ∫ r in DN ∪ DI ∪ DV, M r ∂μ = ∫ r, M r ∂μ := by
    have hcompl := setIntegral_compl ((hDN.union hDI).union hDV) hM_int
    linarith
  rw [classifLoss_eq_sub_correct qN qI qV hpN_int hpI_int hpV_int
      hpN_one hpI_one hpV_one hDN hDI hDV,
    h_eqN, h_eqI, h_eqV, h_union, h_full]
  rfl

/-- Single-step Bayes optimality of $(D_N^\star, D_{\mathcal{I}'}^\star, D_{\mathcal{V}'}^\star)$
(Eq. `eq:opt_pw` and line 932 of `arXiv:2404.09059v1`): under nonnegative prevalences, normalized
nonnegative integrable class densities, and zero-measure boundary ties, the pointwise optimal
domains minimize `classifLoss` over all valid classification partitions. -/
theorem classifLoss_opt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {qN qI qV : ℝ} (hqN : 0 ≤ qN) (hqI : 0 ≤ qI) (hqV : 0 ≤ qV)
    {pN pI pV : Ω → ℝ}
    (hpN_meas : Measurable pN) (hpI_meas : Measurable pI) (hpV_meas : Measurable pV)
    (hpN_nonneg : ∀ r, 0 ≤ pN r) (hpI_nonneg : ∀ r, 0 ≤ pI r) (hpV_nonneg : ∀ r, 0 ≤ pV r)
    (hpN_int : Integrable pN μ) (hpI_int : Integrable pI μ) (hpV_int : Integrable pV μ)
    (hpN_one : ∫ r, pN r ∂μ = 1) (hpI_one : ∫ r, pI r ∂μ = 1) (hpV_one : ∫ r, pV r ∂μ = 1)
    (htie : μ (classifTieSet qN qI qV pN pI pV) = 0)
    {D_N D_I D_V : Set Ω} (hp : IsValidClassifPartition μ pN pI pV D_N D_I D_V) :
    classifLoss μ qN qI qV pN pI pV
      (optNaiveDomain qN qI qV pN pI pV)
      (optInfectedDomain qN qI qV pN pI pV)
      (optVaccinatedDomain qN qI qV pN pI pV) ≤
      classifLoss μ qN qI qV pN pI pV D_N D_I D_V := by
  set M := maxWeightedDensity qN qI qV pN pI pV
  have hM_int : Integrable M μ := integrable_maxWeightedDensity qN qI qV hpN_int hpI_int hpV_int
  have hM_nonneg : ∀ r, 0 ≤ M r := maxWeightedDensity_nonneg hqN hpN_nonneg
  set S := fun r ↦ qN * pN r + qI * pI r + qV * pV r
  have hS_int : Integrable S μ :=
    ((hpN_int.const_mul qN).add (hpI_int.const_mul qI)).add (hpV_int.const_mul qV)
  have hM_le_S : ∀ r, M r ≤ S r :=
    maxWeightedDensity_le_sum hqN hqI hqV hpN_nonneg hpI_nonneg hpV_nonneg
  have h_leN : ∫ r in D_N, qN * pN r ∂μ ≤ ∫ r in D_N, M r ∂μ :=
    setIntegral_mono (hpN_int.const_mul qN).integrableOn hM_int.integrableOn fun _ ↦ le_max_left _ _
  have h_leI : ∫ r in D_I, qI * pI r ∂μ ≤ ∫ r in D_I, M r ∂μ :=
    setIntegral_mono (hpI_int.const_mul qI).integrableOn hM_int.integrableOn fun _ ↦
      le_trans (le_max_left _ _) (le_max_right _ _)
  have h_leV : ∫ r in D_V, qV * pV r ∂μ ≤ ∫ r in D_V, M r ∂μ :=
    setIntegral_mono (hpV_int.const_mul qV).integrableOn hM_int.integrableOn fun _ ↦
      le_trans (le_max_right _ _) (le_max_right _ _)
  have h_inter_zero : ∀ {X : Set Ω},
      classMeasure μ pN X = 0 → classMeasure μ pI X = 0 → classMeasure μ pV X = 0 →
      ∫ r in X, M r ∂μ = 0 := by
    intro X hXN hXI hXV
    have h_nonneg : 0 ≤ ∫ r in X, M r ∂μ :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hM_nonneg)
    have h_le : ∫ r in X, M r ∂μ ≤ ∫ r in X, S r ∂μ :=
      setIntegral_mono hM_int.integrableOn hS_int.integrableOn hM_le_S
    have hS_eq : ∫ r in X, S r ∂μ = 0 := by
      have h12 :
          ∫ r in X, (qN * pN r + qI * pI r + qV * pV r) ∂μ =
            (∫ r in X, (qN * pN r + qI * pI r) ∂μ) + (∫ r in X, qV * pV r ∂μ) :=
        integral_add
          ((hpN_int.const_mul qN).integrableOn.add (hpI_int.const_mul qI).integrableOn)
          (hpV_int.const_mul qV).integrableOn
      have h1 :
          ∫ r in X, (qN * pN r + qI * pI r) ∂μ =
            (∫ r in X, qN * pN r ∂μ) + (∫ r in X, qI * pI r ∂μ) :=
        integral_add
          (hpN_int.const_mul qN).integrableOn (hpI_int.const_mul qI).integrableOn
      have hN0 : ∫ r in X, qN * pN r ∂μ = 0 := by
        rw [integral_const_mul, ← classMeasure_def, hXN, mul_zero]
      have hI0 : ∫ r in X, qI * pI r ∂μ = 0 := by
        rw [integral_const_mul, ← classMeasure_def, hXI, mul_zero]
      have hV0 : ∫ r in X, qV * pV r ∂μ = 0 := by
        rw [integral_const_mul, ← classMeasure_def, hXV, mul_zero]
      change ∫ r in X, (qN * pN r + qI * pI r + qV * pV r) ∂μ = 0
      linarith
    linarith
  have hNI_zero : ∫ r in D_N ∩ D_I, M r ∂μ = 0 :=
    h_inter_zero hp.inter_NI_N hp.inter_NI_I hp.inter_NI_V
  have hNV_zero : ∫ r in D_N ∩ D_V, M r ∂μ = 0 :=
    h_inter_zero hp.inter_NV_N hp.inter_NV_I hp.inter_NV_V
  have hIV_zero : ∫ r in D_I ∩ D_V, M r ∂μ = 0 :=
    h_inter_zero hp.inter_IV_N hp.inter_IV_I hp.inter_IV_V
  have hNIV_zero : ∫ r in (D_N ∪ D_I) ∩ D_V, M r ∂μ = 0 := by
    have h_dist : (D_N ∪ D_I) ∩ D_V = (D_N ∩ D_V) ∪ (D_I ∩ D_V) :=
      Set.union_inter_distrib_right _ _ _
    have h_nonneg : 0 ≤ ∫ r in (D_N ∪ D_I) ∩ D_V, M r ∂μ :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hM_nonneg)
    have h_inter2_nonneg : 0 ≤ ∫ r in (D_N ∩ D_V) ∩ (D_I ∩ D_V), M r ∂μ :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hM_nonneg)
    have hie := setIntegral_union_add_inter hM_int
      (hp.measurable_N.inter hp.measurable_V) (hp.measurable_I.inter hp.measurable_V)
    rw [← h_dist, hNV_zero, hIV_zero] at hie
    linarith
  have hie1 := setIntegral_union_add_inter hM_int hp.measurable_N hp.measurable_I
  have hie2 := setIntegral_union_add_inter hM_int
    (hp.measurable_N.union hp.measurable_I) hp.measurable_V
  have h_sum_eq :
      (∫ r in D_N, M r ∂μ) + (∫ r in D_I, M r ∂μ) + (∫ r in D_V, M r ∂μ) =
        ∫ r in D_N ∪ D_I ∪ D_V, M r ∂μ := by
    linarith
  have h_le_full : ∫ r in D_N ∪ D_I ∪ D_V, M r ∂μ ≤ ∫ r, M r ∂μ :=
    setIntegral_le_integral_of_nonneg hM_int hM_nonneg
      ((hp.measurable_N.union hp.measurable_I).union hp.measurable_V)
  rw [classifLoss_opt_eq qN qI qV hpN_meas hpI_meas hpV_meas hpN_int hpI_int hpV_int
      hpN_one hpI_one hpV_one htie,
    classifLoss_eq_sub_correct qN qI qV hpN_int hpI_int hpV_int hpN_one hpI_one hpV_one
      hp.measurable_N hp.measurable_I hp.measurable_V]
  change (qN + qI + qV) - ∫ r, M r ∂μ ≤ _
  linarith

/-! ### Multi-step cumulative validity and Bayes optimality -/

/-- At every time step $T \in \{0, \dots, \tau\}$, the sequence of pointwise Bayes-optimal
domains forms a valid classification partition. -/
theorem isValidClassifPartition_opt_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (qN qI qV : ℕ → ℝ) {pN : Ω → ℝ} {pI pV : Ω → ℕ → ℝ}
    (hpN_meas : Measurable pN)
    (hpI_meas : ∀ T, Measurable (fun r ↦ pI r T))
    (hpV_meas : ∀ T, Measurable (fun r ↦ pV r T))
    (hpN_int : Integrable pN μ)
    (hpI_int : ∀ T, Integrable (fun r ↦ pI r T) μ)
    (hpV_int : ∀ T, Integrable (fun r ↦ pV r T) μ)
    (hpN_one : ∫ r, pN r ∂μ = 1)
    (hpI_one : ∀ T, ∫ r, pI r T ∂μ = 1)
    (hpV_one : ∀ T, ∫ r, pV r T ∂μ = 1)
    (htie : ∀ T, μ (classifTieSet (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T)) = 0)
    (T : ℕ) :
    IsValidClassifPartition μ pN (fun r ↦ pI r T) (fun r ↦ pV r T)
      (optNaiveDomain (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      (optInfectedDomain (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      (optVaccinatedDomain (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T)) :=
  isValidClassifPartition_opt (qN T) (qI T) (qV T)
    hpN_meas (hpI_meas T) (hpV_meas T)
    hpN_int (hpI_int T) (hpV_int T)
    hpN_one (hpI_one T) (hpV_one T) (htie T)

/-- Global cumulative Bayes optimality over discrete time horizon $T \in \{0, \dots, \tau\}$
(Eq. `eq:loss` of `arXiv:2404.09059v1`): taking the pointwise-optimal decision
domains at each step minimizes $\mathscr{L}_\tau(\mathbf{D}_N, \mathbf{D}_{\mathcal{I}'},
\mathbf{D}_{\mathcal{V}'})$ over all sequences of valid classification partitions. -/
theorem cumClassifLoss_opt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {qN qI qV : ℕ → ℝ}
    (hqN : ∀ T, 0 ≤ qN T) (hqI : ∀ T, 0 ≤ qI T) (hqV : ∀ T, 0 ≤ qV T)
    {pN : Ω → ℝ} {pI pV : Ω → ℕ → ℝ}
    (hpN_meas : Measurable pN)
    (hpI_meas : ∀ T, Measurable (fun r ↦ pI r T))
    (hpV_meas : ∀ T, Measurable (fun r ↦ pV r T))
    (hpN_nonneg : ∀ r, 0 ≤ pN r)
    (hpI_nonneg : ∀ r T, 0 ≤ pI r T)
    (hpV_nonneg : ∀ r T, 0 ≤ pV r T)
    (hpN_int : Integrable pN μ)
    (hpI_int : ∀ T, Integrable (fun r ↦ pI r T) μ)
    (hpV_int : ∀ T, Integrable (fun r ↦ pV r T) μ)
    (hpN_one : ∫ r, pN r ∂μ = 1)
    (hpI_one : ∀ T, ∫ r, pI r T ∂μ = 1)
    (hpV_one : ∀ T, ∫ r, pV r T ∂μ = 1)
    (htie : ∀ T, μ (classifTieSet (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T)) = 0)
    {D_N D_I D_V : ℕ → Set Ω}
    (hp : ∀ T, IsValidClassifPartition μ pN (fun r ↦ pI r T) (fun r ↦ pV r T)
      (D_N T) (D_I T) (D_V T))
    (τ : ℕ) :
    cumClassifLoss μ qN qI qV pN pI pV
      (fun T ↦ optNaiveDomain (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      (fun T ↦ optInfectedDomain (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      (fun T ↦ optVaccinatedDomain (qN T) (qI T) (qV T) pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      τ ≤
      cumClassifLoss μ qN qI qV pN pI pV D_N D_I D_V τ := by
  rw [cumClassifLoss_def, cumClassifLoss_def]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  exact classifLoss_opt_le (hqN T) (hqI T) (hqV T)
    hpN_meas (hpI_meas T) (hpV_meas T)
    hpN_nonneg (fun r ↦ hpI_nonneg r T) (fun r ↦ hpV_nonneg r T)
    hpN_int (hpI_int T) (hpV_int T)
    hpN_one (hpI_one T) (hpV_one T)
    (htie T) (hp T)

/-- Specialization of `cumClassifLoss_opt_le` to prevalence sequences `qN fI fV`, `qI fI`, and
`qV fV` governed by valid infection and vaccination incidences `IsValidIncidence fI fV`. -/
theorem cumClassifLoss_opt_of_validIncidence_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {fI fV : ℕ → ℝ} (hf : IsValidIncidence fI fV)
    {pN : Ω → ℝ} {pI pV : Ω → ℕ → ℝ}
    (hpN_meas : Measurable pN)
    (hpI_meas : ∀ T, Measurable (fun r ↦ pI r T))
    (hpV_meas : ∀ T, Measurable (fun r ↦ pV r T))
    (hpN_nonneg : ∀ r, 0 ≤ pN r)
    (hpI_nonneg : ∀ r T, 0 ≤ pI r T)
    (hpV_nonneg : ∀ r T, 0 ≤ pV r T)
    (hpN_int : Integrable pN μ)
    (hpI_int : ∀ T, Integrable (fun r ↦ pI r T) μ)
    (hpV_int : ∀ T, Integrable (fun r ↦ pV r T) μ)
    (hpN_one : ∫ r, pN r ∂μ = 1)
    (hpI_one : ∀ T, ∫ r, pI r T ∂μ = 1)
    (hpV_one : ∀ T, ∫ r, pV r T ∂μ = 1)
    (htie : ∀ T,
      μ (classifTieSet (qN fI fV T) (qI fI T) (qV fV T)
        pN (fun r ↦ pI r T) (fun r ↦ pV r T)) = 0)
    {D_N D_I D_V : ℕ → Set Ω}
    (hp : ∀ T, IsValidClassifPartition μ pN (fun r ↦ pI r T) (fun r ↦ pV r T)
      (D_N T) (D_I T) (D_V T))
    (τ : ℕ) :
    cumClassifLoss μ (qN fI fV) (qI fI) (qV fV) pN pI pV
      (fun T ↦ optNaiveDomain (qN fI fV T) (qI fI T) (qV fV T)
        pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      (fun T ↦ optInfectedDomain (qN fI fV T) (qI fI T) (qV fV T)
        pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      (fun T ↦ optVaccinatedDomain (qN fI fV T) (qI fI T) (qV fV T)
        pN (fun r ↦ pI r T) (fun r ↦ pV r T))
      τ ≤
      cumClassifLoss μ (qN fI fV) (qI fI) (qV fV) pN pI pV D_N D_I D_V τ :=
  cumClassifLoss_opt_le
    (fun T ↦ hf.qN_nonneg T)
    (fun T ↦ by rw [qI_def]; exact Finset.sum_nonneg fun t _ ↦ hf.fI_nonneg t)
    (fun T ↦ by rw [qV_def]; exact Finset.sum_nonneg fun t _ ↦ hf.fV_nonneg t)
    hpN_meas hpI_meas hpV_meas hpN_nonneg hpI_nonneg hpV_nonneg
    hpN_int hpI_int hpV_int hpN_one hpI_one hpV_one htie hp τ

end Papers.arxiv_2404_09059
