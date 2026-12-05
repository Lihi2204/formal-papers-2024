module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Luigi Delle Site,
   "Dynamics of systems with varying number of particles: from Liouville equations to general
   master equations for open systems", arXiv:2403.14517 (v1), https://arxiv.org/abs/2403.14517,
   DOI: https://doi.org/10.21468/SciPostPhys.18.1.001. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# General Master Equation for Systems with Varying Particle Number

This module formalizes Section II (`\label{sec:genMasterEq}`) and Section VI
(`\label{sec:perspectiv}`) of del Razo and Delle Site (`arXiv:2403.14517v1`,
*SciPost Phys.* 18, 001 (2025)):

* Grand probability density hierarchies $f = (f_0, f_1, \dots, f_n, \dots)$ on configuration
  spaces $X^n = (\mathrm{Fin}\,n \to X)$ with grand normalization
  $\sum_{n=0}^{\infty} \int_{X^n} f_n(t, \mathbf{x}^n)\,d\mathbf{x}^n = 1$ and permutation
  symmetry across indistinguishable particles.
* The general master equation
  $(\partial_t - \mathcal{A}_n) f_n = \mathcal{Q}_n f = \sum_{m=0}^{\infty} \mathcal{Q}_{nm} f_m$
  (`\label{eq:mainMasterEq}`, `\label{eq:genMasterEq}`), together with its uncoupled
  Fokker--Planck (`\label{eq:generalFPE}`) and space-independent continuous-time Markov chain
  specializations.
* Column-wise probability conservation `\label{eq:probConservQnm}` and conservation of total
  probability along solutions of the general master equation.
* The physical decomposition into Liouville transport, heat exchange, and material exchange
  `\label{eq:generalphysstruct}` and Perron--Frobenius / Koopman generator duality from
  Section VI.

## Main declarations

* `Papers.arxiv_2403_14517.GrandDensity`, `Papers.arxiv_2403_14517.TimeGrandDensity`:
  sector-indexed probability density hierarchies on `Fin n → X`.
* `Papers.arxiv_2403_14517.IsPermSymmetric`,
  `Papers.arxiv_2403_14517.IsHierarchyPermSymmetric`: permutation invariance of $n$-particle
  densities.
* `Papers.arxiv_2403_14517.IsGrandNormalized`: grand normalization across all particle sectors.
* `Papers.arxiv_2403_14517.SatisfiesGeneralMasterEq`: componentwise general master equation.
* `Papers.arxiv_2403_14517.IsColumnProbConserving`: column-sum condition for coupling operators.
* `Papers.arxiv_2403_14517.totalProb_deriv_eq_zero`: conservation of total probability.
* `Papers.arxiv_2403_14517.SatisfiesPhysicalMasterEq`,
  `Papers.arxiv_2403_14517.koopman_perronFrobenius_generator_duality`: Section VI decomposition
  and observable-density duality.

## Source correspondence

Corresponds to `dynamics_open_systems.tex` (`arXiv:2403.14517v1`):
* `\label{sec:genMasterEq}`, `\label{eq:generalFPE}`, `\label{eq:mainMasterEq}`,
  `\label{eq:genMasterEq}`, `\label{eq:probConservQnm}` — Section II definitions and theorems.
* `\label{sec:perspectiv}`, `\label{eq:generalphysstruct}` — Section VI physical split and
  Koopman / Perron--Frobenius duality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2403_14517

/-! ### Grand Density Hierarchies and Permutation Symmetry -/

/-- A hierarchy of $n$-particle densities $f = (f_0, f_1, \dots, f_n, \dots)$ on a single-particle
state space $X$. -/
abbrev GrandDensity (X : Type*) : Type _ :=
  (n : ℕ) → (Fin n → X) → ℝ

/-- A time-dependent hierarchy of $n$-particle densities $f(t) = (f_0(t, \cdot), f_1(t, \cdot),
\dots)$. -/
abbrev TimeGrandDensity (X : Type*) : Type _ :=
  ℝ → GrandDensity X

/-- A matrix of inter-sector coupling operators $\mathcal{Q}_{nm}$ mapping $m$-particle densities
to $n$-particle densities. -/
abbrev CouplingMatrix (X : Type*) : Type _ :=
  (n m : ℕ) → ((Fin m → X) → ℝ) → (Fin n → X) → ℝ

/-- A function on $n$-particle configurations `Fin n → X` is permutation-symmetric if it is
invariant under all permutations of particle indices. -/
def IsPermSymmetric {n : ℕ} {X : Type*} (f : (Fin n → X) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → X), f (x ∘ σ) = f x

/-- Characterization of `IsPermSymmetric`. -/
@[simp, grind =] theorem isPermSymmetric_iff {n : ℕ} {X : Type*} (f : (Fin n → X) → ℝ) :
    IsPermSymmetric f ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → X), f (x ∘ σ) = f x :=
  Iff.rfl

/-- Every function on the $0$-particle configuration space `Fin 0 → X` is permutation-symmetric. -/
theorem isPermSymmetric_zero {X : Type*} (f : (Fin 0 → X) → ℝ) :
    IsPermSymmetric f := by
  intro σ x
  have h : x ∘ σ = x := Subsingleton.elim _ _
  rw [h]

/-- The zero function is permutation-symmetric. -/
theorem IsPermSymmetric.zero {n : ℕ} {X : Type*} :
    IsPermSymmetric (fun _ : Fin n → X ↦ (0 : ℝ)) :=
  fun _ _ ↦ rfl

/-- Sum of two permutation-symmetric functions is permutation-symmetric. -/
theorem IsPermSymmetric.add {n : ℕ} {X : Type*} {f g : (Fin n → X) → ℝ}
    (hf : IsPermSymmetric f) (hg : IsPermSymmetric g) :
    IsPermSymmetric (fun x ↦ f x + g x) :=
  fun σ x ↦ by simp [hf σ x, hg σ x]

/-- Difference of two permutation-symmetric functions is permutation-symmetric. -/
theorem IsPermSymmetric.sub {n : ℕ} {X : Type*} {f g : (Fin n → X) → ℝ}
    (hf : IsPermSymmetric f) (hg : IsPermSymmetric g) :
    IsPermSymmetric (fun x ↦ f x - g x) :=
  fun σ x ↦ by simp [hf σ x, hg σ x]

/-- Scalar multiple of a permutation-symmetric function is permutation-symmetric. -/
theorem IsPermSymmetric.smul {n : ℕ} {X : Type*} (c : ℝ) {f : (Fin n → X) → ℝ}
    (hf : IsPermSymmetric f) :
    IsPermSymmetric (fun x ↦ c * f x) :=
  fun σ x ↦ by simp [hf σ x]

/-- A grand density hierarchy is permutation-symmetric if every $n$-particle component is
permutation-symmetric. -/
def IsHierarchyPermSymmetric {X : Type*} (f : GrandDensity X) : Prop :=
  ∀ n : ℕ, IsPermSymmetric (f n)

/-- Characterization of `IsHierarchyPermSymmetric`. -/
@[simp, grind =] theorem isHierarchyPermSymmetric_iff {X : Type*} (f : GrandDensity X) :
    IsHierarchyPermSymmetric f ↔ ∀ n : ℕ, IsPermSymmetric (f n) :=
  Iff.rfl

/-! ### Sector Integrals and Grand Normalization -/

/-- The integral $\int_{X^n} f_n(\mathbf{x}^n)\,d\mathbf{x}^n$ over the $n$-particle product
measure `Measure.pi (fun _ : Fin n ↦ μ)`. -/
def sectorIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (f : (Fin n → X) → ℝ) : ℝ :=
  ∫ x : Fin n → X, f x ∂(Measure.pi fun _ : Fin n ↦ μ)

/-- Unfolding lemma for `sectorIntegral`. -/
theorem sectorIntegral_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (f : (Fin n → X) → ℝ) :
    sectorIntegral μ n f = ∫ x : Fin n → X, f x ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  rfl

/-- In the $0$-particle sector, `Measure.pi` is the unit Dirac measure on the unique empty
configuration `default : Fin 0 → X`, so `sectorIntegral μ 0 f = f default`. -/
@[simp] theorem sectorIntegral_zero_sector {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : (Fin 0 → X) → ℝ) :
    sectorIntegral μ 0 f = f default := by
  rw [sectorIntegral_def]
  have h0 : (Measure.pi fun _ : Fin 0 ↦ μ) = Measure.dirac default :=
    Measure.pi_of_empty (fun _ : Fin 0 ↦ μ) default
  rw [h0, integral_dirac]

/-- Reindexing coordinates by a permutation preserves `sectorIntegral`. -/
theorem sectorIntegral_comp_perm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → X) → ℝ) :
    sectorIntegral μ n (fun x ↦ f (x ∘ σ)) = sectorIntegral μ n f := by
  rw [sectorIntegral_def, sectorIntegral_def]
  let e : (Fin n → X) ≃ᵐ (Fin n → X) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) σ.symm
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm
  have he : ∀ x : Fin n → X, e x = x ∘ σ := by
    intro x
    ext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [show (fun x : Fin n → X ↦ f (x ∘ σ)) = fun x ↦ f (e x) by ext x; simp [he]]
  exact hmp.integral_comp e.measurableEmbedding (g := f)

/-- Grand normalization condition `\label{eq:CDMEnormalization}` / Section II Eq. (3):
each sector density is integrable and $\sum_{n=0}^{\infty} \int_{X^n} f_n\,d\mathbf{x}^n = 1$. -/
def IsGrandNormalized {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : GrandDensity X) : Prop :=
  (∀ n : ℕ, Integrable (f n) (Measure.pi fun _ : Fin n ↦ μ)) ∧
  Summable (fun n : ℕ ↦ sectorIntegral μ n (f n)) ∧
  (∑' n : ℕ, sectorIntegral μ n (f n)) = 1

/-- Characterization of `IsGrandNormalized`. -/
@[simp, grind =] theorem isGrandNormalized_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : GrandDensity X) :
    IsGrandNormalized μ f ↔
      (∀ n : ℕ, Integrable (f n) (Measure.pi fun _ : Fin n ↦ μ)) ∧
      Summable (fun n : ℕ ↦ sectorIntegral μ n (f n)) ∧
      (∑' n : ℕ, sectorIntegral μ n (f n)) = 1 :=
  Iff.rfl

/-! ### General Master Equation and Specializations -/

/-- Total coupling action $(\mathcal{Q}_n f)(\mathbf{x}^n) = \sum_{m=0}^{\infty}
(\mathcal{Q}_{nm} f_m)(\mathbf{x}^n)$ from `\label{eq:genMasterEq}`. -/
def couplingAction {X : Type*} (Q : CouplingMatrix X) (f : GrandDensity X)
    (n : ℕ) (x : Fin n → X) : ℝ :=
  ∑' m : ℕ, Q n m (f m) x

/-- Unfolding lemma for `couplingAction`. -/
theorem couplingAction_def {X : Type*} (Q : CouplingMatrix X) (f : GrandDensity X)
    (n : ℕ) (x : Fin n → X) :
    couplingAction Q f n x = ∑' m : ℕ, Q n m (f m) x :=
  rfl

/-- When the coupling matrix vanishes, `couplingAction 0 f n x = 0`. -/
@[simp] theorem couplingAction_zero {X : Type*} (f : GrandDensity X)
    (n : ℕ) (x : Fin n → X) :
    couplingAction (fun _ _ _ _ ↦ 0) f n x = 0 := by
  simp [couplingAction]

/-- A time-dependent density hierarchy $f$ satisfies the general master equation
`\label{eq:mainMasterEq}` / `\label{eq:genMasterEq}` with transport generators $\mathcal{A}_n$
and coupling operators $\mathcal{Q}_{nm}$ if
$\partial_t f_n(t, \mathbf{x}^n) - (\mathcal{A}_n f_n(t))(\mathbf{x}^n) =
(\mathcal{Q}_n f(t))(\mathbf{x}^n)$ for all $t, n, \mathbf{x}^n$. -/
def SatisfiesGeneralMasterEq {X : Type*}
    (A : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ)
    (Q : CouplingMatrix X) (f : TimeGrandDensity X) : Prop :=
  ∀ (t : ℝ) (n : ℕ) (x : Fin n → X),
    deriv (fun s ↦ f s n x) t - A n (f t n) x = couplingAction Q (f t) n x

/-- Characterization of `SatisfiesGeneralMasterEq`. -/
@[simp, grind =] theorem satisfiesGeneralMasterEq_iff {X : Type*}
    (A : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ)
    (Q : CouplingMatrix X) (f : TimeGrandDensity X) :
    SatisfiesGeneralMasterEq A Q f ↔
      ∀ (t : ℝ) (n : ℕ) (x : Fin n → X),
        deriv (fun s ↦ f s n x) t - A n (f t n) x = couplingAction Q (f t) n x :=
  Iff.rfl

/-- Time-dependent generator version of `SatisfiesGeneralMasterEq`, allowing $\mathcal{A}_n(t)$
and $\mathcal{Q}_{nm}(t)$ to depend explicitly on time $t$. -/
def SatisfiesTimeGeneralMasterEq {X : Type*}
    (A : ℝ → (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ)
    (Q : ℝ → CouplingMatrix X) (f : TimeGrandDensity X) : Prop :=
  ∀ (t : ℝ) (n : ℕ) (x : Fin n → X),
    deriv (fun s ↦ f s n x) t - A t n (f t n) x = couplingAction (Q t) (f t) n x

/-- Section II uncoupled specialization (line 160): when $\mathcal{Q}_{nm} = 0$, the general
master equation reduces to an infinite family of uncoupled Fokker--Planck equations
`\label{eq:generalFPE}`: $\partial_t f_n = \mathcal{A}_n f_n$. -/
theorem satisfiesGeneralMasterEq_zero_coupling_iff {X : Type*}
    (A : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ)
    (f : TimeGrandDensity X) :
    SatisfiesGeneralMasterEq A (fun _ _ _ _ ↦ 0) f ↔
      ∀ (t : ℝ) (n : ℕ) (x : Fin n → X),
        deriv (fun s ↦ f s n x) t = A n (f t n) x := by
  simp [SatisfiesGeneralMasterEq, sub_eq_zero]

/-- Continuous-time Markov chain (CTMC) coupling matrix on the one-point space `PUnit`
associated with scalar transition rates $q_{nm}$. -/
def ctmcCoupling (q : ℕ → ℕ → ℝ) : CouplingMatrix PUnit :=
  fun n m η _ ↦ q n m * η default

/-- Section II space-independent specialization (line 160): on $X = \mathrm{PUnit}$ with
$\mathcal{A}_n = 0$ and $\mathcal{Q}_{nm} \eta_m = q_{nm} \eta_m$, the general master equation
reduces to the continuous-time Markov chain equation $\dot{p}_n(t) = \sum_{m=0}^{\infty}
q_{nm} p_m(t)$. -/
theorem satisfiesGeneralMasterEq_punit_iff_ctmc (q : ℕ → ℕ → ℝ)
    (f : TimeGrandDensity PUnit) :
    SatisfiesGeneralMasterEq (fun _ _ _ ↦ 0) (ctmcCoupling q) f ↔
      ∀ (t : ℝ) (n : ℕ),
        deriv (fun s ↦ f s n default) t = ∑' m : ℕ, q n m * f t m default := by
  constructor
  · intro h t n
    have h0 := h t n default
    simpa [couplingAction, ctmcCoupling] using h0
  · intro h t n x
    have hx : x = default := Subsingleton.elim _ _
    subst hx
    simpa [couplingAction, ctmcCoupling] using h t n

/-! ### Column-Wise Probability Conservation and Total Probability Balance -/

/-- Column-wise probability conservation condition `\label{eq:probConservQnm}`:
for every $m \in \mathbb{N}$ and integrable $m$-particle test density $\eta_m$,
$\sum_{n=0}^{\infty} \int_{X^n} (\mathcal{Q}_{nm} \eta_m)(\mathbf{x}^n)\,d\mathbf{x}^n = 0$. -/
def IsColumnProbConserving {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : CouplingMatrix X) : Prop :=
  ∀ (m : ℕ) (η : (Fin m → X) → ℝ),
    Integrable η (Measure.pi fun _ : Fin m ↦ μ) →
    (∀ n : ℕ, Integrable (Q n m η) (Measure.pi fun _ : Fin n ↦ μ)) →
    Summable (fun n : ℕ ↦ sectorIntegral μ n (Q n m η)) ∧
    (∑' n : ℕ, sectorIntegral μ n (Q n m η)) = 0

/-- Characterization of `IsColumnProbConserving`. -/
@[simp, grind =] theorem isColumnProbConserving_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : CouplingMatrix X) :
    IsColumnProbConserving μ Q ↔
      ∀ (m : ℕ) (η : (Fin m → X) → ℝ),
        Integrable η (Measure.pi fun _ : Fin m ↦ μ) →
        (∀ n : ℕ, Integrable (Q n m η) (Measure.pi fun _ : Fin n ↦ μ)) →
        Summable (fun n : ℕ ↦ sectorIntegral μ n (Q n m η)) ∧
        (∑' n : ℕ, sectorIntegral μ n (Q n m η)) = 0 :=
  Iff.rfl

/-- On `PUnit` with counting measure `Measure.count`, `ctmcCoupling q` is column-wise
probability conserving whenever each column of the transition-rate matrix sums to zero:
$\sum_{n=0}^{\infty} q_{nm} = 0$. -/
theorem isColumnProbConserving_ctmc_of_colSum_zero {q : ℕ → ℕ → ℝ}
    (hsum : ∀ m : ℕ, Summable (fun n : ℕ ↦ q n m) ∧ (∑' n : ℕ, q n m) = 0) :
    IsColumnProbConserving (Measure.count : Measure PUnit) (ctmcCoupling q) := by
  intro m η _ _
  have hsec : ∀ n : ℕ,
      sectorIntegral (Measure.count : Measure PUnit) n (ctmcCoupling q n m η) =
        q n m * η default := by
    intro n
    rw [sectorIntegral_def]
    have hcount : IsProbabilityMeasure (Measure.count : Measure PUnit) := ⟨by simp⟩
    have hpi : IsProbabilityMeasure
        (Measure.pi fun _ : Fin n ↦ (Measure.count : Measure PUnit)) :=
      Measure.pi.instIsProbabilityMeasure _
    rw [integral_unique, Measure.real_def, measure_univ]
    simp [ctmcCoupling]
  simp_rw [hsec]
  refine ⟨(hsum m).1.mul_right (η default), ?_⟩
  rw [tsum_mul_right, (hsum m).2, zero_mul]

/-- Conservation of total probability (`\label{eq:probConservQnm}`): if $f$ solves the general
master equation, each transport generator $\mathcal{A}_n$ is integrable with vanishing sector
integral ($\int_{X^n} \mathcal{A}_n f_n(t)\,d\mathbf{x}^n = 0$), $\mathcal{Q}$ is column-wise
probability conserving, and differentiation/integration/summation commute, then the time
derivative of total probability $\sum_{n=0}^{\infty} \int_{X^n} f_n(t)\,d\mathbf{x}^n$ is $0$. -/
theorem totalProb_deriv_eq_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ}
    {Q : CouplingMatrix X} {f : TimeGrandDensity X} {t : ℝ}
    (hME : SatisfiesGeneralMasterEq A Q f)
    (hQ : IsColumnProbConserving μ Q)
    (hA_int : ∀ n : ℕ,
      Integrable (A n (f t n)) (Measure.pi fun _ : Fin n ↦ μ) ∧
      sectorIntegral μ n (A n (f t n)) = 0)
    (hf_int : ∀ n : ℕ, Integrable (f t n) (Measure.pi fun _ : Fin n ↦ μ))
    (hQ_act_int : ∀ n : ℕ,
      Integrable (couplingAction Q (f t) n) (Measure.pi fun _ : Fin n ↦ μ))
    (hQ_entry_int : ∀ n m : ℕ, Integrable (Q n m (f t m)) (Measure.pi fun _ : Fin n ↦ μ))
    (hdiff_sum :
      HasDerivAt (fun s ↦ ∑' n : ℕ, sectorIntegral μ n (f s n))
        (∑' n : ℕ, sectorIntegral μ n (fun x ↦ deriv (fun s ↦ f s n x) t)) t)
    (hQ_sum_int : ∀ n : ℕ,
      sectorIntegral μ n (couplingAction Q (f t) n) =
        ∑' m : ℕ, sectorIntegral μ n (Q n m (f t m)))
    (hFubini :
      (∑' n : ℕ, ∑' m : ℕ, sectorIntegral μ n (Q n m (f t m))) =
        ∑' m : ℕ, ∑' n : ℕ, sectorIntegral μ n (Q n m (f t m))) :
    deriv (fun s ↦ ∑' n : ℕ, sectorIntegral μ n (f s n)) t = 0 := by
  rw [hdiff_sum.deriv]
  have hterm : ∀ n : ℕ,
      sectorIntegral μ n (fun x ↦ deriv (fun s ↦ f s n x) t) =
        ∑' m : ℕ, sectorIntegral μ n (Q n m (f t m)) := by
    intro n
    have hp : (fun x ↦ deriv (fun s ↦ f s n x) t) =
        fun x ↦ A n (f t n) x + couplingAction Q (f t) n x := by
      ext x
      linarith [hME t n x]
    rw [hp, sectorIntegral_def,
      integral_add (hA_int n).1 (hQ_act_int n),
      ← sectorIntegral_def, ← sectorIntegral_def,
      (hA_int n).2, zero_add, hQ_sum_int n]
  simp_rw [hterm]
  rw [hFubini]
  have hcol : ∀ m : ℕ, (∑' n : ℕ, sectorIntegral μ n (Q n m (f t m))) = 0 :=
    fun m ↦ (hQ m (f t m) (hf_int m) (fun n ↦ hQ_entry_int n m)).2
  simp [hcol]

/-! ### Section VI: Physical Liouville--Thermostat--Exchange Split and Koopman Duality -/

/-- Physical decomposition `\label{eq:generalphysstruct}` splitting the evolution into
$n$-particle Liouville transport $\Lambda_n$, heat exchange (thermostat) $\mathcal{T}_n$, and
material exchange $\mathcal{Q}_n$:
$\partial_t f_n - \Lambda_n f_n = \mathcal{T}_n f_n + \mathcal{Q}_n f$. -/
def SatisfiesPhysicalMasterEq {X : Type*}
    (Λ T : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ)
    (Q : CouplingMatrix X) (f : TimeGrandDensity X) : Prop :=
  ∀ (t : ℝ) (n : ℕ) (x : Fin n → X),
    deriv (fun s ↦ f s n x) t - Λ n (f t n) x =
      T n (f t n) x + couplingAction Q (f t) n x

/-- Equivalence between the physical decomposition `\label{eq:generalphysstruct}` and the
general master equation `\label{eq:genMasterEq}` with
$\mathcal{A}_n = \Lambda_n + \mathcal{T}_n$. -/
theorem satisfiesPhysicalMasterEq_iff_general {X : Type*}
    (Λ T : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ)
    (Q : CouplingMatrix X) (f : TimeGrandDensity X) :
    SatisfiesPhysicalMasterEq Λ T Q f ↔
      SatisfiesGeneralMasterEq (fun n g x ↦ Λ n g x + T n g x) Q f := by
  constructor <;> intro h t n x <;> have h0 := h t n x <;> linarith

/-- Grand $L^2$ pairing $\langle f, g \rangle = \sum_{n=0}^{\infty} \int_{X^n}
f_n(\mathbf{x}^n) g_n(\mathbf{x}^n)\,d\mathbf{x}^n$ between density hierarchies and observables
from Section VI (`\label{sec:perspectiv}`, lines 596--597). -/
def grandPairing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : GrandDensity X) : ℝ :=
  ∑' n : ℕ, sectorIntegral μ n (fun x ↦ f n x * g n x)

/-- Formal adjoint relation $\langle \mathcal{L} f, g \rangle = \langle f, \mathcal{L}^* g \rangle$
between a density generator $\mathcal{L}$ (Perron--Frobenius) and an observable generator
$\mathcal{L}^*$ (Koopman). -/
def IsFormalAdjoint {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (L LStar : GrandDensity X → GrandDensity X) : Prop :=
  ∀ f g : GrandDensity X, grandPairing μ (L f) g = grandPairing μ f (LStar g)

/-- Differentiating Perron--Frobenius / Koopman propagator duality
$\langle P_s f, g \rangle = \langle f, U_s g \rangle$ at $t$ yields generator duality
$\langle (\mathcal{A} + \mathcal{Q}) f, g \rangle =
\langle f, (\mathcal{A}^* + \mathcal{Q}^*) g \rangle$ (Section VI, lines 596--597). -/
theorem koopman_perronFrobenius_generator_duality {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {P U : ℝ → GrandDensity X → GrandDensity X}
    {A AStar : (n : ℕ) → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ}
    {Q QStar : CouplingMatrix X}
    {f g : GrandDensity X} {t : ℝ}
    (hdual : ∀ s : ℝ, grandPairing μ (P s f) g = grandPairing μ f (U s g))
    (hP : HasDerivAt (fun s ↦ grandPairing μ (P s f) g)
      (grandPairing μ (fun n x ↦ A n (f n) x + couplingAction Q f n x) g) t)
    (hU : HasDerivAt (fun s ↦ grandPairing μ f (U s g))
      (grandPairing μ f (fun n x ↦ AStar n (g n) x + couplingAction QStar g n x)) t) :
    grandPairing μ (fun n x ↦ A n (f n) x + couplingAction Q f n x) g =
      grandPairing μ f (fun n x ↦ AStar n (g n) x + couplingAction QStar g n x) := by
  have heq : (fun s ↦ grandPairing μ (P s f) g) = (fun s ↦ grandPairing μ f (U s g)) :=
    funext hdual
  rw [heq] at hP
  exact hP.unique hU

end Papers.arxiv_2403_14517
