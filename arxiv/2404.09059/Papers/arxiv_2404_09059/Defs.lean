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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Multiclass Time-Dependent Antibody Kinetics

Core definitions, incidences, prevalences, personal-timeline antibody response densities,
measurable domain partitions, subdomain probabilities, $2 \times 2$ response matrices, and
Monte Carlo estimators for `arXiv:2404.09059v1` (Sections 2--4).

## Main declarations

- `Papers.«arxiv-2404.09059».ImmunoClass`: the three coarse immunological classes ($N, I, V$).
- `Papers.«arxiv-2404.09059».MarkovState`: the five Markov chain states
  ($N, \mathcal{I}', \mathcal{I}, \mathcal{V}', \mathcal{V}$).
- `Papers.«arxiv-2404.09059».qI`, `qV`, `qN`: cumulative class prevalences on discrete time steps.
- `Papers.«arxiv-2404.09059».IsValidIncidence`: nonnegativity and conservation of incidences.
- `Papers.«arxiv-2404.09059».IsValidKineticsModel`: measurability, normalization, and
  initial/asymptotic boundary conditions for naive and personal-timeline densities $N, R, W$.
- `Papers.«arxiv-2404.09059».condInfectedDensity`, `condVaccinatedDensity`, `measDensity`:
  class-conditional and total population measurement probability densities.
- `Papers.«arxiv-2404.09059».MeasurablePartition3`: measurable 3-partition $\{D_1, D_2, D_3\}$.
- `Papers.«arxiv-2404.09059».subdomainProb`, `subdomainTimeProb`, `responseMat`, `naiveMat`,
  `naiveVec`, `measVec`, `incVec`, `mcSubdomainEst`: subdomain integrals, $2 \times 2$ linear
  system matrices, and Monte Carlo subdomain estimators.

## Source correspondence

- `main.tex`, Section 2 (`Notation`), Section 3 (`sec:methods`,
  `sec:prob_models`, `sec:prev_est`), and Section 4.1 (`sec:network_approach`).
-/

public section

namespace Papers.arxiv_2404_09059

open MeasureTheory Finset

/-- The three coarse immunological classes: naive ($N$), infected ($I$), and vaccinated ($V$). -/
inductive ImmunoClass : Type
  | naive
  | infected
  | vaccinated
  deriving DecidableEq, Repr

/-- The five states of the time-inhomogeneous Markov chain, ordered
$N, \mathcal{I}', \mathcal{I}, \mathcal{V}', \mathcal{V}$ as in `main.tex` Section 4.1. -/
inductive MarkovState : Type
  | naive
  | prevInfected
  | newInfected
  | prevVaccinated
  | newVaccinated
  deriving DecidableEq, Repr

/-- Order-preserving equivalence between `MarkovState` and `Fin 5` matching the state ordering
$(N, \mathcal{I}', \mathcal{I}, \mathcal{V}', \mathcal{V})$. -/
def markovStateEquivFin5 : MarkovState ≃ Fin 5 where
  toFun
    | .naive => 0
    | .prevInfected => 1
    | .newInfected => 2
    | .prevVaccinated => 3
    | .newVaccinated => 4
  invFun
    | ⟨0, _⟩ => .naive
    | ⟨1, _⟩ => .prevInfected
    | ⟨2, _⟩ => .newInfected
    | ⟨3, _⟩ => .prevVaccinated
    | ⟨4, _⟩ => .newVaccinated
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype MarkovState := Fintype.ofEquiv (Fin 5) markovStateEquivFin5.symm

@[simp]
theorem markovStateEquivFin5_naive : markovStateEquivFin5 .naive = 0 := by
  unfold markovStateEquivFin5; rfl

@[simp]
theorem markovStateEquivFin5_prevInfected : markovStateEquivFin5 .prevInfected = 1 := by
  unfold markovStateEquivFin5; rfl

@[simp]
theorem markovStateEquivFin5_newInfected : markovStateEquivFin5 .newInfected = 2 := by
  unfold markovStateEquivFin5; rfl

@[simp]
theorem markovStateEquivFin5_prevVaccinated : markovStateEquivFin5 .prevVaccinated = 3 := by
  unfold markovStateEquivFin5; rfl

@[simp]
theorem markovStateEquivFin5_newVaccinated : markovStateEquivFin5 .newVaccinated = 4 := by
  unfold markovStateEquivFin5; rfl

/-- Cumulative infected prevalence $q_I(T) = \sum_{t=0}^T f_I(t)$ on discrete time step $T$. -/
def qI (fI : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), fI t

/-- Cumulative vaccinated prevalence $q_V(T) = \sum_{t=0}^T f_V(t)$ on discrete time step $T$. -/
def qV (fV : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), fV t

/-- Naive population prevalence $q_N(T) = 1 - q_I(T) - q_V(T)$ on discrete time step $T$. -/
def qN (fI fV : ℕ → ℝ) (T : ℕ) : ℝ :=
  1 - qI fI T - qV fV T

/-- Previous-step infected prevalence: $0$ at $T = 0$ and $q_I(T - 1)$ for $T \ge 1$. -/
def qIPrev (fI : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, fI t

/-- Previous-step vaccinated prevalence: $0$ at $T = 0$ and $q_V(T - 1)$ for $T \ge 1$. -/
def qVPrev (fV : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, fV t

/-- Previous-step naive prevalence $q_N(T - 1)$, with $q_N(-1) = 1$ at $T = 0$. -/
def qNPrev (fI fV : ℕ → ℝ) (T : ℕ) : ℝ :=
  1 - qIPrev fI T - qVPrev fV T

theorem qI_def (fI : ℕ → ℝ) (T : ℕ) : qI fI T = ∑ t ∈ range (T + 1), fI t := by
  unfold qI; rfl

theorem qV_def (fV : ℕ → ℝ) (T : ℕ) : qV fV T = ∑ t ∈ range (T + 1), fV t := by
  unfold qV; rfl

theorem qN_def (fI fV : ℕ → ℝ) (T : ℕ) : qN fI fV T = 1 - qI fI T - qV fV T := by
  unfold qN; rfl

theorem qIPrev_def (fI : ℕ → ℝ) (T : ℕ) : qIPrev fI T = ∑ t ∈ range T, fI t := by
  unfold qIPrev; rfl

theorem qVPrev_def (fV : ℕ → ℝ) (T : ℕ) : qVPrev fV T = ∑ t ∈ range T, fV t := by
  unfold qVPrev; rfl

theorem qNPrev_def (fI fV : ℕ → ℝ) (T : ℕ) :
    qNPrev fI fV T = 1 - qIPrev fI T - qVPrev fV T := by
  unfold qNPrev; rfl

@[simp]
theorem qIPrev_zero (fI : ℕ → ℝ) : qIPrev fI 0 = 0 := by
  simp [qIPrev_def]

@[simp]
theorem qVPrev_zero (fV : ℕ → ℝ) : qVPrev fV 0 = 0 := by
  simp [qVPrev_def]

@[simp]
theorem qNPrev_zero (fI fV : ℕ → ℝ) : qNPrev fI fV 0 = 1 := by
  simp [qNPrev_def]

@[simp]
theorem qIPrev_succ (fI : ℕ → ℝ) (T : ℕ) : qIPrev fI (T + 1) = qI fI T := by
  rw [qIPrev_def, qI_def]

@[simp]
theorem qVPrev_succ (fV : ℕ → ℝ) (T : ℕ) : qVPrev fV (T + 1) = qV fV T := by
  rw [qVPrev_def, qV_def]

@[simp]
theorem qNPrev_succ (fI fV : ℕ → ℝ) (T : ℕ) : qNPrev fI fV (T + 1) = qN fI fV T := by
  rw [qNPrev_def, qN_def, qIPrev_succ, qVPrev_succ]

theorem qI_succ (fI : ℕ → ℝ) (T : ℕ) : qI fI (T + 1) = qI fI T + fI (T + 1) := by
  simp [qI_def, sum_range_succ]

theorem qV_succ (fV : ℕ → ℝ) (T : ℕ) : qV fV (T + 1) = qV fV T + fV (T + 1) := by
  simp [qV_def, sum_range_succ]

theorem qI_eq_qIPrev_add (fI : ℕ → ℝ) (T : ℕ) : qI fI T = qIPrev fI T + fI T := by
  simp [qI_def, qIPrev_def, sum_range_succ]

theorem qV_eq_qVPrev_add (fV : ℕ → ℝ) (T : ℕ) : qV fV T = qVPrev fV T + fV T := by
  simp [qV_def, qVPrev_def, sum_range_succ]

theorem qNPrev_eq_qN_add (fI fV : ℕ → ℝ) (T : ℕ) :
    qNPrev fI fV T = qN fI fV T + fI T + fV T := by
  rw [qNPrev_def, qN_def, qI_eq_qIPrev_add, qV_eq_qVPrev_add]
  ring

theorem qN_add_qI_add_qV (fI fV : ℕ → ℝ) (T : ℕ) :
    qN fI fV T + qI fI T + qV fV T = 1 := by
  rw [qN_def]
  ring

/-- Validity predicate for discrete-time infection and vaccination incidences $f_I, f_V$:
nonnegativity at every time step and total cumulative incidence bounded by $1$. -/
structure IsValidIncidence (fI fV : ℕ → ℝ) : Prop where
  fI_nonneg : ∀ t, 0 ≤ fI t
  fV_nonneg : ∀ t, 0 ≤ fV t
  sum_le_one : ∀ T, qI fI T + qV fV T ≤ 1

theorem IsValidIncidence.qN_nonneg {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    0 ≤ qN fI fV T := by
  have := h.sum_le_one T
  rw [qN_def]
  linarith

theorem IsValidIncidence.qNPrev_nonneg {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    0 ≤ qNPrev fI fV T := by
  cases T with
  | zero => simp
  | succ T => simpa using h.qN_nonneg T

theorem IsValidIncidence.fI_add_fV_le_qNPrev {fI fV : ℕ → ℝ}
    (h : IsValidIncidence fI fV) (T : ℕ) :
    fI T + fV T ≤ qNPrev fI fV T := by
  have hq := h.qN_nonneg T
  have hrel := qNPrev_eq_qN_add fI fV T
  linarith

theorem IsValidIncidence.fI_eq_zero_of_qNPrev_eq_zero {fI fV : ℕ → ℝ}
    (h : IsValidIncidence fI fV) {T : ℕ} (hq : qNPrev fI fV T = 0) :
    fI T = 0 := by
  have h1 := h.fI_nonneg T
  have h2 := h.fV_nonneg T
  have h3 := h.fI_add_fV_le_qNPrev T
  linarith

theorem IsValidIncidence.fV_eq_zero_of_qNPrev_eq_zero {fI fV : ℕ → ℝ}
    (h : IsValidIncidence fI fV) {T : ℕ} (hq : qNPrev fI fV T = 0) :
    fV T = 0 := by
  have h1 := h.fI_nonneg T
  have h2 := h.fV_nonneg T
  have h3 := h.fI_add_fV_le_qNPrev T
  linarith

theorem IsValidIncidence.fI_eq_zero_of_qI_eq_zero {fI fV : ℕ → ℝ}
    (h : IsValidIncidence fI fV) {T : ℕ} (hq : qI fI T = 0) {t : ℕ} (ht : t ≤ T) :
    fI t = 0 := by
  have hsum : ∑ s ∈ range (T + 1), fI s = 0 := by simpa [qI_def] using hq
  rw [sum_eq_zero_iff_of_nonneg (fun s _ ↦ h.fI_nonneg s)] at hsum
  exact hsum t (mem_range.mpr (Nat.lt_succ_of_le ht))

theorem IsValidIncidence.fV_eq_zero_of_qV_eq_zero {fI fV : ℕ → ℝ}
    (h : IsValidIncidence fI fV) {T : ℕ} (hq : qV fV T = 0) {t : ℕ} (ht : t ≤ T) :
    fV t = 0 := by
  have hsum : ∑ s ∈ range (T + 1), fV s = 0 := by simpa [qV_def] using hq
  rw [sum_eq_zero_iff_of_nonneg (fun s _ ↦ h.fV_nonneg s)] at hsum
  exact hsum t (mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Validity predicate for the personal-timeline antibody response densities $N(r)$,
$R(r, t)$, and $W(r, t)$ with respect to a reference measure $\mu$ on $\Omega$:
measurability, nonnegativity, unit integral, equality to $N(r)$ at $t = 0$, and
convergence to $N(r)$ as $t \to \infty$. -/
structure IsValidKineticsModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) : Prop where
  N_measurable : Measurable N
  N_nonneg : ∀ r, 0 ≤ N r
  N_integral : ∫ r, N r ∂μ = 1
  R_measurable : ∀ t, Measurable (fun r ↦ R r t)
  R_nonneg : ∀ r t, 0 ≤ R r t
  R_integral : ∀ t, ∫ r, R r t ∂μ = 1
  W_measurable : ∀ t, Measurable (fun r ↦ W r t)
  W_nonneg : ∀ r t, 0 ≤ W r t
  W_integral : ∀ t, ∫ r, W r t ∂μ = 1
  R_zero : ∀ r, R r 0 = N r
  W_zero : ∀ r, W r 0 = N r
  R_tendsto : ∀ r, Filter.Tendsto (fun t ↦ R r t) Filter.atTop (nhds (N r))
  W_tendsto : ∀ r, Filter.Tendsto (fun t ↦ W r t) Filter.atTop (nhds (N r))

/-- Conditional probability density $I(r, T) = \sum_{t=0}^T R(r, T - t) \frac{f_I(t)}{q_I(T)}$
of observing antibody measurement $r$ at absolute time $T$ given class $I$. -/
noncomputable def condInfectedDensity {Ω : Type*} (R : Ω → ℕ → ℝ) (fI : ℕ → ℝ)
    (r : Ω) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), R r (T - t) * (fI t / qI fI T)

/-- Conditional probability density $V(r, T) = \sum_{t=0}^T W(r, T - t) \frac{f_V(t)}{q_V(T)}$
of observing antibody measurement $r$ at absolute time $T$ given class $V$. -/
noncomputable def condVaccinatedDensity {Ω : Type*} (W : Ω → ℕ → ℝ) (fV : ℕ → ℝ)
    (r : Ω) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), W r (T - t) * (fV t / qV fV T)

/-- Population-level antibody measurement density
$Q(r, T) = q_N(T) N(r) + q_I(T) I(r, T) + q_V(T) V(r, T)$ at absolute time $T$. -/
noncomputable def measDensity {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) : ℝ :=
  qN fI fV T * N r + qI fI T * condInfectedDensity R fI r T +
    qV fV T * condVaccinatedDensity W fV r T

theorem condInfectedDensity_def {Ω : Type*} (R : Ω → ℕ → ℝ) (fI : ℕ → ℝ) (r : Ω) (T : ℕ) :
    condInfectedDensity R fI r T = ∑ t ∈ range (T + 1), R r (T - t) * (fI t / qI fI T) := by
  unfold condInfectedDensity; rfl

theorem condVaccinatedDensity_def {Ω : Type*} (W : Ω → ℕ → ℝ) (fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    condVaccinatedDensity W fV r T = ∑ t ∈ range (T + 1), W r (T - t) * (fV t / qV fV T) := by
  unfold condVaccinatedDensity; rfl

theorem measDensity_def {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    measDensity N R W fI fV r T =
      qN fI fV T * N r + qI fI T * condInfectedDensity R fI r T +
        qV fV T * condVaccinatedDensity W fV r T := by
  unfold measDensity; rfl

/-- Measurable 3-partition $\{D_1, D_2, D_3\}$ of the antibody measurement space $\Omega$. -/
structure MeasurablePartition3 (Ω : Type*) [MeasurableSpace Ω] (D₁ D₂ D₃ : Set Ω) : Prop where
  measurable_D₁ : MeasurableSet D₁
  measurable_D₂ : MeasurableSet D₂
  measurable_D₃ : MeasurableSet D₃
  union_eq : D₁ ∪ D₂ ∪ D₃ = Set.univ
  disjoint_12 : Disjoint D₁ D₂
  disjoint_13 : Disjoint D₁ D₃
  disjoint_23 : Disjoint D₂ D₃

/-- Subdomain probability mass $\int_{D} g(r) \, d\mu(r)$ for a time-independent density $g$. -/
noncomputable def subdomainProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Set Ω) (g : Ω → ℝ) : ℝ :=
  ∫ r in D, g r ∂μ

/-- Subdomain probability mass $\int_{D} G(r, t) \, d\mu(r)$ for a time-dependent density $G$. -/
noncomputable def subdomainTimeProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Set Ω) (G : Ω → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∫ r in D, G r t ∂μ

theorem subdomainProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Set Ω) (g : Ω → ℝ) :
    subdomainProb μ D g = ∫ r in D, g r ∂μ := by
  unfold subdomainProb; rfl

theorem subdomainTimeProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Set Ω) (G : Ω → ℕ → ℝ) (t : ℕ) :
    subdomainTimeProb μ D G t = ∫ r in D, G r t ∂μ := by
  unfold subdomainTimeProb; rfl

/-- $2 \times 2$ response probability matrix $\mathbf{M}(k)$ on subdomains $D_1, D_2$ at lag $k$. -/
noncomputable def responseMat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    let D := if i = 0 then D₁ else D₂
    if j = 0 then subdomainTimeProb μ D R k else subdomainTimeProb μ D W k

/-- $2 \times 2$ naive baseline matrix $\mathbf{N}^* = [N_1, N_2]^T [1, 1]$. -/
noncomputable def naiveMat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (D₁ D₂ : Set Ω) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦
    if i = 0 then subdomainProb μ D₁ N else subdomainProb μ D₂ N

/-- $2$-vector $\mathbf{N} = [N_1, N_2]^T$ of naive subdomain probabilities. -/
noncomputable def naiveVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (D₁ D₂ : Set Ω) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then subdomainProb μ D₁ N else subdomainProb μ D₂ N

/-- $2$-vector $\mathbf{Q}(T) = [Q_1(T), Q_2(T)]^T$ of total measurement subdomain probabilities. -/
noncomputable def measVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (fI fV : ℕ → ℝ)
    (D₁ D₂ : Set Ω) (T : ℕ) : Fin 2 → ℝ :=
  fun i ↦
    let D := if i = 0 then D₁ else D₂
    subdomainTimeProb μ D (measDensity N R W fI fV) T

/-- $2$-vector $\mathbf{f}(t) = [f_I(t), f_V(t)]^T$ of infection and vaccination incidences. -/
def incVec (fI fV : ℕ → ℝ) (t : ℕ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then fI t else fV t

theorem responseMat_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) (k : ℕ) (i j : Fin 2) :
    responseMat μ R W D₁ D₂ k i j =
      if j = 0 then subdomainTimeProb μ (if i = 0 then D₁ else D₂) R k
      else subdomainTimeProb μ (if i = 0 then D₁ else D₂) W k := by
  unfold responseMat; rfl

theorem naiveMat_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (D₁ D₂ : Set Ω) (i j : Fin 2) :
    naiveMat μ N D₁ D₂ i j =
      if i = 0 then subdomainProb μ D₁ N else subdomainProb μ D₂ N := by
  unfold naiveMat; rfl

theorem naiveVec_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (D₁ D₂ : Set Ω) (i : Fin 2) :
    naiveVec μ N D₁ D₂ i =
      if i = 0 then subdomainProb μ D₁ N else subdomainProb μ D₂ N := by
  unfold naiveVec; rfl

theorem measVec_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (fI fV : ℕ → ℝ)
    (D₁ D₂ : Set Ω) (T : ℕ) (i : Fin 2) :
    measVec μ N R W fI fV D₁ D₂ T i =
      subdomainTimeProb μ (if i = 0 then D₁ else D₂) (measDensity N R W fI fV) T := by
  unfold measVec; rfl

theorem incVec_apply (fI fV : ℕ → ℝ) (t : ℕ) (i : Fin 2) :
    incVec fI fV t i = if i = 0 then fI t else fV t := by
  unfold incVec; rfl

/-- Monte Carlo subdomain probability estimator
$\hat{Q}_D = \frac{1}{S} \sum_{\ell=1}^S \mathbb{I}_D(r_\ell)$ from $S$ measurements. -/
noncomputable def mcSubdomainEst {Ω : Type*} {S : ℕ} (D : Set Ω) (samples : Fin S → Ω) : ℝ :=
  (1 / (S : ℝ)) * ∑ ℓ : Fin S, D.indicator (fun _ ↦ (1 : ℝ)) (samples ℓ)

theorem mcSubdomainEst_def {Ω : Type*} {S : ℕ} (D : Set Ω) (samples : Fin S → Ω) :
    mcSubdomainEst D samples =
      (1 / (S : ℝ)) * ∑ ℓ : Fin S, D.indicator (fun _ ↦ (1 : ℝ)) (samples ℓ) := by
  unfold mcSubdomainEst; rfl

end Papers.arxiv_2404_09059
