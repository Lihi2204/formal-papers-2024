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
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Graph-Theoretic Markov Chain Formulation for Antibody Kinetics

Formalization of the discrete-time, time-inhomogeneous five-state Markov chain formulation
($N, \mathcal{I}', \mathcal{I}, \mathcal{V}', \mathcal{V}$) and its equivalence with the
cumulative prevalence and measurement probability density framework of `arXiv:2404.09059v1`
(Sections 4.1--4.3) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.09059».transRateInfected`, `Papers.«arxiv-2404.09059».transRateVaccinated`,
  `Papers.«arxiv-2404.09059».transRateNaive`: time-dependent transition probabilities
  $s_{\mathcal{I}N}(T)$, $s_{\mathcal{V}N}(T)$, and $s_N(T)$ out of the naive state.
- `Papers.«arxiv-2404.09059».transitionGraphWeight`, `Papers.«arxiv-2404.09059».oneStepTransMat`,
  `Papers.«arxiv-2404.09059».multiStepTransMat`: directed transition graph weights, one-step
  column-stochastic transition matrix $S(T)$, and multi-step transition product $H_\tau$.
- `Papers.«arxiv-2404.09059».initialNaiveVec`, `Papers.«arxiv-2404.09059».threeStepStateVec_eq`:
  initial naive distribution $\mathbf{e}_1$ and explicit three-step evolution
  $S(2)S(1)S(0)\mathbf{e}_1$.
- `Papers.«arxiv-2404.09059».stateProb_formula`, `Papers.«arxiv-2404.09059».stateProb_naive_eq_qN`,
  `Papers.«arxiv-2404.09059».stateProb_prevInfected_eq_qIPrev`,
  `Papers.«arxiv-2404.09059».stateProb_newInfected_eq_fI`,
  `Papers.«arxiv-2404.09059».stateProb_prevVaccinated_eq_qVPrev`,
  `Papers.«arxiv-2404.09059».stateProb_newVaccinated_eq_fV`,
  `Papers.«arxiv-2404.09059».multiStepTransMat_eq_explicit`: closed-form state probabilities and
  explicit matrix entries of $H_\tau$.
- `Papers.«arxiv-2404.09059».condStateDensity`, `Papers.«arxiv-2404.09059».graphMeasDensity`,
  `Papers.«arxiv-2404.09059».graphMeasDensity_eq_innerProd`,
  `Papers.«arxiv-2404.09059».graphMeasDensity_eq_measDensity`: state-conditional densities and
  equivalence of the graph-theoretic measurement density $Q(\bm{r}, T)$ with `measDensity`.

## Source correspondence

- `main.tex`, Section 4 (`sec:network_approach`), Sections 4.1--4.3,
  Figure 1 (`Figs/tikzdiagram.pdf`), Equations (22)--(38).
-/

public section

namespace Papers.arxiv_2404_09059

open Finset Matrix

/-! ### Section 4.1: Transition probabilities and directed graph weights -/

/-- Transition probability $s_{\mathcal{I}N}(T) = f_I(T) / q_N(T - 1)$ from $N$ to $\mathcal{I}$
on time step $T$, defined to be $0$ when $q_N(T - 1) = 0$. -/
noncomputable def transRateInfected (fI fV : ℕ → ℝ) (T : ℕ) : ℝ :=
  if qNPrev fI fV T = 0 then 0 else fI T / qNPrev fI fV T

/-- Transition probability $s_{\mathcal{V}N}(T) = f_V(T) / q_N(T - 1)$ from $N$ to $\mathcal{V}$
on time step $T$, defined to be $0$ when $q_N(T - 1) = 0$. -/
noncomputable def transRateVaccinated (fI fV : ℕ → ℝ) (T : ℕ) : ℝ :=
  if qNPrev fI fV T = 0 then 0 else fV T / qNPrev fI fV T

/-- Self-transition probability $s_N(T) = 1 - s_{\mathcal{I}N}(T) - s_{\mathcal{V}N}(T)$ of
remaining in the naive state $N$ on time step $T$. -/
noncomputable def transRateNaive (fI fV : ℕ → ℝ) (T : ℕ) : ℝ :=
  1 - transRateInfected fI fV T - transRateVaccinated fI fV T

theorem transRateInfected_def (fI fV : ℕ → ℝ) (T : ℕ) :
    transRateInfected fI fV T = if qNPrev fI fV T = 0 then 0 else fI T / qNPrev fI fV T := by
  unfold transRateInfected; rfl

theorem transRateVaccinated_def (fI fV : ℕ → ℝ) (T : ℕ) :
    transRateVaccinated fI fV T = if qNPrev fI fV T = 0 then 0 else fV T / qNPrev fI fV T := by
  unfold transRateVaccinated; rfl

theorem transRateNaive_def (fI fV : ℕ → ℝ) (T : ℕ) :
    transRateNaive fI fV T = 1 - transRateInfected fI fV T - transRateVaccinated fI fV T := by
  unfold transRateNaive; rfl

theorem transRateInfected_eq_div (fI fV : ℕ → ℝ) (T : ℕ) :
    transRateInfected fI fV T = fI T / qNPrev fI fV T := by
  rw [transRateInfected_def]
  by_cases hq : qNPrev fI fV T = 0 <;> simp [hq]

theorem transRateVaccinated_eq_div (fI fV : ℕ → ℝ) (T : ℕ) :
    transRateVaccinated fI fV T = fV T / qNPrev fI fV T := by
  rw [transRateVaccinated_def]
  by_cases hq : qNPrev fI fV T = 0 <;> simp [hq]

theorem transRateNaive_add_infected_add_vaccinated (fI fV : ℕ → ℝ) (T : ℕ) :
    transRateNaive fI fV T + transRateInfected fI fV T + transRateVaccinated fI fV T = 1 := by
  rw [transRateNaive_def]
  ring

theorem transRateInfected_nonneg {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    0 ≤ transRateInfected fI fV T := by
  rw [transRateInfected_eq_div]
  exact div_nonneg (h.fI_nonneg T) (h.qNPrev_nonneg T)

theorem transRateVaccinated_nonneg {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    0 ≤ transRateVaccinated fI fV T := by
  rw [transRateVaccinated_eq_div]
  exact div_nonneg (h.fV_nonneg T) (h.qNPrev_nonneg T)

theorem transRateNaive_nonneg {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    0 ≤ transRateNaive fI fV T := by
  rw [transRateNaive_def, transRateInfected_def, transRateVaccinated_def]
  by_cases hq : qNPrev fI fV T = 0
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    have hpos : 0 < qNPrev fI fV T := lt_of_le_of_ne (h.qNPrev_nonneg T) (Ne.symm hq)
    have hle : fI T + fV T ≤ qNPrev fI fV T := h.fI_add_fV_le_qNPrev T
    rw [sub_sub, sub_nonneg, ← add_div, div_le_one hpos]
    exact hle

theorem transRateInfected_mul_qNPrev {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    transRateInfected fI fV T * qNPrev fI fV T = fI T := by
  rw [transRateInfected_def]
  by_cases hq : qNPrev fI fV T = 0
  · simp [hq, h.fI_eq_zero_of_qNPrev_eq_zero hq]
  · simp [hq, div_mul_cancel₀ _ hq]

theorem transRateVaccinated_mul_qNPrev {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    transRateVaccinated fI fV T * qNPrev fI fV T = fV T := by
  rw [transRateVaccinated_def]
  by_cases hq : qNPrev fI fV T = 0
  · simp [hq, h.fV_eq_zero_of_qNPrev_eq_zero hq]
  · simp [hq, div_mul_cancel₀ _ hq]

theorem transRateNaive_mul_qNPrev {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    transRateNaive fI fV T * qNPrev fI fV T = qN fI fV T := by
  have h1 := transRateNaive_add_infected_add_vaccinated fI fV T
  have h2 := transRateInfected_mul_qNPrev h T
  have h3 := transRateVaccinated_mul_qNPrev h T
  have h4 := qNPrev_eq_qN_add fI fV T
  have hmul :
      (transRateNaive fI fV T + transRateInfected fI fV T + transRateVaccinated fI fV T) *
        qNPrev fI fV T = 1 * qNPrev fI fV T := by
    rw [h1]
  linarith

/-- Edge weight from `fromState` to `toState` on time step $T$ in the directed state-transition
graph of Figure 1 (`Figs/tikzdiagram.pdf`). -/
noncomputable def transitionGraphWeight (fI fV : ℕ → ℝ) (T : ℕ)
    (toState fromState : MarkovState) : ℝ :=
  match toState, fromState with
  | .naive, .naive => transRateNaive fI fV T
  | .newInfected, .naive => transRateInfected fI fV T
  | .newVaccinated, .naive => transRateVaccinated fI fV T
  | .prevInfected, .newInfected => 1
  | .prevInfected, .prevInfected => 1
  | .prevVaccinated, .newVaccinated => 1
  | .prevVaccinated, .prevVaccinated => 1
  | _, _ => 0

theorem transitionGraphWeight_def (fI fV : ℕ → ℝ) (T : ℕ) (toState fromState : MarkovState) :
    transitionGraphWeight fI fV T toState fromState =
      match toState, fromState with
      | .naive, .naive => transRateNaive fI fV T
      | .newInfected, .naive => transRateInfected fI fV T
      | .newVaccinated, .naive => transRateVaccinated fI fV T
      | .prevInfected, .newInfected => 1
      | .prevInfected, .prevInfected => 1
      | .prevVaccinated, .newVaccinated => 1
      | .prevVaccinated, .prevVaccinated => 1
      | _, _ => 0 := by
  unfold transitionGraphWeight; rfl

@[simp]
theorem transitionGraphWeight_naive_naive (fI fV : ℕ → ℝ) (T : ℕ) :
    transitionGraphWeight fI fV T .naive .naive = transRateNaive fI fV T := by
  rw [transitionGraphWeight_def]

@[simp]
theorem transitionGraphWeight_newInfected_naive (fI fV : ℕ → ℝ) (T : ℕ) :
    transitionGraphWeight fI fV T .newInfected .naive = transRateInfected fI fV T := by
  rw [transitionGraphWeight_def]

@[simp]
theorem transitionGraphWeight_newVaccinated_naive (fI fV : ℕ → ℝ) (T : ℕ) :
    transitionGraphWeight fI fV T .newVaccinated .naive = transRateVaccinated fI fV T := by
  rw [transitionGraphWeight_def]

@[simp]
theorem transitionGraphWeight_prevInfected_newInfected (fI fV : ℕ → ℝ) (T : ℕ) :
    transitionGraphWeight fI fV T .prevInfected .newInfected = 1 := by
  rw [transitionGraphWeight_def]

@[simp]
theorem transitionGraphWeight_prevInfected_prevInfected (fI fV : ℕ → ℝ) (T : ℕ) :
    transitionGraphWeight fI fV T .prevInfected .prevInfected = 1 := by
  rw [transitionGraphWeight_def]

@[simp]
theorem transitionGraphWeight_prevVaccinated_newVaccinated (fI fV : ℕ → ℝ) (T : ℕ) :
    transitionGraphWeight fI fV T .prevVaccinated .newVaccinated = 1 := by
  rw [transitionGraphWeight_def]

@[simp]
theorem transitionGraphWeight_prevVaccinated_prevVaccinated (fI fV : ℕ → ℝ) (T : ℕ) :
    transitionGraphWeight fI fV T .prevVaccinated .prevVaccinated = 1 := by
  rw [transitionGraphWeight_def]

/-! ### One-step and multi-step transition matrices -/

/-- One-step transition matrix $S(T)$ on state ordering
$(N, \mathcal{I}', \mathcal{I}, \mathcal{V}', \mathcal{V})$, where entry $(i, j)$ is the
transition probability from state $j$ to state $i$. -/
noncomputable def oneStepTransMat (fI fV : ℕ → ℝ) (T : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    transitionGraphWeight fI fV T
      (markovStateEquivFin5.symm i) (markovStateEquivFin5.symm j)

@[simp]
theorem oneStepTransMat_apply (fI fV : ℕ → ℝ) (T : ℕ) (i j : Fin 5) :
    oneStepTransMat fI fV T i j =
      transitionGraphWeight fI fV T
        (markovStateEquivFin5.symm i) (markovStateEquivFin5.symm j) := by
  unfold oneStepTransMat; rfl

private lemma markovStateEquivFin5_symm_0 : markovStateEquivFin5.symm 0 = .naive :=
  markovStateEquivFin5.symm_apply_eq.mpr markovStateEquivFin5_naive.symm

private lemma markovStateEquivFin5_symm_1 : markovStateEquivFin5.symm 1 = .prevInfected :=
  markovStateEquivFin5.symm_apply_eq.mpr markovStateEquivFin5_prevInfected.symm

private lemma markovStateEquivFin5_symm_2 : markovStateEquivFin5.symm 2 = .newInfected :=
  markovStateEquivFin5.symm_apply_eq.mpr markovStateEquivFin5_newInfected.symm

private lemma markovStateEquivFin5_symm_3 : markovStateEquivFin5.symm 3 = .prevVaccinated :=
  markovStateEquivFin5.symm_apply_eq.mpr markovStateEquivFin5_prevVaccinated.symm

private lemma markovStateEquivFin5_symm_4 : markovStateEquivFin5.symm 4 = .newVaccinated :=
  markovStateEquivFin5.symm_apply_eq.mpr markovStateEquivFin5_newVaccinated.symm

theorem oneStepTransMat_eq_explicit (fI fV : ℕ → ℝ) (T : ℕ) :
    oneStepTransMat fI fV T =
      !![transRateNaive fI fV T, 0, 0, 0, 0;
         0, 1, 1, 0, 0;
         fI T / qNPrev fI fV T, 0, 0, 0, 0;
         0, 0, 0, 1, 1;
         fV T / qNPrev fI fV T, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
      markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
      markovStateEquivFin5_symm_4, transitionGraphWeight_def,
      transRateInfected_eq_div, transRateVaccinated_eq_div]

theorem oneStepTransMat_mem_colStochastic {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    oneStepTransMat fI fV T ∈ Matrix.colStochastic ℝ (Fin 5) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
        markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
        markovStateEquivFin5_symm_4, transitionGraphWeight_def,
        transRateNaive_nonneg h T, transRateInfected_nonneg h T, transRateVaccinated_nonneg h T]
  · fin_cases j <;>
      simp [Fin.sum_univ_five, markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
        markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
        markovStateEquivFin5_symm_4, transitionGraphWeight_def,
        transRateNaive_add_infected_add_vaccinated]

/-- Multi-step transition matrix $H_\tau = S(\tau) S(\tau - 1) \cdots S(1) S(0)$ from time step $0$
to time step $\tau$. -/
noncomputable def multiStepTransMat (fI fV : ℕ → ℝ) : ℕ → Matrix (Fin 5) (Fin 5) ℝ
  | 0 => oneStepTransMat fI fV 0
  | τ + 1 => oneStepTransMat fI fV (τ + 1) * multiStepTransMat fI fV τ

@[simp]
theorem multiStepTransMat_zero (fI fV : ℕ → ℝ) :
    multiStepTransMat fI fV 0 = oneStepTransMat fI fV 0 := by
  simp [multiStepTransMat]

@[simp]
theorem multiStepTransMat_succ (fI fV : ℕ → ℝ) (τ : ℕ) :
    multiStepTransMat fI fV (τ + 1) =
      oneStepTransMat fI fV (τ + 1) * multiStepTransMat fI fV τ := by
  simp [multiStepTransMat]

theorem multiStepTransMat_mem_colStochastic {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (τ : ℕ) :
    multiStepTransMat fI fV τ ∈ Matrix.colStochastic ℝ (Fin 5) := by
  induction τ with
  | zero => exact oneStepTransMat_mem_colStochastic h 0
  | succ τ ih => exact Submonoid.mul_mem _ (oneStepTransMat_mem_colStochastic h (τ + 1)) ih

/-- Initial state vector $\mathbf{e}_1 = [1, 0, 0, 0, 0]^T$ placing unit probability mass on the
naive state $N$ on the day before disease emergence. -/
def initialNaiveVec : Fin 5 → ℝ :=
  Pi.single 0 1

theorem initialNaiveVec_def : initialNaiveVec = Pi.single 0 1 := by
  unfold initialNaiveVec; rfl

@[simp]
theorem initialNaiveVec_zero : initialNaiveVec 0 = 1 := by
  unfold initialNaiveVec; simp

@[simp]
theorem initialNaiveVec_of_ne_zero {i : Fin 5} (hi : i ≠ 0) : initialNaiveVec i = 0 := by
  unfold initialNaiveVec; exact Pi.single_eq_of_ne hi 1

private lemma oneStepTransMat_mulVec (fI fV : ℕ → ℝ) (T : ℕ) (v : Fin 5 → ℝ) :
    (oneStepTransMat fI fV T *ᵥ v) 0 = transRateNaive fI fV T * v 0 ∧
    (oneStepTransMat fI fV T *ᵥ v) 1 = v 1 + v 2 ∧
    (oneStepTransMat fI fV T *ᵥ v) 2 = transRateInfected fI fV T * v 0 ∧
    (oneStepTransMat fI fV T *ᵥ v) 3 = v 3 + v 4 ∧
    (oneStepTransMat fI fV T *ᵥ v) 4 = transRateVaccinated fI fV T * v 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
      markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
      markovStateEquivFin5_symm_4, transitionGraphWeight_def]

/-! ### Section 4.2: Closed-form state probabilities and equivalence with prevalences -/

/-- Closed-form product and sum formulas for all five components of $H_T \mathbf{e}_1$
(Eq. (28a)--(28e)). -/
theorem stateProb_formula (fI fV : ℕ → ℝ) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 0 =
      ∏ t ∈ range (T + 1), transRateNaive fI fV t ∧
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 1 =
      ∑ t ∈ range T, transRateInfected fI fV t * ∏ τ ∈ range t, transRateNaive fI fV τ ∧
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 2 =
      transRateInfected fI fV T * ∏ t ∈ range T, transRateNaive fI fV t ∧
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 3 =
      ∑ t ∈ range T, transRateVaccinated fI fV t * ∏ τ ∈ range t, transRateNaive fI fV τ ∧
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 4 =
      transRateVaccinated fI fV T * ∏ t ∈ range T, transRateNaive fI fV t := by
  induction T with
  | zero =>
    have h0 := oneStepTransMat_mulVec fI fV 0 initialNaiveVec
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2]
  | succ T ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3, ih4⟩
    have hstep :
        multiStepTransMat fI fV (T + 1) *ᵥ initialNaiveVec =
          oneStepTransMat fI fV (T + 1) *ᵥ (multiStepTransMat fI fV T *ᵥ initialNaiveVec) := by
      rw [multiStepTransMat_succ, ← mulVec_mulVec]
    have hs := oneStepTransMat_mulVec fI fV (T + 1) (multiStepTransMat fI fV T *ᵥ initialNaiveVec)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep, hs.1, prod_range_succ, ih0, mul_comm]
    · rw [hstep, hs.2.1, ih1, ih2, sum_range_succ]
    · rw [hstep, hs.2.2.1, ih0]
    · rw [hstep, hs.2.2.2.1, ih3, ih4, sum_range_succ]
    · rw [hstep, hs.2.2.2.2, ih0]

/-- Explicit three-step state probability vector $S(2) S(1) S(0) \mathbf{e}_1$ (Eq. (25)). -/
theorem threeStepStateVec_eq (fI fV : ℕ → ℝ) :
    multiStepTransMat fI fV 2 *ᵥ initialNaiveVec =
      ![transRateNaive fI fV 2 * transRateNaive fI fV 1 * transRateNaive fI fV 0,
        transRateInfected fI fV 0 + transRateInfected fI fV 1 * transRateNaive fI fV 0,
        transRateInfected fI fV 2 * transRateNaive fI fV 1 * transRateNaive fI fV 0,
        transRateVaccinated fI fV 0 + transRateVaccinated fI fV 1 * transRateNaive fI fV 0,
        transRateVaccinated fI fV 2 * transRateNaive fI fV 1 * transRateNaive fI fV 0] := by
  have h := stateProb_formula fI fV 2
  ext i
  fin_cases i
  · dsimp; rw [h.1]; simp [prod_range_succ]; ring
  · dsimp; rw [h.2.1]; simp [sum_range_succ]
  · dsimp; rw [h.2.2.1]; simp [prod_range_succ]; ring
  · dsimp; rw [h.2.2.2.1]; simp [sum_range_succ]
  · dsimp; rw [h.2.2.2.2]; simp [prod_range_succ]; ring

private lemma prod_transRateNaive_eq_qN {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    ∏ t ∈ range (T + 1), transRateNaive fI fV t = qN fI fV T := by
  induction T with
  | zero =>
    rw [prod_range_one, ← mul_one (transRateNaive fI fV 0), ← qNPrev_zero fI fV]
    exact transRateNaive_mul_qNPrev h 0
  | succ T ih =>
    rw [prod_range_succ, ih, mul_comm, ← qNPrev_succ fI fV T]
    exact transRateNaive_mul_qNPrev h (T + 1)

private lemma prod_transRateNaive_range_eq_qNPrev {fI fV : ℕ → ℝ}
    (h : IsValidIncidence fI fV) (T : ℕ) :
    ∏ t ∈ range T, transRateNaive fI fV t = qNPrev fI fV T := by
  cases T with
  | zero => simp
  | succ T => rw [prod_transRateNaive_eq_qN h T, qNPrev_succ]

/-- Equivalence of the naive Markov state probability $\mathrm{Prob}(X_T = N)$ with $q_N(T)$
(Eq. (31)). -/
theorem stateProb_naive_eq_qN {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 0 = qN fI fV T := by
  rw [(stateProb_formula fI fV T).1]
  exact prod_transRateNaive_eq_qN h T

/-- Equivalence of the previously infected state probability $\mathrm{Prob}(X_T = \mathcal{I}')$
with $q_I(T - 1)$ (Eq. (32)). -/
theorem stateProb_prevInfected_eq_qIPrev {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 1 = qIPrev fI T := by
  rw [(stateProb_formula fI fV T).2.1, qIPrev_def]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [prod_transRateNaive_range_eq_qNPrev h t, transRateInfected_mul_qNPrev h t]

/-- Equivalence of the newly infected state probability $\mathrm{Prob}(X_T = \mathcal{I})$
with $f_I(T)$ (Eq. (33)). -/
theorem stateProb_newInfected_eq_fI {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 2 = fI T := by
  rw [(stateProb_formula fI fV T).2.2.1, prod_transRateNaive_range_eq_qNPrev h T]
  exact transRateInfected_mul_qNPrev h T

/-- Equivalence of the previously vaccinated state probability $\mathrm{Prob}(X_T = \mathcal{V}')$
with $q_V(T - 1)$. -/
theorem stateProb_prevVaccinated_eq_qVPrev {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 3 = qVPrev fV T := by
  rw [(stateProb_formula fI fV T).2.2.2.1, qVPrev_def]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [prod_transRateNaive_range_eq_qNPrev h t, transRateVaccinated_mul_qNPrev h t]

/-- Equivalence of the newly vaccinated state probability $\mathrm{Prob}(X_T = \mathcal{V})$
with $f_V(T)$. -/
theorem stateProb_newVaccinated_eq_fV {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 4 = fV T := by
  rw [(stateProb_formula fI fV T).2.2.2.2, prod_transRateNaive_range_eq_qNPrev h T]
  exact transRateVaccinated_mul_qNPrev h T

/-- Sum of all five Markov state probabilities equals $1$ at every time step $T$. -/
theorem stateProb_sum_eq_one {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    ∑ i : Fin 5, (multiStepTransMat fI fV T *ᵥ initialNaiveVec) i = 1 := by
  rw [Fin.sum_univ_five, stateProb_naive_eq_qN h T, stateProb_prevInfected_eq_qIPrev h T,
    stateProb_newInfected_eq_fI h T, stateProb_prevVaccinated_eq_qVPrev h T,
    stateProb_newVaccinated_eq_fV h T, add_assoc (qN fI fV T), ← qI_eq_qIPrev_add,
    add_assoc (qN fI fV T + qI fI T), ← qV_eq_qVPrev_add]
  exact qN_add_qI_add_qV fI fV T

/-- Sum of previously and newly infected state probabilities equals $q_I(T)$. -/
theorem stateProb_infected_sum_eq_qI {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 1 +
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 2 = qI fI T := by
  rw [stateProb_prevInfected_eq_qIPrev h T, stateProb_newInfected_eq_fI h T, ← qI_eq_qIPrev_add]

/-- Sum of previously and newly vaccinated state probabilities equals $q_V(T)$. -/
theorem stateProb_vaccinated_sum_eq_qV {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (T : ℕ) :
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 3 +
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 4 = qV fV T := by
  rw [stateProb_prevVaccinated_eq_qVPrev h T, stateProb_newVaccinated_eq_fV h T, ← qV_eq_qVPrev_add]

private lemma multiStepTransMat_col1_col2 (fI fV : ℕ → ℝ) (τ : ℕ) :
    (∀ i : Fin 5, multiStepTransMat fI fV τ i 1 = (Pi.single 1 1 : Fin 5 → ℝ) i) ∧
    (∀ i : Fin 5, multiStepTransMat fI fV τ i 2 = (Pi.single 1 1 : Fin 5 → ℝ) i) := by
  induction τ with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;>
      simp [markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
        markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
        markovStateEquivFin5_symm_4, transitionGraphWeight_def]
  | succ τ ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, ih1, ih2,
        markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
        markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
        markovStateEquivFin5_symm_4, transitionGraphWeight_def]

private lemma multiStepTransMat_col3_col4 (fI fV : ℕ → ℝ) (τ : ℕ) :
    (∀ i : Fin 5, multiStepTransMat fI fV τ i 3 = (Pi.single 3 1 : Fin 5 → ℝ) i) ∧
    (∀ i : Fin 5, multiStepTransMat fI fV τ i 4 = (Pi.single 3 1 : Fin 5 → ℝ) i) := by
  induction τ with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;>
      simp [markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
        markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
        markovStateEquivFin5_symm_4, transitionGraphWeight_def]
  | succ τ ih =>
    rcases ih with ⟨ih3, ih4⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, ih3, ih4,
        markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
        markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3,
        markovStateEquivFin5_symm_4, transitionGraphWeight_def]

private lemma multiStepTransMat_col0_eq_mulVec (fI fV : ℕ → ℝ) (τ : ℕ) (i : Fin 5) :
    multiStepTransMat fI fV τ i 0 = (multiStepTransMat fI fV τ *ᵥ initialNaiveVec) i := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Explicit closed-form entries of the $\tau$-step transition matrix $H_\tau$ (Eq. (34)). -/
theorem multiStepTransMat_eq_explicit {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (τ : ℕ) :
    multiStepTransMat fI fV τ =
      !![qN fI fV τ, 0, 0, 0, 0;
         ∑ t ∈ range τ, fI t, 1, 1, 0, 0;
         fI τ, 0, 0, 0, 0;
         ∑ t ∈ range τ, fV t, 0, 0, 1, 1;
         fV τ, 0, 0, 0, 0] := by
  have h00 := stateProb_naive_eq_qN h τ
  have h10 := stateProb_prevInfected_eq_qIPrev h τ
  have h20 := stateProb_newInfected_eq_fI h τ
  have h30 := stateProb_prevVaccinated_eq_qVPrev h τ
  have h40 := stateProb_newVaccinated_eq_fV h τ
  have hc1 := (multiStepTransMat_col1_col2 fI fV τ).1
  have hc2 := (multiStepTransMat_col1_col2 fI fV τ).2
  have hc3 := (multiStepTransMat_col3_col4 fI fV τ).1
  have hc4 := (multiStepTransMat_col3_col4 fI fV τ).2
  ext i j
  fin_cases j
  · fin_cases i
    · simp [multiStepTransMat_col0_eq_mulVec, h00]
    · simp [multiStepTransMat_col0_eq_mulVec, h10, qIPrev_def]
    · simp [multiStepTransMat_col0_eq_mulVec, h20]
    · simp [multiStepTransMat_col0_eq_mulVec, h30, qVPrev_def]
    · simp [multiStepTransMat_col0_eq_mulVec, h40]
  · fin_cases i <;> simp [hc1]
  · fin_cases i <;> simp [hc2]
  · fin_cases i <;> simp [hc3]
  · fin_cases i <;> simp [hc4]

/-! ### Section 4.3: State-conditional densities and measurement density equivalence -/

/-- State-conditional antibody probability density $\mathrm{Prob}(\bm{r}, T \mid X_T = s)$ for
each Markov state $s \in \{N, \mathcal{I}', \mathcal{I}, \mathcal{V}', \mathcal{V}\}$
(Eq. (36) and text below). -/
noncomputable def condStateDensity {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) : MarkovState → ℝ
  | .naive => N r
  | .prevInfected =>
    (1 / dotProduct (multiStepTransMat fI fV T *ᵥ initialNaiveVec) (Pi.single 1 1)) *
      ∑ t ∈ range T,
        R r (T - t) * dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single 2 1)
  | .newInfected => N r
  | .prevVaccinated =>
    (1 / dotProduct (multiStepTransMat fI fV T *ᵥ initialNaiveVec) (Pi.single 3 1)) *
      ∑ t ∈ range T,
        W r (T - t) * dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single 4 1)
  | .newVaccinated => N r

@[simp]
theorem condStateDensity_naive {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    condStateDensity N R W fI fV r T .naive = N r := by
  unfold condStateDensity; rfl

@[simp]
theorem condStateDensity_prevInfected {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    condStateDensity N R W fI fV r T .prevInfected =
      (1 / dotProduct (multiStepTransMat fI fV T *ᵥ initialNaiveVec) (Pi.single 1 1)) *
        ∑ t ∈ range T,
          R r (T - t) *
            dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single 2 1) := by
  unfold condStateDensity; rfl

@[simp]
theorem condStateDensity_newInfected {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    condStateDensity N R W fI fV r T .newInfected = N r := by
  unfold condStateDensity; rfl

@[simp]
theorem condStateDensity_prevVaccinated {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    condStateDensity N R W fI fV r T .prevVaccinated =
      (1 / dotProduct (multiStepTransMat fI fV T *ᵥ initialNaiveVec) (Pi.single 3 1)) *
        ∑ t ∈ range T,
          W r (T - t) *
            dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single 4 1) := by
  unfold condStateDensity; rfl

@[simp]
theorem condStateDensity_newVaccinated {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    condStateDensity N R W fI fV r T .newVaccinated = N r := by
  unfold condStateDensity; rfl

/-- Graph-theoretic population measurement probability density
$Q(\bm{r}, T) = \sum_{s} \mathrm{Prob}(X_T = s) \, \mathrm{Prob}(\bm{r}, T \mid X_T = s)$
(Eq. (37)). -/
noncomputable def graphMeasDensity {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) : ℝ :=
  ∑ s : MarkovState,
    (multiStepTransMat fI fV T *ᵥ initialNaiveVec) (markovStateEquivFin5 s) *
      condStateDensity N R W fI fV r T s

theorem graphMeasDensity_def {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    graphMeasDensity N R W fI fV r T =
      ∑ s : MarkovState,
        (multiStepTransMat fI fV T *ᵥ initialNaiveVec) (markovStateEquivFin5 s) *
          condStateDensity N R W fI fV r T s := by
  unfold graphMeasDensity; rfl

theorem graphMeasDensity_eq_sum_five {Ω : Type*} (N : Ω → ℝ) (R W : Ω → ℕ → ℝ)
    (fI fV : ℕ → ℝ) (r : Ω) (T : ℕ) :
    graphMeasDensity N R W fI fV r T =
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 0 * condStateDensity N R W fI fV r T .naive +
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 1 *
        condStateDensity N R W fI fV r T .prevInfected +
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 2 *
        condStateDensity N R W fI fV r T .newInfected +
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 3 *
        condStateDensity N R W fI fV r T .prevVaccinated +
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 4 *
        condStateDensity N R W fI fV r T .newVaccinated := by
  rw [graphMeasDensity_def, Fintype.sum_equiv markovStateEquivFin5 _
    (fun i ↦ (multiStepTransMat fI fV T *ᵥ initialNaiveVec) i *
      condStateDensity N R W fI fV r T (markovStateEquivFin5.symm i))
    (fun s ↦ by simp)]
  simp [Fin.sum_univ_five, markovStateEquivFin5_symm_0, markovStateEquivFin5_symm_1,
    markovStateEquivFin5_symm_2, markovStateEquivFin5_symm_3, markovStateEquivFin5_symm_4]

private lemma dotProduct_single_eq (v : Fin 5 → ℝ) (k : Fin 5) :
    dotProduct v (Pi.single k 1) = v k := by
  simp [dotProduct, Pi.single_apply]

/-- Inner-product representation of the graph-theoretic measurement density $Q(\bm{r}, T)$
(Eq. (38)). -/
theorem graphMeasDensity_eq_innerProd {Ω : Type*} {N : Ω → ℝ} {R W : Ω → ℕ → ℝ}
    {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (r : Ω) (T : ℕ) :
    graphMeasDensity N R W fI fV r T =
      qNPrev fI fV T * N r +
        ∑ t ∈ range T,
          R r (T - t) *
            dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single 2 1) +
        ∑ t ∈ range T,
          W r (T - t) *
            dotProduct (multiStepTransMat fI fV t *ᵥ initialNaiveVec) (Pi.single 4 1) := by
  rw [graphMeasDensity_eq_sum_five]
  simp only [condStateDensity_naive, condStateDensity_prevInfected, condStateDensity_newInfected,
    condStateDensity_prevVaccinated, condStateDensity_newVaccinated, dotProduct_single_eq]
  have hI_cancel :
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 1 *
          ((1 / (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 1) *
            ∑ t ∈ range T, R r (T - t) * (multiStepTransMat fI fV t *ᵥ initialNaiveVec) 2) =
        ∑ t ∈ range T, R r (T - t) * (multiStepTransMat fI fV t *ᵥ initialNaiveVec) 2 := by
    by_cases h1 : (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 1 = 0
    · rw [h1, zero_mul]
      rw [stateProb_prevInfected_eq_qIPrev h T, qIPrev_def] at h1
      symm
      refine sum_eq_zero fun t ht ↦ ?_
      rw [sum_eq_zero_iff_of_nonneg (fun s _ ↦ h.fI_nonneg s)] at h1
      rw [stateProb_newInfected_eq_fI h t, h1 t ht, mul_zero]
    · rw [← mul_assoc, mul_one_div_cancel h1, one_mul]
  have hV_cancel :
      (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 3 *
          ((1 / (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 3) *
            ∑ t ∈ range T, W r (T - t) * (multiStepTransMat fI fV t *ᵥ initialNaiveVec) 4) =
        ∑ t ∈ range T, W r (T - t) * (multiStepTransMat fI fV t *ᵥ initialNaiveVec) 4 := by
    by_cases h3 : (multiStepTransMat fI fV T *ᵥ initialNaiveVec) 3 = 0
    · rw [h3, zero_mul]
      rw [stateProb_prevVaccinated_eq_qVPrev h T, qVPrev_def] at h3
      symm
      refine sum_eq_zero fun t ht ↦ ?_
      rw [sum_eq_zero_iff_of_nonneg (fun s _ ↦ h.fV_nonneg s)] at h3
      rw [stateProb_newVaccinated_eq_fV h t, h3 t ht, mul_zero]
    · rw [← mul_assoc, mul_one_div_cancel h3, one_mul]
  rw [hI_cancel, hV_cancel, stateProb_naive_eq_qN h T, stateProb_newInfected_eq_fI h T,
    stateProb_newVaccinated_eq_fV h T, qNPrev_eq_qN_add fI fV T]
  ring

/-- Expansion of `graphMeasDensity` in terms of the incidence sequences $f_I, f_V$. -/
theorem graphMeasDensity_eq_sum_incidences {Ω : Type*} {N : Ω → ℝ} {R W : Ω → ℕ → ℝ}
    {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV) (r : Ω) (T : ℕ) :
    graphMeasDensity N R W fI fV r T =
      (1 - ∑ t ∈ range T, fI t - ∑ t ∈ range T, fV t) * N r +
        ∑ t ∈ range T, R r (T - t) * fI t +
        ∑ t ∈ range T, W r (T - t) * fV t := by
  rw [graphMeasDensity_eq_innerProd h r T, qNPrev_def, qIPrev_def, qVPrev_def]
  simp only [dotProduct_single_eq, stateProb_newInfected_eq_fI h, stateProb_newVaccinated_eq_fV h]

/-- Equivalence of the graph-theoretic measurement density (`graphMeasDensity`) and the
original framework measurement density (`measDensity`) when $R(\bm{r}, 0) = N(\bm{r})$ and
$W(\bm{r}, 0) = N(\bm{r})$. -/
theorem graphMeasDensity_eq_measDensity {Ω : Type*} {N : Ω → ℝ} {R W : Ω → ℕ → ℝ}
    {fI fV : ℕ → ℝ} (h : IsValidIncidence fI fV)
    (hR0 : ∀ r, R r 0 = N r) (hW0 : ∀ r, W r 0 = N r) (r : Ω) (T : ℕ) :
    graphMeasDensity N R W fI fV r T = measDensity N R W fI fV r T := by
  rw [graphMeasDensity_eq_sum_incidences h r T, measDensity_def, condInfectedDensity_def,
    condVaccinatedDensity_def, mul_sum, mul_sum]
  have hI_sum :
      ∑ t ∈ range (T + 1), qI fI T * (R r (T - t) * (fI t / qI fI T)) =
        (∑ t ∈ range T, R r (T - t) * fI t) + N r * fI T := by
    rw [sum_range_succ, Nat.sub_self, hR0]
    congr 1
    · refine sum_congr rfl fun t ht ↦ ?_
      by_cases hq : qI fI T = 0
      · have hft : fI t = 0 :=
          h.fI_eq_zero_of_qI_eq_zero hq (Nat.le_of_lt (mem_range.mp ht))
        simp [hq, hft]
      · field_simp [hq]
    · by_cases hq : qI fI T = 0
      · have hfT : fI T = 0 := h.fI_eq_zero_of_qI_eq_zero hq le_rfl
        simp [hq, hfT]
      · field_simp [hq]
  have hV_sum :
      ∑ t ∈ range (T + 1), qV fV T * (W r (T - t) * (fV t / qV fV T)) =
        (∑ t ∈ range T, W r (T - t) * fV t) + N r * fV T := by
    rw [sum_range_succ, Nat.sub_self, hW0]
    congr 1
    · refine sum_congr rfl fun t ht ↦ ?_
      by_cases hq : qV fV T = 0
      · have hft : fV t = 0 :=
          h.fV_eq_zero_of_qV_eq_zero hq (Nat.le_of_lt (mem_range.mp ht))
        simp [hq, hft]
      · field_simp [hq]
    · by_cases hq : qV fV T = 0
      · have hfT : fV T = 0 := h.fV_eq_zero_of_qV_eq_zero hq le_rfl
        simp [hq, hfT]
      · field_simp [hq]
  rw [hI_sum, hV_sum, qN_def, qI_def, qV_def, sum_range_succ, sum_range_succ]
  ring

end Papers.arxiv_2404_09059
