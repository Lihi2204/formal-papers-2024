module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Paolo Frasca, Elena
   Panteley, "SIS epidemics on open networks: A replacement-based approximation",
   arXiv:2403.16727 (v1), https://arxiv.org/abs/2403.16727. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Probability.MarkovProcess.PoissonPDMPDynkin
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2403_16727.ClosedNetworkFlow
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Open SIS Epidemics and Replacement-Based Approximation

Formalizes Sections III and IV (including Subsection IV-A) of Vizuete, Frasca, and Panteley
(`arXiv:2403.16727v1`) using standard Lean axioms:
* **Section III (Open SIS epidemics)**: departures (Definition 1), truncated departure rate
  (Assumption 1), arrivals (Definition 2), scaling laws $\delta_n = \bar{\delta}$ and
  $\beta_n = n^{-1} \bar{\beta}$ (Assumption 2), and a genuine piecewise-deterministic Markov
  process (PDMP) realization of the open-network SIS jump-drift system with Lewis–Shedler
  uniformization, Erdős–Rényi arrival edges, and pathwise integral decomposition
  (`\label{eq:SDE_arrivals_departures}`).
* **Section IV (Replacements as an approximation)**: canonical Erdős–Rényi expected adjacency
  matrix $\bar{A} = p(\mathds{1}_{n_0}\mathds{1}_{n_0}^T - I_{n_0})$ proved equal to the
  expectation of `G.adjMatrix ℝ` under `erdosRenyiMeasure (Fin n₀) p`, largest eigenvalue
  $\bar{\lambda}_1 = p(n_0 - 1)$, replacements (Definition 3), Proposition 2 for a genuine
  uniform independent replacement (`\label{prop:E_V_jumps}`, `\label{eq:V_plus_epidemics}`), and
  the genuine pure-replacement Poisson PDMP ($\dot{x} = 0$, Subsection IV-A,
  `\label{eq:ODE_jump_system}`, Proposition 3 `\label{prop:aggregate_function_replacements}`,
  `\label{eq:pure_jumps}`, and asymptotic limit
  `\label{eq:asymptotic_aggregate_only_replacements}`).

## Main declarations

* `Papers.«arxiv-2403.16727».departureSet`, `Papers.«arxiv-2403.16727».IsDeparture`,
  `Papers.«arxiv-2403.16727».card_departureSet`, `Papers.«arxiv-2403.16727».departureRate`:
  Definition 1 and Assumption 1 (`SIS.tex:184–198`).
* `Papers.«arxiv-2403.16727».arrivalSet`, `Papers.«arxiv-2403.16727».IsArrival`,
  `Papers.«arxiv-2403.16727».card_arrivalSet`: Definition 2 (`SIS.tex:201–207`).
* `Papers.«arxiv-2403.16727».OpenSisState`, `Papers.«arxiv-2403.16727».openSisFlow`,
  `Papers.«arxiv-2403.16727».openSisJump`, `Papers.«arxiv-2403.16727».openSisMeasure`,
  `Papers.«arxiv-2403.16727».openSisTrajectory`,
  `Papers.«arxiv-2403.16727».ae_openSisTrajectory_pathwise_decomp`: open-network SIS PDMP model
  and exact integral form of `\label{eq:SDE_arrivals_departures}` (`SIS.tex:178–232`).
* `Papers.«arxiv-2403.16727».expectedAdjacency`,
  `Papers.«arxiv-2403.16727».integral_erdosRenyiMeasure_adjMatrix`,
  `Papers.«arxiv-2403.16727».maxEigenvalue_expectedAdjacency`: expected Erdős–Rényi adjacency
  matrix and largest eigenvalue $\bar{\lambda}_1 = p(n_0 - 1)$ (`SIS.tex:244, 399`).
* `Papers.«arxiv-2403.16727».replaceAgent`, `Papers.«arxiv-2403.16727».IsReplacement`,
  `Papers.«arxiv-2403.16727».prop_E_V_jumps`: Definition 3 and Proposition 2
  (`\label{prop:E_V_jumps}`, `\label{eq:V_plus_epidemics}`).
* `Papers.«arxiv-2403.16727».pureReplacement_telescoping`,
  `Papers.«arxiv-2403.16727».pureReplacementMeasure`,
  `Papers.«arxiv-2403.16727».pureReplacementTrajectory`,
  `Papers.«arxiv-2403.16727».prop_aggregate_function_replacements`,
  `Papers.«arxiv-2403.16727».tendsto_expectation_pure_replacements`,
  `Papers.«arxiv-2403.16727».tendsto_expectation_pure_replacements_process`: pure-replacement
  PDMP, telescoping identity, Proposition 3, and asymptotic limit $\sigma^2 + m^2$.

## Source correspondence

* `SIS.tex`, Sections III and IV (`lines 178–348`):
  `\label{ass:departure_poisson_process}`, `\label{ass:arrival_poisson_process}`,
  `\label{eq:SDE_arrivals_departures}`, `\label{ass:invariant_connections}`,
  `\label{prop:E_V_jumps}`, `\label{eq:V_plus_epidemics}`,
  `\label{ass:replacement_poisson_process}`, `\label{eq:ODE_jump_system}`,
  `\label{prop:aggregate_function_replacements}`, `\label{eq:pure_jumps}`,
  `\label{eq:asymptotic_aggregate_only_replacements}`.

## Formalization Notes

* None in Sections III and IV.
-/

public section

namespace Papers.arxiv_2403_16727

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### Section III: Open SIS Epidemics (Departures, Arrivals, Scaling Laws) -/

section OpenNetworkEvents

variable {α : Type*} [DecidableEq α]

/-- **Definition 1 (Departure)** (`SIS.tex:184–190`):
post-departure agent set $\mathcal{V}(t^+) = \mathcal{V}(t^-) \setminus \{j\}$. -/
def departureSet (Vminus : Finset α) (j : α) : Finset α := Vminus.erase j
theorem departureSet_def (Vminus : Finset α) (j : α) :
    departureSet Vminus j = Vminus.erase j := by unfold departureSet; rfl

/-- Relational specification of a departure event (`SIS.tex:184–190`). -/
def IsDeparture (Vminus Vplus : Finset α) (j : α) : Prop :=
  j ∈ Vminus ∧ Vplus = departureSet Vminus j
@[simp] theorem isDeparture_iff (Vminus Vplus : Finset α) (j : α) :
    IsDeparture Vminus Vplus j ↔ j ∈ Vminus ∧ Vplus = Vminus.erase j := by
  unfold IsDeparture departureSet; rfl

/-- Cardinality change during a departure (`SIS.tex:189`). -/
theorem card_departureSet {Vminus : Finset α} {j : α} (hj : j ∈ Vminus) :
    (departureSet Vminus j).card = Vminus.card - 1 := by
  rw [departureSet_def]; exact Finset.card_erase_of_mem hj

/-- **Assumption 1 (Departure process rate)** (`\label{ass:departure_poisson_process}`):
rate $\mu_d > 0$ when $n > 1$, truncated to $0$ when $n \le 1$. -/
def departureRate (μ_d : ℝ) (n : ℕ) : ℝ := if 1 < n then μ_d else 0
theorem departureRate_def (μ_d : ℝ) (n : ℕ) :
    departureRate μ_d n = if 1 < n then μ_d else 0 := by unfold departureRate; rfl
@[simp] theorem departureRate_of_one_lt (μ_d : ℝ) {n : ℕ} (hn : 1 < n) :
    departureRate μ_d n = μ_d := by
  rw [departureRate_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h
@[simp] theorem departureRate_one (μ_d : ℝ) : departureRate μ_d 1 = 0 := by
  rw [departureRate_def]; simp
theorem departureRate_nonneg {μ_d : ℝ} (hμ : 0 ≤ μ_d) (n : ℕ) :
    0 ≤ departureRate μ_d n := by
  rw [departureRate_def]; split_ifs <;> [exact hμ; exact le_rfl]

/-- **Definition 2 (Arrival)** (`SIS.tex:201–207`):
post-arrival agent set $\mathcal{V}(t^+) = \mathcal{V}(t^-) \cup \{j\}$. -/
def arrivalSet (Vminus : Finset α) (j : α) : Finset α := insert j Vminus
theorem arrivalSet_def (Vminus : Finset α) (j : α) :
    arrivalSet Vminus j = insert j Vminus := by unfold arrivalSet; rfl

/-- Relational specification of an arrival of a new agent $j \notin \mathcal{V}(t^-)$. -/
def IsArrival (Vminus Vplus : Finset α) (j : α) : Prop :=
  j ∉ Vminus ∧ Vplus = arrivalSet Vminus j
@[simp] theorem isArrival_iff (Vminus Vplus : Finset α) (j : α) :
    IsArrival Vminus Vplus j ↔ j ∉ Vminus ∧ Vplus = insert j Vminus := by
  unfold IsArrival arrivalSet; rfl

/-- Cardinality change during an arrival (`SIS.tex:206`). -/
theorem card_arrivalSet {Vminus : Finset α} {j : α} (hj : j ∉ Vminus) :
    (arrivalSet Vminus j).card = Vminus.card + 1 := by
  rw [arrivalSet_def]; exact Finset.card_insert_of_notMem hj

/-- Network-size scaling law for the recovery rate (`SIS.tex:215`): $\delta_n = \bar{\delta}$. -/
def scaledRecoveryRate (δBar : ℝ) (_n : ℕ) : ℝ := δBar
theorem scaledRecoveryRate_def (δBar : ℝ) (n : ℕ) :
    scaledRecoveryRate δBar n = δBar := by unfold scaledRecoveryRate; rfl
@[simp] theorem scaledRecoveryRate_apply (δBar : ℝ) (n : ℕ) :
    scaledRecoveryRate δBar n = δBar := by unfold scaledRecoveryRate; rfl

/-- Network-size scaling law for the infection rate (`SIS.tex:215`):
$\beta_n = n^{-1} \bar{\beta}$. -/
noncomputable def scaledInfectionRate (βBar : ℝ) (n : ℕ) : ℝ := (n : ℝ)⁻¹ * βBar
theorem scaledInfectionRate_def (βBar : ℝ) (n : ℕ) :
    scaledInfectionRate βBar n = (n : ℝ)⁻¹ * βBar := by unfold scaledInfectionRate; rfl
theorem scaledInfectionRate_nonneg {βBar : ℝ} (hβ : 0 ≤ βBar) (n : ℕ) :
    0 ≤ scaledInfectionRate βBar n := by rw [scaledInfectionRate_def]; positivity
theorem mul_scaledInfectionRate {n : ℕ} (hn : 0 < n) (βBar : ℝ) :
    (n : ℝ) * scaledInfectionRate βBar n = βBar := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [scaledInfectionRate_def, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]

/-- Integral sample-path evolution of the aggregate function $V$ driven by continuous drift $f$,
arrival jump increments $\Delta^{(a)}$, and departure jump increments $\Delta^{(d)}$
(`\label{eq:SDE_arrivals_departures}`, `SIS.tex:222–225`). -/
noncomputable def openSisAggregateTrajectory (V₀ : ℝ) (f : ℝ → ℝ)
    (Na Nd : ℝ → ℕ) (jumpA jumpD : ℕ → ℝ) (t : ℝ) : ℝ :=
  V₀ + (∫ τ in (0 : ℝ)..t, f τ) +
    (∑ k ∈ Finset.range (Na t), jumpA k) + (∑ k ∈ Finset.range (Nd t), jumpD k)
theorem openSisAggregateTrajectory_def (V₀ : ℝ) (f : ℝ → ℝ)
    (Na Nd : ℝ → ℕ) (jumpA jumpD : ℕ → ℝ) (t : ℝ) :
    openSisAggregateTrajectory V₀ f Na Nd jumpA jumpD t =
      V₀ + (∫ τ in (0 : ℝ)..t, f τ) +
        (∑ k ∈ Finset.range (Na t), jumpA k) + (∑ k ∈ Finset.range (Nd t), jumpD k) := by
  unfold openSisAggregateTrajectory; rfl
@[simp] theorem openSisAggregateTrajectory_zero (V₀ : ℝ) (f : ℝ → ℝ)
    (Na Nd : ℝ → ℕ) (jumpA jumpD : ℕ → ℝ) (hNa : Na 0 = 0) (hNd : Nd 0 = 0) :
    openSisAggregateTrajectory V₀ f Na Nd jumpA jumpD 0 = V₀ := by
  rw [openSisAggregateTrajectory_def]; simp [hNa, hNd]

end OpenNetworkEvents

/-! ### Section III: Open-Network SIS Piecewise-Deterministic Markov Process -/

section OpenSisPDMP

/-- Normalized quadratic aggregate function
$V(\mathcal{V}, x) = \frac{1}{|\mathcal{V}|} \sum_{i \in \mathcal{V}} x_i^2$ (`SIS.tex:148, 220`).
-/
noncomputable def openAggregateV {α : Type*} (V : Finset α) (x : α → ℝ) : ℝ :=
  (1 / (V.card : ℝ)) * ∑ i ∈ V, (x i) ^ 2
theorem openAggregateV_def {α : Type*} (V : Finset α) (x : α → ℝ) :
    openAggregateV V x = (1 / (V.card : ℝ)) * ∑ i ∈ V, (x i) ^ 2 := by unfold openAggregateV; rfl
theorem openAggregateV_fin_univ {n : ℕ} (x : Fin n → ℝ) :
    openAggregateV (Finset.univ : Finset (Fin n)) x = aggregateV x := by
  rw [openAggregateV_def, aggregateV_def, Finset.card_univ, Fintype.card_fin]
theorem openAggregateV_nonneg {α : Type*} (V : Finset α) (x : α → ℝ) :
    0 ≤ openAggregateV V x := by
  rw [openAggregateV_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem openAggregateV_mem_Icc {α : Type*} {V : Finset α} (hV : V.Nonempty)
    {x : α → ℝ} (hx : ∀ i ∈ V, x i ∈ Icc (0 : ℝ) 1) : openAggregateV V x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨openAggregateV_nonneg V x, ?_⟩
  rw [openAggregateV_def, one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hV.card_pos), mul_one]
  calc ∑ i ∈ V, (x i) ^ 2
      ≤ ∑ _i ∈ V, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
        have h0 := (hx i hi).1; have h1 := (hx i hi).2; nlinarith
    _ = (V.card : ℝ) := by simp
theorem openAggregateV_eq_aggregateV_orderIso (V : Finset ℕ) (x : ℕ → ℝ) :
    openAggregateV V x = aggregateV (fun i : Fin V.card ↦ x (V.orderIsoOfFin rfl i).1) := by
  rw [openAggregateV_def, aggregateV_def]; congr 1
  have h1 := Fintype.sum_equiv (V.orderIsoOfFin rfl).toEquiv
    (fun i : Fin V.card ↦ (x (V.orderIsoOfFin rfl i).1) ^ 2)
    (fun a : {a : ℕ // a ∈ V} ↦ (x a.1) ^ 2) fun _ ↦ rfl
  rw [h1, Finset.sum_coe_sort V fun a ↦ (x a) ^ 2]

/-- State space of the open-network SIS PDMP (`SIS.tex:178–232`): `((V, nextId, E), x)` recording
active agents `V`, next fresh ID `nextId`, active loopless edges `E`, and probabilities `x`. -/
abbrev OpenSisState : Type := (Finset ℕ × ℕ × Finset (Sym2 ℕ)) × (ℕ → ℝ)

/-- Active agent set $\mathcal{V}(t)$ of an open-network SIS state. -/
def openSisAgents (st : OpenSisState) : Finset ℕ := st.1.1
@[simp] theorem openSisAgents_apply (st : OpenSisState) : openSisAgents st = st.1.1 := by
  unfold openSisAgents; rfl
/-- Next fresh agent identifier of an open-network SIS state. -/
def openSisNextId (st : OpenSisState) : ℕ := st.1.2.1
@[simp] theorem openSisNextId_apply (st : OpenSisState) : openSisNextId st = st.1.2.1 := by
  unfold openSisNextId; rfl
/-- Active undirected edge set $\mathcal{E}(t)$ of an open-network SIS state. -/
def openSisEdges (st : OpenSisState) : Finset (Sym2 ℕ) := st.1.2.2
@[simp] theorem openSisEdges_apply (st : OpenSisState) : openSisEdges st = st.1.2.2 := by
  unfold openSisEdges; rfl
/-- Infection probability profile $x(t)$ of an open-network SIS state. -/
def openSisProb (st : OpenSisState) : ℕ → ℝ := st.2
@[simp] theorem openSisProb_apply (st : OpenSisState) : openSisProb st = st.2 := by
  unfold openSisProb; rfl

/-- Valid state invariant of the open-network SIS process: nonempty agent set, active IDs below
`nextId`, loopless edges on active agents, and infection probabilities in $[0, 1]$. -/
def openSisInvariant : Set OpenSisState :=
  {st | (openSisAgents st).Nonempty ∧ (∀ j ∈ openSisAgents st, j < openSisNextId st) ∧
    (∀ e ∈ openSisEdges st, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ openSisAgents st) ∧
    (∀ i : ℕ, openSisProb st i ∈ Icc (0 : ℝ) 1)}
theorem openSisInvariant_def :
    openSisInvariant =
      {st : OpenSisState | (openSisAgents st).Nonempty ∧
        (∀ j ∈ openSisAgents st, j < openSisNextId st) ∧
        (∀ e ∈ openSisEdges st, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ openSisAgents st) ∧
        (∀ i : ℕ, openSisProb st i ∈ Icc (0 : ℝ) 1)} := by unfold openSisInvariant; rfl
@[simp] theorem mem_openSisInvariant {st : OpenSisState} :
    st ∈ openSisInvariant ↔
      (openSisAgents st).Nonempty ∧ (∀ j ∈ openSisAgents st, j < openSisNextId st) ∧
      (∀ e ∈ openSisEdges st, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ openSisAgents st) ∧
      (∀ i : ℕ, openSisProb st i ∈ Icc (0 : ℝ) 1) := by unfold openSisInvariant; rfl

theorem measurableSet_openSisInvariant : MeasurableSet openSisInvariant := by
  let D : Set (Finset ℕ × ℕ × Finset (Sym2 ℕ)) :=
    {d | d.1.Nonempty ∧ (∀ j ∈ d.1, j < d.2.1) ∧ (∀ e ∈ d.2.2, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ d.1)}
  have hEq : openSisInvariant =
      (Prod.fst ⁻¹' D) ∩ ⋂ i : ℕ, (fun st : OpenSisState ↦ st.2 i) ⁻¹' Icc (0 : ℝ) 1 := by
    ext st; simp only [D, mem_openSisInvariant, mem_inter_iff, mem_preimage, mem_iInter,
      Set.mem_ofPred_eq]; tauto
  rw [hEq]
  exact (MeasurableSet.of_discrete.preimage measurable_fst).inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage ((measurable_pi_apply i).comp measurable_snd))

/-- Induced symmetric $\{0, 1\}$-valued adjacency matrix of `E` on `V` ordered by
`V.orderIsoOfFin rfl`. -/
def openSisAdjMatrix (V : Finset ℕ) (E : Finset (Sym2 ℕ)) :
    Matrix (Fin V.card) (Fin V.card) ℝ :=
  Matrix.of fun i j ↦
    if i ≠ j ∧ s((V.orderIsoOfFin rfl i).1, (V.orderIsoOfFin rfl j).1) ∈ E then (1 : ℝ) else 0
theorem openSisAdjMatrix_def (V : Finset ℕ) (E : Finset (Sym2 ℕ)) :
    openSisAdjMatrix V E = Matrix.of fun i j ↦
      if i ≠ j ∧ s((V.orderIsoOfFin rfl i).1, (V.orderIsoOfFin rfl j).1) ∈ E
      then (1 : ℝ) else 0 := by unfold openSisAdjMatrix; rfl
theorem openSisAdjMatrix_nonneg (V : Finset ℕ) (E : Finset (Sym2 ℕ)) (i j : Fin V.card) :
    0 ≤ openSisAdjMatrix V E i j := by
  rw [openSisAdjMatrix_def, Matrix.of_apply]; split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Lift a `Fin V.card`-indexed active-agent vector back to `ℕ → ℝ`, keeping inactive coordinates
equal to `x`. -/
def openSisLiftProb (V : Finset ℕ) (x : ℕ → ℝ) (y : Fin V.card → ℝ) (a : ℕ) : ℝ :=
  if h : a ∈ V then y ((V.orderIsoOfFin rfl).symm ⟨a, h⟩) else x a
@[simp] theorem openSisLiftProb_apply (V : Finset ℕ) (x : ℕ → ℝ) (y : Fin V.card → ℝ) (a : ℕ) :
    openSisLiftProb V x y a =
      if h : a ∈ V then y ((V.orderIsoOfFin rfl).symm ⟨a, h⟩) else x a := by
  unfold openSisLiftProb; rfl

private lemma openSisLiftProb_orderIso (V : Finset ℕ) (x : ℕ → ℝ) (y : Fin V.card → ℝ)
    (i : Fin V.card) : openSisLiftProb V x y (V.orderIsoOfFin rfl i).1 = y i := by
  rw [openSisLiftProb_apply]; split_ifs with h
  · exact congrArg y ((V.orderIsoOfFin rfl).symm_apply_apply i)
  · exact absurd (V.orderIsoOfFin rfl i).2 h

private lemma openSisLiftProb_self (V : Finset ℕ) (x : ℕ → ℝ) :
    openSisLiftProb V x (fun i : Fin V.card ↦ x (V.orderIsoOfFin rfl i).1) = x := by
  funext a; rw [openSisLiftProb_apply]; split_ifs with h
  · exact congrArg (fun z : {b : ℕ // b ∈ V} ↦ x z.1)
      ((V.orderIsoOfFin rfl).apply_symm_apply ⟨a, h⟩)
  · rfl

/-- Continuous inter-jump open-network SIS flow (`SIS.tex:180, 215`): holds `(V, nextId, E)` fixed
and evolves active agents via `sisFlow` with $\beta_{|V|} = |V|^{-1}\bar{\beta}$,
$\delta_{|V|} = \bar{\delta}$. -/
noncomputable def openSisFlow (βBar δBar τ : ℝ) (st : OpenSisState) : OpenSisState :=
  (st.1, openSisLiftProb (openSisAgents st) (openSisProb st)
    (sisFlow (openSisAdjMatrix (openSisAgents st) (openSisEdges st))
      (scaledInfectionRate βBar (openSisAgents st).card)
      (scaledRecoveryRate δBar (openSisAgents st).card)
      τ (fun i : Fin (openSisAgents st).card ↦
        openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1)))
theorem openSisFlow_def (βBar δBar τ : ℝ) (st : OpenSisState) :
    openSisFlow βBar δBar τ st =
      (st.1, openSisLiftProb (openSisAgents st) (openSisProb st)
        (sisFlow (openSisAdjMatrix (openSisAgents st) (openSisEdges st))
          (scaledInfectionRate βBar (openSisAgents st).card)
          (scaledRecoveryRate δBar (openSisAgents st).card)
          τ (fun i : Fin (openSisAgents st).card ↦
            openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1))) := by
  unfold openSisFlow; rfl

theorem openSisFlow_zero {βBar δBar : ℝ} (hβ : 0 ≤ βBar) (hδ : 0 ≤ δBar)
    {st : OpenSisState} (hst : st ∈ openSisInvariant) : openSisFlow βBar δBar 0 st = st := by
  have hxV : (fun i : Fin (openSisAgents st).card ↦
      openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1) ∈
      unitCube (openSisAgents st).card :=
    mem_unitCube.mpr fun i ↦ (mem_openSisInvariant.mp hst).2.2.2 _
  rw [openSisFlow_def,
    sisFlow_zero (openSisAdjMatrix_nonneg (openSisAgents st) (openSisEdges st))
      (scaledInfectionRate_nonneg hβ (openSisAgents st).card) (by simpa using hδ) hxV,
    openSisLiftProb_self]
  exact Prod.ext rfl (openSisProb_apply st)

theorem openSisFlow_mem_invariant {βBar δBar : ℝ} (hβ : 0 ≤ βBar) (hδ : 0 ≤ δBar)
    {st : OpenSisState} (hst : st ∈ openSisInvariant) (τ : ℝ) :
    openSisFlow βBar δBar τ st ∈ openSisInvariant := by
  have hst' := mem_openSisInvariant.mp hst
  have hxV : (fun i : Fin (openSisAgents st).card ↦
      openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1) ∈
      unitCube (openSisAgents st).card := mem_unitCube.mpr fun i ↦ hst'.2.2.2 _
  have hflow_mem := sisFlow_mem_unitCube
    (openSisAdjMatrix_nonneg (openSisAgents st) (openSisEdges st))
    (scaledInfectionRate_nonneg hβ (openSisAgents st).card) (by simpa using hδ) hxV τ
  rw [mem_openSisInvariant, openSisFlow_def]
  refine ⟨by simpa only [openSisAgents_apply] using hst'.1,
    by simpa only [openSisAgents_apply, openSisNextId_apply] using hst'.2.1,
    by simpa only [openSisEdges_apply, openSisAgents_apply] using hst'.2.2.1, fun a ↦ ?_⟩
  simp only [openSisProb_apply]
  rw [openSisLiftProb_apply]
  split_ifs with ha
  · exact (mem_unitCube.mp hflow_mem) _
  · exact hst'.2.2.2 a

theorem measurable_openSisFlow (βBar δBar : ℝ) :
    Measurable (Function.uncurry (openSisFlow βBar δBar)) := by
  let e : ℝ × OpenSisState → (Finset ℕ × ℕ × Finset (Sym2 ℕ)) × (ℝ × (ℕ → ℝ)) :=
    fun p ↦ (p.2.1, (p.1, p.2.2))
  have he : Measurable e := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let g : (Finset ℕ × ℕ × Finset (Sym2 ℕ)) × (ℝ × (ℕ → ℝ)) → OpenSisState :=
    fun q ↦ openSisFlow βBar δBar q.2.1 (q.1, q.2.2)
  change Measurable (g ∘ e)
  refine (measurable_from_prod_countable_right fun d ↦ ?_).comp he
  have hrestrict : Measurable (fun p : ℝ × (ℕ → ℝ) ↦
      (p.1, fun i : Fin d.1.card ↦ p.2 (d.1.orderIsoOfFin rfl i).1)) :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_snd)
  have hflow_m := (measurable_sisFlow (openSisAdjMatrix d.1 d.2.2)
    (scaledInfectionRate βBar d.1.card) (scaledRecoveryRate δBar d.1.card)).comp hrestrict
  refine measurable_const.prodMk (Measurable.of_eval fun a ↦ ?_)
  change Measurable fun p : ℝ × (ℕ → ℝ) ↦ (g (d, p)).2 a
  by_cases ha : a ∈ d.1
  · have hEq : (fun p : ℝ × (ℕ → ℝ) ↦ (g (d, p)).2 a) = fun p ↦
        sisFlow (openSisAdjMatrix d.1 d.2.2) (scaledInfectionRate βBar d.1.card)
          (scaledRecoveryRate δBar d.1.card) p.1
          (fun i : Fin d.1.card ↦ p.2 (d.1.orderIsoOfFin rfl i).1)
          ((d.1.orderIsoOfFin rfl).symm ⟨a, ha⟩) :=
      funext fun p ↦ by
        simp only [g, openSisFlow_def, openSisAgents_apply, openSisEdges_apply, openSisProb_apply,
          openSisLiftProb_apply]
        split_ifs; rfl
    rw [hEq]; exact (measurable_pi_apply _).comp hflow_m
  · have hEq : (fun p : ℝ × (ℕ → ℝ) ↦ (g (d, p)).2 a) = fun p ↦ p.2 a :=
      funext fun p ↦ by
        simp only [g, openSisFlow_def, openSisAgents_apply, openSisEdges_apply, openSisProb_apply,
          openSisLiftProb_apply]
        split_ifs; rfl
    rw [hEq]; exact (measurable_pi_apply a).comp measurable_snd

/-- Continuous-time drift of `openAggregateV` along the open-network SIS dynamics
(`\label{eq:SDE_arrivals_departures}`, `SIS.tex:222`). -/
noncomputable def openSisDriftV (βBar δBar : ℝ) (st : OpenSisState) : ℝ :=
  sisDriftV (openSisAdjMatrix (openSisAgents st) (openSisEdges st))
    (scaledInfectionRate βBar (openSisAgents st).card)
    (scaledRecoveryRate δBar (openSisAgents st).card)
    (fun i : Fin (openSisAgents st).card ↦
      openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1)
theorem openSisDriftV_def (βBar δBar : ℝ) (st : OpenSisState) :
    openSisDriftV βBar δBar st =
      sisDriftV (openSisAdjMatrix (openSisAgents st) (openSisEdges st))
        (scaledInfectionRate βBar (openSisAgents st).card)
        (scaledRecoveryRate δBar (openSisAgents st).card)
        (fun i : Fin (openSisAgents st).card ↦
          openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1) := by
  unfold openSisDriftV; rfl

private lemma hasDerivWithinAt_aggregateV_sisFlow {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ aggregateV (sisFlow A β δ u x₀))
      (sisDriftV A β δ (sisFlow A β δ s x₀)) (Ici 0) s := by
  have hflow := hasDerivWithinAt_sisFlow hA hβ hδ hx₀ hs
  have hcoord : ∀ i : Fin n, HasDerivWithinAt (fun u ↦ (sisFlow A β δ u x₀ i) ^ 2)
      (2 * sisFlow A β δ s x₀ i * sisVectorField A β δ (sisFlow A β δ s x₀) i) (Ici 0) s :=
    fun i ↦ by simpa [mul_assoc, pow_one] using ((hasDerivWithinAt_pi.mp hflow) i).fun_pow 2
  have hsum : HasDerivWithinAt (fun u ↦ ∑ i : Fin n, (sisFlow A β δ u x₀ i) ^ 2)
      (∑ i : Fin n, 2 * sisFlow A β δ s x₀ i * sisVectorField A β δ (sisFlow A β δ s x₀) i)
      (Ici 0) s := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hcoord i
  rw [show (fun u ↦ aggregateV (sisFlow A β δ u x₀)) =
      fun u ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (sisFlow A β δ u x₀ i) ^ 2 from
    funext fun u ↦ aggregateV_def _]
  convert hsum.const_mul (1 / (n : ℝ)) using 1
  rw [sisDriftV_eq_two_div_n_dotProduct, dotProduct]
  have h2 : (∑ i : Fin n,
      2 * sisFlow A β δ s x₀ i * sisVectorField A β δ (sisFlow A β δ s x₀) i) =
      2 * ∑ i : Fin n, sisFlow A β δ s x₀ i * sisVectorField A β δ (sisFlow A β δ s x₀) i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2]; ring

private lemma continuous_sisDriftV {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) :
    Continuous (sisDriftV A β δ) := by
  have hvf : Continuous (sisVectorField A β δ) := (contDiff_sisVectorField A β δ).continuous
  rw [show sisDriftV A β δ =
      fun x ↦ (2 / (n : ℝ)) * ∑ i : Fin n, x i * sisVectorField A β δ x i from
    funext fun x ↦ by rw [sisDriftV_eq_two_div_n_dotProduct, dotProduct]]
  have hsum : ∀ s : Finset (Fin n), Continuous (fun x : Fin n → ℝ ↦
      ∑ i ∈ s, x i * sisVectorField A β δ x i) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact ((continuous_apply a).mul ((continuous_apply a).comp hvf)).add ih
  exact continuous_const.mul (hsum Finset.univ)

/-- Jump mark space for the open-network SIS PDMP via Lewis–Shedler uniformization:
`(uType, uDep, θ, edgeBits)` (`SIS.tex:184–213`). -/
abbrev OpenSisMark : Type := ℝ × ℝ × ℝ × (ℕ → Bool)

/-- Probability measure on `OpenSisMark` for Erdős–Rényi edge probability `p` and arrival law `ρ_Θ`.
-/
noncomputable def openSisMarkMeasure (p : unitInterval) (ρ_Θ : Measure ℝ) :
    Measure OpenSisMark :=
  (TauCeti.Probability.uniformMeasure 0 1).prod
    ((TauCeti.Probability.uniformMeasure 0 1).prod (ρ_Θ.prod (bernoulliHomMeasure ℕ p)))
theorem openSisMarkMeasure_def (p : unitInterval) (ρ_Θ : Measure ℝ) :
    openSisMarkMeasure p ρ_Θ =
      (TauCeti.Probability.uniformMeasure 0 1).prod
        ((TauCeti.Probability.uniformMeasure 0 1).prod (ρ_Θ.prod (bernoulliHomMeasure ℕ p))) := by
  unfold openSisMarkMeasure; rfl
instance isProbabilityMeasure_openSisMarkMeasure (p : unitInterval) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ_Θ] : IsProbabilityMeasure (openSisMarkMeasure p ρ_Θ) := by
  rw [openSisMarkMeasure_def]; infer_instance

/-- Arrival thinning probability under `openSisMarkMeasure`: equals $\mu_a / (\mu_a + \mu_d)$. -/
theorem openSisMarkMeasure_real_arrival (p : unitInterval) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ_Θ] {μ_a μ_d : ℝ} (hμa : 0 < μ_a) (hμd : 0 < μ_d) :
    (openSisMarkMeasure p ρ_Θ).real {m : OpenSisMark | m.1 ≤ μ_a / (μ_a + μ_d)} =
      μ_a / (μ_a + μ_d) := by
  let r : ℝ := μ_a / (μ_a + μ_d)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [openSisMarkMeasure_def]
  have hset : {m : OpenSisMark | m.1 ≤ r} = Iic r ×ˢ Set.univ := by ext m; simp
  have hinter : Iic r ∩ Ioc (0 : ℝ) 1 = Ioc 0 r := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hr1⟩⟩
  rw [hset, Measure.real_def, Measure.prod_prod, measure_univ, mul_one,
    TauCeti.Probability.uniformMeasure_apply, hinter]
  simp [Real.volume_Ioc, hr0, r]

/-- Departure thinning probability under `openSisMarkMeasure`: equals $\mu_d / (\mu_a + \mu_d)$. -/
theorem openSisMarkMeasure_real_departure (p : unitInterval) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ_Θ] {μ_a μ_d : ℝ} (hμa : 0 < μ_a) (hμd : 0 < μ_d) :
    (openSisMarkMeasure p ρ_Θ).real {m : OpenSisMark | ¬(m.1 ≤ μ_a / (μ_a + μ_d))} =
      μ_d / (μ_a + μ_d) := by
  let A : Set OpenSisMark := {m | m.1 ≤ μ_a / (μ_a + μ_d)}
  have hA : MeasurableSet A := measurableSet_Iic.preimage measurable_fst
  have hcompl : {m : OpenSisMark | ¬(m.1 ≤ μ_a / (μ_a + μ_d))} = Aᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub hA, openSisMarkMeasure_real_arrival p ρ_Θ hμa hμd]
  field_simp [(by linarith : μ_a + μ_d ≠ 0)]; ring

private noncomputable def openSisDepIdx (V : Finset ℕ) (u : ℝ) (hcard : 1 < V.card) :
    Fin V.card :=
  ⟨min (Nat.floor (max u 0 * (V.card : ℝ))) (V.card - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) zero_lt_one)⟩

/-- Open-network SIS jump map via Lewis–Shedler uniformization (`SIS.tex:184–213`):
arrival (`m.1 ≤ μ_a / (μ_a + μ_d)`), uniform departure (`1 < V.card`), or phantom thinning step
(`V.card ≤ 1`, matching `departureRate μ_d 1 = 0`). -/
noncomputable def openSisJump (μ_a μ_d : ℝ) (st : OpenSisState) (m : OpenSisMark) :
    OpenSisState :=
  if m.1 ≤ μ_a / (μ_a + μ_d) then
    ((arrivalSet (openSisAgents st) (openSisNextId st), openSisNextId st + 1,
      openSisEdges st ∪
        ((openSisAgents st).filter fun k ↦ m.2.2.2 k = true).image
          fun k ↦ s(openSisNextId st, k)),
      Function.update (openSisProb st) (openSisNextId st) m.2.2.1)
  else if hcard : 1 < (openSisAgents st).card then
    let j := ((openSisAgents st).orderIsoOfFin rfl (openSisDepIdx (openSisAgents st) m.2.1 hcard)).1
    ((departureSet (openSisAgents st) j, openSisNextId st,
      (openSisEdges st).filter fun e ↦ j ∉ e), openSisProb st)
  else st

theorem openSisJump_arrival_isArrival (μ_a μ_d : ℝ) {st : OpenSisState}
    (hst : st ∈ openSisInvariant) {m : OpenSisMark} (hm : m.1 ≤ μ_a / (μ_a + μ_d)) :
    IsArrival (openSisAgents st) (openSisAgents (openSisJump μ_a μ_d st m))
      (openSisNextId st) := by
  have hnot : openSisNextId st ∉ openSisAgents st :=
    fun hmem ↦ lt_irrefl _ ((mem_openSisInvariant.mp hst).2.1 _ hmem)
  unfold openSisJump; split_ifs
  rw [isArrival_iff]; exact ⟨hnot, by simp [arrivalSet_def]⟩

theorem openSisJump_departure_isDeparture (μ_a μ_d : ℝ) {st : OpenSisState}
    {m : OpenSisMark} (hm : ¬(m.1 ≤ μ_a / (μ_a + μ_d)))
    (hcard : 1 < (openSisAgents st).card) :
    ∃ j : ℕ, IsDeparture (openSisAgents st) (openSisAgents (openSisJump μ_a μ_d st m)) j := by
  unfold openSisJump; split_ifs
  refine ⟨((openSisAgents st).orderIsoOfFin rfl (openSisDepIdx (openSisAgents st) m.2.1 hcard)).1,
    ?_⟩
  rw [isDeparture_iff]
  exact ⟨((openSisAgents st).orderIsoOfFin rfl _).2, by simp [departureSet_def]⟩

theorem openSisJump_phantom_eq (μ_a μ_d : ℝ) (st : OpenSisState) {m : OpenSisMark}
    (hm : ¬(m.1 ≤ μ_a / (μ_a + μ_d))) (hcard : ¬(1 < (openSisAgents st).card)) :
    openSisJump μ_a μ_d st m = st := by
  unfold openSisJump; split_ifs; rfl

theorem openSisJump_mem_invariant (μ_a μ_d : ℝ) {st : OpenSisState}
    (hst : st ∈ openSisInvariant) {m : OpenSisMark} (hmθ : m.2.2.1 ∈ Icc (0 : ℝ) 1) :
    openSisJump μ_a μ_d st m ∈ openSisInvariant := by
  have hst' := mem_openSisInvariant.mp hst
  unfold openSisJump; split_ifs with harr hcard
  · rw [mem_openSisInvariant]
    refine ⟨⟨openSisNextId st, by simp [arrivalSet_def]⟩, ?_, ?_, ?_⟩
    · intro j hj
      simp only [openSisAgents_apply, arrivalSet_def, Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · simp only [openSisNextId_apply]; omega
      · simpa only [openSisNextId_apply] using Nat.lt_succ_of_lt (hst'.2.1 j hj)
    · intro e he
      simp only [openSisEdges_apply, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
      rcases he with he | ⟨k, ⟨hkV, _⟩, rfl⟩
      · obtain ⟨hnd, hv⟩ := hst'.2.2.1 e he
        refine ⟨hnd, fun v hve ↦ ?_⟩
        simp only [openSisAgents_apply, arrivalSet_def, Finset.mem_insert]
        exact Or.inr (hv v hve)
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr (hst'.2.1 k hkV).ne', fun v hv ↦ ?_⟩
        simp only [Sym2.mem_iff] at hv
        simp only [openSisAgents_apply, arrivalSet_def, Finset.mem_insert]
        rcases hv with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr hkV]
    · intro i; simp only [openSisProb_apply]
      by_cases hi : i = openSisNextId st
      · subst hi; simpa using hmθ
      · rw [Function.update_of_ne hi]; exact hst'.2.2.2 i
  · set j := ((openSisAgents st).orderIsoOfFin rfl
        (openSisDepIdx (openSisAgents st) m.2.1 hcard)).1
    have hjV : j ∈ openSisAgents st :=
      ((openSisAgents st).orderIsoOfFin rfl (openSisDepIdx (openSisAgents st) m.2.1 hcard)).2
    rw [mem_openSisInvariant]
    refine ⟨Finset.card_pos.mp (by rw [openSisAgents_apply, card_departureSet hjV]; omega),
      ?_, ?_, fun i ↦ by simpa only [openSisProb_apply] using hst'.2.2.2 i⟩
    · intro k hk
      simp only [openSisAgents_apply, departureSet_def, Finset.mem_erase] at hk
      simp only [openSisNextId_apply]; exact hst'.2.1 k hk.2
    · intro e he
      simp only [openSisEdges_apply, Finset.mem_filter] at he
      obtain ⟨hnd, hv⟩ := hst'.2.2.1 e he.1
      refine ⟨hnd, fun v hve ↦ ?_⟩
      simp only [openSisAgents_apply, departureSet_def, Finset.mem_erase]
      exact ⟨fun hEq ↦ he.2 (hEq ▸ hve), hv v hve⟩
  · exact hst

theorem measurable_openSisJump (μ_a μ_d : ℝ) :
    Measurable (Function.uncurry (openSisJump μ_a μ_d)) := by
  let e : OpenSisState × OpenSisMark →
      (Finset ℕ × ℕ × Finset (Sym2 ℕ)) × ((ℕ → ℝ) × OpenSisMark) :=
    fun p ↦ (p.1.1, (p.1.2, p.2))
  have he : Measurable e := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let g : (Finset ℕ × ℕ × Finset (Sym2 ℕ)) × ((ℕ → ℝ) × OpenSisMark) → OpenSisState :=
    fun q ↦ openSisJump μ_a μ_d (q.1, q.2.1) q.2.2
  change Measurable (g ∘ e)
  refine (measurable_from_prod_countable_right fun d ↦ ?_).comp he
  have hcond : MeasurableSet {q : (ℕ → ℝ) × OpenSisMark | q.2.1 ≤ μ_a / (μ_a + μ_d)} :=
    measurableSet_Iic.preimage (measurable_fst.comp measurable_snd)
  have hfun : (fun q : (ℕ → ℝ) × OpenSisMark ↦ g (d, q)) =
      fun q ↦ if q.2.1 ≤ μ_a / (μ_a + μ_d) then
        ((arrivalSet d.1 d.2.1, d.2.1 + 1,
          d.2.2 ∪ (d.1.filter fun k ↦ q.2.2.2.2 k = true).image fun k ↦ s(d.2.1, k)),
          Function.update q.1 d.2.1 q.2.2.2.1)
      else if hcard : 1 < d.1.card then
        let j := (d.1.orderIsoOfFin rfl (openSisDepIdx d.1 q.2.2.1 hcard)).1
        ((departureSet d.1 j, d.2.1, d.2.2.filter fun e ↦ j ∉ e), q.1)
      else (d, q.1) := funext fun q ↦ by dsimp only [g]; unfold openSisJump; rfl
  rw [hfun]
  refine Measurable.ite hcond ?_ ?_
  · have hbits : Measurable (fun q : (ℕ → ℝ) × OpenSisMark ↦
        fun k : {a : ℕ // a ∈ d.1} ↦ q.2.2.2.2 k.1) :=
      Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    let mkDisc : ({a : ℕ // a ∈ d.1} → Bool) → Finset ℕ × ℕ × Finset (Sym2 ℕ) := fun b ↦
      (arrivalSet d.1 d.2.1, d.2.1 + 1,
        d.2.2 ∪ (d.1.attach.filter fun k ↦ b k = true).image fun k ↦ s(d.2.1, k.1))
    have hmk_meas : Measurable mkDisc := by
      have : DiscreteMeasurableSpace ({a : ℕ // a ∈ d.1} → Bool) :=
        ⟨fun _ ↦ by rw [measurableSpace_pi_bool_eq_top]; trivial⟩
      exact Measurable.of_discrete
    have hdisc_meas : Measurable (fun q : (ℕ → ℝ) × OpenSisMark ↦
        (arrivalSet d.1 d.2.1, d.2.1 + 1,
          d.2.2 ∪ (d.1.filter fun k ↦ q.2.2.2.2 k = true).image fun k ↦ s(d.2.1, k))) := by
      convert hmk_meas.comp hbits using 1
      funext q; dsimp only [Function.comp_def, mkDisc]; congr 2; ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
        true_and, Subtype.exists]
      exact or_congr_right ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ ↦ ⟨a, h1, h2, h3⟩,
        fun ⟨a, h1, h2, h3⟩ ↦ ⟨a, ⟨h1, h2⟩, h3⟩⟩
    refine hdisc_meas.prodMk (Measurable.of_eval fun i ↦ ?_)
    by_cases hi : i = d.2.1
    · subst hi; simp only [Function.update_self]
      exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
  · by_cases hcard : 1 < d.1.card
    · have hfloor : Measurable (fun q : (ℕ → ℝ) × OpenSisMark ↦
          Nat.floor (max q.2.2.1 0 * (d.1.card : ℝ))) :=
        Nat.measurable_floor.comp
          (((measurable_fst.comp (measurable_snd.comp measurable_snd)).max
            measurable_const).mul_const _)
      let mkDep : ℕ → Finset ℕ × ℕ × Finset (Sym2 ℕ) := fun m ↦
        let idx : Fin d.1.card := ⟨min m (d.1.card - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) zero_lt_one)⟩
        let j := (d.1.orderIsoOfFin rfl idx).1
        (departureSet d.1 j, d.2.1, d.2.2.filter fun e ↦ j ∉ e)
      have hdep_eq : (fun q : (ℕ → ℝ) × OpenSisMark ↦
          if h : 1 < d.1.card then
            let j := (d.1.orderIsoOfFin rfl (openSisDepIdx d.1 q.2.2.1 h)).1
            ((departureSet d.1 j, d.2.1, d.2.2.filter fun e ↦ j ∉ e), q.1)
          else (d, q.1)) =
          fun q ↦ (mkDep (Nat.floor (max q.2.2.1 0 * (d.1.card : ℝ))), q.1) :=
        funext fun q ↦ by split_ifs; rfl
      rw [hdep_eq]; exact ((Measurable.of_discrete (f := mkDep)).comp hfloor).prodMk measurable_fst
    · have hph_eq : (fun q : (ℕ → ℝ) × OpenSisMark ↦
          if h : 1 < d.1.card then
            let j := (d.1.orderIsoOfFin rfl (openSisDepIdx d.1 q.2.2.1 h)).1
            ((departureSet d.1 j, d.2.1, d.2.2.filter fun e ↦ j ∉ e), q.1)
          else (d, q.1)) = fun q ↦ (d, q.1) :=
        funext fun q ↦ by split_ifs; rfl
      rw [hph_eq]; exact measurable_const.prodMk measurable_fst

/-- Canonical probability measure for the open-network SIS PDMP (`SIS.tex:178–232`). -/
noncomputable def openSisMeasure (ρ₀ : Measure OpenSisState) (μ_a μ_d : ℝ)
    (p : unitInterval) (ρ_Θ : Measure ℝ) :
    Measure (PoissonPDMPSample OpenSisState OpenSisMark) :=
  poissonPDMPMeasure ρ₀ (μ_a + μ_d) (openSisMarkMeasure p ρ_Θ)
theorem openSisMeasure_def (ρ₀ : Measure OpenSisState) (μ_a μ_d : ℝ)
    (p : unitInterval) (ρ_Θ : Measure ℝ) :
    openSisMeasure ρ₀ μ_a μ_d p ρ_Θ =
      poissonPDMPMeasure ρ₀ (μ_a + μ_d) (openSisMarkMeasure p ρ_Θ) := by
  unfold openSisMeasure; rfl
instance isProbabilityMeasure_openSisMeasure (ρ₀ : Measure OpenSisState) (μ_a μ_d : ℝ)
    (p : unitInterval) (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ] :
    IsProbabilityMeasure (openSisMeasure ρ₀ μ_a μ_d p ρ_Θ) := by
  rw [openSisMeasure_def]; infer_instance

/-- Continuous-time sample path $X_t(\omega)$ of the open-network SIS PDMP (`SIS.tex:178–232`). -/
noncomputable def openSisTrajectory (βBar δBar μ_a μ_d t : ℝ)
    (ω : PoissonPDMPSample OpenSisState OpenSisMark) : OpenSisState :=
  poissonPDMPTrajectory (openSisFlow βBar δBar) (openSisJump μ_a μ_d) t ω
theorem openSisTrajectory_def (βBar δBar μ_a μ_d t : ℝ)
    (ω : PoissonPDMPSample OpenSisState OpenSisMark) :
    openSisTrajectory βBar δBar μ_a μ_d t ω =
      poissonPDMPTrajectory (openSisFlow βBar δBar) (openSisJump μ_a μ_d) t ω := by
  unfold openSisTrajectory; rfl

/-- Arrival jump increment $\Delta V_k^{(a)}$ at the $(k+1)$-th uniformized jump time. -/
noncomputable def openSisArrivalJumpV (βBar δBar μ_a μ_d : ℝ)
    (ω : PoissonPDMPSample OpenSisState OpenSisMark) (k : ℕ) : ℝ :=
  if (ω.2 k).2.1 ≤ μ_a / (μ_a + μ_d) then
    let stMinus := openSisFlow βBar δBar ((ω.2 k).1 : ℝ)
      (poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω k)
    let stPlus := poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω (k + 1)
    openAggregateV (openSisAgents stPlus) (openSisProb stPlus) -
      openAggregateV (openSisAgents stMinus) (openSisProb stMinus)
  else 0

/-- Departure jump increment $\Delta V_k^{(d)}$ at the $(k+1)$-th uniformized jump time (zero on
arrivals and on phantom thinning steps when $|V| = 1$). -/
noncomputable def openSisDepartureJumpV (βBar δBar μ_a μ_d : ℝ)
    (ω : PoissonPDMPSample OpenSisState OpenSisMark) (k : ℕ) : ℝ :=
  let stMinus := openSisFlow βBar δBar ((ω.2 k).1 : ℝ)
    (poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω k)
  if ¬((ω.2 k).2.1 ≤ μ_a / (μ_a + μ_d)) ∧ 1 < (openSisAgents stMinus).card then
    let stPlus := poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω (k + 1)
    openAggregateV (openSisAgents stPlus) (openSisProb stPlus) -
      openAggregateV (openSisAgents stMinus) (openSisProb stMinus)
  else 0

private lemma ae_openSisMark_theta_mem_Icc (p : unitInterval) (ρ_Θ : Measure ℝ)
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ m ∂openSisMarkMeasure p ρ_Θ, m.2.2.1 ∈ Icc (0 : ℝ) 1 := by
  rw [openSisMarkMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hρΘ))

/-- Almost-sure forward invariance of `openSisInvariant` along the open-network SIS PDMP. -/
theorem ae_openSisTrajectory_invariant (ρ₀ : Measure OpenSisState) (μ_a μ_d : ℝ)
    (p : unitInterval) (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {βBar δBar : ℝ} (hβ : 0 ≤ βBar) (hδ : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ st ∂ρ₀, st ∈ openSisInvariant) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂openSisMeasure ρ₀ μ_a μ_d p ρ_Θ,
      ∀ t : ℝ, 0 ≤ t → openSisTrajectory βBar δBar μ_a μ_d t ω ∈ openSisInvariant := by
  rw [openSisMeasure_def]
  have hψ : ∀ st ∈ openSisInvariant,
      ∀ᵐ m ∂openSisMarkMeasure p ρ_Θ, openSisJump μ_a μ_d st m ∈ openSisInvariant :=
    fun st hst ↦ (ae_openSisMark_theta_mem_Icc p ρ_Θ hρΘ).mono fun m hm ↦
      openSisJump_mem_invariant μ_a μ_d hst hm
  filter_upwards [ae_poissonPDMPTrajectory_mem ρ₀ (μ_a + μ_d) (openSisMarkMeasure p ρ_Θ)
    measurableSet_openSisInvariant (measurable_openSisFlow βBar δBar)
    (measurable_openSisJump μ_a μ_d) hρ₀ (fun st hst τ _ ↦ openSisFlow_mem_invariant hβ hδ hst τ)
    hψ] with ω hω t ht
  rw [openSisTrajectory_def]; exact hω t ht

/-- Almost surely, the open-network aggregate function stays in $[0, 1]$ for all $t \ge 0$. -/
theorem ae_openAggregateV_openSisTrajectory_mem_Icc (ρ₀ : Measure OpenSisState) (μ_a μ_d : ℝ)
    (p : unitInterval) (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {βBar δBar : ℝ} (hβ : 0 ≤ βBar) (hδ : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ st ∂ρ₀, st ∈ openSisInvariant) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂openSisMeasure ρ₀ μ_a μ_d p ρ_Θ,
      ∀ t : ℝ, 0 ≤ t →
        openAggregateV (openSisAgents (openSisTrajectory βBar δBar μ_a μ_d t ω))
          (openSisProb (openSisTrajectory βBar δBar μ_a μ_d t ω)) ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_openSisTrajectory_invariant ρ₀ μ_a μ_d p ρ_Θ hβ hδ hρ₀ hρΘ] with ω hω t ht
  have hinv := mem_openSisInvariant.mp (hω t ht)
  exact openAggregateV_mem_Icc hinv.1 fun i _ ↦ hinv.2.2.2 i

/-- **Exact integral form of `\label{eq:SDE_arrivals_departures}` (`SIS.tex:222–225`)**:
almost surely along the open-network SIS PDMP, for all $t \ge 0$, $V(\mathcal{V}(t), x(t))$ equals
its initial value plus the continuous SIS drift integral plus the arrival and departure jump sums
(with phantom thinning jumps contributing $0$). -/
theorem ae_openSisTrajectory_pathwise_decomp (ρ₀ : Measure OpenSisState) (μ_a μ_d : ℝ)
    (p : unitInterval) (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {βBar δBar : ℝ} (hβ : 0 ≤ βBar) (hδ : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ st ∂ρ₀, st ∈ openSisInvariant) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂openSisMeasure ρ₀ μ_a μ_d p ρ_Θ,
      ∀ t : ℝ, 0 ≤ t →
        openAggregateV (openSisAgents (openSisTrajectory βBar δBar μ_a μ_d t ω))
          (openSisProb (openSisTrajectory βBar δBar μ_a μ_d t ω)) =
          openSisAggregateTrajectory
            (openAggregateV (openSisAgents (openSisTrajectory βBar δBar μ_a μ_d 0 ω))
              (openSisProb (openSisTrajectory βBar δBar μ_a μ_d 0 ω)))
            (fun s ↦ openSisDriftV βBar δBar (openSisTrajectory βBar δBar μ_a μ_d s ω))
            (fun s ↦ poissonPDMPCount ω s)
            (fun s ↦ poissonPDMPCount ω s)
            (openSisArrivalJumpV βBar δBar μ_a μ_d ω)
            (openSisDepartureJumpV βBar δBar μ_a μ_d ω) t := by
  rw [openSisMeasure_def]
  have hψ : ∀ st ∈ openSisInvariant,
      ∀ᵐ m ∂openSisMarkMeasure p ρ_Θ, openSisJump μ_a μ_d st m ∈ openSisInvariant :=
    fun st hst ↦ (ae_openSisMark_theta_mem_Icc p ρ_Θ hρΘ).mono fun m hm ↦
      openSisJump_mem_invariant μ_a μ_d hst hm
  filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ (μ_a + μ_d)
      (openSisMarkMeasure p ρ_Θ),
    ae_poissonPDMPPostJump_mem ρ₀ (μ_a + μ_d) (openSisMarkMeasure p ρ_Θ)
      measurableSet_openSisInvariant (measurable_openSisFlow βBar δBar)
      (measurable_openSisJump μ_a μ_d) hρ₀
      (fun st hst τ _ ↦ openSisFlow_mem_invariant hβ hδ hst τ) hψ] with ω ⟨hmono, htend⟩ hY t ht
  let f : OpenSisState → ℝ := fun st ↦ openAggregateV (openSisAgents st) (openSisProb st)
  have hf_flow : ∀ st u, f (openSisFlow βBar δBar u st) =
      aggregateV (sisFlow (openSisAdjMatrix (openSisAgents st) (openSisEdges st))
        (scaledInfectionRate βBar (openSisAgents st).card)
        (scaledRecoveryRate δBar (openSisAgents st).card) u
        (fun i : Fin (openSisAgents st).card ↦
          openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1)) := fun st u ↦ by
    dsimp only [f]; rw [openSisFlow_def, openAggregateV_eq_aggregateV_orderIso]
    exact congrArg aggregateV (funext fun i ↦ openSisLiftProb_orderIso _ _ _ i)
  have hDf_flow : ∀ st u, openSisDriftV βBar δBar (openSisFlow βBar δBar u st) =
      sisDriftV (openSisAdjMatrix (openSisAgents st) (openSisEdges st))
        (scaledInfectionRate βBar (openSisAgents st).card)
        (scaledRecoveryRate δBar (openSisAgents st).card)
        (sisFlow (openSisAdjMatrix (openSisAgents st) (openSisEdges st))
          (scaledInfectionRate βBar (openSisAgents st).card)
          (scaledRecoveryRate δBar (openSisAgents st).card) u
          (fun i : Fin (openSisAgents st).card ↦
            openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1)) := fun st u ↦ by
    rw [openSisDriftV_def, openSisFlow_def]
    exact congrArg (sisDriftV _ _ _) (funext fun i ↦ openSisLiftProb_orderIso _ _ _ i)
  have hdecomp := poissonPDMPTrajectory_pathwise_decomp
    (Φ := openSisFlow βBar δBar) (ψ := openSisJump μ_a μ_d)
    (S := openSisInvariant) (f := f) (Df := openSisDriftV βBar δBar)
    hmono htend (fun st hst ↦ openSisFlow_zero hβ hδ hst) hY
    (fun st hst s hs ↦ by
      have hxV : (fun i : Fin (openSisAgents st).card ↦
          openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1) ∈
          unitCube (openSisAgents st).card :=
        mem_unitCube.mpr fun i ↦ (mem_openSisInvariant.mp hst).2.2.2 _
      rw [show (fun u ↦ f (openSisFlow βBar δBar u st)) = _ from funext (hf_flow st), hDf_flow st s]
      exact hasDerivWithinAt_aggregateV_sisFlow
        (openSisAdjMatrix_nonneg _ _) (scaledInfectionRate_nonneg hβ _) (by simpa using hδ) hxV hs)
    (fun st hst τ _ ↦ by
      have hxV : (fun i : Fin (openSisAgents st).card ↦
          openSisProb st ((openSisAgents st).orderIsoOfFin rfl i).1) ∈
          unitCube (openSisAgents st).card :=
        mem_unitCube.mpr fun i ↦ (mem_openSisInvariant.mp hst).2.2.2 _
      rw [show (fun u ↦ openSisDriftV βBar δBar (openSisFlow βBar δBar u st)) = _ from
        funext (hDf_flow st)]
      have hjoint := continuousOn_sisFlow
        (openSisAdjMatrix_nonneg (openSisAgents st) (openSisEdges st))
        (scaledInfectionRate_nonneg hβ (openSisAgents st).card)
        (by simpa [scaledRecoveryRate_apply] using hδ :
          0 ≤ scaledRecoveryRate δBar (openSisAgents st).card)
      exact ((continuous_sisDriftV _ _ _).comp_continuousOn
        (hjoint.comp (continuousOn_id.prodMk continuousOn_const)
          (s := uIcc 0 τ) fun u _ ↦ ⟨Set.mem_univ u, hxV⟩)).intervalIntegrable)
    ht
  have hjump_split : ∀ k : ℕ,
      f (poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω (k + 1)) -
        f (openSisFlow βBar δBar ((ω.2 k).1 : ℝ)
          (poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω k)) =
      openSisArrivalJumpV βBar δBar μ_a μ_d ω k +
        openSisDepartureJumpV βBar δBar μ_a μ_d ω k := by
    intro k
    set stMinus := openSisFlow βBar δBar ((ω.2 k).1 : ℝ)
      (poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω k)
    set stPlus := poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω (k + 1)
    unfold openSisArrivalJumpV openSisDepartureJumpV
    change f stPlus - f stMinus =
      (if (ω.2 k).2.1 ≤ μ_a / (μ_a + μ_d) then f stPlus - f stMinus else 0) +
      (if ¬((ω.2 k).2.1 ≤ μ_a / (μ_a + μ_d)) ∧ 1 < (openSisAgents stMinus).card
        then f stPlus - f stMinus else 0)
    by_cases harr : (ω.2 k).2.1 ≤ μ_a / (μ_a + μ_d)
    · simp [harr]
    · by_cases hcard : 1 < (openSisAgents stMinus).card
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h harr,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨harr, hcard⟩ h, zero_add]
      · have hph : stPlus = stMinus := by
          dsimp only [stPlus, stMinus]
          rw [poissonPDMPPostJump_succ, openSisJump_phantom_eq μ_a μ_d _ harr hcard]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h harr,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hcard, hph, sub_self, add_zero]
  rw [openSisAggregateTrajectory_def]
  simp only [openSisTrajectory_def]
  have hsum :
      (∑ k ∈ Finset.range (poissonPDMPCount ω t),
        (f (poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω (k + 1)) -
          f (openSisFlow βBar δBar ((ω.2 k).1 : ℝ)
            (poissonPDMPPostJump (openSisFlow βBar δBar) (openSisJump μ_a μ_d) ω k)))) =
      (∑ k ∈ Finset.range (poissonPDMPCount ω t), openSisArrivalJumpV βBar δBar μ_a μ_d ω k) +
      (∑ k ∈ Finset.range (poissonPDMPCount ω t),
        openSisDepartureJumpV βBar δBar μ_a μ_d ω k) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hjump_split k
  dsimp only [f] at hdecomp hsum
  linarith

end OpenSisPDMP

/-! ### Section IV: Expected Erdős–Rényi Network $\bar{A}$ and Largest Eigenvalue -/

section ExpectedNetwork

variable {n₀ : ℕ}

/-- All-ones vector $\mathds{1}_{n_0} \in \mathbb{R}^{n_0}$ (`SIS.tex:244`). -/
def onesVec (n₀ : ℕ) : Fin n₀ → ℝ := fun _ ↦ 1
theorem onesVec_def (n₀ : ℕ) : onesVec n₀ = fun _ ↦ 1 := by unfold onesVec; rfl
@[simp] theorem onesVec_apply (i : Fin n₀) : onesVec n₀ i = 1 := by unfold onesVec; rfl
@[simp] theorem dotProduct_onesVec_self : onesVec n₀ ⬝ᵥ onesVec n₀ = (n₀ : ℝ) := by
  simp [dotProduct]

/-- All-ones matrix $\mathds{1}_{n_0} \mathds{1}_{n_0}^T \in \mathbb{R}^{n_0 \times n_0}$
(`SIS.tex:244`). -/
def allOnesMatrix (n₀ : ℕ) : Matrix (Fin n₀) (Fin n₀) ℝ := Matrix.of fun _ _ ↦ 1
theorem allOnesMatrix_def (n₀ : ℕ) :
    allOnesMatrix n₀ = Matrix.of fun _ _ ↦ 1 := by unfold allOnesMatrix; rfl
@[simp] theorem allOnesMatrix_apply (i j : Fin n₀) : allOnesMatrix n₀ i j = 1 := by
  unfold allOnesMatrix; rfl

/-- Expected Erdős–Rényi adjacency matrix
$\bar{A} = p(\mathds{1}_{n_0} \mathds{1}_{n_0}^T - I_{n_0})$ (`SIS.tex:244`). -/
def expectedAdjacency (n₀ : ℕ) (p : ℝ) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  p • (allOnesMatrix n₀ - (1 : Matrix (Fin n₀) (Fin n₀) ℝ))
theorem expectedAdjacency_def (n₀ : ℕ) (p : ℝ) :
    expectedAdjacency n₀ p = p • (allOnesMatrix n₀ - (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) := by
  unfold expectedAdjacency; rfl
theorem expectedAdjacency_apply (n₀ : ℕ) (p : ℝ) (i j : Fin n₀) :
    expectedAdjacency n₀ p i j = if i = j then 0 else p := by
  rw [expectedAdjacency_def, Matrix.smul_apply, Matrix.sub_apply, allOnesMatrix_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Canonical Erdős–Rényi expected adjacency matrix** (`SIS.tex:244`):
the entrywise expectation of `G.adjMatrix ℝ` under `erdosRenyiMeasure (Fin n₀) p` equals
`expectedAdjacency n₀ p`. -/
theorem integral_erdosRenyiMeasure_adjMatrix (n₀ : ℕ) (p : unitInterval) (i j : Fin n₀) :
    (∫ G : SimpleGraph (Fin n₀),
      @SimpleGraph.adjMatrix ℝ (Fin n₀) G (Classical.decRel G.Adj) _ _ i j
      ∂erdosRenyiMeasure (Fin n₀) p) = expectedAdjacency n₀ (p : ℝ) i j := by
  classical
  rw [expectedAdjacency_apply]
  by_cases hij : i = j
  · subst hij
    have hz : ∀ G : SimpleGraph (Fin n₀),
        @SimpleGraph.adjMatrix ℝ (Fin n₀) G (Classical.decRel G.Adj) _ _ i i = 0 := fun G ↦ by
      simp [SimpleGraph.adjMatrix_apply]
    simp_rw [hz]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    let S : Finset (Fin n₀) := {i, j}
    let A : Set (SimpleGraph (Fin n₀)) := {G | G.IsClique (S : Set (Fin n₀))}
    have hA_meas : MeasurableSet A := by
      have htop := SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n₀)
      change @MeasurableSet _ inferInstance A; rw [htop]; trivial
    have hind : ∀ G : SimpleGraph (Fin n₀),
        @SimpleGraph.adjMatrix ℝ (Fin n₀) G (Classical.decRel G.Adj) _ _ i j =
          A.indicator (1 : SimpleGraph (Fin n₀) → ℝ) G := by
      intro G
      have hiff : G ∈ A ↔ G.Adj i j := by
        simp only [A, Set.mem_ofPred_eq, S, Finset.coe_insert, Finset.coe_singleton,
          SimpleGraph.isClique_iff, Set.Pairwise]
        refine ⟨fun h ↦ h (by simp) (by simp) hij, fun hadj u hu v hv huv ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl huv
      rw [SimpleGraph.adjMatrix_apply, Set.indicator]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mpr h1) h2
      · exact absurd (hiff.mp h2) h1
      · rfl
    simp_rw [hind]
    rw [integral_indicator_one hA_meas, erdosRenyiMeasure_real_isClique (Fin n₀) p S,
      Finset.card_pair hij]
    norm_num

/-- The expected adjacency matrix $\bar{A}$ is symmetric. -/
theorem expectedAdjacency_isSymm (n₀ : ℕ) (p : ℝ) : (expectedAdjacency n₀ p).IsSymm := by
  ext i j; simp [expectedAdjacency_apply, eq_comm]

/-- The expected adjacency matrix $\bar{A}$ is Hermitian over $\mathbb{R}$. -/
theorem expectedAdjacency_isHermitian (n₀ : ℕ) (p : ℝ) :
    (expectedAdjacency n₀ p).IsHermitian := by
  rw [isHermitian_iff_isSymm]; exact expectedAdjacency_isSymm n₀ p

/-- For $p \ge 0$, all entries of $\bar{A}$ are non-negative. -/
theorem expectedAdjacency_nonneg (n₀ : ℕ) {p : ℝ} (hp : 0 ≤ p) (i j : Fin n₀) :
    0 ≤ expectedAdjacency n₀ p i j := by
  rw [expectedAdjacency_apply]; split_ifs <;> [exact le_rfl; exact hp]

/-- The all-ones vector $\mathds{1}_{n_0}$ is an eigenvector of $\bar{A}$ with eigenvalue
$p(n_0 - 1)$ (`SIS.tex:399`). -/
theorem expectedAdjacency_mulVec_onesVec (n₀ : ℕ) (p : ℝ) :
    expectedAdjacency n₀ p *ᵥ onesVec n₀ = (p * ((n₀ : ℝ) - 1)) • onesVec n₀ := by
  ext i
  have hall : (allOnesMatrix n₀ *ᵥ onesVec n₀) i = (n₀ : ℝ) := by simp [mulVec, dotProduct]
  simp only [expectedAdjacency_def, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    Pi.smul_apply, hall, onesVec_apply, smul_eq_mul, mul_one]

/-- Quadratic form of $\bar{A}$:
$x^T \bar{A} x = p \left( (\sum_i x_i)^2 - \sum_i x_i^2 \right)$. -/
theorem dotProduct_expectedAdjacency_mulVec (n₀ : ℕ) (p : ℝ) (x : Fin n₀ → ℝ) :
    x ⬝ᵥ (expectedAdjacency n₀ p *ᵥ x) = p * ((∑ i : Fin n₀, x i) ^ 2 - (x ⬝ᵥ x)) := by
  have hall : x ⬝ᵥ (allOnesMatrix n₀ *ᵥ x) = (∑ i : Fin n₀, x i) ^ 2 := by
    simp only [dotProduct, mulVec, allOnesMatrix_apply, one_mul, ← Finset.sum_mul, sq]
  simp only [expectedAdjacency_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hall]

/-- Upper bound on the quadratic form of $\bar{A}$ for $p \ge 0$ by Cauchy–Schwarz. -/
theorem dotProduct_expectedAdjacency_mulVec_le (n₀ : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (x : Fin n₀ → ℝ) :
    x ⬝ᵥ (expectedAdjacency n₀ p *ᵥ x) ≤ p * ((n₀ : ℝ) - 1) * (x ⬝ᵥ x) := by
  rw [dotProduct_expectedAdjacency_mulVec]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n₀)))
    (fun _ ↦ (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hdot : (∑ i : Fin n₀, (x i) ^ 2) = x ⬝ᵥ x := by simp [dotProduct, sq]
  rw [hdot] at hcs
  calc p * ((∑ i : Fin n₀, x i) ^ 2 - (x ⬝ᵥ x))
      ≤ p * (((n₀ : ℝ) - 1) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (by linarith) hp
    _ = p * ((n₀ : ℝ) - 1) * (x ⬝ᵥ x) := by ring

/-- **Largest eigenvalue of the expected Erdős–Rényi adjacency matrix** (`SIS.tex:399, 504`):
for $n_0 \ge 1$ and $p \ge 0$, $\bar{\lambda}_1 = p(n_0 - 1)$. -/
theorem maxEigenvalue_expectedAdjacency [NeZero n₀] {p : ℝ} (hp : 0 ≤ p) :
    (expectedAdjacency_isHermitian n₀ p).maxEigenvalue = p * ((n₀ : ℝ) - 1) := by
  apply le_antisymm
  · obtain ⟨v, hv_norm, hv_eig⟩ :=
      exists_unit_dotProduct_mulVec_eq_maxEigenvalue (expectedAdjacency_isHermitian n₀ p)
    have hle := dotProduct_expectedAdjacency_mulVec_le n₀ hp v
    rw [hv_eig, hv_norm, mul_one] at hle; exact hle
  · have hray :=
      (expectedAdjacency_isHermitian n₀ p).dotProduct_le_maxEigenvalue_mul (onesVec n₀)
    rw [expectedAdjacency_mulVec_onesVec, dotProduct_smul, dotProduct_onesVec_self,
      smul_eq_mul] at hray
    exact le_of_mul_le_mul_right hray (Nat.cast_pos.mpr (NeZero.pos n₀))

end ExpectedNetwork

/-! ### Section IV: Agent Replacements and Expected Aggregate Jump (Proposition 2) -/

section ReplacementJumps

variable {n₀ : ℕ}

/-- **Definition 3 (Replacement)** (`SIS.tex:248–254`):
replacing agent $j \in \{1, \ldots, n_0\}$ in state $x^-$ with new infection probability $b$. -/
def replaceAgent (xMinus : Fin n₀ → ℝ) (j : Fin n₀) (b : ℝ) : Fin n₀ → ℝ :=
  Function.update xMinus j b
theorem replaceAgent_def (xMinus : Fin n₀ → ℝ) (j : Fin n₀) (b : ℝ) :
    replaceAgent xMinus j b = Function.update xMinus j b := by unfold replaceAgent; rfl
@[simp] theorem replaceAgent_self (xMinus : Fin n₀ → ℝ) (j : Fin n₀) (b : ℝ) :
    replaceAgent xMinus j b j = b := by rw [replaceAgent_def]; simp
@[simp] theorem replaceAgent_of_ne (xMinus : Fin n₀ → ℝ) {i j : Fin n₀} (b : ℝ) (hij : i ≠ j) :
    replaceAgent xMinus j b i = xMinus i := by rw [replaceAgent_def]; simp [hij]

/-- Relational specification of a replacement event (`SIS.tex:248–254`). -/
def IsReplacement (xMinus xPlus : Fin n₀ → ℝ) (j : Fin n₀) (b : ℝ) : Prop :=
  xPlus = replaceAgent xMinus j b ∧ xMinus j ≠ b
@[simp] theorem isReplacement_iff (xMinus xPlus : Fin n₀ → ℝ) (j : Fin n₀) (b : ℝ) :
    IsReplacement xMinus xPlus j b ↔
      xPlus = Function.update xMinus j b ∧ xMinus j ≠ b := by
  unfold IsReplacement replaceAgent; rfl

/-- Replacing an agent preserves membership in $[0, 1]^{n_0}$. -/
theorem replaceAgent_mem_Icc {xMinus : Fin n₀ → ℝ}
    (hx : ∀ i : Fin n₀, xMinus i ∈ Icc (0 : ℝ) 1) (j : Fin n₀)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (i : Fin n₀) :
    replaceAgent xMinus j b i ∈ Icc (0 : ℝ) 1 := by
  by_cases hij : i = j
  · subst hij; simpa using hb
  · simpa [replaceAgent_of_ne xMinus b hij] using hx i

/-- Exact change of $\sum_{k=1}^{n_0} x_k^2$ under replacement (`SIS.tex:274`). -/
theorem sum_sq_replaceAgent (xMinus : Fin n₀ → ℝ) (j : Fin n₀) (b : ℝ) :
    (∑ k : Fin n₀, (replaceAgent xMinus j b k) ^ 2) =
      (∑ k : Fin n₀, (xMinus k) ^ 2) - (xMinus j) ^ 2 + b ^ 2 := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n₀))
    (fun k ↦ (replaceAgent xMinus j b k) ^ 2) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n₀))
    (fun k ↦ (xMinus k) ^ 2) (Finset.mem_univ j)
  have herase :
      (∑ k ∈ Finset.univ.erase j, (replaceAgent xMinus j b k) ^ 2) =
        ∑ k ∈ Finset.univ.erase j, (xMinus k) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [replaceAgent_of_ne xMinus b (Finset.ne_of_mem_erase hk)]
  rw [replaceAgent_self, herase] at h1; linarith

/-- Pointwise change of $V(x)$ under replacement (`SIS.tex:274, 440`). -/
theorem aggregateV_replaceAgent (xMinus : Fin n₀ → ℝ) (j : Fin n₀) (b : ℝ) :
    aggregateV (replaceAgent xMinus j b) =
      aggregateV xMinus + b ^ 2 / (n₀ : ℝ) - (xMinus j) ^ 2 / (n₀ : ℝ) := by
  simp only [aggregateV_def, sum_sq_replaceAgent]; ring

/-- Conditional expectation of $V(x^+)$ given $(x^-, \theta)$ under uniform selection
(`SIS.tex:273–277`). -/
theorem condExp_aggregateV_replaceAgent (hn₀ : 0 < n₀) (xMinus : Fin n₀ → ℝ) (θ : ℝ) :
    (1 / (n₀ : ℝ)) * (∑ i : Fin n₀, aggregateV (replaceAgent xMinus i θ)) =
      aggregateV xMinus - (1 / (n₀ : ℝ)) * aggregateV xMinus + θ ^ 2 / (n₀ : ℝ) := by
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  simp_rw [aggregateV_replaceAgent]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  rw [show (∑ i : Fin n₀, (xMinus i) ^ 2) / (n₀ : ℝ) = aggregateV xMinus by
    rw [aggregateV_def, one_div_mul_eq_div]]
  field_simp [hn']; ring

/-- Integral of `aggregateV (replaceAgent xMinus j θ)` under `uniformOn Set.univ` on `Fin n₀`. -/
theorem integral_uniformOn_aggregateV_replaceAgent (hn₀ : 0 < n₀)
    (xMinus : Fin n₀ → ℝ) (θ : ℝ) :
    (∫ j, aggregateV (replaceAgent xMinus j θ) ∂uniformOn (Set.univ : Set (Fin n₀))) =
      aggregateV xMinus - (1 / (n₀ : ℝ)) * aggregateV xMinus + θ ^ 2 / (n₀ : ℝ) := by
  rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul, ← one_div]
  exact condExp_aggregateV_replaceAgent hn₀ xMinus θ

private lemma measurable_aggregateV (n : ℕ) : Measurable (aggregateV (n := n)) := by
  rw [show (aggregateV (n := n)) = fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2 from
    funext aggregateV_def]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)

/-- **Proposition 2 (Replacement)** (`\label{prop:E_V_jumps}`, `\label{eq:V_plus_epidemics}`,
`SIS.tex:264–280`):
for a uniformly distributed replaced agent $J \in \mathrm{Fin}\, n_0$ independent of $x^-$ and an
arriving infection probability $\Theta \in L^2(P)$ with mean $m$ and variance $\sigma^2$,
$$\mathbb{E}[V(x(t^+))] - \mathbb{E}[V(x(t^-))] =
  \frac{1}{n_0} \left( \sigma^2 + m^2 - \mathbb{E}[V(x(t^-))] \right).$$ -/
theorem prop_E_V_jumps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hn₀ : 0 < n₀)
    {xMinus : Ω → Fin n₀ → ℝ} (hx_meas : AEMeasurable xMinus P)
    (hx_int : Integrable (fun ω ↦ aggregateV (xMinus ω)) P)
    {J : Ω → Fin n₀} (hJ_law : HasLaw J (uniformOn (Set.univ : Set (Fin n₀))) P)
    (hxJ_indep : IndepFun xMinus J P)
    {Θ : Ω → ℝ} (hΘ : MemLp Θ 2 P) :
    let m : ℝ := ∫ ω, Θ ω ∂P
    let σSq : ℝ := variance Θ P
    (∫ ω, aggregateV (replaceAgent (xMinus ω) (J ω) (Θ ω)) ∂P) -
      (∫ ω, aggregateV (xMinus ω) ∂P) =
      (1 / (n₀ : ℝ)) * (σSq + m ^ 2 - ∫ ω, aggregateV (xMinus ω) ∂P) := by
  intro m σSq
  have : Nonempty (Fin n₀) := ⟨⟨0, hn₀⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n₀))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hpoint : ∀ ω : Ω,
      aggregateV (replaceAgent (xMinus ω) (J ω) (Θ ω)) =
        aggregateV (xMinus ω) + (Θ ω) ^ 2 / (n₀ : ℝ) - (xMinus ω (J ω)) ^ 2 / (n₀ : ℝ) :=
    fun ω ↦ aggregateV_replaceAgent (xMinus ω) (J ω) (Θ ω)
  let g : (Fin n₀ → ℝ) × Fin n₀ → ℝ := fun q ↦ (q.1 q.2) ^ 2 / (n₀ : ℝ)
  have hg_meas : Measurable g :=
    measurable_from_prod_countable_left fun j ↦ ((measurable_pi_apply j).pow_const 2).div_const _
  have hpair_meas : AEMeasurable (fun ω ↦ (xMinus ω, J ω)) P :=
    hx_meas.prodMk hJ_law.aemeasurable
  have hg_int_P : Integrable (fun ω ↦ (xMinus ω (J ω)) ^ 2 / (n₀ : ℝ)) P := by
    refine hx_int.mono' (hg_meas.comp_aemeasurable hpair_meas).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), aggregateV_def, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (xMinus ω i)) (Finset.mem_univ (J ω)))
      (Nat.cast_nonneg n₀)
  have hmap_prod : P.map (fun ω ↦ (xMinus ω, J ω)) =
      (P.map xMinus).prod (uniformOn (Set.univ : Set (Fin n₀))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx_meas hJ_law.aemeasurable).mp hxJ_indep,
      hJ_law.map_eq]
  have : IsProbabilityMeasure (P.map xMinus) :=
    (Measure.isProbabilityMeasure_map_iff hx_meas).mpr inferInstance
  have hg_int_prod : Integrable g ((P.map xMinus).prod (uniformOn (Set.univ : Set (Fin n₀)))) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hpair_meas).mpr hg_int_P
  have hcoord_eval : (∫ ω, (xMinus ω (J ω)) ^ 2 / (n₀ : ℝ) ∂P) =
      (1 / (n₀ : ℝ)) * ∫ ω, aggregateV (xMinus ω) ∂P := by
    have h1 : (∫ ω, (xMinus ω (J ω)) ^ 2 / (n₀ : ℝ) ∂P) =
        ∫ q, g q ∂((P.map xMinus).prod (uniformOn (Set.univ : Set (Fin n₀)))) := by
      rw [← hmap_prod, integral_map hpair_meas hg_meas.aestronglyMeasurable]
    rw [h1, integral_prod g hg_int_prod]
    have hinner : ∀ x : Fin n₀ → ℝ,
        (∫ j, g (x, j) ∂uniformOn (Set.univ : Set (Fin n₀))) = (1 / (n₀ : ℝ)) * aggregateV x := by
      intro x; dsimp only [g]
      rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.sum_div, aggregateV_def]; ring
    simp_rw [hinner]
    rw [integral_const_mul, integral_map hx_meas (measurable_aggregateV n₀).aestronglyMeasurable]
  have hΘ_sq_int : Integrable (fun ω ↦ (Θ ω) ^ 2 / (n₀ : ℝ)) P :=
    hΘ.integrable_sq.div_const (n₀ : ℝ)
  have hadd_int : Integrable (fun ω ↦ aggregateV (xMinus ω) + (Θ ω) ^ 2 / (n₀ : ℝ)) P :=
    hx_int.add hΘ_sq_int
  simp_rw [hpoint]
  rw [integral_sub hadd_int hg_int_P, integral_add hx_int hΘ_sq_int, integral_div, hcoord_eval]
  have hvar : σSq = (∫ ω, (Θ ω) ^ 2 ∂P) - m ^ 2 := by
    dsimp only [σSq, m]; simpa [Pi.pow_apply] using variance_eq_sub hΘ
  have h2 : (∫ ω, (Θ ω) ^ 2 ∂P) = σSq + m ^ 2 := by linarith
  rw [h2]; ring

end ReplacementJumps

/-! ### Subsection IV-A: Pure Replacements ($\dot{x}(t) = 0$) and Proposition 3 -/

section PureReplacements

variable {n₀ : ℕ}

/-- Sample-path pure-jump telescoping identity (`SIS.tex:303–315`). -/
theorem pureReplacement_telescoping (Vseq : ℕ → ℝ) (N : ℕ) :
    Vseq 0 + (∑ k ∈ Finset.range N, (Vseq (k + 1) - Vseq k)) = Vseq N := by
  rw [Finset.sum_range_sub]; ring

/-- Closed-form expected aggregate function under pure replacements
(`\label{eq:pure_jumps}`, `SIS.tex:328`). -/
noncomputable def pureReplacementExpectedV (V₀ σSq m μ : ℝ) (n₀ : ℕ) (t : ℝ) : ℝ :=
  (V₀ - σSq - m ^ 2) * Real.exp (-(μ / (n₀ : ℝ)) * t) + (σSq + m ^ 2)
theorem pureReplacementExpectedV_def (V₀ σSq m μ : ℝ) (n₀ : ℕ) (t : ℝ) :
    pureReplacementExpectedV V₀ σSq m μ n₀ t =
      (V₀ - σSq - m ^ 2) * Real.exp (-(μ / (n₀ : ℝ)) * t) + (σSq + m ^ 2) := by
  unfold pureReplacementExpectedV; rfl
@[simp] theorem pureReplacementExpectedV_zero (V₀ σSq m μ : ℝ) (n₀ : ℕ) :
    pureReplacementExpectedV V₀ σSq m μ n₀ 0 = V₀ := by
  rw [pureReplacementExpectedV_def]; simp

/-- `pureReplacementExpectedV` satisfies the pure-replacement ODE (`SIS.tex:337`). -/
theorem hasDerivAt_pureReplacementExpectedV (V₀ σSq m μ : ℝ) (n₀ : ℕ) (t : ℝ) :
    HasDerivAt (pureReplacementExpectedV V₀ σSq m μ n₀)
      (-(μ / (n₀ : ℝ)) * pureReplacementExpectedV V₀ σSq m μ n₀ t +
        (μ / (n₀ : ℝ)) * (σSq + m ^ 2)) t := by
  rw [show pureReplacementExpectedV V₀ σSq m μ n₀ = _ from
    funext (pureReplacementExpectedV_def V₀ σSq m μ n₀)]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(μ / (n₀ : ℝ)) * s))
      (Real.exp (-(μ / (n₀ : ℝ)) * t) * (-(μ / (n₀ : ℝ)))) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-(μ / (n₀ : ℝ)))).exp
  convert (hexp.const_mul (V₀ - σSq - m ^ 2)).add_const (σSq + m ^ 2) using 1; ring

/-- Mark probability measure `(uniformOn Set.univ).prod ρ_Θ` on `Fin n₀ × ℝ`
(`\label{ass:replacement_poisson_process}`). -/
noncomputable def replacementMarkMeasure (n₀ : ℕ) (ρ_Θ : Measure ℝ) : Measure (Fin n₀ × ℝ) :=
  (uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ
theorem replacementMarkMeasure_def (n₀ : ℕ) (ρ_Θ : Measure ℝ) :
    replacementMarkMeasure n₀ ρ_Θ = (uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ := by
  unfold replacementMarkMeasure; rfl
instance isProbabilityMeasure_replacementMarkMeasure [NeZero n₀] (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ_Θ] : IsProbabilityMeasure (replacementMarkMeasure n₀ ρ_Θ) := by
  have : Nonempty (Fin n₀) := ⟨⟨0, NeZero.pos n₀⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n₀))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [replacementMarkMeasure_def]; infer_instance

/-- Replacement jump kernel `(x, (j, θ)) ↦ replaceAgent x j θ`. -/
def replacementJump (x : Fin n₀ → ℝ) (m : Fin n₀ × ℝ) : Fin n₀ → ℝ := replaceAgent x m.1 m.2
theorem replacementJump_def (x : Fin n₀ → ℝ) (m : Fin n₀ × ℝ) :
    replacementJump x m = replaceAgent x m.1 m.2 := by unfold replacementJump; rfl

theorem measurable_replacementJump :
    Measurable (Function.uncurry (replacementJump (n₀ := n₀))) := by
  let e : (Fin n₀ → ℝ) × (Fin n₀ × ℝ) → Fin n₀ × ((Fin n₀ → ℝ) × ℝ) :=
    fun p ↦ (p.2.1, (p.1, p.2.2))
  have he : Measurable e := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let g : Fin n₀ × ((Fin n₀ → ℝ) × ℝ) → Fin n₀ → ℝ := fun q ↦ replaceAgent q.2.1 q.1 q.2.2
  have hcomp : Function.uncurry (replacementJump (n₀ := n₀)) = g ∘ e :=
    funext fun ⟨x, j, θ⟩ ↦ replacementJump_def x (j, θ)
  rw [hcomp]
  refine (measurable_from_prod_countable_right fun j ↦ ?_).comp he
  refine Measurable.of_eval fun i ↦ ?_
  dsimp only [g]
  by_cases hij : i = j
  · subst hij; simpa [replaceAgent_self] using measurable_snd
  · simp only [replaceAgent_of_ne _ _ hij]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Canonical probability measure for the pure-replacement Poisson PDMP (`SIS.tex:289–340`). -/
noncomputable def pureReplacementMeasure (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ) :
    Measure (PoissonPDMPSample (Fin n₀ → ℝ) (Fin n₀ × ℝ)) :=
  poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)
theorem pureReplacementMeasure_def (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ) :
    pureReplacementMeasure ρ₀ μ ρ_Θ = poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) := by
  unfold pureReplacementMeasure; rfl
instance isProbabilityMeasure_pureReplacementMeasure [NeZero n₀] (ρ₀ : Measure (Fin n₀ → ℝ))
    (μ : ℝ) (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ] :
    IsProbabilityMeasure (pureReplacementMeasure ρ₀ μ ρ_Θ) := by
  rw [pureReplacementMeasure_def]; infer_instance

/-- Continuous-time sample path $x(t, \omega)$ of the pure-replacement PDMP (`SIS.tex:297–340`). -/
noncomputable def pureReplacementTrajectory (t : ℝ)
    (ω : PoissonPDMPSample (Fin n₀ → ℝ) (Fin n₀ × ℝ)) : Fin n₀ → ℝ :=
  poissonPDMPTrajectory (fun _ x ↦ x) replacementJump t ω
theorem pureReplacementTrajectory_def (t : ℝ)
    (ω : PoissonPDMPSample (Fin n₀ → ℝ) (Fin n₀ × ℝ)) :
    pureReplacementTrajectory t ω =
      poissonPDMPTrajectory (fun _ x ↦ x) replacementJump t ω := by
  unfold pureReplacementTrajectory; rfl

private lemma memLp_id_two_of_ae_Icc (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ]
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) : MemLp (id : ℝ → ℝ) 2 ρ_Θ := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [hρΘ] with θ hθ
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hθ.1]; exact hθ.2

/-- Almost-sure $[0, 1]^{n_0}$-invariance of the pure-replacement PDMP trajectory. -/
theorem ae_pureReplacementTrajectory_mem_unitCube [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂pureReplacementMeasure ρ₀ μ ρ_Θ,
      ∀ t : ℝ, 0 ≤ t → pureReplacementTrajectory t ω ∈ unitCube n₀ := by
  rw [pureReplacementMeasure_def]
  have hψ : ∀ x ∈ unitCube n₀,
      ∀ᵐ m ∂replacementMarkMeasure n₀ ρ_Θ, replacementJump x m ∈ unitCube n₀ := fun x hx ↦ by
    rw [replacementMarkMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hρΘ] with m hm
    rw [replacementJump_def, mem_unitCube]
    exact replaceAgent_mem_Icc (mem_unitCube.mp hx) m.1 hm
  filter_upwards [ae_poissonPDMPTrajectory_mem ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)
    (measurableSet_unitCube n₀) measurable_snd measurable_replacementJump hρ₀
    (fun x hx _ _ ↦ hx) hψ] with ω hω t ht
  rw [pureReplacementTrajectory_def]; exact hω t ht

/-- **Exact pure-replacement Dynkin ODE** (`\label{eq:ODE_jump_system}`, `SIS.tex:321–337`):
for all $t \ge 0$, $\frac{d}{dt} \mathbb{E}[V(x(t))] = -\frac{\mu}{n_0}\mathbb{E}[V(x(t))] +
\frac{\mu}{n_0}(\sigma^2 + m^2)$. -/
theorem hasDerivWithinAt_integral_aggregateV_pureReplacement [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ ω, aggregateV (pureReplacementTrajectory s ω) ∂pureReplacementMeasure ρ₀ μ ρ_Θ)
      (-(μ / (n₀ : ℝ)) *
          (∫ ω, aggregateV (pureReplacementTrajectory t ω) ∂pureReplacementMeasure ρ₀ μ ρ_Θ) +
        (μ / (n₀ : ℝ)) * (variance id ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2))
      (Ici 0) t := by
  have hn₀ : 0 < n₀ := NeZero.pos n₀
  have : Nonempty (Fin n₀) := ⟨⟨0, hn₀⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n₀))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hΘ_lp : MemLp (id : ℝ → ℝ) 2 ρ_Θ := memLp_id_two_of_ae_Icc ρ_Θ hρΘ
  have hΘ_sq : Integrable (fun θ : ℝ ↦ θ ^ 2) ρ_Θ := hΘ_lp.integrable_sq
  have hψ : ∀ x ∈ unitCube n₀,
      ∀ᵐ m ∂replacementMarkMeasure n₀ ρ_Θ, replacementJump x m ∈ unitCube n₀ := fun x hx ↦ by
    rw [replacementMarkMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hρΘ] with m hm
    rw [replacementJump_def, mem_unitCube]
    exact replaceAgent_mem_Icc (mem_unitCube.mp hx) m.1 hm
  have hbound : ∀ x ∈ unitCube n₀, ‖aggregateV x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    have hmem := aggregateV_mem_Icc hn₀ (mem_unitCube.mp hx)
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
  have hdynkin := hasDerivWithinAt_integral_poissonPDMPTrajectory_pureJump
    ρ₀ hμ (replacementMarkMeasure n₀ ρ_Θ) (measurableSet_unitCube n₀) measurable_replacementJump
    hρ₀ hψ (measurable_aggregateV n₀) hbound ht
  have hinner : ∀ x : Fin n₀ → ℝ,
      (∫ m, (aggregateV (replacementJump x m) - aggregateV x) ∂replacementMarkMeasure n₀ ρ_Θ) =
        (1 / (n₀ : ℝ)) * (variance id ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2 - aggregateV x) := by
    intro x; rw [replacementMarkMeasure_def]
    have hdiff : ∀ m : Fin n₀ × ℝ,
        aggregateV (replacementJump x m) - aggregateV x =
          m.2 ^ 2 / (n₀ : ℝ) - (x m.1) ^ 2 / (n₀ : ℝ) := fun m ↦ by
      rw [replacementJump_def, aggregateV_replaceAgent]; ring
    simp_rw [hdiff]
    have hint1 : Integrable (fun m : Fin n₀ × ℝ ↦ m.2 ^ 2 / (n₀ : ℝ))
        ((uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ) :=
      (hΘ_sq.div_const (n₀ : ℝ)).comp_snd (uniformOn (Set.univ : Set (Fin n₀)))
    have hint2 : Integrable (fun m : Fin n₀ × ℝ ↦ (x m.1) ^ 2 / (n₀ : ℝ))
        ((uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ) := by
      simpa [Finset.coe_univ] using
        (Finset.integrable_uniformOn_finset Finset.univ
          (fun j : Fin n₀ ↦ (x j) ^ 2 / (n₀ : ℝ))).comp_fst ρ_Θ
    have hint_sub : Integrable (fun m : Fin n₀ × ℝ ↦ m.2 ^ 2 / (n₀ : ℝ) - (x m.1) ^ 2 / (n₀ : ℝ))
        ((uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ) := hint1.sub hint2
    rw [integral_prod _ hint_sub]
    have hslice : ∀ j : Fin n₀,
        (∫ θ, (θ ^ 2 / (n₀ : ℝ) - (x j) ^ 2 / (n₀ : ℝ)) ∂ρ_Θ) =
          (∫ θ, θ ^ 2 ∂ρ_Θ) / (n₀ : ℝ) - (x j) ^ 2 / (n₀ : ℝ) := fun j ↦ by
      rw [integral_sub (hΘ_sq.div_const _) (integrable_const _), integral_div,
        integral_const, probReal_univ, one_smul]
    simp_rw [hslice]
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_div]
    have hsum : (∑ j : Fin n₀, (x j) ^ 2) / (n₀ : ℝ) = aggregateV x := by
      rw [aggregateV_def, one_div_mul_eq_div]
    have hvar : variance (id : ℝ → ℝ) ρ_Θ = (∫ θ, θ ^ 2 ∂ρ_Θ) - (∫ θ, θ ∂ρ_Θ) ^ 2 := by
      simpa [Pi.pow_apply] using variance_eq_sub hΘ_lp
    have hsq : (∫ θ, θ ^ 2 ∂ρ_Θ) = variance (id : ℝ → ℝ) ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2 := by linarith
    have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
    rw [hsum, hsq]; field_simp [hn']
  simp_rw [hinner] at hdynkin
  have hX_meas := (measurable_aggregateV n₀).comp
    (measurable_poissonPDMPTrajectory (Φ := fun _ x ↦ x) measurable_snd
      measurable_replacementJump t)
  have hX_int : Integrable
      (fun ω ↦ aggregateV (poissonPDMPTrajectory (fun _ x ↦ x) replacementJump t ω))
      (poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)) :=
    Integrable.of_bound hX_meas.aestronglyMeasurable 1
      ((ae_poissonPDMPTrajectory_mem ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)
        (measurableSet_unitCube n₀) measurable_snd measurable_replacementJump hρ₀
        (fun x hx _ _ ↦ hx) hψ).mono fun ω hω ↦ hbound _ (hω t ht))
  rw [integral_const_mul, integral_sub (integrable_const _) hX_int, integral_const,
    probReal_univ, one_smul] at hdynkin
  have hfn : (fun s ↦ ∫ ω, aggregateV (pureReplacementTrajectory s ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ) =
      fun s ↦ ∫ ω, aggregateV (poissonPDMPTrajectory (fun _ x ↦ x) replacementJump s ω)
        ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) :=
    funext fun s ↦ by simp only [pureReplacementTrajectory_def, pureReplacementMeasure_def]
  rw [hfn]
  convert hdynkin using 1
  simp only [pureReplacementTrajectory_def, pureReplacementMeasure_def]; ring

/-- **Proposition 3 (Pure replacement process)** (`\label{prop:aggregate_function_replacements}`,
`\label{eq:pure_jumps}`, `\label{eq:ODE_jump_system}`, `SIS.tex:325–340`):
for the genuine pure-replacement Poisson PDMP (`pureReplacementTrajectory`,
`pureReplacementMeasure ρ₀ μ ρ_Θ`) with rate $\mu > 0$, initial law $\rho_0$ on $[0, 1]^{n_0}$,
and replacement law $\rho_\Theta$ on $[0, 1]$,
$$\mathbb{E}[V(x(t))] = (V_0 - \sigma^2 - m^2) e^{-\frac{\mu}{n_0} t} + (\sigma^2 + m^2)$$
for all $t \ge 0$. -/
theorem prop_aggregate_function_replacements [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ t : ℝ, 0 ≤ t →
      (∫ ω, aggregateV (pureReplacementTrajectory t ω) ∂pureReplacementMeasure ρ₀ μ ρ_Θ) =
        pureReplacementExpectedV (∫ x₀, aggregateV x₀ ∂ρ₀)
          (variance id ρ_Θ) (∫ θ, θ ∂ρ_Θ) μ n₀ t := by
  intro t ht
  let P := pureReplacementMeasure ρ₀ μ ρ_Θ
  let u : ℝ → ℝ := fun s ↦ ∫ ω, aggregateV (pureReplacementTrajectory s ω) ∂P
  let r : ℝ := μ / (n₀ : ℝ)
  let d : ℝ := variance id ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2
  let w : ℝ → ℝ := fun s ↦ Real.exp (r * s) * (u s - d)
  have hw_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w 0 (Ici 0) s := fun s hs ↦ by
    have hu := hasDerivWithinAt_integral_aggregateV_pureReplacement ρ₀ hμ ρ_Θ hρ₀ hρΘ hs
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (r * τ)) (Real.exp (r * s) * r) (Ici 0) s :=
      ((by simpa using (hasDerivAt_id s).const_mul r :
        HasDerivAt (fun τ ↦ r * τ) r s).exp).hasDerivWithinAt
    convert hexp.mul (hu.sub_const d) using 1
    dsimp only [u, r, d, P]; ring
  have hw_const : w t = w 0 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hw_deriv s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hw_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]; simp)
    ht self_mem_Ici
  have hu0 : u 0 = ∫ x₀, aggregateV x₀ ∂ρ₀ := by
    dsimp only [u, P]; rw [pureReplacementMeasure_def]
    have hmp := measurePreserving_fst_poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)
    have hcongr :
        (∫ ω, aggregateV (pureReplacementTrajectory 0 ω)
            ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)) =
          ∫ ω, aggregateV ω.1 ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) :=
      integral_congr_ae ((ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ
        (replacementMarkMeasure n₀ ρ_Θ)).mono fun ω ⟨hmono, htend⟩ ↦ by
        dsimp only; rw [pureReplacementTrajectory_def, poissonPDMPTrajectory_zero hmono htend rfl])
    rw [hcongr, ← integral_map measurable_fst.aemeasurable
      (measurable_aggregateV n₀).aestronglyMeasurable, hmp.map_eq]
  have hmul : Real.exp (r * t) * (u t - d) = u 0 - d := hw_const.trans (by simp [w])
  have hut : u t - d = Real.exp (-r * t) * (u 0 - d) := by
    calc u t - d = Real.exp (-r * t) * (Real.exp (r * t) * (u t - d)) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-r * t) * (u 0 - d) := by rw [hmul]
  rw [pureReplacementExpectedV_def]
  change u t = _
  rw [hu0] at hut; dsimp only [r, d] at hut; linarith

/-- Discrete $k$-step expected aggregate recurrence under repeated replacements. -/
theorem discrete_replacement_expectation_iter (hn₀ : 0 < n₀) {EV : ℕ → ℝ} {σSq m : ℝ}
    (hstep : ∀ k : ℕ, EV (k + 1) - EV k = (1 / (n₀ : ℝ)) * (σSq + m ^ 2 - EV k)) (k : ℕ) :
    EV k = (EV 0 - σSq - m ^ 2) * (1 - 1 / (n₀ : ℝ)) ^ k + (σSq + m ^ 2) := by
  have _hn : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := hstep k
    have hnext : EV (k + 1) = (1 - 1 / (n₀ : ℝ)) * EV k + (1 / (n₀ : ℝ)) * (σSq + m ^ 2) := by
      linarith
    rw [hnext, ih, pow_succ]; ring

/-- **Asymptotic expected value under pure replacements**
(`\label{eq:asymptotic_aggregate_only_replacements}`, `SIS.tex:344`). -/
theorem tendsto_expectation_pure_replacements (hn₀ : 0 < n₀) {μ : ℝ} (hμ : 0 < μ)
    (V₀ σSq m : ℝ) :
    Tendsto (pureReplacementExpectedV V₀ σSq m μ n₀) atTop (𝓝 (σSq + m ^ 2)) := by
  rw [show pureReplacementExpectedV V₀ σSq m μ n₀ = _ from
    funext (pureReplacementExpectedV_def V₀ σSq m μ n₀)]
  have hr : -(μ / (n₀ : ℝ)) < 0 := neg_neg_of_pos (div_pos hμ (Nat.cast_pos.mpr hn₀))
  have hexp : Tendsto (fun t ↦ Real.exp (-(μ / (n₀ : ℝ)) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)
  have hmul : Tendsto (fun t ↦ (V₀ - σSq - m ^ 2) * Real.exp (-(μ / (n₀ : ℝ)) * t))
      atTop (𝓝 0) := by simpa using hexp.const_mul (V₀ - σSq - m ^ 2)
  simpa using hmul.add_const (σSq + m ^ 2)

/-- **Asymptotic expected aggregate limit directly on the pure-replacement PDMP**
(`\label{eq:asymptotic_aggregate_only_replacements}`, `SIS.tex:344`). -/
theorem tendsto_expectation_pure_replacements_process [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    Tendsto
      (fun t ↦ ∫ ω, aggregateV (pureReplacementTrajectory t ω) ∂pureReplacementMeasure ρ₀ μ ρ_Θ)
      atTop (𝓝 (variance id ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2)) := by
  refine (tendsto_expectation_pure_replacements (NeZero.pos n₀) hμ
    (∫ x₀, aggregateV x₀ ∂ρ₀) (variance id ρ_Θ) (∫ θ, θ ∂ρ_Θ)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (prop_aggregate_function_replacements ρ₀ hμ ρ_Θ hρ₀ hρΘ t ht).symm

end PureReplacements

end Papers.arxiv_2403_16727
