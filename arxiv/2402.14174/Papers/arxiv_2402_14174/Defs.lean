module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Kullback–Leibler Regularized Dynamic Games and Feedback Nash Equilibrium

Core definitions for discrete-time finite-horizon Kullback–Leibler regularized dynamic games
(*KLGame*) and dynamic-programming Feedback Nash Equilibrium (*FBNE*) from Lidard et al.,
*Blending Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v3`).

Stochastic feedback policies are represented on canonical `ProbabilityTheory.Kernel` Markov
kernels, joint action profiles via `MeasureTheory.Measure.pi`, and Kullback–Leibler divergence via
`InformationTheory.klDiv`. Extended-real dynamic-programming evaluation (`EReal`) guards both
non-integrable trajectories and infinite Kullback–Leibler divergences (`klDiv = ∞`) against
totalized-zero truncation while agreeing with Bochner expectations on integrable finite-KL
policies.

## Main declarations

* `Papers.arxiv_2402_14174.KLGame`: general $N$-player finite-horizon discrete-time stochastic
  dynamic game with KL regularization against reference Markov kernels.
* `Papers.arxiv_2402_14174.KLGame.ofDeterministic`: specialization to deterministic dynamics
  $x_{t+1} = f_t(x_t, u_t)$.
* `Papers.arxiv_2402_14174.IsMarkovPolicy`: stagewise Markov kernel property for a time-varying
  feedback policy.
* `Papers.arxiv_2402_14174.jointActionMeasure`: independent product measure
  $\prod_{j} \pi_t^j(\cdot \mid x_t)$ of stage feedback kernels at state $x_t$.
* `Papers.arxiv_2402_14174.klPenalty`: extended-real stage KL regularization term
  $\lambda^i D_{\mathrm{KL}}(\mu \,\|\, \nu)$ (`0` when $\lambda^i = 0$, `⊤` when
  $\lambda^i > 0$ and `klDiv μ ν = ∞`).
* `Papers.arxiv_2402_14174.stagePolicyStep`, `Papers.arxiv_2402_14174.policyValue`,
  `Papers.arxiv_2402_14174.totalCost`: backward dynamic-programming cost-to-go $V_t^i(\pi, x)$
  and initial-distribution expected total cost $J^i(\pi)$ in `EReal`.
* `Papers.arxiv_2402_14174.IsFeedbackNashEquilibrium`: subgame-perfect Feedback Nash Equilibrium
  over admissible feedback policy sets, together with its bridge
  `IsFeedbackNashEquilibrium.isNashEquilibriumOn_totalCost` to `GameTheory.IsNashEquilibriumOn`.
* `Papers.arxiv_2402_14174.bellmanActionValue`: stage action-value (Q-value) function
  $\mathcal{Q}_t^i(x, u) = l_t^i(x, u) + \mathbb{E}_d[V'(f_t(x, u, d))]$.

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 15–42: `KLGame`, `KLGame.ofDeterministic`, `klPenalty`,
    `policyValue`, `totalCost`.
  * Lines 51–56 (Definition 1, Feedback Nash Equilibrium): `IsFeedbackNashEquilibrium`,
    `IsFeedbackNashEquilibrium.isNashEquilibriumOn_totalCost`.
  * Lines 200–208: `bellmanActionValue`.

## Formalization notes

None in this module (see `README.md#formalization-notes` for statement repairs in downstream
modules).
-/

public section

open GameTheory InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_14174

/-! ### 1. General Discrete-Time KLGame and Dynamic-Programming Evaluation -/

/-- A discrete-time finite-horizon $N$-player dynamic game with Kullback–Leibler policy
regularization (*KLGame*) over player index type `ι`, planning horizon `T` (stages
`0, …, T` indexed by `Fin (T + 1)`), state space `X`, player control spaces `U i`, and stage
disturbance space `D`. -/
@[ext]
structure KLGame (ι : Type*) (T : ℕ) (X : Type*) [MeasurableSpace X]
    (U : ι → Type*) [∀ i, MeasurableSpace (U i)] (D : Type*) [MeasurableSpace D] where
  /-- Initial state distribution $P_{x_0}$. -/
  initLaw : Measure X
  /-- Discrete-time state transition map $x_{t+1} = f_t(x_t, u_t, d_t)$. -/
  dyn : Fin (T + 1) → X → (∀ j, U j) → D → X
  /-- Exogenous disturbance distribution $P_{d_t}$ at stage $t$. -/
  distLaw : Fin (T + 1) → Measure D
  /-- Nominal stage cost $l_t^i(x_t, u_t)$ of player $i$ at stage $t$. -/
  stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ
  /-- Reference stochastic feedback policy $\tilde{\pi}_t^i(\cdot \mid x_t)$ of player $i$. -/
  refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)
  /-- Nonnegative KL regularization weight $\lambda^i$ of player $i$. -/
  regWeight : ι → ℝ

/-- Constructor for a deterministic-dynamics `KLGame` governed by $x_{t+1} = f_t(x_t, u_t)$ with
unit disturbance space `PUnit`. -/
noncomputable def KLGame.ofDeterministic {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ) :
    KLGame ι T X U PUnit where
  initLaw := initLaw
  dyn t x u _ := dyn t x u
  distLaw _ := Measure.dirac PUnit.unit
  stageCost := stageCost
  refPolicy := refPolicy
  regWeight := regWeight

@[simp]
lemma KLGame.ofDeterministic_initLaw {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ) :
    (KLGame.ofDeterministic initLaw dyn stageCost refPolicy regWeight).initLaw = initLaw := by
  rfl

@[simp]
lemma KLGame.ofDeterministic_dyn {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ)
    (t : Fin (T + 1)) (x : X) (u : ∀ j, U j) (d : PUnit) :
    (KLGame.ofDeterministic initLaw dyn stageCost refPolicy regWeight).dyn t x u d =
      dyn t x u := by
  rfl

@[simp]
lemma KLGame.ofDeterministic_distLaw {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ) (t : Fin (T + 1)) :
    (KLGame.ofDeterministic initLaw dyn stageCost refPolicy regWeight).distLaw t =
      Measure.dirac PUnit.unit := by
  rfl

@[simp]
lemma KLGame.ofDeterministic_stageCost {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ) :
    (KLGame.ofDeterministic initLaw dyn stageCost refPolicy regWeight).stageCost = stageCost := by
  rfl

@[simp]
lemma KLGame.ofDeterministic_refPolicy {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ) :
    (KLGame.ofDeterministic initLaw dyn stageCost refPolicy regWeight).refPolicy = refPolicy := by
  rfl

@[simp]
lemma KLGame.ofDeterministic_regWeight {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ) :
    (KLGame.ofDeterministic initLaw dyn stageCost refPolicy regWeight).regWeight = regWeight := by
  rfl

/-- A single player's time-varying feedback policy $\pi^i = (\pi_0^i, \dots, \pi_T^i)$ is Markov if
every stage kernel $\pi_t^i$ is a Markov kernel. -/
def IsMarkovPolicy {T : ℕ} {X Ui : Type*} [MeasurableSpace X] [MeasurableSpace Ui]
    (pol : Fin (T + 1) → Kernel X Ui) : Prop :=
  ∀ t, IsMarkovKernel (pol t)

lemma isMarkovPolicy_def {T : ℕ} {X Ui : Type*} [MeasurableSpace X] [MeasurableSpace Ui]
    (pol : Fin (T + 1) → Kernel X Ui) :
    IsMarkovPolicy pol = ∀ t, IsMarkovKernel (pol t) := by
  rfl

@[simp]
lemma isMarkovPolicy_iff {T : ℕ} {X Ui : Type*} [MeasurableSpace X] [MeasurableSpace Ui]
    {pol : Fin (T + 1) → Kernel X Ui} :
    IsMarkovPolicy pol ↔ ∀ t, IsMarkovKernel (pol t) := by
  rfl

/-- Joint product distribution $\prod_{j} \pi_t^j(\cdot \mid x)$ of independent player controls at
state $x$. -/
noncomputable def jointActionMeasure {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] (polt : ∀ j, Kernel X (U j)) (x : X) :
    Measure (∀ j, U j) :=
  Measure.pi fun j ↦ polt j x

lemma jointActionMeasure_def {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] (polt : ∀ j, Kernel X (U j)) (x : X) :
    jointActionMeasure polt x = Measure.pi fun j ↦ polt j x := by
  rfl

/-- Under stage Markov kernels for every player, `jointActionMeasure polt x` is a probability
measure at every state `x`. -/
instance instIsProbabilityMeasureJointActionMeasure {ι : Type*} [Fintype ι] {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)]
    (polt : ∀ j, Kernel X (U j)) [∀ j, IsMarkovKernel (polt j)] (x : X) :
    IsProbabilityMeasure (jointActionMeasure polt x) := by
  rw [jointActionMeasure_def]
  infer_instance

/-- Extended-real stage KL regularization penalty $\lambda D_{\mathrm{KL}}(\mu \,\|\, \nu)$:
vanishes when $\lambda = 0$, equals `⊤` when $\lambda > 0$ and `klDiv μ ν = ∞`, and equals
`(λ * (klDiv μ ν).toReal : EReal)` when `klDiv μ ν ≠ ∞`. -/
noncomputable def klPenalty {α : Type*} [MeasurableSpace α] (reg : ℝ) (μ ν : Measure α) : EReal :=
  if reg = 0 then 0 else (reg : EReal) * (klDiv μ ν : EReal)

lemma klPenalty_def {α : Type*} [MeasurableSpace α] (reg : ℝ) (μ ν : Measure α) :
    klPenalty reg μ ν = if reg = 0 then 0 else (reg : EReal) * (klDiv μ ν : EReal) := by
  rfl

@[simp]
lemma klPenalty_zero {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    klPenalty 0 μ ν = 0 := by
  simp [klPenalty]

@[simp]
lemma klPenalty_self {α : Type*} [MeasurableSpace α] (reg : ℝ) (μ : Measure α) [SigmaFinite μ] :
    klPenalty reg μ μ = 0 := by
  simp [klPenalty]

/-- For positive regularization weight `0 < reg`, `klPenalty reg μ ν` equals
`(reg : EReal) * (klDiv μ ν : EReal)`. -/
theorem klPenalty_of_pos {α : Type*} [MeasurableSpace α] {reg : ℝ} (hreg : 0 < reg)
    (μ ν : Measure α) :
    klPenalty reg μ ν = (reg : EReal) * (klDiv μ ν : EReal) := by
  rw [klPenalty, ite_eq_right hreg.ne']

/-- When `klDiv μ ν ≠ ∞`, `klPenalty reg μ ν` coerces the real product `reg * (klDiv μ ν).toReal`.
-/
theorem klPenalty_of_ne_top {α : Type*} [MeasurableSpace α] (reg : ℝ) {μ ν : Measure α}
    (hkl : klDiv μ ν ≠ ∞) :
    klPenalty reg μ ν = ((reg * (klDiv μ ν).toReal : ℝ) : EReal) := by
  by_cases hreg : reg = 0
  · simp [hreg]
  · have hcoe : (klDiv μ ν : EReal) = ((klDiv μ ν).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hkl]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    simp [klPenalty, hreg, hcoe, EReal.coe_mul]

/-- When `0 < reg` and `klDiv μ ν = ∞`, `klPenalty reg μ ν` equals `⊤`. -/
theorem klPenalty_eq_top_of_pos {α : Type*} [MeasurableSpace α] {reg : ℝ} (hreg : 0 < reg)
    {μ ν : Measure α} (hkl : klDiv μ ν = ∞) :
    klPenalty reg μ ν = ⊤ := by
  rw [klPenalty_of_pos hreg, hkl, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hreg]

/-- For nonnegative regularization weight `0 ≤ reg`, `klPenalty reg μ ν` is nonnegative. -/
theorem klPenalty_nonneg {α : Type*} [MeasurableSpace α] {reg : ℝ} (hreg : 0 ≤ reg)
    (μ ν : Measure α) :
    0 ≤ klPenalty reg μ ν := by
  rcases hreg.eq_or_lt with rfl | hpos
  · simp
  · rw [klPenalty_of_pos hpos]
    exact mul_nonneg (EReal.coe_nonneg.mpr hpos.le) (EReal.coe_ennreal_nonneg _)

/-- Single-stage dynamic-programming Bellman evaluation for player `i` at stage `t` and state `x`
given continuation value function `Vnext : X → EReal`. Returns `⊤` if `Vnext` fails to be almost
everywhere finite or if the stage-plus-continuation integrand is not Bochner integrable. -/
noncomputable def stagePolicyStep {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) (pol : ∀ j, Fin (T + 1) → Kernel X (U j))
    (t : Fin (T + 1)) (Vnext : X → EReal) (x : X) : EReal := by
  classical
  exact
    if (∀ᵐ p ∂((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)),
          Vnext (G.dyn t x p.1 p.2) ≠ ⊤ ∧ Vnext (G.dyn t x p.1 p.2) ≠ ⊥) ∧
        Integrable (fun p : (∀ j, U j) × D ↦
          G.stageCost i t x p.1 + (Vnext (G.dyn t x p.1 p.2)).toReal)
          ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t))
    then
      ((∫ p, (G.stageCost i t x p.1 + (Vnext (G.dyn t x p.1 p.2)).toReal)
        ∂((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)) : ℝ) : EReal) +
        klPenalty (G.regWeight i) (pol i t x) (G.refPolicy i t x)
    else ⊤

/-- Evaluation of `stagePolicyStep` when the continuation value is given by a real-valued function
`v : X → ℝ` whose stage-plus-continuation composition is integrable. -/
theorem stagePolicyStep_coe_of_integrable {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) (t : Fin (T + 1)) (v : X → ℝ) (x : X)
    (hint : Integrable (fun p : (∀ j, U j) × D ↦ G.stageCost i t x p.1 + v (G.dyn t x p.1 p.2))
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t))) :
    stagePolicyStep G i pol t (fun y ↦ (v y : EReal)) x =
      ((∫ p, (G.stageCost i t x p.1 + v (G.dyn t x p.1 p.2))
        ∂((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)) : ℝ) : EReal) +
        klPenalty (G.regWeight i) (pol i t x) (G.refPolicy i t x) := by
  have hae : ∀ᵐ p ∂((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)),
      ((v (G.dyn t x p.1 p.2) : EReal) ≠ ⊤ ∧ (v (G.dyn t x p.1 p.2) : EReal) ≠ ⊥) :=
    ae_of_all _ fun _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hint' : Integrable (fun p : (∀ j, U j) × D ↦
      G.stageCost i t x p.1 + ((v (G.dyn t x p.1 p.2) : EReal)).toReal)
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)) := by
    simpa only [EReal.toReal_coe] using hint
  unfold stagePolicyStep
  rw [ite_eq_left ⟨hae, hint'⟩]
  simp only [EReal.toReal_coe]

/-- Monotonicity of `stagePolicyStep` when comparing a real-valued continuation function `v`
(whose stage-plus-continuation integrand is integrable) against any pointwise larger continuation
value `Vnext`. -/
theorem stagePolicyStep_mono_of_coe_le {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) (t : Fin (T + 1))
    {v : X → ℝ} {Vnext : X → EReal} (hle : ∀ y, (v y : EReal) ≤ Vnext y) (x : X)
    (hint : Integrable (fun p : (∀ j, U j) × D ↦ G.stageCost i t x p.1 + v (G.dyn t x p.1 p.2))
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t))) :
    stagePolicyStep G i pol t (fun y ↦ (v y : EReal)) x ≤
      stagePolicyStep G i pol t Vnext x := by
  rw [stagePolicyStep_coe_of_integrable G i pol t v x hint]
  unfold stagePolicyStep
  split_ifs with hV
  · refine add_le_add ?_ le_rfl
    rw [EReal.coe_le_coe_iff]
    refine integral_mono_ae hint hV.2 ?_
    filter_upwards [hV.1] with p hp
    have hp_le : (v (G.dyn t x p.1 p.2) : EReal) ≤ Vnext (G.dyn t x p.1 p.2) := hle _
    rw [← EReal.coe_toReal hp.1 hp.2, EReal.coe_le_coe_iff] at hp_le
    linarith
  · exact le_top

/-- Stage congruence of `stagePolicyStep`: depends only on `pol · t` and `Vnext`. -/
theorem stagePolicyStep_congr_stage {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D) (i : ι)
    {pol₁ pol₂ : ∀ j, Fin (T + 1) → Kernel X (U j)} {t : Fin (T + 1)}
    (ht : ∀ j, pol₁ j t = pol₂ j t) {V₁ V₂ : X → EReal} (hV : V₁ = V₂) (x : X) :
    stagePolicyStep G i pol₁ t V₁ x = stagePolicyStep G i pol₂ t V₂ x := by
  have hfun : (fun j ↦ pol₁ j t) = fun j ↦ pol₂ j t := funext ht
  have hkl :
      klPenalty (G.regWeight i) (pol₁ i t x) (G.refPolicy i t x) =
        klPenalty (G.regWeight i) (pol₂ i t x) (G.refPolicy i t x) := by
    rw [ht i]
  subst hV
  unfold stagePolicyStep
  rw [hfun, hkl]

/-- Backward dynamic-programming cost-to-go $V_t^i(\pi, x)$ of player `i` under policy profile
`pol`, indexed by `Fin (T + 2)` with terminal condition `0` at `Fin.last (T + 1)`. -/
noncomputable def policyValue {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) :
    Fin (T + 2) → X → EReal :=
  Fin.reverseInduction (fun _ ↦ 0) (fun t Vnext x ↦ stagePolicyStep G i pol t Vnext x)

@[simp]
lemma policyValue_last {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) (x : X) :
    policyValue G i pol (Fin.last (T + 1)) x = 0 :=
  congr_fun (@Fin.reverseInduction_last _ (fun _ ↦ X → EReal) (fun _ ↦ 0)
    (fun t Vnext y ↦ stagePolicyStep G i pol t Vnext y)) x

@[simp]
lemma policyValue_castSucc {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) (pol : ∀ j, Fin (T + 1) → Kernel X (U j))
    (t : Fin (T + 1)) (x : X) :
    policyValue G i pol t.castSucc x =
      stagePolicyStep G i pol t (policyValue G i pol t.succ) x :=
  congr_fun (@Fin.reverseInduction_castSucc _ (fun _ ↦ X → EReal) (fun _ ↦ 0)
    (fun s Vnext y ↦ stagePolicyStep G i pol s Vnext y) t) x

/-- If two policy profiles agree at all stages `≥ s`, then their cost-to-go functions agree at
index `s`. -/
theorem policyValue_congr_of_le {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) {pol₁ pol₂ : ∀ j, Fin (T + 1) → Kernel X (U j)}
    (s : Fin (T + 2)) (h : ∀ j (t : Fin (T + 1)), s ≤ t.castSucc → pol₁ j t = pol₂ j t) :
    policyValue G i pol₁ s = policyValue G i pol₂ s := by
  induction s using Fin.reverseInduction with
  | last =>
    ext x
    simp
  | cast t ih =>
    ext x
    rw [policyValue_castSucc, policyValue_castSucc]
    exact stagePolicyStep_congr_stage G i (fun j ↦ h j t le_rfl)
      (ih fun j r hr ↦ h j r (le_trans t.castSucc_le_succ hr)) x

/-- Total expected cost $J^i(\pi)$ of player `i` under initial state distribution `G.initLaw`,
returning `⊤` if the initial-stage cost-to-go fails to be almost-everywhere finite or integrable. -/
noncomputable def totalCost {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) : EReal := by
  classical
  exact
    if (∀ᵐ x₀ ∂G.initLaw, policyValue G i pol 0 x₀ ≠ ⊤ ∧ policyValue G i pol 0 x₀ ≠ ⊥) ∧
        Integrable (fun x₀ ↦ (policyValue G i pol 0 x₀).toReal) G.initLaw
    then ((∫ x₀, (policyValue G i pol 0 x₀).toReal ∂G.initLaw : ℝ) : EReal)
    else ⊤

/-- Evaluation of `totalCost` when `policyValue G i pol 0` is given by an `initLaw`-integrable
real-valued function `v₀`. -/
theorem totalCost_coe_of_integrable {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) {v₀ : X → ℝ}
    (hv₀ : ∀ x₀, policyValue G i pol 0 x₀ = (v₀ x₀ : EReal))
    (hint : Integrable v₀ G.initLaw) :
    totalCost G i pol = ((∫ x₀, v₀ x₀ ∂G.initLaw : ℝ) : EReal) := by
  have hae : ∀ᵐ x₀ ∂G.initLaw, policyValue G i pol 0 x₀ ≠ ⊤ ∧ policyValue G i pol 0 x₀ ≠ ⊥ :=
    ae_of_all _ fun x₀ ↦ by simp [hv₀ x₀]
  have hint' : Integrable (fun x₀ ↦ (policyValue G i pol 0 x₀).toReal) G.initLaw := by
    simpa [hv₀] using hint
  unfold totalCost
  rw [ite_eq_left ⟨hae, hint'⟩]
  simp [hv₀]

/-- Monotonicity of `totalCost` when `policyValue G i pol₁ 0` is real-valued, `initLaw`-integrable,
and pointwise bounded above by `policyValue G i pol₂ 0`. -/
theorem totalCost_mono_of_coe_le {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D) (i : ι)
    {pol₁ pol₂ : ∀ j, Fin (T + 1) → Kernel X (U j)} {v₀ : X → ℝ}
    (hv₀ : ∀ x₀, policyValue G i pol₁ 0 x₀ = (v₀ x₀ : EReal))
    (hle : ∀ x₀, (v₀ x₀ : EReal) ≤ policyValue G i pol₂ 0 x₀)
    (hint : Integrable v₀ G.initLaw) :
    totalCost G i pol₁ ≤ totalCost G i pol₂ := by
  rw [totalCost_coe_of_integrable G i pol₁ hv₀ hint]
  unfold totalCost
  split_ifs with h₂
  · rw [EReal.coe_le_coe_iff]
    refine integral_mono_ae hint h₂.2 ?_
    filter_upwards [h₂.1] with x₀ hx₀
    have hx := hle x₀
    rw [← EReal.coe_toReal hx₀.1 hx₀.2, EReal.coe_le_coe_iff] at hx
    exact hx
  · exact le_top

/-! ### 2. Feedback Nash Equilibrium and KL Bellman Action-Value Function -/

/-- **Feedback Nash Equilibrium**: a policy profile `polStar` in admissible feedback policy sets
`adm i` is a feedback Nash equilibrium of `G` if every `polStar i` belongs to `adm i`, has finite
real-valued equilibrium cost-to-go at every stage and state, and no player `i` can strictly reduce
their cost-to-go from any subgame `(t, x)` by unilaterally deviating to another admissible policy
`poli ∈ adm i`. -/
def IsFeedbackNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D)
    (adm : ∀ i, Set (Fin (T + 1) → Kernel X (U i)))
    (polStar : ∀ i, Fin (T + 1) → Kernel X (U i)) : Prop :=
  (∀ i, polStar i ∈ adm i) ∧
    (∀ i (s : Fin (T + 2)) (x : X),
      policyValue G i polStar s x ≠ ⊤ ∧ policyValue G i polStar s x ≠ ⊥) ∧
    ∀ i, ∀ poli ∈ adm i, ∀ (t : Fin (T + 1)) (x : X),
      policyValue G i polStar t.castSucc x ≤
        policyValue G i (Function.update polStar i poli) t.castSucc x

lemma isFeedbackNashEquilibrium_def {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D)
    (adm : ∀ i, Set (Fin (T + 1) → Kernel X (U i)))
    (polStar : ∀ i, Fin (T + 1) → Kernel X (U i)) :
    IsFeedbackNashEquilibrium G adm polStar =
      ((∀ i, polStar i ∈ adm i) ∧
        (∀ i (s : Fin (T + 2)) (x : X),
          policyValue G i polStar s x ≠ ⊤ ∧ policyValue G i polStar s x ≠ ⊥) ∧
        ∀ i, ∀ poli ∈ adm i, ∀ (t : Fin (T + 1)) (x : X),
          policyValue G i polStar t.castSucc x ≤
            policyValue G i (Function.update polStar i poli) t.castSucc x) := by rfl

@[simp]
lemma isFeedbackNashEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] {G : KLGame ι T X U D}
    {adm : ∀ i, Set (Fin (T + 1) → Kernel X (U i))}
    {polStar : ∀ i, Fin (T + 1) → Kernel X (U i)} :
    IsFeedbackNashEquilibrium G adm polStar ↔
      (∀ i, polStar i ∈ adm i) ∧
        (∀ i (s : Fin (T + 2)) (x : X),
          policyValue G i polStar s x ≠ ⊤ ∧ policyValue G i polStar s x ≠ ⊥) ∧
        ∀ i, ∀ poli ∈ adm i, ∀ (t : Fin (T + 1)) (x : X),
          policyValue G i polStar t.castSucc x ≤
            policyValue G i (Function.update polStar i poli) t.castSucc x := by
  rfl

/-- Every Feedback Nash Equilibrium induces a global Nash equilibrium
(`GameTheory.IsNashEquilibriumOn` in `OrderDual EReal`) on the initial-distribution total cost
functionals `totalCost G i` whenever the initial equilibrium value functions are integrable under
`G.initLaw`. -/
theorem IsFeedbackNashEquilibrium.isNashEquilibriumOn_totalCost {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ℕ} {X : Type*} [MeasurableSpace X] {U : ι → Type*}
    [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D] (G : KLGame ι T X U D)
    {adm : ∀ i, Set (Fin (T + 1) → Kernel X (U i))}
    {polStar : ∀ i, Fin (T + 1) → Kernel X (U i)}
    (hfbne : IsFeedbackNashEquilibrium G adm polStar)
    (hint : ∀ i, Integrable (fun x₀ ↦ (policyValue G i polStar 0 x₀).toReal) G.initLaw) :
    IsNashEquilibriumOn adm (fun i pol ↦ OrderDual.toDual (totalCost G i pol)) polStar := by
  refine ⟨hfbne.1, fun i poli hpoli ↦ ?_⟩
  change totalCost G i polStar ≤ totalCost G i (Function.update polStar i poli)
  have h0 : (0 : Fin (T + 2)) = (0 : Fin (T + 1)).castSucc := rfl
  refine totalCost_mono_of_coe_le G i (v₀ := fun x₀ ↦ (policyValue G i polStar 0 x₀).toReal)
    (fun x₀ ↦ (EReal.coe_toReal (hfbne.2.1 i 0 x₀).1 (hfbne.2.1 i 0 x₀).2).symm)
    (fun x₀ ↦ ?_) (hint i)
  rw [EReal.coe_toReal (hfbne.2.1 i 0 x₀).1 (hfbne.2.1 i 0 x₀).2, h0]
  exact hfbne.2.2 i poli hpoli 0 x₀

/-- Stage action-value (Q-value) function
$\mathcal{Q}_t^i(x, u) = l_t^i(x, u) + \mathbb{E}_d[V'(f_t(x, u, d))]$ associated with continuation
value function `Vnext : X → ℝ`. -/
noncomputable def bellmanActionValue {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) (t : Fin (T + 1)) (Vnext : X → ℝ) (x : X)
    (u : ∀ j, U j) : ℝ :=
  G.stageCost i t x u + ∫ d, Vnext (G.dyn t x u d) ∂G.distLaw t

lemma bellmanActionValue_def {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (i : ι) (t : Fin (T + 1)) (Vnext : X → ℝ) (x : X)
    (u : ∀ j, U j) :
    bellmanActionValue G i t Vnext x u =
      G.stageCost i t x u + ∫ d, Vnext (G.dyn t x u d) ∂G.distLaw t := by rfl

@[simp]
lemma bellmanActionValue_ofDeterministic {ι : Type*} {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] (initLaw : Measure X)
    (dyn : Fin (T + 1) → X → (∀ j, U j) → X)
    (stageCost : ι → Fin (T + 1) → X → (∀ j, U j) → ℝ)
    (refPolicy : ∀ i, Fin (T + 1) → Kernel X (U i)) (regWeight : ι → ℝ)
    (i : ι) (t : Fin (T + 1)) (Vnext : X → ℝ) (x : X) (u : ∀ j, U j) :
    bellmanActionValue (KLGame.ofDeterministic initLaw dyn stageCost refPolicy regWeight)
        i t Vnext x u =
      stageCost i t x u + Vnext (dyn t x u) := by
  simp [bellmanActionValue, KLGame.ofDeterministic]

end Papers.arxiv_2402_14174
