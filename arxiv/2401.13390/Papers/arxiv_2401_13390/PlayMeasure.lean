module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kiefer, Richard Mayr, Mahsa
   Shirmohammadi, Patrick Totzke, "Memoryless Strategies in Stochastic Reachability Games",
   arXiv:2401.13390 (v1), https://arxiv.org/abs/2401.13390v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2401_13390.Defs

/-!
# Play Probability Measures, Reachability/Safety Events, and Game Values

Constructs the Ionescu-Tulcea trajectory probability measure
$\mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}$ on infinite plays $Z^\omega$ (`Play G`) for
concurrent stochastic games, together with reachability and safety objectives, lower and upper
game values, and $\varepsilon$-optimality predicates:

- `Play`, `playState`, `playHistory`: infinite plays $\omega \in Z^\omega$, stage-$n$ states $s_n$,
  and stage-$n$ finite histories $H_n$.
- `playMeasure`, `playProb`, `playExpect`: the unique probability measure induced by an initial
  state $s_0$ and strategies $(\sigma, \pi)$ via `ProbabilityTheory.Kernel.trajMeasure`, with
  one-step Markov unfolding `playExpect_step` and duality `playProb_reachSet_dual`.
- `reachWithinSet`, `reachSet`, `avoidSet`, `reachTarget`, `avoidTarget`: finite-horizon and
  unbounded reachability and safety measurable events.
- `lowerVal`, `upperVal`, `HasValue`, `gameVal`, `IsEpsOptimalMax`, `IsOptimalMax`: lower/upper
  values and strategy optimality definitions.

## Main declarations

- `Papers.arxiv_2401_13390.Play`
- `Papers.arxiv_2401_13390.playMeasure`, `Papers.arxiv_2401_13390.playProb`,
  `Papers.arxiv_2401_13390.playExpect`
- `Papers.arxiv_2401_13390.playExpect_step`
- `Papers.arxiv_2401_13390.reachWithinSet`, `Papers.arxiv_2401_13390.reachSet`,
  `Papers.arxiv_2401_13390.avoidSet`
- `Papers.arxiv_2401_13390.lowerVal`, `Papers.arxiv_2401_13390.upperVal`,
  `Papers.arxiv_2401_13390.HasValue`, `Papers.arxiv_2401_13390.gameVal`
- `Papers.arxiv_2401_13390.IsEpsOptimalMax`, `Papers.arxiv_2401_13390.IsOptimalMax`

## Source correspondence

Corresponds to Section 2 (*Strategies and Probability Measures*, *Objectives*, *Value and
Optimality*) of `esparza.tex` (`arXiv:2401.13390v1`, lines 324--381).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory
open Preorder

section PlaySpace

universe u v w

variable {S : Type u}

/-- Discrete measurable space on states $S$. -/
scoped instance instMeasurableSpaceState (S : Type u) :
    MeasurableSpace S :=
  ⊤

/-- Every singleton in `S` is measurable under the discrete measurable space. -/
scoped instance instMeasurableSingletonClassState (S : Type u) :
    MeasurableSingletonClass S :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on single-step triples $Z$. -/
scoped instance instMeasurableSpaceStep (G : ConcurrentGame.{u, v, w} S) :
    MeasurableSpace (Step G) :=
  ⊤

/-- Every singleton in `Step G` is measurable under the discrete measurable space. -/
scoped instance instMeasurableSingletonClassStep (G : ConcurrentGame.{u, v, w} S) :
    MeasurableSingletonClass (Step G) :=
  ⟨fun _ ↦ trivial⟩

/-- An infinite play $\omega \in Z^\omega$. -/
abbrev Play (G : ConcurrentGame.{u, v, w} S) : Type (max u v w) :=
  ℕ → Step G

/-- State visited at stage $n \in \mathbb{N}$ along play $\omega$. -/
def playState {G : ConcurrentGame.{u, v, w} S} (ω : Play G) (n : ℕ) : S :=
  (ω n).state

/-- Prepend a step $z_0$ to the front of an infinite play $\omega$. -/
def consPlay {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) (ω : Play G) : Play G
  | 0 => z₀
  | n + 1 => ω n

/-- Drop the first step of an infinite play $\omega$. -/
def tailPlay {G : ConcurrentGame.{u, v, w} S} (ω : Play G) : Play G :=
  fun n ↦ ω (n + 1)

@[simp]
lemma consPlay_zero {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) (ω : Play G) :
    consPlay z₀ ω 0 = z₀ :=
  rfl

@[simp]
lemma consPlay_succ {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) (ω : Play G) (n : ℕ) :
    consPlay z₀ ω (n + 1) = ω n :=
  rfl

@[simp]
lemma tailPlay_consPlay {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) (ω : Play G) :
    tailPlay (consPlay z₀ ω) = ω :=
  rfl

@[simp]
lemma consPlay_tailPlay {G : ConcurrentGame.{u, v, w} S} (ω : Play G) :
    consPlay (ω 0) (tailPlay ω) = ω := by
  funext n
  cases n <;> rfl

lemma measurable_consPlay {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) :
    Measurable (consPlay z₀) := by
  rw [measurable_pi_iff]
  intro n
  cases n with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

lemma measurable_tailPlay (G : ConcurrentGame.{u, v, w} S) :
    Measurable (tailPlay (G := G)) := by
  rw [measurable_pi_iff]
  intro n
  exact measurable_pi_apply (n + 1)

/-- Finite history of length $n$ extracted from an infinite play $\omega$. -/
def playHistory {G : ConcurrentGame.{u, v, w} S} (ω : Play G) (n : ℕ) : History G :=
  ⟨List.ofFn (fun i : Fin n ↦ ω i.1), (ω n).state⟩

@[simp]
lemma playHistory_zero {G : ConcurrentGame.{u, v, w} S} (ω : Play G) :
    playHistory ω 0 = History.single (ω 0).state :=
  rfl

@[simp]
lemma playHistory_lastState {G : ConcurrentGame.{u, v, w} S} (ω : Play G) (n : ℕ) :
    (playHistory ω n).lastState = (ω n).state :=
  rfl

@[simp]
lemma playHistory_length {G : ConcurrentGame.{u, v, w} S} (ω : Play G) (n : ℕ) :
    (playHistory ω n).prefixSteps.length = n := by
  simp [playHistory]

lemma playHistory_consPlay_succ {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) (ω : Play G)
    (n : ℕ) :
    playHistory (consPlay z₀ ω) (n + 1) = History.consStep z₀ (playHistory ω n) := by
  simp [playHistory, History.consStep_def, List.ofFn_succ]

/-- Convert a finite trajectory prefix `x : (i : Finset.Iic n) → Step G` and next state `s'`
into a stage-$(n+1)$ history. -/
def iicHistory {G : ConcurrentGame.{u, v, w} S} {n : ℕ}
    (x : (i : Finset.Iic n) → Step G) (s' : S) : History G :=
  ⟨List.ofFn (fun i : Fin (n + 1) ↦
    x ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩), s'⟩

lemma iicHistory_frestrictLe {G : ConcurrentGame.{u, v, w} S} (ω : Play G) (n : ℕ) :
    iicHistory (frestrictLe n ω) (ω (n + 1)).state = playHistory ω (n + 1) :=
  rfl

/-- Prepend a step $z_0$ to a trajectory prefix `y : (i : Finset.Iic n) → Step G`. -/
def consIic {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) {n : ℕ}
    (y : (i : Finset.Iic n) → Step G) : (i : Finset.Iic (n + 1)) → Step G
  | ⟨0, _⟩ => z₀
  | ⟨k + 1, hk⟩ => y ⟨k, Finset.mem_Iic.mpr (Nat.succ_le_succ_iff.mp (Finset.mem_Iic.mp hk))⟩

lemma consIic_frestrictLe {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) (ω : Play G) (n : ℕ) :
    consIic z₀ (frestrictLe n ω) = frestrictLe (n + 1) (consPlay z₀ ω) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ k => simp [consIic, frestrictLe, consPlay]

lemma iicHistory_consIic {G : ConcurrentGame.{u, v, w} S} (z₀ : Step G) {n : ℕ}
    (y : (i : Finset.Iic n) → Step G) (s' : S) :
    iicHistory (consIic z₀ y) s' = History.consStep z₀ (iicHistory y s') := by
  simp [iicHistory, History.consStep_def, consIic, List.ofFn_succ]

end PlaySpace

section TrajectoryMeasure

universe u v w

variable {S : Type u}

/-- Integrating a bounded function against `μ.toMeasure` on a countable discrete space equals
`expect μ f`. -/
lemma integral_toMeasure_pmf {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) {f : α → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂μ.toMeasure = expect μ f := by
  have hint : MeasureTheory.Integrable f μ.toMeasure :=
    MeasureTheory.Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
      (Filter.Eventually.of_forall hf)
  rw [MeasureTheory.integral_countable hint, expect_def]
  refine tsum_congr fun x ↦ ?_
  rw [MeasureTheory.Measure.real, μ.toMeasure_apply_singleton x (measurableSet_singleton x),
    smul_eq_mul]

/-- Fubini/Tonelli swap for bounded expectations over product `PMF`s. -/
theorem expect_comm {α β : Type*} (μ : PMF α) (ν : PMF β) (f : α → β → ℝ)
    {C : ℝ} (hf : ∀ a b, |f a b| ≤ C) :
    expect μ (fun a ↦ expect ν (fun b ↦ f a b)) =
      expect ν (fun b ↦ expect μ (fun a ↦ f a b)) := by
  have hC : 0 ≤ C := by
    obtain ⟨a₀, _⟩ := μ.support_nonempty
    obtain ⟨b₀, _⟩ := ν.support_nonempty
    exact (abs_nonneg _).trans (hf a₀ b₀)
  have hprod_nn : Summable fun p : α × β ↦ (μ p.1).toReal * (ν p.2).toReal * C :=
    ((summable_toReal_pmf μ).mul_of_nonneg (summable_toReal_pmf ν)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)).mul_right C
  have hprod : Summable fun p : α × β ↦ (μ p.1).toReal * (ν p.2).toReal * f p.1 p.2 := by
    refine hprod_nn.of_norm_bounded fun ⟨a, b⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf a b)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hprod_swap : Summable fun p : β × α ↦ (ν p.1).toReal * (μ p.2).toReal * f p.2 p.1 := by
    have hs := (Equiv.prodComm β α).summable_iff.mpr hprod
    refine hs.congr fun ⟨b, a⟩ ↦ ?_
    change (μ (b, a).swap.1).toReal * (ν (b, a).swap.2).toReal *
      f (b, a).swap.1 (b, a).swap.2 = (ν b).toReal * (μ a).toReal * f a b
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  rw [expect_def, expect_def]
  simp_rw [expect_def, ← tsum_mul_left, ← mul_assoc]
  rw [← hprod.tsum_prod' fun a ↦ hprod.comp_injective (Prod.mk_right_injective a),
    ← hprod_swap.tsum_prod' fun b ↦ hprod_swap.comp_injective (Prod.mk_right_injective b)]
  refine ((Equiv.prodComm β α).tsum_eq (fun p : α × β ↦
    (μ p.1).toReal * (ν p.2).toReal * f p.1 p.2)).symm.trans ?_
  refine tsum_congr fun ⟨b, a⟩ ↦ ?_
  change (μ (b, a).swap.1).toReal * (ν (b, a).swap.2).toReal *
    f (b, a).swap.1 (b, a).swap.2 = (ν b).toReal * (μ a).toReal * f a b
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- Initial stage-$0$ step distribution starting from state $s_0$. -/
noncomputable def initStepPMF (G : ConcurrentGame.{u, v, w} S) (s₀ : S)
    (σ : StrategyMax G) (π : StrategyMin G) : PMF (Step G) :=
  (σ (History.single s₀)).bind fun a ↦
    (π (History.single s₀)).bind fun b ↦
      PMF.pure ⟨s₀, a, b⟩

/-- Stage-$(n+1)$ step distribution given the prefix `x : (i : Finset.Iic n) → Step G`. -/
noncomputable def nextStepPMF (G : ConcurrentGame.{u, v, w} S)
    (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ)
    (x : (i : Finset.Iic n) → Step G) : PMF (Step G) :=
  let z := x ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  (G.trans z.state z.actMax z.actMin).bind fun s' ↦
    let h' := iicHistory x s'
    (σ h').bind fun a' ↦
      (π h').bind fun b' ↦
        PMF.pure ⟨s', a', b'⟩

lemma nextStepPMF_consIic (G : ConcurrentGame.{u, v, w} S)
    (σ : StrategyMax G) (π : StrategyMin G) (z₀ : Step G) (n : ℕ)
    (y : (i : Finset.Iic n) → Step G) :
    nextStepPMF G σ π (n + 1) (consIic z₀ y) =
      nextStepPMF G (shiftMax σ z₀) (shiftMin π z₀) n y := by
  unfold nextStepPMF
  have hlast : consIic z₀ y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ =
      y ⟨n, Finset.mem_Iic.mpr le_rfl⟩ := rfl
  rw [hlast]
  refine congrArg (PMF.bind _) (funext fun s' ↦ ?_)
  let F : History G → PMF (Step G) := fun h' ↦
    (σ h').bind fun a' ↦ (π h').bind fun b' ↦ PMF.pure ⟨h'.lastState, a', b'⟩
  exact congrArg F (iicHistory_consIic z₀ y s')

/-- One-step Markov transition kernel from trajectories up to stage $n$ to stage $n+1$. -/
noncomputable def stepKernel (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    ProbabilityTheory.Kernel ((i : Finset.Iic n) → Step G) (Step G) where
  toFun x := (nextStepPMF G σ π n x).toMeasure
  measurable' := measurable_of_countable _

instance instIsMarkovKernelStepKernel (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (stepKernel G σ π n) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

/-- The probability measure $\mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}$ on infinite plays
$Z^\omega$ induced by initial state $s_0$ and strategy profile $(\sigma, \pi)$ via the
Ionescu-Tulcea theorem. -/
noncomputable def playMeasure (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) : MeasureTheory.Measure (Play G) :=
  ProbabilityTheory.Kernel.trajMeasure (initStepPMF G s₀ σ π).toMeasure (stepKernel G σ π)

instance instIsProbabilityMeasurePlayMeasure (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) :
    MeasureTheory.IsProbabilityMeasure (playMeasure G s₀ σ π) := by
  unfold playMeasure
  infer_instance

/-- Probability $\mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}(E)$ of an event
$E \subseteq Z^\omega$. -/
noncomputable def playProb (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) : ℝ :=
  (playMeasure G s₀ σ π E).toReal

lemma playProb_def (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) :
    playProb G s₀ σ π E = (playMeasure G s₀ σ π E).toReal :=
  rfl

/-- Expectation $\mathcal{E}_{\mathcal{G}, s_0, \sigma, \pi}(V)$ of a random variable
$V : Z^\omega \to \mathbb{R}$. -/
noncomputable def playExpect (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (V : Play G → ℝ) : ℝ :=
  ∫ ω, V ω ∂(playMeasure G s₀ σ π)

lemma playExpect_def (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (V : Play G → ℝ) :
    playExpect G s₀ σ π V = ∫ ω, V ω ∂(playMeasure G s₀ σ π) :=
  rfl

lemma playProb_nonneg (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) :
    0 ≤ playProb G s₀ σ π E :=
  ENNReal.toReal_nonneg

lemma playProb_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) :
    playProb G s₀ σ π E ≤ 1 := by
  rw [playProb, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (MeasureTheory.prob_le_one)

lemma playProb_compl (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) {E : Set (Play G)} (hE : MeasurableSet E) :
    playProb G s₀ σ π Eᶜ = 1 - playProb G s₀ σ π E := by
  simp only [playProb]
  rw [MeasureTheory.prob_compl_eq_one_sub hE,
    ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

lemma playProb_mono (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) {E₁ E₂ : Set (Play G)} (h : E₁ ⊆ E₂) :
    playProb G s₀ σ π E₁ ≤ playProb G s₀ σ π E₂ :=
  ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono h)

lemma playProb_eq_playExpect_indicator (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) {E : Set (Play G)} (hE : MeasurableSet E) :
    playProb G s₀ σ π E = playExpect G s₀ σ π (E.indicator 1) := by
  rw [playExpect, MeasureTheory.integral_indicator hE]
  simp [MeasureTheory.Measure.real, playProb]

private noncomputable abbrev playKernel (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (σ : StrategyMax G) (π : StrategyMin G) :
    ProbabilityTheory.Kernel ((i : Finset.Iic 0) → Step G) (Play G) :=
  @ProbabilityTheory.Kernel.traj (fun _ : ℕ ↦ Step G) _ (stepKernel G σ π) _ 0

private lemma map_tail_traj_stepKernel (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (σ : StrategyMax G) (π : StrategyMin G) (z₀ : Step G) :
    (playKernel G σ π (fun _ ↦ z₀)).map tailPlay =
      (playKernel G (shiftMax σ z₀) (shiftMin π z₀)) ∘ₘ
        ((nextStepPMF G σ π 0 (fun _ ↦ z₀)).toMeasure.map
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)).symm) := by
  let κ : (n : ℕ) → ProbabilityTheory.Kernel ((i : Finset.Iic n) → Step G) (Step G) :=
    stepKernel G σ π
  let κ' : (n : ℕ) → ProbabilityTheory.Kernel ((i : Finset.Iic n) → Step G) (Step G) :=
    stepKernel G (shiftMax σ z₀) (shiftMin π z₀)
  let μ₁ := (nextStepPMF G σ π 0 (fun _ ↦ z₀)).toMeasure
  let ν₁ := (playKernel G σ π (fun _ ↦ z₀)).map tailPlay
  let μ₀ := μ₁.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)).symm
  let ν₂ := (playKernel G (shiftMax σ z₀) (shiftMin π z₀)) ∘ₘ μ₀
  have hproj : ∀ n : ℕ, ν₁.map (frestrictLe n) =
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G) κ' 0 n) ∘ₘ μ₀ := by
    intro n
    induction n with
    | zero =>
      have h1 : (frestrictLe 0) ∘ tailPlay =
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)).symm ∘
            (fun ω : Play G ↦ ω 1) := by
        funext ω ⟨i, hi⟩
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
        subst hi0
        rfl
      dsimp only [ν₁]
      rw [MeasureTheory.Measure.map_map (by fun_prop) (measurable_tailPlay G), h1,
        ← MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
      have hsucc : (playKernel G σ π (fun _ ↦ z₀)).map (fun ω : Play G ↦ ω 1) = μ₁ := by
        change (ProbabilityTheory.Kernel.traj κ 0 (fun _ ↦ z₀)).map (fun ω : Play G ↦ ω 1) = μ₁
        rw [← ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
          ProbabilityTheory.Kernel.map_traj_succ_self]
        rfl
      rw [hsucc, ProbabilityTheory.Kernel.partialTraj_self]
      ext s hs
      change μ₀ s = μ₀.bind ProbabilityTheory.Kernel.id s
      rw [MeasureTheory.Measure.bind_apply hs (ProbabilityTheory.Kernel.measurable _).aemeasurable]
      simp [ProbabilityTheory.Kernel.id_apply, hs]
    | succ k ih =>
      let shift : ((i : Finset.Iic (k + 1)) → Step G) → ((j : Finset.Iic k) → Step G) :=
        fun y j ↦ y ⟨j.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp j.2))⟩
      let shift₂ : ((i : Finset.Iic (k + 2)) → Step G) → ((j : Finset.Iic (k + 1)) → Step G) :=
        fun y j ↦ y ⟨j.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp j.2))⟩
      have hshift_meas : Measurable shift := by fun_prop
      have hshift₂_meas : Measurable shift₂ := by fun_prop
      have hν₁_k : ν₁.map (frestrictLe k) =
          ((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G) κ 0 (k + 1))
            (fun _ ↦ z₀)).map shift := by
        dsimp only [ν₁]
        rw [MeasureTheory.Measure.map_map (by fun_prop) (measurable_tailPlay G)]
        have hcomp_s : (frestrictLe k ∘ tailPlay) = shift ∘ (frestrictLe (k + 1)) := rfl
        rw [hcomp_s, ← MeasureTheory.Measure.map_map hshift_meas (by fun_prop),
          ← ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
          ProbabilityTheory.Kernel.traj_map_frestrictLe]
      have hν₁_k1 : ν₁.map (frestrictLe (k + 1)) =
          ((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G) κ 0 (k + 2))
            (fun _ ↦ z₀)).map shift₂ := by
        dsimp only [ν₁]
        rw [MeasureTheory.Measure.map_map (by fun_prop) (measurable_tailPlay G)]
        have hcomp_s₂ : (frestrictLe (k + 1) ∘ tailPlay) = shift₂ ∘ (frestrictLe (k + 2)) := rfl
        rw [hcomp_s₂, ← MeasureTheory.Measure.map_map hshift₂_meas (by fun_prop),
          ← ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
          ProbabilityTheory.Kernel.traj_map_frestrictLe]
      rw [hν₁_k1,
        ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
          (X := fun _ : ℕ ↦ Step G) (κ := κ) (Nat.zero_le (k + 1)),
        ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
          (X := fun _ : ℕ ↦ Step G) (κ := κ') (Nat.zero_le k),
        ProbabilityTheory.Kernel.comp_apply, ← MeasureTheory.Measure.comp_assoc, ← ih, hν₁_k]
      have h0 : ∀ᵐ y ∂((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G)
          κ 0 (k + 1)) (fun _ ↦ z₀)), y ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩ = z₀ := by
        have hzero : ((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G)
            κ 0 (k + 1)) (fun _ ↦ z₀)).map
            (frestrictLe₂ (π := fun _ : ℕ ↦ Step G) (Nat.zero_le (k + 1))) =
            ProbabilityTheory.Kernel.deterministic
              (frestrictLe₂ (π := fun _ : ℕ ↦ Step G) (Nat.zero_le (k + 1)))
              (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ Step G) (Nat.zero_le (k + 1)))
              (fun _ : Finset.Iic (k + 1) ↦ z₀) := by
          rw [← ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
            ProbabilityTheory.Kernel.partialTraj_map_frestrictLe₂ _ (Nat.zero_le _),
            ProbabilityTheory.Kernel.partialTraj_le le_rfl]
          rfl
        have hae : ∀ᵐ x ∂(((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G)
            κ 0 (k + 1)) (fun _ ↦ z₀)).map
            (frestrictLe₂ (π := fun _ : ℕ ↦ Step G) (Nat.zero_le (k + 1)))),
            x = frestrictLe₂ (π := fun _ : ℕ ↦ Step G) (Nat.zero_le (k + 1))
              (fun _ : Finset.Iic (k + 1) ↦ z₀) := by
          rw [hzero, ProbabilityTheory.Kernel.deterministic_apply]
          simp [MeasureTheory.ae_dirac_eq]
        rw [MeasureTheory.ae_map_iff (by fun_prop) (measurableSet_singleton _)] at hae
        exact hae.mono fun y hy ↦ congr_fun hy ⟨0, Finset.mem_Iic.mpr le_rfl⟩
      ext s hs
      rw [MeasureTheory.Measure.map_apply hshift₂_meas hs,
        MeasureTheory.Measure.bind_apply (hshift₂_meas hs)
          (ProbabilityTheory.Kernel.measurable _).aemeasurable,
        MeasureTheory.Measure.bind_apply hs
          (ProbabilityTheory.Kernel.measurable _).aemeasurable,
        MeasureTheory.lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ hs) hshift_meas]
      refine MeasureTheory.lintegral_congr_ae (h0.mono fun y hy0 ↦ ?_)
      have hy_eq : consIic z₀ (shift y) = y := by
        funext ⟨i, hi⟩
        cases i with
        | zero => exact hy0.symm
        | succ m => rfl
      have hker : κ' k (shift y) = κ (k + 1) y := by
        rw [← hy_eq]
        exact congrArg PMF.toMeasure (nextStepPMF_consIic G σ π z₀ k _).symm
      have hpt_eq :
          (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G) κ' k (k + 1)) (shift y) =
            ((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G) κ (k + 1) (k + 2))
              y).map shift₂ := by
        rw [ProbabilityTheory.Kernel.partialTraj_succ_self,
          ProbabilityTheory.Kernel.partialTraj_succ_self,
          ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
          ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
          ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.prod_apply,
          ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.id_apply,
          ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
          ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
          hker, MeasureTheory.Measure.map_map hshift₂_meas (by fun_prop)]
        have hprod_map :
            (MeasureTheory.Measure.dirac (shift y)).prod
              ((κ (k + 1) y).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Step G) k)) =
            ((MeasureTheory.Measure.dirac y).prod
              ((κ (k + 1) y).map
                (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Step G) (k + 1)))).map
              (Prod.map shift
                (fun w : (i : Finset.Ioc (k + 1) (k + 2)) → Step G ↦
                  MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Step G) k
                    (w ⟨k + 2, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, le_rfl⟩⟩))) := by
          rw [← MeasureTheory.Measure.map_prod_map _ _ hshift_meas (by fun_prop),
            MeasureTheory.Measure.map_dirac y,
            MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
          rfl
        rw [hprod_map, MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        funext ⟨y', w⟩ ⟨i, hi⟩
        rcases Nat.eq_or_lt_of_le (Finset.mem_Iic.mp hi) with rfl | hlt
        · simp [IicProdIoc, shift₂, MeasurableEquiv.piSingleton]
        · have hle : i ≤ k := Nat.lt_succ_iff.mp hlt
          simp [IicProdIoc, shift₂, shift, hle]
      dsimp only
      rw [hpt_eq, MeasureTheory.Measure.map_apply hshift₂_meas hs]
  have hproj₂ : ∀ n : ℕ, ν₂.map (frestrictLe n) =
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G) κ' 0 n) ∘ₘ μ₀ := by
    intro n
    change ((ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ Step G) κ' 0) ∘ₘ μ₀).map
      (frestrictLe n) = _
    rw [MeasureTheory.Measure.map_comp _ _ (by fun_prop),
      ProbabilityTheory.Kernel.traj_map_frestrictLe]
  let fam : (I : Finset ℕ) → MeasureTheory.Measure ((k : I) → (fun _ : ℕ ↦ Step G) k) :=
    MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ Step G) fun n ↦
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ Step G) κ' 0 n) ∘ₘ μ₀
  have hfam : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ Step G) fam := by
    refine MeasureTheory.isProjectiveMeasureFamily_inducedFamily
      (X := fun _ : ℕ ↦ Step G) _ fun a b hab ↦ ?_
    rw [MeasureTheory.Measure.map_comp _ _ (by fun_prop),
      ProbabilityTheory.Kernel.partialTraj_map_frestrictLe₂ _ hab]
  have hlim₁ : MeasureTheory.IsProjectiveLimit (α := fun _ : ℕ ↦ Step G) ν₁ fam :=
    (MeasureTheory.isProjectiveLimit_nat_iff hfam ν₁).2 fun n ↦ by
      dsimp only [fam]
      rw [MeasureTheory.inducedFamily_Iic, hproj n]
  have hlim₂ : MeasureTheory.IsProjectiveLimit (α := fun _ : ℕ ↦ Step G) ν₂ fam :=
    (MeasureTheory.isProjectiveLimit_nat_iff hfam ν₂).2 fun n ↦ by
      dsimp only [fam]
      rw [MeasureTheory.inducedFamily_Iic, hproj₂ n]
  have : ∀ i : Finset ℕ, MeasureTheory.IsFiniteMeasure (fam i) := fun i ↦ by
    dsimp only [fam, MeasureTheory.inducedFamily]
    infer_instance
  exact hlim₁.unique hlim₂

/-- **One-step Markov unfolding** of expectations under `playMeasure`. -/
theorem playExpect_step (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G)
    {f : Play G → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ C) :
    playExpect G s₀ σ π f =
      expect (σ (History.single s₀)) fun a ↦
        expect (π (History.single s₀)) fun b ↦
          expect (G.trans s₀ a b) fun s₁ ↦
            playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
              (fun ω ↦ f (consPlay ⟨s₀, a, b⟩ ω)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf_bdd fun _ ↦ ⟨s₀, (G.actMax_nonempty s₀).some,
    (G.actMin_nonempty s₀).some⟩)
  have hint_traj : ∀ (σ' : StrategyMax G) (π' : StrategyMin G)
      (x₀ : (i : Finset.Iic 0) → Step G) {g : Play G → ℝ},
      Measurable g → (∀ ω, |g ω| ≤ C) →
      MeasureTheory.Integrable g (playKernel G σ' π' x₀) := fun _ _ _ _ hgm hgb ↦
    MeasureTheory.Integrable.of_bound hgm.aestronglyMeasurable C
      (Filter.Eventually.of_forall hgb)
  have h_unfold_gen : ∀ (s : S) (σ' : StrategyMax G) (π' : StrategyMin G)
      {g : Play G → ℝ}, Measurable g → (∀ ω, |g ω| ≤ C) →
      playExpect G s σ' π' g =
        expect (initStepPMF G s σ' π') fun z₀ ↦
          ∫ ω, g ω ∂(playKernel G σ' π' (fun _ ↦ z₀)) := by
    intro s σ' π' g hgm hgb
    have hint_comp : MeasureTheory.Integrable g (playMeasure G s σ' π') :=
      MeasureTheory.Integrable.of_bound hgm.aestronglyMeasurable C
        (Filter.Eventually.of_forall hgb)
    have hdisc : Measurable
        (fun z₀ : Step G ↦ ∫ ω, g ω ∂(playKernel G σ' π' (fun _ ↦ z₀))) :=
      fun _ _ ↦ trivial
    have hmeas_x : Measurable
        (fun x : (i : Finset.Iic 0) → Step G ↦ ∫ ω, g ω ∂(playKernel G σ' π' x)) := by
      have h1 : (fun x : (i : Finset.Iic 0) → Step G ↦ ∫ ω, g ω ∂(playKernel G σ' π' x)) =
          (fun z₀ : Step G ↦ ∫ ω, g ω ∂(playKernel G σ' π' (fun _ ↦ z₀))) ∘
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)) := by
        funext x
        congr 1
        congr 1
        funext ⟨i, hi⟩
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
        subst hi0
        rfl
      rw [h1]
      exact hdisc.comp (MeasurableEquiv.piUnique _).measurable
    rw [playExpect, playMeasure, ProbabilityTheory.Kernel.trajMeasure,
      MeasureTheory.Measure.comp_eq_comp_const_apply,
      ProbabilityTheory.Kernel.integral_comp
        (by rwa [← MeasureTheory.Measure.comp_eq_comp_const_apply]),
      ProbabilityTheory.Kernel.const_apply]
    change ∫ x, (∫ ω, g ω ∂(playKernel G σ' π' x)) ∂((initStepPMF G s σ' π').toMeasure.map
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)).symm) = _
    rw [MeasureTheory.integral_map (MeasurableEquiv.piUnique _).symm.measurable.aemeasurable
        hmeas_x.aestronglyMeasurable]
    refine integral_toMeasure_pmf (initStepPMF G s σ' π') (C := C) fun z₀ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_ae (hint_traj σ' π' _ hgm hgb).norm
        (MeasureTheory.integrable_const C) (Filter.Eventually.of_forall hgb)).trans
        (by simp))
  have h_step_z (z₀ : Step G) :
      ∫ ω, f ω ∂(playKernel G σ π (fun _ ↦ z₀)) =
        expect (G.trans z₀.state z₀.actMax z₀.actMin) fun s₁ ↦
          playExpect G s₁ (shiftMax σ z₀) (shiftMin π z₀) (fun ω ↦ f (consPlay z₀ ω)) := by
    change ∫ ω, f ω ∂(ProbabilityTheory.Kernel.traj (stepKernel G σ π) 0 (fun _ ↦ z₀)) = _
    rw [ProbabilityTheory.Kernel.integral_traj _ hf_meas.aestronglyMeasurable]
    have hupd :
        (fun ω : Play G ↦ f (Function.updateFinset ω (Finset.Iic 0) (fun _ ↦ z₀))) =
        fun ω : Play G ↦ (f ∘ consPlay z₀) (tailPlay ω) := by
      funext ω
      change f (Function.updateFinset ω (Finset.Iic 0) fun _ ↦ z₀) = f (consPlay z₀ (tailPlay ω))
      congr 1
      funext n
      cases n with
      | zero => simp [Function.updateFinset, consPlay]
      | succ k => simp [Function.updateFinset, consPlay, tailPlay]
    rw [hupd, ← MeasureTheory.integral_map (measurable_tailPlay G).aemeasurable
      (hf_meas.comp (measurable_consPlay z₀)).aestronglyMeasurable]
    change ∫ ω', f (consPlay z₀ ω') ∂((playKernel G σ π (fun _ ↦ z₀)).map tailPlay) = _
    rw [map_tail_traj_stepKernel G σ π z₀]
    have hf'_meas : Measurable (fun ω' : Play G ↦ f (consPlay z₀ ω')) :=
      hf_meas.comp (measurable_consPlay z₀)
    have hf'_bdd : ∀ ω', |f (consPlay z₀ ω')| ≤ C := fun ω' ↦ hf_bdd _
    have hint_comp' : MeasureTheory.Integrable (fun ω' : Play G ↦ f (consPlay z₀ ω'))
        ((playKernel G (shiftMax σ z₀) (shiftMin π z₀)) ∘ₘ
          ((nextStepPMF G σ π 0 (fun _ ↦ z₀)).toMeasure.map
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)).symm)) :=
      MeasureTheory.Integrable.of_bound hf'_meas.aestronglyMeasurable C
        (Filter.Eventually.of_forall hf'_bdd)
    have hdisc' : Measurable
        (fun z₁ : Step G ↦ ∫ ω', f (consPlay z₀ ω') ∂(playKernel G (shiftMax σ z₀)
          (shiftMin π z₀) (fun _ ↦ z₁))) :=
      fun _ _ ↦ trivial
    have hmeas_x' : Measurable
        (fun x : (i : Finset.Iic 0) → Step G ↦
          ∫ ω', f (consPlay z₀ ω') ∂(playKernel G (shiftMax σ z₀) (shiftMin π z₀) x)) := by
      have h1 : (fun x : (i : Finset.Iic 0) → Step G ↦
          ∫ ω', f (consPlay z₀ ω') ∂(playKernel G (shiftMax σ z₀) (shiftMin π z₀) x)) =
          (fun z₁ : Step G ↦
            ∫ ω', f (consPlay z₀ ω') ∂(playKernel G (shiftMax σ z₀)
              (shiftMin π z₀) (fun _ ↦ z₁))) ∘
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)) := by
        funext x
        congr 1
        congr 1
        funext ⟨i, hi⟩
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
        subst hi0
        rfl
      rw [h1]
      exact hdisc'.comp (MeasurableEquiv.piUnique _).measurable
    rw [MeasureTheory.Measure.comp_eq_comp_const_apply,
      ProbabilityTheory.Kernel.integral_comp
        (by rwa [← MeasureTheory.Measure.comp_eq_comp_const_apply]),
      ProbabilityTheory.Kernel.const_apply]
    change ∫ x, (∫ ω', f (consPlay z₀ ω') ∂(playKernel G (shiftMax σ z₀) (shiftMin π z₀) x))
        ∂((nextStepPMF G σ π 0 (fun _ ↦ z₀)).toMeasure.map
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Step G)).symm) = _
    rw [MeasureTheory.integral_map (MeasurableEquiv.piUnique _).symm.measurable.aemeasurable
        hmeas_x'.aestronglyMeasurable]
    rw [integral_toMeasure_pmf (nextStepPMF G σ π 0 (fun _ ↦ z₀)) (C := C) fun z₁ ↦ ?_]
    · simp only [nextStepPMF]
      rw [expect_bind _ _ (C := C) fun _ ↦ by
        rw [← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        exact (MeasureTheory.integral_mono_ae
          (hint_traj (shiftMax σ z₀) (shiftMin π z₀) _ hf'_meas hf'_bdd).norm
          (MeasureTheory.integrable_const C) (Filter.Eventually.of_forall hf'_bdd)).trans
          (by simp)]
      refine tsum_congr fun s₁ ↦ ?_
      dsimp only
      congr 1
      rw [h_unfold_gen s₁ (shiftMax σ z₀) (shiftMin π z₀) hf'_meas hf'_bdd, initStepPMF]
      rfl
    · rw [← Real.norm_eq_abs]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        ((MeasureTheory.integral_mono_ae
          (hint_traj (shiftMax σ z₀) (shiftMin π z₀) _ hf'_meas hf'_bdd).norm
          (MeasureTheory.integrable_const C) (Filter.Eventually.of_forall hf'_bdd)).trans
          (by simp))
  rw [h_unfold_gen s₀ σ π hf_meas hf_bdd, initStepPMF, expect_bind _ _ (C := C) fun _ ↦ by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    exact (MeasureTheory.integral_mono_ae (hint_traj σ π _ hf_meas hf_bdd).norm
      (MeasureTheory.integrable_const C) (Filter.Eventually.of_forall hf_bdd)).trans (by simp)]
  refine tsum_congr fun a ↦ ?_
  dsimp only
  congr 1
  rw [expect_bind _ _ (C := C) fun _ ↦ by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    exact (MeasureTheory.integral_mono_ae (hint_traj σ π _ hf_meas hf_bdd).norm
      (MeasureTheory.integrable_const C) (Filter.Eventually.of_forall hf_bdd)).trans (by simp)]
  refine tsum_congr fun b ↦ ?_
  dsimp only
  congr 1
  rw [expect_pure]
  exact h_step_z ⟨s₀, a, b⟩

/-- **One-step probability unfolding** for measurable events $E \subseteq Z^\omega$. -/
theorem playProb_step (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G)
    {E : Set (Play G)} (hE : MeasurableSet E) :
    playProb G s₀ σ π E =
      expect (σ (History.single s₀)) fun a ↦
        expect (π (History.single s₀)) fun b ↦
          expect (G.trans s₀ a b) fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
              (consPlay ⟨s₀, a, b⟩ ⁻¹' E) := by
  have h1 : (E.indicator (1 : Play G → ℝ)) = E.indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [playProb_eq_playExpect_indicator G s₀ σ π hE, h1,
    playExpect_step G s₀ σ π (measurable_const.indicator hE) (C := 1) fun ω ↦ by
      by_cases hω : ω ∈ E <;> simp [hω]]
  refine tsum_congr fun a ↦ ?_
  dsimp only
  congr 1
  refine tsum_congr fun b ↦ ?_
  dsimp only
  congr 1
  refine tsum_congr fun s₁ ↦ ?_
  dsimp only
  congr 1
  rw [playProb_eq_playExpect_indicator G s₁ _ _ (hE.preimage (measurable_consPlay _))]
  rfl

/-- Probability $1$ that the initial step starts at state $s_0$. -/
theorem playProb_state_zero (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) :
    playProb G s₀ σ π {ω : Play G | (ω 0).state = s₀} = 1 := by
  have hz : Measurable (fun z : Step G ↦ z.state) := fun _ _ ↦ trivial
  have hm : MeasurableSet {ω : Play G | (ω 0).state = s₀} :=
    (hz.comp (measurable_pi_apply 0)) (measurableSet_singleton s₀)
  rw [playProb_step G s₀ σ π hm]
  have hpre : ∀ a b, consPlay (⟨s₀, a, b⟩ : Step G) ⁻¹' {ω : Play G | (ω 0).state = s₀} =
      Set.univ := by
    intro a b
    ext ω
    simp
  refine (tsum_congr fun a ↦ ?_).trans (expect_const (σ (History.single s₀)) 1)
  dsimp only
  congr 1
  refine (tsum_congr fun b ↦ ?_).trans (expect_const (π (History.single s₀)) 1)
  dsimp only
  rw [hpre a b]
  simp only [playProb, MeasureTheory.measure_univ, ENNReal.toReal_one, expect_const]

end TrajectoryMeasure

section ObjectivesAndValues

universe u v w

variable {S : Type u}

/-- Finite-horizon reachability event $\mathrm{Reach}_n(T) \subseteq Z^\omega$: plays visiting
$T \subseteq S$ within at most $n$ steps. -/
def reachWithinSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) (n : ℕ) : Set (Play G) :=
  {ω : Play G | ∃ k ≤ n, (ω k).state ∈ T}

/-- Reachability event $\mathrm{Reach}(T) \subseteq Z^\omega$: plays visiting $T \subseteq S$
at least once. -/
def reachSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) : Set (Play G) :=
  {ω : Play G | ∃ k : ℕ, (ω k).state ∈ T}

/-- Safety event $\mathrm{Avoid}(T) = Z^\omega \setminus \mathrm{Reach}(T)$: plays never
visiting $T \subseteq S$. -/
def avoidSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) : Set (Play G) :=
  (reachSet G T)ᶜ

/-- Reachability of a single target state $\top$: $\mathrm{Reach}(\{\top\})$. -/
abbrev reachTarget (G : ConcurrentGame.{u, v, w} S) (top : S) : Set (Play G) :=
  reachSet G {top}

/-- Finite-horizon reachability of a single target state $\top$: $\mathrm{Reach}_n(\{\top\})$. -/
abbrev reachWithinTarget (G : ConcurrentGame.{u, v, w} S) (top : S) (n : ℕ) : Set (Play G) :=
  reachWithinSet G {top} n

/-- Safety objective avoiding a single state $\bot$: $\mathrm{Avoid}(\{\bot\})$. -/
abbrev avoidTarget (G : ConcurrentGame.{u, v, w} S) (bot : S) : Set (Play G) :=
  avoidSet G {bot}

lemma reachSet_def (G : ConcurrentGame.{u, v, w} S) (T : Set S) :
    reachSet G T = {ω : Play G | ∃ k : ℕ, (ω k).state ∈ T} :=
  rfl

lemma avoidSet_def (G : ConcurrentGame.{u, v, w} S) (T : Set S) :
    avoidSet G T = (reachSet G T)ᶜ :=
  rfl

lemma reachTarget_def (G : ConcurrentGame.{u, v, w} S) (top : S) :
    reachTarget G top = reachSet G {top} :=
  rfl

lemma reachWithinTarget_def (G : ConcurrentGame.{u, v, w} S) (top : S) (n : ℕ) :
    reachWithinTarget G top n = reachWithinSet G {top} n :=
  rfl

lemma avoidTarget_def (G : ConcurrentGame.{u, v, w} S) (bot : S) :
    avoidTarget G bot = avoidSet G {bot} :=
  rfl

lemma measurableSet_reachWithinSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) (n : ℕ) :
    MeasurableSet (reachWithinSet G T n) := by
  have heq : reachWithinSet G T n =
      ⋃ k ∈ Finset.range (n + 1), {ω : Play G | (ω k).state ∈ T} := by
    ext ω
    simp [reachWithinSet]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  have hz : Measurable (fun z : Step G ↦ z.state) := fun _ _ ↦ trivial
  have hm : Measurable (fun ω : Play G ↦ (ω k).state) := hz.comp (measurable_pi_apply k)
  exact hm trivial

lemma measurableSet_reachSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) :
    MeasurableSet (reachSet G T) := by
  have heq : reachSet G T = ⋃ n : ℕ, reachWithinSet G T n := by
    ext ω
    simp only [reachSet, reachWithinSet, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_reachWithinSet G T)

lemma measurableSet_avoidSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) :
    MeasurableSet (avoidSet G T) :=
  (measurableSet_reachSet G T).compl

lemma reachWithinSet_mono (G : ConcurrentGame.{u, v, w} S) (T : Set S) {m n : ℕ} (h : m ≤ n) :
    reachWithinSet G T m ⊆ reachWithinSet G T n :=
  fun _ ⟨k, hk, hT⟩ ↦ ⟨k, hk.trans h, hT⟩

lemma reachWithinSet_subset_reachSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) (n : ℕ) :
    reachWithinSet G T n ⊆ reachSet G T :=
  fun _ ⟨k, _, hT⟩ ↦ ⟨k, hT⟩

lemma reachSet_eq_iUnion_reachWithinSet (G : ConcurrentGame.{u, v, w} S) (T : Set S) :
    reachSet G T = ⋃ n : ℕ, reachWithinSet G T n := by
  ext ω
  simp only [reachSet, reachWithinSet, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩

/-- Convergence of finite-horizon reachability probabilities to unbounded reachability
probability: $\lim_{n \to \infty} \mathcal{P}_{G, s_0, \sigma, \pi}(\mathrm{Reach}_n(T)) =
\mathcal{P}_{G, s_0, \sigma, \pi}(\mathrm{Reach}(T))$. -/
theorem tendsto_playProb_reachWithinSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (T : Set S) :
    Filter.Tendsto (fun n ↦ playProb G s₀ σ π (reachWithinSet G T n))
      Filter.atTop (nhds (playProb G s₀ σ π (reachSet G T))) := by
  have hmono : Monotone (reachWithinSet G T) := fun _ _ h ↦ reachWithinSet_mono G T h
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := playMeasure G s₀ σ π) hmono
  rw [← reachSet_eq_iUnion_reachWithinSet G T] at htend
  exact (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp htend

/-- One-step unfolding of $\mathrm{Reach}_0(T)$. -/
theorem playProb_reachWithinSet_zero (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (T : Set S) [DecidablePred (· ∈ T)] :
    playProb G s₀ σ π (reachWithinSet G T 0) = if s₀ ∈ T then 1 else 0 := by
  have heq : reachWithinSet G T 0 = {ω : Play G | (ω 0).state ∈ T} := by
    ext ω
    simp [reachWithinSet]
  rw [heq]
  by_cases hs : s₀ ∈ T
  · rw [ite_eq_left hs]
    have hsub : {ω : Play G | (ω 0).state = s₀} ⊆ {ω : Play G | (ω 0).state ∈ T} := by
      intro ω hω
      change (ω 0).state = s₀ at hω
      change (ω 0).state ∈ T
      rwa [hω]
    exact le_antisymm (playProb_le_one _ _ _ _ _)
      ((playProb_state_zero G s₀ σ π).symm.trans_le (playProb_mono _ _ _ _ hsub))
  · rw [ite_eq_right hs]
    have hdisj : {ω : Play G | (ω 0).state = s₀} ⊆ ({ω : Play G | (ω 0).state ∈ T})ᶜ := by
      intro ω hω hmem
      change (ω 0).state = s₀ at hω
      change (ω 0).state ∈ T at hmem
      rw [hω] at hmem
      exact hs hmem
    have hz : Measurable (fun z : Step G ↦ z.state) := fun _ _ ↦ trivial
    have hm : MeasurableSet {ω : Play G | (ω 0).state ∈ T} :=
      (hz.comp (measurable_pi_apply 0)) trivial
    have hcomp := playProb_compl G s₀ σ π hm
    have h1 : playProb G s₀ σ π ({ω : Play G | (ω 0).state ∈ T})ᶜ = 1 :=
      le_antisymm (playProb_le_one _ _ _ _ _)
        ((playProb_state_zero G s₀ σ π).symm.trans_le (playProb_mono _ _ _ _ hdisj))
    linarith

/-- One-step unfolding of $\mathrm{Reach}_{n+1}(T)$ when $s_0 \notin T$. -/
theorem playProb_reachWithinSet_succ_of_not_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {s₀ : S} (hs₀ : s₀ ∉ T) (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    playProb G s₀ σ π (reachWithinSet G T (n + 1)) =
      expect (σ (History.single s₀)) fun a ↦
        expect (π (History.single s₀)) fun b ↦
          expect (G.trans s₀ a b) fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
              (reachWithinSet G T n) := by
  rw [playProb_step G s₀ σ π (measurableSet_reachWithinSet G T (n + 1))]
  refine tsum_congr fun a ↦ ?_
  dsimp only
  congr 1
  refine tsum_congr fun b ↦ ?_
  dsimp only
  have hpre : consPlay (⟨s₀, a, b⟩ : Step G) ⁻¹' reachWithinSet G T (n + 1) =
      reachWithinSet G T n := by
    ext ω
    simp only [Set.mem_preimage, reachWithinSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, hT⟩
      cases k with
      | zero => exact (hs₀ hT).elim
      | succ m => exact ⟨m, Nat.succ_le_succ_iff.mp hk, hT⟩
    · rintro ⟨m, hm, hT⟩
      exact ⟨m + 1, Nat.succ_le_succ hm, hT⟩
  simp [hpre]

/-- One-step unfolding of $\mathrm{Reach}_{n+1}(T)$ when $s_0 \in T$. -/
theorem playProb_reachWithinSet_succ_of_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {s₀ : S} (hs₀ : s₀ ∈ T) (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    playProb G s₀ σ π (reachWithinSet G T (n + 1)) = 1 := by
  classical
  have h0 : playProb G s₀ σ π (reachWithinSet G T 0) = 1 := by
    rw [playProb_reachWithinSet_zero, ite_eq_left hs₀]
  exact le_antisymm (playProb_le_one _ _ _ _ _)
    (h0.symm.trans_le (playProb_mono _ _ _ _ (reachWithinSet_mono G T (Nat.zero_le _))))

/-- Player duality for finite-horizon reachability probabilities. -/
theorem playProb_reachWithinSet_dual (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (T : Set S) (n : ℕ) :
    playProb G.dual s₀ π.toDual σ.toDual (reachWithinSet G.dual T n) =
      playProb G s₀ σ π (reachWithinSet G T n) := by
  classical
  induction n generalizing s₀ σ π with
  | zero =>
    rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
  | succ k ih =>
    by_cases hs₀ : s₀ ∈ T
    · rw [playProb_reachWithinSet_succ_of_mem G.dual hs₀,
        playProb_reachWithinSet_succ_of_mem G hs₀]
    · rw [playProb_reachWithinSet_succ_of_not_mem G.dual hs₀,
        playProb_reachWithinSet_succ_of_not_mem G hs₀]
      rw [expect_comm (π.toDual (History.single s₀)) (σ.toDual (History.single s₀))
        (fun b a ↦ expect (G.dual.trans s₀ b a) fun s₁ ↦
          playProb G.dual s₁ (shiftMax π.toDual ⟨s₀, b, a⟩)
            (shiftMin σ.toDual ⟨s₀, b, a⟩) (reachWithinSet G.dual T k))
        (C := 1) fun b a ↦ by
          refine abs_expect_le _ fun s₁ ↦ ?_
          rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
          exact playProb_le_one _ _ _ _ _]
      change expect (σ (History.single s₀)) _ = expect (σ (History.single s₀)) _
      refine tsum_congr fun a ↦ ?_
      dsimp only
      congr 1
      change expect (π (History.single s₀)) _ = expect (π (History.single s₀)) _
      refine tsum_congr fun b ↦ ?_
      dsimp only
      congr 1
      change expect (G.trans s₀ a b) _ = expect (G.trans s₀ a b) _
      refine tsum_congr fun s₁ ↦ ?_
      dsimp only
      congr 1
      exact ih s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)

/-- Player duality for unbounded reachability probabilities. -/
theorem playProb_reachSet_dual (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (T : Set S) :
    playProb G.dual s₀ π.toDual σ.toDual (reachSet G.dual T) =
      playProb G s₀ σ π (reachSet G T) := by
  have h1 := tendsto_playProb_reachWithinSet G.dual s₀ π.toDual σ.toDual T
  have h2 := tendsto_playProb_reachWithinSet G s₀ σ π T
  simp_rw [playProb_reachWithinSet_dual G s₀ σ π T] at h1
  exact tendsto_nhds_unique h1 h2

/-- Player duality for safety probabilities:
$\mathcal{P}_{G, s_0, \sigma, \pi}(\mathrm{Avoid}(T)) =
1 - \mathcal{P}_{G^{\mathrm{dual}}, s_0, \pi^{\mathrm{toDual}}, \sigma^{\mathrm{toDual}}}
(\mathrm{Reach}(T))$. -/
theorem playProb_avoidSet_eq_one_sub_dual (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (T : Set S) :
    playProb G s₀ σ π (avoidSet G T) =
      1 - playProb G.dual s₀ π.toDual σ.toDual (reachSet G.dual T) := by
  rw [avoidSet, playProb_compl G s₀ σ π (measurableSet_reachSet G T),
    playProb_reachSet_dual G s₀ σ π T]

/-- Lower value $\mathrm{val}^\downarrow_{\mathcal{G}, E}(s_0) =
\sup_{\sigma \in \Sigma} \inf_{\pi \in \Pi} \mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}(E)$. -/
noncomputable def lowerVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) : ℝ :=
  sSup (Set.range fun σ : StrategyMax G ↦
    sInf (Set.range fun π : StrategyMin G ↦ playProb G s₀ σ π E))

/-- Upper value $\mathrm{val}^\uparrow_{\mathcal{G}, E}(s_0) =
\inf_{\pi \in \Pi} \sup_{\sigma \in \Sigma} \mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}(E)$. -/
noncomputable def upperVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) : ℝ :=
  sInf (Set.range fun π : StrategyMin G ↦
    sSup (Set.range fun σ : StrategyMax G ↦ playProb G s₀ σ π E))

/-- Determinacy predicate $\mathrm{val}^\downarrow_{\mathcal{G}, E}(s_0) =
\mathrm{val}^\uparrow_{\mathcal{G}, E}(s_0)$. -/
def HasValue (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) : Prop :=
  lowerVal G E s₀ = upperVal G E s₀

/-- Value $\mathrm{val}_{\mathcal{G}, E}(s_0)$ of state $s_0$ for objective $E$. -/
noncomputable def gameVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) : ℝ :=
  lowerVal G E s₀

lemma lowerVal_def (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) :
    lowerVal G E s₀ = sSup (Set.range fun σ : StrategyMax G ↦
      sInf (Set.range fun π : StrategyMin G ↦ playProb G s₀ σ π E)) :=
  rfl

lemma upperVal_def (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) :
    upperVal G E s₀ = sInf (Set.range fun π : StrategyMin G ↦
      sSup (Set.range fun σ : StrategyMax G ↦ playProb G s₀ σ π E)) :=
  rfl

@[simp]
lemma hasValue_iff (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) :
    HasValue G E s₀ ↔ lowerVal G E s₀ = upperVal G E s₀ :=
  Iff.rfl

lemma gameVal_def (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) :
    gameVal G E s₀ = lowerVal G E s₀ :=
  rfl

/-- $\varepsilon$-optimality of a Max strategy $\sigma$ from state $s_0$ for objective $E$. -/
def IsEpsOptimalMax (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) (ε : ℝ) (σ : StrategyMax G) : Prop :=
  ∀ π : StrategyMin G, gameVal G E s₀ - ε ≤ playProb G s₀ σ π E

/-- Optimality ($0$-optimality) of a Max strategy $\sigma$ from state $s_0$ for objective $E$. -/
def IsOptimalMax (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) (σ : StrategyMax G) : Prop :=
  IsEpsOptimalMax G E s₀ 0 σ

@[simp]
lemma isOptimalMax_iff (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) (σ : StrategyMax G) :
    IsOptimalMax G E s₀ σ ↔ ∀ π : StrategyMin G, gameVal G E s₀ ≤ playProb G s₀ σ π E := by
  simp [IsOptimalMax, IsEpsOptimalMax]

lemma lowerVal_le_upperVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s₀ : S) :
    lowerVal G E s₀ ≤ upperVal G E s₀ := by
  have hnonempty_σ : Nonempty (StrategyMax G) :=
    ⟨fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some⟩
  have hnonempty_π : Nonempty (StrategyMin G) :=
    ⟨fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some⟩
  have hbdd_below : ∀ σ : StrategyMax G,
      BddBelow (Set.range fun π : StrategyMin G ↦ playProb G s₀ σ π E) := fun _ ↦
    ⟨0, by rintro _ ⟨π, rfl⟩; exact playProb_nonneg _ _ _ _ _⟩
  have hbdd_above : ∀ π : StrategyMin G,
      BddAbove (Set.range fun σ : StrategyMax G ↦ playProb G s₀ σ π E) := fun _ ↦
    ⟨1, by rintro _ ⟨σ, rfl⟩; exact playProb_le_one _ _ _ _ _⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨σ, rfl⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  exact (csInf_le (hbdd_below σ) ⟨π, rfl⟩).trans (le_csSup (hbdd_above π) ⟨σ, rfl⟩)

end ObjectivesAndValues

end Papers.arxiv_2401_13390
