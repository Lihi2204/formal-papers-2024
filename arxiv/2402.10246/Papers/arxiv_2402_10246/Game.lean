module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yehonatan Fridman,
   "A Random-Player Game and Derangement Numbers", arXiv:2402.10246v1,
   https://arxiv.org/abs/2402.10246v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Alternating Random-Player Pile Game: Markov Model and Winning-Probability Recurrences

This file formalizes the stochastic pile-removal game between a random player $\mathfrak{R}$ and a
deterministic player $\mathfrak{D}$ starting from a pile of $n$ elements, as a homogeneous
discrete-time Markov chain on `PileGamePlayer × ℕ`.

In state `(p, m)`, player `p` is to move with `m` elements remaining in the pile. When `m = 0`, the
pile has been cleared on the preceding turn (or initialized empty at `n = 0`), so `(p, 0)` is an
absorbing terminal state recording that `p.other` won: `(.deterministic, 0)` records a win by the
random player $\mathfrak{R}$, and `(.random, 0)` records a win by the deterministic player
$\mathfrak{D}$ (including the empty-pile convention $R_0 = 0$). From `(.deterministic, m + 1)`,
$\mathfrak{D}$ deterministically removes $1$ element to reach `(.random, m)`. From
`(.random, m + 1)`, $\mathfrak{R}$ removes $k \in \{1, \dots, m + 1\}$ elements uniformly at
random, transitioning to `(.deterministic, m + 1 - k)` with probability $(m + 1)^{-1}$.

From the Markov path law `pileGameLaw n`, we establish history-independent conditional transition
probabilities with respect to the natural filtration `Filtration.piLE`, almost-sure termination by
step `n`, equivalence between terminal-state absorption and pile-clearing transition events, the
partition identity $D_n + R_n = 1$, the base values at $n = 0, 1, 2$, and the first-step
conditioning and three-term recurrences for $R_n$.

## Main declarations

* `Papers.arxiv_2402_10246.PileGamePlayer`: the two players (`random` and `deterministic`) and
  opponent involution `PileGamePlayer.other`.
* `Papers.arxiv_2402_10246.pileGameStepPMF`, `Papers.arxiv_2402_10246.pileGameKernel`,
  `Papers.arxiv_2402_10246.pileGameLaw`: one-step transition PMF, Markov transition kernel, and path
  law started at `(.random, n)`.
* `Papers.arxiv_2402_10246.pileGameLaw_inter_step_random`,
  `Papers.arxiv_2402_10246.pileGameLaw_inter_step_deterministic`: history-independent conditional
  step laws with respect to `Filtration.piLE`.
* `Papers.arxiv_2402_10246.pileGameRandomWinsEvent`,
  `Papers.arxiv_2402_10246.pileGameDeterministicWinsEvent`,
  `Papers.arxiv_2402_10246.pileGameRandomClearsEvent`,
  `Papers.arxiv_2402_10246.pileGameDeterministicClearsEvent`: winning and pile-clearing sample-path
  events, together with measurability, bounded termination (`pileGameLaw_ae_snd_eq_zero`), and
  almost-sure equivalences.
* `Papers.arxiv_2402_10246.randomWinProb`, `Papers.arxiv_2402_10246.deterministicWinProb`: real
  event probabilities $R_n$ and $D_n$ under `pileGameLaw n`, their partition identity
  `deterministicWinProb_add_randomWinProb`, and base cases at $0, 1, 2$.
* `Papers.arxiv_2402_10246.randomWinProb_eq_cond_sum`,
  `Papers.arxiv_2402_10246.randomWinProb_eq_sum_Icc_add_inv`,
  `Papers.arxiv_2402_10246.randomWinProb_eq_sum_Iic_add_one`,
  `Papers.arxiv_2402_10246.randomWinProb_eq_sum_range_add_one`: first-step Markov conditioning
  formulas for $R_n$.
* `Papers.arxiv_2402_10246.randomWinProb_eq_div_one_add_sub_two_add_sum`,
  `Papers.arxiv_2402_10246.randomWinProb_rec`,
  `Papers.arxiv_2402_10246.natCast_mul_randomWinProb_eq`: second-order linear recurrence for $R_n$.

## Source correspondence

* `main.tex` (`arXiv:2402.10246v1`), Section 1 (Game Definition):
  `PileGamePlayer`, `pileGameStepPMF`, `pileGameKernel`, `pileGameLaw`,
  `pileGameLaw_inter_step_random`, `pileGameLaw_inter_step_deterministic`, `randomWinProb`,
  `deterministicWinProb`, `deterministicWinProb_add_randomWinProb`.
* `main.tex` (`arXiv:2402.10246v1`), Section 2, base cases
  ($R_0 = 0$, $R_1 = 1$, $R_2 = 1/2$): `randomWinProb_zero`, `deterministicWinProb_zero`,
  `randomWinProb_one`, `deterministicWinProb_one`, `randomWinProb_two`,
  `deterministicWinProb_two`.
* `main.tex` (`arXiv:2402.10246v1`), Equation `\label{eq1}`:
  `randomWinProb_eq_cond_sum`, `randomWinProb_eq_sum_Icc_add_inv`,
  `randomWinProb_eq_sum_Iic_add_one`, `randomWinProb_eq_sum_range_add_one`.
* `main.tex` (`arXiv:2402.10246v1`), Equation `\label{eq2}`:
  `randomWinProb_eq_div_one_add_sub_two_add_sum`, `randomWinProb_rec`,
  `natCast_mul_randomWinProb_eq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2402_10246

/-! ### Players and state space -/

/-- The two players in the alternating pile-removal game: the random player $\mathfrak{R}$ and the
deterministic player $\mathfrak{D}$. -/
inductive PileGamePlayer : Type
  /-- The random player $\mathfrak{R}$, who removes a uniformly chosen positive number of elements
  from the current pile and moves first. -/
  | random
  /-- The deterministic player $\mathfrak{D}$, who removes exactly one element on each turn. -/
  | deterministic
  deriving DecidableEq

/-- Finite enumeration of the two players in the pile-removal game. -/
instance : Fintype PileGamePlayer where
  elems := {.random, .deterministic}
  complete p := by cases p <;> simp

/-- Discrete measurable-space structure on `PileGamePlayer`. -/
instance : MeasurableSpace PileGamePlayer := ⊤

/-- Singletons in `PileGamePlayer` are measurable in the discrete σ-algebra. -/
instance : MeasurableSingletonClass PileGamePlayer := ⟨fun _ ↦ trivial⟩

/-- The opposing player in the two-player alternating pile game. -/
@[expose]
def PileGamePlayer.other : PileGamePlayer → PileGamePlayer
  | .random => .deterministic
  | .deterministic => .random

/-- Unfolding equation for `PileGamePlayer.other`. -/
theorem PileGamePlayer.other_def (p : PileGamePlayer) :
    p.other = match p with | .random => .deterministic | .deterministic => .random := by rfl

@[simp, grind =]
theorem PileGamePlayer.other_random : PileGamePlayer.random.other = .deterministic := rfl

@[simp, grind =]
theorem PileGamePlayer.other_deterministic : PileGamePlayer.deterministic.other = .random := rfl

@[simp, grind =]
theorem PileGamePlayer.other_other (p : PileGamePlayer) : p.other.other = p := by
  cases p <;> rfl

/-- Neither player is equal to its opponent. -/
theorem PileGamePlayer.other_ne_self (p : PileGamePlayer) : p.other ≠ p := by
  cases p <;> decide

/-! ### Transition PMF, Markov kernel, and path law -/

private noncomputable def pileGameRandomWeights (m : ℕ) (s : PileGamePlayer × ℕ) : ℝ≥0∞ :=
  if s.1 = .deterministic ∧ s.2 < m + 1 then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0

private def pileGameRandomSupport (m : ℕ) : Finset (PileGamePlayer × ℕ) :=
  (Finset.range (m + 1)).image fun j ↦ (.deterministic, j)

private lemma pileGameRandomWeights_sum (m : ℕ) :
    ∑ s ∈ pileGameRandomSupport m, pileGameRandomWeights m s = 1 := by
  rw [pileGameRandomSupport, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
  have hcongr : ∀ j ∈ Finset.range (m + 1),
      pileGameRandomWeights m (.deterministic, j) = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro j hj
    simp [pileGameRandomWeights, Finset.mem_range.mp hj]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    (ENNReal.natCast_ne_top _)

private lemma pileGameRandomWeights_outside (m : ℕ) (s : PileGamePlayer × ℕ)
    (hs : s ∉ pileGameRandomSupport m) : pileGameRandomWeights m s = 0 := by
  simp only [pileGameRandomWeights, ite_eq_right_iff, and_imp]
  intro hp hj
  exfalso
  apply hs
  rw [pileGameRandomSupport, Finset.mem_image]
  exact ⟨s.2, Finset.mem_range.mpr hj, Prod.ext hp.symm rfl⟩

/-- One-step transition probability mass function of the alternating pile game: terminal states
`(p, 0)` are absorbing, `(.deterministic, m + 1)` steps deterministically to `(.random, m)`, and
`(.random, m + 1)` chooses uniformly among `{(.deterministic, j) | j < m + 1}` (removing
$k \in \{1, \dots, m + 1\}$ elements with equal probability $(m + 1)^{-1}$). -/
noncomputable def pileGameStepPMF : PileGamePlayer × ℕ → PMF (PileGamePlayer × ℕ)
  | (p, 0) => PMF.pure (p, 0)
  | (.deterministic, m + 1) => PMF.pure (.random, m)
  | (.random, m + 1) =>
      PMF.ofFinset (pileGameRandomWeights m) (pileGameRandomSupport m)
        (pileGameRandomWeights_sum m) (pileGameRandomWeights_outside m)

/-- Pointwise characterization of `pileGameStepPMF` on every game state. -/
theorem pileGameStepPMF_def (s t : PileGamePlayer × ℕ) :
    pileGameStepPMF s t =
      match s with
      | (p, 0) => PMF.pure (p, 0) t
      | (.deterministic, m + 1) => PMF.pure (.random, m) t
      | (.random, m + 1) =>
          if t.1 = .deterministic ∧ t.2 < m + 1 then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rcases s with ⟨p, _ | m⟩
  · rfl
  · cases p <;> rfl

@[simp]
theorem pileGameStepPMF_zero (p : PileGamePlayer) :
    pileGameStepPMF (p, 0) = PMF.pure (p, 0) := by rfl

@[simp]
theorem pileGameStepPMF_deterministic_succ (m : ℕ) :
    pileGameStepPMF (.deterministic, m + 1) = PMF.pure (.random, m) := by rfl

@[simp]
theorem pileGameStepPMF_random_apply_deterministic_of_lt {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    pileGameStepPMF (.random, m) (.deterministic, j) = (m : ℝ≥0∞)⁻¹ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pileGameStepPMF, PMF.ofFinset_apply, pileGameRandomWeights]
  simp [hj]

/-- Removing $k \in \{1, \dots, m\}$ elements on $\mathfrak{R}$'s turn from a pile of size $m \ge 1$
transitions to `(.deterministic, m - k)` with probability $m^{-1}$. -/
theorem pileGameStepPMF_random_apply {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    pileGameStepPMF (.random, m) (.deterministic, m - k) = (m : ℝ≥0∞)⁻¹ :=
  pileGameStepPMF_random_apply_deterministic_of_lt hm (Nat.sub_lt_self hk1 hkm)

@[simp]
theorem pileGameStepPMF_random_apply_random {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    pileGameStepPMF (.random, m) (.random, j) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pileGameStepPMF, PMF.ofFinset_apply, pileGameRandomWeights]
  simp

@[simp]
theorem pileGameStepPMF_random_apply_of_le {m j : ℕ} (hm : 1 ≤ m) (hj : m ≤ j) :
    pileGameStepPMF (.random, m) (.deterministic, j) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hnot : ¬ j < m' + 1 := Nat.not_lt.mpr hj
  rw [pileGameStepPMF, PMF.ofFinset_apply, pileGameRandomWeights]
  simp [hnot]

/-- Markov transition kernel of the alternating pile game on `PileGamePlayer × ℕ`. -/
noncomputable def pileGameKernel : Kernel (PileGamePlayer × ℕ) (PileGamePlayer × ℕ) :=
  Kernel.ofPMF pileGameStepPMF

/-- Unfolding equation for `pileGameKernel`. -/
theorem pileGameKernel_def : pileGameKernel = Kernel.ofPMF pileGameStepPMF := by rfl

private lemma pileGameKernel_apply (s : PileGamePlayer × ℕ) :
    pileGameKernel s = (pileGameStepPMF s).toMeasure := by
  rw [pileGameKernel_def, Kernel.ofPMF_apply]

/-- `pileGameKernel` is a Markov transition kernel. -/
instance : IsMarkovKernel pileGameKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

@[simp]
theorem pileGameKernel_apply_singleton (s t : PileGamePlayer × ℕ) :
    pileGameKernel s {t} = pileGameStepPMF s t :=
  Kernel.ofPMF_apply_singleton pileGameStepPMF s t

/-- Path law of the alternating pile game initialized with `n` elements and the random player
$\mathfrak{R}$ moving first. -/
noncomputable def pileGameLaw (n : ℕ) : Measure (ℕ → PileGamePlayer × ℕ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (.random, n)) pileGameKernel

/-- Unfolding equation for `pileGameLaw`. -/
theorem pileGameLaw_def (n : ℕ) :
    pileGameLaw n =
      TauCeti.Probability.markovChainLaw (Measure.dirac (.random, n)) pileGameKernel := by rfl

/-- The path law of the pile game from initial pile size `n` is a probability measure. -/
instance (n : ℕ) : IsProbabilityMeasure (pileGameLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))

/-- History-independent uniform move law for $\mathfrak{R}$: on any event `B` measurable with
respect to the natural filtration up to time `t` on which the state at time `t` is `(.random, m)`
with `1 ≤ m`, removing `k` elements (`1 ≤ k ≤ m`) occurs with conditional probability `m⁻¹`. -/
theorem pileGameLaw_inter_step_random (n t : ℕ) {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k)
    (hkm : k ≤ m) {B : Set (ℕ → PileGamePlayer × ℕ)} (hB : MeasurableSet[Filtration.piLE t] B)
    (hBt : ∀ ω ∈ B, ω t = (.random, m)) :
    pileGameLaw n (B ∩ {ω | ω (t + 1) = (.deterministic, m - k)}) =
      (m : ℝ≥0∞)⁻¹ * pileGameLaw n B := by
  have hBm : MeasurableSet B := Filtration.le Filtration.piLE t B hB
  have hpre : {ω : ℕ → PileGamePlayer × ℕ | ω (t + 1) = (.deterministic, m - k)} =
      (fun ω ↦ ω (t + 1)) ⁻¹' {(.deterministic, m - k)} := rfl
  rw [pileGameLaw_def, hpre,
    Measure.markovChainLaw_inter_preimage_eval_succ _ _ t hB (measurableSet_singleton _)]
  have hcongr : Set.EqOn (fun ω : ℕ → PileGamePlayer × ℕ ↦
      pileGameKernel (ω t) {(.deterministic, m - k)}) (fun _ ↦ (m : ℝ≥0∞)⁻¹) B := by
    intro ω hω
    dsimp only
    rw [hBt ω hω, pileGameKernel_apply_singleton, pileGameStepPMF_random_apply hm hk1 hkm]
  rw [setLIntegral_congr_fun hBm hcongr, setLIntegral_const]

/-- History-independent deterministic move law for $\mathfrak{D}$: on any event `B` measurable with
respect to `Filtration.piLE t` on which the state at time `t` is `(.deterministic, m)` with
`1 ≤ m`, the chain transitions at time `t + 1` to `(.random, m - 1)` with full measure on `B`. -/
theorem pileGameLaw_inter_step_deterministic (n t : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {B : Set (ℕ → PileGamePlayer × ℕ)} (hB : MeasurableSet[Filtration.piLE t] B)
    (hBt : ∀ ω ∈ B, ω t = (.deterministic, m)) :
    pileGameLaw n (B ∩ {ω | ω (t + 1) = (.random, m - 1)}) = pileGameLaw n B := by
  have hBm : MeasurableSet B := Filtration.le Filtration.piLE t B hB
  have hpre : {ω : ℕ → PileGamePlayer × ℕ | ω (t + 1) = (.random, m - 1)} =
      (fun ω ↦ ω (t + 1)) ⁻¹' {(.random, m - 1)} := rfl
  rw [pileGameLaw_def, hpre,
    Measure.markovChainLaw_inter_preimage_eval_succ _ _ t hB (measurableSet_singleton _)]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hcongr : Set.EqOn (fun ω : ℕ → PileGamePlayer × ℕ ↦
      pileGameKernel (ω t) {(.random, m' + 1 - 1)}) (fun _ ↦ 1) B := by
    intro ω hω
    dsimp only
    rw [hBt ω hω, Nat.add_sub_cancel, pileGameKernel_apply_singleton,
      pileGameStepPMF_deterministic_succ, PMF.pure_apply_self]
  rw [setLIntegral_congr_fun hBm hcongr, setLIntegral_const, one_mul]

/-! ### Winning events and sample-path absorption -/

/-- Sample-path event on which the random player $\mathfrak{R}$ wins, represented by reaching the
absorbing state `(.deterministic, 0)`. -/
def pileGameRandomWinsEvent : Set (ℕ → PileGamePlayer × ℕ) :=
  {ω | ∃ t, ω t = (.deterministic, 0)}

/-- Unfolding equation for `pileGameRandomWinsEvent`. -/
theorem pileGameRandomWinsEvent_def :
    pileGameRandomWinsEvent = {ω | ∃ t, ω t = (.deterministic, 0)} := by rfl

@[simp, grind =]
theorem mem_pileGameRandomWinsEvent_iff (ω : ℕ → PileGamePlayer × ℕ) :
    ω ∈ pileGameRandomWinsEvent ↔ ∃ t, ω t = (.deterministic, 0) := by rfl

/-- Sample-path event on which the deterministic player $\mathfrak{D}$ wins, represented by reaching
the absorbing state `(.random, 0)` (including the empty-pile convention at `n = 0`). -/
def pileGameDeterministicWinsEvent : Set (ℕ → PileGamePlayer × ℕ) :=
  {ω | ∃ t, ω t = (.random, 0)}

/-- Unfolding equation for `pileGameDeterministicWinsEvent`. -/
theorem pileGameDeterministicWinsEvent_def :
    pileGameDeterministicWinsEvent = {ω | ∃ t, ω t = (.random, 0)} := by rfl

@[simp, grind =]
theorem mem_pileGameDeterministicWinsEvent_iff (ω : ℕ → PileGamePlayer × ℕ) :
    ω ∈ pileGameDeterministicWinsEvent ↔ ∃ t, ω t = (.random, 0) := by rfl

/-- Sample-path event on which $\mathfrak{R}$ actively clears a nonempty pile on some turn `t`. -/
def pileGameRandomClearsEvent : Set (ℕ → PileGamePlayer × ℕ) :=
  {ω | ∃ t, (ω t).1 = .random ∧ 1 ≤ (ω t).2 ∧ ω (t + 1) = (.deterministic, 0)}

/-- Unfolding equation for `pileGameRandomClearsEvent`. -/
theorem pileGameRandomClearsEvent_def :
    pileGameRandomClearsEvent =
      {ω | ∃ t, (ω t).1 = .random ∧ 1 ≤ (ω t).2 ∧ ω (t + 1) = (.deterministic, 0)} := by rfl

@[simp, grind =]
theorem mem_pileGameRandomClearsEvent_iff (ω : ℕ → PileGamePlayer × ℕ) :
    ω ∈ pileGameRandomClearsEvent ↔
      ∃ t, (ω t).1 = .random ∧ 1 ≤ (ω t).2 ∧ ω (t + 1) = (.deterministic, 0) := by rfl

/-- Sample-path event on which $\mathfrak{D}$ actively clears a nonempty pile on some turn `t`. -/
def pileGameDeterministicClearsEvent : Set (ℕ → PileGamePlayer × ℕ) :=
  {ω | ∃ t, (ω t).1 = .deterministic ∧ 1 ≤ (ω t).2 ∧ ω (t + 1) = (.random, 0)}

/-- Unfolding equation for `pileGameDeterministicClearsEvent`. -/
theorem pileGameDeterministicClearsEvent_def :
    pileGameDeterministicClearsEvent =
      {ω | ∃ t, (ω t).1 = .deterministic ∧ 1 ≤ (ω t).2 ∧ ω (t + 1) = (.random, 0)} := by rfl

@[simp, grind =]
theorem mem_pileGameDeterministicClearsEvent_iff (ω : ℕ → PileGamePlayer × ℕ) :
    ω ∈ pileGameDeterministicClearsEvent ↔
      ∃ t, (ω t).1 = .deterministic ∧ 1 ≤ (ω t).2 ∧ ω (t + 1) = (.random, 0) := by rfl

/-- `pileGameRandomWinsEvent` is measurable in the product σ-algebra on sample paths. -/
theorem measurableSet_pileGameRandomWinsEvent : MeasurableSet pileGameRandomWinsEvent := by
  rw [pileGameRandomWinsEvent_def, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun t ↦ (measurableSet_singleton _).preimage (measurable_pi_apply t)

/-- `pileGameDeterministicWinsEvent` is measurable in the product σ-algebra on sample paths. -/
theorem measurableSet_pileGameDeterministicWinsEvent :
    MeasurableSet pileGameDeterministicWinsEvent := by
  rw [pileGameDeterministicWinsEvent_def, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun t ↦ (measurableSet_singleton _).preimage (measurable_pi_apply t)

/-- `pileGameRandomClearsEvent` is measurable in the product σ-algebra on sample paths. -/
theorem measurableSet_pileGameRandomClearsEvent : MeasurableSet pileGameRandomClearsEvent := by
  rw [pileGameRandomClearsEvent_def, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun t ↦ ?_
  change MeasurableSet ((fun ω : ℕ → PileGamePlayer × ℕ ↦ (ω t, ω (t + 1))) ⁻¹'
    {st | st.1.1 = .random ∧ 1 ≤ st.1.2 ∧ st.2 = (.deterministic, 0)})
  exact MeasurableSet.of_discrete.preimage
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))

/-- `pileGameDeterministicClearsEvent` is measurable in the product σ-algebra on sample paths. -/
theorem measurableSet_pileGameDeterministicClearsEvent :
    MeasurableSet pileGameDeterministicClearsEvent := by
  rw [pileGameDeterministicClearsEvent_def, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun t ↦ ?_
  change MeasurableSet ((fun ω : ℕ → PileGamePlayer × ℕ ↦ (ω t, ω (t + 1))) ⁻¹'
    {st | st.1.1 = .deterministic ∧ 1 ≤ st.1.2 ∧ st.2 = (.random, 0)})
  exact MeasurableSet.of_discrete.preimage
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))

/-- Pathwise valid one-step transitions supported by `pileGameStepPMF`. -/
private def ValidStep (s t : PileGamePlayer × ℕ) : Prop :=
  match s with
  | (_, 0) => t = s
  | (.deterministic, m + 1) => t = (.random, m)
  | (.random, m + 1) => t.1 = .deterministic ∧ t.2 < m + 1

private lemma validStep_of_stepPMF_ne_zero {s t : PileGamePlayer × ℕ}
    (h : pileGameStepPMF s t ≠ 0) : ValidStep s t := by
  rcases s with ⟨p, _ | m⟩
  · simpa [ValidStep, pileGameStepPMF] using h
  · cases p with
    | deterministic => simpa [ValidStep, pileGameStepPMF] using h
    | random =>
      rw [pileGameStepPMF, PMF.ofFinset_apply, pileGameRandomWeights] at h
      split_ifs at h with hcond
      · exact hcond
      · exact absurd rfl h

private lemma ae_validStep_kernel (s : PileGamePlayer × ℕ) :
    ∀ᵐ t ∂pileGameKernel s, ValidStep s t := by
  rw [pileGameKernel_apply, ae_iff,
    PMF.toMeasure_apply_eq_zero_iff _ .of_discrete, Set.disjoint_left]
  intro t ht hnot
  exact hnot (validStep_of_stepPMF_ne_zero ((PMF.mem_support_iff _ _).mp ht))

private lemma ae_forall_validStep (ν : Measure (PileGamePlayer × ℕ)) [SFinite ν] :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν pileGameKernel,
      ∀ t, ValidStep (ω t) (ω (t + 1)) := by
  rw [ae_all_iff]
  intro t
  have hpair : Measurable fun ω : ℕ → PileGamePlayer × ℕ ↦ (ω t, ω (t + 1)) := by fun_prop
  have hset : MeasurableSet
      {st : (PileGamePlayer × ℕ) × (PileGamePlayer × ℕ) | ValidStep st.1 st.2} := .of_discrete
  rw [← ae_map_iff hpair.aemeasurable hset,
    TauCeti.Probability.markovChainLaw_map_pair_succ,
    Measure.ae_compProd_iff hset]
  exact ae_of_all _ ae_validStep_kernel

private lemma validStep_eq_of_snd_eq_zero {s t : PileGamePlayer × ℕ}
    (h : ValidStep s t) (hs : s.2 = 0) : t = s := by
  rcases s with ⟨p, m⟩
  dsimp at hs
  subst hs
  exact h

private lemma validStep_other_and_lt_of_pos {s t : PileGamePlayer × ℕ}
    (h : ValidStep s t) (hs : 1 ≤ s.2) : t.1 = s.1.other ∧ t.2 < s.2 := by
  rcases s with ⟨p, _ | m⟩
  · omega
  · cases p with
    | deterministic =>
      change t = (.random, m) at h
      subst h
      exact ⟨rfl, Nat.lt_succ_self m⟩
    | random =>
      exact h

private lemma eq_of_ge_of_snd_zero {ω : ℕ → PileGamePlayer × ℕ}
    (hstep : ∀ t, ValidStep (ω t) (ω (t + 1))) {t k : ℕ} (h0 : (ω t).2 = 0) (htk : t ≤ k) :
    ω k = ω t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
  clear htk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, validStep_eq_of_snd_eq_zero (hstep (t + d)) (by rw [ih]; exact h0), ih]

private lemma snd_le_init_sub_of_validStep {ω : ℕ → PileGamePlayer × ℕ}
    (hstep : ∀ t, ValidStep (ω t) (ω (t + 1))) :
    ∀ t, (ω t).2 ≤ (ω 0).2 - t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := snd_le_init_sub_of_validStep hstep t
    by_cases hz : (ω t).2 = 0
    · rw [validStep_eq_of_snd_eq_zero (hstep t) hz, hz]
      exact Nat.zero_le _
    · have hlt := (validStep_other_and_lt_of_pos (hstep t) (Nat.pos_of_ne_zero hz)).2
      omega

/-- Almost surely under `pileGameLaw n`, the pile is empty by time `n`. -/
theorem pileGameLaw_ae_snd_eq_zero (n : ℕ) :
    ∀ᵐ ω ∂pileGameLaw n, (ω n).2 = 0 := by
  rw [pileGameLaw_def]
  filter_upwards [
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero pileGameKernel (.random, n),
    ae_forall_validStep (Measure.dirac (.random, n))] with ω h0 hstep
  have hle := snd_le_init_sub_of_validStep hstep n
  rw [h0] at hle
  omega

/-- For every initial pile size `n`, reaching the random-wins absorbing state `(.deterministic, 0)`
is almost surely equivalent under `pileGameLaw n` to $\mathfrak{R}$ clearing a nonempty pile. -/
theorem pileGameRandomWinsEvent_ae_eq_clears (n : ℕ) :
    pileGameRandomWinsEvent =ᵐ[pileGameLaw n] pileGameRandomClearsEvent := by
  rw [Filter.eventuallyEqSet_iff, pileGameLaw_def]
  filter_upwards [
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero pileGameKernel (.random, n),
    ae_forall_validStep (Measure.dirac (.random, n))] with ω h0 hstep
  simp only [mem_pileGameRandomWinsEvent_iff, mem_pileGameRandomClearsEvent_iff]
  constructor
  · intro hex
    classical
    let t₀ := Nat.find hex
    have ht₀ : ω t₀ = (.deterministic, 0) := Nat.find_spec hex
    rcases eq_or_ne t₀ 0 with hz | hpos
    · exfalso
      rw [hz, h0] at ht₀
      exact absurd (Prod.mk.inj ht₀).1 (by decide)
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have ht1 : ω (s + 1) = (.deterministic, 0) := by
        have hs' : s + 1 = t₀ := hs.symm
        rw [hs', ht₀]
      have hmin : ω s ≠ (.deterministic, 0) := Nat.find_min hex (by omega)
      have hs_pos : 1 ≤ (ω s).2 := by
        by_contra hlt
        have hsz : (ω s).2 = 0 := by omega
        have heq := validStep_eq_of_snd_eq_zero (hstep s) hsz
        rw [ht1] at heq
        exact hmin heq.symm
      have hoth := (validStep_other_and_lt_of_pos (hstep s) hs_pos).1
      rw [ht1] at hoth
      have hsr : (ω s).1 = .random := by
        cases hp : (ω s).1
        · rfl
        · rw [hp] at hoth
          exact absurd hoth (by decide)
      exact ⟨s, hsr, hs_pos, ht1⟩
  · rintro ⟨t, _, _, ht1⟩
    exact ⟨t + 1, ht1⟩

/-- When the initial pile is nonempty (`1 ≤ n`), reaching the deterministic-wins absorbing state
`(.random, 0)` is almost surely equivalent under `pileGameLaw n` to $\mathfrak{D}$ clearing a
nonempty pile. -/
theorem pileGameDeterministicWinsEvent_ae_eq_clears {n : ℕ} (hn : 1 ≤ n) :
    pileGameDeterministicWinsEvent =ᵐ[pileGameLaw n] pileGameDeterministicClearsEvent := by
  rw [Filter.eventuallyEqSet_iff, pileGameLaw_def]
  filter_upwards [
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero pileGameKernel (.random, n),
    ae_forall_validStep (Measure.dirac (.random, n))] with ω h0 hstep
  simp only [mem_pileGameDeterministicWinsEvent_iff, mem_pileGameDeterministicClearsEvent_iff]
  constructor
  · intro hex
    classical
    let t₀ := Nat.find hex
    have ht₀ : ω t₀ = (.random, 0) := Nat.find_spec hex
    rcases eq_or_ne t₀ 0 with hz | hpos
    · exfalso
      rw [hz, h0] at ht₀
      have hn0 : n = 0 := (Prod.mk.inj ht₀).2
      omega
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have ht1 : ω (s + 1) = (.random, 0) := by
        have hs' : s + 1 = t₀ := hs.symm
        rw [hs', ht₀]
      have hmin : ω s ≠ (.random, 0) := Nat.find_min hex (by omega)
      have hs_pos : 1 ≤ (ω s).2 := by
        by_contra hlt
        have hsz : (ω s).2 = 0 := by omega
        have heq := validStep_eq_of_snd_eq_zero (hstep s) hsz
        rw [ht1] at heq
        exact hmin heq.symm
      have hoth := (validStep_other_and_lt_of_pos (hstep s) hs_pos).1
      rw [ht1] at hoth
      have hsd : (ω s).1 = .deterministic := by
        cases hp : (ω s).1
        · rw [hp] at hoth
          exact absurd hoth (by decide)
        · rfl
      exact ⟨s, hsd, hs_pos, ht1⟩
  · rintro ⟨t, _, _, ht1⟩
    exact ⟨t + 1, ht1⟩

/-- The random-wins and deterministic-wins events are almost surely disjoint under `pileGameLaw n`.
-/
theorem aeDisjoint_pileGameWinsEvents (n : ℕ) :
    AEDisjoint (pileGameLaw n) pileGameRandomWinsEvent pileGameDeterministicWinsEvent := by
  rw [AEDisjoint, measure_eq_zero_iff_ae_notMem, pileGameLaw_def]
  filter_upwards [ae_forall_validStep (Measure.dirac (.random, n))] with ω hstep
  rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  have heq₁ : ω (max t₁ t₂) = (.deterministic, 0) := by
    rw [eq_of_ge_of_snd_zero hstep (by rw [ht₁]) (le_max_left t₁ t₂), ht₁]
  have heq₂ : ω (max t₁ t₂) = (.random, 0) := by
    rw [eq_of_ge_of_snd_zero hstep (by rw [ht₂]) (le_max_right t₁ t₂), ht₂]
  rw [heq₁] at heq₂
  exact absurd (Prod.mk.inj heq₂).1 (by decide)

/-- Almost every trajectory under `pileGameLaw n` belongs to either `pileGameRandomWinsEvent` or
`pileGameDeterministicWinsEvent`. -/
theorem pileGameWinsEvents_union_ae_eq_univ (n : ℕ) :
    (pileGameRandomWinsEvent ∪ pileGameDeterministicWinsEvent :
      Set (ℕ → PileGamePlayer × ℕ)) =ᵐ[pileGameLaw n] Set.univ := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [pileGameLaw_ae_snd_eq_zero n] with ω hω
  simp only [Set.mem_union, mem_pileGameRandomWinsEvent_iff, mem_pileGameDeterministicWinsEvent_iff,
    Set.mem_univ, iff_true]
  rcases h : ω n with ⟨p, m⟩
  rw [h] at hω
  dsimp at hω
  subst hω
  cases p with
  | deterministic => exact Or.inl ⟨n, h⟩
  | random => exact Or.inr ⟨n, h⟩

/-! ### Winning probabilities, partition identity, base cases, and recurrences -/

/-- Probability $R_n$ that the random player $\mathfrak{R}$ wins when the game is initialized with
$n$ elements. -/
noncomputable def randomWinProb (n : ℕ) : ℝ :=
  (pileGameLaw n).real pileGameRandomWinsEvent

/-- Unfolding equation for `randomWinProb`. -/
theorem randomWinProb_def (n : ℕ) :
    randomWinProb n = (pileGameLaw n).real pileGameRandomWinsEvent := by rfl

/-- Probability $D_n$ that the deterministic player $\mathfrak{D}$ wins when the game is
initialized with $n$ elements. -/
noncomputable def deterministicWinProb (n : ℕ) : ℝ :=
  (pileGameLaw n).real pileGameDeterministicWinsEvent

/-- Unfolding equation for `deterministicWinProb`. -/
theorem deterministicWinProb_def (n : ℕ) :
    deterministicWinProb n = (pileGameLaw n).real pileGameDeterministicWinsEvent := by rfl

/-- `randomWinProb n` agrees with the real probability of the active pile-clearing event
`pileGameRandomClearsEvent` for every `n : ℕ`. -/
theorem randomWinProb_eq_measureReal_clears (n : ℕ) :
    randomWinProb n = (pileGameLaw n).real pileGameRandomClearsEvent :=
  measureReal_congr (pileGameRandomWinsEvent_ae_eq_clears n)

/-- For `1 ≤ n`, `deterministicWinProb n` agrees with the real probability of the active
pile-clearing event `pileGameDeterministicClearsEvent`. -/
theorem deterministicWinProb_eq_measureReal_clears {n : ℕ} (hn : 1 ≤ n) :
    deterministicWinProb n = (pileGameLaw n).real pileGameDeterministicClearsEvent :=
  measureReal_congr (pileGameDeterministicWinsEvent_ae_eq_clears hn)

/-- The winning probability $R_n$ is nonnegative. -/
theorem randomWinProb_nonneg (n : ℕ) : 0 ≤ randomWinProb n :=
  measureReal_nonneg

/-- The winning probability $R_n$ is at most $1$. -/
theorem randomWinProb_le_one (n : ℕ) : randomWinProb n ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- The winning probability $D_n$ is nonnegative. -/
theorem deterministicWinProb_nonneg (n : ℕ) : 0 ≤ deterministicWinProb n :=
  measureReal_nonneg

/-- The winning probability $D_n$ is at most $1$. -/
theorem deterministicWinProb_le_one (n : ℕ) : deterministicWinProb n ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Partition identity $D_n + R_n = 1$: the winning probabilities of the deterministic and random
players sum to $1$ for every initial pile size $n$. -/
theorem deterministicWinProb_add_randomWinProb (n : ℕ) :
    deterministicWinProb n + randomWinProb n = 1 := by
  rw [deterministicWinProb_def, randomWinProb_def,
    ← measureReal_union₀ measurableSet_pileGameRandomWinsEvent.nullMeasurableSet
      (aeDisjoint_pileGameWinsEvents n).symm,
    Set.union_comm,
    measureReal_congr (pileGameWinsEvents_union_ae_eq_univ n),
    probReal_univ]

/-- Commuted partition identity $R_n + D_n = 1$. -/
theorem randomWinProb_add_deterministicWinProb (n : ℕ) :
    randomWinProb n + deterministicWinProb n = 1 := by
  rw [add_comm, deterministicWinProb_add_randomWinProb]

/-- Expressing $D_n$ as $1 - R_n$ from the sample-path partition identity. -/
theorem deterministicWinProb_eq_one_sub_randomWinProb (n : ℕ) :
    deterministicWinProb n = 1 - randomWinProb n :=
  eq_sub_of_add_eq (deterministicWinProb_add_randomWinProb n)

/-- Markov value of `pileGameRandomWinsEvent` from an arbitrary starting state `s`. -/
private noncomputable def stateRandomWinMass (s : PileGamePlayer × ℕ) : ℝ≥0∞ :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) pileGameKernel pileGameRandomWinsEvent

private lemma stateRandomWinMass_le_one (s : PileGamePlayer × ℕ) :
    stateRandomWinMass s ≤ 1 :=
  prob_le_one

private lemma stateRandomWinMass_ne_top (s : PileGamePlayer × ℕ) :
    stateRandomWinMass s ≠ ⊤ :=
  ((stateRandomWinMass_le_one s).trans_lt ENNReal.one_lt_top).ne

private lemma stateRandomWinMass_deterministic_zero :
    stateRandomWinMass (.deterministic, 0) = 1 := by
  have hae : (pileGameRandomWinsEvent : Set (ℕ → PileGamePlayer × ℕ)) =ᵐ[
      TauCeti.Probability.markovChainLaw (Measure.dirac (.deterministic, 0)) pileGameKernel]
      Set.univ := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      pileGameKernel (.deterministic, 0)] with ω h0
    simp only [mem_pileGameRandomWinsEvent_iff, Set.mem_univ, iff_true]
    exact ⟨0, h0⟩
  rw [stateRandomWinMass, measure_congr hae, measure_univ]

private lemma stateRandomWinMass_random_zero :
    stateRandomWinMass (.random, 0) = 0 := by
  rw [stateRandomWinMass, measure_eq_zero_iff_ae_notMem]
  filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      pileGameKernel (.random, 0),
    ae_forall_validStep (Measure.dirac (.random, 0))] with ω h0 hstep
  rintro ⟨t, ht⟩
  have hall := eq_of_ge_of_snd_zero hstep (by rw [h0]) (Nat.zero_le t)
  rw [h0, ht] at hall
  exact absurd (Prod.mk.inj hall).1 (by decide)

/-- First-step Markov conditioning for `stateRandomWinMass` via `markovChainLaw_map_shift_iterate`
and `markovChainLaw_eq_comp`. -/
private lemma stateRandomWinMass_step {s : PileGamePlayer × ℕ} (hs : s ≠ (.deterministic, 0)) :
    stateRandomWinMass s = ∫⁻ s', stateRandomWinMass s' ∂(pileGameStepPMF s).toMeasure := by
  have hae : (pileGameRandomWinsEvent : Set (ℕ → PileGamePlayer × ℕ)) =ᵐ[
      TauCeti.Probability.markovChainLaw (Measure.dirac s) pileGameKernel]
      (TauCeti.Probability.shift (PileGamePlayer × ℕ))^[1] ⁻¹' pileGameRandomWinsEvent := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      pileGameKernel s] with ω h0
    simp only [Set.mem_preimage, mem_pileGameRandomWinsEvent_iff,
      Function.iterate_one, TauCeti.Probability.shift_apply]
    constructor
    · rintro ⟨_ | t, ht⟩
      · exact absurd (h0.symm.trans ht) hs
      · exact ⟨t, by simpa [Nat.add_comm] using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t + 1, by simpa [Nat.add_comm] using ht⟩
  calc
    stateRandomWinMass s
        = TauCeti.Probability.markovChainLaw (Measure.dirac s) pileGameKernel
            ((TauCeti.Probability.shift (PileGamePlayer × ℕ))^[1] ⁻¹'
              pileGameRandomWinsEvent) :=
          measure_congr hae
    _ = ((TauCeti.Probability.markovChainLaw (Measure.dirac s) pileGameKernel).map
          (TauCeti.Probability.shift (PileGamePlayer × ℕ))^[1]) pileGameRandomWinsEvent := by
          rw [Measure.map_apply (TauCeti.Probability.measurable_shift_iterate 1)
            measurableSet_pileGameRandomWinsEvent]
    _ = TauCeti.Probability.markovChainLaw
          ((pileGameKernel ^ 1 : Kernel (PileGamePlayer × ℕ) (PileGamePlayer × ℕ)) ∘ₘ
            Measure.dirac s) pileGameKernel pileGameRandomWinsEvent := by
          rw [Measure.markovChainLaw_map_shift_iterate]
    _ = TauCeti.Probability.markovChainLaw
          (pileGameStepPMF s).toMeasure pileGameKernel pileGameRandomWinsEvent := by
          rw [pow_one, Measure.dirac_bind pileGameKernel.measurable, pileGameKernel_apply]
    _ = (pileGameKernel.markovChainKernel ∘ₘ (pileGameStepPMF s).toMeasure)
          pileGameRandomWinsEvent := by
          rw [Measure.markovChainLaw_eq_comp]
    _ = ∫⁻ s', stateRandomWinMass s' ∂(pileGameStepPMF s).toMeasure := by
          rw [Measure.bind_apply measurableSet_pileGameRandomWinsEvent
            pileGameKernel.markovChainKernel.aemeasurable]
          refine lintegral_congr fun s' ↦ ?_
          rw [Kernel.markovChainKernel_apply]
          rfl

private lemma stateRandomWinMass_deterministic_succ (m : ℕ) :
    stateRandomWinMass (.deterministic, m + 1) = stateRandomWinMass (.random, m) := by
  have hs : ((.deterministic, m + 1) : PileGamePlayer × ℕ) ≠ (.deterministic, 0) := by simp
  rw [stateRandomWinMass_step hs, pileGameStepPMF_deterministic_succ, PMF.toMeasure_pure,
    lintegral_dirac]

private lemma stateRandomWinMass_random_pos {n : ℕ} (hn : 1 ≤ n) :
    stateRandomWinMass (.random, n) =
      ∑ k ∈ Finset.Icc 1 n, (n : ℝ≥0∞)⁻¹ * stateRandomWinMass (.deterministic, n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs : ((.random, m + 1) : PileGamePlayer × ℕ) ≠ (.deterministic, 0) := by simp
  rw [stateRandomWinMass_step hs, lintegral_countable']
  have htsum : (∑' s', stateRandomWinMass s' *
      (pileGameStepPMF (.random, m + 1)).toMeasure {s'}) =
      ∑ s' ∈ pileGameRandomSupport m,
        (pileGameStepPMF (.random, m + 1) s') * stateRandomWinMass s' := by
    rw [tsum_eq_sum]
    · refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
    · intro s' hs'
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        pileGameStepPMF, PMF.ofFinset_apply_of_notMem _ _ hs', mul_zero]
  rw [htsum, pileGameRandomSupport, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
  symm
  refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [pileGameStepPMF_random_apply (by omega) hk.1 hk.2]

private lemma randomWinProb_eq_toReal_stateRandomWinMass (n : ℕ) :
    randomWinProb n = (stateRandomWinMass (.random, n)).toReal := rfl

/-- Base case $R_0 = 0$: when the pile is initialized with $0$ elements, the random player loses. -/
@[simp]
theorem randomWinProb_zero : randomWinProb 0 = 0 := by
  rw [randomWinProb_eq_toReal_stateRandomWinMass, stateRandomWinMass_random_zero,
    ENNReal.toReal_zero]

/-- Base case $D_0 = 1$: under the empty-pile convention $R_0 = 0$, the deterministic player wins
at $n = 0$. -/
@[simp]
theorem deterministicWinProb_zero : deterministicWinProb 0 = 1 := by
  rw [deterministicWinProb_eq_one_sub_randomWinProb, randomWinProb_zero, sub_zero]

/-- Base case $R_1 = 1$: with $1$ element in the pile, $\mathfrak{R}$ removes it on the first turn
and wins immediately. -/
@[simp]
theorem randomWinProb_one : randomWinProb 1 = 1 := by
  rw [randomWinProb_eq_toReal_stateRandomWinMass, stateRandomWinMass_random_pos le_rfl]
  simp [stateRandomWinMass_deterministic_zero]

/-- Base case $D_1 = 0$: with $1$ element in the pile, $\mathfrak{D}$ has winning probability
$0$. -/
@[simp]
theorem deterministicWinProb_one : deterministicWinProb 1 = 0 := by
  rw [deterministicWinProb_eq_one_sub_randomWinProb, randomWinProb_one, sub_self]

/-- Base case $R_2 = 1 / 2$: with $2$ elements in the pile, $\mathfrak{R}$ wins with probability
$1 / 2$. -/
@[simp]
theorem randomWinProb_two : randomWinProb 2 = 1 / 2 := by
  have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [randomWinProb_eq_toReal_stateRandomWinMass, stateRandomWinMass_random_pos (by omega), h12,
    Finset.sum_pair (by decide)]
  norm_num [stateRandomWinMass_deterministic_succ, stateRandomWinMass_random_zero,
    stateRandomWinMass_deterministic_zero, ENNReal.toReal_inv]

/-- Base case $D_2 = 1 / 2$: with $2$ elements in the pile, $\mathfrak{D}$ wins with probability
$1 / 2$. -/
@[simp]
theorem deterministicWinProb_two : deterministicWinProb 2 = 1 / 2 := by
  rw [deterministicWinProb_eq_one_sub_randomWinProb, randomWinProb_two]
  ring

/-- First-step Markov conditioning decomposition of $R_n$ for $n \ge 2$: conditioning on the number
$k \in \{1, \dots, n\}$ of elements removed by $\mathfrak{R}$ on the first turn splits into
$1 \le k \le n - 2$ (leaving $n - k - 1$ elements after $\mathfrak{D}$'s reply), $k = n - 1$
($\mathfrak{R}$ loses), and $k = n$ ($\mathfrak{R}$ wins immediately). -/
theorem randomWinProb_eq_cond_sum {n : ℕ} (hn : 2 ≤ n) :
    randomWinProb n =
      (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 (n - 2), randomWinProb (n - k - 1)) +
        (1 / (n : ℝ)) * 0 + (1 / (n : ℝ)) * 1 := by
  have hIcc1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hIcc2 : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_notMem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hn1_notMem : n - 1 ∉ Finset.Icc 1 (n - 2) := by
    simp only [Finset.mem_Icc]; omega
  have hmass : stateRandomWinMass (.random, n) =
      (n : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.Icc 1 (n - 2), stateRandomWinMass (.random, n - k - 1)) +
        (n : ℝ≥0∞)⁻¹ * 1 := by
    rw [stateRandomWinMass_random_pos (by omega), hIcc1, Finset.sum_insert hn_notMem, hIcc2,
      Finset.sum_insert hn1_notMem]
    have hsub_n : n - n = 0 := Nat.sub_self n
    have hsub_n1 : n - (n - 1) = 1 := by omega
    rw [hsub_n, stateRandomWinMass_deterministic_zero, hsub_n1,
      stateRandomWinMass_deterministic_succ 0, stateRandomWinMass_random_zero, mul_zero, zero_add]
    have hsum : ∑ k ∈ Finset.Icc 1 (n - 2),
        (n : ℝ≥0∞)⁻¹ * stateRandomWinMass (.deterministic, n - k) =
        (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 (n - 2), stateRandomWinMass (.random, n - k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hnk : n - k = (n - k - 1) + 1 := by omega
      rw [hnk, stateRandomWinMass_deterministic_succ, Nat.add_sub_cancel]
    rw [hsum, add_comm]
  have hinv_ne_top : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
    omega
  have hsum_ne_top :
      (∑ k ∈ Finset.Icc 1 (n - 2), stateRandomWinMass (.random, n - k - 1)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ ↦ stateRandomWinMass_ne_top _
  have hleft_ne_top :
      (n : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.Icc 1 (n - 2), stateRandomWinMass (.random, n - k - 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top hinv_ne_top hsum_ne_top
  have hright_ne_top : (n : ℝ≥0∞)⁻¹ * 1 ≠ ⊤ := by simpa using hinv_ne_top
  rw [randomWinProb_eq_toReal_stateRandomWinMass, hmass,
    ENNReal.toReal_add hleft_ne_top hright_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_one, ENNReal.toReal_sum fun k _ ↦ stateRandomWinMass_ne_top _]
  simp only [one_div, mul_zero, add_zero, randomWinProb_eq_toReal_stateRandomWinMass]

/-- Reindexed first-step recurrence $R_n = \frac{1}{n} \sum_{k=1}^{n-2} R_k + \frac{1}{n}$ for
$n \ge 2$. -/
theorem randomWinProb_eq_sum_Icc_add_inv {n : ℕ} (hn : 2 ≤ n) :
    randomWinProb n =
      (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 (n - 2), randomWinProb k) + 1 / (n : ℝ) := by
  rw [randomWinProb_eq_cond_sum hn, mul_zero, add_zero, mul_one]
  congr 2
  refine Finset.sum_bij (fun k _ ↦ n - k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨n - j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Inclusive-sum form $R_n = \frac{1}{n} (\sum_{k=0}^{n-2} R_k + 1)$ for $n \ge 2$, using the
empty-pile convention $R_0 = 0$. -/
theorem randomWinProb_eq_sum_Iic_add_one {n : ℕ} (hn : 2 ≤ n) :
    randomWinProb n = (1 / (n : ℝ)) * ((∑ k ∈ Finset.Iic (n - 2), randomWinProb k) + 1) := by
  have hIic : Finset.Iic (n - 2) = insert 0 (Finset.Icc 1 (n - 2)) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (n - 2) := by simp
  rw [hIic, Finset.sum_insert h0, randomWinProb_zero, zero_add, mul_add, mul_one,
    randomWinProb_eq_sum_Icc_add_inv hn]

/-- Range-indexed form $R_n = \frac{1}{n} (\sum_{k < n - 1} R_k + 1)$ valid for all $n \ge 1$. -/
theorem randomWinProb_eq_sum_range_add_one {n : ℕ} (hn : 1 ≤ n) :
    randomWinProb n = (1 / (n : ℝ)) * ((∑ k ∈ Finset.range (n - 1), randomWinProb k) + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hrange : Finset.range (n - 1) = Finset.Iic (n - 2) := by
      rw [← Nat.range_succ_eq_Iic]
      congr 1
      omega
    rw [hrange]
    exact randomWinProb_eq_sum_Iic_add_one hn2

/-- Split-sum identity $R_n = \frac{1}{n} (1 + R_{n-2} + \sum_{k=0}^{n-3} R_k)$ for $n \ge 3$. -/
theorem randomWinProb_eq_div_one_add_sub_two_add_sum {n : ℕ} (hn : 3 ≤ n) :
    randomWinProb n =
      (1 / (n : ℝ)) * (1 + randomWinProb (n - 2) + ∑ k ∈ Finset.Iic (n - 3), randomWinProb k) := by
  have hIic : Finset.Iic (n - 2) = insert (n - 2) (Finset.Iic (n - 3)) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert]
    omega
  have hnotMem : n - 2 ∉ Finset.Iic (n - 3) := by
    simp only [Finset.mem_Iic]; omega
  rw [randomWinProb_eq_sum_Iic_add_one (by omega), hIic, Finset.sum_insert hnotMem]
  ring

/-- Second-order recurrence $R_n = \frac{1}{n} (R_{n-2} + (n - 1) R_{n-1})$ for $n \ge 2$. -/
theorem randomWinProb_rec {n : ℕ} (hn : 2 ≤ n) :
    randomWinProb n =
      (1 / (n : ℝ)) * (randomWinProb (n - 2) + ((n : ℝ) - 1) * randomWinProb (n - 1)) := by
  have hprev := randomWinProb_eq_sum_range_add_one (n := n - 1) (by omega)
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hsub1, hcast] at hprev
  have hmul : ((n : ℝ) - 1) * randomWinProb (n - 1) =
      (∑ k ∈ Finset.range (n - 2), randomWinProb k) + 1 := by
    rw [hprev, ← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hsum : ∑ k ∈ Finset.range (n - 1), randomWinProb k =
      (∑ k ∈ Finset.range (n - 2), randomWinProb k) + randomWinProb (n - 2) := by
    have hrange : n - 1 = (n - 2) + 1 := by omega
    rw [hrange, Finset.sum_range_succ]
  rw [randomWinProb_eq_sum_range_add_one (by omega), hsum, hmul]
  ring

/-- Polynomial-coefficient recurrence $n R_n = R_{n-2} + (n - 1) R_{n-1}$ for $n \ge 2$. -/
theorem natCast_mul_randomWinProb_eq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * randomWinProb n =
      randomWinProb (n - 2) + ((n : ℝ) - 1) * randomWinProb (n - 1) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [randomWinProb_rec hn, ← mul_assoc, mul_one_div_cancel hne, one_mul]

end Papers.arxiv_2402_10246
