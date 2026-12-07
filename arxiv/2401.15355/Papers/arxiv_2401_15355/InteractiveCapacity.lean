module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mudit Aggarwal, Manuj Mukherjee, "Improved
   bounds on the interactive capacity via error pattern analysis", arXiv:2401.15355 (v2),
   https://arxiv.org/abs/2401.15355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.BinaryErasure
public import Papers.arxiv_2401_15355.SimulationProtocol

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Interactive Capacity of the Binary Erasure Channel (arXiv:2401.15355)

Formalization of non-adaptive interactive channel simulation over $\mathrm{BEC}(\varepsilon)$,
worst-case error probability `simFailureProb`, embedding of Algorithm 1 (`SimulationProtocol.lean`)
into `NonAdaptiveSimulation`, achievable interactive coding rates (`Definition \ref{def:rate}`),
interactive capacity $C_{\mathrm{int}}(\varepsilon)$, and Shannon capacity
$C_{\mathrm{Sh}}(\varepsilon) = 1 - \varepsilon$ from Aggarwal and Mukherjee
(`arXiv:2401.15355v2`, Sections 2 and 3). The repetition channel reduction and main capacity
bounds appear in `Papers.«arxiv-2401.15355».RepetitionReduction` and
`Papers.«arxiv-2401.15355».CapacityBounds`.

## Main declarations

- **Non-adaptive interactive simulations and failure probability**:
  `Papers.«arxiv-2401.15355».NonAdaptiveSimulation`,
  `Papers.«arxiv-2401.15355».NonAdaptiveSimulation.partialObs`,
  `Papers.«arxiv-2401.15355».NonAdaptiveSimulation.aliceObs`,
  `Papers.«arxiv-2401.15355».NonAdaptiveSimulation.bobObs`,
  `Papers.«arxiv-2401.15355».NonAdaptiveSimulation.outputA`,
  `Papers.«arxiv-2401.15355».NonAdaptiveSimulation.outputB`,
  `Papers.«arxiv-2401.15355».simFailureProb`,
  `Papers.«arxiv-2401.15355».simFailureProb_nonneg`,
  `Papers.«arxiv-2401.15355».simFailureProb_le_one`,
  `Papers.«arxiv-2401.15355».simFailureProb_le_of_forall`,
  `Papers.«arxiv-2401.15355».becNoisePMF_real_error_le_simFailureProb`.
- **Embedding of Algorithm 1**:
  `Papers.«arxiv-2401.15355».algSimSimulationOfRounds`,
  `Papers.«arxiv-2401.15355».algSimSimulation`,
  `Papers.«arxiv-2401.15355».algSimSimulationOfRounds_output_eq`,
  `Papers.«arxiv-2401.15355».algSimSimulation_output_eq`.
- **Achievable interactive rates and capacities**:
  `Papers.«arxiv-2401.15355».IsAchievableInteractiveRate`,
  `Papers.«arxiv-2401.15355».IsMonotoneAchievableInteractiveRate`,
  `Papers.«arxiv-2401.15355».isAchievableInteractiveRate_le_one`,
  `Papers.«arxiv-2401.15355».bddAbove_isAchievableInteractiveRate`,
  `Papers.«arxiv-2401.15355».interactiveCapacity`,
  `Papers.«arxiv-2401.15355».interactiveCapacity_nonneg`,
  `Papers.«arxiv-2401.15355».le_interactiveCapacity`,
  `Papers.«arxiv-2401.15355».shannonCapacityBEC`,
  `Papers.«arxiv-2401.15355».shannonCapacityBEC_eq`.

## Source correspondence

Corresponds to Sections `\label{sec:prelim}` and `\label{sec:alg}` of Mudit Aggarwal and Manuj
Mukherjee, *Improved bounds on the interactive capacity via error pattern analysis*
(`arXiv:2401.15355v2`):

- Section `\label{sec:prelim}`: `NonAdaptiveSimulation`, `NonAdaptiveSimulation.aliceObs`,
  `NonAdaptiveSimulation.bobObs`, `NonAdaptiveSimulation.outputA`,
  `NonAdaptiveSimulation.outputB`, `simFailureProb`, `IsAchievableInteractiveRate`,
  `interactiveCapacity`, `shannonCapacityBEC`, `shannonCapacityBEC_eq`.
- Section `\label{sec:alg}`: `algSimSimulationOfRounds`, `algSimSimulation`,
  `algSimSimulationOfRounds_output_eq`, `algSimSimulation_output_eq`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_15355

/-! ### Non-Adaptive Interactive Channel Simulations over $\mathrm{BEC}(\varepsilon)$ -/

section NonAdaptiveSimulations

/-- An $n$-channel-use non-adaptive interactive simulation $\tilde{\pi}$ of an $n_0$-round
protocol $\pi$ over a binary erasure channel, with fixed speaker schedule `aliceSpeaks`, causal
send functions `aliceSend` and `bobSend`, and final transcript estimators `estA` and `estB`. -/
@[ext] structure NonAdaptiveSimulation (X_A X_B : Type*) (n₀ n : ℕ) where
  /-- Fixed non-adaptive speaker schedule (`true` if Alice transmits at channel use `r`, `false`
  if Bob transmits). -/
  aliceSpeaks : Fin n → Bool
  /-- Alice's transmitted bit at channel use `r` given her input and her $r$-step transcript
  $m_A^r$. -/
  aliceSend : ∀ r : Fin n, X_A → (Fin r.1 → Option Bool) → Bool
  /-- Bob's transmitted bit at channel use `r` given his input and his $r$-step transcript
  $m_B^r$. -/
  bobSend : ∀ r : Fin n, X_B → (Fin r.1 → Option Bool) → Bool
  /-- Alice's final estimator producing $\tilde{m}_A^{n_0}$ from her input and transcript
  $m_A^n$. -/
  estA : X_A → (Fin n → Option Bool) → (Fin n₀ → Bool)
  /-- Bob's final estimator producing $\tilde{m}_B^{n_0}$ from his input and transcript
  $m_B^n$. -/
  estB : X_B → (Fin n → Option Bool) → (Fin n₀ → Bool)

variable {X_A X_B : Type*} {n₀ n : ℕ}

/-- Joint causal prefix transcripts $(m_A^m, m_B^m)$ after $m \le n$ channel uses under erasure
vector `u : Fin n → Bool`, where `u r = true` erases channel use `r` to `none` at the receiver
while the sender always records `some bit`. -/
def NonAdaptiveSimulation.partialObs (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    ∀ (m : ℕ), m ≤ n → (Fin m → Option Bool) × (Fin m → Option Bool)
  | 0, _ => (fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i)
  | m + 1, hm =>
    let prev := sim.partialObs xA xB u m (Nat.le_of_succ_le hm)
    let r : Fin n := ⟨m, hm⟩
    let step : Option Bool × Option Bool :=
      if sim.aliceSpeaks r then
        let b := sim.aliceSend r xA prev.1
        (some b, if u r then none else some b)
      else
        let b := sim.bobSend r xB prev.2
        (if u r then none else some b, some b)
    (Fin.snoc (α := fun _ ↦ Option Bool) prev.1 step.1,
      Fin.snoc (α := fun _ ↦ Option Bool) prev.2 step.2)

/-- Alice's complete $n$-step transcript $m_A^n$ under erasure vector `u : Fin n → Bool`. -/
def NonAdaptiveSimulation.aliceObs (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) : Fin n → Option Bool :=
  (sim.partialObs xA xB u n le_rfl).1

/-- Bob's complete $n$-step transcript $m_B^n$ under erasure vector `u : Fin n → Bool`. -/
def NonAdaptiveSimulation.bobObs (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) : Fin n → Option Bool :=
  (sim.partialObs xA xB u n le_rfl).2

/-- Alice's final $n_0$-bit transcript estimate $\tilde{m}_A^{n_0}$ under erasure vector `u`. -/
def NonAdaptiveSimulation.outputA (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) : Fin n₀ → Bool :=
  sim.estA xA (sim.aliceObs xA xB u)

/-- Bob's final $n_0$-bit transcript estimate $\tilde{m}_B^{n_0}$ under erasure vector `u`. -/
def NonAdaptiveSimulation.outputB (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) : Fin n₀ → Bool :=
  sim.estB xB (sim.bobObs xA xB u)

/-- Definitional equality unfolding `NonAdaptiveSimulation.aliceObs`. -/
lemma NonAdaptiveSimulation.aliceObs_def (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    sim.aliceObs xA xB u = (sim.partialObs xA xB u n le_rfl).1 := by
  unfold NonAdaptiveSimulation.aliceObs; rfl

/-- Definitional equality unfolding `NonAdaptiveSimulation.bobObs`. -/
lemma NonAdaptiveSimulation.bobObs_def (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    sim.bobObs xA xB u = (sim.partialObs xA xB u n le_rfl).2 := by
  unfold NonAdaptiveSimulation.bobObs; rfl

/-- Definitional equality unfolding `NonAdaptiveSimulation.outputA`. -/
lemma NonAdaptiveSimulation.outputA_def (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    sim.outputA xA xB u = sim.estA xA (sim.aliceObs xA xB u) := by
  unfold NonAdaptiveSimulation.outputA; rfl

/-- Definitional equality unfolding `NonAdaptiveSimulation.outputB`. -/
lemma NonAdaptiveSimulation.outputB_def (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    sim.outputB xA xB u = sim.estB xB (sim.bobObs xA xB u) := by
  unfold NonAdaptiveSimulation.outputB; rfl

private lemma partialObs_eq_obs (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    ∀ (d m : ℕ) (_hmd : m + d = n) (hm : m ≤ n) (j : Fin m),
      (sim.partialObs xA xB u m hm).1 j = sim.aliceObs xA xB u ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ∧
      (sim.partialObs xA xB u m hm).2 j = sim.bobObs xA xB u ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  | 0, m, hmd, hm, j => by
    obtain rfl : m = n := by simpa using hmd
    exact ⟨rfl, rfl⟩
  | d + 1, m, hmd, hm, j => by
    have hmd' : (m + 1) + d = n := by omega
    have hm' : m + 1 ≤ n := by omega
    obtain ⟨ihA, ihB⟩ := partialObs_eq_obs sim xA xB u d (m + 1) hmd' hm'
      ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    refine ⟨?_, ?_⟩
    · rw [← ihA]
      simp only [NonAdaptiveSimulation.partialObs]
      exact (Fin.snoc_castSucc (α := fun _ ↦ Option Bool) _
        (sim.partialObs xA xB u m (Nat.le_of_succ_le hm')).1 j).symm
    · rw [← ihB]
      simp only [NonAdaptiveSimulation.partialObs]
      exact (Fin.snoc_castSucc (α := fun _ ↦ Option Bool) _
        (sim.partialObs xA xB u m (Nat.le_of_succ_le hm')).2 j).symm

/-- Pointwise evaluation of Alice's causal transcript `sim.aliceObs xA xB u r` at channel use
`r : Fin n`. -/
@[grind =] theorem NonAdaptiveSimulation.aliceObs_apply
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xA : X_A) (xB : X_B) (u : Fin n → Bool)
    (r : Fin n) :
    sim.aliceObs xA xB u r =
      if sim.aliceSpeaks r then
        some (sim.aliceSend r xA
          (fun j : Fin r.1 ↦ sim.aliceObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩))
      else if u r then none
      else some (sim.bobSend r xB
        (fun j : Fin r.1 ↦ sim.bobObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩)) := by
  have h1 := (partialObs_eq_obs sim xA xB u (n - (r.1 + 1)) (r.1 + 1) (by omega) r.2
    ⟨r.1, Nat.lt_succ_self r.1⟩).1
  have hhistA : (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).1 =
      fun j : Fin r.1 ↦ sim.aliceObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩ := by
    funext j
    exact (partialObs_eq_obs sim xA xB u (n - r.1) r.1 (by omega)
      (Nat.le_of_succ_le r.2) j).1
  have hhistB : (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).2 =
      fun j : Fin r.1 ↦ sim.bobObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩ := by
    funext j
    exact (partialObs_eq_obs sim xA xB u (n - r.1) r.1 (by omega)
      (Nat.le_of_succ_le r.2) j).2
  rw [← h1]
  change (Fin.snoc (α := fun _ ↦ Option Bool)
    (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).1
    (if sim.aliceSpeaks r then
      let b := sim.aliceSend r xA (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).1
      (some b, if u r then none else some b)
    else
      let b := sim.bobSend r xB (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).2
      (if u r then none else some b, some b)).1 (Fin.last r.1)) = _
  rw [Fin.snoc_last, hhistA, hhistB]
  split_ifs <;> rfl

/-- Pointwise evaluation of Bob's causal transcript `sim.bobObs xA xB u r` at channel use
`r : Fin n`. -/
@[grind =] theorem NonAdaptiveSimulation.bobObs_apply
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xA : X_A) (xB : X_B) (u : Fin n → Bool)
    (r : Fin n) :
    sim.bobObs xA xB u r =
      if sim.aliceSpeaks r then
        if u r then none
        else some (sim.aliceSend r xA
          (fun j : Fin r.1 ↦ sim.aliceObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩))
      else
        some (sim.bobSend r xB
          (fun j : Fin r.1 ↦ sim.bobObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩)) := by
  have h1 := (partialObs_eq_obs sim xA xB u (n - (r.1 + 1)) (r.1 + 1) (by omega) r.2
    ⟨r.1, Nat.lt_succ_self r.1⟩).2
  have hhistA : (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).1 =
      fun j : Fin r.1 ↦ sim.aliceObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩ := by
    funext j
    exact (partialObs_eq_obs sim xA xB u (n - r.1) r.1 (by omega)
      (Nat.le_of_succ_le r.2) j).1
  have hhistB : (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).2 =
      fun j : Fin r.1 ↦ sim.bobObs xA xB u ⟨j.1, lt_trans j.2 r.2⟩ := by
    funext j
    exact (partialObs_eq_obs sim xA xB u (n - r.1) r.1 (by omega)
      (Nat.le_of_succ_le r.2) j).2
  rw [← h1]
  change (Fin.snoc (α := fun _ ↦ Option Bool)
    (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).2
    (if sim.aliceSpeaks r then
      let b := sim.aliceSend r xA (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).1
      (some b, if u r then none else some b)
    else
      let b := sim.bobSend r xB (sim.partialObs xA xB u r.1 (Nat.le_of_succ_le r.2)).2
      (if u r then none else some b, some b)).2 (Fin.last r.1)) = _
  rw [Fin.snoc_last, hhistA, hhistB]
  split_ifs <;> rfl

/-- Worst-case simulation failure probability $P_e(\tilde{\pi})$ over all input pairs
$(x_A, x_B) \in X_A \times X_B$ under $n$ independent uses of $\mathrm{BEC}(\varepsilon)$. -/
def simFailureProb (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ n) : ℝ :=
  sSup (Set.range fun p : X_A × X_B ↦
    (becNoisePMF n ε hε0 hε1).toMeasure.real
      {u | sim.outputA p.1 p.2 u ≠ π.transcript p.1 p.2 ∨
        sim.outputB p.1 p.2 u ≠ π.transcript p.1 p.2})

/-- Definitional equality unfolding `simFailureProb`. -/
lemma simFailureProb_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ n) :
    simFailureProb ε hε0 hε1 π sim =
      sSup (Set.range fun p : X_A × X_B ↦
        (becNoisePMF n ε hε0 hε1).toMeasure.real
          {u | sim.outputA p.1 p.2 u ≠ π.transcript p.1 p.2 ∨
            sim.outputB p.1 p.2 u ≠ π.transcript p.1 p.2}) := by
  unfold simFailureProb; rfl

private lemma becNoisePMF_real_le_one (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (S : Set (Fin n → Bool)) :
    (becNoisePMF n ε hε0 hε1).toMeasure.real S ≤ 1 := by
  have hmono : (becNoisePMF n ε hε0 hε1).toMeasure.real S ≤
      (becNoisePMF n ε hε0 hε1).toMeasure.real Set.univ :=
    measureReal_mono (Set.subset_univ S)
  rwa [probReal_univ] at hmono

private lemma bddAbove_simFailureProb_range (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ n) :
    BddAbove (Set.range fun p : X_A × X_B ↦
      (becNoisePMF n ε hε0 hε1).toMeasure.real
        {u | sim.outputA p.1 p.2 u ≠ π.transcript p.1 p.2 ∨
          sim.outputB p.1 p.2 u ≠ π.transcript p.1 p.2}) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact becNoisePMF_real_le_one n ε hε0 hε1 _⟩

/-- `simFailureProb` is always nonnegative. -/
theorem simFailureProb_nonneg (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ n) :
    0 ≤ simFailureProb ε hε0 hε1 π sim :=
  Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; exact measureReal_nonneg)

/-- `simFailureProb` is always at most `1`. -/
theorem simFailureProb_le_one (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ n) :
    simFailureProb ε hε0 hε1 π sim ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨p, rfl⟩; exact becNoisePMF_real_le_one n ε hε0 hε1 _) zero_le_one

/-- Upper bound on `simFailureProb` from a uniform pointwise bound across all `(xA, xB)`. -/
theorem simFailureProb_le_of_forall (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (xA : X_A) (xB : X_B),
      (becNoisePMF n ε hε0 hε1).toMeasure.real
        {u | sim.outputA xA xB u ≠ π.transcript xA xB ∨
          sim.outputB xA xB u ≠ π.transcript xA xB} ≤ c) :
    simFailureProb ε hε0 hε1 π sim ≤ c :=
  Real.sSup_le (by rintro _ ⟨⟨xA, xB⟩, rfl⟩; exact h xA xB) hc

/-- Pointwise error probability on any input pair `(xA, xB)` is bounded above by
`simFailureProb`. -/
theorem becNoisePMF_real_error_le_simFailureProb
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ n)
    (xA : X_A) (xB : X_B) :
    (becNoisePMF n ε hε0 hε1).toMeasure.real
      {u | sim.outputA xA xB u ≠ π.transcript xA xB ∨
        sim.outputB xA xB u ≠ π.transcript xA xB} ≤
      simFailureProb ε hε0 hε1 π sim :=
  le_csSup (bddAbove_simFailureProb_range ε hε0 hε1 π sim) ⟨(xA, xB), rfl⟩

end NonAdaptiveSimulations

/-! ### Embedding the Four-Symbol Simulation Protocol into `NonAdaptiveSimulation` -/

section Algorithm1Embedding

variable {X_A X_B : Type*} {n₀ : ℕ}

private structure PartyLocalState where
  tm : List Bool
  p : Bool
  last : Bool × Bool

private def aliceRoundPair (π : AlternatingProtocol X_A X_B n₀) (xA : X_A)
    (st : PartyLocalState) : Bool × Bool :=
  if st.tm.length % 2 = 0 then
    let tA :=
      if h : st.tm.length < n₀ then
        π.aliceNext ⟨st.tm.length, h⟩ xA (fun j ↦ st.tm[j.1])
      else false
    (tA, !st.p)
  else st.last

private def bobRoundPair (π : AlternatingProtocol X_A X_B n₀) (xB : X_B)
    (st : PartyLocalState) : Bool × Bool :=
  if st.tm.length % 2 = 1 then
    let tB :=
      if h : st.tm.length < n₀ then
        π.bobNext ⟨st.tm.length, h⟩ xB (fun j ↦ st.tm[j.1])
      else false
    (tB, !st.p)
  else st.last

private def aliceLocalStep (π : AlternatingProtocol X_A X_B n₀) (xA : X_A)
    (r : ℕ) (recv : Option (Bool × Bool)) (st : PartyLocalState) : PartyLocalState :=
  if r % 2 = 0 then
    let sent := aliceRoundPair π xA st
    let tm' := if st.tm.length % 2 = 0 then st.tm ++ [sent.1] else st.tm
    { tm := tm', p := sent.2, last := sent }
  else
    let tm' :=
      match recv with
      | some (t', p') => if p' == !st.p then st.tm ++ [t'] else st.tm
      | none => st.tm
    { tm := tm', p := st.p, last := st.last }

private def bobLocalStep (π : AlternatingProtocol X_A X_B n₀) (xB : X_B)
    (r : ℕ) (recv : Option (Bool × Bool)) (st : PartyLocalState) : PartyLocalState :=
  if r % 2 = 0 then
    let tm' :=
      match recv with
      | some (t', p') => if p' == st.p then st.tm ++ [t'] else st.tm
      | none => st.tm
    { tm := tm', p := st.p, last := st.last }
  else
    let sent := bobRoundPair π xB st
    let tm' := if st.tm.length % 2 = 1 then st.tm ++ [sent.1] else st.tm
    { tm := tm', p := sent.2, last := sent }

private def aliceLocalRun {m : ℕ} (π : AlternatingProtocol X_A X_B n₀) (xA : X_A)
    (obsA : Fin m → Option Bool) : ∀ s : ℕ, 2 * s ≤ m → PartyLocalState
  | 0, _ => { tm := [], p := false, last := (false, false) }
  | s + 1, hs =>
    let st := aliceLocalRun π xA obsA s (by omega)
    let recv : Option (Bool × Bool) :=
      match obsA ⟨2 * s, by omega⟩, obsA ⟨2 * s + 1, by omega⟩ with
      | some b0, some b1 => some (b0, b1)
      | _, _ => none
    aliceLocalStep π xA s recv st

private def bobLocalRun {m : ℕ} (π : AlternatingProtocol X_A X_B n₀) (xB : X_B)
    (obsB : Fin m → Option Bool) : ∀ s : ℕ, 2 * s ≤ m → PartyLocalState
  | 0, _ => { tm := [], p := true, last := (false, true) }
  | s + 1, hs =>
    let st := bobLocalRun π xB obsB s (by omega)
    let recv : Option (Bool × Bool) :=
      match obsB ⟨2 * s, by omega⟩, obsB ⟨2 * s + 1, by omega⟩ with
      | some b0, some b1 => some (b0, b1)
      | _, _ => none
    bobLocalStep π xB s recv st

/-- Embeds `N` simulation rounds of the four-symbol simulation protocol (`SimulationProtocol.lean`)
as a `2 * N`-use non-adaptive simulation, where Alice speaks on channel uses `m` with
`(m / 2) % 2 = 0` and Bob speaks on channel uses `m` with `(m / 2) % 2 = 1`. -/
def algSimSimulationOfRounds (π : AlternatingProtocol X_A X_B n₀) (N : ℕ) :
    NonAdaptiveSimulation X_A X_B n₀ (2 * N) where
  aliceSpeaks m := decide ((m.1 / 2) % 2 = 0)
  aliceSend m xA obsA :=
    let st := aliceLocalRun π xA obsA (m.1 / 2) (by omega)
    let sent := aliceRoundPair π xA st
    if m.1 % 2 = 0 then sent.1 else sent.2
  bobSend m xB obsB :=
    let st := bobLocalRun π xB obsB (m.1 / 2) (by omega)
    let sent := bobRoundPair π xB st
    if m.1 % 2 = 0 then sent.1 else sent.2
  estA xA obsA :=
    let st := aliceLocalRun π xA obsA N le_rfl
    fun r ↦ if h : r.1 < st.tm.length then st.tm[r.1] else false
  estB xB obsB :=
    let st := bobLocalRun π xB obsB N le_rfl
    fun r ↦ if h : r.1 < st.tm.length then st.tm[r.1] else false

/-- Embeds `N = k * n₀` rounds of the four-symbol simulation protocol (`SimulationProtocol.lean`)
as a `2 * (k * n₀)`-use non-adaptive simulation. -/
def algSimSimulation (π : AlternatingProtocol X_A X_B n₀) (k : ℕ) :
    NonAdaptiveSimulation X_A X_B n₀ (2 * (k * n₀)) :=
  algSimSimulationOfRounds π (k * n₀)

/-- Definitional equality unfolding `algSimSimulation` to `algSimSimulationOfRounds`. -/
lemma algSimSimulation_def (π : AlternatingProtocol X_A X_B n₀) (k : ℕ) :
    algSimSimulation π k = algSimSimulationOfRounds π (k * n₀) := by
  unfold algSimSimulation; rfl

private lemma aliceLocalRun_prefix {m₁ m₂ : ℕ} (π : AlternatingProtocol X_A X_B n₀) (xA : X_A)
    (obs₁ : Fin m₁ → Option Bool) (obs₂ : Fin m₂ → Option Bool)
    (hobs : ∀ (i : ℕ) (hi₁ : i < m₁) (hi₂ : i < m₂), obs₁ ⟨i, hi₁⟩ = obs₂ ⟨i, hi₂⟩) :
    ∀ (s : ℕ) (hs₁ : 2 * s ≤ m₁) (hs₂ : 2 * s ≤ m₂),
      aliceLocalRun π xA obs₁ s hs₁ = aliceLocalRun π xA obs₂ s hs₂
  | 0, _, _ => rfl
  | s + 1, hs₁, hs₂ => by
    simp only [aliceLocalRun]
    rw [aliceLocalRun_prefix π xA obs₁ obs₂ hobs s (by omega) (by omega),
      hobs (2 * s) (by omega) (by omega), hobs (2 * s + 1) (by omega) (by omega)]

private lemma bobLocalRun_prefix {m₁ m₂ : ℕ} (π : AlternatingProtocol X_A X_B n₀) (xB : X_B)
    (obs₁ : Fin m₁ → Option Bool) (obs₂ : Fin m₂ → Option Bool)
    (hobs : ∀ (i : ℕ) (hi₁ : i < m₁) (hi₂ : i < m₂), obs₁ ⟨i, hi₁⟩ = obs₂ ⟨i, hi₂⟩) :
    ∀ (s : ℕ) (hs₁ : 2 * s ≤ m₁) (hs₂ : 2 * s ≤ m₂),
      bobLocalRun π xB obs₁ s hs₁ = bobLocalRun π xB obs₂ s hs₂
  | 0, _, _ => rfl
  | s + 1, hs₁, hs₂ => by
    simp only [bobLocalRun]
    rw [bobLocalRun_prefix π xB obs₁ obs₂ hobs s (by omega) (by omega),
      hobs (2 * s) (by omega) (by omega), hobs (2 * s + 1) (by omega) (by omega)]

private lemma algSim_coupling_aux (π : AlternatingProtocol X_A X_B n₀) (N : ℕ)
    (xA : X_A) (xB : X_B) (u : Fin (2 * N) → Bool) :
    ∀ (s : ℕ) (hs : s ≤ N),
      aliceLocalRun π xA ((algSimSimulationOfRounds π N).aliceObs xA xB u) s (by omega) =
        { tm := (runRounds π xA xB (fun r ↦
            if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false) s).tmA
          p := (runRounds π xA xB (fun r ↦
            if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false) s).pA
          last := (runRounds π xA xB (fun r ↦
            if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false)
              s).lastA } ∧
      bobLocalRun π xB ((algSimSimulationOfRounds π N).bobObs xA xB u) s (by omega) =
        { tm := (runRounds π xA xB (fun r ↦
            if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false) s).tmB
          p := (runRounds π xA xB (fun r ↦
            if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false) s).pB
          last := (runRounds π xA xB (fun r ↦
            if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false)
              s).lastB }
  | 0, _ => by
    simp [aliceLocalRun, bobLocalRun, runRounds_zero, initState_def]
  | s + 1, hs => by
    obtain ⟨ihA, ihB⟩ := algSim_coupling_aux π N xA xB u s (Nat.le_of_succ_le hs)
    set sim := algSimSimulationOfRounds π N
    have hdiv0 : (2 * s) / 2 = s := by omega
    have hdiv1 : (2 * s + 1) / 2 = s := by omega
    have hmod0 : (2 * s) % 2 = 0 := by omega
    have hmod1 : (2 * s + 1) % 2 = 1 := by omega
    have hrunA :
        aliceLocalRun π xA (fun j : Fin (2 * s) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
          s (by omega) =
        aliceLocalRun π xA (sim.aliceObs xA xB u) s (by omega) :=
      aliceLocalRun_prefix π xA (fun j : Fin (2 * s) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
        (sim.aliceObs xA xB u) (fun _ _ _ ↦ rfl) s (by omega) (by omega)
    have hrunA1 :
        aliceLocalRun π xA (fun j : Fin (2 * s + 1) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
          s (by omega) =
        aliceLocalRun π xA (sim.aliceObs xA xB u) s (by omega) :=
      aliceLocalRun_prefix π xA (fun j : Fin (2 * s + 1) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
        (sim.aliceObs xA xB u) (fun _ _ _ ↦ rfl) s (by omega) (by omega)
    have hrunB :
        bobLocalRun π xB (fun j : Fin (2 * s) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
          s (by omega) =
        bobLocalRun π xB (sim.bobObs xA xB u) s (by omega) :=
      bobLocalRun_prefix π xB (fun j : Fin (2 * s) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
        (sim.bobObs xA xB u) (fun _ _ _ ↦ rfl) s (by omega) (by omega)
    have hrunB1 :
        bobLocalRun π xB (fun j : Fin (2 * s + 1) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
          s (by omega) =
        bobLocalRun π xB (sim.bobObs xA xB u) s (by omega) :=
      bobLocalRun_prefix π xB (fun j : Fin (2 * s + 1) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
        (sim.bobObs xA xB u) (fun _ _ _ ↦ rfl) s (by omega) (by omega)
    have hsN : s < N := by omega
    by_cases hs2 : s % 2 = 0
    · have hobsA0 : sim.aliceObs xA xB u ⟨2 * s, by omega⟩ =
          some (aliceRoundPair π xA
            (aliceLocalRun π xA (sim.aliceObs xA xB u) s (by omega))).1 := by
        rw [sim.aliceObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv0, hs2, decide_true, ↓reduceIte, hmod0]
        change some (aliceRoundPair π xA
          (aliceLocalRun π xA (fun j : Fin (2 * s) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
            s (by omega))).1 = _
        rw [hrunA]; rfl
      have hobsA1 : sim.aliceObs xA xB u ⟨2 * s + 1, by omega⟩ =
          some (aliceRoundPair π xA
            (aliceLocalRun π xA (sim.aliceObs xA xB u) s (by omega))).2 := by
        rw [sim.aliceObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv1, hs2, decide_true, ↓reduceIte, hmod1,
          Nat.one_ne_zero]
        change some (aliceRoundPair π xA
          (aliceLocalRun π xA (fun j : Fin (2 * s + 1) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
            s (by omega))).2 = _
        rw [hrunA1]; rfl
      have hobsB0 : sim.bobObs xA xB u ⟨2 * s, by omega⟩ =
          if u ⟨2 * s, by omega⟩ then none
          else some (aliceRoundPair π xA
            (aliceLocalRun π xA (sim.aliceObs xA xB u) s (by omega))).1 := by
        rw [sim.bobObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv0, hs2, decide_true, ↓reduceIte, hmod0]
        change (if u ⟨2 * s, by omega⟩ then none
          else some (aliceRoundPair π xA
            (aliceLocalRun π xA (fun j : Fin (2 * s) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
              s (by omega))).1) = _
        rw [hrunA]; rfl
      have hobsB1 : sim.bobObs xA xB u ⟨2 * s + 1, by omega⟩ =
          if u ⟨2 * s + 1, by omega⟩ then none
          else some (aliceRoundPair π xA
            (aliceLocalRun π xA (sim.aliceObs xA xB u) s (by omega))).2 := by
        rw [sim.bobObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv1, hs2, decide_true, ↓reduceIte, hmod1,
          Nat.one_ne_zero]
        change (if u ⟨2 * s + 1, by omega⟩ then none
          else some (aliceRoundPair π xA
            (aliceLocalRun π xA (fun j : Fin (2 * s + 1) ↦ sim.aliceObs xA xB u ⟨j.1, by omega⟩)
              s (by omega))).2) = _
        rw [hrunA1]; rfl
      refine ⟨?_, ?_⟩
      · simp only [aliceLocalRun, ihA, aliceLocalStep, hs2, ↓reduceIte,
          runRounds_succ, stepState_def]
        rfl
      · simp only [bobLocalRun, hobsB0, hobsB1, ihA, ihB, bobLocalStep, hs2, ↓reduceIte,
          runRounds_succ, stepState_def, hsN, ↓reduceDIte]
        unfold aliceRoundPair
        cases u ⟨2 * s, by omega⟩ <;> cases u ⟨2 * s + 1, by omega⟩ <;> simp
    · have hobsB0 : sim.bobObs xA xB u ⟨2 * s, by omega⟩ =
          some (bobRoundPair π xB (bobLocalRun π xB (sim.bobObs xA xB u) s (by omega))).1 := by
        rw [sim.bobObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv0, hs2, decide_false, Bool.false_eq_true,
          ↓reduceIte, hmod0]
        change some (bobRoundPair π xB
          (bobLocalRun π xB (fun j : Fin (2 * s) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
            s (by omega))).1 = _
        rw [hrunB]; rfl
      have hobsB1 : sim.bobObs xA xB u ⟨2 * s + 1, by omega⟩ =
          some (bobRoundPair π xB (bobLocalRun π xB (sim.bobObs xA xB u) s (by omega))).2 := by
        rw [sim.bobObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv1, hs2, decide_false, Bool.false_eq_true,
          ↓reduceIte, hmod1, Nat.one_ne_zero]
        change some (bobRoundPair π xB
          (bobLocalRun π xB (fun j : Fin (2 * s + 1) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
            s (by omega))).2 = _
        rw [hrunB1]; rfl
      have hobsA0 : sim.aliceObs xA xB u ⟨2 * s, by omega⟩ =
          if u ⟨2 * s, by omega⟩ then none
          else some (bobRoundPair π xB
            (bobLocalRun π xB (sim.bobObs xA xB u) s (by omega))).1 := by
        rw [sim.aliceObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv0, hs2, decide_false, Bool.false_eq_true,
          ↓reduceIte, hmod0]
        change (if u ⟨2 * s, by omega⟩ then none
          else some (bobRoundPair π xB
            (bobLocalRun π xB (fun j : Fin (2 * s) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
              s (by omega))).1) = _
        rw [hrunB]; rfl
      have hobsA1 : sim.aliceObs xA xB u ⟨2 * s + 1, by omega⟩ =
          if u ⟨2 * s + 1, by omega⟩ then none
          else some (bobRoundPair π xB
            (bobLocalRun π xB (sim.bobObs xA xB u) s (by omega))).2 := by
        rw [sim.aliceObs_apply]
        dsimp only [sim]
        simp only [algSimSimulationOfRounds, hdiv1, hs2, decide_false, Bool.false_eq_true,
          ↓reduceIte, hmod1, Nat.one_ne_zero]
        change (if u ⟨2 * s + 1, by omega⟩ then none
          else some (bobRoundPair π xB
            (bobLocalRun π xB (fun j : Fin (2 * s + 1) ↦ sim.bobObs xA xB u ⟨j.1, by omega⟩)
              s (by omega))).2) = _
        rw [hrunB1]; rfl
      refine ⟨?_, ?_⟩
      · simp only [aliceLocalRun, hobsA0, hobsA1, ihA, ihB, aliceLocalStep, hs2, ↓reduceIte,
          runRounds_succ, stepState_def, hsN, ↓reduceDIte]
        unfold bobRoundPair
        cases u ⟨2 * s, by omega⟩ <;> cases u ⟨2 * s + 1, by omega⟩ <;> simp
      · simp only [bobLocalRun, ihB, bobLocalStep, hs2, ↓reduceIte,
          runRounds_succ, stepState_def]
        rfl

/-- Exact output correspondence between `algSimSimulationOfRounds π N` on `2 * N` channel uses
with erasure vector `u` and `N` rounds of the four-symbol simulation protocol
(`SimulationProtocol.lean`) under the paired round-erasure indicator
`e r = u (2 * r) || u (2 * r + 1)`. -/
theorem algSimSimulationOfRounds_output_eq (π : AlternatingProtocol X_A X_B n₀) (N : ℕ)
    (xA : X_A) (xB : X_B) (u : Fin (2 * N) → Bool) :
    let e : ℕ → Bool := fun r ↦
      if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false
    (algSimSimulationOfRounds π N).outputA xA xB u =
      simEstimateA n₀ (roundState π xA xB e (N + 1)) ∧
    (algSimSimulationOfRounds π N).outputB xA xB u =
      simEstimateB n₀ (roundState π xA xB e (N + 1)) := by
  dsimp only
  obtain ⟨hA, hB⟩ := algSim_coupling_aux π N xA xB u N le_rfl
  refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · rw [NonAdaptiveSimulation.outputA_def]
    change (let st := aliceLocalRun π xA ((algSimSimulationOfRounds π N).aliceObs xA xB u) N le_rfl
      if h : r.1 < st.tm.length then st.tm[r.1] else false) = _
    rw [hA, roundState_def, Nat.add_sub_cancel, simEstimateA_apply]
  · rw [NonAdaptiveSimulation.outputB_def]
    change (let st := bobLocalRun π xB ((algSimSimulationOfRounds π N).bobObs xA xB u) N le_rfl
      if h : r.1 < st.tm.length then st.tm[r.1] else false) = _
    rw [hB, roundState_def, Nat.add_sub_cancel, simEstimateB_apply]

/-- Exact output correspondence between `algSimSimulation π k` on `2 * (k * n₀)` channel uses
and `N = k * n₀` rounds of the four-symbol simulation protocol (`SimulationProtocol.lean`). -/
theorem algSimSimulation_output_eq (π : AlternatingProtocol X_A X_B n₀) (k : ℕ)
    (xA : X_A) (xB : X_B) (u : Fin (2 * (k * n₀)) → Bool) :
    let e : ℕ → Bool := fun r ↦
      if h : r < k * n₀ then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false
    (algSimSimulation π k).outputA xA xB u =
      simEstimateA n₀ (roundState π xA xB e (k * n₀ + 1)) ∧
    (algSimSimulation π k).outputB xA xB u =
      simEstimateB n₀ (roundState π xA xB e (k * n₀ + 1)) :=
  algSimSimulationOfRounds_output_eq π (k * n₀) xA xB u

end Algorithm1Embedding

/-! ### Achievable Interactive Coding Rates and Channel Capacities -/

section InteractiveCapacityDefs

/-- Achievable interactive coding rate over $\mathrm{BEC}(\varepsilon)$: $R \ge 0$ is achievable
if for every sequence of $n_0$-round alternating protocols $\pi_{n_0}$ on nonempty input types,
there exist $n(n_0) \ge 1$ and $n(n_0)$-use non-adaptive simulations $\tilde{\pi}_{n_0}$ with
$n_0 / n(n_0) \to R$ and $P_e(\tilde{\pi}_{n_0}) \to 0$. -/
def IsAchievableInteractiveRate (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∀ (X_A X_B : ℕ → Type) [∀ n₀, Nonempty (X_A n₀)] [∀ n₀, Nonempty (X_B n₀)]
      (π : ∀ n₀ : ℕ, AlternatingProtocol (X_A n₀) (X_B n₀) n₀),
      ∃ (n : ℕ → ℕ)
        (sim : ∀ n₀ : ℕ, NonAdaptiveSimulation (X_A n₀) (X_B n₀) n₀ (n n₀)),
        (∀ n₀, 1 ≤ n n₀) ∧
          Tendsto (fun n₀ : ℕ ↦ (n₀ : ℝ) / (n n₀ : ℝ)) atTop (nhds R) ∧
          Tendsto (fun n₀ : ℕ ↦ simFailureProb ε hε0 hε1 (π n₀) (sim n₀)) atTop (nhds 0)

/-- Definitional characterization of `IsAchievableInteractiveRate`. -/
lemma isAchievableInteractiveRate_iff (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (R : ℝ) :
    IsAchievableInteractiveRate ε hε0 hε1 R ↔
      0 ≤ R ∧
        ∀ (X_A X_B : ℕ → Type) [∀ n₀, Nonempty (X_A n₀)] [∀ n₀, Nonempty (X_B n₀)]
          (π : ∀ n₀ : ℕ, AlternatingProtocol (X_A n₀) (X_B n₀) n₀),
          ∃ (n : ℕ → ℕ)
            (sim : ∀ n₀ : ℕ, NonAdaptiveSimulation (X_A n₀) (X_B n₀) n₀ (n n₀)),
            (∀ n₀, 1 ≤ n n₀) ∧
              Tendsto (fun n₀ : ℕ ↦ (n₀ : ℝ) / (n n₀ : ℝ)) atTop (nhds R) ∧
              Tendsto (fun n₀ : ℕ ↦ simFailureProb ε hε0 hε1 (π n₀) (sim n₀)) atTop (nhds 0) :=
  Iff.rfl

/-- Monotone achievability of rate $R$ up to erasure probability $\varepsilon$: a single family of
simulations achieves rate $R$ simultaneously across all $\varepsilon' \in [0, \varepsilon]$. -/
def IsMonotoneAchievableInteractiveRate (ε : ℝ) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∀ (X_A X_B : ℕ → Type) [∀ n₀, Nonempty (X_A n₀)] [∀ n₀, Nonempty (X_B n₀)]
      (π : ∀ n₀ : ℕ, AlternatingProtocol (X_A n₀) (X_B n₀) n₀),
      ∃ (n : ℕ → ℕ) (sim : ∀ n₀ : ℕ, NonAdaptiveSimulation (X_A n₀) (X_B n₀) n₀ (n n₀)),
        (∀ n₀, 1 ≤ n n₀) ∧
          Tendsto (fun n₀ : ℕ ↦ (n₀ : ℝ) / (n n₀ : ℝ)) atTop (nhds R) ∧
          ∀ (ε' : ℝ) (hε'0 : 0 ≤ ε') (hε'ε : ε' ≤ ε),
            Tendsto (fun n₀ : ℕ ↦ simFailureProb ε' hε'0 (le_trans hε'ε hε1) (π n₀) (sim n₀))
              atTop (nhds 0)

/-- Any monotone achievable rate up to $\varepsilon$ is achievable at every $\varepsilon' \le
\varepsilon$. -/
theorem IsMonotoneAchievableInteractiveRate.isAchievableInteractiveRate_of_le
    {ε ε' R : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε ≤ 1}
    (hmon : IsMonotoneAchievableInteractiveRate ε hε0 hε1 R)
    (hε'0 : 0 ≤ ε') (hε'ε : ε' ≤ ε) :
    IsAchievableInteractiveRate ε' hε'0 (le_trans hε'ε hε1) R := by
  refine ⟨hmon.1, fun X_A X_B _ _ π ↦ ?_⟩
  obtain ⟨n, sim, hn1, hrate, herr⟩ := hmon.2 X_A X_B π
  exact ⟨n, sim, hn1, hrate, herr ε' hε'0 hε'ε⟩

private def coordProtocol (n₀ : ℕ) :
    AlternatingProtocol (Fin ((n₀ + 1) / 2) → Bool) (Fin (n₀ / 2) → Bool) n₀ where
  aliceNext r xA _ := xA ⟨r.1 / 2, by have := r.2; omega⟩
  bobNext r xB _ := if h : r.1 / 2 < n₀ / 2 then xB ⟨r.1 / 2, h⟩ else false

private lemma coordProtocol_transcript_even {n₀ : ℕ}
    (xA : Fin ((n₀ + 1) / 2) → Bool) (xB : Fin (n₀ / 2) → Bool)
    (i : Fin ((n₀ + 1) / 2)) :
    (coordProtocol n₀).transcript xA xB ⟨2 * i.1, by have := i.2; omega⟩ = xA i := by
  rw [(coordProtocol n₀).transcript_apply_even xA xB ⟨2 * i.1, by have := i.2; omega⟩ (by simp)]
  have hidx : (⟨(2 * i.1) / 2, by have := i.2; omega⟩ : Fin ((n₀ + 1) / 2)) = i := by
    ext; dsimp; omega
  simp [coordProtocol]

private lemma coordProtocol_transcript_odd {n₀ : ℕ}
    (xA : Fin ((n₀ + 1) / 2) → Bool) (xB : Fin (n₀ / 2) → Bool)
    (i : Fin (n₀ / 2)) :
    (coordProtocol n₀).transcript xA xB ⟨2 * i.1 + 1, by have := i.2; omega⟩ = xB i := by
  rw [(coordProtocol n₀).transcript_apply_odd xA xB ⟨2 * i.1 + 1, by have := i.2; omega⟩ (by simp)]
  have hlt : (2 * i.1 + 1) / 2 < n₀ / 2 := by have := i.2; omega
  have hidx : (⟨(2 * i.1 + 1) / 2, hlt⟩ : Fin (n₀ / 2)) = i := by
    ext; dsimp; omega
  simp [coordProtocol, hlt, hidx]

private def channelBitUnderMask {X_A X_B : Type*} {n₀ n : ℕ}
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xA : X_A) (xB : X_B) (u : Fin n → Bool)
    (r : Fin n) : Bool :=
  if sim.aliceSpeaks r then
    match sim.aliceObs xA xB u r with | some b => b | none => false
  else
    match sim.bobObs xA xB u r with | some b => b | none => false

private lemma obs_eq_of_channelBitUnderMask {X_A X_B : Type*} {n₀ n : ℕ}
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    sim.aliceObs xA xB u =
      (fun r ↦ if sim.aliceSpeaks r then some (channelBitUnderMask sim xA xB u r)
        else if u r then none else some (channelBitUnderMask sim xA xB u r)) ∧
    sim.bobObs xA xB u =
      (fun r ↦ if sim.aliceSpeaks r then
        (if u r then none else some (channelBitUnderMask sim xA xB u r))
        else some (channelBitUnderMask sim xA xB u r)) := by
  refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · by_cases hsp : sim.aliceSpeaks r = true
    · have hA := sim.aliceObs_apply xA xB u r
      simp only [hsp, ↓reduceIte] at hA
      simp only [channelBitUnderMask, hsp, ↓reduceIte, hA]
    · have hA := sim.aliceObs_apply xA xB u r
      have hB := sim.bobObs_apply xA xB u r
      simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hA hB
      simp only [channelBitUnderMask, hsp, Bool.false_eq_true, ↓reduceIte, hA, hB]
  · by_cases hsp : sim.aliceSpeaks r = true
    · have hA := sim.aliceObs_apply xA xB u r
      have hB := sim.bobObs_apply xA xB u r
      simp only [hsp, ↓reduceIte] at hA hB
      simp only [channelBitUnderMask, hsp, ↓reduceIte, hA, hB]
    · have hB := sim.bobObs_apply xA xB u r
      simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hB
      simp only [channelBitUnderMask, hsp, Bool.false_eq_true, ↓reduceIte, hB]

private def reconstructMaskFromB {X_A X_B : Type*} {n₀ n : ℕ}
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xB : X_B) (u : Fin n → Bool)
    (wA : {r : Fin n // sim.aliceSpeaks r = true} → Bool) :
    ∀ (m : ℕ), m ≤ n → Fin m → Bool
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i =>
    if hlt : i.1 < m then
      reconstructMaskFromB sim xB u wA m (Nat.le_of_succ_le hm) ⟨i.1, hlt⟩
    else
      if hsp : sim.aliceSpeaks ⟨m, hm⟩ = true then
        wA ⟨⟨m, hm⟩, hsp⟩
      else
        sim.bobSend ⟨m, hm⟩ xB (fun j : Fin m ↦
          let rj : Fin n := ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩
          let bj := reconstructMaskFromB sim xB u wA m (Nat.le_of_succ_le hm) j
          if sim.aliceSpeaks rj then (if u rj then none else some bj) else some bj)

private lemma channelBitUnderMask_eq_reconstructMaskFromB {X_A X_B : Type*} {n₀ n : ℕ}
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin m),
      channelBitUnderMask sim xA xB u ⟨i.1, lt_of_lt_of_le i.2 hm⟩ =
        reconstructMaskFromB sim xB u (fun r ↦ channelBitUnderMask sim xA xB u r.1) m hm i
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i => by
    simp only [reconstructMaskFromB]
    by_cases hlt : i.1 < m
    · simp only [hlt, ↓reduceDIte]
      exact channelBitUnderMask_eq_reconstructMaskFromB sim xA xB u m (Nat.le_of_succ_le hm)
        ⟨i.1, hlt⟩
    · simp only [hlt, ↓reduceDIte]
      have heq : i.1 = m := by omega
      have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin n) = ⟨m, hm⟩ := by ext; exact heq
      rw [hfin]
      by_cases hsp : sim.aliceSpeaks ⟨m, hm⟩ = true
      · simp only [hsp, ↓reduceDIte]
      · split_ifs
        have hB := sim.bobObs_apply xA xB u ⟨m, hm⟩
        simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hB
        simp_rw [← channelBitUnderMask_eq_reconstructMaskFromB sim xA xB u m (Nat.le_of_succ_le hm)]
        simp only [channelBitUnderMask, hsp, Bool.false_eq_true, ↓reduceIte, hB]
        congr 1
        funext j
        exact congr_fun (obs_eq_of_channelBitUnderMask sim xA xB u).2
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩

private def reconstructMaskFromA {X_A X_B : Type*} {n₀ n : ℕ}
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xA : X_A) (u : Fin n → Bool)
    (wB : {r : Fin n // sim.aliceSpeaks r = false} → Bool) :
    ∀ (m : ℕ), m ≤ n → Fin m → Bool
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i =>
    if hlt : i.1 < m then
      reconstructMaskFromA sim xA u wB m (Nat.le_of_succ_le hm) ⟨i.1, hlt⟩
    else
      if hsp : sim.aliceSpeaks ⟨m, hm⟩ = false then
        wB ⟨⟨m, hm⟩, hsp⟩
      else
        sim.aliceSend ⟨m, hm⟩ xA (fun j : Fin m ↦
          let rj : Fin n := ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩
          let bj := reconstructMaskFromA sim xA u wB m (Nat.le_of_succ_le hm) j
          if sim.aliceSpeaks rj then some bj else if u rj then none else some bj)

private lemma channelBitUnderMask_eq_reconstructMaskFromA {X_A X_B : Type*} {n₀ n : ℕ}
    (sim : NonAdaptiveSimulation X_A X_B n₀ n) (xA : X_A) (xB : X_B) (u : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin m),
      channelBitUnderMask sim xA xB u ⟨i.1, lt_of_lt_of_le i.2 hm⟩ =
        reconstructMaskFromA sim xA u (fun r ↦ channelBitUnderMask sim xA xB u r.1) m hm i
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i => by
    simp only [reconstructMaskFromA]
    by_cases hlt : i.1 < m
    · simp only [hlt, ↓reduceDIte]
      exact channelBitUnderMask_eq_reconstructMaskFromA sim xA xB u m (Nat.le_of_succ_le hm)
        ⟨i.1, hlt⟩
    · simp only [hlt, ↓reduceDIte]
      have heq : i.1 = m := by omega
      have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin n) = ⟨m, hm⟩ := by ext; exact heq
      rw [hfin]
      by_cases hsp : sim.aliceSpeaks ⟨m, hm⟩ = false
      · simp only [hsp, ↓reduceDIte]
      · split_ifs
        have hspT : sim.aliceSpeaks ⟨m, hm⟩ = true := Bool.eq_true_of_not_eq_false hsp
        have hA := sim.aliceObs_apply xA xB u ⟨m, hm⟩
        simp only [hspT, ↓reduceIte] at hA
        simp_rw [← channelBitUnderMask_eq_reconstructMaskFromA sim xA xB u m (Nat.le_of_succ_le hm)]
        simp only [channelBitUnderMask, hspT, ↓reduceIte, hA]
        congr 1
        funext j
        exact congr_fun (obs_eq_of_channelBitUnderMask sim xA xB u).1
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩

private lemma simFailureProb_ge_half_of_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hlt : n < n₀)
    (sim : NonAdaptiveSimulation (Fin ((n₀ + 1) / 2) → Bool) (Fin (n₀ / 2) → Bool) n₀ n) :
    (1 / 2 : ℝ) ≤ simFailureProb ε hε0 hε1 (coordProtocol n₀) sim := by
  classical
  let XA := Fin ((n₀ + 1) / 2) → Bool
  let XB := Fin (n₀ / 2) → Bool
  let good : (Fin n → Bool) → Finset (XA × XB) := fun u ↦
    Finset.univ.filter fun p : XA × XB ↦
      sim.outputA p.1 p.2 u = (coordProtocol n₀).transcript p.1 p.2 ∧
      sim.outputB p.1 p.2 u = (coordProtocol n₀).transcript p.1 p.2
  have hgood_card : ∀ u : Fin n → Bool, (good u).card ≤ 2 ^ (n₀ - 1) := fun u ↦ by
    have hinjA : Set.InjOn
        (fun p : XA × XB ↦
          (p.2, fun r : {r : Fin n // sim.aliceSpeaks r = true} ↦
            channelBitUnderMask sim p.1 p.2 u r.1))
        (good u : Set (XA × XB)) := by
      intro ⟨xA₁, xB₁⟩ hp₁ ⟨xA₂, xB₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hxB : xB₁ = xB₂ := (Prod.mk.inj heq).1
      have hwA := congr_fun (Prod.mk.inj heq).2
      have hw : channelBitUnderMask sim xA₁ xB₁ u = channelBitUnderMask sim xA₂ xB₂ u := by
        funext r
        rw [channelBitUnderMask_eq_reconstructMaskFromB sim xA₁ xB₁ u n le_rfl r,
          channelBitUnderMask_eq_reconstructMaskFromB sim xA₂ xB₂ u n le_rfl r, hxB]
        congr 1; funext s
        have hs := hwA s
        dsimp only at hs
        rwa [hxB] at hs
      have hobsB : sim.bobObs xA₁ xB₁ u = sim.bobObs xA₂ xB₂ u := by
        rw [(obs_eq_of_channelBitUnderMask sim xA₁ xB₁ u).2,
          (obs_eq_of_channelBitUnderMask sim xA₂ xB₂ u).2, hw]
      have houtB : sim.outputB xA₁ xB₁ u = sim.outputB xA₂ xB₂ u := by
        rw [sim.outputB_def, hobsB, hxB]; rfl
      have htr : (coordProtocol n₀).transcript xA₁ xB₁ =
          (coordProtocol n₀).transcript xA₂ xB₂ := by
        rw [← hp₁.2.2, ← hp₂.2.2, houtB]
      have hxA : xA₁ = xA₂ := by
        funext i
        rw [← coordProtocol_transcript_even xA₁ xB₁ i,
          ← coordProtocol_transcript_even xA₂ xB₂ i, htr]
      exact Prod.ext hxA hxB
    have hinjB : Set.InjOn
        (fun p : XA × XB ↦
          (p.1, fun r : {r : Fin n // sim.aliceSpeaks r = false} ↦
            channelBitUnderMask sim p.1 p.2 u r.1))
        (good u : Set (XA × XB)) := by
      intro ⟨xA₁, xB₁⟩ hp₁ ⟨xA₂, xB₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hxA : xA₁ = xA₂ := (Prod.mk.inj heq).1
      have hwB := congr_fun (Prod.mk.inj heq).2
      have hw : channelBitUnderMask sim xA₁ xB₁ u = channelBitUnderMask sim xA₂ xB₂ u := by
        funext r
        rw [channelBitUnderMask_eq_reconstructMaskFromA sim xA₁ xB₁ u n le_rfl r,
          channelBitUnderMask_eq_reconstructMaskFromA sim xA₂ xB₂ u n le_rfl r, hxA]
        congr 1; funext s
        have hs := hwB s
        dsimp only at hs
        rwa [hxA] at hs
      have hobsA : sim.aliceObs xA₁ xB₁ u = sim.aliceObs xA₂ xB₂ u := by
        rw [(obs_eq_of_channelBitUnderMask sim xA₁ xB₁ u).1,
          (obs_eq_of_channelBitUnderMask sim xA₂ xB₂ u).1, hw]
      have houtA : sim.outputA xA₁ xB₁ u = sim.outputA xA₂ xB₂ u := by
        rw [sim.outputA_def, hobsA, hxA]; rfl
      have htr : (coordProtocol n₀).transcript xA₁ xB₁ =
          (coordProtocol n₀).transcript xA₂ xB₂ := by
        rw [← hp₁.2.1, ← hp₂.2.1, houtA]
      have hxB : xB₁ = xB₂ := by
        funext i
        rw [← coordProtocol_transcript_odd xA₁ xB₁ i,
          ← coordProtocol_transcript_odd xA₂ xB₂ i, htr]
      exact Prod.ext hxA hxB
    have hcardA := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinjA
    have hcardB := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinjB
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
      at hcardA hcardB
    have h1 : (good u).card ≤
        2 ^ (n₀ / 2) * 2 ^ Fintype.card {r : Fin n // sim.aliceSpeaks r = true} := by
      simpa [XA, XB] using hcardA
    have h2 : (good u).card ≤
        2 ^ ((n₀ + 1) / 2) * 2 ^ Fintype.card {r : Fin n // sim.aliceSpeaks r = false} := by
      simpa [XA, XB] using hcardB
    have hcompl_eq :
        Fintype.card {r : Fin n // sim.aliceSpeaks r = false} =
          Fintype.card {r : Fin n // ¬ sim.aliceSpeaks r = true} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun r ↦ Bool.eq_false_iff)
    have hsum : Fintype.card {r : Fin n // sim.aliceSpeaks r = true} +
        Fintype.card {r : Fin n // sim.aliceSpeaks r = false} = n := by
      rw [hcompl_eq, Fintype.card_subtype_compl, Fintype.card_fin]
      exact Nat.add_sub_of_le
        (by simpa using Fintype.card_subtype_le (fun r : Fin n ↦ sim.aliceSpeaks r = true))
    by_cases hA_lt : Fintype.card {r : Fin n // sim.aliceSpeaks r = true} < (n₀ + 1) / 2
    · have hdiv_sum : n₀ / 2 + (n₀ + 1) / 2 = n₀ := by omega
      have hpos_half : 1 ≤ (n₀ + 1) / 2 := by omega
      have hexp : n₀ / 2 + ((n₀ + 1) / 2 - 1) = n₀ - 1 := by omega
      have ha_bound : 2 ^ (n₀ / 2) * 2 ^ Fintype.card {r : Fin n // sim.aliceSpeaks r = true} ≤
          2 ^ (n₀ - 1) := by
        rw [← pow_add, ← hexp]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hB_lt : Fintype.card {r : Fin n // sim.aliceSpeaks r = false} < n₀ / 2 := by omega
      have hpos_half2 : 1 ≤ n₀ / 2 := by omega
      have hdiv_sum : (n₀ + 1) / 2 + n₀ / 2 = n₀ := by omega
      have hexp : (n₀ + 1) / 2 + (n₀ / 2 - 1) = n₀ - 1 := by omega
      have ha_bound :
          2 ^ ((n₀ + 1) / 2) * 2 ^ Fintype.card {r : Fin n // sim.aliceSpeaks r = false} ≤
            2 ^ (n₀ - 1) := by
        rw [← pow_add, ← hexp]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
  let bad : (Fin n → Bool) → Finset (XA × XB) := fun u ↦ Finset.univ \ good u
  have hbad_card : ∀ u : Fin n → Bool, 2 ^ (n₀ - 1) ≤ (bad u).card := fun u ↦ by
    have hgu := hgood_card u
    have huniv : (Finset.univ : Finset (XA × XB)).card = 2 ^ n₀ := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, XA, XB]
      rw [← pow_add]; congr 1; omega
    have hsub : (bad u).card = 2 ^ n₀ - (good u).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, huniv]
    have hpow_split : 2 ^ n₀ = 2 ^ (n₀ - 1) + 2 ^ (n₀ - 1) := by
      have : n₀ = (n₀ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, Nat.mul_two]
    omega
  have hsum_err :
      ∑ p : XA × XB, (becNoisePMF n ε hε0 hε1).toMeasure.real
        {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
          sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2} =
      ∑ u : Fin n → Bool, (becNoisePMF n ε hε0 hε1 u).toReal * ((bad u).card : ℝ) := by
    have hterm : ∀ p : XA × XB,
        (becNoisePMF n ε hε0 hε1).toMeasure.real
          {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
            sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2} =
        ∑ u : Fin n → Bool, if p ∈ bad u then (becNoisePMF n ε hε0 hε1 u).toReal else 0 := by
      intro p
      rw [Measure.real, PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum (fun u _ ↦
          ne_top_of_le_ne_top ((becNoisePMF n ε hε0 hε1).apply_ne_top u)
            (Set.indicator_apply_le fun _ ↦ le_rfl))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Set.indicator_apply]
      have hiff :
          (u ∈ {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
            sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2}) ↔ p ∈ bad u := by
        simp only [Set.mem_ofPred_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_filter, bad, good, not_and_or]
      by_cases hcond : p ∈ bad u
      · have hcond' : u ∈ {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
            sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2} := hiff.mpr hcond
        simp [hcond, hcond']
      · have hcond' : u ∉ {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
            sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2} :=
          fun h ↦ hcond (hiff.mp h)
        simp [hcond, hcond']
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      nsmul_eq_mul, mul_comm]
  have hsum_ge :
      (2 ^ (n₀ - 1) : ℝ) ≤
        ∑ p : XA × XB, (becNoisePMF n ε hε0 hε1).toMeasure.real
          {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
            sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2} := by
    rw [hsum_err]
    have h1 : (∑ u : Fin n → Bool, (becNoisePMF n ε hε0 hε1 u).toReal * (2 ^ (n₀ - 1) : ℝ)) ≤
        ∑ u : Fin n → Bool, (becNoisePMF n ε hε0 hε1 u).toReal * ((bad u).card : ℝ) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbad_card u) ENNReal.toReal_nonneg
    have hsum_pmf : (∑ u : Fin n → Bool, becNoisePMF n ε hε0 hε1 u) = 1 := by
      have h := (becNoisePMF n ε hε0 hε1).toMeasure_apply_fintype Set.univ
      simpa using h.symm
    have hpmf1 : (∑ u : Fin n → Bool, (becNoisePMF n ε hε0 hε1 u).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun u _ ↦ (becNoisePMF n ε hε0 hε1).apply_ne_top u),
        hsum_pmf, ENNReal.toReal_one]
    rw [← Finset.sum_mul, hpmf1, one_mul] at h1
    exact h1
  have hsum_le :
      (∑ p : XA × XB, (becNoisePMF n ε hε0 hε1).toMeasure.real
        {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
          sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2}) ≤
        (2 ^ n₀ : ℝ) * simFailureProb ε hε0 hε1 (coordProtocol n₀) sim := by
    have hle_each : ∀ p : XA × XB,
        (becNoisePMF n ε hε0 hε1).toMeasure.real
          {u | sim.outputA p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2 ∨
            sim.outputB p.1 p.2 u ≠ (coordProtocol n₀).transcript p.1 p.2} ≤
          simFailureProb ε hε0 hε1 (coordProtocol n₀) sim := fun p ↦
      becNoisePMF_real_error_le_simFailureProb ε hε0 hε1 (coordProtocol n₀) sim p.1 p.2
    have hsum_c := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (XA × XB))) ↦ hle_each p
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_c
    have hcard_p : (Fintype.card (XA × XB) : ℝ) = (2 ^ n₀ : ℝ) := by
      have hc : Fintype.card (XA × XB) = 2 ^ n₀ := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          XA, XB]
        rw [← pow_add]; congr 1; omega
      exact_mod_cast hc
    rwa [hcard_p] at hsum_c
  have hpow_eq : (2 ^ n₀ : ℝ) = 2 * (2 ^ (n₀ - 1) : ℝ) := by
    have : n₀ = (n₀ - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hpos : (0 : ℝ) < 2 ^ (n₀ - 1) := pow_pos (by norm_num) (n₀ - 1)
  nlinarith

/-- Every achievable interactive coding rate over $\mathrm{BEC}(\varepsilon)$ satisfies
$R \le 1$. -/
theorem isAchievableInteractiveRate_le_one {ε R : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : IsAchievableInteractiveRate ε hε0 hε1 R) :
    R ≤ 1 := by
  rcases hR with ⟨_, hach⟩
  obtain ⟨n, sim, _, hrate, herr⟩ := hach
    (fun n₀ ↦ Fin ((n₀ + 1) / 2) → Bool) (fun n₀ ↦ Fin (n₀ / 2) → Bool) coordProtocol
  have hev_err : ∀ᶠ n₀ : ℕ in atTop,
      simFailureProb ε hε0 hε1 (coordProtocol n₀) (sim n₀) < (1 / 2 : ℝ) :=
    (tendsto_order.mp herr).2 (1 / 2 : ℝ) (by norm_num)
  have hev_le : ∀ᶠ n₀ : ℕ in atTop, (n₀ : ℝ) / (n n₀ : ℝ) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hev_err] with n₀ hn₀ herr_lt
    have hge : n₀ ≤ n n₀ := by
      by_contra hlt
      push Not at hlt
      have hhalf := simFailureProb_ge_half_of_lt hε0 hε1 hn₀ hlt (sim n₀)
      linarith
    have hpos : (0 : ℝ) < (n n₀ : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans hn₀ hge)
    rw [div_le_one hpos]
    exact_mod_cast hge
  exact le_of_tendsto hrate hev_le

/-- The set of achievable interactive coding rates over $\mathrm{BEC}(\varepsilon)$ is bounded
above by `1`. -/
theorem bddAbove_isAchievableInteractiveRate (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    BddAbove {R : ℝ | IsAchievableInteractiveRate ε hε0 hε1 R} :=
  ⟨1, fun _ hR ↦ isAchievableInteractiveRate_le_one hε0 hε1 hR⟩

/-- Interactive capacity $C_{\mathrm{int}}(\varepsilon)$ of $\mathrm{BEC}(\varepsilon)$, defined as
the supremum of all achievable interactive coding rates. -/
def interactiveCapacity (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ℝ :=
  sSup {R : ℝ | IsAchievableInteractiveRate ε hε0 hε1 R}

/-- Definitional equality unfolding `interactiveCapacity`. -/
lemma interactiveCapacity_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    interactiveCapacity ε hε0 hε1 = sSup {R : ℝ | IsAchievableInteractiveRate ε hε0 hε1 R} := by
  unfold interactiveCapacity; rfl

/-- `interactiveCapacity ε hε0 hε1` is always nonnegative. -/
theorem interactiveCapacity_nonneg (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ interactiveCapacity ε hε0 hε1 :=
  Real.sSup_nonneg (fun _ hR ↦ hR.1)

/-- Any achievable interactive coding rate $R$ satisfies $R \le C_{\mathrm{int}}(\varepsilon)$. -/
theorem le_interactiveCapacity {ε R : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : IsAchievableInteractiveRate ε hε0 hε1 R) :
    R ≤ interactiveCapacity ε hε0 hε1 :=
  le_csSup (bddAbove_isAchievableInteractiveRate ε hε0 hε1) hR

/-- Shannon capacity $C_{\mathrm{Sh}}(\varepsilon)$ of $\mathrm{BEC}(\varepsilon)$. -/
def shannonCapacityBEC (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ℝ :=
  InformationTheory.infoCapacity (InformationTheory.binaryErasureChannel ε hε0 hε1)

/-- Definitional equality unfolding `shannonCapacityBEC`. -/
lemma shannonCapacityBEC_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    shannonCapacityBEC ε hε0 hε1 =
      InformationTheory.infoCapacity (InformationTheory.binaryErasureChannel ε hε0 hε1) := by
  unfold shannonCapacityBEC; rfl

/-- Closed-form Shannon capacity $C_{\mathrm{Sh}}(\varepsilon) = 1 - \varepsilon$ of
$\mathrm{BEC}(\varepsilon)$. -/
@[simp] theorem shannonCapacityBEC_eq (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    shannonCapacityBEC ε hε0 hε1 = 1 - ε :=
  InformationTheory.infoCapacity_binaryErasureChannel ε hε0 hε1

end InteractiveCapacityDefs

end Papers.arxiv_2401_15355
