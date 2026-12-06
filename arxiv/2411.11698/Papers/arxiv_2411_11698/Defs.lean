module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan He, Charalambos D. Charalambous,
   Photios A. Stavrou, "A New Finite-Horizon Dynamic Programming Analysis of Nonanticipative
   Rate-Distortion Function for Markov Sources", arXiv:2411.11698 (v1),
   https://arxiv.org/abs/2411.11698. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Finite-Horizon Markov Sources, Directed Information, and Nonanticipative Rate-Distortion

Core definitions for discrete-time finite-horizon Markov sources, zero-delay variable-rate source
coding systems, causal (nonanticipative) and Markov-in-reproduction test channels, directed
information, stagewise conditional mutual information, the nonanticipative rate-distortion
function (NRDF), and belief-conditioned stagewise functionals.

## Main declarations

- `Papers.arxiv_2411_11698.PrefixTuple`: finite-horizon trajectory prefixes $x^k$ and $y^k$.
- `Papers.arxiv_2411_11698.MarkovSource`, `Papers.arxiv_2411_11698.MarkovSource.prefixPMF`,
  `Papers.arxiv_2411_11698.MarkovSource.marginalPMF`: inhomogeneous discrete Markov source
  $\{P_t(x_t \mid x_{t-1}) : t \in \mathbb{N}_0^n\}$ and its induced trajectory and marginal laws.
- `Papers.arxiv_2411_11698.ZeroDelayVariableRateCode`,
  `Papers.arxiv_2411_11698.operationalRDF`: zero-delay variable-rate encoder-decoder
  systems, induced prefix/stage laws, prefix-free codeword length bounds, and operational
  zero-delay rate-distortion function (`\eqref{RDF-operational}`).
- `Papers.arxiv_2411_11698.CausalChannelSeq`, `Papers.arxiv_2411_11698.MarkovYChannelSeq`,
  `Papers.arxiv_2411_11698.MarkovYChannelSeq.toCausal`: causal test channels
  $\{P_t(y_t \mid y^{t-1}, x_t)\}$ and first-order reproduction-Markov test channels
  $\{P_t(y_t \mid y_{t-1}, x_t)\}$.
- `Papers.arxiv_2411_11698.jointPrefixPMF`, `Papers.arxiv_2411_11698.stagePairPMF`,
  `Papers.arxiv_2411_11698.stageDistortion`, `Papers.arxiv_2411_11698.causalDistortionSet`,
  `Papers.arxiv_2411_11698.markovYDistortionSet`,
  `Papers.arxiv_2411_11698.condMutualInfoHistory`,
  `Papers.arxiv_2411_11698.condMutualInfoThreeLetter`, `Papers.arxiv_2411_11698.directedInfo`,
  `Papers.arxiv_2411_11698.threeLetterDirectedInfo`, `Papers.arxiv_2411_11698.nrdf`:
  joint trajectory laws, fidelity constraint sets, directed information, and NRDF.
- `Papers.arxiv_2411_11698.stageMutualInfoNats`,
  `Papers.arxiv_2411_11698.beliefPredictedInput`,
  `Papers.arxiv_2411_11698.beliefCondMutualInfo`,
  `Papers.arxiv_2411_11698.beliefCondDistortion`: belief-state predicted source law and
  stagewise rate and distortion functionals.
- `Papers.arxiv_2411_11698.BeliefGrid`, `Papers.arxiv_2411_11698.BackwardStageResult`,
  `Papers.arxiv_2411_11698.ForwardDPResult`: quantized belief-grid container and DP algorithm
  result structures.

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{section:problem-statement}`, `\eqref{RDF-operational}`:
  `PrefixTuple`, `MarkovSource`, `ZeroDelayVariableRateCode`, `operationalRDF`.
- `\eqref{NRDF}`, `\eqref{initial_distortion_constraint_set}`, `\eqref{DI-func-dependence}`,
  `\label{remark:1}`: `CausalChannelSeq`, `jointPrefixPMF`, `stagePairPMF`, `stageDistortion`,
  `causalDistortionSet`, `condMutualInfoHistory`, `directedInfo`, `nrdf`.
- `\label{section:main-results}`, `\eqref{DistortionSet-new}`, `\eqref{CondMI-3-letter}`,
  `\eqref{CondMI-stagewise}`, `\label{algo:DP-forward}`:
  `MarkovYChannelSeq`, `MarkovYChannelSeq.toCausal`, `markovYDistortionSet`,
  `condMutualInfoThreeLetter`, `threeLetterDirectedInfo`, `stageMutualInfoNats`,
  `beliefPredictedInput`, `beliefCondMutualInfo`, `beliefCondDistortion`, `BeliefGrid`,
  `BackwardStageResult`, `ForwardDPResult`.

## Formalization notes

None in this module; see `Papers/arxiv_2411_11698/README.md` (`## Formalization Notes`) for the
refutation of `\eqref{NRDF-simplified}`–`\eqref{CondMI-3-letter}` in
`\label{lemma:information-structure}` (formalized in `InformationStructureDisproof.lean`) and the
sign-reversal fix in Algorithm 1 / Theorem 4 (formalized in `StoppingCriterion.lean`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

private lemma pmf_fintype_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 := by
  have h := p.tsum_coe
  rwa [tsum_fintype] at h

/-! ### 1. Finite-Horizon Prefix Tuples and Markov Sources -/

section PrefixAndSource

/-- Clamped stage index $\min(k, n) \in \mathrm{Fin}(n + 1)$. -/
def stageFin (n k : ℕ) : Fin (n + 1) :=
  ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

@[simp] lemma stageFin_zero (n : ℕ) : stageFin n 0 = 0 := rfl

lemma stageFin_of_le {n k : ℕ} (hk : k ≤ n) : stageFin n k = ⟨k, Nat.lt_succ_of_le hk⟩ := by
  ext; exact Nat.min_eq_left hk

lemma stageFin_val_of_lt {n : ℕ} (t : Fin (n + 1)) : stageFin n t.1 = t := by
  ext; exact Nat.min_eq_left (Nat.le_of_lt_succ t.2)

lemma stageFin_castSucc {n : ℕ} (t : Fin n) : stageFin n t.1 = t.castSucc :=
  stageFin_val_of_lt t.castSucc

lemma stageFin_succ {n : ℕ} (t : Fin n) : stageFin n (t.1 + 1) = t.succ :=
  stageFin_val_of_lt t.succ

/-- Finite-horizon trajectory prefix tuple $(a_0, a_1, \ldots, a_k)$ indexed by $k : \mathbb{N}$. -/
def PrefixTuple {n : ℕ} (A : Fin (n + 1) → Type*) : ℕ → Type _
  | 0 => A 0
  | k + 1 => PrefixTuple A k × A (stageFin n (k + 1))

/-- Appends one coordinate $a_{k+1}$ to a prefix tuple $(a_0, \ldots, a_k)$. -/
def PrefixTuple.cons {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ}
    (p : PrefixTuple A k) (a : A (stageFin n (k + 1))) : PrefixTuple A (k + 1) :=
  (p, a)

/-- Terminal coordinate $a_{\min(k, n)}$ of a prefix tuple $(a_0, \ldots, a_k)$. -/
def PrefixTuple.last {n : ℕ} {A : Fin (n + 1) → Type*} :
    {k : ℕ} → PrefixTuple A k → A (stageFin n k)
  | 0, a => a
  | _ + 1, p => p.2

/-- Immediate prefix $(a_0, \ldots, a_k)$ of a prefix tuple $(a_0, \ldots, a_{k+1})$. -/
def PrefixTuple.init {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ}
    (p : PrefixTuple A (k + 1)) : PrefixTuple A k :=
  p.1

@[simp] lemma PrefixTuple.last_zero {n : ℕ} {A : Fin (n + 1) → Type*}
    (a : PrefixTuple A 0) : PrefixTuple.last a = a := rfl

@[simp] lemma PrefixTuple.last_succ {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ}
    (p : PrefixTuple A (k + 1)) : PrefixTuple.last p = p.2 := rfl

@[simp] lemma PrefixTuple.init_succ {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ}
    (p : PrefixTuple A (k + 1)) : PrefixTuple.init p = p.1 := rfl

lemma PrefixTuple.last_cons {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ}
    (p : PrefixTuple A k) (a : A (stageFin n (k + 1))) :
    (PrefixTuple.cons p a).last = a := rfl

lemma PrefixTuple.init_cons {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ}
    (p : PrefixTuple A k) (a : A (stageFin n (k + 1))) :
    (PrefixTuple.cons p a).init = p := rfl

lemma PrefixTuple.cons_inj {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ}
    {p₁ p₂ : PrefixTuple A k} {a₁ a₂ : A (stageFin n (k + 1))}
    (h : PrefixTuple.cons p₁ a₁ = PrefixTuple.cons p₂ a₂) : p₁ = p₂ ∧ a₁ = a₂ :=
  Prod.mk.inj h

instance instFintypePrefixTuple {n : ℕ} (A : Fin (n + 1) → Type*) [∀ t, Fintype (A t)] :
    ∀ k : ℕ, Fintype (PrefixTuple A k)
  | 0 => inferInstanceAs (Fintype (A 0))
  | k + 1 =>
    let _ := instFintypePrefixTuple A k
    inferInstanceAs (Fintype (PrefixTuple A k × A (stageFin n (k + 1))))

instance instNonemptyPrefixTuple {n : ℕ} (A : Fin (n + 1) → Type*) [∀ t, Nonempty (A t)] :
    ∀ k : ℕ, Nonempty (PrefixTuple A k)
  | 0 => inferInstanceAs (Nonempty (A 0))
  | k + 1 =>
    let _ := instNonemptyPrefixTuple A k
    inferInstanceAs (Nonempty (PrefixTuple A k × A (stageFin n (k + 1))))

/-- Discrete-time finite-horizon Markov source $\{P_t(x_t \mid x_{t-1}) : t \in \mathbb{N}_0^n\}$
with initial distribution `init` at $t = 0$ and transition kernels `step t` from $t$ to $t + 1$. -/
structure MarkovSource (n : ℕ) (X : Fin (n + 1) → Type*) where
  /-- Initial source distribution $P_0(x_0)$ at $t = 0$. -/
  init : PMF (X 0)
  /-- Markov transition kernel $P_{t+1}(x_{t+1} \mid x_t)$ at stage $t \in \{0, \ldots, n - 1\}$. -/
  step : (t : Fin n) → DiscreteChannel (X t.castSucc) (X t.succ)

/-- Clamped transition kernel at step $k \in \mathbb{N}$ of a Markov source. -/
def MarkovSource.stepAt {n : ℕ} {X : Fin (n + 1) → Type*} [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) (k : ℕ) :
    DiscreteChannel (X (stageFin n k)) (X (stageFin n (k + 1))) :=
  if hk : k < n then
    (stageFin_castSucc ⟨k, hk⟩).symm ▸ (stageFin_succ ⟨k, hk⟩).symm ▸ src.step ⟨k, hk⟩
  else
    fun _ ↦ PMF.pure (Classical.arbitrary _)

/-- Joint source probability mass function $P(x^k)$ on trajectory prefixes up to stage $k$. -/
def MarkovSource.prefixPMF {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] (src : MarkovSource n X) :
    (k : ℕ) → PMF (PrefixTuple X k)
  | 0 => src.init
  | k + 1 =>
    channelJointPMF (src.prefixPMF k) (fun xPrev ↦ src.stepAt k xPrev.last)

/-- Marginal source distribution $P_t(x_t)$ at stage $t \in \mathrm{Fin}(n + 1)$. -/
def MarkovSource.marginalPMF {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] (src : MarkovSource n X)
    (t : Fin (n + 1)) : PMF (X t) :=
  (stageFin_val_of_lt t) ▸ (src.prefixPMF t.1).map PrefixTuple.last

@[simp] lemma MarkovSource.prefixPMF_zero {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] (src : MarkovSource n X) :
    src.prefixPMF 0 = src.init := rfl

@[simp] lemma MarkovSource.marginalPMF_zero {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] (src : MarkovSource n X) :
    src.marginalPMF 0 = src.init := by
  dsimp only [MarkovSource.marginalPMF, MarkovSource.prefixPMF, PrefixTuple.last]
  exact PMF.map_id src.init

end PrefixAndSource

/-! ### 2. Nonanticipative Causal Test Channels and Markov-in-$Y$ Test Channels -/

section TestChannels

/-- Nonanticipative (causal) test-channel sequence
$\{P_t(y_t \mid y^{t-1}, x_t) : t \in \mathbb{N}_0^n\}$ with no prior history at $t = 0$. -/
structure CausalChannelSeq (n : ℕ) (X Y : Fin (n + 1) → Type*) where
  /-- Initial test channel $P_0(y_0 \mid x_0)$ at $t = 0$. -/
  init : DiscreteChannel (X 0) (Y 0)
  /-- Causal test channel $P_{t+1}(y_{t+1} \mid y^t, x_{t+1})$ for $t \in \{0, \ldots, n - 1\}$. -/
  step : (t : Fin n) → PrefixTuple Y t.1 → DiscreteChannel (X t.succ) (Y t.succ)

/-- First-order reproduction-Markov test-channel sequence
$\{P_t(y_t \mid y_{t-1}, x_t) : t \in \mathbb{N}_0^n\}$ depending only on the immediately preceding
reproduction symbol $y_{t-1}$ for $t \ge 1$. -/
structure MarkovYChannelSeq (n : ℕ) (X Y : Fin (n + 1) → Type*) where
  /-- Initial test channel $P_0(y_0 \mid x_0)$ at $t = 0$. -/
  init : DiscreteChannel (X 0) (Y 0)
  /-- Stagewise test channel $P_{t+1}(y_{t+1} \mid y_t, x_{t+1})$ depending only on $y_t$. -/
  step : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)

/-- Canonical embedding of a reproduction-Markov test channel into `CausalChannelSeq`. -/
def MarkovYChannelSeq.toCausal {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (M : MarkovYChannelSeq n X Y) : CausalChannelSeq n X Y where
  init := M.init
  step t yPrev := M.step t ((stageFin_castSucc t) ▸ yPrev.last)

@[simp] lemma MarkovYChannelSeq.toCausal_init {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (M : MarkovYChannelSeq n X Y) : M.toCausal.init = M.init := rfl

@[simp] lemma MarkovYChannelSeq.toCausal_step {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (M : MarkovYChannelSeq n X Y) (t : Fin n) (yPrev : PrefixTuple Y t.1) :
    M.toCausal.step t yPrev = M.step t ((stageFin_castSucc t) ▸ yPrev.last) := rfl

/-- Clamped causal transition kernel at step $k \in \mathbb{N}$. -/
def CausalChannelSeq.stepAt {n : ℕ} {X Y : Fin (n + 1) → Type*} [∀ t, Nonempty (Y t)]
    (Q : CausalChannelSeq n X Y) (k : ℕ) (yPrev : PrefixTuple Y k) :
    DiscreteChannel (X (stageFin n (k + 1))) (Y (stageFin n (k + 1))) :=
  if hk : k < n then
    (stageFin_succ ⟨k, hk⟩).symm ▸ Q.step ⟨k, hk⟩ yPrev
  else
    fun _ ↦ PMF.pure (Classical.arbitrary _)

/-- One-step joint transition kernel advancing $(x^k, y^k)$ to $(x_{k+1}, y_{k+1})$. -/
def causalTransitionStep {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (k : ℕ)
    (xyPrev : PrefixTuple X k × PrefixTuple Y k) :
    PMF (X (stageFin n (k + 1)) × Y (stageFin n (k + 1))) :=
  channelJointPMF (src.stepAt k xyPrev.1.last) (Q.stepAt k xyPrev.2)

/-- Joint trajectory prefix PMF $P(x^k, y^k)$ induced by `src` and causal channel `Q`. -/
def jointPrefixPMF {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    (k : ℕ) → PMF (PrefixTuple X k × PrefixTuple Y k)
  | 0 => channelJointPMF src.init Q.init
  | k + 1 =>
    (jointPrefixPMF src Q k).bind fun xyPrev ↦
      (causalTransitionStep src Q k xyPrev).map fun xyNext ↦
        (PrefixTuple.cons xyPrev.1 xyNext.1, PrefixTuple.cons xyPrev.2 xyNext.2)

@[simp] lemma jointPrefixPMF_zero {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    jointPrefixPMF src Q 0 = channelJointPMF src.init Q.init := rfl

lemma jointPrefixPMF_succ_apply {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (k : ℕ)
    (xPrev : PrefixTuple X k) (xNext : X (stageFin n (k + 1)))
    (yPrev : PrefixTuple Y k) (yNext : Y (stageFin n (k + 1))) :
    jointPrefixPMF src Q (k + 1)
        (PrefixTuple.cons xPrev xNext, PrefixTuple.cons yPrev yNext) =
      jointPrefixPMF src Q k (xPrev, yPrev) *
        (src.stepAt k xPrev.last xNext * Q.stepAt k yPrev xNext yNext) := by
  classical
  rw [jointPrefixPMF, PMF.bind_apply, tsum_eq_single (xPrev, yPrev)]
  · rw [PMF.map_apply]
    dsimp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    rw [tsum_eq_single (xNext, yNext)]
    · simp [causalTransitionStep, channelJointPMF_apply]
    · intro a ha
      split_ifs with h
      · exfalso; apply ha
        exact Prod.ext (PrefixTuple.cons_inj (Prod.mk.inj h).1).2.symm
          (PrefixTuple.cons_inj (Prod.mk.inj h).2).2.symm
      · rfl
  · intro p hp
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro q
    split_ifs with h
    · exfalso; apply hp
      exact Prod.ext (PrefixTuple.cons_inj (Prod.mk.inj h).1).1.symm
        (PrefixTuple.cons_inj (Prod.mk.inj h).2).1.symm
    · rfl

/-- Joint marginal distribution $P_{X_t, Y_t}$ of $(X_t, Y_t)$ at stage $t \in \mathrm{Fin}(n + 1)$.
-/
def stagePairPMF {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin (n + 1)) :
    PMF (X t × Y t) :=
  (jointPrefixPMF src Q t.1).map fun p ↦
    ((stageFin_val_of_lt t) ▸ p.1.last, (stageFin_val_of_lt t) ▸ p.2.last)

@[simp] lemma stagePairPMF_zero {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    stagePairPMF src Q 0 = channelJointPMF src.init Q.init := by
  dsimp only [stagePairPMF, jointPrefixPMF, PrefixTuple.last]
  exact PMF.map_id (channelJointPMF src.init Q.init)

/-- Single-letter distortion function family
$\rho_t : \mathcal{X}_t \times \mathcal{Y}_t \to \mathbb{R}$. -/
abbrev DistortionFamily (n : ℕ) (X Y : Fin (n + 1) → Type*) : Type _ :=
  (t : Fin (n + 1)) → X t → Y t → ℝ

/-- Expected single-letter distortion $\mathbb{E}\{\rho_t(X_t, Y_t)\}$ at stage $t$. -/
def stageDistortion {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (ρ : DistortionFamily n X Y) (t : Fin (n + 1)) : ℝ :=
  ∑ p : X t × Y t, (stagePairPMF src Q t p).toReal * ρ t p.1 p.2

/-- Nonanticipative feasibility set $\mathcal{Q}_{[0,n]}(D_0, \ldots, D_n)$ of causal test
channels satisfying $\mathbb{E}\{\rho_t(X_t, Y_t)\} \le D_t$ for all $t \in \mathbb{N}_0^n$. -/
def causalDistortionSet {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    Set (CausalChannelSeq n X Y) :=
  { Q | ∀ t : Fin (n + 1), stageDistortion src Q ρ t ≤ D t }

/-- Reproduction-Markov feasibility set $\tilde{\mathcal{Q}}_{[0,n]}(D_0, \ldots, D_n)$ of
test channels $\{P_t(y_t \mid y_{t-1}, x_t)\}$ satisfying $\mathbb{E}\{\rho_t(X_t, Y_t)\} \le D_t$
for all $t \in \mathbb{N}_0^n$. -/
def markovYDistortionSet {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    Set (MarkovYChannelSeq n X Y) :=
  { M | ∀ t : Fin (n + 1), stageDistortion src M.toCausal ρ t ≤ D t }

end TestChannels

/-! ### 3. Directed Information, NRDF, and Zero-Delay Variable-Rate Coding -/

section StageMutualInfo

/-- Stagewise natural-logarithm mutual information
$I(p, W) = \log 2 \cdot I_{\mathrm{bits}}(p, W) = \sum_{x, y} p(x) W(y \mid x)
\log(W(y \mid x) / (p W)(y))$. -/
def stageMutualInfoNats {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : DiscreteChannel α β) : ℝ :=
  Real.log 2 * channelMutualInfo p W

lemma stageMutualInfoNats_def {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : DiscreteChannel α β) :
    stageMutualInfoNats p W = Real.log 2 * channelMutualInfo p W := rfl

lemma stageMutualInfoNats_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : DiscreteChannel α β) :
    0 ≤ stageMutualInfoNats p W :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (channelMutualInfo_nonneg p W)

lemma stageMutualInfoNats_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : DiscreteChannel α β) :
    stageMutualInfoNats p W =
      ∑ x : α, ∑ y : β, (p x).toReal * (W x y).toReal *
        Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [stageMutualInfoNats_def, channelMutualInfo_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Real.logb]
  field_simp

end StageMutualInfo

section DirectedInfoAndNRDF

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}

/-- Conditional distribution $P(x_t \mid y^{t-1})$ for $t = k + 1$ given reproduction prefix
$y^k$, falling back to uniform distribution on $\mathcal{X}_{k+1}$ on null prefixes. -/
def historyCondInputPMF [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) (yPrev : PrefixTuple Y t.1) : PMF (X t.succ) := by
  classical
  let pXY := jointPrefixPMF src Q t.1
  let py : ℝ≥0∞ := ∑ xPrev : PrefixTuple X t.1, pXY (xPrev, yPrev)
  exact if hpy : py = 0 then
    PMF.uniformFintype (X t.succ)
  else
    let pxPrev : PMF (PrefixTuple X t.1) :=
      PMF.ofFintype (fun xPrev ↦ pXY (xPrev, yPrev) / py) (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [← div_eq_mul_inv, ENNReal.div_self hpy (by
          refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
          calc py = ∑ z : PrefixTuple X t.1 × PrefixTuple Y t.1,
                if z.2 = yPrev then pXY z else 0 := by
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
                  rw [Finset.sum_eq_single yPrev]
                  · simp
                  · intro y _ hy; simp [hy]
                  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            _ ≤ ∑ z : PrefixTuple X t.1 × PrefixTuple Y t.1, pXY z :=
                  Finset.sum_le_sum fun z _ ↦ by split_ifs <;> simp
            _ = 1 := pmf_fintype_sum_eq_one pXY)])
    channelOutputPMF pxPrev (fun xPrev ↦ src.step t ((stageFin_castSucc t) ▸ xPrev.last))

/-- Marginal probability $P(Y^{t-1} = y^{t-1})$ at stage $t = k + 1$. -/
def historyYPrefixPMF [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) : PMF (PrefixTuple Y t.1) :=
  (jointPrefixPMF src Q t.1).map Prod.snd

/-- Stagewise conditional mutual information $I(X_t; Y_t \mid Y^{t-1})$ in nats, equal to
$I(X_0; Y_0)$ at $t = 0$ and $\sum_{y^{t-1}} P(y^{t-1}) I(X_t; Y_t \mid Y^{t-1} = y^{t-1})$ for
$t \ge 1$. -/
def condMutualInfoHistory [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) : Fin (n + 1) → ℝ :=
  Fin.cases
    (stageMutualInfoNats src.init Q.init)
    (fun t ↦ ∑ yPrev : PrefixTuple Y t.1,
      (historyYPrefixPMF src Q t yPrev).toReal *
        stageMutualInfoNats (historyCondInputPMF src Q t yPrev) (Q.step t yPrev))

@[simp] lemma condMutualInfoHistory_zero [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    condMutualInfoHistory src Q 0 = stageMutualInfoNats src.init Q.init := rfl

lemma condMutualInfoHistory_nonneg [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin (n + 1)) : 0 ≤ condMutualInfoHistory src Q t := by
  refine Fin.cases ?_ ?_ t
  · exact stageMutualInfoNats_nonneg src.init Q.init
  · intro k
    exact Finset.sum_nonneg fun yPrev _ ↦
      mul_nonneg ENNReal.toReal_nonneg (stageMutualInfoNats_nonneg _ _)

/-- Directed information $I(X^n \to Y^n) = \sum_{t=0}^n I(X_t; Y_t \mid Y^{t-1})$. -/
def directedInfo [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) : ℝ :=
  ∑ t : Fin (n + 1), condMutualInfoHistory src Q t

lemma directedInfo_nonneg [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    0 ≤ directedInfo src Q :=
  Finset.sum_nonneg fun t _ ↦ condMutualInfoHistory_nonneg src Q t

/-- Three-letter conditional distribution $P(x_t, y_t \mid y_{t-1})$ at stage $t = k + 1$
induced by `src` and `Q`, falling back to uniform on null $y_{t-1}$. -/
def threeLetterCondPairPMF [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) (yLast : Y t.castSucc) : PMF (X t.succ × Y t.succ) := by
  classical
  let pXY := jointPrefixPMF src Q (t.1 + 1)
  let py : ℝ≥0∞ := ∑ z : PrefixTuple X (t.1 + 1) × PrefixTuple Y (t.1 + 1),
    if (stageFin_castSucc t) ▸ z.2.init.last = yLast then pXY z else 0
  exact if hpy : py = 0 then
    PMF.uniformFintype (X t.succ × Y t.succ)
  else
    PMF.ofFintype (fun xy : X t.succ × Y t.succ ↦
      (∑ z : PrefixTuple X (t.1 + 1) × PrefixTuple Y (t.1 + 1),
        if (stageFin_castSucc t) ▸ z.2.init.last = yLast ∧
            (stageFin_succ t) ▸ z.1.last = xy.1 ∧
            (stageFin_succ t) ▸ z.2.last = xy.2 then pXY z else 0) / py)
      (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [Finset.sum_comm, ← div_eq_mul_inv]
        have hsum : (∑ z : PrefixTuple X (t.1 + 1) × PrefixTuple Y (t.1 + 1),
            ∑ i : X t.succ × Y t.succ,
              if (stageFin_castSucc t) ▸ z.2.init.last = yLast ∧
                  (stageFin_succ t) ▸ z.1.last = i.1 ∧
                  (stageFin_succ t) ▸ z.2.last = i.2 then pXY z else 0) = py := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          dsimp only [PrefixTuple.init, PrefixTuple.last]
          by_cases hy : (stageFin_castSucc t) ▸ z.2.1.last = yLast
          · rw [Finset.sum_eq_single
              ((stageFin_succ t) ▸ z.1.2, (stageFin_succ t) ▸ z.2.2)]
            · simp only [and_true]; rfl
            · intro xy _ hxy
              have hne : ¬((stageFin_castSucc t) ▸ z.2.1.last = yLast ∧
                  (stageFin_succ t) ▸ z.1.2 = xy.1 ∧
                  (stageFin_succ t) ▸ z.2.2 = xy.2) := by
                rintro ⟨_, h1, h2⟩; exact hxy (Prod.ext h1.symm h2.symm)
              exact ite_eq_right fun h ↦ False.elim (hne h)
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · dsimp only [PrefixTuple.last] at hy
            simp [hy]
        rw [hsum, ENNReal.div_self hpy]
        refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
        calc py ≤ ∑ z, pXY z := Finset.sum_le_sum fun z _ ↦ by split_ifs <;> simp
          _ = 1 := pmf_fintype_sum_eq_one pXY)

/-- Marginal distribution of $Y_t$ at stage $t \in \mathrm{Fin}(n + 1)$. -/
def stageYMarginalPMF [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin (n + 1)) : PMF (Y t) :=
  (stagePairPMF src Q t).map Prod.snd

/-- Three-letter stagewise conditional mutual information $I(X_t; Y_t \mid Y_{t-1})$ in nats,
equal to $I(X_0; Y_0)$ at $t = 0$ and $\sum_{y_{t-1}} P(y_{t-1}) I(X_t; Y_t \mid Y_{t-1} = y_{t-1})$
for $t \ge 1$. -/
def condMutualInfoThreeLetter [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) : Fin (n + 1) → ℝ :=
  Fin.cases
    (stageMutualInfoNats src.init Q.init)
    (fun t ↦ ∑ yLast : Y t.castSucc,
      (stageYMarginalPMF src Q t.castSucc yLast).toReal *
        let _ : MeasurableSpace (X t.succ) := ⊤
        let _ : MeasurableSpace (Y t.succ) := ⊤
        (mutualInfo (threeLetterCondPairPMF src Q t yLast).toMeasure).toReal)

/-- Three-letter directed information sum $\sum_{t=0}^n I(X_t; Y_t \mid Y_{t-1})$. -/
def threeLetterDirectedInfo [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) : ℝ :=
  ∑ t : Fin (n + 1), condMutualInfoThreeLetter src Q t

/-- Nonanticipative rate-distortion function (NRDF)
$R_{[0,n]}^{na}(D_0, \ldots, D_n) = \frac{1}{n + 1} \inf_{\mathcal{Q}_{[0,n]}(D)} I(X^n \to Y^n)$.
-/
def nrdf [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * sInf ((fun Q ↦ directedInfo src Q) '' causalDistortionSet src ρ D)

lemma nrdf_def [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    nrdf src ρ D =
      (1 / ((n : ℝ) + 1)) *
        sInf ((fun Q ↦ directedInfo src Q) '' causalDistortionSet src ρ D) := rfl

/-- Zero-delay variable-rate coding system $(f_t, g_t)_{t=0}^n$ with finite codeword alphabets
$\mathcal{M}_t$, binary variable-rate codewords $\ell_t : \mathcal{M}_t \to \{0, 1\}^*$, and
prefix-free stage codebooks (`\label{fig:l-sc}`, `\eqref{RDF-operational}`). -/
structure ZeroDelayVariableRateCode (n : ℕ) (X Y : Fin (n + 1) → Type*) where
  /-- Codeword index alphabet $\mathcal{M}_t$ at stage $t$. -/
  Msg : Fin (n + 1) → Type
  /-- Finiteness of each message alphabet $\mathcal{M}_t$. -/
  msgFintype : ∀ t : Fin (n + 1), Fintype (Msg t)
  /-- Nonemptiness of each message alphabet $\mathcal{M}_t$. -/
  msgNonempty : ∀ t : Fin (n + 1), Nonempty (Msg t)
  /-- Binary variable-rate codeword assignment $\ell_t : \mathcal{M}_t \to \{0, 1\}^*$. -/
  codeword : (t : Fin (n + 1)) → Msg t → List Bool
  /-- Prefix-free property of the variable-rate codebook at every stage $t$. -/
  prefixFree : ∀ t : Fin (n + 1), IsPrefixFreeCode (codeword t)
  /-- Zero-delay stochastic encoder $f_0 : \mathcal{X}_0 \to \mathrm{PMF}(\mathcal{M}_0)$. -/
  encInit : DiscreteChannel (X 0) (Msg 0)
  /-- Zero-delay stochastic encoder
  $f_{t+1} : \mathcal{M}^t \times \mathcal{X}^{t+1} \to \mathrm{PMF}(\mathcal{M}_{t+1})$. -/
  encStep : (t : Fin n) →
    PrefixTuple Msg t.1 × PrefixTuple X (t.1 + 1) → PMF (Msg t.succ)
  /-- Zero-delay decoder $g_0 : \mathcal{M}_0 \to \mathrm{PMF}(\mathcal{Y}_0)$. -/
  decInit : DiscreteChannel (Msg 0) (Y 0)
  /-- Zero-delay decoder $g_{t+1} : \mathcal{M}^{t+1} \to \mathrm{PMF}(\mathcal{Y}_{t+1})$. -/
  decStep : (t : Fin n) → PrefixTuple Msg (t.1 + 1) → PMF (Y t.succ)

/-- Expected variable-rate codeword length $R_t = \mathbb{E}[\lvert \ell_t(M_t) \rvert]$ given
stage message distribution $p_t : \mathrm{PMF}(\mathcal{M}_t)$. -/
def ZeroDelayVariableRateCode.stageExpectedRate (C : ZeroDelayVariableRateCode n X Y)
    (t : Fin (n + 1)) (pMsg : PMF (C.Msg t)) : ℝ :=
  let _ := C.msgFintype t
  expectedCodeLength pMsg (fun m ↦ (C.codeword t m).length)

lemma ZeroDelayVariableRateCode.stageExpectedRate_def (C : ZeroDelayVariableRateCode n X Y)
    (t : Fin (n + 1)) (pMsg : PMF (C.Msg t)) :
    let _ := C.msgFintype t
    C.stageExpectedRate t pMsg = expectedCodeLength pMsg (fun m ↦ (C.codeword t m).length) :=
  rfl

/-- Base-$2$ Shannon entropy of the stage message distribution lower-bounds the expected
variable-rate codeword length $R_t = \mathbb{E}[l_t]$ for every prefix-free zero-delay code. -/
theorem ZeroDelayVariableRateCode.entropy_le_stageExpectedRate
    (C : ZeroDelayVariableRateCode n X Y) (t : Fin (n + 1)) (pMsg : PMF (C.Msg t)) :
    let _ := C.msgFintype t
    pmfEntropyBase 2 pMsg ≤ C.stageExpectedRate t pMsg := by
  let _ := C.msgFintype t
  exact (C.prefixFree t).pmfEntropyBase_le_expectedCodeLength (by simp) pMsg

/-- Clamped zero-delay stochastic encoder at step $k \in \mathbb{N}$. -/
def ZeroDelayVariableRateCode.encStepAt (C : ZeroDelayVariableRateCode n X Y) (k : ℕ)
    (mx : PrefixTuple C.Msg k × PrefixTuple X (k + 1)) :
    PMF (C.Msg (stageFin n (k + 1))) :=
  if hk : k < n then
    (stageFin_succ ⟨k, hk⟩).symm ▸ C.encStep ⟨k, hk⟩ mx
  else
    let _ := C.msgNonempty (stageFin n (k + 1))
    PMF.pure (Classical.arbitrary _)

/-- Clamped zero-delay stochastic decoder at step $k \in \mathbb{N}$. -/
def ZeroDelayVariableRateCode.decStepAt [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (k : ℕ)
    (mNext : PrefixTuple C.Msg (k + 1)) :
    PMF (Y (stageFin n (k + 1))) :=
  if hk : k < n then
    (stageFin_succ ⟨k, hk⟩).symm ▸ C.decStep ⟨k, hk⟩ mNext
  else
    PMF.pure (Classical.arbitrary _)

lemma ZeroDelayVariableRateCode.encStepAt_of_lt (C : ZeroDelayVariableRateCode n X Y)
    {k : ℕ} (hk : k < n) (mx : PrefixTuple C.Msg k × PrefixTuple X (k + 1)) :
    C.encStepAt k mx =
      (stageFin_succ ⟨k, hk⟩).symm ▸ C.encStep ⟨k, hk⟩ mx := by
  dsimp only [ZeroDelayVariableRateCode.encStepAt]
  exact dite_eq_left hk

lemma ZeroDelayVariableRateCode.decStepAt_of_lt [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) {k : ℕ} (hk : k < n)
    (mNext : PrefixTuple C.Msg (k + 1)) :
    C.decStepAt k mNext =
      (stageFin_succ ⟨k, hk⟩).symm ▸ C.decStep ⟨k, hk⟩ mNext := by
  dsimp only [ZeroDelayVariableRateCode.decStepAt]
  exact dite_eq_left hk

/-- Joint prefix PMF $P(x^k, m^k, y^k)$ induced by Markov source `src` and zero-delay
variable-rate code `C` (`\label{section:problem-statement}`, `\eqref{RDF-operational}`). -/
def ZeroDelayVariableRateCode.jointPrefixPMF [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X) :
    (k : ℕ) → PMF (PrefixTuple X k × PrefixTuple C.Msg k × PrefixTuple Y k)
  | 0 =>
    channelJointPMF src.init (fun x₀ ↦ channelJointPMF (C.encInit x₀) C.decInit)
  | k + 1 =>
    (C.jointPrefixPMF src k).bind fun zPrev ↦
      (src.stepAt k zPrev.1.last).bind fun xNext ↦
        let xNew : PrefixTuple X (k + 1) := PrefixTuple.cons zPrev.1 xNext
        (C.encStepAt k (zPrev.2.1, xNew)).bind fun mNext ↦
          let mNew : PrefixTuple C.Msg (k + 1) := PrefixTuple.cons zPrev.2.1 mNext
          (C.decStepAt k mNew).map fun yNext ↦
            (xNew, mNew, PrefixTuple.cons zPrev.2.2 yNext)

@[simp] lemma ZeroDelayVariableRateCode.jointPrefixPMF_zero [∀ t, Nonempty (X t)]
    [∀ t, Nonempty (Y t)] (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X) :
    C.jointPrefixPMF src 0 =
      channelJointPMF src.init (fun x₀ ↦ channelJointPMF (C.encInit x₀) C.decInit) := rfl

/-- Marginal distribution of the codeword index $M_t$ at stage $t$ under `C` and `src`. -/
def ZeroDelayVariableRateCode.stageMsgPMF [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X)
    (t : Fin (n + 1)) : PMF (C.Msg t) :=
  (C.jointPrefixPMF src t.1).map fun z ↦ (stageFin_val_of_lt t) ▸ z.2.1.last

lemma ZeroDelayVariableRateCode.stageMsgPMF_def [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X) (t : Fin (n + 1)) :
    C.stageMsgPMF src t =
      (C.jointPrefixPMF src t.1).map fun z ↦ (stageFin_val_of_lt t) ▸ z.2.1.last := rfl

/-- Induced joint pair distribution $P_{X_t, Y_t}$ at stage $t$ under `C` and `src`. -/
def ZeroDelayVariableRateCode.stagePairPMF [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X)
    (t : Fin (n + 1)) : PMF (X t × Y t) :=
  (C.jointPrefixPMF src t.1).map fun z ↦
    ((stageFin_val_of_lt t) ▸ z.1.last, (stageFin_val_of_lt t) ▸ z.2.2.last)

lemma ZeroDelayVariableRateCode.stagePairPMF_def [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X) (t : Fin (n + 1)) :
    C.stagePairPMF src t =
      (C.jointPrefixPMF src t.1).map fun z ↦
        ((stageFin_val_of_lt t) ▸ z.1.last, (stageFin_val_of_lt t) ▸ z.2.2.last) := rfl

/-- Induced per-stage expected distortion $\mathbb{E}\{\rho_t(X_t, Y_t)\}$ under `C` and
`src`. -/
def ZeroDelayVariableRateCode.stageDistortion [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin (n + 1)) : ℝ :=
  ∑ p : X t × Y t, (C.stagePairPMF src t p).toReal * ρ t p.1 p.2

lemma ZeroDelayVariableRateCode.stageDistortion_def [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin (n + 1)) :
    C.stageDistortion src ρ t =
      ∑ p : X t × Y t, (C.stagePairPMF src t p).toReal * ρ t p.1 p.2 := rfl

/-- Induced expected codeword length $R_t = \mathbb{E}[\lvert \ell_t(M_t) \rvert]$ under `C` and
`src` (`\eqref{RDF-operational}`). -/
def ZeroDelayVariableRateCode.stageExpectedRateAt [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X)
    (t : Fin (n + 1)) : ℝ :=
  C.stageExpectedRate t (C.stageMsgPMF src t)

lemma ZeroDelayVariableRateCode.stageExpectedRateAt_def [∀ t, Nonempty (X t)]
    [∀ t, Nonempty (Y t)] (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X)
    (t : Fin (n + 1)) :
    C.stageExpectedRateAt src t = C.stageExpectedRate t (C.stageMsgPMF src t) := rfl

/-- Shannon entropy of the induced stage-$t$ message law lower-bounds the expected codeword length
$R_t$ of `C` on `src`. -/
theorem ZeroDelayVariableRateCode.entropy_le_stageExpectedRateAt [∀ t, Nonempty (X t)]
    [∀ t, Nonempty (Y t)] (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X)
    (t : Fin (n + 1)) :
    let _ := C.msgFintype t
    pmfEntropyBase 2 (C.stageMsgPMF src t) ≤ C.stageExpectedRateAt src t :=
  C.entropy_le_stageExpectedRate t (C.stageMsgPMF src t)

/-- Operational zero-delay variable-rate rate-distortion function `\eqref{RDF-operational}`:
$R_{[0,n]}^o(D_0, \ldots, D_n) =
\inf_{\{f_t, g_t\} : \mathbb{E}\{\rho_t(X_t, Y_t)\} \le D_t} \frac{1}{n + 1} \sum_{t=0}^n R_t$.
-/
def operationalRDF [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) *
    sInf ((fun C : ZeroDelayVariableRateCode n X Y ↦
        ∑ t : Fin (n + 1), C.stageExpectedRateAt src t) ''
      { C : ZeroDelayVariableRateCode n X Y |
        ∀ t : Fin (n + 1), C.stageDistortion src ρ t ≤ D t })

lemma operationalRDF_def [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    operationalRDF src ρ D =
      (1 / ((n : ℝ) + 1)) *
        sInf ((fun C : ZeroDelayVariableRateCode n X Y ↦
            ∑ t : Fin (n + 1), C.stageExpectedRateAt src t) ''
          { C : ZeroDelayVariableRateCode n X Y |
            ∀ t : Fin (n + 1), C.stageDistortion src ρ t ≤ D t }) := rfl

end DirectedInfoAndNRDF

/-! ### 4. Belief-State Stagewise Functionals -/

section BeliefStagewise

/-- Predicted source input distribution
$P_{t+1}^{\mathrm{M}o}(x_{t+1} \mid y_t) =
\sum_{x_t} P_{t+1}(x_{t+1} \mid x_t) P_{t+1}^o(x_t \mid y_t)$
induced by belief state `belief : PMF (X t.castSucc)` and source transition `src.step t`. -/
def beliefPredictedInput {n : ℕ} {X : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    (belief : PMF (X t.castSucc)) : PMF (X t.succ) :=
  channelOutputPMF belief (src.step t)

lemma beliefPredictedInput_def {n : ℕ} {X : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    (belief : PMF (X t.castSucc)) :
    beliefPredictedInput src t belief = channelOutputPMF belief (src.step t) := rfl

lemma toReal_beliefPredictedInput_apply {n : ℕ} {X : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.castSucc)]
    (belief : PMF (X t.castSucc)) (xNext : X t.succ) :
    (beliefPredictedInput src t belief xNext).toReal =
      ∑ xPrev : X t.castSucc, (belief xPrev).toReal * (src.step t xPrev xNext).toReal :=
  toReal_channelOutputPMF_apply belief (src.step t) xNext

/-- Stagewise conditional mutual information $I(X_{t+1}; Y_{t+1} \mid Y_t = y_t)$ in nats for a
given belief state `belief` and stage test channel `W : DiscreteChannel (X t.succ) (Y t.succ)`. -/
def beliefCondMutualInfo {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  stageMutualInfoNats (beliefPredictedInput src t belief) W

lemma beliefCondMutualInfo_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    beliefCondMutualInfo src t belief W =
      stageMutualInfoNats (beliefPredictedInput src t belief) W := rfl

lemma beliefCondMutualInfo_nonneg {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    0 ≤ beliefCondMutualInfo src t belief W :=
  stageMutualInfoNats_nonneg _ _

/-- Stagewise conditional expected distortion
$\mathbb{E}^{P_{t+1}^o}\{\rho_{t+1}(X_{t+1}, Y_{t+1}) \mid Y_t = y_t\}$ for a given belief state
`belief` and stage test channel `W : DiscreteChannel (X t.succ) (Y t.succ)`. -/
def beliefCondDistortion {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
    (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
      ρ t.succ xNext yNext

lemma beliefCondDistortion_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    beliefCondDistortion src ρ t belief W =
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          ρ t.succ xNext yNext := rfl

lemma PrefixTuple.last_def {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ} (p : PrefixTuple A (k + 1)) :
    p.last = p.2 := rfl

lemma PrefixTuple.init_def {n : ℕ} {A : Fin (n + 1) → Type*} {k : ℕ} (p : PrefixTuple A (k + 1)) :
    p.init = p.1 := rfl

lemma MarkovSource.stepAt_of_lt {n : ℕ} {X : Fin (n + 1) → Type*} [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) {k : ℕ} (hk : k < n) :
    src.stepAt k =
      (stageFin_castSucc ⟨k, hk⟩).symm ▸ (stageFin_succ ⟨k, hk⟩).symm ▸ src.step ⟨k, hk⟩ := by
  dsimp only [MarkovSource.stepAt]
  exact dite_eq_left hk

@[simp] lemma MarkovSource.stepAt_fin {n : ℕ} {X : Fin (n + 1) → Type*} [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) (t : Fin n) (xPrev : X (stageFin n t.1))
    (xNext : X (stageFin n (t.1 + 1))) :
    src.stepAt t.1 xPrev xNext =
      src.step t ((stageFin_castSucc t) ▸ xPrev) ((stageFin_succ t) ▸ xNext) := by
  rw [MarkovSource.stepAt_of_lt src t.2]
  have h1 : stageFin n t.1 = t.castSucc := stageFin_castSucc t
  have h2 : stageFin n (t.1 + 1) = t.succ := stageFin_succ t
  have hg : ∀ (a b : Fin (n + 1)) (ha : a = t.castSucc) (hb : b = t.succ)
      (W : DiscreteChannel (X t.castSucc) (X t.succ)) (u : X a) (v : X b),
      (ha.symm ▸ hb.symm ▸ W) u v = W (ha ▸ u) (hb ▸ v) := by
    intro a b ha hb W u v
    subst ha; subst hb
    rfl
  exact hg (stageFin n t.1) (stageFin n (t.1 + 1)) h1 h2 (src.step t) xPrev xNext

lemma CausalChannelSeq.stepAt_of_lt {n : ℕ} {X Y : Fin (n + 1) → Type*} [∀ t, Nonempty (Y t)]
    (Q : CausalChannelSeq n X Y) {k : ℕ} (hk : k < n) (yPrev : PrefixTuple Y k) :
    Q.stepAt k yPrev = (stageFin_succ ⟨k, hk⟩).symm ▸ Q.step ⟨k, hk⟩ yPrev := by
  dsimp only [CausalChannelSeq.stepAt]
  exact dite_eq_left hk

@[simp] lemma CausalChannelSeq.stepAt_fin {n : ℕ} {X Y : Fin (n + 1) → Type*} [∀ t, Nonempty (Y t)]
    (Q : CausalChannelSeq n X Y) (t : Fin n) (yPrev : PrefixTuple Y t.1)
    (xNext : X (stageFin n (t.1 + 1))) (yNext : Y (stageFin n (t.1 + 1))) :
    Q.stepAt t.1 yPrev xNext yNext =
      Q.step t yPrev ((stageFin_succ t) ▸ xNext) ((stageFin_succ t) ▸ yNext) := by
  rw [CausalChannelSeq.stepAt_of_lt Q t.2]
  have h2 : stageFin n (t.1 + 1) = t.succ := stageFin_succ t
  have hg : ∀ (b : Fin (n + 1)) (hb : b = t.succ)
      (W : DiscreteChannel (X t.succ) (Y t.succ)) (u : X b) (v : Y b),
      (hb.symm ▸ W) u v = W (hb ▸ u) (hb ▸ v) := by
    intro b hb W u v
    subst hb
    rfl
  exact hg (stageFin n (t.1 + 1)) h2 (Q.step t yPrev) xNext yNext

lemma stagePairPMF_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin (n + 1)) :
    stagePairPMF src Q t =
      (jointPrefixPMF src Q t.1).map fun p ↦
        ((stageFin_val_of_lt t) ▸ p.1.last, (stageFin_val_of_lt t) ▸ p.2.last) := rfl

lemma stageYMarginalPMF_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin (n + 1)) :
    stageYMarginalPMF src Q t = (stagePairPMF src Q t).map Prod.snd := rfl

lemma stageYMarginalPMF_apply_eq_sum {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Finite (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin (n + 1))
    (y : Y t) :
    stageYMarginalPMF src Q t y = ∑ x : X t, stagePairPMF src Q t (x, y) := by
  let _ : ∀ s, Fintype (Y s) := fun s ↦ Fintype.ofFinite (Y s)
  rw [stageYMarginalPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'; simp [hy'.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ y))

lemma stageYMarginalPMF_castSucc_apply {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin n) (yLast : Y t.castSucc) :
    stageYMarginalPMF src Q t.castSucc yLast =
      ∑ z : PrefixTuple X t.1 × PrefixTuple Y t.1,
        let _ := Classical.propDecidable ((stageFin_castSucc t) ▸ z.2.last = yLast)
        if (stageFin_castSucc t) ▸ z.2.last = yLast then jointPrefixPMF src Q t.1 z else 0 := by
  rw [stageYMarginalPMF_apply_eq_sum]
  classical
  have hterm : ∀ x : X t.castSucc,
      stagePairPMF src Q t.castSucc (x, yLast) =
        ∑ z : PrefixTuple X t.1 × PrefixTuple Y t.1,
          if (stageFin_castSucc t) ▸ z.1.last = x ∧
              (stageFin_castSucc t) ▸ z.2.last = yLast then
            jointPrefixPMF src Q t.1 z else 0 := fun x ↦ by
    rw [stagePairPMF_def, PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hcast : (stageFin_val_of_lt t.castSucc) = (stageFin_castSucc t) := rfl
    rw [hcast]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (Prod.mk.inj h1.symm))
    · exact False.elim (h1 (Prod.ext h2.1.symm h2.2.symm))
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hy : (stageFin_castSucc t) ▸ z.2.last = yLast
  · rw [ite_eq_left hy, Finset.sum_eq_single ((stageFin_castSucc t) ▸ z.1.last)]
    · rw [ite_eq_left ⟨rfl, hy⟩]
    · intro x _ hx
      exact ite_eq_right fun h ↦ False.elim (hx h.1.symm)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [ite_eq_right fun h ↦ False.elim (hy h)]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ False.elim (hy h.2)

lemma stageYMarginalPMF_castSucc_apply_succ_sum {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin n) (yLast : Y t.castSucc) :
    stageYMarginalPMF src Q t.castSucc yLast =
      ∑ z : PrefixTuple X (t.1 + 1) × PrefixTuple Y (t.1 + 1),
        let _ := Classical.propDecidable ((stageFin_castSucc t) ▸ z.2.init.last = yLast)
        if (stageFin_castSucc t) ▸ z.2.init.last = yLast then
          jointPrefixPMF src Q (t.1 + 1) z else 0 := by
  classical
  rw [stageYMarginalPMF_castSucc_apply, Fintype.sum_prod_type]
  have hL : (∑ xPrev : PrefixTuple X t.1, ∑ yPrev : PrefixTuple Y t.1,
      if (stageFin_castSucc t) ▸ yPrev.last = yLast then
        jointPrefixPMF src Q t.1 (xPrev, yPrev) else 0) =
      ∑ xPrev : PrefixTuple X t.1, ∑ yPrev : PrefixTuple Y t.1,
        ∑ xNext : X (stageFin n (t.1 + 1)), ∑ yNext : Y (stageFin n (t.1 + 1)),
          if (stageFin_castSucc t) ▸ yPrev.last = yLast then
            jointPrefixPMF src Q (t.1 + 1)
              (PrefixTuple.cons xPrev xNext, PrefixTuple.cons yPrev yNext) else 0 := by
    refine Finset.sum_congr rfl fun xPrev _ ↦ Finset.sum_congr rfl fun yPrev _ ↦ ?_
    by_cases hy : (stageFin_castSucc t) ▸ yPrev.last = yLast
    · simp only [hy, ↓reduceIte, jointPrefixPMF_succ_apply]
      have hsumQ : ∀ xNext : X (stageFin n (t.1 + 1)),
          (∑ yNext : Y (stageFin n (t.1 + 1)), Q.stepAt t.1 yPrev xNext yNext) = 1 := fun xNext ↦
        pmf_fintype_sum_eq_one (Q.stepAt t.1 yPrev xNext)
      have hsumS : (∑ xNext : X (stageFin n (t.1 + 1)), src.stepAt t.1 xPrev.last xNext) = 1 :=
        pmf_fintype_sum_eq_one (src.stepAt t.1 xPrev.last)
      calc jointPrefixPMF src Q t.1 (xPrev, yPrev)
          = jointPrefixPMF src Q t.1 (xPrev, yPrev) *
              (∑ xNext : X (stageFin n (t.1 + 1)),
                src.stepAt t.1 xPrev.last xNext *
                  ∑ yNext : Y (stageFin n (t.1 + 1)), Q.stepAt t.1 yPrev xNext yNext) := by
              simp_rw [hsumQ, mul_one, hsumS, mul_one]
        _ = ∑ xNext : X (stageFin n (t.1 + 1)), ∑ yNext : Y (stageFin n (t.1 + 1)),
              jointPrefixPMF src Q t.1 (xPrev, yPrev) *
                (src.stepAt t.1 xPrev.last xNext * Q.stepAt t.1 yPrev xNext yNext) := by
              simp_rw [Finset.mul_sum]
    · simp [hy]
  have hL' : (∑ xPrev : PrefixTuple X t.1, ∑ yPrev : PrefixTuple Y t.1,
      let _ := Classical.propDecidable ((stageFin_castSucc t) ▸ yPrev.last = yLast)
      if (stageFin_castSucc t) ▸ yPrev.last = yLast then
        jointPrefixPMF src Q t.1 (xPrev, yPrev) else 0) =
      ∑ xPrev : PrefixTuple X t.1, ∑ yPrev : PrefixTuple Y t.1,
        ∑ xNext : X (stageFin n (t.1 + 1)), ∑ yNext : Y (stageFin n (t.1 + 1)),
          if (stageFin_castSucc t) ▸ yPrev.last = yLast then
            jointPrefixPMF src Q (t.1 + 1)
              (PrefixTuple.cons xPrev xNext, PrefixTuple.cons yPrev yNext) else 0 := by
    refine Eq.trans ?_ hL
    refine Finset.sum_congr rfl fun xPrev _ ↦ Finset.sum_congr rfl fun yPrev _ ↦ ?_
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hL', Fintype.sum_prod_type]
  have hR1 : (∑ x : PrefixTuple X (t.1 + 1), ∑ y : PrefixTuple Y (t.1 + 1),
      if (stageFin_castSucc t) ▸ y.init.last = yLast then
        jointPrefixPMF src Q (t.1 + 1) (x, y) else 0) =
      ∑ xPrev : PrefixTuple X t.1, ∑ xNext : X (stageFin n (t.1 + 1)),
        ∑ yPrev : PrefixTuple Y t.1, ∑ yNext : Y (stageFin n (t.1 + 1)),
          if (stageFin_castSucc t) ▸ yPrev.last = yLast then
            jointPrefixPMF src Q (t.1 + 1)
              (PrefixTuple.cons xPrev xNext, PrefixTuple.cons yPrev yNext) else 0 := by
    have hx : ∀ f : PrefixTuple X (t.1 + 1) → ℝ≥0∞,
        (∑ x : PrefixTuple X (t.1 + 1), f x) =
          ∑ xPrev : PrefixTuple X t.1, ∑ xNext : X (stageFin n (t.1 + 1)),
            f (PrefixTuple.cons xPrev xNext) := fun f ↦ Fintype.sum_prod_type _
    have hy : ∀ f : PrefixTuple Y (t.1 + 1) → ℝ≥0∞,
        (∑ y : PrefixTuple Y (t.1 + 1), f y) =
          ∑ yPrev : PrefixTuple Y t.1, ∑ yNext : Y (stageFin n (t.1 + 1)),
            f (PrefixTuple.cons yPrev yNext) := fun f ↦ Fintype.sum_prod_type _
    rw [hx]
    refine Finset.sum_congr rfl fun xPrev _ ↦ Finset.sum_congr rfl fun xNext _ ↦ ?_
    rw [hy]
    rfl
  have hFinal : (∑ xPrev : PrefixTuple X t.1, ∑ yPrev : PrefixTuple Y t.1,
      ∑ xNext : X (stageFin n (t.1 + 1)), ∑ yNext : Y (stageFin n (t.1 + 1)),
        if (stageFin_castSucc t) ▸ yPrev.last = yLast then
          jointPrefixPMF src Q (t.1 + 1)
            (PrefixTuple.cons xPrev xNext, PrefixTuple.cons yPrev yNext) else 0) =
      ∑ x : PrefixTuple X (t.1 + 1), ∑ y : PrefixTuple Y (t.1 + 1),
        if (stageFin_castSucc t) ▸ y.init.last = yLast then
          jointPrefixPMF src Q (t.1 + 1) (x, y) else 0 := by
    rw [hR1]
    refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
    rw [Finset.sum_comm]
  refine Eq.trans hFinal ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma historyYPrefixPMF_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin n) :
    historyYPrefixPMF src Q t = (jointPrefixPMF src Q t.1).map Prod.snd := rfl

lemma historyYPrefixPMF_apply_eq_sum {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Finite (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) (yPrev : PrefixTuple Y t.1) :
    historyYPrefixPMF src Q t yPrev =
      ∑ xPrev : PrefixTuple X t.1, jointPrefixPMF src Q t.1 (xPrev, yPrev) := by
  let _ : ∀ s, Fintype (Y s) := fun s ↦ Fintype.ofFinite (Y s)
  rw [historyYPrefixPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  classical
  refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
  rw [Finset.sum_eq_single yPrev]
  · simp
  · intro y _ hy; simp [hy.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ yPrev))

lemma historyCondInputPMF_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) (yPrev : PrefixTuple Y t.1) :
    historyCondInputPMF src Q t yPrev =
      if hpy : historyYPrefixPMF src Q t yPrev = 0 then
        PMF.uniformFintype (X t.succ)
      else
        channelOutputPMF
          (PMF.ofFintype (fun xPrev ↦
            jointPrefixPMF src Q t.1 (xPrev, yPrev) / historyYPrefixPMF src Q t yPrev)
            (by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← historyYPrefixPMF_apply_eq_sum]
              rw [← div_eq_mul_inv]
              exact ENNReal.div_self hpy ((historyYPrefixPMF src Q t).apply_ne_top yPrev)))
          (fun xPrev ↦ src.step t ((stageFin_castSucc t) ▸ xPrev.last)) := by
  dsimp only [historyCondInputPMF]
  have hpy : (∑ xPrev : PrefixTuple X t.1, jointPrefixPMF src Q t.1 (xPrev, yPrev)) =
      historyYPrefixPMF src Q t yPrev := (historyYPrefixPMF_apply_eq_sum src Q t yPrev).symm
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hpy ▸ h1))
  · exact False.elim (h1 (hpy ▸ h2))
  · congr 2
    ext xPrev
    simp only [hpy]

lemma historyCondInputPMF_apply_of_ne_zero {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) {yPrev : PrefixTuple Y t.1} (hy : historyYPrefixPMF src Q t yPrev ≠ 0)
    (xNext : X t.succ) :
    historyCondInputPMF src Q t yPrev xNext =
      ∑ xPrev : PrefixTuple X t.1,
        (jointPrefixPMF src Q t.1 (xPrev, yPrev) / historyYPrefixPMF src Q t yPrev) *
          src.step t ((stageFin_castSucc t) ▸ xPrev.last) xNext := by
  rw [historyCondInputPMF_def]
  split_ifs with hpy
  · exact False.elim (hy hpy)
  · rw [channelOutputPMF_def, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
    rw [PMF.ofFintype_apply]

lemma threeLetterCondPairPMF_apply_of_ne_zero {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (t : Fin n) {yLast : Y t.castSucc}
    (hy : stageYMarginalPMF src Q t.castSucc yLast ≠ 0)
    (xNext : X t.succ) (yNext : Y t.succ) :
    threeLetterCondPairPMF src Q t yLast (xNext, yNext) =
      (∑ z : PrefixTuple X (t.1 + 1) × PrefixTuple Y (t.1 + 1),
        let _ := Classical.propDecidable
          ((stageFin_castSucc t) ▸ z.2.init.last = yLast ∧
            (stageFin_succ t) ▸ z.1.last = xNext ∧
            (stageFin_succ t) ▸ z.2.last = yNext)
        if (stageFin_castSucc t) ▸ z.2.init.last = yLast ∧
            (stageFin_succ t) ▸ z.1.last = xNext ∧
            (stageFin_succ t) ▸ z.2.last = yNext then
          jointPrefixPMF src Q (t.1 + 1) z else 0) /
        stageYMarginalPMF src Q t.castSucc yLast := by
  dsimp only [threeLetterCondPairPMF]
  have hpy : (∑ z : PrefixTuple X (t.1 + 1) × PrefixTuple Y (t.1 + 1),
      let _ := Classical.propDecidable ((stageFin_castSucc t) ▸ z.2.init.last = yLast)
      if (stageFin_castSucc t) ▸ z.2.init.last = yLast then
        jointPrefixPMF src Q (t.1 + 1) z else 0) =
      stageYMarginalPMF src Q t.castSucc yLast :=
    (stageYMarginalPMF_castSucc_apply_succ_sum src Q t yLast).symm
  split_ifs with h1
  · exact False.elim (hy (hpy ▸ h1))
  · rw [PMF.ofFintype_apply, hpy]
    convert rfl

lemma condMutualInfoHistory_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    condMutualInfoHistory src Q =
      Fin.cases
        (stageMutualInfoNats src.init Q.init)
        (fun t ↦ ∑ yPrev : PrefixTuple Y t.1,
          (historyYPrefixPMF src Q t yPrev).toReal *
            stageMutualInfoNats (historyCondInputPMF src Q t yPrev) (Q.step t yPrev)) := rfl

lemma condMutualInfoHistory_succ {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin n) :
    condMutualInfoHistory src Q t.succ =
      ∑ yPrev : PrefixTuple Y t.1,
        (historyYPrefixPMF src Q t yPrev).toReal *
          stageMutualInfoNats (historyCondInputPMF src Q t yPrev) (Q.step t yPrev) := rfl

lemma directedInfo_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    directedInfo src Q = ∑ t : Fin (n + 1), condMutualInfoHistory src Q t := rfl

lemma condMutualInfoThreeLetter_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    condMutualInfoThreeLetter src Q =
      Fin.cases
        (stageMutualInfoNats src.init Q.init)
        (fun t ↦ ∑ yLast : Y t.castSucc,
          (stageYMarginalPMF src Q t.castSucc yLast).toReal *
            let _ : MeasurableSpace (X t.succ) := ⊤
            let _ : MeasurableSpace (Y t.succ) := ⊤
            (mutualInfo (threeLetterCondPairPMF src Q t yLast).toMeasure).toReal) := rfl

lemma condMutualInfoThreeLetter_succ {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) (t : Fin n) :
    condMutualInfoThreeLetter src Q t.succ =
      ∑ yLast : Y t.castSucc,
        (stageYMarginalPMF src Q t.castSucc yLast).toReal *
          let _ : MeasurableSpace (X t.succ) := ⊤
          let _ : MeasurableSpace (Y t.succ) := ⊤
          (mutualInfo (threeLetterCondPairPMF src Q t yLast).toMeasure).toReal := rfl

lemma threeLetterDirectedInfo_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y) :
    threeLetterDirectedInfo src Q = ∑ t : Fin (n + 1), condMutualInfoThreeLetter src Q t := rfl

lemma stageDistortion_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (Q : CausalChannelSeq n X Y)
    (ρ : DistortionFamily n X Y) (t : Fin (n + 1)) :
    stageDistortion src Q ρ t =
      ∑ p : X t × Y t, (stagePairPMF src Q t p).toReal * ρ t p.1 p.2 := rfl

lemma causalDistortionSet_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    causalDistortionSet src ρ D =
      { Q | ∀ t : Fin (n + 1), stageDistortion src Q ρ t ≤ D t } := rfl

lemma markovYDistortionSet_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y) (D : Fin (n + 1) → ℝ) :
    markovYDistortionSet src ρ D =
      { M | ∀ t : Fin (n + 1), stageDistortion src M.toCausal ρ t ≤ D t } := rfl

lemma ZeroDelayVariableRateCode.jointPrefixPMF_succ_apply {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] [∀ t, Nonempty (Y t)]
    (C : ZeroDelayVariableRateCode n X Y) (src : MarkovSource n X) (k : ℕ)
    (xPrev : PrefixTuple X k) (xNext : X (stageFin n (k + 1)))
    (mPrev : PrefixTuple C.Msg k) (mNext : C.Msg (stageFin n (k + 1)))
    (yPrev : PrefixTuple Y k) (yNext : Y (stageFin n (k + 1))) :
    C.jointPrefixPMF src (k + 1)
        (PrefixTuple.cons xPrev xNext,
         PrefixTuple.cons mPrev mNext,
         PrefixTuple.cons yPrev yNext) =
      C.jointPrefixPMF src k (xPrev, mPrev, yPrev) *
        (src.stepAt k xPrev.last xNext *
          (C.encStepAt k (mPrev, PrefixTuple.cons xPrev xNext) mNext *
            C.decStepAt k (PrefixTuple.cons mPrev mNext) yNext)) := by
  classical
  rw [ZeroDelayVariableRateCode.jointPrefixPMF, PMF.bind_apply,
    tsum_eq_single (xPrev, mPrev, yPrev)]
  · rw [PMF.bind_apply, tsum_eq_single xNext]
    · rw [PMF.bind_apply, tsum_eq_single mNext]
      · rw [PMF.map_apply, tsum_eq_single yNext]
        · simp
        · intro y' hy'
          split_ifs with h
          · exfalso; apply hy'
            exact (PrefixTuple.cons_inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
          · rfl
      · intro m' hm'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro y'
        split_ifs with h
        · exfalso; apply hm'
          exact (PrefixTuple.cons_inj (Prod.mk.inj (Prod.mk.inj h).2).1).2.symm
        · rfl
    · intro x' hx'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro m'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro y'
      split_ifs with h
      · exfalso; apply hx'
        exact (PrefixTuple.cons_inj (Prod.mk.inj h).1).2.symm
      · rfl
  · rintro ⟨x0, m0, y0⟩ h0
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro x'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro m'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y'
    split_ifs with h
    · exfalso; apply h0
      have h1 := (PrefixTuple.cons_inj (Prod.mk.inj h).1).1
      have h2 := (PrefixTuple.cons_inj (Prod.mk.inj (Prod.mk.inj h).2).1).1
      have h3 := (PrefixTuple.cons_inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
      exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
    · rfl

end BeliefStagewise

/-! ### 5. Algorithm Result and Belief-Grid Data Structures -/

section AlgorithmStructures

/-- Finite quantized belief-state grid $\{\mathcal{B}_t : t \in \mathbb{N}_1^n\}$ representing
discretized posterior belief distributions $P_t^o(x_{t-1} \mid y_{t-1})$ at each stage
$t \in \mathrm{Fin}\,n$ (corresponding to $1$-based stage $t + 1$). -/
structure BeliefGrid (n : ℕ) (X : Fin (n + 1) → Type*) where
  /-- Finite nonempty list of quantized belief distributions $\mathcal{B}_{t+1}$ at stage $t$. -/
  grid : (t : Fin n) → List (PMF (X t.castSucc))
  /-- Every stage belief grid $\mathcal{B}_{t+1}$ is nonempty. -/
  grid_ne_nil : ∀ t : Fin n, grid t ≠ []

/-- Output triple $(P_t^*[P_t^o](y_t \mid y_{t-1}, x_t), P_t^*[P_t^o](y_t \mid y_{t-1}),
R_t(D_{s_t}[y_{t-1}, P_t^o]))$ returned by stagewise policy evaluation in Algorithm 1. -/
structure BackwardStageResult {n : ℕ} (X Y : Fin (n + 1) → Type*) (t : Fin n) where
  /-- Approximated optimal test channel $P_t^*[P_t^o](y_t \mid y_{t-1}, x_t)$. -/
  policy : DiscreteChannel (X t.succ) (Y t.succ)
  /-- Approximated optimal output marginal $P_t^*[P_t^o](y_t \mid y_{t-1})$. -/
  outputDist : PMF (Y t.succ)
  /-- Stagewise cost-to-go value $R_t(D_{s_t}[y_{t-1}, P_t^o])$. -/
  costToGo : ℝ

/-- Output structure of the online forward dynamic programming algorithm (Algorithm 2). -/
structure ForwardDPResult (n : ℕ) (X Y : Fin (n + 1) → Type*) where
  /-- Selected belief trajectory $\{P_t^*(x_{t-1} \mid y_{t-1}) : t \in \mathbb{N}_1^n\}$. -/
  beliefs : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc)
  /-- Approximated reproduction-Markov test channel $\{P_t^*(y_t \mid y_{t-1}, x_t)\}$. -/
  channel : MarkovYChannelSeq n X Y
  /-- Initial output distribution $P_0^*(y_0)$ at $t = 0$. -/
  outputInit : PMF (Y 0)
  /-- Stagewise conditional output distributions
  $\{P_t^*(y_t \mid y_{t-1}) : t \in \mathbb{N}_1^n\}$. -/
  outputStep : (t : Fin n) → Y t.castSucc → PMF (Y t.succ)
  /-- Forward-propagated marginal distributions $\{P_t(y_t) : t \in \mathbb{N}_0^n\}$. -/
  yMarginal : (t : Fin (n + 1)) → PMF (Y t)
  /-- Total approximate rate $\sum_{t=0}^n I[P_t^*, P_t^*](X_t; Y_t \mid Y_{t-1})$. -/
  totalRate : ℝ

end AlgorithmStructures

end Papers.arxiv_2411_11698
