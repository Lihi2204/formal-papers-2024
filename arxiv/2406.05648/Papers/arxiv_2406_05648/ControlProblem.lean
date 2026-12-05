module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Shapiro, Yan Li,
   "Distributionally robust stochastic optimal control", arXiv:2406.05648,
   https://arxiv.org/abs/2406.05648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2406_05648.MultifunctionMinimax

import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Finite-Horizon Stochastic Optimal Control, Policies, and Risk-Neutral Reductions

Finite-horizon discrete-time stochastic optimal control problems, pure/history/Markov/randomized
Borel-measurable policies, rollout dynamics, and risk-neutral history and Markov policy reductions
(`arXiv:2406.05648`), formalized under standard Lean axioms.

## Main declarations

- `StochasticControlProblem`, `StateSpace`, `CtrlSpace`, `DistSpace`, `CtrlElem`, `DistElem`,
  `distIndex`, `DistHistory`, `emptyHistory`, `appendHistory`, `initHistory`, `lastDist`,
  `truncateHistory`, `prefixHistory`, `appendHistoryEquiv`, `appendHistoryHomeomorph`,
  `appendHistoryMeasurableEquiv`, `IsCompactContinuousProblem`.
- `PurePolicy`, `HistoryPolicy`, `MarkovPolicy`, `RandomizedPolicy`, `rolloutState`, `rolloutCtrl`,
  `totalCost`, `riskNeutralExpectedCost`, `riskNeutralOptValue`, `prodDistLaw`,
  `exists_historyPolicy_trajectory_and_cost_eq`, `sInf_historyPolicy_eq_sInf_purePolicy`,
  `exists_optimal_markovPolicy_of_product`, `sInf_markovPolicy_eq_sInf_purePolicy_of_product`.

## Source correspondence

- `\eqref{soc}`, `\eqref{soc-b}`: `StochasticControlProblem`, `PurePolicy`, `rolloutState`,
  `rolloutCtrl`, `totalCost`, `riskNeutralExpectedCost`, `riskNeutralOptValue`.
- `\label{rem-pol}`: `HistoryPolicy`, `MarkovPolicy`, `exists_historyPolicy_trajectory_and_cost_eq`,
  `sInf_historyPolicy_eq_sInf_purePolicy`, `prodDistLaw`, `exists_optimal_markovPolicy_of_product`,
  `sInf_markovPolicy_eq_sInf_purePolicy_of_product`.
- `\label{assum-1}`: `IsCompactContinuousProblem`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2406_05648

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Finite-Horizon Stochastic Control Carrier and History Tuples -/

/-- Canonical finite-horizon discrete-time stochastic optimal control problem with `T` stages,
Euclidean state, control, and disturbance spaces, stagewise control/disturbance sets, stage costs,
terminal cost, and transition maps. -/
@[ext]
structure StochasticControlProblem (T : ℕ) where
  /-- Ambient Euclidean dimension of the state space at each stage `0, ..., T`. -/
  stateDim : Fin (T + 1) → ℕ
  /-- Ambient Euclidean dimension of the control space at each stage `0, ..., T - 1`. -/
  ctrlDim : Fin T → ℕ
  /-- Ambient Euclidean dimension of the disturbance space at each stage `0, ..., T - 1`. -/
  distDim : Fin T → ℕ
  /-- Admissible control set $\mathcal{U}_t$ at stage `t`. -/
  ctrlSet : ∀ t : Fin T, Set (EuclideanSpace ℝ (Fin (ctrlDim t)))
  /-- Support set $\Xi_t$ of the stage-`t` random disturbance. -/
  distSet : ∀ t : Fin T, Set (EuclideanSpace ℝ (Fin (distDim t)))
  /-- Stage cost $f_t(x_t, u_t, \xi_t)$ at stage `t`. -/
  stageCost : ∀ t : Fin T, EuclideanSpace ℝ (Fin (stateDim t.castSucc)) →
    EuclideanSpace ℝ (Fin (ctrlDim t)) → EuclideanSpace ℝ (Fin (distDim t)) → ℝ
  /-- Terminal cost $f_{T+1}(x_{T+1})$. -/
  terminalCost : EuclideanSpace ℝ (Fin (stateDim (Fin.last T))) → ℝ
  /-- State transition map $F_t(x_t, u_t, \xi_t)$ at stage `t`. -/
  transition : ∀ t : Fin T, EuclideanSpace ℝ (Fin (stateDim t.castSucc)) →
    EuclideanSpace ℝ (Fin (ctrlDim t)) → EuclideanSpace ℝ (Fin (distDim t)) →
    EuclideanSpace ℝ (Fin (stateDim t.succ))

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- Ambient state space $\mathbb{R}^{n_k}$ at stage `k : Fin (T + 1)`. -/
abbrev StateSpace (k : Fin (T + 1)) := EuclideanSpace ℝ (Fin (P.stateDim k))

/-- Ambient control space $\mathbb{R}^{m_t}$ at stage `t : Fin T`. -/
abbrev CtrlSpace (t : Fin T) := EuclideanSpace ℝ (Fin (P.ctrlDim t))

/-- Ambient disturbance space $\mathbb{R}^{d_t}$ at stage `t : Fin T`. -/
abbrev DistSpace (t : Fin T) := EuclideanSpace ℝ (Fin (P.distDim t))

/-- Subtype of admissible controls $u_t \in \mathcal{U}_t$ at stage `t`. -/
abbrev CtrlElem (t : Fin T) := ↥(P.ctrlSet t)

/-- Subtype of disturbance realizations $\xi_t \in \Xi_t$ at stage `t`. -/
abbrev DistElem (t : Fin T) := ↥(P.distSet t)

/-- Embedding of a prefix stage index `s : Fin k.1` into `Fin T`. -/
abbrev distIndex (_ : StochasticControlProblem T) (k : Fin (T + 1)) (s : Fin k.1) : Fin T :=
  ⟨s.1, s.2.trans_le (Nat.le_of_lt_succ k.2)⟩

/-- Tuple of disturbance realizations $\xi_{[k]} = (\xi_0, \ldots, \xi_{k-1})$ up to stage `k`. -/
abbrev DistHistory (k : Fin (T + 1)) := ∀ s : Fin k.1, P.DistElem (P.distIndex k s)

/-- Empty disturbance history at initial stage `0`. -/
def emptyHistory : P.DistHistory 0 := fun s ↦ Fin.elim0 s

/-- `P.DistHistory 0` is uniquely inhabited by `P.emptyHistory`. -/
@[instance_reducible] def uniqueDistHistoryZero : Unique (P.DistHistory 0) :=
  ⟨⟨P.emptyHistory⟩, fun _ ↦ funext fun s ↦ Fin.elim0 s⟩

lemma eq_emptyHistory (h : P.DistHistory 0) : h = P.emptyHistory :=
  funext fun s ↦ Fin.elim0 s

/-- Definitional identification of `P.DistHistory (Fin.last T)` with `∀ s : Fin T, P.DistElem s`. -/
theorem distHistory_last_eq : P.DistHistory (Fin.last T) = (∀ s : Fin T, P.DistElem s) := rfl

/-- Append a stage-`t` disturbance realization $\xi_t \in \Xi_t$ to $h \in \Xi_{[t-1]}$. -/
def appendHistory {t : Fin T} (h : P.DistHistory t.castSucc) (ξ : P.DistElem t) :
    P.DistHistory t.succ :=
  Fin.snoc (α := fun s : Fin t.succ.1 ↦ P.DistElem (P.distIndex t.succ s)) h ξ

/-- Drop the last component of a history $h \in \Xi_{[t]}$ to obtain $\xi_{[t-1]}$. -/
def initHistory {t : Fin T} (h : P.DistHistory t.succ) : P.DistHistory t.castSucc :=
  fun s ↦ h s.castSucc

/-- Extract the last disturbance $\xi_t \in \Xi_t$ from a history $h \in \Xi_{[t]}$. -/
def lastDist {t : Fin T} (h : P.DistHistory t.succ) : P.DistElem t := h (Fin.last t.1)

/-- Truncate a full disturbance trajectory $\xi \in \Xi_{[T]}$ to prefix stage `k`. -/
def truncateHistory {k : Fin (T + 1)} (ξ : P.DistHistory (Fin.last T)) : P.DistHistory k :=
  fun s ↦ ξ (P.distIndex k s)

/-- Extract a prefix history of length `s` from a longer history `h : P.DistHistory k`. -/
def prefixHistory {k : Fin (T + 1)} (h : P.DistHistory k) (s : Fin k.1) :
    P.DistHistory (P.distIndex k s).castSucc := fun j ↦ h ⟨j.1, j.2.trans s.2⟩

@[simp] lemma appendHistory_castSucc {t : Fin T} (h : P.DistHistory t.castSucc) (ξ : P.DistElem t)
    (j : Fin t.castSucc.1) : P.appendHistory h ξ j.castSucc = h j :=
  Fin.snoc_castSucc (α := fun s : Fin t.succ.1 ↦ P.DistElem (P.distIndex t.succ s)) ξ h j
@[simp] lemma appendHistory_last {t : Fin T} (h : P.DistHistory t.castSucc) (ξ : P.DistElem t) :
    P.appendHistory h ξ (Fin.last t.1) = ξ :=
  Fin.snoc_last (α := fun s : Fin t.succ.1 ↦ P.DistElem (P.distIndex t.succ s)) ξ h
@[simp, grind =] lemma initHistory_appendHistory {t : Fin T} (h : P.DistHistory t.castSucc)
    (ξ : P.DistElem t) : P.initHistory (P.appendHistory h ξ) = h :=
  funext fun s ↦ P.appendHistory_castSucc h ξ s
@[simp, grind =] lemma lastDist_appendHistory {t : Fin T} (h : P.DistHistory t.castSucc)
    (ξ : P.DistElem t) : P.lastDist (P.appendHistory h ξ) = ξ := P.appendHistory_last h ξ
@[simp, grind =] lemma appendHistory_initHistory_lastDist {t : Fin T} (h : P.DistHistory t.succ) :
    P.appendHistory (P.initHistory h) (P.lastDist h) = h := by
  refine funext fun s ↦ ?_
  induction s using Fin.lastCases with
  | last => exact P.appendHistory_last _ _
  | cast j => exact P.appendHistory_castSucc _ _ j
@[simp] lemma truncateHistory_zero (ξ : P.DistHistory (Fin.last T)) :
    P.truncateHistory (k := 0) ξ = P.emptyHistory := P.eq_emptyHistory _
@[simp] lemma truncateHistory_last (ξ : P.DistHistory (Fin.last T)) :
    P.truncateHistory (k := Fin.last T) ξ = ξ := rfl
@[simp] lemma initHistory_truncateHistory {t : Fin T} (ξ : P.DistHistory (Fin.last T)) :
    P.initHistory (P.truncateHistory (k := t.succ) ξ) = P.truncateHistory (k := t.castSucc) ξ :=
  rfl
@[simp] lemma lastDist_truncateHistory {t : Fin T} (ξ : P.DistHistory (Fin.last T)) :
    P.lastDist (P.truncateHistory (k := t.succ) ξ) = ξ t := rfl
@[simp] lemma appendHistory_truncateHistory {t : Fin T} (ξ : P.DistHistory (Fin.last T)) :
    P.appendHistory (P.truncateHistory (k := t.castSucc) ξ) (ξ t) =
      P.truncateHistory (k := t.succ) ξ := by
  refine funext fun s ↦ ?_
  induction s using Fin.lastCases with
  | last => exact P.appendHistory_last _ _
  | cast j => exact P.appendHistory_castSucc _ _ j
@[simp] lemma prefixHistory_last (ξ : P.DistHistory (Fin.last T)) (s : Fin (Fin.last T).1) :
    P.prefixHistory ξ s = P.truncateHistory (k := (P.distIndex (Fin.last T) s).castSucc) ξ :=
  rfl
@[simp] lemma prefixHistory_appendHistory_castSucc {t : Fin T} (h : P.DistHistory t.castSucc)
    (ξ : P.DistElem t) (j : Fin t.castSucc.1) :
    P.prefixHistory (P.appendHistory h ξ) j.castSucc = P.prefixHistory h j :=
  funext fun i ↦ P.appendHistory_castSucc h ξ ⟨i.1, i.2.trans j.2⟩
@[simp] lemma prefixHistory_appendHistory_last {t : Fin T} (h : P.DistHistory t.castSucc)
    (ξ : P.DistElem t) : P.prefixHistory (P.appendHistory h ξ) (Fin.last t.1) = h :=
  funext fun i ↦ P.appendHistory_castSucc h ξ i

/-- Continuity of `appendHistory` in `(h, ξ)`. -/
@[fun_prop] theorem continuous_appendHistory (t : Fin T) :
    Continuous (fun p : P.DistHistory t.castSucc × P.DistElem t ↦ P.appendHistory p.1 p.2) := by
  refine continuous_pi fun s ↦ ?_
  induction s using Fin.lastCases with
  | last => simp only [appendHistory_last]; exact (continuous_snd : Continuous fun p :
      P.DistHistory t.castSucc × P.DistElem t ↦ p.2)
  | cast j =>
      simp only [appendHistory_castSucc]
      exact ((continuous_apply j).comp continuous_fst :
        Continuous fun p : P.DistHistory t.castSucc × P.DistElem t ↦ p.1 j)
@[fun_prop] theorem continuous_initHistory (t : Fin T) :
    Continuous (fun h : P.DistHistory t.succ ↦ P.initHistory h) :=
  continuous_pi fun s ↦ continuous_apply s.castSucc
@[fun_prop] theorem continuous_lastDist (t : Fin T) :
    Continuous (fun h : P.DistHistory t.succ ↦ P.lastDist h) := continuous_apply (Fin.last t.1)
@[fun_prop] theorem continuous_truncateHistory (k : Fin (T + 1)) :
    Continuous (fun ξ : P.DistHistory (Fin.last T) ↦ P.truncateHistory (k := k) ξ) :=
  continuous_pi fun s ↦ continuous_apply (P.distIndex k s)

/-- Measurability of `appendHistory` in `(h, ξ)`. -/
@[fun_prop] theorem measurable_appendHistory (t : Fin T) :
    Measurable (fun p : P.DistHistory t.castSucc × P.DistElem t ↦ P.appendHistory p.1 p.2) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  induction s using Fin.lastCases with
  | last => simp only [appendHistory_last]; exact (measurable_snd : Measurable fun p :
      P.DistHistory t.castSucc × P.DistElem t ↦ p.2)
  | cast j =>
      simp only [appendHistory_castSucc]
      exact ((measurable_pi_apply j).comp measurable_fst :
        Measurable fun p : P.DistHistory t.castSucc × P.DistElem t ↦ p.1 j)
@[fun_prop] theorem measurable_initHistory (t : Fin T) :
    Measurable (fun h : P.DistHistory t.succ ↦ P.initHistory h) :=
  measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.castSucc
@[fun_prop] theorem measurable_lastDist (t : Fin T) :
    Measurable (fun h : P.DistHistory t.succ ↦ P.lastDist h) := measurable_pi_apply (Fin.last t.1)
@[fun_prop] theorem measurable_truncateHistory (k : Fin (T + 1)) :
    Measurable (fun ξ : P.DistHistory (Fin.last T) ↦ P.truncateHistory (k := k) ξ) :=
  measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (P.distIndex k s)

/-- Bundled equivalence `P.DistHistory t.castSucc × P.DistElem t ≃ P.DistHistory t.succ`. -/
def appendHistoryEquiv (t : Fin T) :
    P.DistHistory t.castSucc × P.DistElem t ≃ P.DistHistory t.succ where
  toFun p := P.appendHistory p.1 p.2
  invFun h := (P.initHistory h, P.lastDist h)
  left_inv p := Prod.ext (P.initHistory_appendHistory p.1 p.2) (P.lastDist_appendHistory p.1 p.2)
  right_inv h := P.appendHistory_initHistory_lastDist h
@[simp] lemma appendHistoryEquiv_apply (t : Fin T) (p : P.DistHistory t.castSucc × P.DistElem t) :
    P.appendHistoryEquiv t p = P.appendHistory p.1 p.2 := rfl
@[simp] lemma appendHistoryEquiv_symm_apply (t : Fin T) (h : P.DistHistory t.succ) :
    (P.appendHistoryEquiv t).symm h = (P.initHistory h, P.lastDist h) := rfl

/-- Homeomorphism `P.DistHistory t.castSucc × P.DistElem t ≃ₜ P.DistHistory t.succ`. -/
def appendHistoryHomeomorph (t : Fin T) :
    P.DistHistory t.castSucc × P.DistElem t ≃ₜ P.DistHistory t.succ where
  toEquiv := P.appendHistoryEquiv t
  continuous_toFun := P.continuous_appendHistory t
  continuous_invFun := (P.continuous_initHistory t).prodMk (P.continuous_lastDist t)
@[simp] lemma appendHistoryHomeomorph_apply (t : Fin T)
    (p : P.DistHistory t.castSucc × P.DistElem t) :
    P.appendHistoryHomeomorph t p = P.appendHistory p.1 p.2 := rfl
@[simp] lemma appendHistoryHomeomorph_symm_apply (t : Fin T) (h : P.DistHistory t.succ) :
    (P.appendHistoryHomeomorph t).symm h = (P.initHistory h, P.lastDist h) := rfl

/-- Measurable equivalence `P.DistHistory t.castSucc × P.DistElem t ≃ᵐ P.DistHistory t.succ`. -/
def appendHistoryMeasurableEquiv (t : Fin T) :
    P.DistHistory t.castSucc × P.DistElem t ≃ᵐ P.DistHistory t.succ where
  toEquiv := P.appendHistoryEquiv t
  measurable_toFun := P.measurable_appendHistory t
  measurable_invFun := (P.measurable_initHistory t).prodMk (P.measurable_lastDist t)
@[simp] lemma appendHistoryMeasurableEquiv_apply (t : Fin T)
    (p : P.DistHistory t.castSucc × P.DistElem t) :
    P.appendHistoryMeasurableEquiv t p = P.appendHistory p.1 p.2 := rfl
@[simp] lemma appendHistoryMeasurableEquiv_symm_apply (t : Fin T) (h : P.DistHistory t.succ) :
    (P.appendHistoryMeasurableEquiv t).symm h = (P.initHistory h, P.lastDist h) := rfl

/-- `P.CtrlElem t`, `P.DistElem t`, and `P.DistHistory k` are Borel spaces. -/
theorem borelSpace_ctrlElem (t : Fin T) : BorelSpace (P.CtrlElem t) := inferInstance
theorem borelSpace_distElem (t : Fin T) : BorelSpace (P.DistElem t) := inferInstance
theorem borelSpace_distHistory (k : Fin (T + 1)) : BorelSpace (P.DistHistory k) := inferInstance

/-! ### Standing Compactness and Continuity Regularity -/

/-- Standing regularity conditions on a finite-horizon stochastic optimal control problem: nonempty
compact control sets $\mathcal{U}_t$, nonempty compact disturbance sets $\Xi_t$, and jointly
continuous stage costs $f_t$, terminal cost $f_{T+1}$, and transition mappings $F_t$. -/
def IsCompactContinuousProblem (P : StochasticControlProblem T) : Prop :=
  (∀ t : Fin T, (P.ctrlSet t).Nonempty) ∧ (∀ t : Fin T, IsCompact (P.ctrlSet t)) ∧
  (∀ t : Fin T, (P.distSet t).Nonempty) ∧ (∀ t : Fin T, IsCompact (P.distSet t)) ∧
  (∀ t : Fin T, Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
    P.stageCost t q.1 q.2.1 q.2.2)) ∧ Continuous P.terminalCost ∧
  (∀ t : Fin T, Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
    P.transition t q.1 q.2.1 q.2.2))

lemma isCompactContinuousProblem_def (P : StochasticControlProblem T) :
    P.IsCompactContinuousProblem =
      ((∀ t : Fin T, (P.ctrlSet t).Nonempty) ∧ (∀ t : Fin T, IsCompact (P.ctrlSet t)) ∧
      (∀ t : Fin T, (P.distSet t).Nonempty) ∧ (∀ t : Fin T, IsCompact (P.distSet t)) ∧
      (∀ t : Fin T, Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
        P.stageCost t q.1 q.2.1 q.2.2)) ∧ Continuous P.terminalCost ∧
      (∀ t : Fin T, Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
        P.transition t q.1 q.2.1 q.2.2))) := rfl

@[simp, grind =] lemma isCompactContinuousProblem_iff {P : StochasticControlProblem T} :
    P.IsCompactContinuousProblem ↔
      (∀ t : Fin T, (P.ctrlSet t).Nonempty) ∧ (∀ t : Fin T, IsCompact (P.ctrlSet t)) ∧
      (∀ t : Fin T, (P.distSet t).Nonempty) ∧ (∀ t : Fin T, IsCompact (P.distSet t)) ∧
      (∀ t : Fin T, Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
        P.stageCost t q.1 q.2.1 q.2.2)) ∧ Continuous P.terminalCost ∧
      (∀ t : Fin T, Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
        P.transition t q.1 q.2.1 q.2.2)) := Iff.rfl

namespace IsCompactContinuousProblem
variable {P}
lemma nonempty_ctrlSet (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    (P.ctrlSet t).Nonempty := hP.1 t
lemma isCompact_ctrlSet (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    IsCompact (P.ctrlSet t) := hP.2.1 t
lemma nonempty_distSet (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    (P.distSet t).Nonempty := hP.2.2.1 t
lemma isCompact_distSet (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    IsCompact (P.distSet t) := hP.2.2.2.1 t
lemma continuous_stageCost (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      P.stageCost t q.1 q.2.1 q.2.2) := hP.2.2.2.2.1 t
lemma continuous_terminalCost (hP : P.IsCompactContinuousProblem) :
    Continuous P.terminalCost := hP.2.2.2.2.2.1
lemma continuous_transition (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      P.transition t q.1 q.2.1 q.2.2) := hP.2.2.2.2.2.2 t
lemma isClosed_ctrlSet (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    IsClosed (P.ctrlSet t) := (hP.isCompact_ctrlSet t).isClosed
lemma isClosed_distSet (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    IsClosed (P.distSet t) := (hP.isCompact_distSet t).isClosed
lemma compactSpace_ctrlElem (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    CompactSpace (P.CtrlElem t) := isCompact_iff_compactSpace.mp (hP.isCompact_ctrlSet t)
lemma nonempty_ctrlElem (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    Nonempty (P.CtrlElem t) := (hP.nonempty_ctrlSet t).to_subtype
lemma polishSpace_ctrlElem (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    PolishSpace (P.CtrlElem t) := (hP.isClosed_ctrlSet t).polishSpace
lemma compactSpace_distElem (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    CompactSpace (P.DistElem t) := isCompact_iff_compactSpace.mp (hP.isCompact_distSet t)
lemma nonempty_distElem (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    Nonempty (P.DistElem t) := (hP.nonempty_distSet t).to_subtype
lemma polishSpace_distElem (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    PolishSpace (P.DistElem t) := (hP.isClosed_distSet t).polishSpace
lemma compactSpace_distHistory (hP : P.IsCompactContinuousProblem) (k : Fin (T + 1)) :
    CompactSpace (P.DistHistory k) := by
  have : ∀ s : Fin k.1, CompactSpace (P.DistElem (P.distIndex k s)) :=
    fun s ↦ hP.compactSpace_distElem (P.distIndex k s)
  exact Pi.compactSpace
lemma nonempty_distHistory (hP : P.IsCompactContinuousProblem) (k : Fin (T + 1)) :
    Nonempty (P.DistHistory k) := ⟨fun s ↦ (hP.nonempty_distElem (P.distIndex k s)).some⟩
lemma polishSpace_distHistory (hP : P.IsCompactContinuousProblem) (k : Fin (T + 1)) :
    PolishSpace (P.DistHistory k) := by
  have : ∀ s : Fin k.1, PolishSpace (P.DistElem (P.distIndex k s)) :=
    fun s ↦ hP.polishSpace_distElem (P.distIndex k s)
  infer_instance
lemma measurable_stageCost (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    Measurable (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      P.stageCost t q.1 q.2.1 q.2.2) := (hP.continuous_stageCost t).measurable
lemma measurable_terminalCost (hP : P.IsCompactContinuousProblem) :
    Measurable P.terminalCost := hP.continuous_terminalCost.measurable
lemma measurable_transition (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    Measurable (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      P.transition t q.1 q.2.1 q.2.2) := (hP.continuous_transition t).measurable
end IsCompactContinuousProblem

/-! ### Policy Classes, Rollout Dynamics, and Risk-Neutral Optimal Control -/

/-- Non-randomized Borel-measurable feedback policy $\pi_t(x_t, \xi_{[t-1]}) \in \mathcal{U}_t$. -/
def PurePolicy (P : StochasticControlProblem T) : Type _ :=
  {π : ∀ t : Fin T, P.StateSpace t.castSucc × P.DistHistory t.castSucc → P.CtrlElem t //
    ∀ t, Measurable (π t)}

lemma purePolicy_def (P : StochasticControlProblem T) :
    P.PurePolicy =
      {π : ∀ t : Fin T, P.StateSpace t.castSucc × P.DistHistory t.castSucc → P.CtrlElem t //
        ∀ t, Measurable (π t)} := rfl

namespace PurePolicy
variable {P}
instance instDFunLike : DFunLike P.PurePolicy (Fin T)
    (fun t ↦ P.StateSpace t.castSucc × P.DistHistory t.castSucc → P.CtrlElem t) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
@[ext] theorem ext {π₁ π₂ : P.PurePolicy} (h : ∀ t x hξ, π₁ t (x, hξ) = π₂ t (x, hξ)) : π₁ = π₂ :=
  Subtype.ext (funext fun t ↦ funext fun ⟨x, hξ⟩ ↦ h t x hξ)
/-- Evaluate a pure policy `π` at stage `t`, state `x`, and disturbance history `h`. -/
def apply (π : P.PurePolicy) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) : P.CtrlElem t := π t (x, h)
@[simp, grind =] lemma apply_eq (π : P.PurePolicy) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) : π.apply t x h = π t (x, h) := rfl
@[fun_prop] theorem measurable (π : P.PurePolicy) (t : Fin T) : Measurable (π t) := π.2 t
/-- Constant pure policy choosing `u t` regardless of state and disturbance history. -/
def const (u : ∀ t : Fin T, P.CtrlElem t) : P.PurePolicy :=
  ⟨fun t _ ↦ u t, fun _ ↦ measurable_const⟩
@[simp, grind =] lemma const_apply (u : ∀ t : Fin T, P.CtrlElem t) (t : Fin T)
    (p : P.StateSpace t.castSucc × P.DistHistory t.castSucc) : const u t p = u t := rfl
theorem nonempty_of_ctrlElem (hu : ∀ t : Fin T, Nonempty (P.CtrlElem t)) : Nonempty P.PurePolicy :=
  ⟨const fun t ↦ (hu t).some⟩
end PurePolicy

/-- Pure policy depending solely on the disturbance history $\eta_t(\xi_{[t-1]}) \in
\mathcal{U}_t$. -/
def HistoryPolicy (P : StochasticControlProblem T) : Type _ :=
  {η : ∀ t : Fin T, P.DistHistory t.castSucc → P.CtrlElem t // ∀ t, Measurable (η t)}

lemma historyPolicy_def (P : StochasticControlProblem T) :
    P.HistoryPolicy =
      {η : ∀ t : Fin T, P.DistHistory t.castSucc → P.CtrlElem t // ∀ t, Measurable (η t)} := rfl

namespace HistoryPolicy
variable {P}
instance instDFunLike : DFunLike P.HistoryPolicy (Fin T)
    (fun t ↦ P.DistHistory t.castSucc → P.CtrlElem t) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
@[ext] theorem ext {η₁ η₂ : P.HistoryPolicy} (h : ∀ t hξ, η₁ t hξ = η₂ t hξ) : η₁ = η₂ :=
  Subtype.ext (funext fun t ↦ funext fun hξ ↦ h t hξ)
@[fun_prop] theorem measurable (η : P.HistoryPolicy) (t : Fin T) : Measurable (η t) := η.2 t
/-- Lift a history-only policy `η` to a general pure policy ignoring the current state `x`. -/
def toPurePolicy (η : P.HistoryPolicy) : P.PurePolicy :=
  ⟨fun t p ↦ η t p.2, fun t ↦ (η.measurable t).comp measurable_snd⟩
@[simp, grind =] lemma toPurePolicy_apply (η : P.HistoryPolicy) (t : Fin T)
    (p : P.StateSpace t.castSucc × P.DistHistory t.castSucc) :
    η.toPurePolicy t p = η t p.2 := rfl
end HistoryPolicy

/-- Pure Markov feedback policy $\kappa_t(x_t) \in \mathcal{U}_t$ depending solely on the state. -/
def MarkovPolicy (P : StochasticControlProblem T) : Type _ :=
  {κ : ∀ t : Fin T, P.StateSpace t.castSucc → P.CtrlElem t // ∀ t, Measurable (κ t)}

lemma markovPolicy_def (P : StochasticControlProblem T) :
    P.MarkovPolicy =
      {κ : ∀ t : Fin T, P.StateSpace t.castSucc → P.CtrlElem t // ∀ t, Measurable (κ t)} := rfl

namespace MarkovPolicy
variable {P}
instance instDFunLike : DFunLike P.MarkovPolicy (Fin T)
    (fun t ↦ P.StateSpace t.castSucc → P.CtrlElem t) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
@[ext] theorem ext {κ₁ κ₂ : P.MarkovPolicy} (h : ∀ t x, κ₁ t x = κ₂ t x) : κ₁ = κ₂ :=
  Subtype.ext (funext fun t ↦ funext fun x ↦ h t x)
@[fun_prop] theorem measurable (κ : P.MarkovPolicy) (t : Fin T) : Measurable (κ t) := κ.2 t
/-- Lift a Markov policy `κ` to a general pure policy ignoring the disturbance history `h`. -/
def toPurePolicy (κ : P.MarkovPolicy) : P.PurePolicy :=
  ⟨fun t p ↦ κ t p.1, fun t ↦ (κ.measurable t).comp measurable_fst⟩
@[simp, grind =] lemma toPurePolicy_apply (κ : P.MarkovPolicy) (t : Fin T)
    (p : P.StateSpace t.castSucc × P.DistHistory t.castSucc) :
    κ.toPurePolicy t p = κ t p.1 := rfl
end MarkovPolicy

/-- Randomized Borel-measurable policy $\mu_t(x_t, \xi_{[t-1]}) \in \mathcal{P}(\mathcal{U}_t)$. -/
def RandomizedPolicy (P : StochasticControlProblem T) : Type _ :=
  {μ : ∀ t : Fin T,
    P.StateSpace t.castSucc × P.DistHistory t.castSucc → ProbabilityMeasure (P.CtrlElem t) //
    ∀ t, Measurable (μ t)}

lemma randomizedPolicy_def (P : StochasticControlProblem T) :
    P.RandomizedPolicy =
      {μ : ∀ t : Fin T,
        P.StateSpace t.castSucc × P.DistHistory t.castSucc → ProbabilityMeasure (P.CtrlElem t) //
        ∀ t, Measurable (μ t)} := rfl

namespace RandomizedPolicy
variable {P}
instance instDFunLike : DFunLike P.RandomizedPolicy (Fin T)
    (fun t ↦ P.StateSpace t.castSucc × P.DistHistory t.castSucc →
      ProbabilityMeasure (P.CtrlElem t)) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
@[ext] theorem ext {μ₁ μ₂ : P.RandomizedPolicy} (h : ∀ t x hξ, μ₁ t (x, hξ) = μ₂ t (x, hξ)) :
    μ₁ = μ₂ := Subtype.ext (funext fun t ↦ funext fun ⟨x, hξ⟩ ↦ h t x hξ)
@[fun_prop] theorem measurable (μ : P.RandomizedPolicy) (t : Fin T) : Measurable (μ t) := μ.2 t
end RandomizedPolicy

/-- Embed a pure policy as a Dirac-valued randomized policy. -/
noncomputable def PurePolicy.toRandomizedPolicy {P : StochasticControlProblem T}
    (π : P.PurePolicy) : P.RandomizedPolicy :=
  ⟨fun t p ↦ ⟨Measure.dirac (π t p), Measure.dirac.isProbabilityMeasure⟩,
    fun t ↦ Measure.measurable_dirac.subtype_mk.comp (π.measurable t)⟩

@[simp, grind =] lemma PurePolicy.toRandomizedPolicy_apply {P : StochasticControlProblem T}
    (π : P.PurePolicy) (t : Fin T) (p : P.StateSpace t.castSucc × P.DistHistory t.castSucc) :
    π.toRandomizedPolicy t p = ⟨Measure.dirac (π t p), Measure.dirac.isProbabilityMeasure⟩ := rfl

/-- State trajectory $x_k(\xi_{[k-1]})$ generated by a pure policy `π` from `x₁`. -/
def rolloutState (π : P.PurePolicy) (x₁ : P.StateSpace 0) :
    ∀ k : Fin (T + 1), P.DistHistory k → P.StateSpace k :=
  Fin.induction (fun _ ↦ x₁) fun t prev h ↦
    P.transition t (prev (P.initHistory h))
      (π t (prev (P.initHistory h), P.initHistory h)) (P.lastDist h).1

@[simp, grind =] lemma rolloutState_zero (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (h : P.DistHistory 0) : P.rolloutState π x₁ 0 h = x₁ := by simp [rolloutState]

@[simp, grind =] lemma rolloutState_succ (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T)
    (h : P.DistHistory t.succ) :
    P.rolloutState π x₁ t.succ h =
      P.transition t (P.rolloutState π x₁ t.castSucc (P.initHistory h))
        (π t (P.rolloutState π x₁ t.castSucc (P.initHistory h), P.initHistory h))
        (P.lastDist h).1 := by simp [rolloutState]

/-- Stage-`t` control $u_t(\xi_{[t-1]}) = \pi_t(x_t(\xi_{[t-1]}), \xi_{[t-1]})$. -/
def rolloutCtrl (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T)
    (h : P.DistHistory t.castSucc) : P.CtrlElem t := π t (P.rolloutState π x₁ t.castSucc h, h)

lemma rolloutCtrl_def (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T) :
    P.rolloutCtrl π x₁ t = fun h ↦ π t (P.rolloutState π x₁ t.castSucc h, h) := rfl

lemma rolloutState_succ_truncate (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T)
    (ξ : P.DistHistory (Fin.last T)) :
    P.rolloutState π x₁ t.succ (P.truncateHistory (k := t.succ) ξ) =
      P.transition t (P.rolloutState π x₁ t.castSucc (P.truncateHistory (k := t.castSucc) ξ))
        (P.rolloutCtrl π x₁ t (P.truncateHistory (k := t.castSucc) ξ)).1 (ξ t).1 := by
  rw [rolloutState_succ]; rfl

/-- Pathwise total cost $\sum_{t=1}^T f_t(x_t, u_t, \xi_t) + f_{T+1}(x_{T+1})$. -/
def totalCost (π : P.PurePolicy) (x₁ : P.StateSpace 0) (ξ : P.DistHistory (Fin.last T)) : ℝ :=
  (∑ t : Fin T,
    P.stageCost t (P.rolloutState π x₁ t.castSucc (P.truncateHistory (k := t.castSucc) ξ))
      (P.rolloutCtrl π x₁ t (P.truncateHistory (k := t.castSucc) ξ)).1 (ξ t).1) +
    P.terminalCost (P.rolloutState π x₁ (Fin.last T) ξ)

lemma totalCost_def (π : P.PurePolicy) (x₁ : P.StateSpace 0) :
    P.totalCost π x₁ = fun ξ ↦
      (∑ t : Fin T,
        P.stageCost t (P.rolloutState π x₁ t.castSucc (P.truncateHistory (k := t.castSucc) ξ))
          (P.rolloutCtrl π x₁ t (P.truncateHistory (k := t.castSucc) ξ)).1 (ξ t).1) +
        P.terminalCost (P.rolloutState π x₁ (Fin.last T) ξ) := rfl

/-- Under measurable transitions, the rollout state map is measurable at every stage `k`. -/
theorem measurable_rolloutState
    (htrans : ∀ t : Fin T, Measurable (fun q : P.StateSpace t.castSucc ×
      P.CtrlSpace t × P.DistSpace t ↦ P.transition t q.1 q.2.1 q.2.2))
    (π : P.PurePolicy) (x₁ : P.StateSpace 0) (k : Fin (T + 1)) :
    Measurable (P.rolloutState π x₁ k) := by
  induction k using Fin.induction with
  | zero =>
      have heq : P.rolloutState π x₁ 0 = fun _ ↦ x₁ := funext (P.rolloutState_zero π x₁)
      rw [heq]; exact measurable_const
  | succ t ih =>
      have hinit := ih.comp (P.measurable_initHistory t)
      have hctrl := measurable_subtype_coe.comp
        ((π.measurable t).comp (hinit.prodMk (P.measurable_initHistory t)))
      have hdist := measurable_subtype_coe.comp (P.measurable_lastDist t)
      have heq : P.rolloutState π x₁ t.succ = fun h ↦
          P.transition t (P.rolloutState π x₁ t.castSucc (P.initHistory h))
            (π t (P.rolloutState π x₁ t.castSucc (P.initHistory h), P.initHistory h)).1
            (P.lastDist h).1 := funext (P.rolloutState_succ π x₁ t)
      rw [heq]; exact (htrans t).comp (hinit.prodMk (hctrl.prodMk hdist))

/-- Under measurable transitions, the rollout stage control is measurable at every stage `t`. -/
theorem measurable_rolloutCtrl
    (htrans : ∀ t : Fin T, Measurable (fun q : P.StateSpace t.castSucc ×
      P.CtrlSpace t × P.DistSpace t ↦ P.transition t q.1 q.2.1 q.2.2))
    (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T) :
    Measurable (P.rolloutCtrl π x₁ t) :=
  (π.measurable t).comp ((P.measurable_rolloutState htrans π x₁ t.castSucc).prodMk measurable_id)

/-- Under measurable transitions and costs, the pathwise total cost is measurable. -/
theorem measurable_totalCost
    (htrans : ∀ t : Fin T, Measurable (fun q : P.StateSpace t.castSucc ×
      P.CtrlSpace t × P.DistSpace t ↦ P.transition t q.1 q.2.1 q.2.2))
    (hcost : ∀ t : Fin T, Measurable (fun q : P.StateSpace t.castSucc ×
      P.CtrlSpace t × P.DistSpace t ↦ P.stageCost t q.1 q.2.1 q.2.2))
    (hterm : Measurable P.terminalCost) (π : P.PurePolicy) (x₁ : P.StateSpace 0) :
    Measurable (P.totalCost π x₁) := by
  refine Measurable.add (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
    (hterm.comp ((P.measurable_rolloutState htrans π x₁ (Fin.last T)).comp
      (P.measurable_truncateHistory (Fin.last T))))
  have htr := P.measurable_truncateHistory t.castSucc
  have hx := (P.measurable_rolloutState htrans π x₁ t.castSucc).comp htr
  have hu := measurable_subtype_coe.comp ((P.measurable_rolloutCtrl htrans π x₁ t).comp htr)
  have hξ : Measurable (fun ξ : P.DistHistory (Fin.last T) ↦ (ξ t).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply (⟨t.1, t.2⟩ : Fin (Fin.last T).1))
  exact (hcost t).comp (hx.prodMk (hu.prodMk hξ))

private def reachableStateSet (P : StochasticControlProblem T) (x₁ : P.StateSpace 0) :
    ∀ k : Fin (T + 1), Set (P.StateSpace k) :=
  Fin.induction {x₁} fun t K ↦
    (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      P.transition t q.1 q.2.1 q.2.2) '' (K ×ˢ (P.ctrlSet t ×ˢ P.distSet t))

private lemma isCompact_reachableStateSet (hP : P.IsCompactContinuousProblem)
    (x₁ : P.StateSpace 0) (k : Fin (T + 1)) : IsCompact (P.reachableStateSet x₁ k) := by
  induction k using Fin.induction with
  | zero => simp [reachableStateSet]
  | succ t ih =>
      simp only [reachableStateSet, Fin.induction_succ]
      exact (ih.prod ((hP.isCompact_ctrlSet t).prod (hP.isCompact_distSet t))).image
        (hP.continuous_transition t)

private lemma rolloutState_mem_reachableStateSet (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (k : Fin (T + 1)) (h : P.DistHistory k) :
    P.rolloutState π x₁ k h ∈ P.reachableStateSet x₁ k := by
  induction k using Fin.induction with
  | zero => simp [reachableStateSet]
  | succ t ih =>
      simp only [rolloutState_succ, reachableStateSet, Fin.induction_succ]
      exact ⟨(P.rolloutState π x₁ t.castSucc (P.initHistory h),
        (π t (P.rolloutState π x₁ t.castSucc (P.initHistory h), P.initHistory h)).1,
        (P.lastDist h).1), ⟨ih (P.initHistory h), (π t _).2, (P.lastDist h).2⟩, rfl⟩

private lemma stageCost_bound_reachable (hP : P.IsCompactContinuousProblem)
    (x₁ : P.StateSpace 0) (t : Fin T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ P.reachableStateSet x₁ t.castSucc,
      ∀ (u : P.CtrlElem t) (ξ : P.DistElem t), |P.stageCost t x u.1 ξ.1| ≤ C := by
  let π₀ := PurePolicy.const fun s ↦ (hP.nonempty_ctrlElem s).some
  let S := P.reachableStateSet x₁ t.castSucc ×ˢ (P.ctrlSet t ×ˢ P.distSet t)
  have hS_ne : S.Nonempty := ⟨(P.rolloutState π₀ x₁ t.castSucc
    (hP.nonempty_distHistory t.castSucc).some, (hP.nonempty_ctrlElem t).some.1,
    (hP.nonempty_distElem t).some.1), P.rolloutState_mem_reachableStateSet π₀ x₁ t.castSucc _,
    (hP.nonempty_ctrlElem t).some.2, (hP.nonempty_distElem t).some.2⟩
  obtain ⟨q, -, hq⟩ := ((P.isCompact_reachableStateSet hP x₁ t.castSucc).prod
    ((hP.isCompact_ctrlSet t).prod (hP.isCompact_distSet t))).exists_isMaxOn hS_ne
    ((hP.continuous_stageCost t).abs.continuousOn)
  exact ⟨max |P.stageCost t q.1 q.2.1 q.2.2| 0, le_max_right _ _,
    fun x hx u ξ ↦ (isMaxOn_iff.mp hq (x, u.1, ξ.1) ⟨hx, u.2, ξ.2⟩).trans (le_max_left _ _)⟩

/-- Under `IsCompactContinuousProblem`, the pathwise total cost is uniformly bounded over all pure
policies and disturbance trajectories for a given initial state `x₁`. -/
theorem exists_abs_totalCost_le (hP : P.IsCompactContinuousProblem) (x₁ : P.StateSpace 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (π : P.PurePolicy) (ξ : P.DistHistory (Fin.last T)),
      |P.totalCost π x₁ ξ| ≤ M := by
  choose C hC0 hC using P.stageCost_bound_reachable hP x₁
  let π₀ := PurePolicy.const fun s ↦ (hP.nonempty_ctrlElem s).some
  have hK_ne : (P.reachableStateSet x₁ (Fin.last T)).Nonempty :=
    ⟨P.rolloutState π₀ x₁ (Fin.last T) (hP.nonempty_distHistory (Fin.last T)).some,
      P.rolloutState_mem_reachableStateSet _ x₁ (Fin.last T) _⟩
  obtain ⟨xm, -, hxm⟩ := (P.isCompact_reachableStateSet hP x₁ (Fin.last T)).exists_isMaxOn hK_ne
    (hP.continuous_terminalCost.abs.continuousOn)
  refine ⟨(∑ t : Fin T, C t) + max |P.terminalCost xm| 0,
    add_nonneg (Finset.sum_nonneg fun t _ ↦ hC0 t) (le_max_right _ _), fun π ξ ↦ ?_⟩
  exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ ↦ hC t _ (P.rolloutState_mem_reachableStateSet π x₁ t.castSucc _)
      _ _)) ((isMaxOn_iff.mp hxm _ (P.rolloutState_mem_reachableStateSet π x₁ (Fin.last T) ξ)).trans
      (le_max_left _ _)))

/-- Under `IsCompactContinuousProblem`, the pathwise total cost is integrable with respect to any
probability measure on full disturbance histories. -/
theorem integrable_totalCost (hP : P.IsCompactContinuousProblem) (π : P.PurePolicy)
    (x₁ : P.StateSpace 0) (P₀ : ProbabilityMeasure (P.DistHistory (Fin.last T))) :
    Integrable (P.totalCost π x₁) (P₀ : Measure (P.DistHistory (Fin.last T))) := by
  obtain ⟨M, _, hM⟩ := P.exists_abs_totalCost_le hP x₁
  have hmeas := P.measurable_totalCost hP.measurable_transition hP.measurable_stageCost
    hP.measurable_terminalCost π x₁
  exact Integrable.of_bound hmeas.aestronglyMeasurable M
    (ae_of_all _ fun ξ ↦ by simpa only [Real.norm_eq_abs] using hM π ξ)

/-- Risk-neutral expected cost $\mathbb{E}^{\pi}[Z^\pi]$ under a disturbance law `P₀`. -/
noncomputable def riskNeutralExpectedCost (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (P₀ : ProbabilityMeasure (P.DistHistory (Fin.last T))) : ℝ :=
  ∫ ξ, P.totalCost π x₁ ξ ∂(P₀ : Measure (P.DistHistory (Fin.last T)))

/-- Definitional unfolding of `riskNeutralExpectedCost`. -/
lemma riskNeutralExpectedCost_def (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (P₀ : ProbabilityMeasure (P.DistHistory (Fin.last T))) :
    P.riskNeutralExpectedCost π x₁ P₀ =
      ∫ ξ, P.totalCost π x₁ ξ ∂(P₀ : Measure (P.DistHistory (Fin.last T))) := rfl

/-- Risk-neutral optimal control value $\inf_{\pi \in \Pi} \mathbb{E}^\pi[Z^\pi]$ under `P₀`. -/
noncomputable def riskNeutralOptValue (x₁ : P.StateSpace 0)
    (P₀ : ProbabilityMeasure (P.DistHistory (Fin.last T))) : ℝ :=
  sInf ((fun π : P.PurePolicy ↦ P.riskNeutralExpectedCost π x₁ P₀) '' Set.univ)

/-- Under `IsCompactContinuousProblem`, the set of risk-neutral expected costs over all pure
policies is bounded below. -/
theorem bddBelow_riskNeutralExpectedCost (hP : P.IsCompactContinuousProblem)
    (x₁ : P.StateSpace 0) (P₀ : ProbabilityMeasure (P.DistHistory (Fin.last T))) :
    BddBelow ((fun π : P.PurePolicy ↦ P.riskNeutralExpectedCost π x₁ P₀) '' Set.univ) := by
  obtain ⟨M, _, hM⟩ := P.exists_abs_totalCost_le hP x₁
  refine ⟨-M, fun _ ⟨π, _, hπ⟩ ↦ hπ ▸ neg_le_of_abs_le (abs_integral_le_integral_abs.trans
    ((integral_mono (P.integrable_totalCost hP π x₁ P₀).abs (integrable_const M)
      (fun ξ ↦ hM π ξ)).trans_eq (by simp [probReal_univ])))⟩

/-- Product probability law $\bigotimes_{t=1}^T P_t$ on full disturbance trajectories. -/
noncomputable def prodDistLaw (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) :
    ProbabilityMeasure (P.DistHistory (Fin.last T)) :=
  ⟨Measure.pi fun s : Fin T ↦ (Pₘ s : Measure (P.DistElem s)), inferInstance⟩

end StochasticControlProblem

section RiskNeutralReductions

open StochasticControlProblem

/-- For any pure policy `π` and initial state `x₁`, assuming measurable transitions, there exists a
history-only policy `η` generating the identical rollout states, stage controls, total cost, and
risk-neutral expected cost under every disturbance law. -/
theorem exists_historyPolicy_trajectory_and_cost_eq {T : ℕ} {P : StochasticControlProblem T}
    (htrans : ∀ t : Fin T, Measurable (fun q : P.StateSpace t.castSucc ×
      P.CtrlSpace t × P.DistSpace t ↦ P.transition t q.1 q.2.1 q.2.2))
    (x₁ : P.StateSpace 0) (π : P.PurePolicy) :
    ∃ η : P.HistoryPolicy,
      (∀ (k : Fin (T + 1)) (h : P.DistHistory k),
        P.rolloutState η.toPurePolicy x₁ k h = P.rolloutState π x₁ k h) ∧
      (∀ (t : Fin T) (h : P.DistHistory t.castSucc),
        P.rolloutCtrl η.toPurePolicy x₁ t h = P.rolloutCtrl π x₁ t h) ∧
      (∀ ξ : P.DistHistory (Fin.last T),
        P.totalCost η.toPurePolicy x₁ ξ = P.totalCost π x₁ ξ) ∧
      (∀ P₀ : ProbabilityMeasure (P.DistHistory (Fin.last T)),
        P.riskNeutralExpectedCost η.toPurePolicy x₁ P₀ = P.riskNeutralExpectedCost π x₁ P₀) := by
  let η : P.HistoryPolicy := ⟨P.rolloutCtrl π x₁, P.measurable_rolloutCtrl htrans π x₁⟩
  have hstate (k : Fin (T + 1)) (h : P.DistHistory k) :
      P.rolloutState η.toPurePolicy x₁ k h = P.rolloutState π x₁ k h := by
    induction k using Fin.induction with
    | zero => simp only [rolloutState_zero]
    | succ t ih => simp only [rolloutState_succ]; rw [ih (P.initHistory h)]; rfl
  have hctrl (t : Fin T) (h : P.DistHistory t.castSucc) :
      P.rolloutCtrl η.toPurePolicy x₁ t h = P.rolloutCtrl π x₁ t h := rfl
  have hcost (ξ : P.DistHistory (Fin.last T)) :
      P.totalCost η.toPurePolicy x₁ ξ = P.totalCost π x₁ ξ := by
    simp only [totalCost_def, hstate, hctrl]
  exact ⟨η, hstate, hctrl, hcost, fun P₀ ↦ by simp only [riskNeutralExpectedCost, hcost]⟩

/-- Infimizing risk-neutral expected cost over `HistoryPolicy` equals infimizing over `PurePolicy`
under measurable transitions. -/
theorem sInf_historyPolicy_eq_sInf_purePolicy {T : ℕ} {P : StochasticControlProblem T}
    (htrans : ∀ t : Fin T, Measurable (fun q : P.StateSpace t.castSucc ×
      P.CtrlSpace t × P.DistSpace t ↦ P.transition t q.1 q.2.1 q.2.2))
    (x₁ : P.StateSpace 0) (P₀ : ProbabilityMeasure (P.DistHistory (Fin.last T))) :
    sInf ((fun η : P.HistoryPolicy ↦
      P.riskNeutralExpectedCost η.toPurePolicy x₁ P₀) '' Set.univ) =
      P.riskNeutralOptValue x₁ P₀ := by
  refine congrArg sInf (Set.ext fun y ↦ ⟨fun ⟨η, _, hy⟩ ↦ ⟨η.toPurePolicy, mem_univ _, hy⟩, ?_⟩)
  rintro ⟨π, -, rfl⟩
  obtain ⟨η, -, -, -, hcost⟩ := exists_historyPolicy_trajectory_and_cost_eq htrans x₁ π
  exact ⟨η, mem_univ _, hcost P₀⟩

private noncomputable def markovStageObj {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (t : Fin T)
    (Wnext : P.StateSpace t.succ → ℝ) (x : P.StateSpace t.castSucc) (u : P.CtrlElem t) : ℝ :=
  ∫ ξ : P.DistElem t, P.stageCost t x u.1 ξ.1 + Wnext (P.transition t x u.1 ξ.1)
    ∂(Pₘ t : Measure (P.DistElem t))

private noncomputable def markovValueFun {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) :
    ∀ k : Fin (T + 1), P.StateSpace k → ℝ :=
  Fin.reverseInduction P.terminalCost fun t Wnext x ↦
    sInf ((fun u : P.CtrlElem t ↦ markovStageObj P Pₘ t Wnext x u) '' Set.univ)

private lemma markovValueFun_last {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (x : P.StateSpace (Fin.last T)) :
    markovValueFun P Pₘ (Fin.last T) x = P.terminalCost x := by simp [markovValueFun]

private lemma markovValueFun_castSucc {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (t : Fin T)
    (x : P.StateSpace t.castSucc) :
    markovValueFun P Pₘ t.castSucc x =
      sInf ((fun u : P.CtrlElem t ↦
        markovStageObj P Pₘ t (markovValueFun P Pₘ t.succ) x u) '' Set.univ) := by
  simp only [markovValueFun, Fin.reverseInduction_castSucc]

private lemma continuous_markovStageObj {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t))
    (t : Fin T) {Wnext : P.StateSpace t.succ → ℝ} (hW : Continuous Wnext) :
    Continuous (fun p : P.StateSpace t.castSucc × P.CtrlElem t ↦
      markovStageObj P Pₘ t Wnext p.1 p.2) := by
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have hin : Continuous (fun q : (P.StateSpace t.castSucc × P.CtrlElem t) × P.DistElem t ↦
      (q.1.1, q.1.2.1, q.2.1)) :=
    continuous_fst.fst.prodMk ((continuous_subtype_val.comp continuous_fst.snd).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact (continuous_integral_parametric (((hP.continuous_stageCost t).comp hin).add
    (hW.comp ((hP.continuous_transition t).comp hin)))).comp (continuous_const.prodMk continuous_id)

private lemma continuous_markovValueFun {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t))
    (k : Fin (T + 1)) : Continuous (markovValueFun P Pₘ k) := by
  induction k using Fin.reverseInduction with
  | last => rw [markovValueFun, Fin.reverseInduction_last]; exact hP.continuous_terminalCost
  | cast t ih =>
      have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
      have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
      rw [markovValueFun, Fin.reverseInduction_castSucc]
      exact continuous_sInf_univ_of_continuous
        ((continuous_markovStageObj hP Pₘ t ih).comp continuous_swap)

private noncomputable def prefixProdLaw {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (k : Fin (T + 1)) :
    ProbabilityMeasure (P.DistHistory k) :=
  ⟨Measure.pi fun s : Fin k.1 ↦ (Pₘ (P.distIndex k s) : Measure _), inferInstance⟩

private lemma measurePreserving_appendHistory {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (t : Fin T) :
    MeasurePreserving (P.appendHistoryMeasurableEquiv t)
      ((prefixProdLaw P Pₘ t.castSucc : Measure (P.DistHistory t.castSucc)).prod
        (Pₘ t : Measure (P.DistElem t)))
      (prefixProdLaw P Pₘ t.succ : Measure (P.DistHistory t.succ)) := by
  refine ⟨(P.appendHistoryMeasurableEquiv t).measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let s' : ∀ j : Fin t.castSucc.1, Set (P.DistElem (P.distIndex t.castSucc j)) :=
    fun j ↦ s j.castSucc
  have hpre : (P.appendHistoryMeasurableEquiv t) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s') ×ˢ (s (Fin.last t.1)) := by
    ext ⟨h, ξ⟩
    simp only [mem_preimage, appendHistoryMeasurableEquiv_apply, mem_univ_pi, mem_prod, s']
    refine ⟨fun H ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨H1, H2⟩ i ↦ ?_⟩
    · simpa only [appendHistory_castSucc] using H j.castSucc
    · simpa only [appendHistory_last] using H (Fin.last t.1)
    · induction i using Fin.lastCases with
      | last => simpa only [appendHistory_last] using H2
      | cast j => simpa only [appendHistory_castSucc] using H1 j
  rw [Measure.map_apply (P.appendHistoryMeasurableEquiv t).measurable (MeasurableSet.univ_pi hs),
    hpre, Measure.prod_prod]
  change (Measure.pi fun s : Fin t.castSucc.1 ↦
      (Pₘ (P.distIndex t.castSucc s) : Measure _)) (Set.univ.pi s') *
      (Pₘ t : Measure (P.DistElem t)) (s (Fin.last t.1)) =
    ∏ i : Fin t.succ.1, (Pₘ (P.distIndex t.succ i) : Measure _) (s i)
  rw [Measure.pi_pi]; erw [Fin.prod_univ_castSucc]; rfl

private noncomputable def stagewisePrefixObj {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (π : P.PurePolicy)
    (x₁ : P.StateSpace 0) (k : Fin (T + 1)) (h : P.DistHistory k) : ℝ :=
  (∑ s : Fin k.1, P.stageCost (P.distIndex k s)
      (P.rolloutState π x₁ (P.distIndex k s).castSucc (P.prefixHistory h s))
      (P.rolloutCtrl π x₁ (P.distIndex k s) (P.prefixHistory h s)).1 (h s).1) +
    markovValueFun P Pₘ k (P.rolloutState π x₁ k h)

private lemma integrable_stagewisePrefixObj {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t))
    (π : P.PurePolicy) (x₁ : P.StateSpace 0) (k : Fin (T + 1))
    (μ : Measure (P.DistHistory k)) [IsFiniteMeasure μ] :
    Integrable (stagewisePrefixObj P Pₘ π x₁ k) μ := by
  have hmeas_sum : Measurable (fun h : P.DistHistory k ↦ ∑ s : Fin k.1,
      P.stageCost (P.distIndex k s)
        (P.rolloutState π x₁ (P.distIndex k s).castSucc (P.prefixHistory h s))
        (P.rolloutCtrl π x₁ (P.distIndex k s) (P.prefixHistory h s)).1 (h s).1) := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    have hp : Measurable (fun h : P.DistHistory k ↦ P.prefixHistory h s) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.1, j.2.trans s.2⟩ : Fin k.1)
    exact (hP.measurable_stageCost (P.distIndex k s)).comp
      (((P.measurable_rolloutState hP.measurable_transition π x₁ _).comp hp).prodMk
        ((measurable_subtype_coe.comp
          ((P.measurable_rolloutCtrl hP.measurable_transition π x₁ _).comp hp)).prodMk
          (measurable_subtype_coe.comp (measurable_pi_apply s))))
  have hmeas_val := (continuous_markovValueFun hP Pₘ k).measurable.comp
    (P.measurable_rolloutState hP.measurable_transition π x₁ k)
  choose C _ hC using P.stageCost_bound_reachable hP x₁
  let π₀ := PurePolicy.const fun s ↦ (hP.nonempty_ctrlElem s).some
  have hK_ne : (P.reachableStateSet x₁ k).Nonempty :=
    ⟨P.rolloutState π₀ x₁ k (hP.nonempty_distHistory k).some,
      P.rolloutState_mem_reachableStateSet _ x₁ k _⟩
  obtain ⟨xm, -, hxm⟩ := (P.isCompact_reachableStateSet hP x₁ k).exists_isMaxOn hK_ne
    (continuous_markovValueFun hP Pₘ k).abs.continuousOn
  refine Integrable.of_bound (hmeas_sum.add hmeas_val).aestronglyMeasurable
    ((∑ s : Fin k.1, C (P.distIndex k s)) + max |markovValueFun P Pₘ k xm| 0)
    (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ ↦ hC (P.distIndex k s) _
      (P.rolloutState_mem_reachableStateSet π x₁ _ _) _ _))
    ((isMaxOn_iff.mp hxm _ (P.rolloutState_mem_reachableStateSet π x₁ k h)).trans
      (le_max_left _ _)))

private lemma stagewisePrefixObj_appendHistory_integral {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t))
    (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T) (h : P.DistHistory t.castSucc) :
    ∫ ξ : P.DistElem t,
        stagewisePrefixObj P Pₘ π x₁ t.succ ((P.appendHistoryMeasurableEquiv t) (h, ξ))
        ∂(Pₘ t : Measure (P.DistElem t)) =
      (∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
          (P.rolloutState π x₁ (P.distIndex t.castSucc s).castSucc (P.prefixHistory h s))
          (P.rolloutCtrl π x₁ (P.distIndex t.castSucc s) (P.prefixHistory h s)).1 (h s).1) +
        markovStageObj P Pₘ t (markovValueFun P Pₘ t.succ)
          (P.rolloutState π x₁ t.castSucc h) (P.rolloutCtrl π x₁ t h) := by
  let c : ℝ := ∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
    (P.rolloutState π x₁ (P.distIndex t.castSucc s).castSucc (P.prefixHistory h s))
    (P.rolloutCtrl π x₁ (P.distIndex t.castSucc s) (P.prefixHistory h s)).1 (h s).1
  have hfun : (fun ξ : P.DistElem t ↦ stagewisePrefixObj P Pₘ π x₁ t.succ
      ((P.appendHistoryMeasurableEquiv t) (h, ξ))) = fun ξ : P.DistElem t ↦ c +
        (P.stageCost t (P.rolloutState π x₁ t.castSucc h) (P.rolloutCtrl π x₁ t h).1 ξ.1 +
          markovValueFun P Pₘ t.succ (P.transition t (P.rolloutState π x₁ t.castSucc h)
            (P.rolloutCtrl π x₁ t h).1 ξ.1)) := by
    ext ξ; dsimp only [stagewisePrefixObj, appendHistoryMeasurableEquiv_apply]
    change (∑ s : Fin (t.1 + 1), _) + _ = _; rw [Fin.sum_univ_castSucc]
    simp only [rolloutState_succ, initHistory_appendHistory, lastDist_appendHistory,
      rolloutCtrl_def, prefixHistory_appendHistory_castSucc, appendHistory_castSucc,
      prefixHistory_appendHistory_last, appendHistory_last]
    have hterm_eq : P.stageCost (P.distIndex t.succ (Fin.last t.1))
        (P.rolloutState π x₁ (P.distIndex t.succ (Fin.last t.1)).castSucc h)
        (π (P.distIndex t.succ (Fin.last t.1))
          (P.rolloutState π x₁ (P.distIndex t.succ (Fin.last t.1)).castSucc h, h)).1 ξ.1 =
        P.stageCost t (P.rolloutState π x₁ t.castSucc h)
          (π t (P.rolloutState π x₁ t.castSucc h, h)).1 ξ.1 := rfl
    rw [hterm_eq]; change c + _ + _ = c + (_ + _); ring
  have hint_tail : Integrable (fun ξ : P.DistElem t ↦
      P.stageCost t (P.rolloutState π x₁ t.castSucc h) (P.rolloutCtrl π x₁ t h).1 ξ.1 +
        markovValueFun P Pₘ t.succ (P.transition t (P.rolloutState π x₁ t.castSucc h)
          (P.rolloutCtrl π x₁ t h).1 ξ.1)) (Pₘ t : Measure (P.DistElem t)) := by
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    have h1 : Continuous (fun ξ : P.DistElem t ↦
        (P.rolloutState π x₁ t.castSucc h, (P.rolloutCtrl π x₁ t h).1, ξ.1)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
    exact (BoundedContinuousFunction.mkOfCompact ⟨_, ((hP.continuous_stageCost t).comp h1).add
      ((continuous_markovValueFun hP Pₘ t.succ).comp
        ((hP.continuous_transition t).comp h1))⟩).integrable _
  rw [hfun, integral_add (integrable_const c) hint_tail, integral_const]
  simp only [probReal_univ, one_smul]; rfl

private lemma integral_stagewisePrefixObj_zero {T : ℕ} {P : StochasticControlProblem T}
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (π : P.PurePolicy)
    (x₁ : P.StateSpace 0) :
    ∫ h, stagewisePrefixObj P Pₘ π x₁ 0 h
        ∂(prefixProdLaw P Pₘ 0 : Measure (P.DistHistory 0)) = markovValueFun P Pₘ 0 x₁ := by
  have hfun : stagewisePrefixObj P Pₘ π x₁ 0 = fun _ ↦ markovValueFun P Pₘ 0 x₁ := by
    ext h; change (∑ s : Fin 0, _) + markovValueFun P Pₘ 0 (P.rolloutState π x₁ 0 h) = _
    rw [Fin.sum_univ_zero, zero_add, rolloutState_zero]
  rw [hfun, integral_const]; simp [probReal_univ]

private lemma integral_stagewisePrefixObj_last {T : ℕ} {P : StochasticControlProblem T}
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) (π : P.PurePolicy)
    (x₁ : P.StateSpace 0) :
    ∫ h, stagewisePrefixObj P Pₘ π x₁ (Fin.last T) h
        ∂(prefixProdLaw P Pₘ (Fin.last T) : Measure (P.DistHistory (Fin.last T))) =
      P.riskNeutralExpectedCost π x₁ (P.prodDistLaw Pₘ) := by
  have hfun : stagewisePrefixObj P Pₘ π x₁ (Fin.last T) = P.totalCost π x₁ := by
    ext ξ; simp only [stagewisePrefixObj, totalCost_def, markovValueFun_last]; congr 1
  rw [hfun]; rfl

/-- **Remark on stagewise-independent product laws**: under `IsCompactContinuousProblem` and a
product disturbance law `P.prodDistLaw Pₘ`, there exists a Borel-measurable Markov policy `κ`
attaining the minimum risk-neutral expected cost over all pure policies `π : P.PurePolicy`,
simultaneously for every initial state `x₁`. -/
theorem exists_optimal_markovPolicy_of_product {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) :
    ∃ κ : P.MarkovPolicy, ∀ (x₁ : P.StateSpace 0) (π : P.PurePolicy),
      P.riskNeutralExpectedCost κ.toPurePolicy x₁ (P.prodDistLaw Pₘ) ≤
        P.riskNeutralExpectedCost π x₁ (P.prodDistLaw Pₘ) := by
  have hstage (t : Fin T) :
      ∃ κt : P.StateSpace t.castSucc → P.CtrlElem t,
        Measurable κt ∧ ∀ x : P.StateSpace t.castSucc,
          IsMinOn (markovStageObj P Pₘ t (markovValueFun P Pₘ t.succ) x) Set.univ (κt x) := by
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
    have : PolishSpace (P.CtrlElem t) := hP.polishSpace_ctrlElem t
    have hcont : Continuous (Function.uncurry
        (markovStageObj P Pₘ t (markovValueFun P Pₘ t.succ))) :=
      continuous_markovStageObj hP Pₘ t (continuous_markovValueFun hP Pₘ t.succ)
    refine Continuous.exists_measurable_isMinOn hcont fun x ↦ ?_
    obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hcont.comp ((continuous_const (y := x)).prodMk continuous_id)).continuousOn
    exact ⟨u, hu⟩
  choose κf hκ_meas hκ_min using hstage
  let κ : P.MarkovPolicy := ⟨κf, hκ_meas⟩
  have hprod_step (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T) :
      Integrable (fun p : P.DistHistory t.castSucc × P.DistElem t ↦
        stagewisePrefixObj P Pₘ π x₁ t.succ ((P.appendHistoryMeasurableEquiv t) p))
        ((prefixProdLaw P Pₘ t.castSucc : Measure (P.DistHistory t.castSucc)).prod
          (Pₘ t : Measure (P.DistElem t))) :=
    (integrable_stagewisePrefixObj hP Pₘ π x₁ t.succ _).comp_measurable
      (P.appendHistoryMeasurableEquiv t).measurable
  refine ⟨κ, fun x₁ π ↦ ?_⟩
  have hle_k (k : Fin (T + 1)) :
      markovValueFun P Pₘ 0 x₁ ≤
        ∫ h, stagewisePrefixObj P Pₘ π x₁ k h
          ∂(prefixProdLaw P Pₘ k : Measure (P.DistHistory k)) := by
    induction k using Fin.induction with
    | zero => rw [integral_stagewisePrefixObj_zero]
    | succ t ih =>
        refine ih.trans ?_
        rw [← (measurePreserving_appendHistory P Pₘ t).integral_comp'
          (g := stagewisePrefixObj P Pₘ π x₁ t.succ), integral_prod _ (hprod_step π x₁ t)]
        refine integral_mono (integrable_stagewisePrefixObj hP Pₘ π x₁ t.castSucc _)
          (hprod_step π x₁ t).integral_prod_left fun h ↦ ?_
        rw [stagewisePrefixObj_appendHistory_integral hP Pₘ π x₁ t h, stagewisePrefixObj,
          markovValueFun_castSucc]
        have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
        have hobj_cont := (continuous_markovStageObj hP Pₘ t
          (continuous_markovValueFun hP Pₘ t.succ)).comp
          ((continuous_const (y := P.rolloutState π x₁ t.castSucc h)).prodMk continuous_id)
        exact add_le_add le_rfl (csInf_le (isCompact_univ.image hobj_cont).bddBelow
          ⟨P.rolloutCtrl π x₁ t h, mem_univ _, rfl⟩)
  have heq_k (k : Fin (T + 1)) :
      ∫ h, stagewisePrefixObj P Pₘ κ.toPurePolicy x₁ k h
          ∂(prefixProdLaw P Pₘ k : Measure (P.DistHistory k)) = markovValueFun P Pₘ 0 x₁ := by
    induction k using Fin.induction with
    | zero => exact integral_stagewisePrefixObj_zero Pₘ κ.toPurePolicy x₁
    | succ t ih =>
        refine Eq.trans ?_ ih
        rw [← (measurePreserving_appendHistory P Pₘ t).integral_comp'
          (g := stagewisePrefixObj P Pₘ κ.toPurePolicy x₁ t.succ),
          integral_prod _ (hprod_step κ.toPurePolicy x₁ t)]
        refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
        dsimp only
        rw [stagewisePrefixObj_appendHistory_integral hP Pₘ κ.toPurePolicy x₁ t h,
          stagewisePrefixObj, markovValueFun_castSucc]
        congr 1
        have hctrl_eq : P.rolloutCtrl κ.toPurePolicy x₁ t h =
            κ t (P.rolloutState κ.toPurePolicy x₁ t.castSucc h) := rfl
        have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
        have hobj_cont := (continuous_markovStageObj hP Pₘ t
          (continuous_markovValueFun hP Pₘ t.succ)).comp
          ((continuous_const (y := P.rolloutState κ.toPurePolicy x₁ t.castSucc h)).prodMk
            continuous_id)
        refine Eq.symm (le_antisymm (csInf_le (isCompact_univ.image hobj_cont).bddBelow
          ⟨P.rolloutCtrl κ.toPurePolicy x₁ t h, mem_univ _, rfl⟩)
          (le_csInf ⟨_, P.rolloutCtrl κ.toPurePolicy x₁ t h, mem_univ _, rfl⟩ ?_))
        rintro _ ⟨u, -, rfl⟩
        rw [hctrl_eq]
        exact isMinOn_iff.mp (hκ_min t _) u (mem_univ u)
  rw [← integral_stagewisePrefixObj_last Pₘ κ.toPurePolicy x₁,
    ← integral_stagewisePrefixObj_last Pₘ π x₁, heq_k (Fin.last T)]
  exact hle_k (Fin.last T)

/-- Under `IsCompactContinuousProblem` and a product disturbance law `P.prodDistLaw Pₘ`,
infimizing risk-neutral expected cost over `MarkovPolicy` equals `P.riskNeutralOptValue`. -/
theorem sInf_markovPolicy_eq_sInf_purePolicy_of_product {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (x₁ : P.StateSpace 0)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) :
    sInf ((fun κ : P.MarkovPolicy ↦
      P.riskNeutralExpectedCost κ.toPurePolicy x₁ (P.prodDistLaw Pₘ)) '' Set.univ) =
      P.riskNeutralOptValue x₁ (P.prodDistLaw Pₘ) := by
  obtain ⟨κ₀, hκ₀⟩ := exists_optimal_markovPolicy_of_product hP Pₘ
  have hne_m : ((fun κ : P.MarkovPolicy ↦
      P.riskNeutralExpectedCost κ.toPurePolicy x₁ (P.prodDistLaw Pₘ)) '' Set.univ).Nonempty :=
    ⟨_, κ₀, mem_univ _, rfl⟩
  have hsub : ((fun κ : P.MarkovPolicy ↦
      P.riskNeutralExpectedCost κ.toPurePolicy x₁ (P.prodDistLaw Pₘ)) '' Set.univ) ⊆
      ((fun π : P.PurePolicy ↦
        P.riskNeutralExpectedCost π x₁ (P.prodDistLaw Pₘ)) '' Set.univ) :=
    fun _ ⟨κ, _, hκ⟩ ↦ ⟨κ.toPurePolicy, mem_univ _, hκ⟩
  refine le_antisymm ?_ (csInf_le_csInf (P.bddBelow_riskNeutralExpectedCost hP x₁ _) hne_m hsub)
  refine le_csInf (hne_m.mono hsub) fun _ ⟨π, _, hπ⟩ ↦ hπ ▸
    (csInf_le ((P.bddBelow_riskNeutralExpectedCost hP x₁ _).mono hsub)
      ⟨κ₀, mem_univ _, rfl⟩).trans (hκ₀ x₁ π)

end RiskNeutralReductions

end Papers.arxiv_2406_05648
