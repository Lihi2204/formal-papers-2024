module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad El-Taha, "On BASTA for
   Discrete-Time Queues", arXiv:2410.05032v1, https://arxiv.org/abs/2410.05032v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Discrete-Time Queueing Trajectories, Scheduling Rules, and Empirical Frequencies

Core definitions and foundational sample-path identities for discrete-time queueing processes
observed at slot edges, slot centers, and potential pre-arrival epochs across the five
discrete-time scheduling rules (`EAS`, `LAS-IA`, `LAS-DA`, `LA-AF`, `LA-DF`).

## Main declarations

- `Papers.«arxiv-2410.05032».SchedulingRule`: the five discrete-time scheduling regimes (`eas`,
  `lasIA`, `lasDA`, `laAF`, `laDF`).
- `Papers.«arxiv-2410.05032».QueueTrace`: sample-path trajectory of a discrete-time process
  recording slot-edge states `Z(τ)`, slot-center states `Z(τ - 0.5)`, potential pre-arrival
  states `Z(τ^A -)`, arrival event epochs `τ^A_n`, and counting process `A(τ)`.
- `Papers.«arxiv-2410.05032».IsSchedulingConsistent`: sub-slot invariance linking `Z(τ^A -)` to
  `Z(τ)` and `Z(τ - 0.5)` under each scheduling rule.
- `Papers.«arxiv-2410.05032».SimpleArrivalTrace`: specialization to simple arrival processes
  `N(u^A) ∈ {0, 1}`, proving `SimpleArrivalTrace.arrTimeHits_eq_sum_arrInd`.
- `Papers.«arxiv-2410.05032».HasArrivalRate`, `HasStateArrivalRate`, `HasEdgeDist`, `HasArrDist`,
  `HasPreArrDist`, `HasCenterDist`: asymptotic sample-path frequencies `λ`, `λ(B)`, `π(B)`,
  `π^A(B)`, `π^{PA}(B)`, and `π^O(B)`.

## Source correspondence

- `main.tex` (`arXiv:2410.05032`), Section 2.1 (scheduling rules),
  Section 2.2 (system setup), and Section 3.1 (potential arrival epochs and asymptotic limits).
-/

public section

namespace Papers.arxiv_2410_05032

open Filter Finset Topology

/-- The five discrete-time queueing scheduling rules governing the relative order of potential
arrivals and potential departures within each unit time slot `(τ - 1, τ]`. -/
inductive SchedulingRule : Type
  | /-- Early Arrival System (`EAS`): potential arrival in `(τ, τ+)`, potential departure in
    `(τ-, τ)` with immediate service access in the same slot. -/
    eas
  | /-- Late Arrival System with Immediate Access (`LAS-IA`): potential departure early in
    `(τ, τ+)`, potential arrival late in `(τ-, τ)`, immediate access at the next slot. -/
    lasIA
  | /-- Late Arrival System with Delayed Access (`LAS-DA`): potential departure early in
    `(τ, τ+)`, potential arrival late in `(τ-, τ)`, delayed access until next slot start. -/
    lasDA
  | /-- Late Arrivals with Arrivals-First (`LA-AF`): both potential arrival (`(τ--, τ-)`) and
    potential departure (`(τ-, τ)`) occur at the slot end, arrivals before departures. -/
    laAF
  | /-- Late Arrivals with Departures-First (`LA-DF`): both potential departure (`(τ--, τ-)`) and
    potential arrival (`(τ-, τ)`) occur at the slot end, departures before arrivals. -/
    laDF
  deriving DecidableEq, Repr

/-- Service completion probability `β(0)` at empty pre-arrival state `0` as a function of the
scheduling rule (`0` for `LAS-DA` and `LA-AF`; `β` for `EAS`, `LAS-IA`, and `LA-DF`). -/
@[expose] def SchedulingRule.zeroStateDepartureProb (r : SchedulingRule) (β : ℝ) : ℝ :=
  match r with
  | .lasDA | .laAF => 0
  | .eas | .lasIA | .laDF => β

@[simp]
theorem SchedulingRule.zeroStateDepartureProb_eas (β : ℝ) :
    SchedulingRule.eas.zeroStateDepartureProb β = β := rfl

@[simp]
theorem SchedulingRule.zeroStateDepartureProb_lasIA (β : ℝ) :
    SchedulingRule.lasIA.zeroStateDepartureProb β = β := rfl

@[simp]
theorem SchedulingRule.zeroStateDepartureProb_lasDA (β : ℝ) :
    SchedulingRule.lasDA.zeroStateDepartureProb β = 0 := rfl

@[simp]
theorem SchedulingRule.zeroStateDepartureProb_laAF (β : ℝ) :
    SchedulingRule.laAF.zeroStateDepartureProb β = 0 := rfl

@[simp]
theorem SchedulingRule.zeroStateDepartureProb_laDF (β : ℝ) :
    SchedulingRule.laDF.zeroStateDepartureProb β = β := rfl

/-- Sample-path trajectory of a discrete-time process `Z` on state space `S` paired with an
imbedded arrival point process `{τ^A_n, n ≥ 1}` and counting process `A(τ)`. -/
structure QueueTrace (S : Type*) where
  /-- System state `Z(τ)` observed at slot edges `τ = 0, 1, 2, ...`. -/
  edgeState : ℕ → S
  /-- System state `Z(τ - 0.5)` observed at slot centers for `τ ≥ 1`. -/
  centerState : ℕ → S
  /-- System state `Z(τ^A -)` observed immediately before the `τ`-th potential arrival epoch
  `τ^A` for `τ ≥ 1`. -/
  preArrState : ℕ → S
  /-- Slot index `τ^A_n ≥ 1` of the `n`-th arrival event (`n ≥ 1`). -/
  arrEpoch : ℕ → ℕ
  /-- System state `Z(τ^A_n -)` observed immediately before the `n`-th arrival event (`n ≥ 1`). -/
  arrEventState : ℕ → S
  /-- Number of arrival events `A(τ^A)` occurring up to the `τ`-th potential arrival epoch. -/
  arrCount : ℕ → ℕ
  /-- Every arrival event occurs at a positive slot index `τ^A_n ≥ 1`. -/
  arrEpoch_pos : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ arrEpoch n
  /-- Fundamental Galois equivalence `n ≤ A(τ^A) ↔ τ^A_n ≤ τ` for `n ≥ 1`. -/
  le_arrCount_iff : ∀ {n τ : ℕ}, 1 ≤ n → (n ≤ arrCount τ ↔ arrEpoch n ≤ τ)

section QueueTraceAPI

variable {S : Type*} (tr : QueueTrace S)

/-- At `τ = 0`, no arrival events have occurred: `A(0) = 0`. -/
@[simp]
theorem QueueTrace.arrCount_zero : tr.arrCount 0 = 0 := by
  by_contra h
  have h1 : 1 ≤ tr.arrCount 0 := Nat.one_le_iff_ne_zero.mpr h
  have h2 : tr.arrEpoch 1 ≤ 0 := (tr.le_arrCount_iff le_rfl).mp h1
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (tr.arrEpoch_pos le_rfl) h2)

/-- Arrival event epochs are nondecreasing for `1 ≤ m ≤ n`. -/
theorem QueueTrace.arrEpoch_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    tr.arrEpoch m ≤ tr.arrEpoch n := by
  have hn : 1 ≤ n := le_trans hm hmn
  have h1 : n ≤ tr.arrCount (tr.arrEpoch n) := (tr.le_arrCount_iff hn).mpr le_rfl
  exact (tr.le_arrCount_iff hm).mp (le_trans hmn h1)

/-- The counting process `A(τ)` is monotone in `τ`. -/
theorem QueueTrace.arrCount_mono : Monotone tr.arrCount := by
  intro a b hab
  rcases Nat.eq_zero_or_pos (tr.arrCount a) with h0 | hpos
  · simp [h0]
  · exact (tr.le_arrCount_iff hpos).mpr (le_trans ((tr.le_arrCount_iff hpos).mp le_rfl) hab)

/-- If `A(τ) → ∞` as `τ → ∞`, then `A` tends to `atTop`. -/
theorem QueueTrace.tendsto_arrCount_atTop_of_unbounded
    (hunb : ∀ N : ℕ, ∃ τ : ℕ, N ≤ tr.arrCount τ) :
    Tendsto tr.arrCount atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  obtain ⟨τ₀, hτ₀⟩ := hunb N
  exact ⟨τ₀, fun τ hτ ↦ le_trans hτ₀ (tr.arrCount_mono hτ)⟩

end QueueTraceAPI

/-- Structural sub-slot consistency of a `QueueTrace` under a given `SchedulingRule`:
- `eas`: `τ^A ∈ (τ, τ+)` so `Z(τ^A -) = Z(τ)` for all `τ ≥ 1`;
- `lasIA`, `lasDA`: `τ^A ∈ (τ-, τ)` after early departure at `(τ - 1)+`,
  so `Z(τ^A -) = Z(τ - 0.5)`;
- `laAF`: `τ^A ∈ (τ--, τ-)` before late departure at `(τ-, τ)`,
  so `Z(τ^A -) = Z(τ - 0.5) = Z(τ - 1)`;
- `laDF`: `τ^A ∈ (τ-, τ)` after late departure at `(τ--, τ-)`. -/
@[expose] def IsSchedulingConsistent {S : Type*} (r : SchedulingRule) (tr : QueueTrace S) : Prop :=
  match r with
  | .eas => ∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.edgeState u
  | .lasIA | .lasDA => ∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.centerState u
  | .laAF =>
      (∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.centerState u) ∧
      (∀ u : ℕ, 1 ≤ u → tr.centerState u = tr.edgeState (u - 1))
  | .laDF => True

@[simp]
theorem isSchedulingConsistent_eas {S : Type*} {tr : QueueTrace S} :
    IsSchedulingConsistent .eas tr ↔ ∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.edgeState u :=
  Iff.rfl

@[simp]
theorem isSchedulingConsistent_lasIA {S : Type*} {tr : QueueTrace S} :
    IsSchedulingConsistent .lasIA tr ↔ ∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.centerState u :=
  Iff.rfl

@[simp]
theorem isSchedulingConsistent_lasDA {S : Type*} {tr : QueueTrace S} :
    IsSchedulingConsistent .lasDA tr ↔ ∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.centerState u :=
  Iff.rfl

@[simp]
theorem isSchedulingConsistent_laAF {S : Type*} {tr : QueueTrace S} :
    IsSchedulingConsistent .laAF tr ↔
      (∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.centerState u) ∧
      (∀ u : ℕ, 1 ≤ u → tr.centerState u = tr.edgeState (u - 1)) :=
  Iff.rfl

@[simp]
theorem isSchedulingConsistent_laDF {S : Type*} {tr : QueueTrace S} :
    IsSchedulingConsistent .laDF tr ↔ True :=
  Iff.rfl

/-- Number of slots `u ∈ {1, ..., τ}` with slot-edge state `Z(u) ∈ B`. -/
@[expose] noncomputable def edgeTimeCount {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState u)

/-- Number of slots `u ∈ {1, ..., τ}` with slot-center state `Z(u - 0.5) ∈ B`. -/
@[expose] noncomputable def centerTimeCount {S : Type*}
    (tr : QueueTrace S) (B : Set S) (τ : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.centerState u)

/-- Number of slots `u ∈ {1, ..., τ}` with pre-potential-arrival state `Z(u^A -) ∈ B`. -/
@[expose] noncomputable def preArrTimeCount {S : Type*}
    (tr : QueueTrace S) (B : Set S) (τ : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.preArrState u)

/-- Number of arrival events `k ∈ {1, ..., n}` finding `Z(τ^A_k -) ∈ B`. -/
@[expose] noncomputable def arrEventHits {S : Type*} (tr : QueueTrace S) (B : Set S) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.arrEventState k)

/-- Number of arrival events `k ∈ {1, ..., A(τ^A)}` up to potential arrival epoch `τ`
finding `Z(τ^A_k -) ∈ B`. -/
@[expose] noncomputable def arrTimeHits {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) : ℝ :=
  arrEventHits tr B (tr.arrCount τ)

theorem edgeTimeCount_def {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) :
    edgeTimeCount tr B τ =
      ∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState u) := rfl

theorem centerTimeCount_def {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) :
    centerTimeCount tr B τ =
      ∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.centerState u) := rfl

theorem preArrTimeCount_def {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) :
    preArrTimeCount tr B τ =
      ∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.preArrState u) := rfl

theorem arrEventHits_def {S : Type*} (tr : QueueTrace S) (B : Set S) (n : ℕ) :
    arrEventHits tr B n =
      ∑ k ∈ Icc 1 n, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.arrEventState k) := rfl

@[simp]
theorem arrTimeHits_apply {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) :
    arrTimeHits tr B τ = arrEventHits tr B (tr.arrCount τ) := rfl

@[simp]
theorem edgeTimeCount_zero {S : Type*} (tr : QueueTrace S) (B : Set S) :
    edgeTimeCount tr B 0 = 0 := by
  simp [edgeTimeCount_def]

@[simp]
theorem centerTimeCount_zero {S : Type*} (tr : QueueTrace S) (B : Set S) :
    centerTimeCount tr B 0 = 0 := by
  simp [centerTimeCount_def]

@[simp]
theorem preArrTimeCount_zero {S : Type*} (tr : QueueTrace S) (B : Set S) :
    preArrTimeCount tr B 0 = 0 := by
  simp [preArrTimeCount_def]

@[simp]
theorem arrEventHits_zero {S : Type*} (tr : QueueTrace S) (B : Set S) :
    arrEventHits tr B 0 = 0 := by
  simp [arrEventHits_def]

/-- Nonnegativity of `preArrTimeCount`. -/
theorem preArrTimeCount_nonneg {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) :
    0 ≤ preArrTimeCount tr B τ := by
  rw [preArrTimeCount_def]
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Nonnegativity of `arrEventHits`. -/
theorem arrEventHits_nonneg {S : Type*} (tr : QueueTrace S) (B : Set S) (n : ℕ) :
    0 ≤ arrEventHits tr B n := by
  rw [arrEventHits_def]
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Nonnegativity of `arrTimeHits`. -/
theorem arrTimeHits_nonneg {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) :
    0 ≤ arrTimeHits tr B τ :=
  arrEventHits_nonneg tr B (tr.arrCount τ)

/-- Upper bound `arrEventHits tr B n ≤ n`. -/
theorem arrEventHits_le {S : Type*} (tr : QueueTrace S) (B : Set S) (n : ℕ) :
    arrEventHits tr B n ≤ (n : ℝ) := by
  rw [arrEventHits_def]
  calc
    (∑ k ∈ Icc 1 n, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.arrEventState k))
        ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦
            Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
    _ = (n : ℝ) := by simp

/-- Upper bound `preArrTimeCount tr B τ ≤ τ`. -/
theorem preArrTimeCount_le {S : Type*} (tr : QueueTrace S) (B : Set S) (τ : ℕ) :
    preArrTimeCount tr B τ ≤ (τ : ℝ) := by
  rw [preArrTimeCount_def]
  calc
    (∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.preArrState u))
        ≤ ∑ _u ∈ Icc 1 τ, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦
            Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
    _ = (τ : ℝ) := by simp

/-- Under `EAS` consistency, `preArrTimeCount tr B τ = edgeTimeCount tr B τ`. -/
theorem preArrTimeCount_eq_edgeTimeCount_of_eas {S : Type*} {tr : QueueTrace S}
    (hc : IsSchedulingConsistent .eas tr) (B : Set S) (τ : ℕ) :
    preArrTimeCount tr B τ = edgeTimeCount tr B τ := by
  rw [preArrTimeCount_def, edgeTimeCount_def]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [hc u (Finset.mem_Icc.mp hu).1]

/-- Under `LAS-IA`, `LAS-DA`, or `LA-AF` consistency,
`preArrTimeCount tr B τ = centerTimeCount tr B τ`. -/
theorem preArrTimeCount_eq_centerTimeCount_of_las {S : Type*} {tr : QueueTrace S}
    {r : SchedulingRule} (hr : r = .lasIA ∨ r = .lasDA ∨ r = .laAF)
    (hc : IsSchedulingConsistent r tr) (B : Set S) (τ : ℕ) :
    preArrTimeCount tr B τ = centerTimeCount tr B τ := by
  have hpre : ∀ u : ℕ, 1 ≤ u → tr.preArrState u = tr.centerState u := by
    rcases hr with rfl | rfl | rfl
    · exact hc
    · exact hc
    · exact hc.1
  rw [preArrTimeCount_def, centerTimeCount_def]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [hpre u (Finset.mem_Icc.mp hu).1]

/-- Simple discrete-time point process specialization where `N(u^A) ∈ {0, 1}` counts arrivals
at potential arrival epoch `u^A` (`u ≥ 1`). -/
structure SimpleArrivalTrace (S : Type*) extends QueueTrace S where
  /-- Binary arrival indicator `N(u^A) ∈ {0, 1}` at slot `u ≥ 1`. -/
  arrInd : ℕ → ℕ
  /-- Simple point process property: `N(u^A) ∈ {0, 1}` for all `u ≥ 1`. -/
  arrInd_zero_or_one : ∀ {u : ℕ}, 1 ≤ u → arrInd u = 0 ∨ arrInd u = 1
  /-- Counting process equals cumulative arrivals `A(τ^A) = ∑_{u=1}^τ N(u^A)`. -/
  arrCount_eq_sum : ∀ τ : ℕ, arrCount τ = ∑ u ∈ Icc 1 τ, arrInd u
  /-- Every arrival event epoch has indicator `1`. -/
  arrInd_arrEpoch : ∀ {k : ℕ}, 1 ≤ k → arrInd (arrEpoch k) = 1
  /-- At each arrival event epoch `τ^A_k`, `Z(τ^A_k -) = Z((τ^A_k)^A -)`. -/
  arrEventState_eq_preArrState : ∀ {k : ℕ}, 1 ≤ k → arrEventState k = preArrState (arrEpoch k)
  /-- Strictly increasing arrival event epochs for `1 ≤ j < k`. -/
  arrEpoch_strictMono : ∀ {j k : ℕ}, 1 ≤ j → j < k → arrEpoch j < arrEpoch k

/-- For a simple arrival process, the arrival-event hit count up to `A(τ^A)` equals the
indicator-weighted slot sum `∑_{u=1}^τ N(u^A) 1{Z(u^A -) ∈ B}`. -/
theorem SimpleArrivalTrace.arrTimeHits_eq_sum_arrInd {S : Type*}
    (st : SimpleArrivalTrace S) (B : Set S) (τ : ℕ) :
    arrTimeHits st.toQueueTrace B τ =
      ∑ u ∈ Icc 1 τ, (st.arrInd u : ℝ) * Set.indicator B (fun _ ↦ (1 : ℝ)) (st.preArrState u) := by
  rw [arrTimeHits_apply, arrEventHits_def]
  have hsum_eq :
      (∑ k ∈ Icc 1 (st.arrCount τ), Set.indicator B (fun _ ↦ (1 : ℝ)) (st.arrEventState k)) =
      ∑ u ∈ Finset.filter (fun u ↦ st.arrInd u = 1) (Icc 1 τ),
        Set.indicator B (fun _ ↦ (1 : ℝ)) (st.preArrState u) := by
    refine Finset.sum_nbij st.arrEpoch ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      exact ⟨⟨st.arrEpoch_pos hk.1, (st.le_arrCount_iff hk.1).mp hk.2⟩, st.arrInd_arrEpoch hk.1⟩
    · intro j hj k hk hjk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj hk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd hjk (ne_of_lt (st.arrEpoch_strictMono hj.1 hlt))
      · rfl
      · exact absurd hjk (ne_of_gt (st.arrEpoch_strictMono hk.1 hgt))
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu
      rcases hu with ⟨⟨hu1, huτ⟩, huind⟩
      let k := st.arrCount u
      have hk1 : 1 ≤ k := by
        have hsum := st.arrCount_eq_sum u
        have hmem : u ∈ Icc 1 u := Finset.mem_Icc.mpr ⟨hu1, le_rfl⟩
        have hle : st.arrInd u ≤ ∑ v ∈ Icc 1 u, st.arrInd v :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      have hep_le : st.arrEpoch k ≤ u := (st.le_arrCount_iff hk1).mp le_rfl
      have hep_ge : u ≤ st.arrEpoch k := by
        have hsplit : Icc 1 u = insert u (Icc 1 (u - 1)) := by
          ext v
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : u ∉ Icc 1 (u - 1) := by
          simp only [Finset.mem_Icc]
          omega
        have hcnt_step : k = st.arrCount (u - 1) + 1 := by
          change st.arrCount u = st.arrCount (u - 1) + 1
          rw [st.arrCount_eq_sum u, st.arrCount_eq_sum (u - 1), hsplit,
            Finset.sum_insert hnotmem, huind]
          omega
        have hnotle : ¬ (st.arrEpoch k ≤ u - 1) := by
          rw [← st.le_arrCount_iff hk1]
          omega
        omega
      have hep_eq : st.arrEpoch k = u := le_antisymm hep_le hep_ge
      have hkτ : k ≤ st.arrCount τ := (st.le_arrCount_iff hk1).mpr (hep_eq ▸ huτ)
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hkτ⟩), hep_eq⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [st.arrEventState_eq_preArrState hk1]
  rw [hsum_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  rcases st.arrInd_zero_or_one hu1 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Asymptotic arrival event frequency `λ = lim_{τ → ∞} A(τ^A) / τ`. -/
noncomputable def HasArrivalRate {S : Type*} (tr : QueueTrace S) (lam : ℝ) : Prop :=
  Tendsto (fun τ : ℕ ↦ (tr.arrCount τ : ℝ) / (τ : ℝ)) atTop (𝓝 lam)

/-- Asymptotic state-`B` arrival frequency
`λ(B) = lim_{τ → ∞} (∑_{k=1}^{A(τ^A)} 1{Z(τ^A_k -) ∈ B}) / (∑_{u=1}^τ 1{Z(u^A -) ∈ B})`. -/
noncomputable def HasStateArrivalRate {S : Type*} (tr : QueueTrace S) (B : Set S) (lamB : ℝ) :
    Prop :=
  Tendsto (fun τ : ℕ ↦ arrTimeHits tr B τ / preArrTimeCount tr B τ) atTop (𝓝 lamB)

/-- Long-run frequency `π(B) = lim_{τ → ∞} (1/τ) ∑_{u=1}^τ 1{Z(u) ∈ B}` at slot edges. -/
noncomputable def HasEdgeDist {S : Type*} (tr : QueueTrace S) (B : Set S) (pEdge : ℝ) : Prop :=
  Tendsto (fun τ : ℕ ↦ edgeTimeCount tr B τ / (τ : ℝ)) atTop (𝓝 pEdge)

/-- Long-run frequency `π^A(B) = lim_{n → ∞} (1/n) ∑_{k=1}^n 1{Z(τ^A_k -) ∈ B}` seen by
arrivals. -/
noncomputable def HasArrDist {S : Type*} (tr : QueueTrace S) (B : Set S) (pArr : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ arrEventHits tr B n / (n : ℝ)) atTop (𝓝 pArr)

/-- Long-run frequency `π^{PA}(B) = lim_{τ → ∞} (1/τ) ∑_{u=1}^τ 1{Z(u^A -) ∈ B}` at potential
arrival epochs. -/
noncomputable def HasPreArrDist {S : Type*} (tr : QueueTrace S) (B : Set S) (pPreArr : ℝ) :
    Prop :=
  Tendsto (fun τ : ℕ ↦ preArrTimeCount tr B τ / (τ : ℝ)) atTop (𝓝 pPreArr)

/-- Long-run frequency `π^O(B) = lim_{τ → ∞} (1/τ) ∑_{u=1}^τ 1{Z(u - 0.5) ∈ B}` at slot
centers (outside observer epochs). -/
noncomputable def HasCenterDist {S : Type*} (tr : QueueTrace S) (B : Set S) (pCenter : ℝ) :
    Prop :=
  Tendsto (fun τ : ℕ ↦ centerTimeCount tr B τ / (τ : ℝ)) atTop (𝓝 pCenter)

theorem hasArrivalRate_iff {S : Type*} {tr : QueueTrace S} {lam : ℝ} :
    HasArrivalRate tr lam ↔
      Tendsto (fun τ : ℕ ↦ (tr.arrCount τ : ℝ) / (τ : ℝ)) atTop (𝓝 lam) := Iff.rfl

theorem hasStateArrivalRate_iff {S : Type*} {tr : QueueTrace S} {B : Set S} {lamB : ℝ} :
    HasStateArrivalRate tr B lamB ↔
      Tendsto (fun τ : ℕ ↦ arrTimeHits tr B τ / preArrTimeCount tr B τ) atTop (𝓝 lamB) := Iff.rfl

theorem hasEdgeDist_iff {S : Type*} {tr : QueueTrace S} {B : Set S} {pEdge : ℝ} :
    HasEdgeDist tr B pEdge ↔
      Tendsto (fun τ : ℕ ↦ edgeTimeCount tr B τ / (τ : ℝ)) atTop (𝓝 pEdge) := Iff.rfl

theorem hasArrDist_iff {S : Type*} {tr : QueueTrace S} {B : Set S} {pArr : ℝ} :
    HasArrDist tr B pArr ↔
      Tendsto (fun n : ℕ ↦ arrEventHits tr B n / (n : ℝ)) atTop (𝓝 pArr) := Iff.rfl

theorem hasPreArrDist_iff {S : Type*} {tr : QueueTrace S} {B : Set S} {pPreArr : ℝ} :
    HasPreArrDist tr B pPreArr ↔
      Tendsto (fun τ : ℕ ↦ preArrTimeCount tr B τ / (τ : ℝ)) atTop (𝓝 pPreArr) := Iff.rfl

theorem hasCenterDist_iff {S : Type*} {tr : QueueTrace S} {B : Set S} {pCenter : ℝ} :
    HasCenterDist tr B pCenter ↔
      Tendsto (fun τ : ℕ ↦ centerTimeCount tr B τ / (τ : ℝ)) atTop (𝓝 pCenter) := Iff.rfl

/-- Uniqueness of `HasArrivalRate`. -/
theorem HasArrivalRate.unique {S : Type*} {tr : QueueTrace S} {lam₁ lam₂ : ℝ}
    (h₁ : HasArrivalRate tr lam₁) (h₂ : HasArrivalRate tr lam₂) : lam₁ = lam₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Uniqueness of `HasStateArrivalRate`. -/
theorem HasStateArrivalRate.unique {S : Type*} {tr : QueueTrace S} {B : Set S} {lam₁ lam₂ : ℝ}
    (h₁ : HasStateArrivalRate tr B lam₁) (h₂ : HasStateArrivalRate tr B lam₂) : lam₁ = lam₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Uniqueness of `HasArrDist`. -/
theorem HasArrDist.unique {S : Type*} {tr : QueueTrace S} {B : Set S} {p₁ p₂ : ℝ}
    (h₁ : HasArrDist tr B p₁) (h₂ : HasArrDist tr B p₂) : p₁ = p₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Uniqueness of `HasPreArrDist`. -/
theorem HasPreArrDist.unique {S : Type*} {tr : QueueTrace S} {B : Set S} {p₁ p₂ : ℝ}
    (h₁ : HasPreArrDist tr B p₁) (h₂ : HasPreArrDist tr B p₂) : p₁ = p₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `HasArrivalRate tr lam` holds with `0 < lam`, then `A(τ)` tends to `atTop`. -/
theorem HasArrivalRate.tendsto_arrCount_atTop {S : Type*} {tr : QueueTrace S} {lam : ℝ}
    (hlam : HasArrivalRate tr lam) (hpos : 0 < lam) :
    Tendsto tr.arrCount atTop atTop := by
  refine tr.tendsto_arrCount_atTop_of_unbounded fun N ↦ ?_
  have hev : ∀ᶠ τ : ℕ in atTop, lam / 2 < (tr.arrCount τ : ℝ) / (τ : ℝ) :=
    (tendsto_order.mp hlam).1 (lam / 2) (half_lt_self hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨τ₀, hτ₀⟩ := hev
  obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) / (lam / 2))
  let τ := max (max τ₀ m) 1
  have hτ_ge_τ₀ : τ₀ ≤ τ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hτ_ge_m : m ≤ τ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hτ1 : 1 ≤ τ := le_max_right _ _
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ1)
  have hdiv : lam / 2 < (tr.arrCount τ : ℝ) / (τ : ℝ) := hτ₀ τ hτ_ge_τ₀
  have hmul : (lam / 2) * (τ : ℝ) < (tr.arrCount τ : ℝ) := (lt_div_iff₀ hτ_pos).mp hdiv
  have hm_real : (N : ℝ) / (lam / 2) ≤ (τ : ℝ) :=
    le_trans (le_of_lt hm) (Nat.cast_le.mpr hτ_ge_m)
  have hN_lt : (N : ℝ) < (tr.arrCount τ : ℝ) := by
    have h1 : (N : ℝ) ≤ (lam / 2) * (τ : ℝ) := (div_le_iff₀' (half_pos hpos)).mp hm_real
    exact lt_of_le_of_lt h1 hmul
  exact ⟨τ, Nat.le_of_lt (Nat.cast_lt.mp hN_lt)⟩

/-- If `HasPreArrDist tr B pPreArr` holds with `0 < pPreArr`, then eventually
`0 < preArrTimeCount tr B τ`. -/
theorem HasPreArrDist.eventually_pos {S : Type*} {tr : QueueTrace S} {B : Set S}
    {pPreArr : ℝ} (hp : HasPreArrDist tr B pPreArr) (hpos : 0 < pPreArr) :
    ∀ᶠ τ : ℕ in atTop, 0 < preArrTimeCount tr B τ := by
  have hev : ∀ᶠ τ : ℕ in atTop, pPreArr / 2 < preArrTimeCount tr B τ / (τ : ℝ) :=
    (tendsto_order.mp hp).1 (pPreArr / 2) (half_lt_self hpos)
  filter_upwards [hev, eventually_gt_atTop 0] with τ hdiv hτ0
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ0
  have hmul : (pPreArr / 2) * (τ : ℝ) < preArrTimeCount tr B τ := (lt_div_iff₀ hτpos).mp hdiv
  exact lt_trans (mul_pos (half_pos hpos) hτpos) hmul

end Papers.arxiv_2410_05032
