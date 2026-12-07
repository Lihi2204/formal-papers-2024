module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.Defs
public import Papers.arxiv_2406_12493.TrajectoryTopology
public import Papers.arxiv_2406_12493.TimeRescaling
public import Papers.arxiv_2406_12493.PoissonProcess
public import Papers.arxiv_2406_12493.PdmpOde

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jump-by-Jump Kurtz Time-Change Construction of Coupled PDMPs

Exact jump-by-jump construction of the coupled chemical-reaction / ODE PDMP `pdmpSamplePath`
on `(PoissonOmega M, poissonProductMeasure M)` (`arXiv:2406.12493v1`, Section 1 & Section 4):

1. `isGoodPoissonOmega`, `ae_isGoodPoissonOmega`, `measurableSet_isGoodPoissonOmega`.
2. `PdmpJumpState`, `pdmpJumpState`, inductive arrival/intensity bounds, strict monotonicity of
   finite jump times, and pathwise non-explosion (`pdmpJumpState_nonexplosion`).
3. `pdmpSamplePath` and Kurtz's exact random time-change identity
   (`pdmpSamplePath_kurtz_identity`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval Uniformity

namespace Papers.arxiv_2406_12493

/-! ### 1. Good Multi-Channel Poisson Realizations -/

section GoodPoissonOmega

/-- Good-sample-path predicate on `PoissonOmega M`: every reaction channel
$\alpha \in \mathrm{Fin}\,M$ satisfies `isGoodPoissonChannel`. -/
@[expose]
def isGoodPoissonOmega {M : ℕ} (ω : PoissonOmega M) : Prop :=
  ∀ α : Fin M, isGoodPoissonChannel (ω α)

/-- Definitional expansion of `isGoodPoissonOmega`. -/
theorem isGoodPoissonOmega_def {M : ℕ} (ω : PoissonOmega M) :
    isGoodPoissonOmega ω ↔ ∀ α : Fin M, isGoodPoissonChannel (ω α) := Iff.rfl

theorem isGoodPoissonOmega_iff {M : ℕ} (ω : PoissonOmega M) :
    isGoodPoissonOmega ω ↔ ∀ α : Fin M, isGoodPoissonChannel (ω α) := Iff.rfl

/-- Almost every sample in `PoissonOmega M` satisfies `isGoodPoissonOmega`. -/
theorem ae_isGoodPoissonOmega (M : ℕ) :
    ∀ᵐ ω ∂poissonProductMeasure M, isGoodPoissonOmega ω := by
  simp_rw [isGoodPoissonOmega_def]; rw [ae_all_iff]; intro α
  exact (measurePreserving_eval (fun _ : Fin M ↦ poissonChannelMeasure)
    α).quasiMeasurePreserving.ae ae_isGoodPoissonChannel

/-- The event `{ω : PoissonOmega M | isGoodPoissonOmega ω}` is measurable. -/
theorem measurableSet_isGoodPoissonOmega (M : ℕ) :
    MeasurableSet {ω : PoissonOmega M | isGoodPoissonOmega ω} := by
  have heq : {ω : PoissonOmega M | isGoodPoissonOmega ω} = ⋂ α : Fin M,
      (⋂ n : ℕ, {ω : PoissonOmega M | (0 : ℝ≥0) < ω α n}) ∩
      (⋂ K : ℕ, ⋃ n : ℕ, {ω : PoissonOmega M | (K : ℝ≥0) ≤
        TauCeti.Probability.arrival (fun k (ω' : PoissonChannelOmega) ↦ ω' k) n (ω α)}) := by
    ext ω; simp only [Set.mem_ofPred_eq, isGoodPoissonOmega_def, isGoodPoissonChannel_def,
      Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion]
    refine forall_congr' fun α ↦ and_congr Iff.rfl ?_; rw [tendsto_atTop_atTop]
    refine ⟨fun h K ↦ let ⟨n, hn⟩ := h (K : ℝ≥0); ⟨n, hn n le_rfl⟩, fun h b ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_ge b; obtain ⟨n, hn⟩ := h K
    exact ⟨n, fun m hm ↦ hK.trans (hn.trans (monotone_arrival _ (ω α) hm))⟩
  rw [heq]
  refine MeasurableSet.iInter fun α ↦ (MeasurableSet.iInter fun n ↦ ?_).inter
    (MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun n ↦ ?_)
  · exact measurableSet_lt measurable_const ((measurable_pi_apply n).comp (measurable_pi_apply α))
  · exact measurableSet_le measurable_const
      ((measurable_arrival (fun k ↦ measurable_pi_apply k) n).comp (measurable_pi_apply α))

end GoodPoissonOmega

/-! ### 2. Jump-by-Jump State Recursion and Non-Explosion -/

section JumpStateRecursion

/-- State of the jump-by-jump Kurtz random time-change PDMP construction after $n$ jumps. -/
structure PdmpJumpState (M m : ℕ) where
  /-- Current jump time in `WithTop ℝ≥0` (`⊤` indicates no further jumps). -/
  time : WithTop ℝ≥0
  /-- Cumulative jump counts $k_n \in \mathbb{N}^M$ across reaction channels. -/
  count : Fin M → ℕ
  /-- Continuous slow state $u_n \in \mathbb{R}^m$ at jump $n$. -/
  slow : Fin m → ℝ
  /-- Cumulative reaction intensities $\Lambda_n \in \mathbb{R}_{\ge 0}^M$ at jump $n$. -/
  cumul : Fin M → ℝ≥0

@[ext]
theorem PdmpJumpState.ext {M m : ℕ} {s₁ s₂ : PdmpJumpState M m}
    (ht : s₁.time = s₂.time) (hc : s₁.count = s₂.count)
    (hs : s₁.slow = s₂.slow) (hl : s₁.cumul = s₂.cumul) : s₁ = s₂ := by
  cases s₁; cases s₂; subst ht hc hs hl; rfl

/-- Arrival time of the $n$-th jump on a single Poisson channel. -/
@[expose]
def chanArrival (ω : PoissonChannelOmega) (n : ℕ) : ℝ≥0 :=
  TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j) n ω

/-- Definitional expansion of `chanArrival`. -/
theorem chanArrival_def (ω : PoissonChannelOmega) (n : ℕ) :
    chanArrival ω n =
      TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j) n ω := rfl

/-- Chemical concentration after cumulative jump counts $k$. -/
@[expose]
def jumpConc {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (k : Fin M → ℕ) : Fin d → ℝ :=
  fun i ↦ sys.initConc i + ∑ α : Fin M, ((k α : ℝ) / (N : ℝ)) * sys.stoich α i

/-- Scaled next-jump Poisson threshold for channel $\alpha$. -/
@[expose]
def jumpThresh {M : ℕ} (N : ℕ) (ω : PoissonOmega M) (α : Fin M) (c : ℕ) : ℝ≥0 :=
  chanArrival (ω α) (c + 1) / (N : ℝ≥0)

/-- Definitional expansion of `jumpThresh`. -/
theorem jumpThresh_def {M : ℕ} (N : ℕ) (ω : PoissonOmega M) (α : Fin M) (c : ℕ) :
    jumpThresh N ω α c = chanArrival (ω α) (c + 1) / (N : ℝ≥0) := rfl

/-- Cumulative intensity along the ODE flow starting from state `st`. -/
@[expose]
def jumpCumulAlong {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (st : PdmpJumpState M m) (α : Fin M) (s : ℝ≥0) : ℝ≥0 :=
  st.cumul α + Real.toNNReal (∫ r in (0 : ℝ)..(s : ℝ),
    sys.rate α (jumpConc sys N st.count)
      (odeFlow sys (jumpConc sys N st.count) st.slow r.toNNReal))

/-- Definitional expansion of `jumpCumulAlong`. -/
theorem jumpCumulAlong_def {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (st : PdmpJumpState M m) (α : Fin M) (s : ℝ≥0) :
    jumpCumulAlong sys N st α s =
      st.cumul α + Real.toNNReal (∫ r in (0 : ℝ)..(s : ℝ),
        sys.rate α (jumpConc sys N st.count)
          (odeFlow sys (jumpConc sys N st.count) st.slow r.toNNReal)) := rfl

/-- Waiting time until channel $\alpha$ reaches its next jump threshold. -/
@[expose]
def jumpWaitChan {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M)
    (st : PdmpJumpState M m) (α : Fin M) : WithTop ℝ≥0 := by
  classical
  exact if ∃ s : ℝ≥0, jumpThresh N ω α (st.count α) ≤ jumpCumulAlong sys N st α s
    then ((sInf {s : ℝ≥0 | jumpThresh N ω α (st.count α) ≤ jumpCumulAlong sys N st α s} :
      ℝ≥0) : WithTop ℝ≥0)
    else ⊤

/-- Minimum waiting time across all reaction channels. -/
@[expose]
def jumpWaitMin {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M)
    (st : PdmpJumpState M m) : WithTop ℝ≥0 :=
  Finset.univ.inf (jumpWaitChan sys N ω st)

/-- Definitional expansion of `jumpWaitMin`. -/
theorem jumpWaitMin_def {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M)
    (st : PdmpJumpState M m) :
    jumpWaitMin sys N ω st = Finset.univ.inf (jumpWaitChan sys N ω st) := rfl

/-- Single jump-step transition map for the PDMP recursion. -/
def pdmpJumpStep {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M)
    (st : PdmpJumpState M m) : PdmpJumpState M m :=
  match (st.time : Option ℝ≥0) with
  | none => st
  | some τ =>
    match (jumpWaitMin sys N ω st : Option ℝ≥0) with
    | none => ⟨⊤, st.count, st.slow, st.cumul⟩
    | some Δ =>
      ⟨((τ + Δ : ℝ≥0) : WithTop ℝ≥0),
        fun α ↦ if jumpWaitChan sys N ω st α = (Δ : WithTop ℝ≥0) then st.count α + 1
          else st.count α,
        odeFlow sys (jumpConc sys N st.count) st.slow Δ,
        fun α ↦ jumpCumulAlong sys N st α Δ⟩

/-- Recursive jump-by-jump state sequence of the coupled PDMP constructed from $M$ unit-rate
Poisson realizations via Kurtz's random time-change method. -/
def pdmpJumpState {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M) :
    ℕ → PdmpJumpState M m
  | 0 => ⟨(0 : ℝ≥0), 0, sys.initSlow, 0⟩
  | n + 1 => pdmpJumpStep sys N ω (pdmpJumpState sys N ω n)

@[simp]
theorem pdmpJumpState_zero {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M) :
    pdmpJumpState sys N ω 0 = ⟨(0 : ℝ≥0), 0, sys.initSlow, 0⟩ := by
  let _ := sys.initSlow
  rw [pdmpJumpState]

theorem pdmpJumpState_succ {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (n : ℕ) :
    pdmpJumpState sys N ω (n + 1) = pdmpJumpStep sys N ω (pdmpJumpState sys N ω n) := by
  let _ := sys.initSlow
  rw [pdmpJumpState]

/-- Reaction rate along the ODE flow starting from `(x, u₀)`. -/
@[expose]
def rateAlong {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (α : Fin M) (r : ℝ) : ℝ :=
  sys.rate α x (odeFlow sys x u₀ r.toNNReal)

theorem continuous_rateAlong {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (α : Fin M) : Continuous (rateAlong sys x u₀ α) :=
  (continuous_rate_prod sys α).comp
    (continuous_const.prodMk ((odeFlow sys x u₀).continuous.comp continuous_real_toNNReal))

private lemma intervalIntegrable_rateAlong {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (α : Fin M) (a b : ℝ) :
    IntervalIntegrable (rateAlong sys x u₀ α) volume a b :=
  (continuous_rateAlong sys x u₀ α).intervalIntegrable a b

theorem integral_rateAlong_sub_le {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (α : Fin M) {s₁ s₂ : ℝ≥0} (h : s₁ ≤ s₂) :
    (∫ r in (0 : ℝ)..(s₂ : ℝ), rateAlong sys x u₀ α r) -
      (∫ r in (0 : ℝ)..(s₁ : ℝ), rateAlong sys x u₀ α r) ≤
      sys.rateBound * ((s₂ : ℝ) - (s₁ : ℝ)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rateAlong sys x u₀ α 0 (s₁ : ℝ))
      (intervalIntegrable_rateAlong sys x u₀ α (s₁ : ℝ) (s₂ : ℝ)), add_sub_cancel_left]
  simpa [smul_eq_mul, mul_comm] using intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr h)
    (intervalIntegrable_rateAlong sys x u₀ α (s₁ : ℝ) (s₂ : ℝ))
    intervalIntegrable_const fun _ _ ↦ sys.rate_le α _ _

private lemma continuous_jumpCumulAlong {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (st : PdmpJumpState M m) (α : Fin M) : Continuous (jumpCumulAlong sys N st α) :=
  continuous_const.add (continuous_real_toNNReal.comp
    ((intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_rateAlong sys (jumpConc sys N st.count) st.slow α a b)
      0).comp NNReal.continuous_coe))

private lemma monotone_jumpCumulAlong {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (st : PdmpJumpState M m) (α : Fin M) : Monotone (jumpCumulAlong sys N st α) := fun s₁ s₂ h ↦ by
  change st.cumul α + Real.toNNReal (∫ r in (0 : ℝ)..(s₁ : ℝ),
      rateAlong sys (jumpConc sys N st.count) st.slow α r) ≤
    st.cumul α + Real.toNNReal (∫ r in (0 : ℝ)..(s₂ : ℝ),
      rateAlong sys (jumpConc sys N st.count) st.slow α r)
  refine add_le_add le_rfl (Real.toNNReal_mono ?_)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rateAlong sys (jumpConc sys N st.count) st.slow α 0 (s₁ : ℝ))
    (intervalIntegrable_rateAlong sys (jumpConc sys N st.count) st.slow α (s₁ : ℝ) (s₂ : ℝ))]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr h) fun _ _ ↦ sys.rate_nonneg α _ _)

private lemma jumpCumulAlong_zero {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (st : PdmpJumpState M m) (α : Fin M) : jumpCumulAlong sys N st α 0 = st.cumul α := by
  simp [jumpCumulAlong]

theorem jumpWaitChan_le_coe_iff {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) (α : Fin M) (q : ℝ≥0) :
    jumpWaitChan sys N ω st α ≤ (q : WithTop ℝ≥0) ↔
      jumpThresh N ω α (st.count α) ≤ jumpCumulAlong sys N st α q := by
  classical
  let S := {s : ℝ≥0 | jumpThresh N ω α (st.count α) ≤ jumpCumulAlong sys N st α s}
  change (if ∃ s : ℝ≥0, s ∈ S then ((sInf S : ℝ≥0) : WithTop ℝ≥0) else ⊤) ≤
    (q : WithTop ℝ≥0) ↔ q ∈ S
  constructor
  · intro hle; split_ifs at hle with hex
    · rw [WithTop.coe_le_coe] at hle
      exact ((isClosed_le continuous_const (continuous_jumpCumulAlong sys N st α)).csInf_mem
        hex ⟨0, fun _ _ ↦ zero_le⟩).trans (monotone_jumpCumulAlong sys N st α hle)
    · cases hle
  · intro hq; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨q, hq⟩).elim, WithTop.coe_le_coe]
    exact csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hq

private lemma coe_lt_jumpWaitChan_iff {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) (α : Fin M) (q : ℝ≥0) :
    (q : WithTop ℝ≥0) < jumpWaitChan sys N ω st α ↔
      jumpCumulAlong sys N st α q < jumpThresh N ω α (st.count α) := by
  rw [← not_le, ← not_le, jumpWaitChan_le_coe_iff]

private lemma jumpCumulAlong_eq_of_jumpWaitChan_eq {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) (α : Fin M)
    (hlt : st.cumul α < jumpThresh N ω α (st.count α)) {Δ : ℝ≥0}
    (hw : jumpWaitChan sys N ω st α = (Δ : WithTop ℝ≥0)) :
    0 < Δ ∧ jumpCumulAlong sys N st α Δ = jumpThresh N ω α (st.count α) := by
  have hge := (jumpWaitChan_le_coe_iff sys N ω st α Δ).mp hw.le
  have hΔ_pos : 0 < Δ := by
    rw [pos_iff_ne_zero]; rintro rfl; rw [jumpCumulAlong_zero] at hge; exact not_lt_of_ge hge hlt
  refine ⟨hΔ_pos, le_antisymm ?_ hge⟩
  let seq : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal ((Δ : ℝ) * (1 - 1 / ((k : ℝ) + 2)))
  have hseq_coe : ∀ k : ℕ, (seq k : ℝ) = (Δ : ℝ) * (1 - 1 / ((k : ℝ) + 2)) := fun k ↦
    Real.coe_toNNReal _ (mul_nonneg Δ.coe_nonneg
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))))
  have hseq_lt : ∀ k : ℕ, jumpCumulAlong sys N st α (seq k) < jumpThresh N ω α (st.count α) :=
    fun k ↦ by
      rw [← coe_lt_jumpWaitChan_iff, hw, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, hseq_coe]
      nlinarith [NNReal.coe_pos.mpr hΔ_pos,
        one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hseq_lim : Tendsto seq atTop (𝓝 Δ) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun k : ℕ ↦ (Δ : ℝ) * (1 - 1 / ((k : ℝ) + 2))) atTop
        (𝓝 ((Δ : ℝ) * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring))
    rw [sub_zero, mul_one] at h1; exact h1.congr fun k ↦ (hseq_coe k).symm
  exact le_of_tendsto (((continuous_jumpCumulAlong sys N st α).tendsto Δ).comp hseq_lim)
    (Eventually.of_forall fun k ↦ (hseq_lt k).le)

theorem pdmpJumpStep_of_time_top {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) {st : PdmpJumpState M m} (ht : st.time = ⊤) :
    pdmpJumpStep sys N ω st = st := by
  let _ := sys.rate
  have hopt : (st.time : Option ℝ≥0) = none := ht; unfold pdmpJumpStep; rw [hopt]

theorem pdmpJumpStep_of_waitMin_top {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) {st : PdmpJumpState M m} {τ : ℝ≥0}
    (ht : st.time = (τ : WithTop ℝ≥0)) (hw : jumpWaitMin sys N ω st = ⊤) :
    pdmpJumpStep sys N ω st = ⟨⊤, st.count, st.slow, st.cumul⟩ := by
  have h1 : (st.time : Option ℝ≥0) = some τ := ht
  have h2 : (jumpWaitMin sys N ω st : Option ℝ≥0) = none := hw
  unfold pdmpJumpStep; rw [h1, h2]

theorem pdmpJumpStep_of_waitMin_coe {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) {st : PdmpJumpState M m} {τ Δ : ℝ≥0}
    (ht : st.time = (τ : WithTop ℝ≥0)) (hw : jumpWaitMin sys N ω st = (Δ : WithTop ℝ≥0)) :
    pdmpJumpStep sys N ω st =
      ⟨((τ + Δ : ℝ≥0) : WithTop ℝ≥0),
        fun α ↦ if jumpWaitChan sys N ω st α = (Δ : WithTop ℝ≥0) then st.count α + 1
          else st.count α,
        odeFlow sys (jumpConc sys N st.count) st.slow Δ,
        fun α ↦ jumpCumulAlong sys N st α Δ⟩ := by
  have h1 : (st.time : Option ℝ≥0) = some τ := ht
  have h2 : (jumpWaitMin sys N ω st : Option ℝ≥0) = some Δ := hw
  unfold pdmpJumpStep; rw [h1, h2]

theorem exists_min_chan_of_waitMin_coe {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) {Δ : ℝ≥0}
    (hw : jumpWaitMin sys N ω st = (Δ : WithTop ℝ≥0)) :
    ∃ α₀ : Fin M, jumpWaitChan sys N ω st α₀ = (Δ : WithTop ℝ≥0) := by
  have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact WithTop.coe_ne_top (hw.symm.trans (by simp [jumpWaitMin, hempty]))
  obtain ⟨α₀, _, hα₀_eq⟩ := Finset.exists_mem_eq_inf Finset.univ hM_ne (jumpWaitChan sys N ω st)
  exact ⟨α₀, hα₀_eq.symm.trans hw⟩

/-- Monotonicity of jump times in the step index `n`. -/
theorem pdmpJumpState_time_mono {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) : Monotone (fun n ↦ (pdmpJumpState sys N ω n).time) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [pdmpJumpState_succ]; set st := pdmpJumpState sys N ω n
  cases hτ : st.time using WithTop.recTopCoe with
  | top => rw [pdmpJumpStep_of_time_top sys N ω hτ, hτ]
  | coe τ =>
    cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
    | top => rw [pdmpJumpStep_of_waitMin_top sys N ω hτ hw]; exact le_top
    | coe Δ =>
      rw [pdmpJumpStep_of_waitMin_coe sys N ω hτ hw]
      exact hτ ▸ WithTop.coe_le_coe.mpr le_self_add

/-- Monotonicity of channel jump counts in the step index `n`. -/
theorem pdmpJumpState_count_mono {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) : Monotone (fun n ↦ (pdmpJumpState sys N ω n).count) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [pdmpJumpState_succ]; set st := pdmpJumpState sys N ω n
  cases hτ : st.time using WithTop.recTopCoe with
  | top => rw [pdmpJumpStep_of_time_top sys N ω hτ]
  | coe τ =>
    cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
    | top => rw [pdmpJumpStep_of_waitMin_top sys N ω hτ hw]
    | coe Δ =>
      rw [pdmpJumpStep_of_waitMin_coe sys N ω hτ hw]
      intro α; dsimp only; split_ifs <;> omega

private def JumpStateInv {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M)
    (n : ℕ) (st : PdmpJumpState M m) : Prop :=
  ∀ τ : ℝ≥0, st.time = (τ : WithTop ℝ≥0) →
    (∀ α : Fin M,
      chanArrival (ω α) (st.count α) ≤ (N : ℝ≥0) * st.cumul α ∧
      (N : ℝ≥0) * st.cumul α < chanArrival (ω α) (st.count α + 1) ∧
      st.cumul α ≤ Real.toNNReal (sys.rateBound * (τ : ℝ))) ∧
    n ≤ ∑ α : Fin M, st.count α

private lemma jumpStateInv_pdmpJumpState {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ) :
    JumpStateInv sys N ω n (pdmpJumpState sys N ω n) := by
  have hN_pos : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr hN
  induction n with
  | zero =>
    intro τ hτ; rw [pdmpJumpState_zero] at hτ ⊢
    obtain rfl : τ = 0 := WithTop.coe_inj.mp hτ.symm
    refine ⟨fun α ↦ ⟨?_, ?_, by simp⟩, by simp⟩
    · simp [chanArrival, TauCeti.Probability.arrival_zero]
    · simp only [Pi.zero_apply, mul_zero, zero_add, chanArrival,
        TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero]
      exact (hω α).1 0
  | succ n ih =>
    intro τ hτ; rw [pdmpJumpState_succ] at hτ ⊢; set st := pdmpJumpState sys N ω n
    cases hτ₀ : st.time using WithTop.recTopCoe with
    | top =>
      rw [pdmpJumpStep_of_time_top sys N ω hτ₀, hτ₀] at hτ
      exact (WithTop.coe_ne_top hτ.symm).elim
    | coe τ₀ =>
      obtain ⟨hα_ih, hsum_ih⟩ := ih τ₀ hτ₀
      cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
      | top =>
        rw [pdmpJumpStep_of_waitMin_top sys N ω hτ₀ hw] at hτ
        exact (WithTop.coe_ne_top hτ.symm).elim
      | coe Δ =>
        rw [pdmpJumpStep_of_waitMin_coe sys N ω hτ₀ hw] at hτ ⊢
        obtain rfl : τ = τ₀ + Δ := WithTop.coe_inj.mp hτ.symm
        obtain ⟨α₀, hwα₀⟩ := exists_min_chan_of_waitMin_coe sys N ω st hw
        refine ⟨fun α ↦ ?_, ?_⟩
        · obtain ⟨harr_le, harr_lt, hcum_le⟩ := hα_ih α
          have hlt_th : st.cumul α < jumpThresh N ω α (st.count α) :=
            (lt_div_iff₀ hN_pos).mpr (by simpa [mul_comm] using harr_lt)
          have hcum_bound : jumpCumulAlong sys N st α Δ ≤
              Real.toNNReal (sys.rateBound * ((τ₀ + Δ : ℝ≥0) : ℝ)) := by
            have hint := integral_rateAlong_sub_le sys (jumpConc sys N st.count) st.slow α
              (zero_le (a := Δ))
            simp only [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero] at hint
            have hadd := add_le_add hcum_le (Real.toNNReal_mono hint)
            rw [← Real.toNNReal_add (mul_nonneg sys.rateBound_pos.le τ₀.coe_nonneg)
              (mul_nonneg sys.rateBound_pos.le Δ.coe_nonneg)] at hadd
            exact hadd.trans_eq (congrArg Real.toNNReal (by rw [NNReal.coe_add]; ring))
          by_cases hwin : jumpWaitChan sys N ω st α = (Δ : WithTop ℝ≥0)
          · obtain ⟨_, heq_th⟩ := jumpCumulAlong_eq_of_jumpWaitChan_eq sys N ω st α hlt_th hwin
            have hmul : (N : ℝ≥0) * jumpCumulAlong sys N st α Δ =
                chanArrival (ω α) (st.count α + 1) := by
              rw [heq_th, jumpThresh, mul_div_cancel₀ _ hN_pos.ne']
            dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hwin).elim, hmul]
            refine ⟨le_rfl, ?_, hcum_bound⟩
            conv_rhs => rw [chanArrival, TauCeti.Probability.arrival_succ]
            exact lt_add_of_pos_right _ ((hω α).1 (st.count α + 1))
          · have hlt_cum := (coe_lt_jumpWaitChan_iff sys N ω st α Δ).mp
              (lt_of_le_of_ne (hw ▸ Finset.inf_le (Finset.mem_univ α)) (Ne.symm hwin))
            have hle_cum : st.cumul α ≤ jumpCumulAlong sys N st α Δ := by simp [jumpCumulAlong]
            dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hwin h).elim]
            exact ⟨harr_le.trans (mul_le_mul_of_nonneg_left hle_cum zero_le),
              by simpa [jumpThresh, mul_comm] using (lt_div_iff₀ hN_pos).mp hlt_cum, hcum_bound⟩
        · dsimp only
          have hsum_lt : ∑ α : Fin M, st.count α < ∑ α : Fin M,
              (if jumpWaitChan sys N ω st α = (Δ : WithTop ℝ≥0)
                then st.count α + 1 else st.count α) :=
            Finset.sum_lt_sum (fun α _ ↦ by split_ifs <;> omega) ⟨α₀, Finset.mem_univ α₀, by
              rw [ite_eq_left_iff.mpr fun h ↦ (h hwα₀).elim]; exact Nat.lt_succ_self _⟩
          omega

/-- Lower arrival bound: for $N > 0$ and good $\omega$, at every finite jump state $n$,
$\tau^\alpha_{k_n(\alpha)}(\omega) \le N \Lambda_{n,\alpha}$. -/
theorem pdmpJumpState_arrival_le_mul_cumul {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ)
    (ht : (pdmpJumpState sys N ω n).time ≠ ⊤) (α : Fin M) :
    TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j)
        ((pdmpJumpState sys N ω n).count α) (ω α) ≤
      (N : ℝ≥0) * (pdmpJumpState sys N ω n).cumul α := by
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp ht
  exact ((jumpStateInv_pdmpJumpState sys hN hω n τ hτ.symm).1 α).1

/-- Upper arrival bound: for $N > 0$ and good $\omega$, at every finite jump state $n$,
$N \Lambda_{n,\alpha} < \tau^\alpha_{k_n(\alpha) + 1}(\omega)$. -/
theorem pdmpJumpState_mul_cumul_lt_arrival {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ)
    (ht : (pdmpJumpState sys N ω n).time ≠ ⊤) (α : Fin M) :
    (N : ℝ≥0) * (pdmpJumpState sys N ω n).cumul α <
      TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j)
        ((pdmpJumpState sys N ω n).count α + 1) (ω α) := by
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp ht
  exact ((jumpStateInv_pdmpJumpState sys hN hω n τ hτ.symm).1 α).2.1

/-- Linear intensity bound: for $N > 0$ and good $\omega$, at every finite jump state $n$,
$\Lambda_{n,\alpha} \le K \tau_n$. -/
theorem pdmpJumpState_cumul_le_rateBound_mul_time {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ)
    (ht : (pdmpJumpState sys N ω n).time ≠ ⊤) (α : Fin M) :
    (pdmpJumpState sys N ω n).cumul α ≤
      Real.toNNReal (sys.rateBound * ((pdmpJumpState sys N ω n).time.untop ht : ℝ)) :=
  ((jumpStateInv_pdmpJumpState sys hN hω n _ (WithTop.coe_untop _ ht).symm).1 α).2.2

/-- Total jump count bound: for $N > 0$ and good $\omega$, at every finite jump state $n$,
$n \le \sum_\alpha k_n(\alpha)$. -/
theorem pdmpJumpState_le_sum_count {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ)
    (ht : (pdmpJumpState sys N ω n).time ≠ ⊤) :
    n ≤ ∑ α : Fin M, (pdmpJumpState sys N ω n).count α := by
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp ht
  exact (jumpStateInv_pdmpJumpState sys hN hω n τ hτ.symm).2

/-- Strict monotonicity of finite jump times: if $\tau_{n+1} < \infty$, then
$\tau_n < \tau_{n+1}$. -/
theorem pdmpJumpState_time_strictMono_of_ne_top {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) {n : ℕ}
    (ht : (pdmpJumpState sys N ω (n + 1)).time ≠ ⊤) :
    (pdmpJumpState sys N ω n).time < (pdmpJumpState sys N ω (n + 1)).time := by
  have hN_pos : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr hN
  rw [pdmpJumpState_succ] at ht ⊢; set st := pdmpJumpState sys N ω n
  cases hτ₀ : st.time using WithTop.recTopCoe with
  | top => rw [pdmpJumpStep_of_time_top sys N ω hτ₀, hτ₀] at ht; exact (ht rfl).elim
  | coe τ₀ =>
    cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
    | top => rw [pdmpJumpStep_of_waitMin_top sys N ω hτ₀ hw] at ht; exact (ht rfl).elim
    | coe Δ =>
      rw [pdmpJumpStep_of_waitMin_coe sys N ω hτ₀ hw]
      obtain ⟨α₀, hwα₀⟩ := exists_min_chan_of_waitMin_coe sys N ω st hw
      have harr_lt : (N : ℝ≥0) * st.cumul α₀ < chanArrival (ω α₀) (st.count α₀ + 1) :=
        pdmpJumpState_mul_cumul_lt_arrival sys hN hω n (by rw [hτ₀]; exact WithTop.coe_ne_top) α₀
      obtain ⟨hΔ_pos, _⟩ := jumpCumulAlong_eq_of_jumpWaitChan_eq sys N ω st α₀
        ((lt_div_iff₀ hN_pos).mpr (by simpa [mul_comm] using harr_lt)) hwα₀
      exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right τ₀ hΔ_pos)

/-- **Pathwise non-explosion**: for $N > 0$, good $\omega$, and any finite horizon $T \ge 0$,
the jump times eventually strictly exceed $T$. -/
theorem pdmpJumpState_nonexplosion {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (T : ℝ≥0) :
    ∃ n : ℕ, (T : WithTop ℝ≥0) < (pdmpJumpState sys N ω n).time := by
  let R := Real.toNNReal ((N : ℝ) * sys.rateBound * (T : ℝ))
  let n := 1 + ∑ α : Fin M, unitPoissonCount (ω α) R
  refine ⟨n, ?_⟩; by_contra! hle
  have ht : (pdmpJumpState sys N ω n).time ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
  let τ := (pdmpJumpState sys N ω n).time.untop ht
  have hτ_le : τ ≤ T := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ ht).symm ▸ hle)
  have hcount_le : ∀ α : Fin M, (pdmpJumpState sys N ω n).count α ≤ unitPoissonCount (ω α) R := by
    intro α
    have h1 : (N : ℝ) * ((pdmpJumpState sys N ω n).cumul α : ℝ) ≤
        (N : ℝ) * (sys.rateBound * (τ : ℝ)) := by
      have h0 := NNReal.coe_le_coe.mpr
        (pdmpJumpState_cumul_le_rateBound_mul_time sys hN hω n ht α)
      rw [Real.coe_toNNReal _ (mul_nonneg sys.rateBound_pos.le τ.coe_nonneg)] at h0
      exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg N)
    have hmul_le : (N : ℝ≥0) * (pdmpJumpState sys N ω n).cumul α ≤ R := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) sys.rateBound_pos.le)
          T.coe_nonneg)]
      exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hτ_le) sys.rateBound_pos.le) (Nat.cast_nonneg N)).trans_eq
        (by ring))
    obtain ⟨_, hR_lt⟩ := (unitPoissonCount_eq_iff_of_good (hω α) (t := R)
      (k := unitPoissonCount (ω α) R)).mp rfl
    by_contra! hgt
    exact not_lt_of_ge ((monotone_arrival _ (ω α) hgt).trans
      ((pdmpJumpState_arrival_le_mul_cumul sys hN hω n ht α).trans hmul_le)) hR_lt
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun α _ ↦ hcount_le α
  have hn_le := pdmpJumpState_le_sum_count sys hN hω n ht
  omega

end JumpStateRecursion

/-! ### 3. Sample Path `pdmpSamplePath`, Kurtz Time-Change Identity, Measurability, and Law -/

section SamplePathAndLaw

/-- Fallback zero-flux trajectory used on null sets of bad realizations. -/
def zeroFluxTrajectory {M d m : ℕ} (sys : PdmpSystem M d m) : PdmpTrajectory sys where
  flux := fun _ ↦ 0
  conc := ProbabilityTheory.SkorokhodSpace.const sys.initConc
  slow := odeFlow sys sys.initConc sys.initSlow
  conc_eq := fun t i ↦ by simp
  slow_eq := fun t j ↦ odeFlow_eq_integral sys sys.initConc sys.initSlow t j

/-- Abstract piecewise jump-time, count, and slow-state data for a PDMP trajectory. -/
structure PiecewisePdmpData {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) where
  /-- Sequence of jump times $\tau_n \in [0, \infty]$ with $\tau_0 = 0$. -/
  τ : ℕ → WithTop ℝ≥0
  /-- Cumulative jump counts $c_n \in \mathbb{N}^M$ active on $[\tau_n, \tau_{n+1})$. -/
  c : ℕ → Fin M → ℕ
  /-- Continuous slow state $u_n \in \mathbb{R}^m$ at jump time $\tau_n$. -/
  u : ℕ → Fin m → ℝ
  τ_zero : τ 0 = (0 : WithTop ℝ≥0)
  τ_mono : Monotone τ
  τ_strict : ∀ k, τ (k + 1) ≠ ⊤ → τ k < τ (k + 1)
  τ_nonexp : ∀ T : ℝ≥0, ∃ n : ℕ, (T : WithTop ℝ≥0) < τ n
  c_zero : c 0 = 0
  c_mono : Monotone c
  u_zero : u 0 = sys.initSlow
  u_succ : ∀ k (hk0 : τ k ≠ ⊤) (hk1 : τ (k + 1) ≠ ⊤),
    u (k + 1) = odeFlow sys (jumpConc sys N (c k)) (u k)
      ((τ (k + 1)).untop hk1 - (τ k).untop hk0)

/-- Active inter-jump segment index at time $t$. -/
def pwIndex {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) : ℕ :=
  Nat.find (D.τ_nonexp t) - 1

private lemma pwIndex_add_one {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) :
    Nat.find (D.τ_nonexp t) = pwIndex D t + 1 := by
  have hm_pos : 0 < Nat.find (D.τ_nonexp t) := by
    by_contra! h0; have hspec := Nat.find_spec (D.τ_nonexp t)
    rw [Nat.le_zero.mp h0, D.τ_zero] at hspec
    exact not_lt_of_ge (WithTop.coe_le_coe.mpr (zero_le (a := t))) hspec
  exact (Nat.sub_add_cancel hm_pos).symm

theorem pwTime_le {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) : D.τ (pwIndex D t) ≤ (t : WithTop ℝ≥0) :=
  le_of_not_gt fun hgt ↦
    Nat.find_min (D.τ_nonexp t) (by rw [pwIndex_add_one]; exact Nat.lt_succ_self _) hgt

theorem lt_pwTime_succ {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) : (t : WithTop ℝ≥0) < D.τ (pwIndex D t + 1) := by
  rw [← pwIndex_add_one]; exact Nat.find_spec (D.τ_nonexp t)

theorem pwTime_ne_top {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) : D.τ (pwIndex D t) ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (pwTime_le D t)

theorem pwIndex_eq_of_mem {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) {t : ℝ≥0} {k : ℕ}
    (hlo : D.τ k ≤ (t : WithTop ℝ≥0)) (hhi : (t : WithTop ℝ≥0) < D.τ (k + 1)) :
    pwIndex D t = k := by
  have hm_le : Nat.find (D.τ_nonexp t) ≤ k + 1 := Nat.find_min' (D.τ_nonexp t) hhi
  have hk_lt : k < Nat.find (D.τ_nonexp t) := by
    by_contra! hle; exact not_lt_of_ge ((D.τ_mono hle).trans hlo) (Nat.find_spec (D.τ_nonexp t))
  rw [pwIndex, show Nat.find (D.τ_nonexp t) = k + 1 by omega, Nat.add_sub_cancel]

private lemma monotone_pwIndex {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) : Monotone (pwIndex D) := fun s t hst ↦ by
  by_contra! hgt
  exact not_lt_of_ge (((D.τ_mono (Nat.succ_le_of_lt hgt)).trans (pwTime_le D s)).trans
    (WithTop.coe_le_coe.mpr hst)) (lt_pwTime_succ D t)

private lemma pwIndex_zero {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) : pwIndex D 0 = 0 := by
  by_contra hne; obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hle := pwTime_le D 0; rw [hk] at hle
  exact not_lt_of_ge hle (lt_of_le_of_lt (le_of_eq_of_le D.τ_zero.symm (D.τ_mono (Nat.zero_le k)))
    (D.τ_strict k (ne_top_of_le_ne_top WithTop.coe_ne_top hle)))

/-- Piecewise-constant reaction flux trajectory associated with `D`. -/
@[expose]
def pwFlux {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (α : Fin M) (t : ℝ≥0) : ℝ :=
  ((D.c (pwIndex D t) α : ℝ) / (N : ℝ))

theorem pwFlux_def {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (α : Fin M) (t : ℝ≥0) :
    pwFlux D α t = ((D.c (pwIndex D t) α : ℝ) / (N : ℝ)) := rfl

/-- Piecewise-constant concentration trajectory associated with `D`. -/
@[expose]
def pwConc {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) : Fin d → ℝ :=
  jumpConc sys N (D.c (pwIndex D t))

theorem pwConc_def {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) :
    pwConc D t = jumpConc sys N (D.c (pwIndex D t)) := rfl

/-- Piecewise ODE slow-state trajectory associated with `D`. -/
@[expose]
def pwSlow {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) : Fin m → ℝ :=
  odeFlow sys (jumpConc sys N (D.c (pwIndex D t))) (D.u (pwIndex D t))
    (t - (D.τ (pwIndex D t)).untop (pwTime_ne_top D t))

theorem isCadlag_comp_pwIndex {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) {E : Type*} [PseudoMetricSpace E] (F : ℕ → E) :
    IsCadlag (fun t ↦ F (pwIndex D t)) where
  isRightContinuous t := by
    let k := pwIndex D t; have hlo := pwTime_le D t; have hhi := lt_pwTime_succ D t
    cases hw : D.τ (k + 1) using WithTop.recTopCoe with
    | top =>
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      change F (pwIndex D t) = F (pwIndex D s)
      rw [pwIndex_eq_of_mem D (hlo.trans (WithTop.coe_le_coe.mpr (le_of_lt hs)))
        (hw ▸ WithTop.coe_lt_top s)]
    | coe _ =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (WithTop.coe_lt_coe.mp (hw ▸ hhi))] with s hs
      rw [pwIndex_eq_of_mem D (hlo.trans (WithTop.coe_le_coe.mpr hs.1.le))
        (hw ▸ WithTop.coe_lt_coe.mpr hs.2)]
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
    · exact ⟨F 0, by rw [show Set.Iio (0 : ℝ≥0) =
      ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · let k := pwIndex D t; have htk := pwTime_ne_top D t; let τ := (D.τ k).untop htk
      have hτ_le : τ ≤ t := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htk).symm ▸ pwTime_le D t)
      rcases eq_or_lt_of_le hτ_le with hτ_eq | hτ_lt
      · have hk_ne : k ≠ 0 := fun hk0 ↦ absurd ((WithTop.coe_inj.mp
          ((WithTop.coe_untop _ htk).trans ((congrArg D.τ hk0).trans D.τ_zero))).symm.trans hτ_eq)
          ht_pos.ne
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne; rw [Nat.succ_eq_add_one] at hk'
        have htk1 : D.τ (k' + 1) ≠ ⊤ := by rwa [← hk']
        have hlt_time := D.τ_strict k' htk1; have htk' : D.τ k' ≠ ⊤ := ne_top_of_lt hlt_time
        have huntop : (D.τ (k' + 1)).untop htk1 = τ := WithTop.coe_inj.mp
          ((WithTop.coe_untop _ htk1).trans (by rw [← hk', WithTop.coe_untop]))
        have hτ'_lt : (D.τ k').untop htk' < t := by
          rw [← WithTop.coe_lt_coe, WithTop.coe_untop, ← hτ_eq, ← huntop, WithTop.coe_untop]
          exact hlt_time
        refine ⟨F k', tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hτ'_lt] with s hs
        rw [pwIndex_eq_of_mem D
          (by rw [← WithTop.coe_untop _ htk']; exact WithTop.coe_le_coe.mpr hs.1.le)
          ((WithTop.coe_lt_coe.mpr hs.2).trans_eq (by rw [← hτ_eq, ← huntop, WithTop.coe_untop]))]
      · refine ⟨F k, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hτ_lt] with s hs
        rw [pwIndex_eq_of_mem D
          (by rw [← WithTop.coe_untop _ htk]; exact WithTop.coe_le_coe.mpr hs.1.le)
          ((WithTop.coe_lt_coe.mpr hs.2).trans (lt_pwTime_succ D t))]

private lemma isCadlag_pwConc {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (D : PiecewisePdmpData sys N) : IsCadlag (pwConc D) :=
  isCadlag_comp_pwIndex D (fun k ↦ jumpConc sys N (D.c k))

theorem pwSlow_eq_of_pwIndex {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) {s : ℝ≥0} {k : ℕ}
    (hk : pwIndex D s = k) (htk : D.τ k ≠ ⊤) :
    pwSlow D s = odeFlow sys (jumpConc sys N (D.c k)) (D.u k) (s - (D.τ k).untop htk) := by
  dsimp only [pwSlow]
  have h1 : (D.τ (pwIndex D s)).untop (pwTime_ne_top D s) = (D.τ k).untop htk :=
    WithTop.coe_inj.mp (by rw [WithTop.coe_untop, hk, WithTop.coe_untop])
  rw [h1]; congr 2 <;> rw [hk]

private lemma pwSlow_eq_on {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (k : ℕ) (htk : D.τ k ≠ ⊤) {s : ℝ≥0}
    (hlo : (D.τ k).untop htk ≤ s) (hhi : (s : WithTop ℝ≥0) ≤ D.τ (k + 1)) :
    pwSlow D s = odeFlow sys (jumpConc sys N (D.c k)) (D.u k) (s - (D.τ k).untop htk) := by
  rcases lt_or_eq_of_le hhi with hlt | heq
  · exact pwSlow_eq_of_pwIndex D
      (pwIndex_eq_of_mem D
        (by rw [← WithTop.coe_untop _ htk]; exact WithTop.coe_le_coe.mpr hlo) hlt) htk
  · have htk1 : D.τ (k + 1) ≠ ⊤ := heq ▸ WithTop.coe_ne_top
    have hhi2 : (s : WithTop ℝ≥0) < D.τ (k + 2) := by
      cases h2 : D.τ (k + 2) using WithTop.recTopCoe with
      | top => exact WithTop.coe_lt_top s
      | coe _ =>
        rw [heq, ← h2]
        exact D.τ_strict (k + 1) (h2 ▸ WithTop.coe_ne_top)
    rw [pwSlow_eq_of_pwIndex D (pwIndex_eq_of_mem D heq.symm.le hhi2) htk1]
    have hs_eq : (D.τ (k + 1)).untop htk1 = s :=
      WithTop.coe_inj.mp ((WithTop.coe_untop _ htk1).trans heq.symm)
    rw [hs_eq, tsub_self, odeFlow_zero, D.u_succ k htk htk1, hs_eq]

private lemma continuousOn_pwSlow_Iic {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (k : ℕ) (htk : D.τ k ≠ ⊤) :
    ContinuousOn (pwSlow D) (Set.Iic ((D.τ k).untop htk)) := by
  induction k with
  | zero =>
    rw [WithTop.coe_inj.mp ((WithTop.coe_untop _ htk).trans D.τ_zero),
      show Set.Iic (0 : ℝ≥0) = {0} by ext x; simp]
    exact continuousOn_singleton _ 0
  | succ k ih =>
    have hlt_time := D.τ_strict k htk; have htk0 : D.τ k ≠ ⊤ := ne_top_of_lt hlt_time
    let τ₀ := (D.τ k).untop htk0; let τ₁ := (D.τ (k + 1)).untop htk
    have hτ₀₁ : τ₀ ≤ τ₁ := le_of_lt (WithTop.coe_lt_coe.mp
      ((WithTop.coe_untop _ htk0).symm ▸ (WithTop.coe_untop _ htk).symm ▸ hlt_time))
    have hcc : ContinuousOn (pwSlow D) (Set.Icc τ₀ τ₁) :=
      ((odeFlow sys (jumpConc sys N (D.c k)) (D.u k)).continuous.comp
        (continuous_id.sub (continuous_const : Continuous fun _ : ℝ≥0 ↦ τ₀))).continuousOn.congr
        fun s hs ↦ pwSlow_eq_on D k htk0 hs.1
          ((WithTop.coe_untop _ htk).symm ▸ WithTop.coe_le_coe.mpr hs.2)
    have hunion : Set.Iic τ₁ = Set.Iic τ₀ ∪ Set.Icc τ₀ τ₁ := by
      ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun hs ↦ (le_total s τ₀).imp id fun h ↦ ⟨h, hs⟩,
        fun hs ↦ hs.elim (fun h ↦ h.trans hτ₀₁) And.right⟩
    change ContinuousOn (pwSlow D) (Set.Iic τ₁); rw [hunion]
    exact (ih htk0).union_of_isClosed hcc isClosed_Iic isClosed_Icc

private lemma continuous_pwSlow {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) : Continuous (pwSlow D) := by
  rw [continuous_iff_continuousAt]; intro t
  let k := pwIndex D t; have htk := pwTime_ne_top D t; let τ₀ := (D.τ k).untop htk
  cases hw : D.τ (k + 1) using WithTop.recTopCoe with
  | top =>
    have hci : ContinuousOn (pwSlow D) (Set.Ici τ₀) :=
      ((odeFlow sys (jumpConc sys N (D.c k)) (D.u k)).continuous.comp
        (continuous_id.sub (continuous_const : Continuous fun _ : ℝ≥0 ↦ τ₀))).continuousOn.congr
        fun s hs ↦ pwSlow_eq_on D k htk hs (hw ▸ le_top)
    have huniv : (Set.univ : Set ℝ≥0) = Set.Iic τ₀ ∪ Set.Ici τ₀ := by
      ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
      exact le_total s τ₀
    exact (continuousOn_univ.mp (huniv ▸ (continuousOn_pwSlow_Iic D k htk).union_of_isClosed hci
      isClosed_Iic isClosed_Ici)).continuousAt
  | coe _ =>
    have htk1 : D.τ (k + 1) ≠ ⊤ := hw ▸ WithTop.coe_ne_top
    have ht_lt : t < (D.τ (k + 1)).untop htk1 :=
      WithTop.coe_lt_coe.mp ((WithTop.coe_untop _ htk1).symm ▸ hw ▸ lt_pwTime_succ D t)
    exact ((continuousOn_pwSlow_Iic D (k + 1) htk1).mono
      (Iio_subset_Iic_self : Set.Iio ((D.τ (k + 1)).untop htk1) ⊆ Set.Iic _)).continuousAt
      (isOpen_Iio.mem_nhds ht_lt)

private lemma pw_seg_integral_shift {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (k : ℕ) (htk : D.τ k ≠ ⊤) {s : ℝ≥0}
    (hlo : (D.τ k).untop htk ≤ s) (hhi : (s : WithTop ℝ≥0) ≤ D.τ (k + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : (Fin d → ℝ) → (Fin m → ℝ) → E) :
    let τ₀ := (D.τ k).untop htk
    (∫ r in (τ₀ : ℝ)..(s : ℝ), Φ (pwConc D r.toNNReal) (pwSlow D r.toNNReal)) =
      ∫ u in (0 : ℝ)..((s - τ₀ : ℝ≥0) : ℝ),
        Φ (jumpConc sys N (D.c k))
          (odeFlow sys (jumpConc sys N (D.c k)) (D.u k) u.toNNReal) := by
  intro τ₀
  have hseg : ∀ r ∈ Set.Ioo (τ₀ : ℝ) (s : ℝ),
      pwConc D r.toNNReal = jumpConc sys N (D.c k) ∧
      pwSlow D r.toNNReal = odeFlow sys (jumpConc sys N (D.c k)) (D.u k)
        (Real.toNNReal (r - (τ₀ : ℝ))) := fun r hr ↦ by
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg τ₀).trans hr.1.le
    have hlo_r : D.τ k ≤ (r.toNNReal : WithTop ℝ≥0) := by
      rw [← WithTop.coe_untop _ htk, WithTop.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal r hr0]
      exact hr.1.le
    have hhi_r : (r.toNNReal : WithTop ℝ≥0) < D.τ (k + 1) :=
      (WithTop.coe_lt_coe.mpr (by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]; exact hr.2)).trans_le hhi
    have hidx := pwIndex_eq_of_mem D hlo_r hhi_r
    refine ⟨by simp [pwConc, hidx], ?_⟩
    rw [pwSlow_eq_of_pwIndex D hidx htk]; congr 1; apply NNReal.coe_injective
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal r hr0]; exact hr.1.le)),
      Real.coe_toNNReal r hr0, Real.coe_toNNReal _ (sub_nonneg.mpr hr.1.le)]
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hlo),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      (fun r hr ↦ by rw [(hseg r hr).1, (hseg r hr).2]),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hlo)]
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ Φ (jumpConc sys N (D.c k))
      (odeFlow sys (jumpConc sys N (D.c k)) (D.u k) u.toNNReal))
    (τ₀ : ℝ) (a := (τ₀ : ℝ)) (b := (s : ℝ))
  simp only [sub_self] at hsub
  have hcoe : (s : ℝ) - (τ₀ : ℝ) = ((s - τ₀ : ℝ≥0) : ℝ) := (NNReal.coe_sub hlo).symm
  rw [hcoe] at hsub; exact hsub

private lemma pwSlow_integral_seg {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (k : ℕ) (htk : D.τ k ≠ ⊤) {s : ℝ≥0}
    (hlo : (D.τ k).untop htk ≤ s) (hhi : (s : WithTop ℝ≥0) ≤ D.τ (k + 1)) (j : Fin m) :
    pwSlow D ((D.τ k).untop htk) j +
      ∫ r in (((D.τ k).untop htk : ℝ≥0) : ℝ)..(s : ℝ),
        sys.drift (pwSlow D r.toNNReal) (pwConc D r.toNNReal) j = pwSlow D s j := by
  let τ₀ := (D.τ k).untop htk
  have hshift := pw_seg_integral_shift D k htk hlo hhi (fun x u ↦ sys.drift u x j)
  dsimp only at hshift
  have hint := odeFlow_eq_integral sys (jumpConc sys N (D.c k)) (D.u k) (s - τ₀) j
  have hτ₀_slow : pwSlow D τ₀ = D.u k := by
    rw [pwSlow_eq_on D k htk le_rfl ((WithTop.coe_untop _ htk).symm ▸ D.τ_mono (Nat.le_succ k)),
      tsub_self, odeFlow_zero]
  have hs_slow : pwSlow D s = odeFlow sys (jumpConc sys N (D.c k)) (D.u k) (s - τ₀) :=
    pwSlow_eq_on D k htk hlo hhi
  change pwSlow D τ₀ j + _ = _; rw [hshift, hτ₀_slow, ← hint, hs_slow]

private def pwConcSk {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (D : PiecewisePdmpData sys N) : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ) :=
  ⟨pwConc D, isCadlag_pwConc sys N D⟩

private def pwSlowC {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (D : PiecewisePdmpData sys N) : C(ℝ≥0, Fin m → ℝ) :=
  ⟨pwSlow D, continuous_pwSlow D⟩

private lemma pwSlow_integral_split {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (a b : ℝ≥0) (j : Fin m)
    (ha : pwSlow D a j = sys.initSlow j +
      ∫ r in (0 : ℝ)..(a : ℝ), sys.drift (pwSlow D r.toNNReal) (pwConc D r.toNNReal) j)
    (hseg : pwSlow D a j + ∫ r in (a : ℝ)..(b : ℝ),
      sys.drift (pwSlow D r.toNNReal) (pwConc D r.toNNReal) j = pwSlow D b j) :
    pwSlow D b j = sys.initSlow j +
      ∫ r in (0 : ℝ)..(b : ℝ), sys.drift (pwSlow D r.toNNReal) (pwConc D r.toNNReal) j := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_drift_comp sys (pwConcSk sys N D) (pwSlowC sys N D) j 0 (a : ℝ))
    (intervalIntegrable_drift_comp sys (pwConcSk sys N D) (pwSlowC sys N D) j (a : ℝ) (b : ℝ))
  change _ = sys.initSlow j + ∫ r in (0 : ℝ)..(b : ℝ),
    sys.drift (pwSlowC sys N D r.toNNReal) (pwConcSk sys N D r.toNNReal) j
  rw [← hadj, ← add_assoc]
  change _ = (sys.initSlow j + ∫ r in (0 : ℝ)..(a : ℝ),
      sys.drift (pwSlow D r.toNNReal) (pwConc D r.toNNReal) j) +
    ∫ r in (a : ℝ)..(b : ℝ), sys.drift (pwSlow D r.toNNReal) (pwConc D r.toNNReal) j
  rw [← ha]; exact hseg.symm

private lemma pwSlow_integral_at_node {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (k : ℕ) (htk : D.τ k ≠ ⊤) (j : Fin m) :
    pwSlow D ((D.τ k).untop htk) j = sys.initSlow j +
      ∫ r in (0 : ℝ)..(((D.τ k).untop htk : ℝ≥0) : ℝ),
        sys.drift (pwSlow D r.toNNReal) (pwConc D r.toNNReal) j := by
  induction k with
  | zero =>
    have h0 : (D.τ 0).untop htk = 0 := WithTop.coe_inj.mp ((WithTop.coe_untop _ htk).trans D.τ_zero)
    have hrs0 : pwSlow D 0 = sys.initSlow := by
      rw [pwSlow_eq_of_pwIndex D (pwIndex_zero D) htk, h0, tsub_zero, odeFlow_zero, D.u_zero]
    simp [h0, hrs0]
  | succ k ih =>
    have hlt_time := D.τ_strict k htk; have htk0 : D.τ k ≠ ⊤ := ne_top_of_lt hlt_time
    let τ₀ := (D.τ k).untop htk0; let τ₁ := (D.τ (k + 1)).untop htk
    have hτ₀₁ : τ₀ ≤ τ₁ := le_of_lt (WithTop.coe_lt_coe.mp
      ((WithTop.coe_untop _ htk0).symm ▸ (WithTop.coe_untop _ htk).symm ▸ hlt_time))
    exact pwSlow_integral_split D τ₀ τ₁ j (ih htk0)
      (pwSlow_integral_seg D k htk0 hτ₀₁ (WithTop.coe_untop _ htk).le j)

/-- PDMP trajectory assembled from `PiecewisePdmpData`. -/
def piecewiseTrajectory {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) : PdmpTrajectory sys where
  flux α :=
    { toSkorokhod := ⟨pwFlux D α, isCadlag_comp_pwIndex D (fun k ↦ (D.c k α : ℝ) / (N : ℝ))⟩
      map_zero' := by change pwFlux D α 0 = 0; simp [pwFlux, pwIndex_zero D, D.c_zero]
      monotone' := fun s t hst ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (D.c_mono (monotone_pwIndex D hst) α)) (Nat.cast_nonneg N) }
  conc := pwConcSk sys N D
  slow := pwSlowC sys N D
  conc_eq := fun _ _ ↦ rfl
  slow_eq := fun t j ↦ by
    let k := pwIndex D t; have htk := pwTime_ne_top D t; let τ₀ := (D.τ k).untop htk
    have hτ₀_le : τ₀ ≤ t := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htk).symm ▸ pwTime_le D t)
    exact pwSlow_integral_split D τ₀ t j (pwSlow_integral_at_node D k htk j)
      (pwSlow_integral_seg D k htk hτ₀_le (lt_pwTime_succ D t).le j)

theorem piecewiseTrajectory_flux {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (α : Fin M) (t : ℝ≥0) :
    (piecewiseTrajectory D).flux α t = pwFlux D α t := by rfl

theorem piecewiseTrajectory_conc {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) :
    (piecewiseTrajectory D).conc t = pwConc D t := by rfl

theorem piecewiseTrajectory_slow {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) :
    (piecewiseTrajectory D).slow t = pwSlow D t := by rfl

/-- `PiecewisePdmpData` extracted from a good Poisson realization. -/
def sampleData {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) :
    PiecewisePdmpData sys N where
  τ n := (pdmpJumpState sys N ω n).time
  c n := (pdmpJumpState sys N ω n).count
  u n := (pdmpJumpState sys N ω n).slow
  τ_zero := by simp
  τ_mono := pdmpJumpState_time_mono sys N ω
  τ_strict _ hk := pdmpJumpState_time_strictMono_of_ne_top sys hN hω hk
  τ_nonexp := pdmpJumpState_nonexplosion sys hN hω
  c_zero := by simp
  c_mono := pdmpJumpState_count_mono sys N ω
  u_zero := by simp
  u_succ k hk0 hk1 := by
    let τ₀ := (pdmpJumpState sys N ω k).time.untop hk0
    have hτ₀ : (pdmpJumpState sys N ω k).time = (τ₀ : WithTop ℝ≥0) :=
      (WithTop.coe_untop _ hk0).symm
    have hstep := pdmpJumpState_succ sys N ω k; set st := pdmpJumpState sys N ω k
    cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
    | top => exact (hk1 (by rw [hstep, pdmpJumpStep_of_waitMin_top sys N ω hτ₀ hw])).elim
    | coe Δ =>
      have hst_eq := hstep.trans (pdmpJumpStep_of_waitMin_coe sys N ω hτ₀ hw)
      have htime : (pdmpJumpState sys N ω (k + 1)).time = ((τ₀ + Δ : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hst_eq]
      have hslow : (pdmpJumpState sys N ω (k + 1)).slow =
          odeFlow sys (jumpConc sys N st.count) st.slow Δ := by rw [hst_eq]
      have hΔ : (pdmpJumpState sys N ω (k + 1)).time.untop hk1 - τ₀ = Δ := by
        rw [WithTop.coe_inj.mp ((WithTop.coe_untop _ hk1).trans htime), add_tsub_cancel_left]
      rw [hslow, hΔ]

@[simp]
theorem sampleData_τ {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ) :
    (sampleData sys hN hω).τ n = (pdmpJumpState sys N ω n).time := by rfl

@[simp]
theorem sampleData_c {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ) :
    (sampleData sys hN hω).c n = (pdmpJumpState sys N ω n).count := by rfl

@[simp]
theorem sampleData_u {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (n : ℕ) :
    (sampleData sys hN hω).u n = (pdmpJumpState sys N ω n).slow := by rfl

/-- Exact jump-by-jump Kurtz random time-change PDMP sample path on `PdmpTrajectory sys`. -/
@[expose]
def pdmpSamplePath {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M) :
    PdmpTrajectory sys := by
  classical
  exact if h : 0 < N ∧ isGoodPoissonOmega ω then piecewiseTrajectory (sampleData sys h.1 h.2)
  else zeroFluxTrajectory sys

theorem pdmpSamplePath_eq_piecewise {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) :
    pdmpSamplePath sys N ω = piecewiseTrajectory (sampleData sys hN hω) := by
  rw [pdmpSamplePath]
  split_ifs with h
  · rfl
  · exact (h ⟨hN, hω⟩).elim

theorem pdmpSamplePath_eq_zeroFlux_of_not_good {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    {ω : PoissonOmega M} (h : ¬ (0 < N ∧ isGoodPoissonOmega ω)) :
    pdmpSamplePath sys N ω = zeroFluxTrajectory sys := by
  classical
  let _ := sys.initConc
  rw [pdmpSamplePath, dite_eq_right_iff.mpr fun hpos ↦ (h hpos).elim]

theorem pdmpSamplePath_of_not_good {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    {ω : PoissonOmega M} (h : ¬ (0 < N ∧ isGoodPoissonOmega ω)) :
    (pdmpSamplePath sys N ω).flux = 0 ∧
      (pdmpSamplePath sys N ω).conc = ProbabilityTheory.SkorokhodSpace.const sys.initConc ∧
      (pdmpSamplePath sys N ω).slow = odeFlow sys sys.initConc sys.initSlow := by
  rw [pdmpSamplePath_eq_zeroFlux_of_not_good sys N h]; exact ⟨rfl, rfl, rfl⟩

theorem pdmpSamplePath_flux_eq_of_mem {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) {t : ℝ≥0} {k : ℕ}
    (hlo : (pdmpJumpState sys N ω k).time ≤ (t : WithTop ℝ≥0))
    (hhi : (t : WithTop ℝ≥0) < (pdmpJumpState sys N ω (k + 1)).time) (α : Fin M) :
    (pdmpSamplePath sys N ω).flux α t =
      ((pdmpJumpState sys N ω k).count α : ℝ) / (N : ℝ) := by
  rw [pdmpSamplePath_eq_piecewise sys hN hω]; change pwFlux (sampleData sys hN hω) α t = _
  rw [pwFlux, pwIndex_eq_of_mem (sampleData sys hN hω) hlo hhi]; rfl

theorem pdmpSamplePath_conc_eq_of_mem {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) {t : ℝ≥0} {k : ℕ}
    (hlo : (pdmpJumpState sys N ω k).time ≤ (t : WithTop ℝ≥0))
    (hhi : (t : WithTop ℝ≥0) < (pdmpJumpState sys N ω (k + 1)).time) (i : Fin d) :
    (pdmpSamplePath sys N ω).conc t i =
      sys.initConc i + ∑ α : Fin M,
        ((pdmpJumpState sys N ω k).count α : ℝ) / (N : ℝ) * sys.stoich α i := by
  rw [pdmpSamplePath_eq_piecewise sys hN hω]; change pwConc (sampleData sys hN hω) t i = _
  rw [pwConc, pwIndex_eq_of_mem (sampleData sys hN hω) hlo hhi]; rfl

theorem pdmpSamplePath_slow_eq_of_mem {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (k : ℕ)
    (htk : (pdmpJumpState sys N ω k).time ≠ ⊤) {t : ℝ≥0}
    (hlo : (pdmpJumpState sys N ω k).time.untop htk ≤ t)
    (hhi : (t : WithTop ℝ≥0) ≤ (pdmpJumpState sys N ω (k + 1)).time) :
    (pdmpSamplePath sys N ω).slow t =
      odeFlow sys
        (fun i ↦ sys.initConc i + ∑ α : Fin M,
          ((pdmpJumpState sys N ω k).count α : ℝ) / (N : ℝ) * sys.stoich α i)
        (pdmpJumpState sys N ω k).slow
        (t - (pdmpJumpState sys N ω k).time.untop htk) := by
  rw [pdmpSamplePath_eq_piecewise sys hN hω]; change pwSlow (sampleData sys hN hω) t = _
  exact pwSlow_eq_on (sampleData sys hN hω) k htk hlo hhi

private lemma sample_cumulIntensity_split {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (k : ℕ)
    (htk : (pdmpJumpState sys N ω k).time ≠ ⊤) {s : ℝ≥0}
    (hlo : (pdmpJumpState sys N ω k).time.untop htk ≤ s)
    (hhi : (s : WithTop ℝ≥0) ≤ (pdmpJumpState sys N ω (k + 1)).time) (α : Fin M)
    (hnode : cumulIntensity sys (piecewiseTrajectory (sampleData sys hN hω)) α
        ((pdmpJumpState sys N ω k).time.untop htk) =
      ((pdmpJumpState sys N ω k).cumul α : ℝ)) :
    cumulIntensity sys (piecewiseTrajectory (sampleData sys hN hω)) α s =
      (jumpCumulAlong sys N (pdmpJumpState sys N ω k) α
        (s - (pdmpJumpState sys N ω k).time.untop htk) : ℝ) := by
  let D := sampleData sys hN hω; let traj := piecewiseTrajectory D
  let τ₀ := (pdmpJumpState sys N ω k).time.untop htk
  rw [cumulIntensity_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rate_along sys traj α 0 (τ₀ : ℝ))
    (intervalIntegrable_rate_along sys traj α (τ₀ : ℝ) (s : ℝ))]
  change cumulIntensity sys traj α τ₀ +
    ∫ r in (τ₀ : ℝ)..(s : ℝ), sys.rate α (pwConc D r.toNNReal) (pwSlow D r.toNNReal) = _
  rw [hnode]
  have htail := pw_seg_integral_shift D k htk hlo hhi (fun x u ↦ sys.rate α x u)
  dsimp only [jumpCumulAlong]
  rw [NNReal.coe_add, Real.coe_toNNReal _
    (intervalIntegral.integral_nonneg (s - τ₀).coe_nonneg fun _ _ ↦ sys.rate_nonneg α _ _)]
  exact congrArg (_ + ·) htail

private lemma sample_cumulIntensity_at_node {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (k : ℕ)
    (htk : (pdmpJumpState sys N ω k).time ≠ ⊤) (α : Fin M) :
    cumulIntensity sys (piecewiseTrajectory (sampleData sys hN hω)) α
        ((pdmpJumpState sys N ω k).time.untop htk) =
      ((pdmpJumpState sys N ω k).cumul α : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt_time := pdmpJumpState_time_strictMono_of_ne_top sys hN hω htk
    have htk0 : (pdmpJumpState sys N ω k).time ≠ ⊤ := ne_top_of_lt hlt_time
    let τ₀ := (pdmpJumpState sys N ω k).time.untop htk0
    let τ₁ := (pdmpJumpState sys N ω (k + 1)).time.untop htk
    have hτ₀₁ : τ₀ ≤ τ₁ := le_of_lt (WithTop.coe_lt_coe.mp
      ((WithTop.coe_untop _ htk0).symm ▸ (WithTop.coe_untop _ htk).symm ▸ hlt_time))
    rw [sample_cumulIntensity_split sys hN hω k htk0 hτ₀₁ (WithTop.coe_untop _ htk).le α (ih htk0)]
    have hτ₀_eq : (pdmpJumpState sys N ω k).time = (τ₀ : WithTop ℝ≥0) :=
      (WithTop.coe_untop _ htk0).symm
    have hτ₁_eq : (pdmpJumpState sys N ω (k + 1)).time = (τ₁ : WithTop ℝ≥0) :=
      (WithTop.coe_untop _ htk).symm
    rw [pdmpJumpState_succ] at hτ₁_eq ⊢; set st := pdmpJumpState sys N ω k
    cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
    | top =>
      rw [pdmpJumpStep_of_waitMin_top sys N ω hτ₀_eq hw] at hτ₁_eq
      exact (WithTop.coe_ne_top hτ₁_eq.symm).elim
    | coe Δ =>
      rw [pdmpJumpStep_of_waitMin_coe sys N ω hτ₀_eq hw] at hτ₁_eq ⊢
      have hΔ : Δ = τ₁ - τ₀ :=
        eq_tsub_of_add_eq (add_comm τ₀ Δ ▸ WithTop.coe_inj.mp hτ₁_eq)
      rw [hΔ]

private lemma sample_cumulIntensity_eq_jumpCumulAlong {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (k : ℕ)
    (htk : (pdmpJumpState sys N ω k).time ≠ ⊤) {t : ℝ≥0}
    (hlo : (pdmpJumpState sys N ω k).time.untop htk ≤ t)
    (hhi : (t : WithTop ℝ≥0) ≤ (pdmpJumpState sys N ω (k + 1)).time) (α : Fin M) :
    cumulIntensity sys (pdmpSamplePath sys N ω) α t =
      (jumpCumulAlong sys N (pdmpJumpState sys N ω k) α
        (t - (pdmpJumpState sys N ω k).time.untop htk) : ℝ) := by
  rw [pdmpSamplePath_eq_piecewise sys hN hω]
  exact sample_cumulIntensity_split sys hN hω k htk hlo hhi α
    (sample_cumulIntensity_at_node sys hN hω k htk α)

theorem pdmpSamplePath_cumulIntensity_eq_of_mem {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) (k : ℕ)
    (htk : (pdmpJumpState sys N ω k).time ≠ ⊤) {t : ℝ≥0}
    (hlo : (pdmpJumpState sys N ω k).time.untop htk ≤ t)
    (hhi : (t : WithTop ℝ≥0) ≤ (pdmpJumpState sys N ω (k + 1)).time) (α : Fin M) :
    cumulIntensity sys (pdmpSamplePath sys N ω) α t =
      ((pdmpJumpState sys N ω k).cumul α : ℝ) +
        ∫ r in (0 : ℝ)..((t - (pdmpJumpState sys N ω k).time.untop htk : ℝ≥0) : ℝ),
          sys.rate α
            (fun i ↦ sys.initConc i + ∑ β : Fin M,
              ((pdmpJumpState sys N ω k).count β : ℝ) / (N : ℝ) * sys.stoich β i)
            (odeFlow sys
              (fun i ↦ sys.initConc i + ∑ β : Fin M,
                ((pdmpJumpState sys N ω k).count β : ℝ) / (N : ℝ) * sys.stoich β i)
              (pdmpJumpState sys N ω k).slow r.toNNReal) := by
  rw [sample_cumulIntensity_eq_jumpCumulAlong sys hN hω k htk hlo hhi α]
  dsimp only [jumpCumulAlong]
  rw [NNReal.coe_add, Real.coe_toNNReal _ (intervalIntegral.integral_nonneg
    (t - (pdmpJumpState sys N ω k).time.untop htk).coe_nonneg fun _ _ ↦ sys.rate_nonneg α _ _)]
  rfl

private lemma sample_cumulAlong_mem_Ico {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) {t : ℝ≥0} {k : ℕ}
    (hlo : (pdmpJumpState sys N ω k).time ≤ (t : WithTop ℝ≥0))
    (hhi : (t : WithTop ℝ≥0) < (pdmpJumpState sys N ω (k + 1)).time) (α : Fin M) :
    let htk : (pdmpJumpState sys N ω k).time ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hlo
    let R : ℝ≥0 := jumpCumulAlong sys N (pdmpJumpState sys N ω k) α
      (t - (pdmpJumpState sys N ω k).time.untop htk)
    chanArrival (ω α) ((pdmpJumpState sys N ω k).count α) ≤ (N : ℝ≥0) * R ∧
      (N : ℝ≥0) * R < chanArrival (ω α) ((pdmpJumpState sys N ω k).count α + 1) := by
  intro htk R; have hN_pos : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr hN
  let τ₀ := (pdmpJumpState sys N ω k).time.untop htk
  have hτ₀_le : τ₀ ≤ t := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htk).symm ▸ hlo)
  refine ⟨(pdmpJumpState_arrival_le_mul_cumul sys hN hω k htk α).trans
    (mul_le_mul_of_nonneg_left (by simp [R, jumpCumulAlong]) zero_le), ?_⟩
  suffices hlt : R < jumpThresh N ω α ((pdmpJumpState sys N ω k).count α) by
    simpa [jumpThresh, mul_comm] using (lt_div_iff₀ hN_pos).mp hlt
  rw [← coe_lt_jumpWaitChan_iff]
  have hτ₀_eq : (pdmpJumpState sys N ω k).time = (τ₀ : WithTop ℝ≥0) :=
    (WithTop.coe_untop _ htk).symm
  change ((t - τ₀ : ℝ≥0) : WithTop ℝ≥0) < jumpWaitChan sys N ω (pdmpJumpState sys N ω k) α
  change (t : WithTop ℝ≥0) < (pdmpJumpState sys N ω (k + 1)).time at hhi
  rw [pdmpJumpState_succ] at hhi; set st := pdmpJumpState sys N ω k
  cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
  | top =>
    have hchan : jumpWaitChan sys N ω st α = ⊤ := by
      by_contra hne; obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne
      have hle : jumpWaitMin sys N ω st ≤ (d : WithTop ℝ≥0) :=
        hd ▸ Finset.inf_le (Finset.mem_univ α)
      rw [hw] at hle; cases hle
    rw [hchan]; exact WithTop.coe_lt_top _
  | coe Δ =>
    have hhi' : (t : WithTop ℝ≥0) < ((τ₀ + Δ : ℝ≥0) : WithTop ℝ≥0) := by
      simpa [pdmpJumpStep_of_waitMin_coe sys N ω hτ₀_eq hw] using hhi
    have hlt_add : t < τ₀ + Δ := WithTop.coe_lt_coe.mp hhi'
    exact (WithTop.coe_lt_coe.mpr ((tsub_lt_iff_left hτ₀_le).mpr hlt_add)).trans_le
      (le_trans hw.ge (Finset.inf_le (Finset.mem_univ α)))

/-- Cumulative intensity interval bound on each inter-jump segment. -/
theorem pdmpSamplePath_cumulIntensity_mem_Ico {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) {t : ℝ≥0} {k : ℕ}
    (hlo : (pdmpJumpState sys N ω k).time ≤ (t : WithTop ℝ≥0))
    (hhi : (t : WithTop ℝ≥0) < (pdmpJumpState sys N ω (k + 1)).time) (α : Fin M) :
    (TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j)
        ((pdmpJumpState sys N ω k).count α) (ω α) : ℝ) / (N : ℝ) ≤
      cumulIntensity sys (pdmpSamplePath sys N ω) α t ∧
    cumulIntensity sys (pdmpSamplePath sys N ω) α t <
      (TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j)
        ((pdmpJumpState sys N ω k).count α + 1) (ω α) : ℝ) / (N : ℝ) := by
  have htk : (pdmpJumpState sys N ω k).time ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hlo
  have hτ₀_le : (pdmpJumpState sys N ω k).time.untop htk ≤ t :=
    WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htk).symm ▸ hlo)
  rw [sample_cumulIntensity_eq_jumpCumulAlong sys hN hω k htk hτ₀_le hhi.le α]
  obtain ⟨h1, h2⟩ := sample_cumulAlong_mem_Ico sys hN hω hlo hhi α
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1' : (TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j)
      ((pdmpJumpState sys N ω k).count α) (ω α) : ℝ) ≤
      (N : ℝ) * (jumpCumulAlong sys N (pdmpJumpState sys N ω k) α
        (t - (pdmpJumpState sys N ω k).time.untop htk) : ℝ) := by
    simpa [chanArrival] using NNReal.coe_le_coe.mpr h1
  have h2' : (N : ℝ) * (jumpCumulAlong sys N (pdmpJumpState sys N ω k) α
      (t - (pdmpJumpState sys N ω k).time.untop htk) : ℝ) <
      (TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j)
        ((pdmpJumpState sys N ω k).count α + 1) (ω α) : ℝ) := by
    simpa [chanArrival] using NNReal.coe_lt_coe.mpr h2
  exact ⟨(div_le_iff₀ hN_pos).mpr (by simpa [mul_comm] using h1'),
    (lt_div_iff₀ hN_pos).mpr (by simpa [mul_comm] using h2')⟩

/-- **Kurtz exact random time-change identity**: for $N > 0$ and every good realization $\omega$,
the PDMP reaction flux equals the scaled unit-rate Poisson process evaluated at the cumulative
reaction intensity $\Lambda_\alpha(\omega, t)$. -/
theorem pdmpSamplePath_kurtz_identity {M d m : ℕ} (sys : PdmpSystem M d m)
    {N : ℕ} (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω)
    (α : Fin M) (t : ℝ≥0) :
    (pdmpSamplePath sys N ω).flux α t =
      scaledPoissonPath M N ω α
        (Real.toNNReal (cumulIntensity sys (pdmpSamplePath sys N ω) α t)) := by
  let D := sampleData sys hN hω; let k := pwIndex D t; have htk := pwTime_ne_top D t
  let τ₀ := (pdmpJumpState sys N ω k).time.untop htk
  have hτ₀_le : τ₀ ≤ t := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htk).symm ▸ pwTime_le D t)
  have hcum_eq :=
    sample_cumulIntensity_eq_jumpCumulAlong sys hN hω k htk hτ₀_le (lt_pwTime_succ D t).le α
  let R : ℝ≥0 := jumpCumulAlong sys N (pdmpJumpState sys N ω k) α (t - τ₀)
  have hR_eq : Real.toNNReal (cumulIntensity sys (pdmpSamplePath sys N ω) α t) = R := by
    rw [hcum_eq, Real.toNNReal_coe]
  obtain ⟨hlo, hhi⟩ := sample_cumulAlong_mem_Ico sys hN hω (pwTime_le D t) (lt_pwTime_succ D t) α
  have hcount : unitPoissonCount (ω α) ((N : ℝ≥0) * R) = (pdmpJumpState sys N ω k).count α :=
    (unitPoissonCount_eq_iff_of_good (hω α)).mpr ⟨hlo, hhi⟩
  rw [hR_eq, pdmpSamplePath_flux_eq_of_mem sys hN hω (pwTime_le D t) (lt_pwTime_succ D t) α,
    scaledPoissonPath_apply, scaledPoissonPathOne_apply_of_pos hN,
    unitPoissonPath_apply_of_good (hω α), hcount]; ring


end SamplePathAndLaw

end Papers.arxiv_2406_12493
