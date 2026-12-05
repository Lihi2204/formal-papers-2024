module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Mengshi Lu, Pengyi Shi, "Patient
   Assignment and Prioritization for Multi-Stage Care with Reentrance", arXiv:2406.12135,
   https://arxiv.org/abs/2406.12135. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Queueing Model Definitions (`arXiv:2406.12135v1`)

Canonical probability-mass-function transitions, discrete-time queueing state space, stability
condition, holding cost function, single-nurse finite-horizon Markov decision process trajectories,
and static priority policies corresponding to Sections 2 and 3 of `arXiv:2406.12135v1` (*Patient
Assignment and Prioritization for Multi-Stage Care with Reentrance* by Wei Liu, Mengshi Lu, and
Pengyi Shi).

## Main declarations

- `Papers.arxiv_2406_12135.CareParameters`, `CareParameters.expectedStages`,
  `CareParameters.IsStable`: discrete-time queueing network parameters $(\alpha, \beta, \gamma,
  \theta)$ and stability condition $\alpha < \beta I / \sum_{r=1}^R r \theta_r$.
- `Papers.arxiv_2406_12135.NurseQueueState`, `holdingCost`, `NurseQueueState.periodCost`:
  needy and content patient counts and nonlinear holding cost $h(r, a) = r^a$.
- `Papers.arxiv_2406_12135.bernoulliBoolPMF`, `binomialFinPMF`, `uniformFinsetPMF`,
  `arrivalPMF`, `singleNurseEndStepPMF`, `singleNurseTrajPMF`, `nurseExpectedCost`: finite-support
  `PMF` transitions built on Mathlib's `bernoulliMeasure`/`binomial`/`uniformOfFinset` and
  `ProbabilityTheory.prodPMF`, together with single-nurse trajectory laws and expected cost.
- `Papers.arxiv_2406_12135.isAdmissiblePriority`, `shortestFirstAction`,
  `longestFirstAction`: admissible priority decisions and static rules $\pi^1$ and $\pi^2$.

## Source correspondence

Corresponds to `winter_simu2024_online.tex` (`\label{sec:model}`, and Table
`\label{tab:notation}` in Appendix `\label{app:holdingcost}`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2406_12135

/-! ### 1. Canonical Finite-Support PMF Building Blocks -/

section PMFHelpers

/-- Bernoulli probability mass function on `Bool` from Mathlib's `bernoulliMeasure` with success
probability `p ∈ [0, 1]`. -/
def bernoulliBoolPMF (p : I) : PMF Bool :=
  (ProbabilityTheory.bernoulliMeasure (true : Bool) false p).toPMF

@[simp, grind =]
lemma bernoulliBoolPMF_true (p : I) : bernoulliBoolPMF p true = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliBoolPMF, Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) p
      (measurableSet_singleton true) (Set.mem_singleton true) (by simp),
    ← ENNReal.ofReal_coe_nnreal]
  rfl

@[simp, grind =]
lemma bernoulliBoolPMF_false (p : I) :
    bernoulliBoolPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliBoolPMF, Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) p
      (measurableSet_singleton false) (by simp) (Set.mem_singleton false),
    ← ENNReal.ofReal_coe_nnreal]
  simp [unitInterval.coe_symm_eq]

/-- Binomial probability mass function on `Fin (n + 1)` agreeing pointwise with Mathlib's
`ProbabilityTheory.binomial n p`. -/
def binomialFinPMF (n : ℕ) (p : I) : PMF (Fin (n + 1)) :=
  PMF.ofFintype
    (fun k ↦ ENNReal.ofReal ((n.choose k.val : ℝ) * (p : ℝ) ^ k.val * (1 - p : ℝ) ^ (n - k.val)))
    (by
      have hterm : ∀ k : Fin (n + 1),
          0 ≤ (n.choose k.val : ℝ) * (p : ℝ) ^ k.val * (1 - p : ℝ) ^ (n - k.val) := fun k ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
          (pow_nonneg (sub_nonneg.mpr p.2.2) _)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hterm k),
        Fin.sum_univ_eq_sum_range
          (fun k ↦ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p : ℝ) ^ (n - k))]
      have hsum : (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p : ℝ) ^ (n - k)) = 1 := by
        calc
          ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p : ℝ) ^ (n - k)
              = ∑ m ∈ Finset.range (n + 1),
                  (p : ℝ) ^ m * (1 - p : ℝ) ^ (n - m) * (n.choose m : ℝ) :=
                Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ((p : ℝ) + (1 - (p : ℝ))) ^ n := (add_pow (p : ℝ) (1 - p : ℝ) n).symm
          _ = 1 := by simp
      rw [hsum, ENNReal.ofReal_one])

@[simp, grind =]
lemma binomialFinPMF_apply (n : ℕ) (p : I) (k : Fin (n + 1)) :
    binomialFinPMF n p k =
      ENNReal.ofReal ((n.choose k.val : ℝ) * (p : ℝ) ^ k.val * (1 - p : ℝ) ^ (n - k.val)) :=
  rfl

/-- Pointwise agreement of `binomialFinPMF` with Mathlib's `ProbabilityTheory.binomial` measure. -/
lemma binomialFinPMF_apply_eq_binomial (n : ℕ) (p : I) (k : Fin (n + 1)) :
    binomialFinPMF n p k = ProbabilityTheory.binomial n p {k.val} := by
  rw [binomialFinPMF_apply, ProbabilityTheory.binomial_singleton]

/-- Uniform distribution over a nonempty finite subset. -/
def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
          (ENNReal.natCast_ne_top _)])
    (fun a ha ↦ by simp [ha])

@[simp, grind =]
lemma uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (a : α) : uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Pointwise agreement of `uniformFinsetPMF` with Mathlib's `Measure.uniformOfFinset`. -/
lemma uniformFinsetPMF_apply_eq_uniformOfFinset {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = Measure.uniformOfFinset s {a} := by
  rw [uniformFinsetPMF_apply, Measure.uniformOfFinset_apply_singleton]
  split_ifs <;> rfl

/-- Any real-valued function on a finite-support `PMF` is integrable with respect to
`p.toMeasure`. -/
lemma integrable_of_support_finite {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hsupp : p.support.Finite) (f : α → ℝ) : Integrable f p.toMeasure := by
  rw [← PMF.restrict_toMeasure_support p]
  exact IntegrableOn.of_finite hsupp

/-- Expected value of `f` under a finite-support `PMF` written as a finite sum. -/
lemma integral_toMeasure_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hsupp : p.support.Finite) (f : α → ℝ) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ hsupp.toFinset, (p a).toReal * f a := by
  rw [PMF.integral_eq_tsum p f (integrable_of_support_finite p hsupp f)]
  refine tsum_eq_sum fun a ha ↦ ?_
  have hnot : a ∉ p.support := by simpa [hsupp.mem_toFinset] using ha
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot]

/-- A `PMF.map` of a finite-support `PMF` has finite support. -/
lemma support_finite_map {α β : Type*} (p : PMF α) (hsupp : p.support.Finite) (f : α → β) :
    (p.map f).support.Finite := by
  rw [PMF.support_map]
  exact hsupp.image f

/-- A `PMF.bind` of finite-support `PMF`s has finite support. -/
lemma support_finite_bind {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (q : α → PMF β) (hq : ∀ a ∈ p.support, (q a).support.Finite) :
    (p.bind q).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion hq

end PMFHelpers

/-! ### 2. Multi-Stage Care Queueing Model and Parameters -/

section QueueModel

/-- Parameters $(\alpha, \beta, \gamma, \theta)$ of the discrete-time multi-stage queueing
system with reentrance over $R$ patient types. -/
@[ext]
structure CareParameters (R : ℕ) where
  /-- Patient arrival probability `α ∈ [0, 1]` per discrete period. -/
  α : I
  /-- Nurse service completion probability `β ∈ [0, 1]` per discrete period. -/
  β : I
  /-- Content-to-needy return probability `γ ∈ [0, 1]` per patient per period. -/
  γ : I
  /-- Distribution `θ` over initial patient types `r ∈ {1, ..., R}`. -/
  θ : PMF (Fin R)

/-- Expected number of nurse visits $\sum_{r=1}^R r \theta_r$ for an arriving patient. -/
def CareParameters.expectedStages {R : ℕ} (P : CareParameters R) : ℝ :=
  ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) * (P.θ r).toReal

/-- Unfolding identity for `CareParameters.expectedStages`. -/
lemma CareParameters.expectedStages_def {R : ℕ} (P : CareParameters R) :
    P.expectedStages = ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) * (P.θ r).toReal := rfl

/-- The expected number of nurse visits is at least $1$. -/
lemma CareParameters.one_le_expectedStages {R : ℕ} (P : CareParameters R) :
    1 ≤ P.expectedStages := by
  calc
    (1 : ℝ) = ∑ r : Fin R, (P.θ r).toReal := (PMF.sum_toReal_eq_one P.θ).symm
    _ ≤ ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) * (P.θ r).toReal := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hr : (1 : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r.val
      simpa using mul_le_mul_of_nonneg_right hr ENNReal.toReal_nonneg

/-- Stability condition $\alpha < \beta I / \sum_{r=1}^R r \theta_r$ for `numNurses` nurses. -/
def CareParameters.IsStable {R : ℕ} (P : CareParameters R) (numNurses : ℕ) : Prop :=
  (P.α : ℝ) < (P.β : ℝ) * (numNurses : ℝ) / P.expectedStages

/-- Unfolding identity for `CareParameters.IsStable`. -/
lemma CareParameters.isStable_def {R : ℕ} (P : CareParameters R) (numNurses : ℕ) :
    P.IsStable numNurses = ((P.α : ℝ) < (P.β : ℝ) * (numNurses : ℝ) / P.expectedStages) := rfl

/-- Queue state at one nurse with `R` patient types: needy counts `(1..R)` and content counts
`(1..R-1)`. -/
@[ext]
structure NurseQueueState (R : ℕ) where
  /-- Counts `X_{r,i,ns}` of needy patients with `r` remaining stages (`r.val + 1`). -/
  needy : Fin R → ℕ
  /-- Counts `X_{r,i,cs}` of content patients with `r` remaining stages (`r.val + 1`). -/
  content : Fin (R - 1) → ℕ

/-- Discrete measurable space on `NurseQueueState R`. -/
instance instMeasurableSpaceNurseQueueState (R : ℕ) : MeasurableSpace (NurseQueueState R) := ⊤

/-- All sets are measurable in `NurseQueueState R`. -/
instance instDiscreteMeasurableSpaceNurseQueueState (R : ℕ) :
    DiscreteMeasurableSpace (NurseQueueState R) :=
  ⟨fun _ ↦ trivial⟩

/-- Aggregate state across `numNurses` nurses. -/
abbrev CareUnitState (numNurses R : ℕ) : Type := Fin numNurses → NurseQueueState R

/-- Holding cost per period $h(r, a) = r^a$ for a needy patient with $r \in \{1, \dots, R\}$
remaining stages. -/
def holdingCost {R : ℕ} (r : Fin R) (a : ℝ) : ℝ :=
  ((r.val + 1 : ℕ) : ℝ) ^ a

/-- Unfolding identity for `holdingCost`. -/
lemma holdingCost_def {R : ℕ} (r : Fin R) (a : ℝ) :
    holdingCost r a = ((r.val + 1 : ℕ) : ℝ) ^ a := rfl

@[simp, grind =]
lemma holdingCost_zero {R : ℕ} (r : Fin R) : holdingCost r 0 = 1 := by
  simp [holdingCost]

@[simp, grind =]
lemma holdingCost_one {R : ℕ} (r : Fin R) : holdingCost r 1 = ((r.val + 1 : ℕ) : ℝ) := by
  simp [holdingCost]

/-- One-period holding cost $\sum_{r=1}^R r^a X_{r,ns}$ at a single nurse queue state. -/
def NurseQueueState.periodCost {R : ℕ} (s : NurseQueueState R) (a : ℝ) : ℝ :=
  ∑ r : Fin R, holdingCost r a * (s.needy r : ℝ)

/-- Unfolding identity for `NurseQueueState.periodCost`. -/
lemma NurseQueueState.periodCost_def {R : ℕ} (s : NurseQueueState R) (a : ℝ) :
    s.periodCost a = ∑ r : Fin R, holdingCost r a * (s.needy r : ℝ) := rfl

/-- Arrival `PMF` yielding `none` with probability `1 - α` and `some r` with `α * θ r`. -/
def arrivalPMF {R : ℕ} (α : I) (θ : PMF (Fin R)) : PMF (Option (Fin R)) :=
  (bernoulliBoolPMF α).bind fun arrived ↦
    if arrived then θ.map some else PMF.pure none

/-- Unfolding identity for `arrivalPMF`. -/
lemma arrivalPMF_def {R : ℕ} (α : I) (θ : PMF (Fin R)) :
    arrivalPMF α θ = (bernoulliBoolPMF α).bind fun arrived ↦
      if arrived then θ.map some else PMF.pure none := rfl

/-- `arrivalPMF` has finite support. -/
lemma support_finite_arrivalPMF {R : ℕ} (α : I) (θ : PMF (Fin R)) :
    (arrivalPMF α θ).support.Finite :=
  Set.toFinite _

/-- Adds an optional arrival of type `r` to a nurse's needy queue. -/
def NurseQueueState.addArrival {R : ℕ} (s : NurseQueueState R) (z : Option (Fin R)) :
    NurseQueueState R :=
  match z with
  | none => s
  | some r =>
      { needy := fun r' ↦ s.needy r' + if r' = r then 1 else 0
        content := s.content }

/-- Unfolding identity for `NurseQueueState.addArrival`. -/
lemma NurseQueueState.addArrival_def {R : ℕ} (s : NurseQueueState R) (z : Option (Fin R)) :
    s.addArrival z = match z with
      | none => s
      | some r =>
          { needy := fun r' ↦ s.needy r' + if r' = r then 1 else 0
            content := s.content } := rfl

@[simp, grind =]
lemma NurseQueueState.addArrival_none {R : ℕ} (s : NurseQueueState R) :
    s.addArrival none = s := rfl

@[simp, grind =]
lemma NurseQueueState.addArrival_some_needy {R : ℕ} (s : NurseQueueState R) (r r' : Fin R) :
    (s.addArrival (some r)).needy r' = s.needy r' + if r' = r then 1 else 0 := rfl

@[simp, grind =]
lemma NurseQueueState.addArrival_some_content {R : ℕ} (s : NurseQueueState R) (r : Fin R) :
    (s.addArrival (some r)).content = s.content := rfl

/-- Deterministic state update after optional service completion `done` of patient type `y` and
content-to-needy return counts `ret`. -/
def NurseQueueState.applyEndOfPeriod {R : ℕ} (s : NurseQueueState R)
    (y : Option (Fin R)) (done : Bool) (ret : ∀ c : Fin (R - 1), Fin (s.content c + 1)) :
    NurseQueueState R :=
  let servedOpt : Option (Fin R) :=
    if done then
      match y with
      | some r => if 0 < s.needy r then some r else none
      | none => none
    else none
  let postNeedy (r : Fin R) : ℕ :=
    let base := match servedOpt with
      | some rs => if r = rs then s.needy r - 1 else s.needy r
      | none => s.needy r
    let returned := if hlt : r.val < R - 1 then (ret ⟨r.val, hlt⟩).val else 0
    base + returned
  let postContent (c : Fin (R - 1)) : ℕ :=
    let rem := s.content c - (ret c).val
    let entered := match servedOpt with
      | some rs => if rs.val = c.val + 1 then 1 else 0
      | none => 0
    rem + entered
  { needy := postNeedy
    content := postContent }

/-- Unfolding identity for `NurseQueueState.applyEndOfPeriod`. -/
lemma NurseQueueState.applyEndOfPeriod_def {R : ℕ} (s : NurseQueueState R)
    (y : Option (Fin R)) (done : Bool) (ret : ∀ c : Fin (R - 1), Fin (s.content c + 1)) :
    s.applyEndOfPeriod y done ret =
      let servedOpt : Option (Fin R) :=
        if done then
          match y with
          | some r => if 0 < s.needy r then some r else none
          | none => none
        else none
      let postNeedy (r : Fin R) : ℕ :=
        let base := match servedOpt with
          | some rs => if r = rs then s.needy r - 1 else s.needy r
          | none => s.needy r
        let returned := if hlt : r.val < R - 1 then (ret ⟨r.val, hlt⟩).val else 0
        base + returned
      let postContent (c : Fin (R - 1)) : ℕ :=
        let rem := s.content c - (ret c).val
        let entered := match servedOpt with
          | some rs => if rs.val = c.val + 1 then 1 else 0
          | none => 0
        rem + entered
      { needy := postNeedy
        content := postContent } := rfl

/-- One-step end-of-period transition `PMF` at a single nurse under priority choice `y`. -/
def singleNurseEndStepPMF {R : ℕ} (β γ : I) (s : NurseQueueState R) (y : Option (Fin R)) :
    PMF (NurseQueueState R) :=
  (bernoulliBoolPMF β).bind fun done ↦
    (ProbabilityTheory.prodPMF (fun c : Fin (R - 1) ↦
      binomialFinPMF (s.content c) γ)).map fun ret ↦
        s.applyEndOfPeriod y done ret

/-- Unfolding identity for `singleNurseEndStepPMF`. -/
lemma singleNurseEndStepPMF_def {R : ℕ} (β γ : I) (s : NurseQueueState R) (y : Option (Fin R)) :
    singleNurseEndStepPMF β γ s y =
      (bernoulliBoolPMF β).bind fun done ↦
        (ProbabilityTheory.prodPMF (fun c : Fin (R - 1) ↦
          binomialFinPMF (s.content c) γ)).map fun ret ↦
            s.applyEndOfPeriod y done ret := rfl

/-- `singleNurseEndStepPMF` has finite support. -/
lemma support_finite_singleNurseEndStepPMF {R : ℕ} (β γ : I) (s : NurseQueueState R)
    (y : Option (Fin R)) : (singleNurseEndStepPMF β γ s y).support.Finite := by
  refine support_finite_bind _ (Set.toFinite _) _ fun _ _ ↦ ?_
  exact support_finite_map _ (Set.toFinite _) _

/-- Non-empty-history finite-horizon trajectory `PMF` for a single nurse over `k + 1` periods. -/
def singleNursePrefixPMF {R : ℕ} (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    (k : ℕ) → PMF (Fin (k + 1) → NurseQueueState R)
  | 0 => (arr 0 s₀).map fun z ↦ fun _ ↦ s₀.addArrival z
  | k + 1 =>
      (singleNursePrefixPMF s₀ arr harr β γ π k).bind fun hist ↦
        let sCur := hist (Fin.last k)
        (π k hist).bind fun y ↦
          (singleNurseEndStepPMF β γ sCur y).bind fun sPost ↦
            (arr (k + 1) sPost).map fun z ↦
              Fin.snoc hist (sPost.addArrival z)

/-- Base-period equation for `singleNursePrefixPMF`. -/
lemma singleNursePrefixPMF_zero {R : ℕ} (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    singleNursePrefixPMF s₀ arr harr β γ π 0 =
      (arr 0 s₀).map fun z ↦ fun _ ↦ s₀.addArrival z := rfl

/-- Recursive step equation for `singleNursePrefixPMF`. -/
lemma singleNursePrefixPMF_succ {R : ℕ} (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) (k : ℕ) :
    singleNursePrefixPMF s₀ arr harr β γ π (k + 1) =
      (singleNursePrefixPMF s₀ arr harr β γ π k).bind fun hist ↦
        let sCur := hist (Fin.last k)
        (π k hist).bind fun y ↦
          (singleNurseEndStepPMF β γ sCur y).bind fun sPost ↦
            (arr (k + 1) sPost).map fun z ↦ Fin.snoc hist (sPost.addArrival z) := rfl

/-- Every finite-horizon prefix distribution `singleNursePrefixPMF` has finite support. -/
lemma support_finite_singleNursePrefixPMF {R : ℕ} (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) (k : ℕ) :
    (singleNursePrefixPMF s₀ arr harr β γ π k).support.Finite := by
  induction k with
  | zero => exact support_finite_map _ (harr 0 s₀) _
  | succ k ih =>
    refine support_finite_bind _ ih _ fun hist _ ↦ ?_
    refine support_finite_bind _ (Set.toFinite _) _ fun y _ ↦ ?_
    refine support_finite_bind _ (support_finite_singleNurseEndStepPMF β γ _ y) _ fun sPost _ ↦ ?_
    exact support_finite_map _ (harr (k + 1) sPost) _

/-- Finite-horizon trajectory `PMF` on `Fin T → NurseQueueState R` for a single nurse policy `π`.
-/
def singleNurseTrajPMF {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    PMF (Fin T → NurseQueueState R) :=
  match T with
  | 0 => PMF.pure Fin.elim0
  | k + 1 => singleNursePrefixPMF s₀ arr harr β γ π k

@[simp]
lemma singleNurseTrajPMF_zero {R : ℕ} (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    singleNurseTrajPMF 0 s₀ arr harr β γ π = PMF.pure Fin.elim0 := rfl

/-- Unfolding identity for `singleNurseTrajPMF` at horizon `k + 1`. -/
lemma singleNurseTrajPMF_succ {R : ℕ} (k : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    singleNurseTrajPMF (k + 1) s₀ arr harr β γ π =
      singleNursePrefixPMF s₀ arr harr β γ π k := rfl

/-- `singleNurseTrajPMF` has finite support for every horizon `T`. -/
lemma support_finite_singleNurseTrajPMF {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    (singleNurseTrajPMF T s₀ arr harr β γ π).support.Finite := by
  cases T with
  | zero => simp [singleNurseTrajPMF]
  | succ k => exact support_finite_singleNursePrefixPMF s₀ arr harr β γ π k

/-- Total expected holding cost $J_i^\pi(a) = \mathbb{E}[\sum_{t=1}^T \sum_{r=1}^R r^a
X_{r,i,ns}^\pi(t)]$ under single-nurse policy `π`. -/
def nurseExpectedCost {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) (a : ℝ) : ℝ :=
  ∫ ω, (∑ t : Fin T, (ω t).periodCost a) ∂
    (singleNurseTrajPMF T s₀ arr harr β γ π).toMeasure

/-- Unfolding identity for `nurseExpectedCost`. -/
lemma nurseExpectedCost_def {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) (a : ℝ) :
    nurseExpectedCost T s₀ arr harr β γ π a =
      ∫ ω, (∑ t : Fin T, (ω t).periodCost a) ∂
        (singleNurseTrajPMF T s₀ arr harr β γ π).toMeasure := rfl

/-- Admissibility condition for a priority decision `y` at state `s`. -/
def isAdmissiblePriority {R : ℕ} (s : NurseQueueState R) (y : Option (Fin R)) : Prop :=
  match y with
  | none => ∀ r, s.needy r = 0
  | some r => 0 < s.needy r

/-- Unfolding identity for `isAdmissiblePriority`. -/
lemma isAdmissiblePriority_def {R : ℕ} (s : NurseQueueState R) (y : Option (Fin R)) :
    isAdmissiblePriority s y = match y with
      | none => ∀ r, s.needy r = 0
      | some r => 0 < s.needy r := rfl

/-- Shortest-first priority rule $\pi^1$: chooses the nonempty stage with smallest remaining
service count. -/
def shortestFirstAction {R : ℕ} (s : NurseQueueState R) : Option (Fin R) :=
  let active := (Finset.univ : Finset (Fin R)).filter (fun r ↦ 0 < s.needy r)
  if hne : active.Nonempty then some (active.min' hne) else none

/-- Unfolding identity for `shortestFirstAction`. -/
lemma shortestFirstAction_def {R : ℕ} (s : NurseQueueState R) :
    shortestFirstAction s =
      let active := (Finset.univ : Finset (Fin R)).filter (fun r ↦ 0 < s.needy r)
      if hne : active.Nonempty then some (active.min' hne) else none := rfl

/-- `shortestFirstAction` always selects an admissible priority action. -/
lemma shortestFirstAction_admissible {R : ℕ} (s : NurseQueueState R) :
    isAdmissiblePriority s (shortestFirstAction s) := by
  classical
  unfold shortestFirstAction isAdmissiblePriority
  set active := (Finset.univ : Finset (Fin R)).filter (fun r ↦ 0 < s.needy r)
  dsimp only
  split_ifs with hne
  · exact (Finset.mem_filter.mp (active.min'_mem hne)).2
  · intro r
    have hnot : r ∉ active := fun hr ↦ hne ⟨r, hr⟩
    simpa [active] using hnot

/-- Longest-first priority rule $\pi^2$: chooses the nonempty stage with largest remaining
service count. -/
def longestFirstAction {R : ℕ} (s : NurseQueueState R) : Option (Fin R) :=
  let active := (Finset.univ : Finset (Fin R)).filter (fun r ↦ 0 < s.needy r)
  if hne : active.Nonempty then some (active.max' hne) else none

/-- Unfolding identity for `longestFirstAction`. -/
lemma longestFirstAction_def {R : ℕ} (s : NurseQueueState R) :
    longestFirstAction s =
      let active := (Finset.univ : Finset (Fin R)).filter (fun r ↦ 0 < s.needy r)
      if hne : active.Nonempty then some (active.max' hne) else none := rfl

/-- `longestFirstAction` always selects an admissible priority action. -/
lemma longestFirstAction_admissible {R : ℕ} (s : NurseQueueState R) :
    isAdmissiblePriority s (longestFirstAction s) := by
  classical
  unfold longestFirstAction isAdmissiblePriority
  set active := (Finset.univ : Finset (Fin R)).filter (fun r ↦ 0 < s.needy r)
  dsimp only
  split_ifs with hne
  · exact (Finset.mem_filter.mp (active.max'_mem hne)).2
  · intro r
    have hnot : r ∉ active := fun hr ↦ hne ⟨r, hr⟩
    simpa [active] using hnot

end QueueModel

end Papers.arxiv_2406_12135
