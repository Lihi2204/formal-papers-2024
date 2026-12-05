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

public import Papers.arxiv_2406_12135.Priority

/-!
# Multi-Nurse Assignment MDP and Heuristic Policies (`arXiv:2406.12135v1`)

Formalization of Section 4 of `arXiv:2406.12135v1` (*Patient Assignment
and Prioritization for Multi-Stage Care with Reentrance* by Wei Liu, Mengshi Lu, and Pengyi Shi):
the multi-nurse assignment MDP, expected total holding cost `unitExpectedCost` with monotonicity
and convexity in `a`, Heuristic 1 (`heuristic1Score`, `heuristic1PMF`), Heuristic 2
(`cumulativeHoldingCost`, `heuristic2Score`, `heuristic2PMF`), the uniform baseline policy
(`baselineAssignmentPMF`), support and tie-breaking theorems (`argminUniformPMF`), and `I = 2,
R = 5` non-vacuity and policy-divergence witnesses matching Section 5.2. All results are proved
under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2406_12135

/-! ### 1. Multi-Nurse Assignment Finite-Horizon MDP -/

section MultiNurseMDP

/-- Adds an arriving patient of type `r` to nurse `i` in `CareUnitState numNurses R`. -/
def assignArrival {numNurses R : ℕ} (u : CareUnitState numNurses R) (i : Fin numNurses)
    (r : Fin R) : CareUnitState numNurses R :=
  fun j ↦ if j = i then (u j).addArrival (some r) else u j

/-- Unfolding identity for `assignArrival`. -/
lemma assignArrival_def {numNurses R : ℕ} (u : CareUnitState numNurses R) (i : Fin numNurses)
    (r : Fin R) :
    assignArrival u i r = fun j ↦ if j = i then (u j).addArrival (some r) else u j := rfl

/-- Evaluating `assignArrival u i r` at nurse `i` adds `some r` to `u i`. -/
@[simp, grind =]
lemma assignArrival_apply_self {numNurses R : ℕ} (u : CareUnitState numNurses R)
    (i : Fin numNurses) (r : Fin R) :
    assignArrival u i r i = (u i).addArrival (some r) := by simp [assignArrival]

/-- Evaluating `assignArrival u i r` at any other nurse `j ≠ i` leaves `u j` unchanged. -/
@[simp, grind =]
lemma assignArrival_apply_ne {numNurses R : ℕ} (u : CareUnitState numNurses R)
    {i j : Fin numNurses} (hij : j ≠ i) (r : Fin R) :
    assignArrival u i r j = u j := by simp [assignArrival, hij]

/-- One arrival-and-assignment step from `uPost` under assignment law `assignLaw`. -/
def assignArrivalPMF {numNurses R : ℕ} (P : CareParameters R) (uPost : CareUnitState numNurses R)
    (assignLaw : CareUnitState numNurses R → Fin R → PMF (Fin numNurses)) :
    PMF (CareUnitState numNurses R) :=
  (arrivalPMF P.α P.θ).bind fun z ↦ match z with
    | none => PMF.pure uPost
    | some r => (assignLaw uPost r).map fun i ↦ assignArrival uPost i r

/-- Unfolding identity for `assignArrivalPMF`. -/
lemma assignArrivalPMF_def {numNurses R : ℕ} (P : CareParameters R)
    (uPost : CareUnitState numNurses R)
    (assignLaw : CareUnitState numNurses R → Fin R → PMF (Fin numNurses)) :
    assignArrivalPMF P uPost assignLaw = (arrivalPMF P.α P.θ).bind fun z ↦ match z with
      | none => PMF.pure uPost
      | some r => (assignLaw uPost r).map fun i ↦ assignArrival uPost i r := rfl

/-- `assignArrivalPMF` has finite support. -/
lemma support_finite_assignArrivalPMF {numNurses R : ℕ} (P : CareParameters R)
    (uPost : CareUnitState numNurses R)
    (assignLaw : CareUnitState numNurses R → Fin R → PMF (Fin numNurses)) :
    (assignArrivalPMF P uPost assignLaw).support.Finite := by
  refine support_finite_bind _ (support_finite_arrivalPMF P.α P.θ) _ fun z _ ↦ ?_
  cases z with
  | none => simp
  | some r => exact support_finite_map _ (Set.toFinite _) _

/-- Joint end-of-period transition across `numNurses` nurses given priority actions `y`. -/
def unitEndTransitionPMF {numNurses R : ℕ} (P : CareParameters R) (u : CareUnitState numNurses R)
    (y : Fin numNurses → Option (Fin R)) : PMF (CareUnitState numNurses R) :=
  (ProbabilityTheory.prodPMF (fun _ : Fin numNurses ↦ bernoulliBoolPMF P.β)).bind fun dones ↦
    (ProbabilityTheory.prodPMF (fun p : Fin numNurses × Fin (R - 1) ↦
      binomialFinPMF ((u p.1).content p.2) P.γ)).map fun rets ↦
        fun i ↦ (u i).applyEndOfPeriod (y i) (dones i) (fun c ↦ rets (i, c))

/-- Unfolding identity for `unitEndTransitionPMF`. -/
lemma unitEndTransitionPMF_def {numNurses R : ℕ} (P : CareParameters R)
    (u : CareUnitState numNurses R) (y : Fin numNurses → Option (Fin R)) :
    unitEndTransitionPMF P u y =
      (ProbabilityTheory.prodPMF
        (fun _ : Fin numNurses ↦ bernoulliBoolPMF P.β)).bind fun dones ↦
        (ProbabilityTheory.prodPMF (fun p : Fin numNurses × Fin (R - 1) ↦
          binomialFinPMF ((u p.1).content p.2) P.γ)).map fun rets ↦
            fun i ↦ (u i).applyEndOfPeriod (y i) (dones i) (fun c ↦ rets (i, c)) := rfl

/-- `unitEndTransitionPMF` has finite support. -/
lemma support_finite_unitEndTransitionPMF {numNurses R : ℕ} (P : CareParameters R)
    (u : CareUnitState numNurses R) (y : Fin numNurses → Option (Fin R)) :
    (unitEndTransitionPMF P u y).support.Finite :=
  support_finite_bind _ (Set.toFinite _) _ fun _ _ ↦ support_finite_map _ (Set.toFinite _) _

/-- Non-empty-history finite-horizon trajectory `PMF` over `k + 1` periods under assignment policy
`πNP` and per-nurse priority policies `πNurses`. -/
def unitPrefixPMF {numNurses R : ℕ} (P : CareParameters R) (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    (k : ℕ) → PMF (Fin (k + 1) → CareUnitState numNurses R)
  | 0 => (assignArrivalPMF P u₀ (πNP 0 Fin.elim0)).map fun u1 _ ↦ u1
  | k + 1 => (unitPrefixPMF P u₀ πNP πNurses k).bind fun hist ↦
      (ProbabilityTheory.prodPMF
        (fun i : Fin numNurses ↦ πNurses i k (fun s ↦ hist s i))).bind fun y ↦
        (unitEndTransitionPMF P (hist (Fin.last k)) y).bind fun uPost ↦
          (assignArrivalPMF P uPost (πNP (k + 1) hist)).map fun uNext ↦ Fin.snoc hist uNext

/-- Base-period equation for `unitPrefixPMF`. -/
lemma unitPrefixPMF_zero {numNurses R : ℕ} (P : CareParameters R) (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    unitPrefixPMF P u₀ πNP πNurses 0 =
      (assignArrivalPMF P u₀ (πNP 0 Fin.elim0)).map fun u1 _ ↦ u1 := rfl

/-- Recursive step equation for `unitPrefixPMF`. -/
lemma unitPrefixPMF_succ {numNurses R : ℕ} (P : CareParameters R) (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) (k : ℕ) :
    unitPrefixPMF P u₀ πNP πNurses (k + 1) =
      (unitPrefixPMF P u₀ πNP πNurses k).bind fun hist ↦
        (ProbabilityTheory.prodPMF
          (fun i : Fin numNurses ↦ πNurses i k (fun s ↦ hist s i))).bind fun y ↦
          (unitEndTransitionPMF P (hist (Fin.last k)) y).bind fun uPost ↦
            (assignArrivalPMF P uPost (πNP (k + 1) hist)).map fun uNext ↦
              Fin.snoc hist uNext := rfl

/-- Every finite-horizon prefix distribution `unitPrefixPMF` has finite support. -/
lemma support_finite_unitPrefixPMF {numNurses R : ℕ} (P : CareParameters R)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) (k : ℕ) :
    (unitPrefixPMF P u₀ πNP πNurses k).support.Finite := by
  induction k with
  | zero => exact support_finite_map _ (support_finite_assignArrivalPMF P u₀ _) _
  | succ k ih =>
    exact support_finite_bind _ ih _ fun hist _ ↦
      support_finite_bind _ (Set.toFinite _) _ fun y _ ↦
      support_finite_bind _ (support_finite_unitEndTransitionPMF P _ y) _ fun uPost _ ↦
      support_finite_map _ (support_finite_assignArrivalPMF P uPost _) _

/-- Finite-horizon trajectory `PMF` on `Fin T → CareUnitState numNurses R`. -/
def unitTrajPMF {numNurses R : ℕ} (P : CareParameters R) (T : ℕ) (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    PMF (Fin T → CareUnitState numNurses R) :=
  match T with
  | 0 => PMF.pure Fin.elim0
  | k + 1 => unitPrefixPMF P u₀ πNP πNurses k

/-- Horizon-0 trajectory distribution `unitTrajPMF` is concentrated at `Fin.elim0`. -/
@[simp]
lemma unitTrajPMF_zero {numNurses R : ℕ} (P : CareParameters R) (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    unitTrajPMF P 0 u₀ πNP πNurses = PMF.pure Fin.elim0 := rfl

/-- Unfolding identity for `unitTrajPMF` at horizon `k + 1`. -/
lemma unitTrajPMF_succ {numNurses R : ℕ} (P : CareParameters R) (k : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    unitTrajPMF P (k + 1) u₀ πNP πNurses = unitPrefixPMF P u₀ πNP πNurses k := rfl

/-- `unitTrajPMF` has finite support for every horizon `T`. -/
lemma support_finite_unitTrajPMF {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    (unitTrajPMF P T u₀ πNP πNurses).support.Finite := by
  cases T with
  | zero => simp [unitTrajPMF]
  | succ k => exact support_finite_unitPrefixPMF P u₀ πNP πNurses k

/-- Total expected holding cost $J^{\pi^{np}}(a) = \mathbb{E}[\sum_{i=1}^I \sum_{t=1}^T
\sum_{r=1}^R r^a X_{r,i,ns}^{\pi^{np}}(t)]$. -/
def unitExpectedCost {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) (a : ℝ) : ℝ :=
  ∫ ω, (∑ i : Fin numNurses, ∑ t : Fin T, (ω t i).periodCost a) ∂
    (unitTrajPMF P T u₀ πNP πNurses).toMeasure

/-- Unfolding identity for `unitExpectedCost`. -/
lemma unitExpectedCost_def {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) (a : ℝ) :
    unitExpectedCost P T u₀ πNP πNurses a =
      ∫ ω, (∑ i : Fin numNurses, ∑ t : Fin T, (ω t i).periodCost a) ∂
        (unitTrajPMF P T u₀ πNP πNurses).toMeasure := rfl

end MultiNurseMDP

/-! ### 2. Monotonicity and Convexity of Multi-Nurse Expected Cost in `a` -/

section CostRegularity

/-- Decomposition of `unitExpectedCost` into `holdingCost r a` weights times policy-dependent
expected total needy counts `E[∑ i, ∑ t, X_{r,i,ns}^{π^{np}}(t)]`. -/
lemma unitExpectedCost_eq_sum_holdingCost {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) (a : ℝ) :
    unitExpectedCost P T u₀ πNP πNurses a =
      ∑ r : Fin R, holdingCost r a *
        ∫ ω, (∑ i : Fin numNurses, ∑ t : Fin T, ((ω t i).needy r : ℝ)) ∂
          (unitTrajPMF P T u₀ πNP πNurses).toMeasure := by
  let p := unitTrajPMF P T u₀ πNP πNurses
  have hsupp : p.support.Finite := support_finite_unitTrajPMF P T u₀ πNP πNurses
  rw [unitExpectedCost_def, integral_toMeasure_eq_sum p hsupp]
  have hlhs :
      (∑ ω ∈ hsupp.toFinset, (p ω).toReal * ∑ i : Fin numNurses, ∑ t : Fin T,
        (ω t i).periodCost a) =
        ∑ r : Fin R, ∑ ω ∈ hsupp.toFinset, ∑ i : Fin numNurses, ∑ t : Fin T,
          (p ω).toReal * (holdingCost r a * ((ω t i).needy r : ℝ)) := by
    calc
      ∑ ω ∈ hsupp.toFinset, (p ω).toReal * ∑ i : Fin numNurses, ∑ t : Fin T,
          (ω t i).periodCost a
          = ∑ ω ∈ hsupp.toFinset, ∑ i : Fin numNurses, ∑ t : Fin T, ∑ r : Fin R,
              (p ω).toReal * (holdingCost r a * ((ω t i).needy r : ℝ)) :=
            Finset.sum_congr rfl fun ω _ ↦ by
              simp_rw [NurseQueueState.periodCost_def, Finset.mul_sum]
      _ = ∑ ω ∈ hsupp.toFinset, ∑ i : Fin numNurses, ∑ r : Fin R, ∑ t : Fin T,
              (p ω).toReal * (holdingCost r a * ((ω t i).needy r : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ω ∈ hsupp.toFinset, ∑ r : Fin R, ∑ i : Fin numNurses, ∑ t : Fin T,
              (p ω).toReal * (holdingCost r a * ((ω t i).needy r : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin R, ∑ ω ∈ hsupp.toFinset, ∑ i : Fin numNurses, ∑ t : Fin T,
              (p ω).toReal * (holdingCost r a * ((ω t i).needy r : ℝ)) := Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_toMeasure_eq_sum p hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- For policies independent of `a`, `unitExpectedCost` is monotone increasing in `a` on `ℝ`. -/
theorem monotone_unitExpectedCost {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    Monotone (unitExpectedCost P T u₀ πNP πNurses) := by
  have hfun : unitExpectedCost P T u₀ πNP πNurses = fun a ↦
      ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) ^ a *
        ∫ ω, (∑ i : Fin numNurses, ∑ t : Fin T, ((ω t i).needy r : ℝ)) ∂
          (unitTrajPMF P T u₀ πNP πNurses).toMeasure := by
    ext a; rw [unitExpectedCost_eq_sum_holdingCost]; simp_rw [holdingCost_def]
  rw [hfun]
  refine monotone_finset_sum_mul_rpow Finset.univ (fun r _ ↦ by exact_mod_cast Nat.succ_pos r.val)
    fun r _ ↦ MeasureTheory.integral_nonneg fun ω ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- For policies independent of `a`, `unitExpectedCost` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_unitExpectedCost_Ici_zero {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    MonotoneOn (unitExpectedCost P T u₀ πNP πNurses) (Set.Ici 0) :=
  (monotone_unitExpectedCost P T u₀ πNP πNurses).monotoneOn _

/-- For policies independent of `a`, `unitExpectedCost` is convex in `a` on `ℝ`. -/
theorem convexOn_unitExpectedCost {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    ConvexOn ℝ Set.univ (unitExpectedCost P T u₀ πNP πNurses) := by
  have hfun : unitExpectedCost P T u₀ πNP πNurses = fun a ↦
      ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) ^ a *
        ∫ ω, (∑ i : Fin numNurses, ∑ t : Fin T, ((ω t i).needy r : ℝ)) ∂
          (unitTrajPMF P T u₀ πNP πNurses).toMeasure := by
    ext a; rw [unitExpectedCost_eq_sum_holdingCost]; simp_rw [holdingCost_def]
  rw [hfun]
  refine convexOn_finset_sum_mul_rpow Finset.univ (fun r _ ↦ by positivity)
    fun r _ ↦ MeasureTheory.integral_nonneg fun ω ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- For policies independent of `a`, `unitExpectedCost` is convex on `[0, ∞)`. -/
theorem convexOn_unitExpectedCost_Ici_zero {numNurses R : ℕ} (P : CareParameters R) (T : ℕ)
    (u₀ : CareUnitState numNurses R)
    (πNP : (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses))
    (πNurses : (i : Fin numNurses) → (t : ℕ) → (Fin (t + 1) → NurseQueueState R) →
      PMF (Option (Fin R))) :
    ConvexOn ℝ (Set.Ici 0) (unitExpectedCost P T u₀ πNP πNurses) :=
  (convexOn_unitExpectedCost P T u₀ πNP πNurses).subset (Set.subset_univ _) (convex_Ici 0)

end CostRegularity

/-! ### 3. Heuristic 1, Heuristic 2, Baseline Policy, and Tie-Breaking API -/

section AssignmentPolicies

/-- Heuristic 1 index $c_i^{np,1} = \sum_{r=1}^R h(r, a) X_{r,i,ns}$. -/
def heuristic1Score {R : ℕ} (s : NurseQueueState R) (a : ℝ) : ℝ := s.periodCost a

/-- Unfolding identity for `heuristic1Score`. -/
lemma heuristic1Score_def {R : ℕ} (s : NurseQueueState R) (a : ℝ) :
    heuristic1Score s a = ∑ r : Fin R, holdingCost r a * (s.needy r : ℝ) := rfl

/-- Cumulative holding cost weight $\sum_{r'=1}^r h(r', a)$ for stage $r$. -/
def cumulativeHoldingCost {R : ℕ} (r : Fin R) (a : ℝ) : ℝ :=
  ∑ r' : Fin (r.val + 1), ((r'.val + 1 : ℕ) : ℝ) ^ a

/-- Unfolding identity for `cumulativeHoldingCost`. -/
lemma cumulativeHoldingCost_def {R : ℕ} (r : Fin R) (a : ℝ) :
    cumulativeHoldingCost r a = ∑ r' : Fin (r.val + 1), ((r'.val + 1 : ℕ) : ℝ) ^ a := rfl

/-- `holdingCost r a` is bounded above by `cumulativeHoldingCost r a`. -/
lemma holdingCost_le_cumulativeHoldingCost {R : ℕ} (r : Fin R) (a : ℝ) :
    holdingCost r a ≤ cumulativeHoldingCost r a := by
  rw [holdingCost_def, cumulativeHoldingCost_def]
  have hterm : ∀ r' ∈ (Finset.univ : Finset (Fin (r.val + 1))),
      0 ≤ ((r'.val + 1 : ℕ) : ℝ) ^ a := fun _ _ ↦ by positivity
  simpa using Finset.single_le_sum hterm (Finset.mem_univ (Fin.last r.val))

/-- Heuristic 2 index $c_i^{np,2} = \sum_{r=1}^R (X_{r,i,ns} + X_{r,i,cs})
\sum_{r'=1}^r h(r', a)$ (with $X_{R,i,cs} = 0$). -/
def heuristic2Score {R : ℕ} (s : NurseQueueState R) (a : ℝ) : ℝ :=
  ∑ r : Fin R,
    ((s.needy r : ℝ) + if hlt : r.val < R - 1 then (s.content ⟨r.val, hlt⟩ : ℝ) else 0) *
      cumulativeHoldingCost r a

/-- Unfolding identity for `heuristic2Score`. -/
lemma heuristic2Score_def {R : ℕ} (s : NurseQueueState R) (a : ℝ) :
    heuristic2Score s a = ∑ r : Fin R,
      ((s.needy r : ℝ) + if hlt : r.val < R - 1 then (s.content ⟨r.val, hlt⟩ : ℝ) else 0) *
        cumulativeHoldingCost r a := rfl

/-- Heuristic 2's cumulative score always dominates Heuristic 1's immediate needy score. -/
lemma heuristic1Score_le_heuristic2Score {R : ℕ} (s : NurseQueueState R) (a : ℝ) :
    heuristic1Score s a ≤ heuristic2Score s a := by
  rw [heuristic1Score_def, heuristic2Score_def]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hhc : 0 ≤ holdingCost r a := by rw [holdingCost_def]; positivity
  have hcnt : (s.needy r : ℝ) ≤
      (s.needy r : ℝ) + if hlt : r.val < R - 1 then (s.content ⟨r.val, hlt⟩ : ℝ) else 0 :=
    le_add_of_nonneg_right (by split_ifs <;> positivity)
  rw [mul_comm]
  exact mul_le_mul hcnt (holdingCost_le_cumulativeHoldingCost r a) hhc (by split_ifs <;> positivity)

/-- Uniform assignment distribution among nurses minimizing `score`. -/
def argminUniformPMF {numNurses : ℕ} (hI : 0 < numNurses) (score : Fin numNurses → ℝ) :
    PMF (Fin numNurses) := by
  classical
  have hne : (Finset.univ : Finset (Fin numNurses)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne score
  let winners : Finset (Fin numNurses) := Finset.univ.filter (fun i ↦ score i = m)
  have hwne : winners.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne score
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩
  exact uniformFinsetPMF winners hwne

/-- Characterization of the support of `argminUniformPMF`: exactly the minimizers of `score`. -/
@[grind =]
lemma mem_support_argminUniformPMF_iff {numNurses : ℕ} (hI : 0 < numNurses)
    (score : Fin numNurses → ℝ) (i : Fin numNurses) :
    i ∈ (argminUniformPMF hI score).support ↔ ∀ j : Fin numNurses, score i ≤ score j := by
  classical
  unfold argminUniformPMF
  set hne : (Finset.univ : Finset (Fin numNurses)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  set m : ℝ := Finset.univ.inf' hne score
  dsimp only
  rw [PMF.mem_support_iff, uniformFinsetPMF_apply]
  constructor
  · intro hi j
    split_ifs at hi with hmem
    · exact (Finset.mem_filter.mp hmem).2 ▸ Finset.inf'_le score (Finset.mem_univ j)
    · exact absurd rfl hi
  · intro hmin
    have hEq : score i = m :=
      le_antisymm (le_inf' hne score fun j _ ↦ hmin j) (inf'_le score (Finset.mem_univ i))
    simp [m, hEq, ENNReal.natCast_ne_top]

/-- Equal tie-breaking probabilities on the support of `argminUniformPMF`. -/
lemma argminUniformPMF_apply_eq_of_mem_support {numNurses : ℕ} (hI : 0 < numNurses)
    (score : Fin numNurses → ℝ) {i j : Fin numNurses}
    (hi : i ∈ (argminUniformPMF hI score).support)
    (hj : j ∈ (argminUniformPMF hI score).support) :
    argminUniformPMF hI score i = argminUniformPMF hI score j := by
  classical
  have hi' := (mem_support_argminUniformPMF_iff hI score i).mp hi
  have hj' := (mem_support_argminUniformPMF_iff hI score j).mp hj
  unfold argminUniformPMF
  set hne : (Finset.univ : Finset (Fin numNurses)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  set m : ℝ := Finset.univ.inf' hne score
  have hiEq : score i = m :=
    le_antisymm (le_inf' hne score fun k _ ↦ hi' k) (inf'_le score (Finset.mem_univ i))
  have hjEq : score j = m :=
    le_antisymm (le_inf' hne score fun k _ ↦ hj' k) (inf'_le score (Finset.mem_univ j))
  dsimp only
  simp [uniformFinsetPMF_apply, m, hiEq, hjEq]

/-- Every element in a minimizer set `s` receives uniform probability `(s.card : ℝ≥0∞)⁻¹`. -/
lemma argminUniformPMF_apply_of_minimizers {numNurses : ℕ} (hI : 0 < numNurses)
    (score : Fin numNurses → ℝ) {s : Finset (Fin numNurses)}
    (hs : ∀ j : Fin numNurses, j ∈ s ↔ ∀ k : Fin numNurses, score j ≤ score k)
    {i : Fin numNurses} (hi : i ∈ s) :
    argminUniformPMF hI score i = (s.card : ℝ≥0∞)⁻¹ := by
  let p := argminUniformPMF hI score
  have hsum_all : ∑ j : Fin numNurses, p j = 1 := by have h := p.tsum_coe; rwa [tsum_fintype] at h
  have hsum_s : ∑ j ∈ s, p j = 1 := by
    rw [← hsum_all]
    refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_
    have hnot : j ∉ p.support := by rw [mem_support_argminUniformPMF_iff]; exact (hs j).not.mp hj
    exact (PMF.mem_support_iff p j).not.mp hnot |> not_not.mp
  have heq : ∀ j ∈ s, p j = p i := fun j hj ↦
    argminUniformPMF_apply_eq_of_mem_support hI score
      ((mem_support_argminUniformPMF_iff hI score j).mpr ((hs j).mp hj))
      ((mem_support_argminUniformPMF_iff hI score i).mpr ((hs i).mp hi))
  have hconst : ∑ j ∈ s, p j = (s.card : ℝ≥0∞) * p i := by
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hc0 : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  calc
    p i = (s.card : ℝ≥0∞)⁻¹ * ((s.card : ℝ≥0∞) * p i) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]
    _ = (s.card : ℝ≥0∞)⁻¹ := by rw [← hconst, hsum_s, mul_one]

/-- If `i₀` is the strict unique minimizer of `score`, `argminUniformPMF` equals `PMF.pure i₀`. -/
lemma argminUniformPMF_eq_pure_of_unique {numNurses : ℕ} (hI : 0 < numNurses)
    (score : Fin numNurses → ℝ) {i₀ : Fin numNurses}
    (huniq : ∀ j : Fin numNurses, j ≠ i₀ → score i₀ < score j) :
    argminUniformPMF hI score = PMF.pure i₀ := by
  ext j
  by_cases hj : j = i₀
  · rw [hj]
    have hs : ∀ k : Fin numNurses, k ∈ ({i₀} : Finset (Fin numNurses)) ↔
        ∀ l : Fin numNurses, score k ≤ score l := fun k ↦ by
      rw [Finset.mem_singleton]
      refine ⟨fun hk l ↦ ?_, fun hk ↦ Classical.byContradiction fun hne ↦
        (huniq k hne).not_ge (hk i₀)⟩
      rw [hk]
      exact (eq_or_ne l i₀).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (huniq l h).le)
    simpa using argminUniformPMF_apply_of_minimizers hI score hs (Finset.mem_singleton_self i₀)
  · have hnot : j ∉ (argminUniformPMF hI score).support := by
      rw [mem_support_argminUniformPMF_iff]; push Not; exact ⟨i₀, huniq j hj⟩
    simp [(PMF.mem_support_iff _ j).not.mp hnot |> not_not.mp, hj]

/-- When all nurses tie with identical scores, `argminUniformPMF` assigns `(numNurses : ℝ≥0∞)⁻¹`.
-/
lemma argminUniformPMF_const {numNurses : ℕ} (hI : 0 < numNurses) (score : Fin numNurses → ℝ)
    (hconst : ∀ i j : Fin numNurses, score i = score j) (i : Fin numNurses) :
    argminUniformPMF hI score i = (numNurses : ℝ≥0∞)⁻¹ := by
  have hs : ∀ j : Fin numNurses, j ∈ (Finset.univ : Finset (Fin numNurses)) ↔
      ∀ k : Fin numNurses, score j ≤ score k := fun j ↦ by simp [fun k ↦ (hconst j k).le]
  simpa using argminUniformPMF_apply_of_minimizers hI score hs (Finset.mem_univ i)

/-- Heuristic 1 randomized nurse-assignment rule (uniform tie-breaking among minimizers of
`heuristic1Score`). -/
def heuristic1PMF {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) : Fin R → PMF (Fin numNurses) :=
  fun _ ↦ argminUniformPMF hI (fun i ↦ heuristic1Score (u i) a)

/-- Unfolding identity for `heuristic1PMF`. -/
lemma heuristic1PMF_def {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) :
    heuristic1PMF hI a u r = argminUniformPMF hI (fun i ↦ heuristic1Score (u i) a) := rfl

/-- `heuristic1PMF` places nurse `i` in its support iff `i` minimizes `heuristic1Score`. -/
@[grind =]
lemma mem_support_heuristic1PMF_iff {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) (i : Fin numNurses) :
    i ∈ (heuristic1PMF hI a u r).support ↔
      ∀ j : Fin numNurses, heuristic1Score (u i) a ≤ heuristic1Score (u j) a := by
  rw [heuristic1PMF_def, mem_support_argminUniformPMF_iff]

/-- `heuristic1PMF` assigns positive probability iff `i` minimizes `heuristic1Score`. -/
lemma heuristic1PMF_pos_iff {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) (i : Fin numNurses) :
    0 < heuristic1PMF hI a u r i ↔
      ∀ j : Fin numNurses, heuristic1Score (u i) a ≤ heuristic1Score (u j) a := by
  rw [← mem_support_heuristic1PMF_iff hI a u r i, PMF.mem_support_iff, pos_iff_ne_zero]

/-- Equal tie-breaking probabilities among all nurses in the support of `heuristic1PMF`. -/
lemma heuristic1PMF_apply_eq_of_mem_support {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) {i j : Fin numNurses}
    (hi : i ∈ (heuristic1PMF hI a u r).support) (hj : j ∈ (heuristic1PMF hI a u r).support) :
    heuristic1PMF hI a u r i = heuristic1PMF hI a u r j :=
  argminUniformPMF_apply_eq_of_mem_support hI (fun k ↦ heuristic1Score (u k) a) hi hj

/-- If `i₀` strictly minimizes `heuristic1Score`, `heuristic1PMF` equals `PMF.pure i₀`. -/
lemma heuristic1PMF_eq_pure_of_unique {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) {i₀ : Fin numNurses}
    (huniq : ∀ j : Fin numNurses, j ≠ i₀ → heuristic1Score (u i₀) a < heuristic1Score (u j) a) :
    heuristic1PMF hI a u r = PMF.pure i₀ :=
  argminUniformPMF_eq_pure_of_unique hI (fun k ↦ heuristic1Score (u k) a) huniq

/-- Heuristic 2 randomized nurse-assignment rule (uniform tie-breaking among minimizers of
`heuristic2Score`). -/
def heuristic2PMF {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) : Fin R → PMF (Fin numNurses) :=
  fun _ ↦ argminUniformPMF hI (fun i ↦ heuristic2Score (u i) a)

/-- Unfolding identity for `heuristic2PMF`. -/
lemma heuristic2PMF_def {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) :
    heuristic2PMF hI a u r = argminUniformPMF hI (fun i ↦ heuristic2Score (u i) a) := rfl

/-- `heuristic2PMF` places nurse `i` in its support iff `i` minimizes `heuristic2Score`. -/
@[grind =]
lemma mem_support_heuristic2PMF_iff {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) (i : Fin numNurses) :
    i ∈ (heuristic2PMF hI a u r).support ↔
      ∀ j : Fin numNurses, heuristic2Score (u i) a ≤ heuristic2Score (u j) a := by
  rw [heuristic2PMF_def, mem_support_argminUniformPMF_iff]

/-- `heuristic2PMF` assigns positive probability iff `i` minimizes `heuristic2Score`. -/
lemma heuristic2PMF_pos_iff {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) (i : Fin numNurses) :
    0 < heuristic2PMF hI a u r i ↔
      ∀ j : Fin numNurses, heuristic2Score (u i) a ≤ heuristic2Score (u j) a := by
  rw [← mem_support_heuristic2PMF_iff hI a u r i, PMF.mem_support_iff, pos_iff_ne_zero]

/-- Equal tie-breaking probabilities among all nurses in the support of `heuristic2PMF`. -/
lemma heuristic2PMF_apply_eq_of_mem_support {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) {i j : Fin numNurses}
    (hi : i ∈ (heuristic2PMF hI a u r).support) (hj : j ∈ (heuristic2PMF hI a u r).support) :
    heuristic2PMF hI a u r i = heuristic2PMF hI a u r j :=
  argminUniformPMF_apply_eq_of_mem_support hI (fun k ↦ heuristic2Score (u k) a) hi hj

/-- If `i₀` strictly minimizes `heuristic2Score`, `heuristic2PMF` equals `PMF.pure i₀`. -/
lemma heuristic2PMF_eq_pure_of_unique {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ)
    (u : CareUnitState numNurses R) (r : Fin R) {i₀ : Fin numNurses}
    (huniq : ∀ j : Fin numNurses, j ≠ i₀ → heuristic2Score (u i₀) a < heuristic2Score (u j) a) :
    heuristic2PMF hI a u r = PMF.pure i₀ :=
  argminUniformPMF_eq_pure_of_unique hI (fun k ↦ heuristic2Score (u k) a) huniq

/-- Baseline equal-probability nurse-assignment policy (ignoring queue lengths). -/
def baselineAssignmentPMF {numNurses R : ℕ} (hI : 0 < numNurses) :
    CareUnitState numNurses R → Fin R → PMF (Fin numNurses) :=
  fun _ _ ↦ uniformFinsetPMF Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hI⟩⟩)

/-- Unfolding identity for `baselineAssignmentPMF`. -/
lemma baselineAssignmentPMF_def {numNurses R : ℕ} (hI : 0 < numNurses)
    (u : CareUnitState numNurses R) (r : Fin R) :
    baselineAssignmentPMF hI u r =
      uniformFinsetPMF Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hI⟩⟩) := rfl

/-- `baselineAssignmentPMF` assigns equal probability `(numNurses : ℝ≥0∞)⁻¹` to every nurse. -/
@[simp, grind =]
lemma baselineAssignmentPMF_apply {numNurses R : ℕ} (hI : 0 < numNurses)
    (u : CareUnitState numNurses R) (r : Fin R) (i : Fin numNurses) :
    baselineAssignmentPMF hI u r i = (numNurses : ℝ≥0∞)⁻¹ := by
  rw [baselineAssignmentPMF_def, uniformFinsetPMF_apply]
  simp

/-- Every nurse lies in the support of `baselineAssignmentPMF`. -/
lemma mem_support_baselineAssignmentPMF {numNurses R : ℕ} (hI : 0 < numNurses)
    (u : CareUnitState numNurses R) (r : Fin R) (i : Fin numNurses) :
    i ∈ (baselineAssignmentPMF hI u r).support := by
  rw [PMF.mem_support_iff, baselineAssignmentPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top numNurses)

/-- For `numNurses = 2`, `baselineAssignmentPMF` assigns probability `1 / 2` to each nurse. -/
lemma baselineAssignmentPMF_two_apply {R : ℕ} (u : CareUnitState 2 R) (r : Fin R) (i : Fin 2) :
    baselineAssignmentPMF (by decide : 0 < 2) u r i = (2 : ℝ≥0∞)⁻¹ :=
  baselineAssignmentPMF_apply (by decide : 0 < 2) u r i

end AssignmentPolicies

/-! ### 4. Intended-Domain `numNurses = 2, R = 5` Divergence & Non-Vacuity Witnesses -/

section AssignmentWitnesses

/-- Two-nurse `R = 5` unit state where Nurse 0 holds a stage-2 needy patient and Nurse 1 holds
a stage-3 content patient, causing Heuristic 1 and Heuristic 2 to select opposite nurses. -/
def witnessUnitState : CareUnitState 2 5 :=
  ![⟨![0, 1, 0, 0, 0], ![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0], ![0, 0, 1, 0]⟩]

/-- On `witnessUnitState 0`, Heuristic 1's immediate needy score equals `2 ^ a`. -/
lemma heuristic1Score_witnessUnitState_zero (a : ℝ) :
    heuristic1Score (witnessUnitState 0) a = (2 : ℝ) ^ a := by
  rw [heuristic1Score_def, Fin.sum_univ_five]
  simp only [witnessUnitState, Matrix.cons_val_zero, holdingCost_def]
  norm_num

/-- On `witnessUnitState 1`, Heuristic 1's immediate needy score equals `0`. -/
lemma heuristic1Score_witnessUnitState_one (a : ℝ) :
    heuristic1Score (witnessUnitState 1) a = 0 := by
  rw [heuristic1Score_def, Fin.sum_univ_five]
  simp [witnessUnitState]

/-- On `witnessUnitState 0`, Heuristic 2's cumulative score equals `1 + 2 ^ a`. -/
lemma heuristic2Score_witnessUnitState_zero (a : ℝ) :
    heuristic2Score (witnessUnitState 0) a = 1 + (2 : ℝ) ^ a := by
  rw [heuristic2Score_def, Fin.sum_univ_five]
  simp [witnessUnitState, cumulativeHoldingCost_def, Fin.sum_univ_succ]
  norm_num

/-- On `witnessUnitState 1`, Heuristic 2's cumulative score equals `1 + 2 ^ a + 3 ^ a`. -/
lemma heuristic2Score_witnessUnitState_one (a : ℝ) :
    heuristic2Score (witnessUnitState 1) a = 1 + (2 : ℝ) ^ a + (3 : ℝ) ^ a := by
  rw [heuristic2Score_def, Fin.sum_univ_five]
  simp [witnessUnitState, cumulativeHoldingCost_def, Fin.sum_univ_succ]
  norm_num [add_assoc]

/-- On `witnessUnitState`, Heuristic 1 assigns probability `1` to Nurse 1 (`PMF.pure 1`). -/
theorem heuristic1PMF_witnessUnitState (a : ℝ) (r : Fin 5) :
    heuristic1PMF (by decide : 0 < 2) a witnessUnitState r = PMF.pure 1 := by
  refine heuristic1PMF_eq_pure_of_unique (by decide) a witnessUnitState r fun j hj ↦ ?_
  fin_cases j
  · simp only [Fin.zero_eta]
    rw [heuristic1Score_witnessUnitState_one, heuristic1Score_witnessUnitState_zero]
    positivity
  · exact absurd rfl hj

/-- On `witnessUnitState`, Heuristic 2 assigns probability `1` to Nurse 0 (`PMF.pure 0`). -/
theorem heuristic2PMF_witnessUnitState (a : ℝ) (r : Fin 5) :
    heuristic2PMF (by decide : 0 < 2) a witnessUnitState r = PMF.pure 0 := by
  refine heuristic2PMF_eq_pure_of_unique (by decide) a witnessUnitState r fun j hj ↦ ?_
  fin_cases j
  · exact absurd rfl hj
  · simp only [Fin.mk_one]
    rw [heuristic2Score_witnessUnitState_zero, heuristic2Score_witnessUnitState_one]
    have hpos : 0 < (3 : ℝ) ^ a := by positivity
    linarith

/-- Concrete divergence witness (`numNurses = 2, R = 5`): Heuristic 1 and Heuristic 2 select
opposite nurses with probability `1` for every `a : ℝ`. -/
theorem heuristic1PMF_ne_heuristic2PMF_witness (a : ℝ) (r : Fin 5) :
    heuristic1PMF (by decide : 0 < 2) a witnessUnitState r ≠
      heuristic2PMF (by decide : 0 < 2) a witnessUnitState r := by
  rw [heuristic1PMF_witnessUnitState, heuristic2PMF_witnessUnitState]
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1

/-- On any tied two-nurse state `fun _ ↦ s`, Heuristic 1 breaks ties uniformly (`1 / 2`). -/
lemma heuristic1PMF_tie_witness {R : ℕ} (s : NurseQueueState R) (a : ℝ) (r : Fin R) (i : Fin 2) :
    heuristic1PMF (by decide : 0 < 2) a (fun _ ↦ s) r i = (2 : ℝ≥0∞)⁻¹ := by
  rw [heuristic1PMF_def]
  exact argminUniformPMF_const (by decide) _ (fun _ _ ↦ rfl) i

/-- Stationary assignment policy induced by Heuristic 1. -/
def heuristic1Policy {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ) :
    (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses) :=
  fun _ _ u r ↦ heuristic1PMF hI a u r

/-- Stationary assignment policy induced by Heuristic 2. -/
def heuristic2Policy {numNurses R : ℕ} (hI : 0 < numNurses) (a : ℝ) :
    (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses) :=
  fun _ _ u r ↦ heuristic2PMF hI a u r

/-- Stationary uniform-random baseline assignment policy. -/
def baselinePolicy {numNurses R : ℕ} (hI : 0 < numNurses) :
    (t : ℕ) → (Fin t → CareUnitState numNurses R) → CareUnitState numNurses R →
      Fin R → PMF (Fin numNurses) :=
  fun _ _ u r ↦ baselineAssignmentPMF hI u r

/-- Non-vacuity of the stable two-nurse `R = 5` MDP (`section5CareParameters_isStable_two`): for
`T = 1` starting from `witnessUnitState`, `unitExpectedCost` is strictly positive for every policy
pair `(πNP, πNurses)` and every exponent `a : ℝ`. -/
theorem witnessUnitExpectedCost_pos
    (πNP : (t : ℕ) → (Fin t → CareUnitState 2 5) → CareUnitState 2 5 → Fin 5 → PMF (Fin 2))
    (πNurses : (i : Fin 2) → (t : ℕ) → (Fin (t + 1) → NurseQueueState 5) → PMF (Option (Fin 5)))
    (a : ℝ) :
    0 < unitExpectedCost section5CareParameters 1 witnessUnitState πNP πNurses a := by
  let p := unitTrajPMF section5CareParameters 1 witnessUnitState πNP πNurses
  have hsupp : p.support.Finite :=
    support_finite_unitTrajPMF section5CareParameters 1 witnessUnitState πNP πNurses
  rw [unitExpectedCost_def, integral_toMeasure_eq_sum p hsupp]
  have hα_lt : (section5CareParameters.α : ℝ) < 1 := by
    have hst := section5CareParameters_isStable_two
    rw [CareParameters.isStable_def, section5CareParameters_expectedStages] at hst
    linarith [section5CareParameters.β.2.2]
  have hnone_arr : (none : Option (Fin 5)) ∈
      (arrivalPMF section5CareParameters.α section5CareParameters.θ).support := by
    rw [arrivalPMF_def, PMF.mem_support_bind_iff]
    refine ⟨false, ?_, by simp⟩
    rw [PMF.mem_support_iff, bernoulliBoolPMF_false, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hstate_supp : witnessUnitState ∈
      (assignArrivalPMF section5CareParameters witnessUnitState (πNP 0 Fin.elim0)).support := by
    rw [assignArrivalPMF_def, PMF.mem_support_bind_iff]
    exact ⟨none, hnone_arr, by simp⟩
  let ω₀ : Fin 1 → CareUnitState 2 5 := fun _ ↦ witnessUnitState
  have hω₀_supp : ω₀ ∈ p.support := by
    change ω₀ ∈ (unitTrajPMF section5CareParameters 1 witnessUnitState πNP πNurses).support
    rw [unitTrajPMF_succ, unitPrefixPMF_zero, PMF.mem_support_map_iff]
    exact ⟨witnessUnitState, hstate_supp, rfl⟩
  have hp_pos : 0 < (p ω₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p ω₀).mp hω₀_supp) (p.apply_ne_top ω₀)
  have hpc_nonneg : ∀ s : NurseQueueState 5, 0 ≤ s.periodCost a := fun s ↦ by
    rw [NurseQueueState.periodCost_def]
    exact Finset.sum_nonneg fun r _ ↦ by rw [holdingCost_def]; positivity
  have hcost_ω₀ : 0 < ∑ i : Fin 2, ∑ t : Fin 1, (ω₀ t i).periodCost a := by
    have hnonneg_i : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        0 ≤ ∑ t : Fin 1, (ω₀ t i).periodCost a := fun i _ ↦
      Finset.sum_nonneg fun t _ ↦ hpc_nonneg _
    have hpos0 : 0 < ∑ t : Fin 1, (ω₀ t 0).periodCost a := by
      rw [Fin.sum_univ_one, NurseQueueState.periodCost_def]
      have hterm_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin 5)),
          0 ≤ holdingCost r a * (((ω₀ 0 0).needy r : ℕ) : ℝ) := fun r _ ↦ by
        rw [holdingCost_def]; positivity
      have hterm_pos : 0 < holdingCost (1 : Fin 5) a * (((ω₀ 0 0).needy 1 : ℕ) : ℝ) := by
        have hneedy : (ω₀ 0 0).needy 1 = 1 := by simp [ω₀, witnessUnitState]
        rw [holdingCost_def, hneedy]; positivity
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum hterm_nonneg (Finset.mem_univ (1 : Fin 5)))
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnonneg_i (Finset.mem_univ (0 : Fin 2)))
  have hsum_nonneg : ∀ ω ∈ hsupp.toFinset,
      0 ≤ (p ω).toReal * ∑ i : Fin 2, ∑ t : Fin 1, (ω t i).periodCost a := fun ω _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ hpc_nonneg _)
  exact lt_of_lt_of_le (mul_pos hp_pos hcost_ω₀)
    (Finset.single_le_sum hsum_nonneg (hsupp.mem_toFinset.mpr hω₀_supp))

/-- Combined Section 5 non-vacuity and policy-divergence witness on `section5CareParameters`
(`a = 1`, two nurses, `R = 5`). -/
theorem witnessUnit_section5_summary :
    section5CareParameters.IsStable 2 ∧
      heuristic1PMF (by decide : 0 < 2) 1 witnessUnitState 1 = PMF.pure 1 ∧
      heuristic2PMF (by decide : 0 < 2) 1 witnessUnitState 1 = PMF.pure 0 ∧
      baselineAssignmentPMF (by decide : 0 < 2) witnessUnitState 1 0 = (2 : ℝ≥0∞)⁻¹ ∧
      0 < unitExpectedCost section5CareParameters 1 witnessUnitState
        (heuristic1Policy (by decide : 0 < 2) 1) (fun _ ↦ witnessShortestFirstPolicy) 1 ∧
      0 < unitExpectedCost section5CareParameters 1 witnessUnitState
        (heuristic2Policy (by decide : 0 < 2) 1) (fun _ ↦ witnessShortestFirstPolicy) 1 ∧
      0 < unitExpectedCost section5CareParameters 1 witnessUnitState
        (baselinePolicy (by decide : 0 < 2)) (fun _ ↦ witnessShortestFirstPolicy) 1 :=
  ⟨section5CareParameters_isStable_two, heuristic1PMF_witnessUnitState 1 1,
   heuristic2PMF_witnessUnitState 1 1, baselineAssignmentPMF_two_apply witnessUnitState 1 0,
   witnessUnitExpectedCost_pos _ _ 1, witnessUnitExpectedCost_pos _ _ 1,
   witnessUnitExpectedCost_pos _ _ 1⟩

end AssignmentWitnesses

end Papers.arxiv_2406_12135
