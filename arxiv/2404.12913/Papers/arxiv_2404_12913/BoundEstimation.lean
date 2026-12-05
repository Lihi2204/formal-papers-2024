module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Billboard Slot Selection under Zonal Influence Constraint", arXiv:2404.12913,
   https://arxiv.org/abs/2404.12913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12913.BranchAndBound
public import Papers.arxiv_2404_12913.Greedy
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sections 3.3–3.4: FastBoundEstimation and BoundEstimation (Algorithms 3 and 4)

Formalizes Algorithms 3 and 4 (`\label{Algo:FastBoundEstimation}`,
`main.tex:225-330`) of Dildar Ali, Suman Banerjee, and Yamuna Prasad, *Influential Billboard Slot
Selection under Zonal Influence Constraint* (`arXiv:2404.12913`):

* `paperUpperBoundBy`: the paper's defining upper-bound formula (`main.tex:226, 263, 324`).
* `fastBoundEstimation`: Algorithm 3 (`Algo:FastBoundEstimation`, `main.tex:229-268`).
* `dropToThreshold`, `initThreshold`, `stopThreshold`: exact threshold-descent schedule
  (`τ ← τ / (1 + ε)` down to `(I(p* | Pa) / B^r) · e⁻¹ / (1 - e⁻¹)`).
* `boundEstimationLiteral`: literal pseudocode formalization of Algorithm 4 (`main.tex:278-329`).
* `boundEstimationCleaned`: charitably repaired Algorithm 4 (fixing zone-restriction, marginal-gain
  sign, premature `break`, and double budget subtraction while keeping the paper's upper-bound
  formula at `main.tex:324`).
-/

public section

namespace Papers.arxiv_2404_12913

open Finset BigOperators Cslib.Algorithms.Lean.Submodular

section BoundEstimationAlg

variable {Slot Traj Zone : Type*} [Fintype Slot] [Fintype Traj] [Fintype Zone]
  [DecidableEq Slot]

/-! ### Paper Upper-Bound Formula (`main.tex:226, 263, 324`) -/

/-- The paper's defining upper-bound formula (`main.tex:226, 263, 324`):
`U^a = I(P^c) + (B - C(P^c)) * (I(P^c ∪ {b^extra}) - I(P^c)) / C(b^extra)`,
where `b^extra = argmax_{s ∈ P_bar} score s`. -/
noncomputable def paperUpperBoundBy (P : ZonalBillboardProblem Slot Traj Zone)
    (score : Slot → ℝ) (cur : Finset Slot) : List Slot → ℝ
  | [] => P.influence cur
  | a :: as =>
    let bExtra := argmaxBy score a as
    P.influence cur +
      ((P.budget - P.totalCost cur : ℕ) : ℝ) *
        (marginalGain P.influence cur bExtra / (P.cost bExtra : ℝ))

theorem paperUpperBoundBy_eq_of_budget_full (P : ZonalBillboardProblem Slot Traj Zone)
    (score : Slot → ℝ) {cur : Finset Slot} (rem : List Slot)
    (hfull : P.budget ≤ P.totalCost cur) :
    paperUpperBoundBy P score cur rem = P.influence cur := by
  cases rem with
  | nil => rfl
  | cons a as =>
    unfold paperUpperBoundBy
    have hsub : P.budget - P.totalCost cur = 0 := Nat.sub_eq_zero_of_le hfull
    simp [hsub]

/-! ### Algorithm 3: FastBoundEstimation (`\label{Algo:FastBoundEstimation}`, `main.tex:229-268`) -/

private noncomputable def fastZoneLoop (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa : Finset Slot) (demand : ℝ) (pStar : Finset Slot) :
    List Slot → Finset Slot × List Slot
  | [] => (pStar, [])
  | a :: as =>
    if P.totalCost Pa + P.totalCost pStar ≤ P.budget ∧
        P.influence (Pa ∪ pStar) ≤ demand then
      let b := argmaxBy (fun s ↦ P.influence (insert s (Pa ∪ pStar))) a as
      let rem' := (a :: as).erase b
      let pStar' :=
        if P.totalCost (Pa ∪ pStar) + P.cost b ≤ P.budget then insert b pStar else pStar
      fastZoneLoop P Pa demand pStar' rem'
    else (pStar, a :: as)
termination_by rem => rem.length
decreasing_by
  have hmem := argmaxBy_mem (fun s ↦ P.influence (insert s (Pa ∪ pStar))) a as
  have hlen := List.length_erase_of_mem hmem
  have hpos := List.length_pos_of_mem hmem
  omega

private noncomputable def fastResidualLoop (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa Pc : Finset Slot) (pStar : Finset Slot) :
    List Slot → Finset Slot × List Slot
  | [] => (pStar, [])
  | a :: as =>
    if P.totalCost Pc + P.totalCost pStar ≤ P.budget then
      let b := argmaxBy (fun s ↦ P.influence (insert s (Pa ∪ pStar))) a as
      let rem' := (a :: as).erase b
      let pStar' :=
        if P.totalCost (Pc ∪ pStar) + P.cost b ≤ P.budget then insert b pStar else pStar
      fastResidualLoop P Pa Pc pStar' rem'
    else (pStar, a :: as)
termination_by rem => rem.length
decreasing_by
  have hmem := argmaxBy_mem (fun s ↦ P.influence (insert s (Pa ∪ pStar))) a as
  have hlen := List.length_erase_of_mem hmem
  have hpos := List.length_pos_of_mem hmem
  omega

/-- **Algorithm 3 (`Algo:FastBoundEstimation`, `main.tex:229-268`)**: fast heuristic bound
estimator selecting slots by raw influence in Phase 1 (per zone) and Phase 2 (residual budget),
returning `(P^c, I(P^c), U^a)` via `main.tex:262-263`. -/
noncomputable def fastBoundEstimation (P : ZonalBillboardProblem Slot Traj Zone)
    (zones : List Zone) (Pa : Finset Slot) (rem : List Slot) : BoundEstimate Slot :=
  let phase1 := zones.foldl
    (fun (acc : Finset Slot × List Slot) z ↦
      let res := fastZoneLoop P Pa (P.demand z) ∅ acc.2
      (acc.1 ∪ (Pa ∪ res.1), res.2))
    (Pa, rem)
  let Pc1 := phase1.1
  let rem1 := phase1.2
  let phase2 := fastResidualLoop P Pa Pc1 ∅ rem1
  let Pc := Pc1 ∪ phase2.1
  let remFinal := phase2.2.filter fun s ↦ s ∉ Pc
  let U := paperUpperBoundBy P (fun s ↦ P.influence (insert s Pc)) Pc remFinal
  ⟨Pc, P.influence Pc, U⟩

private theorem fastZoneLoop_subset_and_cost (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa : Finset Slot) (demand : ℝ) :
    ∀ (rem : List Slot) (pStar : Finset Slot),
      P.totalCost (Pa ∪ pStar) ≤ P.budget →
      (fastZoneLoop P Pa demand pStar rem).1 ⊆ pStar ∪ rem.toFinset ∧
      (∀ s ∈ (fastZoneLoop P Pa demand pStar rem).2, s ∈ rem) ∧
      P.totalCost (Pa ∪ (fastZoneLoop P Pa demand pStar rem).1) ≤ P.budget := by
  intro rem
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind n ih =>
    intro pStar hcost
    classical
    cases rem with
    | nil =>
      rw [fastZoneLoop]
      exact ⟨Finset.subset_union_left, fun _ h ↦ h, hcost⟩
    | cons a as =>
      rw [fastZoneLoop]
      split_ifs with hcond
      · set b := argmaxBy (fun s ↦ P.influence (insert s (Pa ∪ pStar))) a as
        have hb_mem : b ∈ a :: as := argmaxBy_mem _ a as
        have hlen : ((a :: as).erase b).length < n := by
          have he := List.length_erase_of_mem hb_mem
          have hp := List.length_pos_of_mem hb_mem
          omega
        set pStar' :=
          if P.totalCost (Pa ∪ pStar) + P.cost b ≤ P.budget then insert b pStar else pStar
        have hcost' : P.totalCost (Pa ∪ pStar') ≤ P.budget := by
          dsimp only [pStar']
          split_ifs with hfit
          · rw [Finset.union_insert]
            by_cases hb : b ∈ Pa ∪ pStar
            · rw [Finset.insert_eq_of_mem hb]; exact hcost
            · rw [P.totalCost_insert hb]; omega
          · exact hcost
        obtain ⟨hsub, hrem, hcost_end⟩ := ih _ hlen ((a :: as).erase b) rfl pStar' hcost'
        refine ⟨hsub.trans ?_, fun s hs ↦ List.mem_of_mem_erase (hrem s hs), hcost_end⟩
        intro x hx
        simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
        rcases hx with hx | hx
        · dsimp only [pStar'] at hx
          split_ifs at hx
          · rcases Finset.mem_insert.1 hx with rfl | hx'
            · exact Or.inr hb_mem
            · exact Or.inl hx'
          · exact Or.inl hx
        · exact Or.inr (List.mem_of_mem_erase hx)
      · exact ⟨Finset.subset_union_left, fun _ h ↦ h, hcost⟩

private theorem fastResidualLoop_cost (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa Pc : Finset Slot) :
    ∀ (rem : List Slot) (pStar : Finset Slot),
      P.totalCost (Pc ∪ pStar) ≤ P.budget →
      P.totalCost (Pc ∪ (fastResidualLoop P Pa Pc pStar rem).1) ≤ P.budget := by
  intro rem
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind n ih =>
    intro pStar hcost
    classical
    cases rem with
    | nil =>
      rw [fastResidualLoop]
      exact hcost
    | cons a as =>
      rw [fastResidualLoop]
      split_ifs with hcond
      · set b := argmaxBy (fun s ↦ P.influence (insert s (Pa ∪ pStar))) a as
        have hb_mem : b ∈ a :: as := argmaxBy_mem _ a as
        have hlen : ((a :: as).erase b).length < n := by
          have he := List.length_erase_of_mem hb_mem
          have hp := List.length_pos_of_mem hb_mem
          omega
        set pStar' :=
          if P.totalCost (Pc ∪ pStar) + P.cost b ≤ P.budget then insert b pStar else pStar
        have hcost' : P.totalCost (Pc ∪ pStar') ≤ P.budget := by
          dsimp only [pStar']
          split_ifs with hfit
          · rw [Finset.union_insert]
            by_cases hb : b ∈ Pc ∪ pStar
            · rw [Finset.insert_eq_of_mem hb]; exact hcost
            · rw [P.totalCost_insert hb]; omega
          · exact hcost
        exact ih _ hlen ((a :: as).erase b) rfl pStar' hcost'
      · exact hcost

/-- On single-zone inputs with `C(Pa) ≤ B`, `fastBoundEstimation` respects the budget. -/
theorem fastBoundEstimation_singleZone_cost_le (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) {Pa : Finset Slot} (hPa : P.totalCost Pa ≤ P.budget) (rem : List Slot) :
    P.totalCost (fastBoundEstimation P [z] Pa rem).lowerSet ≤ P.budget := by
  unfold fastBoundEstimation
  simp only [List.foldl_cons, List.foldl_nil]
  have h1 := (fastZoneLoop_subset_and_cost P Pa (P.demand z) rem ∅ (by simpa using hPa)).2.2
  have hpc1 : Pa ∪ (Pa ∪ (fastZoneLoop P Pa (P.demand z) ∅ rem).1) =
      Pa ∪ (fastZoneLoop P Pa (P.demand z) ∅ rem).1 := by
    ext x; simp
  rw [hpc1]
  exact fastResidualLoop_cost P Pa _ _ ∅ (by simpa using h1)

/-- Evaluation lemma for `fastBoundEstimation` on a single zero-demand zone `[z]` starting from
`Pa = ∅` when the argmax slot `b` has cost `P.cost b = P.budget` and positive influence:
`fastBoundEstimation` returns `⟨{b}, I({b}), I({b})⟩`. -/
theorem fastBoundEstimation_singleZone_zeroDemand_full (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) (a : Slot) (as : List Slot) (b : Slot)
    (hdem : P.demand z = 0)
    (harg : argmaxBy (fun s ↦ P.influence (insert s (∅ ∪ ∅))) a as = b)
    (hcost : P.cost b = P.budget) (hpos : 0 < P.influence {b}) :
    fastBoundEstimation P [z] ∅ (a :: as) = ⟨{b}, P.influence {b}, P.influence {b}⟩ := by
  classical
  have hzone : fastZoneLoop P ∅ (P.demand z) ∅ (a :: as) = ({b}, (a :: as).erase b) := by
    rw [fastZoneLoop]
    have hcond : P.totalCost ∅ + P.totalCost ∅ ≤ P.budget ∧ P.influence (∅ ∪ ∅) ≤ P.demand z := by
      simp [P.totalCost_empty, P.influence_empty, hdem]
    rw [ite_eq_left hcond]
    dsimp only
    rw [harg]
    have hfit : P.totalCost (∅ ∪ ∅) + P.cost b ≤ P.budget := by
      simp [P.totalCost_empty, hcost]
    rw [ite_eq_left hfit, show insert b (∅ : Finset Slot) = {b} from rfl]
    cases hrem : (a :: as).erase b with
    | nil => rw [fastZoneLoop]
    | cons x xs =>
      rw [fastZoneLoop, ite_eq_right]
      intro h
      have h2 := h.2
      rw [Finset.empty_union, hdem] at h2
      linarith
  have hres_emp : ∀ r : List Slot, (fastResidualLoop P ∅ {b} ∅ r).1 = ∅ := by
    intro r
    induction hn : r.length using Nat.strong_induction_on generalizing r with
    | ind n ih =>
      cases r with
      | nil => rw [fastResidualLoop]
      | cons x xs =>
        rw [fastResidualLoop]
        split_ifs
        · dsimp only
          set c := argmaxBy (fun s ↦ P.influence (insert s (∅ ∪ ∅))) x xs
          have hcmem : c ∈ x :: xs := argmaxBy_mem _ x xs
          have hnofit : ¬ P.totalCost ({b} ∪ ∅) + P.cost c ≤ P.budget := by
            rw [Finset.union_empty, P.totalCost_singleton]
            have := P.cost_pos c
            omega
          rw [ite_eq_right hnofit]
          have hlt : ((x :: xs).erase c).length < n := by
            have he := List.length_erase_of_mem hcmem
            have hp := List.length_pos_of_mem hcmem
            omega
          exact ih _ hlt ((x :: xs).erase c) rfl
        · rfl
  unfold fastBoundEstimation
  simp only [List.foldl_cons, List.foldl_nil, hzone, Finset.empty_union, hres_emp,
    Finset.union_empty]
  have hfull : P.budget ≤ P.totalCost {b} := by rw [P.totalCost_singleton]; omega
  rw [paperUpperBoundBy_eq_of_budget_full P _ _ hfull]

/-! ### Exact Threshold-Descent Helper for Algorithm 4 (`Algo:BoundEstimation`) -/

private theorem one_add_mul_le_pow {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ k : ℕ, 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_mul_le_pow hε k
    have hpow_pos : 0 ≤ (1 + ε) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + ε)
    have hstep : (1 + (k : ℝ) * ε) * (1 + ε) =
        1 + ((k : ℝ) + 1) * ε + (k : ℝ) * ε ^ 2 := by ring
    have hsq : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    linarith

private theorem exists_div_pow_le (τ target ε : ℝ) (hε : 0 < ε) (ht : 0 < target) :
    ∃ k : ℕ, τ / (1 + ε) ^ k ≤ target := by
  let k : ℕ := Nat.ceil (max 0 (τ / (target * ε)))
  refine ⟨k, ?_⟩
  have hpow_pos : 0 < (1 + ε) ^ k := by positivity
  rw [div_le_iff₀ hpow_pos]
  have hceil : τ / (target * ε) ≤ (k : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hte : 0 < target * ε := mul_pos ht hε
  have hmul : τ ≤ (k : ℝ) * (target * ε) := (div_le_iff₀ hte).1 hceil
  have hbern := one_add_mul_le_pow (le_of_lt hε) k
  have h1 : target * (1 + (k : ℝ) * ε) ≤ target * (1 + ε) ^ k :=
    mul_le_mul_of_nonneg_left hbern (le_of_lt ht)
  nlinarith

/-- Exact threshold reached after iteratively dividing `τ` by `1 + ε` until
`τ / (1 + ε)^k ≤ target`. Matches the imperative loop `while τ > target: τ ← τ / (1 + ε)`. -/
noncomputable def dropToThreshold (τ target ε : ℝ) (hε : 0 < ε) (ht : 0 < target) : ℝ :=
  τ / (1 + ε) ^ (Nat.find (exists_div_pow_le τ target ε hε ht))

theorem dropToThreshold_le (τ target ε : ℝ) (hε : 0 < ε) (ht : 0 < target) :
    dropToThreshold τ target ε hε ht ≤ target :=
  Nat.find_spec (exists_div_pow_le τ target ε hε ht)

theorem dropToThreshold_eq_self {τ target ε : ℝ} (hε : 0 < ε) (ht : 0 < target)
    (hle : τ ≤ target) : dropToThreshold τ target ε hε ht = τ := by
  unfold dropToThreshold
  have h0 : Nat.find (exists_div_pow_le τ target ε hε ht) = 0 := by
    rw [Nat.find_eq_zero]
    simpa using hle
  rw [h0]
  simp

theorem dropToThreshold_gt {τ target ε : ℝ} (hε : 0 < ε) (ht : 0 < target) (hgt : target < τ) :
    target / (1 + ε) < dropToThreshold τ target ε hε ht := by
  unfold dropToThreshold
  set k := Nat.find (exists_div_pow_le τ target ε hε ht)
  have hk0 : k ≠ 0 := by
    intro h0
    have hsp := Nat.find_spec (exists_div_pow_le τ target ε hε ht)
    rw [show Nat.find (exists_div_pow_le τ target ε hε ht) = 0 from h0] at hsp
    simp at hsp
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev : target < τ / (1 + ε) ^ m := by
    by_contra hle
    push Not at hle
    exact Nat.find_min (exists_div_pow_le τ target ε hε ht) (show m < k by omega) hle
  have h1e : 0 < 1 + ε := by linarith
  have hdiv : target / (1 + ε) < (τ / (1 + ε) ^ m) / (1 + ε) :=
    div_lt_div_of_pos_right hprev h1e
  rw [div_div, ← pow_succ] at hdiv
  simpa [k, hm] using hdiv

/-- Initial threshold `τ = max_{b ∈ P_bar} (I(Pa ∪ {b}) - I(Pa)) / C(b)` (`main.tex:285`). -/
noncomputable def initThreshold (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa : Finset Slot) (rem : List Slot) : ℝ :=
  rem.foldl (fun acc b ↦ max acc (marginalGain P.influence Pa b / (P.cost b : ℝ))) 0

theorem initThreshold_eq (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa : Finset Slot) (rem : List Slot) :
    initThreshold P Pa rem =
      rem.foldl (fun acc b ↦ max acc (marginalGain P.influence Pa b / (P.cost b : ℝ))) 0 := by rfl

/-- Stopping threshold `(I(p* | Pa) / B^r) * (e⁻¹ / (1 - e⁻¹))` (`main.tex:299, 319`). -/
noncomputable def stopThreshold (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa : Finset Slot) (Br : ℕ) (pStar : Finset Slot) : ℝ :=
  if Br = 0 then 0
  else ((P.influence (Pa ∪ pStar) - P.influence Pa) / (Br : ℝ)) *
    (Real.exp (-1) / (1 - Real.exp (-1)))

theorem stopThreshold_eq (P : ZonalBillboardProblem Slot Traj Zone)
    (Pa : Finset Slot) (Br : ℕ) (pStar : Finset Slot) :
    stopThreshold P Pa Br pStar =
      if Br = 0 then 0
      else ((P.influence (Pa ∪ pStar) - P.influence Pa) / (Br : ℝ)) *
        (Real.exp (-1) / (1 - Real.exp (-1))) := by rfl

/-! ### Algorithm 4 (Literal): `boundEstimationLiteral` (`main.tex:278-329`) -/

private noncomputable def litScanPass (P : ZonalBillboardProblem Slot Traj Zone)
    (base : Finset Slot) (budgetLim : ℕ) (τ : ℝ) (pStar : Finset Slot) :
    List Slot → Finset Slot × List Slot
  | [] => (pStar, [])
  | b :: rest =>
    if P.totalCost (base ∪ pStar) + P.cost b ≤ budgetLim then
      let m := marginalGain P.influence base b - (P.influence (base ∪ pStar) - P.influence base)
      if τ ≤ m / (P.cost b : ℝ) then
        litScanPass P base budgetLim τ (insert b pStar) rest
      else
        (pStar, b :: rest) -- literal `break` at `main.tex:295-296, 315-316`
    else
      let res := litScanPass P base budgetLim τ pStar rest
      (res.1, b :: res.2)

private theorem litScanPass_length_le (P : ZonalBillboardProblem Slot Traj Zone)
    (base : Finset Slot) (budgetLim : ℕ) (τ : ℝ) :
    ∀ (rem : List Slot) (pStar : Finset Slot),
      (litScanPass P base budgetLim τ pStar rem).2.length ≤ rem.length
  | [], _ => le_rfl
  | b :: rest, pStar => by
    classical
    unfold litScanPass
    dsimp only
    split_ifs
    · exact (litScanPass_length_le P base budgetLim τ rest (insert b pStar)).trans
        (Nat.le_succ _)
    · exact le_rfl
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (litScanPass_length_le P base budgetLim τ rest pStar)

private def litFirstFitting (P : ZonalBillboardProblem Slot Traj Zone)
    (base : Finset Slot) (budgetLim : ℕ) (pStar : Finset Slot) : List Slot → Option Slot
  | [] => none
  | b :: rest =>
    if P.totalCost (base ∪ pStar) + P.cost b ≤ budgetLim then some b
    else litFirstFitting P base budgetLim pStar rest

private theorem litScanPass_length_lt_of_firstFitting (P : ZonalBillboardProblem Slot Traj Zone)
    (base : Finset Slot) (budgetLim : ℕ) (τ : ℝ) :
    ∀ (rem : List Slot) (pStar : Finset Slot) (b : Slot),
      litFirstFitting P base budgetLim pStar rem = some b →
      τ ≤ (marginalGain P.influence base b -
        (P.influence (base ∪ pStar) - P.influence base)) / (P.cost b : ℝ) →
      (litScanPass P base budgetLim τ pStar rem).2.length < rem.length
  | [], _, _, h, _ => by simp [litFirstFitting] at h
  | a :: rest, pStar, b, h, hle => by
    classical
    unfold litFirstFitting at h
    unfold litScanPass
    split_ifs at h with hfit
    · cases h
      rw [ite_eq_left hfit, ite_eq_left hle]
      exact Nat.lt_succ_of_le (litScanPass_length_le P base budgetLim τ rest (insert a pStar))
    · rw [ite_eq_right hfit]
      simp only [List.length_cons]
      exact Nat.succ_lt_succ
        (litScanPass_length_lt_of_firstFitting P base budgetLim τ rest pStar b h hle)

private noncomputable def litThresholdLoop (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (Pa base : Finset Slot) (Br budgetLim : ℕ)
    (extraGuard : Finset Slot → Prop)
    (pStar : Finset Slot) (rem : List Slot) (τ : ℝ) :
    Finset Slot × List Slot × ℝ := by
  classical
  exact if P.totalCost base + P.totalCost pStar ≤ budgetLim ∧ extraGuard pStar ∧ 0 < τ then
    match hfirst : litFirstFitting P base budgetLim pStar rem with
    | none => (pStar, rem, τ)
    | some b =>
      let d := (marginalGain P.influence base b -
        (P.influence (base ∪ pStar) - P.influence base)) / (P.cost b : ℝ)
      if hd : 0 < d then
        let stopVal := stopThreshold P Pa Br pStar
        if hle : τ ≤ d then
          let res := litScanPass P base budgetLim τ pStar rem
          let τ' := τ / (1 + ε)
          if τ' ≤ stopThreshold P Pa Br res.1 then (res.1, res.2, τ')
          else litThresholdLoop P ε hε Pa base Br budgetLim extraGuard res.1 res.2 τ'
        else
          let τ1 := τ / (1 + ε)
          if τ1 ≤ stopVal then (pStar, rem, τ1)
          else
            let target := max d stopVal
            let τ' := dropToThreshold τ1 target ε hε (lt_of_lt_of_le hd (le_max_left _ _))
            if hstop : τ' ≤ stopVal then (pStar, rem, τ')
            else
              let res := litScanPass P base budgetLim τ' pStar rem
              let τ'' := τ' / (1 + ε)
              if τ'' ≤ stopThreshold P Pa Br res.1 then (res.1, res.2, τ'')
              else litThresholdLoop P ε hε Pa base Br budgetLim extraGuard res.1 res.2 τ''
      else (pStar, rem, τ)
  else (pStar, rem, τ)
termination_by rem.length
decreasing_by
  · exact litScanPass_length_lt_of_firstFitting P base budgetLim τ rem pStar b hfirst hle
  · have hle' : τ' ≤ d := by
      have hdt : τ' ≤ target :=
        dropToThreshold_le τ1 target ε hε (lt_of_lt_of_le hd (le_max_left _ _))
      rcases max_choice d stopVal with hmax | hmax
      · exact hdt.trans_eq hmax
      · exact absurd (hdt.trans_eq hmax) hstop
    exact litScanPass_length_lt_of_firstFitting P base budgetLim τ' rem pStar b hfirst hle'

/-- **Literal Algorithm 4 (`Algo:BoundEstimation`, `main.tex:278-329`)**: faithful formalization of
the paper's exact pseudocode, including global `I(Pa ∪ p*) ≤ σ_z` check without zone restriction
(`main.tex:287`), literal marginal difference (`main.tex:290, 310`), inner `break`
(`main.tex:295-296, 315-316`), budget decrement `B ← B - C(Pc)` (`main.tex:305`), and the upper
bound formula at `main.tex:323-324`. -/
noncomputable def boundEstimationLiteral (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (zones : List Zone) (Pa : Finset Slot) (rem : List Slot) :
    BoundEstimate Slot :=
  let τ0 := initThreshold P Pa rem
  let Br := P.budget - P.totalCost Pa
  let phase1 := zones.foldl
    (fun (acc : Finset Slot × List Slot × ℝ) z ↦
      let res := litThresholdLoop P ε hε Pa Pa Br P.budget
        (fun pStar ↦ P.influence (Pa ∪ pStar) ≤ P.demand z) ∅ acc.2.1 acc.2.2
      (acc.1 ∪ (Pa ∪ res.1), res.2.1, res.2.2))
    (∅, rem, τ0)
  let Pc1 := phase1.1
  let rem1 := phase1.2.1.filter fun s ↦ s ∉ Pc1
  let τ1 := phase1.2.2
  let B2 := P.budget - P.totalCost Pc1
  let phase2 := litThresholdLoop P ε hε Pa Pc1 Br B2 (fun _ ↦ True) ∅ rem1 τ1
  let Pc := Pc1 ∪ phase2.1
  let remFinal := phase2.2.1.filter fun s ↦ s ∉ Pc
  let U := paperUpperBoundBy P
    (fun s ↦ marginalGain P.influence Pc s / (P.cost s : ℝ)) Pc remFinal
  ⟨Pc, P.influence Pc, U⟩

/-! ### Algorithm 4 (Charitably Repaired): `boundEstimationCleaned` -/

private noncomputable def cleanScanPass (P : ZonalBillboardProblem Slot Traj Zone)
    (τ : ℝ) (cur : Finset Slot) : List Slot → Finset Slot × List Slot
  | [] => (cur, [])
  | b :: rest =>
    if P.totalCost cur + P.cost b ≤ P.budget ∧
        τ ≤ marginalGain P.influence cur b / (P.cost b : ℝ) then
      cleanScanPass P τ (insert b cur) rest
    else
      let res := cleanScanPass P τ cur rest
      (res.1, b :: res.2)

private theorem cleanScanPass_length_le (P : ZonalBillboardProblem Slot Traj Zone) (τ : ℝ) :
    ∀ (rem : List Slot) (cur : Finset Slot), (cleanScanPass P τ cur rem).2.length ≤ rem.length
  | [], _ => le_rfl
  | b :: rest, cur => by
    classical
    unfold cleanScanPass
    split_ifs
    · exact (cleanScanPass_length_le P τ rest (insert b cur)).trans (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (cleanScanPass_length_le P τ rest cur)

private theorem cleanScanPass_subset (P : ZonalBillboardProblem Slot Traj Zone) (τ : ℝ) :
    ∀ (rem : List Slot) (cur : Finset Slot),
      cur ⊆ (cleanScanPass P τ cur rem).1 ∧
      (cleanScanPass P τ cur rem).1 ⊆ cur ∪ rem.toFinset ∧
      (∀ s ∈ (cleanScanPass P τ cur rem).2, s ∈ rem)
  | [], cur => ⟨Finset.Subset.refl _, Finset.subset_union_left, fun _ h ↦ h⟩
  | b :: rest, cur => by
    classical
    unfold cleanScanPass
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := cleanScanPass_subset P τ rest (insert b cur)
      refine ⟨(Finset.subset_insert b cur).trans h1, h2.trans ?_,
        fun s hs ↦ List.mem_cons_of_mem b (h3 s hs)⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
      rcases hx with (rfl | h) | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · obtain ⟨h1, h2, h3⟩ := cleanScanPass_subset P τ rest cur
      refine ⟨h1, h2.trans ?_, fun s hs ↦ ?_⟩
      · intro x hx
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rcases List.mem_cons.1 hs with rfl | hs'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem b (h3 s hs')

private noncomputable def maxFittingDensity (P : ZonalBillboardProblem Slot Traj Zone)
    (cur : Finset Slot) (rem : List Slot) : ℝ :=
  rem.foldl
    (fun acc b ↦
      if P.totalCost cur + P.cost b ≤ P.budget then
        max acc (marginalGain P.influence cur b / (P.cost b : ℝ))
      else acc)
    0

private theorem maxFittingDensity_exists_ge (P : ZonalBillboardProblem Slot Traj Zone)
    (cur : Finset Slot) :
    ∀ (rem : List Slot) (init : ℝ),
      let m := rem.foldl
        (fun acc b ↦
          if P.totalCost cur + P.cost b ≤ P.budget then
            max acc (marginalGain P.influence cur b / (P.cost b : ℝ))
          else acc) init
      init < m →
        ∃ b ∈ rem, P.totalCost cur + P.cost b ≤ P.budget ∧
          m ≤ marginalGain P.influence cur b / (P.cost b : ℝ)
  | [], _, h => (lt_irrefl _ h).elim
  | a :: as, init, h => by
    simp only [List.foldl_cons] at h ⊢
    split_ifs at h ⊢ with hfit
    · set d := marginalGain P.influence cur a / (P.cost a : ℝ)
      by_cases hlt : max init d <
          as.foldl (fun acc b ↦ if P.totalCost cur + P.cost b ≤ P.budget then
            max acc (marginalGain P.influence cur b / (P.cost b : ℝ)) else acc) (max init d)
      · obtain ⟨b, hb, hbf, hbd⟩ := maxFittingDensity_exists_ge P cur as (max init d) hlt
        exact ⟨b, List.mem_cons_of_mem a hb, hbf, hbd⟩
      · push Not at hlt
        refine ⟨a, List.mem_cons_self .., hfit, hlt.trans ?_⟩
        rcases max_choice init d with hm | hm
        · rw [hm] at h hlt; linarith
        · rw [hm]
    · obtain ⟨b, hb, hbf, hbd⟩ := maxFittingDensity_exists_ge P cur as init h
      exact ⟨b, List.mem_cons_of_mem a hb, hbf, hbd⟩

private theorem cleanScanPass_length_lt_of_exists (P : ZonalBillboardProblem Slot Traj Zone)
    (τ : ℝ) :
    ∀ (rem : List Slot) (cur : Finset Slot),
      (∃ b ∈ rem, P.totalCost cur + P.cost b ≤ P.budget ∧
        τ ≤ marginalGain P.influence cur b / (P.cost b : ℝ)) →
      (cleanScanPass P τ cur rem).2.length < rem.length
  | [], _, ⟨_, h, _⟩ => by simp at h
  | a :: as, cur, ⟨b, hb, hfit, hd⟩ => by
    classical
    unfold cleanScanPass
    split_ifs with hcond
    · exact Nat.lt_succ_of_le (cleanScanPass_length_le P τ as (insert a cur))
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd ⟨hfit, hd⟩ hcond
      · simp only [List.length_cons]
        exact Nat.succ_lt_succ
          (cleanScanPass_length_lt_of_exists P τ as cur ⟨b, hb', hfit, hd⟩)

private noncomputable def cleanThresholdLoop (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (Pa : Finset Slot) (Br : ℕ)
    (continueCond : Finset Slot → Prop)
    (cur : Finset Slot) (rem : List Slot) (τ : ℝ) :
    Finset Slot × List Slot × ℝ := by
  classical
  exact if continueCond cur ∧ 0 < τ then
    let maxD := maxFittingDensity P cur rem
    if hmaxD : 0 < maxD then
      let stopVal := stopThreshold P Pa Br cur
      if hle : τ ≤ maxD then
        let res := cleanScanPass P τ cur rem
        let τ' := τ / (1 + ε)
        if τ' ≤ stopThreshold P Pa Br res.1 then (res.1, res.2, τ')
        else cleanThresholdLoop P ε hε Pa Br continueCond res.1 res.2 τ'
      else
        let τ1 := τ / (1 + ε)
        if τ1 ≤ stopVal then (cur, rem, τ1)
        else
          let target := max maxD stopVal
          let τ' := dropToThreshold τ1 target ε hε (lt_of_lt_of_le hmaxD (le_max_left _ _))
          if hstop : τ' ≤ stopVal then (cur, rem, τ')
          else
            let res := cleanScanPass P τ' cur rem
            let τ'' := τ' / (1 + ε)
            if τ'' ≤ stopThreshold P Pa Br res.1 then (res.1, res.2, τ'')
            else cleanThresholdLoop P ε hε Pa Br continueCond res.1 res.2 τ''
    else (cur, rem, τ)
  else (cur, rem, τ)
termination_by rem.length
decreasing_by
  · obtain ⟨b, hb, hbf, hbd⟩ := maxFittingDensity_exists_ge P cur rem 0 hmaxD
    exact cleanScanPass_length_lt_of_exists P τ rem cur ⟨b, hb, hbf, hle.trans hbd⟩
  · have hle' : τ' ≤ maxD := by
      have hdt : τ' ≤ target :=
        dropToThreshold_le τ1 target ε hε (lt_of_lt_of_le hmaxD (le_max_left _ _))
      rcases max_choice maxD stopVal with hm | hm
      · exact hdt.trans_eq hm
      · exact absurd (hdt.trans_eq hm) hstop
    obtain ⟨b, hb, hbf, hbd⟩ := maxFittingDensity_exists_ge P cur rem 0 hmaxD
    exact cleanScanPass_length_lt_of_exists P τ' rem cur ⟨b, hb, hbf, hle'.trans hbd⟩

private theorem cleanThresholdLoop_subset (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (Pa : Finset Slot) (Br : ℕ)
    (continueCond : Finset Slot → Prop) :
    ∀ (rem : List Slot) (cur : Finset Slot) (τ : ℝ),
      cur ⊆ (cleanThresholdLoop P ε hε Pa Br continueCond cur rem τ).1 ∧
      (cleanThresholdLoop P ε hε Pa Br continueCond cur rem τ).1 ⊆ cur ∪ rem.toFinset := by
  intro rem
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind n ih =>
    intro cur τ
    classical
    rw [cleanThresholdLoop]
    dsimp only
    split_ifs with hcond hmaxD hle hstop1 hstop0 hstop2 hstop3
    · have hsc := cleanScanPass_subset P τ rem cur
      exact ⟨hsc.1, hsc.2.1⟩
    · have hsc := cleanScanPass_subset P τ rem cur
      obtain ⟨b, hb, hbf, hbd⟩ := maxFittingDensity_exists_ge P cur rem 0 hmaxD
      have hlt : (cleanScanPass P τ cur rem).2.length < n :=
        hn ▸ cleanScanPass_length_lt_of_exists P τ rem cur ⟨b, hb, hbf, hle.trans hbd⟩
      have hrec := ih _ hlt (cleanScanPass P τ cur rem).2 rfl (cleanScanPass P τ cur rem).1
        (τ / (1 + ε))
      refine ⟨hsc.1.trans hrec.1, hrec.2.trans ?_⟩
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
      rcases hx with hx | hx
      · simpa [Finset.mem_union, List.mem_toFinset] using hsc.2.1 hx
      · exact Or.inr (hsc.2.2 x hx)
    · exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
    · exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
    · set τ1 := τ / (1 + ε)
      set target := max (maxFittingDensity P cur rem) (stopThreshold P Pa Br cur)
      set τ' := dropToThreshold τ1 target ε hε (lt_of_lt_of_le hmaxD (le_max_left _ _))
      have hsc := cleanScanPass_subset P τ' rem cur
      exact ⟨hsc.1, hsc.2.1⟩
    · set τ1 := τ / (1 + ε)
      set target := max (maxFittingDensity P cur rem) (stopThreshold P Pa Br cur)
      set τ' := dropToThreshold τ1 target ε hε (lt_of_lt_of_le hmaxD (le_max_left _ _))
      have hle' : τ' ≤ maxFittingDensity P cur rem := by
        have hdt : τ' ≤ target :=
          dropToThreshold_le τ1 target ε hε (lt_of_lt_of_le hmaxD (le_max_left _ _))
        rcases max_choice (maxFittingDensity P cur rem) (stopThreshold P Pa Br cur) with hm | hm
        · exact hdt.trans_eq hm
        · exact absurd (hdt.trans_eq hm) hstop2
      have hsc := cleanScanPass_subset P τ' rem cur
      obtain ⟨b, hb, hbf, hbd⟩ := maxFittingDensity_exists_ge P cur rem 0 hmaxD
      have hlt : (cleanScanPass P τ' cur rem).2.length < n :=
        hn ▸ cleanScanPass_length_lt_of_exists P τ' rem cur ⟨b, hb, hbf, hle'.trans hbd⟩
      have hrec := ih _ hlt (cleanScanPass P τ' cur rem).2 rfl (cleanScanPass P τ' cur rem).1
        (τ' / (1 + ε))
      refine ⟨hsc.1.trans hrec.1, hrec.2.trans ?_⟩
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
      rcases hx with hx | hx
      · simpa [Finset.mem_union, List.mem_toFinset] using hsc.2.1 hx
      · exact Or.inr (hsc.2.2 x hx)
    · exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
    · exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩

/-- **Charitably Repaired Algorithm 4 (`Algo:BoundEstimation`, `main.tex:278-329`)**:
fixes every pseudocode defect of Algorithm 4 (zone-restricted Phase 1 checking
`zonalInfluence z < demand z`, true marginal gain `I(S ∪ {b}) - I(S)`, scanning all remaining
slots at threshold `τ`, no double-subtraction of `B` at line 305) while preserving the exact
threshold-descent schedule (`τ ← τ / (1 + ε)` down to `(I(p* | Pa) / B^r) · e⁻¹ / (1 - e⁻¹)`)
and the paper's defining upper-bound formula `U^a` (`main.tex:323-324`). -/
noncomputable def boundEstimationCleaned [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (zones : List Zone) (Pa : Finset Slot) (rem : List Slot) :
    BoundEstimate Slot :=
  let τ0 := initThreshold P Pa rem
  let Br := P.budget - P.totalCost Pa
  let phase1 := zones.foldl
    (fun (acc : Finset Slot × ℝ) z ↦
      let zRem := rem.filter fun s ↦ P.zone s = z ∧ s ∉ acc.1
      let res := cleanThresholdLoop P ε hε Pa Br
        (fun cur ↦ P.zonalInfluence z cur < P.demand z) acc.1 zRem acc.2
      (res.1, res.2.2))
    (Pa, τ0)
  let Pc1 := phase1.1
  let τ1 := phase1.2
  let rem2 := rem.filter fun s ↦ s ∉ Pc1
  let phase2 := cleanThresholdLoop P ε hε Pa Br (fun _ ↦ True) Pc1 rem2 τ1
  let Pc := phase2.1
  let remFinal := rem.filter fun s ↦ s ∉ Pc
  let U := paperUpperBoundBy P
    (fun s ↦ marginalGain P.influence Pc s / (P.cost s : ℝ)) Pc remFinal
  ⟨Pc, P.influence Pc, U⟩

theorem boundEstimationCleaned_lowerSet_subset [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (zones : List Zone) (Pa : Finset Slot) (rem : List Slot) :
    (boundEstimationCleaned P ε hε zones Pa rem).lowerSet ⊆ Pa ∪ rem.toFinset := by
  unfold boundEstimationCleaned
  dsimp only
  have hphase1 : ∀ (zs : List Zone) (init : Finset Slot × ℝ),
      init.1 ⊆ Pa ∪ rem.toFinset →
      (zs.foldl
        (fun (acc : Finset Slot × ℝ) z ↦
          let zRem := rem.filter fun s ↦ P.zone s = z ∧ s ∉ acc.1
          let res := cleanThresholdLoop P ε hε Pa (P.budget - P.totalCost Pa)
            (fun cur ↦ P.zonalInfluence z cur < P.demand z) acc.1 zRem acc.2
          (res.1, res.2.2))
        init).1 ⊆ Pa ∪ rem.toFinset := by
    intro zs
    induction zs with
    | nil => intro init h; exact h
    | cons z zs ih =>
      intro init hinit
      simp only [List.foldl_cons]
      apply ih
      have hsub := (cleanThresholdLoop_subset P ε hε Pa (P.budget - P.totalCost Pa)
        (fun cur ↦ P.zonalInfluence z cur < P.demand z)
        (rem.filter fun s ↦ P.zone s = z ∧ s ∉ init.1) init.1 init.2).2
      refine hsub.trans ?_
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter] at hx ⊢
      rcases hx with hx | ⟨hx, -⟩
      · simpa [Finset.mem_union, List.mem_toFinset] using hinit hx
      · exact Or.inr hx
  set phase1 := zones.foldl
    (fun (acc : Finset Slot × ℝ) z ↦
      let zRem := rem.filter fun s ↦ P.zone s = z ∧ s ∉ acc.1
      let res := cleanThresholdLoop P ε hε Pa (P.budget - P.totalCost Pa)
        (fun cur ↦ P.zonalInfluence z cur < P.demand z) acc.1 zRem acc.2
      (res.1, res.2.2))
    (Pa, initThreshold P Pa rem)
  have h1 : phase1.1 ⊆ Pa ∪ rem.toFinset :=
    hphase1 zones (Pa, initThreshold P Pa rem) Finset.subset_union_left
  have h2 := (cleanThresholdLoop_subset P ε hε Pa (P.budget - P.totalCost Pa) (fun _ ↦ True)
    (rem.filter fun s ↦ decide (s ∉ phase1.1)) phase1.1 phase1.2).2
  refine h2.trans ?_
  intro x hx
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter] at hx ⊢
  rcases hx with hx | ⟨hx, -⟩
  · simpa [Finset.mem_union, List.mem_toFinset] using h1 hx
  · exact Or.inr hx

/-! ### Public Evaluation Lemmas for `boundEstimationLiteral` and `boundEstimationCleaned` -/

/-- Exact evaluation lemma for `boundEstimationLiteral` on a two-zone list `[z0, z1]` when a single
slot `s` in `rem = [s]` fits the budget and achieves positive density on `Pa = ∅` with
`0 ≤ demand z0`. -/
theorem boundEstimationLiteral_empty_singleton (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (z0 z1 : Zone) (s : Slot)
    (hfit : P.cost s ≤ P.budget) (hd0 : 0 ≤ P.demand z0) (hpos : 0 < P.influence {s}) :
    boundEstimationLiteral P ε hε [z0, z1] ∅ [s] =
      ⟨{s}, P.influence {s}, P.influence {s}⟩ := by
  classical
  unfold boundEstimationLiteral
  have hτ0 : initThreshold P ∅ [s] = P.influence {s} / (P.cost s : ℝ) := by
    unfold initThreshold
    simp only [List.foldl_cons, List.foldl_nil, marginalGain,
      show insert s (∅ : Finset Slot) = {s} from rfl, P.influence_empty, sub_zero]
    exact max_eq_right (div_nonneg (le_of_lt hpos) (by positivity))
  have hτ0_pos : 0 < P.influence {s} / (P.cost s : ℝ) :=
    div_pos hpos (by exact_mod_cast P.cost_pos s)
  have hstep1 : litThresholdLoop P ε hε ∅ ∅ (P.budget - P.totalCost ∅) P.budget
      (fun pStar ↦ P.influence (∅ ∪ pStar) ≤ P.demand z0) ∅ [s] (initThreshold P ∅ [s]) =
      ({s}, [], initThreshold P ∅ [s] / (1 + ε)) := by
    rw [litThresholdLoop]
    have hguard : P.totalCost ∅ + P.totalCost ∅ ≤ P.budget ∧
        P.influence (∅ ∪ ∅) ≤ P.demand z0 ∧ 0 < initThreshold P ∅ [s] := by
      simp only [P.totalCost_empty, Nat.zero_add, Nat.zero_le, true_and, Finset.empty_union,
        P.influence_empty, hd0, hτ0, hτ0_pos]
    rw [ite_eq_left hguard]
    have hfirst : litFirstFitting P ∅ P.budget ∅ [s] = some s := by
      simp [litFirstFitting, P.totalCost_empty, hfit]
    have hd_eq : (marginalGain P.influence ∅ s -
        (P.influence (∅ ∪ ∅) - P.influence ∅)) / (P.cost s : ℝ) =
        P.influence {s} / (P.cost s : ℝ) := by
      simp only [marginalGain, show insert s (∅ : Finset Slot) = {s} from rfl,
        Finset.empty_union, P.influence_empty, sub_zero]
    have hscan : litScanPass P ∅ P.budget (initThreshold P ∅ [s]) ∅ [s] = ({s}, []) := by
      unfold litScanPass
      simp only [Finset.union_empty, P.totalCost_empty, zero_add, ite_eq_left hfit,
        P.influence_empty, sub_self, sub_zero, marginalGain,
        show insert s (∅ : Finset Slot) = {s} from rfl, hτ0, le_rfl, ↓reduceIte]
      rfl
    have hnil_loop : ∀ τ : ℝ, litThresholdLoop P ε hε ∅ ∅ (P.budget - P.totalCost ∅) P.budget
        (fun pStar ↦ P.influence (∅ ∪ pStar) ≤ P.demand z0) {s} [] τ = ({s}, [], τ) := by
      intro τ
      rw [litThresholdLoop]
      split_ifs <;> rfl
    split
    · next hnone => rw [hfirst] at hnone; cases hnone
    · next b hsome =>
      rw [hfirst] at hsome
      cases hsome
      dsimp only
      have hd_pos : 0 < (marginalGain P.influence ∅ s -
          (P.influence (∅ ∪ ∅) - P.influence ∅)) / (P.cost s : ℝ) := hd_eq.symm ▸ hτ0_pos
      have hd_ge : initThreshold P ∅ [s] ≤ (marginalGain P.influence ∅ s -
          (P.influence (∅ ∪ ∅) - P.influence ∅)) / (P.cost s : ℝ) := by
        rw [hτ0, hd_eq]
      rw [dite_eq_left hd_pos, dite_eq_left hd_ge]
      rw [hscan]
      split_ifs
      · rfl
      · exact hnil_loop _
  have hnil1 : ∀ (z : Zone) (τ : ℝ), litThresholdLoop P ε hε ∅ ∅ (P.budget - P.totalCost ∅) P.budget
      (fun pStar ↦ P.influence (∅ ∪ pStar) ≤ P.demand z) ∅ [] τ = (∅, [], τ) := by
    intro z τ
    rw [litThresholdLoop]
    split_ifs <;> rfl
  have hnil2 : ∀ (B2 : ℕ) (τ : ℝ), litThresholdLoop P ε hε ∅ {s} (P.budget - P.totalCost ∅) B2
      (fun _ ↦ True) ∅ [] τ = (∅, [], τ) := by
    intro B2 τ
    rw [litThresholdLoop]
    split_ifs <;> rfl
  dsimp only
  rw [List.foldl_cons, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hstep1]
  dsimp only
  rw [hnil1]
  simp only [Finset.empty_union, Finset.union_empty, List.filter_nil]
  rw [hnil2]
  simp only [Finset.union_empty, List.filter_nil]
  rfl

/-- Evaluation lemma for `boundEstimationLiteral` when no remaining slot fits the budget. -/
theorem boundEstimationLiteral_of_no_fit (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (zones : List Zone) (hz : zones ≠ []) (Pa : Finset Slot)
    (rem : List Slot) (hnofit : ∀ b ∈ rem, ¬ P.totalCost Pa + P.cost b ≤ P.budget) :
    (boundEstimationLiteral P ε hε zones Pa rem).lowerSet = Pa ∧
    (boundEstimationLiteral P ε hε zones Pa rem).lowerBound = P.influence Pa := by
  classical
  have hfirst_none : ∀ (budgetLim : ℕ), budgetLim ≤ P.budget →
      ∀ r : List Slot, (∀ b ∈ r, ¬ P.totalCost Pa + P.cost b ≤ P.budget) →
      litFirstFitting P Pa budgetLim ∅ r = none := by
    intro budgetLim hle r hr
    induction r with
    | nil => rfl
    | cons a as ih =>
      unfold litFirstFitting
      have hna : ¬ P.totalCost (Pa ∪ ∅) + P.cost a ≤ budgetLim := by
        have := hr a (List.mem_cons_self ..)
        rw [Finset.union_empty]
        omega
      rw [ite_eq_right hna]
      exact ih fun b hb ↦ hr b (List.mem_cons_of_mem a hb)
  have hloop_none : ∀ (Br budgetLim : ℕ) (g : Finset Slot → Prop) (r : List Slot) (τ : ℝ),
      budgetLim ≤ P.budget → (∀ b ∈ r, ¬ P.totalCost Pa + P.cost b ≤ P.budget) →
      litThresholdLoop P ε hε Pa Pa Br budgetLim g ∅ r τ = (∅, r, τ) := by
    intro Br budgetLim g r τ hle hr
    rw [litThresholdLoop]
    split_ifs
    · rw [hfirst_none budgetLim hle r hr]
    · rfl
  have hfold : ∀ (zs : List Zone) (acc : Finset Slot × List Slot × ℝ),
      (∀ b ∈ acc.2.1, ¬ P.totalCost Pa + P.cost b ≤ P.budget) →
      (zs.foldl
        (fun (a : Finset Slot × List Slot × ℝ) z ↦
          let res := litThresholdLoop P ε hε Pa Pa (P.budget - P.totalCost Pa) P.budget
            (fun pStar ↦ P.influence (Pa ∪ pStar) ≤ P.demand z) ∅ a.2.1 a.2.2
          (a.1 ∪ (Pa ∪ res.1), res.2.1, res.2.2))
        acc) = (if zs.isEmpty then acc.1 else acc.1 ∪ Pa, acc.2.1, acc.2.2) := by
    intro zs
    induction zs with
    | nil => intro acc _; rfl
    | cons z zs ih =>
      intro acc hacc
      rw [List.foldl_cons]
      have h1 : litThresholdLoop P ε hε Pa Pa (P.budget - P.totalCost Pa) P.budget
          (fun pStar ↦ P.influence (Pa ∪ pStar) ≤ P.demand z) ∅ acc.2.1 acc.2.2 =
          (∅, acc.2.1, acc.2.2) := hloop_none _ _ _ _ _ le_rfl hacc
      dsimp only
      rw [h1, Finset.union_empty]
      have hrec := ih (acc.1 ∪ Pa, acc.2.1, acc.2.2) hacc
      dsimp only at hrec ⊢
      rw [hrec]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rfl
      · simp
  unfold boundEstimationLiteral
  dsimp only
  rw [hfold zones (∅, rem, initThreshold P Pa rem) hnofit]
  have hne_empty : zones.isEmpty = false := List.isEmpty_eq_false_iff.2 hz
  simp only [hne_empty, Bool.false_eq_true, ↓reduceIte, Finset.empty_union]
  have hfilt : ∀ b ∈ rem.filter (fun s ↦ s ∉ Pa), ¬ P.totalCost Pa + P.cost b ≤ P.budget :=
    fun b hb ↦ hnofit b (List.mem_filter.1 hb).1
  rw [hloop_none _ _ _ _ _ (Nat.sub_le _ _) hfilt]
  simp

/-- When `boundEstimationLiteral` exhausts the budget, its upper bound equals `I(lowerSet)`. -/
theorem boundEstimationLiteral_upperBound_of_budget_full
    (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (zones : List Zone) (Pa : Finset Slot) (rem : List Slot)
    (hfull : P.budget ≤ P.totalCost (boundEstimationLiteral P ε hε zones Pa rem).lowerSet) :
    (boundEstimationLiteral P ε hε zones Pa rem).upperBound =
      P.influence (boundEstimationLiteral P ε hε zones Pa rem).lowerSet :=
  paperUpperBoundBy_eq_of_budget_full P _ _ hfull

/-- Exact evaluation lemma for `boundEstimationLiteral` on `rem = []`. -/
theorem boundEstimationLiteral_nil (P : ZonalBillboardProblem Slot Traj Zone)
    (ε : ℝ) (hε : 0 < ε) (zones : List Zone) (hz : zones ≠ []) (Pa : Finset Slot) :
    boundEstimationLiteral P ε hε zones Pa [] =
      ⟨Pa, P.influence Pa, P.influence Pa⟩ := by
  have h := boundEstimationLiteral_of_no_fit P ε hε zones hz Pa [] (fun _ h ↦ by simp at h)
  have hU : (boundEstimationLiteral P ε hε zones Pa []).upperBound = P.influence Pa := by
    have hfold : ∀ (zs : List Zone) (acc : Finset Slot × List Slot × ℝ), acc.2.1 = [] →
        (zs.foldl
          (fun (a : Finset Slot × List Slot × ℝ) z ↦
            let res := litThresholdLoop P ε hε Pa Pa (P.budget - P.totalCost Pa) P.budget
              (fun pStar ↦ P.influence (Pa ∪ pStar) ≤ P.demand z) ∅ a.2.1 a.2.2
            (a.1 ∪ (Pa ∪ res.1), res.2.1, res.2.2))
          acc).2.1 = [] := by
      intro zs
      induction zs with
      | nil => intro acc h0; exact h0
      | cons z zs ih =>
        intro acc h0
        simp only [List.foldl_cons]
        apply ih
        rw [h0, litThresholdLoop]
        split_ifs <;> rfl
    have hnil2 : ∀ (Pc1 : Finset Slot) (Br B2 : ℕ) (τ : ℝ),
        litThresholdLoop P ε hε Pa Pc1 Br B2 (fun _ ↦ True) ∅ [] τ = (∅, [], τ) := by
      intro Pc1 Br B2 τ
      rw [litThresholdLoop]
      split_ifs <;> rfl
    unfold boundEstimationLiteral at h ⊢
    dsimp only at h ⊢
    have h1 := hfold zones (∅, [], initThreshold P Pa []) rfl
    rw [h1, List.filter_nil, hnil2, List.filter_nil]
    simp only [paperUpperBoundBy]
    have hset : (zones.foldl
        (fun (acc : Finset Slot × List Slot × ℝ) z ↦
          let res := litThresholdLoop P ε hε Pa Pa (P.budget - P.totalCost Pa) P.budget
            (fun pStar ↦ P.influence (Pa ∪ pStar) ≤ P.demand z) ∅ acc.2.1 acc.2.2
          (acc.1 ∪ (Pa ∪ res.1), res.2.1, res.2.2))
        (∅, [], initThreshold P Pa [])).1 ∪ ∅ = Pa := by
      simpa [h1, hnil2] using h.1
    rw [hset]
  exact BoundEstimate.ext h.1 h.2 hU

/-- Exact two-step evaluation lemma for `boundEstimationCleaned` on a two-zone instance where
`zones = [z0, z1]`, `z1` has zero demand, `rem` has exactly two zone-0 slots `[a, d]` plus
residual zone-1 slots, and `d` has strictly higher initial density than `a` so that threshold
descent picks `d` first and `a` second, exhausting the budget `B`. -/
theorem boundEstimationCleaned_twoStep_budgetFull [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 - Real.exp (-1))
    (z0 z1 : Zone)
    (Pa : Finset Slot) (a d : Slot) (rem : List Slot)
    (hrem_z0 : (rem.filter fun s ↦ P.zone s = z0 ∧ s ∉ Pa) = [a, d])
    (hdem1 : P.demand z1 ≤ 0)
    (hdem0_0 : P.zonalInfluence z0 Pa < P.demand z0)
    (hdem0_1 : P.zonalInfluence z0 (insert d Pa) < P.demand z0)
    (hdem0_2 : P.demand z0 ≤ P.zonalInfluence z0 (insert a (insert d Pa)))
    (hfit_a0 : P.totalCost Pa + P.cost a ≤ P.budget)
    (hfit_d0 : P.totalCost Pa + P.cost d ≤ P.budget)
    (hfit_a1 : P.totalCost (insert d Pa) + P.cost a ≤ P.budget)
    (hfull : P.budget ≤ P.totalCost (insert a (insert d Pa)))
    (hτ0_ge : marginalGain P.influence Pa d / (P.cost d : ℝ) ≤ initThreshold P Pa rem)
    (hd_gt : marginalGain P.influence Pa a / (P.cost a : ℝ) <
      (marginalGain P.influence Pa d / (P.cost d : ℝ)) / (1 + ε))
    (ha0_pos : 0 < marginalGain P.influence Pa a / (P.cost a : ℝ))
    (ha1_pos : 0 < marginalGain P.influence (insert d Pa) a / (P.cost a : ℝ))
    (hstop1 : stopThreshold P Pa (P.budget - P.totalCost Pa) (insert d Pa) <
      (marginalGain P.influence (insert d Pa) a / (P.cost a : ℝ)) / (1 + ε))
    (hstop1_le : stopThreshold P Pa (P.budget - P.totalCost Pa) (insert d Pa) <
      ((marginalGain P.influence Pa d / (P.cost d : ℝ)) / (1 + ε)) / (1 + ε)) :
    boundEstimationCleaned P ε hε0 [z0, z1] Pa rem =
      ⟨insert a (insert d Pa),
       P.influence (insert a (insert d Pa)),
       P.influence (insert a (insert d Pa))⟩ := by
  classical
  set Br := P.budget - P.totalCost Pa
  set da0 := marginalGain P.influence Pa a / (P.cost a : ℝ)
  set dd0 := marginalGain P.influence Pa d / (P.cost d : ℝ)
  set da1 := marginalGain P.influence (insert d Pa) a / (P.cost a : ℝ)
  have h1e : 0 < 1 + ε := by linarith
  have hdd0_pos : 0 < dd0 := by
    have h := (lt_div_iff₀ h1e).1 hd_gt
    nlinarith
  have hda0_lt_dd0 : da0 < dd0 := by
    have h := (lt_div_iff₀ h1e).1 hd_gt
    nlinarith
  have hmaxD0 : maxFittingDensity P Pa [a, d] = dd0 := by
    unfold maxFittingDensity
    simp only [List.foldl_cons, List.foldl_nil, ite_eq_left hfit_a0, ite_eq_left hfit_d0]
    rw [max_eq_right (le_of_lt ha0_pos), max_eq_right (le_of_lt hda0_lt_dd0)]
  have hstop0 : stopThreshold P Pa Br Pa = 0 := by
    unfold stopThreshold
    split_ifs <;> simp
  have hmaxD1 : maxFittingDensity P (insert d Pa) [a] = da1 := by
    unfold maxFittingDensity
    simp only [List.foldl_cons, List.foldl_nil, ite_eq_left hfit_a1]
    exact max_eq_right (le_of_lt ha1_pos)
  have hstep2 : ∀ τ : ℝ,
      stopThreshold P Pa Br (insert d Pa) < τ →
      ∃ τend : ℝ, cleanThresholdLoop P ε hε0 Pa Br
        (fun cur ↦ P.zonalInfluence z0 cur < P.demand z0) (insert d Pa) [a] τ =
        (insert a (insert d Pa), [], τend) := by
    intro τ hτ_gt_stop
    have hstop1_nonneg : 0 ≤ stopThreshold P Pa Br (insert d Pa) := by
      unfold stopThreshold
      split_ifs
      · exact le_rfl
      · apply mul_nonneg
        · apply div_nonneg
          · exact sub_nonneg.2 (P.influence_monotone Finset.subset_union_left)
          · positivity
        · apply div_nonneg (le_of_lt (Real.exp_pos (-1)))
          linarith
    have hτ_pos : 0 < τ := lt_of_le_of_lt hstop1_nonneg hτ_gt_stop
    have hscan1 : ∀ t : ℝ, t ≤ da1 → cleanScanPass P t (insert d Pa) [a] =
        (insert a (insert d Pa), []) := by
      intro t ht
      unfold cleanScanPass
      rw [ite_eq_left ⟨hfit_a1, ht⟩]
      rfl
    have hnil_end : ∀ t : ℝ, cleanThresholdLoop P ε hε0 Pa Br
        (fun cur ↦ P.zonalInfluence z0 cur < P.demand z0) (insert a (insert d Pa)) [] t =
        (insert a (insert d Pa), [], t) := by
      intro t
      rw [cleanThresholdLoop, ite_eq_right (by intro h; exact not_lt_of_ge hdem0_2 h.1)]
    rw [cleanThresholdLoop, ite_eq_left ⟨hdem0_1, hτ_pos⟩]
    dsimp only
    have hmaxD1_pos : 0 < maxFittingDensity P (insert d Pa) [a] := hmaxD1.symm ▸ ha1_pos
    rw [dite_eq_left hmaxD1_pos]
    by_cases hle1 : τ ≤ maxFittingDensity P (insert d Pa) [a]
    · rw [dite_eq_left hle1]
      rw [hscan1 τ (hle1.trans_eq hmaxD1)]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, hnil_end _⟩
    · rw [dite_eq_right hle1]
      have hda1_lt_τ : da1 < τ := hmaxD1 ▸ lt_of_not_ge hle1
      have hτ1_gt : stopThreshold P Pa Br (insert d Pa) < τ / (1 + ε) :=
        hstop1.trans (div_lt_div_of_pos_right hda1_lt_τ h1e)
      rw [ite_eq_right (not_le_of_gt hτ1_gt)]
      set target1 := max (maxFittingDensity P (insert d Pa) [a])
        (stopThreshold P Pa Br (insert d Pa))
      have htarget1_eq : target1 = da1 := by
        dsimp only [target1]
        rw [hmaxD1]
        have hst_lt : stopThreshold P Pa Br (insert d Pa) < da1 := by
          have : da1 / (1 + ε) < da1 := (div_lt_iff₀ h1e).2 (by nlinarith)
          linarith
        exact max_eq_left (le_of_lt hst_lt)
      set τ' := dropToThreshold (τ / (1 + ε)) target1 ε hε0
        (lt_of_lt_of_le hmaxD1_pos (le_max_left _ _))
      have hτ'_gt : stopThreshold P Pa Br (insert d Pa) < τ' := by
        by_cases h1le : τ / (1 + ε) ≤ target1
        · rw [show τ' = τ / (1 + ε) from dropToThreshold_eq_self hε0 _ h1le]
          exact hτ1_gt
        · have hgt : target1 / (1 + ε) < τ' :=
            dropToThreshold_gt hε0 (lt_of_lt_of_le hmaxD1_pos (le_max_left _ _))
              (lt_of_not_ge h1le)
          have heq : da1 / (1 + ε) = target1 / (1 + ε) := congrArg (· / (1 + ε)) htarget1_eq.symm
          exact hstop1.trans (heq.trans_lt hgt)
      have hτ'_le : τ' ≤ da1 :=
        (dropToThreshold_le (τ / (1 + ε)) target1 ε hε0
          (lt_of_lt_of_le hmaxD1_pos (le_max_left _ _))).trans_eq htarget1_eq
      rw [dite_eq_right (not_le_of_gt hτ'_gt)]
      rw [hscan1 τ' hτ'_le]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, hnil_end _⟩
  have hstep1 : ∃ τend : ℝ,
      cleanThresholdLoop P ε hε0 Pa Br (fun cur ↦ P.zonalInfluence z0 cur < P.demand z0)
        Pa [a, d] (initThreshold P Pa rem) = (insert a (insert d Pa), [], τend) := by
    have hτ0_pos : 0 < initThreshold P Pa rem := lt_of_lt_of_le hdd0_pos hτ0_ge
    have hscan0 : ∀ t : ℝ, da0 < t → t ≤ dd0 →
        cleanScanPass P t Pa [a, d] = (insert d Pa, [a]) := by
      intro t hgt hle
      unfold cleanScanPass
      rw [ite_eq_right (by intro h; linarith [h.2])]
      unfold cleanScanPass
      rw [ite_eq_left ⟨hfit_d0, hle⟩]
      rfl
    rw [cleanThresholdLoop, ite_eq_left ⟨hdem0_0, hτ0_pos⟩]
    dsimp only
    have hmaxD0_pos : 0 < maxFittingDensity P Pa [a, d] := hmaxD0.symm ▸ hdd0_pos
    rw [dite_eq_left hmaxD0_pos]
    by_cases hle0 : initThreshold P Pa rem ≤ maxFittingDensity P Pa [a, d]
    · rw [dite_eq_left hle0]
      have hle0' : initThreshold P Pa rem ≤ dd0 := hle0.trans_eq hmaxD0
      have hτ0_eq : initThreshold P Pa rem = dd0 := le_antisymm hle0' hτ0_ge
      rw [hscan0 _ (hτ0_eq ▸ hda0_lt_dd0) hle0']
      have hτ1_gt : stopThreshold P Pa Br (insert d Pa) < initThreshold P Pa rem / (1 + ε) := by
        rw [hτ0_eq]
        have h1 : dd0 / (1 + ε) / (1 + ε) < dd0 / (1 + ε) :=
          (div_lt_iff₀ h1e).2 (by nlinarith [div_pos hdd0_pos h1e])
        linarith
      rw [ite_eq_right (not_le_of_gt hτ1_gt)]
      exact hstep2 _ hτ1_gt
    · rw [dite_eq_right hle0]
      have hτ0_gt : dd0 < initThreshold P Pa rem := hmaxD0 ▸ lt_of_not_ge hle0
      have hτ1_gt_stop : stopThreshold P Pa Br Pa < initThreshold P Pa rem / (1 + ε) := by
        rw [hstop0]; exact div_pos hτ0_pos h1e
      rw [ite_eq_right (not_le_of_gt hτ1_gt_stop)]
      set target0 := max (maxFittingDensity P Pa [a, d]) (stopThreshold P Pa Br Pa)
      have htarget0_eq : target0 = dd0 := by
        dsimp only [target0]; rw [hmaxD0, hstop0]; exact max_eq_left (le_of_lt hdd0_pos)
      set τ' := dropToThreshold (initThreshold P Pa rem / (1 + ε)) target0 ε hε0
        (lt_of_lt_of_le hmaxD0_pos (le_max_left _ _))
      have hτ'_gt_dd : dd0 / (1 + ε) < τ' := by
        by_cases h1le : initThreshold P Pa rem / (1 + ε) ≤ target0
        · rw [show τ' = initThreshold P Pa rem / (1 + ε) from dropToThreshold_eq_self hε0 _ h1le]
          exact div_lt_div_of_pos_right hτ0_gt h1e
        · have hgt : target0 / (1 + ε) < τ' :=
            dropToThreshold_gt hε0 (lt_of_lt_of_le hmaxD0_pos (le_max_left _ _))
              (lt_of_not_ge h1le)
          have heq : dd0 / (1 + ε) = target0 / (1 + ε) := congrArg (· / (1 + ε)) htarget0_eq.symm
          exact heq.trans_lt hgt
      have hτ'_gt_stop : stopThreshold P Pa Br Pa < τ' := by
        rw [hstop0]; exact (div_pos hdd0_pos h1e).trans hτ'_gt_dd
      have hτ'_le : τ' ≤ dd0 :=
        (dropToThreshold_le (initThreshold P Pa rem / (1 + ε)) target0 ε hε0
          (lt_of_lt_of_le hmaxD0_pos (le_max_left _ _))).trans_eq htarget0_eq
      rw [dite_eq_right (not_le_of_gt hτ'_gt_stop)]
      rw [hscan0 τ' (hd_gt.trans hτ'_gt_dd) hτ'_le]
      have hτ''_gt : stopThreshold P Pa Br (insert d Pa) < τ' / (1 + ε) :=
        hstop1_le.trans (div_lt_div_of_pos_right hτ'_gt_dd h1e)
      rw [ite_eq_right (not_le_of_gt hτ''_gt)]
      exact hstep2 _ hτ''_gt
  obtain ⟨τend, hstep1_eq⟩ := hstep1
  have hphase2_nofit : ∀ (r : List Slot) (t : ℝ),
      cleanThresholdLoop P ε hε0 Pa Br (fun _ ↦ True) (insert a (insert d Pa)) r t =
        (insert a (insert d Pa), r, t) := by
    intro r t
    have hmax0 : maxFittingDensity P (insert a (insert d Pa)) r = 0 := by
      have haux : ∀ (l : List Slot),
          l.foldl (fun acc b ↦
            if P.totalCost (insert a (insert d Pa)) + P.cost b ≤ P.budget then
              max acc (marginalGain P.influence (insert a (insert d Pa)) b / (P.cost b : ℝ))
            else acc) 0 = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hnx : ¬ P.totalCost (insert a (insert d Pa)) + P.cost x ≤ P.budget := by
            have := P.cost_pos x; omega
          simp [List.foldl_cons, ite_eq_right hnx, ih]
      exact haux r
    rw [cleanThresholdLoop]
    by_cases h1 : True ∧ 0 < t
    · rw [ite_eq_left h1]
      dsimp only
      rw [dite_eq_right (by rw [hmax0]; exact lt_irrefl 0)]
    · rw [ite_eq_right h1]
  have hz1_noop : ∀ (r : List Slot) (t : ℝ),
      cleanThresholdLoop P ε hε0 Pa Br (fun cur ↦ P.zonalInfluence z1 cur < P.demand z1)
        (insert a (insert d Pa)) r t = (insert a (insert d Pa), r, t) := by
    intro r t
    rw [cleanThresholdLoop, ite_eq_right]
    intro h
    have hnonneg := P.zonalInfluence_nonneg z1 (insert a (insert d Pa))
    linarith [h.1]
  unfold boundEstimationCleaned
  dsimp only [Br] at hstep1_eq hz1_noop hphase2_nofit
  simp only [List.foldl_cons, List.foldl_nil, hrem_z0, hstep1_eq, hz1_noop, hphase2_nofit]
  rw [paperUpperBoundBy_eq_of_budget_full P _ _ hfull]

end BoundEstimationAlg

end Papers.arxiv_2404_12913

end
