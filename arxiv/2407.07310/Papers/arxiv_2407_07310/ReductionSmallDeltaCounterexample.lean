module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Optimal Sensor and Actuator Selection for Factored Markov Decision Processes:
   Complexity, Approximability and Algorithms", arXiv:2407.07310 (v3),
   https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_07310.ReductionConstruction

import Papers.arxiv_2407_07310.ReductionSoundness
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Necessity of Large Gamble Penalty `δ` in `Theorem 1`

Exhibits a concrete 2-set, 2-element `SetCover` NO-instance (`smallDeltaSetCover`) showing that
the gamble-slack lower bound `2 * (n * R + L₃ * w₃) ≤ (1 + δ) * R` is necessary for the
NO-instance upper bound of `Theorem \ref{thm1}` (`arXiv:2407.07310v3`, `Section 3.1`,
`main.tex:321–376`): with `k = 1`, `R = 1`, `γ = 1/2`, `L₃ = 2`, `w₃ = 1`, and `δ = 1/2`,
gambling on the unobserved Layer-1 coordinate achieves discounted return `4 > 3`.

## Main declarations

* `Papers.arxiv_2407_07310.smallDeltaSetCover`
* `Papers.arxiv_2407_07310.smallDeltaSensorSet`
* `Papers.arxiv_2407_07310.smallDeltaGamblePolicy`
* `Papers.arxiv_2407_07310.theorem1_small_delta_counterexample`
-/

public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory
open Computability

/-! ### Section 5: Necessity of Large `δ` in `Theorem 1` -/

/-- Minimal 2-set, 2-element `SetCoverInstance` (`S₀ = {0}`, `S₁ = {1}`) having no cover of size
`≤ 1`. -/
@[expose, reducible] def smallDeltaSetCover : SetCoverInstance where
  numElems := 2
  numSets := 2
  sets j := if j = 0 then {0} else {1}

lemma smallDeltaSetCover_not_cover_le_one :
    ¬ ∃ C : Finset (Fin smallDeltaSetCover.numSets), smallDeltaSetCover.IsCover C ∧ C.card ≤ 1 := by
  rintro ⟨C, hcov, hcard⟩
  rw [SetCoverInstance.isCover_iff] at hcov
  obtain ⟨j₀, hj₀C, hj₀v⟩ := hcov (0 : Fin 2)
  obtain ⟨j₁, hj₁C, hj₁v⟩ := hcov (1 : Fin 2)
  have hj₀ : j₀ = (0 : Fin 2) := by fin_cases j₀ <;> simp_all [smallDeltaSetCover]
  have hj₁ : j₁ = (1 : Fin 2) := by fin_cases j₁ <;> simp_all [smallDeltaSetCover]
  have hsub : ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) ⊆ C := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hj₀ ▸ hj₀C
    · exact hj₁ ▸ hj₁C
  have htwo : (2 : ℕ) ≤ C.card := by simpa using Finset.card_le_card hsub
  omega

/-- Sensor subset `Γ = {0}` observing only the first Layer-1 coordinate in the small-`δ`
counterexample. -/
@[expose] def smallDeltaSensorSet : Finset (Fin (reductionNumVars smallDeltaSetCover 2)) :=
  {layer1Idx smallDeltaSetCover 2 0}

/-- Deterministic history policy that optimally steers observed coordinate `0` into `C` at `t = 0`
while gambling with action `1` on unobserved coordinate `1` at `t = 0`, then taking `0` forever. -/
@[expose] def smallDeltaGamblePolicy :
    HistoryPolicy (Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3)
      (∀ _idx : smallDeltaSensorSet, GadgetVertex)
  | 0, h => fun i ↦
    if i = layer1Idx smallDeltaSetCover 2 0 then
      match h.obs ⟨layer1Idx smallDeltaSetCover 2 0, Finset.mem_singleton_self _⟩ with
      | .A => 1
      | .B => 2
      | .C => 0
      | .D => 0
    else if i = layer1Idx smallDeltaSetCover 2 1 then 1
    else 0
  | _ + 1, _ => fun _ ↦ 0

private lemma smallDelta_const_zero_policyReturn
    (b : PMF (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex))
    (c : ℝ)
    (hrew : ∀ s ∈ b.support,
      reductionReward smallDeltaSetCover 2 1 (1 / 2) 1 s (fun _ ↦ 0) = c)
    (hclosed : ∀ s ∈ b.support, ∀ s' ∈ (piPMF fun i ↦ gadgetTransition (s i) 0).support,
      s' ∈ b.support)
    (π' : RandHistoryPolicy (Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3)
      (∀ _idx : smallDeltaSensorSet, GadgetVertex))
    (hπ' : ∀ t h, π' t h = PMF.pure (fun _ ↦ 0)) :
    policyReturn b
      (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
      (reductionReward smallDeltaSetCover 2 1 (1 / 2) 1)
      (fun s ↦ piPMF fun idx : smallDeltaSensorSet ↦ PMF.pure (s idx.1))
      (1 / 2) π' = c / (1 - 1 / 2) := by
  let P : (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) →
      (Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3) →
      PMF (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) :=
    fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i)
  let r := reductionReward smallDeltaSetCover 2 1 (1 / 2) 1
  let Z : (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) →
      PMF (∀ _idx : smallDeltaSensorSet, GadgetVertex) :=
    fun s ↦ piPMF fun idx : smallDeltaSensorSet ↦ PMF.pure (s idx.1)
  have htrunc : ∀ (n : ℕ) (q : PMF (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex)),
      (∀ s ∈ q.support, s ∈ b.support) →
      ∀ (ρ : RandHistoryPolicy (Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3)
        (∀ _idx : smallDeltaSensorSet, GadgetVertex)),
      (∀ t h, ρ t h = PMF.pure (fun _ ↦ 0)) →
      truncatedReturn q P r Z (1 / 2) ρ n = ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * c := by
    intro n
    induction n with
    | zero => intro q _ ρ _; exact Finset.sum_empty
    | succ n ih =>
      intro q hq ρ hρ
      rw [truncatedReturn_succ, Finset.sum_range_succ', pow_zero, one_mul]
      have hs : ∀ s₀ : Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex,
          (q s₀).toReal * ∑ o₀ : (∀ _idx : smallDeltaSensorSet, GadgetVertex),
            (Z s₀ o₀).toReal *
              ∑ a₀ : Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3,
                (ρ 0 (initObs o₀) a₀).toReal *
                  (r s₀ a₀ + (1 / 2 : ℝ) * truncatedReturn (P s₀ a₀) P r Z (1 / 2)
                    (tailPolicy o₀ a₀ (r s₀ a₀) ρ) n) =
          (q s₀).toReal * (c + (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * c) := by
        intro s₀
        by_cases hs₀ : s₀ ∈ q.support
        · congr 1
          have ha : ∀ o₀ : (∀ _idx : smallDeltaSensorSet, GadgetVertex),
              (∑ a₀, (ρ 0 (initObs o₀) a₀).toReal *
                (r s₀ a₀ + (1 / 2 : ℝ) * truncatedReturn (P s₀ a₀) P r Z (1 / 2)
                  (tailPolicy o₀ a₀ (r s₀ a₀) ρ) n)) =
              c + (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * c := fun o₀ ↦ by
            rw [hρ 0 (initObs o₀), Finset.sum_eq_single (fun _ ↦ 0)]
            · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
              have hrew0 : r s₀ (fun _ ↦ 0) = c := hrew s₀ (hq s₀ hs₀)
              have ih0 := ih (P s₀ (fun _ ↦ 0))
                (fun s' hs' ↦ hclosed s₀ (hq s₀ hs₀) s' hs')
                (tailPolicy o₀ (fun _ ↦ 0) (r s₀ (fun _ ↦ 0)) ρ) (fun t h ↦ hρ _ _)
              rw [ih0, hrew0]
            · intro a _ ha
              rw [PMF.pure_apply]
              split_ifs with h
              · exact absurd h ha
              · simp only [ENNReal.toReal_zero, zero_mul]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          simp_rw [ha, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        · have h0 : q s₀ = 0 := not_not.mp ((PMF.mem_support_iff q s₀).not.mp hs₀)
          rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun s₀ _ ↦ hs s₀, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
        Finset.mul_sum]
      refine (add_comm _ _).trans (congrArg (· + c) (Finset.sum_congr rfl fun k _ ↦ ?_))
      rw [pow_succ']; ring
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have htend_lhs := truncatedReturn_tendsto_policyReturn b P r Z h0 h1 π'
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * c) atTop
        (𝓝 (c / (1 - 1 / 2))) := by
    have hgeom := ((summable_geometric_of_lt_one h0 h1).mul_right c).hasSum.tendsto_sum_nat
    have heq : (∑' k : ℕ, (1 / 2 : ℝ) ^ k * c) = c / (1 - 1 / 2) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
      ring
    rwa [heq] at hgeom
  rw [funext fun n ↦ htrunc n b (fun _ h ↦ h) π' hπ'] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Counterexample showing that the large gamble penalty condition
`2 * (n * R + L₃ * w₃) ≤ (1 + δ) * R` in `Theorem 1` cannot be omitted: on a 2-set, 2-element
NO-instance with `k = 1`, `R = 1`, `γ = 1/2`, `L₃ = 2`, `w₃ = 1`, and `δ = 1/2`, gambling on the
unobserved Layer-1 coordinate achieves discounted return `4 > 3`. -/
theorem theorem1_small_delta_counterexample :
    (¬ ∃ C : Finset (Fin smallDeltaSetCover.numSets),
      smallDeltaSetCover.IsCover C ∧ C.card ≤ 1) ∧
    (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      2 1 1).IsFeasible smallDeltaSensorSet ∧
    ((1 : ℝ) * 1 + (1 / 2 : ℝ) * ((smallDeltaSetCover.numElems - 1 : ℕ) : ℝ) * 1) /
      (1 - (1 / 2 : ℝ)) = 3 ∧
    3 < (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      2 1 1).policyReturn smallDeltaSensorSet smallDeltaGamblePolicy.toRand ∧
    3 < (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      2 1 1).optBudgetedReturn := by
  classical
  have hfeas :
      (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        2 1 1).IsFeasible smallDeltaSensorSet := by
    rw [reductionSensor_isFeasible_iff]
    refine ⟨fun i hi ↦ ?_, by rw [smallDeltaSensorSet, Finset.card_singleton]⟩
    obtain rfl := Finset.mem_singleton.mp hi; decide
  have hbound_val :
      ((1 : ℝ) * 1 + (1 / 2 : ℝ) * ((smallDeltaSetCover.numElems - 1 : ℕ) : ℝ) * 1) /
        (1 - (1 / 2 : ℝ)) = 3 := by norm_num
  let b₀ : PMF (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) :=
    piPMF fun _ ↦ halfAB
  let P : (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) →
      (Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3) →
      PMF (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) :=
    fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i)
  let r := reductionReward smallDeltaSetCover 2 1 (1 / 2) 1
  let Z : (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) →
      PMF (∀ _idx : smallDeltaSensorSet, GadgetVertex) :=
    fun s ↦ piPMF fun idx : smallDeltaSensorSet ↦ PMF.pure (s idx.1)
  have hret_eq :
      (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        2 1 1).policyReturn smallDeltaSensorSet smallDeltaGamblePolicy.toRand = 4 := by
    change policyReturn b₀ P r Z (1 / 2) smallDeltaGamblePolicy.toRand = 4
    rw [← evalPolicyReturn_self,
      evalPolicyReturn_oneStep b₀ P r r Z (by norm_num) (by norm_num) smallDeltaGamblePolicy.toRand]
    let i₀ : Fin (reductionNumVars smallDeltaSetCover 2) := layer1Idx smallDeltaSetCover 2 0
    let i₁ : Fin (reductionNumVars smallDeltaSetCover 2) := layer1Idx smallDeltaSetCover 2 1
    let proj : (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) →
        (∀ _idx : smallDeltaSensorSet, GadgetVertex) := fun s idx ↦ s idx.1
    have hobs : ∀ s, Z s = PMF.pure (proj s) := fun s ↦ by
      ext o; dsimp only [Z]; rw [piPMF_apply]
      by_cases ho : o = proj s
      · subst ho
        rw [Finset.prod_eq_one (fun idx _ ↦ by simp [proj])]
        exact (PMF.pure_apply_self _).symm
      · rw [PMF.pure_apply]; split_ifs
        obtain ⟨idx, hidx⟩ : ∃ idx : smallDeltaSensorSet, o idx ≠ s idx.1 := by
          by_contra hall; push Not at hall; exact ho (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
        change (PMF.pure (s idx.1)) (o idx) = 0
        rw [PMF.pure_apply]
        split_ifs with h
        · exact absurd h hidx
        · rfl
    let bPair : GadgetVertex → PMF (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) :=
      fun v₁ ↦ piPMF fun i ↦ if i = i₀ then PMF.pure .C else if i = i₁ then PMF.pure v₁ else halfAB
    have hPair_closed : ∀ (v₁ : GadgetVertex) (hv₁ : ∀ a, gadgetTransition v₁ a = PMF.pure v₁)
        (s : Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex),
        s ∈ (bPair v₁).support →
        ∀ s' ∈ (piPMF fun i ↦ gadgetTransition (s i) 0).support, s' ∈ (bPair v₁).support := by
      intro v₁ hv₁ s hs s' hs'
      rw [mem_support_piPMF_iff] at hs hs' ⊢
      intro i
      have hsi := hs i; have hs'i := hs' i
      change s i ∈ (if i = i₀ then PMF.pure .C else if i = i₁ then PMF.pure v₁ else halfAB).support
        at hsi
      change s' i ∈ (if i = i₀ then PMF.pure .C else if i = i₁ then PMF.pure v₁ else halfAB).support
      split_ifs at hsi hs'i ⊢ with hi0 hi1
      · rw [PMF.mem_support_pure_iff] at hsi
        rw [hsi, gadgetTransition_C_closed] at hs'i; exact hs'i
      · rw [PMF.mem_support_pure_iff] at hsi
        rw [hsi, hv₁] at hs'i; exact hs'i
      · rw [mem_support_halfAB_iff] at hsi
        cases hval : s i with
        | A => rw [hval, gadgetTransition_A_zero] at hs'i; exact hs'i
        | B => rw [hval, gadgetTransition_B_zero] at hs'i; exact hs'i
        | C => rw [hval] at hsi; exact absurd hsi GadgetVertex.not_isSafe_C
        | D => rw [hval] at hsi; exact absurd hsi GadgetVertex.not_isSafe_D
    have hBothC_ret : ∀ o₀ a₀ r₀,
        evalPolicyReturn (bPair .C) P r r Z (1 / 2)
          (tailPolicy o₀ a₀ r₀ smallDeltaGamblePolicy.toRand) = 12 := fun o₀ a₀ r₀ ↦ by
      rw [evalPolicyReturn_self]
      have h := smallDelta_const_zero_policyReturn (bPair .C) 6
        (fun s hs ↦ by
          have hmem := (mem_support_piPMF_iff _ s).mp hs
          have hmem0 : s i₀ ∈ (if i₀ = i₀ then PMF.pure GadgetVertex.C
            else if i₀ = i₁ then PMF.pure .C else halfAB).support := hmem i₀
          have hmem1 : s i₁ ∈ (if i₁ = i₀ then PMF.pure GadgetVertex.C
            else if i₁ = i₁ then PMF.pure .C else halfAB).support := hmem i₁
          have hne : i₁ ≠ i₀ := by decide
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PMF.mem_support_pure_iff] at hmem0
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PMF.mem_support_pure_iff] at hmem1
          rw [reductionReward_def, Fin.sum_univ_two, Fin.sum_univ_two]
          have hcov0 : ∃ j : Fin 2, (0 : Fin 2) ∈ smallDeltaSetCover.sets j ∧
              s (layer1Idx smallDeltaSetCover 2 j) = .C := ⟨0, by simp [smallDeltaSetCover], hmem0⟩
          have hcov1 : ∃ j : Fin 2, (1 : Fin 2) ∈ smallDeltaSetCover.sets j ∧
              s (layer1Idx smallDeltaSetCover 2 j) = .C := ⟨1, by simp [smallDeltaSetCover], hmem1⟩
          have hL3 : reductionLayer3Reward smallDeltaSetCover 2 1 s = 1 := by
            rw [reductionLayer3Reward_eq_ite]
            refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot fun v ↦ ?_)
            fin_cases v <;> [exact hcov0; exact hcov1]
          change gadgetReward 1 (1 / 2) (s i₀) 0 + gadgetReward 1 (1 / 2) (s i₁) 0 +
            (reductionLayer2Reward smallDeltaSetCover 2 1 s 0 +
              reductionLayer2Reward smallDeltaSetCover 2 1 s 1) +
            ↑2 * reductionLayer3Reward smallDeltaSetCover 2 1 s = 6
          rw [hmem0, hmem1, gadgetReward_C, reductionLayer2Reward_eq_ite,
            reductionLayer2Reward_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hcov0 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hcov1 h), hL3]
          norm_num)
        (hPair_closed .C gadgetTransition_C_closed)
        (tailPolicy o₀ a₀ r₀ smallDeltaGamblePolicy.toRand)
        (fun t h ↦ rfl)
      linarith
    have hCAndD_ret : ∀ o₀ a₀ r₀,
        evalPolicyReturn (bPair .D) P r r Z (1 / 2)
          (tailPolicy o₀ a₀ r₀ smallDeltaGamblePolicy.toRand) = 1 := fun o₀ a₀ r₀ ↦ by
      rw [evalPolicyReturn_self]
      have h := smallDelta_const_zero_policyReturn (bPair .D) (1 / 2)
        (fun s hs ↦ by
          have hmem := (mem_support_piPMF_iff _ s).mp hs
          have hmem0 : s i₀ ∈ (if i₀ = i₀ then PMF.pure GadgetVertex.C
            else if i₀ = i₁ then PMF.pure .D else halfAB).support := hmem i₀
          have hmem1 : s i₁ ∈ (if i₁ = i₀ then PMF.pure GadgetVertex.C
            else if i₁ = i₁ then PMF.pure .D else halfAB).support := hmem i₁
          have hne : i₁ ≠ i₀ := by decide
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PMF.mem_support_pure_iff] at hmem0
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PMF.mem_support_pure_iff] at hmem1
          rw [reductionReward_def, Fin.sum_univ_two, Fin.sum_univ_two]
          have hcov0 : ∃ j : Fin 2, (0 : Fin 2) ∈ smallDeltaSetCover.sets j ∧
              s (layer1Idx smallDeltaSetCover 2 j) = .C := ⟨0, by simp [smallDeltaSetCover], hmem0⟩
          have hnot1 : ¬ ∃ j : Fin 2, (1 : Fin 2) ∈ smallDeltaSetCover.sets j ∧
              s (layer1Idx smallDeltaSetCover 2 j) = .C := by
            rintro ⟨j, hjv, hjC⟩
            fin_cases j
            · simp [smallDeltaSetCover] at hjv
            · change s i₁ = .C at hjC; rw [hmem1] at hjC; cases hjC
          have hL3 : reductionLayer3Reward smallDeltaSetCover 2 1 s = 0 := by
            rw [reductionLayer3Reward_eq_ite]
            exact ite_eq_right_iff.mpr fun hall ↦ False.elim (hnot1 (hall 1))
          change gadgetReward 1 (1 / 2) (s i₀) 0 + gadgetReward 1 (1 / 2) (s i₁) 0 +
            (reductionLayer2Reward smallDeltaSetCover 2 1 s 0 +
              reductionLayer2Reward smallDeltaSetCover 2 1 s 1) +
            ↑2 * reductionLayer3Reward smallDeltaSetCover 2 1 s = 1 / 2
          rw [hmem0, hmem1, gadgetReward_C, gadgetReward_D, reductionLayer2Reward_eq_ite,
            reductionLayer2Reward_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hcov0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), hL3]
          norm_num)
        (hPair_closed .D gadgetTransition_D_closed)
        (tailPolicy o₀ a₀ r₀ smallDeltaGamblePolicy.toRand)
        (fun t h ↦ rfl)
      linarith
    let branchVal : GadgetVertex → GadgetVertex → ℝ
      | .A, .A => 8
      | .A, .B => 0
      | .B, .A => 8
      | .B, .B => 0
      | _, _ => 0
    have hs₀_term : ∀ s₀ : Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex,
        (b₀ s₀).toReal *
          ∑ o₀ : (∀ _idx : smallDeltaSensorSet, GadgetVertex),
            (Z s₀ o₀).toReal *
              ∑ a₀ : Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3,
                (smallDeltaGamblePolicy.toRand 0 (initObs o₀) a₀).toReal *
                  (r s₀ a₀ + (1 / 2 : ℝ) *
                    evalPolicyReturn (P s₀ a₀) P r r Z (1 / 2)
                      (tailPolicy o₀ a₀ (r s₀ a₀) smallDeltaGamblePolicy.toRand)) =
        (b₀ s₀).toReal * branchVal (s₀ i₀) (s₀ i₁) := by
      intro s₀
      by_cases hsupp : s₀ ∈ b₀.support
      · congr 1
        rw [hobs s₀, Finset.sum_eq_single (proj s₀)]
        · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul,
            HistoryPolicy.toRand_apply]
          rw [Finset.sum_eq_single (smallDeltaGamblePolicy 0 (initObs (proj s₀)))]
          · simp only [↓reduceIte, ENNReal.toReal_one, one_mul]
            have hmem := (mem_support_piPMF_iff _ s₀).mp hsupp
            have hs₀_safe : (s₀ i₀).IsSafe := (mem_support_halfAB_iff _).mp (hmem i₀)
            have hs₁_safe : (s₀ i₁).IsSafe := (mem_support_halfAB_iff _).mp (hmem i₁)
            have hL2_0 : ∀ v : Fin 2, reductionLayer2Reward smallDeltaSetCover 2 1 s₀ v = 0 := by
              intro v; rw [reductionLayer2Reward_eq_ite]
              refine ite_eq_right_iff.mpr fun ⟨j, _, hjC⟩ ↦ False.elim ?_
              fin_cases j
              · change s₀ i₀ = .C at hjC; rw [hjC] at hs₀_safe
                exact GadgetVertex.not_isSafe_C hs₀_safe
              · change s₀ i₁ = .C at hjC; rw [hjC] at hs₁_safe
                exact GadgetVertex.not_isSafe_C hs₁_safe
            have hL3_0 : reductionLayer3Reward smallDeltaSetCover 2 1 s₀ = 0 :=
              reductionLayer3Reward_eq_zero_of_not_cover 1 smallDeltaSetCover_not_cover_le_one
                (C := ∅) (by simp) fun j _ ↦ (mem_support_halfAB_iff _).mp
                (hmem (layer1Idx smallDeltaSetCover 2 j))
            have hrew_0 :
                r s₀ (smallDeltaGamblePolicy 0 (initObs (proj s₀))) =
                  gadgetReward 1 (1 / 2) (s₀ i₀)
                    (smallDeltaGamblePolicy 0 (initObs (proj s₀)) i₀) +
                  gadgetReward 1 (1 / 2) (s₀ i₁)
                    (smallDeltaGamblePolicy 0 (initObs (proj s₀)) i₁) := by
              dsimp only [r]
              rw [reductionReward_def, Fin.sum_univ_two, Fin.sum_univ_two, hL2_0 0, hL2_0 1,
                hL3_0]; ring
            have hne01 : i₁ ≠ i₀ := by decide
            have hobs0 : (initObs
                (A := Fin (reductionNumVars smallDeltaSetCover 2) → Fin 3)
                (proj s₀)).obs = proj s₀ := rfl
            have hact0_A : s₀ i₀ = .A →
                smallDeltaGamblePolicy 0 (initObs (proj s₀)) i₀ = 1 := fun hv0 ↦ by
              dsimp only [smallDeltaGamblePolicy]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hobs0]
              dsimp only [proj]
              rw [show s₀ (layer1Idx smallDeltaSetCover 2 0) = .A from hv0]
            have hact0_B : s₀ i₀ = .B →
                smallDeltaGamblePolicy 0 (initObs (proj s₀)) i₀ = 2 := fun hv0 ↦ by
              dsimp only [smallDeltaGamblePolicy]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hobs0]
              dsimp only [proj]
              rw [show s₀ (layer1Idx smallDeltaSetCover 2 0) = .B from hv0]
            have hact1 : smallDeltaGamblePolicy 0 (initObs (proj s₀)) i₁ = 1 := by
              change (if i₁ = i₀ then match proj s₀ ⟨i₀, _⟩ with
                | .A => 1 | .B => 2 | .C => 0 | .D => 0
                else if i₁ = i₁ then 1 else 0) = 1
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne01),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            have htrans_t0 : ∀ (v₁' : GadgetVertex),
                (s₀ i₀ = .A ∨ s₀ i₀ = .B) →
                gadgetTransition (s₀ i₁) 1 = PMF.pure v₁' →
                P s₀ (smallDeltaGamblePolicy 0 (initObs (proj s₀))) = bPair v₁' := by
              intro v₁' h0 h1
              ext s'; simp only [P, bPair, piPMF_apply]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              by_cases hi0 : i = i₀
              · subst hi0
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
                rcases h0 with hA | hB
                · rw [hA, hact0_A hA, gadgetTransition_A_one]
                · rw [hB, hact0_B hB, gadgetTransition_B_two]
              · by_cases hi1 : i = i₁
                · subst hi1
                  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
                    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hact1, h1]
                · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)]
                  have hact : smallDeltaGamblePolicy 0 (initObs (proj s₀)) i = 0 := by
                    change (if i = i₀ then _ else if i = i₁ then 1 else 0) = 0
                    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)]
                  rw [hact]
                  have hsafe_i : (s₀ i).IsSafe := (mem_support_halfAB_iff _).mp (hmem i)
                  cases hval : s₀ i with
                  | A => rw [gadgetTransition_A_zero]
                  | B => rw [gadgetTransition_B_zero]
                  | C => rw [hval] at hsafe_i; exact absurd hsafe_i GadgetVertex.not_isSafe_C
                  | D => rw [hval] at hsafe_i; exact absurd hsafe_i GadgetVertex.not_isSafe_D
            rw [hrew_0]
            cases hv0 : s₀ i₀ <;> cases hv1 : s₀ i₁ <;>
              simp [hv0, hv1] at hs₀_safe hs₁_safe
            · rw [htrans_t0 .C (Or.inl hv0) (by rw [hv1, gadgetTransition_A_one]), hBothC_ret,
                hact0_A hv0, hact1, gadgetReward_A_one]
              norm_num [branchVal]
            · rw [htrans_t0 .D (Or.inl hv0) (by rw [hv1, gadgetTransition_B_one]), hCAndD_ret,
                hact0_A hv0, hact1, gadgetReward_A_one, gadgetReward_B_one]
              norm_num [branchVal]
            · rw [htrans_t0 .C (Or.inr hv0) (by rw [hv1, gadgetTransition_A_one]), hBothC_ret,
                hact0_B hv0, hact1, gadgetReward_B_two, gadgetReward_A_one]
              norm_num [branchVal]
            · rw [htrans_t0 .D (Or.inr hv0) (by rw [hv1, gadgetTransition_B_one]), hCAndD_ret,
                hact0_B hv0, hact1, gadgetReward_B_two, gadgetReward_B_one]
              norm_num [branchVal]
          · intro a _ ha
            split_ifs with h
            · exact absurd h ha
            · simp only [ENNReal.toReal_zero, zero_mul]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro o _ ho
          rw [PMF.pure_apply]
          split_ifs with h
          · exact absurd h ho
          · simp only [ENNReal.toReal_zero, zero_mul]
        · intro ho; exact absurd (Finset.mem_univ _) ho
      · have h0 : b₀ s₀ = 0 := not_not.mp ((PMF.mem_support_iff b₀ s₀).not.mp hsupp)
        rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun s₀ _ ↦ hs₀_term s₀]
    have hnumVars : reductionNumVars smallDeltaSetCover 2 = 6 := by
      rw [reductionNumVars_def]; rfl
    let e01 : Fin (reductionNumVars smallDeltaSetCover 2) ≃ Fin 2 ⊕ Fin 4 :=
      { toFun := fun i ↦ if hi : i.1 < 2 then .inl ⟨i.1, hi⟩ else .inr ⟨i.1 - 2, by
          have := lt_of_lt_of_eq i.2 hnumVars; omega⟩
        invFun := fun x ↦ match x with
          | .inl j => ⟨j.1, by rw [hnumVars]; omega⟩
          | .inr k => ⟨2 + k.1, by rw [hnumVars]; omega⟩
        left_inv := fun i ↦ by
          dsimp only; split_ifs with hi
          · rfl
          · ext; dsimp; omega
        right_inv := fun x ↦ by
          rcases x with j | k
          · simp [j.2]
          · simp [show ¬(2 + k.1 < 2) by omega] }
    let eState : (GadgetVertex × GadgetVertex) × (Fin 4 → GadgetVertex) ≃
        (Fin (reductionNumVars smallDeltaSetCover 2) → GadgetVertex) :=
      { toFun := fun ⟨⟨v₀, v₁⟩, rest⟩ i ↦
          if i = i₀ then v₀ else if i = i₁ then v₁ else rest ⟨i.1 - 2, by
            have := lt_of_lt_of_eq i.2 hnumVars; omega⟩
        invFun := fun s ↦ ((s i₀, s i₁),
          fun k ↦ s ⟨2 + k.1, by rw [hnumVars]; omega⟩)
        left_inv := fun ⟨⟨v₀, v₁⟩, rest⟩ ↦ by
          have h10 : i₁ ≠ i₀ := by decide
          refine Prod.ext (Prod.ext ?_ ?_) (funext fun k ↦ ?_)
          · dsimp only
            exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          · dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · have hne0 : (⟨2 + k.1, by rw [hnumVars]; omega⟩ :
                Fin (reductionNumVars smallDeltaSetCover 2)) ≠ i₀ := by
              intro h; have := congrArg Fin.val h
              dsimp only at this; rw [show i₀.1 = 0 from rfl] at this; omega
            have hne1 : (⟨2 + k.1, by rw [hnumVars]; omega⟩ :
                Fin (reductionNumVars smallDeltaSetCover 2)) ≠ i₁ := by
              intro h; have := congrArg Fin.val h
              dsimp only at this; rw [show i₁.1 = 1 from rfl] at this; omega
            dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
              ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
            congr 1; ext; dsimp; omega
        right_inv := fun s ↦ funext fun i ↦ by
          dsimp only
          by_cases hi0 : i = i₀
          · subst hi0; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          · by_cases hi1 : i = i₁
            · subst hi1
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
                ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
              congr 1; ext; dsimp [i₀, i₁] at hi0 hi1 ⊢
              have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              omega }
    have he0 : ∀ (v₀ v₁ : GadgetVertex) (rest : Fin 4 → GadgetVertex),
        eState ((v₀, v₁), rest) i₀ = v₀ := fun v₀ v₁ rest ↦ by
      dsimp only [eState, Equiv.coe_fn_mk]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have he1 : ∀ (v₀ v₁ : GadgetVertex) (rest : Fin 4 → GadgetVertex),
        eState ((v₀, v₁), rest) i₁ = v₁ := fun v₀ v₁ rest ↦ by
      have h10 : i₁ ≠ i₀ := by decide
      dsimp only [eState, Equiv.coe_fn_mk]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [← (Fintype.sum_equiv eState
      (fun p ↦ (b₀ (eState p)).toReal * branchVal (eState p i₀) (eState p i₁))
      (fun s₀ ↦ (b₀ s₀).toReal * branchVal (s₀ i₀) (s₀ i₁))
      fun _ ↦ rfl), Fintype.sum_prod_type]
    have hpair : ∀ (v₀ v₁ : GadgetVertex) (rest : Fin 4 → GadgetVertex),
        (b₀ (eState ((v₀, v₁), rest))).toReal =
          (halfAB v₀).toReal * (halfAB v₁).toReal * ∏ k : Fin 4, (halfAB (rest k)).toReal := by
      intro v₀ v₁ rest; dsimp only [b₀]
      rw [toReal_piPMF_apply]
      rw [← e01.symm.prod_comp (fun i ↦ (halfAB (eState ((v₀, v₁), rest) i)).toReal),
        Fintype.prod_sum_type, Fin.prod_univ_two]
      have h0 : (halfAB (eState ((v₀, v₁), rest) (e01.symm (.inl 0)))).toReal =
          (halfAB v₀).toReal := by
        have : e01.symm (.inl 0) = i₀ := rfl; rw [this, he0]
      have h1 : (halfAB (eState ((v₀, v₁), rest) (e01.symm (.inl 1)))).toReal =
          (halfAB v₁).toReal := by
        have : e01.symm (.inl 1) = i₁ := rfl; rw [this, he1]
      have hrest : (∏ k : Fin 4,
          (halfAB (eState ((v₀, v₁), rest) (e01.symm (.inr k)))).toReal) =
          ∏ k : Fin 4, (halfAB (rest k)).toReal := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hval : (e01.symm (.inr k)).1 = 2 + k.1 := rfl
        have hne0 : e01.symm (.inr k) ≠ i₀ := by
          intro h; have := congrArg Fin.val h; rw [hval, show i₀.1 = 0 from rfl] at this; omega
        have hne1 : e01.symm (.inr k) ≠ i₁ := by
          intro h; have := congrArg Fin.val h; rw [hval, show i₁.1 = 1 from rfl] at this; omega
        dsimp only [eState, Equiv.coe_fn_mk]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
        have hidx : (⟨(e01.symm (.inr k)).1 - 2, by
            have := lt_of_lt_of_eq (e01.symm (.inr k)).2 hnumVars; omega⟩ : Fin 4) = k := by
          ext; dsimp only; rw [hval]; omega
        rw [hidx]
      rw [h0, h1, hrest, mul_assoc]
    have hinner : ∀ p : GadgetVertex × GadgetVertex,
        (∑ rest : Fin 4 → GadgetVertex,
          (b₀ (eState (p, rest))).toReal *
            branchVal (eState (p, rest) i₀) (eState (p, rest) i₁)) =
        (halfAB p.1).toReal * (halfAB p.2).toReal * branchVal p.1 p.2 := by
      rintro ⟨v₀, v₁⟩
      simp_rw [hpair v₀ v₁, he0, he1, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum_rest :
          (∑ rest : Fin 4 → GadgetVertex, ∏ k : Fin 4, (halfAB (rest k)).toReal) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin 4) (v : GadgetVertex) ↦ (halfAB v).toReal)]
        refine Finset.prod_eq_one fun _ _ ↦ ?_
        rw [univ_gadgetVertex]
        simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, toReal_halfAB_apply_A,
          toReal_halfAB_apply_B, toReal_halfAB_apply_C, toReal_halfAB_apply_D]
        norm_num
      rw [hsum_rest, one_mul]
    rw [Finset.sum_congr rfl fun p _ ↦ hinner p, Fintype.sum_prod_type]
    simp only [univ_gadgetVertex, Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, toReal_halfAB_apply_A,
      toReal_halfAB_apply_B, toReal_halfAB_apply_C, toReal_halfAB_apply_D, branchVal]
    norm_num
  have hopt_gt :
      (3 : ℝ) < (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) 2 1 1).optBudgetedReturn := by
    have hle_opt :
        (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) 2 1 1).policyReturn smallDeltaSensorSet
          smallDeltaGamblePolicy.toRand ≤
        (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) 2 1 1).optReturn smallDeltaSensorSet := by
      change policyReturn b₀ P r Z (1 / 2) smallDeltaGamblePolicy.toRand ≤
        optPolicyReturn b₀ P r Z (1 / 2)
      rw [optPolicyReturn_def]
      refine le_csSup ?_ ⟨smallDeltaGamblePolicy.toRand, rfl⟩
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have h1 : (1 / 2 : ℝ) < 1 := by norm_num
      refine ⟨∑ s, (b₀ s).toReal * ProbabilityTheory.optValue P r h0 h1 s, ?_⟩
      rintro _ ⟨π, rfl⟩
      exact policyReturn_le_optValue b₀ P r Z h0 h1 π
    exact (by linarith :
      (3 : ℝ) < (reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) 2 1 1).policyReturn smallDeltaSensorSet
        smallDeltaGamblePolicy.toRand).trans_le
      (hle_opt.trans ((reductionSensorProblem smallDeltaSetCover 1 (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) 2 1 1).optReturn_le_optBudgetedReturn hfeas))
  exact ⟨smallDeltaSetCover_not_cover_le_one, hfeas, hbound_val, by linarith, hopt_gt⟩

end Papers.arxiv_2407_07310
