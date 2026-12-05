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

import Mathlib.Tactic.FinCases
import Papers.arxiv_2407_07310.ProductUnobservedBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# NO-Instance Soundness for Three-Layer Set Cover Reductions (`Theorems 1–2`)

Formalizes the combinatorial NO-instance coverage bounds and discounted return upper bounds for
`fMDP-SS` and `fMDP-AS` in `arXiv:2407.07310v3`:

1. **Combinatorial NO-Instance Coverage Bound**: when a `SetCoverInstance` `H` has no cover of
   size at most `k`, any subfamily `C` with `C.card ≤ k` leaves at least one element uncovered,
   covers at most `H.numElems - 1` elements, and forces `reductionLayer3Reward H L₃ w₃ s = 0`
   whenever all coordinates outside `C` remain in safe states `{A, B}`.
2. **NO-Instance Soundness for `fMDP-SS` (`Theorem 1`, `Section 3.1`, `main.tex:369–376`)**:
   under the gamble slack condition `2 * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) ≤ (1 + δ) * R`,
   both `reductionSensorProblem` and `reductionUniformSensorProblem` satisfy
   `optBudgetedReturn ≤ ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ)`.
3. **NO-Instance Soundness for `fMDP-AS` (`Theorem 2`, `Appendix B.2`, `main.tex:606–609`)**:
   starting from deterministic initial state $s_0 = A$, unselected Layer-1 coordinates remain
   trapped in `{A, B}` under default action `0`, yielding the same NO-instance upper bound for
   `reductionActuatorProblem` and `reductionUniformActuatorProblem`.

The counterexample demonstrating necessity of large gamble penalty slack $\delta$ in `Theorem 1`
is formalized in `Papers.arxiv_2407_07310.ReductionSmallDeltaCounterexample`.

## Main declarations

* `Papers.arxiv_2407_07310.coveredElems`,
  `Papers.arxiv_2407_07310.exists_uncovered_of_not_cover`,
  `Papers.arxiv_2407_07310.coveredElems_card_le_of_not_cover`,
  `Papers.arxiv_2407_07310.reductionLayer3Reward_eq_zero_of_not_cover`
* `Papers.arxiv_2407_07310.reductionSensor_optReturn_le_of_not_cover`,
  `Papers.arxiv_2407_07310.reductionSensor_optBudgetedReturn_le_of_not_cover`,
  `Papers.arxiv_2407_07310.reductionUniformSensor_optBudgetedReturn_le_of_not_cover`
* `Papers.arxiv_2407_07310.reductionActuator_optReturn_le_of_not_cover`,
  `Papers.arxiv_2407_07310.reductionActuator_optBudgetedReturn_le_of_not_cover`,
  `Papers.arxiv_2407_07310.reductionUniformActuator_optBudgetedReturn_le_of_not_cover`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 and Appendix B.2,
  lines 369–376 and 606–609): NO-instance soundness directions of `Theorem \ref{thm1}` and
  `Theorem \ref{thm2}`.
-/

public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory
open Computability

/-! ### Section 1: Combinatorial NO-Instance Coverage Bound -/

/-- Universe elements `v : Fin H.numElems` covered by at least one set in `C`. -/
def coveredElems (H : SetCoverInstance) (C : Finset (Fin H.numSets)) : Finset (Fin H.numElems) :=
  Finset.univ.filter fun v : Fin H.numElems ↦ ∃ j ∈ C, v ∈ H.sets j

@[grind =]
lemma mem_coveredElems_iff {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    {v : Fin H.numElems} :
    v ∈ coveredElems H C ↔ ∃ j ∈ C, v ∈ H.sets j := by
  simp [coveredElems]

/-- Any subfamily `C` that is not a cover leaves at least one element `v₀ : Fin H.numElems`
uncovered. -/
theorem exists_uncovered_of_not_isCover {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    (hNotCov : ¬ H.IsCover C) :
    ∃ v₀ : Fin H.numElems, ∀ j ∈ C, v₀ ∉ H.sets j := by
  rw [SetCoverInstance.isCover_iff] at hNotCov
  push Not at hNotCov
  exact hNotCov

/-- Any instance admitting a non-covering subfamily has a nonempty universe (`0 < H.numElems`). -/
theorem numElems_pos_of_not_isCover {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    (hNotCov : ¬ H.IsCover C) :
    0 < H.numElems := by
  obtain ⟨v₀, _⟩ := exists_uncovered_of_not_isCover hNotCov
  exact v₀.pos

/-- Any non-covering subfamily `C` covers at most `H.numElems - 1` universe elements. -/
theorem coveredElems_card_le_of_not_isCover {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    (hNotCov : ¬ H.IsCover C) :
    (coveredElems H C).card ≤ H.numElems - 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_uncovered_of_not_isCover hNotCov
  have hsub : coveredElems H C ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hmem : v₀ ∈ coveredElems H C := heq ▸ Finset.mem_univ v₀
    obtain ⟨j, hjC, hjv⟩ := mem_coveredElems_iff.mp hmem
    exact hv₀ j hjC hjv
  have hlt : (coveredElems H C).card < (Finset.univ : Finset (Fin H.numElems)).card :=
    Finset.card_lt_card hsub
  rw [Finset.card_fin] at hlt
  omega

/-- If `¬ H.IsCover C` and every Layer-1 coordinate outside `C` is in a safe state `{A, B}`, then
the conjunctive Layer-3 reward is `0`. -/
theorem reductionLayer3Reward_eq_zero_of_not_isCover {H : SetCoverInstance} {L₃ : ℕ} (w₃ : ℝ)
    {C : Finset (Fin H.numSets)} (hNotCov : ¬ H.IsCover C)
    {s : Fin (reductionNumVars H L₃) → GadgetVertex}
    (hsafe : ∀ j ∉ C, (s (layer1Idx H L₃ j)).IsSafe) :
    reductionLayer3Reward H L₃ w₃ s = 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_uncovered_of_not_isCover hNotCov
  rw [reductionLayer3Reward_eq_ite]
  refine ite_eq_right_iff.mpr fun hall ↦ False.elim ?_
  obtain ⟨j, hjv, hjC⟩ := hall v₀
  by_cases hj : j ∈ C
  · exact hv₀ j hj hjv
  · have hsj := hsafe j hj
    rw [hjC] at hsj
    exact GadgetVertex.not_isSafe_C hsj

/-- In a NO-instance of `SetCover` with budget `k`, any subfamily `C` of size at most `k` leaves
at least one element `v₀ : Fin H.numElems` uncovered. -/
theorem exists_uncovered_of_not_cover {H : SetCoverInstance} {k : ℕ}
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k)
    {C : Finset (Fin H.numSets)} (hC : C.card ≤ k) :
    ∃ v₀ : Fin H.numElems, ∀ j ∈ C, v₀ ∉ H.sets j :=
  exists_uncovered_of_not_isCover (fun hcov ↦ hNoCover ⟨C, hcov, hC⟩)

/-- Any NO-instance of `SetCover` has a nonempty universe (`0 < H.numElems`). -/
theorem numElems_pos_of_not_cover {H : SetCoverInstance} {k : ℕ}
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k) :
    0 < H.numElems :=
  numElems_pos_of_not_isCover (C := ∅) (fun hcov ↦ hNoCover ⟨∅, hcov, by simp⟩)

/-- In a NO-instance of `SetCover` with budget `k`, any subfamily `C` of size at most `k` covers
at most `H.numElems - 1` universe elements. -/
theorem coveredElems_card_le_of_not_cover {H : SetCoverInstance} {k : ℕ}
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k)
    {C : Finset (Fin H.numSets)} (hC : C.card ≤ k) :
    (coveredElems H C).card ≤ H.numElems - 1 :=
  coveredElems_card_le_of_not_isCover (fun hcov ↦ hNoCover ⟨C, hcov, hC⟩)

/-- If `C.card ≤ k` in a NO-instance and every Layer-1 coordinate outside `C` is in a safe state
`{A, B}`, then the conjunctive Layer-3 reward is `0`. -/
theorem reductionLayer3Reward_eq_zero_of_not_cover {H : SetCoverInstance} {k L₃ : ℕ} (w₃ : ℝ)
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k)
    {C : Finset (Fin H.numSets)} (hC : C.card ≤ k)
    {s : Fin (reductionNumVars H L₃) → GadgetVertex}
    (hsafe : ∀ j ∉ C, (s (layer1Idx H L₃ j)).IsSafe) :
    reductionLayer3Reward H L₃ w₃ s = 0 :=
  reductionLayer3Reward_eq_zero_of_not_isCover w₃ (fun hcov ↦ hNoCover ⟨C, hcov, hC⟩) hsafe

/-- If an element `v` is not covered by `C` and all Layer-1 coordinates outside `C` are safe,
then the Layer-2 reward for `v` is `0`. -/
lemma reductionLayer2Reward_eq_zero_of_not_mem_coveredElems {H : SetCoverInstance} {L₃ : ℕ}
    (R : ℝ) {C : Finset (Fin H.numSets)} {v : Fin H.numElems}
    (hv : v ∉ coveredElems H C)
    {s : Fin (reductionNumVars H L₃) → GadgetVertex}
    (hsafe : ∀ j ∉ C, (s (layer1Idx H L₃ j)).IsSafe) :
    reductionLayer2Reward H L₃ R s v = 0 := by
  rw [reductionLayer2Reward_eq_ite]
  refine ite_eq_right_iff.mpr fun ⟨j, hjv, hjC⟩ ↦ False.elim ?_
  by_cases hj : j ∈ C
  · exact hv (mem_coveredElems_iff.mpr ⟨j, hj, hjv⟩)
  · have hsj := hsafe j hj
    rw [hjC] at hsj
    exact GadgetVertex.not_isSafe_C hsj

/-! ### Section 2: General Trajectory Helpers & Product De-Gambling Helpers -/

private lemma pmf_map_eq_bind_rs {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl

private lemma exists_mem_support_of_mem_support_bind {α β : Type*}
    {p : PMF α} {f : α → PMF β} {y : β} (hy : y ∈ (p.bind f).support) :
    ∃ x ∈ p.support, y ∈ (f x).support := by
  by_contra hall
  push Not at hall
  rw [PMF.mem_support_iff] at hy
  apply hy
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  by_cases hx : x ∈ p.support
  · exact mul_eq_zero_of_right _ (not_not.mp ((PMF.mem_support_iff _ y).not.mp (hall x hx)))
  · exact mul_eq_zero_of_left (not_not.mp ((PMF.mem_support_iff _ x).not.mp hx)) _

private lemma gadgetReward_le_R {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (s : GadgetVertex) (a : Fin 3) :
    gadgetReward R δ s a ≤ R := by
  cases s <;> fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gadgetReward_A_zero, gadgetReward_A_one,
      gadgetReward_A_two, gadgetReward_B_zero, gadgetReward_B_one, gadgetReward_B_two,
      gadgetReward_C, gadgetReward_D] <;>
    nlinarith

private lemma layer2Reward_eq_zero_of_all_safe {H : SetCoverInstance} {L₃ : ℕ} (R : ℝ)
    {s : Fin (reductionNumVars H L₃) → GadgetVertex}
    (hsafe : ∀ j : Fin H.numSets, (s (layer1Idx H L₃ j)).IsSafe) (v : Fin H.numElems) :
    reductionLayer2Reward H L₃ R s v = 0 := by
  rw [reductionLayer2Reward_eq_ite]
  refine ite_eq_right_iff.mpr fun ⟨j, _, hjC⟩ ↦ False.elim ?_
  have hsj := hsafe j; rw [hjC] at hsj; exact GadgetVertex.not_isSafe_C hsj

private lemma layer1_sub_sum_le {H : SetCoverInstance} {L₃ k : ℕ} {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) {C : Finset (Fin H.numSets)} (hC : C.card ≤ k)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) (a : Fin (reductionNumVars H L₃) → Fin 3) :
    (∑ j ∈ C, gadgetReward R δ (s (layer1Idx H L₃ j)) (a (layer1Idx H L₃ j))) ≤ (k : ℝ) * R := by
  calc
    ∑ j ∈ C, gadgetReward R δ (s (layer1Idx H L₃ j)) (a (layer1Idx H L₃ j))
      ≤ ∑ _j ∈ C, R := Finset.sum_le_sum fun j _ ↦ gadgetReward_le_R hR hδ _ _
    _ = (C.card : ℝ) * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hR

private lemma layer2_sub_sum_le {H : SetCoverInstance} {L₃ : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {C : Finset (Fin H.numSets)} (hNotCov : ¬ H.IsCover C)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) :
    (∑ v ∈ coveredElems H C, reductionLayer2Reward H L₃ R s v) ≤
      ((H.numElems - 1 : ℕ) : ℝ) * R := by
  have hcov : (coveredElems H C).card ≤ H.numElems - 1 :=
    coveredElems_card_le_of_not_isCover hNotCov
  calc
    ∑ v ∈ coveredElems H C, reductionLayer2Reward H L₃ R s v
      ≤ ∑ _v ∈ coveredElems H C, R := Finset.sum_le_sum fun v _ ↦ by
        rw [reductionLayer2Reward_eq_ite]; split_ifs <;> [exact le_rfl; exact hR]
    _ = ((coveredElems H C).card : ℝ) * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((H.numElems - 1 : ℕ) : ℝ) * R :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcov) hR

private lemma evalPolicyReturn_le_two_step_geom {S A O : Type*} [Fintype S] [Fintype A]
    (b₀ : PMF S) (P : S → A → PMF S) (rHist rEval : S → A → ℝ) (Z : S → PMF O)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RandHistoryPolicy A O)
    {C₀ C₁ : ℝ}
    (hstep0 : evalStepReward b₀ P rHist rEval Z π 0 ≤ C₀)
    (hstep : ∀ t : ℕ, evalStepReward b₀ P rHist rEval Z π t ≤ C₁) :
    evalPolicyReturn b₀ P rHist rEval Z γ π ≤ (C₀ * (1 - γ) + γ * C₁) / (1 - γ) := by
  have hle_seq : ∀ t : ℕ,
      γ ^ t * evalStepReward b₀ P rHist rEval Z π t ≤ if t = 0 then C₀ else γ ^ t * C₁ := fun t ↦ by
    cases t with
    | zero => simpa using hstep0
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hstep (k + 1)) (pow_nonneg hγ₀ (k + 1))
  have hsum : Summable fun t : ℕ ↦ if t = 0 then C₀ else γ ^ t * C₁ :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (|C₀| + |C₁|))
      fun t ↦ by
        cases t with
        | zero =>
          simp only [↓reduceIte, pow_zero, one_mul, Real.norm_eq_abs]
          linarith [abs_nonneg C₁]
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (pow_nonneg hγ₀ (k + 1))]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg C₀))
            (pow_nonneg hγ₀ (k + 1))
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  calc
    evalPolicyReturn b₀ P rHist rEval Z γ π
      ≤ ∑' t : ℕ, if t = 0 then C₀ else γ ^ t * C₁ :=
        Summable.tsum_le_tsum hle_seq (summable_evalStepReward b₀ P rHist rEval Z hγ₀ hγ₁ π) hsum
    _ = C₀ + ∑' k : ℕ, γ ^ (k + 1) * C₁ := by rw [Summable.tsum_eq_zero_add hsum]; simp
    _ = C₀ + γ * (C₁ / (1 - γ)) := by
        simp only [pow_succ', mul_assoc, tsum_mul_left, tsum_mul_right,
          tsum_geometric_of_lt_one hγ₀ hγ₁]; ring
    _ = (C₀ * (1 - γ) + γ * C₁) / (1 - γ) := by have hne : (1 - γ : ℝ) ≠ 0 := h1γ.ne'; field_simp

private lemma stateHistoryPMF_map_equiv_sep {S₁ S₂ A₁ A₂ O₁ O₂ : Type*}
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (b₀ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁) (r₁ : S₁ → A₁ → ℝ) (Z₁ : S₁ → PMF O₁)
    (P₂ : S₂ → A₂ → PMF S₂) (r₂ : S₂ → A₂ → ℝ) (Z₂ : S₂ → PMF O₂)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hr : ∀ s a, r₂ (eS s) (eA a) = r₁ s a)
    (hZ : ∀ s, Z₂ (eS s) = (Z₁ s).map eO)
    (π₁ : RandHistoryPolicy A₁ O₁) :
    ∀ t : ℕ,
      stateHistoryPMF (b₀.map eS) P₂ r₂ Z₂ (mapHistoryPolicy eA eO π₁) t =
        (stateHistoryPMF b₀ P₁ r₁ Z₁ π₁ t).map fun ⟨s, h⟩ ↦ (eS s, mapActObsHistory eA eO h)
  | 0 => by
    simp only [stateHistoryPMF_zero, pmf_map_eq_bind_rs, PMF.bind_bind, PMF.pure_bind, hZ,
      mapActObsHistory_initObs]
  | t + 1 => by
    rw [stateHistoryPMF_succ,
      stateHistoryPMF_map_equiv_sep eS eA eO b₀ P₁ r₁ Z₁ P₂ r₂ Z₂ hP hr hZ π₁ t,
      stateHistoryPMF_succ]
    simp only [pmf_map_eq_bind_rs, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨s, h⟩ ↦ ?_)
    have hact : mapHistoryPolicy eA eO π₁ t (mapActObsHistory eA eO h) = (π₁ t h).map eA := by
      simp [mapHistoryPolicy_apply, mapActObsHistory_comp]
    rw [hact, pmf_map_eq_bind_rs, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
    simp only [PMF.pure_bind, hP, hr, hZ, pmf_map_eq_bind_rs, PMF.bind_bind,
      mapActObsHistory_stepObsHistory]

private lemma evalPolicyReturn_map_equiv_sep {S₁ S₂ A₁ A₂ O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂]
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (b₀ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁) (rH₁ rE₁ : S₁ → A₁ → ℝ) (Z₁ : S₁ → PMF O₁)
    (P₂ : S₂ → A₂ → PMF S₂) (rH₂ rE₂ : S₂ → A₂ → ℝ) (Z₂ : S₂ → PMF O₂)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hrH : ∀ s a, rH₂ (eS s) (eA a) = rH₁ s a)
    (hrE : ∀ s a, rE₂ (eS s) (eA a) = rE₁ s a)
    (hZ : ∀ s, Z₂ (eS s) = (Z₁ s).map eO)
    (γ : ℝ) (π₁ : RandHistoryPolicy A₁ O₁) :
    evalPolicyReturn (b₀.map eS) P₂ rH₂ rE₂ Z₂ γ (mapHistoryPolicy eA eO π₁) =
      evalPolicyReturn b₀ P₁ rH₁ rE₁ Z₁ γ π₁ := by
  classical
  rw [evalPolicyReturn_def, evalPolicyReturn_def]
  refine tsum_congr fun t ↦ congrArg (γ ^ t * ·) ?_
  rw [evalStepReward_def, evalStepReward_def]
  let eSA : (S₁ × A₁) ≃ (S₂ × A₂) := Equiv.prodCongr eS eA
  refine (Fintype.sum_equiv eSA _ _ fun ⟨s, a⟩ ↦ ?_).symm
  have hmap :
      stateActionPMF (b₀.map eS) P₂ rH₂ Z₂ (mapHistoryPolicy eA eO π₁) t =
        (stateActionPMF b₀ P₁ rH₁ Z₁ π₁ t).map fun ⟨s, a⟩ ↦ (eS s, eA a) := by
    rw [stateActionPMF_def,
      stateHistoryPMF_map_equiv_sep eS eA eO b₀ P₁ rH₁ Z₁ P₂ rH₂ Z₂ hP hrH hZ π₁ t,
      stateActionPMF_def]
    simp only [pmf_map_eq_bind_rs, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
    have hact : mapHistoryPolicy eA eO π₁ t (mapActObsHistory eA eO x.2) = (π₁ t x.2).map eA := by
      simp [mapHistoryPolicy_apply, mapActObsHistory_comp]
    rw [hact, pmf_map_eq_bind_rs, PMF.bind_bind]
    simp only [PMF.pure_bind]
  rw [hmap]
  have happ :
      ((stateActionPMF b₀ P₁ rH₁ Z₁ π₁ t).map fun ⟨u, v⟩ ↦ (eS u, eA v)) (eSA (s, a)) =
        stateActionPMF b₀ P₁ rH₁ Z₁ π₁ t (s, a) := by
    rw [PMF.map_apply, tsum_eq_single (s, a)]
    · simp [eSA]
    · rintro ⟨u, v⟩ huv
      have hne : (eS u, eA v) ≠ eSA (s, a) := fun h ↦ huv (eSA.injective (by simpa [eSA] using h))
      simp [Ne.symm hne]
  rw [happ]
  simp [eSA, hrE]

/-! ### Section 3: NO-Instance Soundness for `fMDP-SS` (`Theorem 1`, `main.tex:369–376`) -/

/-- Layer-1 subset indices `j : Fin H.numSets` whose sensor `layer1Idx H L₃ j` belongs to `Γ`. -/
def observedLayer1Sets (H : SetCoverInstance) (L₃ : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) : Finset (Fin H.numSets) :=
  Finset.univ.filter fun j : Fin H.numSets ↦ layer1Idx H L₃ j ∈ Γ

@[simp, grind =]
lemma mem_observedLayer1Sets_iff {H : SetCoverInstance} {L₃ : ℕ}
    {Γ : Finset (Fin (reductionNumVars H L₃))} {j : Fin H.numSets} :
    j ∈ observedLayer1Sets H L₃ Γ ↔ layer1Idx H L₃ j ∈ Γ := by
  simp [observedLayer1Sets]

lemma observedLayer1Sets_card_le (H : SetCoverInstance) (L₃ : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (observedLayer1Sets H L₃ Γ).card ≤ Γ.card := by
  have hsub : (observedLayer1Sets H L₃ Γ).map (layer1Emb H L₃) ⊆ Γ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact mem_observedLayer1Sets_iff.mp hj
  calc
    (observedLayer1Sets H L₃ Γ).card = ((observedLayer1Sets H L₃ Γ).map (layer1Emb H L₃)).card :=
      (Finset.card_map _).symm
    _ ≤ Γ.card := Finset.card_le_card hsub

private abbrev UnobsLayer1 (H : SetCoverInstance) (L₃ : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) : Type :=
  {j : Fin H.numSets // layer1Idx H L₃ j ∉ Γ}

private abbrev ObsAndLower (H : SetCoverInstance) (L₃ : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) : Type :=
  {i : Fin (reductionNumVars H L₃) // ¬ (i.1 < H.numSets ∧ i ∉ Γ)}

private def coordSplitEquiv (H : SetCoverInstance) (L₃ : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) :
    UnobsLayer1 H L₃ Γ ⊕ ObsAndLower H L₃ Γ ≃ Fin (reductionNumVars H L₃) where
  toFun
    | .inl u => layer1Idx H L₃ u.1
    | .inr r => r.1
  invFun i :=
    if hi : i.1 < H.numSets ∧ i ∉ Γ then
      .inl ⟨⟨i.1, hi.1⟩, fun hmem ↦ hi.2 (by
        have heq : layer1Idx H L₃ ⟨i.1, hi.1⟩ = i := Fin.ext rfl
        rwa [heq] at hmem)⟩
    else
      .inr ⟨i, hi⟩
  left_inv x := by
    rcases x with ⟨j, hj⟩ | ⟨i, hi⟩
    · have hcond : (layer1Idx H L₃ j).1 < H.numSets ∧ layer1Idx H L₃ j ∉ Γ := ⟨j.2, hj⟩
      simp only [hcond]; rfl
    · simp only [hi, ↓reduceDIte]
  right_inv i := by
    dsimp only
    split_ifs with hi
    · ext; rfl
    · rfl

private def funSplitEquiv {ι₁ ι₂ ι : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (α : Type*) :
    (ι₁ → α) × (ι₂ → α) ≃ (ι → α) where
  toFun p i := match e.symm i with
    | .inl u => p.1 u
    | .inr r => p.2 r
  invFun f := (fun u ↦ f (e (.inl u)), fun r ↦ f (e (.inr r)))
  left_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
    (funext fun u ↦ by simp [e.symm_apply_apply])
    (funext fun r ↦ by simp [e.symm_apply_apply])
  right_inv f := funext fun i ↦ by
    dsimp only
    rcases hx : e.symm i with u | r <;>
      · dsimp only
        rw [← hx, e.apply_symm_apply]

private lemma funSplitEquiv_apply_inl {ι₁ ι₂ ι : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (α : Type*)
    (p : (ι₁ → α) × (ι₂ → α)) (u : ι₁) :
    funSplitEquiv e α p (e (.inl u)) = p.1 u := by
  simp [funSplitEquiv, e.symm_apply_apply]

private lemma funSplitEquiv_apply_inr {ι₁ ι₂ ι : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (α : Type*)
    (p : (ι₁ → α) × (ι₂ → α)) (r : ι₂) :
    funSplitEquiv e α p (e (.inr r)) = p.2 r := by
  simp [funSplitEquiv, e.symm_apply_apply]

private lemma piPMF_map_funSplitEquiv {ι₁ ι₂ ι : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι] [DecidableEq ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) {α : Type*} [Fintype α]
    (p₁ : ι₁ → PMF α) (p₂ : ι₂ → PMF α) :
    (prodPMF (piPMF p₁) (piPMF p₂)).map (funSplitEquiv e α) =
      piPMF fun i : ι ↦ Sum.elim p₁ p₂ (e.symm i) := by
  ext s
  rw [PMF.map_apply, tsum_eq_single ((funSplitEquiv e α).symm s)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, piPMF_apply]
    have heq : (funSplitEquiv e α).symm s =
        (fun u ↦ s (e (.inl u)), fun r ↦ s (e (.inr r))) := rfl
    rw [heq, prodPMF_apply, piPMF_apply, piPMF_apply,
      ← e.prod_comp (fun i ↦ Sum.elim p₁ p₂ (e.symm i) (s i)), Fintype.prod_sum_type]
    simp [e.symm_apply_apply]
  · intro x hx
    have hne : funSplitEquiv e α x ≠ s := fun h ↦
      hx ((funSplitEquiv e α).injective (by simpa using h))
    simp [Ne.symm hne]

private def singleCoordEquiv {U : Type*} [DecidableEq U] (u₀ : U) :
    Unit ⊕ {u : U // u ≠ u₀} ≃ U where
  toFun
    | .inl () => u₀
    | .inr u => u.1
  invFun u := if hu : u = u₀ then .inl () else .inr ⟨u, hu⟩
  left_inv x := by
    rcases x with ⟨⟩ | ⟨u, hu⟩
    · simp
    · simp [hu]
  right_inv u := by
    dsimp only
    split_ifs with hu
    · exact hu.symm
    · rfl

private lemma sensor_single_unobs_coord_le_zero (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃)
    (hpos : 0 < H.numElems)
    (hslack : 2 * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) ≤ (1 + δ) * R)
    (Γ : Finset (Fin (reductionNumVars H L₃)))
    (π_sp : RandHistoryPolicy
      ((UnobsLayer1 H L₃ Γ → Fin 3) × (ObsAndLower H L₃ Γ → Fin 3))
      (∀ _idx : Γ, GadgetVertex))
    (u₀ : UnobsLayer1 H L₃ Γ) :
    let U := UnobsLayer1 H L₃ Γ
    let Rem := ObsAndLower H L₃ Γ
    let eS := funSplitEquiv (coordSplitEquiv H L₃ Γ) GadgetVertex
    let eA := funSplitEquiv (coordSplitEquiv H L₃ Γ) (Fin 3)
    let b₀_sp : PMF ((U → GadgetVertex) × (Rem → GadgetVertex)) :=
      prodPMF (piPMF fun _ : U ↦ halfAB) (piPMF fun _ : Rem ↦ halfAB)
    let P_sp : (U → GadgetVertex) × (Rem → GadgetVertex) → (U → Fin 3) × (Rem → Fin 3) →
        PMF ((U → GadgetVertex) × (Rem → GadgetVertex)) :=
      fun s a ↦ prodPMF (piPMF fun u : U ↦ gadgetTransition (s.1 u) (a.1 u))
        (piPMF fun r : Rem ↦ gadgetTransition (s.2 r) (a.2 r))
    let r_sp : (U → GadgetVertex) × (Rem → GadgetVertex) → (U → Fin 3) × (Rem → Fin 3) → ℝ :=
      fun s a ↦ reductionReward H L₃ R δ w₃ (eS s) (eA a)
    let Z₂ : (Rem → GadgetVertex) → PMF (∀ _idx : Γ, GadgetVertex) :=
      fun s₂ ↦ piPMF fun idx : Γ ↦ PMF.pure (s₂ ⟨idx.1, fun h ↦ h.2 idx.2⟩)
    let M : ℝ := (H.numElems : ℝ) * R + (L₃ : ℝ) * w₃
    evalPolicyReturn b₀_sp P_sp r_sp
      (fun s a ↦ gadgetReward R δ (s.1 u₀) (a.1 u₀) + M * (if s.1 u₀ = .C then 1 else 0))
      (fun s ↦ Z₂ s.2) γ π_sp ≤ 0 := by
  classical
  intro U Rem eS eA b₀_sp P_sp r_sp Z₂ M
  have h1_le_n : (1 : ℝ) ≤ (H.numElems : ℝ) := by exact_mod_cast hpos
  have hR_le_M : R ≤ M := by dsimp only [M]; nlinarith [mul_nonneg (Nat.cast_nonneg L₃) hw₃]
  have hM_nonneg : 0 ≤ M := hR.le.trans hR_le_M
  have hδ : 0 ≤ δ := by nlinarith
  let URest := {u : U // u ≠ u₀}
  let S₂' := (URest → GadgetVertex) × (Rem → GadgetVertex)
  let A₂' := (URest → Fin 3) × (Rem → Fin 3)
  let eU₁ : GadgetVertex × (URest → GadgetVertex) ≃ (U → GadgetVertex) :=
    { toFun := fun p ↦ funSplitEquiv (singleCoordEquiv u₀) GadgetVertex (fun _ ↦ p.1, p.2)
      invFun := fun s ↦ (s u₀, fun u ↦ s u.1)
      left_inv := fun ⟨v, sr⟩ ↦ Prod.ext
        (by
          change funSplitEquiv (singleCoordEquiv u₀) GadgetVertex ((fun _ ↦ v), sr)
            (singleCoordEquiv u₀ (.inl ())) = v
          rw [funSplitEquiv_apply_inl])
        (funext fun u ↦ by
          change funSplitEquiv (singleCoordEquiv u₀) GadgetVertex ((fun _ ↦ v), sr)
            (singleCoordEquiv u₀ (.inr u)) = sr u
          rw [funSplitEquiv_apply_inr])
      right_inv := fun s ↦ funext fun u ↦ by
        rcases eq_or_ne u u₀ with rfl | hu
        · change funSplitEquiv (singleCoordEquiv u) GadgetVertex _
            (singleCoordEquiv u (.inl ())) = s u
          rw [funSplitEquiv_apply_inl]
        · change funSplitEquiv (singleCoordEquiv u₀) GadgetVertex _
            (singleCoordEquiv u₀ (.inr ⟨u, hu⟩)) = s u
          rw [funSplitEquiv_apply_inr] }
  let eUA₁ : (Fin 3) × (URest → Fin 3) ≃ (U → Fin 3) :=
    { toFun := fun p ↦ funSplitEquiv (singleCoordEquiv u₀) (Fin 3) (fun _ ↦ p.1, p.2)
      invFun := fun a ↦ (a u₀, fun u ↦ a u.1)
      left_inv := fun ⟨act, ar⟩ ↦ Prod.ext
        (by
          change funSplitEquiv (singleCoordEquiv u₀) (Fin 3) ((fun _ ↦ act), ar)
            (singleCoordEquiv u₀ (.inl ())) = act
          rw [funSplitEquiv_apply_inl])
        (funext fun u ↦ by
          change funSplitEquiv (singleCoordEquiv u₀) (Fin 3) ((fun _ ↦ act), ar)
            (singleCoordEquiv u₀ (.inr u)) = ar u
          rw [funSplitEquiv_apply_inr])
      right_inv := fun a ↦ funext fun u ↦ by
        rcases eq_or_ne u u₀ with rfl | hu
        · change funSplitEquiv (singleCoordEquiv u) (Fin 3) _ (singleCoordEquiv u (.inl ())) = a u
          rw [funSplitEquiv_apply_inl]
        · change funSplitEquiv (singleCoordEquiv u₀) (Fin 3) _
            (singleCoordEquiv u₀ (.inr ⟨u, hu⟩)) = a u
          rw [funSplitEquiv_apply_inr] }
  let eS' : GadgetVertex × S₂' ≃ (U → GadgetVertex) × (Rem → GadgetVertex) :=
    (Equiv.prodAssoc GadgetVertex (URest → GadgetVertex) (Rem → GadgetVertex)).symm.trans
      (eU₁.prodCongr (Equiv.refl _))
  let eA' : (Fin 3) × A₂' ≃ (U → Fin 3) × (Rem → Fin 3) :=
    (Equiv.prodAssoc (Fin 3) (URest → Fin 3) (Rem → Fin 3)).symm.trans
      (eUA₁.prodCongr (Equiv.refl _))
  let eO := Equiv.refl (∀ _idx : Γ, GadgetVertex)
  let b₀₂' : PMF S₂' := prodPMF (piPMF fun _ : URest ↦ halfAB) (piPMF fun _ : Rem ↦ halfAB)
  let P₂' : S₂' → A₂' → PMF S₂' := fun s₂' a₂' ↦
    prodPMF (piPMF fun u : URest ↦ gadgetTransition (s₂'.1 u) (a₂'.1 u))
      (piPMF fun r : Rem ↦ gadgetTransition (s₂'.2 r) (a₂'.2 r))
  let Z₂' : S₂' → PMF (∀ _idx : Γ, GadgetVertex) := fun s₂' ↦ Z₂ s₂'.2
  have heU₁_u₀ : ∀ (v : GadgetVertex) (sr : URest → GadgetVertex), eU₁ (v, sr) u₀ = v :=
    fun v sr ↦ by
      change funSplitEquiv (singleCoordEquiv u₀) GadgetVertex ((fun _ ↦ v), sr)
        (singleCoordEquiv u₀ (.inl ())) = v
      rw [funSplitEquiv_apply_inl]
  have heU₁_ne : ∀ (v : GadgetVertex) (sr : URest → GadgetVertex) (u : URest),
      eU₁ (v, sr) u.1 = sr u := fun v sr u ↦ by
    change funSplitEquiv (singleCoordEquiv u₀) GadgetVertex ((fun _ ↦ v), sr)
      (singleCoordEquiv u₀ (.inr u)) = sr u
    rw [funSplitEquiv_apply_inr]
  have heUA₁_u₀ : ∀ (act : Fin 3) (ar : URest → Fin 3), eUA₁ (act, ar) u₀ = act :=
    fun act ar ↦ by
      change funSplitEquiv (singleCoordEquiv u₀) (Fin 3) ((fun _ ↦ act), ar)
        (singleCoordEquiv u₀ (.inl ())) = act
      rw [funSplitEquiv_apply_inl]
  have heUA₁_ne : ∀ (act : Fin 3) (ar : URest → Fin 3) (u : URest),
      eUA₁ (act, ar) u.1 = ar u := fun act ar u ↦ by
    change funSplitEquiv (singleCoordEquiv u₀) (Fin 3) ((fun _ ↦ act), ar)
      (singleCoordEquiv u₀ (.inr u)) = ar u
    rw [funSplitEquiv_apply_inr]
  have hsplit_piPMF : ∀ (q : U → PMF GadgetVertex),
      (prodPMF (q u₀) (piPMF fun u : URest ↦ q u.1)).map eU₁ = piPMF q := fun q ↦ by
    ext s₁
    rw [PMF.map_apply, tsum_eq_single (eU₁.symm s₁)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, piPMF_apply]
      have huniv : (Finset.univ : Finset U) =
          insert u₀ (Finset.univ.image fun u : URest ↦ u.1) := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        rcases eq_or_ne u u₀ with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨u, hne⟩, rfl⟩
      have hnot_mem : u₀ ∉ Finset.univ.image (fun u : URest ↦ u.1) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro x
        exact x.2
      have heq : eU₁.symm s₁ = (s₁ u₀, fun u : URest ↦ s₁ u.1) := rfl
      rw [heq, prodPMF_apply, piPMF_apply, huniv, Finset.prod_insert hnot_mem,
        Finset.prod_image (fun x _ y _ h ↦ Subtype.val_injective h)]
    · intro x hx
      have hne : eU₁ x ≠ s₁ := fun h ↦ hx (eU₁.injective (by simpa using h))
      simp [Ne.symm hne]
  have hb₀'_map : (prodPMF halfAB b₀₂').map eS' = b₀_sp := by
    ext ⟨s₁, s₂⟩
    rw [PMF.map_apply, tsum_eq_single (eS'.symm (s₁, s₂))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, prodPMF_apply, b₀₂', b₀_sp]
      have h1 := congrFun (congrArg DFunLike.coe (hsplit_piPMF fun _ : U ↦ halfAB)) s₁
      rw [PMF.map_apply, tsum_eq_single (eU₁.symm s₁)] at h1
      · simp only [Equiv.apply_symm_apply, ↓reduceIte] at h1
        have heq1 : eU₁.symm s₁ = ((eU₁.symm s₁).1, (eU₁.symm s₁).2) := rfl
        rw [heq1, prodPMF_apply] at h1
        have heq : eS'.symm (s₁, s₂) = ((eU₁.symm s₁).1, (eU₁.symm s₁).2, s₂) := rfl
        rw [heq, prodPMF_apply, prodPMF_apply, ← h1]; ring
      · intro x hx
        have hne : eU₁ x ≠ s₁ := fun h ↦ hx (eU₁.injective (by simpa using h))
        simp [Ne.symm hne]
    · intro x hx
      have hne : eS' x ≠ (s₁, s₂) := fun h ↦ hx (eS'.injective (by simpa using h))
      simp [Ne.symm hne]
  have hP'_map : ∀ s a,
      P_sp (eS' s) (eA' a) =
        (prodPMF (gadgetTransition s.1 a.1) (P₂' s.2 a.2)).map eS' :=
          fun ⟨v, sr, s₂⟩ ⟨act, ar, a₂⟩ ↦ by
    ext ⟨s₁', s₂'⟩
    rw [PMF.map_apply, tsum_eq_single (eS'.symm (s₁', s₂'))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, prodPMF_apply, P_sp, P₂']
      have h1 := congrFun (congrArg DFunLike.coe
        (hsplit_piPMF fun u : U ↦ gadgetTransition (eU₁ (v, sr) u) (eUA₁ (act, ar) u))) s₁'
      rw [PMF.map_apply, tsum_eq_single (eU₁.symm s₁')] at h1
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, heU₁_u₀, heUA₁_u₀,
          heU₁_ne, heUA₁_ne] at h1
        have heq1 : eU₁.symm s₁' = ((eU₁.symm s₁').1, (eU₁.symm s₁').2) := rfl
        rw [heq1, prodPMF_apply] at h1
        have heq : eS'.symm (s₁', s₂') = ((eU₁.symm s₁').1, (eU₁.symm s₁').2, s₂') := rfl
        have heS1 : (eS' (v, sr, s₂)).1 = eU₁ (v, sr) := rfl
        have heS2 : (eS' (v, sr, s₂)).2 = s₂ := rfl
        have heA1 : (eA' (act, ar, a₂)).1 = eUA₁ (act, ar) := rfl
        have heA2 : (eA' (act, ar, a₂)).2 = a₂ := rfl
        rw [heq, prodPMF_apply, prodPMF_apply, heS1, heS2, heA1, heA2, ← h1]; ring
      · intro x hx
        have hne : eU₁ x ≠ s₁' := fun h ↦ hx (eU₁.injective (by simpa using h))
        simp [Ne.symm hne]
    · intro x hx
      have hne : eS' x ≠ (s₁', s₂') := fun h ↦ hx (eS'.injective (by simpa using h))
      simp [Ne.symm hne]
  let π' := mapHistoryPolicy eA'.symm eO.symm π_sp
  have hπ'_inv : mapHistoryPolicy eA' eO π' = π_sp := by
    ext t h a
    change ((π_sp t (mapActObsHistory eA'.symm.symm eO.symm.symm
      (mapActObsHistory eA'.symm eO.symm h))).map eA'.symm).map eA' a = (π_sp t h) a
    rw [mapActObsHistory_comp, Equiv.symm_symm, Equiv.symm_symm, PMF.map_comp]
    have hc1 : (eA' ∘ eA'.symm : _ → _) = id := funext eA'.apply_symm_apply
    have hcO : (eO ∘ eO.symm : _ → _) = id := funext eO.apply_symm_apply
    rw [hc1, hcO, mapActObsHistory_id, PMF.map_id]
  have heval_eq :
      evalPolicyReturn b₀_sp P_sp r_sp
        (fun s a ↦ gadgetReward R δ (s.1 u₀) (a.1 u₀) + M * (if s.1 u₀ = .C then 1 else 0))
        (fun s ↦ Z₂ s.2) γ π_sp =
        evalPolicyReturn (prodPMF halfAB b₀₂')
          (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (P₂' s.2 a.2))
          (fun s a ↦ r_sp (eS' s) (eA' a))
          (fun s a ↦ gadgetReward R δ ((eS' s).1 u₀) ((eA' a).1 u₀) +
            M * (if (eS' s).1 u₀ = .C then 1 else 0))
          (fun s ↦ Z₂' s.2) γ π' := by
    have heq := evalPolicyReturn_map_equiv_sep eS' eA' eO (prodPMF halfAB b₀₂')
      (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (P₂' s.2 a.2))
      (fun s a ↦ r_sp (eS' s) (eA' a))
      (fun s a ↦ gadgetReward R δ ((eS' s).1 u₀) ((eA' a).1 u₀) +
        M * (if (eS' s).1 u₀ = .C then 1 else 0))
      (fun s ↦ Z₂' s.2)
      P_sp r_sp
      (fun s a ↦ gadgetReward R δ (s.1 u₀) (a.1 u₀) + M * (if s.1 u₀ = .C then 1 else 0))
      (fun s ↦ Z₂ s.2)
      hP'_map (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ ↦ by simp only [eO, Z₂', Equiv.coe_refl, PMF.map_id]; rfl) γ π'
    rw [hb₀'_map, hπ'_inv] at heq
    exact heq
  change evalPolicyReturn b₀_sp P_sp r_sp
    (fun s a ↦ gadgetReward R δ (s.1 u₀) (a.1 u₀) + M * (if s.1 u₀ = .C then 1 else 0))
    (fun s ↦ Z₂ s.2) γ π_sp ≤ 0
  rw [heval_eq]
  have heS'_u₀ : ∀ (v : GadgetVertex) (s₂' : S₂'), (eS' (v, s₂')).1 u₀ = v :=
    fun v ⟨sr, _⟩ ↦ heU₁_u₀ v sr
  have heA'_u₀ : ∀ (act : Fin 3) (a₂' : A₂'), (eA' (act, a₂')).1 u₀ = act :=
    fun act ⟨ar, _⟩ ↦ heUA₁_u₀ act ar
  let Safe : GadgetVertex → Prop := fun v ↦ v.IsSafe
  let Bad : GadgetVertex → Prop := fun v ↦ v = .D
  have hgam := gadget_gamble_hyps R δ
  -- Apply `evalPolicyReturn_le_of_unobserved_pi` on `Unit → GadgetVertex`!
  let eUnitS : (Unit → GadgetVertex) × S₂' ≃ GadgetVertex × S₂' :=
    { toFun := fun ⟨f, s₂'⟩ ↦ (f (), s₂')
      invFun := fun ⟨v, s₂'⟩ ↦ (fun _ ↦ v, s₂')
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eUnitA : (Unit → Fin 3) × A₂' ≃ (Fin 3) × A₂' :=
    { toFun := fun ⟨f, a₂'⟩ ↦ (f (), a₂')
      invFun := fun ⟨a, a₂'⟩ ↦ (fun _ ↦ a, a₂')
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let π'' := mapHistoryPolicy eUnitA.symm eO.symm π'
  have hπ''_inv : mapHistoryPolicy eUnitA eO π'' = π' := by
    ext t h a
    change ((π' t (mapActObsHistory eUnitA.symm.symm eO.symm.symm
      (mapActObsHistory eUnitA.symm eO.symm h))).map eUnitA.symm).map eUnitA a = (π' t h) a
    rw [mapActObsHistory_comp, Equiv.symm_symm, Equiv.symm_symm, PMF.map_comp]
    have hc1 : (eUnitA ∘ eUnitA.symm : _ → _) = id := funext eUnitA.apply_symm_apply
    have hcO : (eO ∘ eO.symm : _ → _) = id := funext eO.apply_symm_apply
    rw [hc1, hcO, mapActObsHistory_id, PMF.map_id]
  have hb₀_unit :
      (prodPMF (piPMF fun _ : Unit ↦ halfAB) b₀₂').map eUnitS = prodPMF halfAB b₀₂' := by
    ext ⟨v, s₂'⟩
    rw [PMF.map_apply, tsum_eq_single (eUnitS.symm (v, s₂'))]
    · simp [eUnitS, prodPMF_apply, piPMF_apply]
    · intro x hx
      have hne : eUnitS x ≠ (v, s₂') := fun h ↦ hx (eUnitS.injective (by simpa using h))
      simp [Ne.symm hne]
  have hP_unit : ∀ (s : (Unit → GadgetVertex) × S₂') (a : (Unit → Fin 3) × A₂'),
      prodPMF (gadgetTransition (eUnitS s).1 (eUnitA a).1) (P₂' (eUnitS s).2 (eUnitA a).2) =
        (prodPMF (piPMF fun j : Unit ↦ gadgetTransition (s.1 j) (a.1 j)) (P₂' s.2 a.2)).map
          eUnitS := fun ⟨f, s₂'⟩ ⟨g, a₂'⟩ ↦ by
    ext ⟨v', s₂''⟩
    rw [PMF.map_apply, tsum_eq_single (eUnitS.symm (v', s₂''))]
    · simp [eUnitS, eUnitA, prodPMF_apply, piPMF_apply]
    · intro x hx
      have hne : eUnitS x ≠ (v', s₂'') := fun h ↦ hx (eUnitS.injective (by simpa using h))
      simp [Ne.symm hne]
  have heval_unit :
      evalPolicyReturn (prodPMF halfAB b₀₂')
        (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (P₂' s.2 a.2))
        (fun s a ↦ r_sp (eS' s) (eA' a))
        (fun s a ↦ gadgetReward R δ ((eS' s).1 u₀) ((eA' a).1 u₀) +
          M * (if (eS' s).1 u₀ = .C then 1 else 0))
        (fun s ↦ Z₂' s.2) γ π' =
        evalPolicyReturn (prodPMF (piPMF fun _ : Unit ↦ halfAB) b₀₂')
          (fun s a ↦ prodPMF (piPMF fun j : Unit ↦ gadgetTransition (s.1 j) (a.1 j))
            (P₂' s.2 a.2))
          (fun s a ↦ r_sp (eS' (eUnitS s)) (eA' (eUnitA a)))
          (fun s a ↦ gadgetReward R δ (s.1 ()) (a.1 ()) + M * (if s.1 () = .C then 1 else 0))
          (fun s ↦ Z₂' s.2) γ π'' := by
    have heq := evalPolicyReturn_map_equiv_sep eUnitS eUnitA eO
      (prodPMF (piPMF fun _ : Unit ↦ halfAB) b₀₂')
      (fun s a ↦ prodPMF (piPMF fun j : Unit ↦ gadgetTransition (s.1 j) (a.1 j)) (P₂' s.2 a.2))
      (fun s a ↦ r_sp (eS' (eUnitS s)) (eA' (eUnitA a)))
      (fun s a ↦ gadgetReward R δ (s.1 ()) (a.1 ()) + M * (if s.1 () = .C then 1 else 0))
      (fun s ↦ Z₂' s.2)
      (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (P₂' s.2 a.2))
      (fun s a ↦ r_sp (eS' s) (eA' a))
      (fun s a ↦ gadgetReward R δ ((eS' s).1 u₀) ((eA' a).1 u₀) +
        M * (if (eS' s).1 u₀ = .C then 1 else 0))
      (fun s ↦ Z₂' s.2)
      hP_unit (fun _ _ ↦ rfl) (fun ⟨f, s₂'⟩ ⟨g, a₂'⟩ ↦ by
        simp [eUnitS, eUnitA, heS'_u₀, heA'_u₀])
      (fun _ ↦ by simp only [eO, eUnitS, Equiv.coe_refl, PMF.map_id]; rfl) γ π''
    rw [hb₀_unit, hπ''_inv] at heq
    exact heq
  rw [heval_unit]
  have h2M : 2 * M ≤ (1 + δ) * R := hslack
  refine evalPolicyReturn_le_of_unobserved_pi halfAB b₀₂' gadgetTransition P₂'
    (fun s a ↦ r_sp (eS' (eUnitS s)) (eA' (eUnitA a)))
    (fun s a ↦ gadgetReward R δ (s.1 ()) (a.1 ()) + M * (if s.1 () = .C then 1 else 0))
    Z₂' hγ₀ hγ₁ (0 : Fin 3) Safe Bad ?_ ?_ ?_
    (R₁ := 2 * (R + M)) (M := R + M) (δ := 0) ?_ ?_ ?_
    (fun s₁ hs₁ ↦ (mem_support_halfAB_iff s₁).mp hs₁)
    halfAB_bind_gadgetTransition_zero ?_ π''
  · intro s₁ s₁' s₂' a₂' hs₁ hs₁'
    have hs1 : (s₁ ()).IsSafe := hs₁ ()
    have hs1' : (s₁' ()).IsSafe := hs₁' ()
    dsimp only [r_sp, eUnitS, eUnitA, Equiv.coe_fn_mk]
    rw [reductionReward_def, reductionReward_def]
    have heS_u₀ : ∀ v : GadgetVertex, eS (eS' (v, s₂')) (layer1Idx H L₃ u₀.1) = v := fun v ↦ by
      change funSplitEquiv (coordSplitEquiv H L₃ Γ) GadgetVertex (eS' (v, s₂'))
        (coordSplitEquiv H L₃ Γ (.inl u₀)) = v
      rw [funSplitEquiv_apply_inl, heS'_u₀]
    have heA_u₀ : eA (eA' (0, a₂')) (layer1Idx H L₃ u₀.1) = 0 := by
      change funSplitEquiv (coordSplitEquiv H L₃ Γ) (Fin 3) (eA' (0, a₂'))
        (coordSplitEquiv H L₃ Γ (.inl u₀)) = 0
      rw [funSplitEquiv_apply_inl, heA'_u₀]
    have heS_eq : ∀ (v : GadgetVertex) (j : Fin H.numSets),
        j ≠ u₀.1 → eS (eS' (v, s₂')) (layer1Idx H L₃ j) =
          eS (eS' (.A, s₂')) (layer1Idx H L₃ j) := by
      intro v j hj
      by_cases hjΓ : layer1Idx H L₃ j ∈ Γ
      · have hr : ¬ ((layer1Idx H L₃ j).1 < H.numSets ∧ layer1Idx H L₃ j ∉ Γ) := fun h ↦ h.2 hjΓ
        change funSplitEquiv (coordSplitEquiv H L₃ Γ) GadgetVertex (eS' (v, s₂'))
          (coordSplitEquiv H L₃ Γ (.inr ⟨layer1Idx H L₃ j, hr⟩)) =
          funSplitEquiv (coordSplitEquiv H L₃ Γ) GadgetVertex (eS' (.A, s₂'))
            (coordSplitEquiv H L₃ Γ (.inr ⟨layer1Idx H L₃ j, hr⟩))
        rw [funSplitEquiv_apply_inr, funSplitEquiv_apply_inr]; rfl
      · have hu_ne : (⟨j, hjΓ⟩ : U) ≠ u₀ := fun h ↦ hj (congrArg Subtype.val h)
        change funSplitEquiv (coordSplitEquiv H L₃ Γ) GadgetVertex (eS' (v, s₂'))
          (coordSplitEquiv H L₃ Γ (.inl ⟨j, hjΓ⟩)) =
          funSplitEquiv (coordSplitEquiv H L₃ Γ) GadgetVertex (eS' (.A, s₂'))
            (coordSplitEquiv H L₃ Γ (.inl ⟨j, hjΓ⟩))
        rw [funSplitEquiv_apply_inl, funSplitEquiv_apply_inl]
        rcases s₂' with ⟨sr, s₂⟩
        change eU₁ (v, sr) ⟨j, hjΓ⟩ = eU₁ (.A, sr) ⟨j, hjΓ⟩
        rw [heU₁_ne v sr ⟨⟨j, hjΓ⟩, hu_ne⟩, heU₁_ne .A sr ⟨⟨j, hjΓ⟩, hu_ne⟩]
    have hC_iff : ∀ (v : GadgetVertex), v.IsSafe → ∀ j : Fin H.numSets,
        eS (eS' (v, s₂')) (layer1Idx H L₃ j) = .C ↔
          eS (eS' (.A, s₂')) (layer1Idx H L₃ j) = .C := by
      intro v hv j
      by_cases hj : j = u₀.1
      · subst hj; rw [heS_u₀ v, heS_u₀ .A]; cases v <;> simp at hv ⊢
      · rw [heS_eq v j hj]
    have hL1 :
        (∑ j : Fin H.numSets,
          gadgetReward R δ (eS (eS' (s₁ (), s₂')) (layer1Idx H L₃ j))
            (eA (eA' (0, a₂')) (layer1Idx H L₃ j))) =
        ∑ j : Fin H.numSets,
          gadgetReward R δ (eS (eS' (s₁' (), s₂')) (layer1Idx H L₃ j))
            (eA (eA' (0, a₂')) (layer1Idx H L₃ j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = u₀.1
      · subst hj
        rw [heS_u₀ (s₁ ()), heS_u₀ (s₁' ()), heA_u₀, gadgetReward_safe_zero R δ hs1,
          gadgetReward_safe_zero R δ hs1']
      · rw [heS_eq (s₁ ()) j hj, heS_eq (s₁' ()) j hj]
    have hL2 :
        (∑ v : Fin H.numElems, reductionLayer2Reward H L₃ R (eS (eS' (s₁ (), s₂'))) v) =
          ∑ v : Fin H.numElems, reductionLayer2Reward H L₃ R (eS (eS' (s₁' (), s₂'))) v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [reductionLayer2Reward_eq_ite,
        (hC_iff (s₁ ()) hs1 _).trans (hC_iff (s₁' ()) hs1' _).symm]
    have hL3 :
        reductionLayer3Reward H L₃ w₃ (eS (eS' (s₁ (), s₂'))) =
          reductionLayer3Reward H L₃ w₃ (eS (eS' (s₁' (), s₂'))) := by
      simp only [reductionLayer3Reward_eq_ite,
        (hC_iff (s₁ ()) hs1 _).trans (hC_iff (s₁' ()) hs1' _).symm]
    rw [hL1, hL2, hL3]
  · intro s₁ s₂' a₂' hs₁
    have hs1 : (s₁ ()).IsSafe := hs₁ ()
    have hne : s₁ () ≠ .C := fun hc ↦ GadgetVertex.not_isSafe_C (hc ▸ hs1)
    simp only [gadgetReward_safe_zero R δ hs1, hne, ↓reduceIte, mul_zero, add_zero]
  · intro s₁ a₁ s₁' hs₁ hs₁'
    subst hs₁; rw [gadgetTransition_D_closed] at hs₁'; exact (PMF.mem_support_pure_iff _ _).mp hs₁'
  · linarith
  · intro ⟨f, s₂'⟩ ⟨g, a₂'⟩
    dsimp only
    refine add_le_add (gadgetReward_le_R hR.le hδ _ _) ?_
    split_ifs <;> linarith
  · intro j f s₂' ⟨g, a₂'⟩ hBad
    have hD : f () = .D := by obtain ⟨⟩ := j; exact hBad
    simp only [hD, gadgetReward_D, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
    linarith
  · intro a₁ ha₁
    obtain ⟨goodSet, badSet, hdisj, hcov, hgood, hbad, _, hbadP⟩ := hgam a₁ ha₁
    refine ⟨goodSet, badSet, hdisj, hcov, hgood, hbad, fun u hu ↦ ⟨(hbadP u hu).1, ?_⟩⟩
    intro j f s₂' ⟨g, a₂'⟩ hf ha
    obtain ⟨⟩ := j
    dsimp only at ha
    have hnotC : u ≠ .C := by
      rintro rfl
      have hC := (hbadP .C hu).1 .C (by simp [gadgetTransition_C_closed])
      cases hC
    simp only [hf, ha, hnotC, ↓reduceIte, mul_zero, add_zero]
    linarith [(hbadP u hu).2, hR_le_M, h2M]

/-- Pointwise upper bound on `reductionSensorProblem.optReturn Γ` whenever `Γ.card ≤ k`,
`observedLayer1Sets H L₃ Γ` is not a set cover of `H`, and the gamble slack bound
`2 * (n * R + L₃ * w₃) ≤ (1 + δ) * R` holds (`Theorem 1`, `Section 3.1`, `main.tex:369–376`). -/
theorem reductionSensor_optReturn_le_of_not_isCover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    (hslack : 2 * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) ≤ (1 + δ) * R)
    {Γ : Finset (Fin (reductionNumVars H L₃))} (hΓcard : Γ.card ≤ k)
    (hNotCov : ¬ H.IsCover (observedLayer1Sets H L₃ Γ)) :
    (reductionSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn Γ ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) := by
  classical
  have hpos : 0 < H.numElems := numElems_pos_of_not_isCover hNotCov
  have h1_le_n : (1 : ℝ) ≤ (H.numElems : ℝ) := by exact_mod_cast hpos
  let M : ℝ := (H.numElems : ℝ) * R + (L₃ : ℝ) * w₃
  have hR_le_M : R ≤ M := by dsimp only [M]; nlinarith [mul_nonneg (Nat.cast_nonneg L₃) hw₃]
  have hM_nonneg : 0 ≤ M := hR.le.trans hR_le_M
  have hδ : 0 ≤ δ := by nlinarith
  let C_obs : Finset (Fin H.numSets) := observedLayer1Sets H L₃ Γ
  have hC_card : C_obs.card ≤ k := (observedLayer1Sets_card_le H L₃ Γ).trans hΓcard
  let cov : Finset (Fin H.numElems) := coveredElems H C_obs
  let U := UnobsLayer1 H L₃ Γ
  let Rem := ObsAndLower H L₃ Γ
  let eS := funSplitEquiv (coordSplitEquiv H L₃ Γ) GadgetVertex
  let eA := funSplitEquiv (coordSplitEquiv H L₃ Γ) (Fin 3)
  let eO := Equiv.refl (∀ _idx : Γ, GadgetVertex)
  let b₀_sp : PMF ((U → GadgetVertex) × (Rem → GadgetVertex)) :=
    prodPMF (piPMF fun _ : U ↦ halfAB) (piPMF fun _ : Rem ↦ halfAB)
  let P_sp : (U → GadgetVertex) × (Rem → GadgetVertex) → (U → Fin 3) × (Rem → Fin 3) →
      PMF ((U → GadgetVertex) × (Rem → GadgetVertex)) :=
    fun s a ↦ prodPMF (piPMF fun u : U ↦ gadgetTransition (s.1 u) (a.1 u))
      (piPMF fun r : Rem ↦ gadgetTransition (s.2 r) (a.2 r))
  let Z₂ : (Rem → GadgetVertex) → PMF (∀ _idx : Γ, GadgetVertex) :=
    fun s₂ ↦ piPMF fun idx : Γ ↦ PMF.pure (s₂ ⟨idx.1, fun h ↦ h.2 idx.2⟩)
  let r_sp : (U → GadgetVertex) × (Rem → GadgetVertex) → (U → Fin 3) × (Rem → Fin 3) → ℝ :=
    fun s a ↦ reductionReward H L₃ R δ w₃ (eS s) (eA a)
  have hb₀_map : b₀_sp.map eS = piPMF fun _ : Fin (reductionNumVars H L₃) ↦ halfAB := by
    rw [piPMF_map_funSplitEquiv]
    ext s; simp only [piPMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases (coordSplitEquiv H L₃ Γ).symm i with u | r <;> rfl
  have hP_map : ∀ s a,
      (piPMF fun i ↦ gadgetTransition (eS s i) (eA a i)) = (P_sp s a).map eS := fun s a ↦ by
    rw [piPMF_map_funSplitEquiv]
    ext s'; simp only [piPMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases hx : (coordSplitEquiv H L₃ Γ).symm i with u | r
    · have hi : coordSplitEquiv H L₃ Γ (.inl u) = i := by
        rw [← (coordSplitEquiv H L₃ Γ).apply_symm_apply i, hx]
      subst hi; rw [funSplitEquiv_apply_inl, funSplitEquiv_apply_inl]; simp
    · have hi : coordSplitEquiv H L₃ Γ (.inr r) = i := by
        rw [← (coordSplitEquiv H L₃ Γ).apply_symm_apply i, hx]
      subst hi; rw [funSplitEquiv_apply_inr, funSplitEquiv_apply_inr]; simp
  have hZ_map : ∀ s : (U → GadgetVertex) × (Rem → GadgetVertex),
      (piPMF fun idx : Γ ↦ PMF.pure (eS s idx.1)) = (Z₂ s.2).map eO := fun ⟨s₁, s₂⟩ ↦ by
    simp only [eO, Equiv.coe_refl, PMF.map_id]
    ext o; simp only [Z₂, piPMF_apply]
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    have hval : eS (s₁, s₂) (coordSplitEquiv H L₃ Γ (.inr ⟨idx.1, fun h ↦ h.2 idx.2⟩)) =
        s₂ ⟨idx.1, fun h ↦ h.2 idx.2⟩ :=
      funSplitEquiv_apply_inr (coordSplitEquiv H L₃ Γ) GadgetVertex (s₁, s₂) _
    exact congrArg (fun v ↦ (PMF.pure v) (o idx)) hval
  change optPolicyReturn (piPMF fun _ ↦ halfAB)
    (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i)) (reductionReward H L₃ R δ w₃)
    (fun s ↦ piPMF fun idx : Γ ↦ PMF.pure (s idx.1)) γ ≤ _
  rw [optPolicyReturn_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  dsimp only
  let π_sp := mapHistoryPolicy eA.symm eO.symm π
  have hπ_inv : mapHistoryPolicy eA eO π_sp = π := by
    ext t h a
    change ((π t (mapActObsHistory eA.symm.symm eO.symm.symm
      (mapActObsHistory eA.symm eO.symm h))).map eA.symm).map eA a = (π t h) a
    rw [mapActObsHistory_comp, Equiv.symm_symm, Equiv.symm_symm, PMF.map_comp]
    have hcomp1 : (eA ∘ eA.symm : _ → _) = id := funext eA.apply_symm_apply
    have heO : (eO ∘ eO.symm : _ → _) = id := funext eO.apply_symm_apply
    rw [hcomp1, heO, mapActObsHistory_id, PMF.map_id]
  have hret_eq :
      policyReturn (piPMF fun _ ↦ halfAB)
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i)) (reductionReward H L₃ R δ w₃)
        (fun s ↦ piPMF fun idx : Γ ↦ PMF.pure (s idx.1)) γ π =
        evalPolicyReturn b₀_sp P_sp r_sp r_sp (fun s ↦ Z₂ s.2) γ π_sp := by
    rw [← evalPolicyReturn_self, ← hb₀_map]
    conv_lhs => rw [← hπ_inv]
    exact evalPolicyReturn_map_equiv_sep eS eA eO b₀_sp P_sp r_sp r_sp (fun s ↦ Z₂ s.2)
      (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i))
      (reductionReward H L₃ R δ w₃) (reductionReward H L₃ R δ w₃)
      (fun s ↦ piPMF fun idx : Γ ↦ PMF.pure (s idx.1))
      hP_map (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hZ_map γ π_sp
  rw [hret_eq]
  let rObs : (U → GadgetVertex) × (Rem → GadgetVertex) → (U → Fin 3) × (Rem → Fin 3) → ℝ :=
    fun s a ↦
      (∑ j ∈ C_obs, gadgetReward R δ (eS s (layer1Idx H L₃ j)) (eA a (layer1Idx H L₃ j))) +
        ∑ v ∈ cov, reductionLayer2Reward H L₃ R (eS s) v
  let rUnobs : (U → GadgetVertex) × (Rem → GadgetVertex) → (U → Fin 3) × (Rem → Fin 3) → ℝ :=
    fun s a ↦
      (∑ j ∈ Finset.univ \ C_obs,
          gadgetReward R δ (eS s (layer1Idx H L₃ j)) (eA a (layer1Idx H L₃ j))) +
        (∑ v ∈ Finset.univ \ cov, reductionLayer2Reward H L₃ R (eS s) v) +
        (L₃ : ℝ) * reductionLayer3Reward H L₃ w₃ (eS s)
  have hr_split : r_sp = fun s a ↦ rObs s a + rUnobs s a := by
    ext s a; dsimp only [r_sp, rObs, rUnobs]
    rw [reductionReward_def, ← Finset.sum_sdiff (Finset.subset_univ C_obs),
      ← Finset.sum_sdiff (Finset.subset_univ cov)]; ring
  have hadd :
      evalPolicyReturn b₀_sp P_sp r_sp r_sp (fun s ↦ Z₂ s.2) γ π_sp =
        evalPolicyReturn b₀_sp P_sp r_sp rObs (fun s ↦ Z₂ s.2) γ π_sp +
          evalPolicyReturn b₀_sp P_sp r_sp rUnobs (fun s ↦ Z₂ s.2) γ π_sp := by
    rw [← evalPolicyReturn_add b₀_sp P_sp r_sp rObs rUnobs (fun s ↦ Z₂ s.2) hγ₀ hγ₁ π_sp]
    exact congrArg (fun rE ↦ evalPolicyReturn b₀_sp P_sp r_sp rE (fun s ↦ Z₂ s.2) γ π_sp) hr_split
  rw [hadd]
  have hObs_bound :
      evalPolicyReturn b₀_sp P_sp r_sp rObs (fun s ↦ Z₂ s.2) γ π_sp ≤
        ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) := by
    have hstep0 : evalStepReward b₀_sp P_sp r_sp rObs (fun s ↦ Z₂ s.2) π_sp 0 ≤ (k : ℝ) * R := by
      rw [evalStepReward_def, stateActionPMF_zero]
      have hterm0 : ∀ sa : ((U → GadgetVertex) × (Rem → GadgetVertex)) ×
          ((U → Fin 3) × (Rem → Fin 3)),
          ((b₀_sp.bind fun s₀ ↦ ((fun s ↦ Z₂ s.2) s₀).bind fun o₀ ↦
            (π_sp 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal * rObs sa.1 sa.2 ≤
          ((b₀_sp.bind fun s₀ ↦ ((fun s ↦ Z₂ s.2) s₀).bind fun o₀ ↦
            (π_sp 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal * ((k : ℝ) * R) := by
        intro sa
        by_cases hsupp : sa ∈ (b₀_sp.bind fun s₀ ↦ ((fun s ↦ Z₂ s.2) s₀).bind fun o₀ ↦
            (π_sp 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)).support
        · obtain ⟨s₀, hs₀, ho⟩ := exists_mem_support_of_mem_support_bind hsupp
          obtain ⟨o₀, _, ha⟩ := exists_mem_support_of_mem_support_bind ho
          obtain ⟨a₀, _, hp⟩ := exists_mem_support_of_mem_support_bind ha
          dsimp only [Function.comp_apply] at hp
          rw [PMF.mem_support_pure_iff] at hp; subst hp
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hs_safe : ∀ j : Fin H.numSets, (eS s₀ (layer1Idx H L₃ j)).IsSafe := by
            intro j; rw [mem_support_prodPMF_iff] at hs₀
            by_cases hjΓ : layer1Idx H L₃ j ∈ Γ
            · have hr : ¬ ((layer1Idx H L₃ j).1 < H.numSets ∧ layer1Idx H L₃ j ∉ Γ) :=
                fun h ↦ h.2 hjΓ
              have hval : eS s₀ (coordSplitEquiv H L₃ Γ (.inr ⟨layer1Idx H L₃ j, hr⟩)) =
                  s₀.2 ⟨layer1Idx H L₃ j, hr⟩ :=
                funSplitEquiv_apply_inr (coordSplitEquiv H L₃ Γ) GadgetVertex s₀ _
              change (eS s₀ (coordSplitEquiv H L₃ Γ (.inr ⟨layer1Idx H L₃ j, hr⟩))).IsSafe
              rw [hval]
              exact (mem_support_halfAB_iff _).mp
                ((mem_support_piPMF_iff _ s₀.2).mp hs₀.2 ⟨layer1Idx H L₃ j, hr⟩)
            · have hval : eS s₀ (coordSplitEquiv H L₃ Γ (.inl ⟨j, hjΓ⟩)) = s₀.1 ⟨j, hjΓ⟩ :=
                funSplitEquiv_apply_inl (coordSplitEquiv H L₃ Γ) GadgetVertex s₀ _
              change (eS s₀ (coordSplitEquiv H L₃ Γ (.inl ⟨j, hjΓ⟩))).IsSafe
              rw [hval]
              exact (mem_support_halfAB_iff _).mp
                ((mem_support_piPMF_iff _ s₀.1).mp hs₀.1 ⟨j, hjΓ⟩)
          dsimp only [rObs]
          rw [Finset.sum_eq_zero fun v _ ↦ layer2Reward_eq_zero_of_all_safe R hs_safe v,
            add_zero]
          exact layer1_sub_sum_le hR.le hδ hC_card (eS s₀) (eA a₀)
        · have h0 := not_not.mp ((PMF.mem_support_iff _ sa).not.mp hsupp)
          rw [h0]; simp
      calc
        ∑ sa, ((b₀_sp.bind fun s₀ ↦ ((fun s ↦ Z₂ s.2) s₀).bind fun o₀ ↦
            (π_sp 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal * rObs sa.1 sa.2
          ≤ ∑ sa, ((b₀_sp.bind fun s₀ ↦ ((fun s ↦ Z₂ s.2) s₀).bind fun o₀ ↦
              (π_sp 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal * ((k : ℝ) * R) :=
            Finset.sum_le_sum fun sa _ ↦ hterm0 sa
        _ = (k : ℝ) * R := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hstep_all : ∀ t : ℕ,
        evalStepReward b₀_sp P_sp r_sp rObs (fun s ↦ Z₂ s.2) π_sp t ≤
          (k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R := fun t ↦ by
      rw [evalStepReward_def]
      have hpt : ∀ sa : ((U → GadgetVertex) × (Rem → GadgetVertex)) ×
          ((U → Fin 3) × (Rem → Fin 3)),
          rObs sa.1 sa.2 ≤ (k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R := fun sa ↦ by
        dsimp only [rObs]
        exact add_le_add (layer1_sub_sum_le hR.le hδ hC_card (eS sa.1) (eA sa.2))
          (layer2_sub_sum_le hR.le hNotCov (eS sa.1))
      calc
        ∑ sa, (stateActionPMF b₀_sp P_sp r_sp (fun s ↦ Z₂ s.2) π_sp t sa).toReal * rObs sa.1 sa.2
          ≤ ∑ sa, (stateActionPMF b₀_sp P_sp r_sp (fun s ↦ Z₂ s.2) π_sp t sa).toReal *
              ((k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R) :=
            Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left (hpt sa) ENNReal.toReal_nonneg
        _ = (k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    exact (evalPolicyReturn_le_two_step_geom b₀_sp P_sp r_sp rObs (fun s ↦ Z₂ s.2)
      hγ₀ hγ₁ π_sp hstep0 hstep_all).trans_eq (by ring)
  have hUnobs_bound :
      evalPolicyReturn b₀_sp P_sp r_sp rUnobs (fun s ↦ Z₂ s.2) γ π_sp ≤ 0 := by
    let rSingle : U → (U → GadgetVertex) × (Rem → GadgetVertex) →
        (U → Fin 3) × (Rem → Fin 3) → ℝ :=
      fun u s a ↦ gadgetReward R δ (s.1 u) (a.1 u) + M * (if s.1 u = .C then 1 else 0)
    have hrUnobs_le : ∀ s a, rUnobs s a ≤ ∑ u : U, rSingle u s a := by
      intro s a; dsimp only [rUnobs, rSingle]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hL1_eq :
          (∑ j ∈ Finset.univ \ C_obs,
            gadgetReward R δ (eS s (layer1Idx H L₃ j)) (eA a (layer1Idx H L₃ j))) =
          ∑ u : U, gadgetReward R δ (s.1 u) (a.1 u) := by
        let eU : U ≃ ↥(Finset.univ \ C_obs) :=
          { toFun := fun u ↦ ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hmem ↦ u.2 (mem_observedLayer1Sets_iff.mp hmem)⟩⟩
            invFun := fun j ↦ ⟨j.1, fun hmem ↦
              (Finset.mem_sdiff.mp j.2).2 (mem_observedLayer1Sets_iff.mpr hmem)⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        rw [← Finset.sum_coe_sort (Finset.univ \ C_obs)]
        refine (Fintype.sum_equiv eU _ _ fun u ↦ ?_).symm
        have hs_u : eS s (coordSplitEquiv H L₃ Γ (.inl u)) = s.1 u :=
          funSplitEquiv_apply_inl (coordSplitEquiv H L₃ Γ) GadgetVertex s u
        have ha_u : eA a (coordSplitEquiv H L₃ Γ (.inl u)) = a.1 u :=
          funSplitEquiv_apply_inl (coordSplitEquiv H L₃ Γ) (Fin 3) a u
        dsimp only [eU, Equiv.coe_fn_mk]
        change gadgetReward R δ (s.1 u) (a.1 u) =
          gadgetReward R δ (eS s (coordSplitEquiv H L₃ Γ (.inl u)))
            (eA a (coordSplitEquiv H L₃ Γ (.inl u)))
        rw [hs_u, ha_u]
      rw [hL1_eq, add_assoc]
      refine add_le_add le_rfl ?_
      by_cases hexC : ∃ u : U, s.1 u = .C
      · obtain ⟨u₀, hu₀⟩ := hexC
        have h1_le : (1 : ℝ) ≤ ∑ u : U, if s.1 u = .C then (1 : ℝ) else 0 := by
          calc
            (1 : ℝ) = if s.1 u₀ = .C then (1 : ℝ) else 0 := by simp [hu₀]
            _ ≤ ∑ u : U, if s.1 u = .C then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun u : U ↦ if s.1 u = .C then (1 : ℝ) else 0)
                (fun u _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ u₀)
        have hL23_le :
            (∑ v ∈ Finset.univ \ cov, reductionLayer2Reward H L₃ R (eS s) v) +
              (L₃ : ℝ) * reductionLayer3Reward H L₃ w₃ (eS s) ≤ M := by
          dsimp only [M]
          refine add_le_add ?_ ?_
          · calc
              ∑ v ∈ Finset.univ \ cov, reductionLayer2Reward H L₃ R (eS s) v
                ≤ ∑ _v ∈ Finset.univ \ cov, R := Finset.sum_le_sum fun v _ ↦ by
                  rw [reductionLayer2Reward_eq_ite]; split_ifs <;> [exact le_rfl; exact hR.le]
              _ = ((Finset.univ \ cov).card : ℝ) * R := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (H.numElems : ℝ) * R := mul_le_mul_of_nonneg_right
                (by
                  have hcard_le : (Finset.univ \ cov).card ≤ H.numElems := by
                    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ cov)
                  exact_mod_cast hcard_le) hR.le
          · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L₃)
            rw [reductionLayer3Reward_eq_ite]; split_ifs <;> [exact le_rfl; exact hw₃]
        exact hL23_le.trans (by nlinarith)
      · push Not at hexC
        have hnotC_out : ∀ j ∉ C_obs, eS s (layer1Idx H L₃ j) ≠ .C := fun j hj ↦ by
          have hjΓ : layer1Idx H L₃ j ∉ Γ := fun hmem ↦ hj (mem_observedLayer1Sets_iff.mpr hmem)
          have hval : eS s (coordSplitEquiv H L₃ Γ (.inl ⟨j, hjΓ⟩)) = s.1 ⟨j, hjΓ⟩ :=
            funSplitEquiv_apply_inl (coordSplitEquiv H L₃ Γ) GadgetVertex s ⟨j, hjΓ⟩
          change eS s (coordSplitEquiv H L₃ Γ (.inl ⟨j, hjΓ⟩)) ≠ .C
          rw [hval]; exact hexC ⟨j, hjΓ⟩
        have hL2_zero : ∀ v ∈ Finset.univ \ cov, reductionLayer2Reward H L₃ R (eS s) v = 0 := by
          intro v hv; rw [reductionLayer2Reward_eq_ite]
          refine ite_eq_right_iff.mpr fun ⟨j, hjv, hjC⟩ ↦ False.elim ?_
          by_cases hj : j ∈ C_obs
          · exact (Finset.mem_sdiff.mp hv).2 (mem_coveredElems_iff.mpr ⟨j, hj, hjv⟩)
          · exact hnotC_out j hj hjC
        have hL3_zero : reductionLayer3Reward H L₃ w₃ (eS s) = 0 := by
          obtain ⟨v₀, hv₀⟩ := exists_uncovered_of_not_isCover hNotCov
          rw [reductionLayer3Reward_eq_ite]
          refine ite_eq_right_iff.mpr fun hall ↦ False.elim ?_
          obtain ⟨j, hjv, hjC⟩ := hall v₀
          by_cases hj : j ∈ C_obs
          · exact hv₀ j hj hjv
          · exact hnotC_out j hj hjC
        rw [Finset.sum_eq_zero hL2_zero, hL3_zero, mul_zero, zero_add]
        exact mul_nonneg hM_nonneg (Finset.sum_nonneg fun u _ ↦ by split_ifs <;> norm_num)
    refine (evalPolicyReturn_le_of_le b₀_sp P_sp r_sp rUnobs (fun s a ↦ ∑ u : U, rSingle u s a)
      (fun s ↦ Z₂ s.2) hγ₀ hγ₁ π_sp hrUnobs_le).trans ?_
    rw [evalPolicyReturn_sum b₀_sp P_sp r_sp rSingle (fun s ↦ Z₂ s.2) hγ₀ hγ₁ π_sp]
    exact Finset.sum_nonpos fun u₀ _ ↦
      sensor_single_unobs_coord_le_zero H hR hγ₀ hγ₁ L₃ hw₃ hpos hslack Γ π_sp u₀
  linarith

/-- Pointwise NO-instance upper bound on `reductionSensorProblem.optReturn Γ` whenever `Γ.card ≤ k`
and the gamble slack bound `2 * (n * R + L₃ * w₃) ≤ (1 + δ) * R` holds (`Theorem 1`,
`Section 3.1`, `main.tex:369–376`). -/
theorem reductionSensor_optReturn_le_of_not_cover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k)
    (hslack : 2 * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) ≤ (1 + δ) * R)
    {Γ : Finset (Fin (reductionNumVars H L₃))} (hΓcard : Γ.card ≤ k) :
    (reductionSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn Γ ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) :=
  reductionSensor_optReturn_le_of_not_isCover H hR hγ₀ hγ₁ L₃ hw₃ k hslack hΓcard
    (fun hcov ↦ hNoCover ⟨_, hcov, (observedLayer1Sets_card_le H L₃ Γ).trans hΓcard⟩)

/-- NO-instance soundness upper bound for `reductionSensorProblem` (`Theorem 1`, `Section 3.1`,
`main.tex:369–376`). -/
theorem reductionSensor_optBudgetedReturn_le_of_not_cover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k)
    (hslack : 2 * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) ≤ (1 + δ) * R) :
    (reductionSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optBudgetedReturn ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) := by
  rw [SensorSelectionProblem.optBudgetedReturn_le_iff]
  intro Γ hΓ
  have hcard : Γ.card ≤ k := ((reductionSensor_isFeasible_iff H R δ γ hγ₀ hγ₁ L₃ w₃ k Γ).mp hΓ).2
  exact reductionSensor_optReturn_le_of_not_cover H hR hγ₀ hγ₁ L₃ hw₃ k hNoCover hslack hcard

/-- NO-instance soundness upper bound for `reductionUniformSensorProblem` (`Theorem 1` uniform-cost
variant, `Section 3.1`, `main.tex:369–376`). -/
theorem reductionUniformSensor_optBudgetedReturn_le_of_not_cover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃) (k : ℕ)
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k)
    (hslack : 2 * ((H.numElems : ℝ) * R + (L₃ : ℝ) * w₃) ≤ (1 + δ) * R) :
    (reductionUniformSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optBudgetedReturn ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) := by
  rw [SensorSelectionProblem.optBudgetedReturn_le_iff]
  intro Γ hΓ
  have hcard : Γ.card ≤ k :=
    (reductionUniformSensor_isFeasible_iff H R δ γ hγ₀ hγ₁ L₃ w₃ k Γ).mp hΓ
  exact (reductionUniformSensor_optReturn_eq H R δ γ hγ₀ hγ₁ L₃ w₃ k Γ).trans_le
    (reductionSensor_optReturn_le_of_not_cover H hR hγ₀ hγ₁ L₃ hw₃ k hNoCover hslack hcard)

/-! ### Section 4: NO-Instance Soundness for `fMDP-AS` (`Theorem 2`, `main.tex:606–609`) -/

private def actEmbed (H : SetCoverInstance) (L₃ : ℕ)
    (ϒ : Finset (Fin (reductionNumVars H L₃)))
    (a : ∀ _j : ϒ, Fin 3) (i : Fin (reductionNumVars H L₃)) : Fin 3 :=
  if hi : i ∈ ϒ then a ⟨i, hi⟩ else 0

private lemma actEmbed_not_mem {H : SetCoverInstance} {L₃ : ℕ}
    {ϒ : Finset (Fin (reductionNumVars H L₃))}
    (a : ∀ _j : ϒ, Fin 3) {i : Fin (reductionNumVars H L₃)} (hi : i ∉ ϒ) :
    actEmbed H L₃ ϒ a i = 0 := by
  unfold actEmbed
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hi

private lemma actuator_unselected_layer1_safe (H : SetCoverInstance) (R δ : ℝ) (L₃ : ℕ) (w₃ : ℝ)
    (ϒ : Finset (Fin (reductionNumVars H L₃)))
    (π : RandHistoryPolicy (∀ _j : ϒ, Fin 3) (Fin (reductionNumVars H L₃) → GadgetVertex)) :
    ∀ (t : ℕ) (sh : (Fin (reductionNumVars H L₃) → GadgetVertex) ×
      ObsHistory (∀ _j : ϒ, Fin 3) (Fin (reductionNumVars H L₃) → GadgetVertex) t),
      sh ∈ (stateHistoryPMF
        (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
        (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
        PMF.pure π t).support →
      ∀ j : Fin H.numSets, layer1Idx H L₃ j ∉ ϒ → (sh.1 (layer1Idx H L₃ j)).IsSafe
  | 0, sh, hsh, j, hj => by
    rw [stateHistoryPMF_zero] at hsh
    obtain ⟨s₀, hs₀, hpure⟩ := exists_mem_support_of_mem_support_bind hsh
    rw [PMF.pure_map, PMF.mem_support_pure_iff] at hpure; subst hpure
    rw [PMF.mem_support_pure_iff] at hs₀; subst hs₀
    exact GadgetVertex.isSafe_A
  | t + 1, sh', hsh', j, hj => by
    rw [stateHistoryPMF_succ] at hsh'
    obtain ⟨sh, hsh, ha⟩ := exists_mem_support_of_mem_support_bind hsh'
    obtain ⟨a, _, hs⟩ := exists_mem_support_of_mem_support_bind ha
    obtain ⟨s', hs', hpure⟩ := exists_mem_support_of_mem_support_bind hs
    rw [PMF.pure_map, PMF.mem_support_pure_iff] at hpure; subst hpure
    have hsafe_prev := actuator_unselected_layer1_safe H R δ L₃ w₃ ϒ π t sh hsh j hj
    have hs'_j : s' (layer1Idx H L₃ j) ∈
        (gadgetTransition (sh.1 (layer1Idx H L₃ j)) 0).support := by
      rw [← actEmbed_not_mem a hj]
      exact (mem_support_piPMF_iff _ s').mp hs' (layer1Idx H L₃ j)
    cases hval : sh.1 (layer1Idx H L₃ j) with
    | A => rw [hval, gadgetTransition_A_zero, mem_support_halfAB_iff] at hs'_j; exact hs'_j
    | B => rw [hval, gadgetTransition_B_zero, mem_support_halfAB_iff] at hs'_j; exact hs'_j
    | C => rw [hval] at hsafe_prev; exact absurd hsafe_prev GadgetVertex.not_isSafe_C
    | D => rw [hval] at hsafe_prev; exact absurd hsafe_prev GadgetVertex.not_isSafe_D

private lemma actuator_step0_le (H : SetCoverInstance) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (L₃ : ℕ) (w₃ : ℝ) (k : ℕ)
    {ϒ : Finset (Fin (reductionNumVars H L₃))} (hϒcard : ϒ.card ≤ k)
    (hNotCov : ¬ H.IsCover (observedLayer1Sets H L₃ ϒ))
    (π : RandHistoryPolicy (∀ _j : ϒ, Fin 3) (Fin (reductionNumVars H L₃) → GadgetVertex)) :
    evalStepReward
      (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
      (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
      (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
      (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
      PMF.pure π 0 ≤ (k : ℝ) * R := by
  let C_act := observedLayer1Sets H L₃ ϒ
  have hC_card : C_act.card ≤ k := (observedLayer1Sets_card_le H L₃ ϒ).trans hϒcard
  rw [evalStepReward_def, stateActionPMF_zero]
  have hpt : ∀ sa : (Fin (reductionNumVars H L₃) → GadgetVertex) × (∀ _j : ϒ, Fin 3),
      (((PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A).bind fun s₀ ↦
          (PMF.pure s₀).bind fun o₀ ↦ (π 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal *
        reductionReward H L₃ R δ w₃ sa.1 (actEmbed H L₃ ϒ sa.2) ≤
      (((PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A).bind fun s₀ ↦
          (PMF.pure s₀).bind fun o₀ ↦
            (π 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal * ((k : ℝ) * R) := by
    intro sa
    by_cases hsupp : sa ∈
        ((PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A).bind fun s₀ ↦
          (PMF.pure s₀).bind fun o₀ ↦ (π 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)).support
    · obtain ⟨s₀, hs₀, ho⟩ := exists_mem_support_of_mem_support_bind hsupp
      obtain ⟨o₀, _, ha⟩ := exists_mem_support_of_mem_support_bind ho
      obtain ⟨a₀, _, hp⟩ := exists_mem_support_of_mem_support_bind ha
      dsimp only [Function.comp_apply] at hp
      rw [PMF.mem_support_pure_iff] at hp; subst hp
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hs_safe : ∀ j : Fin H.numSets, (s₀ (layer1Idx H L₃ j)).IsSafe := by
        rw [PMF.mem_support_pure_iff] at hs₀
        intro j
        rw [hs₀]
        exact GadgetVertex.isSafe_A
      have hL3_zero : reductionLayer3Reward H L₃ w₃ s₀ = 0 :=
        reductionLayer3Reward_eq_zero_of_not_isCover w₃ hNotCov fun j _ ↦ hs_safe j
      rw [reductionReward_def,
        Finset.sum_eq_zero fun v _ ↦ layer2Reward_eq_zero_of_all_safe R hs_safe v,
        hL3_zero, mul_zero, add_zero, add_zero, ← Finset.sum_sdiff (Finset.subset_univ C_act)]
      have hunact_zero :
          (∑ j ∈ Finset.univ \ C_act,
            gadgetReward R δ (s₀ (layer1Idx H L₃ j)) (actEmbed H L₃ ϒ a₀ (layer1Idx H L₃ j))) =
          0 := Finset.sum_eq_zero fun j hj ↦ by
        have hjϒ : layer1Idx H L₃ j ∉ ϒ := fun hmem ↦
          (Finset.mem_sdiff.mp hj).2 (mem_observedLayer1Sets_iff.mpr hmem)
        rw [actEmbed_not_mem a₀ hjϒ]; exact gadgetReward_safe_zero R δ (hs_safe j)
      rw [hunact_zero, zero_add]
      exact layer1_sub_sum_le hR.le hδ hC_card s₀ (actEmbed H L₃ ϒ a₀)
    · have h0 := not_not.mp ((PMF.mem_support_iff _ sa).not.mp hsupp)
      rw [h0]; simp
  calc
    ∑ sa, (((PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A).bind fun s₀ ↦
        (PMF.pure s₀).bind fun o₀ ↦ (π 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal *
        reductionReward H L₃ R δ w₃ sa.1 (actEmbed H L₃ ϒ sa.2)
      ≤ ∑ sa, (((PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A).bind fun s₀ ↦
          (PMF.pure s₀).bind fun o₀ ↦
            (π 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀)) sa).toReal * ((k : ℝ) * R) :=
        Finset.sum_le_sum fun sa _ ↦ hpt sa
    _ = (k : ℝ) * R := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma actuator_step_le (H : SetCoverInstance) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (L₃ : ℕ) (w₃ : ℝ) (k : ℕ)
    {ϒ : Finset (Fin (reductionNumVars H L₃))} (hϒcard : ϒ.card ≤ k)
    (hNotCov : ¬ H.IsCover (observedLayer1Sets H L₃ ϒ))
    (π : RandHistoryPolicy (∀ _j : ϒ, Fin 3) (Fin (reductionNumVars H L₃) → GadgetVertex))
    (t : ℕ) :
    evalStepReward
      (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
      (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
      (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
      (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
      PMF.pure π t ≤
      (k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R := by
  let C_act := observedLayer1Sets H L₃ ϒ
  have hC_card : C_act.card ≤ k := (observedLayer1Sets_card_le H L₃ ϒ).trans hϒcard
  let cov := coveredElems H C_act
  rw [evalStepReward_def]
  have hpt : ∀ sa : (Fin (reductionNumVars H L₃) → GadgetVertex) × (∀ _j : ϒ, Fin 3),
      (stateActionPMF
        (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
        (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
        PMF.pure π t sa).toReal *
        reductionReward H L₃ R δ w₃ sa.1 (actEmbed H L₃ ϒ sa.2) ≤
      (stateActionPMF
        (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
        (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
        PMF.pure π t sa).toReal *
        ((k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R) := by
    intro sa
    by_cases hsupp : sa ∈ (stateActionPMF
        (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
        (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
        PMF.pure π t).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hsafe_out : ∀ j ∉ C_act, (sa.1 (layer1Idx H L₃ j)).IsSafe := fun j hj ↦ by
        have hjϒ : layer1Idx H L₃ j ∉ ϒ := fun hmem ↦ hj (mem_observedLayer1Sets_iff.mpr hmem)
        rw [stateActionPMF_def] at hsupp
        obtain ⟨sh, hsh, hmap⟩ := exists_mem_support_of_mem_support_bind hsupp
        obtain ⟨a, _, hp⟩ := exists_mem_support_of_mem_support_bind hmap
        dsimp only [Function.comp_apply] at hp
        rw [PMF.mem_support_pure_iff] at hp
        have hfst : sh.1 = sa.1 := (congrArg Prod.fst hp).symm
        rw [← hfst]
        exact actuator_unselected_layer1_safe H R δ L₃ w₃ ϒ π t sh hsh j hjϒ
      rw [reductionReward_def,
        reductionLayer3Reward_eq_zero_of_not_isCover w₃ hNotCov hsafe_out, mul_zero,
        add_zero, ← Finset.sum_sdiff (Finset.subset_univ C_act),
        ← Finset.sum_sdiff (Finset.subset_univ cov)]
      have hunact_zero :
          (∑ j ∈ Finset.univ \ C_act,
            gadgetReward R δ (sa.1 (layer1Idx H L₃ j)) (actEmbed H L₃ ϒ sa.2 (layer1Idx H L₃ j))) =
          0 := Finset.sum_eq_zero fun j hj ↦ by
        have hjϒ : layer1Idx H L₃ j ∉ ϒ := fun hmem ↦
          (Finset.mem_sdiff.mp hj).2 (mem_observedLayer1Sets_iff.mpr hmem)
        rw [actEmbed_not_mem sa.2 hjϒ]
        exact gadgetReward_safe_zero R δ (hsafe_out j (Finset.mem_sdiff.mp hj).2)
      have huncov_zero :
          (∑ v ∈ Finset.univ \ cov, reductionLayer2Reward H L₃ R sa.1 v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦
          reductionLayer2Reward_eq_zero_of_not_mem_coveredElems R
            (Finset.mem_sdiff.mp hv).2 hsafe_out
      rw [hunact_zero, zero_add, huncov_zero, zero_add]
      exact add_le_add (layer1_sub_sum_le hR.le hδ hC_card sa.1 (actEmbed H L₃ ϒ sa.2))
        (layer2_sub_sum_le hR.le hNotCov sa.1)
    · have h0 := not_not.mp ((PMF.mem_support_iff _ sa).not.mp hsupp)
      rw [h0]; simp
  calc
    ∑ sa, (stateActionPMF
        (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
        (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
        (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
        PMF.pure π t sa).toReal *
        reductionReward H L₃ R δ w₃ sa.1 (actEmbed H L₃ ϒ sa.2)
      ≤ ∑ sa, (stateActionPMF
          (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
          (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
          (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
          PMF.pure π t sa).toReal *
          ((k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R) :=
        Finset.sum_le_sum fun sa _ ↦ hpt sa
    _ = (k : ℝ) * R + ((H.numElems - 1 : ℕ) : ℝ) * R := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Pointwise upper bound on `reductionActuatorProblem.optReturn ϒ` whenever `ϒ.card ≤ k` and
`observedLayer1Sets H L₃ ϒ` is not a set cover of `H`, starting from $s_0 = A$ (`Theorem 2`,
`Appendix B.2`, `main.tex:606–609`). -/
theorem reductionActuator_optReturn_le_of_not_isCover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (_hw₃ : 0 ≤ w₃)
    (k : ℕ)
    {ϒ : Finset (Fin (reductionNumVars H L₃))} (hϒcard : ϒ.card ≤ k)
    (hNotCov : ¬ H.IsCover (observedLayer1Sets H L₃ ϒ)) :
    (reductionActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn ϒ ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) := by
  change optPolicyReturn
    (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
    (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
    (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
    PMF.pure γ ≤ _
  rw [optPolicyReturn_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  dsimp only
  rw [← evalPolicyReturn_self]
  exact (evalPolicyReturn_le_two_step_geom
    (PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A)
    (fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (actEmbed H L₃ ϒ a i))
    (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
    (fun s a ↦ reductionReward H L₃ R δ w₃ s (actEmbed H L₃ ϒ a))
    PMF.pure hγ₀ hγ₁ π
    (actuator_step0_le H hR hδ L₃ w₃ k hϒcard hNotCov π)
    (actuator_step_le H hR hδ L₃ w₃ k hϒcard hNotCov π)).trans_eq (by ring)

/-- Pointwise NO-instance upper bound on `reductionActuatorProblem.optReturn ϒ` whenever
`ϒ.card ≤ k`, starting from $s_0 = A$ (`Theorem 2`, `Appendix B.2`, `main.tex:606–609`). -/
theorem reductionActuator_optReturn_le_of_not_cover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃)
    (k : ℕ)
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k)
    {ϒ : Finset (Fin (reductionNumVars H L₃))} (hϒcard : ϒ.card ≤ k) :
    (reductionActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn ϒ ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) :=
  reductionActuator_optReturn_le_of_not_isCover H hR hδ hγ₀ hγ₁ L₃ hw₃ k hϒcard
    (fun hcov ↦ hNoCover ⟨_, hcov, (observedLayer1Sets_card_le H L₃ ϒ).trans hϒcard⟩)

/-- NO-instance soundness upper bound for `reductionActuatorProblem` starting from $s_0 = A$
(`Theorem 2`, `Appendix B.2`, `main.tex:606–609`). -/
theorem reductionActuator_optBudgetedReturn_le_of_not_cover (H : SetCoverInstance) {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ} (hw₃ : 0 ≤ w₃)
    (k : ℕ)
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k) :
    (reductionActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optBudgetedReturn ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) := by
  rw [ActuatorSelectionProblem.optBudgetedReturn_le_iff]
  intro ϒ hϒ
  have hcard : ϒ.card ≤ k :=
    ((reductionActuator_isFeasible_iff H R δ γ hγ₀ hγ₁ L₃ w₃ k ϒ).mp hϒ).2
  exact reductionActuator_optReturn_le_of_not_cover H hR hδ hγ₀ hγ₁ L₃ hw₃ k hNoCover hcard

/-- NO-instance soundness upper bound for `reductionUniformActuatorProblem` (`Theorem 2`
uniform-cost variant, `Appendix B.2`, `main.tex:606–609`). -/
theorem reductionUniformActuator_optBudgetedReturn_le_of_not_cover (H : SetCoverInstance)
    {R δ γ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) {w₃ : ℝ}
    (hw₃ : 0 ≤ w₃) (k : ℕ)
    (hNoCover : ¬ ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card ≤ k) :
    (reductionUniformActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optBudgetedReturn ≤
      ((k : ℝ) * R + γ * ((H.numElems - 1 : ℕ) : ℝ) * R) / (1 - γ) := by
  rw [ActuatorSelectionProblem.optBudgetedReturn_le_iff]
  intro ϒ hϒ
  have hcard : ϒ.card ≤ k :=
    (reductionUniformActuator_isFeasible_iff H R δ γ hγ₀ hγ₁ L₃ w₃ k ϒ).mp hϒ
  exact (reductionUniformActuator_optReturn_eq H R δ γ hγ₀ hγ₁ L₃ w₃ k ϒ).trans_le
    (reductionActuator_optReturn_le_of_not_cover H hR hδ hγ₀ hγ₁ L₃ hw₃ k hNoCover hcard)

end Papers.arxiv_2407_07310
