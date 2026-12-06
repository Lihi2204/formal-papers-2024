module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Nian Si, Shengbo
   Wang, "Dynamic Programming-Compatible Uncertainty Sets in Robust Markov Decision Processes",
   arXiv:2411.08435, https://arxiv.org/abs/2411.08435, DOI:
   https://doi.org/10.1287/moor.2024.0760. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RobustMDP.Duality

/-!
# Weak DP-Compatibility, Minimax Strong Duality, and History-Dependent Equivalence

Formalization of Section 4.1 (`sec:weak sDPcomp`, `sec:implications of ddp - srec`),
Section 4.2 (`sec:weak ssp - sarec`), Section 5 (`sec:discussion`), and
Appendices C, D, and F (`app:fixed point iteration`,
`app:proof duality implies opt stationary policies`,
`app:proof th:adv DPP, feasible upi, adv SSP equivalent - rsa - sarec`) of
Julien Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets
in Robust Markov Decision Processes* (`arXiv:2411.08435`,
`moor_arxiv.tex`), proved under standard Lean axioms over
`PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,History,Duality}`.

## Main declarations (in `Papers.arxiv_2411_08435`)

- Assumption 1 & Definition 2: `rewardIndepOfNextState_iff`,
  `isWeaklySDPCompatible_iff_isStateActionReward`, `isWeaklySDPCompatible_iff_rmdpExpectedReturn`,
  `isWeaklySADPCompatible_iff_isStateActionReward`,
  `isWeaklySADPCompatible_iff_rmdpExpectedReturn`.
- Weak `s`-DP-compatibility equivalence: `weak_s_dp_compatibility_tfae`,
  `isWeaklySDPCompatible_iff_feasible_rmdpSValue`, `feasible_rmdpSValue_iff_hasWeakSSSP`,
  `isWeaklySDPCompatible_iff_hasWeakSSSP`.
- Rectangular-extension policy evaluation & value iteration bounds:
  `sInf_rmdpExpectedReturn_eq_sRectExt_of_isWeaklySDPCompatible`,
  `aposteriori_stopping_bound_contractingWith`,
  `aposteriori_stopping_bound_contractingWith_zero`,
  `dist_iterate_succ_fixedPoint_le_geometric`, `exists_iterate_dist_le_eps`.
- Stationary max--min, strong duality, and stationary optimal policies:
  `maxmin_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible`,
  `stationaryPolicy_optimal_of_rmdpSValue_eq_rmdpSOptValue_of_isWeaklySDPCompatible`,
  `exists_stationaryPolicy_maxmin_optimal_forall_probDist_of_isWeaklySDPCompatible`,
  `stationary_optimal_of_strong_duality`, `strong_duality_of_isWeaklySDPCompatible`,
  `exists_stationary_optimal_of_isWeaklySDPCompatible`.
- Finite-horizon equivalence, history-dependent adversaries, weak `sa`-compatibility & Section 5:
  `finiteHorizonValue`, `finiteHorizonExpectedReturn`,
  `finiteHorizonValue_eq_rmdpHistValue_augmented`,
  `sInf_histAdversarySet_eq_sInf_stationary_of_isWeaklySDPCompatible`,
  `sSup_histPolicySet_sInf_histAdversarySet_eq_stationary_of_isWeaklySDPCompatible`,
  `weak_sa_dp_compatibility_tfae`,
  `exists_detStationaryPolicy_optimal_forall_probDist_of_isWeaklySADPCompatible`,
  `hasWeakSSSP_iff_rmdpSBellmanOp_mem_range`, `hasWeakSASSP_iff_rmdpSABellmanOp_mem_range`.
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators NNReal
open Finset ProbabilityTheory

private lemma tfae_triple_of_true {P Q R : Prop} (hP : P) (hQ : Q) (hR : R) :
    List.TFAE [P, Q, R] := by
  tfae_have 1 → 2 := fun _ ↦ hQ; tfae_have 2 → 3 := fun _ ↦ hR; tfae_have 3 → 1 := fun _ ↦ hP
  tfae_finish

/-! ### 1. State-Action Reward Assumption and Weak DP-Compatibility -/

section WeakDefinitions
variable {S A : Type*}

/-- Rewards are independent of the next state if and only if they factor through a
state-action reward function `r₀ : S → A → ℝ`. -/
theorem rewardIndepOfNextState_iff {r : S → A → S → ℝ} :
    (∀ s a s' s'', r s a s' = r s a s'') ↔ ∃ r₀ : S → A → ℝ, r = stateActionReward r₀ := by
  rw [← isStateActionReward_iff, isStateActionReward_iff_exists]

variable [Fintype S] [Fintype A]

/-- Characterization of weak `s`-DP-compatibility over all next-state-independent reward tensors.
-/
theorem isWeaklySDPCompatible_iff_isStateActionReward {Ps : Set (S → A → S → ℝ)} :
    IsWeaklySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → (∀ s a s' s'', r s a s' = r s a s'') →
          0 ≤ γ → γ < 1 → IsProbDist μ →
            sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
              ∑ s, μ s * rmdpSValue Ps r γ π s := by
  simpa only [isStateActionReward_iff] using
    (isWeaklySDPCompatible_iff_forall_isStateActionReward (Ps := Ps))

/-- On a nonempty compact MDP kernel set, weak `s`-DP-compatibility holds iff the attained minimum
expected return over `Ps` equals `∑ s, μ s * rmdpSValue Ps (stateActionReward r₀) γ π s`. -/
theorem isWeaklySDPCompatible_iff_rmdpExpectedReturn {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsWeaklySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          ∃ P ∈ Ps,
            IsMinOn (fun Q ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π Q s) Ps P ∧
            ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s =
              ∑ s, μ s * rmdpSValue Ps (stateActionReward r₀) γ π s := by
  rw [isWeaklySDPCompatible_iff]
  refine forall₄_congr fun π r₀ γ μ ↦ imp_congr_right fun hπ ↦ imp_congr_right fun hγ₀ ↦
    imp_congr_right fun hγ₁ ↦ imp_congr_right fun _ ↦ ?_
  have hcont : ContinuousOn
      (fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) Ps :=
    (continuousOn_sum_mul_rmdpNominalValue (stateActionReward r₀) hπ hγ₀ hγ₁ μ).mono
      (isMDPKernelSet_iff_subset.mp hPs)
  obtain ⟨P, hP, hmin⟩ := hc.exists_isMinOn hPs_ne hcont
  have hsInf : ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s =
      sInf ((fun Q ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π Q s) '' Ps) :=
    le_antisymm (le_csInf (hPs_ne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hmin hQ))
      (csInf_le (bddBelow_image_sum_mul_rmdpNominalValue hPs _ hπ hγ₀ hγ₁ μ) ⟨P, hP, rfl⟩)
  exact ⟨fun hEq ↦ ⟨P, hP, hmin, hsInf.trans hEq⟩, fun ⟨Q, hQ, hQmin, hQeq⟩ ↦
    hsInf.symm.trans ((le_antisymm (hQmin hP) (hmin hQ)).symm.trans hQeq)⟩

/-- Characterization of weak `(s, a)`-DP-compatibility over all next-state-independent reward
tensors. -/
theorem isWeaklySADPCompatible_iff_isStateActionReward {Ps : Set (S → A → S → ℝ)} :
    IsWeaklySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → (∀ s a s' s'', r s a s' = r s a s'') →
          0 ≤ γ → γ < 1 → IsProbDist μ →
            sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
              ∑ s, μ s * rmdpSAValue Ps r γ π s := by
  simpa only [isStateActionReward_iff] using
    (isWeaklySADPCompatible_iff_forall_isStateActionReward (Ps := Ps))

/-- On a nonempty compact MDP kernel set, weak `(s, a)`-DP-compatibility holds iff the attained
minimum expected return over `Ps` equals `∑ s, μ s * rmdpSAValue Ps (stateActionReward r₀) γ π s`.
-/
theorem isWeaklySADPCompatible_iff_rmdpExpectedReturn {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsWeaklySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          ∃ P ∈ Ps,
            IsMinOn (fun Q ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π Q s) Ps P ∧
            ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s =
              ∑ s, μ s * rmdpSAValue Ps (stateActionReward r₀) γ π s := by
  rw [isWeaklySADPCompatible_iff]
  refine forall₄_congr fun π r₀ γ μ ↦ imp_congr_right fun hπ ↦ imp_congr_right fun hγ₀ ↦
    imp_congr_right fun hγ₁ ↦ imp_congr_right fun _ ↦ ?_
  have hcont : ContinuousOn
      (fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) Ps :=
    (continuousOn_sum_mul_rmdpNominalValue (stateActionReward r₀) hπ hγ₀ hγ₁ μ).mono
      (isMDPKernelSet_iff_subset.mp hPs)
  obtain ⟨P, hP, hmin⟩ := hc.exists_isMinOn hPs_ne hcont
  have hsInf : ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s =
      sInf ((fun Q ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π Q s) '' Ps) :=
    le_antisymm (le_csInf (hPs_ne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hmin hQ))
      (csInf_le (bddBelow_image_sum_mul_rmdpNominalValue hPs _ hπ hγ₀ hγ₁ μ) ⟨P, hP, rfl⟩)
  exact ⟨fun hEq ↦ ⟨P, hP, hmin, hsInf.trans hEq⟩, fun ⟨Q, hQ, hQmin, hQeq⟩ ↦
    hsInf.symm.trans ((le_antisymm (hQmin hP) (hmin hQ)).symm.trans hQeq)⟩

end WeakDefinitions

/-! ### 2. Weak `s`-DP-Compatibility, Value Feasibility, and Weak `s`-SSP -/

section WeakSDPCompatibility
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Equivalence of weak `s`-DP-compatibility, uniform `s`-value feasibility under state-action
rewards, and weak `s`-SSP for nonempty compact MDP kernel sets. -/
theorem weak_s_dp_compatibility_tfae {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsWeaklySDPCompatible Ps,
        ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
              rmdpSValue Ps (stateActionReward r₀) γ π,
        HasWeakSSSP Ps ] := by
  by_cases hS : Nonempty S
  · exact tfae_isWeaklySDPCompatible hPs_ne hc hPs
  · have : IsEmpty S := not_nonempty_iff.mp hS
    obtain ⟨P₀, hP₀⟩ := hPs_ne
    exact tfae_triple_of_true
      (fun _ _ _ _ _ _ _ hμ ↦ False.elim (hS hμ.nonempty))
      (fun _ _ _ _ _ _ ↦ ⟨P₀, hP₀, funext fun s ↦ isEmptyElim s⟩)
      (fun _ _ _ ↦ ⟨P₀, Set.mem_iInter.mpr fun s ↦ isEmptyElim s⟩)

/-- For nonempty compact MDP kernel sets, weak `s`-DP-compatibility holds iff `rmdpSValue` is
uniformly attained in `Ps` for every state-action reward. -/
theorem isWeaklySDPCompatible_iff_feasible_rmdpSValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsWeaklySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
            rmdpSValue Ps (stateActionReward r₀) γ π :=
  (weak_s_dp_compatibility_tfae hPs_ne hc hPs).out 1 2

/-- For nonempty compact MDP kernel sets, uniform feasibility of `rmdpSValue` under state-action
rewards holds iff weak `s`-SSP holds. -/
theorem feasible_rmdpSValue_iff_hasWeakSSSP {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    (∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
            rmdpSValue Ps (stateActionReward r₀) γ π) ↔
      HasWeakSSSP Ps :=
  (weak_s_dp_compatibility_tfae hPs_ne hc hPs).out 2 3

/-- For nonempty compact MDP kernel sets, weak `s`-DP-compatibility holds iff weak `s`-SSP holds.
-/
theorem isWeaklySDPCompatible_iff_hasWeakSSSP {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsWeaklySDPCompatible Ps ↔ HasWeakSSSP Ps :=
  (weak_s_dp_compatibility_tfae hPs_ne hc hPs).out 1 3

end WeakSDPCompatibility

/-! ### 3. Policy Evaluation over `sRectExt` and Fixed-Point Iteration Bounds -/

section PolicyEvaluationAndValueIteration

/-- Under weak `s`-DP-compatibility, worst-case policy evaluation over `Ps` coincides with
worst-case policy evaluation over the `s`-rectangular extension `sRectExt Ps`. -/
theorem sInf_rmdpExpectedReturn_eq_sRectExt_of_isWeaklySDPCompatible {S A : Type*} [Fintype S]
    [Fintype A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) ''
        sRectExt Ps) :=
  (hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ).trans
    (sum_mul_rmdpSValue_eq_sInf_sRectExt hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hπ hμ)

/-- A posteriori value-iteration stopping criterion for a contracting operator with positive
contraction factor `0 < K < 1`: if `dist (F^[t + 1] x₀) (F^[t] x₀) ≤ ε * (1 - K) / K`, then
`dist (F^[t + 1] x₀) (fixedPoint F hf) ≤ ε`. -/
theorem aposteriori_stopping_bound_contractingWith {α : Type*} [MetricSpace α] [Nonempty α]
    [CompleteSpace α] {K : ℝ≥0} {F : α → α} (hf : ContractingWith K F) (hK : 0 < (K : ℝ))
    (x₀ : α) (t : ℕ) {ε : ℝ}
    (hstop : dist (F^[t + 1] x₀) (F^[t] x₀) ≤ ε * (1 - (K : ℝ)) / (K : ℝ)) :
    dist (F^[t + 1] x₀) (hf.fixedPoint F) ≤ ε := by
  have hle := hf.dist_iterate_succ_fixedPoint_le x₀ t
  have hcoef : 0 ≤ (K : ℝ) / (1 - (K : ℝ)) := div_nonneg hK.le hf.one_sub_K_pos.le
  have h1K : (1 - (K : ℝ)) ≠ 0 := hf.one_sub_K_pos.ne'
  refine hle.trans ((mul_le_mul_of_nonneg_left hstop hcoef).trans_eq ?_)
  field_simp [hK.ne', h1K]

/-- When a contracting operator has contraction constant `K = 0`, every positive iterate equals its
unique fixed point. -/
theorem aposteriori_stopping_bound_contractingWith_zero {α : Type*} [MetricSpace α] [Nonempty α]
    [CompleteSpace α] {F : α → α} (hf : ContractingWith 0 F) (x₀ : α) (t : ℕ) :
    dist (F^[t + 1] x₀) (hf.fixedPoint F) = 0 := by
  have hle := hf.dist_iterate_succ_fixedPoint_le x₀ t
  simp only [NNReal.coe_zero, sub_zero, div_one, zero_mul] at hle
  exact le_antisymm hle dist_nonneg

/-- Geometric a priori error bound for fixed-point iteration:
`dist (F^[t + 1] x₀) x_* ≤ (K^(t + 1) / (1 - K)) * dist (F x₀) x₀`. -/
theorem dist_iterate_succ_fixedPoint_le_geometric {α : Type*} [MetricSpace α] [Nonempty α]
    [CompleteSpace α] {K : ℝ≥0} {F : α → α} (hf : ContractingWith K F) (x₀ : α) (t : ℕ) :
    dist (F^[t + 1] x₀) (hf.fixedPoint F) ≤
      ((K : ℝ) ^ (t + 1) / (1 - (K : ℝ))) * dist (F x₀) x₀ := by
  have h := hf.apriori_dist_iterate_fixedPoint_le x₀ (t + 1)
  rw [dist_comm x₀ (F x₀)] at h
  refine h.trans_eq ?_; ring

/-- Iteration complexity bound for fixed-point iteration of a contraction: for every `ε > 0`,
there exists an explicit horizon `T` (polynomial in `(1 - K)⁻¹` and logarithmic in
`ε⁻¹ * (1 - K)⁻¹` when `K > 0`) such that `dist (F^[t] x₀) (fixedPoint F hf) ≤ ε` for all
`t ≥ T`. -/
theorem exists_iterate_dist_le_eps {α : Type*} [MetricSpace α] [Nonempty α] [CompleteSpace α]
    {K : ℝ≥0} {F : α → α} (hf : ContractingWith K F) (x₀ : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ,
      (0 < (K : ℝ) →
        T ≤ Nat.ceil ((1 - (K : ℝ))⁻¹ *
          Real.log ((dist (F x₀) x₀ + 1) / (ε * (1 - (K : ℝ))))) + 1) ∧
      ∀ t : ℕ, T ≤ t → dist (F^[t] x₀) (hf.fixedPoint F) ≤ ε := by
  by_cases hK0 : (K : ℝ) = 0
  · refine ⟨1, fun hK ↦ (hK.ne' hK0).elim, fun t ht ↦ ?_⟩
    cases t with
    | zero => omega
    | succ m =>
        have hK_eq : K = 0 := NNReal.coe_injective hK0
        subst hK_eq
        simpa only [aposteriori_stopping_bound_contractingWith_zero] using hε.le
  · have hK_pos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
    have h1K : 0 < 1 - (K : ℝ) := hf.one_sub_K_pos
    let D : ℝ := dist (F x₀) x₀ + 1
    have hD : 1 ≤ D := by dsimp [D]; linarith [dist_nonneg (x := F x₀) (y := x₀)]
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
    let B : ℝ := (1 - (K : ℝ))⁻¹ * Real.log (D / (ε * (1 - (K : ℝ))))
    refine ⟨Nat.ceil B + 1, fun _ ↦ le_rfl, fun t ht ↦ ?_⟩
    cases t with
    | zero => omega
    | succ m =>
        have hmB : B ≤ (m : ℝ) :=
          (Nat.le_ceil B).trans (by exact_mod_cast Nat.succ_le_succ_iff.mp ht)
        have hlogK : Real.log (K : ℝ) ≤ -(1 - (K : ℝ)) := by
          linarith [Real.log_le_sub_one_of_pos hK_pos]
        have hpow_le : (K : ℝ) ^ m ≤ ε * (1 - (K : ℝ)) / D := by
          have hexp : (K : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (K : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK_pos, mul_comm]
          have harg : (m : ℝ) * Real.log (K : ℝ) ≤ Real.log (ε * (1 - (K : ℝ)) / D) := by
            have h1 : (m : ℝ) * Real.log (K : ℝ) ≤ -(m : ℝ) * (1 - (K : ℝ)) := by
              have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              nlinarith
            have h2 : Real.log (D / (ε * (1 - (K : ℝ)))) ≤ (m : ℝ) * (1 - (K : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_right hmB h1K.le
              dsimp only [B] at hmul
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ h1K.ne', one_mul] at hmul
              exact hmul
            have h3 : Real.log (ε * (1 - (K : ℝ)) / D) =
                -Real.log (D / (ε * (1 - (K : ℝ)))) := by
              rw [← Real.log_inv, inv_div]
            linarith
          rw [hexp]
          exact (Real.exp_le_exp.mpr harg).trans_eq
            (Real.exp_log (div_pos (mul_pos hε h1K) hD_pos))
        have hK_le_one : (K : ℝ) ≤ 1 := by linarith
        have hpow_succ : (K : ℝ) ^ (m + 1) ≤ (K : ℝ) ^ m := by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hK_pos.le m) hK_le_one
        have hgeom := dist_iterate_succ_fixedPoint_le_geometric hf x₀ m
        refine hgeom.trans ?_
        calc ((K : ℝ) ^ (m + 1) / (1 - (K : ℝ))) * dist (F x₀) x₀
            ≤ ((K : ℝ) ^ m / (1 - (K : ℝ))) * dist (F x₀) x₀ := by gcongr
          _ ≤ ((ε * (1 - (K : ℝ)) / D) / (1 - (K : ℝ))) * D := by
              gcongr
              dsimp [D]; linarith
          _ = ε := by field_simp [h1K.ne', hD_pos.ne']

section BellmanStopping
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Puterman a posteriori stopping criterion for value iteration of `rmdpSBellmanOp`. -/
theorem norm_iterate_succ_rmdpSBellmanOp_sub_rmdpSValue_le_eps {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v₀ : S → ℝ) (t : ℕ) {ε : ℝ}
    (hstop : ‖(rmdpSBellmanOp Ps r γ π)^[t + 1] v₀ - (rmdpSBellmanOp Ps r γ π)^[t] v₀‖ ≤
      ε * (1 - γ) / γ) :
    ‖(rmdpSBellmanOp Ps r γ π)^[t + 1] v₀ - rmdpSValue Ps r γ π‖ ≤ ε := by
  have h := norm_iterate_succ_rmdpSBellmanOp_sub_rmdpSValue_le hPs_ne hPs r hγ₀.le hγ₁ hπ v₀ t
  have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  refine h.trans
    ((mul_le_mul_of_nonneg_left hstop (div_nonneg hγ₀.le (sub_pos.mpr hγ₁).le)).trans_eq ?_)
  field_simp [hγ₀.ne', h1g]

/-- Puterman a posteriori stopping criterion for value iteration of `rmdpSABellmanOp`. -/
theorem norm_iterate_succ_rmdpSABellmanOp_sub_rmdpSAValue_le_eps {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v₀ : S → ℝ) (t : ℕ) {ε : ℝ}
    (hstop : ‖(rmdpSABellmanOp Ps r γ π)^[t + 1] v₀ - (rmdpSABellmanOp Ps r γ π)^[t] v₀‖ ≤
      ε * (1 - γ) / γ) :
    ‖(rmdpSABellmanOp Ps r γ π)^[t + 1] v₀ - rmdpSAValue Ps r γ π‖ ≤ ε := by
  have h := norm_iterate_succ_rmdpSABellmanOp_sub_rmdpSAValue_le hPs_ne hPs r hγ₀.le hγ₁ hπ v₀ t
  have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  refine h.trans
    ((mul_le_mul_of_nonneg_left hstop (div_nonneg hγ₀.le (sub_pos.mpr hγ₁).le)).trans_eq ?_)
  field_simp [hγ₀.ne', h1g]

/-- Puterman a posteriori stopping criterion for value iteration of `rmdpSOptBellmanOp`. -/
theorem norm_iterate_succ_rmdpSOptBellmanOp_sub_rmdpSOptValue_le_eps [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (v₀ : S → ℝ) (t : ℕ) {ε : ℝ}
    (hstop : ‖(rmdpSOptBellmanOp Ps r γ)^[t + 1] v₀ - (rmdpSOptBellmanOp Ps r γ)^[t] v₀‖ ≤
      ε * (1 - γ) / γ) :
    ‖(rmdpSOptBellmanOp Ps r γ)^[t + 1] v₀ - rmdpSOptValue Ps r γ‖ ≤ ε := by
  have h := norm_iterate_succ_rmdpSOptBellmanOp_sub_rmdpSOptValue_le hPs_ne hPs r hγ₀.le hγ₁ v₀ t
  have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  refine h.trans
    ((mul_le_mul_of_nonneg_left hstop (div_nonneg hγ₀.le (sub_pos.mpr hγ₁).le)).trans_eq ?_)
  field_simp [hγ₀.ne', h1g]

/-- Puterman a posteriori stopping criterion for value iteration of `rmdpSAOptBellmanOp`. -/
theorem norm_iterate_succ_rmdpSAOptBellmanOp_sub_rmdpSAOptValue_le_eps [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (v₀ : S → ℝ) (t : ℕ) {ε : ℝ}
    (hstop : ‖(rmdpSAOptBellmanOp Ps r γ)^[t + 1] v₀ - (rmdpSAOptBellmanOp Ps r γ)^[t] v₀‖ ≤
      ε * (1 - γ) / γ) :
    ‖(rmdpSAOptBellmanOp Ps r γ)^[t + 1] v₀ - rmdpSAOptValue Ps r γ‖ ≤ ε := by
  have h := norm_iterate_succ_rmdpSAOptBellmanOp_sub_rmdpSAOptValue_le hPs_ne hPs r hγ₀.le hγ₁ v₀ t
  have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  refine h.trans
    ((mul_le_mul_of_nonneg_left hstop (div_nonneg hγ₀.le (sub_pos.mpr hγ₁).le)).trans_eq ?_)
  field_simp [hγ₀.ne', h1g]

end BellmanStopping

end PolicyEvaluationAndValueIteration

/-! ### 4. Solving the Stationary Max--Min Problem under Weak `s`-DP-Compatibility -/

section StationaryMaxMin
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Under weak `s`-DP-compatibility, the stationary max--min robust expected return equals
`∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s`. -/
theorem maxmin_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
        stationaryPolicySet S A) =
      ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s :=
  sSup_sInf_eq_sum_mul_rmdpSOptValue hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hμ.nonneg
    fun π hπ ↦ hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ

/-- Any stationary policy `πstar` satisfying `rmdpSValue Ps (stateActionReward r₀) γ πstar =
rmdpSOptValue Ps (stateActionReward r₀) γ` attains the stationary max--min value under weak
`s`-DP-compatibility. -/
theorem stationaryPolicy_optimal_of_rmdpSValue_eq_rmdpSOptValue_of_isWeaklySDPCompatible
    [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {πstar : S → A → ℝ} (hπstar : IsStationaryPolicy πstar)
    (hval : rmdpSValue Ps (stateActionReward r₀) γ πstar =
      rmdpSOptValue Ps (stateActionReward r₀) γ)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    IsMaxOn (fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps))
        (stationaryPolicySet S A) πstar ∧
      sInf ((fun P ↦
          ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ πstar P s) '' Ps) =
        sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
          stationaryPolicySet S A) := by
  have hmax :=
    maxmin_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible hPs_ne hPs hCompat r₀ hγ₀
      hγ₁ hμ
  have hstar : sInf ((fun P ↦
      ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ πstar P s) '' Ps) =
      ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s := by
    rw [hCompat πstar r₀ γ μ hπstar hγ₀ hγ₁ hμ, hval]
  refine ⟨fun π hπ ↦ ?_, hstar.trans hmax.symm⟩
  rw [Set.mem_ofPred_eq]
  dsimp only
  have hπs := mem_stationaryPolicySet_iff.mp hπ
  rw [hCompat π r₀ γ μ hπs hγ₀ hγ₁ hμ, hstar]
  exact sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (rmdpSValue_le_rmdpSOptValue hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hπs s) (hμ.nonneg s)

/-- Under weak `s`-DP-compatibility, there exists a stationary policy `πstar ∈ Π_S` that solves
the stationary max--min problem simultaneously for every initial distribution `μ ∈ Δ(S)`. -/
theorem exists_stationaryPolicy_maxmin_optimal_forall_probDist_of_isWeaklySDPCompatible [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ πstar ∈ stationaryPolicySet S A,
      rmdpSValue Ps (stateActionReward r₀) γ πstar = rmdpSOptValue Ps (stateActionReward r₀) γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        IsMaxOn (fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps))
            (stationaryPolicySet S A) πstar ∧
          sInf ((fun P ↦
              ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ πstar P s) '' Ps) =
            sSup ((fun π ↦ sInf ((fun P ↦
              ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
              stationaryPolicySet S A) := by
  obtain ⟨πstar, hπstar, _, hval, _⟩ :=
    exists_stationary_rmdpSValue_eq_rmdpSOptValue hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁
  exact ⟨πstar, mem_stationaryPolicySet_iff.mpr hπstar, hval, fun μ hμ ↦
    stationaryPolicy_optimal_of_rmdpSValue_eq_rmdpSOptValue_of_isWeaklySDPCompatible hPs_ne hPs
      hCompat r₀ hγ₀ hγ₁ hπstar hval hμ⟩

end StationaryMaxMin

private lemma bddAbove_image_sInf_stationary {S A : Type*} [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddAbove ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
        rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) '' histPolicySet S A) := by
  obtain ⟨P₀, hP₀⟩ := hPs_ne
  refine ⟨∑ s, |μ s| * (‖r‖ / (1 - γ)), ?_⟩
  rintro _ ⟨π', hπ', rfl⟩
  have hbd : BddBelow ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π'
      (stationaryHistAdversary P) s) '' Ps) :=
    ⟨-(∑ s, |μ s| * (‖r‖ / (1 - γ))), fun _ ⟨P, hP, h⟩ ↦ h ▸ (abs_le.mp
      (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁
        (mem_histPolicySet_iff.mp hπ') (fun _ _ ↦ hPs P hP) μ)).1⟩
  exact (csInf_le hbd ⟨P₀, hP₀, rfl⟩).trans (abs_le.mp (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁
    (mem_histPolicySet_iff.mp hπ') (fun _ _ ↦ hPs P₀ hP₀) μ)).2

private lemma bddAbove_image_sInf_adversary {S A : Type*} [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddAbove ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
        rmdpHistValue r γ π P s) '' histAdversarySet Ps)) '' histPolicySet S A) := by
  obtain ⟨P₀, hP₀⟩ := hPs_ne
  refine ⟨∑ s, |μ s| * (‖r‖ / (1 - γ)), ?_⟩
  rintro _ ⟨π', hπ', rfl⟩
  exact (csInf_le (bddBelow_image_sum_mul_rmdpHistValue_adversary hPs r hγ₀ hγ₁
      (mem_histPolicySet_iff.mp hπ') μ) ⟨stationaryHistAdversary P₀,
      mem_histAdversarySet_iff.mpr (isHistAdversary_stationaryHistAdversary hP₀), rfl⟩).trans
    (abs_le.mp (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁
      (mem_histPolicySet_iff.mp hπ') (fun _ _ ↦ hPs P₀ hP₀) μ)).2

/-! ### 5. Minimax Strong Duality and Existence of Stationary Optimal Policies -/

section MinimaxDualityAndStationaryOptimal
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Whenever minimax strong duality holds over stationary policies against `Ps`, the
history-dependent max--min value equals the stationary max--min value (and both equal the
history-dependent minimax value). -/
theorem stationary_optimal_of_strong_duality [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hMinimax :
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
          stationaryPolicySet S A) =
        sInf ((fun P ↦ sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) ''
          stationaryPolicySet S A)) '' Ps)) :
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
        histPolicySet S A) =
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
        stationaryPolicySet S A) :=
  (sSup_histPolicySet_sInf_eq_of_minimax_eq hPs_ne hPs r hγ₀ hγ₁ hμ hMinimax).1

/-- For nonempty compact convex weakly `s`-DP-compatible uncertainty sets, stationary minimax
strong duality holds for every initial distribution `μ ∈ Δ(S)`. -/
theorem strong_duality_of_isWeaklySDPCompatible [Nonempty S] [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps)
    (hPs : IsMDPKernelSet Ps) (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
        stationaryPolicySet S A) =
      sInf ((fun P ↦ sSup ((fun π ↦
        ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) ''
        stationaryPolicySet S A)) '' Ps) :=
  (sInf_sSup_stationary_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible hPs_ne hc hconv hPs
    hCompat r₀ hγ₀ hγ₁ hμ).2.symm

/-- For nonempty compact convex weakly `s`-DP-compatible uncertainty sets, the history-dependent
and stationary max--min values coincide for every `μ ∈ Δ(S)`, and there exists a `μ`-independent
stationary policy `πstar ∈ Π_S` optimal over all history-dependent policies. -/
theorem exists_stationary_optimal_of_isWeaklySDPCompatible [Nonempty S] [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps)
    (hPs : IsMDPKernelSet Ps) (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∀ μ : S → ℝ, IsProbDist μ →
      sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) ''
          Ps)) '' histPolicySet S A) =
        sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
          stationaryPolicySet S A)) ∧
    ∃ πstar ∈ stationaryPolicySet S A,
      rmdpSValue Ps (stateActionReward r₀) γ πstar = rmdpSOptValue Ps (stateActionReward r₀) γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        IsMaxOn (fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) ''
            Ps)) (histPolicySet S A) (stationaryHistPolicy πstar) ∧
        sInf ((fun P ↦
            ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ πstar P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) ''
            Ps)) '' histPolicySet S A) := by
  refine ⟨fun μ hμ ↦ ?_, ?_⟩
  · have hcol := sSup_histPolicySet_sInf_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible
      hPs_ne hc hconv hPs hCompat r₀ hγ₀ hγ₁ hμ
    exact hcol.2.2.2.trans hcol.1.symm
  · obtain ⟨πstar, hπstar_mem, hval, hopt⟩ :=
      exists_stationaryPolicy_optimal_of_isWeaklySDPCompatible hPs_ne hc hconv hPs hCompat r₀ hγ₀
        hγ₁
    refine ⟨πstar, hπstar_mem, hval, fun μ hμ ↦ ?_⟩
    have hstat_eq := (hopt μ hμ).2.2
    have hhist_eq : sInf ((fun P ↦ ∑ s, μ s *
        rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy πstar)
          (stationaryHistAdversary P) s) '' Ps) =
        sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) ''
          Ps)) '' histPolicySet S A) := by
      simpa only [rmdpHistValue_stationary] using hstat_eq
    refine ⟨fun π hπ ↦ ?_, hstat_eq⟩
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [hhist_eq]
    exact le_csSup (bddAbove_image_sInf_stationary hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ μ)
      ⟨π, hπ, rfl⟩

end MinimaxDualityAndStationaryOptimal

/-! ### 6. Finite-Horizon Reduction via Time-Augmented Infinite-Horizon RMDP -/

section FiniteHorizonReduction
variable {S A : Type*}

/-- Finite-horizon cumulative discounted value `∑ t ∈ range (H + 1), γ^t * E^{π, P}[r | s₀ = s]`
for a history-dependent policy `π` and transition adversary `P`. -/
noncomputable def finiteHorizonValue [Fintype S] [Fintype A] (H : ℕ) (r : S → A → S → ℝ)
    (γ : ℝ) (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) : ℝ :=
  ∑ t ∈ Finset.range (H + 1), γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t

/-- Unapplied formula for `finiteHorizonValue`. -/
lemma finiteHorizonValue_def [Fintype S] [Fintype A] (H : ℕ) (r : S → A → S → ℝ) (γ : ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) :
    finiteHorizonValue H r γ π P = fun s ↦
      ∑ t ∈ Finset.range (H + 1), γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t := by
  rfl

/-- Evaluation formula for `finiteHorizonValue`. -/
@[simp, grind =] lemma finiteHorizonValue_apply [Fintype S] [Fintype A] (H : ℕ)
    (r : S → A → S → ℝ) (γ : ℝ) (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) :
    finiteHorizonValue H r γ π P s =
      ∑ t ∈ Finset.range (H + 1), γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t := by
  rfl

/-- Finite-horizon expected discounted return `∑ s, μ s * finiteHorizonValue H r γ π P s` under
initial state weights `μ`. -/
noncomputable def finiteHorizonExpectedReturn [Fintype S] [Fintype A] (H : ℕ)
    (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) : ℝ :=
  ∑ s, μ s * finiteHorizonValue H r γ π P s

/-- Unapplied formula for `finiteHorizonExpectedReturn`. -/
lemma finiteHorizonExpectedReturn_def [Fintype S] [Fintype A] (H : ℕ) (r : S → A → S → ℝ)
    (γ : ℝ) (μ : S → ℝ) :
    finiteHorizonExpectedReturn H r γ μ =
      fun π P ↦ ∑ s, μ s * finiteHorizonValue H r γ π P s := by
  rfl

/-- Evaluation formula for `finiteHorizonExpectedReturn`. -/
@[simp, grind =] lemma finiteHorizonExpectedReturn_apply [Fintype S] [Fintype A] (H : ℕ)
    (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) :
    finiteHorizonExpectedReturn H r γ μ π P = ∑ s, μ s * finiteHorizonValue H r γ π P s := by
  rfl

/-- Lift a finite-horizon Markovian policy `π : Fin (H + 1) → S → A → ℝ` to a history-dependent
policy on `S`. -/
def markovHistPolicy (H : ℕ) (π : Fin (H + 1) → S → A → ℝ) :
    ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ :=
  fun t h ↦ if ht : t < H + 1 then π ⟨t, ht⟩ h.2 else π (Fin.last H) h.2

/-- Evaluation formula for `markovHistPolicy`. -/
@[simp, grind =] lemma markovHistPolicy_apply (H : ℕ) (π : Fin (H + 1) → S → A → ℝ) (t : ℕ)
    (h : (Fin t → S × A) × S) (a : A) :
    markovHistPolicy H π t h a =
      if ht : t < H + 1 then π ⟨t, ht⟩ h.2 a else π (Fin.last H) h.2 a := by
  dsimp [markovHistPolicy]; split_ifs <;> rfl

/-- Every Markovian policy induces a valid history-dependent policy. -/
lemma isHistPolicy_markovHistPolicy [Fintype A] (H : ℕ) {π : Fin (H + 1) → S → A → ℝ}
    (hπ : ∀ t, IsStationaryPolicy (π t)) : IsHistPolicy (markovHistPolicy H π) := fun t h ↦ by
  dsimp [markovHistPolicy]; split_ifs with ht
  · exact hπ ⟨t, ht⟩ h.2
  · exact hπ (Fin.last H) h.2

/-- Lift a finite-horizon Markovian kernel sequence `P : Fin (H + 1) → S → A → S → ℝ` to a
history-dependent transition adversary on `S`. -/
def markovHistAdversary (H : ℕ) (P : Fin (H + 1) → S → A → S → ℝ) :
    ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ :=
  fun t _ ↦ if ht : t < H + 1 then P ⟨t, ht⟩ else P (Fin.last H)

/-- Evaluation formula for `markovHistAdversary`. -/
@[simp, grind =] lemma markovHistAdversary_apply (H : ℕ) (P : Fin (H + 1) → S → A → S → ℝ)
    (t : ℕ) (hbar : Fin t → S × A) (s : S) (a : A) (s' : S) :
    markovHistAdversary H P t hbar s a s' =
      if ht : t < H + 1 then P ⟨t, ht⟩ s a s' else P (Fin.last H) s a s' := by
  dsimp [markovHistAdversary]; split_ifs <;> rfl

/-- Every Markovian kernel sequence in `Ps` induces a `Ps`-constrained history adversary. -/
lemma isHistAdversary_markovHistAdversary (H : ℕ) {Ps : Set (S → A → S → ℝ)}
    {P : Fin (H + 1) → S → A → S → ℝ} (hP : ∀ t, P t ∈ Ps) :
    IsHistAdversary Ps (markovHistAdversary H P) := fun t _ ↦ by
  dsimp [markovHistAdversary]; split_ifs with ht
  · exact hP ⟨t, ht⟩
  · exact hP (Fin.last H)

/-- State-action reward on the time-augmented state space `Option (Fin (H + 1) × S)`, equal to
`r₀ s a` at `some (t, s)` and `0` at the absorbing terminal state `none`. -/
def augStateActionReward (H : ℕ) (r₀ : S → A → ℝ) :
    Option (Fin (H + 1) × S) → A → Option (Fin (H + 1) × S) → ℝ :=
  stateActionReward fun x a ↦ match x with | some (_, s) => r₀ s a | none => 0

/-- Unapplied formula for `augStateActionReward`. -/
lemma augStateActionReward_def (H : ℕ) (r₀ : S → A → ℝ) :
    augStateActionReward H r₀ =
      stateActionReward fun x a ↦ match x with | some (_, s) => r₀ s a | none => 0 := by
  rfl

/-- Evaluation formula for `augStateActionReward`. -/
@[simp, grind =] lemma augStateActionReward_apply (H : ℕ) (r₀ : S → A → ℝ)
    (x : Option (Fin (H + 1) × S)) (a : A) (x' : Option (Fin (H + 1) × S)) :
    augStateActionReward H r₀ x a x' =
      match x with | some (_, s) => r₀ s a | none => 0 := by
  rfl

/-- Stationary policy on `Option (Fin (H + 1) × S)` corresponding to a finite-horizon Markovian
policy `π : Fin (H + 1) → S → A → ℝ`, using the uniform distribution on the absorbing state
`none`. -/
noncomputable def augMarkovPolicy [Fintype A] (H : ℕ) (π : Fin (H + 1) → S → A → ℝ) :
    Option (Fin (H + 1) × S) → A → ℝ
  | some (t, s) => π t s
  | none => fun _ ↦ (Fintype.card A : ℝ)⁻¹

/-- Evaluation of `augMarkovPolicy` at `some (t, s)`. -/
@[simp, grind =] lemma augMarkovPolicy_some [Fintype A] (H : ℕ) (π : Fin (H + 1) → S → A → ℝ)
    (t : Fin (H + 1)) (s : S) : augMarkovPolicy H π (some (t, s)) = π t s := by
  rfl

/-- Validity of `augMarkovPolicy H π` as a stationary policy on `Option (Fin (H + 1) × S)`. -/
lemma isStationaryPolicy_augMarkovPolicy [Fintype A] [Nonempty A] (H : ℕ)
    {π : Fin (H + 1) → S → A → ℝ} (hπ : ∀ t, IsStationaryPolicy (π t)) :
    IsStationaryPolicy (augMarkovPolicy H π) := fun x ↦ by
  cases x with
  | none => exact isStationaryPolicy_uniformStationaryPolicy (Fin 1) A 0
  | some ts => exact hπ ts.1 ts.2

/-- Stationary transition kernel on `Option (Fin (H + 1) × S)` corresponding to a Markovian
kernel sequence `P : Fin (H + 1) → S → A → S → ℝ`: at epoch `t < H` it transitions from
`some (t, s)` to `some (t + 1, s')` according to `P t`, while `some (Fin.last H, s)` and `none`
transition deterministically to the absorbing state `none`. -/
noncomputable def augMarkovKernel (H : ℕ) (P : Fin (H + 1) → S → A → S → ℝ) :
    Option (Fin (H + 1) × S) → A → Option (Fin (H + 1) × S) → ℝ
  | none, _, y' => by classical exact if y' = none then 1 else 0
  | some (t, s), a, y' =>
      if t.1 < H then
        match y' with
        | some (t', s') => if t'.1 = t.1 + 1 then P t s a s' else 0
        | none => 0
      else by classical exact if y' = none then 1 else 0

/-- Evaluation of `augMarkovKernel` from `none` to `none`. -/
@[simp, grind =] lemma augMarkovKernel_none_none (H : ℕ) (P : Fin (H + 1) → S → A → S → ℝ)
    (a : A) : augMarkovKernel H P none a none = 1 := by
  simp [augMarkovKernel]

/-- Evaluation of `augMarkovKernel` from `none` to `some ts'`. -/
@[simp, grind =] lemma augMarkovKernel_none_some (H : ℕ) (P : Fin (H + 1) → S → A → S → ℝ)
    (a : A) (ts' : Fin (H + 1) × S) : augMarkovKernel H P none a (some ts') = 0 := by
  simp [augMarkovKernel]

/-- Evaluation of `augMarkovKernel` from `some (t, s)` to `none`. -/
@[simp, grind =] lemma augMarkovKernel_some_none (H : ℕ) (P : Fin (H + 1) → S → A → S → ℝ)
    (t : Fin (H + 1)) (s : S) (a : A) :
    augMarkovKernel H P (some (t, s)) a none = if t.1 < H then 0 else 1 := by
  simp [augMarkovKernel]

/-- Evaluation of `augMarkovKernel` from `some (t, s)` to `some (t', s')`. -/
@[simp, grind =] lemma augMarkovKernel_some_some (H : ℕ) (P : Fin (H + 1) → S → A → S → ℝ)
    (t t' : Fin (H + 1)) (s s' : S) (a : A) :
    augMarkovKernel H P (some (t, s)) a (some (t', s')) =
      if t.1 < H then (if t'.1 = t.1 + 1 then P t s a s' else 0) else 0 := by
  simp [augMarkovKernel]

/-- Every Markovian sequence of MDP transition kernels induces an MDP transition kernel on the
time-augmented state space `Option (Fin (H + 1) × S)`. -/
theorem isMDPTransitionKernel_augMarkovKernel [Fintype S] (H : ℕ)
    {P : Fin (H + 1) → S → A → S → ℝ} (hP : ∀ t, IsMDPTransitionKernel (P t)) :
    IsMDPTransitionKernel (augMarkovKernel H P) := by
  classical
  rw [isMDPTransitionKernel_iff_forall_isProbDist]
  intro x a
  cases x with
  | none =>
      refine isProbDist_iff.mpr ⟨fun y' ↦ by dsimp [augMarkovKernel]; split_ifs <;> norm_num, ?_⟩
      simp [augMarkovKernel]
  | some ts =>
      rcases ts with ⟨t, s⟩
      by_cases ht : t.1 < H
      · have hnn : ∀ y', 0 ≤ augMarkovKernel H P (some (t, s)) a y' := fun y' ↦ by
          cases y' with
          | none => simp [augMarkovKernel, ht]
          | some ts' =>
              dsimp [augMarkovKernel]; simp only [ht, ↓reduceIte]
              split_ifs
              · exact (hP t).nonneg s a ts'.2
              · exact le_rfl
        refine isProbDist_iff.mpr ⟨hnn, ?_⟩
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        have hnone : augMarkovKernel H P (some (t, s)) a none = 0 := by
          simp [augMarkovKernel, ht]
        rw [hnone, zero_add]
        have hnext : ∀ t' : Fin (H + 1),
            (∑ s' : S, augMarkovKernel H P (some (t, s)) a (some (t', s'))) =
              if t' = ⟨t.1 + 1, Nat.succ_lt_succ ht⟩ then 1 else 0 := fun t' ↦ by
          by_cases hteq : t' = ⟨t.1 + 1, Nat.succ_lt_succ ht⟩
          · subst hteq
            simp [augMarkovKernel, ht, (hP t).sum_eq_one s a]
          · have hne_val : t'.1 ≠ t.1 + 1 := fun hval ↦ hteq (Fin.ext hval)
            simp [augMarkovKernel, ht, hne_val, hteq]
        simp_rw [hnext]
        simp
      · refine isProbDist_iff.mpr ⟨fun y' ↦ by
          dsimp [augMarkovKernel]; simp only [ht, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
        simp [augMarkovKernel, ht]

/-- Time-augmented uncertainty set of Markovian kernel sequences drawn from `Ps`. -/
noncomputable def augMarkovKernelSet (H : ℕ) (Ps : Set (S → A → S → ℝ)) :
    Set (Option (Fin (H + 1) × S) → A → Option (Fin (H + 1) × S) → ℝ) :=
  augMarkovKernel H '' Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps)

/-- Membership characterization for `augMarkovKernelSet`. -/
@[simp, grind =] lemma mem_augMarkovKernelSet_iff {H : ℕ} {Ps : Set (S → A → S → ℝ)}
    {K : Option (Fin (H + 1) × S) → A → Option (Fin (H + 1) × S) → ℝ} :
    K ∈ augMarkovKernelSet H Ps ↔
      ∃ P ∈ Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps), augMarkovKernel H P = K := by
  rfl

/-- Every element of `augMarkovKernelSet H Ps` is an MDP transition kernel when `IsMDPKernelSet Ps`.
-/
theorem isMDPKernelSet_augMarkovKernelSet [Fintype S] (H : ℕ) {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) : IsMDPKernelSet (augMarkovKernelSet H Ps) := by
  rintro _ ⟨P, hP, rfl⟩
  exact isMDPTransitionKernel_augMarkovKernel H fun t ↦ hPs (P t) (hP t trivial)

/-- Nonemptiness of `augMarkovKernelSet H Ps` whenever `Ps` is nonempty. -/
theorem nonempty_augMarkovKernelSet (H : ℕ) {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) :
    (augMarkovKernelSet H Ps).Nonempty :=
  let ⟨P₀, hP₀⟩ := hPs_ne
  ⟨augMarkovKernel H (fun _ ↦ P₀), fun _ ↦ P₀, fun _ _ ↦ hP₀, rfl⟩

/-- Compactness of `augMarkovKernelSet H Ps` whenever `Ps` is compact. -/
theorem isCompact_augMarkovKernelSet (H : ℕ) {Ps : Set (S → A → S → ℝ)}
    (hc : IsCompact Ps) : IsCompact (augMarkovKernelSet H Ps) := by
  have hcont : Continuous (augMarkovKernel H : (Fin (H + 1) → S → A → S → ℝ) → _) := by
    refine continuous_pi fun x ↦ continuous_pi fun a ↦ continuous_pi fun y' ↦ ?_
    cases x with
    | none => simp only [augMarkovKernel]; exact continuous_const
    | some ts =>
        rcases ts with ⟨t, s⟩
        cases y' with
        | none =>
            simp only [augMarkovKernel]
            split_ifs <;> exact continuous_const
        | some ts' =>
            rcases ts' with ⟨t', s'⟩
            simp only [augMarkovKernel]
            split_ifs <;>
              first
              | exact continuous_const
              | exact ((continuous_apply _).comp ((continuous_apply _).comp
                  ((continuous_apply _).comp (continuous_apply _))))
  exact (isCompact_univ_pi fun _ ↦ hc).image hcont

/-- Convexity of `augMarkovKernelSet H Ps` whenever `Ps` is convex. -/
theorem convex_augMarkovKernelSet (H : ℕ) {Ps : Set (S → A → S → ℝ)} (hconv : Convex ℝ Ps) :
    Convex ℝ (augMarkovKernelSet H Ps) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ a b ha hb hab
  refine ⟨a • P + b • Q, (convex_pi fun _ _ ↦ hconv) hP hQ ha hb hab, ?_⟩
  ext x act y'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases x with
  | none =>
      dsimp only [augMarkovKernel]; split_ifs <;> linarith
  | some ts =>
      rcases ts with ⟨t, s⟩
      cases y' with
      | none =>
          dsimp only [augMarkovKernel]; split_ifs <;> linarith
      | some ts' =>
          rcases ts' with ⟨t', s'⟩
          dsimp only [augMarkovKernel]
          split_ifs <;> (try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]) <;> linarith

/-- Weak `s`-SSP transfers from `Ps` to the time-augmented uncertainty set
`augMarkovKernelSet H Ps`. -/
theorem hasWeakSSSP_augMarkovKernelSet [Fintype S] [Fintype A] (H : ℕ)
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hSSP : HasWeakSSSP Ps) :
    HasWeakSSSP (augMarkovKernelSet H Ps) := by
  intro π_aug V_aug hπ_aug
  obtain ⟨P₀, hP₀⟩ := hPs_ne
  have hpick : ∀ t : Fin (H + 1),
      ∃ Pt ∈ Ps, ∀ (ht : t.1 < H) (s : S) (Q : S → A → S → ℝ), Q ∈ Ps →
        ∑ a, π_aug (some (t, s)) a * ∑ s', Pt s a s' *
            V_aug (some (⟨t.1 + 1, Nat.succ_lt_succ ht⟩, s')) ≤
          ∑ a, π_aug (some (t, s)) a * ∑ s', Q s a s' *
            V_aug (some (⟨t.1 + 1, Nat.succ_lt_succ ht⟩, s')) := fun t ↦ by
    by_cases ht : t.1 < H
    · obtain ⟨Pt, hPt_i⟩ := hSSP (fun s a ↦ π_aug (some (t, s)) a)
        (fun s' ↦ V_aug (some (⟨t.1 + 1, Nat.succ_lt_succ ht⟩, s')))
        (fun s ↦ hπ_aug (some (t, s)))
      by_cases hS : Nonempty S
      · obtain ⟨s₀⟩ := hS
        have hPt : Pt ∈ Ps := (mem_sArgMin_iff.mp (Set.mem_iInter.mp hPt_i s₀)).1
        exact ⟨Pt, hPt, fun _ s Q hQ ↦
          (mem_sArgMin_iff.mp (Set.mem_iInter.mp hPt_i s)).2 Q hQ⟩
      · exact ⟨P₀, hP₀, fun _ s ↦ False.elim (hS ⟨s⟩)⟩
    · exact ⟨P₀, hP₀, fun h' ↦ False.elim (ht h')⟩
  let Pstar : Fin (H + 1) → S → A → S → ℝ := fun t ↦ (hpick t).choose
  have hPstar_mem : Pstar ∈ Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps) :=
    fun t _ ↦ (hpick t).choose_spec.1
  have haug_mem : augMarkovKernel H Pstar ∈ augMarkovKernelSet H Ps :=
    ⟨Pstar, hPstar_mem, rfl⟩
  refine ⟨augMarkovKernel H Pstar, Set.mem_iInter.mpr fun x ↦
    mem_sArgMin_iff.mpr ⟨haug_mem, ?_⟩⟩
  rintro _ ⟨Q, hQ, rfl⟩
  cases x with
  | none =>
      refine le_of_eq (sum_congr rfl fun a _ ↦ congr_arg (π_aug none a * ·) ?_)
      simp [augMarkovKernel]
  | some ts =>
      rcases ts with ⟨t, s⟩
      by_cases ht : t.1 < H
      · have hslice : ∀ R : Fin (H + 1) → S → A → S → ℝ,
            (∑ a, π_aug (some (t, s)) a *
              ∑ y', augMarkovKernel H R (some (t, s)) a y' * V_aug y') =
              ∑ a, π_aug (some (t, s)) a * ∑ s', R t s a s' *
                V_aug (some (⟨t.1 + 1, Nat.succ_lt_succ ht⟩, s')) := fun R ↦ by
          refine sum_congr rfl fun a _ ↦ congr_arg (π_aug (some (t, s)) a * ·) ?_
          rw [Fintype.sum_option, Fintype.sum_prod_type]
          have hnone : augMarkovKernel H R (some (t, s)) a none * V_aug none = 0 := by
            simp [augMarkovKernel, ht]
          rw [hnone, zero_add, Finset.sum_eq_single ⟨t.1 + 1, Nat.succ_lt_succ ht⟩]
          · simp [augMarkovKernel, ht]
          · intro t' _ ht'
            have hne : t'.1 ≠ t.1 + 1 := fun hval ↦ ht' (Fin.ext hval)
            exact Finset.sum_eq_zero fun s' _ ↦ by simp [augMarkovKernel, ht, hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        rw [hslice Pstar, hslice Q]
        exact (hpick t).choose_spec.2 ht s (Q t) (hQ t trivial)
      · refine le_of_eq (sum_congr rfl fun a _ ↦ congr_arg (π_aug (some (t, s)) a * ·) ?_)
        simp [augMarkovKernel, ht]

/-- Under weak `s`-DP-compatibility (plus compactness and convexity), the time-augmented
uncertainty set `augMarkovKernelSet H Ps` is compact, convex, and weakly `s`-DP-compatible. -/
theorem isWeaklySDPCompatible_augMarkovKernelSet [Fintype S] [Fintype A] (H : ℕ)
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps) (hCompat : IsWeaklySDPCompatible Ps) :
    (augMarkovKernelSet H Ps).Nonempty ∧ IsCompact (augMarkovKernelSet H Ps) ∧
      Convex ℝ (augMarkovKernelSet H Ps) ∧ IsMDPKernelSet (augMarkovKernelSet H Ps) ∧
      IsWeaklySDPCompatible (augMarkovKernelSet H Ps) := by
  have hSSP : HasWeakSSSP Ps := (isWeaklySDPCompatible_iff_hasWeakSSSP hPs_ne hc hPs).mp hCompat
  have hne := nonempty_augMarkovKernelSet H hPs_ne
  have hker := isMDPKernelSet_augMarkovKernelSet H hPs
  exact ⟨hne, isCompact_augMarkovKernelSet H hc, convex_augMarkovKernelSet H hconv, hker,
    (hasWeakSSSP_augMarkovKernelSet H hPs_ne hSSP).isWeaklySDPCompatible hne hker⟩

private noncomputable def finiteHorizonBackward [Fintype S] [Fintype A] (H : ℕ)
    (r₀ : S → A → ℝ) (γ : ℝ) (π : Fin (H + 1) → S → A → ℝ)
    (P : Fin (H + 1) → S → A → S → ℝ) : ℕ → S → ℝ :=
  fun t ↦
    Nat.rec (motive := fun _ ↦ S → ℝ) (fun _ ↦ 0) (fun k ih s ↦
      if ht : H + 1 - (k + 1) < H + 1 then
        let tau : Fin (H + 1) := ⟨H + 1 - (k + 1), ht⟩
        ∑ a, π tau s a * (r₀ s a + γ * ∑ s', P tau s a s' * ih s')
      else 0) (H + 1 - t)

private lemma finiteHorizonBackward_of_gt [Fintype S] [Fintype A] (H : ℕ) (r₀ : S → A → ℝ)
    (γ : ℝ) (π : Fin (H + 1) → S → A → ℝ) (P : Fin (H + 1) → S → A → S → ℝ) {t : ℕ}
    (ht : H < t) : finiteHorizonBackward H r₀ γ π P t = 0 := by
  have hsub : H + 1 - t = 0 := Nat.sub_eq_zero_of_le ht
  ext s; simp [finiteHorizonBackward, hsub]

private lemma finiteHorizonBackward_step [Fintype S] [Fintype A] (H : ℕ) (r₀ : S → A → ℝ)
    (γ : ℝ) (π : Fin (H + 1) → S → A → ℝ) (P : Fin (H + 1) → S → A → S → ℝ) {t : ℕ}
    (ht : t < H + 1) (s : S) :
    finiteHorizonBackward H r₀ γ π P t s =
      ∑ a, π ⟨t, ht⟩ s a * (r₀ s a + γ * ∑ s', P ⟨t, ht⟩ s a s' *
        finiteHorizonBackward H r₀ γ π P (t + 1) s') := by
  have hpos : 0 < H + 1 - t := Nat.sub_pos_of_lt ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hk_eq : H + 1 - (k + 1) = t := by omega
  have hk1 : H + 1 - (t + 1) = k := by omega
  dsimp only [finiteHorizonBackward]
  rw [hk]
  simp only [hk_eq, ht, ↓reduceDIte, hk1]

/-- Finite-horizon value under a Markovian policy `π` and Markovian adversary `P` with
state-action rewards equals the infinite-horizon value of the corresponding stationary policy and
stationary kernel in the time-augmented RMDP starting from epoch `0`. -/
theorem finiteHorizonValue_eq_rmdpHistValue_augmented [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Fin (H + 1) → S → A → ℝ} (hπ : ∀ t, IsStationaryPolicy (π t))
    {P : Fin (H + 1) → S → A → S → ℝ} (hP : ∀ t, IsMDPTransitionKernel (P t)) (s : S) :
    finiteHorizonValue H (stateActionReward r₀) γ (markovHistPolicy H π)
        (markovHistAdversary H P) s =
      rmdpHistValue (augStateActionReward H r₀) γ (stationaryHistPolicy (augMarkovPolicy H π))
        (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) := by
  have hπH := isHistPolicy_markovHistPolicy H hπ
  have hPH : ∀ t hbar, IsMDPTransitionKernel (markovHistAdversary H P t hbar) := fun t _ ↦ by
    dsimp [markovHistAdversary]; split_ifs with ht
    · exact hP ⟨t, ht⟩
    · exact hP (Fin.last H)
  let V := finiteHorizonBackward H r₀ γ π P
  let L : ℕ → ℝ := fun t ↦
    ∑ h : (Fin t → S × A) × S,
      rmdpTrajLaw (markovHistPolicy H π) (markovHistAdversary H P) s t h * V t h.2
  have hL_step : ∀ t ∈ Finset.range (H + 1),
      γ ^ t * rmdpStageExp (fun h a s' ↦ stateActionReward r₀ h.2 a s')
          (markovHistPolicy H π) (markovHistAdversary H P) s t =
        γ ^ t * L t - γ ^ (t + 1) * L (t + 1) := fun t ht_mem ↦ by
    have ht : t < H + 1 := Finset.mem_range.mp ht_mem
    have hV_step : ∀ h : (Fin t → S × A) × S,
        V t h.2 =
          (∑ a, markovHistPolicy H π t h a * r₀ h.2 a) +
            γ * ∑ a, markovHistPolicy H π t h a *
              ∑ s', markovHistAdversary H P t h.1 h.2 a s' * V (t + 1) s' := fun h ↦ by
      dsimp only [V]
      rw [finiteHorizonBackward_step H r₀ γ π P ht h.2]
      simp only [markovHistPolicy_apply, markovHistAdversary_apply, ht, ↓reduceDIte, mul_add,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hL_eq : L t =
        rmdpStageExp (fun h a s' ↦ stateActionReward r₀ h.2 a s')
          (markovHistPolicy H π) (markovHistAdversary H P) s t + γ * L (t + 1) := by
      have hrw : L t = ∑ h : (Fin t → S × A) × S,
          rmdpTrajLaw (markovHistPolicy H π) (markovHistAdversary H P) s t h *
            ((∑ a, markovHistPolicy H π t h a * r₀ h.2 a) +
              γ * ∑ a, markovHistPolicy H π t h a *
                ∑ s', markovHistAdversary H P t h.1 h.2 a s' * V (t + 1) s') :=
        Finset.sum_congr rfl fun h _ ↦ congr_arg _ (hV_step h)
      rw [hrw]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [rmdpStageExp_apply]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp_rw [rmdpTrajStepLaw_apply, stateActionReward_apply, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hsum1 : ∑ s' : S, markovHistAdversary H P t h.1 h.2 a s' * r₀ h.2 a = r₀ h.2 a := by
          rw [← Finset.sum_mul, (hPH t h.1).sum_eq_one h.2 a, one_mul]
        rw [hsum1, ← mul_assoc]
      · calc
          (∑ h : (Fin t → S × A) × S,
              rmdpTrajLaw (markovHistPolicy H π) (markovHistAdversary H P) s t h *
                (γ * ∑ a, markovHistPolicy H π t h a *
                  ∑ s', markovHistAdversary H P t h.1 h.2 a s' * V (t + 1) s'))
            = ∑ h : (Fin t → S × A) × S,
                γ * (rmdpTrajLaw (markovHistPolicy H π) (markovHistAdversary H P) s t h *
                  ∑ a, markovHistPolicy H π t h a *
                    ∑ s', markovHistAdversary H P t h.1 h.2 a s' * V (t + 1) s') :=
              Finset.sum_congr rfl fun h _ ↦ by ring
          _ = γ * ∑ h : (Fin t → S × A) × S,
                rmdpTrajLaw (markovHistPolicy H π) (markovHistAdversary H P) s t h *
                  ∑ a, markovHistPolicy H π t h a *
                    ∑ s', markovHistAdversary H P t h.1 h.2 a s' * V (t + 1) s' := by
              rw [Finset.mul_sum]
          _ = γ * L (t + 1) := by
              congr 1
              dsimp only [L]
              rw [sum_rmdpTrajLaw_succ_mul_state]
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [rmdpTrajStepLaw_apply]; ring
    rw [hL_eq, pow_succ']; ring
  have htel : finiteHorizonValue H (stateActionReward r₀) γ (markovHistPolicy H π)
      (markovHistAdversary H P) s = V 0 s := by
    rw [finiteHorizonValue_apply, Finset.sum_congr rfl hL_step,
      Finset.sum_range_sub' (fun t ↦ γ ^ t * L t) (H + 1), pow_zero, one_mul]
    have hL0 : L 0 = V 0 s := by
      classical
      dsimp only [L]
      rw [Fintype.sum_prod_type]
      simp [rmdpTrajLaw_zero]
    have hLH : L (H + 1) = 0 := by
      dsimp only [L]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rw [show V (H + 1) = 0 from finiteHorizonBackward_of_gt H r₀ γ π P (Nat.lt_succ_self H)]
      simp
    rw [hL0, hLH, mul_zero, sub_zero]
  let V_aug : Option (Fin (H + 1) × S) → ℝ := fun x ↦
    match x with | some (t, s') => V t.1 s' | none => 0
  have hfix : rmdpNominalBellmanOp (augStateActionReward H r₀) γ (augMarkovPolicy H π)
      (augMarkovKernel H P) V_aug = V_aug := by
    ext x
    cases x with
    | none =>
        rw [rmdpNominalBellmanOp_apply]
        refine Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ ?_
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        cases y' with
        | none => simp [V_aug]
        | some ts' =>
            have h0 : augMarkovKernel H P none a (some ts') = 0 := by simp [augMarkovKernel]
            rw [h0, zero_mul]
    | some ts =>
        rcases ts with ⟨t, s'⟩
        rw [augStateActionReward_def,
          rmdpNominalBellmanOp_stateActionReward (isMDPTransitionKernel_augMarkovKernel H hP)]
        by_cases ht : t.1 < H
        · have hnext : ∀ a : A, (∑ y' : Option (Fin (H + 1) × S),
              augMarkovKernel H P (some (t, s')) a y' * V_aug y') =
                ∑ s'' : S, P t s' a s'' * V (t.1 + 1) s'' := fun a ↦ by
            rw [Fintype.sum_option, Fintype.sum_prod_type]
            have hnone : augMarkovKernel H P (some (t, s')) a none * V_aug none = 0 := by
              simp [V_aug]
            rw [hnone, zero_add, Finset.sum_eq_single ⟨t.1 + 1, Nat.succ_lt_succ ht⟩]
            · simp [augMarkovKernel, ht, V_aug]
            · intro t' _ ht'
              have hne : t'.1 ≠ t.1 + 1 := fun hval ↦ ht' (Fin.ext hval)
              exact Finset.sum_eq_zero fun s'' _ ↦ by simp [augMarkovKernel, ht, hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          simp_rw [hnext]
          simpa [V, V_aug, augStateActionReward_apply, augMarkovPolicy_some] using
            (finiteHorizonBackward_step H r₀ γ π P t.isLt s').symm
        · have hlast : t.1 = H := by omega
          have hzero : ∀ a : A, (∑ y' : Option (Fin (H + 1) × S),
              augMarkovKernel H P (some (t, s')) a y' * V_aug y') = 0 := fun a ↦ by
            refine Finset.sum_eq_zero fun y' _ ↦ ?_
            cases y' with
            | none => simp [V_aug]
            | some ts' =>
                have h0 : augMarkovKernel H P (some (t, s')) a (some ts') = 0 := by
                  simp [augMarkovKernel, ht]
                rw [h0, zero_mul]
          have hVt1 : finiteHorizonBackward H r₀ γ π P (t.1 + 1) = 0 :=
            finiteHorizonBackward_of_gt H r₀ γ π P (by omega)
          have hstep := finiteHorizonBackward_step H r₀ γ π P t.isLt s'
          simp only [hVt1, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hstep
          simp_rw [hzero, mul_zero, add_zero]
          simpa [V, V_aug, augStateActionReward_apply, augMarkovPolicy_some] using hstep.symm
  have hval := (eq_rmdpNominalValue_of_fixedPt (augStateActionReward H r₀)
    (isStationaryPolicy_augMarkovPolicy H hπ) (isMDPTransitionKernel_augMarkovKernel H hP)
    hγ₀ hγ₁ hfix).symm
  rw [htel, rmdpHistValue_stationary]
  change V_aug (some (0, s)) = _
  rw [← hval]

end FiniteHorizonReduction

/-! ### 7. History-Dependent Transition Adversaries under Weak `s`-DP-Compatibility -/

section HistoryDependentAdversaries
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Under weak `s`-DP-compatibility, evaluating a stationary policy `π` against history-dependent
adversaries in `histAdversarySet Ps` yields the same worst-case expected return as against
stationary transition kernels in `Ps`. -/
theorem sInf_histAdversarySet_eq_sInf_stationary_of_isWeaklySDPCompatible
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sInf ((fun P ↦ ∑ s, μ s *
        rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy π) P s) ''
        histAdversarySet Ps) =
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) :=
  sInf_histAdversarySet_eq_sInf_stationary hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hπ hμ
    (hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ)

/-- On a nonempty compact weakly `s`-DP-compatible MDP kernel set, a stationary kernel in `Ps`
attains the worst-case value over all history-dependent adversaries `histAdversarySet Ps`. -/
theorem exists_eq_sInf_histAdversarySet_of_isWeaklySDPCompatible {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    ∃ P ∈ Ps,
      ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy π)
          (stationaryHistAdversary P) s =
        sInf ((fun Q ↦ ∑ s, μ s *
          rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy π) Q s) ''
          histAdversarySet Ps) :=
  exists_eq_sInf_histAdversarySet_of_isCompact hPs_ne hc hPs (stateActionReward r₀) hγ₀ hγ₁ hπ hμ
    (hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ)

/-- Under weak `s`-DP-compatibility, compactness, and convexity, the history-dependent max--min
value against history-dependent adversaries `histAdversarySet Ps` equals the history-dependent
and stationary max--min values against stationary transition kernels `Ps`. -/
theorem sSup_histPolicySet_sInf_histAdversarySet_eq_stationary_of_isWeaklySDPCompatible
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
        histPolicySet S A) =
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π
          (stationaryHistAdversary P) s) '' Ps)) '' histPolicySet S A) ∧
    sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
        histPolicySet S A) =
      sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps)) ''
        stationaryPolicySet S A) := by
  have hcol := sSup_histPolicySet_sInf_eq_sum_mul_rmdpSOptValue_of_isWeaklySDPCompatible
    hPs_ne hc hconv hPs hCompat r₀ hγ₀ hγ₁ hμ
  exact ⟨hcol.2.2.1.trans hcol.2.2.2.symm, hcol.2.2.1.trans hcol.1.symm⟩

end HistoryDependentAdversaries

/-! ### 8. Weak `(s, a)`-DP-Compatibility, Value Feasibility, Weak `(s, a)`-SSP, and Determinism -/

section WeakSADPCompatibility
variable {S A : Type*} [Fintype S]

/-- Equivalence of weak `(s, a)`-DP-compatibility, uniform `(s, a)`-value feasibility under
state-action rewards, and weak `(s, a)`-SSP for nonempty compact MDP kernel sets. -/
theorem weak_sa_dp_compatibility_tfae [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsWeaklySADPCompatible Ps,
        ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
              rmdpSAValue Ps (stateActionReward r₀) γ π,
        HasWeakSASSP Ps ] := by
  by_cases hS : Nonempty S
  · by_cases hA : Nonempty A
    · exact tfae_isWeaklySADPCompatible hPs_ne hc hPs
    · have : IsEmpty A := not_nonempty_iff.mp hA
      obtain ⟨s₀⟩ := hS
      obtain ⟨P₀, hP₀⟩ := hPs_ne
      exact tfae_triple_of_true
        (fun π _ _ _ hπ _ _ _ ↦ False.elim (hA (isStationaryPolicy_iff.mp hπ s₀).nonempty))
        (fun π _ _ hπ _ _ ↦ False.elim (hA (isStationaryPolicy_iff.mp hπ s₀).nonempty))
        (fun _ ↦ ⟨P₀, Set.mem_iInter.mpr fun _ ↦ Set.mem_iInter.mpr fun a ↦ isEmptyElim a⟩)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    obtain ⟨P₀, hP₀⟩ := hPs_ne
    exact tfae_triple_of_true
      (fun _ _ _ _ _ _ _ hμ ↦ False.elim (hS hμ.nonempty))
      (fun _ _ _ _ _ _ ↦ ⟨P₀, hP₀, funext fun s ↦ isEmptyElim s⟩)
      (fun _ ↦ ⟨P₀, Set.mem_iInter.mpr fun s ↦ isEmptyElim s⟩)

/-- For nonempty compact MDP kernel sets, weak `(s, a)`-DP-compatibility holds iff `rmdpSAValue` is
uniformly attained in `Ps` for every state-action reward. -/
theorem isWeaklySADPCompatible_iff_feasible_rmdpSAValue [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsWeaklySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
            rmdpSAValue Ps (stateActionReward r₀) γ π :=
  (weak_sa_dp_compatibility_tfae hPs_ne hc hPs).out 1 2

/-- For nonempty compact MDP kernel sets, uniform feasibility of `rmdpSAValue` under state-action
rewards holds iff weak `(s, a)`-SSP holds. -/
theorem feasible_rmdpSAValue_iff_hasWeakSASSP [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    (∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
            rmdpSAValue Ps (stateActionReward r₀) γ π) ↔
      HasWeakSASSP Ps :=
  (weak_sa_dp_compatibility_tfae hPs_ne hc hPs).out 2 3

/-- For nonempty compact MDP kernel sets, weak `(s, a)`-DP-compatibility holds iff weak
`(s, a)`-SSP holds. -/
theorem isWeaklySADPCompatible_iff_hasWeakSASSP [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsWeaklySADPCompatible Ps ↔ HasWeakSASSP Ps :=
  (weak_sa_dp_compatibility_tfae hPs_ne hc hPs).out 1 3

/-- Under weak `(s, a)`-DP-compatibility, worst-case policy evaluation over `Ps` coincides with
worst-case policy evaluation over the `(s, a)`-rectangular extension `saRectExt Ps`. -/
theorem sInf_rmdpExpectedReturn_eq_saRectExt_of_isWeaklySADPCompatible [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySADPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) ''
        saRectExt Ps) :=
  (hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ).trans
    (sum_mul_rmdpSAValue_eq_sInf_saRectExt hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ hπ hμ)

/-- Every weakly `(s, a)`-DP-compatible uncertainty set is weakly `s`-DP-compatible, and its `s`-
and `(s, a)`-rectangular Bellman policy values coincide for all state-action rewards. -/
theorem isWeaklySDPCompatible_of_isWeaklySADPCompatible [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hCompat : IsWeaklySADPCompatible Ps) :
    IsWeaklySDPCompatible Ps ∧
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
        rmdpSAValue Ps (stateActionReward r₀) γ π = rmdpSValue Ps (stateActionReward r₀) γ π :=
  ⟨hCompat.isWeaklySDPCompatible, fun π r₀ γ ↦
    rmdpSAValue_eq_rmdpSValue_of_isWeaklySADPCompatible hCompat
      (isStateActionReward_stateActionReward r₀) γ π⟩

/-- For nonempty compact convex weakly `(s, a)`-DP-compatible uncertainty sets, there exists a
`μ`-independent deterministic stationary policy `dstar : S → A` optimal over all history-dependent
policies and against both `Ps` and `histAdversarySet Ps`. -/
theorem exists_detStationaryPolicy_optimal_forall_probDist_of_isWeaklySADPCompatible [Nonempty S]
    [Fintype A] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySADPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpSAOptValue Ps (stateActionReward r₀) γ = rmdpSOptValue Ps (stateActionReward r₀) γ ∧
    ∃ dstar : S → A,
      rmdpSValue Ps (stateActionReward r₀) γ (detStationaryPolicy dstar) =
        rmdpSOptValue Ps (stateActionReward r₀) γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        IsMaxOn (fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) ''
            Ps)) (histPolicySet S A) (stationaryHistPolicy (detStationaryPolicy dstar)) ∧
        IsMaxOn (fun π ↦ sInf ((fun P ↦
            ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps))
            (histPolicySet S A) (stationaryHistPolicy (detStationaryPolicy dstar)) ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ
            (detStationaryPolicy dstar) P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) '' Ps)) ''
            histPolicySet S A) ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
            (stationaryHistPolicy (detStationaryPolicy dstar)) P s) '' histAdversarySet Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
            histPolicySet S A) := by
  obtain ⟨hopt, dstar, hdval, hdopt⟩ :=
    exists_detStationaryPolicy_optimal_of_isWeaklySADPCompatible hPs_ne hc hconv hPs hCompat r₀
      hγ₀ hγ₁
  refine ⟨hopt, dstar, hdval, fun μ hμ ↦ ?_⟩
  obtain ⟨_, hH_sup, hS_sup⟩ := hdopt μ hμ
  have hS_stat : sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
      (stationaryHistPolicy (detStationaryPolicy dstar)) (stationaryHistAdversary P) s) '' Ps) =
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
        rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) '' Ps)) ''
        histPolicySet S A) := by
    simpa only [rmdpHistValue_stationary] using hS_sup
  refine ⟨fun π hπ ↦ ?_, fun π hπ ↦ ?_, hS_sup, hH_sup⟩
  · rw [Set.mem_ofPred_eq]
    dsimp only
    rw [hS_stat]
    exact le_csSup (bddAbove_image_sInf_stationary hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ μ)
      ⟨π, hπ, rfl⟩
  · rw [Set.mem_ofPred_eq]
    dsimp only
    rw [hH_sup]
    exact le_csSup (bddAbove_image_sInf_adversary hPs_ne hPs (stateActionReward r₀) hγ₀ hγ₁ μ)
      ⟨π, hπ, rfl⟩

end WeakSADPCompatibility

/-! ### 9. Operator-Feasibility Characterizations of Weak SSP -/

section WeakOperatorRange
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Operator-feasibility characterization of weak `s`-SSP: `HasWeakSSSP Ps` holds iff
`rmdpSBellmanOp Ps (stateActionReward r₀) γ π v` lies in the range of nominal Bellman operators
`{rmdpNominalBellmanOp (stateActionReward r₀) γ π P v | P ∈ Ps}`. -/
theorem hasWeakSSSP_iff_rmdpSBellmanOp_mem_range {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) :
    HasWeakSSSP Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (v : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          rmdpSBellmanOp Ps (stateActionReward r₀) γ π v ∈
            Set.range (fun P : Ps ↦ rmdpNominalBellmanOp (stateActionReward r₀) γ π P.1 v) :=
  hasWeakSSSP_iff_forall_rmdpSBellmanOp_mem_range hPs_ne hPs

/-- Operator-feasibility characterization of weak `(s, a)`-SSP: `HasWeakSASSP Ps` holds iff
`rmdpSABellmanOp Ps (stateActionReward r₀) γ π v` lies in the range of nominal Bellman operators
`{rmdpNominalBellmanOp (stateActionReward r₀) γ π P v | P ∈ Ps}`. -/
theorem hasWeakSASSP_iff_rmdpSABellmanOp_mem_range {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) :
    HasWeakSASSP Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (v : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          rmdpSABellmanOp Ps (stateActionReward r₀) γ π v ∈
            Set.range (fun P : Ps ↦ rmdpNominalBellmanOp (stateActionReward r₀) γ π P.1 v) := by
  by_cases hA : Nonempty A
  · exact hasWeakSASSP_iff_forall_rmdpSABellmanOp_mem_range hPs_ne hPs
  · have : IsEmpty A := not_nonempty_iff.mp hA
    obtain ⟨P₀, hP₀⟩ := hPs_ne
    refine iff_of_true
      (fun _ ↦ ⟨P₀, Set.mem_iInter.mpr fun _ ↦ Set.mem_iInter.mpr fun a ↦ isEmptyElim a⟩)
      (fun π _ _ _ hπ _ _ ↦ ?_)
    by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      exact False.elim (hA (isStationaryPolicy_iff.mp hπ s₀).nonempty)
    · have : IsEmpty S := not_nonempty_iff.mp hS
      exact ⟨⟨P₀, hP₀⟩, Subsingleton.elim _ _⟩

end WeakOperatorRange

end Papers.arxiv_2411_08435
