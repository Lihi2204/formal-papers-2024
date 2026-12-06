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

public import PaperLib.Probability.Decision.RobustMDP.Compatibility
public import PaperLib.Probability.Decision.RobustMDP.History
import Papers.arxiv_2411_08435.TrajectoryUnrolling

/-!
# Initial-State Dependence of Stationary Optimal Policy Existence (Appendix G, Proposition 6)

Formalization of Appendix G (`app:example discussion`) Proposition 6
(`prop:existence of stat opt pol depend on mu`) of Julien Grand-Clément, Nian Si, and
Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes*
(`arXiv:2411.08435`, `moor_arxiv.tex`), proved under standard Lean
axioms over `PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,History}` via
`Papers/arxiv_2411_08435/TrajectoryUnrolling.lean`.

See `Papers/arxiv_2411_08435/FiveStateInitialDependence.lean` for Appendix G Proposition 7
(`prop:piopt depends on mu`) and Figure 7 (`fig:piopt depends on mu`).

## Main declarations

- Appendix G Proposition 6 (`Fin 6`, `Fin 2`, `γ = 1 / 2`):
  `Papers.arxiv_2411_08435.statOptMuKernel`, `Papers.arxiv_2411_08435.statOptMuReward`,
  `Papers.arxiv_2411_08435.statOptMuUncertaintySet`,
  `Papers.arxiv_2411_08435.statOptMuBranchProb`,
  `Papers.arxiv_2411_08435.statOptMuHistPolicy`,
  `Papers.arxiv_2411_08435.rmdpHistValue_statOptMu_state_three`,
  `Papers.arxiv_2411_08435.rmdpHistValue_statOptMu_state_zero`,
  `Papers.arxiv_2411_08435.statOptMu_hist_maximin_state_zero`,
  `Papers.arxiv_2411_08435.statOptMu_stationary_maximin_state_zero`,
  `Papers.arxiv_2411_08435.statOptMu_stationary_lt_hist_state_zero`,
  `Papers.arxiv_2411_08435.statOptMu_opt_state_zero_iff`,
  `Papers.arxiv_2411_08435.statOptMu_no_stationary_optimal_state_zero`,
  `Papers.arxiv_2411_08435.statOptMu_hist_maximin_state_three`,
  `Papers.arxiv_2411_08435.statOptMu_stationary_maximin_state_three`,
  `Papers.arxiv_2411_08435.statOptMu_opt_state_three_iff`,
  `Papers.arxiv_2411_08435.exists_sixState_rmdp_stationary_opt_depends_on_initial_state`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Appendix G Proposition 6
(`prop:existence of stat opt pol depend on mu`, `moor_arxiv.tex` lines 1129–1139).
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

/-! ### Appendix G Proposition 6: Stationary Optimal Policy Existence vs. Initial State -/

section SixStateInitialStateDependence

/-- Parametric transition kernel on six states `Fin 6` (`0..5`, corresponding to `1..6` in
1-indexed notation) and two actions `Fin 2` (`0=a₁, 1=a₂`), combining a history-sensitive entry
gadget at states `0, 1, 2` with the three-state randomized-stationary gadget at states `3, 4, 5`. -/
def statOptMuKernel (p : ℝ) (s : Fin 6) (a : Fin 2) (s' : Fin 6) : ℝ :=
  if s = 0 then twoPointDist p 1 2 s'
  else if s = 1 then twoPointDist p 3 5 s'
  else if s = 2 then twoPointDist (1 - p) 3 5 s'
  else if s = 3 then
    if a = 0 then twoPointDist (1 - p) 4 5 s' else twoPointDist p 4 5 s'
  else if s = 4 then pointMassDist 4 s'
  else pointMassDist 5 s'

/-- Unfolding formula for `statOptMuKernel`. -/
lemma statOptMuKernel_def (p : ℝ) :
    statOptMuKernel p = fun s a s' ↦
      if s = 0 then (if s' = 1 then p else if s' = 2 then 1 - p else 0)
      else if s = 1 then (if s' = 3 then p else if s' = 5 then 1 - p else 0)
      else if s = 2 then (if s' = 3 then 1 - p else if s' = 5 then p else 0)
      else if s = 3 then
        if a = 0 then (if s' = 4 then 1 - p else if s' = 5 then p else 0)
        else (if s' = 4 then p else if s' = 5 then 1 - p else 0)
      else if s = 4 then (if s' = 4 then 1 else 0)
      else (if s' = 5 then 1 else 0) := by
  ext s a s'
  fin_cases s <;> fin_cases a <;>
    simp only [statOptMuKernel, twoPointDist_apply, pointMassDist_apply, sub_sub_cancel]

/-- Entrywise evaluation of `statOptMuKernel`. -/
@[simp, grind =] lemma statOptMuKernel_apply (p : ℝ) (s : Fin 6) (a : Fin 2) (s' : Fin 6) :
    statOptMuKernel p s a s' =
      if s = 0 then (if s' = 1 then p else if s' = 2 then 1 - p else 0)
      else if s = 1 then (if s' = 3 then p else if s' = 5 then 1 - p else 0)
      else if s = 2 then (if s' = 3 then 1 - p else if s' = 5 then p else 0)
      else if s = 3 then
        if a = 0 then (if s' = 4 then 1 - p else if s' = 5 then p else 0)
        else (if s' = 4 then p else if s' = 5 then 1 - p else 0)
      else if s = 4 then (if s' = 4 then 1 else 0)
      else (if s' = 5 then 1 else 0) :=
  congrFun (congrFun (congrFun (statOptMuKernel_def p) s) a) s'

/-- State-action reward table on `Fin 6 × Fin 2` assigning unit reward at the absorbing target
state `5` and zero elsewhere. -/
def statOptMuReward (s : Fin 6) (_ : Fin 2) : ℝ :=
  if s = 5 then 1 else 0

/-- Unfolding formula for `statOptMuReward`. -/
lemma statOptMuReward_def : statOptMuReward = fun s _ ↦ if s = 5 then 1 else 0 := by rfl

/-- Entrywise evaluation of `statOptMuReward`. -/
@[simp, grind =] lemma statOptMuReward_apply (s : Fin 6) (a : Fin 2) :
    statOptMuReward s a = if s = 5 then 1 else 0 := by rfl

/-- One-parameter uncertainty set `{statOptMuKernel p | p ∈ [0, 1]}` on `Fin 6` and `Fin 2`. -/
def statOptMuUncertaintySet : Set (Fin 6 → Fin 2 → Fin 6 → ℝ) :=
  statOptMuKernel '' Set.Icc (0 : ℝ) 1

/-- Unfolding formula for `statOptMuUncertaintySet`. -/
lemma statOptMuUncertaintySet_def :
    statOptMuUncertaintySet = statOptMuKernel '' Set.Icc (0 : ℝ) 1 := by rfl

/-- Membership characterization for `statOptMuUncertaintySet`. -/
@[simp, grind =] lemma mem_statOptMuUncertaintySet_iff {P : Fin 6 → Fin 2 → Fin 6 → ℝ} :
    P ∈ statOptMuUncertaintySet ↔ ∃ p ∈ Set.Icc (0 : ℝ) 1, statOptMuKernel p = P := by rfl

/-- The parameterization `statOptMuKernel` is injective on `ℝ`. -/
theorem statOptMuKernel_injective : Function.Injective statOptMuKernel := by
  intro p₁ p₂ h
  simpa using congrFun (congrFun (congrFun h 0) 0) 1

private lemma statOptMuKernel_affine (p : ℝ) :
    statOptMuKernel p =
      statOptMuKernel 0 + p • (statOptMuKernel 1 - statOptMuKernel 0) := by
  ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> ring

/-- For `p ∈ [0, 1]`, `statOptMuKernel p` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_statOptMuKernel {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsMDPTransitionKernel (statOptMuKernel p) := by
  have h1m : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [isMDPTransitionKernel_iff_forall_isProbDist]; intro s a
  fin_cases s <;> fin_cases a <;> dsimp [statOptMuKernel]
  all_goals first
    | exact isProbDist_twoPointDist hp (by decide)
    | exact isProbDist_twoPointDist h1m (by decide)
    | exact isProbDist_pointMassDist _

/-- Every element of `statOptMuUncertaintySet` is a valid MDP transition kernel. -/
theorem isMDPKernelSet_statOptMuUncertaintySet : IsMDPKernelSet statOptMuUncertaintySet := by
  rintro P ⟨p, hp, rfl⟩; exact isMDPTransitionKernel_statOptMuKernel hp

/-- The uncertainty set `statOptMuUncertaintySet` is nonempty. -/
theorem nonempty_statOptMuUncertaintySet : statOptMuUncertaintySet.Nonempty :=
  ⟨statOptMuKernel 0, 0, by norm_num, rfl⟩

/-- The uncertainty set `statOptMuUncertaintySet` is compact. -/
theorem isCompact_statOptMuUncertaintySet : IsCompact statOptMuUncertaintySet :=
  isCompact_image_Icc_affine statOptMuKernel statOptMuKernel_affine

/-- The uncertainty set `statOptMuUncertaintySet` is convex over `ℝ`. -/
theorem convex_statOptMuUncertaintySet : Convex ℝ statOptMuUncertaintySet :=
  convex_image_Icc_affine statOptMuKernel statOptMuKernel_affine

/-- The uncertainty set `statOptMuUncertaintySet` violates the weak `s`-simultaneous solvability
property. -/
theorem not_hasWeakSSSP_statOptMuUncertaintySet : ¬ HasWeakSSSP statOptMuUncertaintySet := by
  intro hSSP
  let π := detStationaryPolicy (fun _ : Fin 6 ↦ (0 : Fin 2))
  let V : Fin 6 → ℝ := fun s ↦ if s = 3 then 1 else 0
  obtain ⟨P, hP⟩ := hasWeakSSSP_iff.mp hSSP π V (isStationaryPolicy_detStationaryPolicy _)
  have h1 := Set.mem_iInter.mp hP 1
  have h2 := Set.mem_iInter.mp hP 2
  obtain ⟨⟨p, _, rfl⟩, hmin1⟩ := mem_sArgMin_iff.mp h1
  obtain ⟨_, hmin2⟩ := mem_sArgMin_iff.mp h2
  have hle1 := hmin1 (statOptMuKernel 0) ⟨0, by norm_num, rfl⟩
  have hle2 := hmin2 (statOptMuKernel 1) ⟨1, by norm_num, rfl⟩
  simp only [π, V, Fin.sum_univ_two, detStationaryPolicy_apply, statOptMuKernel,
    twoPointDist_apply, ↓reduceIte] at hle1 hle2
  norm_num at hle1 hle2; linarith

/-- The uncertainty set `statOptMuUncertaintySet` is not weakly `s`-DP-compatible. -/
theorem not_isWeaklySDPCompatible_statOptMuUncertaintySet :
    ¬ IsWeaklySDPCompatible statOptMuUncertaintySet := by
  have htfae := (tfae_isWeaklySDPCompatible nonempty_statOptMuUncertaintySet
    isCompact_statOptMuUncertaintySet isMDPKernelSet_statOptMuUncertaintySet).out 1 3
  exact fun h ↦ not_hasWeakSSSP_statOptMuUncertaintySet (htfae.mp h)

/-- The uncertainty set `statOptMuUncertaintySet` is not `s`-rectangular. -/
theorem not_isSRectangular_statOptMuUncertaintySet :
    ¬ IsSRectangular statOptMuUncertaintySet :=
  fun h ↦ not_hasWeakSSSP_statOptMuUncertaintySet
    (h.hasStrongSSSP nonempty_statOptMuUncertaintySet isCompact_statOptMuUncertaintySet
      |>.hasWeakSSSP)

/-- Effective stage-2 probability `β_{s₁}(π)` of choosing action `0` (`a₁`) at state `3` after
passing through intermediate state `s₁ ∈ {1, 2}` from state `0`. -/
def statOptMuBranchProb (π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ)
    (s₁ : Fin 6) : ℝ :=
  ∑ a₀ : Fin 2, π 0 (Fin.elim0, 0) a₀ *
    ∑ a₁ : Fin 2, π 1 (@Fin.cons 0 (fun _ ↦ Fin 6 × Fin 2) (0, a₀) Fin.elim0, s₁) a₁ *
      π 2 (@Fin.cons 1 (fun _ ↦ Fin 6 × Fin 2) (0, a₀)
        (@Fin.cons 0 (fun _ ↦ Fin 6 × Fin 2) (s₁, a₁) Fin.elim0), 3) 0

/-- Unfolding formula for `statOptMuBranchProb`. -/
lemma statOptMuBranchProb_def (π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ)
    (s₁ : Fin 6) :
    statOptMuBranchProb π s₁ =
      ∑ a₀ : Fin 2, π 0 (Fin.elim0, 0) a₀ *
        ∑ a₁ : Fin 2, π 1 (@Fin.cons 0 (fun _ ↦ Fin 6 × Fin 2) (0, a₀) Fin.elim0, s₁) a₁ *
          π 2 (@Fin.cons 1 (fun _ ↦ Fin 6 × Fin 2) (0, a₀)
            (@Fin.cons 0 (fun _ ↦ Fin 6 × Fin 2) (s₁, a₁) Fin.elim0), 3) 0 := by rfl

/-- For any history-dependent policy `π`, `statOptMuBranchProb π s₁` lies in `[0, 1]`. -/
lemma statOptMuBranchProb_mem_Icc {π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) (s₁ : Fin 6) :
    statOptMuBranchProb π s₁ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun a₀ _ ↦ mul_nonneg (hπ.nonneg 0 _ a₀) ?_
    exact Finset.sum_nonneg fun a₁ _ ↦ mul_nonneg (hπ.nonneg 1 _ a₁) (hπ.nonneg 2 _ 0)
  · calc statOptMuBranchProb π s₁
        ≤ ∑ a₀ : Fin 2, π 0 (Fin.elim0, 0) a₀ *
            ∑ a₁ : Fin 2, π 1
              (@Fin.cons 0 (fun _ ↦ Fin 6 × Fin 2) (0, a₀) Fin.elim0, s₁) a₁ * 1 := by
          refine Finset.sum_le_sum fun a₀ _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg 0 _ a₀)
          exact Finset.sum_le_sum fun a₁ _ ↦
            mul_le_mul_of_nonneg_left (hπ.le_one 2 _ 0) (hπ.nonneg 1 _ a₁)
      _ = 1 := by
          simp_rw [mul_one, hπ.sum_eq_one 1 _, mul_one, hπ.sum_eq_one 0 _]

/-- On any stationary policy `π`, `statOptMuBranchProb (stationaryHistPolicy π) s₁ = π 3 0`. -/
lemma statOptMuBranchProb_stationary {π : Fin 6 → Fin 2 → ℝ}
    (hπ : IsStationaryPolicy π) (s₁ : Fin 6) :
    statOptMuBranchProb (stationaryHistPolicy π) s₁ = π 3 0 := by
  simp only [statOptMuBranchProb, stationaryHistPolicy_apply]
  simp_rw [← Finset.sum_mul, hπ.sum_eq_one s₁, one_mul, hπ.sum_eq_one 0, one_mul]

/-- Explicit optimal history-dependent policy on `Fin 6` and `Fin 2`: at stage `2` in state `3`,
it plays action `0` (`a₁`) after visiting state `1`, action `1` (`a₂`) after visiting state `2`,
and randomizes uniformly `(1 / 2, 1 / 2)` at all other histories (in particular at stage `0` in
state `3`). -/
noncomputable def statOptMuHistPolicy (t : ℕ) :
    (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ :=
  match t with
  | 2 => fun (hbar, s) a ↦
      if s = 3 then
        if (hbar 1).1 = 1 then (if a = 0 then 1 else 0)
        else if (hbar 1).1 = 2 then (if a = 1 then 1 else 0)
        else 1 / 2
      else 1 / 2
  | _ => fun _ _ ↦ 1 / 2

/-- Stage-2 evaluation formula for `statOptMuHistPolicy`. -/
@[simp] lemma statOptMuHistPolicy_two (hbar : Fin 2 → Fin 6 × Fin 2) (s : Fin 6) (a : Fin 2) :
    statOptMuHistPolicy 2 (hbar, s) a =
      if s = 3 then
        if (hbar 1).1 = 1 then (if a = 0 then 1 else 0)
        else if (hbar 1).1 = 2 then (if a = 1 then 1 else 0)
        else 1 / 2
      else 1 / 2 := by simp [statOptMuHistPolicy]

/-- Evaluation formula for `statOptMuHistPolicy` at stages other than `2`. -/
@[simp] lemma statOptMuHistPolicy_ne_two {t : ℕ} (ht : t ≠ 2)
    (h : (Fin t → Fin 6 × Fin 2) × Fin 6) (a : Fin 2) :
    statOptMuHistPolicy t h a = 1 / 2 := by
  rcases t with _ | _ | _ | t <;> simp [statOptMuHistPolicy] at *

/-- `statOptMuHistPolicy` is a valid history-dependent policy. -/
theorem isHistPolicy_statOptMuHistPolicy : IsHistPolicy statOptMuHistPolicy := by
  intro t ⟨hbar, s⟩
  by_cases ht : t = 2
  · subst ht; rw [isProbDist_iff]; refine ⟨fun a ↦ ?_, ?_⟩
    · simp only [statOptMuHistPolicy_two]; fin_cases a <;> split_ifs <;> norm_num
    · rw [Fin.sum_univ_two]; simp only [statOptMuHistPolicy_two]
      by_cases hs : s = 3 <;> by_cases h1 : (hbar 1).1 = 1 <;>
        by_cases h2 : (hbar 1).1 = 2 <;> simp [hs, h1, h2] <;> norm_num
  · exact isProbDist_iff.mpr ⟨fun _ ↦ by simp [statOptMuHistPolicy_ne_two ht],
      by simp [statOptMuHistPolicy_ne_two ht]⟩

/-- After visiting state `1`, `statOptMuHistPolicy` chooses action `0` with probability `1`. -/
@[simp, grind =] lemma statOptMuBranchProb_statOptMuHistPolicy_one :
    statOptMuBranchProb statOptMuHistPolicy 1 = 1 := by simp [statOptMuBranchProb]

/-- After visiting state `2`, `statOptMuHistPolicy` chooses action `0` with probability `0`. -/
@[simp, grind =] lemma statOptMuBranchProb_statOptMuHistPolicy_two :
    statOptMuBranchProb statOptMuHistPolicy 2 = 0 := by simp [statOptMuBranchProb]

/-- Closed-form history-dependent value starting from state `3` at discount factor `γ = 1 / 2`. -/
theorem rmdpHistValue_statOptMu_state_three
    {π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
        (stationaryHistAdversary (statOptMuKernel p)) 3 =
      π 0 (Fin.elim0, 3) 0 * p + (1 - π 0 (Fin.elim0, 3) 0) * (1 - p) := by
  have hP := isMDPTransitionKernel_statOptMuKernel hp
  rw [rmdpHistValue_unroll_stateActionReward statOptMuReward (by norm_num) (by norm_num) hπ hP 3,
    Fin.sum_univ_two]
  have hsum0 : π 0 (Fin.elim0, 3) 1 = 1 - π 0 (Fin.elim0, 3) 0 := by
    have h1 := hπ.sum_eq_one 0 (Fin.elim0, 3); rw [Fin.sum_univ_two] at h1; linarith
  have hv4 : ∀ a₀ : Fin 2, rmdpHistValue (stateActionReward statOptMuReward) (1 / 2)
      (shiftHistPolicy π (3, a₀)) (stationaryHistAdversary (statOptMuKernel p)) 4 = 0 :=
    fun a₀ ↦ by
      have heq := rmdpHistValue_absorbing_const statOptMuReward (γ := 1 / 2) (by norm_num)
        (by norm_num) (isHistPolicy_shiftHistPolicy hπ (3, a₀)) hP (s₀ := 4) (c := 0)
        (fun _ ↦ by simp [statOptMuKernel, pointMassDist_apply]) (fun _ ↦ by simp [statOptMuReward])
      linarith
  have hv5 : ∀ a₀ : Fin 2, rmdpHistValue (stateActionReward statOptMuReward) (1 / 2)
      (shiftHistPolicy π (3, a₀)) (stationaryHistAdversary (statOptMuKernel p)) 5 = 2 :=
    fun a₀ ↦ by
      have heq := rmdpHistValue_absorbing_const statOptMuReward (γ := 1 / 2) (by norm_num)
        (by norm_num) (isHistPolicy_shiftHistPolicy hπ (3, a₀)) hP (s₀ := 5) (c := 1)
        (fun _ ↦ by simp [statOptMuKernel, pointMassDist_apply]) (fun _ ↦ by simp [statOptMuReward])
      linarith
  dsimp [statOptMuKernel, statOptMuReward]; norm_num only
  simp (discharger := decide) only [sum_twoPointDist_mul]
  rw [hv4 0, hv5 0, hv4 1, hv5 1, hsum0]; ring

/-- Closed-form history-dependent value starting from state `0` at discount factor `γ = 1 / 2`. -/
theorem rmdpHistValue_statOptMu_state_zero
    {π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
        (stationaryHistAdversary (statOptMuKernel p)) 0 =
      (1 / 4) * (4 * p * (1 - p) +
        p ^ 2 * (statOptMuBranchProb π 1 * p + (1 - statOptMuBranchProb π 1) * (1 - p)) +
        (1 - p) ^ 2 * (statOptMuBranchProb π 2 * p + (1 - statOptMuBranchProb π 2) * (1 - p))) := by
  have hP := isMDPTransitionKernel_statOptMuKernel hp
  have hv5 : ∀ (σ : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ),
      IsHistPolicy σ → rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) σ
        (stationaryHistAdversary (statOptMuKernel p)) 5 = 2 := fun σ hσ ↦ by
    have heq := rmdpHistValue_absorbing_const statOptMuReward (γ := 1 / 2) (by norm_num)
      (by norm_num) hσ hP (s₀ := 5) (c := 1)
      (fun _ ↦ by simp [statOptMuKernel, pointMassDist_apply]) (fun _ ↦ by simp [statOptMuReward])
    linarith
  have hmid : ∀ (s₁ : Fin 6) (q : ℝ),
      (∀ a₁ : Fin 2, statOptMuKernel p s₁ a₁ = twoPointDist q 3 5) →
      (∀ a₁ : Fin 2, statOptMuReward s₁ a₁ = 0) →
      ∀ a₀ : Fin 2, rmdpHistValue (stateActionReward statOptMuReward) (1 / 2)
        (shiftHistPolicy π (0, a₀)) (stationaryHistAdversary (statOptMuKernel p)) s₁ =
      (1 / 2) * (q * (∑ a₁ : Fin 2, π 1 (consHist (0, a₀) Fin.elim0, s₁) a₁ *
          π 2 (consHist (0, a₀) (consHist (s₁, a₁) Fin.elim0), 3) 0 * p +
        (1 - ∑ a₁ : Fin 2, π 1 (consHist (0, a₀) Fin.elim0, s₁) a₁ *
          π 2 (consHist (0, a₀) (consHist (s₁, a₁) Fin.elim0), 3) 0) * (1 - p)) +
        (1 - q) * 2) := fun s₁ q hker hr a₀ ↦ by
    rw [rmdpHistValue_unroll_stateActionReward statOptMuReward (by norm_num) (by norm_num)
      (isHistPolicy_shiftHistPolicy hπ (0, a₀)) hP s₁, Fin.sum_univ_two, hker 0, hker 1, hr 0, hr 1]
    simp (discharger := decide) only [sum_twoPointDist_mul]
    rw [rmdpHistValue_statOptMu_state_three
        (isHistPolicy_shiftHistPolicy (isHistPolicy_shiftHistPolicy hπ (0, a₀)) (s₁, 0)) hp,
      rmdpHistValue_statOptMu_state_three
        (isHistPolicy_shiftHistPolicy (isHistPolicy_shiftHistPolicy hπ (0, a₀)) (s₁, 1)) hp,
      hv5 _ (isHistPolicy_shiftHistPolicy (isHistPolicy_shiftHistPolicy hπ (0, a₀)) (s₁, 0)),
      hv5 _ (isHistPolicy_shiftHistPolicy (isHistPolicy_shiftHistPolicy hπ (0, a₀)) (s₁, 1))]
    have hsum1 : π 1 (consHist (0, a₀) Fin.elim0, s₁) 1 =
        1 - π 1 (consHist (0, a₀) Fin.elim0, s₁) 0 := by
      have h1 := hπ.sum_eq_one 1 (consHist (0, a₀) Fin.elim0, s₁); rw [Fin.sum_univ_two] at h1
      linarith
    simp only [shiftHistPolicy_apply, Fin.sum_univ_two, hsum1]; ring
  have hv1 := hmid 1 p (fun _ ↦ by ext s'; simp [statOptMuKernel, twoPointDist_apply])
    (fun _ ↦ by simp [statOptMuReward])
  have hv2 := hmid 2 (1 - p) (fun _ ↦ by ext s'; simp [statOptMuKernel, twoPointDist_apply])
    (fun _ ↦ by simp [statOptMuReward])
  rw [rmdpHistValue_unroll_stateActionReward statOptMuReward (by norm_num) (by norm_num) hπ hP 0,
    Fin.sum_univ_two]
  dsimp [statOptMuKernel, statOptMuReward]; norm_num only
  simp (discharger := decide) only [sum_twoPointDist_mul]
  rw [hv1 0, hv2 0, hv1 1, hv2 1]
  have hsum0 : π 0 (Fin.elim0, 0) 1 = 1 - π 0 (Fin.elim0, 0) 0 := by
    have h1 := hπ.sum_eq_one 0 (Fin.elim0, 0); rw [Fin.sum_univ_two] at h1; linarith
  simp only [statOptMuBranchProb, consHist_def, Fin.sum_univ_two, hsum0]; ring

private lemma bddBelow_statOptMu_zero {π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) :
    BddBelow ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
      (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet) := ⟨0, by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; dsimp only; rw [rmdpHistValue_statOptMu_state_zero hπ hp]
  have hb1 := statOptMuBranchProb_mem_Icc hπ 1; have hb2 := statOptMuBranchProb_mem_Icc hπ 2
  have h1 : 0 ≤ statOptMuBranchProb π 1 * p + (1 - statOptMuBranchProb π 1) * (1 - p) := by
    nlinarith [hb1.1, hb1.2, hp.1, hp.2]
  have h2 : 0 ≤ statOptMuBranchProb π 2 * p + (1 - statOptMuBranchProb π 2) * (1 - p) := by
    nlinarith [hb2.1, hb2.2, hp.1, hp.2]
  nlinarith [hp.1, hp.2, sq_nonneg p, sq_nonneg (1 - p)]⟩

private lemma bddBelow_statOptMu_three {π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) :
    BddBelow ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
      (stationaryHistAdversary P) 3) '' statOptMuUncertaintySet) := ⟨0, by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; dsimp only; rw [rmdpHistValue_statOptMu_state_three hπ hp]
  have hb := hπ.mem_Icc 0 (Fin.elim0, 3) 0; nlinarith [hb.1, hb.2, hp.1, hp.2]⟩

/-- History-dependent maximin value starting from state `0` equals `1 / 4`, attained by
`statOptMuHistPolicy`. -/
theorem statOptMu_hist_maximin_state_zero :
    sSup ((fun π ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
        (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet)) ''
        histPolicySet (Fin 6) (Fin 2)) = 1 / 4 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    have hle := csInf_le (bddBelow_statOptMu_zero hπ)
      ⟨statOptMuKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    dsimp only at hle; rw [rmdpHistValue_statOptMu_state_zero hπ (by norm_num)] at hle
    linarith [(statOptMuBranchProb_mem_Icc hπ 1).2]
  · refine ⟨statOptMuHistPolicy, isHistPolicy_statOptMuHistPolicy,
      csInf_image_eq_of_forall_ge ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [rmdpHistValue_statOptMu_state_zero isHistPolicy_statOptMuHistPolicy hp,
        statOptMuBranchProb_statOptMuHistPolicy_one, statOptMuBranchProb_statOptMuHistPolicy_two]
      have hid : 4 * p * (1 - p) + p ^ 2 * (1 * p + (1 - 1) * (1 - p)) +
          (1 - p) ^ 2 * (0 * p + (1 - 0) * (1 - p)) = 1 + p * (1 - p) := by ring
      rw [hid]; nlinarith [hp.1, hp.2]
    · refine ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_statOptMu_state_zero isHistPolicy_statOptMuHistPolicy (by norm_num),
        statOptMuBranchProb_statOptMuHistPolicy_one, statOptMuBranchProb_statOptMuHistPolicy_two]
      ring

private lemma sInf_statOptMu_stationary_zero_le {π : Fin 6 → Fin 2 → ℝ}
    (hπ : IsStationaryPolicy π) :
    sInf ((fun P ↦ rmdpNominalValue (stateActionReward statOptMuReward) (1 / 2) π P 0) ''
        statOptMuUncertaintySet) ≤ (1 / 4) * min (π 3 0) (1 - π 3 0) := by
  rw [nominal_image_eq_hist]; have hπH := isHistPolicy_stationaryHistPolicy hπ
  have hle1 := csInf_le (bddBelow_statOptMu_zero hπH)
    ⟨statOptMuKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
  have hle0 := csInf_le (bddBelow_statOptMu_zero hπH)
    ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
  dsimp only at hle1 hle0
  rw [rmdpHistValue_statOptMu_state_zero hπH (by norm_num),
    statOptMuBranchProb_stationary hπ 1, statOptMuBranchProb_stationary hπ 2] at hle1 hle0
  by_cases hcmp : π 3 0 ≤ 1 - π 3 0
  · rw [min_eq_left hcmp]; linarith
  · rw [min_eq_right (le_of_not_ge hcmp)]; linarith

/-- Stationary maximin value starting from state `0` equals `1 / 8`, attained at `π 3 0 = 1 / 2`.
-/
theorem statOptMu_stationary_maximin_state_zero :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward statOptMuReward) (1 / 2) π P 0) ''
        statOptMuUncertaintySet)) '' stationaryPolicySet (Fin 6) (Fin 2)) = 1 / 8 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    linarith [sInf_statOptMu_stationary_zero_le hπ, min_le_left (π 3 0) (1 - π 3 0),
      min_le_right (π 3 0) (1 - π 3 0)]
  · have hu := isStationaryPolicy_uniformStationaryPolicy (Fin 6) (Fin 2)
    have huH := isHistPolicy_stationaryHistPolicy hu
    refine ⟨uniformStationaryPolicy, hu, csInf_image_eq_of_forall_ge ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [← rmdpHistValue_stationary, rmdpHistValue_statOptMu_state_zero huH hp,
        statOptMuBranchProb_stationary hu 1, statOptMuBranchProb_stationary hu 2]
      have hu3 : (uniformStationaryPolicy : Fin 6 → Fin 2 → ℝ) 3 0 = 1 / 2 := by
        simp [uniformStationaryPolicy_apply]
      rw [hu3]; nlinarith [hp.1, hp.2]
    · refine ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [← rmdpHistValue_stationary, rmdpHistValue_statOptMu_state_zero huH (by norm_num),
        statOptMuBranchProb_stationary hu 1, statOptMuBranchProb_stationary hu 2]
      simp [uniformStationaryPolicy_apply]; ring

/-- Strict gap `1 / 8 < 1 / 4` between stationary and history-dependent maximin values when
starting from state `0`. -/
theorem statOptMu_stationary_lt_hist_state_zero :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward statOptMuReward) (1 / 2) π P 0) ''
        statOptMuUncertaintySet)) '' stationaryPolicySet (Fin 6) (Fin 2)) <
      sSup ((fun π ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
        (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet)) ''
        histPolicySet (Fin 6) (Fin 2)) := by
  rw [statOptMu_stationary_maximin_state_zero, statOptMu_hist_maximin_state_zero]; norm_num

/-- A history-dependent policy `π` is optimal starting from state `0` if and only if its
effective action-`0` probabilities at state `3` are `1` after state `1` and `0` after state `2`. -/
theorem statOptMu_opt_state_zero_iff {π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) :
    sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
        (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet) =
      sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) σ
        (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet)) ''
        histPolicySet (Fin 6) (Fin 2)) ↔
    statOptMuBranchProb π 1 = 1 ∧ statOptMuBranchProb π 2 = 0 := by
  rw [statOptMu_hist_maximin_state_zero]
  refine ⟨fun heq ↦ ?_, fun ⟨hb1, hb2⟩ ↦ ?_⟩
  · have hle1 := csInf_le (bddBelow_statOptMu_zero hπ)
      ⟨statOptMuKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    have hle0 := csInf_le (bddBelow_statOptMu_zero hπ)
      ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
    rw [heq] at hle1 hle0; dsimp only at hle1 hle0
    rw [rmdpHistValue_statOptMu_state_zero hπ (by norm_num)] at hle1 hle0
    exact ⟨by linarith [(statOptMuBranchProb_mem_Icc hπ 1).2],
      by linarith [(statOptMuBranchProb_mem_Icc hπ 2).1]⟩
  · refine csInf_image_eq_of_forall_ge ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [rmdpHistValue_statOptMu_state_zero hπ hp, hb1, hb2]
      have hid : 4 * p * (1 - p) + p ^ 2 * (1 * p + (1 - 1) * (1 - p)) +
          (1 - p) ^ 2 * (0 * p + (1 - 0) * (1 - p)) = 1 + p * (1 - p) := by ring
      rw [hid]; nlinarith [hp.1, hp.2]
    · refine ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_statOptMu_state_zero hπ (by norm_num), hb1, hb2]; ring

/-- No stationary policy is optimal when starting from state `0`. -/
theorem statOptMu_no_stationary_optimal_state_zero {π : Fin 6 → Fin 2 → ℝ}
    (hπ : IsStationaryPolicy π) :
    sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2)
        (stationaryHistPolicy π) (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet) <
      sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) σ
        (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet)) ''
        histPolicySet (Fin 6) (Fin 2)) := by
  have hle : sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2)
      (stationaryHistPolicy π) (stationaryHistAdversary P) 0) '' statOptMuUncertaintySet) ≤
      1 / 8 := by
    simp_rw [rmdpHistValue_stationary]
    linarith [sInf_statOptMu_stationary_zero_le hπ, min_le_left (π 3 0) (1 - π 3 0),
      min_le_right (π 3 0) (1 - π 3 0)]
  rw [statOptMu_hist_maximin_state_zero]; linarith

/-- History-dependent maximin value starting from state `3` equals `1 / 2`. -/
theorem statOptMu_hist_maximin_state_three :
    sSup ((fun π ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
        (stationaryHistAdversary P) 3) '' statOptMuUncertaintySet)) ''
        histPolicySet (Fin 6) (Fin 2)) = 1 / 2 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    have hle1 := csInf_le (bddBelow_statOptMu_three hπ)
      ⟨statOptMuKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    have hle0 := csInf_le (bddBelow_statOptMu_three hπ)
      ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
    dsimp only at hle1 hle0
    rw [rmdpHistValue_statOptMu_state_three hπ (by norm_num)] at hle1 hle0; linarith
  · refine ⟨statOptMuHistPolicy, isHistPolicy_statOptMuHistPolicy,
      csInf_image_eq_of_forall_ge ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [rmdpHistValue_statOptMu_state_three isHistPolicy_statOptMuHistPolicy hp,
        statOptMuHistPolicy_ne_two (by decide)]; linarith
    · refine ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_statOptMu_state_three isHistPolicy_statOptMuHistPolicy (by norm_num),
        statOptMuHistPolicy_ne_two (by decide)]; ring

/-- Stationary maximin value starting from state `3` equals `1 / 2`, attained by
`uniformStationaryPolicy`. -/
theorem statOptMu_stationary_maximin_state_three :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward statOptMuReward) (1 / 2) π P 3) ''
        statOptMuUncertaintySet)) '' stationaryPolicySet (Fin 6) (Fin 2)) = 1 / 2 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    rw [nominal_image_eq_hist]; have hπH := isHistPolicy_stationaryHistPolicy hπ
    have hle1 := csInf_le (bddBelow_statOptMu_three hπH)
      ⟨statOptMuKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    have hle0 := csInf_le (bddBelow_statOptMu_three hπH)
      ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
    dsimp only at hle1 hle0
    rw [rmdpHistValue_statOptMu_state_three hπH (by norm_num),
      stationaryHistPolicy_apply] at hle1 hle0
    linarith
  · have hu := isStationaryPolicy_uniformStationaryPolicy (Fin 6) (Fin 2)
    have huH := isHistPolicy_stationaryHistPolicy hu
    refine ⟨uniformStationaryPolicy, hu, csInf_image_eq_of_forall_ge ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [← rmdpHistValue_stationary, rmdpHistValue_statOptMu_state_three huH hp]
      simp [stationaryHistPolicy_apply, uniformStationaryPolicy_apply]; linarith
    · refine ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [← rmdpHistValue_stationary, rmdpHistValue_statOptMu_state_three huH (by norm_num)]
      simp [stationaryHistPolicy_apply, uniformStationaryPolicy_apply]; ring

/-- Starting from state `3`, a history-dependent policy `π` is optimal if and only if its initial
action distribution at state `3` is uniform (`π 0 (Fin.elim0, 3) 0 = 1 / 2`). -/
theorem statOptMu_opt_state_three_iff {π : ∀ t : ℕ, (Fin t → Fin 6 × Fin 2) × Fin 6 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) :
    sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) π
        (stationaryHistAdversary P) 3) '' statOptMuUncertaintySet) =
      sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward statOptMuReward) (1 / 2) σ
        (stationaryHistAdversary P) 3) '' statOptMuUncertaintySet)) ''
        histPolicySet (Fin 6) (Fin 2)) ↔
    π 0 (Fin.elim0, 3) 0 = 1 / 2 := by
  rw [statOptMu_hist_maximin_state_three]
  refine ⟨fun heq ↦ ?_, fun hhalf ↦ ?_⟩
  · have hle1 := csInf_le (bddBelow_statOptMu_three hπ)
      ⟨statOptMuKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    have hle0 := csInf_le (bddBelow_statOptMu_three hπ)
      ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
    rw [heq] at hle1 hle0; dsimp only at hle1 hle0
    rw [rmdpHistValue_statOptMu_state_three hπ (by norm_num)] at hle1 hle0; linarith
  · refine csInf_image_eq_of_forall_ge ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩; rw [rmdpHistValue_statOptMu_state_three hπ hp, hhalf]; linarith
    · refine ⟨statOptMuKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_statOptMu_state_three hπ (by norm_num), hhalf]; ring

/-- Synthesis of Proposition 6 (`prop:existence of stat opt pol depend on mu`): there
exists a compact convex non-`s`-rectangular six-state RMDP where starting from state `0` admits an
optimal history-dependent policy (`statOptMuHistPolicy`) with uniquely determined branch
probabilities `(1, 0)` and no stationary optimal policy, whereas starting from state `3` admits a
stationary optimal policy (`uniformStationaryPolicy`) with uniquely determined initial action
distribution `(1 / 2, 1 / 2)`. -/
theorem exists_sixState_rmdp_stationary_opt_depends_on_initial_state :
    ∃ (Ps : Set (Fin 6 → Fin 2 → Fin 6 → ℝ)) (r₀ : Fin 6 → Fin 2 → ℝ),
      Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧ IsMDPKernelSet Ps ∧ ¬ IsSRectangular Ps ∧
      (∃ π ∈ histPolicySet (Fin 6) (Fin 2),
        sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 2) π
          (stationaryHistAdversary P) 0) '' Ps) =
        sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 2) σ
          (stationaryHistAdversary P) 0) '' Ps)) '' histPolicySet (Fin 6) (Fin 2))) ∧
      (∀ π ∈ stationaryPolicySet (Fin 6) (Fin 2),
        sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 2) (stationaryHistPolicy π)
          (stationaryHistAdversary P) 0) '' Ps) <
        sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 2) σ
          (stationaryHistAdversary P) 0) '' Ps)) '' histPolicySet (Fin 6) (Fin 2))) ∧
      (∃ π ∈ stationaryPolicySet (Fin 6) (Fin 2),
        sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 2) (stationaryHistPolicy π)
          (stationaryHistAdversary P) 3) '' Ps) =
        sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 2) σ
          (stationaryHistAdversary P) 3) '' Ps)) '' histPolicySet (Fin 6) (Fin 2))) := by
  refine ⟨statOptMuUncertaintySet, statOptMuReward, nonempty_statOptMuUncertaintySet,
    isCompact_statOptMuUncertaintySet, convex_statOptMuUncertaintySet,
    isMDPKernelSet_statOptMuUncertaintySet, not_isSRectangular_statOptMuUncertaintySet, ?_, ?_, ?_⟩
  · exact ⟨statOptMuHistPolicy, isHistPolicy_statOptMuHistPolicy,
      (statOptMu_opt_state_zero_iff isHistPolicy_statOptMuHistPolicy).mpr
        ⟨statOptMuBranchProb_statOptMuHistPolicy_one, statOptMuBranchProb_statOptMuHistPolicy_two⟩⟩
  · intro π hπ; exact statOptMu_no_stationary_optimal_state_zero hπ
  · refine ⟨uniformStationaryPolicy, isStationaryPolicy_uniformStationaryPolicy _ _, ?_⟩
    exact (statOptMu_opt_state_three_iff
      (isHistPolicy_stationaryHistPolicy (isStationaryPolicy_uniformStationaryPolicy _ _))).mpr
      (by simp [stationaryHistPolicy_apply, uniformStationaryPolicy_apply])

end SixStateInitialStateDependence

end Papers.arxiv_2411_08435
