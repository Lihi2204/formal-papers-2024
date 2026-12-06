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
# Initial-State Dependence of Stationary Optimal Policies (Appendix G, Proposition 7 & Figure 7)

Formalization of Appendix G (`app:example discussion`) Proposition 7
(`prop:piopt depends on mu`) and Figure 7 (`fig:piopt depends on mu`) of Julien
Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets in
Robust Markov Decision Processes* (`arXiv:2411.08435`,
`moor_arxiv.tex`), proved under standard Lean axioms over
`PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,History}` via
`Papers/arxiv_2411_08435/TrajectoryUnrolling.lean`.

## Main declarations

- Appendix G Proposition 7 & Figure 7 (`Fin 5`, `Fin 2`, `γ = 1 / 4`):
  `Papers.arxiv_2411_08435.piOptDepKernel`, `Papers.arxiv_2411_08435.piOptDepReward`,
  `Papers.arxiv_2411_08435.piOptDepUncertaintySet`,
  `Papers.arxiv_2411_08435.piOptDepPolicy`,
  `Papers.arxiv_2411_08435.piOptDepBranchProb`,
  `Papers.arxiv_2411_08435.rmdpHistValue_piOptDep_state_b_of_lt_one`,
  `Papers.arxiv_2411_08435.rmdpHistValue_piOptDep_state_b`,
  `Papers.arxiv_2411_08435.rmdpHistValue_piOptDep_state_a_of_lt_one`,
  `Papers.arxiv_2411_08435.rmdpHistValue_piOptDep_state_a`,
  `Papers.arxiv_2411_08435.one_sub_mul_expectedReturn_piOptDep`,
  `Papers.arxiv_2411_08435.piOptDep_hist_maximin_state_b`,
  `Papers.arxiv_2411_08435.piOptDep_stationary_maximin_state_b`,
  `Papers.arxiv_2411_08435.piOptDep_opt_hist_state_b_iff`,
  `Papers.arxiv_2411_08435.piOptDep_opt_stationary_state_b_iff`,
  `Papers.arxiv_2411_08435.sInf_piOptDep_state_a_of_one_sixth_le`,
  `Papers.arxiv_2411_08435.sInf_piOptDep_state_a_of_le_one_sixth`,
  `Papers.arxiv_2411_08435.piOptDep_hist_maximin_state_a`,
  `Papers.arxiv_2411_08435.piOptDep_stationary_maximin_state_a`,
  `Papers.arxiv_2411_08435.piOptDep_opt_hist_state_a_iff`,
  `Papers.arxiv_2411_08435.piOptDep_opt_stationary_state_a_iff`,
  `Papers.arxiv_2411_08435.piOptDep_no_stationary_optimal_both`,
  `Papers.arxiv_2411_08435.not_hasWeakSSSP_piOptDepUncertaintySet`,
  `Papers.arxiv_2411_08435.exists_fiveState_rmdp_stationary_opt_policy_depends_on_initial_state`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Appendix G Proposition 7
(`prop:piopt depends on mu`) and Figure 7 (`fig:piopt depends on mu`,
`moor_arxiv.tex` lines 1141–1234).

## Formalization notes

- In Appendix G (`moor_arxiv.tex` line 1190, inside the proof of Proposition 7), the displayed
  minimizer formula writes `(3/2 - β) / (2 * (2β - 1))` with a negated denominator instead of the
  true convex quadratic minimizer `p*(β) = (3/2 - β) / (2 * (1 - 2β))` (the paper's subsequent
  lines 1191 and 1197 already use `1 - 2β`). Lines 1191 also writes `p* ≤ 1 ↔ β < 1 / 6`, omitting
  the boundary case `β = 1 / 6` where `p* = 1`.
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

/-! ### Appendix G Proposition 7 & Figure 7: Optimal Policy Depends on Initial State -/

section FiveStateInitialStateDependence

/-- Parametric transition kernel on five states `Fin 5` (`0=a, 1=b, 2=c, 3=d, 4=e`) and two
actions `Fin 2` (`0=a₁, 1=a₂`) for Proposition 7 (`prop:piopt depends on mu`) and Figure 7
(`fig:piopt depends on mu`). -/
def piOptDepKernel (p : ℝ) (s : Fin 5) (a : Fin 2) (s' : Fin 5) : ℝ :=
  if s = 0 then twoPointDist p 1 2 s'
  else if s = 1 then
    if a = 0 then twoPointDist p 3 4 s' else twoPointDist (1 - p) 3 4 s'
  else if s = 2 then pointMassDist 2 s'
  else if s = 3 then pointMassDist 3 s'
  else pointMassDist 4 s'

/-- Unfolding formula for `piOptDepKernel`. -/
lemma piOptDepKernel_def (p : ℝ) :
    piOptDepKernel p = fun s a s' ↦
      if s = 0 then (if s' = 1 then p else if s' = 2 then 1 - p else 0)
      else if s = 1 then
        if a = 0 then (if s' = 3 then p else if s' = 4 then 1 - p else 0)
        else (if s' = 3 then 1 - p else if s' = 4 then p else 0)
      else if s = 2 then (if s' = 2 then 1 else 0)
      else if s = 3 then (if s' = 3 then 1 else 0)
      else (if s' = 4 then 1 else 0) := by
  ext s a s'; fin_cases s <;> fin_cases a <;>
    simp only [piOptDepKernel, twoPointDist_apply, pointMassDist_apply, sub_sub_cancel]

/-- Entrywise evaluation of `piOptDepKernel`. -/
@[simp, grind =] lemma piOptDepKernel_apply (p : ℝ) (s : Fin 5) (a : Fin 2) (s' : Fin 5) :
    piOptDepKernel p s a s' =
      if s = 0 then (if s' = 1 then p else if s' = 2 then 1 - p else 0)
      else if s = 1 then
        if a = 0 then (if s' = 3 then p else if s' = 4 then 1 - p else 0)
        else (if s' = 3 then 1 - p else if s' = 4 then p else 0)
      else if s = 2 then (if s' = 2 then 1 else 0)
      else if s = 3 then (if s' = 3 then 1 else 0)
      else (if s' = 4 then 1 else 0) :=
  congrFun (congrFun (congrFun (piOptDepKernel_def p) s) a) s'

/-- State-action reward table on `Fin 5 × Fin 2` matching Figure 7: `1 / 2` at `c` (`2`), `-1` at
`d` (`3`), `1` at `e` (`4`), and `0` at `a, b` (`0, 1`). -/
noncomputable def piOptDepReward (s : Fin 5) (_ : Fin 2) : ℝ :=
  if s = 2 then 1 / 2 else if s = 3 then -1 else if s = 4 then 1 else 0

/-- Unfolding formula for `piOptDepReward`. -/
lemma piOptDepReward_def :
    piOptDepReward = fun s _ ↦
      if s = 2 then 1 / 2 else if s = 3 then -1 else if s = 4 then 1 else 0 := by rfl

/-- Entrywise evaluation of `piOptDepReward`. -/
@[simp, grind =] lemma piOptDepReward_apply (s : Fin 5) (a : Fin 2) :
    piOptDepReward s a =
      if s = 2 then 1 / 2 else if s = 3 then -1 else if s = 4 then 1 else 0 := by rfl

/-- One-parameter uncertainty set `{piOptDepKernel p | p ∈ [0, 1]}` on `Fin 5` and `Fin 2`. -/
def piOptDepUncertaintySet : Set (Fin 5 → Fin 2 → Fin 5 → ℝ) :=
  piOptDepKernel '' Set.Icc (0 : ℝ) 1

/-- Unfolding formula for `piOptDepUncertaintySet`. -/
lemma piOptDepUncertaintySet_def :
    piOptDepUncertaintySet = piOptDepKernel '' Set.Icc (0 : ℝ) 1 := by rfl

/-- Membership characterization for `piOptDepUncertaintySet`. -/
@[simp, grind =] lemma mem_piOptDepUncertaintySet_iff {P : Fin 5 → Fin 2 → Fin 5 → ℝ} :
    P ∈ piOptDepUncertaintySet ↔ ∃ p ∈ Set.Icc (0 : ℝ) 1, piOptDepKernel p = P := by rfl

/-- Stationary policy on `Fin 5` and `Fin 2` playing action `0` with probability `α` at state `0`
(`a`), probability `β` at state `1` (`b`), and deterministically playing `0` at `c, d, e`. -/
def piOptDepPolicy (α β : ℝ) (s : Fin 5) (a : Fin 2) : ℝ :=
  if s = 0 then (if a = 0 then α else 1 - α)
  else if s = 1 then (if a = 0 then β else 1 - β)
  else (if a = 0 then 1 else 0)

/-- Unfolding formula for `piOptDepPolicy`. -/
lemma piOptDepPolicy_def (α β : ℝ) :
    piOptDepPolicy α β = fun s a ↦
      if s = 0 then (if a = 0 then α else 1 - α)
      else if s = 1 then (if a = 0 then β else 1 - β)
      else (if a = 0 then 1 else 0) := by rfl

/-- Entrywise evaluation of `piOptDepPolicy`. -/
@[simp, grind =] lemma piOptDepPolicy_apply (α β : ℝ) (s : Fin 5) (a : Fin 2) :
    piOptDepPolicy α β s a =
      if s = 0 then (if a = 0 then α else 1 - α)
      else if s = 1 then (if a = 0 then β else 1 - β)
      else (if a = 0 then 1 else 0) := by rfl

/-- For `α, β ∈ [0, 1]`, `piOptDepPolicy α β` is a valid stationary policy. -/
theorem isStationaryPolicy_piOptDepPolicy {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : IsStationaryPolicy (piOptDepPolicy α β) := by
  rw [isStationaryPolicy_iff]; intro s; rw [isProbDist_iff]
  refine ⟨fun a ↦ by dsimp [piOptDepPolicy]; split_ifs <;> linarith [hα.1, hα.2, hβ.1, hβ.2], ?_⟩
  rw [Fin.sum_univ_two]; dsimp [piOptDepPolicy]; split_ifs <;> ring

/-- The parameterization `piOptDepKernel` is injective on `ℝ`. -/
theorem piOptDepKernel_injective : Function.Injective piOptDepKernel := by
  intro p₁ p₂ h; simpa using congrFun (congrFun (congrFun h 0) 0) 1

private lemma piOptDepKernel_affine (p : ℝ) :
    piOptDepKernel p = piOptDepKernel 0 + p • (piOptDepKernel 1 - piOptDepKernel 0) := by
  ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> ring

/-- For `p ∈ [0, 1]`, `piOptDepKernel p` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_piOptDepKernel {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsMDPTransitionKernel (piOptDepKernel p) := by
  have h1m : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [isMDPTransitionKernel_iff_forall_isProbDist]; intro s a
  fin_cases s <;> fin_cases a <;> dsimp [piOptDepKernel]
  all_goals first
    | exact isProbDist_twoPointDist hp (by decide)
    | exact isProbDist_twoPointDist h1m (by decide)
    | exact isProbDist_pointMassDist _

/-- Every element of `piOptDepUncertaintySet` is a valid MDP transition kernel. -/
theorem isMDPKernelSet_piOptDepUncertaintySet : IsMDPKernelSet piOptDepUncertaintySet := by
  rintro P ⟨p, hp, rfl⟩; exact isMDPTransitionKernel_piOptDepKernel hp

/-- The uncertainty set `piOptDepUncertaintySet` is nonempty. -/
theorem nonempty_piOptDepUncertaintySet : piOptDepUncertaintySet.Nonempty :=
  ⟨piOptDepKernel 0, 0, by norm_num, rfl⟩

/-- The uncertainty set `piOptDepUncertaintySet` is compact. -/
theorem isCompact_piOptDepUncertaintySet : IsCompact piOptDepUncertaintySet :=
  isCompact_image_Icc_affine piOptDepKernel piOptDepKernel_affine

/-- The uncertainty set `piOptDepUncertaintySet` is convex over `ℝ`. -/
theorem convex_piOptDepUncertaintySet : Convex ℝ piOptDepUncertaintySet :=
  convex_image_Icc_affine piOptDepKernel piOptDepKernel_affine

/-- Item 4 of Proposition 7 (`prop:piopt depends on mu`): `piOptDepUncertaintySet` violates
the weak `s`-simultaneous solvability property, witnessed by `V = ![0, 0, 1, 1, 0]` and the
deterministic policy playing action `0` (`a₁`). -/
theorem not_hasWeakSSSP_piOptDepUncertaintySet : ¬ HasWeakSSSP piOptDepUncertaintySet := by
  intro hSSP
  let π := detStationaryPolicy (fun _ : Fin 5 ↦ (0 : Fin 2))
  let V : Fin 5 → ℝ := fun s ↦ if s = 2 ∨ s = 3 then 1 else 0
  obtain ⟨P, hP⟩ := hasWeakSSSP_iff.mp hSSP π V (isStationaryPolicy_detStationaryPolicy _)
  obtain ⟨⟨p, _, rfl⟩, hmin0⟩ := mem_sArgMin_iff.mp (Set.mem_iInter.mp hP 0)
  obtain ⟨_, hmin1⟩ := mem_sArgMin_iff.mp (Set.mem_iInter.mp hP 1)
  have hle0 := hmin0 (piOptDepKernel 1) ⟨1, by norm_num, rfl⟩
  have hle1 := hmin1 (piOptDepKernel 0) ⟨0, by norm_num, rfl⟩
  simp only [π, V, Fin.sum_univ_two, Fin.sum_univ_five, detStationaryPolicy_apply,
    piOptDepKernel, twoPointDist_apply, ↓reduceIte] at hle0 hle1
  norm_num at hle0 hle1; linarith

/-- The uncertainty set `piOptDepUncertaintySet` is not weakly `s`-DP-compatible. -/
theorem not_isWeaklySDPCompatible_piOptDepUncertaintySet :
    ¬ IsWeaklySDPCompatible piOptDepUncertaintySet := by
  have htfae := (tfae_isWeaklySDPCompatible nonempty_piOptDepUncertaintySet
    isCompact_piOptDepUncertaintySet isMDPKernelSet_piOptDepUncertaintySet).out 1 3
  exact fun h ↦ not_hasWeakSSSP_piOptDepUncertaintySet (htfae.mp h)

/-- The uncertainty set `piOptDepUncertaintySet` is not strongly `s`-DP-compatible. -/
theorem not_isStronglySDPCompatible_piOptDepUncertaintySet :
    ¬ IsStronglySDPCompatible piOptDepUncertaintySet :=
  fun h ↦ not_isWeaklySDPCompatible_piOptDepUncertaintySet h.isWeaklySDPCompatible

/-- The uncertainty set `piOptDepUncertaintySet` is not `s`-rectangular. -/
theorem not_isSRectangular_piOptDepUncertaintySet :
    ¬ IsSRectangular piOptDepUncertaintySet :=
  fun h ↦ not_hasWeakSSSP_piOptDepUncertaintySet
    (h.hasStrongSSSP nonempty_piOptDepUncertaintySet isCompact_piOptDepUncertaintySet
      |>.hasWeakSSSP)

/-- Effective stage-1 probability `α β₁ + (1 - α) β₂` of playing action `0` (`a₁`) at state `1`
(`b`) after starting at state `0` (`a`). -/
def piOptDepBranchProb (π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ) : ℝ :=
  ∑ a₀ : Fin 2, π 0 (Fin.elim0, 0) a₀ *
    π 1 (@Fin.cons 0 (fun _ ↦ Fin 5 × Fin 2) (0, a₀) Fin.elim0, 1) 0

/-- Unfolding formula for `piOptDepBranchProb`. -/
lemma piOptDepBranchProb_def (π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ) :
    piOptDepBranchProb π = ∑ a₀ : Fin 2, π 0 (Fin.elim0, 0) a₀ *
      π 1 (@Fin.cons 0 (fun _ ↦ Fin 5 × Fin 2) (0, a₀) Fin.elim0, 1) 0 := by rfl

/-- For any history-dependent policy `π`, `piOptDepBranchProb π` lies in `[0, 1]`. -/
lemma piOptDepBranchProb_mem_Icc {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) : piOptDepBranchProb π ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun a₀ _ ↦ mul_nonneg (hπ.nonneg 0 _ a₀) (hπ.nonneg 1 _ 0), ?_⟩
  calc piOptDepBranchProb π
      ≤ ∑ a₀ : Fin 2, π 0 (Fin.elim0, 0) a₀ * 1 :=
        Finset.sum_le_sum fun a₀ _ ↦ mul_le_mul_of_nonneg_left (hπ.le_one 1 _ 0) (hπ.nonneg 0 _ a₀)
    _ = 1 := by simp_rw [mul_one, hπ.sum_eq_one 0 _]

/-- On any stationary policy `π`, `piOptDepBranchProb (stationaryHistPolicy π) = π 1 0`. -/
lemma piOptDepBranchProb_stationary {π : Fin 5 → Fin 2 → ℝ}
    (hπ : IsStationaryPolicy π) : piOptDepBranchProb (stationaryHistPolicy π) = π 1 0 := by
  simp only [piOptDepBranchProb, stationaryHistPolicy_apply]
  rw [← Finset.sum_mul, hπ.sum_eq_one 0, one_mul]

/-- Closed-form history-dependent value starting from state `1` (`b`) for any `γ ∈ [0, 1)`. -/
theorem rmdpHistValue_piOptDep_state_b_of_lt_one
    {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) {γ p : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rmdpHistValue (stateActionReward piOptDepReward) γ π
        (stationaryHistAdversary (piOptDepKernel p)) 1 =
      (γ / (1 - γ)) * (2 * π 0 (Fin.elim0, 1) 0 - 1) * (1 - 2 * p) := by
  have hP := isMDPTransitionKernel_piOptDepKernel hp
  rw [rmdpHistValue_unroll_stateActionReward piOptDepReward hγ₀ hγ₁ hπ hP 1, Fin.sum_univ_two]
  have hsum0 : π 0 (Fin.elim0, 1) 1 = 1 - π 0 (Fin.elim0, 1) 0 := by
    have h1 := hπ.sum_eq_one 0 (Fin.elim0, 1); rw [Fin.sum_univ_two] at h1; linarith
  have hv3 : ∀ a₀ : Fin 2, rmdpHistValue (stateActionReward piOptDepReward) γ
      (shiftHistPolicy π (1, a₀)) (stationaryHistAdversary (piOptDepKernel p)) 3 =
      (-1) / (1 - γ) := fun a₀ ↦
    rmdpHistValue_absorbing_const piOptDepReward hγ₀ hγ₁ (isHistPolicy_shiftHistPolicy hπ (1, a₀))
      hP (s₀ := 3) (c := -1) (fun _ ↦ by simp [piOptDepKernel, pointMassDist_apply])
      (fun _ ↦ by simp [piOptDepReward])
  have hv4 : ∀ a₀ : Fin 2, rmdpHistValue (stateActionReward piOptDepReward) γ
      (shiftHistPolicy π (1, a₀)) (stationaryHistAdversary (piOptDepKernel p)) 4 =
      1 / (1 - γ) := fun a₀ ↦
    rmdpHistValue_absorbing_const piOptDepReward hγ₀ hγ₁ (isHistPolicy_shiftHistPolicy hπ (1, a₀))
      hP (s₀ := 4) (c := 1) (fun _ ↦ by simp [piOptDepKernel, pointMassDist_apply])
      (fun _ ↦ by simp [piOptDepReward])
  dsimp [piOptDepKernel, piOptDepReward]
  simp (discharger := decide) only [sum_twoPointDist_mul]
  rw [hv3 0, hv4 0, hv3 1, hv4 1, hsum0]; ring

/-- Closed-form history-dependent value starting from state `1` (`b`) at `γ = 1 / 4`. -/
theorem rmdpHistValue_piOptDep_state_b
    {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
        (stationaryHistAdversary (piOptDepKernel p)) 1 =
      (1 / 3) * (2 * π 0 (Fin.elim0, 1) 0 - 1) * (1 - 2 * p) := by
  rw [rmdpHistValue_piOptDep_state_b_of_lt_one hπ (by norm_num) (by norm_num) hp]; ring

/-- Closed-form history-dependent value starting from state `0` (`a`) for any `γ ∈ [0, 1)`. -/
theorem rmdpHistValue_piOptDep_state_a_of_lt_one
    {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) {γ p : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rmdpHistValue (stateActionReward piOptDepReward) γ π
        (stationaryHistAdversary (piOptDepKernel p)) 0 =
      ((γ / 2) * (1 - p) + γ ^ 2 * p * (1 - 2 * p) * (2 * piOptDepBranchProb π - 1)) /
        (1 - γ) := by
  have hP := isMDPTransitionKernel_piOptDepKernel hp
  rw [rmdpHistValue_unroll_stateActionReward piOptDepReward hγ₀ hγ₁ hπ hP 0, Fin.sum_univ_two]
  have hsum0 : π 0 (Fin.elim0, 0) 1 = 1 - π 0 (Fin.elim0, 0) 0 := by
    have h1 := hπ.sum_eq_one 0 (Fin.elim0, 0); rw [Fin.sum_univ_two] at h1; linarith
  have hv2 : ∀ a₀ : Fin 2, rmdpHistValue (stateActionReward piOptDepReward) γ
      (shiftHistPolicy π (0, a₀)) (stationaryHistAdversary (piOptDepKernel p)) 2 =
      (1 / 2) / (1 - γ) := fun a₀ ↦
    rmdpHistValue_absorbing_const piOptDepReward hγ₀ hγ₁ (isHistPolicy_shiftHistPolicy hπ (0, a₀))
      hP (s₀ := 2) (c := 1 / 2) (fun _ ↦ by simp [piOptDepKernel, pointMassDist_apply])
      (fun _ ↦ by simp [piOptDepReward])
  dsimp [piOptDepKernel, piOptDepReward]
  simp (discharger := decide) only [sum_twoPointDist_mul]
  rw [rmdpHistValue_piOptDep_state_b_of_lt_one (isHistPolicy_shiftHistPolicy hπ (0, 0)) hγ₀ hγ₁ hp,
    rmdpHistValue_piOptDep_state_b_of_lt_one (isHistPolicy_shiftHistPolicy hπ (0, 1)) hγ₀ hγ₁ hp,
    hv2 0, hv2 1]
  simp only [shiftHistPolicy_apply, piOptDepBranchProb, consHist_def, Fin.sum_univ_two, hsum0]
  ring

/-- Closed-form history-dependent value starting from state `0` (`a`) at `γ = 1 / 4`. -/
theorem rmdpHistValue_piOptDep_state_a
    {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
        (stationaryHistAdversary (piOptDepKernel p)) 0 =
      (1 / 6) * ((1 - p) + (1 / 2) * p * (1 - 2 * p) * (2 * piOptDepBranchProb π - 1)) := by
  rw [rmdpHistValue_piOptDep_state_a_of_lt_one hπ (by norm_num) (by norm_num) hp]; ring

/-- Exact `(1 - γ) * ∑ s, μ s * v^{π, P_p}_s` formula matching the return decomposition in
Appendix G (`moor_arxiv.tex` lines 1160–1162). -/
theorem one_sub_mul_expectedReturn_piOptDep (μ : Fin 5 → ℝ)
    {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) {γ p : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (1 - γ) * ∑ s : Fin 5, μ s * rmdpHistValue (stateActionReward piOptDepReward) γ π
        (stationaryHistAdversary (piOptDepKernel p)) s =
      μ 0 * ((γ / 2) * (1 - p) + γ ^ 2 * p * (1 - 2 * p) * (2 * piOptDepBranchProb π - 1)) +
        (μ 4 - μ 3 + (1 / 2) * μ 2) +
        μ 1 * γ * (2 * π 0 (Fin.elim0, 1) 0 - 1) * (1 - 2 * p) := by
  have hP := isMDPTransitionKernel_piOptDepKernel hp
  have hv2 := rmdpHistValue_absorbing_const piOptDepReward hγ₀ hγ₁ hπ hP (s₀ := 2) (c := 1 / 2)
    (fun _ ↦ by simp [piOptDepKernel, pointMassDist_apply]) (fun _ ↦ by simp [piOptDepReward])
  have hv3 := rmdpHistValue_absorbing_const piOptDepReward hγ₀ hγ₁ hπ hP (s₀ := 3) (c := -1)
    (fun _ ↦ by simp [piOptDepKernel, pointMassDist_apply]) (fun _ ↦ by simp [piOptDepReward])
  have hv4 := rmdpHistValue_absorbing_const piOptDepReward hγ₀ hγ₁ hπ hP (s₀ := 4) (c := 1)
    (fun _ ↦ by simp [piOptDepKernel, pointMassDist_apply]) (fun _ ↦ by simp [piOptDepReward])
  have hne : 1 - γ ≠ 0 := by linarith
  rw [Fin.sum_univ_five, rmdpHistValue_piOptDep_state_a_of_lt_one hπ hγ₀ hγ₁ hp,
    rmdpHistValue_piOptDep_state_b_of_lt_one hπ hγ₀ hγ₁ hp, hv2, hv3, hv4]
  field_simp; ring

private lemma bddBelow_piOptDep_b {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) :
    BddBelow ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
      (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet) := ⟨-1, by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; dsimp only; rw [rmdpHistValue_piOptDep_state_b hπ hp]
  have hb := hπ.mem_Icc 0 (Fin.elim0, 1) 0
  have h1 : |2 * π 0 (Fin.elim0, 1) 0 - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have h2 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hmul : |(1 / 3) * (2 * π 0 (Fin.elim0, 1) 0 - 1) * (1 - 2 * p)| ≤ 1 := by
    rw [abs_mul, abs_mul, show |(1 / 3 : ℝ)| = 1 / 3 by norm_num]
    nlinarith [abs_nonneg (2 * π 0 (Fin.elim0, 1) 0 - 1), abs_nonneg (1 - 2 * p)]
  linarith [(abs_le.mp hmul).1]⟩

/-- Proposition 7, Item 1 (history-dependent maximin value starting from `b`): equals `0`. -/
theorem piOptDep_hist_maximin_state_b :
    sSup ((fun π ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
        (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet)) ''
        histPolicySet (Fin 5) (Fin 2)) = 0 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    have hle0 := csInf_le (bddBelow_piOptDep_b hπ) ⟨piOptDepKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
    have hle1 := csInf_le (bddBelow_piOptDep_b hπ) ⟨piOptDepKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    dsimp only at hle0 hle1; rw [rmdpHistValue_piOptDep_state_b hπ (by norm_num)] at hle0 hle1
    linarith
  · have hpol := isHistPolicy_stationaryHistPolicy
      (isStationaryPolicy_piOptDepPolicy (α := 0) (β := 1 / 2) (by norm_num) (by norm_num))
    refine ⟨stationaryHistPolicy (piOptDepPolicy 0 (1 / 2)), hpol,
      csInf_image_eq_of_forall_ge ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [rmdpHistValue_piOptDep_state_b hpol hp]
      simp [stationaryHistPolicy_apply, piOptDepPolicy_apply]
    · refine ⟨piOptDepKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_piOptDep_state_b hpol (by norm_num)]
      simp [stationaryHistPolicy_apply, piOptDepPolicy_apply]

/-- Proposition 7, Item 1 (characterization of optimal history-dependent policies starting from
`b`): `π` is optimal iff `π 0 (Fin.elim0, 1) 0 = 1 / 2`. -/
theorem piOptDep_opt_hist_state_b_iff
    {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ} (hπ : IsHistPolicy π) :
    sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
        (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet) =
      sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) σ
        (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet)) ''
        histPolicySet (Fin 5) (Fin 2)) ↔
    π 0 (Fin.elim0, 1) 0 = 1 / 2 := by
  rw [piOptDep_hist_maximin_state_b]
  refine ⟨fun heq ↦ ?_, fun hhalf ↦ ?_⟩
  · have hle0 := csInf_le (bddBelow_piOptDep_b hπ) ⟨piOptDepKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
    have hle1 := csInf_le (bddBelow_piOptDep_b hπ) ⟨piOptDepKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    rw [heq] at hle0 hle1; dsimp only at hle0 hle1
    rw [rmdpHistValue_piOptDep_state_b hπ (by norm_num)] at hle0 hle1; linarith
  · refine csInf_image_eq_of_forall_ge ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩; rw [rmdpHistValue_piOptDep_state_b hπ hp, hhalf]; norm_num
    · refine ⟨piOptDepKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_piOptDep_state_b hπ (by norm_num), hhalf]; norm_num

/-- Proposition 7, Item 1 (characterization of stationary optimal policies starting from `b`):
a stationary policy `π` is optimal iff `π 1 0 = 1 / 2`. -/
theorem piOptDep_opt_stationary_state_b_iff {π : Fin 5 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π) :
    sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4)
        (stationaryHistPolicy π) (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet) =
      sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) σ
        (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet)) ''
        histPolicySet (Fin 5) (Fin 2)) ↔
    π 1 0 = 1 / 2 := by
  rw [piOptDep_opt_hist_state_b_iff (isHistPolicy_stationaryHistPolicy hπ),
    stationaryHistPolicy_apply]

/-- Proposition 7, Item 1 (stationary maximin value starting from `b`): equals `0`, attained at
`π 1 0 = 1 / 2`. -/
theorem piOptDep_stationary_maximin_state_b :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward piOptDepReward) (1 / 4) π P 1) ''
        piOptDepUncertaintySet)) '' stationaryPolicySet (Fin 5) (Fin 2)) = 0 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    have hrew : ((fun P ↦ rmdpNominalValue (stateActionReward piOptDepReward) (1 / 4) π P 1) ''
        piOptDepUncertaintySet) = ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward)
        (1 / 4) (stationaryHistPolicy π) (stationaryHistAdversary P) 1) ''
        piOptDepUncertaintySet) := by ext y; simp [rmdpHistValue_stationary]
    rw [hrew]
    have hπH := isHistPolicy_stationaryHistPolicy hπ
    have hle0 := csInf_le (bddBelow_piOptDep_b hπH) ⟨piOptDepKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
    have hle1 := csInf_le (bddBelow_piOptDep_b hπH) ⟨piOptDepKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
    dsimp only at hle0 hle1; rw [rmdpHistValue_piOptDep_state_b hπH (by norm_num)] at hle0 hle1
    linarith
  · have hpol := isStationaryPolicy_piOptDepPolicy (α := 0) (β := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨piOptDepPolicy 0 (1 / 2), hpol, ?_⟩
    have hrew : ((fun P ↦ rmdpNominalValue (stateActionReward piOptDepReward) (1 / 4)
        (piOptDepPolicy 0 (1 / 2)) P 1) '' piOptDepUncertaintySet) =
        ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4)
          (stationaryHistPolicy (piOptDepPolicy 0 (1 / 2))) (stationaryHistAdversary P) 1) ''
          piOptDepUncertaintySet) := by ext y; simp [rmdpHistValue_stationary]
    rw [hrew, (piOptDep_opt_stationary_state_b_iff hpol).mpr (by simp [piOptDepPolicy_apply]),
      piOptDep_hist_maximin_state_b]

private noncomputable def piOptDepQuad (β p : ℝ) : ℝ :=
  (1 / 6) * (1 + p * (β - 3 / 2) + p ^ 2 * (1 - 2 * β))

private lemma piOptDepQuad_eq (β p : ℝ) :
    (1 / 6) * ((1 - p) + (1 / 2) * p * (1 - 2 * p) * (2 * β - 1)) = piOptDepQuad β p := by
  dsimp [piOptDepQuad]; ring

private lemma piOptDepQuad_one_sub_ge {β p : ℝ} (hβ₁ : 1 / 6 ≤ β)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : (1 / 6) * (1 / 2 - β) ≤ piOptDepQuad β p := by
  have hid : piOptDepQuad β p - (1 / 6) * (1 / 2 - β) =
      (1 / 6) * (1 - p) * (1 / 2 + β - p * (1 - 2 * β)) := by dsimp [piOptDepQuad]; ring
  have hfac : 0 ≤ 1 / 2 + β - p * (1 - 2 * β) := by
    by_cases hhalf : 1 / 2 ≤ β
    · nlinarith [hp.1, hhalf]
    · nlinarith [hp.2, hβ₁, le_of_not_ge hhalf]
  nlinarith [hp.2]

private lemma piOptDepQuad_at_one (β : ℝ) : piOptDepQuad β 1 = (1 / 6) * (1 / 2 - β) := by
  dsimp [piOptDepQuad]; ring

private lemma piOptDepQuad_zero_ge (p : ℝ) : 7 / 96 ≤ piOptDepQuad 0 p := by
  have hid : piOptDepQuad 0 p - 7 / 96 = (1 / 6) * (p - 3 / 4) ^ 2 := by dsimp [piOptDepQuad]; ring
  nlinarith [sq_nonneg (p - 3 / 4)]

private lemma piOptDepQuad_zero_at_three_fourths : piOptDepQuad 0 (3 / 4) = 7 / 96 := by
  dsimp [piOptDepQuad]; ring

/- Note: in `moor_arxiv.tex` line 1190 the intermediate display writes `(3/2 - β) / (2 * (2β - 1))`,
   which has a negated denominator; lines 1191 (`p* > 0`) and 1197 use the true minimizer
   `p*(β) = (3/2 - β) / (2 * (1 - 2β))`. -/
private lemma piOptDepQuad_pStar_mem {β : ℝ} (hβ₁ : β ≤ 1 / 6) :
    (3 / 2 - β) / (2 * (1 - 2 * β)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < 2 * (1 - 2 * β) := by linarith
  exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

private lemma piOptDepQuad_sub_pStar {β p : ℝ} (hβ : β < 1 / 2) :
    piOptDepQuad β p - (1 / 6) * (1 - (3 / 2 - β) ^ 2 / (4 * (1 - 2 * β))) =
      (1 / 6) * (1 - 2 * β) * (p - (3 / 2 - β) / (2 * (1 - 2 * β))) ^ 2 := by
  have hne : 1 - 2 * β ≠ 0 := by linarith
  have hne' : 1 - β * 2 ≠ 0 := by linarith
  dsimp [piOptDepQuad]
  calc
    1 / 6 * (1 + p * (β - 3 / 2) + p ^ 2 * (1 - 2 * β)) -
        1 / 6 * (1 - (3 / 2 - β) ^ 2 / (4 * (1 - 2 * β)))
      = (1 / 6) * (p * (β - 3 / 2) + p ^ 2 * (1 - 2 * β) +
          (3 / 2 - β) ^ 2 / (4 * (1 - 2 * β))) := by ring
    _ = (1 / 6) * (1 - 2 * β) * (p - (3 / 2 - β) / (2 * (1 - 2 * β))) ^ 2 := by
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hne)
        have h1 : (1 - 2 * β) * ((3 / 2 - β) ^ 2 / (4 * (1 - 2 * β))) = (3 / 2 - β) ^ 2 / 4 := by
          field_simp [hne, hne']
        have h2 : (1 - 2 * β) * (p - (3 / 2 - β) / (2 * (1 - 2 * β))) =
            (1 - 2 * β) * p - (3 / 2 - β) / 2 := by
          rw [mul_sub]; congr 1; field_simp [hne, hne']
        calc
          6 * (1 - 2 * β) * (1 / 6 * (p * (β - 3 / 2) + p ^ 2 * (1 - 2 * β) +
              (3 / 2 - β) ^ 2 / (4 * (1 - 2 * β))))
            = (1 - 2 * β) * (p * (β - 3 / 2) + p ^ 2 * (1 - 2 * β)) +
                (1 - 2 * β) * ((3 / 2 - β) ^ 2 / (4 * (1 - 2 * β))) := by ring
          _ = (1 - 2 * β) * (p * (β - 3 / 2) + p ^ 2 * (1 - 2 * β)) + (3 / 2 - β) ^ 2 / 4 := by
              rw [h1]
          _ = ((1 - 2 * β) * p - (3 / 2 - β) / 2) ^ 2 := by ring
          _ = ((1 - 2 * β) * (p - (3 / 2 - β) / (2 * (1 - 2 * β)))) ^ 2 := by rw [← h2]
          _ = 6 * (1 - 2 * β) * (1 / 6 * (1 - 2 * β) *
                (p - (3 / 2 - β) / (2 * (1 - 2 * β))) ^ 2) := by ring

private lemma piOptDepQuad_at_pStar {β : ℝ} (hβ : β < 1 / 2) :
    piOptDepQuad β ((3 / 2 - β) / (2 * (1 - 2 * β))) =
      7 / 96 - (1 / 6) * (2 * β * (2 * β + 3)) / (16 * (1 - 2 * β)) := by
  have hsub := piOptDepQuad_sub_pStar (p := (3 / 2 - β) / (2 * (1 - 2 * β))) hβ
  rw [sub_self, zero_pow (by norm_num), mul_zero, sub_eq_zero] at hsub
  rw [hsub]
  have hne : 1 - 2 * β ≠ 0 := by linarith
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (96 : ℝ) ≠ 0) hne)
  have h1 : (1 - 2 * β) * ((3 / 2 - β) ^ 2 / (4 * (1 - 2 * β))) = (3 / 2 - β) ^ 2 / 4 := by
    field_simp [hne]
  have h2 : (1 - 2 * β) * (1 / 6 * (2 * β * (2 * β + 3)) / (16 * (1 - 2 * β))) =
      2 * β * (2 * β + 3) / 96 := by
    field_simp [hne]; ring
  calc
    96 * (1 - 2 * β) * (1 / 6 * (1 - (3 / 2 - β) ^ 2 / (4 * (1 - 2 * β))))
      = 16 * ((1 - 2 * β) - (1 - 2 * β) * ((3 / 2 - β) ^ 2 / (4 * (1 - 2 * β)))) := by ring
    _ = 16 * ((1 - 2 * β) - (3 / 2 - β) ^ 2 / 4) := by rw [h1]
    _ = 7 * (1 - 2 * β) - 2 * β * (2 * β + 3) := by ring
    _ = 96 * ((1 - 2 * β) * (7 / 96) - 2 * β * (2 * β + 3) / 96) := by ring
    _ = 96 * (1 - 2 * β) * (7 / 96 - 1 / 6 * (2 * β * (2 * β + 3)) / (16 * (1 - 2 * β))) := by
        rw [← h2]; ring

private lemma exists_piOptDepQuad_le {β : ℝ} (hβ₀ : 0 ≤ β) :
    (∃ p ∈ Set.Icc (0 : ℝ) 1, piOptDepQuad β p ≤ 7 / 96) ∧
    (0 < β → ∃ p ∈ Set.Icc (0 : ℝ) 1, piOptDepQuad β p < 7 / 96) := by
  have hstrict : 0 < β → ∃ p ∈ Set.Icc (0 : ℝ) 1, piOptDepQuad β p < 7 / 96 := by
    intro hβpos
    by_cases h16 : 1 / 6 ≤ β
    · refine ⟨1, by norm_num, ?_⟩; rw [piOptDepQuad_at_one]; linarith
    · have hlt : β ≤ 1 / 6 := le_of_not_ge h16
      refine ⟨(3 / 2 - β) / (2 * (1 - 2 * β)), piOptDepQuad_pStar_mem hlt, ?_⟩
      rw [piOptDepQuad_at_pStar (by linarith)]
      have hpos : 0 < (1 / 6) * (2 * β * (2 * β + 3)) / (16 * (1 - 2 * β)) := by
        have : 0 < 1 - 2 * β := by linarith
        positivity
      linarith
  refine ⟨?_, hstrict⟩
  by_cases hpos : 0 < β
  · obtain ⟨p, hp, hlt⟩ := hstrict hpos; exact ⟨p, hp, hlt.le⟩
  · have h0 : β = 0 := by linarith
    subst h0; exact ⟨3 / 4, by norm_num, piOptDepQuad_zero_at_three_fourths.le⟩

private lemma bddBelow_piOptDep_a {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ}
    (hπ : IsHistPolicy π) :
    BddBelow ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
      (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet) := ⟨-1, by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; dsimp only; rw [rmdpHistValue_piOptDep_state_a hπ hp]
  have hb := piOptDepBranchProb_mem_Icc hπ
  have h1 : |2 * piOptDepBranchProb π - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have h2 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hp_abs : |p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h12 : |p| * |1 - 2 * p| ≤ 1 := by nlinarith [abs_nonneg p, abs_nonneg (1 - 2 * p)]
  have h123 : |p| * |1 - 2 * p| * |2 * piOptDepBranchProb π - 1| ≤ 1 := by
    nlinarith [mul_nonneg (abs_nonneg p) (abs_nonneg (1 - 2 * p)),
      abs_nonneg (2 * piOptDepBranchProb π - 1)]
  have hterm : |(1 / 2) * p * (1 - 2 * p) * (2 * piOptDepBranchProb π - 1)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
  linarith [hp.2, (abs_le.mp hterm).1]⟩

/-- Worst-case value at state `0` (`a`) for any stationary policy with `1 / 6 ≤ π 1 0` equals
`(1 / 6) * (1 / 2 - π 1 0)`, attained at `p = 1`. -/
theorem sInf_piOptDep_state_a_of_one_sixth_le {π : Fin 5 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π)
    (hβ : 1 / 6 ≤ π 1 0) :
    sInf ((fun P ↦ rmdpNominalValue (stateActionReward piOptDepReward) (1 / 4) π P 0) ''
        piOptDepUncertaintySet) = (1 / 6) * (1 / 2 - π 1 0) := by
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [← rmdpHistValue_stationary, rmdpHistValue_piOptDep_state_a
      (isHistPolicy_stationaryHistPolicy hπ) hp, piOptDepBranchProb_stationary hπ, piOptDepQuad_eq]
    exact piOptDepQuad_one_sub_ge hβ hp
  · refine ⟨piOptDepKernel 1, ⟨1, by norm_num, rfl⟩, ?_⟩
    rw [← rmdpHistValue_stationary, rmdpHistValue_piOptDep_state_a
      (isHistPolicy_stationaryHistPolicy hπ) (by norm_num), piOptDepBranchProb_stationary hπ,
      piOptDepQuad_eq, piOptDepQuad_at_one]

/-- Worst-case value at state `0` (`a`) for any stationary policy with `π 1 0 ≤ 1 / 6` equals
`(1 / 6) * (1 - (3 / 2 - π 1 0) ^ 2 / (4 * (1 - 2 * π 1 0)))`, attained at
`p* = (3 / 2 - π 1 0) / (2 * (1 - 2 * π 1 0))`. -/
theorem sInf_piOptDep_state_a_of_le_one_sixth {π : Fin 5 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π)
    (hβ : π 1 0 ≤ 1 / 6) :
    sInf ((fun P ↦ rmdpNominalValue (stateActionReward piOptDepReward) (1 / 4) π P 0) ''
        piOptDepUncertaintySet) =
      (1 / 6) * (1 - (3 / 2 - π 1 0) ^ 2 / (4 * (1 - 2 * π 1 0))) := by
  have hlt : π 1 0 < 1 / 2 := by linarith
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [← rmdpHistValue_stationary, rmdpHistValue_piOptDep_state_a
      (isHistPolicy_stationaryHistPolicy hπ) hp, piOptDepBranchProb_stationary hπ, piOptDepQuad_eq]
    have hsq := piOptDepQuad_sub_pStar (p := p) hlt
    have hpos : 0 ≤ (1 / 6) * (1 - 2 * π 1 0) *
        (p - (3 / 2 - π 1 0) / (2 * (1 - 2 * π 1 0))) ^ 2 := by
      have : 0 ≤ 1 - 2 * π 1 0 := by linarith
      positivity
    linarith
  · refine ⟨piOptDepKernel ((3 / 2 - π 1 0) / (2 * (1 - 2 * π 1 0))),
      ⟨_, piOptDepQuad_pStar_mem hβ, rfl⟩, ?_⟩
    rw [← rmdpHistValue_stationary, rmdpHistValue_piOptDep_state_a
      (isHistPolicy_stationaryHistPolicy hπ) (piOptDepQuad_pStar_mem hβ),
      piOptDepBranchProb_stationary hπ, piOptDepQuad_eq]
    have hsq := piOptDepQuad_sub_pStar (p := (3 / 2 - π 1 0) / (2 * (1 - 2 * π 1 0))) hlt
    rw [sub_self, zero_pow (by norm_num), mul_zero] at hsq; linarith

/-- Proposition 7, Item 2 (history-dependent maximin value starting from `a` at `γ = 1 / 4`):
equals `7 / 96`. -/
theorem piOptDep_hist_maximin_state_a :
    sSup ((fun π ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
        (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet)) ''
        histPolicySet (Fin 5) (Fin 2)) = 7 / 96 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    obtain ⟨p, hp, _⟩ := (exists_piOptDepQuad_le (piOptDepBranchProb_mem_Icc hπ).1).1
    have hinf := csInf_le (bddBelow_piOptDep_a hπ) ⟨piOptDepKernel p, ⟨p, hp, rfl⟩, rfl⟩
    dsimp only at hinf; rw [rmdpHistValue_piOptDep_state_a hπ hp, piOptDepQuad_eq] at hinf
    linarith
  · have hpol := isStationaryPolicy_piOptDepPolicy (α := 0) (β := 0) (by norm_num) (by norm_num)
    have hpolH := isHistPolicy_stationaryHistPolicy hpol
    refine ⟨stationaryHistPolicy (piOptDepPolicy 0 0), hpolH, csInf_image_eq_of_forall_ge ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [rmdpHistValue_piOptDep_state_a hpolH hp, piOptDepBranchProb_stationary hpol,
        piOptDepQuad_eq]
      simp only [piOptDepPolicy_apply, one_ne_zero, ↓reduceIte]; exact piOptDepQuad_zero_ge p
    · refine ⟨piOptDepKernel (3 / 4), ⟨3 / 4, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_piOptDep_state_a hpolH (by norm_num), piOptDepBranchProb_stationary hpol,
        piOptDepQuad_eq]
      simp only [piOptDepPolicy_apply, one_ne_zero, ↓reduceIte]
      exact piOptDepQuad_zero_at_three_fourths

/-- Proposition 7, Item 2 (characterization of optimal history-dependent policies starting from
`a` at `γ = 1 / 4`): `π` is optimal iff `piOptDepBranchProb π = 0`. -/
theorem piOptDep_opt_hist_state_a_iff
    {π : ∀ t : ℕ, (Fin t → Fin 5 × Fin 2) × Fin 5 → Fin 2 → ℝ} (hπ : IsHistPolicy π) :
    sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) π
        (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet) =
      sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) σ
        (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet)) ''
        histPolicySet (Fin 5) (Fin 2)) ↔
    piOptDepBranchProb π = 0 := by
  rw [piOptDep_hist_maximin_state_a]
  refine ⟨fun heq ↦ ?_, fun hb0 ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < piOptDepBranchProb π :=
      lt_of_le_of_ne (piOptDepBranchProb_mem_Icc hπ).1 (Ne.symm hne)
    obtain ⟨p, hp, _⟩ := (exists_piOptDepQuad_le (piOptDepBranchProb_mem_Icc hπ).1).2 hpos
    have hinf := csInf_le (bddBelow_piOptDep_a hπ) ⟨piOptDepKernel p, ⟨p, hp, rfl⟩, rfl⟩
    dsimp only at hinf; rw [rmdpHistValue_piOptDep_state_a hπ hp, piOptDepQuad_eq] at hinf
    linarith
  · refine csInf_image_eq_of_forall_ge ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [rmdpHistValue_piOptDep_state_a hπ hp, hb0, piOptDepQuad_eq]; exact piOptDepQuad_zero_ge p
    · refine ⟨piOptDepKernel (3 / 4), ⟨3 / 4, by norm_num, rfl⟩, ?_⟩
      rw [rmdpHistValue_piOptDep_state_a hπ (by norm_num), hb0, piOptDepQuad_eq]
      exact piOptDepQuad_zero_at_three_fourths

/-- Proposition 7, Item 2 (characterization of stationary optimal policies starting from `a` at
`γ = 1 / 4`): a stationary policy `π` is optimal iff `π 1 0 = 0`. -/
theorem piOptDep_opt_stationary_state_a_iff {π : Fin 5 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π) :
    sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4)
        (stationaryHistPolicy π) (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet) =
      sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) σ
        (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet)) ''
        histPolicySet (Fin 5) (Fin 2)) ↔
    π 1 0 = 0 := by
  rw [piOptDep_opt_hist_state_a_iff (isHistPolicy_stationaryHistPolicy hπ),
    piOptDepBranchProb_stationary hπ]

/-- Proposition 7, Item 2 (stationary maximin value starting from `a` at `γ = 1 / 4`): equals
`7 / 96`, attained at `π 1 0 = 0` (`piOptDepPolicy 0 0`). -/
theorem piOptDep_stationary_maximin_state_a :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward piOptDepReward) (1 / 4) π P 0) ''
        piOptDepUncertaintySet)) '' stationaryPolicySet (Fin 5) (Fin 2)) = 7 / 96 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    have hrew : ((fun P ↦ rmdpNominalValue (stateActionReward piOptDepReward) (1 / 4) π P 0) ''
        piOptDepUncertaintySet) = ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward)
        (1 / 4) (stationaryHistPolicy π) (stationaryHistAdversary P) 0) ''
        piOptDepUncertaintySet) := by ext y; simp [rmdpHistValue_stationary]
    rw [hrew]
    have hπH := isHistPolicy_stationaryHistPolicy hπ
    obtain ⟨p, hp, _⟩ := (exists_piOptDepQuad_le (hπ.nonneg 1 0)).1
    have hinf := csInf_le (bddBelow_piOptDep_a hπH) ⟨piOptDepKernel p, ⟨p, hp, rfl⟩, rfl⟩
    dsimp only at hinf
    rw [rmdpHistValue_piOptDep_state_a hπH hp, piOptDepBranchProb_stationary hπ,
      piOptDepQuad_eq] at hinf
    linarith
  · have hpol := isStationaryPolicy_piOptDepPolicy (α := 0) (β := 0) (by norm_num) (by norm_num)
    refine ⟨piOptDepPolicy 0 0, hpol, ?_⟩
    rw [sInf_piOptDep_state_a_of_le_one_sixth hpol (by simp)]
    simp only [piOptDepPolicy_apply, one_ne_zero, ↓reduceIte]; norm_num

/-- Proposition 7, Item 3: no stationary policy is optimal both starting from `a` (`0`) and
starting from `b` (`1`). -/
theorem piOptDep_no_stationary_optimal_both {π : Fin 5 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π) :
    ¬ (sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4)
          (stationaryHistPolicy π) (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet) =
        sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) σ
          (stationaryHistAdversary P) 0) '' piOptDepUncertaintySet)) ''
          histPolicySet (Fin 5) (Fin 2)) ∧
       sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4)
          (stationaryHistPolicy π) (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet) =
        sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward piOptDepReward) (1 / 4) σ
          (stationaryHistAdversary P) 1) '' piOptDepUncertaintySet)) ''
          histPolicySet (Fin 5) (Fin 2))) := by
  rintro ⟨ha, hb⟩
  have h0 := (piOptDep_opt_stationary_state_a_iff hπ).mp ha
  have hhalf := (piOptDep_opt_stationary_state_b_iff hπ).mp hb
  linarith

/-- Synthesis of Proposition 7 (`prop:piopt depends on mu`) and Figure 7
(`fig:piopt depends on mu`): there exists a compact convex non-`s`-rectangular five-state
RMDP failing weak `s`-SSP such that stationary optimal policies exist when starting in `b` (`1`,
namely `π 1 0 = 1 / 2`) and when starting in `a` (`0`, namely `π 1 0 = 0`), yet no stationary
policy is optimal for both initial states. -/
theorem exists_fiveState_rmdp_stationary_opt_policy_depends_on_initial_state :
    ∃ (Ps : Set (Fin 5 → Fin 2 → Fin 5 → ℝ)) (r₀ : Fin 5 → Fin 2 → ℝ),
      Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧ IsMDPKernelSet Ps ∧
      ¬ IsSRectangular Ps ∧ ¬ HasWeakSSSP Ps ∧
      (∃ π ∈ stationaryPolicySet (Fin 5) (Fin 2),
        sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4) (stationaryHistPolicy π)
          (stationaryHistAdversary P) 1) '' Ps) =
        sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4) σ
          (stationaryHistAdversary P) 1) '' Ps)) '' histPolicySet (Fin 5) (Fin 2))) ∧
      (∃ π ∈ stationaryPolicySet (Fin 5) (Fin 2),
        sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4) (stationaryHistPolicy π)
          (stationaryHistAdversary P) 0) '' Ps) =
        sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4) σ
          (stationaryHistAdversary P) 0) '' Ps)) '' histPolicySet (Fin 5) (Fin 2))) ∧
      (∀ π ∈ stationaryPolicySet (Fin 5) (Fin 2),
        ¬ (sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4)
              (stationaryHistPolicy π) (stationaryHistAdversary P) 0) '' Ps) =
            sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4) σ
              (stationaryHistAdversary P) 0) '' Ps)) '' histPolicySet (Fin 5) (Fin 2)) ∧
           sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4)
              (stationaryHistPolicy π) (stationaryHistAdversary P) 1) '' Ps) =
            sSup ((fun σ ↦ sInf ((fun P ↦ rmdpHistValue (stateActionReward r₀) (1 / 4) σ
              (stationaryHistAdversary P) 1) '' Ps)) '' histPolicySet (Fin 5) (Fin 2)))) := by
  refine ⟨piOptDepUncertaintySet, piOptDepReward, nonempty_piOptDepUncertaintySet,
    isCompact_piOptDepUncertaintySet, convex_piOptDepUncertaintySet,
    isMDPKernelSet_piOptDepUncertaintySet, not_isSRectangular_piOptDepUncertaintySet,
    not_hasWeakSSSP_piOptDepUncertaintySet, ?_, ?_, ?_⟩
  · have hpol := isStationaryPolicy_piOptDepPolicy (α := 0) (β := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨piOptDepPolicy 0 (1 / 2), hpol, (piOptDep_opt_stationary_state_b_iff hpol).mpr
      (by simp [piOptDepPolicy_apply])⟩
  · have hpol := isStationaryPolicy_piOptDepPolicy (α := 0) (β := 0) (by norm_num) (by norm_num)
    exact ⟨piOptDepPolicy 0 0, hpol, (piOptDep_opt_stationary_state_a_iff hpol).mpr
      (by simp [piOptDepPolicy_apply])⟩
  · intro π hπ; exact piOptDep_no_stationary_optimal_both hπ

end FiveStateInitialStateDependence

end Papers.arxiv_2411_08435
