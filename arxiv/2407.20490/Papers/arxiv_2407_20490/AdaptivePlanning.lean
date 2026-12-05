module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Papers.arxiv_2407_20490.BetaBernoulliConjugacy
public import Papers.arxiv_2407_20490.DigitalTwinPGM
public import Papers.arxiv_2407_20490.ParametricMDP
public import Papers.arxiv_2407_20490.RiskMeasures

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Risk-Aware Adaptive Planning, Parametric Wing-Damage MDPs, and Digital State Estimation

Formalization of Section 4 (`\label{sec:results}` and `\label{sec:inverse}`) of *Adaptive planning
for risk-aware predictive digital twins* by Marco Tezzele, Steven Carr, Ufuk Topcu, and Karen E.
Willcox (`arXiv:2407.20490`). Connects finite-horizon trajectory laws (`DigitalTwinPGM`),
upper-bidiagonal wing-damage transitions (`ParametricMDP`), Beta–Bernoulli conjugate updates and
mode calibration (`BetaBernoulliConjugacy`), Beta $\mathrm{VaR}$/$\mathrm{CVaR}$ inequalities
(`RiskMeasures`), and discounted Bellman optimal policies and primal–dual linear programming
(`PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming`).

## Main declarations
- `Papers.arxiv_2407_20490.parametricWingMDP`, `Papers.arxiv_2407_20490.parametricWingMDP_apply`,
  `Papers.arxiv_2407_20490.parametricWingMDP_toReal`, `Papers.arxiv_2407_20490.reachAvoidEvent`,
  `Papers.arxiv_2407_20490.wingFailureEvent`,
  `Papers.arxiv_2407_20490.wingFailureAtStep_eq_last_of_traj_pos`,
  `Papers.arxiv_2407_20490.wingFailureProb_eq_zero_of_horizon_lt`,
  `Papers.arxiv_2407_20490.wingFailureProb_eq_zero_of_zeroDamagePolicy`,
  `Papers.arxiv_2407_20490.pow_le_wingFailureProb_of_le_horizon`,
  `Papers.arxiv_2407_20490.reachAvoidProb_lt_one_of_pos_damage`
- `Papers.arxiv_2407_20490.cvarDamageEst`, `Papers.arxiv_2407_20490.varDamageEst`,
  `Papers.arxiv_2407_20490.mapDamageEst`, `Papers.arxiv_2407_20490.cvarDamageEst_mem_Ioo`,
  `Papers.arxiv_2407_20490.varDamageEst_mem_Ioo`, `Papers.arxiv_2407_20490.mapDamageEst_mem_Ioo`,
  `Papers.arxiv_2407_20490.cvarDamageEst_seqUpdate_mem_Ioo`,
  `Papers.arxiv_2407_20490.mapDamageEst_seqUpdate_mem_Ioo`,
  `Papers.arxiv_2407_20490.exists_optPolicy_cvarParametricWingMDP`,
  `Papers.arxiv_2407_20490.bellman_strong_lp_duality_cvarParametricWingMDP`,
  `Papers.arxiv_2407_20490.antitone_optValue_parametricWingMDP`,
  `Papers.arxiv_2407_20490.optValue_parametricWingMDP_antitone_param`,
  `Papers.arxiv_2407_20490.optValue_cvarDamageEst_le_varDamageEst`,
  `Papers.arxiv_2407_20490.optValue_cvarDamageEst_le_mapDamageEst`
- `Papers.arxiv_2407_20490.wingParamBox`, `Papers.arxiv_2407_20490.healthGridPoint`,
  `Papers.arxiv_2407_20490.discreteHealthSpace`,
  `Papers.arxiv_2407_20490.injective_healthGridPoint`,
  `Papers.arxiv_2407_20490.card_discreteHealthSpace`,
  `Papers.arxiv_2407_20490.discreteHealthSpace_nonempty`,
  `Papers.arxiv_2407_20490.discreteHealthSpace_subset_wingParamBox`,
  `Papers.arxiv_2407_20490.isCompact_wingParamBox`, `Papers.arxiv_2407_20490.convex_wingParamBox`,
  `Papers.arxiv_2407_20490.nonempty_wingParamBox`, `Papers.arxiv_2407_20490.inverseObjective`,
  `Papers.arxiv_2407_20490.exists_isMinOn_inverseObjective`,
  `Papers.arxiv_2407_20490.convexOn_inverseObjective_of_affine`,
  `Papers.arxiv_2407_20490.unique_isMinOn_inverseObjective_of_injective_affine`,
  `Papers.arxiv_2407_20490.exists_nearest_discreteHealthSpace`
- `Papers.arxiv_2407_20490.uavDelivery_joint_nonvacuity`

## Source correspondence
Source: `main_with_bib.tex`:
- Section 4.1 (`\label{sec:results}`, lines 399–445): `parametricWingMDP`, `reachAvoidEvent`,
  `wingFailureEvent`, `wingFailureAtStep_eq_last_of_traj_pos`,
  `wingFailureProb_eq_zero_of_horizon_lt`, `wingFailureProb_eq_zero_of_zeroDamagePolicy`,
  `pow_le_wingFailureProb_of_le_horizon`, `reachAvoidProb_lt_one_of_pos_damage`.
- Section 3.2 & Section 4.1 (lines 426–445): `cvarDamageEst`, `varDamageEst`, `mapDamageEst`,
  `cvarDamageEst_seqUpdate_mem_Ioo`, `mapDamageEst_seqUpdate_mem_Ioo`,
  `exists_optPolicy_cvarParametricWingMDP`, `bellman_strong_lp_duality_cvarParametricWingMDP`,
  `antitone_optValue_parametricWingMDP`, `optValue_parametricWingMDP_antitone_param`,
  `optValue_cvarDamageEst_le_varDamageEst`, `optValue_cvarDamageEst_le_mapDamageEst`.
- Section 4.2 (`\label{sec:inverse}`, Eqs. (14)–(16), lines 455–479): `wingParamBox`,
  `healthGridPoint`, `discreteHealthSpace`, `injective_healthGridPoint`,
  `card_discreteHealthSpace`, `discreteHealthSpace_nonempty`,
  `discreteHealthSpace_subset_wingParamBox`, `isCompact_wingParamBox`, `convex_wingParamBox`,
  `nonempty_wingParamBox`, `inverseObjective`, `exists_isMinOn_inverseObjective`,
  `convexOn_inverseObjective_of_affine`, `unique_isMinOn_inverseObjective_of_injective_affine`,
  `exists_nearest_discreteHealthSpace`.
- Sections 4.1–4.4 (lines 399–550, priors $\mathcal{B}e(2, 66)$, $\mathcal{B}e(2, 20)$,
  $\alpha = 0.25$, action costs $25$ and $10$): `uavDelivery_joint_nonvacuity`.
-/

@[expose] public section
open scoped BigOperators ENNReal Matrix
open Set ProbabilityTheory
namespace Papers.arxiv_2407_20490

/-! ### 1. Parametric Wing-Damage Product MDP and Almost-Sure Reach-Avoid Safety Dichotomy -/

section ParametricWingMDP

variable {X A : Type*}

/-- Product transition kernel of operational dynamics `P_op : X → A → PMF X` and state-invariant
upper-bidiagonal wing-damage dynamics on `X × Fin N` parameterized by action damage probabilities
`q : A → ℝ` in `[0, 1]`. -/
noncomputable def parametricWingMDP {N : ℕ} (P_op : X → A → PMF X) (q : A → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) (s : X × Fin N) (a : A) : PMF (X × Fin N) :=
  (P_op s.1 a).bind fun x' ↦ (upperBidiagonalPMF N (hq0 a) (hq1 a) s.2).map fun d' ↦ (x', d')
/-- Definitional unfolding of `Papers.arxiv_2407_20490.parametricWingMDP`. -/
theorem parametricWingMDP_def {N : ℕ} (P_op : X → A → PMF X) (q : A → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) (s : X × Fin N) (a : A) :
    parametricWingMDP P_op q hq0 hq1 s a =
      (P_op s.1 a).bind fun x' ↦
        (upperBidiagonalPMF N (hq0 a) (hq1 a) s.2).map fun d' ↦ (x', d') := rfl
@[simp, grind =]
theorem parametricWingMDP_apply {N : ℕ} (P_op : X → A → PMF X) (q : A → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) (s : X × Fin N) (a : A) (s' : X × Fin N) :
    parametricWingMDP P_op q hq0 hq1 s a s' =
      P_op s.1 a s'.1 * upperBidiagonalPMF N (hq0 a) (hq1 a) s.2 s'.2 := by
  classical
  rw [parametricWingMDP_def, PMF.bind_apply]
  have hmap : ∀ x' : X,
      ((upperBidiagonalPMF N (hq0 a) (hq1 a) s.2).map (fun d' ↦ (x', d'))) s' =
        if x' = s'.1 then upperBidiagonalPMF N (hq0 a) (hq1 a) s.2 s'.2 else 0 := fun x' ↦ by
    rw [PMF.map_apply]
    by_cases hx : x' = s'.1
    · subst hx; rw [ite_eq_left rfl, tsum_eq_single s'.2]
      · simp
      · exact fun d' hd' ↦ ite_eq_right fun h ↦ hd' (congrArg Prod.snd h).symm
    · rw [ite_eq_right hx]
      exact tsum_eq_zero_iff.mpr fun d' ↦ ite_eq_right fun h ↦ hx (congrArg Prod.fst h).symm
  simp_rw [hmap]; rw [tsum_eq_single s'.1]; · simp
  · exact fun x' hx' ↦ by simp [hx']
/-- Real-valued transition probability of `parametricWingMDP` as the product of the operational
probability and the upper-bidiagonal matrix entry. -/
theorem parametricWingMDP_toReal {N : ℕ} (P_op : X → A → PMF X) (q : A → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) (x x' : X) (d d' : Fin N) (a : A) :
    (parametricWingMDP P_op q hq0 hq1 (x, d) a (x', d')).toReal =
      (P_op x a x').toReal * upperBidiagonalTransition N (q a) d d' := by
  rw [parametricWingMDP_apply, ENNReal.toReal_mul, upperBidiagonalPMF_toReal]

/-- Finite-horizon reach-avoid event `¬C U G`: the trajectory reaches `G` at some step `t ≤ T`
while avoiding `C` at every step `k ≤ t`. -/
def reachAvoidEvent {S A : Type*} {T : ℕ} (G C : Set S) :
    Set ((Fin (T + 1) → S) × (Fin T → A)) :=
  {τ | ∃ t : Fin (T + 1), τ.1 t ∈ G ∧ ∀ k : Fin (T + 1), k ≤ t → τ.1 k ∉ C}
/-- Definitional unfolding of `Papers.arxiv_2407_20490.reachAvoidEvent`. -/
theorem reachAvoidEvent_def {S A : Type*} {T : ℕ} (G C : Set S) :
    reachAvoidEvent (A := A) (T := T) G C =
      {τ | ∃ t : Fin (T + 1), τ.1 t ∈ G ∧ ∀ k : Fin (T + 1), k ≤ t → τ.1 k ∉ C} := rfl
@[simp, grind =]
theorem mem_reachAvoidEvent_iff {S A : Type*} {T : ℕ} {G C : Set S}
    {τ : (Fin (T + 1) → S) × (Fin T → A)} :
    τ ∈ reachAvoidEvent G C ↔
      ∃ t : Fin (T + 1), τ.1 t ∈ G ∧ ∀ k : Fin (T + 1), k ≤ t → τ.1 k ∉ C := Iff.rfl

/-- Catastrophic wing-failure event at the terminal horizon step `T`: the wing health index at step
`Fin.last T` equals the terminal absorbing state `⟨N - 1, hN⟩`. -/
def wingFailureEvent (X A : Type*) (N : ℕ) (hN : N - 1 < N) (T : ℕ) :
    Set ((Fin (T + 1) → X × Fin N) × (Fin T → A)) :=
  {τ | (τ.1 (Fin.last T)).2 = ⟨N - 1, hN⟩}
/-- Definitional unfolding of `Papers.arxiv_2407_20490.wingFailureEvent`. -/
theorem wingFailureEvent_def (X A : Type*) (N : ℕ) (hN : N - 1 < N) (T : ℕ) :
    wingFailureEvent X A N hN T = {τ | (τ.1 (Fin.last T)).2 = ⟨N - 1, hN⟩} := rfl
@[simp, grind =]
theorem mem_wingFailureEvent_iff {N : ℕ} {hN : N - 1 < N} {T : ℕ}
    {τ : (Fin (T + 1) → X × Fin N) × (Fin T → A)} :
    τ ∈ wingFailureEvent X A N hN T ↔ (τ.1 (Fin.last T)).2 = ⟨N - 1, hN⟩ := Iff.rfl

private lemma step_damage_le_of_parametricWingMDP_ne_zero {N : ℕ} (P_op : X → A → PMF X)
    (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) {s s' : X × Fin N} {a : A}
    (hne : (parametricWingMDP P_op q hq0 hq1 s a s').toReal ≠ 0) :
    s'.2.val ≤ s.2.val + 1 ∧ s.2.val ≤ s'.2.val := by
  rw [show s = (s.1, s.2) from rfl, show s' = (s'.1, s'.2) from rfl,
    parametricWingMDP_toReal] at hne
  have htr : upperBidiagonalTransition N (q a) s.2 s'.2 ≠ 0 := right_ne_zero_of_mul hne
  by_cases h1 : s'.2 = s.2
  · rw [h1]; omega
  · by_cases h2 : s'.2.val = s.2.val + 1
    · omega
    · exact absurd (upperBidiagonalTransition_apply_other (q a) h1 h2) htr
private lemma step_damage_eq_of_last_of_parametricWingMDP_ne_zero {N : ℕ} (P_op : X → A → PMF X)
    (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) {s s' : X × Fin N} {a : A}
    (hlast : s.2.val + 1 = N) (hne : (parametricWingMDP P_op q hq0 hq1 s a s').toReal ≠ 0) :
    s'.2 = s.2 := by
  rw [show s = (s.1, s.2) from rfl, show s' = (s'.1, s'.2) from rfl,
    parametricWingMDP_toReal] at hne
  have htr : upperBidiagonalTransition N (q a) s.2 s'.2 ≠ 0 := right_ne_zero_of_mul hne
  rw [upperBidiagonalTransition_apply_last (q a) hlast] at htr; by_contra hne'; simp [hne'] at htr
private lemma step_damage_eq_of_zero_of_parametricWingMDP_ne_zero {N : ℕ} (P_op : X → A → PMF X)
    (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) {s s' : X × Fin N} {a : A}
    (hq : q a = 0) (hne : (parametricWingMDP P_op q hq0 hq1 s a s').toReal ≠ 0) :
    s'.2 = s.2 := by
  rw [show s = (s.1, s.2) from rfl, show s' = (s'.1, s'.2) from rfl,
    parametricWingMDP_toReal, hq, upperBidiagonalTransition_zero, Matrix.one_apply] at hne
  have htr : (if s.2 = s'.2 then (1 : ℝ) else 0) ≠ 0 := right_ne_zero_of_mul hne
  by_contra hne'; simp [Ne.symm hne'] at htr
private lemma traj_init_eq_of_pure_ne_zero {S : Type*} {T : ℕ} {s₀ : S}
    {P : S → A → PMF S} {π : Fin T → S → PMF A} {τ : (Fin (T + 1) → S) × (Fin T → A)}
    (hne : finiteHorizonTrajDist (PMF.pure s₀) P π τ ≠ 0) : τ.1 0 = s₀ := by
  rw [finiteHorizonTrajDist_def] at hne
  have h0 : (PMF.pure s₀ (τ.1 0)).toReal ≠ 0 := left_ne_zero_of_mul hne
  by_contra hne0; simp [PMF.pure_apply, hne0] at h0
private lemma traj_step_ne_zero_of_pos {S : Type*} {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (π : Fin T → S → PMF A) {τ : (Fin (T + 1) → S) × (Fin T → A)}
    (hpos : 0 < finiteHorizonTrajDist μ₀ P π τ) (t : Fin T) :
    (π t (τ.1 t.castSucc) (τ.2 t)).toReal ≠ 0 ∧
      (P (τ.1 t.castSucc) (τ.2 t) (τ.1 t.succ)).toReal ≠ 0 := by
  have hne : finiteHorizonTrajDist μ₀ P π τ ≠ 0 := hpos.ne'
  rw [finiteHorizonTrajDist_def] at hne
  have hfac := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) t (Finset.mem_univ t)
  exact ⟨left_ne_zero_of_mul hfac, right_ne_zero_of_mul hfac⟩

/-- Absorption of catastrophic wing failure on positive-probability trajectories: if a trajectory
has strictly positive probability under `parametricWingMDP`, then reaching the catastrophic wing
health state `⟨N - 1, hN⟩` at any step `t ≤ T` is equivalent to being in `⟨N - 1, hN⟩` at the final
step `Fin.last T`. -/
theorem wingFailureAtStep_eq_last_of_traj_pos {N T : ℕ} (hN : N - 1 < N)
    (μ₀ : PMF (X × Fin N)) (P_op : X → A → PMF X) (q : A → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) (π : Fin T → (X × Fin N) → PMF A)
    {τ : (Fin (T + 1) → X × Fin N) × (Fin T → A)}
    (hpos : 0 < finiteHorizonTrajDist μ₀ (parametricWingMDP P_op q hq0 hq1) π τ) :
    (∃ t : Fin (T + 1), (τ.1 t).2 = ⟨N - 1, hN⟩) ↔ τ ∈ wingFailureEvent X A N hN T := by
  constructor
  · rintro ⟨t, ht⟩; rw [mem_wingFailureEvent_iff]
    have hstep : ∀ k : ℕ, (hk : k ≤ T) → t.val ≤ k →
        (τ.1 ⟨k, Nat.lt_succ_of_le hk⟩).2 = ⟨N - 1, hN⟩ := by
      intro k; induction k with
      | zero =>
        intro _ hle
        rwa [← (Fin.ext (show t.val = 0 by omega) : t = ⟨0, Nat.zero_lt_succ T⟩)]
      | succ k ih =>
        intro hk hle
        by_cases htk : t.val = k + 1
        · rwa [← (Fin.ext htk : t = ⟨k + 1, Nat.lt_succ_of_le hk⟩)]
        · have hprev := ih (Nat.le_of_succ_le hk) (by omega)
          let j : Fin T := ⟨k, hk⟩
          have hne := (traj_step_ne_zero_of_pos μ₀ (parametricWingMDP P_op q hq0 hq1) π hpos j).2
          have hjc : j.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
          have hjs : j.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
          rw [hjc, hjs] at hne
          have hlast : (τ.1 ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).2.val + 1 = N := by
            rw [hprev]; dsimp only; omega
          rw [step_damage_eq_of_last_of_parametricWingMDP_ne_zero P_op q hq0 hq1 hlast hne, hprev]
    exact hstep T le_rfl (Nat.le_of_lt_succ t.isLt)
  · exact fun hlast ↦ ⟨Fin.last T, hlast⟩

/-- **Almost-sure safety (short horizon)**: starting from `(x₀, d₀)`, if the decision horizon `T`
is strictly smaller than the number of remaining wing-damage steps `(N - 1) - d₀.val`, then under
every randomized policy `π`, the probability of ever hitting catastrophic wing damage `⟨N - 1, hN⟩`
within `T` steps is `0`. -/
theorem wingFailureProb_eq_zero_of_horizon_lt [Fintype X] [Fintype A] {N T : ℕ} (hN : N - 1 < N)
    (P_op : X → A → PMF X) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (π : Fin T → (X × Fin N) → PMF A) (x₀ : X) (d₀ : Fin N) (hT : T < (N - 1) - d₀.val) :
    discreteEventProb
        (finiteHorizonTrajDist (PMF.pure (x₀, d₀)) (parametricWingMDP P_op q hq0 hq1) π)
        {τ | ∃ t : Fin (T + 1), (τ.1 t).2 = ⟨N - 1, hN⟩} = 0 := by
  classical
  rw [discreteEventProb_eq_sum]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
  split_ifs with hmem
  · by_contra hne
    have hpos := lt_of_le_of_ne (finiteHorizonTrajDist_nonneg _ _ _ τ) (Ne.symm hne)
    have hinit : τ.1 0 = (x₀, d₀) := traj_init_eq_of_pure_ne_zero hne
    have hbound : ∀ k : ℕ, (hk : k ≤ T) → (τ.1 ⟨k, Nat.lt_succ_of_le hk⟩).2.val ≤ d₀.val + k := by
      intro k; induction k with
      | zero => intro _; change (τ.1 0).2.val ≤ d₀.val + 0; rw [hinit]; exact Nat.le_add_right _ _
      | succ k ih =>
        intro hk; have hprev := ih (Nat.le_of_succ_le hk)
        have hne' := (traj_step_ne_zero_of_pos _ (parametricWingMDP P_op q hq0 hq1) π hpos
          ⟨k, hk⟩).2
        have hle := (step_damage_le_of_parametricWingMDP_ne_zero P_op q hq0 hq1 hne').1
        change (τ.1 ⟨k + 1, Nat.lt_succ_of_le hk⟩).2.val ≤
          (τ.1 ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).2.val + 1 at hle; omega
    rcases hmem with ⟨t, ht⟩
    have hle := hbound t.val (Nat.le_of_lt_succ t.isLt)
    have htval : (τ.1 ⟨t.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ t.isLt)⟩).2.val = N - 1 := by
      simpa using congrArg Fin.val ht
    omega
  · rfl

/-- **Almost-sure safety (zero-damage policy)**: starting from `(x₀, d₀)` with `d₀.val + 1 < N`,
under any policy `π` supported exclusively on zero-damage actions (`π t s a ≠ 0 → q a = 0`), the
probability of ever hitting catastrophic wing damage `⟨N - 1, hN⟩` within `T` steps is `0`. -/
theorem wingFailureProb_eq_zero_of_zeroDamagePolicy [Fintype X] [Fintype A] {N T : ℕ}
    (hN : N - 1 < N) (P_op : X → A → PMF X) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (π : Fin T → (X × Fin N) → PMF A)
    (hπ : ∀ (t : Fin T) (s : X × Fin N) (a : A), π t s a ≠ 0 → q a = 0)
    (x₀ : X) {d₀ : Fin N} (hd₀ : d₀.val + 1 < N) :
    discreteEventProb
        (finiteHorizonTrajDist (PMF.pure (x₀, d₀)) (parametricWingMDP P_op q hq0 hq1) π)
        {τ | ∃ t : Fin (T + 1), (τ.1 t).2 = ⟨N - 1, hN⟩} = 0 := by
  classical
  rw [discreteEventProb_eq_sum]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
  split_ifs with hmem
  · by_contra hne
    have hpos := lt_of_le_of_ne (finiteHorizonTrajDist_nonneg _ _ _ τ) (Ne.symm hne)
    have hinit : τ.1 0 = (x₀, d₀) := traj_init_eq_of_pure_ne_zero hne
    have hconst : ∀ k : ℕ, (hk : k ≤ T) → (τ.1 ⟨k, Nat.lt_succ_of_le hk⟩).2 = d₀ := by
      intro k; induction k with
      | zero => intro _; change (τ.1 0).2 = d₀; rw [hinit]
      | succ k ih =>
        intro hk; have hprev := ih (Nat.le_of_succ_le hk); let j : Fin T := ⟨k, hk⟩
        have ⟨hπne, hPne⟩ :=
          traj_step_ne_zero_of_pos _ (parametricWingMDP P_op q hq0 hq1) π hpos j
        have hqa : q (τ.2 j) = 0 := hπ j (τ.1 j.castSucc) (τ.2 j) fun hz ↦ by simp [hz] at hπne
        exact (step_damage_eq_of_zero_of_parametricWingMDP_ne_zero P_op q hq0 hq1 hqa hPne).trans
          hprev
    rcases hmem with ⟨t, ht⟩
    have ht' : (τ.1 t).2 = d₀ := by simpa using hconst t.val (Nat.le_of_lt_succ t.isLt)
    have hval := congrArg Fin.val (ht.symm.trans ht'); dsimp only at hval; omega
  · rfl

private def trajConsEquiv {S A : Type*} (T : ℕ) :
    ((Fin (T + 2) → S) × (Fin (T + 1) → A)) ≃
      ((S × A) × ((Fin (T + 1) → S) × (Fin T → A))) where
  toFun τ := ((τ.1 0, τ.2 0), (Fin.tail τ.1, Fin.tail τ.2))
  invFun p := (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)
  left_inv τ := Prod.ext (Fin.cons_self_tail τ.1) (Fin.cons_self_tail τ.2)
  right_inv := fun ⟨⟨s₀, a₀⟩, ⟨s, u⟩⟩ ↦
    Prod.ext
      (Prod.ext (Fin.cons_zero (α := fun _ ↦ S) s₀ s) (Fin.cons_zero (α := fun _ ↦ A) a₀ u))
      (Prod.ext (Fin.tail_cons (α := fun _ ↦ S) s₀ s) (Fin.tail_cons (α := fun _ ↦ A) a₀ u))

private lemma finiteHorizonTrajDist_cons {S A : Type*} {T : ℕ}
    (μ₀ : PMF S) (P : S → A → PMF S) (π : Fin (T + 1) → S → PMF A)
    (s₀ : S) (a₀ : A) (s : Fin (T + 1) → S) (u : Fin T → A) :
    finiteHorizonTrajDist μ₀ P π
        (Fin.cons (α := fun _ ↦ S) s₀ s, Fin.cons (α := fun _ ↦ A) a₀ u) =
      (μ₀ s₀).toReal * (π 0 s₀ a₀).toReal * (P s₀ a₀ (s 0)).toReal *
        finiteHorizonTrajDist (PMF.pure (s 0)) P (fun t ↦ π t.succ) (s, u) := by
  rw [finiteHorizonTrajDist_apply, finiteHorizonTrajDist_apply, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  have hprod : (∏ t : Fin T,
      (π t.succ (Fin.cons (α := fun _ ↦ S) s₀ s t.succ.castSucc)
          (Fin.cons (α := fun _ ↦ A) a₀ u t.succ)).toReal *
        (P (Fin.cons (α := fun _ ↦ S) s₀ s t.succ.castSucc)
          (Fin.cons (α := fun _ ↦ A) a₀ u t.succ)
          (Fin.cons (α := fun _ ↦ S) s₀ s t.succ.succ)).toReal) =
      ∏ t : Fin T,
        (π t.succ (s t.castSucc) (u t)).toReal * (P (s t.castSucc) (u t) (s t.succ)).toReal :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [show t.succ.castSucc = t.castSucc.succ from rfl, Fin.cons_succ (α := fun _ ↦ S),
        Fin.cons_succ (α := fun _ ↦ A), Fin.cons_succ (α := fun _ ↦ S)]
  rw [hprod]; ring

private lemma discreteEventProb_wingFailure_succ [Fintype X] [Fintype A] {N T : ℕ}
    (hN : N - 1 < N) (P_op : X → A → PMF X) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (π : Fin (T + 1) → (X × Fin N) → PMF A) (s₀ : X × Fin N) :
    discreteEventProb
        (finiteHorizonTrajDist (PMF.pure s₀) (parametricWingMDP P_op q hq0 hq1) π)
        (wingFailureEvent X A N hN (T + 1)) =
      ∑ a : A, (π 0 s₀ a).toReal *
        ∑ s₁ : X × Fin N, (parametricWingMDP P_op q hq0 hq1 s₀ a s₁).toReal *
          discreteEventProb
            (finiteHorizonTrajDist (PMF.pure s₁) (parametricWingMDP P_op q hq0 hq1)
              (fun t ↦ π t.succ))
            (wingFailureEvent X A N hN T) := by
  classical
  rw [discreteEventProb_eq_sum, ← (trajConsEquiv T).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_eq_single s₀]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit : (∑ τ' : (Fin (T + 1) → X × Fin N) × (Fin T → A),
          if (trajConsEquiv T).symm ((s₀, a), τ') ∈ wingFailureEvent X A N hN (T + 1) then
            finiteHorizonTrajDist (PMF.pure s₀) (parametricWingMDP P_op q hq0 hq1) π
              ((trajConsEquiv T).symm ((s₀, a), τ'))
          else 0) =
        ∑ s₁ : X × Fin N, ∑ τ' : (Fin (T + 1) → X × Fin N) × (Fin T → A),
          if τ'.1 0 = s₁ ∧ τ' ∈ wingFailureEvent X A N hN T then
            (π 0 s₀ a).toReal * (parametricWingMDP P_op q hq0 hq1 s₀ a s₁).toReal *
              finiteHorizonTrajDist (PMF.pure s₁) (parametricWingMDP P_op q hq0 hq1)
                (fun t ↦ π t.succ) τ'
          else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ' _ ↦ ?_
      rw [Finset.sum_eq_single (τ'.1 0)]
      · have hmem : (trajConsEquiv T).symm ((s₀, a), τ') ∈ wingFailureEvent X A N hN (T + 1) ↔
            τ' ∈ wingFailureEvent X A N hN T := by
          change (Fin.cons (α := fun _ ↦ X × Fin N) s₀ τ'.1 (Fin.last (T + 1))).2 = ⟨N - 1, hN⟩ ↔
            (τ'.1 (Fin.last T)).2 = ⟨N - 1, hN⟩
          rw [show Fin.last (T + 1) = (Fin.last T).succ from rfl,
            Fin.cons_succ (α := fun _ ↦ X × Fin N)]
        by_cases hτ' : τ' ∈ wingFailureEvent X A N hN T
        · rw [ite_eq_left (hmem.mpr hτ'), ite_eq_left ⟨rfl, hτ'⟩]
          have hcons := finiteHorizonTrajDist_cons (PMF.pure s₀)
            (parametricWingMDP P_op q hq0 hq1) π s₀ a τ'.1 τ'.2
          rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul] at hcons; exact hcons
        · rw [ite_eq_right (mt hmem.mp hτ'), ite_eq_right fun h ↦ hτ' h.2]
      · exact fun _ _ hs₁ ↦ ite_eq_right fun h ↦ hs₁ h.1.symm
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsplit, Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [discreteEventProb_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    by_cases h0 : τ'.1 0 = s₁
    · by_cases hτ' : τ' ∈ wingFailureEvent X A N hN T
      · rw [ite_eq_left ⟨h0, hτ'⟩, ite_eq_left hτ']; ring
      · rw [ite_eq_right (fun h ↦ hτ' h.2), ite_eq_right hτ', mul_zero, mul_zero]
    · rw [ite_eq_right fun h ↦ h0 h.1]
      have hz : finiteHorizonTrajDist (PMF.pure s₁) (parametricWingMDP P_op q hq0 hq1)
          (fun t ↦ π t.succ) τ' = 0 := by
        rcases τ' with ⟨s', u'⟩
        rw [finiteHorizonTrajDist_apply, PMF.pure_apply_of_ne _ _ h0, ENNReal.toReal_zero,
          zero_mul]
      split_ifs <;> simp [hz]
  · intro s _ hs
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun τ' _ ↦ ?_
    split_ifs
    · have hcons := finiteHorizonTrajDist_cons (PMF.pure s₀)
        (parametricWingMDP P_op q hq0 hq1) π s a τ'.1 τ'.2
      rw [PMF.pure_apply_of_ne _ _ hs, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul] at hcons
      exact hcons
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Impossibility of almost-sure safety (converse lower bound)**: if every action carries wing
damage probability at least `qmin ≥ 0` and the decision horizon satisfies `(N - 1) - d₀.val ≤ T`,
then under **every** randomized policy `π : Fin T → (X × Fin N) → PMF A`, the probability of
reaching catastrophic wing failure `⟨N - 1, hN⟩` by step `T` starting from `(x₀, d₀)` is at least
`qmin ^ ((N - 1) - d₀.val)`. -/
theorem pow_le_wingFailureProb_of_le_horizon [Fintype X] [Fintype A] {N : ℕ} (hN : N - 1 < N)
    (P_op : X → A → PMF X) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    {qmin : ℝ} (hqmin : 0 ≤ qmin) (hle : ∀ a, qmin ≤ q a) :
    ∀ {T : ℕ} (π : Fin T → (X × Fin N) → PMF A) (x₀ : X) (d₀ : Fin N),
      (N - 1) - d₀.val ≤ T →
      qmin ^ ((N - 1) - d₀.val) ≤
        discreteEventProb
          (finiteHorizonTrajDist (PMF.pure (x₀, d₀)) (parametricWingMDP P_op q hq0 hq1) π)
          (wingFailureEvent X A N hN T) := by
  intro T; induction T with
  | zero =>
    intro π x₀ d₀ hlen
    have hd_last : d₀ = ⟨N - 1, hN⟩ := Fin.ext (show d₀.val = N - 1 by omega)
    rw [show (N - 1) - d₀.val = 0 by omega, pow_zero]
    classical
    rw [discreteEventProb_eq_sum]
    let τ₀ : (Fin 1 → X × Fin N) × (Fin 0 → A) := (fun _ ↦ (x₀, d₀), Fin.elim0)
    rw [Finset.sum_eq_single τ₀]
    · rw [ite_eq_left (by simp [τ₀, hd_last]), finiteHorizonTrajDist_apply]; simp
    · intro τ _ hne; split_ifs
      · rw [finiteHorizonTrajDist_apply]
        have h0 : τ.1 0 ≠ (x₀, d₀) := fun heq ↦ hne <| Prod.ext
          (funext fun i ↦ by rw [Fin.eq_zero i, heq]) (funext fun j ↦ Fin.elim0 j)
        rw [PMF.pure_apply_of_ne _ _ h0, ENNReal.toReal_zero, zero_mul]
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | succ T ih =>
    intro π x₀ d₀ hlen
    rw [discreteEventProb_wingFailure_succ hN P_op q hq0 hq1 π (x₀, d₀)]
    have hstep : ∀ a : A, qmin ^ ((N - 1) - d₀.val) ≤
        ∑ s₁ : X × Fin N, (parametricWingMDP P_op q hq0 hq1 (x₀, d₀) a s₁).toReal *
          discreteEventProb
            (finiteHorizonTrajDist (PMF.pure s₁) (parametricWingMDP P_op q hq0 hq1)
              (fun t ↦ π t.succ))
            (wingFailureEvent X A N hN T) := fun a ↦ by
      rw [Fintype.sum_prod_type]
      have hnn : ∀ x' : X, ∀ d' ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ (parametricWingMDP P_op q hq0 hq1 (x₀, d₀) a (x', d')).toReal *
            discreteEventProb
              (finiteHorizonTrajDist (PMF.pure (x', d')) (parametricWingMDP P_op q hq0 hq1)
                (fun t ↦ π t.succ))
              (wingFailureEvent X A N hN T) := fun x' d' _ ↦
        mul_nonneg ENNReal.toReal_nonneg <| by
          classical rw [discreteEventProb_eq_sum]
          exact Finset.sum_nonneg fun τ _ ↦ by
            split_ifs; · exact finiteHorizonTrajDist_nonneg _ _ _ τ
            · exact le_rfl
      by_cases hlast : d₀.val + 1 < N
      · let d₁ : Fin N := ⟨d₀.val + 1, hlast⟩
        have hpow_eq : qmin ^ ((N - 1) - d₀.val) = qmin * qmin ^ ((N - 1) - d₁.val) := by
          rw [show (N - 1) - d₀.val = ((N - 1) - d₁.val) + 1 by dsimp [d₁]; omega, pow_succ']
        have hinner : ∀ x' : X, (P_op x₀ a x').toReal * (qmin * qmin ^ ((N - 1) - d₁.val)) ≤
            ∑ d' : Fin N, (parametricWingMDP P_op q hq0 hq1 (x₀, d₀) a (x', d')).toReal *
              discreteEventProb
                (finiteHorizonTrajDist (PMF.pure (x', d')) (parametricWingMDP P_op q hq0 hq1)
                  (fun t ↦ π t.succ))
                (wingFailureEvent X A N hN T) := fun x' ↦ by
          have hsingle := Finset.single_le_sum (hnn x') (Finset.mem_univ d₁)
          rw [parametricWingMDP_toReal,
            upperBidiagonalTransition_apply_superdiag (q a) (show d₁.val = d₀.val + 1 from rfl)]
            at hsingle
          have hqmul := mul_le_mul (hle a) (ih (fun t ↦ π t.succ) x' d₁ (by dsimp [d₁]; omega))
            (pow_nonneg hqmin _) (hq0 a)
          exact (mul_le_mul_of_nonneg_left hqmul ENNReal.toReal_nonneg).trans
            ((by ring : (P_op x₀ a x').toReal * (q a * _) = _).le.trans hsingle)
        calc
          qmin ^ ((N - 1) - d₀.val)
              = ∑ x' : X, (P_op x₀ a x').toReal * (qmin * qmin ^ ((N - 1) - d₁.val)) := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, hpow_eq]
          _ ≤ _ := Finset.sum_le_sum fun x' _ ↦ hinner x'
      · have hzero : (N - 1) - d₀.val = 0 := by omega
        rw [hzero, pow_zero]
        have hinner : ∀ x' : X, (P_op x₀ a x').toReal ≤
            ∑ d' : Fin N, (parametricWingMDP P_op q hq0 hq1 (x₀, d₀) a (x', d')).toReal *
              discreteEventProb
                (finiteHorizonTrajDist (PMF.pure (x', d')) (parametricWingMDP P_op q hq0 hq1)
                  (fun t ↦ π t.succ))
                (wingFailureEvent X A N hN T) := fun x' ↦ by
          have hsingle := Finset.single_le_sum (hnn x') (Finset.mem_univ d₀)
          rw [parametricWingMDP_toReal, upperBidiagonalTransition_apply_last (q a) (by omega),
            ite_eq_left rfl, mul_one] at hsingle
          have hih := ih (fun t ↦ π t.succ) x' d₀ (by omega); rw [hzero, pow_zero] at hih
          exact ((mul_one _).symm.le.trans
            (mul_le_mul_of_nonneg_left hih ENNReal.toReal_nonneg)).trans hsingle
        exact (PMF.sum_toReal_eq_one (P_op x₀ a)).symm.le.trans
          (Finset.sum_le_sum fun x' _ ↦ hinner x')
    calc
      qmin ^ ((N - 1) - d₀.val)
          = ∑ a : A, (π 0 (x₀, d₀) a).toReal * qmin ^ ((N - 1) - d₀.val) := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hstep a) ENNReal.toReal_nonneg

/-- **No almost-sure safety under strictly positive damage**: if every action has damage
probability at least `qmin > 0`, `(N - 1) - d₀.val ≤ T`, and an event `E` is disjoint from
catastrophic wing failure at step `T`, then `E` has probability at most
`1 - qmin ^ ((N - 1) - d₀.val) < 1` under every randomized policy `π`. -/
theorem reachAvoidProb_lt_one_of_pos_damage [Fintype X] [Fintype A] {N T : ℕ} (hN : N - 1 < N)
    (P_op : X → A → PMF X) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    {qmin : ℝ} (hqmin : 0 < qmin) (hle : ∀ a, qmin ≤ q a)
    (π : Fin T → (X × Fin N) → PMF A) (x₀ : X) (d₀ : Fin N) (hlen : (N - 1) - d₀.val ≤ T)
    {E : Set ((Fin (T + 1) → X × Fin N) × (Fin T → A))}
    (hdisj : Disjoint E (wingFailureEvent X A N hN T)) :
    discreteEventProb
        (finiteHorizonTrajDist (PMF.pure (x₀, d₀)) (parametricWingMDP P_op q hq0 hq1) π) E ≤
      1 - qmin ^ ((N - 1) - d₀.val) ∧
    discreteEventProb
        (finiteHorizonTrajDist (PMF.pure (x₀, d₀)) (parametricWingMDP P_op q hq0 hq1) π) E < 1 := by
  classical
  set p := finiteHorizonTrajDist (PMF.pure (x₀, d₀)) (parametricWingMDP P_op q hq0 hq1) π
  have hsum : discreteEventProb p E + discreteEventProb p (wingFailureEvent X A N hN T) ≤ 1 := by
    rw [discreteEventProb_eq_sum, discreteEventProb_eq_sum, ← Finset.sum_add_distrib,
      ← (isProbDist_finiteHorizonTrajDist (PMF.pure (x₀, d₀))
        (parametricWingMDP P_op q hq0 hq1) π).sum_eq_one]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    by_cases hE : τ ∈ E
    · have hnot : τ ∉ wingFailureEvent X A N hN T := Set.disjoint_left.mp hdisj hE
      simp only [hE, hnot, ↓reduceIte, add_zero]; exact le_rfl
    · by_cases hF : τ ∈ wingFailureEvent X A N hN T
      · simp only [hE, hF, ↓reduceIte, zero_add]; exact le_rfl
      · simp only [hE, hF, ↓reduceIte, add_zero]; exact finiteHorizonTrajDist_nonneg _ _ _ τ
  have hfail := pow_le_wingFailureProb_of_le_horizon hN P_op q hq0 hq1 hqmin.le hle π x₀ d₀ hlen
  have hpow_pos : 0 < qmin ^ ((N - 1) - d₀.val) := pow_pos hqmin _
  exact ⟨by linarith, by linarith⟩

end ParametricWingMDP

/-! ### 2. Risk-Aware Damage Estimators, Optimal Policy Synthesis, and Stochastic Monotonicity -/

section RiskAwarePolicySynthesis

variable {X A : Type*}

/-- Risk-averse CVaR damage probability estimator `CVaR_{1 - α}(Beta(a u, b u))` for each action
`u : A`. -/
noncomputable def cvarDamageEst (a b : A → ℝ) (α : ℝ) (u : A) : ℝ :=
  expectedShortfall (betaMeasure (a u) (b u)) (1 - α)
/-- Definitional unfolding of `Papers.arxiv_2407_20490.cvarDamageEst`. -/
theorem cvarDamageEst_def (a b : A → ℝ) (α : ℝ) :
    cvarDamageEst a b α = fun u ↦ expectedShortfall (betaMeasure (a u) (b u)) (1 - α) := rfl
@[simp, grind =]
theorem cvarDamageEst_apply (a b : A → ℝ) (α : ℝ) (u : A) :
    cvarDamageEst a b α u = expectedShortfall (betaMeasure (a u) (b u)) (1 - α) := rfl

/-- Value-at-Risk damage probability estimator `VaR_{1 - α}(Beta(a u, b u))` for each action
`u : A`. -/
noncomputable def varDamageEst (a b : A → ℝ) (α : ℝ) (u : A) : ℝ :=
  valueAtRisk (betaMeasure (a u) (b u)) (1 - α)
/-- Definitional unfolding of `Papers.arxiv_2407_20490.varDamageEst`. -/
theorem varDamageEst_def (a b : A → ℝ) (α : ℝ) :
    varDamageEst a b α = fun u ↦ valueAtRisk (betaMeasure (a u) (b u)) (1 - α) := rfl
@[simp, grind =]
theorem varDamageEst_apply (a b : A → ℝ) (α : ℝ) (u : A) :
    varDamageEst a b α u = valueAtRisk (betaMeasure (a u) (b u)) (1 - α) := rfl

/-- Maximum a posteriori (MAP) damage probability estimator `betaMode (a u) (b u)` for each action
`u : A`. -/
noncomputable def mapDamageEst (a b : A → ℝ) (u : A) : ℝ := betaMode (a u) (b u)
/-- Definitional unfolding of `Papers.arxiv_2407_20490.mapDamageEst`. -/
theorem mapDamageEst_def (a b : A → ℝ) : mapDamageEst a b = fun u ↦ betaMode (a u) (b u) := rfl
@[simp, grind =]
theorem mapDamageEst_apply (a b : A → ℝ) (u : A) : mapDamageEst a b u = betaMode (a u) (b u) := rfl

/-- For strictly positive Beta shapes and `α ∈ (0, 1)`, `cvarDamageEst a b α u` lies in `(0, 1)`. -/
theorem cvarDamageEst_mem_Ioo {a b : A → ℝ} {α : ℝ} (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (u : A) : cvarDamageEst a b α u ∈ Set.Ioo (0 : ℝ) 1 :=
  expectedShortfall_one_sub_betaMeasure_mem_Ioo (ha u) (hb u) hα
/-- For strictly positive Beta shapes and `α ∈ (0, 1)`, `varDamageEst a b α u` lies in `(0, 1)`. -/
theorem varDamageEst_mem_Ioo {a b : A → ℝ} {α : ℝ} (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (u : A) : varDamageEst a b α u ∈ Set.Ioo (0 : ℝ) 1 :=
  valueAtRisk_one_sub_betaMeasure_mem_Ioo (ha u) (hb u) hα
/-- For unimodal Beta shapes `1 < a u` and `1 < b u`, `mapDamageEst a b u` lies in `(0, 1)`. -/
theorem mapDamageEst_mem_Ioo {a b : A → ℝ} (ha : ∀ u, 1 < a u) (hb : ∀ u, 1 < b u) (u : A) :
    mapDamageEst a b u ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo (ha u) (hb u)
/-- Sequential online Beta–Bernoulli updating preserves strict interior validity `(0, 1)` of the
CVaR damage probability estimator for every action `u : A`. -/
theorem cvarDamageEst_seqUpdate_mem_Ioo {a b : A → ℝ} {α : ℝ}
    (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (obs : A → List Bool) (u : A) :
    cvarDamageEst (fun v ↦ (betaBernoulliSeqUpdate (a v, b v) (obs v)).1)
        (fun v ↦ (betaBernoulliSeqUpdate (a v, b v) (obs v)).2) α u ∈ Set.Ioo (0 : ℝ) 1 := by
  refine cvarDamageEst_mem_Ioo (fun v ↦ ?_) (fun v ↦ ?_) hα u
  · rw [betaBernoulliSeqUpdate_eq]; exact add_pos_of_pos_of_nonneg (ha v) (Nat.cast_nonneg _)
  · rw [betaBernoulliSeqUpdate_eq]; exact add_pos_of_pos_of_nonneg (hb v) (Nat.cast_nonneg _)
/-- Sequential online Beta–Bernoulli updating preserves strict interior validity `(0, 1)` of the
MAP damage probability estimator for every action `u : A`. -/
theorem mapDamageEst_seqUpdate_mem_Ioo {a b : A → ℝ}
    (ha : ∀ u, 1 < a u) (hb : ∀ u, 1 < b u) (obs : A → List Bool) (u : A) :
    mapDamageEst (fun v ↦ (betaBernoulliSeqUpdate (a v, b v) (obs v)).1)
        (fun v ↦ (betaBernoulliSeqUpdate (a v, b v) (obs v)).2) u ∈ Set.Ioo (0 : ℝ) 1 := by
  refine mapDamageEst_mem_Ioo (fun v ↦ ?_) (fun v ↦ ?_) u
  · rw [betaBernoulliSeqUpdate_eq]
    linarith [ha v, (Nat.cast_nonneg ((obs v).count true) : (0 : ℝ) ≤ _)]
  · rw [betaBernoulliSeqUpdate_eq]
    linarith [hb v, (Nat.cast_nonneg ((obs v).length - (obs v).count true) : (0 : ℝ) ≤ _)]

/-- **Optimal deterministic policy existence for CVaR-instantiated parametric wing MDPs**: for
`0 ≤ γ < 1`, finite state space `X × Fin N`, finite nonempty action space `A`, and valid Beta
posteriors `a u, b u > 0` at tail level `α ∈ (0, 1)`, there exists a deterministic stationary
policy `dStar : (X × Fin N) → A` attaining `optValue`. -/
theorem exists_optPolicy_cvarParametricWingMDP [Fintype X] [Fintype A] [Nonempty A] {N : ℕ}
    (P_op : X → A → PMF X) (r : (X × Fin N) → A → ℝ)
    {a b : A → ℝ} {α γ : ℝ} (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let hq0 : ∀ u, 0 ≤ cvarDamageEst a b α u := fun u ↦ (cvarDamageEst_mem_Ioo ha hb hα u).1.le
    let hq1 : ∀ u, cvarDamageEst a b α u ≤ 1 := fun u ↦ (cvarDamageEst_mem_Ioo ha hb hα u).2.le
    ∃ dStar : (X × Fin N) → A,
      policyValue (parametricWingMDP (N := N) P_op (cvarDamageEst a b α) hq0 hq1) r hγ₀ hγ₁ dStar =
        optValue (parametricWingMDP (N := N) P_op (cvarDamageEst a b α) hq0 hq1) r hγ₀ hγ₁ :=
  exists_policyValue_eq_optValue _ r hγ₀ hγ₁

/-- **Strong Bellman primal–dual LP duality for CVaR-instantiated parametric wing MDPs**: for any
nonnegative initial state weights `μ : X × Fin N → ℝ`, both the dual occupancy-flow maximization LP
and the primal superharmonic minimization LP attain `∑ s, μ s * optValue s`. -/
theorem bellman_strong_lp_duality_cvarParametricWingMDP [Fintype X] [Fintype A] [Nonempty A]
    {N : ℕ} (P_op : X → A → PMF X) (r : (X × Fin N) → A → ℝ)
    {a b : A → ℝ} {α γ : ℝ} (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : X × Fin N → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    let hq0 : ∀ u, 0 ≤ cvarDamageEst a b α u := fun u ↦ (cvarDamageEst_mem_Ioo ha hb hα u).1.le
    let hq1 : ∀ u, cvarDamageEst a b α u ≤ 1 := fun u ↦ (cvarDamageEst_mem_Ioo ha hb hα u).2.le
    let P := parametricWingMDP (N := N) P_op (cvarDamageEst a b α) hq0 hq1
    IsGreatest
        ((fun ν : (X × Fin N) × A → ℝ ↦ ∑ s : X × Fin N, ∑ u : A, ν (s, u) * r s u) ''
          {ν | IsBellmanOccupancyFlow P γ μ ν})
        (∑ s : X × Fin N, μ s * optValue P r hγ₀ hγ₁ s) ∧
      IsLeast
        ((fun v : X × Fin N → ℝ ↦ ∑ s : X × Fin N, μ s * v s) ''
          {v | optBellmanOp P r γ v ≤ v})
        (∑ s : X × Fin N, μ s * optValue P r hγ₀ hγ₁ s) :=
  bellman_strong_lp_duality _ r hγ₀ hγ₁ hμ

private lemma bellmanActionVal_parametricWingMDP_eq [Fintype X] {N : ℕ}
    (P_op : X → A → PMF X) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (r : (X × Fin N) → A → ℝ) (γ : ℝ) (v : X × Fin N → ℝ) (x : X) (d : Fin N) (a : A) :
    bellmanActionVal (parametricWingMDP P_op q hq0 hq1) r γ v (x, d) a =
      r (x, d) a + γ * ∑ x' : X, (P_op x a x').toReal *
        (upperBidiagonalTransition N (q a) *ᵥ fun d' ↦ v (x', d')) d := by
  rw [bellmanActionVal_def, Fintype.sum_prod_type]
  congr 2; refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d' _ ↦ by rw [parametricWingMDP_toReal, mul_assoc]

private lemma upperBidiagonalTransition_mulVec_antitone_state {N : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {g : Fin N → ℝ} (hg : Antitone g) :
    Antitone (upperBidiagonalTransition N q *ᵥ g) := fun d₁ d₂ hd ↦ by
  have hmono := upperBidiagonalTransition_mulVec_mono_state hq (fun _ _ h ↦ neg_le_neg (hg h)) hd
  have hmul : ∀ d : Fin N, (upperBidiagonalTransition N q *ᵥ fun d' ↦ -g d') d =
      -(upperBidiagonalTransition N q *ᵥ g) d := fun _ ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
  rw [hmul d₁, hmul d₂] at hmono; linarith

private lemma upperBidiagonalTransition_mulVec_antitone_param {N : ℕ} {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
    {g : Fin N → ℝ} (hg : Antitone g) (d : Fin N) :
    (upperBidiagonalTransition N q₂ *ᵥ g) d ≤ (upperBidiagonalTransition N q₁ *ᵥ g) d := by
  have hmono := upperBidiagonalTransition_mulVec_mono_param hq (fun _ _ h ↦ neg_le_neg (hg h)) d
  have hmul : ∀ r : ℝ, (upperBidiagonalTransition N r *ᵥ fun d' ↦ -g d') d =
      -(upperBidiagonalTransition N r *ᵥ g) d := fun _ ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
  rw [hmul q₁, hmul q₂] at hmono; linarith

/-- **Monotonicity of optimal value in wing health**: if the immediate reward `r (x, d) a` is
antitone in the damage index `d : Fin N` for every operational state `x` and action `a`, then for
every `x : X`, the optimal value `optValue (x, d)` is antitone in `d`. -/
theorem antitone_optValue_parametricWingMDP [Fintype X] [Fintype A] [Nonempty A] {N : ℕ}
    (P_op : X → A → PMF X) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    {r : (X × Fin N) → A → ℝ} (hr : ∀ x a, Antitone (fun d : Fin N ↦ r (x, d) a))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : X) :
    Antitone (fun d : Fin N ↦
      optValue (parametricWingMDP P_op q hq0 hq1) r hγ₀ hγ₁ (x, d)) := by
  set P := parametricWingMDP P_op q hq0 hq1
  have hT_anti : ∀ {v : X × Fin N → ℝ}, (∀ x', Antitone (fun d ↦ v (x', d))) →
      ∀ x', Antitone (fun d ↦ optBellmanOp P r γ v (x', d)) := by
    intro v hv x' d₁ d₂ hd; dsimp only; rw [optBellmanOp_apply, optBellmanOp_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ le_trans ?_
      (Finset.le_sup' (fun b ↦ bellmanActionVal P r γ v (x', d₁) b) (Finset.mem_univ a))
    rw [bellmanActionVal_parametricWingMDP_eq, bellmanActionVal_parametricWingMDP_eq]
    refine add_le_add (hr x' a hd) (mul_le_mul_of_nonneg_left ?_ hγ₀)
    exact Finset.sum_le_sum fun x'' _ ↦ mul_le_mul_of_nonneg_left
      (upperBidiagonalTransition_mulVec_antitone_state ⟨hq0 a, hq1 a⟩ (hv x'') hd)
      ENNReal.toReal_nonneg
  have hiter : ∀ (n : ℕ) (x' : X),
      Antitone (fun d : Fin N ↦ ((optBellmanOp P r γ)^[n] 0) (x', d)) := by
    intro n; induction n with
    | zero => exact fun _ _ _ _ ↦ le_rfl
    | succ n ih => intro x'; rw [Function.iterate_succ_apply' _ n 0]; exact hT_anti ih x'
  intro d₁ d₂ hd
  have htend : Filter.Tendsto (fun n ↦ (optBellmanOp P r γ)^[n] 0) Filter.atTop
      (nhds (optValue P r hγ₀ hγ₁)) := by
    rw [optValue_def]; exact (contractingWith_optBellmanOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint 0
  exact le_of_tendsto_of_tendsto (((continuous_apply (x, d₂)).tendsto _).comp htend)
    (((continuous_apply (x, d₁)).tendsto _).comp htend)
    (Filter.Eventually.of_forall fun n ↦ hiter n x hd)

/-- **Stochastic monotonicity in damage probability**: if immediate reward `r (x, d) a` is antitone
in the wing damage index `d : Fin N` and `q₁ a ≤ q₂ a` for every action `a`, then the optimal value
under `q₂` is pointwise at most the optimal value under `q₁`. -/
theorem optValue_parametricWingMDP_antitone_param [Fintype X] [Fintype A] [Nonempty A] {N : ℕ}
    (P_op : X → A → PMF X) {q₁ q₂ : A → ℝ} (hq₁0 : ∀ a, 0 ≤ q₁ a) (hq₁1 : ∀ a, q₁ a ≤ 1)
    (hq₂0 : ∀ a, 0 ≤ q₂ a) (hq₂1 : ∀ a, q₂ a ≤ 1) (hq : ∀ a, q₁ a ≤ q₂ a)
    {r : (X × Fin N) → A → ℝ} (hr : ∀ x a, Antitone (fun d : Fin N ↦ r (x, d) a))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optValue (parametricWingMDP P_op q₂ hq₂0 hq₂1) r hγ₀ hγ₁ ≤
      optValue (parametricWingMDP P_op q₁ hq₁0 hq₁1) r hγ₀ hγ₁ := by
  set v₁ := optValue (parametricWingMDP P_op q₁ hq₁0 hq₁1) r hγ₀ hγ₁
  have hv₁_anti := antitone_optValue_parametricWingMDP P_op q₁ hq₁0 hq₁1 hr hγ₀ hγ₁
  refine optValue_le_of_optBellmanOp_le _ r hγ₀ hγ₁ fun ⟨x, d⟩ ↦ ?_
  have hfix : optBellmanOp (parametricWingMDP P_op q₁ hq₁0 hq₁1) r γ v₁ (x, d) = v₁ (x, d) :=
    congr_fun (optBellmanOp_optValue (parametricWingMDP P_op q₁ hq₁0 hq₁1) r hγ₀ hγ₁) (x, d)
  rw [← hfix, optBellmanOp_apply, optBellmanOp_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ le_trans ?_ (Finset.le_sup'
    (fun b ↦ bellmanActionVal (parametricWingMDP P_op q₁ hq₁0 hq₁1) r γ v₁ (x, d) b)
    (Finset.mem_univ a))
  rw [bellmanActionVal_parametricWingMDP_eq, bellmanActionVal_parametricWingMDP_eq]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hγ₀) _
  exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
    (upperBidiagonalTransition_mulVec_antitone_param (hq a) (hv₁_anti x') d) ENNReal.toReal_nonneg

/-- **Risk-aversion comparison (CVaR vs VaR)**: for any positive Beta posteriors `a u, b u > 0`,
tail level `α ∈ (0, 1)`, and wing-damage-antitone reward `r`, instantiating the parametric wing
MDP with `cvarDamageEst` yields a lower (more conservative) optimal value than `varDamageEst`. -/
theorem optValue_cvarDamageEst_le_varDamageEst [Fintype X] [Fintype A] [Nonempty A] {N : ℕ}
    (P_op : X → A → PMF X) {r : (X × Fin N) → A → ℝ}
    (hr : ∀ x a, Antitone (fun d : Fin N ↦ r (x, d) a))
    {a b : A → ℝ} {α γ : ℝ} (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let hc0 : ∀ u, 0 ≤ cvarDamageEst a b α u := fun u ↦ (cvarDamageEst_mem_Ioo ha hb hα u).1.le
    let hc1 : ∀ u, cvarDamageEst a b α u ≤ 1 := fun u ↦ (cvarDamageEst_mem_Ioo ha hb hα u).2.le
    let hv0 : ∀ u, 0 ≤ varDamageEst a b α u := fun u ↦ (varDamageEst_mem_Ioo ha hb hα u).1.le
    let hv1 : ∀ u, varDamageEst a b α u ≤ 1 := fun u ↦ (varDamageEst_mem_Ioo ha hb hα u).2.le
    optValue (parametricWingMDP P_op (cvarDamageEst a b α) hc0 hc1) r hγ₀ hγ₁ ≤
      optValue (parametricWingMDP P_op (varDamageEst a b α) hv0 hv1) r hγ₀ hγ₁ :=
  optValue_parametricWingMDP_antitone_param P_op _ _ _ _
    (fun u ↦ (valueAtRisk_one_sub_lt_expectedShortfall_one_sub_betaMeasure (ha u) (hb u) hα).le)
    hr hγ₀ hγ₁

/-- **Risk-aversion comparison (CVaR vs MAP)**: for right-skewed unimodal Beta posteriors
(`1 < a u` and `a u < b u`), tail level `α ∈ (0, 1)`, and wing-damage-antitone reward `r`,
instantiating the parametric wing MDP with `cvarDamageEst` yields a lower (more conservative)
optimal value than `mapDamageEst`. -/
theorem optValue_cvarDamageEst_le_mapDamageEst [Fintype X] [Fintype A] [Nonempty A] {N : ℕ}
    (P_op : X → A → PMF X) {r : (X × Fin N) → A → ℝ}
    (hr : ∀ x a, Antitone (fun d : Fin N ↦ r (x, d) a))
    {a b : A → ℝ} {α γ : ℝ} (ha : ∀ u, 1 < a u) (hab : ∀ u, a u < b u)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let hc0 : ∀ u, 0 ≤ cvarDamageEst a b α u :=
      fun u ↦ (cvarDamageEst_mem_Ioo (fun v ↦ by linarith [ha v])
        (fun v ↦ by linarith [ha v, hab v]) hα u).1.le
    let hc1 : ∀ u, cvarDamageEst a b α u ≤ 1 :=
      fun u ↦ (cvarDamageEst_mem_Ioo (fun v ↦ by linarith [ha v])
        (fun v ↦ by linarith [ha v, hab v]) hα u).2.le
    let hm0 : ∀ u, 0 ≤ mapDamageEst a b u :=
      fun u ↦ (mapDamageEst_mem_Ioo ha (fun v ↦ by linarith [ha v, hab v]) u).1.le
    let hm1 : ∀ u, mapDamageEst a b u ≤ 1 :=
      fun u ↦ (mapDamageEst_mem_Ioo ha (fun v ↦ by linarith [ha v, hab v]) u).2.le
    optValue (parametricWingMDP P_op (cvarDamageEst a b α) hc0 hc1) r hγ₀ hγ₁ ≤
      optValue (parametricWingMDP P_op (mapDamageEst a b) hm0 hm1) r hγ₀ hγ₁ :=
  optValue_parametricWingMDP_antitone_param P_op _ _ _ _ (fun u ↦ by
    have hlt := mode_lt_expectedShortfall_one_sub_betaMeasure (ha u) (hab u) hα
    exact (hlt.1.trans hlt.2).le) hr hγ₀ hγ₁

end RiskAwarePolicySynthesis

/-! ### 3. Digital State Estimation: Regularized Inverse Problem and Grid Discretization -/

section DigitalStateEstimation

/-- Continuous wing stiffness-degradation box `[0, 0.8]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def wingParamBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | ∀ i : Fin 2, θ i ∈ Set.Icc (0 : ℝ) (4 / 5)}
/-- Definitional unfolding of `Papers.arxiv_2407_20490.wingParamBox`. -/
theorem wingParamBox_def :
    wingParamBox = {θ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, θ i ∈ Set.Icc (0 : ℝ) (4 / 5)} :=
  rfl
@[simp, grind =]
theorem mem_wingParamBox_iff {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ wingParamBox ↔ ∀ i : Fin 2, θ i ∈ Set.Icc (0 : ℝ) (4 / 5) := Iff.rfl

/-- Discrete wing stiffness-degradation grid point `(i / 10, j / 10)` in
`EuclideanSpace ℝ (Fin 2)` for `i, j ∈ {0, ..., 8}`. -/
noncomputable def healthGridPoint (ij : Fin 9 × Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![((ij.1.val : ℝ) / 10), ((ij.2.val : ℝ) / 10)]
/-- Definitional unfolding of `Papers.arxiv_2407_20490.healthGridPoint`. -/
theorem healthGridPoint_def (ij : Fin 9 × Fin 9) :
    healthGridPoint ij =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![((ij.1.val : ℝ) / 10), ((ij.2.val : ℝ) / 10)] := rfl
@[simp, grind =]
theorem healthGridPoint_apply_zero (ij : Fin 9 × Fin 9) :
    healthGridPoint ij 0 = (ij.1.val : ℝ) / 10 := rfl
@[simp, grind =]
theorem healthGridPoint_apply_one (ij : Fin 9 × Fin 9) :
    healthGridPoint ij 1 = (ij.2.val : ℝ) / 10 := rfl

/-- The 81-point discrete digital health space `𝔻 = {(i / 10, j / 10) | i, j ∈ {0, ..., 8}}` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def discreteHealthSpace : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image healthGridPoint
/-- Definitional unfolding of `Papers.arxiv_2407_20490.discreteHealthSpace`. -/
theorem discreteHealthSpace_def : discreteHealthSpace = Finset.univ.image healthGridPoint := rfl

/-- The grid-point map `healthGridPoint : Fin 9 × Fin 9 → EuclideanSpace ℝ (Fin 2)` is injective. -/
theorem injective_healthGridPoint : Function.Injective healthGridPoint := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 : (i₁.val : ℝ) / 10 = (i₂.val : ℝ) / 10 := by
    simpa only [healthGridPoint_apply_zero] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 : (j₁.val : ℝ) / 10 = (j₂.val : ℝ) / 10 := by
    simpa only [healthGridPoint_apply_one] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  have hi : (i₁.val : ℝ) = (i₂.val : ℝ) := by linarith
  have hj : (j₁.val : ℝ) = (j₂.val : ℝ) := by linarith
  exact Prod.ext (Fin.ext (Nat.cast_injective hi)) (Fin.ext (Nat.cast_injective hj))

/-- The discrete health space `discreteHealthSpace` contains exactly `81` grid points. -/
theorem card_discreteHealthSpace : discreteHealthSpace.card = 81 := by
  rw [discreteHealthSpace_def, Finset.card_image_of_injective _ injective_healthGridPoint,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
/-- `discreteHealthSpace` is nonempty. -/
theorem discreteHealthSpace_nonempty : discreteHealthSpace.Nonempty := by
  rw [discreteHealthSpace_def]; exact Finset.univ_nonempty.image healthGridPoint
/-- Every point of `discreteHealthSpace` lies in `wingParamBox`. -/
theorem discreteHealthSpace_subset_wingParamBox :
    (discreteHealthSpace : Set (EuclideanSpace ℝ (Fin 2))) ⊆ wingParamBox := by
  intro z hz
  rw [Finset.mem_coe, discreteHealthSpace_def, Finset.mem_image] at hz
  rcases hz with ⟨⟨i, j⟩, -, rfl⟩; intro k; fin_cases k
  · simp only [Fin.zero_eta, healthGridPoint_apply_zero, Set.mem_Icc]
    have hi : (i.val : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨by positivity, by linarith⟩
  · simp only [Fin.mk_one, healthGridPoint_apply_one, Set.mem_Icc]
    have hj : (j.val : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨by positivity, by linarith⟩
/-- `wingParamBox` is nonempty (it contains `0`). -/
theorem nonempty_wingParamBox : wingParamBox.Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
/-- `wingParamBox` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_wingParamBox : IsCompact wingParamBox := by
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (4 / 5)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : wingParamBox = (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (4 / 5)) := by
    ext θ
    exact ⟨fun hθ ↦ ⟨θ.ofLp, fun i _ ↦ hθ i, rfl⟩, fun ⟨_, hx, h⟩ i ↦ h ▸ hx i (Set.mem_univ i)⟩
  rw [himg]; exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
/-- `wingParamBox` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_wingParamBox : Convex ℝ wingParamBox := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

/-- Regularized inverse-problem objective `J(θ) = (1 / 2) * ‖F θ - εhat‖² + ‖θ‖` for mapping a
24-sensor strain measurement `εhat ∈ EuclideanSpace ℝ (Fin 24)` to `θ ∈ EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def inverseObjective
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 24))
    (εhat : EuclideanSpace ℝ (Fin 24)) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖F θ - εhat‖ ^ 2 + ‖θ‖
/-- Definitional unfolding of `Papers.arxiv_2407_20490.inverseObjective`. -/
theorem inverseObjective_def
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 24))
    (εhat : EuclideanSpace ℝ (Fin 24)) (θ : EuclideanSpace ℝ (Fin 2)) :
    inverseObjective F εhat θ = (1 / 2 : ℝ) * ‖F θ - εhat‖ ^ 2 + ‖θ‖ := rfl

/-- **Existence of a global minimizer on `wingParamBox`**: for any forward SCRBE model
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 24)` continuous on `wingParamBox` and any
noisy strain vector `εhat`, `inverseObjective F εhat` attains its minimum on `wingParamBox`. -/
theorem exists_isMinOn_inverseObjective
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 24)}
    (hF : ContinuousOn F wingParamBox) (εhat : EuclideanSpace ℝ (Fin 24)) :
    ∃ θstar ∈ wingParamBox, IsMinOn (inverseObjective F εhat) wingParamBox θstar :=
  isCompact_wingParamBox.exists_isMinOn nonempty_wingParamBox
    ((continuousOn_const.mul (((hF.sub continuousOn_const).norm).pow 2)).add
      continuous_norm.continuousOn)

private lemma affine_convex_comb
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 24))
    (b εhat : EuclideanSpace ℝ (Fin 24)) (x y : EuclideanSpace ℝ (Fin 2))
    {a b' : ℝ} (hab : a + b' = 1) :
    L (a • x + b' • y) + b - εhat = a • (L x + b - εhat) + b' • (L y + b - εhat) := by
  have hb_eq : b - εhat = a • (b - εhat) + b' • (b - εhat) := by rw [← add_smul, hab, one_smul]
  rw [map_add, map_smul, map_smul, add_sub_assoc, add_sub_assoc, add_sub_assoc, smul_add, smul_add]
  conv_lhs => rw [hb_eq]
  abel
private lemma norm_sq_convex_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b' : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') (hab : a + b' = 1) :
    a * ‖u‖ ^ 2 + b' * ‖v‖ ^ 2 - ‖a • u + b' • v‖ ^ 2 = a * b' * ‖u - v‖ ^ 2 := by
  have h1 : ‖a • u + b' • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b' * inner ℝ u v + b' ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb',
      real_inner_smul_left, real_inner_smul_right]; ring
  rw [h1, norm_sub_sq_real u v, show a = 1 - b' by linarith]; ring
private lemma norm_convex_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {a b' : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') : ‖a • x + b' • y‖ ≤ a * ‖x‖ + b' * ‖y‖ :=
  (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb']

/-- **Convexity for affine forward models**: if `F θ = L θ + b` for a linear map `L` and offset
`b`, then `inverseObjective F εhat` is convex on `wingParamBox`. -/
theorem convexOn_inverseObjective_of_affine
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 24))
    (b εhat : EuclideanSpace ℝ (Fin 24)) :
    ConvexOn ℝ wingParamBox (inverseObjective (fun θ ↦ L θ + b) εhat) := by
  refine ⟨convex_wingParamBox, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  simp only [inverseObjective_def, smul_eq_mul]; rw [affine_convex_comb L b εhat x y hab]
  have hident := norm_sq_convex_identity (L x + b - εhat) (L y + b - εhat) ha hb' hab
  have hnn : 0 ≤ a * b' * ‖(L x + b - εhat) - (L y + b - εhat)‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb') (sq_nonneg _)
  have hreg := norm_convex_le x y ha hb'
  linarith

/-- **Uniqueness of the minimizer for injective affine forward models**: if `F θ = L θ + b` with
`L` injective, then `inverseObjective F εhat` is strictly convex on `wingParamBox` and therefore
admits a unique minimizer `θstar ∈ wingParamBox`. -/
theorem unique_isMinOn_inverseObjective_of_injective_affine
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 24)}
    (hL : Function.Injective L) (b εhat : EuclideanSpace ℝ (Fin 24)) :
    ∃! θstar : EuclideanSpace ℝ (Fin 2),
      θstar ∈ wingParamBox ∧
        IsMinOn (inverseObjective (fun θ ↦ L θ + b) εhat) wingParamBox θstar := by
  obtain ⟨θstar, hθmem, hθmin⟩ := exists_isMinOn_inverseObjective
    (L.continuous_of_finiteDimensional.add continuous_const).continuousOn εhat
  have hstrict : StrictConvexOn ℝ wingParamBox (inverseObjective (fun θ ↦ L θ + b) εhat) := by
    refine ⟨convex_wingParamBox, fun x _ y _ hxy a b' ha hb' hab ↦ ?_⟩
    simp only [inverseObjective_def, smul_eq_mul]
    set u := L x + b - εhat; set v := L y + b - εhat
    have huv : u ≠ v := fun heq ↦ hxy (hL (add_right_cancel (sub_left_inj.mp heq)))
    rw [affine_convex_comb L b εhat x y hab]
    have hident := norm_sq_convex_identity u v ha.le hb'.le hab
    have hpos : 0 < a * b' * ‖u - v‖ ^ 2 :=
      mul_pos (mul_pos ha hb') (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)))
    have hreg := norm_convex_le x y ha.le hb'.le
    linarith
  exact ⟨θstar, ⟨hθmem, hθmin⟩, fun _ ⟨hθm, hθis⟩ ↦ hstrict.eq_of_isMinOn hθis hθmin hθm hθmem⟩

private lemma exists_fin9_round_tenth {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (4 / 5)) :
    ∃ k : Fin 9, |(k.val : ℝ) / 10 - t| ≤ 1 / 20 := by
  let n : ℕ := Nat.floor (10 * t + 1 / 2)
  have hn_le : (n : ℝ) ≤ 10 * t + 1 / 2 := Nat.floor_le (by linarith [ht.1])
  have hn_gt : 10 * t + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn_lt9 : n < 9 := by exact_mod_cast (show (n : ℝ) < 9 by linarith [ht.2])
  exact ⟨⟨n, hn_lt9⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **Nearest-point discretization bound**: for every continuous wing stiffness-degradation
estimate `θ ∈ wingParamBox`, there exists a nearest point `zstar ∈ discreteHealthSpace` minimizing
Euclidean distance over the 81-point grid `𝔻` and satisfying `‖zstar - θ‖ ≤ √2 / 20`. -/
theorem exists_nearest_discreteHealthSpace {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ wingParamBox) :
    ∃ zstar ∈ discreteHealthSpace,
      (∀ z ∈ discreteHealthSpace, ‖zstar - θ‖ ≤ ‖z - θ‖) ∧
      ‖zstar - θ‖ ≤ Real.sqrt 2 / 20 := by
  obtain ⟨zstar, hzstar_mem, hzstar_min⟩ :=
    Finset.exists_min_image discreteHealthSpace (fun z ↦ ‖z - θ‖) discreteHealthSpace_nonempty
  obtain ⟨i, hi⟩ := exists_fin9_round_tenth (hθ 0)
  obtain ⟨j, hj⟩ := exists_fin9_round_tenth (hθ 1)
  let z₀ : EuclideanSpace ℝ (Fin 2) := healthGridPoint (i, j)
  have hz₀_mem : z₀ ∈ discreteHealthSpace := Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hsq : ‖z₀ - θ‖ ^ 2 ≤ (Real.sqrt 2 / 20) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, z₀, healthGridPoint_apply_zero, healthGridPoint_apply_one]
    have h0 : ((i.val : ℝ) / 10 - θ 0) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have h1 : ((j.val : ℝ) / 10 - θ 1) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hj 2
    have hrhs : (Real.sqrt 2 / 20) ^ 2 = (1 / 20 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hz₀_le : ‖z₀ - θ‖ ≤ Real.sqrt 2 / 20 := by
    have hnonneg : 0 ≤ Real.sqrt 2 / 20 := by positivity
    nlinarith [sq_nonneg (‖z₀ - θ‖ - Real.sqrt 2 / 20), norm_nonneg (z₀ - θ)]
  exact ⟨zstar, hzstar_mem, hzstar_min, (hzstar_min z₀ hz₀_mem).trans hz₀_le⟩

end DigitalStateEstimation

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witness (UAV Delivery Scenario) -/

section UAVDeliveryWitness

/-- **Concrete intended-domain joint non-vacuity witness** for the UAV delivery scenario (Sections
4.1–4.4 of `arXiv:2407.20490`): operational states `Fin 3` (`0 = start`, `1 = waypoint`,
`2 = goal`), structural wing health levels `Fin 3` (`0 = healthy`, `1 = damaged`, `2 = failed`),
actions `Bool` (`false = gentle` with cost `25` and prior `Beta(2, 66)`, `true = aggressive` with
cost `10` and prior `Beta(2, 20)`), catastrophic failure penalty `1000`, CVaR tail level
`α = 1 / 4`, discount `γ = 9 / 10`, and an injective linear SCRBE map `L`. -/
theorem uavDelivery_joint_nonvacuity (εhat : EuclideanSpace ℝ (Fin 24)) :
    ∃ (P_op : Fin 3 → Bool → PMF (Fin 3)) (r : (Fin 3 × Fin 3) → Bool → ℝ)
      (a b : Bool → ℝ) (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 24)),
      (∀ u, 1 < a u ∧ a u < b u) ∧
      (betaMode (a false) (b false) = 1 / 66 ∧ betaMode (a true) (b true) = 1 / 20) ∧
      (r (0, 0) false = -25 ∧ r (0, 0) true = -10 ∧ r (0, 2) false = -1000) ∧
      (∀ x u, Antitone (fun d : Fin 3 ↦ r (x, d) u)) ∧
      (∀ u : Bool, cvarDamageEst a b (1 / 4) u ∈ Set.Ioo (0 : ℝ) 1 ∧
        varDamageEst a b (1 / 4) u < cvarDamageEst a b (1 / 4) u ∧
        mapDamageEst a b u < cvarDamageEst a b (1 / 4) u) ∧
      (∃ (hc0 : ∀ u, 0 ≤ cvarDamageEst a b (1 / 4) u)
         (hc1 : ∀ u, cvarDamageEst a b (1 / 4) u ≤ 1)
         (hv0 : ∀ u, 0 ≤ varDamageEst a b (1 / 4) u)
         (hv1 : ∀ u, varDamageEst a b (1 / 4) u ≤ 1)
         (hm0 : ∀ u, 0 ≤ mapDamageEst a b u) (hm1 : ∀ u, mapDamageEst a b u ≤ 1),
        let P_cvar := parametricWingMDP (N := 3) P_op (cvarDamageEst a b (1 / 4)) hc0 hc1
        let P_var := parametricWingMDP (N := 3) P_op (varDamageEst a b (1 / 4)) hv0 hv1
        let P_map := parametricWingMDP (N := 3) P_op (mapDamageEst a b) hm0 hm1
        let μ₀ : Fin 3 × Fin 3 → ℝ := fun s ↦ if s = (0, 0) then 1 else 0
        have hγ₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
        have hγ₁ : (9 / 10 : ℝ) < 1 := by norm_num
        (∃ dStar : (Fin 3 × Fin 3) → Bool,
          policyValue P_cvar r hγ₀ hγ₁ dStar = optValue P_cvar r hγ₀ hγ₁) ∧
        (IsGreatest
            ((fun ν : (Fin 3 × Fin 3) × Bool → ℝ ↦
                ∑ s : Fin 3 × Fin 3, ∑ u : Bool, ν (s, u) * r s u) ''
              {ν | IsBellmanOccupancyFlow P_cvar (9 / 10) μ₀ ν})
            (∑ s : Fin 3 × Fin 3, μ₀ s * optValue P_cvar r hγ₀ hγ₁ s) ∧
          IsLeast
            ((fun v : Fin 3 × Fin 3 → ℝ ↦ ∑ s : Fin 3 × Fin 3, μ₀ s * v s) ''
              {v | optBellmanOp P_cvar r (9 / 10) v ≤ v})
            (∑ s : Fin 3 × Fin 3, μ₀ s * optValue P_cvar r hγ₀ hγ₁ s)) ∧
        (optValue P_cvar r hγ₀ hγ₁ ≤ optValue P_var r hγ₀ hγ₁ ∧
          optValue P_cvar r hγ₀ hγ₁ ≤ optValue P_map r hγ₀ hγ₁) ∧
        (∀ π : Fin 1 → (Fin 3 × Fin 3) → PMF Bool,
          discreteEventProb (finiteHorizonTrajDist (PMF.pure ((0 : Fin 3), (0 : Fin 3))) P_cvar π)
            {τ | ∃ t : Fin 2, (τ.1 t).2 = ⟨2, by decide⟩} = 0) ∧
        (∃ qmin : ℝ, 0 < qmin ∧ ∀ π : Fin 2 → (Fin 3 × Fin 3) → PMF Bool,
          qmin ^ 2 ≤
            discreteEventProb
              (finiteHorizonTrajDist (PMF.pure ((0 : Fin 3), (0 : Fin 3))) P_cvar π)
              (wingFailureEvent (Fin 3) Bool 3 (by decide) 2))) ∧
      Function.Injective L ∧
      (∃! θstar : EuclideanSpace ℝ (Fin 2),
        θstar ∈ wingParamBox ∧
          IsMinOn (inverseObjective (fun θ ↦ L θ + 0) εhat) wingParamBox θstar) ∧
      (∀ θ ∈ wingParamBox, ∃ zstar ∈ discreteHealthSpace,
        (∀ z ∈ discreteHealthSpace, ‖zstar - θ‖ ≤ ‖z - θ‖) ∧
          ‖zstar - θ‖ ≤ Real.sqrt 2 / 20) := by
  let P_op : Fin 3 → Bool → PMF (Fin 3) := fun x u ↦
    if x = 0 then if u then PMF.pure 2 else PMF.pure 1 else PMF.pure 2
  let r : (Fin 3 × Fin 3) → Bool → ℝ := fun s u ↦
    if s.2 = 2 then -1000 else if s.1 = 2 then 0 else if u then -10 else -25
  let a : Bool → ℝ := fun _ ↦ 2
  let b : Bool → ℝ := fun u ↦ if u then 20 else 66
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 24) :=
    { toFun := fun θ ↦ (WithLp.equiv 2 (Fin 24 → ℝ)).symm fun k ↦
        if k.val = 0 then θ 0 else if k.val = 1 then θ 1 else 0
      map_add' := fun x y ↦ by
        ext k; change (if k.val = 0 then (x + y) 0 else if k.val = 1 then (x + y) 1 else 0) =
          (if k.val = 0 then x 0 else if k.val = 1 then x 1 else 0) +
          (if k.val = 0 then y 0 else if k.val = 1 then y 1 else 0)
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext k; change (if k.val = 0 then (c • x) 0 else if k.val = 1 then (c • x) 1 else 0) =
          c * (if k.val = 0 then x 0 else if k.val = 1 then x 1 else 0)
        split_ifs <;> simp }
  have ha1 : ∀ u, 1 < a u := fun _ ↦ by norm_num [a]
  have hab : ∀ u, a u < b u := fun u ↦ by cases u <;> norm_num [a, b]
  have ha0 : ∀ u, 0 < a u := fun u ↦ by linarith [ha1 u]
  have hb0 : ∀ u, 0 < b u := fun u ↦ by linarith [ha1 u, hab u]
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hγ₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ₁ : (9 / 10 : ℝ) < 1 := by norm_num
  have hr_anti : ∀ x u, Antitone (fun d : Fin 3 ↦ r (x, d) u) := fun x u d₁ d₂ hd ↦ by
    fin_cases x <;> fin_cases d₁ <;> fin_cases d₂ <;> cases u <;> simp_all [r] <;> norm_num
  have hL_inj : Function.Injective L := fun x y h ↦ by
    ext i; fin_cases i
    · simpa [L] using congrArg (fun v : EuclideanSpace ℝ (Fin 24) ↦ v 0) h
    · simpa [L] using congrArg (fun v : EuclideanSpace ℝ (Fin 24) ↦ v 1) h
  have hest : ∀ u : Bool, cvarDamageEst a b (1 / 4) u ∈ Set.Ioo (0 : ℝ) 1 ∧
      varDamageEst a b (1 / 4) u < cvarDamageEst a b (1 / 4) u ∧
      mapDamageEst a b u < cvarDamageEst a b (1 / 4) u := fun u ↦ by
    have hmlt := mode_lt_expectedShortfall_one_sub_betaMeasure (ha1 u) (hab u) hα
    exact ⟨cvarDamageEst_mem_Ioo ha0 hb0 hα u,
      valueAtRisk_one_sub_lt_expectedShortfall_one_sub_betaMeasure (ha0 u) (hb0 u) hα,
      hmlt.1.trans hmlt.2⟩
  let qmin : ℝ := min (cvarDamageEst a b (1 / 4) false) (cvarDamageEst a b (1 / 4) true)
  have hqmin_pos : 0 < qmin := lt_min (hest false).1.1 (hest true).1.1
  refine ⟨P_op, r, a, b, L, fun u ↦ ⟨ha1 u, hab u⟩,
    ⟨betaMode_uav_priors.1, betaMode_uav_priors.2.1⟩, ⟨by simp [r], by simp [r], by simp [r]⟩,
    hr_anti, hest, ?_, hL_inj, unique_isMinOn_inverseObjective_of_injective_affine hL_inj 0 εhat,
    fun _ hθ ↦ exists_nearest_discreteHealthSpace hθ⟩
  refine ⟨fun u ↦ (cvarDamageEst_mem_Ioo ha0 hb0 hα u).1.le,
    fun u ↦ (cvarDamageEst_mem_Ioo ha0 hb0 hα u).2.le,
    fun u ↦ (varDamageEst_mem_Ioo ha0 hb0 hα u).1.le,
    fun u ↦ (varDamageEst_mem_Ioo ha0 hb0 hα u).2.le,
    fun u ↦ (mapDamageEst_mem_Ioo ha1 (fun v ↦ by linarith [ha1 v, hab v]) u).1.le,
    fun u ↦ (mapDamageEst_mem_Ioo ha1 (fun v ↦ by linarith [ha1 v, hab v]) u).2.le,
    exists_optPolicy_cvarParametricWingMDP (N := 3) P_op r ha0 hb0 hα hγ₀ hγ₁,
    bellman_strong_lp_duality_cvarParametricWingMDP (N := 3) P_op r ha0 hb0 hα hγ₀ hγ₁
      (fun _ ↦ by split_ifs <;> norm_num),
    ⟨optValue_cvarDamageEst_le_varDamageEst (N := 3) P_op hr_anti ha0 hb0 hα hγ₀ hγ₁,
     optValue_cvarDamageEst_le_mapDamageEst (N := 3) P_op hr_anti ha1 hab hα hγ₀ hγ₁⟩,
    fun π ↦ wingFailureProb_eq_zero_of_horizon_lt (N := 3) (T := 1) (by decide) P_op
      (cvarDamageEst a b (1 / 4)) _ _ π 0 0 (by decide),
    ⟨qmin, hqmin_pos, fun π ↦ pow_le_wingFailureProb_of_le_horizon (N := 3) (by decide) P_op
      (cvarDamageEst a b (1 / 4)) _ _ hqmin_pos.le
      (fun u ↦ by cases u <;> [exact min_le_left _ _; exact min_le_right _ _]) π 0 0 (by decide)⟩⟩

end UAVDeliveryWitness

end Papers.arxiv_2407_20490
