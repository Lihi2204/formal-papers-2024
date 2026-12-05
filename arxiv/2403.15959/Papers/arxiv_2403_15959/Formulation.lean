module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Hang Pham, Ariel Bachman,
   Bryan Boateng, Anirudha Majumdar, "Risk-Calibrated Human-Robot Interaction via Set-Valued
   Intent Prediction", arXiv:2403.15959 (v1), https://arxiv.org/abs/2403.15959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Kernel.Basic

/-!
# Problem Formulation and Temperature Scaling for Set-Valued Intent Prediction

Formalizes Section III (`subtex/formulation2.tex`) and Appendix C (`subtex/appendix.tex`,
lines 182–210) of `arXiv:2403.15959v1` under standard Lean axioms.

## Source correspondence

- `\label{eqn: dynamics}`,
  `\label{eqn: cumulative_loss_constrained}` (`subtex/formulation2.tex:16-46`): `EuclideanState`,
  `JointEuclideanControl`, `stateHistory`, `cumulativeCost`, `IsSafetySatisfied`.
- `\label{eqn: value_function_general}`, `\label{eqn: conditional action selection}`
  (`subtex/formulation2.tex:50-65`): `bellmanValue`, `bellmanValueAt`, `actionValue`,
  `greedyOptimalAction`, `greedyPolicy`, `bellmanValue_eq_ciInf_cumulativeCost`.
- `\label{eqn: intent_softmax}`,
  `\label{Eqn: predicted_action_set}` (`subtex/formulation2.tex:70-110`,
  `subtex/approach.tex:195`): `intentConfidence`, `predictedIntentSet`, `aggregatedActionScore`,
  `intentFilteredActionSet`, `predictedActionSet`, `sorting_ncard_separation`, `rcipDeploy`.
- `\label{Appendix: discussion}`,
  `\label{fig: temp_hypothetical_b}` (`subtex/appendix.tex:182-210`): `tempScaledConfidence`,
  `tempScaledConfidence_const`, `tempScaling_separation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15959

open MeasureTheory PaperLib ProbabilityTheory

/-! ### Dynamic Programming with Intent Uncertainty -/

/-- Canonical `n`-dimensional Euclidean joint state space `ℝ^n`. -/
abbrev EuclideanState (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
/-- Canonical Euclidean joint robot-human control space `ℝ^{m_R} × ℝ^{m_H}`. -/
abbrev JointEuclideanControl (mR mH : ℕ) : Type :=
  EuclideanSpace ℝ (Fin mR) × EuclideanSpace ℝ (Fin mH)

/-- Causal state history prefix `(x_0, …, x_t)` extracted from `xSeq : ℕ → State`. -/
def stateHistory {State : Type*} (xSeq : ℕ → State) (t : ℕ) : Fin (t + 1) → State :=
  fun s ↦ xSeq s.1
lemma stateHistory_def {State : Type*} (xSeq : ℕ → State) (t : ℕ) :
    stateHistory xSeq t = fun s : Fin (t + 1) ↦ xSeq s.1 := by rfl
@[simp] lemma stateHistory_apply {State : Type*} (xSeq : ℕ → State) (t : ℕ) (s : Fin (t + 1)) :
    stateHistory xSeq t s = xSeq s.1 := by rfl

/-- Finite-horizon intent-dependent safety constraint `∀ t, h (x_t, z_t) ≤ 0`. -/
def IsSafetySatisfied {State Z : Type*} (h : State → Z → ℝ) (T : ℕ)
    (xSeq : Fin T → State) (zSeq : Fin T → Z) : Prop := ∀ t : Fin T, h (xSeq t) (zSeq t) ≤ 0
lemma isSafetySatisfied_def {State Z : Type*} (h : State → Z → ℝ) (T : ℕ)
    (xSeq : Fin T → State) (zSeq : Fin T → Z) :
    IsSafetySatisfied h T xSeq zSeq = ∀ t : Fin T, h (xSeq t) (zSeq t) ≤ 0 := by rfl
@[simp] lemma isSafetySatisfied_iff {State Z : Type*} {h : State → Z → ℝ} {T : ℕ}
    {xSeq : Fin T → State} {zSeq : Fin T → Z} :
    IsSafetySatisfied h T xSeq zSeq ↔ ∀ t : Fin T, h (xSeq t) (zSeq t) ≤ 0 := by rfl

section DynamicProgramming
variable {State ActR ActH Z : Type*}
  [MeasurableSpace State] [MeasurableSpace ActH] [MeasurableSpace Z]

/-- Finite-horizon expected cumulative cost over `T` steps from `(x, z)`. -/
noncomputable def cumulativeCost :
    (T : ℕ) → (Fin T → State → ActR × ActH → State) → (Fin T → Kernel (State × Z) Z) →
    (Fin T → Kernel (State × Z) ActH) → (State → ActR × ActH → ℝ) → State → Z →
    (Fin T → State → Z → ActR) → ℝ
  | 0, _, _, _, _, _, _, _ => 0
  | T + 1, f, q, πH, l, x, z, πR =>
      ∫ uH, (l x (πR 0 x z, uH) + ∫ z', cumulativeCost T (Fin.tail f) (Fin.tail q)
        (Fin.tail πH) l (f 0 x (πR 0 x z, uH)) z' (Fin.tail πR) ∂(q 0 (x, z))) ∂(πH 0 (x, z))
@[simp] lemma cumulativeCost_zero (f q πH) (l : State → ActR × ActH → ℝ)
    (x : State) (z : Z) (πR) : cumulativeCost 0 f q πH l x z πR = 0 := by rfl
@[simp] lemma cumulativeCost_succ (T : ℕ) (f q πH) (l : State → ActR × ActH → ℝ)
    (x : State) (z : Z) (πR) : cumulativeCost (T + 1) f q πH l x z πR =
      ∫ uH, (l x (πR 0 x z, uH) + ∫ z', cumulativeCost T (Fin.tail f) (Fin.tail q)
        (Fin.tail πH) l (f 0 x (πR 0 x z, uH)) z' (Fin.tail πR) ∂(q 0 (x, z)))
          ∂(πH 0 (x, z)) := by rfl

/-- Finite-horizon Bellman value function over horizon `T` and nonempty `admActions`. -/
noncomputable def bellmanValue :
    (T : ℕ) → (Fin T → State → ActR × ActH → State) → (Fin T → Kernel (State × Z) Z) →
    (Fin T → Kernel (State × Z) ActH) → (State → ActR × ActH → ℝ) →
    (admActions : Finset ActR) → admActions.Nonempty → State → Z → ℝ
  | 0, _, _, _, _, _, _, _, _ => 0
  | T + 1, f, q, πH, l, admActions, hAdm, x, z =>
      admActions.inf' hAdm fun uR ↦ ∫ uH, (l x (uR, uH) +
        ∫ z', bellmanValue T (Fin.tail f) (Fin.tail q) (Fin.tail πH) l admActions hAdm
          (f 0 x (uR, uH)) z' ∂(q 0 (x, z))) ∂(πH 0 (x, z))
@[simp] lemma bellmanValue_zero (f q πH) (l : State → ActR × ActH → ℝ)
    (admActions : Finset ActR) (hAdm : admActions.Nonempty) (x : State) (z : Z) :
    bellmanValue 0 f q πH l admActions hAdm x z = 0 := by rfl
@[simp] lemma bellmanValue_succ (T : ℕ) (f q πH) (l : State → ActR × ActH → ℝ)
    (admActions : Finset ActR) (hAdm : admActions.Nonempty) (x : State) (z : Z) :
    bellmanValue (T + 1) f q πH l admActions hAdm x z =
      admActions.inf' hAdm fun uR ↦ ∫ uH, (l x (uR, uH) +
        ∫ z', bellmanValue T (Fin.tail f) (Fin.tail q) (Fin.tail πH) l admActions hAdm
          (f 0 x (uR, uH)) z' ∂(q 0 (x, z))) ∂(πH 0 (x, z)) := by rfl

/-- Step-indexed Bellman value-to-go for `k : Fin (T + 1)`. -/
noncomputable def bellmanValueAt :
    {T : ℕ} → (Fin T → State → ActR × ActH → State) → (Fin T → Kernel (State × Z) Z) →
    (Fin T → Kernel (State × Z) ActH) → (State → ActR × ActH → ℝ) →
    (admActions : Finset ActR) → admActions.Nonempty → Fin (T + 1) → State → Z → ℝ
  | 0, _, _, _, _, _, _, _, _, _ => 0
  | T + 1, f, q, πH, l, admActions, hAdm, k, x, z =>
      Fin.cases (bellmanValue (T + 1) f q πH l admActions hAdm x z)
        (fun s ↦ bellmanValueAt (Fin.tail f) (Fin.tail q) (Fin.tail πH) l admActions hAdm s x z) k

/-- Step-indexed intent-conditioned action-value function over horizon `T`. -/
noncomputable def actionValue :
    {T : ℕ} → (Fin T → State → ActR × ActH → State) → (Fin T → Kernel (State × Z) Z) →
    (Fin T → Kernel (State × Z) ActH) → (State → ActR × ActH → ℝ) →
    (admActions : Finset ActR) → admActions.Nonempty → Fin T → State → Z → ActR → ℝ
  | 0, _, _, _, _, _, _, t, _, _, _ => Fin.elim0 t
  | T + 1, f, q, πH, l, admActions, hAdm, t, x, z, uR =>
      Fin.cases (∫ uH, (l x (uR, uH) +
        ∫ z', bellmanValue T (Fin.tail f) (Fin.tail q) (Fin.tail πH) l admActions hAdm
          (f 0 x (uR, uH)) z' ∂(q 0 (x, z))) ∂(πH 0 (x, z)))
        (fun s ↦ actionValue (Fin.tail f) (Fin.tail q) (Fin.tail πH) l admActions hAdm s x z uR) t

section FixedHorizon
variable {T : ℕ} (f : Fin T → State → ActR × ActH → State)
  (q : Fin T → Kernel (State × Z) Z) (πH : Fin T → Kernel (State × Z) ActH)
  (l : State → ActR × ActH → ℝ) (admActions : Finset ActR) (hAdm : admActions.Nonempty)
@[simp] lemma bellmanValueAt_zero_index (x : State) (z : Z) :
    bellmanValueAt f q πH l admActions hAdm 0 x z =
      bellmanValue T f q πH l admActions hAdm x z := by cases T <;> rfl
@[simp] lemma bellmanValueAt_last (x : State) (z : Z) :
    bellmanValueAt f q πH l admActions hAdm (Fin.last T) x z = 0 := by
  induction T with | zero => rfl | succ _ ih => exact ih (Fin.tail f) (Fin.tail q) (Fin.tail πH)

/-- One-step Bellman expectation formula for `actionValue` at any step `t : Fin T`. -/
theorem actionValue_eq_integral (t : Fin T) (x : State) (z : Z) (uR : ActR) :
    actionValue f q πH l admActions hAdm t x z uR =
      ∫ uH, (l x (uR, uH) + ∫ z', bellmanValueAt f q πH l admActions hAdm t.succ
        (f t x (uR, uH)) z' ∂(q t (x, z))) ∂(πH t (x, z)) := by
  induction T with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    refine Fin.cases (by simp only [actionValue, Fin.cases_zero, bellmanValueAt,
      Fin.succ_zero_eq_one]; cases n <;> rfl) (fun s ↦ ?_) t
    simpa only [actionValue, bellmanValueAt, Fin.cases_succ, Fin.tail] using
      ih (Fin.tail f) (Fin.tail q) (Fin.tail πH) s

/-- Bellman optimality equation relating `bellmanValueAt` at `t.castSucc` to `admActions.inf'`. -/
theorem bellmanValueAt_castSucc_eq_inf' (t : Fin T) (x : State) (z : Z) :
    bellmanValueAt f q πH l admActions hAdm t.castSucc x z =
      admActions.inf' hAdm (fun uR ↦ actionValue f q πH l admActions hAdm t x z uR) := by
  induction T with
  | zero => exact Fin.elim0 t
  | succ _ ih =>
    refine Fin.cases rfl (fun s ↦ ?_) t
    simpa only [bellmanValueAt, actionValue, Fin.castSucc_succ, Fin.cases_succ] using
      ih (Fin.tail f) (Fin.tail q) (Fin.tail πH) s

/-- Greedy optimal robot action in `admActions` minimizing `actionValue` at `(t, x, z)`. -/
noncomputable def greedyOptimalAction (t : Fin T) (x : State) (z : Z) : ActR :=
  (admActions.exists_mem_eq_inf' hAdm (actionValue f q πH l admActions hAdm t x z)).choose
lemma greedyOptimalAction_def (t : Fin T) (x : State) (z : Z) :
    greedyOptimalAction f q πH l admActions hAdm t x z = (admActions.exists_mem_eq_inf' hAdm
      (actionValue f q πH l admActions hAdm t x z)).choose := by rfl
@[simp] lemma greedyOptimalAction_mem (t : Fin T) (x : State) (z : Z) :
    greedyOptimalAction f q πH l admActions hAdm t x z ∈ admActions :=
  (admActions.exists_mem_eq_inf' hAdm (actionValue f q πH l admActions hAdm t x z)).choose_spec.1
@[simp] lemma actionValue_greedyOptimalAction_eq_bellmanValueAt (t : Fin T) (x : State) (z : Z) :
    actionValue f q πH l admActions hAdm t x z
        (greedyOptimalAction f q πH l admActions hAdm t x z) =
      bellmanValueAt f q πH l admActions hAdm t.castSucc x z := by
  rw [bellmanValueAt_castSucc_eq_inf']
  exact (admActions.exists_mem_eq_inf' hAdm
    (actionValue f q πH l admActions hAdm t x z)).choose_spec.2.symm

/-- Greedy Markov robot policy selecting `greedyOptimalAction` at every `(t, x, z)`. -/
noncomputable def greedyPolicy : Fin T → State → Z → ActR :=
  fun t x z ↦ greedyOptimalAction f q πH l admActions hAdm t x z
lemma greedyPolicy_def : greedyPolicy f q πH l admActions hAdm =
    fun t x z ↦ greedyOptimalAction f q πH l admActions hAdm t x z := by rfl
@[simp] lemma greedyPolicy_apply (t : Fin T) (x : State) (z : Z) :
    greedyPolicy f q πH l admActions hAdm t x z =
      greedyOptimalAction f q πH l admActions hAdm t x z := by rfl
lemma greedyPolicy_mem_admActions (t : Fin T) (x : State) (z : Z) :
    greedyPolicy f q πH l admActions hAdm t x z ∈ admActions :=
  greedyOptimalAction_mem f q πH l admActions hAdm t x z
end FixedHorizon

lemma actionValue_greedyOptimalAction_eq_bellmanValue {T : ℕ} (f q πH)
    (l : State → ActR × ActH → ℝ) (admActions : Finset ActR) (hAdm : admActions.Nonempty)
    (x : State) (z : Z) : actionValue (T := T + 1) f q πH l admActions hAdm 0 x z
      (greedyOptimalAction f q πH l admActions hAdm 0 x z) =
      bellmanValue (T + 1) f q πH l admActions hAdm x z := by simp

/-- The greedy policy achieves expected cumulative cost identically equal to `bellmanValue`. -/
theorem cumulativeCost_greedyPolicy_eq_bellmanValue (T : ℕ) (f q πH)
    (l : State → ActR × ActH → ℝ) (admActions : Finset ActR) (hAdm : admActions.Nonempty)
    (x : State) (z : Z) :
    cumulativeCost T f q πH l x z (greedyPolicy f q πH l admActions hAdm) =
      bellmanValue T f q πH l admActions hAdm x z := by
  induction T generalizing x z with
  | zero => rfl
  | succ T ih =>
    have htail : Fin.tail (greedyPolicy f q πH l admActions hAdm) =
        greedyPolicy (Fin.tail f) (Fin.tail q) (Fin.tail πH) l admActions hAdm := rfl
    simp only [cumulativeCost_succ, htail, ih]
    exact actionValue_greedyOptimalAction_eq_bellmanValue f q πH l admActions hAdm x z

private lemma integrable_of_finite_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs : s.Finite) (hμ : μ sᶜ = 0) (g : α → ℝ) : Integrable g μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ) ▸ IntegrableOn.of_finite hs

section BellmanOptimality
variable [Finite Z] [MeasurableSingletonClass Z] [MeasurableSingletonClass ActH]
  (T : ℕ) (f : Fin T → State → ActR × ActH → State)
  (q : Fin T → Kernel (State × Z) Z) [hq : ∀ t, IsMarkovKernel (q t)]
  (πH : Fin T → Kernel (State × Z) ActH) [hπH : ∀ t, IsMarkovKernel (πH t)]
  (l : State → ActR × ActH → ℝ) (admActions : Finset ActR) (hAdm : admActions.Nonempty)

/-- Bellman optimality lower bound across all robot policies taking values in `admActions`. -/
theorem bellmanValue_le_cumulativeCost
    (hSupp : ∀ t x z, ∃ s : Set ActH, s.Finite ∧ (πH t (x, z)) sᶜ = 0)
    (πR : Fin T → State → Z → ActR) (hπR : ∀ t x z, πR t x z ∈ admActions) (x : State) (z : Z) :
    bellmanValue T f q πH l admActions hAdm x z ≤ cumulativeCost T f q πH l x z πR := by
  induction T generalizing x z with
  | zero => exact le_rfl
  | succ T ih =>
    rw [bellmanValue_succ, cumulativeCost_succ]
    obtain ⟨s, hsFin, hsNull⟩ := hSupp 0 x z
    refine (admActions.inf'_le _ (hπR 0 x z)).trans (integral_mono
      (integrable_of_finite_support hsFin hsNull _) (integrable_of_finite_support hsFin hsNull _)
      fun uH ↦ add_le_add le_rfl (integral_mono Integrable.of_finite Integrable.of_finite fun z' ↦
        @ih (Fin.tail f) (Fin.tail q) (fun t ↦ hq t.succ) (Fin.tail πH) (fun t ↦ hπH t.succ)
          (fun t ↦ hSupp t.succ) (Fin.tail πR) (fun t ↦ hπR t.succ) (f 0 x (πR 0 x z, uH)) z'))

/-- Bellman optimality theorem: `bellmanValue` equals the infimum `⨅` of `cumulativeCost`. -/
theorem bellmanValue_eq_ciInf_cumulativeCost
    (hSupp : ∀ t x z, ∃ s : Set ActH, s.Finite ∧ (πH t (x, z)) sᶜ = 0) (x : State) (z : Z) :
    bellmanValue T f q πH l admActions hAdm x z =
      ⨅ π : {π : Fin T → State → Z → ActR // ∀ t x' z', π t x' z' ∈ admActions},
        cumulativeCost T f q πH l x z π.1 := by
  let Adm := {π : Fin T → State → Z → ActR // ∀ t x' z', π t x' z' ∈ admActions}
  let πStar : Adm := ⟨greedyPolicy f q πH l admActions hAdm,
    greedyPolicy_mem_admActions f q πH l admActions hAdm⟩
  have _ : Nonempty Adm := ⟨πStar⟩
  have hle : ∀ π : Adm,
      bellmanValue T f q πH l admActions hAdm x z ≤ cumulativeCost T f q πH l x z π.1 :=
    fun π ↦ bellmanValue_le_cumulativeCost T f q πH l admActions hAdm hSupp π.1 π.2 x z
  have hbdd : BddBelow (Set.range fun π : Adm ↦ cumulativeCost T f q πH l x z π.1) :=
    ⟨_, by rintro _ ⟨π, rfl⟩; exact hle π⟩
  exact le_antisymm (le_ciInf hle) ((ciInf_le hbdd πStar).trans_eq
    (cumulativeCost_greedyPolicy_eq_bellmanValue T f q πH l admActions hAdm x z))
end BellmanOptimality
end DynamicProgramming

section PlanarNavigationWitness
private noncomputable def navIntentStep : Kernel (EuclideanState 2 × Fin 2) (Fin 2) :=
  Kernel.deterministic Prod.snd measurable_snd
private noncomputable def navHumanGoal (z : Fin 2) : EuclideanState 2 :=
  if z = 0 then !₂[1, 0] else !₂[0, 1]
private noncomputable def navHumanStep : Kernel (EuclideanState 2 × Fin 2) (EuclideanState 2) :=
  Kernel.deterministic (navHumanGoal ∘ Prod.snd) ((measurable_of_finite _).comp measurable_snd)
private instance : IsMarkovKernel navIntentStep := by unfold navIntentStep; infer_instance
private instance : IsMarkovKernel navHumanStep := by unfold navHumanStep; infer_instance

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` satisfying all Bellman hypotheses. -/
theorem planarNavigation_bellman_witness :
    ∃ (f : Fin 1 → EuclideanState 2 → JointEuclideanControl 2 2 → EuclideanState 2)
      (q : Fin 1 → Kernel (EuclideanState 2 × Fin 2) (Fin 2))
      (πH : Fin 1 → Kernel (EuclideanState 2 × Fin 2) (EuclideanState 2))
      (l : EuclideanState 2 → JointEuclideanControl 2 2 → ℝ) (h : EuclideanState 2 → Fin 2 → ℝ)
      (adm : Finset (EuclideanState 2)) (hAdm : adm.Nonempty) (uGoal : EuclideanState 2),
      (∀ t, IsMarkovKernel (q t)) ∧ (∀ t, IsMarkovKernel (πH t)) ∧
      (∀ t x z, ∃ s : Set (EuclideanState 2), s.Finite ∧ (πH t (x, z)) sᶜ = 0) ∧
      uGoal ∈ adm ∧ bellmanValue 1 f q πH l adm hAdm 0 0 = 0 ∧
      cumulativeCost 1 f q πH l 0 0 (greedyPolicy f q πH l adm hAdm) = 0 ∧
      (∃ πBad, (∀ t x z, πBad t x z ∈ adm) ∧ 0 < cumulativeCost 1 f q πH l 0 0 πBad) ∧
      IsSafetySatisfied h 2 (fun t ↦ Dynamics.stateRollout (fun _ x u ↦ x + u.1 - u.2) 0
        (fun _ ↦ (uGoal, uGoal)) t.1) (fun _ ↦ 0) := by
  classical
  let eX : EuclideanState 2 := !₂[1, 0]; let eY : EuclideanState 2 := !₂[0, 1]
  let adm : Finset (EuclideanState 2) := {eX, eY}
  have hAdm : adm.Nonempty := ⟨eX, Finset.mem_insert_self _ _⟩
  let f : Fin 1 → EuclideanState 2 → JointEuclideanControl 2 2 → EuclideanState 2 :=
    fun _ x u ↦ x + u.1 - u.2
  let l : EuclideanState 2 → JointEuclideanControl 2 2 → ℝ := fun x u ↦ ‖x + u.1 - u.2‖ ^ 2
  have hBel0 : bellmanValue 1 f (fun _ ↦ navIntentStep) (fun _ ↦ navHumanStep) l adm hAdm 0 0 =
      0 := le_antisymm ((adm.inf'_le _ (Finset.mem_insert_self eX _)).trans_eq
        (by simp [eX, l, navHumanStep, navHumanGoal, Kernel.deterministic_apply, integral_dirac]))
      (Finset.le_inf' hAdm _ fun _ _ ↦ integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (by simp))
  refine ⟨f, fun _ ↦ navIntentStep, fun _ ↦ navHumanStep, l, fun x _ ↦ ‖x‖ - 1, adm, hAdm, eX,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ z ↦ ⟨{navHumanGoal z},
      Set.finite_singleton _, by simp [navHumanStep, Kernel.deterministic_apply]⟩,
    Finset.mem_insert_self _ _, hBel0, by rw [cumulativeCost_greedyPolicy_eq_bellmanValue, hBel0],
    ⟨fun _ _ _ ↦ eY, fun _ _ _ ↦ by simp [adm], ?_⟩,
    fun t ↦ by match t with | 0 | 1 => simp⟩
  simp only [cumulativeCost_succ, cumulativeCost_zero, l, navHumanStep, navHumanGoal,
    Kernel.deterministic_apply, Function.comp_apply, ↓reduceIte, integral_dirac, zero_add,
    integral_zero, add_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ by
    have h0 := congrArg (· 0) hEq; norm_num [eX, eY] at h0))
end PlanarNavigationWitness

/-! ### Softmax Intent Prediction and Predicted Action Sets -/

section SoftmaxAndSets
variable {Θ Ctx Z ActR : Type*}

/-- Predicted human-intent set `{z ∈ Z | g θ xBar z ≥ lam}` at confidence threshold `lam`. -/
def predictedIntentSet (g : Θ → Ctx → Z → ℝ) (lam : ℝ) (θ : Θ) (xBar : Ctx) : Set Z :=
  {z : Z | lam ≤ g θ xBar z}
lemma predictedIntentSet_def (g : Θ → Ctx → Z → ℝ) (lam : ℝ) (θ : Θ) (xBar : Ctx) :
    predictedIntentSet g lam θ xBar = {z : Z | lam ≤ g θ xBar z} := by rfl
@[simp] lemma mem_predictedIntentSet_iff {g : Θ → Ctx → Z → ℝ} {lam : ℝ} {θ : Θ} {xBar : Ctx}
    {z : Z} : z ∈ predictedIntentSet g lam θ xBar ↔ lam ≤ g θ xBar z := by rfl
lemma finite_predictedIntentSet [Finite Z] (g : Θ → Ctx → Z → ℝ) (lam : ℝ) (θ : Θ)
    (xBar : Ctx) : (predictedIntentSet g lam θ xBar).Finite := Set.toFinite _

section FintypeZ
variable [Fintype Z]

section IntentConfidence
variable (G : Θ → Ctx → Z → ℝ) (θ : Θ) (xBar : Ctx)
/-- Softmax human-intent confidence score induced on `Z` by logit predictor `G`. -/
noncomputable def intentConfidence (z : Z) : ℝ := Finset.univ.softmax (G θ xBar) z
lemma intentConfidence_def : intentConfidence G θ xBar = Finset.univ.softmax (G θ xBar) := by rfl
@[simp] lemma intentConfidence_apply (z : Z) :
    intentConfidence G θ xBar z = Finset.univ.softmax (G θ xBar) z := by rfl
lemma intentConfidence_eq_div (z : Z) : intentConfidence G θ xBar z =
    Real.exp (G θ xBar z) / ∑ z' : Z, Real.exp (G θ xBar z') := by rfl
lemma intentConfidence_nonneg (z : Z) : 0 ≤ intentConfidence G θ xBar z :=
  Finset.univ.softmax_nonneg (G θ xBar) z
lemma intentConfidence_le_one (z : Z) : intentConfidence G θ xBar z ≤ 1 :=
  Finset.softmax_le_one (G θ xBar) (Finset.mem_univ z)
lemma intentConfidence_pos [Nonempty Z] (z : Z) : 0 < intentConfidence G θ xBar z :=
  Finset.softmax_pos Finset.univ_nonempty (G θ xBar) z
lemma sum_intentConfidence [Nonempty Z] : ∑ z : Z, intentConfidence G θ xBar z = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (G θ xBar)
lemma isSimplexWeightOn_intentConfidence [Nonempty Z] :
    Finset.univ.IsSimplexWeightOn (intentConfidence G θ xBar) :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty (G θ xBar)
end IntentConfidence

section AggScore
variable (g : Θ → Ctx → Z → ℝ) (uStar : Z → ActR) (θ : Θ) (xBar : Ctx)
/-- Action-aggregated confidence score summing `g θ xBar z'` over intents sharing `uStar z`. -/
noncomputable def aggregatedActionScore (z : Z) : ℝ := by
  classical
  exact ∑ z' : Z, if uStar z = uStar z' then g θ xBar z' else 0
lemma aggregatedActionScore_def (z : Z) : aggregatedActionScore g uStar θ xBar z =
    ∑ z' : Z, ({z' : Z | uStar z = uStar z'}).indicator (g θ xBar) z' := by
  classical
  simp [aggregatedActionScore, Set.indicator_apply]
lemma aggregatedActionScore_eq_sum_ite [DecidableEq ActR] (z : Z) :
    aggregatedActionScore g uStar θ xBar z =
      ∑ z' : Z, if uStar z = uStar z' then g θ xBar z' else 0 := by
  simp only [aggregatedActionScore]; congr!
/-- Fiber invariance: intents with equal optimal action have equal `aggregatedActionScore`. -/
theorem aggregatedActionScore_congr_action {z₁ z₂ : Z} (h : uStar z₁ = uStar z₂) :
    aggregatedActionScore g uStar θ xBar z₁ = aggregatedActionScore g uStar θ xBar z₂ := by
  simp only [aggregatedActionScore_def, h]
end AggScore

section ScoreBounds
variable {g : Θ → Ctx → Z → ℝ} (uStar : Z → ActR) {θ : Θ} {xBar : Ctx}
lemma le_aggregatedActionScore (hg : ∀ z', 0 ≤ g θ xBar z') (z : Z) :
    g θ xBar z ≤ aggregatedActionScore g uStar θ xBar z := by
  classical
  rw [aggregatedActionScore_eq_sum_ite]
  calc g θ xBar z = if uStar z = uStar z then g θ xBar z else 0 := by simp
    _ ≤ ∑ z' : Z, if uStar z = uStar z' then g θ xBar z' else 0 :=
      Finset.single_le_sum (f := fun z' ↦ if uStar z = uStar z' then g θ xBar z' else 0)
        (fun z' _ ↦ by split_ifs <;> [exact hg z'; exact le_rfl]) (Finset.mem_univ z)
lemma aggregatedActionScore_nonneg (hg : ∀ z', 0 ≤ g θ xBar z') (z : Z) :
    0 ≤ aggregatedActionScore g uStar θ xBar z :=
  (hg z).trans (le_aggregatedActionScore uStar hg z)
lemma aggregatedActionScore_le_sum (hg : ∀ z', 0 ≤ g θ xBar z') (z : Z) :
    aggregatedActionScore g uStar θ xBar z ≤ ∑ z' : Z, g θ xBar z' := by
  classical
  rw [aggregatedActionScore_eq_sum_ite]
  exact Finset.sum_le_sum fun z' _ ↦ by split_ifs <;> [exact le_rfl; exact hg z']
lemma aggregatedActionScore_le_one (hg : Finset.univ.IsSimplexWeightOn (g θ xBar)) (z : Z) :
    aggregatedActionScore g uStar θ xBar z ≤ 1 :=
  (aggregatedActionScore_le_sum uStar (fun z' ↦ hg.1 z' (Finset.mem_univ z')) z).trans_eq hg.2
end ScoreBounds

lemma aggregatedActionScore_eq_of_injective (g : Θ → Ctx → Z → ℝ) {uStar : Z → ActR}
    (hinj : Function.Injective uStar) (θ : Θ) (xBar : Ctx) (z : Z) :
    aggregatedActionScore g uStar θ xBar z = g θ xBar z := by
  classical
  rw [aggregatedActionScore_eq_sum_ite]; simp [hinj.eq_iff]

section ActionSets
variable (g : Θ → Ctx → Z → ℝ) (uStar : Z → ActR) (lam : ℝ) (θ : Θ) (xBar : Ctx)
/-- Intent-filtered predicted action set (`z ∈ predictedIntentSet` and `lam ≤ score`). -/
def intentFilteredActionSet : Set ActR := {u | ∃ z ∈ predictedIntentSet g lam θ xBar,
  u = uStar z ∧ lam ≤ aggregatedActionScore g uStar θ xBar z}
lemma intentFilteredActionSet_def : intentFilteredActionSet g uStar lam θ xBar =
    {u | ∃ z ∈ predictedIntentSet g lam θ xBar,
      u = uStar z ∧ lam ≤ aggregatedActionScore g uStar θ xBar z} := by rfl
/-- Predicted action set of optimal actions whose `aggregatedActionScore` is at least `lam`. -/
def predictedActionSet : Set ActR :=
  {u | ∃ z : Z, u = uStar z ∧ lam ≤ aggregatedActionScore g uStar θ xBar z}
lemma predictedActionSet_def : predictedActionSet g uStar lam θ xBar =
    {u | ∃ z : Z, u = uStar z ∧ lam ≤ aggregatedActionScore g uStar θ xBar z} := by rfl
lemma intentFilteredActionSet_subset_predictedActionSet :
    intentFilteredActionSet g uStar lam θ xBar ⊆ predictedActionSet g uStar lam θ xBar := by
  rintro u ⟨z, _, rfl, hle⟩; exact ⟨z, rfl, hle⟩
lemma finite_predictedActionSet : (predictedActionSet g uStar lam θ xBar).Finite :=
  (Set.finite_range uStar).subset fun _ ⟨z, heq, _⟩ ↦ ⟨z, heq.symm⟩
lemma finite_intentFilteredActionSet : (intentFilteredActionSet g uStar lam θ xBar).Finite :=
  (finite_predictedActionSet g uStar lam θ xBar).subset
    (intentFilteredActionSet_subset_predictedActionSet g uStar lam θ xBar)
/-- Non-singleton characterization of `1 < (predictedActionSet ...).ncard`. -/
theorem one_lt_ncard_predictedActionSet_iff :
    1 < (predictedActionSet g uStar lam θ xBar).ncard ↔
      ∃ z₁ z₂ : Z, uStar z₁ ≠ uStar z₂ ∧ lam ≤ aggregatedActionScore g uStar θ xBar z₁ ∧
        lam ≤ aggregatedActionScore g uStar θ xBar z₂ := by
  rw [Set.one_lt_ncard_iff (finite_predictedActionSet g uStar lam θ xBar)]
  exact ⟨fun ⟨_, _, ⟨z₁, rfl, h₁⟩, ⟨z₂, rfl, h₂⟩, hne⟩ ↦ ⟨z₁, z₂, hne, h₁, h₂⟩,
    fun ⟨z₁, z₂, hne, h₁, h₂⟩ ↦ ⟨uStar z₁, uStar z₂, ⟨z₁, rfl, h₁⟩, ⟨z₂, rfl, h₂⟩, hne⟩⟩
end ActionSets

section ActionSetMembership
variable {g : Θ → Ctx → Z → ℝ} {uStar : Z → ActR} {lam : ℝ} {θ : Θ} {xBar : Ctx}
@[simp] lemma mem_intentFilteredActionSet_iff {u : ActR} :
    u ∈ intentFilteredActionSet g uStar lam θ xBar ↔ ∃ z ∈ predictedIntentSet g lam θ xBar,
      u = uStar z ∧ lam ≤ aggregatedActionScore g uStar θ xBar z := by rfl
lemma mem_predictedActionSet_iff {u : ActR} : u ∈ predictedActionSet g uStar lam θ xBar ↔
    ∃ z : Z, u = uStar z ∧ lam ≤ aggregatedActionScore g uStar θ xBar z := by rfl
/-- Membership of `uStar z` in `predictedActionSet` iff `lam ≤ aggregatedActionScore`. -/
@[simp] theorem uStar_mem_predictedActionSet_iff {z : Z} :
    uStar z ∈ predictedActionSet g uStar lam θ xBar ↔
      lam ≤ aggregatedActionScore g uStar θ xBar z := by
  rw [mem_predictedActionSet_iff]
  exact ⟨fun ⟨_, heq, hle⟩ ↦ (aggregatedActionScore_congr_action g uStar θ xBar heq).symm ▸ hle,
    fun h ↦ ⟨z, rfl, h⟩⟩
lemma intentFilteredActionSet_eq_image_predictedIntentSet (hg : ∀ z, 0 ≤ g θ xBar z) :
    intentFilteredActionSet g uStar lam θ xBar = uStar '' predictedIntentSet g lam θ xBar := by
  ext u; simp only [mem_intentFilteredActionSet_iff, Set.mem_image, mem_predictedIntentSet_iff]
  exact ⟨fun ⟨z, hz, heq, _⟩ ↦ ⟨z, hz, heq.symm⟩,
    fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, heq.symm, hz.trans (le_aggregatedActionScore uStar hg z)⟩⟩
end ActionSetMembership

lemma intentFilteredActionSet_eq_predictedActionSet_of_injective (g : Θ → Ctx → Z → ℝ)
    {uStar : Z → ActR} (hinj : Function.Injective uStar) (lam : ℝ) (θ : Θ) (xBar : Ctx) :
    intentFilteredActionSet g uStar lam θ xBar = predictedActionSet g uStar lam θ xBar := by
  ext u; simp only [mem_intentFilteredActionSet_iff, mem_predictedActionSet_iff,
    mem_predictedIntentSet_iff, aggregatedActionScore_eq_of_injective g hinj θ xBar]
  exact ⟨fun ⟨z, _, heq, hle⟩ ↦ ⟨z, heq, hle⟩, fun ⟨z, heq, hle⟩ ↦ ⟨z, hle, heq, hle⟩⟩

section Measurability
variable [MeasurableSpace Ctx] {g : Θ → Ctx → Z → ℝ} (uStar : Z → ActR) (lam : ℝ) {θ : Θ}
lemma measurable_intentConfidence {G : Θ → Ctx → Z → ℝ}
    (hG : ∀ z', Measurable (fun xBar ↦ G θ xBar z')) (z : Z) :
    Measurable (fun xBar ↦ intentConfidence G θ xBar z) := by
  simp_rw [intentConfidence_eq_div]; exact (Real.measurable_exp.comp (hG z)).div
    (Finset.measurable_sum Finset.univ fun z' _ ↦ Real.measurable_exp.comp (hG z'))
lemma measurable_aggregatedActionScore (hg : ∀ z', Measurable (fun xBar ↦ g θ xBar z')) (z : Z) :
    Measurable (fun xBar ↦ aggregatedActionScore g uStar θ xBar z) := by
  classical
  simp_rw [aggregatedActionScore_eq_sum_ite]
  refine Finset.measurable_sum Finset.univ fun z' _ ↦ ?_
  by_cases h : uStar z = uStar z' <;> simp [h, hg z', measurable_const]
lemma measurableSet_notMem_predictedActionSet
    (hg : ∀ z', Measurable (fun xBar ↦ g θ xBar z')) (z : Z) :
    MeasurableSet {xBar : Ctx | uStar z ∉ predictedActionSet g uStar lam θ xBar} := by
  simp_rw [uStar_mem_predictedActionSet_iff, not_le]
  exact measurableSet_lt (measurable_aggregatedActionScore uStar hg z) measurable_const
lemma measurableSet_prod_notMem_predictedActionSet [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (hg : ∀ z', Measurable (fun xBar ↦ g θ xBar z')) :
    MeasurableSet {p : Ctx × Z | uStar p.2 ∉ predictedActionSet g uStar lam θ p.1} := by
  convert MeasurableSet.iUnion fun z : Z ↦
    (measurableSet_notMem_predictedActionSet uStar lam hg z).prod (MeasurableSet.singleton z)
      using 1; ext ⟨_, _⟩; simp
lemma measurableSet_one_lt_ncard_predictedActionSet
    (hg : ∀ z', Measurable (fun xBar ↦ g θ xBar z')) :
    MeasurableSet {xBar : Ctx | 1 < (predictedActionSet g uStar lam θ xBar).ncard} := by
  have heq : {xBar : Ctx | 1 < (predictedActionSet g uStar lam θ xBar).ncard} =
      ⋃ z₁ : Z, ⋃ z₂ : Z, {xBar : Ctx | uStar z₁ ≠ uStar z₂ ∧
        lam ≤ aggregatedActionScore g uStar θ xBar z₁ ∧
        lam ≤ aggregatedActionScore g uStar θ xBar z₂} := by
    ext; simp [one_lt_ncard_predictedActionSet_iff]
  rw [heq]; refine MeasurableSet.iUnion fun z₁ ↦ MeasurableSet.iUnion fun z₂ ↦ ?_
  by_cases hne : uStar z₁ = uStar z₂
  · simp [hne]
  · simp only [Ne, hne, not_false_eq_true, true_and]
    exact (measurableSet_le measurable_const (measurable_aggregatedActionScore uStar hg z₁)).inter
      (measurableSet_le measurable_const (measurable_aggregatedActionScore uStar hg z₂))
lemma measurableSet_ncard_predictedActionSet_le_one
    (hg : ∀ z', Measurable (fun xBar ↦ g θ xBar z')) :
    MeasurableSet {xBar : Ctx | (predictedActionSet g uStar lam θ xBar).ncard ≤ 1} := by
  convert (measurableSet_one_lt_ncard_predictedActionSet uStar lam hg).compl using 1; ext; simp
end Measurability
end FintypeZ
end SoftmaxAndSets

/-! #### Many-to-One Sorting Intent-to-Action Separation -/

/-- Four tabletop sorting intents with two synonymous categories sharing a common target bin. -/
inductive SortingIntent where | vegetables | produce | toys | orange deriving DecidableEq
/-- `SortingIntent` is inhabited by `SortingIntent.vegetables`. -/
instance instNonemptySortingIntent : Nonempty SortingIntent := ⟨.vegetables⟩
/-- Finite enumeration of the four `SortingIntent` constructors. -/
instance instFintypeSortingIntent : Fintype SortingIntent where
  elems := {.vegetables, .produce, .toys, .orange}
  complete z := by cases z <;> simp

/-- Planar bin coordinates mapping `vegetables` and `produce` to `!₂[0, 0]`. -/
noncomputable def sortingIntentBin : SortingIntent → EuclideanSpace ℝ (Fin 2)
  | .vegetables | .produce => !₂[0, 0] | .toys => !₂[1, 0] | .orange => !₂[0, 1]
lemma sortingIntentBin_def (z : SortingIntent) : sortingIntentBin z = match z with
    | .vegetables | .produce => !₂[0, 0] | .toys => !₂[1, 0] | .orange => !₂[0, 1] := by rfl
@[simp] lemma sortingIntentBin_vegetables : sortingIntentBin .vegetables = !₂[0, 0] := by rfl
@[simp] lemma sortingIntentBin_produce : sortingIntentBin .produce = !₂[0, 0] := by rfl
@[simp] lemma sortingIntentBin_toys : sortingIntentBin .toys = !₂[1, 0] := by rfl
@[simp] lemma sortingIntentBin_orange : sortingIntentBin .orange = !₂[0, 1] := by rfl

/-- Under uniform softmax confidence at `1 / 4`, `predictedIntentSet` has `4` intents while
`intentFilteredActionSet` and `predictedActionSet` collapse to `3` distinct bin actions. -/
theorem sorting_ncard_separation :
    let g : Unit → Unit → SortingIntent → ℝ := intentConfidence (fun _ _ _ ↦ 0)
    (predictedIntentSet g (1 / 4) () ()).ncard = 4 ∧
      (intentFilteredActionSet g sortingIntentBin (1 / 4) () ()).ncard = 3 ∧
      (predictedActionSet g sortingIntentBin (1 / 4) () ()).ncard = 3 := by
  intro g
  have hcard : (Finset.univ : Finset SortingIntent).card = 4 := by
    rw [show (Finset.univ : Finset SortingIntent) = {.vegetables, .produce, .toys, .orange} by
      ext z; cases z <;> simp]; simp
  have hg : ∀ z : SortingIntent, g () () z = 1 / 4 := fun z ↦ by
    have hc := Finset.softmax_const (s := (Finset.univ : Finset SortingIntent))
      Finset.univ_nonempty 0 z
    rw [hcard] at hc; simpa [g, intentConfidence, one_div] using hc
  have hint : predictedIntentSet g (1 / 4) () () = Set.univ := by ext z; simp [hg z]
  have hfilt : intentFilteredActionSet g sortingIntentBin (1 / 4) () () =
      ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [intentFilteredActionSet_eq_image_predictedIntentSet (fun z ↦ by linarith [hg z]), hint]
    ext u; simp only [Set.image_univ, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨z, rfl⟩; cases z <;> simp, by
      rintro (rfl | rfl | rfl); exacts [⟨.vegetables, rfl⟩, ⟨.toys, rfl⟩, ⟨.orange, rfl⟩]⟩
  have hpred : predictedActionSet g sortingIntentBin (1 / 4) () () =
      ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    Set.Subset.antisymm (by rintro u ⟨z, rfl, _⟩; cases z <;> simp)
      (hfilt ▸ intentFilteredActionSet_subset_predictedActionSet g sortingIntentBin (1 / 4) () ())
  have hcard3 : ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨!₂[0, 0], !₂[1, 0], !₂[0, 1],
      fun h ↦ by have h0 := congrArg (· 0) h; norm_num at h0,
      fun h ↦ by have h1 := congrArg (· 1) h; norm_num at h1,
      fun h ↦ by have h0 := congrArg (· 0) h; norm_num at h0, rfl⟩
  exact ⟨by rw [hint, ← Finset.coe_univ, Set.ncard_coe_finset, hcard],
    hfilt ▸ hcard3, hpred ▸ hcard3⟩

/-! ### RCIP Policy Deployment -/

/-- Outcome of deploying the set-valued interactive robot policy on a predicted action set. -/
inductive RCIPDeployment (ActR : Type*) where
  | autonomous (u : ActR) | humanHelp (u : ActR) | failed

section Deployment
variable {Z ActR : Type*}
/-- Action actuated by `RCIPDeployment`, or `none` when the predicted set is empty. -/
def RCIPDeployment.executedAction? : RCIPDeployment ActR → Option ActR
  | .autonomous u | .humanHelp u => some u | .failed => none
lemma RCIPDeployment.executedAction?_def (d : RCIPDeployment ActR) : d.executedAction? =
    match d with | .autonomous u | .humanHelp u => some u | .failed => none := by rfl
@[simp] lemma RCIPDeployment.executedAction?_autonomous (u : ActR) :
    (RCIPDeployment.autonomous u).executedAction? = some u := by rfl
@[simp] lemma RCIPDeployment.executedAction?_humanHelp (u : ActR) :
    (RCIPDeployment.humanHelp u).executedAction? = some u := by rfl
@[simp] lemma RCIPDeployment.executedAction?_failed :
    (RCIPDeployment.failed : RCIPDeployment ActR).executedAction? = none := by rfl

/-- Set-valued deployment policy: autonomous on singleton, fail on `∅`, else human help. -/
noncomputable def rcipDeploy (uStar : Z → ActR) (predSet : Set ActR) (zTrue : Z) :
    RCIPDeployment ActR := by
  classical
  exact if h1 : ∃ u, predSet = {u} then .autonomous h1.choose
    else if predSet = ∅ then .failed else .humanHelp (uStar zTrue)
lemma rcipDeploy_def (uStar : Z → ActR) (predSet : Set ActR) (zTrue : Z) :
    rcipDeploy uStar predSet zTrue = by
      classical
      exact if h1 : ∃ u, predSet = {u} then .autonomous h1.choose
        else if predSet = ∅ then .failed else .humanHelp (uStar zTrue) := by rfl
@[simp] lemma rcipDeploy_singleton (uStar : Z → ActR) (u : ActR) (zTrue : Z) :
    rcipDeploy uStar {u} zTrue = .autonomous u := by
  classical
  have h1 : ∃ u', ({u} : Set ActR) = {u'} := ⟨u, rfl⟩
  exact (by simp [rcipDeploy] : rcipDeploy uStar {u} zTrue = .autonomous h1.choose).trans
    (congrArg RCIPDeployment.autonomous
      (Set.mem_singleton_iff.mp (h1.choose_spec ▸ Set.mem_singleton u)).symm)
@[simp] lemma rcipDeploy_empty (uStar : Z → ActR) (zTrue : Z) :
    rcipDeploy uStar (∅ : Set ActR) zTrue = .failed := by
  classical
  simp [rcipDeploy]
lemma rcipDeploy_of_nontrivial (uStar : Z → ActR) {predSet : Set ActR} (hne : predSet.Nonempty)
    (hns : ∀ u, predSet ≠ {u}) (zTrue : Z) :
    rcipDeploy uStar predSet zTrue = .humanHelp (uStar zTrue) := by
  classical
  simp [rcipDeploy, hns, hne.ne_empty]
lemma rcipDeploy_of_one_lt_ncard (uStar : Z → ActR) {predSet : Set ActR} (hfin : predSet.Finite)
    (hcard : 1 < predSet.ncard) (zTrue : Z) :
    rcipDeploy uStar predSet zTrue = .humanHelp (uStar zTrue) :=
  rcipDeploy_of_nontrivial uStar ((Set.ncard_pos hfin).mp (zero_lt_one.trans hcard))
    (fun u hu ↦ by simp [hu] at hcard) zTrue
/-- Coverage `uStar zTrue ∈ predSet` guarantees `rcipDeploy` actuates `some (uStar zTrue)`. -/
theorem executedAction?_rcipDeploy_of_mem {uStar : Z → ActR} {predSet : Set ActR} {zTrue : Z}
    (hmem : uStar zTrue ∈ predSet) :
    (rcipDeploy uStar predSet zTrue).executedAction? = some (uStar zTrue) := by
  classical
  by_cases h1 : ∃ u, predSet = {u}
  · obtain ⟨u, rfl⟩ := h1; simp [Set.mem_singleton_iff.mp hmem]
  · simp [rcipDeploy_of_nontrivial uStar ⟨uStar zTrue, hmem⟩ (fun u hu ↦ h1 ⟨u, hu⟩)]
/-- For finite `predSet`, `rcipDeploy` fails to actuate `uStar zTrue` iff `uStar zTrue ∉ predSet`
and `predSet.ncard ≤ 1`. -/
theorem executedAction?_rcipDeploy_ne_some_iff {uStar : Z → ActR} {predSet : Set ActR}
    (hfin : predSet.Finite) {zTrue : Z} :
    (rcipDeploy uStar predSet zTrue).executedAction? ≠ some (uStar zTrue) ↔
      uStar zTrue ∉ predSet ∧ predSet.ncard ≤ 1 := by
  refine ⟨fun hexec ↦ ⟨fun hmem ↦ hexec (executedAction?_rcipDeploy_of_mem hmem), ?_⟩, ?_⟩
  · by_contra hgt; exact hexec (by simp [rcipDeploy_of_one_lt_ncard uStar hfin (not_le.mp hgt)])
  · rintro ⟨hnot, hle⟩; rcases (Set.ncard_le_one_iff_eq hfin).mp hle with rfl | ⟨u, rfl⟩
    · simp
    · rintro h; exact hnot (by simpa [eq_comm] using h)
end Deployment

/-! ### Temperature Scaling Separation -/

section TempScaling
variable {Ctx Z : Type*} [Fintype Z]
/-- Temperature-rescaled softmax intent confidence over `Z`. -/
noncomputable def tempScaledConfidence (G : Ctx → Z → ℝ) (temp : ℝ) (xBar : Ctx) (z : Z) : ℝ :=
  Finset.univ.softmax (fun z' ↦ G xBar z' / temp) z
lemma tempScaledConfidence_def (G : Ctx → Z → ℝ) (temp : ℝ) (xBar : Ctx) (z : Z) :
    tempScaledConfidence G temp xBar z =
      Finset.univ.softmax (fun z' ↦ G xBar z' / temp) z := by rfl
@[simp] lemma tempScaledConfidence_eq_intentConfidence (G : Ctx → Z → ℝ) (temp : ℝ)
    (xBar : Ctx) (z : Z) : tempScaledConfidence G temp xBar z =
      intentConfidence (fun τ x z' ↦ G x z' / τ) temp xBar z := by rfl
/-- Constant logits yield the uniform confidence `(Fintype.card Z : ℝ)⁻¹` at every temperature. -/
theorem tempScaledConfidence_const [Nonempty Z] (c temp : ℝ) (xBar : Ctx) (z : Z) :
    tempScaledConfidence (fun _ _ ↦ c) temp xBar z = (Fintype.card Z : ℝ)⁻¹ := by
  simpa [tempScaledConfidence_def] using
    Finset.softmax_const (s := (Finset.univ : Finset Z)) Finset.univ_nonempty (c / temp) z
end TempScaling
/-- Two-scenario, three-intent logit model for temperature-rescaling separation. -/
noncomputable def tempScalingLogits : Fin 2 → Fin 3 → ℝ
  | 0 => ![0, 2 * Real.log (1 / 2), 2 * Real.log (3 / 2)]
  | 1 => ![2 * Real.log 4, 2 * Real.log (5 / 2), 2 * Real.log (1 / 2)]
lemma tempScalingLogits_def (s : Fin 2) : tempScalingLogits s = match s with
    | 0 => ![0, 2 * Real.log (1 / 2), 2 * Real.log (3 / 2)]
    | 1 => ![2 * Real.log 4, 2 * Real.log (5 / 2), 2 * Real.log (1 / 2)] := by rfl
/-- Pairwise distinct planar robot actions associated with the three intents `Fin 3`. -/
noncomputable def tempScalingActions : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0] | 1 => !₂[0, 1] | 2 => !₂[-1, 0]
lemma tempScalingActions_def (z : Fin 3) : tempScalingActions z = match z with
    | 0 => !₂[1, 0] | 1 => !₂[0, 1] | 2 => !₂[-1, 0] := by rfl
lemma injective_tempScalingActions : Function.Injective tempScalingActions := by
  intro i j hij; match i, j with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 | 0, 2 | 1, 0 | 2, 0 =>
    exfalso; have h0 := congrArg (· 0) hij; norm_num [tempScalingActions] at h0
  | 1, 2 | 2, 1 => exfalso; have h1 := congrArg (· 1) hij; norm_num [tempScalingActions] at h1
private lemma exp_2log {x : ℝ} (hx : 0 < x) : Real.exp (2 * Real.log x) = x ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log hx, sq]
private lemma exp_2log_half {x : ℝ} (hx : 0 < x) : Real.exp (2 * Real.log x / 2) = x := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.exp_log hx]

private lemma tempScaledConfidence_vals :
    let c := tempScaledConfidence tempScalingLogits
    (c 2 0 0 = 1 / 3 ∧ c 2 0 2 = 1 / 2 ∧ c 2 1 0 = 4 / 7 ∧ c 2 1 1 = 5 / 14) ∧
      (c 1 0 0 = 2 / 7 ∧ c 1 0 2 = 9 / 14 ∧ c 1 1 0 = 32 / 45 ∧ c 1 1 1 = 5 / 18 ∧
        c 1 1 2 = 1 / 90) := by
  dsimp only
  have hv20 : (![0, 2 * Real.log (1 / 2), 2 * Real.log (3 / 2)] : Fin 3 → ℝ) 2 =
      2 * Real.log (3 / 2) := rfl
  have hv21 : (![2 * Real.log 4, 2 * Real.log (5 / 2), 2 * Real.log (1 / 2)] : Fin 3 → ℝ) 2 =
      2 * Real.log (1 / 2) := rfl
  simp only [tempScaledConfidence_def, Finset.softmax_apply, Fin.sum_univ_three,
    tempScalingLogits, div_one, Matrix.cons_val_zero, Matrix.cons_val_one, hv20, hv21, zero_div,
    Real.exp_zero, exp_2log_half (by norm_num : (0 : ℝ) < 1 / 2),
    exp_2log_half (by norm_num : (0 : ℝ) < 3 / 2), exp_2log_half (by norm_num : (0 : ℝ) < 4),
    exp_2log_half (by norm_num : (0 : ℝ) < 5 / 2), exp_2log (by norm_num : (0 : ℝ) < 1 / 2),
    exp_2log (by norm_num : (0 : ℝ) < 3 / 2), exp_2log (by norm_num : (0 : ℝ) < 4),
    exp_2log (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num

/-- Temperature-rescaling separation (`100%` help at `temp = 2` vs `50%` help at `temp = 1`). -/
theorem tempScaling_separation :
    let g := tempScaledConfidence tempScalingLogits
    (∀ s : Fin 2, tempScalingActions 0 ∈ predictedActionSet g tempScalingActions (1 / 3) 2 s) ∧
      (∀ lam : ℝ,
        (∀ s : Fin 2, tempScalingActions 0 ∈ predictedActionSet g tempScalingActions lam 2 s) →
        ∀ s : Fin 2, 1 < (predictedActionSet g tempScalingActions lam 2 s).ncard) ∧
      (∀ s : Fin 2, tempScalingActions 0 ∈ predictedActionSet g tempScalingActions (2 / 7) 1 s) ∧
      1 < (predictedActionSet g tempScalingActions (2 / 7) 1 0).ncard ∧
      predictedActionSet g tempScalingActions (2 / 7) 1 1 = {tempScalingActions 0} ∧
      (predictedActionSet g tempScalingActions (2 / 7) 1 1).ncard = 1 := by
  dsimp only
  obtain ⟨⟨h2_00, h2_02, h2_10, h2_11⟩, ⟨h1_00, h1_02, h1_10, h1_11, h1_12⟩⟩ :=
    tempScaledConfidence_vals
  have hinj := injective_tempScalingActions
  have hagg : ∀ temp s z,
      aggregatedActionScore (tempScaledConfidence tempScalingLogits) tempScalingActions temp s z =
        tempScaledConfidence tempScalingLogits temp s z :=
    fun temp s z ↦ aggregatedActionScore_eq_of_injective _ hinj temp s z
  have hsing : predictedActionSet (tempScaledConfidence tempScalingLogits)
      tempScalingActions (2 / 7) 1 1 = {tempScalingActions 0} := by
    ext u; simp only [mem_predictedActionSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨z, hu, hle⟩ ↦ ?_, fun hu ↦ ⟨0, hu, by rw [hagg, h1_10]; norm_num⟩⟩
    rw [hu]; rw [hagg] at hle
    match z with | 0 => rfl | 1 => exfalso; linarith [h1_11] | 2 => exfalso; linarith [h1_12]
  refine ⟨fun s ↦ ?_, fun lam hcov s ↦ ?_, fun s ↦ ?_, ?_, hsing,
    by rw [hsing, Set.ncard_singleton]⟩
  · rw [uStar_mem_predictedActionSet_iff, hagg]; match s with | 0 => linarith | 1 => linarith
  · have hlam : lam ≤ 1 / 3 := by
      have h0 := hcov 0; rwa [uStar_mem_predictedActionSet_iff, hagg, h2_00] at h0
    rw [one_lt_ncard_predictedActionSet_iff]; match s with
    | 0 => exact ⟨0, 2, fun h ↦ absurd (hinj h) (by decide), by linarith [hagg 2 0 0],
        by linarith [hagg 2 0 2]⟩
    | 1 => exact ⟨0, 1, fun h ↦ absurd (hinj h) (by decide), by linarith [hagg 2 1 0],
        by linarith [hagg 2 1 1]⟩
  · rw [uStar_mem_predictedActionSet_iff, hagg]; match s with | 0 => linarith | 1 => linarith
  · rw [one_lt_ncard_predictedActionSet_iff]
    exact ⟨0, 2, fun h ↦ absurd (hinj h) (by decide), by linarith [hagg 1 0 0],
      by linarith [hagg 1 0 2]⟩

end Papers.arxiv_2403_15959
