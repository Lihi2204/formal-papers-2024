module

public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic Graphical Model Formulation for Predictive Digital Twins

Formalization of Section 2 (`\label{sec:pgm}`) of *Adaptive planning for risk-aware predictive
digital twins* (`arXiv:2407.20490`, Marco Tezzele, Steven Carr, Ufuk Topcu, and Karen E. Willcox):
finite MDPs, argmax action selection, finite-horizon trajectory and reward laws with the exact
Markov property, the unrolled dynamic Bayesian network uniting data assimilation and prediction,
exact conditional factorizations and ancestral assimilation marginalization via
`PaperLib.Probability.GraphicalModel.BayesianNetwork`, policy-induced belief propagation, and a
nontrivial intended-domain witness. Following standard DBN conventions, the $t = 0$ dynamics factor
is the prior $p(D_0)$, actions at step $t$ condition on $S_t$ ($U_t \sim \pi_t(S_t)$), and arcs
$D_t \to O_t$ match $\phi_t^{\mathrm{data}} = p(O_t = o_t \mid D_t)$.

## Main declarations
- `exists_argmax_action`, `argmaxAction`, `le_apply_argmaxAction`, `argmaxAction_pure`
- `discreteEventProb`, `finiteHorizonTrajDist`, `isProbDist_finiteHorizonTrajDist`,
  `finiteHorizonTrajDist_cond_stateAction`, `finiteHorizonTrajDist_markov_property`,
  `finiteHorizonTrajRewardDist`, `isProbDist_finiteHorizonTrajRewardDist`
- `DTNode`, `dtNodeEquivSum`, `DTNodeVal`, `dtPredictionDigraph`, `dtNodeRank`,
  `isAcyclic_dtPredictionDigraph`, `dtAssimilationSet`, `isAncestral_dtAssimilationSet`, `dtObsSet`
- `dtPredictionCPT`, `isCondProbTableFamily_dtPredictionCPT`, `dtPredictionJointDist`,
  `isProbDist_dtPredictionJointDist`, `hasBayesianFactorization_dtPredictionJointDist`,
  `isDirectedGlobalMarkov_dtPredictionJointDist`, `isDirectedLocalMarkov_dtPredictionJointDist`
- `dtDataFactor`, `dtDynamicsFactor`, `dtRewardFactor`, `dtStepFactor`, `dtControlFactor`,
  `dtPredictionJointDist_eq_prod`, `dtPredictionCondDist_proportional`,
  `sum_dtPredictionCondDist_eq_one`, `dtAssimilationMarginal_eq_prod`,
  `dtAssimilationCondDist_proportional`
- `policyTransitionMatrix`, `isProbDist_policyTransitionMatrix_row`, `beliefPropagateStep`,
  `isProbDist_beliefPropagateStep`, `beliefPropagate`, `isProbDist_beliefPropagate`,
  `sum_dtControlFactor_mul_dtStepFactor_eq_policyTransitionMatrix`
- `exists_nontrivial_digitalTwinPGM_witness`

## Source correspondence
Source: `main_with_bib.tex`, Section `\label{sec:pgm}`
(lines 108–192), `figures/digital_twin_graph.tex` (`\label{fig:digital_twin_graph}`), and
`figures/prediction_graph.tex` (`\label{fig:prediction_graph}`):
- Eqs. (1)–(3) (lines 128–145): `finiteHorizonTrajDist`, `isProbDist_finiteHorizonTrajDist`,
  `finiteHorizonTrajRewardDist`, `isProbDist_finiteHorizonTrajRewardDist`, `exists_argmax_action`,
  `argmaxAction`, `le_apply_argmaxAction`, `toReal_le_toReal_argmaxAction`, `argmaxAction_pure`.
- Eq. (4) (lines 145–151): `finiteHorizonTrajDist_cond_stateAction`,
  `finiteHorizonTrajDist_markov_property`.
- Fig. `\label{fig:digital_twin_graph}`, Eq. `\label{eq:factorization_graph}`, Eqs. (5)–(7)
  (lines 154–171): `DTNode`, `dtPredictionDigraph`, `dtAssimilationSet`,
  `isAncestral_dtAssimilationSet`, `dtDataFactor`, `dtDynamicsFactor`, `dtRewardFactor`,
  `dtAssimilationMarginal_eq_prod`, `dtAssimilationCondDist_proportional`.
- Fig. `\label{fig:prediction_graph}` and belief propagation (lines 172–182):
  `policyTransitionMatrix`, `isProbDist_policyTransitionMatrix_row`, `beliefPropagateStep`,
  `isProbDist_beliefPropagateStep`, `beliefPropagate`, `isProbDist_beliefPropagate`,
  `sum_dtControlFactor_mul_dtStepFactor_eq_policyTransitionMatrix`.
- Eq. `\label{eq:factorization_pred}` (lines 183–192): `isAcyclic_dtPredictionDigraph`,
  `dtPredictionCPT`, `isCondProbTableFamily_dtPredictionCPT`, `dtPredictionJointDist`,
  `isProbDist_dtPredictionJointDist`, `hasBayesianFactorization_dtPredictionJointDist`,
  `isDirectedGlobalMarkov_dtPredictionJointDist`, `isDirectedLocalMarkov_dtPredictionJointDist`,
  `dtStepFactor`, `dtControlFactor`, `dtPredictionJointDist_eq_prod`,
  `dtPredictionCondDist_proportional`, `sum_dtPredictionCondDist_eq_one`.
-/

@[expose] public section
open scoped BigOperators ENNReal
open ProbabilityTheory
namespace Papers.arxiv_2407_20490
universe u

/-! ### 1. Finite MDP Policies, Argmax Action Selection, and Markov Property -/

section ArgmaxAction
variable {S A : Type*} [Finite A] [Nonempty A]
/-- On a finite nonempty action space `A`, every policy `π : S → PMF A` attains a maximum. -/
theorem exists_argmax_action (π : S → PMF A) (s : S) : ∃ uStar : A, ∀ u : A, π s u ≤ π s uStar := by
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨uStar, -, hmax⟩ := Finset.exists_max_image Finset.univ (π s) Finset.univ_nonempty
  exact ⟨uStar, fun u ↦ hmax u (Finset.mem_univ u)⟩
/-- Greedy action `argmax_{u ∈ A} π(s, u)` selected from `π : S → PMF A` at state `s`. -/
noncomputable def argmaxAction (π : S → PMF A) (s : S) : A := (exists_argmax_action π s).choose
/-- Definitional equality for `argmaxAction`. -/
lemma argmaxAction_def (π : S → PMF A) (s : S) :
    argmaxAction π s = (exists_argmax_action π s).choose := rfl
/-- `argmaxAction π s` maximizes `π s u` over all actions `u : A`. -/
theorem le_apply_argmaxAction (π : S → PMF A) (s : S) (u : A) :
    π s u ≤ π s (argmaxAction π s) := (exists_argmax_action π s).choose_spec u
/-- Real-valued maximality of `argmaxAction π s` over all actions `u : A`. -/
theorem toReal_le_toReal_argmaxAction (π : S → PMF A) (s : S) (u : A) :
    (π s u).toReal ≤ (π s (argmaxAction π s)).toReal :=
  ENNReal.toReal_mono (PMF.apply_ne_top (π s) _) (le_apply_argmaxAction π s u)
/-- For any policy deterministic at `s` (`π s = PMF.pure u₀`), `argmaxAction π s` equals `u₀`. -/
theorem argmaxAction_pure (π : S → PMF A) (s : S) (u₀ : A) (hπ : π s = PMF.pure u₀) :
    argmaxAction π s = u₀ := by
  by_contra hne; have hle := le_apply_argmaxAction π s u₀
  rw [hπ, PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ hne] at hle
  exact not_le_of_gt zero_lt_one hle
@[simp] theorem argmaxAction_const_pure (u₀ : A) (s : S) :
    argmaxAction (fun _ : S ↦ PMF.pure u₀) s = u₀ := argmaxAction_pure _ s u₀ rfl
end ArgmaxAction

section DiscreteEventProb
variable {X : Type*} [Fintype X]
/-- Total weight assigned by `p : X → ℝ` on a finite type `X` to an event `E : Set X`. -/
noncomputable def discreteEventProb (p : X → ℝ) (E : Set X) : ℝ := by
  classical exact ∑ x : X, if x ∈ E then p x else 0
/-- Definitional equality for `discreteEventProb`. -/
lemma discreteEventProb_def (p : X → ℝ) (E : Set X) :
    discreteEventProb p E = (by classical exact ∑ x : X, if x ∈ E then p x else 0) := rfl
/-- Decidable finite-sum formula for `discreteEventProb p E`. -/
lemma discreteEventProb_eq_sum (p : X → ℝ) (E : Set X) [DecidablePred (· ∈ E)] :
    discreteEventProb p E = ∑ x : X, if x ∈ E then p x else 0 := by
  classical exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ E <;> simp [hx]
@[simp, grind =] lemma discreteEventProb_univ (p : X → ℝ) :
    discreteEventProb p Set.univ = ∑ x : X, p x := by rw [discreteEventProb_eq_sum]; simp
/-- For pointwise nonnegative `p`, `discreteEventProb p` is monotone under set inclusion. -/
lemma discreteEventProb_mono {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {E₁ E₂ : Set X} (h : E₁ ⊆ E₂) :
    discreteEventProb p E₁ ≤ discreteEventProb p E₂ := by
  classical rw [discreteEventProb_eq_sum, discreteEventProb_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ E₁
  · simp [hx, h hx]
  · simp only [hx, ↓reduceIte]; split_ifs <;> [exact hp x; exact le_rfl]
end DiscreteEventProb

section FiniteHorizonMDP
variable {S A RVal : Type*}
/-- Finite-horizon joint trajectory distribution on `(Fin (T + 1) → S) × (Fin T → A)` induced by
initial distribution `μ₀`, transition kernel `P`, and time-dependent policies `π`. -/
noncomputable def finiteHorizonTrajDist {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (π : Fin T → S → PMF A) (τ : (Fin (T + 1) → S) × (Fin T → A)) : ℝ :=
  (μ₀ (τ.1 0)).toReal * ∏ t : Fin T, (π t (τ.1 t.castSucc) (τ.2 t)).toReal *
    (P (τ.1 t.castSucc) (τ.2 t) (τ.1 t.succ)).toReal
/-- Definitional equality for `finiteHorizonTrajDist`. -/
lemma finiteHorizonTrajDist_def {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S) (π : Fin T → S → PMF A) :
    finiteHorizonTrajDist μ₀ P π = fun τ ↦ (μ₀ (τ.1 0)).toReal * ∏ t : Fin T,
      (π t (τ.1 t.castSucc) (τ.2 t)).toReal * (P (τ.1 t.castSucc) (τ.2 t) (τ.1 t.succ)).toReal :=
  rfl
@[simp, grind =] lemma finiteHorizonTrajDist_apply {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (π : Fin T → S → PMF A) (s : Fin (T + 1) → S) (u : Fin T → A) :
    finiteHorizonTrajDist μ₀ P π (s, u) = (μ₀ (s 0)).toReal * ∏ t : Fin T,
      (π t (s t.castSucc) (u t)).toReal * (P (s t.castSucc) (u t) (s t.succ)).toReal := rfl
/-- `finiteHorizonTrajDist` is pointwise nonnegative. -/
theorem finiteHorizonTrajDist_nonneg {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (π : Fin T → S → PMF A) (τ : (Fin (T + 1) → S) × (Fin T → A)) :
    0 ≤ finiteHorizonTrajDist μ₀ P π τ :=
  mul_nonneg ENNReal.toReal_nonneg <|
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
/-- Cylinder event of trajectories matching `(s, u)` on states `0..t` and actions `0..t`. -/
def trajHistoryEvent {T : ℕ} (t : Fin T) (s : Fin (T + 1) → S) (u : Fin T → A) :
    Set ((Fin (T + 1) → S) × (Fin T → A)) :=
  {τ | (∀ i : Fin (T + 1), i.val ≤ t.val → τ.1 i = s i) ∧
    (∀ j : Fin T, j.val ≤ t.val → τ.2 j = u j)}
/-- Definitional equality for `trajHistoryEvent`. -/
lemma trajHistoryEvent_def {T : ℕ} (t : Fin T) (s : Fin (T + 1) → S) (u : Fin T → A) :
    trajHistoryEvent t s u = {τ | (∀ i : Fin (T + 1), i.val ≤ t.val → τ.1 i = s i) ∧
      (∀ j : Fin T, j.val ≤ t.val → τ.2 j = u j)} := rfl
@[simp, grind =] lemma mem_trajHistoryEvent_iff {T : ℕ} {t : Fin T} {s : Fin (T + 1) → S}
    {u : Fin T → A} {τ : (Fin (T + 1) → S) × (Fin T → A)} :
    τ ∈ trajHistoryEvent t s u ↔ (∀ i : Fin (T + 1), i.val ≤ t.val → τ.1 i = s i) ∧
      (∀ j : Fin T, j.val ≤ t.val → τ.2 j = u j) := Iff.rfl
/-- Event that the next state `S_{t + 1}` equals `s'`. -/
def trajNextStateEvent (A : Type*) {T : ℕ} (t : Fin T) (s' : S) :
    Set ((Fin (T + 1) → S) × (Fin T → A)) := {τ | τ.1 t.succ = s'}
/-- Definitional equality for `trajNextStateEvent`. -/
lemma trajNextStateEvent_def (A : Type*) {T : ℕ} (t : Fin T) (s' : S) :
    trajNextStateEvent A t s' = {τ | τ.1 t.succ = s'} := rfl
@[simp, grind =] lemma mem_trajNextStateEvent_iff {T : ℕ} {t : Fin T} {s' : S}
    {τ : (Fin (T + 1) → S) × (Fin T → A)} :
    τ ∈ trajNextStateEvent A t s' ↔ τ.1 t.succ = s' := Iff.rfl
/-- Event that at step `t`, the current state is `st` and the chosen action is `ut`. -/
def trajStateActionEvent {T : ℕ} (t : Fin T) (st : S) (ut : A) :
    Set ((Fin (T + 1) → S) × (Fin T → A)) := {τ | τ.1 t.castSucc = st ∧ τ.2 t = ut}
/-- Definitional equality for `trajStateActionEvent`. -/
lemma trajStateActionEvent_def {T : ℕ} (t : Fin T) (st : S) (ut : A) :
    trajStateActionEvent t st ut = {τ | τ.1 t.castSucc = st ∧ τ.2 t = ut} := rfl
@[simp, grind =] lemma mem_trajStateActionEvent_iff {T : ℕ} {t : Fin T} {st : S} {ut : A}
    {τ : (Fin (T + 1) → S) × (Fin T → A)} :
    τ ∈ trajStateActionEvent t st ut ↔ τ.1 t.castSucc = st ∧ τ.2 t = ut := Iff.rfl

private def trajSnocEquiv (T : ℕ) :
    ((Fin (T + 2) → S) × (Fin (T + 1) → A)) ≃ (((Fin (T + 1) → S) × (Fin T → A)) × A × S) where
  toFun τ := ((Fin.init τ.1, Fin.init τ.2), τ.2 (Fin.last T), τ.1 (Fin.last (T + 1)))
  invFun q := (Fin.snoc q.1.1 q.2.2, Fin.snoc q.1.2 q.2.1)
  left_inv τ := Prod.ext (Fin.snoc_init_self τ.1) (Fin.snoc_init_self τ.2)
  right_inv := fun ⟨⟨s, u⟩, a, s'⟩ ↦
    Prod.ext (Prod.ext (Fin.init_snoc (α := fun _ ↦ S) s' s) (Fin.init_snoc (α := fun _ ↦ A) a u))
      (Prod.ext (Fin.snoc_last (α := fun _ ↦ A) a u) (Fin.snoc_last (α := fun _ ↦ S) s' s))

private lemma finiteHorizonTrajDist_snoc {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (π : Fin (T + 1) → S → PMF A) (s : Fin (T + 1) → S) (u : Fin T → A) (a : A) (s' : S) :
    finiteHorizonTrajDist μ₀ P π
        (Fin.snoc (α := fun _ ↦ S) s s', Fin.snoc (α := fun _ ↦ A) u a) =
      finiteHorizonTrajDist μ₀ P (fun t ↦ π t.castSucc) (s, u) *
        ((π (Fin.last T) (s (Fin.last T)) a).toReal * (P (s (Fin.last T)) a s').toReal) := by
  rw [finiteHorizonTrajDist_apply, finiteHorizonTrajDist_apply, Fin.prod_univ_castSucc,
    show Fin.snoc (α := fun _ ↦ S) s s' (Fin.last T).succ = s' by rw [Fin.succ_last]; simp]
  have hprod : (∏ t : Fin T, (π t.castSucc (Fin.snoc (α := fun _ ↦ S) s s' t.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ A) u a t.castSucc)).toReal *
        (P (Fin.snoc (α := fun _ ↦ S) s s' t.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ A) u a t.castSucc)
          (Fin.snoc (α := fun _ ↦ S) s s' t.castSucc.succ)).toReal) =
      ∏ t : Fin T, (π t.castSucc (s t.castSucc) (u t)).toReal *
        (P (s t.castSucc) (u t) (s t.succ)).toReal := Finset.prod_congr rfl fun t _ ↦ by
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  rw [hprod]; simp [mul_assoc]

private def trajPref {T m : ℕ} (hm : m ≤ T) (s₀ : Fin (m + 1) → S) (u₀ : Fin m → A) :
    Set ((Fin (T + 1) → S) × (Fin T → A)) :=
  {τ | (∀ i : Fin (m + 1), τ.1 (Fin.castLE (Nat.succ_le_succ hm) i) = s₀ i) ∧
    (∀ j : Fin m, τ.2 (Fin.castLE hm j) = u₀ j)}

private lemma discreteEventProb_trajPref [Fintype S] [Fintype A] :
    ∀ {T m : ℕ} (hm : m ≤ T) (μ₀ : PMF S) (P : S → A → PMF S)
      (π : Fin T → S → PMF A) (s₀ : Fin (m + 1) → S) (u₀ : Fin m → A),
      discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajPref hm s₀ u₀) =
        finiteHorizonTrajDist μ₀ P (fun j ↦ π (Fin.castLE hm j)) (s₀, u₀) := by
  intro T; induction T with
  | zero =>
    intro m hm μ₀ P π s₀ u₀; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; classical
    rw [discreteEventProb_eq_sum, Finset.sum_eq_single (s₀, u₀)]
    · rw [ite_eq_left ⟨fun _ ↦ rfl, fun j ↦ Fin.elim0 j⟩]; simp [finiteHorizonTrajDist_apply]
    · exact fun _ _ hne ↦ ite_eq_right fun h ↦ hne <|
        Prod.ext (funext fun i ↦ h.1 i) (funext fun j ↦ Fin.elim0 j)
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  | succ T ih =>
    intro m hm μ₀ P π s₀ u₀; classical
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [discreteEventProb_eq_sum, Finset.sum_eq_single (s₀, u₀)]
      · rw [ite_eq_left ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩]; rfl
      · exact fun _ _ hne ↦ ite_eq_right fun h ↦ hne <|
          Prod.ext (funext fun i ↦ h.1 i) (funext fun j ↦ h.2 j)
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · have hm' : m ≤ T := Nat.lt_succ_iff.mp hlt
      rw [discreteEventProb_eq_sum, ← (trajSnocEquiv T).symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ q : (Fin (T + 1) → S) × (Fin T → A),
          (∑ r : A × S, if (trajSnocEquiv T).symm (q, r) ∈ trajPref hm s₀ u₀ then
              finiteHorizonTrajDist μ₀ P π ((trajSnocEquiv T).symm (q, r)) else 0) =
            if q ∈ trajPref hm' s₀ u₀ then
              finiteHorizonTrajDist μ₀ P (fun t ↦ π t.castSucc) q else 0 := fun ⟨s, u⟩ ↦ by
        have hmem : ∀ r : A × S, (trajSnocEquiv T).symm ((s, u), r) ∈ trajPref hm s₀ u₀ ↔
            (s, u) ∈ trajPref hm' s₀ u₀ := fun ⟨a, s'⟩ ↦
          and_congr (forall_congr' fun i ↦ by
              change Fin.snoc (α := fun _ ↦ S) s s' (Fin.castLE (Nat.succ_le_succ hm') i).castSucc =
                s₀ i ↔ _; rw [Fin.snoc_castSucc])
            (forall_congr' fun j ↦ by
              change Fin.snoc (α := fun _ ↦ A) u a (Fin.castLE hm' j).castSucc = u₀ j ↔ _
              rw [Fin.snoc_castSucc])
        by_cases hq : (s, u) ∈ trajPref hm' s₀ u₀
        · rw [ite_eq_left hq, Fintype.sum_prod_type]
          have hsub : ∀ a s',
              (if (trajSnocEquiv T).symm ((s, u), (a, s')) ∈ trajPref hm s₀ u₀ then
                finiteHorizonTrajDist μ₀ P π ((trajSnocEquiv T).symm ((s, u), (a, s'))) else 0) =
              finiteHorizonTrajDist μ₀ P (fun t ↦ π t.castSucc) (s, u) *
                ((π (Fin.last T) (s (Fin.last T)) a).toReal *
                  (P (s (Fin.last T)) a s').toReal) := fun a s' ↦ by
            rw [ite_eq_left ((hmem (a, s')).mpr hq)]
            exact finiteHorizonTrajDist_snoc μ₀ P π s u a s'
          simp_rw [hsub, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          rw [PMF.sum_toReal_eq_one, mul_one]
        · rw [ite_eq_right hq]
          exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right ((hmem r).not.mpr hq)
      simp_rw [hterm]; rw [← discreteEventProb_eq_sum]
      exact ih hm' μ₀ P (fun t ↦ π t.castSucc) s₀ u₀

/-- **Finite-horizon trajectory normalization**: `finiteHorizonTrajDist μ₀ P π` is a valid
probability distribution on `(Fin (T + 1) → S) × (Fin T → A)`. -/
theorem isProbDist_finiteHorizonTrajDist [Fintype S] [Fintype A] {T : ℕ}
    (μ₀ : PMF S) (P : S → A → PMF S) (π : Fin T → S → PMF A) :
    IsProbDist (finiteHorizonTrajDist μ₀ P π) := by
  rw [isProbDist_iff]; refine ⟨finiteHorizonTrajDist_nonneg μ₀ P π, ?_⟩; classical
  have hpart : (∑ τ : (Fin (T + 1) → S) × (Fin T → A), finiteHorizonTrajDist μ₀ P π τ) =
      ∑ s₀ : S, discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajPref (Nat.zero_le T) (fun _ : Fin 1 ↦ s₀) Fin.elim0) := by
    simp_rw [discreteEventProb_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [Finset.sum_eq_single (τ.1 0)]
    · exact (ite_eq_left ⟨fun i ↦ by have hi : i = 0 := Fin.ext (by omega); subst hi; rfl,
        fun j ↦ Fin.elim0 j⟩).symm
    · exact fun _ _ hne ↦ ite_eq_right fun h ↦ hne (h.1 0).symm
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hpart]; simp_rw [discreteEventProb_trajPref, finiteHorizonTrajDist_apply,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, PMF.sum_toReal_eq_one]

private lemma discreteEventProb_next_inter_prefixPred [Fintype S] [Fintype A] {T : ℕ}
    (μ₀ : PMF S) (P : S → A → PMF S) (π : Fin T → S → PMF A)
    (t : Fin T) (st : S) (ut : A) (s' : S)
    (Q : (Fin (t.val + 1) → S) → (Fin (t.val + 1) → A) → Prop)
    (hQ : ∀ s₀ u₀, Q s₀ u₀ → s₀ (Fin.last t.val) = st ∧ u₀ (Fin.last t.val) = ut) :
    let EQ : Set ((Fin (T + 1) → S) × (Fin T → A)) :=
      {τ | Q (fun i ↦ τ.1 ⟨i.val, by omega⟩) (fun j ↦ τ.2 ⟨j.val, by omega⟩)}
    discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajNextStateEvent A t s' ∩ EQ) =
      discreteEventProb (finiteHorizonTrajDist μ₀ P π) EQ * (P st ut s').toReal := by
  intro EQ; classical
  have hm : t.val + 1 ≤ T := Nat.succ_le_of_lt t.isLt
  let W : (Fin (t.val + 1) → S) × (Fin (t.val + 1) → A) → ℝ := fun h ↦
    finiteHorizonTrajDist μ₀ P (fun j ↦ π (Fin.castLE hm j.castSucc)) (h.1, Fin.init h.2) *
      (π t (h.1 (Fin.last t.val)) (h.2 (Fin.last t.val))).toReal
  have hformula : ∀ s₁ : S, discreteEventProb (finiteHorizonTrajDist μ₀ P π)
      (trajNextStateEvent A t s₁ ∩ EQ) =
      (∑ h : (Fin (t.val + 1) → S) × (Fin (t.val + 1) → A), if Q h.1 h.2 then W h else 0) *
        (P st ut s₁).toReal := fun s₁ ↦ by
    have hpart : discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajNextStateEvent A t s₁ ∩ EQ) =
        ∑ h : (Fin (t.val + 1) → S) × (Fin (t.val + 1) → A), if Q h.1 h.2 then
          discreteEventProb (finiteHorizonTrajDist μ₀ P π)
            (trajPref hm (Fin.snoc (α := fun _ ↦ S) h.1 s₁) h.2) else 0 := by
      simp_rw [discreteEventProb_eq_sum]
      have hpush : (∑ h : (Fin (t.val + 1) → S) × (Fin (t.val + 1) → A), if Q h.1 h.2 then
            ∑ τ : (Fin (T + 1) → S) × (Fin T → A),
              if τ ∈ trajPref hm (Fin.snoc (α := fun _ ↦ S) h.1 s₁) h.2 then
                finiteHorizonTrajDist μ₀ P π τ else 0 else 0) =
          ∑ τ : (Fin (T + 1) → S) × (Fin T → A),
            ∑ h : (Fin (t.val + 1) → S) × (Fin (t.val + 1) → A),
              if Q h.1 h.2 ∧ τ ∈ trajPref hm (Fin.snoc (α := fun _ ↦ S) h.1 s₁) h.2 then
                finiteHorizonTrajDist μ₀ P π τ else 0 :=
        (Finset.sum_congr rfl fun h _ ↦ by
          by_cases hh : Q h.1 h.2 <;> simp [hh]).trans Finset.sum_comm
      rw [hpush]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      let hτ : (Fin (t.val + 1) → S) × (Fin (t.val + 1) → A) :=
        (fun i ↦ τ.1 ⟨i.val, by omega⟩, fun j ↦ τ.2 ⟨j.val, by omega⟩)
      rw [Finset.sum_eq_single hτ]
      · have hcond : (Q hτ.1 hτ.2 ∧ τ ∈ trajPref hm (Fin.snoc (α := fun _ ↦ S) hτ.1 s₁) hτ.2) ↔
            τ ∈ trajNextStateEvent A t s₁ ∩ EQ := by
          refine ⟨fun ⟨hq, h1, _⟩ ↦ ⟨?_, hq⟩, fun ⟨hnext, hq⟩ ↦ ⟨hq, fun i ↦ ?_, fun _ ↦ rfl⟩⟩
          · have hlast := h1 (Fin.last (t.val + 1))
            rwa [Fin.snoc_last,
              show Fin.castLE (Nat.succ_le_succ hm) (Fin.last (t.val + 1)) = t.succ by ext; simp]
              at hlast
          · refine Fin.lastCases ?_ (fun i ↦ by rw [Fin.snoc_castSucc]; rfl) i
            rw [Fin.snoc_last]; exact hnext
        by_cases h : τ ∈ trajNextStateEvent A t s₁ ∩ EQ
        · rw [ite_eq_left h, ite_eq_left (hcond.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (mt hcond.mp h)]
      · intro h _ hne; refine ite_eq_right fun ⟨_, h1, h2⟩ ↦ hne <| Prod.ext
          (funext fun i ↦ by have hi := h1 i.castSucc; rw [Fin.snoc_castSucc] at hi; exact hi.symm)
          (funext fun j ↦ (h2 j).symm)
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [hpart, Finset.sum_mul]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : Q h.1 h.2
    · rw [ite_eq_left hh, ite_eq_left hh, discreteEventProb_trajPref]
      have hsn := finiteHorizonTrajDist_snoc μ₀ P (fun j ↦ π (Fin.castLE hm j)) h.1 (Fin.init h.2)
        (h.2 (Fin.last t.val)) s₁
      rw [Fin.snoc_init_self] at hsn
      rw [hsn, show Fin.castLE hm (Fin.last t.val) = t by ext; simp,
        (hQ h.1 h.2 hh).1, (hQ h.1 h.2 hh).2]
      dsimp only [W]; rw [(hQ h.1 h.2 hh).1, (hQ h.1 h.2 hh).2]; ring
    · simp [hh]
  have hsum : discreteEventProb (finiteHorizonTrajDist μ₀ P π) EQ =
      ∑ s₁ : S, discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajNextStateEvent A t s₁ ∩ EQ) := by
    simp_rw [discreteEventProb_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [Finset.sum_eq_single (τ.1 t.succ)]
    · by_cases hτ : τ ∈ EQ
      · rw [ite_eq_left hτ, ite_eq_left ⟨rfl, hτ⟩]
      · rw [ite_eq_right hτ, ite_eq_right fun h ↦ hτ h.2]
    · exact fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.1.symm
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hformula s', hsum]; simp_rw [hformula, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- **One-step conditional transition probability**: given `S_t = st` and `U_t = ut` with positive
marginal probability, the conditional probability of `S_{t + 1} = s'` equals `(P st ut s').toReal`.
-/
theorem finiteHorizonTrajDist_cond_stateAction [Fintype S] [Fintype A] {T : ℕ}
    (μ₀ : PMF S) (P : S → A → PMF S) (π : Fin T → S → PMF A)
    (t : Fin T) (st : S) (ut : A) (s' : S)
    (hpos : 0 < discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajStateActionEvent t st ut)) :
    discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajNextStateEvent A t s' ∩ trajStateActionEvent t st ut) /
      discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajStateActionEvent t st ut) =
      (P st ut s').toReal := by
  have h := discreteEventProb_next_inter_prefixPred μ₀ P π t st ut s'
    (fun s₀ u₀ ↦ s₀ (Fin.last t.val) = st ∧ u₀ (Fin.last t.val) = ut) (fun _ _ h ↦ h)
  change discreteEventProb (finiteHorizonTrajDist μ₀ P π)
      (trajNextStateEvent A t s' ∩ trajStateActionEvent t st ut) =
    discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajStateActionEvent t st ut) *
      (P st ut s').toReal at h
  rw [h, mul_div_cancel_left₀ _ hpos.ne']

/-- **Exact Markov property for finite-horizon MDPs**: for any step `t : Fin T` and any history
`(s₀, u₀, ..., s_t, u_t)` with positive joint prefix probability, the conditional probability of
`S_{t + 1} = s'` given the full history equals `(P (s t) (u t) s').toReal` and coincides with the
conditional probability given only `(S_t = s t, U_t = u t)`. -/
theorem finiteHorizonTrajDist_markov_property [Fintype S] [Fintype A] {T : ℕ}
    (μ₀ : PMF S) (P : S → A → PMF S) (π : Fin T → S → PMF A)
    (t : Fin T) (s : Fin (T + 1) → S) (u : Fin T → A) (s' : S)
    (hpos : 0 < discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajHistoryEvent t s u)) :
    (discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajNextStateEvent A t s' ∩ trajHistoryEvent t s u) /
      discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajHistoryEvent t s u) =
        (P (s t.castSucc) (u t) s').toReal) ∧
    (discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajNextStateEvent A t s' ∩ trajHistoryEvent t s u) /
      discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajHistoryEvent t s u) =
      discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajNextStateEvent A t s' ∩ trajStateActionEvent t (s t.castSucc) (u t)) /
      discreteEventProb (finiteHorizonTrajDist μ₀ P π)
        (trajStateActionEvent t (s t.castSucc) (u t))) := by
  have heq : trajHistoryEvent t s u =
      {τ | (∀ i : Fin (t.val + 1), τ.1 ⟨i.val, by omega⟩ = s ⟨i.val, by omega⟩) ∧
        (∀ j : Fin (t.val + 1), τ.2 ⟨j.val, by omega⟩ = u ⟨j.val, by omega⟩)} := by
    ext τ; refine ⟨fun ⟨hs, hu⟩ ↦ ⟨fun i ↦ hs _ (Nat.le_of_lt_succ i.isLt),
      fun j ↦ hu _ (Nat.le_of_lt_succ j.isLt)⟩, fun ⟨hs, hu⟩ ↦ ⟨fun i hi ↦ hs ⟨i.val, by omega⟩,
      fun j hj ↦ hu ⟨j.val, by omega⟩⟩⟩
  have hmul := discreteEventProb_next_inter_prefixPred μ₀ P π t (s t.castSucc) (u t) s'
    (fun s₀ u₀ ↦ (∀ i, s₀ i = s ⟨i.val, by omega⟩) ∧ (∀ j, u₀ j = u ⟨j.val, by omega⟩))
    (fun _ _ ⟨hs, hu⟩ ↦ ⟨hs (Fin.last t.val), hu (Fin.last t.val)⟩)
  rw [← heq] at hmul
  have hhist : discreteEventProb (finiteHorizonTrajDist μ₀ P π)
      (trajNextStateEvent A t s' ∩ trajHistoryEvent t s u) /
      discreteEventProb (finiteHorizonTrajDist μ₀ P π) (trajHistoryEvent t s u) =
      (P (s t.castSucc) (u t) s').toReal := by rw [hmul, mul_div_cancel_left₀ _ hpos.ne']
  have hsa_pos : 0 < discreteEventProb (finiteHorizonTrajDist μ₀ P π)
      (trajStateActionEvent t (s t.castSucc) (u t)) :=
    lt_of_lt_of_le hpos (discreteEventProb_mono (finiteHorizonTrajDist_nonneg μ₀ P π)
      fun _ ⟨hs, hu⟩ ↦ ⟨hs t.castSucc le_rfl, hu t le_rfl⟩)
  exact ⟨hhist, hhist.trans (finiteHorizonTrajDist_cond_stateAction μ₀ P π t _ _ s' hsa_pos).symm⟩

/-- Finite-horizon joint distribution of state-action trajectories and step rewards
`R(s', s, u) = Pr{r_t | S_t = s', S_{t-1} = s, U_{t-1} = u}`. -/
noncomputable def finiteHorizonTrajRewardDist {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (R : S → S → A → PMF RVal) (π : Fin T → S → PMF A)
    (ω : ((Fin (T + 1) → S) × (Fin T → A)) × (Fin T → RVal)) : ℝ :=
  finiteHorizonTrajDist μ₀ P π ω.1 *
    ∏ t : Fin T, (R (ω.1.1 t.succ) (ω.1.1 t.castSucc) (ω.1.2 t) (ω.2 t)).toReal
/-- Definitional equality for `finiteHorizonTrajRewardDist`. -/
lemma finiteHorizonTrajRewardDist_def {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (R : S → S → A → PMF RVal) (π : Fin T → S → PMF A) :
    finiteHorizonTrajRewardDist μ₀ P R π = fun ω ↦ finiteHorizonTrajDist μ₀ P π ω.1 *
      ∏ t : Fin T, (R (ω.1.1 t.succ) (ω.1.1 t.castSucc) (ω.1.2 t) (ω.2 t)).toReal := rfl
@[simp, grind =] lemma finiteHorizonTrajRewardDist_apply {T : ℕ} (μ₀ : PMF S) (P : S → A → PMF S)
    (R : S → S → A → PMF RVal) (π : Fin T → S → PMF A)
    (τ : (Fin (T + 1) → S) × (Fin T → A)) (r : Fin T → RVal) :
    finiteHorizonTrajRewardDist μ₀ P R π (τ, r) = finiteHorizonTrajDist μ₀ P π τ *
      ∏ t : Fin T, (R (τ.1 t.succ) (τ.1 t.castSucc) (τ.2 t) (r t)).toReal := rfl
/-- `finiteHorizonTrajRewardDist` is a valid probability distribution on trajectories and
rewards. -/
theorem isProbDist_finiteHorizonTrajRewardDist [Fintype S] [Fintype A] [Fintype RVal] {T : ℕ}
    (μ₀ : PMF S) (P : S → A → PMF S) (R : S → S → A → PMF RVal) (π : Fin T → S → PMF A) :
    IsProbDist (finiteHorizonTrajRewardDist μ₀ P R π) := by
  rw [isProbDist_iff]
  refine ⟨fun ⟨τ, r⟩ ↦ mul_nonneg (finiteHorizonTrajDist_nonneg μ₀ P π τ)
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg), ?_⟩
  rw [Fintype.sum_prod_type]
  have hmarg : ∀ τ : (Fin (T + 1) → S) × (Fin T → A),
      (∑ r : Fin T → RVal, finiteHorizonTrajRewardDist μ₀ P R π (τ, r)) =
        finiteHorizonTrajDist μ₀ P π τ := fun τ ↦ by
    simp_rw [finiteHorizonTrajRewardDist_apply, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (t : Fin T) (x : RVal) ↦
      (R (τ.1 t.succ) (τ.1 t.castSucc) (τ.2 t) x).toReal)]
    simp only [PMF.sum_toReal_eq_one, Finset.prod_const_one, mul_one]
  simp_rw [hmarg]; exact (isProbDist_finiteHorizonTrajDist μ₀ P π).sum_eq_one
end FiniteHorizonMDP

/-! ### 2. Unrolled Dynamic Bayesian Network for Digital Twins (Assimilation + Prediction) -/

section DigitalTwinDBN
/-- Vertices of the unrolled digital-twin dynamic Bayesian network from `t = 0` through current
assimilation time `tc` and `predSteps` future prediction steps (`t_p = tc + predSteps`). -/
inductive DTNode (tc predSteps : ℕ) : Type
  /-- Digital state node `D_t` for `0 ≤ t ≤ tc + predSteps`. -/
  | digital (t : Fin (tc + predSteps + 1))
  /-- Observed sensor measurement node `O_t` for `0 ≤ t ≤ tc`. -/
  | obs (t : Fin (tc + 1))
  /-- Reward evaluation node `R_t` for `0 ≤ t ≤ tc`. -/
  | reward (t : Fin (tc + 1))
  /-- Future random action node `U_{tc + 1 + k}` for `0 ≤ k < predSteps`. -/
  | futureAction (k : Fin predSteps)
  deriving DecidableEq
/-- Canonical equivalence decomposing `DTNode tc predSteps` into a four-way disjoint sum. -/
def dtNodeEquivSum (tc predSteps : ℕ) : DTNode tc predSteps ≃
    ((Fin (tc + predSteps + 1) ⊕ Fin (tc + 1)) ⊕ (Fin (tc + 1) ⊕ Fin predSteps)) where
  toFun
    | .digital t => .inl (.inl t) | .obs t => .inl (.inr t)
    | .reward t => .inr (.inl t) | .futureAction k => .inr (.inr k)
  invFun
    | .inl (.inl t) => .digital t | .inl (.inr t) => .obs t
    | .inr (.inl t) => .reward t | .inr (.inr k) => .futureAction k
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (t | t) | (t | k) <;> rfl
/-- `Fintype` instance on `DTNode tc predSteps` transported along `dtNodeEquivSum`. -/
instance instFintypeDTNode (tc predSteps : ℕ) : Fintype (DTNode tc predSteps) :=
  Fintype.ofEquiv _ (dtNodeEquivSum tc predSteps).symm
/-- Value space associated to each vertex of `DTNode tc predSteps`. -/
def DTNodeVal (D O RVal A : Type u) {tc predSteps : ℕ} : DTNode tc predSteps → Type u
  | .digital _ => D | .obs _ => O | .reward _ => RVal | .futureAction _ => A
/-- Coordinate-wise `Fintype` instance on `DTNodeVal`. -/
instance instFintypeDTNodeVal {D O RVal A : Type u} [Fintype D] [Fintype O] [Fintype RVal]
    [Fintype A] {tc predSteps : ℕ} : ∀ v : DTNode tc predSteps, Fintype (DTNodeVal D O RVal A v)
  | .digital _ => inferInstanceAs (Fintype D) | .obs _ => inferInstanceAs (Fintype O)
  | .reward _ => inferInstanceAs (Fintype RVal) | .futureAction _ => inferInstanceAs (Fintype A)
/-- Coordinate-wise `Nonempty` instance on `DTNodeVal`. -/
instance instNonemptyDTNodeVal {D O RVal A : Type u} [Nonempty D] [Nonempty O] [Nonempty RVal]
    [Nonempty A] {tc predSteps : ℕ} : ∀ v : DTNode tc predSteps, Nonempty (DTNodeVal D O RVal A v)
  | .digital _ => inferInstanceAs (Nonempty D) | .obs _ => inferInstanceAs (Nonempty O)
  | .reward _ => inferInstanceAs (Nonempty RVal) | .futureAction _ => inferInstanceAs (Nonempty A)
/-- Directed acyclic graph encoding the generative dependencies of the unrolled digital-twin DBN
across assimilation (`0 ≤ t ≤ tc`) and prediction (`tc + 1 ≤ t ≤ tc + predSteps`). -/
def dtPredictionDigraph (tc predSteps : ℕ) : Digraph (DTNode tc predSteps) where
  Adj u v := match u, v with
    | .digital t₁, .digital t₂ => t₁.val + 1 = t₂.val
    | .digital t₁, .obs t₂ => t₁.val = t₂.val | .digital t₁, .reward t₂ => t₁.val = t₂.val
    | .digital t, .futureAction k => t.val = tc + 1 + k.val
    | .futureAction k, .digital t => t.val = tc + 2 + k.val | _, _ => False
/-- Definitional equality for `dtPredictionDigraph`. -/
lemma dtPredictionDigraph_def (tc predSteps : ℕ) : dtPredictionDigraph tc predSteps =
    ⟨fun u v ↦ match u, v with
      | .digital t₁, .digital t₂ => t₁.val + 1 = t₂.val | .digital t₁, .obs t₂ => t₁.val = t₂.val
      | .digital t₁, .reward t₂ => t₁.val = t₂.val
      | .digital t, .futureAction k => t.val = tc + 1 + k.val
      | .futureAction k, .digital t => t.val = tc + 2 + k.val | _, _ => False⟩ := rfl
@[simp, grind =] lemma dtPredictionDigraph_adj_digital_digital (tc predSteps : ℕ)
    (t₁ t₂ : Fin (tc + predSteps + 1)) :
    (dtPredictionDigraph tc predSteps).Adj (.digital t₁) (.digital t₂) ↔
      t₁.val + 1 = t₂.val := Iff.rfl
@[simp, grind =] lemma dtPredictionDigraph_adj_digital_obs (tc predSteps : ℕ)
    (t₁ : Fin (tc + predSteps + 1)) (t₂ : Fin (tc + 1)) :
    (dtPredictionDigraph tc predSteps).Adj (.digital t₁) (.obs t₂) ↔ t₁.val = t₂.val := Iff.rfl
@[simp, grind =] lemma dtPredictionDigraph_adj_digital_reward (tc predSteps : ℕ)
    (t₁ : Fin (tc + predSteps + 1)) (t₂ : Fin (tc + 1)) :
    (dtPredictionDigraph tc predSteps).Adj (.digital t₁) (.reward t₂) ↔ t₁.val = t₂.val := Iff.rfl
@[simp, grind =] lemma dtPredictionDigraph_adj_digital_futureAction (tc predSteps : ℕ)
    (t : Fin (tc + predSteps + 1)) (k : Fin predSteps) :
    (dtPredictionDigraph tc predSteps).Adj (.digital t) (.futureAction k) ↔
      t.val = tc + 1 + k.val := Iff.rfl
@[simp, grind =] lemma dtPredictionDigraph_adj_futureAction_digital (tc predSteps : ℕ)
    (k : Fin predSteps) (t : Fin (tc + predSteps + 1)) :
    (dtPredictionDigraph tc predSteps).Adj (.futureAction k) (.digital t) ↔
      t.val = tc + 2 + k.val := Iff.rfl
/-- Strictly increasing topological rank function on `DTNode tc predSteps`. -/
def dtNodeRank {tc predSteps : ℕ} : DTNode tc predSteps → ℕ
  | .digital t => 2 * t.val | .obs t => 2 * t.val + 1 | .reward t => 2 * t.val + 1
  | .futureAction k => 2 * (tc + 1 + k.val) + 1
@[simp, grind =] lemma dtNodeRank_digital {tc predSteps : ℕ} (t : Fin (tc + predSteps + 1)) :
    dtNodeRank (.digital t : DTNode tc predSteps) = 2 * t.val := rfl
@[simp, grind =] lemma dtNodeRank_obs {tc predSteps : ℕ} (t : Fin (tc + 1)) :
    dtNodeRank (.obs t : DTNode tc predSteps) = 2 * t.val + 1 := rfl
@[simp, grind =] lemma dtNodeRank_reward {tc predSteps : ℕ} (t : Fin (tc + 1)) :
    dtNodeRank (.reward t : DTNode tc predSteps) = 2 * t.val + 1 := rfl
@[simp, grind =] lemma dtNodeRank_futureAction {tc predSteps : ℕ} (k : Fin predSteps) :
    dtNodeRank (.futureAction k : DTNode tc predSteps) = 2 * (tc + 1 + k.val) + 1 := rfl
/-- Every directed arc of `dtPredictionDigraph` strictly increases `dtNodeRank`. -/
theorem dtNodeRank_lt_of_adj {tc predSteps : ℕ} {u v : DTNode tc predSteps}
    (hadj : (dtPredictionDigraph tc predSteps).Adj u v) : dtNodeRank u < dtNodeRank v := by
  cases u <;> cases v <;> simp only [dtPredictionDigraph, dtNodeRank] at hadj ⊢ <;> omega
/-- The unrolled digital-twin dynamic Bayesian network digraph `dtPredictionDigraph` is acyclic. -/
theorem isAcyclic_dtPredictionDigraph (tc predSteps : ℕ) :
    (dtPredictionDigraph tc predSteps).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have hlt : ∀ {u v : DTNode tc predSteps},
      Relation.TransGen (dtPredictionDigraph tc predSteps).Adj u v →
        dtNodeRank u < dtNodeRank v := fun hreach ↦ by
    induction hreach with
    | single hadj => exact dtNodeRank_lt_of_adj hadj
    | tail _ hadj ih => exact ih.trans (dtNodeRank_lt_of_adj hadj)
  exact fun v hv ↦ Nat.lt_irrefl _ (hlt hv)
/-- Subset of assimilation nodes `{D_0, ..., D_{tc}, O_0, ..., O_{tc}, R_0, ..., R_{tc}}`. -/
def dtAssimilationSet (tc predSteps : ℕ) : Set (DTNode tc predSteps) :=
  {v | match v with
    | .digital t => t.val ≤ tc | .obs _ => True | .reward _ => True | .futureAction _ => False}
/-- Definitional equality for `dtAssimilationSet`. -/
lemma dtAssimilationSet_def (tc predSteps : ℕ) : dtAssimilationSet tc predSteps = {v | match v with
    | .digital t => t.val ≤ tc | .obs _ => True | .reward _ => True | .futureAction _ => False} :=
  rfl
@[simp, grind =] lemma mem_dtAssimilationSet_digital (tc predSteps : ℕ)
    (t : Fin (tc + predSteps + 1)) :
    DTNode.digital t ∈ dtAssimilationSet tc predSteps ↔ t.val ≤ tc := Iff.rfl
@[simp] lemma mem_dtAssimilationSet_obs (tc predSteps : ℕ) (t : Fin (tc + 1)) :
    (DTNode.obs t : DTNode tc predSteps) ∈ dtAssimilationSet tc predSteps := trivial
@[simp] lemma mem_dtAssimilationSet_reward (tc predSteps : ℕ) (t : Fin (tc + 1)) :
    (DTNode.reward t : DTNode tc predSteps) ∈ dtAssimilationSet tc predSteps := trivial
@[simp] lemma notMem_dtAssimilationSet_futureAction (tc predSteps : ℕ) (k : Fin predSteps) :
    (DTNode.futureAction k : DTNode tc predSteps) ∉ dtAssimilationSet tc predSteps := id
/-- The assimilation node set `dtAssimilationSet tc predSteps` is ancestral in
`dtPredictionDigraph tc predSteps`. -/
theorem isAncestral_dtAssimilationSet (tc predSteps : ℕ) :
    (dtPredictionDigraph tc predSteps).IsAncestral (dtAssimilationSet tc predSteps) := by
  rw [Digraph.isAncestral_iff]; intro u v hadj hv
  cases u <;> cases v <;> simp only [dtPredictionDigraph, dtAssimilationSet,
    Set.mem_ofPred_eq] at hadj hv ⊢ <;> omega
/-- Equivalence identifying `dtAssimilationSet tc predSteps` with three copies of `Fin (tc + 1)`. -/
def dtAssimilationEquiv (tc predSteps : ℕ) :
    dtAssimilationSet tc predSteps ≃ (Fin (tc + 1) ⊕ Fin (tc + 1)) ⊕ Fin (tc + 1) where
  toFun
    | ⟨.digital t, ht⟩ => .inl (.inl ⟨t.val, Nat.lt_succ_of_le ht⟩)
    | ⟨.obs t, _⟩ => .inl (.inr t) | ⟨.reward t, _⟩ => .inr t
    | ⟨.futureAction _, hf⟩ => False.elim hf
  invFun
    | .inl (.inl t) => ⟨.digital ⟨t.val, by omega⟩, Nat.le_of_lt_succ t.isLt⟩
    | .inl (.inr t) => ⟨.obs t, trivial⟩ | .inr t => ⟨.reward t, trivial⟩
  left_inv := fun ⟨v, hv⟩ ↦ by cases v with | futureAction _ => exact False.elim hv | _ => rfl
  right_inv x := by rcases x with (t | t) | t <;> rfl
/-- Subset of observed sensor measurement nodes `{O_0, ..., O_{tc}}`. -/
def dtObsSet (tc predSteps : ℕ) : Set (DTNode tc predSteps) := Set.range DTNode.obs
/-- Definitional equality for `dtObsSet`. -/
lemma dtObsSet_def (tc predSteps : ℕ) : dtObsSet tc predSteps = Set.range DTNode.obs := rfl
@[simp, grind =] lemma mem_dtObsSet_iff (tc predSteps : ℕ) (v : DTNode tc predSteps) :
    v ∈ dtObsSet tc predSteps ↔ ∃ t : Fin (tc + 1), DTNode.obs t = v := Iff.rfl

section DigitalTwinCPT
variable {D O RVal A : Type u} {tc : ℕ} (predSteps : ℕ)
  (d₀ : PMF D) (obsLik : D → PMF O) (dyn : D → A → PMF D) (rew : D → A → PMF RVal)
  (u : Fin (tc + 1) → A) (π : D → PMF A)

private lemma isProbDist_pmf_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    IsProbDist (fun a ↦ (μ a).toReal) := μ.isProbDist_toProbDist

/-- Conditional probability table family on `dtPredictionDigraph tc predSteps` constructed from
prior `d₀`, sensor likelihood `obsLik`, dynamics `dyn`, reward `rew`, enacted controls `u`, and
prediction policy `π`. -/
noncomputable def dtPredictionCPT : ∀ v : DTNode tc predSteps,
    (∀ w : (dtPredictionDigraph tc predSteps).inNeighborSet v, DTNodeVal D O RVal A w.1) →
    DTNodeVal D O RVal A v → ℝ
  | .digital t, pa, d =>
    if _ : t.val = 0 then (d₀ d).toReal
    else
      let dPrev : D := pa ⟨.digital ⟨t.val - 1, by omega⟩,
        Digraph.mem_inNeighborSet_iff.mpr (by dsimp [dtPredictionDigraph]; omega)⟩
      if _ : t.val ≤ tc + 1 then (dyn dPrev (u ⟨t.val - 1, by omega⟩) d).toReal
      else (dyn dPrev (pa ⟨.futureAction ⟨t.val - (tc + 2), by omega⟩,
        Digraph.mem_inNeighborSet_iff.mpr (by dsimp [dtPredictionDigraph]; omega)⟩) d).toReal
  | .obs t, pa, o =>
    (obsLik (pa ⟨.digital ⟨t.val, by omega⟩, Digraph.mem_inNeighborSet_iff.mpr rfl⟩) o).toReal
  | .reward t, pa, r =>
    (rew (pa ⟨.digital ⟨t.val, by omega⟩, Digraph.mem_inNeighborSet_iff.mpr rfl⟩) (u t) r).toReal
  | .futureAction k, pa, a =>
    (π (pa ⟨.digital ⟨tc + 1 + k.val, by omega⟩, Digraph.mem_inNeighborSet_iff.mpr rfl⟩) a).toReal
/-- `dtPredictionCPT` is a valid conditional probability table family on `dtPredictionDigraph`. -/
theorem isCondProbTableFamily_dtPredictionCPT [Fintype D] [Fintype O] [Fintype RVal] [Fintype A] :
    IsCondProbTableFamily (α := DTNodeVal D O RVal A) (dtPredictionDigraph tc predSteps)
      (dtPredictionCPT predSteps d₀ obsLik dyn rew u π) := by
  rw [isCondProbTableFamily_iff]; intro v pa; cases v with
  | digital t =>
    by_cases ht0 : t.val = 0
    · have h : dtPredictionCPT predSteps d₀ obsLik dyn rew u π (.digital t) pa =
          fun d ↦ (d₀ d).toReal := funext fun d ↦ by simp [dtPredictionCPT, ht0]
      rw [h]; exact isProbDist_pmf_toReal d₀
    · by_cases htc : t.val ≤ tc + 1
      · have h : dtPredictionCPT predSteps d₀ obsLik dyn rew u π (.digital t) pa =
            fun d ↦ (dyn (pa ⟨.digital ⟨t.val - 1, by omega⟩, Digraph.mem_inNeighborSet_iff.mpr
              (by dsimp [dtPredictionDigraph]; omega)⟩) (u ⟨t.val - 1, by omega⟩) d).toReal :=
          funext fun d ↦ by simp [dtPredictionCPT, ht0, htc]
        rw [h]; exact isProbDist_pmf_toReal (dyn _ _)
      · have h : dtPredictionCPT predSteps d₀ obsLik dyn rew u π (.digital t) pa =
            fun d ↦ (dyn (pa ⟨.digital ⟨t.val - 1, by omega⟩, Digraph.mem_inNeighborSet_iff.mpr
              (by dsimp [dtPredictionDigraph]; omega)⟩)
              (pa ⟨.futureAction ⟨t.val - (tc + 2), by omega⟩, Digraph.mem_inNeighborSet_iff.mpr
                (by dsimp [dtPredictionDigraph]; omega)⟩) d).toReal :=
          funext fun d ↦ by simp [dtPredictionCPT, ht0, htc]
        rw [h]; exact isProbDist_pmf_toReal (dyn _ _)
  | obs _ => exact isProbDist_pmf_toReal (obsLik _)
  | reward _ => exact isProbDist_pmf_toReal (rew _ _)
  | futureAction _ => exact isProbDist_pmf_toReal (π _)

/-- Joint probability distribution of the unrolled digital-twin dynamic Bayesian network over
assimilation and prediction nodes. -/
noncomputable def dtPredictionJointDist :
    (∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) → ℝ :=
  bayesianJointDist (dtPredictionDigraph tc predSteps)
    (dtPredictionCPT predSteps d₀ obsLik dyn rew u π)
/-- Definitional equality for `dtPredictionJointDist`. -/
lemma dtPredictionJointDist_def : dtPredictionJointDist predSteps d₀ obsLik dyn rew u π =
    bayesianJointDist (dtPredictionDigraph tc predSteps)
      (dtPredictionCPT predSteps d₀ obsLik dyn rew u π) := rfl
@[simp, grind =] lemma dtPredictionJointDist_apply
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) :
    dtPredictionJointDist predSteps d₀ obsLik dyn rew u π x =
      ∏ v : DTNode tc predSteps,
        dtPredictionCPT predSteps d₀ obsLik dyn rew u π v (fun w ↦ x w.1) (x v) := by
  rw [dtPredictionJointDist_def, bayesianJointDist_apply]
/-- `dtPredictionJointDist` is a valid probability distribution on all digital-twin nodes. -/
theorem isProbDist_dtPredictionJointDist [Fintype D] [Fintype O] [Fintype RVal] [Fintype A]
    [Nonempty D] [Nonempty O] [Nonempty RVal] [Nonempty A] :
    IsProbDist (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π) :=
  isProbDist_bayesianJointDist (isAcyclic_dtPredictionDigraph tc predSteps)
    (isCondProbTableFamily_dtPredictionCPT predSteps d₀ obsLik dyn rew u π)
/-- `dtPredictionJointDist` admits a Bayesian network factorization over `dtPredictionDigraph`. -/
theorem hasBayesianFactorization_dtPredictionJointDist [Fintype D] [Fintype O] [Fintype RVal]
    [Fintype A] : HasBayesianFactorization (dtPredictionDigraph tc predSteps)
      (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π) :=
  ⟨dtPredictionCPT predSteps d₀ obsLik dyn rew u π,
    isCondProbTableFamily_dtPredictionCPT predSteps d₀ obsLik dyn rew u π, rfl⟩
/-- `dtPredictionJointDist` satisfies the directed global Markov property over
`dtPredictionDigraph`. -/
theorem isDirectedGlobalMarkov_dtPredictionJointDist [Fintype D] [Fintype O] [Fintype RVal]
    [Fintype A] [Nonempty D] [Nonempty O] [Nonempty RVal] [Nonempty A] :
    IsDirectedGlobalMarkov (dtPredictionDigraph tc predSteps)
      (configCondIndep (isProbDist_dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)) :=
  HasBayesianFactorization.isDirectedGlobalMarkov
    (isProbDist_dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
    (isAcyclic_dtPredictionDigraph tc predSteps)
    (hasBayesianFactorization_dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
/-- `dtPredictionJointDist` satisfies the directed local Markov property over
`dtPredictionDigraph`. -/
theorem isDirectedLocalMarkov_dtPredictionJointDist [Fintype D] [Fintype O] [Fintype RVal]
    [Fintype A] [Nonempty D] [Nonempty O] [Nonempty RVal] [Nonempty A] :
    IsDirectedLocalMarkov (dtPredictionDigraph tc predSteps)
      (configCondIndep (isProbDist_dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)) :=
  IsDirectedGlobalMarkov.isDirectedLocalMarkov (isAcyclic_dtPredictionDigraph tc predSteps)
    (isDirectedGlobalMarkov_dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)

variable {predSteps}
/-- Data assimilation likelihood factor $\phi_t^{\mathrm{data}} = p(O_t \mid D_t)$. -/
noncomputable def dtDataFactor (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (t : Fin (tc + 1)) : ℝ := (obsLik (x (.digital ⟨t.val, by omega⟩)) (x (.obs t))).toReal
/-- Definitional equality for `dtDataFactor`. -/
lemma dtDataFactor_def (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (t : Fin (tc + 1)) :
    dtDataFactor obsLik x t = (obsLik (x (.digital ⟨t.val, by omega⟩)) (x (.obs t))).toReal := rfl
@[simp, grind =] lemma dtDataFactor_apply (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (t : Fin (tc + 1)) :
    dtDataFactor obsLik x t = (obsLik (x (.digital ⟨t.val, by omega⟩)) (x (.obs t))).toReal := rfl
/-- Assimilation dynamics factor $\phi_t^{\mathrm{dynamics}}$: prior $p(D_0)$ at $t = 0$ and
$p(D_t \mid D_{t-1}, U_{t-1} = u_{t-1})$ for $1 \le t \le t_c$. -/
noncomputable def dtDynamicsFactor (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (t : Fin (tc + 1)) : ℝ :=
  if _ : t.val = 0 then (d₀ (x (.digital ⟨t.val, by omega⟩))).toReal
  else (dyn (x (.digital ⟨t.val - 1, by omega⟩)) (u ⟨t.val - 1, by omega⟩)
    (x (.digital ⟨t.val, by omega⟩))).toReal
/-- Definitional equality for `dtDynamicsFactor`. -/
lemma dtDynamicsFactor_def (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (t : Fin (tc + 1)) : dtDynamicsFactor d₀ dyn u x t =
      (if _ : t.val = 0 then (d₀ (x (.digital ⟨t.val, by omega⟩))).toReal
       else (dyn (x (.digital ⟨t.val - 1, by omega⟩)) (u ⟨t.val - 1, by omega⟩)
         (x (.digital ⟨t.val, by omega⟩))).toReal) := rfl
@[simp, grind =] lemma dtDynamicsFactor_zero
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) :
    dtDynamicsFactor d₀ dyn u x 0 = (d₀ (x (.digital 0))).toReal := by simp [dtDynamicsFactor]
/-- Reward evaluation factor $\phi_t^{\mathrm{reward}} = p(R_t \mid D_t, U_t = u_t)$. -/
noncomputable def dtRewardFactor (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (t : Fin (tc + 1)) : ℝ := (rew (x (.digital ⟨t.val, by omega⟩)) (u t) (x (.reward t))).toReal
/-- Definitional equality for `dtRewardFactor`. -/
lemma dtRewardFactor_def (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (t : Fin (tc + 1)) : dtRewardFactor rew u x t =
      (rew (x (.digital ⟨t.val, by omega⟩)) (u t) (x (.reward t))).toReal := rfl
@[simp, grind =] lemma dtRewardFactor_apply (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (t : Fin (tc + 1)) : dtRewardFactor rew u x t =
      (rew (x (.digital ⟨t.val, by omega⟩)) (u t) (x (.reward t))).toReal := rfl
/-- Prediction step factor $\phi_{t_c + 1 + k}^{\mathrm{step}} =
p(D_{t_c + 1 + k} \mid D_{t_c + k}, U_{t_c + k})$. -/
noncomputable def dtStepFactor (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (k : Fin predSteps) : ℝ :=
  if _ : k.val = 0 then (dyn (x (.digital ⟨tc, by omega⟩)) (u ⟨tc, Nat.lt_succ_self tc⟩)
    (x (.digital ⟨tc + 1 + k.val, by omega⟩))).toReal
  else (dyn (x (.digital ⟨tc + k.val, by omega⟩)) (x (.futureAction ⟨k.val - 1, by omega⟩))
    (x (.digital ⟨tc + 1 + k.val, by omega⟩))).toReal
/-- Definitional equality for `dtStepFactor`. -/
lemma dtStepFactor_def (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (k : Fin predSteps) : dtStepFactor dyn u x k =
      (if _ : k.val = 0 then (dyn (x (.digital ⟨tc, by omega⟩)) (u ⟨tc, Nat.lt_succ_self tc⟩)
          (x (.digital ⟨tc + 1 + k.val, by omega⟩))).toReal
       else (dyn (x (.digital ⟨tc + k.val, by omega⟩)) (x (.futureAction ⟨k.val - 1, by omega⟩))
          (x (.digital ⟨tc + 1 + k.val, by omega⟩))).toReal) := rfl
/-- Prediction policy control factor $\phi_{t_c + 1 + k}^{\mathrm{control}} =
p(U_{t_c + 1 + k} \mid D_{t_c + 1 + k})$. -/
noncomputable def dtControlFactor (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (k : Fin predSteps) : ℝ :=
  (π (x (.digital ⟨tc + 1 + k.val, by omega⟩)) (x (.futureAction k))).toReal
/-- Definitional equality for `dtControlFactor`. -/
lemma dtControlFactor_def (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (k : Fin predSteps) : dtControlFactor π x k =
      (π (x (.digital ⟨tc + 1 + k.val, by omega⟩)) (x (.futureAction k))).toReal := rfl
@[simp, grind =] lemma dtControlFactor_apply (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (k : Fin predSteps) : dtControlFactor π x k =
      (π (x (.digital ⟨tc + 1 + k.val, by omega⟩)) (x (.futureAction k))).toReal := rfl

private lemma dtPredictionCPT_digital_assim
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (t : Fin (tc + 1)) :
    dtPredictionCPT predSteps d₀ obsLik dyn rew u π (.digital ⟨t.val, by omega⟩)
        (fun w ↦ x w.1) (x (.digital ⟨t.val, by omega⟩)) = dtDynamicsFactor d₀ dyn u x t := by
  dsimp only [dtPredictionCPT, dtDynamicsFactor]
  by_cases ht0 : t.val = 0
  · simp [ht0]
  · have htc : t.val ≤ tc + 1 := Nat.le_of_lt t.isLt; simp [ht0, htc]

private lemma dtPredictionCPT_digital_pred
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (k : Fin predSteps) :
    dtPredictionCPT predSteps d₀ obsLik dyn rew u π (.digital ⟨tc + 1 + k.val, by omega⟩)
        (fun w ↦ x w.1) (x (.digital ⟨tc + 1 + k.val, by omega⟩)) = dtStepFactor dyn u x k := by
  dsimp only [dtPredictionCPT, dtStepFactor]
  rw [dite_eq_right (by omega : tc + 1 + k.val ≠ 0)]
  by_cases hk0 : k.val = 0
  · rw [dite_eq_left (by omega : tc + 1 + k.val ≤ tc + 1), dite_eq_left hk0,
      show (⟨tc + 1 + k.val - 1, by omega⟩ : Fin (tc + predSteps + 1)) = ⟨tc, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show (⟨tc + 1 + k.val - 1, by omega⟩ : Fin (tc + 1)) = ⟨tc, Nat.lt_succ_self tc⟩ from
        Fin.ext (by dsimp only; omega)]
  · rw [dite_eq_right (by omega : ¬ tc + 1 + k.val ≤ tc + 1), dite_eq_right hk0,
      show (⟨tc + 1 + k.val - 1, by omega⟩ : Fin (tc + predSteps + 1)) = ⟨tc + k.val, by omega⟩
        from Fin.ext (by dsimp only; omega),
      show (⟨tc + 1 + k.val - (tc + 2), by omega⟩ : Fin predSteps) = ⟨k.val - 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]

private def finSplitEquiv (tc predSteps : ℕ) :
    Fin (tc + predSteps + 1) ≃ Fin (tc + 1) ⊕ Fin predSteps :=
  (finCongr (by omega : tc + predSteps + 1 = (tc + 1) + predSteps)).trans finSumFinEquiv.symm

/-- **Exact joint factorization of the digital-twin prediction DBN**: `dtPredictionJointDist`
equals $\prod_{t=0}^{t_c} [\phi_t^{\mathrm{data}} \phi_t^{\mathrm{dynamics}}
\phi_t^{\mathrm{reward}}] \prod_{t=t_c+1}^{t_p} [\phi_t^{\mathrm{step}}
\phi_t^{\mathrm{control}}]$. -/
theorem dtPredictionJointDist_eq_prod (predSteps : ℕ)
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) :
    dtPredictionJointDist predSteps d₀ obsLik dyn rew u π x =
      (∏ t : Fin (tc + 1),
        dtDataFactor obsLik x t * dtDynamicsFactor d₀ dyn u x t * dtRewardFactor rew u x t) *
      (∏ k : Fin predSteps, dtStepFactor dyn u x k * dtControlFactor π x k) := by
  rw [dtPredictionJointDist_apply, ← (dtNodeEquivSum tc predSteps).symm.prod_comp,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hdig : (∏ t : Fin (tc + predSteps + 1), dtPredictionCPT predSteps d₀ obsLik dyn rew u π
        (.digital t) (fun w ↦ x w.1) (x (.digital t))) =
      (∏ t : Fin (tc + 1), dtDynamicsFactor d₀ dyn u x t) *
        (∏ k : Fin predSteps, dtStepFactor dyn u x k) := by
    rw [← (finSplitEquiv tc predSteps).symm.prod_comp, Fintype.prod_sum_type]; congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [show (finSplitEquiv tc predSteps).symm (.inl t) = ⟨t.val, by omega⟩ by
        ext; simp [finSplitEquiv]]
      exact dtPredictionCPT_digital_assim d₀ obsLik dyn rew u π x t
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [show (finSplitEquiv tc predSteps).symm (.inr k) = ⟨tc + 1 + k.val, by omega⟩ by
        ext; simp [finSplitEquiv]]
      exact dtPredictionCPT_digital_pred d₀ obsLik dyn rew u π x k
  change ((∏ t : Fin (tc + predSteps + 1), dtPredictionCPT predSteps d₀ obsLik dyn rew u π
        (.digital t) (fun w ↦ x w.1) (x (.digital t))) *
      ∏ t : Fin (tc + 1), dtDataFactor obsLik x t) *
    ((∏ t : Fin (tc + 1), dtRewardFactor rew u x t) *
      ∏ k : Fin predSteps, dtControlFactor π x k) = _
  rw [hdig]; simp only [Finset.prod_mul_distrib]; ring

/-- **Conditional prediction factorization**: dividing `dtPredictionJointDist` by the observation
evidence `Z = cylinderMarginal dtPredictionJointDist (dtObsSet tc predSteps) x` yields exact
proportionality to the product of assimilation and prediction factors. -/
theorem dtPredictionCondDist_proportional [Fintype D] [Fintype O] [Fintype RVal] [Fintype A]
    (predSteps : ℕ) (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) :
    dtPredictionJointDist predSteps d₀ obsLik dyn rew u π x /
        cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
          (dtObsSet tc predSteps) x =
      (cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
          (dtObsSet tc predSteps) x)⁻¹ *
        ((∏ t : Fin (tc + 1),
          dtDataFactor obsLik x t * dtDynamicsFactor d₀ dyn u x t * dtRewardFactor rew u x t) *
        (∏ k : Fin predSteps, dtStepFactor dyn u x k * dtControlFactor π x k)) := by
  rw [dtPredictionJointDist_eq_prod, div_eq_inv_mul]

/-- The conditional prediction distribution given observations `(O_0, ..., O_{tc})` sums to `1`
over all configurations agreeing with `x` on `dtObsSet tc predSteps`. -/
theorem sum_dtPredictionCondDist_eq_one [Fintype D] [Fintype O] [Fintype RVal] [Fintype A]
    (predSteps : ℕ) (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (hZ : 0 < cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
      (dtObsSet tc predSteps) x) :
    discreteEventProb
      (fun y ↦ dtPredictionJointDist predSteps d₀ obsLik dyn rew u π y /
        cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
          (dtObsSet tc predSteps) x)
      {y | ∀ v ∈ dtObsSet tc predSteps, y v = x v} = 1 := by
  classical
  let Z := cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
    (dtObsSet tc predSteps) x
  rw [discreteEventProb_eq_sum]; simp only [Set.mem_ofPred_eq]
  have hpush : (∑ y : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v,
        if ∀ v ∈ dtObsSet tc predSteps, y v = x v then
          dtPredictionJointDist predSteps d₀ obsLik dyn rew u π y / Z else 0) =
      (∑ y : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v,
        if ∀ v ∈ dtObsSet tc predSteps, y v = x v then
          dtPredictionJointDist predSteps d₀ obsLik dyn rew u π y else 0) / Z := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  rw [hpush, ← cylinderMarginal_eq_sum]; exact div_self hZ.ne'

/-- **Ancestral marginalization onto the assimilation graph**: marginalizing out all future
prediction states and future random actions recovers the exact assimilation product
$\prod_{t=0}^{t_c} [\phi_t^{\mathrm{data}} \phi_t^{\mathrm{dynamics}} \phi_t^{\mathrm{reward}}]$.
-/
theorem dtAssimilationMarginal_eq_prod [Fintype D] [Fintype O] [Fintype RVal] [Fintype A]
    (predSteps : ℕ) (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) :
    cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
        (dtAssimilationSet tc predSteps) x =
      ∏ t : Fin (tc + 1),
        dtDataFactor obsLik x t * dtDynamicsFactor d₀ dyn u x t * dtRewardFactor rew u x t := by
  let _ : Fintype (dtAssimilationSet tc predSteps) :=
    Fintype.ofEquiv _ (dtAssimilationEquiv tc predSteps).symm
  rw [dtPredictionJointDist_def,
    cylinderMarginal_bayesianJointDist_of_isAncestral
      (isAcyclic_dtPredictionDigraph tc predSteps)
      (isCondProbTableFamily_dtPredictionCPT predSteps d₀ obsLik dyn rew u π)
      (isAncestral_dtAssimilationSet tc predSteps) x,
    ← (dtAssimilationEquiv tc predSteps).symm.prod_comp,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hdig : (∏ t : Fin (tc + 1), dtPredictionCPT predSteps d₀ obsLik dyn rew u π
        (.digital ⟨t.val, by omega⟩) (fun w ↦ x w.1) (x (.digital ⟨t.val, by omega⟩))) =
      ∏ t : Fin (tc + 1), dtDynamicsFactor d₀ dyn u x t :=
    Finset.prod_congr rfl fun t _ ↦ dtPredictionCPT_digital_assim d₀ obsLik dyn rew u π x t
  change ((∏ t : Fin (tc + 1), dtPredictionCPT predSteps d₀ obsLik dyn rew u π
        (.digital ⟨t.val, by omega⟩) (fun w ↦ x w.1) (x (.digital ⟨t.val, by omega⟩))) *
      ∏ t : Fin (tc + 1), dtDataFactor obsLik x t) *
    ∏ t : Fin (tc + 1), dtRewardFactor rew u x t = _
  rw [hdig]; simp only [Finset.prod_mul_distrib]; ring

/-- **Conditional assimilation factorization**: conditioning the assimilation marginal on
observations `(O_0, ..., O_{tc})` yields exact proportionality to
$\prod_{t=0}^{t_c} [\phi_t^{\mathrm{data}} \phi_t^{\mathrm{dynamics}} \phi_t^{\mathrm{reward}}]$.
-/
theorem dtAssimilationCondDist_proportional [Fintype D] [Fintype O] [Fintype RVal] [Fintype A]
    (predSteps : ℕ) (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) :
    cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
        (dtAssimilationSet tc predSteps) x /
      cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
        (dtObsSet tc predSteps) x =
      (cylinderMarginal (dtPredictionJointDist predSteps d₀ obsLik dyn rew u π)
        (dtObsSet tc predSteps) x)⁻¹ *
        ∏ t : Fin (tc + 1),
          dtDataFactor obsLik x t * dtDynamicsFactor d₀ dyn u x t * dtRewardFactor rew u x t := by
  rw [dtAssimilationMarginal_eq_prod, div_eq_inv_mul]
end DigitalTwinCPT
end DigitalTwinDBN

/-! ### 3. Forward Digital-State Belief Propagation under Policy $\pi_{t_c}$ -/

section BeliefPropagation
variable {D A : Type*} [Fintype A] (dyn : D → A → PMF D) (π : D → PMF A)
/-- Policy-induced digital-state transition kernel
$P_{\pi}(d' \mid d) = \sum_{a \in \mathcal{A}} \pi(d, a)\, p(d' \mid d, a)$. -/
noncomputable def policyTransitionMatrix (d d' : D) : ℝ :=
  ∑ a : A, (π d a).toReal * (dyn d a d').toReal
/-- Definitional equality for `policyTransitionMatrix`. -/
lemma policyTransitionMatrix_def :
    policyTransitionMatrix dyn π =
      fun d d' ↦ ∑ a : A, (π d a).toReal * (dyn d a d').toReal := rfl
@[simp, grind =] lemma policyTransitionMatrix_apply (d d' : D) :
    policyTransitionMatrix dyn π d d' = ∑ a : A, (π d a).toReal * (dyn d a d').toReal := rfl
/-- Every entry of `policyTransitionMatrix dyn π` is nonnegative. -/
theorem policyTransitionMatrix_nonneg (d d' : D) : 0 ≤ policyTransitionMatrix dyn π d d' :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
/-- Every row of `policyTransitionMatrix dyn π` sums to `1`. -/
theorem sum_policyTransitionMatrix_eq_one [Fintype D] (d : D) :
    (∑ d' : D, policyTransitionMatrix dyn π d d') = 1 := by
  simp_rw [policyTransitionMatrix_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
/-- Every row `policyTransitionMatrix dyn π d` is a valid probability distribution on `D`. -/
theorem isProbDist_policyTransitionMatrix_row [Fintype D] (d : D) :
    IsProbDist (policyTransitionMatrix dyn π d) :=
  isProbDist_iff.mpr ⟨policyTransitionMatrix_nonneg dyn π d,
    sum_policyTransitionMatrix_eq_one dyn π d⟩
/-- One-step forward digital-state belief propagation under policy `π`:
$b'(d') = \sum_{d} b(d) \, P_\pi(d' \mid d)$. -/
noncomputable def beliefPropagateStep [Fintype D] (b : D → ℝ) (d' : D) : ℝ :=
  ∑ d : D, b d * policyTransitionMatrix dyn π d d'
/-- Definitional equality for `beliefPropagateStep`. -/
lemma beliefPropagateStep_def [Fintype D] (b : D → ℝ) :
    beliefPropagateStep dyn π b = fun d' ↦ ∑ d : D, b d * policyTransitionMatrix dyn π d d' := rfl
@[simp, grind =] lemma beliefPropagateStep_apply [Fintype D] (b : D → ℝ) (d' : D) :
    beliefPropagateStep dyn π b d' = ∑ d : D, b d * policyTransitionMatrix dyn π d d' := rfl
/-- One-step forward belief propagation preserves `IsProbDist`. -/
theorem isProbDist_beliefPropagateStep [Fintype D] {b : D → ℝ} (hb : IsProbDist b) :
    IsProbDist (beliefPropagateStep dyn π b) := by
  rw [isProbDist_iff]
  refine ⟨fun d' ↦ Finset.sum_nonneg fun d _ ↦
    mul_nonneg (hb.nonneg d) (policyTransitionMatrix_nonneg dyn π d d'), ?_⟩
  simp_rw [beliefPropagateStep_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_policyTransitionMatrix_eq_one, mul_one]; exact hb.sum_eq_one
/-- `n`-step forward digital-state belief propagation under stationary policy `π`. -/
noncomputable def beliefPropagate [Fintype D] (n : ℕ) (b : D → ℝ) : D → ℝ :=
  (beliefPropagateStep dyn π)^[n] b
/-- Definitional equality for `beliefPropagate`. -/
lemma beliefPropagate_def [Fintype D] (n : ℕ) (b : D → ℝ) :
    beliefPropagate dyn π n b = (beliefPropagateStep dyn π)^[n] b := rfl
@[simp, grind =] lemma beliefPropagate_zero [Fintype D] (b : D → ℝ) :
    beliefPropagate dyn π 0 b = b := rfl
@[simp, grind =] lemma beliefPropagate_succ [Fintype D] (n : ℕ) (b : D → ℝ) :
    beliefPropagate dyn π (n + 1) b = beliefPropagateStep dyn π (beliefPropagate dyn π n b) :=
  Function.iterate_succ_apply' _ n b
/-- Multi-step forward belief propagation preserves `IsProbDist` for every horizon `n : ℕ`. -/
theorem isProbDist_beliefPropagate [Fintype D] (n : ℕ) {b : D → ℝ} (hb : IsProbDist b) :
    IsProbDist (beliefPropagate dyn π n b) := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [beliefPropagate_succ]; exact isProbDist_beliefPropagateStep dyn π ih
end BeliefPropagation

/-- Substitute action `a` at future action node `k` inside a DBN configuration `x`. -/
def dtUpdateFutureAction {D O RVal A : Type u} {tc predSteps : ℕ}
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (k : Fin predSteps) (a : A) :
    ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v
  | .digital t => x (.digital t) | .obs t => x (.obs t) | .reward t => x (.reward t)
  | .futureAction j => if j = k then a else x (.futureAction j)
@[simp, grind =] lemma dtUpdateFutureAction_digital {D O RVal A : Type u} {tc predSteps : ℕ}
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (k : Fin predSteps) (a : A)
    (t : Fin (tc + predSteps + 1)) :
    dtUpdateFutureAction x k a (.digital t) = x (.digital t) := rfl
@[simp, grind =] lemma dtUpdateFutureAction_obs {D O RVal A : Type u} {tc predSteps : ℕ}
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (k : Fin predSteps) (a : A)
    (t : Fin (tc + 1)) : dtUpdateFutureAction x k a (.obs t) = x (.obs t) := rfl
@[simp, grind =] lemma dtUpdateFutureAction_reward {D O RVal A : Type u} {tc predSteps : ℕ}
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (k : Fin predSteps) (a : A)
    (t : Fin (tc + 1)) : dtUpdateFutureAction x k a (.reward t) = x (.reward t) := rfl
@[simp, grind =] lemma dtUpdateFutureAction_futureAction {D O RVal A : Type u} {tc predSteps : ℕ}
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v) (k j : Fin predSteps) (a : A) :
    dtUpdateFutureAction x k a (.futureAction j) = if j = k then a else x (.futureAction j) := rfl
/-- Marginalizing out the future random action `U_{tc + 1 + k}` between consecutive prediction
digital states yields the policy-induced transition kernel `policyTransitionMatrix dyn π`. -/
theorem sum_dtControlFactor_mul_dtStepFactor_eq_policyTransitionMatrix
    {D O RVal A : Type u} [Fintype A] {tc predSteps : ℕ}
    (dyn : D → A → PMF D) (u : Fin (tc + 1) → A) (π : D → PMF A)
    (x : ∀ v : DTNode tc predSteps, DTNodeVal D O RVal A v)
    (k : Fin predSteps) (hk : k.val + 1 < predSteps) :
    (∑ a : A, dtControlFactor π (dtUpdateFutureAction x k a) k *
        dtStepFactor dyn u (dtUpdateFutureAction x k a) ⟨k.val + 1, hk⟩) =
      policyTransitionMatrix dyn π
        (x (.digital ⟨tc + 1 + k.val, by omega⟩))
        (x (.digital ⟨tc + 2 + k.val, by omega⟩)) := by
  dsimp only [policyTransitionMatrix]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [dtControlFactor, dtStepFactor]
  rw [dite_eq_right (Nat.succ_ne_zero k.val),
    show (⟨tc + (k.val + 1), by omega⟩ : Fin (tc + predSteps + 1)) = ⟨tc + 1 + k.val, by omega⟩
      from Fin.ext (by dsimp only; omega),
    show (⟨tc + 1 + (k.val + 1), by omega⟩ : Fin (tc + predSteps + 1)) = ⟨tc + 2 + k.val, by omega⟩
      from Fin.ext (by dsimp only; omega),
    show (⟨k.val + 1 - 1, by omega⟩ : Fin predSteps) = k from Fin.ext (by dsimp only; omega)]
  simp [dtUpdateFutureAction]

/-! ### 4. Nontrivial Intended-Domain Witness -/

section ConcreteWitness
private noncomputable def wBool (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF Bool :=
  (isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> simp <;> linarith,
    by rw [Fintype.sum_bool]; simp⟩ : IsProbDist (fun b ↦ if b then p else 1 - p)).toPMF
private lemma wBool_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) :
    0 < (wBool p h0.le h1.le b).toReal := by
  dsimp only [wBool]; rw [IsProbDist.toReal_toPMF_apply]; cases b <;> simp <;> linarith
private noncomputable def wFin2 (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF (Fin 2) :=
  (isProbDist_binaryPrior h0 h1).toPMF
private lemma wFin2_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (i : Fin 2) :
    0 < (wFin2 p h0.le h1.le i).toReal := by
  dsimp only [wFin2]; rw [IsProbDist.toReal_toPMF_apply]; fin_cases i
  · change 0 < binaryPrior p 0; rw [binaryPrior_zero]; exact h0
  · change 0 < binaryPrior p 1; rw [binaryPrior_one]; linarith

/-- Nontrivial intended-domain witness with `D = Fin 2`, `O = Bool`, `RVal = Fin 2`, `A = Bool`,
`tc = 1`, `predSteps = 2`: non-degenerate prior, noisy sensor model, action-dependent dynamics,
reward kernel, state-dependent policy with distinct argmax actions, strictly positive observation
evidence and trajectory history probability, Bayesian factorization, directed global and local
Markov properties, and valid multi-step belief propagation. -/
theorem exists_nontrivial_digitalTwinPGM_witness :
    ∃ (d₀ : PMF (Fin 2)) (obsLik : Fin 2 → PMF Bool) (dyn : Fin 2 → Bool → PMF (Fin 2))
      (rew : Fin 2 → Bool → PMF (Fin 2)) (u : Fin 2 → Bool) (π : Fin 2 → PMF Bool)
      (x₀ : ∀ v : DTNode 1 2, DTNodeVal (Fin 2) Bool (Fin 2) Bool v),
      argmaxAction π 0 = true ∧ argmaxAction π 1 = false ∧
      (dtPredictionDigraph 1 2).IsAcyclic ∧
      (dtPredictionDigraph 1 2).IsAncestral (dtAssimilationSet 1 2) ∧
      IsCondProbTableFamily (dtPredictionDigraph 1 2) (dtPredictionCPT 2 d₀ obsLik dyn rew u π) ∧
      IsProbDist (dtPredictionJointDist 2 d₀ obsLik dyn rew u π) ∧
      HasBayesianFactorization (dtPredictionDigraph 1 2)
        (dtPredictionJointDist 2 d₀ obsLik dyn rew u π) ∧
      IsDirectedGlobalMarkov (dtPredictionDigraph 1 2)
        (configCondIndep (isProbDist_dtPredictionJointDist 2 d₀ obsLik dyn rew u π)) ∧
      IsDirectedLocalMarkov (dtPredictionDigraph 1 2)
        (configCondIndep (isProbDist_dtPredictionJointDist 2 d₀ obsLik dyn rew u π)) ∧
      0 < cylinderMarginal (dtPredictionJointDist 2 d₀ obsLik dyn rew u π) (dtObsSet 1 2) x₀ ∧
      IsProbDist (beliefPropagate dyn π 2 d₀.toProbDist) ∧
      0 < discreteEventProb (finiteHorizonTrajDist d₀ dyn (fun _ : Fin 2 ↦ π))
        (trajHistoryEvent (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ true)) := by
  let d₀ := wFin2 (3 / 4) (by norm_num) (by norm_num)
  let obsLik : Fin 2 → PMF Bool := fun d ↦
    if d = 0 then wBool (4 / 5) (by norm_num) (by norm_num)
    else wBool (1 / 5) (by norm_num) (by norm_num)
  let dyn : Fin 2 → Bool → PMF (Fin 2) := fun d a ↦
    if d = 0 then if a then wFin2 (7 / 10) (by norm_num) (by norm_num)
      else wFin2 (9 / 10) (by norm_num) (by norm_num)
    else wFin2 (1 / 10) (by norm_num) (by norm_num)
  let rew : Fin 2 → Bool → PMF (Fin 2) := fun d a ↦
    if d = 0 then if a then wFin2 (1 / 10) (by norm_num) (by norm_num)
      else wFin2 (1 / 5) (by norm_num) (by norm_num)
    else wFin2 (4 / 5) (by norm_num) (by norm_num)
  let u : Fin 2 → Bool := fun t ↦ decide (t = 0)
  let π : Fin 2 → PMF Bool := fun d ↦
    if d = 0 then wBool (3 / 4) (by norm_num) (by norm_num)
    else wBool (1 / 4) (by norm_num) (by norm_num)
  let x₀ : ∀ v : DTNode 1 2, DTNodeVal (Fin 2) Bool (Fin 2) Bool v
    | .digital _ => (0 : Fin 2) | .obs _ => true | .reward _ => (1 : Fin 2)
    | .futureAction _ => true
  have hd₀ : ∀ d, 0 < (d₀ d).toReal := fun d ↦ wFin2_pos (by norm_num) (by norm_num) d
  have hobs : ∀ d o, 0 < (obsLik d o).toReal := fun d o ↦ by
    dsimp only [obsLik]; split_ifs <;> exact wBool_pos (by norm_num) (by norm_num) o
  have hdyn : ∀ d a d', 0 < (dyn d a d').toReal := fun d a d' ↦ by
    dsimp only [dyn]; split_ifs <;> exact wFin2_pos (by norm_num) (by norm_num) d'
  have hrew : ∀ d a r, 0 < (rew d a r).toReal := fun d a r ↦ by
    dsimp only [rew]; split_ifs <;> exact wFin2_pos (by norm_num) (by norm_num) r
  have hπ : ∀ d a, 0 < (π d a).toReal := fun d a ↦ by
    dsimp only [π]; split_ifs <;> exact wBool_pos (by norm_num) (by norm_num) a
  have harg0 : argmaxAction π 0 = true := by
    by_contra hne; have hf : argmaxAction π 0 = false := by cases h : argmaxAction π 0 <;> simp_all
    have hle := toReal_le_toReal_argmaxAction π 0 true
    rw [hf] at hle; dsimp only [π, wBool] at hle
    simp only [↓reduceIte, IsProbDist.toReal_toPMF_apply] at hle; norm_num at hle
  have harg1 : argmaxAction π 1 = false := by
    by_contra hne; have ht : argmaxAction π 1 = true := by cases h : argmaxAction π 1 <;> simp_all
    have hle := toReal_le_toReal_argmaxAction π 1 false
    rw [ht] at hle; dsimp only [π, wBool] at hle
    simp only [one_ne_zero, ↓reduceIte, IsProbDist.toReal_toPMF_apply] at hle; norm_num at hle
  have hjoint : 0 < dtPredictionJointDist 2 d₀ obsLik dyn rew u π x₀ := by
    rw [dtPredictionJointDist_eq_prod]
    refine mul_pos (Finset.prod_pos fun t _ ↦ mul_pos (mul_pos (hobs _ _) ?_) (hrew _ _ _))
      (Finset.prod_pos fun k _ ↦ mul_pos ?_ (hπ _ _))
    · dsimp only [dtDynamicsFactor]; split_ifs <;> [exact hd₀ _; exact hdyn _ _ _]
    · dsimp only [dtStepFactor]; split_ifs <;> exact hdyn _ _ _
  have hZ : 0 < cylinderMarginal (dtPredictionJointDist 2 d₀ obsLik dyn rew u π)
      (dtObsSet 1 2) x₀ := by
    have hle := cylinderMarginal_mono_subset
      (isProbDist_dtPredictionJointDist 2 d₀ obsLik dyn rew u π).nonneg
      (Set.subset_univ (dtObsSet 1 2)) x₀
    rw [cylinderMarginal_univ] at hle; exact lt_of_lt_of_le hjoint hle
  have htraj : 0 < discreteEventProb (finiteHorizonTrajDist d₀ dyn (fun _ : Fin 2 ↦ π))
      (trajHistoryEvent (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ true)) := by
    let τ₀ : (Fin 3 → Fin 2) × (Fin 2 → Bool) := (fun _ ↦ 0, fun _ ↦ true)
    have hsing : discreteEventProb (finiteHorizonTrajDist d₀ dyn (fun _ : Fin 2 ↦ π)) {τ₀} =
        finiteHorizonTrajDist d₀ dyn (fun _ : Fin 2 ↦ π) τ₀ := by
      classical rw [discreteEventProb_eq_sum, Finset.sum_eq_single τ₀]
      · simp
      · exact fun _ _ hne ↦ ite_eq_right hne
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hsub : ({τ₀} : Set ((Fin 3 → Fin 2) × (Fin 2 → Bool))) ⊆
        trajHistoryEvent (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ true) :=
      Set.singleton_subset_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    have hle := discreteEventProb_mono
      (finiteHorizonTrajDist_nonneg d₀ dyn (fun _ : Fin 2 ↦ π)) hsub
    rw [hsing] at hle
    exact lt_of_lt_of_le
      (mul_pos (hd₀ _) (Finset.prod_pos fun _ _ ↦ mul_pos (hπ _ _) (hdyn _ _ _))) hle
  exact ⟨d₀, obsLik, dyn, rew, u, π, x₀, harg0, harg1,
    isAcyclic_dtPredictionDigraph 1 2, isAncestral_dtAssimilationSet 1 2,
    isCondProbTableFamily_dtPredictionCPT 2 d₀ obsLik dyn rew u π,
    isProbDist_dtPredictionJointDist 2 d₀ obsLik dyn rew u π,
    hasBayesianFactorization_dtPredictionJointDist 2 d₀ obsLik dyn rew u π,
    isDirectedGlobalMarkov_dtPredictionJointDist 2 d₀ obsLik dyn rew u π,
    isDirectedLocalMarkov_dtPredictionJointDist 2 d₀ obsLik dyn rew u π,
    hZ, isProbDist_beliefPropagate dyn π 2 d₀.isProbDist_toProbDist, htraj⟩
end ConcreteWitness

end Papers.arxiv_2407_20490
