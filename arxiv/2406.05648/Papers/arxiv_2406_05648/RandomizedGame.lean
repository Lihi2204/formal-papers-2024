module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Shapiro, Yan Li,
   "Distributionally robust stochastic optimal control", arXiv:2406.05648,
   https://arxiv.org/abs/2406.05648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2406_05648.DynamicEquations

import Mathlib.Topology.Compactness.Compact

/-!
# Full-History Randomized Dynamic Game Formulation and Verification

Full state-action-disturbance histories, randomized controller policies acting on full histories,
history-dependent Nature policies, recursive kernel rollout laws, and Bellman verification for
the randomized min-max distributionally robust dynamic game (`arXiv:2406.05648`), formalized in
standard Lean axioms.

## Main declarations

- `StochasticControlProblem.FullHistory`, `StochasticControlProblem.emptyFullHistory`,
  `StochasticControlProblem.appendFullHistory`, `StochasticControlProblem.initFullHistory`,
  `StochasticControlProblem.lastActionDist`, `StochasticControlProblem.truncateFullHistory`,
  `StochasticControlProblem.prefixFullHistory`,
  `StochasticControlProblem.appendFullHistoryMeasurableEquiv`,
  `StochasticControlProblem.fullHistoryState`, `StochasticControlProblem.fullHistoryDist`,
  `StochasticControlProblem.fullHistoryTotalCost`.
- `StochasticControlProblem.FullRandomizedPolicy`,
  `StochasticControlProblem.RandomizedPolicy.toFullRandomizedPolicy`,
  `StochasticControlProblem.PurePolicy.toFullRandomizedPolicy`,
  `StochasticControlProblem.FullNaturePolicy`,
  `StochasticControlProblem.FullNaturePolicy.IsAdmissible`,
  `StochasticControlProblem.prefixRandGameLaw`, `StochasticControlProblem.jointRandGameLaw`,
  `StochasticControlProblem.randGameExpectedCost`, `StochasticControlProblem.randGameValue`.
- `randGameExpectedCost_le_randValueFun_of_bellmanOptimal`,
  `exists_admissible_fullNaturePolicy_eps_optimal`,
  `randGameValue_eq_randValueFun_and_bellmanOptimal_isMinOn`.

## Source correspondence

- `\eqref{histor}`, `\eqref{randsoc-2}`, `\eqref{depen-1-random}`, `\eqref{opt_policy_randomized}`,
  `\label{pr-cont2-nonrandom}`: `FullHistory`, `FullRandomizedPolicy`, `FullNaturePolicy`,
  `jointRandGameLaw`, `randGameExpectedCost`, `randGameValue`,
  `randGameExpectedCost_le_randValueFun_of_bellmanOptimal`,
  `exists_admissible_fullNaturePolicy_eps_optimal`,
  `randGameValue_eq_randValueFun_and_bellmanOptimal_isMinOn`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2406_05648

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Full State-Action-Disturbance Histories -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- Full trajectory history up to stage `k`, recording the initial state $x_1$ and all realized
control-disturbance pairs $((u_0, \xi_0), \ldots, (u_{k-1}, \xi_{k-1}))$. -/
abbrev FullHistory (k : Fin (T + 1)) :=
  P.StateSpace 0 ×
    (∀ s : Fin k.1, P.CtrlElem (P.distIndex k s) × P.DistElem (P.distIndex k s))

/-- Initial full history `(x₁, empty)` at stage `0`. -/
def emptyFullHistory (x₁ : P.StateSpace 0) : P.FullHistory 0 :=
  (x₁, fun s ↦ Fin.elim0 s)

lemma eq_emptyFullHistory (fh : P.FullHistory 0) : fh = P.emptyFullHistory fh.1 :=
  Prod.ext rfl (funext fun s ↦ Fin.elim0 s)

/-- Append a stage-`t` control-disturbance pair `(u_t, ξ_t)` to a full history up to `t`. -/
def appendFullHistory {t : Fin T} (fh : P.FullHistory t.castSucc)
    (q : P.CtrlElem t × P.DistElem t) : P.FullHistory t.succ :=
  (fh.1, Fin.snoc
    (α := fun s : Fin t.succ.1 ↦
      P.CtrlElem (P.distIndex t.succ s) × P.DistElem (P.distIndex t.succ s))
    fh.2 q)

/-- Drop the last control-disturbance pair of a full history up to `t.succ`. -/
def initFullHistory {t : Fin T} (fh : P.FullHistory t.succ) : P.FullHistory t.castSucc :=
  (fh.1, fun s ↦ fh.2 s.castSucc)

/-- Extract the last control-disturbance pair `(u_t, ξ_t)` from a full history up to `t.succ`. -/
def lastActionDist {t : Fin T} (fh : P.FullHistory t.succ) : P.CtrlElem t × P.DistElem t :=
  fh.2 (Fin.last t.1)

/-- Truncate a terminal full trajectory to prefix stage `k`. -/
def truncateFullHistory {k : Fin (T + 1)} (fh : P.FullHistory (Fin.last T)) : P.FullHistory k :=
  (fh.1, fun s ↦ fh.2 (P.distIndex k s))

/-- Extract a prefix full history of length `s` from a longer full history
`fh : P.FullHistory k`. -/
def prefixFullHistory {k : Fin (T + 1)} (fh : P.FullHistory k) (s : Fin k.1) :
    P.FullHistory (P.distIndex k s).castSucc :=
  (fh.1, fun j ↦ fh.2 ⟨j.1, j.2.trans s.2⟩)

@[simp] lemma appendFullHistory_fst {t : Fin T} (fh : P.FullHistory t.castSucc)
    (q : P.CtrlElem t × P.DistElem t) : (P.appendFullHistory fh q).1 = fh.1 := rfl
@[simp] lemma appendFullHistory_castSucc {t : Fin T} (fh : P.FullHistory t.castSucc)
    (q : P.CtrlElem t × P.DistElem t) (j : Fin t.castSucc.1) :
    (P.appendFullHistory fh q).2 j.castSucc = fh.2 j :=
  Fin.snoc_castSucc
    (α := fun s : Fin t.succ.1 ↦
      P.CtrlElem (P.distIndex t.succ s) × P.DistElem (P.distIndex t.succ s))
    q fh.2 j
@[simp] lemma appendFullHistory_last {t : Fin T} (fh : P.FullHistory t.castSucc)
    (q : P.CtrlElem t × P.DistElem t) : (P.appendFullHistory fh q).2 (Fin.last t.1) = q :=
  Fin.snoc_last
    (α := fun s : Fin t.succ.1 ↦
      P.CtrlElem (P.distIndex t.succ s) × P.DistElem (P.distIndex t.succ s))
    q fh.2
@[simp, grind =] lemma initFullHistory_appendFullHistory {t : Fin T} (fh : P.FullHistory t.castSucc)
    (q : P.CtrlElem t × P.DistElem t) :
    P.initFullHistory (P.appendFullHistory fh q) = fh :=
  Prod.ext rfl (funext fun s ↦ P.appendFullHistory_castSucc fh q s)
@[simp, grind =] lemma lastActionDist_appendFullHistory {t : Fin T} (fh : P.FullHistory t.castSucc)
    (q : P.CtrlElem t × P.DistElem t) :
    P.lastActionDist (P.appendFullHistory fh q) = q :=
  P.appendFullHistory_last fh q
@[simp, grind =] lemma appendFullHistory_initFullHistory_lastActionDist {t : Fin T}
    (fh : P.FullHistory t.succ) :
    P.appendFullHistory (P.initFullHistory fh) (P.lastActionDist fh) = fh := by
  refine Prod.ext rfl (funext fun s ↦ ?_)
  induction s using Fin.lastCases with
  | last => exact P.appendFullHistory_last _ _
  | cast j => exact P.appendFullHistory_castSucc _ _ j
lemma truncateFullHistory_zero (fh : P.FullHistory (Fin.last T)) :
    P.truncateFullHistory (k := 0) fh = P.emptyFullHistory fh.1 :=
  P.eq_emptyFullHistory _
lemma truncateFullHistory_last (fh : P.FullHistory (Fin.last T)) :
    P.truncateFullHistory (k := Fin.last T) fh = fh := rfl
@[simp] lemma prefixFullHistory_appendFullHistory_castSucc {t : Fin T}
    (fh : P.FullHistory t.castSucc) (q : P.CtrlElem t × P.DistElem t) (j : Fin t.castSucc.1) :
    P.prefixFullHistory (P.appendFullHistory fh q) j.castSucc = P.prefixFullHistory fh j :=
  Prod.ext rfl (funext fun i ↦ P.appendFullHistory_castSucc fh q ⟨i.1, i.2.trans j.2⟩)
@[simp] lemma prefixFullHistory_appendFullHistory_last {t : Fin T}
    (fh : P.FullHistory t.castSucc) (q : P.CtrlElem t × P.DistElem t) :
    P.prefixFullHistory (P.appendFullHistory fh q) (Fin.last t.1) = fh :=
  Prod.ext rfl (funext fun i ↦ P.appendFullHistory_castSucc fh q i)

@[fun_prop] theorem continuous_appendFullHistory (t : Fin T) :
    Continuous (fun p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t) ↦
      P.appendFullHistory p.1 p.2) := by
  refine continuous_fst.fst.prodMk (continuous_pi fun s ↦ ?_)
  induction s using Fin.lastCases with
  | last =>
      have heq : (fun p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t) ↦
          Fin.snoc
            (α := fun s : Fin t.succ.1 ↦
              P.CtrlElem (P.distIndex t.succ s) × P.DistElem (P.distIndex t.succ s))
            p.1.2 p.2 (Fin.last t.1)) = fun p ↦ p.2 :=
        funext fun p ↦ P.appendFullHistory_last p.1 p.2
      rw [heq]; exact continuous_snd
  | cast j =>
      have heq : (fun p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t) ↦
          Fin.snoc
            (α := fun s : Fin t.succ.1 ↦
              P.CtrlElem (P.distIndex t.succ s) × P.DistElem (P.distIndex t.succ s))
            p.1.2 p.2 j.castSucc) = fun p ↦ p.1.2 j :=
        funext fun p ↦ P.appendFullHistory_castSucc p.1 p.2 j
      rw [heq]; exact (continuous_apply j).comp continuous_fst.snd

@[fun_prop] theorem continuous_initFullHistory (t : Fin T) :
    Continuous (fun fh : P.FullHistory t.succ ↦ P.initFullHistory fh) :=
  continuous_fst.prodMk (continuous_pi fun s ↦ (continuous_apply s.castSucc).comp continuous_snd)

@[fun_prop] theorem continuous_lastActionDist (t : Fin T) :
    Continuous (fun fh : P.FullHistory t.succ ↦ P.lastActionDist fh) :=
  (continuous_apply (Fin.last t.1)).comp continuous_snd

@[fun_prop] theorem measurable_appendFullHistory (t : Fin T) :
    Measurable (fun p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t) ↦
      P.appendFullHistory p.1 p.2) :=
  (P.continuous_appendFullHistory t).measurable

@[fun_prop] theorem measurable_initFullHistory (t : Fin T) :
    Measurable (fun fh : P.FullHistory t.succ ↦ P.initFullHistory fh) :=
  (P.continuous_initFullHistory t).measurable

@[fun_prop] theorem measurable_lastActionDist (t : Fin T) :
    Measurable (fun fh : P.FullHistory t.succ ↦ P.lastActionDist fh) :=
  (P.continuous_lastActionDist t).measurable

@[fun_prop] theorem measurable_truncateFullHistory (k : Fin (T + 1)) :
    Measurable (fun fh : P.FullHistory (Fin.last T) ↦ P.truncateFullHistory (k := k) fh) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
    (measurable_pi_apply (P.distIndex k s)).comp measurable_snd)

/-- Measurable equivalence decomposing a full history at `t.succ` into prefix `t.castSucc` and
last control-disturbance pair `(u_t, ξ_t)`. -/
def appendFullHistoryMeasurableEquiv (t : Fin T) :
    P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t) ≃ᵐ P.FullHistory t.succ where
  toFun p := P.appendFullHistory p.1 p.2
  invFun fh := (P.initFullHistory fh, P.lastActionDist fh)
  left_inv p := Prod.ext
    (P.initFullHistory_appendFullHistory p.1 p.2) (P.lastActionDist_appendFullHistory p.1 p.2)
  right_inv fh := P.appendFullHistory_initFullHistory_lastActionDist fh
  measurable_toFun := P.measurable_appendFullHistory t
  measurable_invFun := (P.measurable_initFullHistory t).prodMk (P.measurable_lastActionDist t)

@[simp] lemma appendFullHistoryMeasurableEquiv_apply (t : Fin T)
    (p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t)) :
    P.appendFullHistoryMeasurableEquiv t p = P.appendFullHistory p.1 p.2 := rfl

@[simp] lemma appendFullHistoryMeasurableEquiv_symm_apply (t : Fin T)
    (fh : P.FullHistory t.succ) :
    (P.appendFullHistoryMeasurableEquiv t).symm fh =
      (P.initFullHistory fh, P.lastActionDist fh) := rfl

/-- Deterministic state $x_k$ realized along a full trajectory `fh : P.FullHistory k`. -/
def fullHistoryState : ∀ k : Fin (T + 1), P.FullHistory k → P.StateSpace k :=
  Fin.induction (fun fh ↦ fh.1) fun t prev fh ↦
    P.transition t (prev (P.initFullHistory fh))
      (P.lastActionDist fh).1.1 (P.lastActionDist fh).2.1

@[simp, grind =] lemma fullHistoryState_zero (fh : P.FullHistory 0) :
    P.fullHistoryState 0 fh = fh.1 := by simp [fullHistoryState]

@[simp, grind =] lemma fullHistoryState_succ (t : Fin T) (fh : P.FullHistory t.succ) :
    P.fullHistoryState t.succ fh =
      P.transition t (P.fullHistoryState t.castSucc (P.initFullHistory fh))
        (P.lastActionDist fh).1.1 (P.lastActionDist fh).2.1 := by
  simp [fullHistoryState]

/-- Disturbance history $\xi_{[k]}$ projected from a full trajectory `fh : P.FullHistory k`. -/
def fullHistoryDist (k : Fin (T + 1)) (fh : P.FullHistory k) : P.DistHistory k :=
  fun s ↦ (fh.2 s).2

@[simp, grind =] lemma fullHistoryDist_zero (fh : P.FullHistory 0) :
    P.fullHistoryDist 0 fh = P.emptyHistory := P.eq_emptyHistory _

@[simp, grind =] lemma fullHistoryDist_appendFullHistory {t : Fin T}
    (fh : P.FullHistory t.castSucc) (q : P.CtrlElem t × P.DistElem t) :
    P.fullHistoryDist t.succ (P.appendFullHistory fh q) =
      P.appendHistory (P.fullHistoryDist t.castSucc fh) q.2 := by
  refine funext fun s ↦ ?_
  induction s using Fin.lastCases with
  | last => simp [fullHistoryDist, appendFullHistory_last, appendHistory_last]
  | cast j => simp [fullHistoryDist, appendFullHistory_castSucc, appendHistory_castSucc]

@[fun_prop] theorem continuous_fullHistoryDist (k : Fin (T + 1)) :
    Continuous (P.fullHistoryDist k) :=
  continuous_pi fun s ↦ continuous_snd.comp ((continuous_apply s).comp continuous_snd)

@[fun_prop] theorem measurable_fullHistoryDist (k : Fin (T + 1)) :
    Measurable (P.fullHistoryDist k) :=
  (P.continuous_fullHistoryDist k).measurable

theorem continuous_fullHistoryState (hP : P.IsCompactContinuousProblem) (k : Fin (T + 1)) :
    Continuous (P.fullHistoryState k) := by
  induction k using Fin.induction with
  | zero =>
      have heq : P.fullHistoryState 0 = fun fh ↦ fh.1 := funext P.fullHistoryState_zero
      rw [heq]; exact continuous_fst
  | succ t ih =>
      have hinit := ih.comp (P.continuous_initFullHistory t)
      have hctrl :=
        continuous_subtype_val.comp (continuous_fst.comp (P.continuous_lastActionDist t))
      have hdist :=
        continuous_subtype_val.comp (continuous_snd.comp (P.continuous_lastActionDist t))
      have heq : P.fullHistoryState t.succ = fun fh ↦
          P.transition t (P.fullHistoryState t.castSucc (P.initFullHistory fh))
            (P.lastActionDist fh).1.1 (P.lastActionDist fh).2.1 :=
        funext (P.fullHistoryState_succ t)
      rw [heq]; exact (hP.continuous_transition t).comp (hinit.prodMk (hctrl.prodMk hdist))

theorem measurable_fullHistoryState (hP : P.IsCompactContinuousProblem) (k : Fin (T + 1)) :
    Measurable (P.fullHistoryState k) :=
  (P.continuous_fullHistoryState hP k).measurable

/-- Pathwise total cost $\sum_{t=1}^T f_t(x_t, u_t, \xi_t) + f_{T+1}(x_{T+1})$ along a full
trajectory `fh : P.FullHistory (Fin.last T)`. -/
def fullHistoryTotalCost (fh : P.FullHistory (Fin.last T)) : ℝ :=
  (∑ t : Fin T,
    P.stageCost t (P.fullHistoryState t.castSucc (P.truncateFullHistory (k := t.castSucc) fh))
      (fh.2 t).1.1 (fh.2 t).2.1) +
    P.terminalCost (P.fullHistoryState (Fin.last T) fh)

lemma fullHistoryTotalCost_def :
    P.fullHistoryTotalCost = fun fh ↦
      (∑ t : Fin T,
        P.stageCost t (P.fullHistoryState t.castSucc (P.truncateFullHistory (k := t.castSucc) fh))
          (fh.2 t).1.1 (fh.2 t).2.1) +
        P.terminalCost (P.fullHistoryState (Fin.last T) fh) := rfl

/-! ### Full-History Randomized Policies, Nature Policies, and Game Rollout Law -/

/-- Randomized Borel-measurable controller policy $\mu = (\mu_1, \ldots, \mu_T) \in \widehat{\Pi}$
mapping each full history $\mathfrak{h}_t$ to a Borel probability measure
$\mu_t(\mathfrak{h}_t) \in \mathcal{C}_t = \mathcal{P}(\mathcal{U}_t)$. -/
def FullRandomizedPolicy : Type _ :=
  {μ : ∀ t : Fin T, P.FullHistory t.castSucc → ProbabilityMeasure (P.CtrlElem t) //
    ∀ t, Measurable (μ t)}

namespace FullRandomizedPolicy
variable {P}
instance instDFunLike : DFunLike P.FullRandomizedPolicy (Fin T)
    (fun t ↦ P.FullHistory t.castSucc → ProbabilityMeasure (P.CtrlElem t)) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
@[ext] theorem ext {μ₁ μ₂ : P.FullRandomizedPolicy} (h : ∀ t fh, μ₁ t fh = μ₂ t fh) :
    μ₁ = μ₂ := Subtype.ext (funext fun t ↦ funext fun fh ↦ h t fh)
@[fun_prop] theorem measurable (μ : P.FullRandomizedPolicy) (t : Fin T) : Measurable (μ t) := μ.2 t

/-- View stage `t` of a full-history randomized policy `μ` as a Markov kernel into
$\mathcal{U}_t$. -/
noncomputable def toKernel (μ : P.FullRandomizedPolicy) (t : Fin T) :
    ProbabilityTheory.Kernel (P.FullHistory t.castSucc) (P.CtrlElem t) where
  toFun fh := (μ t fh : Measure (P.CtrlElem t))
  measurable' := measurable_subtype_coe.comp (μ.measurable t)

instance instIsMarkovKernelToKernel (μ : P.FullRandomizedPolicy) (t : Fin T) :
    ProbabilityTheory.IsMarkovKernel (μ.toKernel t) :=
  ⟨fun fh ↦ (μ t fh).prop⟩
end FullRandomizedPolicy

/-- Lift a state-and-disturbance-history randomized policy `μ : P.RandomizedPolicy` to
`P.FullRandomizedPolicy` by evaluating at `(fullHistoryState, fullHistoryDist)`. -/
def RandomizedPolicy.toFullRandomizedPolicy {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (μ : P.RandomizedPolicy) : P.FullRandomizedPolicy :=
  ⟨fun t fh ↦ μ t (P.fullHistoryState t.castSucc fh, P.fullHistoryDist t.castSucc fh),
    fun t ↦ (μ.measurable t).comp
      ((P.measurable_fullHistoryState hP t.castSucc).prodMk
        (P.measurable_fullHistoryDist t.castSucc))⟩

@[simp, grind =] lemma RandomizedPolicy.toFullRandomizedPolicy_apply
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    (μ : P.RandomizedPolicy) (t : Fin T) (fh : P.FullHistory t.castSucc) :
    μ.toFullRandomizedPolicy hP t fh =
      μ t (P.fullHistoryState t.castSucc fh, P.fullHistoryDist t.castSucc fh) := rfl

/-- Lift a pure policy `π : P.PurePolicy` to a Dirac-valued full-history randomized policy. -/
noncomputable def PurePolicy.toFullRandomizedPolicy {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (π : P.PurePolicy) : P.FullRandomizedPolicy :=
  π.toRandomizedPolicy.toFullRandomizedPolicy hP

/-- Full-history Borel-measurable policy $\gamma = (\gamma_1, \ldots, \gamma_T)$ of Nature
selecting at each stage `t` a Borel probability measure $\gamma_t(\mathfrak{h}_t) \in
\mathcal{P}(\Xi_t)$ based on the full history $\mathfrak{h}_t$. -/
structure FullNaturePolicy where
  /-- Stagewise Borel probability measure selected by Nature given the full history. -/
  choose : ∀ t : Fin T, P.FullHistory t.castSucc → ProbabilityMeasure (P.DistElem t)
  /-- Borel measurability of Nature's stagewise kernel. -/
  measurable_choose : ∀ t : Fin T, Measurable (choose t)

namespace FullNaturePolicy
variable {P}
instance : CoeFun P.FullNaturePolicy (fun _ ↦ ∀ t : Fin T, P.FullHistory t.castSucc →
    ProbabilityMeasure (P.DistElem t)) := ⟨FullNaturePolicy.choose⟩

/-- Admissibility $\gamma \in \Gamma$: at every stage `t` and full history $\mathfrak{h}_t$,
$\gamma_t(\mathfrak{h}_t) \in \mathcal{P}_t^{\xi_{[t-1]}} = \mathbb{M}_t(\xi_{[t-1]})$. -/
def IsAdmissible (M : P.AmbiguityMultifunction) (γ : P.FullNaturePolicy) : Prop :=
  ∀ (t : Fin T) (fh : P.FullHistory t.castSucc), γ t fh ∈ M t (P.fullHistoryDist t.castSucc fh)

/-- View stage `t` of a full-history Nature policy `γ` as a Markov kernel into $\Xi_t$. -/
noncomputable def toKernel (γ : P.FullNaturePolicy) (t : Fin T) :
    ProbabilityTheory.Kernel (P.FullHistory t.castSucc) (P.DistElem t) where
  toFun fh := (γ t fh : Measure (P.DistElem t))
  measurable' := measurable_subtype_coe.comp (γ.measurable_choose t)

instance instIsMarkovKernelToKernel (γ : P.FullNaturePolicy) (t : Fin T) :
    ProbabilityTheory.IsMarkovKernel (γ.toKernel t) :=
  ⟨fun fh ↦ (γ t fh).prop⟩
end FullNaturePolicy

/-- Prefix trajectory probability law $\mathbb{P}^{\mu, \gamma}_{[k]}$ on `P.FullHistory k`
induced recursively from initial state `x₁` by simultaneous independent stagewise draws
$(u_t, \xi_t) \sim \mu_t(\mathfrak{h}_t) \times \gamma_t(\mathfrak{h}_t)$. -/
noncomputable def prefixRandGameLaw (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) : ∀ k : Fin (T + 1), ProbabilityMeasure (P.FullHistory k) :=
  Fin.induction
    ⟨Measure.dirac (P.emptyFullHistory x₁), Measure.dirac.isProbabilityMeasure⟩
    fun t Pprev ↦
      ⟨((Pprev : Measure (P.FullHistory t.castSucc)) ⊗ₘ
          ((μ.toKernel t).prod (γ.toKernel t))).map
        (P.appendFullHistoryMeasurableEquiv t),
        (Measure.isProbabilityMeasure_map_iff
          (P.appendFullHistoryMeasurableEquiv t).measurable.aemeasurable).mpr inferInstance⟩

/-- Joint probability law $\mathbb{P}^{\mu, \gamma}$ on full trajectories
`P.FullHistory (Fin.last T)` induced by randomized controller policy `μ` and Nature policy `γ`
from `x₁`. -/
noncomputable def jointRandGameLaw (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) : ProbabilityMeasure (P.FullHistory (Fin.last T)) :=
  P.prefixRandGameLaw μ γ x₁ (Fin.last T)

/-- Expected total cost $\mathbb{E}^{\mu, \gamma}[\sum_{t=1}^T f_t(x_t, u_t, \xi_t) +
f_{T+1}(x_{T+1})]$ under randomized controller policy $\mu \in \widehat{\Pi}$ and Nature policy
$\gamma \in \Gamma$. -/
noncomputable def randGameExpectedCost (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) : ℝ :=
  ∫ fh, P.fullHistoryTotalCost fh
    ∂(P.jointRandGameLaw μ γ x₁ : Measure (P.FullHistory (Fin.last T)))

/-- Min-max randomized distributionally robust dynamic game value
$\inf_{\mu \in \widehat{\Pi}} \sup_{\gamma \in \Gamma} \mathbb{E}^{\mu, \gamma}[Z]$. -/
noncomputable def randGameValue (M : P.AmbiguityMultifunction) (x₁ : P.StateSpace 0) : ℝ :=
  sInf ((fun μ : P.FullRandomizedPolicy ↦
    sSup ((fun γ : P.FullNaturePolicy ↦ P.randGameExpectedCost μ γ x₁) ''
      {γ | γ.IsAdmissible M})) '' Set.univ)

end StochasticControlProblem

/-! ### Verification of the Randomized Dynamic Programming Equations -/

section RandomizedGameVerification

open StochasticControlProblem

@[simp] lemma prefixRandGameLaw_zero {T : ℕ} (P : StochasticControlProblem T)
    (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy) (x₁ : P.StateSpace 0) :
    P.prefixRandGameLaw μ γ x₁ 0 =
      ⟨Measure.dirac (P.emptyFullHistory x₁), Measure.dirac.isProbabilityMeasure⟩ := by
  simp only [prefixRandGameLaw]
  exact Fin.induction_zero _ _

@[simp] lemma prefixRandGameLaw_succ {T : ℕ} (P : StochasticControlProblem T)
    (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy) (x₁ : P.StateSpace 0) (t : Fin T) :
    (P.prefixRandGameLaw μ γ x₁ t.succ : Measure (P.FullHistory t.succ)) =
      ((P.prefixRandGameLaw μ γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) ⊗ₘ
        ((μ.toKernel t).prod (γ.toKernel t))).map
        (P.appendFullHistoryMeasurableEquiv t) := by
  simp only [prefixRandGameLaw]; rfl

private lemma bddAbove_randStageExp_univ {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (μt : ProbabilityMeasure (P.CtrlElem t)) :
    BddAbove ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      P.randStageExp M t x h μt Pt) '' Set.univ) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have : SecondCountableTopology (P.CtrlElem t) := by
    let _ := metrizableSpaceMetric (P.CtrlElem t)
    exact UniformSpace.secondCountable_of_separable (P.CtrlElem t)
  have : SecondCountableTopology (P.DistElem t) := by
    let _ := metrizableSpaceMetric (P.DistElem t)
    exact UniformSpace.secondCountable_of_separable (P.DistElem t)
  have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
    compactSpace_probabilityMeasure (P.DistElem t)
  have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add ((continuous_randValueFun hP hM t.succ).comp
    (((hP.continuous_transition t).comp hin).prodMk
      ((P.continuous_appendHistory t).comp ((continuous_const (y := h)).prodMk continuous_snd))))
  have hc : Continuous (fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      P.randStageExp M t x h μt Pt) :=
    (continuous_prod_integral_parametric
      (hg.comp (continuous_snd :
        Continuous (fun p : Unit × (P.CtrlElem t × P.DistElem t) ↦ p.2)))).comp
      (continuous_id.prodMk (continuous_const (y := (μt, ()))))
  exact (isCompact_univ.image hc).bddAbove

private lemma bddAbove_randStageExp {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (μt : ProbabilityMeasure (P.CtrlElem t)) :
    BddAbove ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      P.randStageExp M t x h μt Pt) '' M t h) :=
  (bddAbove_randStageExp_univ hP hM t x h μt).mono (image_mono (subset_univ _))

private def reachableStateSet {T : ℕ} (P : StochasticControlProblem T) (x₁ : P.StateSpace 0) :
    ∀ k : Fin (T + 1), Set (P.StateSpace k) :=
  Fin.induction {x₁} fun t K ↦
    (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      P.transition t q.1 q.2.1 q.2.2) '' (K ×ˢ (P.ctrlSet t ×ˢ P.distSet t))

private lemma isCompact_reachableStateSet {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (x₁ : P.StateSpace 0) (k : Fin (T + 1)) :
    IsCompact (reachableStateSet P x₁ k) := by
  induction k using Fin.induction with
  | zero => simp [reachableStateSet]
  | succ t ih =>
      simp only [reachableStateSet, Fin.induction_succ]
      exact (ih.prod ((hP.isCompact_ctrlSet t).prod (hP.isCompact_distSet t))).image
        (hP.continuous_transition t)

private lemma fullHistoryState_mem_reachableStateSet {T : ℕ} {P : StochasticControlProblem T}
    (k : Fin (T + 1)) (fh : P.FullHistory k) :
    P.fullHistoryState k fh ∈ reachableStateSet P fh.1 k := by
  induction k using Fin.induction with
  | zero => simp [reachableStateSet]
  | succ t ih =>
      simp only [fullHistoryState_succ, reachableStateSet, Fin.induction_succ]
      exact ⟨(P.fullHistoryState t.castSucc (P.initFullHistory fh),
        (P.lastActionDist fh).1.1, (P.lastActionDist fh).2.1),
        ⟨ih (P.initFullHistory fh), (P.lastActionDist fh).1.2, (P.lastActionDist fh).2.2⟩, rfl⟩

private lemma stageCost_bound_reachable {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (x₁ : P.StateSpace 0) (t : Fin T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ reachableStateSet P x₁ t.castSucc,
      ∀ (u : P.CtrlElem t) (ξ : P.DistElem t), |P.stageCost t x u.1 ξ.1| ≤ C := by
  let fh₀ : P.FullHistory t.castSucc :=
    (x₁, fun s ↦ ((hP.nonempty_ctrlElem _).some, (hP.nonempty_distElem _).some))
  let S := reachableStateSet P x₁ t.castSucc ×ˢ (P.ctrlSet t ×ˢ P.distSet t)
  have hS_ne : S.Nonempty := ⟨(P.fullHistoryState t.castSucc fh₀,
    (hP.nonempty_ctrlElem t).some.1, (hP.nonempty_distElem t).some.1),
    fullHistoryState_mem_reachableStateSet t.castSucc fh₀,
    (hP.nonempty_ctrlElem t).some.2, (hP.nonempty_distElem t).some.2⟩
  obtain ⟨q, -, hq⟩ := ((isCompact_reachableStateSet hP x₁ t.castSucc).prod
    ((hP.isCompact_ctrlSet t).prod (hP.isCompact_distSet t))).exists_isMaxOn hS_ne
    ((hP.continuous_stageCost t).abs.continuousOn)
  exact ⟨max |P.stageCost t q.1 q.2.1 q.2.2| 0, le_max_right _ _,
    fun x hx u ξ ↦ (isMaxOn_iff.mp hq (x, u.1, ξ.1) ⟨hx, u.2, ξ.2⟩).trans (le_max_left _ _)⟩

private noncomputable def randGamePrefixPotential {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (k : Fin (T + 1)) (fh : P.FullHistory k) : ℝ :=
  (∑ s : Fin k.1, P.stageCost (P.distIndex k s)
      (P.fullHistoryState (P.distIndex k s).castSucc (P.prefixFullHistory fh s))
      (fh.2 s).1.1 (fh.2 s).2.1) +
    P.randValueFun M k (P.fullHistoryState k fh, P.fullHistoryDist k fh)

private lemma randGamePrefixPotential_measurable_and_bound {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M)
    (x₁ : P.StateSpace 0) (k : Fin (T + 1)) :
    Measurable (randGamePrefixPotential P M k) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ fh : P.FullHistory k, fh.1 = x₁ →
        |randGamePrefixPotential P M k fh| ≤ B := by
  have : CompactSpace (P.DistHistory k) := hP.compactSpace_distHistory k
  have hmeas_sum : Measurable (fun fh : P.FullHistory k ↦ ∑ s : Fin k.1,
      P.stageCost (P.distIndex k s)
        (P.fullHistoryState (P.distIndex k s).castSucc (P.prefixFullHistory fh s))
        (fh.2 s).1.1 (fh.2 s).2.1) := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    have hp : Measurable (fun fh : P.FullHistory k ↦ P.prefixFullHistory fh s) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply (⟨j.1, j.2.trans s.2⟩ : Fin k.1)).comp measurable_snd)
    have hpair := (measurable_pi_apply s).comp
      (measurable_snd : Measurable fun fh : P.FullHistory k ↦ fh.2)
    exact (hP.measurable_stageCost (P.distIndex k s)).comp
      (((P.measurable_fullHistoryState hP _).comp hp).prodMk
        ((measurable_subtype_coe.comp (measurable_fst.comp hpair)).prodMk
          (measurable_subtype_coe.comp (measurable_snd.comp hpair))))
  have hmeas_val := (continuous_randValueFun hP hM k).measurable.comp
    ((P.measurable_fullHistoryState hP k).prodMk (P.measurable_fullHistoryDist k))
  choose C hC0 hC using stageCost_bound_reachable hP x₁
  let fh₀ : P.FullHistory k :=
    (x₁, fun s ↦ ((hP.nonempty_ctrlElem _).some, (hP.nonempty_distElem _).some))
  have hK_comp : IsCompact ((reachableStateSet P x₁ k) ×ˢ (Set.univ : Set (P.DistHistory k))) :=
    (isCompact_reachableStateSet hP x₁ k).prod isCompact_univ
  have hK_ne : ((reachableStateSet P x₁ k) ×ˢ (Set.univ : Set (P.DistHistory k))).Nonempty :=
    ⟨(P.fullHistoryState k fh₀, P.fullHistoryDist k fh₀),
      fullHistoryState_mem_reachableStateSet k fh₀, mem_univ _⟩
  obtain ⟨pm, -, hpm⟩ := hK_comp.exists_isMaxOn hK_ne
    (continuous_randValueFun hP hM k).abs.continuousOn
  refine ⟨hmeas_sum.add hmeas_val,
    (∑ s : Fin k.1, C (P.distIndex k s)) + max |P.randValueFun M k pm| 0,
    add_nonneg (Finset.sum_nonneg fun s _ ↦ hC0 _) (le_max_right _ _), fun fh hfh ↦ ?_⟩
  have hreach_k : P.fullHistoryState k fh ∈ reachableStateSet P x₁ k :=
    hfh ▸ fullHistoryState_mem_reachableStateSet k fh
  have hreach_s (s : Fin k.1) :
      P.fullHistoryState (P.distIndex k s).castSucc (P.prefixFullHistory fh s) ∈
        reachableStateSet P x₁ (P.distIndex k s).castSucc :=
    hfh ▸ fullHistoryState_mem_reachableStateSet _ (P.prefixFullHistory fh s)
  exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ ↦ hC (P.distIndex k s) _ (hreach_s s) _ _))
    ((isMaxOn_iff.mp hpm _ ⟨hreach_k, mem_univ _⟩).trans (le_max_left _ _)))

private lemma prefixRandGameLaw_fst_ae {T : ℕ} (P : StochasticControlProblem T)
    (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy) (x₁ : P.StateSpace 0)
    (k : Fin (T + 1)) :
    ∀ᵐ fh ∂(P.prefixRandGameLaw μ γ x₁ k : Measure (P.FullHistory k)), fh.1 = x₁ := by
  induction k using Fin.induction with
  | zero =>
      rw [prefixRandGameLaw_zero]
      dsimp only [ProbabilityMeasure.coe_mk]
      rw [ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)]
      rfl
  | succ t ih =>
      rw [prefixRandGameLaw_succ,
        ae_map_iff (P.appendFullHistoryMeasurableEquiv t).measurable.aemeasurable
          (measurableSet_eq_fun measurable_fst measurable_const)]
      exact (Measure.ae_compProd_iff
        (measurableSet_eq_fun (measurable_fst.comp (P.measurable_appendFullHistory t))
          measurable_const)).mpr (ih.mono fun fh hfh ↦ ae_of_all _ fun _ ↦ hfh)

private lemma integrable_randGamePrefixPotential {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) (k : Fin (T + 1)) :
    Integrable (randGamePrefixPotential P M k)
      (P.prefixRandGameLaw μ γ x₁ k : Measure (P.FullHistory k)) := by
  obtain ⟨hmeas, B, _, hB⟩ := randGamePrefixPotential_measurable_and_bound hP hM x₁ k
  exact Integrable.of_bound hmeas.aestronglyMeasurable B
    ((prefixRandGameLaw_fst_ae P μ γ x₁ k).mono fun fh hfh ↦ by
      rw [Real.norm_eq_abs]; exact hB fh hfh)

private lemma exists_abs_fullHistoryTotalCost_le {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (x₁ : P.StateSpace 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ fh : P.FullHistory (Fin.last T), fh.1 = x₁ →
      |P.fullHistoryTotalCost fh| ≤ B := by
  choose C hC0 hC using stageCost_bound_reachable hP x₁
  let fh₀ : P.FullHistory (Fin.last T) :=
    (x₁, fun s ↦ ((hP.nonempty_ctrlElem _).some, (hP.nonempty_distElem _).some))
  have hK_ne : (reachableStateSet P x₁ (Fin.last T)).Nonempty :=
    ⟨P.fullHistoryState (Fin.last T) fh₀, fullHistoryState_mem_reachableStateSet (Fin.last T) fh₀⟩
  obtain ⟨xm, -, hxm⟩ := (isCompact_reachableStateSet hP x₁ (Fin.last T)).exists_isMaxOn hK_ne
    (hP.continuous_terminalCost.abs.continuousOn)
  refine ⟨(∑ t : Fin T, C t) + max |P.terminalCost xm| 0,
    add_nonneg (Finset.sum_nonneg fun t _ ↦ hC0 t) (le_max_right _ _), fun fh hfh ↦ ?_⟩
  have hreach_last : P.fullHistoryState (Fin.last T) fh ∈ reachableStateSet P x₁ (Fin.last T) :=
    hfh ▸ fullHistoryState_mem_reachableStateSet (Fin.last T) fh
  have hreach_t (t : Fin T) :
      P.fullHistoryState t.castSucc (P.truncateFullHistory (k := t.castSucc) fh) ∈
        reachableStateSet P x₁ t.castSucc :=
    hfh ▸ fullHistoryState_mem_reachableStateSet _ (P.truncateFullHistory (k := t.castSucc) fh)
  exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ ↦ hC t _ (hreach_t t) _ _))
    ((isMaxOn_iff.mp hxm _ hreach_last).trans (le_max_left _ _)))

private lemma integrable_fullHistoryTotalCost {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) :
    Integrable P.fullHistoryTotalCost
      (P.jointRandGameLaw μ γ x₁ : Measure (P.FullHistory (Fin.last T))) := by
  have hmeas : Measurable P.fullHistoryTotalCost := by
    refine Measurable.add (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
      (hP.measurable_terminalCost.comp (P.measurable_fullHistoryState hP (Fin.last T)))
    have htr := P.measurable_truncateFullHistory t.castSucc
    have hx := (P.measurable_fullHistoryState hP t.castSucc).comp htr
    have hpair := (measurable_pi_apply (⟨t.1, t.2⟩ : Fin (Fin.last T).1)).comp
      (measurable_snd : Measurable fun fh : P.FullHistory (Fin.last T) ↦ fh.2)
    exact (hP.measurable_stageCost t).comp (hx.prodMk
      ((measurable_subtype_coe.comp (measurable_fst.comp hpair)).prodMk
        (measurable_subtype_coe.comp (measurable_snd.comp hpair))))
  obtain ⟨B, _, hB⟩ := exists_abs_fullHistoryTotalCost_le hP x₁
  exact Integrable.of_bound hmeas.aestronglyMeasurable B
    ((prefixRandGameLaw_fst_ae P μ γ x₁ (Fin.last T)).mono fun fh hfh ↦ by
      rw [Real.norm_eq_abs]; exact hB fh hfh)

private lemma randGamePrefixPotential_append_integral {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) (t : Fin T)
    (fh : P.FullHistory t.castSucc) (μt : ProbabilityMeasure (P.CtrlElem t))
    (Pt : ProbabilityMeasure (P.DistElem t)) :
    ∫ q : P.CtrlElem t × P.DistElem t,
        randGamePrefixPotential P M t.succ ((P.appendFullHistoryMeasurableEquiv t) (fh, q))
        ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t))) =
      (∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
          (P.fullHistoryState (P.distIndex t.castSucc s).castSucc (P.prefixFullHistory fh s))
          (fh.2 s).1.1 (fh.2 s).2.1) +
        P.randStageExp M t (P.fullHistoryState t.castSucc fh) (P.fullHistoryDist t.castSucc fh)
          μt Pt := by
  let c : ℝ := ∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
    (P.fullHistoryState (P.distIndex t.castSucc s).castSucc (P.prefixFullHistory fh s))
    (fh.2 s).1.1 (fh.2 s).2.1
  have hfun : (fun q : P.CtrlElem t × P.DistElem t ↦ randGamePrefixPotential P M t.succ
      ((P.appendFullHistoryMeasurableEquiv t) (fh, q))) = fun q : P.CtrlElem t × P.DistElem t ↦ c +
        (P.stageCost t (P.fullHistoryState t.castSucc fh) q.1.1 q.2.1 +
          P.randValueFun M t.succ (P.transition t (P.fullHistoryState t.castSucc fh) q.1.1 q.2.1,
            P.appendHistory (P.fullHistoryDist t.castSucc fh) q.2)) := by
    ext q; dsimp only [randGamePrefixPotential, appendFullHistoryMeasurableEquiv_apply]
    change (∑ s : Fin (t.1 + 1), _) + _ = _; rw [Fin.sum_univ_castSucc]
    simp only [fullHistoryState_succ, initFullHistory_appendFullHistory,
      lastActionDist_appendFullHistory, fullHistoryDist_appendFullHistory,
      prefixFullHistory_appendFullHistory_castSucc, appendFullHistory_castSucc,
      prefixFullHistory_appendFullHistory_last, appendFullHistory_last]
    have hterm_eq : P.stageCost (P.distIndex t.succ (Fin.last t.1))
        (P.fullHistoryState (P.distIndex t.succ (Fin.last t.1)).castSucc fh) q.1.1 q.2.1 =
        P.stageCost t (P.fullHistoryState t.castSucc fh) q.1.1 q.2.1 := rfl
    rw [hterm_eq]; change c + _ + _ = c + (_ + _); ring
  have hint_tail : Integrable (fun q : P.CtrlElem t × P.DistElem t ↦
      P.stageCost t (P.fullHistoryState t.castSucc fh) q.1.1 q.2.1 +
        P.randValueFun M t.succ (P.transition t (P.fullHistoryState t.castSucc fh) q.1.1 q.2.1,
          P.appendHistory (P.fullHistoryDist t.castSucc fh) q.2))
      ((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t))) := by
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    have h1 : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦
        (P.fullHistoryState t.castSucc fh, q.1.1, q.2.1)) :=
      continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have h2 := ((hP.continuous_stageCost t).comp h1).add
      ((continuous_randValueFun hP hM t.succ).comp
        (((hP.continuous_transition t).comp h1).prodMk
          ((P.continuous_appendHistory t).comp
            ((continuous_const (y := P.fullHistoryDist t.castSucc fh)).prodMk continuous_snd))))
    exact (BoundedContinuousFunction.mkOfCompact ⟨_, h2⟩).integrable _
  rw [hfun, integral_add (integrable_const c) hint_tail, integral_const]
  simp only [probReal_univ, one_smul]; rfl

private lemma integral_randGamePrefixPotential_zero {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) :
    ∫ fh, randGamePrefixPotential P M 0 fh
        ∂(P.prefixRandGameLaw μ γ x₁ 0 : Measure (P.FullHistory 0)) =
      P.randValueFun M 0 (x₁, P.emptyHistory) := by
  rw [prefixRandGameLaw_zero]
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [integral_dirac' _ _
    (randGamePrefixPotential_measurable_and_bound hP hM x₁ 0).1.stronglyMeasurable]
  dsimp only [randGamePrefixPotential]
  change (∑ s : Fin 0, _) + P.randValueFun M 0 (P.fullHistoryState 0 _, P.fullHistoryDist 0 _) = _
  rw [Fin.sum_univ_zero, zero_add, fullHistoryState_zero, fullHistoryDist_zero]; rfl

private lemma integral_randGamePrefixPotential_last {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) :
    ∫ fh, randGamePrefixPotential P M (Fin.last T) fh
        ∂(P.prefixRandGameLaw μ γ x₁ (Fin.last T) : Measure (P.FullHistory (Fin.last T))) =
      P.randGameExpectedCost μ γ x₁ := by
  have hfun : randGamePrefixPotential P M (Fin.last T) = P.fullHistoryTotalCost := by
    ext fh
    simp only [randGamePrefixPotential, fullHistoryTotalCost_def, randValueFun_last]
    congr 1
  rw [hfun]; rfl

private lemma integrable_kernel_randGamePrefixPotential {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (μ : P.FullRandomizedPolicy) (γ : P.FullNaturePolicy)
    (x₁ : P.StateSpace 0) (t : Fin T) :
    Integrable (fun fh : P.FullHistory t.castSucc ↦
        ∫ q : P.CtrlElem t × P.DistElem t, randGamePrefixPotential P M t.succ
          ((P.appendFullHistoryMeasurableEquiv t) (fh, q))
          ∂(((μ.toKernel t).prod (γ.toKernel t)) fh))
      (P.prefixRandGameLaw μ γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) := by
  obtain ⟨hmeas_pot, B, _, hB⟩ := randGamePrefixPotential_measurable_and_bound hP hM x₁ t.succ
  have hmeas_q : Measurable (fun p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t) ↦
      randGamePrefixPotential P M t.succ ((P.appendFullHistoryMeasurableEquiv t) p)) :=
    hmeas_pot.comp (P.appendFullHistoryMeasurableEquiv t).measurable
  let κ := (μ.toKernel t).prod (γ.toKernel t)
  have hsm : StronglyMeasurable (fun fh : P.FullHistory t.castSucc ↦
      ∫ q : P.CtrlElem t × P.DistElem t, randGamePrefixPotential P M t.succ
        ((P.appendFullHistoryMeasurableEquiv t) (fh, q)) ∂(κ fh)) :=
    hmeas_q.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  refine Integrable.of_bound hsm.aestronglyMeasurable B
    ((prefixRandGameLaw_fst_ae P μ γ x₁ t.castSucc).mono fun fh hfh ↦ ?_)
  rw [Real.norm_eq_abs]
  have hint_q : Integrable (fun q : P.CtrlElem t × P.DistElem t ↦
      randGamePrefixPotential P M t.succ ((P.appendFullHistoryMeasurableEquiv t) (fh, q)))
      (κ fh) :=
    Integrable.of_bound
      ((hmeas_q.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      B (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hB _ hfh)
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono hint_q.abs (integrable_const B) fun q ↦ hB _ hfh).trans_eq
      (by have : IsProbabilityMeasure (κ fh) := inferInstance; simp [probReal_univ]))

/-- Under a Bellman-optimal randomized policy $\bar{\mu}$, Nature's expected cost against any
admissible full-history policy $\gamma \in \Gamma$ is bounded above by $V_1(x_1)$. -/
theorem randGameExpectedCost_le_randValueFun_of_bellmanOptimal {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) {μ : P.RandomizedPolicy}
    (hμ : P.IsRandBellmanOptimalPolicy M μ) {γ : P.FullNaturePolicy}
    (hγ : γ.IsAdmissible M) (x₁ : P.StateSpace 0) :
    P.randGameExpectedCost (μ.toFullRandomizedPolicy hP) γ x₁ ≤
      P.randValueFun M 0 (x₁, P.emptyHistory) := by
  let μf := μ.toFullRandomizedPolicy hP
  have hle_k (k : Fin (T + 1)) :
      ∫ fh, randGamePrefixPotential P M k fh
          ∂(P.prefixRandGameLaw μf γ x₁ k : Measure (P.FullHistory k)) ≤
        P.randValueFun M 0 (x₁, P.emptyHistory) := by
    induction k using Fin.induction with
    | zero => exact (integral_randGamePrefixPotential_zero hP hM μf γ x₁).le
    | succ t ih =>
        refine le_trans ?_ ih
        rw [prefixRandGameLaw_succ,
          integral_map (P.appendFullHistoryMeasurableEquiv t).measurable.aemeasurable
            (randGamePrefixPotential_measurable_and_bound hP hM x₁ t.succ).1.aestronglyMeasurable]
        change ∫ p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t),
          (randGamePrefixPotential P M t.succ ∘ ⇑(P.appendFullHistoryMeasurableEquiv t)) p
            ∂(P.prefixRandGameLaw μf γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) ⊗ₘ
              ((μf.toKernel t).prod (γ.toKernel t)) ≤ _
        have hint_comp : Integrable
            (randGamePrefixPotential P M t.succ ∘ ⇑(P.appendFullHistoryMeasurableEquiv t))
            ((P.prefixRandGameLaw μf γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) ⊗ₘ
              ((μf.toKernel t).prod (γ.toKernel t))) :=
          (integrable_randGamePrefixPotential hP hM μf γ x₁ t.succ).comp_measurable
            (P.appendFullHistoryMeasurableEquiv t).measurable
        rw [Measure.integral_compProd hint_comp]
        have hint_outer := integrable_kernel_randGamePrefixPotential hP hM μf γ x₁ t
        refine integral_mono hint_outer
          (integrable_randGamePrefixPotential hP hM μf γ x₁ t.castSucc) fun fh ↦ ?_
        have hprod_apply :
            ((μf.toKernel t).prod (γ.toKernel t)) fh =
              ((μ t (P.fullHistoryState t.castSucc fh, P.fullHistoryDist t.castSucc fh) :
                Measure (P.CtrlElem t)).prod (γ t fh : Measure (P.DistElem t))) := by
          rw [ProbabilityTheory.Kernel.prod_apply]; rfl
        change (∫ q : P.CtrlElem t × P.DistElem t, randGamePrefixPotential P M t.succ
          ((P.appendFullHistoryMeasurableEquiv t) (fh, q))
          ∂(((μf.toKernel t).prod (γ.toKernel t)) fh)) ≤ _
        rw [hprod_apply, randGamePrefixPotential_append_integral hP hM t fh _ (γ t fh),
          randGamePrefixPotential]
        refine add_le_add le_rfl ?_
        have hstep : P.randStageExp M t (P.fullHistoryState t.castSucc fh)
            (P.fullHistoryDist t.castSucc fh)
            (μ t (P.fullHistoryState t.castSucc fh, P.fullHistoryDist t.castSucc fh)) (γ t fh) ≤
            P.randBellmanObj M t (P.fullHistoryState t.castSucc fh)
              (P.fullHistoryDist t.castSucc fh)
              (μ t (P.fullHistoryState t.castSucc fh, P.fullHistoryDist t.castSucc fh)) :=
          le_csSup (bddAbove_randStageExp hP hM t _ _ _) ⟨γ t fh, hγ t fh, rfl⟩
        exact hstep.trans_eq (IsRandBellmanOptimalPolicy.bellmanObj_eq_randValueFun hP hM hμ t _ _)
  rw [← integral_randGamePrefixPotential_last P M μf γ x₁]
  exact hle_k (Fin.last T)

/-- For every full-history randomized policy $\mu \in \widehat{\Pi}$ and $\varepsilon > 0$, there
exists a Borel-measurable admissible Nature policy $\gamma \in \Gamma$ achieving
$\mathbb{E}^{\mu, \gamma}[Z] \ge V_1(x_1) - \varepsilon$. -/
theorem exists_admissible_fullNaturePolicy_eps_optimal {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M)
    (μ : P.FullRandomizedPolicy) (x₁ : P.StateSpace 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : P.FullNaturePolicy, γ.IsAdmissible M ∧
      P.randValueFun M 0 (x₁, P.emptyHistory) - ε ≤ P.randGameExpectedCost μ γ x₁ := by
  by_cases hT : T = 0
  · subst hT
    refine ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩, fun t ↦ Fin.elim0 t, ?_⟩
    rw [← integral_randGamePrefixPotential_last P M μ _ x₁]
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0, integral_randGamePrefixPotential_zero hP hM]
    linarith
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
  have hstage (t : Fin T) :
      ∃ γt : P.FullHistory t.castSucc → ProbabilityMeasure (P.DistElem t),
        Measurable γt ∧ (∀ fh, γt fh ∈ M t (P.fullHistoryDist t.castSucc fh)) ∧
        ∀ fh, P.randBellmanObj M t (P.fullHistoryState t.castSucc fh)
            (P.fullHistoryDist t.castSucc fh) (μ t fh) - ε / (T : ℝ) ≤
          P.randStageExp M t (P.fullHistoryState t.castSucc fh)
            (P.fullHistoryDist t.castSucc fh) (μ t fh) (γt fh) := by
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
      compactSpace_probabilityMeasure (P.DistElem t)
    have : MetrizableSpace (ProbabilityMeasure (P.DistElem t)) :=
      metrizableSpace_probabilityMeasure (P.DistElem t)
    have : PolishSpace (ProbabilityMeasure (P.DistElem t)) :=
      polishSpace_probabilityMeasure (P.DistElem t)
    have : SecondCountableTopology (P.CtrlElem t) := by
      let _ := metrizableSpaceMetric (P.CtrlElem t)
      exact UniformSpace.secondCountable_of_separable (P.CtrlElem t)
    have : SecondCountableTopology (P.DistElem t) := by
      let _ := metrizableSpaceMetric (P.DistElem t)
      exact UniformSpace.secondCountable_of_separable (P.DistElem t)
    let g (fh : P.FullHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)) : ℝ :=
      P.randStageExp M t (P.fullHistoryState t.castSucc fh)
        (P.fullHistoryDist t.castSucc fh) (μ t fh) Pt
    have hg_cont (fh : P.FullHistory t.castSucc) : Continuous (g fh) := by
      have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦
          (P.fullHistoryState t.castSucc fh, q.1.1, q.2.1)) :=
        continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      have hc := ((hP.continuous_stageCost t).comp hin).add
        ((continuous_randValueFun hP hM t.succ).comp
          (((hP.continuous_transition t).comp hin).prodMk
            ((P.continuous_appendHistory t).comp
              ((continuous_const (y := P.fullHistoryDist t.castSucc fh)).prodMk continuous_snd))))
      exact (continuous_prod_integral_parametric
        (hc.comp (continuous_snd :
          Continuous (fun p : Unit × (P.CtrlElem t × P.DistElem t) ↦ p.2)))).comp
        (continuous_id.prodMk (continuous_const (y := (μ t fh, ()))))
    have hg_meas (Pt : ProbabilityMeasure (P.DistElem t)) : Measurable (fun fh ↦ g fh Pt) := by
      let f (fh : P.FullHistory t.castSucc) (q : P.CtrlElem t × P.DistElem t) : ℝ :=
        P.stageCost t (P.fullHistoryState t.castSucc fh) q.1.1 q.2.1 +
          P.randValueFun M t.succ (P.transition t (P.fullHistoryState t.castSucc fh) q.1.1 q.2.1,
            P.appendHistory (P.fullHistoryDist t.castSucc fh) q.2)
      have hf_meas : Measurable (Function.uncurry f) := by
        have hin : Measurable (fun p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t) ↦
            (P.fullHistoryState t.castSucc p.1, p.2.1.1, p.2.2.1)) :=
          ((P.measurable_fullHistoryState hP t.castSucc).comp measurable_fst).prodMk
            ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
        exact ((hP.measurable_stageCost t).comp hin).add
          ((continuous_randValueFun hP hM t.succ).measurable.comp
            (((hP.measurable_transition t).comp hin).prodMk
              ((P.appendHistoryMeasurableEquiv t).measurable.comp
                (((P.measurable_fullHistoryDist t.castSucc).comp measurable_fst).prodMk
                  (measurable_snd.comp measurable_snd)))))
      let κPt : ProbabilityTheory.Kernel (P.FullHistory t.castSucc) (P.CtrlElem t × P.DistElem t) :=
        (μ.toKernel t).prod (ProbabilityTheory.Kernel.const _ (Pt : Measure (P.DistElem t)))
      have heq : (fun fh ↦ g fh Pt) =
          fun fh ↦ ∫ q : P.CtrlElem t × P.DistElem t, f fh q ∂(κPt fh) := by
        ext fh
        have hk : κPt fh =
            ((μ t fh : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t))) := by
          rw [ProbabilityTheory.Kernel.prod_apply]; rfl
        rw [hk]; rfl
      rw [heq]
      exact (hf_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κPt)).measurable
    let Φ (fh : P.FullHistory t.castSucc) : Set (ProbabilityMeasure (P.DistElem t)) :=
      M t (P.fullHistoryDist t.castSucc fh)
    have hΦ_meas : MeasureTheory.IsEffrosMeasurable Φ :=
      MeasureTheory.isEffrosMeasurable_iff.mpr fun U hU ↦
        (((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
          (hM.apply t).lowerHemicontinuous) U hU).preimage
          (P.continuous_fullHistoryDist t.castSucc)).measurableSet
    exact exists_measurable_eps_argmax_of_caratheodory
      (fun fh ↦ (hM.apply t).isClosed_apply _) (fun fh ↦ (hM.apply t).nonempty _)
      hΦ_meas hg_meas hg_cont (div_pos hε (Nat.cast_pos.mpr hT_pos))
  choose γf hγ_meas hγ_adm hγ_eps using hstage
  let γ : P.FullNaturePolicy := ⟨γf, hγ_meas⟩
  refine ⟨γ, hγ_adm, ?_⟩
  have hle_k (k : Fin (T + 1)) :
      P.randValueFun M 0 (x₁, P.emptyHistory) - (k.1 : ℝ) * (ε / (T : ℝ)) ≤
        ∫ fh, randGamePrefixPotential P M k fh
          ∂(P.prefixRandGameLaw μ γ x₁ k : Measure (P.FullHistory k)) := by
    induction k using Fin.induction with
    | zero =>
        rw [integral_randGamePrefixPotential_zero hP hM]
        simp
    | succ t ih =>
        have hstep_int :
            ∫ fh, randGamePrefixPotential P M t.castSucc fh
                ∂(P.prefixRandGameLaw μ γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) -
              ε / (T : ℝ) ≤
            ∫ fh, randGamePrefixPotential P M t.succ fh
              ∂(P.prefixRandGameLaw μ γ x₁ t.succ : Measure (P.FullHistory t.succ)) := by
          rw [prefixRandGameLaw_succ,
            integral_map (P.appendFullHistoryMeasurableEquiv t).measurable.aemeasurable
              (randGamePrefixPotential_measurable_and_bound hP hM x₁ t.succ).1.aestronglyMeasurable]
          change _ ≤ ∫ p : P.FullHistory t.castSucc × (P.CtrlElem t × P.DistElem t),
            (randGamePrefixPotential P M t.succ ∘ ⇑(P.appendFullHistoryMeasurableEquiv t)) p
              ∂(P.prefixRandGameLaw μ γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) ⊗ₘ
                ((μ.toKernel t).prod (γ.toKernel t))
          have hint_comp : Integrable
              (randGamePrefixPotential P M t.succ ∘ ⇑(P.appendFullHistoryMeasurableEquiv t))
              ((P.prefixRandGameLaw μ γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) ⊗ₘ
                ((μ.toKernel t).prod (γ.toKernel t))) :=
            (integrable_randGamePrefixPotential hP hM μ γ x₁ t.succ).comp_measurable
              (P.appendFullHistoryMeasurableEquiv t).measurable
          rw [Measure.integral_compProd hint_comp]
          have hint_outer := integrable_kernel_randGamePrefixPotential hP hM μ γ x₁ t
          have hsub : (∫ fh, randGamePrefixPotential P M t.castSucc fh
                ∂(P.prefixRandGameLaw μ γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc))) -
              ε / (T : ℝ) =
              ∫ fh, (randGamePrefixPotential P M t.castSucc fh - ε / (T : ℝ))
                ∂(P.prefixRandGameLaw μ γ x₁ t.castSucc : Measure (P.FullHistory t.castSucc)) := by
            rw [integral_sub (integrable_randGamePrefixPotential hP hM μ γ x₁ t.castSucc)
              (integrable_const _), integral_const]
            simp [probReal_univ]
          rw [hsub]
          refine integral_mono
            ((integrable_randGamePrefixPotential hP hM μ γ x₁ t.castSucc).sub (integrable_const _))
            hint_outer fun fh ↦ ?_
          have hprod_apply :
              ((μ.toKernel t).prod (γ.toKernel t)) fh =
                ((μ t fh : Measure (P.CtrlElem t)).prod (γ t fh : Measure (P.DistElem t))) := by
            rw [ProbabilityTheory.Kernel.prod_apply]; rfl
          change _ ≤ ∫ q : P.CtrlElem t × P.DistElem t, randGamePrefixPotential P M t.succ
            ((P.appendFullHistoryMeasurableEquiv t) (fh, q))
            ∂(((μ.toKernel t).prod (γ.toKernel t)) fh)
          rw [hprod_apply, randGamePrefixPotential_append_integral hP hM t fh (μ t fh) (γ t fh),
            randGamePrefixPotential]
          have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
          have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
            compactSpace_probabilityMeasure (P.CtrlElem t)
          have hbell_cont : Continuous (P.randBellmanObj M t
              (P.fullHistoryState t.castSucc fh) (P.fullHistoryDist t.castSucc fh)) :=
            (continuous_randBellmanObj hP hM t).comp
              ((continuous_const (y := (P.fullHistoryState t.castSucc fh,
                P.fullHistoryDist t.castSucc fh))).prodMk continuous_id)
          have hv_le : P.randValueFun M t.castSucc
              (P.fullHistoryState t.castSucc fh, P.fullHistoryDist t.castSucc fh) ≤
              P.randBellmanObj M t (P.fullHistoryState t.castSucc fh)
                (P.fullHistoryDist t.castSucc fh) (μ t fh) := by
            rw [randValueFun_castSucc]
            exact csInf_le (isCompact_univ.image hbell_cont).bddBelow ⟨μ t fh, mem_univ _, rfl⟩
          have heps_fh := hγ_eps t fh
          linarith
        have hcast : ((t.succ.1 : ℝ) * (ε / (T : ℝ))) =
            ((t.castSucc.1 : ℝ) * (ε / (T : ℝ))) + ε / (T : ℝ) := by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
        linarith
  have hlast := hle_k (Fin.last T)
  rw [integral_randGamePrefixPotential_last] at hlast
  have hT_eq : ((Fin.last T).1 : ℝ) * (ε / (T : ℝ)) = ε := by
    simp only [Fin.val_last]
    exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hT)
  linarith

/-- **Randomized dynamic game verification**: under `IsCompactContinuousProblem` and
`IsContinuousAmbiguity`, the min-max game value over full-history randomized policies
$\mu \in \widehat{\Pi}$ and admissible Nature policies $\gamma \in \Gamma$ equals the randomized
Bellman value function $V_1(x_1)$, and every randomized Bellman-optimal policy $\bar{\mu}$
attains the global min-max optimum. -/
theorem randGameValue_eq_randValueFun_and_bellmanOptimal_isMinOn {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) (x₁ : P.StateSpace 0) :
    P.randGameValue M x₁ = P.randValueFun M 0 (x₁, P.emptyHistory) ∧
      ∀ {μ : P.RandomizedPolicy}, P.IsRandBellmanOptimalPolicy M μ →
        IsMinOn (fun μ' : P.FullRandomizedPolicy ↦
          sSup ((fun γ : P.FullNaturePolicy ↦ P.randGameExpectedCost μ' γ x₁) ''
            {γ | γ.IsAdmissible M})) Set.univ (μ.toFullRandomizedPolicy hP) := by
  have hadm_ne : {γ : P.FullNaturePolicy | γ.IsAdmissible M}.Nonempty := by
    let μ₀ : P.FullRandomizedPolicy :=
      (PurePolicy.const fun s ↦ (hP.nonempty_ctrlElem s).some).toFullRandomizedPolicy hP
    obtain ⟨γ, hγ, _⟩ := exists_admissible_fullNaturePolicy_eps_optimal hP hM μ₀ x₁ zero_lt_one
    exact ⟨γ, hγ⟩
  have hbdd_sup (μ : P.FullRandomizedPolicy) :
      BddAbove ((fun γ : P.FullNaturePolicy ↦ P.randGameExpectedCost μ γ x₁) ''
        {γ | γ.IsAdmissible M}) := by
    obtain ⟨B, _, hB⟩ := exists_abs_fullHistoryTotalCost_le hP x₁
    refine ⟨B, ?_⟩
    rintro _ ⟨γ, _, rfl⟩
    exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans
      ((integral_mono_ae (integrable_fullHistoryTotalCost hP μ γ x₁).abs (integrable_const B)
        ((prefixRandGameLaw_fst_ae P μ γ x₁ (Fin.last T)).mono fun fh hfh ↦ hB fh hfh)).trans_eq
        (by simp [probReal_univ])))
  have hlb (μ : P.FullRandomizedPolicy) :
      P.randValueFun M 0 (x₁, P.emptyHistory) ≤
        sSup ((fun γ : P.FullNaturePolicy ↦ P.randGameExpectedCost μ γ x₁) ''
          {γ | γ.IsAdmissible M}) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ, hγ, hge⟩ := exists_admissible_fullNaturePolicy_eps_optimal hP hM μ x₁ hε
    have hle := le_csSup (hbdd_sup μ) ⟨γ, hγ, rfl⟩
    linarith
  obtain ⟨μStar, hμStar⟩ := exists_optimal_randomizedPolicy hP hM
  have hub_star :
      sSup ((fun γ : P.FullNaturePolicy ↦
        P.randGameExpectedCost (μStar.toFullRandomizedPolicy hP) γ x₁) ''
        {γ | γ.IsAdmissible M}) ≤ P.randValueFun M 0 (x₁, P.emptyHistory) :=
    csSup_le (hadm_ne.image _) fun _ ⟨γ, hγ, h⟩ ↦
      h ▸ randGameExpectedCost_le_randValueFun_of_bellmanOptimal hP hM hμStar hγ x₁
  have hval : P.randGameValue M x₁ = P.randValueFun M 0 (x₁, P.emptyHistory) := by
    have hne_mu : (Set.univ : Set P.FullRandomizedPolicy).Nonempty :=
      ⟨μStar.toFullRandomizedPolicy hP, trivial⟩
    refine le_antisymm ?_ (le_csInf (hne_mu.image _) fun _ ⟨μ, _, h⟩ ↦ h ▸ hlb μ)
    have hbdd_inf : BddBelow ((fun μ' : P.FullRandomizedPolicy ↦
        sSup ((fun γ : P.FullNaturePolicy ↦ P.randGameExpectedCost μ' γ x₁) ''
          {γ | γ.IsAdmissible M})) '' Set.univ) :=
      ⟨P.randValueFun M 0 (x₁, P.emptyHistory), fun _ ⟨μ, _, h⟩ ↦ h ▸ hlb μ⟩
    exact (csInf_le hbdd_inf ⟨μStar.toFullRandomizedPolicy hP, mem_univ _, rfl⟩).trans hub_star
  refine ⟨hval, fun {μ} hμ μ' _ ↦ ?_⟩
  have hub_μ :
      sSup ((fun γ : P.FullNaturePolicy ↦
        P.randGameExpectedCost (μ.toFullRandomizedPolicy hP) γ x₁) ''
        {γ | γ.IsAdmissible M}) ≤ P.randValueFun M 0 (x₁, P.emptyHistory) :=
    csSup_le (hadm_ne.image _) fun _ ⟨γ, hγ, h⟩ ↦
      h ▸ randGameExpectedCost_le_randValueFun_of_bellmanOptimal hP hM hμ hγ x₁
  simp only [mem_ofPred_eq]
  exact hub_μ.trans (hlb μ')

end RandomizedGameVerification

end Papers.arxiv_2406_05648
