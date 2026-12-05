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

public import Papers.arxiv_2406_05648.DynamicEquations

import Mathlib.Topology.Compactness.Compact

/-!
# Game Duality and Existence of Non-Randomized Optimal Policies

Dual distributionally robust dynamic programming equations, strong minimax duality between the
primal and dual randomized game formulations, necessary and sufficient saddle-point conditions for
non-randomized optimal policies, convexity-based sufficiency, counterexample to omitted
terminal-cost convexity, and the distributionally robust inventory control model
(`arXiv:2406.05648`), formalized under standard Lean axioms.

## Main declarations

- `StochasticControlProblem.dualValueFun`, `StochasticControlProblem.dualStageExp`,
  `StochasticControlProblem.dualBellmanDistObj`, `dualValueFun_last`, `dualValueFun_castSucc`,
  `dualValueFun_eq_pureInnerInf`, `continuous_dualValueFun`, `dualValueFun_le_randValueFun`,
  `dualValueFun_eq_randValueFun_and_exists_saddlePoint`.
- `StochasticControlProblem.HasPureBellmanSaddlePoint`,
  `exists_nonrandomized_optimal_policy_iff_saddlePoint`,
  `StochasticControlProblem.IsConvexAffineProblem`,
  `convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex`,
  `exists_counterexample_cor1_without_convex_terminalCost`.
- `inventoryControlProblem`, `isCompactContinuousProblem_inventoryControlProblem`,
  `isConvexAffineProblem_inventoryControlProblem`, `exists_optimal_purePolicy_inventoryModel`.

## Source correspondence

- `\eqref{randsoc-4}`, `\eqref{rands-4a}`, `\label{prop_duality_game}`: `dualValueFun`,
  `dualStageExp`, `dualBellmanDistObj`, `dualValueFun_last`, `dualValueFun_castSucc`,
  `dualValueFun_eq_pureInnerInf`, `continuous_dualValueFun`, `dualValueFun_le_randValueFun`,
  `dualValueFun_eq_randValueFun_and_exists_saddlePoint`.
- `\label{subsec_nonrandom_opt}`, `\label{thrm_nonrandom_opt}`: `HasPureBellmanSaddlePoint`,
  `exists_nonrandomized_optimal_policy_iff_saddlePoint`.
- `\label{cor-1}`: `IsConvexAffineProblem`,
  `convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex`,
  `exists_counterexample_cor1_without_convex_terminalCost`.
- `\eqref{intr-1}`: `inventoryControlProblem`, `isCompactContinuousProblem_inventoryControlProblem`,
  `isConvexAffineProblem_inventoryControlProblem`, `exists_optimal_purePolicy_inventoryModel`.

## Formalization Notes

- In `\label{cor-1}`, the statement omits convexity of the terminal cost $f_{T+1}(x_{T+1})$.
  On a one-stage problem with $\mathcal{U}_1 = \Xi_1 = [-1, 1]$, full ambiguity set
  $\mathcal{M}_1 = \mathcal{P}([-1, 1])$, $f_1 \equiv 0$,
  $F_1(x_1, u_1, \xi_1) = x_1 + u_1 - \xi_1$, and non-convex terminal cost $f_2(x_2) = -x_2^2$,
  all remaining hypotheses hold, yet $V_1(0) \le -1 < 0 = \mathcal{V}_1(0)$, $\mathcal{V}_1$ is
  non-convex, and no non-randomized optimal policy exists
  (`exists_counterexample_cor1_without_convex_terminalCost`). Including
  `ConvexOn ℝ Set.univ P.terminalCost` in `IsConvexAffineProblem` restores convexity of
  $\mathcal{V}_t(\cdot, \xi_{[t-1]})$ and existence of a pure optimal policy
  (`convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex`).
-/

@[expose] public section

namespace Papers.arxiv_2406_05648

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Dual Distributionally Robust Dynamic Equations and Game Duality -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- Dual distributionally robust Bellman value functions $Q_k(x_k, \xi_{[k-1]})$ defined by
backward induction via $\sup_{P_t \in \mathcal{P}_t^{\xi_{[t-1]}}} \inf_{\mu_t \in \mathcal{C}_t}$.
-/
noncomputable def dualValueFun (M : P.AmbiguityMultifunction) :
    ∀ k : Fin (T + 1), P.StateSpace k × P.DistHistory k → ℝ :=
  Fin.reverseInduction (fun p ↦ P.terminalCost p.1) fun t Qnext p ↦
    sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      sInf ((fun μt : ProbabilityMeasure (P.CtrlElem t) ↦
        ∫ q : P.CtrlElem t × P.DistElem t,
          (P.stageCost t p.1 q.1.1 q.2.1 +
            Qnext (P.transition t p.1 q.1.1 q.2.1, P.appendHistory p.2 q.2))
          ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t)))) ''
        Set.univ)) '' M t p.2)

/-- Stage-`t` dual expectation $\mathbb{E}_{(u_t, \xi_t) \sim \mu_t \times P_t}
[f_t(x_t, u_t, \xi_t) + Q_{t+1}(F_t(x_t, u_t, \xi_t), \xi_{[t]})]$. -/
noncomputable def dualStageExp (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc)
    (μt : ProbabilityMeasure (P.CtrlElem t)) (Pt : ProbabilityMeasure (P.DistElem t)) : ℝ :=
  ∫ q : P.CtrlElem t × P.DistElem t,
    (P.stageCost t x q.1.1 q.2.1 +
      P.dualValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2))
    ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t)))

/-- Definitional unfolding of `dualStageExp`. -/
lemma dualStageExp_def (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) :
    P.dualStageExp M t x h = fun (μt : ProbabilityMeasure (P.CtrlElem t))
      (Pt : ProbabilityMeasure (P.DistElem t)) ↦
      ∫ q : P.CtrlElem t × P.DistElem t,
        (P.stageCost t x q.1.1 q.2.1 +
          P.dualValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2))
        ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t))) := rfl

/-- Stage-`t` dual Bellman disturbance objective
$\inf_{\mu_t \in \mathcal{C}_t} \mathrm{dualStageExp}_t(x_t, \xi_{[t-1]}, \mu_t, P_t)$. -/
noncomputable def dualBellmanDistObj (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc)
    (Pt : ProbabilityMeasure (P.DistElem t)) : ℝ :=
  sInf ((fun μt : ProbabilityMeasure (P.CtrlElem t) ↦ P.dualStageExp M t x h μt Pt) '' Set.univ)

/-- Definitional unfolding of `dualBellmanDistObj`. -/
lemma dualBellmanDistObj_def (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) :
    P.dualBellmanDistObj M t x h = fun Pt ↦
      sInf ((fun μt : ProbabilityMeasure (P.CtrlElem t) ↦
        P.dualStageExp M t x h μt Pt) '' Set.univ) := rfl

end StochasticControlProblem

section GameDuality

open StochasticControlProblem

/-- Terminal boundary condition $Q_{T+1}(x_{T+1}, \xi_{[T]}) = f_{T+1}(x_{T+1})$. -/
@[simp, grind =] theorem dualValueFun_last {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (p : P.StateSpace (Fin.last T) × P.DistHistory (Fin.last T)) :
    P.dualValueFun M (Fin.last T) p = P.terminalCost p.1 := by simp [dualValueFun]

/-- Dual dynamic programming recursion $Q_t(x_t, \xi_{[t-1]}) =
\sup_{P_t \in \mathcal{P}_t^{\xi_{[t-1]}}} \mathrm{dualBellmanDistObj}_t(x_t, \xi_{[t-1]}, P_t)$. -/
@[simp, grind =] theorem dualValueFun_castSucc {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    P.dualValueFun M t.castSucc (x, h) =
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        P.dualBellmanDistObj M t x h Pt) '' M t h) := by
  simp only [dualValueFun, Fin.reverseInduction_castSucc]; rfl

private lemma compact_metrizable_t2_probDistElem {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    CompactSpace (P.DistElem t) ∧
    CompactSpace (ProbabilityMeasure (P.DistElem t)) ∧
    MetrizableSpace (ProbabilityMeasure (P.DistElem t)) ∧
    T2Space (ProbabilityMeasure (P.DistElem t)) := by
  have h1 : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have h2 : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
    compactSpace_probabilityMeasure (P.DistElem t)
  have h3 : MetrizableSpace (ProbabilityMeasure (P.DistElem t)) :=
    metrizableSpace_probabilityMeasure (P.DistElem t)
  have h4 : T2Space (ProbabilityMeasure (P.DistElem t)) := by
    let _ := metrizableSpaceMetric (ProbabilityMeasure (P.DistElem t)); infer_instance
  exact ⟨h1, h2, h3, h4⟩

private lemma compact_metrizable_t2_probCtrlElem {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (t : Fin T) :
    CompactSpace (P.CtrlElem t) ∧
    CompactSpace (ProbabilityMeasure (P.CtrlElem t)) ∧
    MetrizableSpace (ProbabilityMeasure (P.CtrlElem t)) ∧
    T2Space (ProbabilityMeasure (P.CtrlElem t)) := by
  have h1 : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have h2 : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
    compactSpace_probabilityMeasure (P.CtrlElem t)
  have h3 : MetrizableSpace (ProbabilityMeasure (P.CtrlElem t)) :=
    metrizableSpace_probabilityMeasure (P.CtrlElem t)
  have h4 : T2Space (ProbabilityMeasure (P.CtrlElem t)) := by
    let _ := metrizableSpaceMetric (ProbabilityMeasure (P.CtrlElem t)); infer_instance
  exact ⟨h1, h2, h3, h4⟩

private lemma isContinuousMultifunction_comp {Γ Λ X : Type*} [TopologicalSpace Γ]
    [TopologicalSpace Λ] [TopologicalSpace X] {Φ : Γ → Set X} {g : Λ → Γ}
    (hΦ : IsContinuousMultifunction Φ) (hg : Continuous g) :
    IsContinuousMultifunction (fun l ↦ Φ (g l)) := by
  refine ⟨fun l ↦ hΦ.nonempty (g l),
    hΦ.isClosedGraph.preimage ((hg.comp continuous_fst).prodMk continuous_snd), ?_⟩
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  exact ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hΦ.lowerHemicontinuous) U hU).preimage
    hg

private lemma continuous_dualStep_bellman {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (M : P.AmbiguityMultifunction)
    (hM : P.IsContinuousAmbiguity M) (t : Fin T)
    {Qnext : P.StateSpace t.succ × P.DistHistory t.succ → ℝ} (hQ : Continuous Qnext) :
    Continuous (fun p : P.StateSpace t.castSucc × P.DistHistory t.castSucc ↦
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        sInf ((fun μt : ProbabilityMeasure (P.CtrlElem t) ↦
          ∫ r : P.CtrlElem t × P.DistElem t,
            (P.stageCost t p.1 r.1.1 r.2.1 +
              Qnext (P.transition t p.1 r.1.1 r.2.1, P.appendHistory p.2 r.2))
            ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t)))) ''
          Set.univ)) '' M t p.2)) := by
  obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probCtrlElem hP t
  obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probDistElem hP t
  have : Nonempty (ProbabilityMeasure (P.CtrlElem t)) :=
    ⟨⟨Measure.dirac (hP.nonempty_ctrlElem t).some, Measure.dirac.isProbabilityMeasure⟩⟩
  have hin : Continuous (fun r : (P.StateSpace t.castSucc × P.DistHistory t.castSucc) ×
      P.CtrlElem t × P.DistElem t ↦ (r.1.1, r.2.1.1, r.2.2.1)) :=
    continuous_fst.fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add (hQ.comp
    (((hP.continuous_transition t).comp hin).prodMk
      ((P.continuous_appendHistory t).comp (continuous_fst.snd.prodMk continuous_snd.snd))))
  have hprod_cont : Continuous (fun q : ProbabilityMeasure (P.CtrlElem t) ×
      ((P.StateSpace t.castSucc × P.DistHistory t.castSucc) ×
        ProbabilityMeasure (P.DistElem t)) ↦
      ∫ r : P.CtrlElem t × P.DistElem t,
        (P.stageCost t q.2.1.1 r.1.1 r.2.1 +
          Qnext (P.transition t q.2.1.1 r.1.1 r.2.1, P.appendHistory q.2.1.2 r.2))
        ∂((q.1 : Measure (P.CtrlElem t)).prod (q.2.2 : Measure (P.DistElem t)))) :=
    (continuous_prod_integral_parametric hg).comp
      (continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst))
  exact continuous_paramSupVal_of_isContinuousMultifunction
    ((continuous_sInf_univ_of_continuous hprod_cont).comp continuous_swap)
    (isContinuousMultifunction_comp (hM.apply t) continuous_snd)

/-- Under `IsCompactContinuousProblem` and `IsContinuousAmbiguity`, the dual Bellman value
function `P.dualValueFun M k` is jointly continuous in $(x_k, \xi_{[k-1]})$ at every stage `k`. -/
theorem continuous_dualValueFun {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (k : Fin (T + 1)) : Continuous (P.dualValueFun M k) := by
  induction k using Fin.reverseInduction with
  | last =>
      rw [dualValueFun, Fin.reverseInduction_last]
      exact hP.continuous_terminalCost.comp continuous_fst
  | cast t ih =>
      rw [dualValueFun, Fin.reverseInduction_castSucc]
      exact continuous_dualStep_bellman hP M hM t ih

private lemma bddBelow_dualStageExp {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)) :
    BddBelow ((fun μt ↦ P.dualStageExp M t x h μt Pt) '' Set.univ) := by
  obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probCtrlElem hP t
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have hin : Continuous (fun r : Unit × P.CtrlElem t × P.DistElem t ↦ (x, r.2.1.1, r.2.2.1)) :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add ((continuous_dualValueFun hP hM t.succ).comp
    (((hP.continuous_transition t).comp hin).prodMk ((P.continuous_appendHistory t).comp
      ((continuous_const (y := h)).prodMk continuous_snd.snd))))
  have hcont := (continuous_prod_integral_parametric hg).comp
    ((continuous_const (y := Pt)).prodMk (continuous_id.prodMk (continuous_const (y := ()))))
  exact (isCompact_univ.image hcont).bddBelow

private lemma bddAbove_randStageExp {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (μt : ProbabilityMeasure (P.CtrlElem t)) :
    BddAbove ((fun Pt ↦ P.randStageExp M t x h μt Pt) '' M t h) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
    compactSpace_probabilityMeasure (P.DistElem t)
  have hin : Continuous (fun r : Unit × P.CtrlElem t × P.DistElem t ↦ (x, r.2.1.1, r.2.2.1)) :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add ((continuous_randValueFun hP hM t.succ).comp
    (((hP.continuous_transition t).comp hin).prodMk ((P.continuous_appendHistory t).comp
      ((continuous_const (y := h)).prodMk continuous_snd.snd))))
  have hcont := (continuous_prod_integral_parametric hg).comp
    (continuous_id.prodMk ((continuous_const (y := μt)).prodMk (continuous_const (y := ()))))
  exact ((hM.apply t).isCompact_apply h |>.image hcont).bddAbove

private lemma dualBellmanDistObj_eq_pureInf {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)) :
    P.dualBellmanDistObj M t x h Pt =
      sInf ((fun u : P.CtrlElem t ↦
        ∫ ξ : P.DistElem t,
          (P.stageCost t x u.1 ξ.1 +
            P.dualValueFun M t.succ (P.transition t x u.1 ξ.1, P.appendHistory h ξ))
          ∂(Pt : Measure (P.DistElem t))) '' Set.univ) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  let φ : P.CtrlElem t × P.DistElem t → ℝ := fun q ↦
    P.stageCost t x q.1.1 q.2.1 +
      P.dualValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2)
  have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hφ : Continuous φ := ((hP.continuous_stageCost t).comp hin).add
    ((continuous_dualValueFun hP hM t.succ).comp (((hP.continuous_transition t).comp hin).prodMk
      ((P.continuous_appendHistory t).comp (continuous_const.prodMk continuous_snd))))
  let gP : C(P.CtrlElem t, ℝ) :=
    ⟨fun u ↦ ∫ ξ, φ (u, ξ) ∂(Pt : Measure (P.DistElem t)),
      (continuous_integral_parametric hφ).comp (continuous_const.prodMk continuous_id)⟩
  have hbdd_u : BddBelow ((fun u : P.CtrlElem t ↦ gP u) '' Set.univ) :=
    (isCompact_univ.image gP.continuous).bddBelow
  have hfub (μt : ProbabilityMeasure (P.CtrlElem t)) :
      P.dualStageExp M t x h μt Pt = ∫ u : P.CtrlElem t, gP u ∂(μt : Measure (P.CtrlElem t)) :=
    integral_prod φ ((BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩).integrable _)
  let δ₀ : ProbabilityMeasure (P.CtrlElem t) :=
    ⟨Measure.dirac (hP.nonempty_ctrlElem t).some, Measure.dirac.isProbabilityMeasure⟩
  refine le_antisymm (le_csInf (Set.univ_nonempty.image _) ?_)
    (le_csInf ⟨_, δ₀, mem_univ _, rfl⟩ ?_)
  · rintro _ ⟨u, -, rfl⟩
    let δu : ProbabilityMeasure (P.CtrlElem t) :=
      ⟨Measure.dirac u, Measure.dirac.isProbabilityMeasure⟩
    have hδ_eq : P.dualStageExp M t x h δu Pt =
        ∫ ξ : P.DistElem t, φ (u, ξ) ∂(Pt : Measure (P.DistElem t)) := by
      rw [hfub δu]
      change ∫ v : P.CtrlElem t, gP v ∂Measure.dirac u =
        ∫ ξ : P.DistElem t, φ (u, ξ) ∂(Pt : Measure (P.DistElem t))
      rw [integral_dirac' gP u gP.continuous.stronglyMeasurable]
      rfl
    change sInf ((fun μt ↦ P.dualStageExp M t x h μt Pt) '' Set.univ) ≤
      ∫ ξ : P.DistElem t, φ (u, ξ) ∂(Pt : Measure (P.DistElem t))
    rw [← hδ_eq]
    exact csInf_le (bddBelow_dualStageExp hP hM t x h Pt) ⟨δu, mem_univ _, rfl⟩
  · rintro _ ⟨μt, -, rfl⟩
    dsimp only
    rw [hfub μt]
    calc sInf ((fun u' : P.CtrlElem t ↦ gP u') '' Set.univ)
        = ∫ _ : P.CtrlElem t, sInf ((fun u' : P.CtrlElem t ↦ gP u') '' Set.univ)
            ∂(μt : Measure (P.CtrlElem t)) := by simp
      _ ≤ ∫ u : P.CtrlElem t, gP u ∂(μt : Measure (P.CtrlElem t)) :=
          integral_mono (integrable_const _)
            ((BoundedContinuousFunction.mkOfCompact gP).integrable _)
            fun u ↦ csInf_le hbdd_u ⟨u, mem_univ _, rfl⟩

/-- Equivalent pure-action inner infimum representation of the dual Bellman equation:
$Q_t(x_t, \xi_{[t-1]}) = \sup_{P_t \in \mathcal{P}_t^{\xi_{[t-1]}}} \inf_{u_t \in \mathcal{U}_t}
\mathbb{E}_{P_t}[f_t(x_t, u_t, \xi_t) + Q_{t+1}(F_t(x_t, u_t, \xi_t), \xi_{[t]})]$. -/
theorem dualValueFun_eq_pureInnerInf {T : ℕ} (P : StochasticControlProblem T)
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    P.dualValueFun M t.castSucc (x, h) =
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        sInf ((fun u : P.CtrlElem t ↦
          ∫ ξ : P.DistElem t,
            (P.stageCost t x u.1 ξ.1 +
              P.dualValueFun M t.succ (P.transition t x u.1 ξ.1, P.appendHistory h ξ))
            ∂(Pt : Measure (P.DistElem t))) '' Set.univ)) '' M t h) := by
  rw [dualValueFun_castSucc]
  congr 1; ext y; simp only [mem_image]
  exact exists_congr fun Pt ↦ and_congr_right fun _ ↦
    by rw [dualBellmanDistObj_eq_pureInf hP hM t x h Pt]

/-- Weak minimax duality between the dual and primal randomized dynamic programming value
functions: $Q_k(x_k, \xi_{[k-1]}) \le V_k(x_k, \xi_{[k-1]})$ at every stage `k`. -/
theorem dualValueFun_le_randValueFun {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k) :
    P.dualValueFun M k p ≤ P.randValueFun M k p := by
  induction k using Fin.reverseInduction with
  | last => simp only [dualValueFun_last, randValueFun_last, le_rfl]
  | cast t ih =>
      rcases p with ⟨x, h⟩
      have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
      have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
      let δ₀ : ProbabilityMeasure (P.CtrlElem t) :=
        ⟨Measure.dirac (hP.nonempty_ctrlElem t).some, Measure.dirac.isProbabilityMeasure⟩
      rw [dualValueFun_castSucc, randValueFun_castSucc]
      refine csSup_le (((hM.apply t).nonempty h).image _) ?_
      rintro _ ⟨Pt, hPt, rfl⟩
      refine le_csInf ⟨_, δ₀, mem_univ _, rfl⟩ ?_
      rintro _ ⟨μt, -, rfl⟩
      refine (csInf_le (bddBelow_dualStageExp hP hM t x h Pt) ⟨μt, mem_univ _, rfl⟩).trans ?_
      refine le_trans ?_ (le_csSup (bddAbove_randStageExp hP hM t x h μt) ⟨Pt, hPt, rfl⟩)
      have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
        continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      have hd_cont : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦
          P.stageCost t x q.1.1 q.2.1 +
            P.dualValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2)) :=
        ((hP.continuous_stageCost t).comp hin).add ((continuous_dualValueFun hP hM t.succ).comp
          (((hP.continuous_transition t).comp hin).prodMk
            ((P.continuous_appendHistory t).comp (continuous_const.prodMk continuous_snd))))
      have hr_cont : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦
          P.stageCost t x q.1.1 q.2.1 +
            P.randValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2)) :=
        ((hP.continuous_stageCost t).comp hin).add ((continuous_randValueFun hP hM t.succ).comp
          (((hP.continuous_transition t).comp hin).prodMk
            ((P.continuous_appendHistory t).comp (continuous_const.prodMk continuous_snd))))
      exact integral_mono ((BoundedContinuousFunction.mkOfCompact ⟨_, hd_cont⟩).integrable _)
        ((BoundedContinuousFunction.mkOfCompact ⟨_, hr_cont⟩).integrable _)
        fun q ↦ add_le_add le_rfl (ih (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2))

/-- **Strong duality of the randomized game formulation**: under `IsCompactContinuousProblem`,
`IsContinuousAmbiguity`, and `IsConvexValuedAmbiguity`, the dual and primal randomized value
functions coincide ($Q_k = V_k$ for all $k$) and every stagewise min-max problem admits a
randomized saddle point $(\mu_t^*, P_t^*) \in \mathcal{C}_t \times \mathcal{P}_t^{\xi_{[t-1]}}$. -/
theorem dualValueFun_eq_randValueFun_and_exists_saddlePoint {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M)
    (hM_conv : P.IsConvexValuedAmbiguity M) :
    (∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
      P.dualValueFun M k p = P.randValueFun M k p) ∧
    (∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
      ∃ μStar : ProbabilityMeasure (P.CtrlElem t), ∃ PStar ∈ M t h,
        IsSaddlePointOn Set.univ (M t h) (P.dualStageExp M t x h) μStar PStar) := by
  have heq : ∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
      P.dualValueFun M k p = P.randValueFun M k p := by
    intro k
    induction k using Fin.reverseInduction with
    | last => intro p; simp only [dualValueFun_last, randValueFun_last]
    | cast t ih =>
        rintro ⟨x, h⟩
        obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probCtrlElem hP t
        obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probDistElem hP t
        have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
        let φ : P.CtrlElem t × P.DistElem t → ℝ := fun q ↦
          P.stageCost t x q.1.1 q.2.1 +
            P.dualValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2)
        have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
          continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))
        have hφ : Continuous φ := ((hP.continuous_stageCost t).comp hin).add
          ((continuous_dualValueFun hP hM t.succ).comp
            (((hP.continuous_transition t).comp hin).prodMk
              ((P.continuous_appendHistory t).comp (continuous_const.prodMk continuous_snd))))
        have hsion := (exists_saddlePoint_randomized_measure
          ((hM.apply t).nonempty h) ((hM.apply t).isClosed_apply h) (hM_conv t h) hφ).2.1
        have hstage_eq : P.dualStageExp M t x h = P.randStageExp M t x h := by
          ext μt Pt; simp only [dualStageExp, randStageExp, ih]
        rw [dualValueFun_castSucc, randValueFun_castSucc]
        dsimp only [dualBellmanDistObj, randBellmanObj]
        rw [← hstage_eq]
        exact hsion.symm
  refine ⟨heq, fun t x h ↦ ?_⟩
  obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probCtrlElem hP t
  obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probDistElem hP t
  have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
  let φ : P.CtrlElem t × P.DistElem t → ℝ := fun q ↦
    P.stageCost t x q.1.1 q.2.1 +
      P.dualValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2)
  have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hφ : Continuous φ := ((hP.continuous_stageCost t).comp hin).add
    ((continuous_dualValueFun hP hM t.succ).comp (((hP.continuous_transition t).comp hin).prodMk
      ((P.continuous_appendHistory t).comp (continuous_const.prodMk continuous_snd))))
  exact (exists_saddlePoint_randomized_measure
    ((hM.apply t).nonempty h) ((hM.apply t).isClosed_apply h) (hM_conv t h) hφ).2.2

end GameDuality

/-! ### Non-Randomized Optimal Policies, Convexity Sufficiency, and Inventory Model -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- Existence of a pure-control saddle point $(u_t^*, P_t^*) \in \mathcal{U}_t \times
\mathcal{P}_t^{\xi_{[t-1]}}$ for the stagewise min-max problem at every stage $t$, state $x$,
and disturbance history $h$. -/
def HasPureBellmanSaddlePoint (M : P.AmbiguityMultifunction) : Prop :=
  ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
    ∃ (uStar : P.CtrlElem t) (PStar : ProbabilityMeasure (P.DistElem t)),
      PStar ∈ M t h ∧ IsSaddlePointOn Set.univ (M t h) (P.pureStageExp M t x h) uStar PStar

/-- Definitional unfolding of `HasPureBellmanSaddlePoint`. -/
lemma hasPureBellmanSaddlePoint_def (M : P.AmbiguityMultifunction) :
    P.HasPureBellmanSaddlePoint M =
      ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
        ∃ (uStar : P.CtrlElem t) (PStar : ProbabilityMeasure (P.DistElem t)),
          PStar ∈ M t h ∧ IsSaddlePointOn Set.univ (M t h) (P.pureStageExp M t x h) uStar PStar :=
  rfl

/-- Characterization of `HasPureBellmanSaddlePoint`. -/
@[simp, grind =] lemma hasPureBellmanSaddlePoint_iff {M : P.AmbiguityMultifunction} :
    P.HasPureBellmanSaddlePoint M ↔
      ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
        ∃ (uStar : P.CtrlElem t) (PStar : ProbabilityMeasure (P.DistElem t)),
          PStar ∈ M t h ∧ IsSaddlePointOn Set.univ (M t h) (P.pureStageExp M t x h) uStar PStar :=
  Iff.rfl

/-- Convexity and affine-dynamics structure: convex admissible control sets $\mathcal{U}_t$,
jointly convex stage costs $f_t(\cdot, \cdot, \xi_t)$ on $\mathbb{R}^{n_t} \times \mathcal{U}_t$,
convex terminal cost $f_{T+1}$, and affine state transitions
$F_t(x_t, u_t, \xi_t) = A_t(\xi_t) x_t + B_t(\xi_t) u_t + b_t(\xi_t)$. -/
def IsConvexAffineProblem (P : StochasticControlProblem T) : Prop :=
  (∀ t : Fin T, Convex ℝ (P.ctrlSet t)) ∧
  (∀ (t : Fin T) (ξ : P.DistElem t),
    ConvexOn ℝ (Set.univ ×ˢ P.ctrlSet t)
      (fun q : P.StateSpace t.castSucc × P.CtrlSpace t ↦ P.stageCost t q.1 q.2 ξ.1)) ∧
  ConvexOn ℝ Set.univ P.terminalCost ∧
  (∀ (t : Fin T) (ξ : P.DistElem t),
    ∃ (A : P.StateSpace t.castSucc →ₗ[ℝ] P.StateSpace t.succ)
      (B : P.CtrlSpace t →ₗ[ℝ] P.StateSpace t.succ)
      (b : P.StateSpace t.succ),
      ∀ x u, P.transition t x u ξ.1 = A x + B u + b)

/-- Definitional unfolding of `IsConvexAffineProblem`. -/
lemma isConvexAffineProblem_def (P : StochasticControlProblem T) :
    P.IsConvexAffineProblem =
      ((∀ t : Fin T, Convex ℝ (P.ctrlSet t)) ∧
      (∀ (t : Fin T) (ξ : P.DistElem t),
        ConvexOn ℝ (Set.univ ×ˢ P.ctrlSet t)
          (fun q : P.StateSpace t.castSucc × P.CtrlSpace t ↦ P.stageCost t q.1 q.2 ξ.1)) ∧
      ConvexOn ℝ Set.univ P.terminalCost ∧
      (∀ (t : Fin T) (ξ : P.DistElem t),
        ∃ (A : P.StateSpace t.castSucc →ₗ[ℝ] P.StateSpace t.succ)
          (B : P.CtrlSpace t →ₗ[ℝ] P.StateSpace t.succ)
          (b : P.StateSpace t.succ),
          ∀ x u, P.transition t x u ξ.1 = A x + B u + b)) := rfl

/-- Characterization of `IsConvexAffineProblem`. -/
@[simp, grind =] lemma isConvexAffineProblem_iff {P : StochasticControlProblem T} :
    P.IsConvexAffineProblem ↔
      (∀ t : Fin T, Convex ℝ (P.ctrlSet t)) ∧
      (∀ (t : Fin T) (ξ : P.DistElem t),
        ConvexOn ℝ (Set.univ ×ˢ P.ctrlSet t)
          (fun q : P.StateSpace t.castSucc × P.CtrlSpace t ↦ P.stageCost t q.1 q.2 ξ.1)) ∧
      ConvexOn ℝ Set.univ P.terminalCost ∧
      (∀ (t : Fin T) (ξ : P.DistElem t),
        ∃ (A : P.StateSpace t.castSucc →ₗ[ℝ] P.StateSpace t.succ)
          (B : P.CtrlSpace t →ₗ[ℝ] P.StateSpace t.succ)
          (b : P.StateSpace t.succ),
          ∀ x u, P.transition t x u ξ.1 = A x + B u + b) := Iff.rfl

end StochasticControlProblem

section NonrandomizedOptimality

open StochasticControlProblem

private lemma pureStageExp_eq_randStageExp_dirac {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T)
    (heq : ∀ p, P.randValueFun M t.succ p = P.pureValueFun M t.succ p)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) (u : P.CtrlElem t)
    (Pt : ProbabilityMeasure (P.DistElem t)) :
    P.pureStageExp M t x h u Pt =
      P.randStageExp M t x h ⟨Measure.dirac u, Measure.dirac.isProbabilityMeasure⟩ Pt := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  let gProd : P.CtrlElem t × P.DistElem t → ℝ := fun q ↦
    P.stageCost t x q.1.1 q.2.1 +
      P.randValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2)
  have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hgProd : Continuous gProd := ((hP.continuous_stageCost t).comp hin).add
    ((continuous_randValueFun hP hM t.succ).comp (((hP.continuous_transition t).comp hin).prodMk
      ((P.continuous_appendHistory t).comp (continuous_const.prodMk continuous_snd))))
  let δu : ProbabilityMeasure (P.CtrlElem t) :=
    ⟨Measure.dirac u, Measure.dirac.isProbabilityMeasure⟩
  have hfub : P.randStageExp M t x h δu Pt =
      ∫ u' : P.CtrlElem t, (∫ ξ : P.DistElem t, gProd (u', ξ) ∂(Pt : Measure (P.DistElem t)))
        ∂(Measure.dirac u) :=
    integral_prod gProd ((BoundedContinuousFunction.mkOfCompact ⟨gProd, hgProd⟩).integrable _)
  have hinner : Continuous (fun u' : P.CtrlElem t ↦
      ∫ ξ : P.DistElem t, gProd (u', ξ) ∂(Pt : Measure (P.DistElem t))) :=
    (continuous_integral_parametric hgProd).comp ((continuous_const (y := Pt)).prodMk continuous_id)
  calc P.pureStageExp M t x h u Pt
      = ∫ u' : P.CtrlElem t, (∫ ξ : P.DistElem t, gProd (u', ξ) ∂(Pt : Measure (P.DistElem t)))
          ∂(Measure.dirac u) := by
          rw [integral_dirac' _ u hinner.stronglyMeasurable]
          simp only [pureStageExp, gProd, heq]
    _ = P.randStageExp M t x h δu Pt := hfub.symm

private lemma pureBellmanActionObj_eq_randBellmanObj_dirac {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T)
    (heq : ∀ p, P.randValueFun M t.succ p = P.pureValueFun M t.succ p)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) (u : P.CtrlElem t) :
    P.pureBellmanActionObj M t x h u =
      P.randBellmanObj M t x h ⟨Measure.dirac u, Measure.dirac.isProbabilityMeasure⟩ := by
  simp only [pureBellmanActionObj, randBellmanObj,
    pureStageExp_eq_randStageExp_dirac hP hM t heq x h u]

private lemma bddAbove_pureStageExp {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (u : P.CtrlElem t) :
    BddAbove ((fun Pt ↦ P.pureStageExp M t x h u Pt) '' M t h) := by
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
    compactSpace_probabilityMeasure (P.DistElem t)
  have hin : Continuous (fun r : Unit × P.DistElem t ↦ (x, u.1, r.2.1)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add ((continuous_pureValueFun hP hM t.succ).comp
    (((hP.continuous_transition t).comp hin).prodMk ((P.continuous_appendHistory t).comp
      ((continuous_const (y := h)).prodMk continuous_snd))))
  have hcont := (continuous_integral_parametric hg).comp
    (continuous_id.prodMk (continuous_const (y := ())))
  exact ((hM.apply t).isCompact_apply h |>.image hcont).bddAbove

private lemma bddBelow_pureStageExp {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)) :
    BddBelow ((fun u : P.CtrlElem t ↦ P.pureStageExp M t x h u Pt) '' Set.univ) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add ((continuous_pureValueFun hP hM t.succ).comp
    (((hP.continuous_transition t).comp hin).prodMk ((P.continuous_appendHistory t).comp
      ((continuous_const (y := h)).prodMk continuous_snd))))
  have hcont := (continuous_integral_parametric hg).comp
    ((continuous_const (y := Pt)).prodMk continuous_id)
  exact (isCompact_univ.image hcont).bddBelow

/-- **Necessary and sufficient condition for existence of a non-randomized optimal policy**:
under `IsCompactContinuousProblem`, `IsContinuousAmbiguity`, and `IsConvexValuedAmbiguity`, the
following are equivalent:
1. There exists a pure policy $\pi \in \Pi$ whose induced randomized policy is optimal;
2. The randomized and pure dynamic programming value functions coincide ($V_k = \mathcal{V}_k$);
3. Every stagewise pure min-max problem admits a saddle point $(u_t^*, P_t^*)$. -/
theorem exists_nonrandomized_optimal_policy_iff_saddlePoint {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M)
    (hM_conv : P.IsConvexValuedAmbiguity M) :
    ((∃ π : P.PurePolicy, P.IsRandBellmanOptimalPolicy M π.toRandomizedPolicy) ↔
      (∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
        P.randValueFun M k p = P.pureValueFun M k p)) ∧
    ((∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
        P.randValueFun M k p = P.pureValueFun M k p) ↔
      P.HasPureBellmanSaddlePoint M) := by
  have hdual := (dualValueFun_eq_randValueFun_and_exists_saddlePoint hP hM hM_conv).1
  have h12 : (∃ π : P.PurePolicy, P.IsRandBellmanOptimalPolicy M π.toRandomizedPolicy) →
      (∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
        P.randValueFun M k p = P.pureValueFun M k p) := by
    rintro ⟨π, hπ⟩ k
    induction k using Fin.reverseInduction with
    | last => intro p; simp only [randValueFun_last, pureValueFun_last]
    | cast t ih =>
        rintro ⟨x, h⟩
        have hle := randValueFun_le_pureValueFun hP hM t.castSucc (x, h)
        have hge : P.pureValueFun M t.castSucc (x, h) ≤ P.randValueFun M t.castSucc (x, h) := by
          rw [← IsRandBellmanOptimalPolicy.bellmanObj_eq_randValueFun hP hM hπ t x h,
            PurePolicy.toRandomizedPolicy_apply,
            ← pureBellmanActionObj_eq_randBellmanObj_dirac hP hM t ih x h (π t (x, h)),
            pureValueFun_castSucc]
          have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
          have hcont : Continuous (P.pureBellmanActionObj M t x h) :=
            (continuous_pureBellmanActionObj hP hM t).comp
              ((continuous_const (y := (x, h))).prodMk continuous_id)
          exact csInf_le (isCompact_univ.image hcont).bddBelow ⟨π t (x, h), mem_univ _, rfl⟩
        exact le_antisymm hle hge
  have h23 : (∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
        P.randValueFun M k p = P.pureValueFun M k p) → P.HasPureBellmanSaddlePoint M := by
    intro heq t x h
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
      compactSpace_probabilityMeasure (P.DistElem t)
    have : Nonempty (ProbabilityMeasure (P.DistElem t)) :=
      ⟨⟨Measure.dirac (hP.nonempty_distElem t).some, Measure.dirac.isProbabilityMeasure⟩⟩
    obtain ⟨uStar, huStar_min, huStar_val⟩ := exists_mem_pureBellmanArgmin hP hM t x h
    have hinf_cont : Continuous (fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        sInf ((fun u : P.CtrlElem t ↦ P.pureStageExp M t x h u Pt) '' Set.univ)) := by
      have hin : Continuous (fun q : (P.CtrlElem t × ProbabilityMeasure (P.DistElem t)) ×
          P.DistElem t ↦ (x, q.1.1.1, q.2.1)) :=
        continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst.fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      have hg := ((hP.continuous_stageCost t).comp hin).add
        ((continuous_pureValueFun hP hM t.succ).comp (((hP.continuous_transition t).comp hin).prodMk
          ((P.continuous_appendHistory t).comp
            ((continuous_const (y := h)).prodMk continuous_snd))))
      have hint_cont : Continuous (fun p : P.CtrlElem t × ProbabilityMeasure (P.DistElem t) ↦
          P.pureStageExp M t x h p.1 p.2) :=
        (continuous_integral_parametric hg).comp (continuous_snd.prodMk continuous_id)
      exact continuous_sInf_univ_of_continuous hint_cont
    obtain ⟨PStar, hPStar, hPStar_max⟩ :=
      ((hM.apply t).isCompact_apply h).exists_isMaxOn ((hM.apply t).1 h) hinf_cont.continuousOn
    have hminimax : GameTheory.minimaxValue Set.univ (M t h) (P.pureStageExp M t x h) =
        P.pureValueFun M t.castSucc (x, h) := by
      rw [GameTheory.minimaxValue_def, pureValueFun_castSucc]; rfl
    have hmaximin : GameTheory.maximinValue Set.univ (M t h) (P.pureStageExp M t x h) =
        P.dualValueFun M t.castSucc (x, h) := by
      rw [GameTheory.maximinValue_def, dualValueFun_eq_pureInnerInf P hP hM t x h]
      congr 1; ext y; simp only [mem_image]
      refine exists_congr fun Pt ↦ and_congr_right fun _ ↦ ?_
      dsimp only [pureStageExp]
      simp only [heq t.succ, hdual t.succ]
    refine ⟨uStar, PStar, hPStar, ((isSaddlePointOn_iff_opt_and_minimax_eq_maximin
      (fun u _ ↦ bddAbove_pureStageExp hP hM t x h u)
      (fun Pt _ ↦ bddBelow_pureStageExp hP hM t x h Pt)).mpr
      ⟨mem_univ _, hPStar, huStar_min, hPStar_max, ?_⟩).2.2⟩
    rw [hminimax, hmaximin, hdual, heq]
  have h32 : P.HasPureBellmanSaddlePoint M →
      (∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
        P.randValueFun M k p = P.pureValueFun M k p) := by
    intro hsad k
    induction k using Fin.reverseInduction with
    | last => intro p; simp only [randValueFun_last, pureValueFun_last]
    | cast t ih =>
        rintro ⟨x, h⟩
        obtain ⟨uStar, PStar, hPStar, hsaddle⟩ := hsad t x h
        have hval :=
          (minimaxValue_eq_maximinValue_of_isSaddlePointOn (mem_univ uStar) hPStar hsaddle
            (fun u _ ↦ bddAbove_pureStageExp hP hM t x h u)
            (fun Pt _ ↦ bddBelow_pureStageExp hP hM t x h Pt)).1
        have hminimax : GameTheory.minimaxValue Set.univ (M t h) (P.pureStageExp M t x h) =
            P.pureValueFun M t.castSucc (x, h) := by
          rw [GameTheory.minimaxValue_def, pureValueFun_castSucc]; rfl
        have hmaximin : GameTheory.maximinValue Set.univ (M t h) (P.pureStageExp M t x h) =
            P.dualValueFun M t.castSucc (x, h) := by
          rw [GameTheory.maximinValue_def, dualValueFun_eq_pureInnerInf P hP hM t x h]
          congr 1; ext y; simp only [mem_image]
          refine exists_congr fun Pt ↦ and_congr_right fun _ ↦ ?_
          dsimp only [pureStageExp]
          simp only [ih, hdual t.succ]
        rw [← hdual, ← hmaximin, ← hval, hminimax]
  have h21 : (∀ (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k),
        P.randValueFun M k p = P.pureValueFun M k p) →
      (∃ π : P.PurePolicy, P.IsRandBellmanOptimalPolicy M π.toRandomizedPolicy) := by
    intro heq
    obtain ⟨π, hπ⟩ := exists_optimal_purePolicy hP hM
    refine ⟨π, fun t x h ν _ ↦ ?_⟩
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
      compactSpace_probabilityMeasure (P.CtrlElem t)
    have hrand_cont : Continuous (P.randBellmanObj M t x h) :=
      (continuous_randBellmanObj hP hM t).comp
        ((continuous_const (y := (x, h))).prodMk continuous_id)
    rw [PurePolicy.toRandomizedPolicy_apply,
      ← pureBellmanActionObj_eq_randBellmanObj_dirac hP hM t (heq t.succ) x h (π t (x, h)),
      IsPureBellmanOptimalPolicy.bellmanObj_eq_pureValueFun hP hM hπ t x h,
      ← heq t.castSucc, randValueFun_castSucc]
    exact csInf_le (isCompact_univ.image hrand_cont).bddBelow ⟨ν, mem_univ _, rfl⟩
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

/-- **Convexity sufficiency for non-randomized optimal policies**: under
`IsCompactContinuousProblem`, `IsConvexAffineProblem`, `IsContinuousAmbiguity`, and
`IsConvexValuedAmbiguity`:
1. Each pure value function $x_k \mapsto \mathcal{V}_k(x_k, \xi_{[k-1]})$ is convex and equals
   $V_k(x_k, \xi_{[k-1]})$;
2. Every stagewise pure min-max problem admits a saddle point;
3. There exists a Borel-measurable pure policy $\pi \in \Pi$ that is optimal for both the pure and
   randomized dynamic programming equations. -/
theorem convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    (hconv : P.IsConvexAffineProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (hM_conv : P.IsConvexValuedAmbiguity M) :
    (∀ (k : Fin (T + 1)) (h : P.DistHistory k),
      ConvexOn ℝ Set.univ (fun x ↦ P.pureValueFun M k (x, h)) ∧
      ∀ x, P.randValueFun M k (x, h) = P.pureValueFun M k (x, h)) ∧
    P.HasPureBellmanSaddlePoint M ∧
    (∃ π : P.PurePolicy,
      P.IsPureBellmanOptimalPolicy M π ∧ P.IsRandBellmanOptimalPolicy M π.toRandomizedPolicy) := by
  have hpure_conv : ∀ (k : Fin (T + 1)) (h : P.DistHistory k),
      ConvexOn ℝ Set.univ (fun x ↦ P.pureValueFun M k (x, h)) := by
    intro k
    induction k using Fin.reverseInduction with
    | last =>
        intro h
        have heq : (fun x ↦ P.pureValueFun M (Fin.last T) (x, h)) = P.terminalCost :=
          funext fun x ↦ pureValueFun_last P M (x, h)
        rw [heq]; exact hconv.2.2.1
    | cast t ih =>
        intro h
        have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
        let S : Set (P.StateSpace t.castSucc × P.CtrlSpace t) := Set.univ ×ˢ P.ctrlSet t
        have hS_conv : Convex ℝ S := convex_univ.prod (hconv.1 t)
        let ψ (Pt : ProbabilityMeasure (P.DistElem t))
            (q : P.StateSpace t.castSucc × P.CtrlSpace t) : ℝ :=
          ∫ ξ : P.DistElem t,
            (P.stageCost t q.1 q.2 ξ.1 +
              P.pureValueFun M t.succ (P.transition t q.1 q.2 ξ.1, P.appendHistory h ξ))
            ∂(Pt : Measure (P.DistElem t))
        have hψ_conv (Pt : ProbabilityMeasure (P.DistElem t)) : ConvexOn ℝ S (ψ Pt) := by
          refine ⟨hS_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
          have hint (q : P.StateSpace t.castSucc × P.CtrlSpace t) :
              Integrable (fun ξ : P.DistElem t ↦ P.stageCost t q.1 q.2 ξ.1 +
                P.pureValueFun M t.succ (P.transition t q.1 q.2 ξ.1, P.appendHistory h ξ))
                (Pt : Measure (P.DistElem t)) := by
            have hin : Continuous (fun ξ : P.DistElem t ↦ (q.1, q.2, ξ.1)) :=
              continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
            have hc := ((hP.continuous_stageCost t).comp hin).add
              ((continuous_pureValueFun hP hM t.succ).comp
                (((hP.continuous_transition t).comp hin).prodMk
                  ((P.continuous_appendHistory t).comp
                    ((continuous_const (y := h)).prodMk continuous_id))))
            exact (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩).integrable _
          have hpw (ξ : P.DistElem t) :
              P.stageCost t (a • q₁ + b • q₂).1 (a • q₁ + b • q₂).2 ξ.1 +
                P.pureValueFun M t.succ (P.transition t (a • q₁ + b • q₂).1
                  (a • q₁ + b • q₂).2 ξ.1, P.appendHistory h ξ) ≤
              a * (P.stageCost t q₁.1 q₁.2 ξ.1 +
                P.pureValueFun M t.succ (P.transition t q₁.1 q₁.2 ξ.1, P.appendHistory h ξ)) +
              b * (P.stageCost t q₂.1 q₂.2 ξ.1 +
                P.pureValueFun M t.succ (P.transition t q₂.1 q₂.2 ξ.1, P.appendHistory h ξ)) := by
            obtain ⟨A, B, b₀, haff⟩ := hconv.2.2.2 t ξ
            have hcost := (hconv.2.1 t ξ).2 hq₁ hq₂ ha hb hab
            have htrans : P.transition t (a • q₁ + b • q₂).1 (a • q₁ + b • q₂).2 ξ.1 =
                a • P.transition t q₁.1 q₁.2 ξ.1 + b • P.transition t q₂.1 q₂.2 ξ.1 := by
              rw [haff, haff, haff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Prod.smul_fst, Prod.smul_snd, map_add, map_smul, map_smul, map_add, map_smul,
                map_smul]
              have hb0 : b₀ = a • b₀ + b • b₀ := by rw [← add_smul, hab, one_smul]
              conv_lhs => rw [hb0]
              rw [smul_add, smul_add, smul_add, smul_add]
              abel
            have hv := (ih (P.appendHistory h ξ)).2
              (mem_univ (P.transition t q₁.1 q₁.2 ξ.1))
              (mem_univ (P.transition t q₂.1 q₂.2 ξ.1)) ha hb hab
            rw [← htrans] at hv
            simp only [smul_eq_mul] at hcost hv
            linarith
          have hint_rhs : Integrable (fun ξ : P.DistElem t ↦
              a * (P.stageCost t q₁.1 q₁.2 ξ.1 +
                P.pureValueFun M t.succ (P.transition t q₁.1 q₁.2 ξ.1, P.appendHistory h ξ)) +
              b * (P.stageCost t q₂.1 q₂.2 ξ.1 +
                P.pureValueFun M t.succ (P.transition t q₂.1 q₂.2 ξ.1, P.appendHistory h ξ)))
              (Pt : Measure (P.DistElem t)) :=
            ((hint q₁).const_mul a).add ((hint q₂).const_mul b)
          calc ψ Pt (a • q₁ + b • q₂)
              ≤ ∫ ξ : P.DistElem t,
                  (a * (P.stageCost t q₁.1 q₁.2 ξ.1 +
                    P.pureValueFun M t.succ (P.transition t q₁.1 q₁.2 ξ.1, P.appendHistory h ξ)) +
                  b * (P.stageCost t q₂.1 q₂.2 ξ.1 +
                    P.pureValueFun M t.succ (P.transition t q₂.1 q₂.2 ξ.1, P.appendHistory h ξ)))
                  ∂(Pt : Measure (P.DistElem t)) :=
                integral_mono (hint (a • q₁ + b • q₂)) hint_rhs hpw
            _ = a • ψ Pt q₁ + b • ψ Pt q₂ := by
                rw [integral_add ((hint q₁).const_mul a) ((hint q₂).const_mul b),
                  integral_const_mul, integral_const_mul]
                rfl
        let Φ (q : P.StateSpace t.castSucc × P.CtrlSpace t) : ℝ :=
          sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦ ψ Pt q) '' M t h)
        have hbdd_Φ (q : P.StateSpace t.castSucc × P.CtrlSpace t) :
            BddAbove ((fun Pt ↦ ψ Pt q) '' M t h) := by
          have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
            compactSpace_probabilityMeasure (P.DistElem t)
          have hin : Continuous (fun r : Unit × P.DistElem t ↦ (q.1, q.2, r.2.1)) :=
            continuous_const.prodMk
              (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
          have hc := ((hP.continuous_stageCost t).comp hin).add
            ((continuous_pureValueFun hP hM t.succ).comp
              (((hP.continuous_transition t).comp hin).prodMk
                ((P.continuous_appendHistory t).comp
                  ((continuous_const (y := h)).prodMk continuous_snd))))
          exact ((hM.apply t).isCompact_apply h |>.image
            ((continuous_integral_parametric hc).comp
              (continuous_id.prodMk (continuous_const (y := ()))))).bddAbove
        have hΦ_conv : ConvexOn ℝ S Φ := by
          refine ⟨hS_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
          refine csSup_le (((hM.apply t).nonempty h).image _) ?_
          rintro _ ⟨Pt, hPt, rfl⟩
          have h1 : ψ Pt q₁ ≤ Φ q₁ := le_csSup (hbdd_Φ q₁) ⟨Pt, hPt, rfl⟩
          have h2 : ψ Pt q₂ ≤ Φ q₂ := le_csSup (hbdd_Φ q₂) ⟨Pt, hPt, rfl⟩
          calc ψ Pt (a • q₁ + b • q₂)
              ≤ a • ψ Pt q₁ + b • ψ Pt q₂ := (hψ_conv Pt).2 hq₁ hq₂ ha hb hab
            _ ≤ a • Φ q₁ + b • Φ q₂ := by
                simp only [smul_eq_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
        obtain ⟨u₁, _, hu₁_val⟩ := exists_mem_pureBellmanArgmin hP hM t x₁ h
        obtain ⟨u₂, _, hu₂_val⟩ := exists_mem_pureBellmanArgmin hP hM t x₂ h
        let uComb : P.CtrlElem t := ⟨a • u₁.1 + b • u₂.1, hconv.1 t u₁.2 u₂.2 ha hb hab⟩
        have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
        have hcont_bell : Continuous (P.pureBellmanActionObj M t (a • x₁ + b • x₂) h) :=
          (continuous_pureBellmanActionObj hP hM t).comp
            ((continuous_const (y := (a • x₁ + b • x₂, h))).prodMk continuous_id)
        have hle_uComb : P.pureValueFun M t.castSucc (a • x₁ + b • x₂, h) ≤
            Φ (a • x₁ + b • x₂, uComb.1) := by
          rw [pureValueFun_castSucc]
          exact csInf_le (isCompact_univ.image hcont_bell).bddBelow ⟨uComb, mem_univ _, rfl⟩
        have hq_comb : (a • x₁ + b • x₂, uComb.1) = a • (x₁, u₁.1) + b • (x₂, u₂.1) := rfl
        have h1_eq : Φ (x₁, u₁.1) = P.pureValueFun M t.castSucc (x₁, h) := hu₁_val
        have h2_eq : Φ (x₂, u₂.1) = P.pureValueFun M t.castSucc (x₂, h) := hu₂_val
        calc P.pureValueFun M t.castSucc (a • x₁ + b • x₂, h)
            ≤ Φ (a • x₁ + b • x₂, uComb.1) := hle_uComb
          _ = Φ (a • (x₁, u₁.1) + b • (x₂, u₂.1)) := by rw [hq_comb]
          _ ≤ a • Φ (x₁, u₁.1) + b • Φ (x₂, u₂.1) :=
              hΦ_conv.2 ⟨mem_univ _, u₁.2⟩ ⟨mem_univ _, u₂.2⟩ ha hb hab
          _ = a • P.pureValueFun M t.castSucc (x₁, h) +
                b • P.pureValueFun M t.castSucc (x₂, h) := by rw [h1_eq, h2_eq]
  have hsad : P.HasPureBellmanSaddlePoint M := by
    intro t x h
    obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probDistElem hP t
    let φ : P.CtrlSpace t × P.DistElem t → ℝ := fun q ↦
      P.stageCost t x q.1 q.2.1 +
        P.pureValueFun M t.succ (P.transition t x q.1 q.2.1, P.appendHistory h q.2)
    have hin : Continuous (fun q : P.CtrlSpace t × P.DistElem t ↦ (x, q.1, q.2.1)) :=
      continuous_const.prodMk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hφ_cont : ContinuousOn φ (P.ctrlSet t ×ˢ Set.univ) :=
      (((hP.continuous_stageCost t).comp hin).add ((continuous_pureValueFun hP hM t.succ).comp
        (((hP.continuous_transition t).comp hin).prodMk
          ((P.continuous_appendHistory t).comp
            (continuous_const.prodMk continuous_snd))))).continuousOn
    have hφ_conv (ξ : P.DistElem t) : ConvexOn ℝ (P.ctrlSet t) (fun u ↦ φ (u, ξ)) := by
      refine ⟨hconv.1 t, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
      obtain ⟨A, B, b₀, haff⟩ := hconv.2.2.2 t ξ
      have hcost := (hconv.2.1 t ξ).2 (⟨mem_univ x, hu₁⟩ : (x, u₁) ∈ Set.univ ×ˢ P.ctrlSet t)
        (⟨mem_univ x, hu₂⟩ : (x, u₂) ∈ Set.univ ×ˢ P.ctrlSet t) ha hb hab
      have hx_lin : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      have htrans : P.transition t x (a • u₁ + b • u₂) ξ.1 =
          a • P.transition t x u₁ ξ.1 + b • P.transition t x u₂ ξ.1 := by
        rw [haff, haff, haff, map_add, map_smul, map_smul]
        have hb0 : b₀ = a • b₀ + b • b₀ := by rw [← add_smul, hab, one_smul]
        have hAx : A x = a • A x + b • A x := by rw [← add_smul, hab, one_smul]
        calc A x + (a • B u₁ + b • B u₂) + b₀
            = (a • A x + b • A x) + (a • B u₁ + b • B u₂) + (a • b₀ + b • b₀) := by
              conv_lhs => rw [hAx, hb0]
          _ = a • (A x + B u₁ + b₀) + b • (A x + B u₂ + b₀) := by simp only [smul_add]; abel
      have hv := (hpure_conv t.succ (P.appendHistory h ξ)).2
        (mem_univ (P.transition t x u₁ ξ.1))
        (mem_univ (P.transition t x u₂ ξ.1)) ha hb hab
      rw [← htrans] at hv
      have hcost' : P.stageCost t x (a • u₁ + b • u₂) ξ.1 ≤
          a * P.stageCost t x u₁ ξ.1 + b * P.stageCost t x u₂ ξ.1 := by
        have hq : a • (x, u₁) + b • (x, u₂) = (x, a • u₁ + b • u₂) :=
          Prod.ext hx_lin rfl
        change (fun q : P.StateSpace t.castSucc × P.CtrlSpace t ↦ P.stageCost t q.1 q.2 ξ.1)
          (x, a • u₁ + b • u₂) ≤ _
        rw [← hq]; simpa only [smul_eq_mul] using hcost
      simp only [φ, smul_eq_mul] at hv ⊢
      linarith
    obtain ⟨_, u₀, hu₀, PStar, hPStar, hsaddle⟩ := exists_saddlePoint_convex_pure_measure
      (hP.nonempty_ctrlSet t) (hP.isCompact_ctrlSet t) (hconv.1 t)
      ((hM.apply t).nonempty h) ((hM.apply t).isClosed_apply h) (hM_conv t h) hφ_cont hφ_conv
    exact ⟨⟨u₀, hu₀⟩, PStar, hPStar,
      fun u _ Pt hPt ↦ hsaddle u.1 u.2 Pt hPt⟩
  have hiff := exists_nonrandomized_optimal_policy_iff_saddlePoint hP hM hM_conv
  have hval_eq := hiff.2.mpr hsad
  obtain ⟨π, hπ_pure⟩ := exists_optimal_purePolicy hP hM
  have hπ_rand : P.IsRandBellmanOptimalPolicy M π.toRandomizedPolicy := by
    intro t x h ν _
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
      compactSpace_probabilityMeasure (P.CtrlElem t)
    have hrand_cont : Continuous (P.randBellmanObj M t x h) :=
      (continuous_randBellmanObj hP hM t).comp
        ((continuous_const (y := (x, h))).prodMk continuous_id)
    rw [PurePolicy.toRandomizedPolicy_apply,
      ← pureBellmanActionObj_eq_randBellmanObj_dirac hP hM t (hval_eq t.succ) x h (π t (x, h)),
      IsPureBellmanOptimalPolicy.bellmanObj_eq_pureValueFun hP hM hπ_pure t x h,
      ← hval_eq t.castSucc, randValueFun_castSucc]
    exact csInf_le (isCompact_univ.image hrand_cont).bddBelow ⟨ν, mem_univ _, rfl⟩
  exact ⟨fun k h ↦ ⟨hpure_conv k h, fun x ↦ hval_eq k (x, h)⟩, hsad, ⟨π, hπ_pure, hπ_rand⟩⟩

private noncomputable def realToEucl1 : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph

@[simp] private lemma realToEucl1_apply_zero (r : ℝ) : realToEucl1 r 0 = r := rfl

private lemma continuous_eucl1_zero : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
  (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous

private lemma convex_image_realToEucl1 {s : Set ℝ} (hs : Convex ℝ s) :
    Convex ℝ (realToEucl1 '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a * x + b * y, hs hx hy ha hb hab, ?_⟩
  ext i; fin_cases i; simp [realToEucl1, smul_eq_mul]

private lemma convex_univ_probabilityMeasure (X : Type*) [MeasurableSpace X] :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' Set.univ) := by
  rintro _ ⟨P₁, -, rfl⟩ _ ⟨P₂, -, rfl⟩ a b _ _ hab
  have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  exact ⟨ProbabilityMeasure.convexComb hab' P₁ P₂, mem_univ _,
    by rw [ProbabilityMeasure.toMeasure_convexComb, ENNReal.smul_def, ENNReal.smul_def]⟩

private noncomputable def cor1CounterexampleProblem : StochasticControlProblem 1 where
  stateDim _ := 1
  ctrlDim _ := 1
  distDim _ := 1
  ctrlSet _ := realToEucl1 '' Set.Icc (-1 : ℝ) 1
  distSet _ := realToEucl1 '' Set.Icc (-1 : ℝ) 1
  stageCost _ _ _ _ := 0
  terminalCost x := -(x 0) ^ 2
  transition _ x u ξ := x + u - ξ

private def cor1CounterexampleAmbiguity : cor1CounterexampleProblem.AmbiguityMultifunction :=
  fun _ _ ↦ Set.univ

private lemma isCompactContinuous_cor1Counterexample :
    cor1CounterexampleProblem.IsCompactContinuousProblem := by
  refine ⟨fun _ ↦ ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩,
    fun _ ↦ isCompact_Icc.image realToEucl1.continuous,
    fun _ ↦ ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩,
    fun _ ↦ isCompact_Icc.image realToEucl1.continuous,
    fun _ ↦ continuous_const, (continuous_eucl1_zero.pow 2).neg,
    fun _ ↦ (continuous_fst.add continuous_snd.fst).sub continuous_snd.snd⟩

private lemma isContinuousAmbiguity_cor1Counterexample :
    cor1CounterexampleProblem.IsContinuousAmbiguity cor1CounterexampleAmbiguity := fun t ↦ by
  have : Nonempty (ProbabilityMeasure (cor1CounterexampleProblem.DistElem t)) :=
    ⟨⟨Measure.dirac (isCompactContinuous_cor1Counterexample.nonempty_distElem t).some,
      Measure.dirac.isProbabilityMeasure⟩⟩
  exact isContinuousMultifunction_const univ_nonempty isClosed_univ

private noncomputable def cexZero : cor1CounterexampleProblem.StateSpace 0 := realToEucl1 0

private lemma cexZero_apply_zero : cexZero (0 : Fin 1) = 0 := rfl

private lemma cor1Counterexample_transition_zero (x : cor1CounterexampleProblem.StateSpace 0)
    (u : cor1CounterexampleProblem.CtrlElem 0) (ξ : cor1CounterexampleProblem.DistElem 0) :
    (cor1CounterexampleProblem.transition 0 x u.1 ξ.1) (0 : Fin 1) =
      x (0 : Fin 1) + u.1 (0 : Fin 1) - ξ.1 (0 : Fin 1) := rfl

private lemma cor1Counterexample_pureValue_zero_eq (x : cor1CounterexampleProblem.StateSpace 0)
    (h : cor1CounterexampleProblem.DistHistory (0 : Fin 1).castSucc) :
    cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity (0 : Fin 1).castSucc (x, h) =
      sInf ((fun u : cor1CounterexampleProblem.CtrlElem 0 ↦
        cor1CounterexampleProblem.pureBellmanActionObj cor1CounterexampleAmbiguity 0 x h u) ''
        Set.univ) :=
  pureValueFun_castSucc cor1CounterexampleProblem cor1CounterexampleAmbiguity 0 x h

private lemma cor1Counterexample_randValue_zero_eq (x : cor1CounterexampleProblem.StateSpace 0)
    (h : cor1CounterexampleProblem.DistHistory (0 : Fin 1).castSucc) :
    cor1CounterexampleProblem.randValueFun cor1CounterexampleAmbiguity (0 : Fin 1).castSucc (x, h) =
      sInf ((fun μt : ProbabilityMeasure (cor1CounterexampleProblem.CtrlElem 0) ↦
        cor1CounterexampleProblem.randBellmanObj cor1CounterexampleAmbiguity 0 x h μt) ''
        Set.univ) :=
  randValueFun_castSucc cor1CounterexampleProblem cor1CounterexampleAmbiguity 0 x h

private lemma cor1Counterexample_pureValue_zero :
    cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity 0
      (0, cor1CounterexampleProblem.emptyHistory) = 0 := by
  have hP := isCompactContinuous_cor1Counterexample
  have hM := isContinuousAmbiguity_cor1Counterexample
  change cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity (0 : Fin 1).castSucc
    (cexZero, cor1CounterexampleProblem.emptyHistory) = 0
  rw [cor1Counterexample_pureValue_zero_eq]
  have hact (u : cor1CounterexampleProblem.CtrlElem 0) :
      cor1CounterexampleProblem.pureBellmanActionObj cor1CounterexampleAmbiguity 0 cexZero
        cor1CounterexampleProblem.emptyHistory u = 0 := by
    have : CompactSpace (cor1CounterexampleProblem.DistElem 0) := hP.compactSpace_distElem 0
    rcases u.2 with ⟨a, ha, ha_eq⟩
    let ξu : cor1CounterexampleProblem.DistElem 0 := ⟨realToEucl1 a, a, ha, rfl⟩
    let Pu : ProbabilityMeasure (cor1CounterexampleProblem.DistElem 0) :=
      ⟨Measure.dirac ξu, Measure.dirac.isProbabilityMeasure⟩
    have hexp_u : cor1CounterexampleProblem.pureStageExp cor1CounterexampleAmbiguity 0 cexZero
        cor1CounterexampleProblem.emptyHistory u Pu = 0 := by
      have hin : Continuous (fun ξ : cor1CounterexampleProblem.DistElem 0 ↦
          (cexZero, u.1, ξ.1)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
      have hc : Continuous (fun ξ : cor1CounterexampleProblem.DistElem 0 ↦
          cor1CounterexampleProblem.stageCost 0 cexZero u.1 ξ.1 +
            cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity (0 : Fin 1).succ
              (cor1CounterexampleProblem.transition 0 cexZero u.1 ξ.1,
                cor1CounterexampleProblem.appendHistory
                  cor1CounterexampleProblem.emptyHistory ξ)) :=
        ((hP.continuous_stageCost 0).comp hin).add
          ((continuous_pureValueFun hP hM (0 : Fin 1).succ).comp
            (((hP.continuous_transition 0).comp hin).prodMk
              ((cor1CounterexampleProblem.continuous_appendHistory 0).comp
                (continuous_const.prodMk continuous_id))))
      change ∫ ξ : cor1CounterexampleProblem.DistElem 0,
        (cor1CounterexampleProblem.stageCost 0 cexZero u.1 ξ.1 +
          cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity (0 : Fin 1).succ
            (cor1CounterexampleProblem.transition 0 cexZero u.1 ξ.1,
              cor1CounterexampleProblem.appendHistory
                cor1CounterexampleProblem.emptyHistory ξ))
        ∂Measure.dirac ξu = 0
      rw [integral_dirac' _ ξu hc.stronglyMeasurable]
      have hterm : cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity
          (0 : Fin 1).succ
          (cor1CounterexampleProblem.transition 0 cexZero u.1 ξu.1,
            cor1CounterexampleProblem.appendHistory cor1CounterexampleProblem.emptyHistory ξu) =
          -((cor1CounterexampleProblem.transition 0 cexZero u.1 ξu.1) (0 : Fin 1)) ^ 2 :=
        pureValueFun_last _ _ _
      change (0 : ℝ) + cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity
        (0 : Fin 1).succ _ = 0
      rw [hterm, cor1Counterexample_transition_zero, cexZero_apply_zero, ← ha_eq]
      simp [ξu]
    refine le_antisymm (csSup_le ⟨0, Pu, mem_univ _, hexp_u⟩ ?_)
      (le_csSup (bddAbove_pureStageExp hP hM 0 cexZero cor1CounterexampleProblem.emptyHistory u)
        ⟨Pu, mem_univ _, hexp_u⟩)
    rintro _ ⟨Pt, -, rfl⟩
    refine integral_nonpos_of_ae (ae_of_all _ fun ξ ↦ ?_)
    have hterm : cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity
        (0 : Fin 1).succ
        (cor1CounterexampleProblem.transition 0 cexZero u.1 ξ.1,
          cor1CounterexampleProblem.appendHistory cor1CounterexampleProblem.emptyHistory ξ) =
        -((cor1CounterexampleProblem.transition 0 cexZero u.1 ξ.1) (0 : Fin 1)) ^ 2 :=
      pureValueFun_last _ _ _
    change (0 : ℝ) + cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity
      (0 : Fin 1).succ _ ≤ 0
    rw [hterm, zero_add]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hfun : (fun u : cor1CounterexampleProblem.CtrlElem 0 ↦
      cor1CounterexampleProblem.pureBellmanActionObj cor1CounterexampleAmbiguity 0 cexZero
        cor1CounterexampleProblem.emptyHistory u) = fun _ ↦ (0 : ℝ) := funext hact
  have : Nonempty (cor1CounterexampleProblem.CtrlElem 0) := hP.nonempty_ctrlElem 0
  rw [hfun, Set.Nonempty.image_const univ_nonempty, csInf_singleton]

private noncomputable def cexState (s : ℝ) :
    cor1CounterexampleProblem.StateSpace (0 : Fin 1).castSucc := realToEucl1 s

private lemma cexState_apply_zero (s : ℝ) : cexState s (0 : Fin 1) = s := rfl

private lemma cor1Counterexample_pureValue_two_le (s : ℝ) (hs : s = 2 ∨ s = -2) :
    cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity 0
      (realToEucl1 s, cor1CounterexampleProblem.emptyHistory) ≤ -4 := by
  have hP := isCompactContinuous_cor1Counterexample
  have hM := isContinuousAmbiguity_cor1Counterexample
  change cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity (0 : Fin 1).castSucc
    (cexState s, cor1CounterexampleProblem.emptyHistory) ≤ -4
  have : CompactSpace (cor1CounterexampleProblem.CtrlElem 0) := hP.compactSpace_ctrlElem 0
  have : CompactSpace (cor1CounterexampleProblem.DistElem 0) := hP.compactSpace_distElem 0
  obtain ⟨uStar, huStar_min, huStar_val⟩ :=
    exists_mem_pureBellmanArgmin hP hM 0 (cexState s) cor1CounterexampleProblem.emptyHistory
  let a₀ : ℝ := if s = 2 then 1 else -1
  have ha₀ : a₀ ∈ Set.Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num [a₀]
  let u₀ : cor1CounterexampleProblem.CtrlElem 0 := ⟨realToEucl1 a₀, a₀, ha₀, rfl⟩
  refine (huStar_val.symm.trans_le (huStar_min (mem_univ u₀))).trans ?_
  let ξ₀ : cor1CounterexampleProblem.DistElem 0 :=
    ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have : Nonempty (ProbabilityMeasure (cor1CounterexampleProblem.DistElem 0)) :=
    ⟨⟨Measure.dirac ξ₀, Measure.dirac.isProbabilityMeasure⟩⟩
  refine csSup_le (univ_nonempty.image _) ?_
  rintro _ ⟨Pt, -, rfl⟩
  have hint_le : cor1CounterexampleProblem.pureStageExp cor1CounterexampleAmbiguity 0
      (cexState s) cor1CounterexampleProblem.emptyHistory u₀ Pt ≤
      ∫ _ : cor1CounterexampleProblem.DistElem 0, (-4 : ℝ)
        ∂(Pt : Measure (cor1CounterexampleProblem.DistElem 0)) := by
    have hin : Continuous (fun ξ : cor1CounterexampleProblem.DistElem 0 ↦
        (cexState s, u₀.1, ξ.1)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
    have hc : Continuous (fun ξ : cor1CounterexampleProblem.DistElem 0 ↦
        cor1CounterexampleProblem.stageCost 0 (cexState s) u₀.1 ξ.1 +
          cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity (0 : Fin 1).succ
            (cor1CounterexampleProblem.transition 0 (cexState s) u₀.1 ξ.1,
              cor1CounterexampleProblem.appendHistory
                cor1CounterexampleProblem.emptyHistory ξ)) :=
      ((hP.continuous_stageCost 0).comp hin).add
        ((continuous_pureValueFun hP hM (0 : Fin 1).succ).comp
          (((hP.continuous_transition 0).comp hin).prodMk
            ((cor1CounterexampleProblem.continuous_appendHistory 0).comp
              (continuous_const.prodMk continuous_id))))
    refine integral_mono ((BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩).integrable _)
      (integrable_const (-4)) fun ξ ↦ ?_
    have hterm : cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity (0 : Fin 1).succ
        (cor1CounterexampleProblem.transition 0 (cexState s) u₀.1 ξ.1,
          cor1CounterexampleProblem.appendHistory cor1CounterexampleProblem.emptyHistory ξ) =
        -((cor1CounterexampleProblem.transition 0 (cexState s) u₀.1 ξ.1) (0 : Fin 1)) ^ 2 :=
      pureValueFun_last _ _ _
    change (0 : ℝ) + cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity
      (0 : Fin 1).succ _ ≤ -4
    rw [hterm, zero_add, cor1Counterexample_transition_zero, cexState_apply_zero]
    rcases ξ.2 with ⟨d, hd, hd_eq⟩
    rcases hs with rfl | rfl
    · have hval : 2 + u₀.1 (0 : Fin 1) - ξ.1 (0 : Fin 1) = 3 - d := by
        simp [a₀, u₀, ← hd_eq]; ring
      rw [hval]; nlinarith [hd.1, hd.2]
    · have hval : -2 + u₀.1 (0 : Fin 1) - ξ.1 (0 : Fin 1) = -3 - d := by
        simp only [u₀, ← hd_eq, realToEucl1_apply_zero]
        norm_num [a₀]
      rw [hval]; nlinarith [hd.1, hd.2]
  simpa [probReal_univ] using hint_le

private lemma cor1Counterexample_randValue_lt_zero :
    cor1CounterexampleProblem.randValueFun cor1CounterexampleAmbiguity 0
      (0, cor1CounterexampleProblem.emptyHistory) < 0 := by
  have hP := isCompactContinuous_cor1Counterexample
  have hM := isContinuousAmbiguity_cor1Counterexample
  change cor1CounterexampleProblem.randValueFun cor1CounterexampleAmbiguity (0 : Fin 1).castSucc
    (cexZero, cor1CounterexampleProblem.emptyHistory) < 0
  rw [cor1Counterexample_randValue_zero_eq]
  have : CompactSpace (cor1CounterexampleProblem.CtrlElem 0) := hP.compactSpace_ctrlElem 0
  have : CompactSpace (cor1CounterexampleProblem.DistElem 0) := hP.compactSpace_distElem 0
  have : CompactSpace (ProbabilityMeasure (cor1CounterexampleProblem.CtrlElem 0)) :=
    compactSpace_probabilityMeasure (cor1CounterexampleProblem.CtrlElem 0)
  have hrand_cont : Continuous (cor1CounterexampleProblem.randBellmanObj
      cor1CounterexampleAmbiguity 0 cexZero cor1CounterexampleProblem.emptyHistory) :=
    (continuous_randBellmanObj hP hM 0).comp
      ((continuous_const (y := (cexZero, cor1CounterexampleProblem.emptyHistory))).prodMk
        continuous_id)
  let uNeg : cor1CounterexampleProblem.CtrlElem 0 :=
    ⟨realToEucl1 (-1), -1, ⟨le_rfl, by norm_num⟩, rfl⟩
  let uPos : cor1CounterexampleProblem.CtrlElem 0 :=
    ⟨realToEucl1 1, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
  let δNeg : ProbabilityMeasure (cor1CounterexampleProblem.CtrlElem 0) :=
    ⟨Measure.dirac uNeg, Measure.dirac.isProbabilityMeasure⟩
  let δPos : ProbabilityMeasure (cor1CounterexampleProblem.CtrlElem 0) :=
    ⟨Measure.dirac uPos, Measure.dirac.isProbabilityMeasure⟩
  let μ₀ : ProbabilityMeasure (cor1CounterexampleProblem.CtrlElem 0) :=
    ProbabilityMeasure.convexComb (ENNReal.add_halves 1) δNeg δPos
  have hμ0_le : cor1CounterexampleProblem.randBellmanObj cor1CounterexampleAmbiguity 0 cexZero
      cor1CounterexampleProblem.emptyHistory μ₀ ≤ -1 := by
    let ξ₀ : cor1CounterexampleProblem.DistElem 0 :=
      ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have : Nonempty (ProbabilityMeasure (cor1CounterexampleProblem.DistElem 0)) :=
      ⟨⟨Measure.dirac ξ₀, Measure.dirac.isProbabilityMeasure⟩⟩
    refine csSup_le (univ_nonempty.image _) ?_
    rintro _ ⟨Pt, -, rfl⟩
    dsimp only
    let g : cor1CounterexampleProblem.CtrlElem 0 × cor1CounterexampleProblem.DistElem 0 → ℝ :=
      fun q ↦ -((cor1CounterexampleProblem.transition 0 cexZero q.1.1 q.2.1) (0 : Fin 1)) ^ 2
    have hg_cont : Continuous g := by
      have hin : Continuous (fun q : cor1CounterexampleProblem.CtrlElem 0 ×
          cor1CounterexampleProblem.DistElem 0 ↦ (cexZero, q.1.1, q.2.1)) :=
        continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      exact Continuous.neg
        ((continuous_eucl1_zero.comp ((hP.continuous_transition 0).comp hin)).pow 2)
    have heq_g : cor1CounterexampleProblem.randStageExp cor1CounterexampleAmbiguity 0 cexZero
        cor1CounterexampleProblem.emptyHistory μ₀ Pt =
        ∫ q : cor1CounterexampleProblem.CtrlElem 0 × cor1CounterexampleProblem.DistElem 0,
          g q ∂((μ₀ : Measure _).prod (Pt : Measure _)) := by
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have h0 : cor1CounterexampleProblem.randValueFun cor1CounterexampleAmbiguity (0 : Fin 1).succ
          (cor1CounterexampleProblem.transition 0 cexZero q.1.1 q.2.1,
            cor1CounterexampleProblem.appendHistory cor1CounterexampleProblem.emptyHistory q.2) =
          g q := randValueFun_last _ _ _
      change (0 : ℝ) + cor1CounterexampleProblem.randValueFun cor1CounterexampleAmbiguity
        (0 : Fin 1).succ _ = g q
      rw [h0, zero_add]
    rw [heq_g,
      integral_prod_symm g ((BoundedContinuousFunction.mkOfCompact ⟨g, hg_cont⟩).integrable _)]
    have hint_le : ∫ ξ : cor1CounterexampleProblem.DistElem 0,
        (∫ u : cor1CounterexampleProblem.CtrlElem 0, g (u, ξ) ∂(μ₀ : Measure _))
        ∂(Pt : Measure (cor1CounterexampleProblem.DistElem 0)) ≤
        ∫ _ : cor1CounterexampleProblem.DistElem 0, (-1 : ℝ)
          ∂(Pt : Measure (cor1CounterexampleProblem.DistElem 0)) := by
      refine integral_mono (((continuous_integral_parametric (hg_cont.comp continuous_swap)).comp
        ((continuous_const (y := μ₀)).prodMk continuous_id)).comp
          (continuous_id (X := cor1CounterexampleProblem.DistElem 0)) |> fun hc ↦
            (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩).integrable _)
        (integrable_const (-1)) fun ξ ↦ ?_
      have hμ0_coe : (μ₀ : Measure (cor1CounterexampleProblem.CtrlElem 0)) =
          (1 / 2 : ℝ≥0∞) • Measure.dirac uNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac uPos := by
        dsimp only [μ₀]; rw [ProbabilityMeasure.toMeasure_convexComb]; simp [δNeg, δPos]
      have hint_slice : Integrable (fun u : cor1CounterexampleProblem.CtrlElem 0 ↦ g (u, ξ))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac uNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac uPos) := by
        rw [← hμ0_coe]
        exact (BoundedContinuousFunction.mkOfCompact (⟨fun u ↦ g (u, ξ),
          hg_cont.comp (continuous_id.prodMk (continuous_const (y := ξ)))⟩ :
            C(cor1CounterexampleProblem.CtrlElem 0, ℝ))).integrable _
      rw [hμ0_coe, integral_add_measure (hint_slice.mono_measure (Measure.le_add_right le_rfl))
        (hint_slice.mono_measure (Measure.le_add_left le_rfl)),
        integral_smul_measure, integral_smul_measure]
      have hg_meas : StronglyMeasurable (fun u : cor1CounterexampleProblem.CtrlElem 0 ↦ g (u, ξ)) :=
        (hg_cont.comp (continuous_id.prodMk (continuous_const (y := ξ)))).stronglyMeasurable
      rw [integral_dirac' _ uNeg hg_meas, integral_dirac' _ uPos hg_meas]
      have hcalc : (1 / 2 : ℝ≥0∞).toReal * g (uNeg, ξ) +
          (1 / 2 : ℝ≥0∞).toReal * g (uPos, ξ) = -(1 + (ξ.1 (0 : Fin 1)) ^ 2) := by
        simp only [g, cor1Counterexample_transition_zero, cexZero_apply_zero]
        norm_num [uNeg, uPos]; ring
      simp only [smul_eq_mul]
      rw [hcalc]; nlinarith [sq_nonneg (ξ.1 (0 : Fin 1))]
    simpa [probReal_univ] using hint_le
  exact (csInf_le (isCompact_univ.image hrand_cont).bddBelow ⟨μ₀, mem_univ _, rfl⟩).trans_lt
    (hμ0_le.trans_lt (by norm_num))

/-- **Counterexample to omitting terminal-cost convexity**: on a one-stage problem with
$\mathcal{U}_1 = \Xi_1 = [-1, 1]$, full ambiguity set $\mathcal{M}_1 = \mathcal{P}([-1, 1])$,
$f_1 \equiv 0$, $F_1(x_1, u_1, \xi_1) = x_1 + u_1 - \xi_1$, and non-convex terminal cost
$f_2(x_2) = -x_2^2$, all remaining hypotheses of
`convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex` hold, yet
$V_1(0) < \mathcal{V}_1(0)$, $x_1 \mapsto \mathcal{V}_1(x_1)$ is non-convex, and no
non-randomized optimal policy exists. -/
theorem exists_counterexample_cor1_without_convex_terminalCost :
    ∃ (P : StochasticControlProblem 1) (M : P.AmbiguityMultifunction),
      P.IsCompactContinuousProblem ∧
      P.IsContinuousAmbiguity M ∧
      P.IsConvexValuedAmbiguity M ∧
      (∀ t : Fin 1, Convex ℝ (P.ctrlSet t)) ∧
      (∀ (t : Fin 1) (ξ : P.DistElem t),
        ConvexOn ℝ (Set.univ ×ˢ P.ctrlSet t)
          (fun q : P.StateSpace t.castSucc × P.CtrlSpace t ↦ P.stageCost t q.1 q.2 ξ.1)) ∧
      (∀ (t : Fin 1) (ξ : P.DistElem t),
        ∃ (A : P.StateSpace t.castSucc →ₗ[ℝ] P.StateSpace t.succ)
          (B : P.CtrlSpace t →ₗ[ℝ] P.StateSpace t.succ)
          (b : P.StateSpace t.succ),
          ∀ x u, P.transition t x u ξ.1 = A x + B u + b) ∧
      P.randValueFun M 0 (0, P.emptyHistory) < P.pureValueFun M 0 (0, P.emptyHistory) ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ P.pureValueFun M 0 (x, P.emptyHistory)) ∧
      ¬ ∃ π : P.PurePolicy, P.IsRandBellmanOptimalPolicy M π.toRandomizedPolicy := by
  have hP := isCompactContinuous_cor1Counterexample
  have hM := isContinuousAmbiguity_cor1Counterexample
  have hM_conv : cor1CounterexampleProblem.IsConvexValuedAmbiguity cor1CounterexampleAmbiguity :=
    fun _ _ ↦ convex_univ_probabilityMeasure _
  have hU_conv : ∀ t : Fin 1, Convex ℝ (cor1CounterexampleProblem.ctrlSet t) :=
    fun _ ↦ convex_image_realToEucl1 (convex_Icc (-1) 1)
  have hf_conv : ∀ (t : Fin 1) (ξ : cor1CounterexampleProblem.DistElem t),
      ConvexOn ℝ (Set.univ ×ˢ cor1CounterexampleProblem.ctrlSet t)
        (fun q : cor1CounterexampleProblem.StateSpace t.castSucc ×
            cor1CounterexampleProblem.CtrlSpace t ↦
          cor1CounterexampleProblem.stageCost t q.1 q.2 ξ.1) :=
    fun t _ ↦ convexOn_const 0 (convex_univ.prod (hU_conv t))
  have hF_aff : ∀ (t : Fin 1) (ξ : cor1CounterexampleProblem.DistElem t),
      ∃ (A : cor1CounterexampleProblem.StateSpace t.castSucc →ₗ[ℝ]
            cor1CounterexampleProblem.StateSpace t.succ)
        (B : cor1CounterexampleProblem.CtrlSpace t →ₗ[ℝ]
            cor1CounterexampleProblem.StateSpace t.succ)
        (b : cor1CounterexampleProblem.StateSpace t.succ),
        ∀ x u, cor1CounterexampleProblem.transition t x u ξ.1 = A x + B u + b :=
    fun _ ξ ↦ ⟨LinearMap.id, LinearMap.id, -ξ.1, fun x u ↦ by
      dsimp only [cor1CounterexampleProblem] at x u ξ ⊢
      exact sub_eq_add_neg (x + u) ξ.1⟩
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (fun x ↦
      cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity 0
        (x, cor1CounterexampleProblem.emptyHistory)) := by
    intro hcv
    let x2 : cor1CounterexampleProblem.StateSpace 0 := realToEucl1 2
    let xm2 : cor1CounterexampleProblem.StateSpace 0 := realToEucl1 (-2)
    have hmid : (1 / 2 : ℝ) • x2 + (1 / 2 : ℝ) • xm2 = 0 := by
      ext i; fin_cases i
      change (1 / 2 : ℝ) * (2 : ℝ) + (1 / 2 : ℝ) * (-2 : ℝ) = 0
      norm_num
    have hineq := hcv.2 (mem_univ x2) (mem_univ xm2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hineq
    rw [hmid, cor1Counterexample_pureValue_zero] at hineq
    have h2 := cor1Counterexample_pureValue_two_le 2 (Or.inl rfl)
    have hm2 := cor1Counterexample_pureValue_two_le (-2) (Or.inr rfl)
    simp only [smul_eq_mul] at hineq
    linarith
  have hrand_lt : cor1CounterexampleProblem.randValueFun cor1CounterexampleAmbiguity 0
      (0, cor1CounterexampleProblem.emptyHistory) <
      cor1CounterexampleProblem.pureValueFun cor1CounterexampleAmbiguity 0
        (0, cor1CounterexampleProblem.emptyHistory) := by
    rw [cor1Counterexample_pureValue_zero]
    exact cor1Counterexample_randValue_lt_zero
  have hnot_opt : ¬ ∃ π : cor1CounterexampleProblem.PurePolicy,
      cor1CounterexampleProblem.IsRandBellmanOptimalPolicy cor1CounterexampleAmbiguity
        π.toRandomizedPolicy := by
    intro hex
    have heq := (exists_nonrandomized_optimal_policy_iff_saddlePoint hP hM hM_conv).1.mp hex
      0 (0, cor1CounterexampleProblem.emptyHistory)
    linarith
  exact ⟨cor1CounterexampleProblem, cor1CounterexampleAmbiguity,
    hP, hM, hM_conv, hU_conv, hf_conv, hF_aff, hrand_lt, hnot_conv, hnot_opt⟩

/-! ### Multi-Stage Distributionally Robust Inventory Control Model -/

/-- Multi-stage distributionally robust inventory control model with scalar inventory levels
$x_t \in \mathbb{R}$, order quantities $u_t \in [0, a_t]$, demand supports
$\Xi_t = [d_{\min, t}, d_{\max, t}]$, linear dynamics $x_{t+1} = x_t + u_t - d_t$, and
ordering, backorder, and holding stage costs
$c_t u_t + b_t [d_t - (x_t + u_t)]_+ + h_t [x_t + u_t - d_t]_+$. -/
noncomputable def inventoryControlProblem {T : ℕ} (a c b h dMin dMax : Fin T → ℝ) :
    StochasticControlProblem T where
  stateDim _ := 1
  ctrlDim _ := 1
  distDim _ := 1
  ctrlSet t := (WithLp.equiv 2 (Fin 1 → ℝ)).symm '' {v : Fin 1 → ℝ | v 0 ∈ Set.Icc 0 (a t)}
  distSet t :=
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm '' {v : Fin 1 → ℝ | v 0 ∈ Set.Icc (dMin t) (dMax t)}
  stageCost t x u d :=
    c t * u 0 + b t * max (d 0 - (x 0 + u 0)) 0 + h t * max ((x 0 + u 0) - d 0) 0
  terminalCost _ := 0
  transition _ x u d := x + u - d

private lemma image_realToEucl1_eq (s : Set ℝ) :
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm '' {v : Fin 1 → ℝ | v 0 ∈ s} = realToEucl1 '' s := by
  ext v
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w 0, hw, ?_⟩
    ext i; fin_cases i; rfl
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun _ ↦ r, hr, ?_⟩
    ext i; fin_cases i; rfl

/-- Under nonnegative order capacities $a_t \ge 0$ and nonempty demand intervals
$d_{\min, t} \le d_{\max, t}$, `inventoryControlProblem` satisfies `IsCompactContinuousProblem`. -/
theorem isCompactContinuousProblem_inventoryControlProblem {T : ℕ} {a c b h dMin dMax : Fin T → ℝ}
    (ha : ∀ t : Fin T, 0 ≤ a t) (hd : ∀ t : Fin T, dMin t ≤ dMax t) :
    (inventoryControlProblem a c b h dMin dMax).IsCompactContinuousProblem := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, continuous_const,
    fun _ ↦ (continuous_fst.add continuous_snd.fst).sub continuous_snd.snd⟩
  · dsimp only [inventoryControlProblem]; rw [image_realToEucl1_eq]
    exact ⟨realToEucl1 0, 0, ⟨le_rfl, ha t⟩, rfl⟩
  · dsimp only [inventoryControlProblem]; rw [image_realToEucl1_eq]
    exact isCompact_Icc.image realToEucl1.continuous
  · dsimp only [inventoryControlProblem]; rw [image_realToEucl1_eq]
    exact ⟨realToEucl1 (dMin t), dMin t, ⟨le_rfl, hd t⟩, rfl⟩
  · dsimp only [inventoryControlProblem]; rw [image_realToEucl1_eq]
    exact isCompact_Icc.image realToEucl1.continuous
  · dsimp only [inventoryControlProblem]
    have hx : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ q.1 0) :=
      continuous_eucl1_zero.comp continuous_fst
    have hu : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ q.2.1 0) :=
      continuous_eucl1_zero.comp continuous_snd.fst
    have hd_c : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ q.2.2 0) :=
      continuous_eucl1_zero.comp continuous_snd.snd
    exact ((continuous_const.mul hu).add
      (continuous_const.mul ((hd_c.sub (hx.add hu)).max continuous_const))).add
      (continuous_const.mul (((hx.add hu).sub hd_c).max continuous_const))

private lemma inventoryControlProblem_stageCost_apply {T : ℕ} (a c b h dMin dMax : Fin T → ℝ)
    (t : Fin T) (x : (inventoryControlProblem a c b h dMin dMax).StateSpace t.castSucc)
    (u : (inventoryControlProblem a c b h dMin dMax).CtrlSpace t)
    (d : (inventoryControlProblem a c b h dMin dMax).DistSpace t) :
    (inventoryControlProblem a c b h dMin dMax).stageCost t x u d =
      c t * u (0 : Fin 1) + b t * max (d (0 : Fin 1) - (x (0 : Fin 1) + u (0 : Fin 1))) 0 +
        h t * max ((x (0 : Fin 1) + u (0 : Fin 1)) - d (0 : Fin 1)) 0 := rfl

/-- Under nonnegative backorder and holding unit costs $b_t \ge 0$ and $h_t \ge 0$,
`inventoryControlProblem` satisfies `IsConvexAffineProblem`. -/
theorem isConvexAffineProblem_inventoryControlProblem {T : ℕ} {a c b h dMin dMax : Fin T → ℝ}
    (hb : ∀ t : Fin T, 0 ≤ b t) (hh : ∀ t : Fin T, 0 ≤ h t) :
    (inventoryControlProblem a c b h dMin dMax).IsConvexAffineProblem := by
  refine ⟨fun t ↦ ?_, fun t ξ ↦ ?_, convexOn_const 0 convex_univ,
    fun _ ξ ↦ ⟨LinearMap.id, LinearMap.id, -ξ.1, fun x u ↦ by
      dsimp only [inventoryControlProblem] at x u ξ ⊢
      exact sub_eq_add_neg (x + u) ξ.1⟩⟩
  · dsimp only [inventoryControlProblem]; rw [image_realToEucl1_eq]
    exact convex_image_realToEucl1 (convex_Icc 0 (a t))
  · let PInv := inventoryControlProblem a c b h dMin dMax
    have hconvS : Convex ℝ ((Set.univ : Set (PInv.StateSpace t.castSucc)) ×ˢ PInv.ctrlSet t) := by
      dsimp only [PInv, inventoryControlProblem]; rw [image_realToEucl1_eq]
      exact convex_univ.prod (convex_image_realToEucl1 (convex_Icc 0 (a t)))
    refine ⟨hconvS, fun q₁ _ q₂ _ α β hα hβ hαβ ↦ ?_⟩
    have h1 : (α • q₁ + β • q₂).1 (0 : Fin 1) = α * q₁.1 (0 : Fin 1) + β * q₂.1 (0 : Fin 1) :=
      rfl
    have h2 : (α • q₁ + β • q₂).2 (0 : Fin 1) = α * q₁.2 (0 : Fin 1) + β * q₂.2 (0 : Fin 1) :=
      rfl
    let z₁ : ℝ := ξ.1 (0 : Fin 1) - (q₁.1 (0 : Fin 1) + q₁.2 (0 : Fin 1))
    let z₂ : ℝ := ξ.1 (0 : Fin 1) - (q₂.1 (0 : Fin 1) + q₂.2 (0 : Fin 1))
    have hz : ξ.1 (0 : Fin 1) -
        ((α • q₁ + β • q₂).1 (0 : Fin 1) + (α • q₁ + β • q₂).2 (0 : Fin 1)) =
        α * z₁ + β * z₂ := by
      rw [h1, h2]; dsimp only [z₁, z₂]
      calc ξ.1 (0 : Fin 1) -
              (α * q₁.1 (0 : Fin 1) + β * q₂.1 (0 : Fin 1) +
                (α * q₁.2 (0 : Fin 1) + β * q₂.2 (0 : Fin 1)))
          = (α + β) * ξ.1 (0 : Fin 1) -
              (α * q₁.1 (0 : Fin 1) + β * q₂.1 (0 : Fin 1) +
                (α * q₁.2 (0 : Fin 1) + β * q₂.2 (0 : Fin 1))) := by
            rw [hαβ, one_mul]
        _ = α * (ξ.1 (0 : Fin 1) - (q₁.1 (0 : Fin 1) + q₁.2 (0 : Fin 1))) +
              β * (ξ.1 (0 : Fin 1) - (q₂.1 (0 : Fin 1) + q₂.2 (0 : Fin 1))) := by ring
    have hmax_b : max (α * z₁ + β * z₂) 0 ≤ α * max z₁ 0 + β * max z₂ 0 :=
      max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
        (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
    have hmax_h : max (-α * z₁ + -β * z₂) 0 ≤ α * max (-z₁) 0 + β * max (-z₂) 0 := by
      have heq : -α * z₁ + -β * z₂ = α * (-z₁) + β * (-z₂) := by ring
      rw [heq]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
        (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
    have hw : ((α • q₁ + β • q₂).1 (0 : Fin 1) + (α • q₁ + β • q₂).2 (0 : Fin 1)) -
        ξ.1 (0 : Fin 1) = -α * z₁ + -β * z₂ := by
      linarith [hz]
    dsimp only
    rw [inventoryControlProblem_stageCost_apply, inventoryControlProblem_stageCost_apply,
      inventoryControlProblem_stageCost_apply, hz, hw, h2]
    simp only [smul_eq_mul]
    have hb_mul := mul_le_mul_of_nonneg_left hmax_b (hb t)
    have hh_mul := mul_le_mul_of_nonneg_left hmax_h (hh t)
    dsimp only [z₁, z₂] at hb_mul hh_mul ⊢
    simp only [mul_add, mul_left_comm] at hb_mul hh_mul ⊢
    simp only [neg_sub] at hh_mul
    linarith

/-- Existence of a non-randomized optimal policy for the distributionally robust multi-stage
inventory control model under continuous convex-valued ambiguity multifunctions. -/
theorem exists_optimal_purePolicy_inventoryModel {T : ℕ} {a c b h dMin dMax : Fin T → ℝ}
    (ha : ∀ t : Fin T, 0 ≤ a t) (hd : ∀ t : Fin T, dMin t ≤ dMax t)
    (hb : ∀ t : Fin T, 0 ≤ b t) (hh : ∀ t : Fin T, 0 ≤ h t)
    {M : (inventoryControlProblem a c b h dMin dMax).AmbiguityMultifunction}
    (hM : (inventoryControlProblem a c b h dMin dMax).IsContinuousAmbiguity M)
    (hM_conv : (inventoryControlProblem a c b h dMin dMax).IsConvexValuedAmbiguity M) :
    ∃ π : (inventoryControlProblem a c b h dMin dMax).PurePolicy,
      (inventoryControlProblem a c b h dMin dMax).IsPureBellmanOptimalPolicy M π ∧
      (inventoryControlProblem a c b h dMin dMax).IsRandBellmanOptimalPolicy M
        π.toRandomizedPolicy :=
  (convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex
    (isCompactContinuousProblem_inventoryControlProblem ha hd)
    (isConvexAffineProblem_inventoryControlProblem hb hh) hM hM_conv).2.2

end NonrandomizedOptimality

end Papers.arxiv_2406_05648
