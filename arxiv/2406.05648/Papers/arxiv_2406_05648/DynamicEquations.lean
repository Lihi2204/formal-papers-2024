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

public import Papers.arxiv_2406_05648.ControlProblem

import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Distributionally Robust Dynamic Programming Equations for Pure and Randomized Policies

History-dependent ambiguity multifunctions and continuity, attainment, and measurable optimal
policy existence for pure and randomized distributionally robust dynamic programming equations
(`arXiv:2406.05648`), formalized under standard Lean axioms.

## Main declarations

- `AmbiguityMultifunction`, `IsContinuousAmbiguity`, `IsConvexValuedAmbiguity`, `pureValueFun`,
  `pureStageExp`, `pureBellmanActionObj`, `IsPureBellmanOptimalPolicy`, `pureValueFun_last`,
  `pureValueFun_castSucc`, `continuous_pureValueFun`, `exists_mem_pureBellmanArgmin`,
  `exists_optimal_purePolicy`, `exists_discontinuous_pureValueFun_of_literalAppendixLSC`.
- `randValueFun`, `randStageExp`, `randBellmanObj`, `IsRandBellmanOptimalPolicy`,
  `randValueFun_last`, `randValueFun_castSucc`, `randValueFun_le_pureValueFun`,
  `continuous_randValueFun`, `exists_mem_randBellmanArgmin`, `exists_optimal_randomizedPolicy`,
  `exists_random_nextState_of_randomizedPolicy`.

## Source correspondence

- `\eqref{depen-1}`, `\eqref{soc-3}`, `\label{pr-cont2}`: `AmbiguityMultifunction`,
  `IsContinuousAmbiguity`, `pureValueFun`, `pureStageExp`, `pureBellmanActionObj`,
  `IsPureBellmanOptimalPolicy`, `continuous_pureValueFun`, `exists_mem_pureBellmanArgmin`,
  `exists_optimal_purePolicy`.
- `\eqref{depen-1-random}`, `\eqref{opt_policy_randomized}`, `\label{pr-cont2-nonrandom}`:
  `RandomizedPolicy`, `randValueFun`, `randStageExp`, `randBellmanObj`,
  `IsRandBellmanOptimalPolicy`, `randValueFun_le_pureValueFun`, `continuous_randValueFun`,
  `exists_mem_randBellmanArgmin`, `exists_optimal_randomizedPolicy`.
- `\label{rem-law2}`: `exists_random_nextState_of_randomizedPolicy`.

## Formalization Notes

- Extending the appendix lower-semicontinuity wording to the multi-stage
  problem yields a two-stage `StochasticControlProblem` satisfying `IsCompactContinuousProblem` and
  a closed-graph, convex-valued, nonempty ambiguity multifunction satisfying `IsLiteralAppendixLSC`
  whose pure Bellman value function is discontinuous in the disturbance history
  (`exists_discontinuous_pureValueFun_of_literalAppendixLSC`). Using `IsContinuousAmbiguity`
  (standard `LowerHemicontinuous` fibers) restores value continuity (`continuous_pureValueFun` and
  `continuous_randValueFun`).
-/

@[expose] public section

namespace Papers.arxiv_2406_05648

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Ambiguity Multifunctions and Pure Distributionally Robust Dynamic Equations -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- History-dependent ambiguity multifunction assigning to stage `t` and history $\xi_{[t-1]}$ a
set of Borel probability measures $\mathcal{P}_t^{\xi_{[t-1]}} \subseteq \mathcal{P}(\Xi_t)$. -/
abbrev AmbiguityMultifunction : Type _ :=
  ∀ t : Fin T, P.DistHistory t.castSucc → Set (ProbabilityMeasure (P.DistElem t))

/-- Continuity of an ambiguity multifunction (`IsContinuousMultifunction` at every stage). -/
def IsContinuousAmbiguity (M : P.AmbiguityMultifunction) : Prop :=
  ∀ t : Fin T, IsContinuousMultifunction (M t)

lemma isContinuousAmbiguity_def (M : P.AmbiguityMultifunction) :
    P.IsContinuousAmbiguity M = ∀ t : Fin T, IsContinuousMultifunction (M t) := rfl
@[simp, grind =] lemma isContinuousAmbiguity_iff {M : P.AmbiguityMultifunction} :
    P.IsContinuousAmbiguity M ↔ ∀ t : Fin T, IsContinuousMultifunction (M t) := Iff.rfl
lemma IsContinuousAmbiguity.apply {P : StochasticControlProblem T} {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) : IsContinuousMultifunction (M t) := hM t

/-- Convexity of the measure images of an ambiguity multifunction in `Measure` over `ℝ≥0`. -/
def IsConvexValuedAmbiguity (M : P.AmbiguityMultifunction) : Prop :=
  ∀ (t : Fin T) (h : P.DistHistory t.castSucc),
    Convex ℝ≥0 (((↑) : ProbabilityMeasure (P.DistElem t) → Measure (P.DistElem t)) '' M t h)

lemma isConvexValuedAmbiguity_def (M : P.AmbiguityMultifunction) :
    P.IsConvexValuedAmbiguity M = ∀ (t : Fin T) (h : P.DistHistory t.castSucc),
      Convex ℝ≥0 (((↑) : ProbabilityMeasure (P.DistElem t) → Measure (P.DistElem t)) '' M t h) :=
  rfl
@[simp, grind =] lemma isConvexValuedAmbiguity_iff {M : P.AmbiguityMultifunction} :
    P.IsConvexValuedAmbiguity M ↔ ∀ (t : Fin T) (h : P.DistHistory t.castSucc),
      Convex ℝ≥0 (((↑) : ProbabilityMeasure (P.DistElem t) → Measure (P.DistElem t)) '' M t h) :=
  Iff.rfl

/-- Pure distributionally robust Bellman value functions $\mathcal{V}_k(x_k, \xi_{[k-1]})$. -/
noncomputable def pureValueFun (M : P.AmbiguityMultifunction) :
    ∀ k : Fin (T + 1), P.StateSpace k × P.DistHistory k → ℝ :=
  Fin.reverseInduction (fun p ↦ P.terminalCost p.1) fun t Vnext p ↦
    sInf ((fun u : P.CtrlElem t ↦
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        ∫ ξ : P.DistElem t,
          (P.stageCost t p.1 u.1 ξ.1 +
            Vnext (P.transition t p.1 u.1 ξ.1, P.appendHistory p.2 ξ))
          ∂(Pt : Measure (P.DistElem t))) '' M t p.2)) '' Set.univ)

/-- Stage-`t` pure expectation $\mathbb{E}_{\xi_t \sim P_t}[f_t(x_t, u_t, \xi_t) +
\mathcal{V}_{t+1}(F_t(x_t, u_t, \xi_t), \xi_{[t]})]$. -/
noncomputable def pureStageExp (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) (u : P.CtrlElem t)
    (Pt : ProbabilityMeasure (P.DistElem t)) : ℝ :=
  ∫ ξ : P.DistElem t, (P.stageCost t x u.1 ξ.1 +
    P.pureValueFun M t.succ (P.transition t x u.1 ξ.1, P.appendHistory h ξ))
    ∂(Pt : Measure (P.DistElem t))

/-- Definitional unfolding of `pureStageExp`. -/
lemma pureStageExp_def (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) (u : P.CtrlElem t)
    (Pt : ProbabilityMeasure (P.DistElem t)) :
    P.pureStageExp M t x h u Pt =
      ∫ ξ : P.DistElem t, (P.stageCost t x u.1 ξ.1 +
        P.pureValueFun M t.succ (P.transition t x u.1 ξ.1, P.appendHistory h ξ))
        ∂(Pt : Measure (P.DistElem t)) := rfl

/-- Stage-`t` worst-case pure Bellman action objective
$\sup_{P_t \in \mathcal{P}_t^{\xi_{[t-1]}}} \mathrm{pureStageExp}$. -/
noncomputable def pureBellmanActionObj (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) (u : P.CtrlElem t) : ℝ :=
  sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦ P.pureStageExp M t x h u Pt) '' M t h)

/-- Definitional unfolding of `pureBellmanActionObj`. -/
lemma pureBellmanActionObj_def (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc) (u : P.CtrlElem t) :
    P.pureBellmanActionObj M t x h u =
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦ P.pureStageExp M t x h u Pt) '' M t h) :=
  rfl

/-- Optimality predicate for a pure policy `π` satisfying the stagewise pure Bellman inclusion. -/
def IsPureBellmanOptimalPolicy (M : P.AmbiguityMultifunction) (π : P.PurePolicy) : Prop :=
  ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
    IsMinOn (P.pureBellmanActionObj M t x h) Set.univ (π t (x, h))

lemma isPureBellmanOptimalPolicy_def (M : P.AmbiguityMultifunction) (π : P.PurePolicy) :
    P.IsPureBellmanOptimalPolicy M π =
      ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
        IsMinOn (P.pureBellmanActionObj M t x h) Set.univ (π t (x, h)) := rfl
@[simp, grind =] lemma isPureBellmanOptimalPolicy_iff {M : P.AmbiguityMultifunction}
    {π : P.PurePolicy} :
    P.IsPureBellmanOptimalPolicy M π ↔
      ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
        IsMinOn (P.pureBellmanActionObj M t x h) Set.univ (π t (x, h)) := Iff.rfl

end StochasticControlProblem

section PureDynamicEquations

open StochasticControlProblem

/-- Terminal boundary condition $\mathcal{V}_{T+1}(x_{T+1}, \xi_{[T]}) = f_{T+1}(x_{T+1})$. -/
@[simp, grind =] theorem pureValueFun_last {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (p : P.StateSpace (Fin.last T) × P.DistHistory (Fin.last T)) :
    P.pureValueFun M (Fin.last T) p = P.terminalCost p.1 := by simp [pureValueFun]

/-- Dynamic programming recursion $\mathcal{V}_t(x_t, \xi_{[t-1]}) = \inf_{u_t \in \mathcal{U}_t}
\mathrm{pureBellmanActionObj}_t(x_t, \xi_{[t-1]}, u_t)$. -/
@[simp, grind =] theorem pureValueFun_castSucc {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    P.pureValueFun M t.castSucc (x, h) =
      sInf ((fun u : P.CtrlElem t ↦ P.pureBellmanActionObj M t x h u) '' Set.univ) := by
  simp only [pureValueFun, Fin.reverseInduction_castSucc]; rfl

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

private lemma continuous_pureStep_bellman {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (M : P.AmbiguityMultifunction)
    (hM : P.IsContinuousAmbiguity M) (t : Fin T)
    {Vnext : P.StateSpace t.succ × P.DistHistory t.succ → ℝ} (hV : Continuous Vnext) :
    Continuous (fun q : (P.StateSpace t.castSucc × P.DistHistory t.castSucc) × P.CtrlElem t ↦
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        ∫ ξ : P.DistElem t,
          (P.stageCost t q.1.1 q.2.1 ξ.1 +
            Vnext (P.transition t q.1.1 q.2.1 ξ.1, P.appendHistory q.1.2 ξ))
          ∂(Pt : Measure (P.DistElem t))) '' M t q.1.2)) := by
  obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probDistElem hP t
  have hin : Continuous (fun r : ((P.StateSpace t.castSucc × P.DistHistory t.castSucc) ×
      P.CtrlElem t) × P.DistElem t ↦ (r.1.1.1, r.1.2.1, r.2.1)) :=
    continuous_fst.fst.fst.prodMk ((continuous_subtype_val.comp continuous_fst.snd).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add (hV.comp
    (((hP.continuous_transition t).comp hin).prodMk
      ((P.continuous_appendHistory t).comp (continuous_fst.fst.snd.prodMk continuous_snd))))
  exact continuous_paramSupVal_of_isContinuousMultifunction (continuous_integral_parametric hg)
    (isContinuousMultifunction_comp (hM.apply t) continuous_fst.snd)

/-- Under `IsCompactContinuousProblem` and `IsContinuousAmbiguity`, the pure Bellman value
function `P.pureValueFun M k` is jointly continuous in $(x_k, \xi_{[k-1]})$ at every stage `k`. -/
theorem continuous_pureValueFun {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (k : Fin (T + 1)) : Continuous (P.pureValueFun M k) := by
  induction k using Fin.reverseInduction with
  | last =>
      rw [pureValueFun, Fin.reverseInduction_last]
      exact hP.continuous_terminalCost.comp continuous_fst
  | cast t ih =>
      have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
      have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
      rw [pureValueFun, Fin.reverseInduction_castSucc]
      exact continuous_sInf_univ_of_continuous ((continuous_pureStep_bellman hP M hM t ih).comp
        continuous_swap)

/-- Joint continuity of the pure Bellman action objective
`(x, h, u) ↦ P.pureBellmanActionObj M t x h u`. -/
theorem continuous_pureBellmanActionObj {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) :
    Continuous (fun q : (P.StateSpace t.castSucc × P.DistHistory t.castSucc) × P.CtrlElem t ↦
      P.pureBellmanActionObj M t q.1.1 q.1.2 q.2) :=
  continuous_pureStep_bellman hP M hM t (continuous_pureValueFun hP hM t.succ)

/-- Under `IsCompactContinuousProblem` and `IsContinuousAmbiguity`, the inner infimum in the pure
Bellman equation is attained at every $(t, x, h)$. -/
theorem exists_mem_pureBellmanArgmin {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    ∃ u : P.CtrlElem t, IsMinOn (P.pureBellmanActionObj M t x h) Set.univ u ∧
      P.pureBellmanActionObj M t x h u = P.pureValueFun M t.castSucc (x, h) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
  have hcont : Continuous (P.pureBellmanActionObj M t x h) :=
    (continuous_pureBellmanActionObj hP hM t).comp
      ((continuous_const (y := (x, h))).prodMk continuous_id)
  obtain ⟨u, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  refine ⟨u, hmin, ?_⟩
  rw [pureValueFun_castSucc]
  exact le_antisymm (le_csInf (univ_nonempty.image _) fun _ ⟨u', _, hy⟩ ↦
    hy ▸ isMinOn_iff.mp hmin u' (mem_univ u'))
    (csInf_le (isCompact_univ.image hcont).bddBelow ⟨u, mem_univ _, rfl⟩)

/-- Every pure Bellman optimal policy attains `pureValueFun` everywhere under
`IsCompactContinuousProblem` and `IsContinuousAmbiguity`. -/
theorem IsPureBellmanOptimalPolicy.bellmanObj_eq_pureValueFun {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) {π : P.PurePolicy}
    (hπ : P.IsPureBellmanOptimalPolicy M π) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    P.pureBellmanActionObj M t x h (π t (x, h)) = P.pureValueFun M t.castSucc (x, h) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have hcont : Continuous (P.pureBellmanActionObj M t x h) :=
    (continuous_pureBellmanActionObj hP hM t).comp
      ((continuous_const (y := (x, h))).prodMk continuous_id)
  rw [pureValueFun_castSucc]
  exact le_antisymm (le_csInf ⟨_, π t (x, h), mem_univ _, rfl⟩ fun _ ⟨u', _, hy⟩ ↦
    hy ▸ isMinOn_iff.mp (hπ t x h) u' (mem_univ u'))
    (csInf_le (isCompact_univ.image hcont).bddBelow ⟨π t (x, h), mem_univ _, rfl⟩)

/-- Existence of a Borel-measurable pure Bellman optimal policy $\bar{\pi} \in \Pi$ under
`IsCompactContinuousProblem` and `IsContinuousAmbiguity`. -/
theorem exists_optimal_purePolicy {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) : ∃ π : P.PurePolicy, P.IsPureBellmanOptimalPolicy M π := by
  have hstage (t : Fin T) :
      ∃ πt : P.StateSpace t.castSucc × P.DistHistory t.castSucc → P.CtrlElem t,
        Measurable πt ∧ ∀ p, IsMinOn (P.pureBellmanActionObj M t p.1 p.2) Set.univ (πt p) := by
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : PolishSpace (P.CtrlElem t) := hP.polishSpace_ctrlElem t
    exact Continuous.exists_measurable_isMinOn (continuous_pureBellmanActionObj hP hM t)
      fun p ↦ let ⟨u, hu, _⟩ := exists_mem_pureBellmanArgmin hP hM t p.1 p.2; ⟨u, hu⟩
  choose πf hπ_meas hπ_min using hstage
  exact ⟨⟨πf, hπ_meas⟩, fun t x h ↦ hπ_min t (x, h)⟩

private noncomputable def realToEucl1 : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph

@[simp] private lemma realToEucl1_apply_zero (r : ℝ) : realToEucl1 r 0 = r := rfl

private lemma continuous_eucl1_zero : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
  (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous

private lemma convex_univ_probabilityMeasure (X : Type*) [MeasurableSpace X] :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' Set.univ) := by
  rintro _ ⟨P₁, -, rfl⟩ _ ⟨P₂, -, rfl⟩ a b _ _ hab
  have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  exact ⟨ProbabilityMeasure.convexComb hab' P₁ P₂, mem_univ _,
    by rw [ProbabilityMeasure.toMeasure_convexComb, ENNReal.smul_def, ENNReal.smul_def]⟩

/-- Two-stage distributionally robust counterexample demonstrating that replacing lower
hemicontinuity by `IsLiteralAppendixLSC` breaks continuity of `pureValueFun` in the disturbance
history $\xi_{[t-1]}$, even under `IsCompactContinuousProblem`, nonempty closed-graph fibers,
and convex-valued ambiguity sets. -/
theorem exists_discontinuous_pureValueFun_of_literalAppendixLSC :
    ∃ (P : StochasticControlProblem 2) (M : P.AmbiguityMultifunction),
      P.IsCompactContinuousProblem ∧
      (∀ t h, (M t h).Nonempty) ∧
      (∀ t, IsClosedGraphMultifunction (M t)) ∧
      (∀ t, IsLiteralAppendixLSC (M t)) ∧
      P.IsConvexValuedAmbiguity M ∧
      ¬ Continuous (fun h : P.DistHistory 1 ↦ P.pureValueFun M 1 (0, h)) ∧
      ¬ Continuous (P.pureValueFun M 1) := by
  let I01 : Set (EuclideanSpace ℝ (Fin 1)) := realToEucl1 '' Set.Icc (0 : ℝ) 1
  have hI01_ne : I01.Nonempty := ⟨realToEucl1 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hI01_comp : IsCompact I01 := isCompact_Icc.image realToEucl1.continuous
  let P : StochasticControlProblem 2 :=
    { stateDim := fun _ ↦ 1, ctrlDim := fun _ ↦ 1, distDim := fun _ ↦ 1,
      ctrlSet := fun _ ↦ {0}, distSet := fun _ ↦ I01,
      stageCost := fun t _ _ ξ ↦ if t = 1 then ξ 0 else 0,
      terminalCost := fun _ ↦ 0, transition := fun _ _ _ _ ↦ 0 }
  have hP : P.IsCompactContinuousProblem := by
    refine ⟨fun _ ↦ singleton_nonempty 0, fun _ ↦ isCompact_singleton, fun _ ↦ hI01_ne,
      fun _ ↦ hI01_comp, fun t ↦ ?_, continuous_const, fun _ ↦ continuous_const⟩
    change Continuous (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      if t = 1 then (q.2.2 : EuclideanSpace ℝ (Fin 1)) 0 else 0)
    by_cases ht : t = 1
    · simp only [ht, ↓reduceIte]
      exact continuous_eucl1_zero.comp continuous_snd.snd
    · simp only [ht, ↓reduceIte]
      exact continuous_const
  let ξ₀ : P.DistElem 1 := ⟨realToEucl1 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  let ξ₁ : P.DistElem 1 := ⟨realToEucl1 1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  let δ₀ : ProbabilityMeasure (P.DistElem 1) :=
    ⟨Measure.dirac ξ₀, Measure.dirac.isProbabilityMeasure⟩
  let δ₁ : ProbabilityMeasure (P.DistElem 1) :=
    ⟨Measure.dirac ξ₁, Measure.dirac.isProbabilityMeasure⟩
  let idx0 : Fin (1 : Fin 3).1 := ⟨0, Nat.zero_lt_one⟩
  let M : P.AmbiguityMultifunction := fun t ↦ match t with
    | ⟨0, _⟩ => fun _ ↦ Set.univ
    | ⟨1, _⟩ => fun h ↦ if ((h idx0).1 0 : ℝ) = 0 then Set.univ else {δ₀}
  have hM_ne (t : Fin 2) (h : P.DistHistory t.castSucc) : (M t h).Nonempty := by
    fin_cases t
    · exact ⟨⟨Measure.dirac (hP.nonempty_distElem 0).some, Measure.dirac.isProbabilityMeasure⟩,
        mem_univ _⟩
    · dsimp only [M]; split_ifs
      · exact ⟨δ₀, mem_univ _⟩
      · exact singleton_nonempty δ₀
  have hM_cg (t : Fin 2) : IsClosedGraphMultifunction (M t) := by
    fin_cases t
    · exact isClosed_univ.preimage continuous_snd
    · rw [isClosedGraphMultifunction_iff]
      change IsClosed {p : P.DistHistory 1 × ProbabilityMeasure (P.DistElem 1) | p.2 ∈ M 1 p.1}
      have heq : {p : P.DistHistory 1 × ProbabilityMeasure (P.DistElem 1) | p.2 ∈ M 1 p.1} =
          {p | ((p.1 idx0).1 0 : ℝ) = 0} ∪ {p | p.2 = δ₀} := by
        ext ⟨h, Pt⟩; by_cases h0 : ((h idx0).1 0 : ℝ) = 0 <;> simp [M, h0]
      rw [heq]
      have hcoord : Continuous (fun p : P.DistHistory 1 × ProbabilityMeasure (P.DistElem 1) ↦
          ((p.1 idx0).1 0 : ℝ)) :=
        continuous_eucl1_zero.comp (continuous_subtype_val.comp
          ((continuous_apply idx0).comp continuous_fst))
      exact (isClosed_eq hcoord continuous_const).union
        (isClosed_eq continuous_snd continuous_const)
  have hM_lit (t : Fin 2) : IsLiteralAppendixLSC (M t) := by
    obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probDistElem hP t
    exact isLiteralAppendixLSC_of_upperHemicontinuous (hM_ne t)
      (isClosedGraphMultifunction_iff_isClosed_and_upperHemicontinuous.mp (hM_cg t)).2
  have hM_conv : P.IsConvexValuedAmbiguity M := by
    intro t h; fin_cases t
    · exact convex_univ_probabilityMeasure _
    · dsimp only [M]; split_ifs
      · exact convex_univ_probabilityMeasure _
      · simpa only [image_singleton] using convex_singleton _
  have hval_eval (h : P.DistHistory 1) :
      P.pureValueFun M 1 (0, h) =
        sSup ((fun Pt : ProbabilityMeasure (P.DistElem 1) ↦
          ∫ ξ : P.DistElem 1, ξ.1 0 ∂(Pt : Measure (P.DistElem 1))) '' M 1 h) := by
    change P.pureValueFun M (1 : Fin 2).castSucc (0, h) = _
    rw [pureValueFun_castSucc]
    have hfun : (fun u : P.CtrlElem 1 ↦ P.pureBellmanActionObj M 1 0 h u) =
        fun _ ↦ sSup ((fun Pt : ProbabilityMeasure (P.DistElem 1) ↦
          ∫ ξ : P.DistElem 1, ξ.1 0 ∂(Pt : Measure (P.DistElem 1))) '' M 1 h) := by
      ext u; simp only [pureBellmanActionObj, pureStageExp]
      congr 1; ext y; simp only [mem_image]
      refine exists_congr fun Pt ↦ and_congr_right fun _ ↦ ?_
      have h0 (ξ : P.DistElem 1) : P.pureValueFun M (1 : Fin 2).succ
          (P.transition 1 0 u.1 ξ.1, P.appendHistory h ξ) = 0 := (pureValueFun_last P M _).trans rfl
      simp_rw [h0, add_zero]; rfl
    rw [hfun, Set.Nonempty.image_const ⟨⟨0, rfl⟩, mem_univ _⟩, csInf_singleton]
  let h₀ : P.DistHistory 1 := fun _ ↦ ⟨realToEucl1 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hval_zero : P.pureValueFun M 1 (0, h₀) = 1 := by
    have hM0 : M 1 h₀ = Set.univ := by simp [M, h₀]
    rw [hval_eval h₀, hM0]
    have : CompactSpace (P.DistElem 1) := hP.compactSpace_distElem 1
    have hint1 : ∫ ξ : P.DistElem 1, ξ.1 0 ∂(δ₁ : Measure (P.DistElem 1)) = 1 := by
      change ∫ ξ : P.DistElem 1, ξ.1 0 ∂Measure.dirac ξ₁ = 1
      rw [integral_dirac' (fun ξ : P.DistElem 1 ↦ ξ.1 0) ξ₁
        (continuous_eucl1_zero.comp continuous_subtype_val).stronglyMeasurable]
      simp [ξ₁]
    have hle1 (Pt : ProbabilityMeasure (P.DistElem 1)) :
        ∫ ξ : P.DistElem 1, ξ.1 0 ∂(Pt : Measure (P.DistElem 1)) ≤ 1 := by
      let fB := BoundedContinuousFunction.mkOfCompact (⟨fun ξ : P.DistElem 1 ↦ ξ.1 0,
        continuous_eucl1_zero.comp continuous_subtype_val⟩ : C(P.DistElem 1, ℝ))
      refine (integral_mono (fB.integrable _) (integrable_const 1) fun ξ ↦ ?_).trans_eq
        (by simp [probReal_univ])
      change (ξ.1 0 : ℝ) ≤ 1
      rcases ξ.2 with ⟨r, hr, hreq⟩; simpa [← hreq] using hr.2
    refine le_antisymm (csSup_le ⟨1, δ₁, mem_univ _, hint1⟩ ?_)
      (le_csSup ⟨1, ?_⟩ ⟨δ₁, mem_univ _, hint1⟩) <;>
      rintro _ ⟨Pt, -, rfl⟩ <;> exact hle1 Pt
  let hSeq : ℕ → P.DistHistory 1 := fun n _ ↦
    ⟨realToEucl1 (1 / ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1),
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, rfl⟩
  have hval_seq (n : ℕ) : P.pureValueFun M 1 (0, hSeq n) = 0 := by
    have hne0 : ((hSeq n idx0).1 0 : ℝ) ≠ 0 := by change (1 : ℝ) / ((n : ℝ) + 1) ≠ 0; positivity
    have hMn : M 1 (hSeq n) = {δ₀} := by simp [M, hne0]
    rw [hval_eval (hSeq n), hMn, image_singleton, csSup_singleton]
    change ∫ ξ : P.DistElem 1, ξ.1 0 ∂Measure.dirac ξ₀ = 0
    rw [integral_dirac' (f := fun ξ : P.DistElem 1 ↦ ξ.1 0) _
      (continuous_eucl1_zero.comp continuous_subtype_val).stronglyMeasurable]
    simp [ξ₀]
  have hSeq_lim : Tendsto hSeq atTop (𝓝 h₀) := by
    rw [tendsto_pi_nhds]; intro _; rw [tendsto_subtype_rng]
    exact (realToEucl1.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hnot_h : ¬ Continuous (fun h : P.DistHistory 1 ↦ P.pureValueFun M 1 (0, h)) := by
    intro hcont
    have hlim := (hcont.tendsto h₀).comp hSeq_lim
    have heq0 : ((fun h : P.DistHistory 1 ↦ P.pureValueFun M 1 (0, h)) ∘ hSeq) =
        fun _ ↦ (0 : ℝ) := funext hval_seq
    rw [heq0, hval_zero] at hlim
    exact absurd (tendsto_nhds_unique tendsto_const_nhds hlim) (by norm_num)
  exact ⟨P, M, hP, hM_ne, hM_cg, hM_lit, hM_conv, hnot_h,
    fun hcont ↦ hnot_h (hcont.comp (continuous_const.prodMk continuous_id))⟩

end PureDynamicEquations

/-! ### Randomized Dynamic Equations and Next-State Randomness -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- Randomized distributionally robust Bellman value functions $V_k(x_k, \xi_{[k-1]})$. -/
noncomputable def randValueFun (M : P.AmbiguityMultifunction) :
    ∀ k : Fin (T + 1), P.StateSpace k × P.DistHistory k → ℝ :=
  Fin.reverseInduction (fun p ↦ P.terminalCost p.1) fun t Vnext p ↦
    sInf ((fun μt : ProbabilityMeasure (P.CtrlElem t) ↦
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        ∫ q : P.CtrlElem t × P.DistElem t,
          (P.stageCost t p.1 q.1.1 q.2.1 +
            Vnext (P.transition t p.1 q.1.1 q.2.1, P.appendHistory p.2 q.2))
          ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t)))) '' M t p.2)) ''
      Set.univ)

/-- Stage-`t` randomized expectation $\mathbb{E}_{(u_t, \xi_t) \sim \mu_t \times P_t}
[f_t(x_t, u_t, \xi_t) + V_{t+1}(F_t(x_t, u_t, \xi_t), \xi_{[t]})]$. -/
noncomputable def randStageExp (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc)
    (μt : ProbabilityMeasure (P.CtrlElem t)) (Pt : ProbabilityMeasure (P.DistElem t)) : ℝ :=
  ∫ q : P.CtrlElem t × P.DistElem t,
    (P.stageCost t x q.1.1 q.2.1 +
      P.randValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2))
    ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t)))

/-- Definitional unfolding of `randStageExp`. -/
lemma randStageExp_def (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc)
    (μt : ProbabilityMeasure (P.CtrlElem t)) (Pt : ProbabilityMeasure (P.DistElem t)) :
    P.randStageExp M t x h μt Pt =
      ∫ q : P.CtrlElem t × P.DistElem t,
        (P.stageCost t x q.1.1 q.2.1 +
          P.randValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2))
        ∂((μt : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t))) := rfl

/-- Stage-`t` worst-case randomized Bellman objective
$\sup_{P_t \in \mathcal{P}_t^{\xi_{[t-1]}}} \mathrm{randStageExp}$. -/
noncomputable def randBellmanObj (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc)
    (μt : ProbabilityMeasure (P.CtrlElem t)) : ℝ :=
  sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦ P.randStageExp M t x h μt Pt) '' M t h)

/-- Definitional unfolding of `randBellmanObj`. -/
lemma randBellmanObj_def (M : P.AmbiguityMultifunction) (t : Fin T)
    (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc)
    (μt : ProbabilityMeasure (P.CtrlElem t)) :
    P.randBellmanObj M t x h μt =
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦ P.randStageExp M t x h μt Pt) '' M t h) :=
  rfl

/-- Optimality predicate for a randomized policy `μ` satisfying the randomized Bellman inclusion. -/
def IsRandBellmanOptimalPolicy (M : P.AmbiguityMultifunction) (μ : P.RandomizedPolicy) : Prop :=
  ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
    IsMinOn (P.randBellmanObj M t x h) Set.univ (μ t (x, h))

lemma isRandBellmanOptimalPolicy_def (M : P.AmbiguityMultifunction) (μ : P.RandomizedPolicy) :
    P.IsRandBellmanOptimalPolicy M μ =
      ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
        IsMinOn (P.randBellmanObj M t x h) Set.univ (μ t (x, h)) := rfl
@[simp, grind =] lemma isRandBellmanOptimalPolicy_iff {M : P.AmbiguityMultifunction}
    {μ : P.RandomizedPolicy} :
    P.IsRandBellmanOptimalPolicy M μ ↔
      ∀ (t : Fin T) (x : P.StateSpace t.castSucc) (h : P.DistHistory t.castSucc),
        IsMinOn (P.randBellmanObj M t x h) Set.univ (μ t (x, h)) := Iff.rfl

end StochasticControlProblem

section RandomizedDynamicEquations

open StochasticControlProblem

/-- Terminal boundary condition $V_{T+1}(x_{T+1}, \xi_{[T]}) = f_{T+1}(x_{T+1})$. -/
@[simp, grind =] theorem randValueFun_last {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (p : P.StateSpace (Fin.last T) × P.DistHistory (Fin.last T)) :
    P.randValueFun M (Fin.last T) p = P.terminalCost p.1 := by simp [randValueFun]

/-- Dynamic programming recursion $V_t(x_t, \xi_{[t-1]}) = \inf_{\mu_t \in \mathcal{C}_t}
\mathrm{randBellmanObj}_t(x_t, \xi_{[t-1]}, \mu_t)$. -/
@[simp, grind =] theorem randValueFun_castSucc {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    P.randValueFun M t.castSucc (x, h) =
      sInf ((fun μt : ProbabilityMeasure (P.CtrlElem t) ↦
        P.randBellmanObj M t x h μt) '' Set.univ) := by
  simp only [randValueFun, Fin.reverseInduction_castSucc]; rfl

private lemma continuous_randStep_bellman {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (M : P.AmbiguityMultifunction)
    (hM : P.IsContinuousAmbiguity M) (t : Fin T)
    {Vnext : P.StateSpace t.succ × P.DistHistory t.succ → ℝ} (hV : Continuous Vnext) :
    Continuous (fun q : (P.StateSpace t.castSucc × P.DistHistory t.castSucc) ×
        ProbabilityMeasure (P.CtrlElem t) ↦
      sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
        ∫ r : P.CtrlElem t × P.DistElem t,
          (P.stageCost t q.1.1 r.1.1 r.2.1 +
            Vnext (P.transition t q.1.1 r.1.1 r.2.1, P.appendHistory q.1.2 r.2))
          ∂((q.2 : Measure (P.CtrlElem t)).prod (Pt : Measure (P.DistElem t)))) '' M t q.1.2)) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  obtain ⟨_, _, _, _⟩ := compact_metrizable_t2_probDistElem hP t
  have hin : Continuous (fun r : (P.StateSpace t.castSucc × P.DistHistory t.castSucc) ×
      P.CtrlElem t × P.DistElem t ↦ (r.1.1, r.2.1.1, r.2.2.1)) :=
    continuous_fst.fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd))
  have hg := ((hP.continuous_stageCost t).comp hin).add (hV.comp
    (((hP.continuous_transition t).comp hin).prodMk
      ((P.continuous_appendHistory t).comp (continuous_fst.snd.prodMk continuous_snd.snd))))
  have hprod_cont := (continuous_prod_integral_parametric hg).comp
    (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst))
  exact continuous_paramSupVal_of_isContinuousMultifunction hprod_cont
    (isContinuousMultifunction_comp (hM.apply t) continuous_fst.snd)

/-- Under `IsCompactContinuousProblem` and `IsContinuousAmbiguity`, the randomized Bellman value
function `P.randValueFun M k` is jointly continuous in $(x_k, \xi_{[k-1]})$ at every stage `k`. -/
theorem continuous_randValueFun {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (k : Fin (T + 1)) : Continuous (P.randValueFun M k) := by
  induction k using Fin.reverseInduction with
  | last =>
      rw [randValueFun, Fin.reverseInduction_last]
      exact hP.continuous_terminalCost.comp continuous_fst
  | cast t ih =>
      have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
      have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
        compactSpace_probabilityMeasure (P.CtrlElem t)
      have : Nonempty (ProbabilityMeasure (P.CtrlElem t)) :=
        ⟨⟨Measure.dirac (hP.nonempty_ctrlElem t).some, Measure.dirac.isProbabilityMeasure⟩⟩
      rw [randValueFun, Fin.reverseInduction_castSucc]
      exact continuous_sInf_univ_of_continuous ((continuous_randStep_bellman hP M hM t ih).comp
        continuous_swap)

/-- Joint continuity of the randomized Bellman objective
`(x, h, μt) ↦ P.randBellmanObj M t x h μt`. -/
theorem continuous_randBellmanObj {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) :
    Continuous (fun q : (P.StateSpace t.castSucc × P.DistHistory t.castSucc) ×
        ProbabilityMeasure (P.CtrlElem t) ↦ P.randBellmanObj M t q.1.1 q.1.2 q.2) :=
  continuous_randStep_bellman hP M hM t (continuous_randValueFun hP hM t.succ)

/-- Under `IsCompactContinuousProblem` and `IsContinuousAmbiguity`, the inner infimum over
randomized actions in the randomized Bellman equation is attained at every $(t, x, h)$. -/
theorem exists_mem_randBellmanArgmin {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    ∃ μt : ProbabilityMeasure (P.CtrlElem t), IsMinOn (P.randBellmanObj M t x h) Set.univ μt ∧
      P.randBellmanObj M t x h μt = P.randValueFun M t.castSucc (x, h) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
    compactSpace_probabilityMeasure (P.CtrlElem t)
  have : Nonempty (ProbabilityMeasure (P.CtrlElem t)) :=
    ⟨⟨Measure.dirac (hP.nonempty_ctrlElem t).some, Measure.dirac.isProbabilityMeasure⟩⟩
  have hcont : Continuous (P.randBellmanObj M t x h) :=
    (continuous_randBellmanObj hP hM t).comp
      ((continuous_const (y := (x, h))).prodMk continuous_id)
  obtain ⟨μt, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  refine ⟨μt, hmin, ?_⟩
  rw [randValueFun_castSucc]
  exact le_antisymm (le_csInf (univ_nonempty.image _) fun _ ⟨μ', _, hy⟩ ↦
    hy ▸ isMinOn_iff.mp hmin μ' (mem_univ μ'))
    (csInf_le (isCompact_univ.image hcont).bddBelow ⟨μt, mem_univ _, rfl⟩)

/-- Every randomized Bellman optimal policy attains `randValueFun` everywhere under
`IsCompactContinuousProblem` and `IsContinuousAmbiguity`. -/
theorem IsRandBellmanOptimalPolicy.bellmanObj_eq_randValueFun {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) {μ : P.RandomizedPolicy}
    (hμ : P.IsRandBellmanOptimalPolicy M μ) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) :
    P.randBellmanObj M t x h (μ t (x, h)) = P.randValueFun M t.castSucc (x, h) := by
  have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
  have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
    compactSpace_probabilityMeasure (P.CtrlElem t)
  have hcont : Continuous (P.randBellmanObj M t x h) :=
    (continuous_randBellmanObj hP hM t).comp
      ((continuous_const (y := (x, h))).prodMk continuous_id)
  rw [randValueFun_castSucc]
  exact le_antisymm (le_csInf ⟨_, μ t (x, h), mem_univ _, rfl⟩ fun _ ⟨μ', _, hy⟩ ↦
    hy ▸ isMinOn_iff.mp (hμ t x h) μ' (mem_univ μ'))
    (csInf_le (isCompact_univ.image hcont).bddBelow ⟨μ t (x, h), mem_univ _, rfl⟩)

/-- Existence of a Borel-measurable randomized Bellman optimal policy $\bar{\mu}$ under
`IsCompactContinuousProblem` and `IsContinuousAmbiguity`. -/
theorem exists_optimal_randomizedPolicy {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) :
    ∃ μ : P.RandomizedPolicy, P.IsRandBellmanOptimalPolicy M μ := by
  have hstage (t : Fin T) :
      ∃ μt : P.StateSpace t.castSucc × P.DistHistory t.castSucc →
          ProbabilityMeasure (P.CtrlElem t),
        Measurable μt ∧ ∀ p, IsMinOn (P.randBellmanObj M t p.1 p.2) Set.univ (μt p) := by
    have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
    have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
      compactSpace_probabilityMeasure (P.CtrlElem t)
    have : PolishSpace (ProbabilityMeasure (P.CtrlElem t)) :=
      polishSpace_probabilityMeasure (P.CtrlElem t)
    have : BorelSpace (ProbabilityMeasure (P.CtrlElem t)) :=
      borelSpace_probabilityMeasure (P.CtrlElem t)
    exact Continuous.exists_measurable_isMinOn (continuous_randBellmanObj hP hM t)
      fun p ↦ let ⟨μt, hμt, _⟩ := exists_mem_randBellmanArgmin hP hM t p.1 p.2; ⟨μt, hμt⟩
  choose μf hμ_meas hμ_min using hstage
  exact ⟨⟨μf, hμ_meas⟩, fun t x h ↦ hμ_min t (x, h)⟩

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

/-- Monotonicity between randomized and pure dynamic programming value functions:
$V_k(x_k, \xi_{[k-1]}) \le \mathcal{V}_k(x_k, \xi_{[k-1]})$ at every stage `k`. -/
theorem randValueFun_le_pureValueFun {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (k : Fin (T + 1)) (p : P.StateSpace k × P.DistHistory k) :
    P.randValueFun M k p ≤ P.pureValueFun M k p := by
  induction k using Fin.reverseInduction with
  | last => simp only [randValueFun_last, pureValueFun_last, le_rfl]
  | cast t ih =>
      rcases p with ⟨x, h⟩
      have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
      have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
      have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
      have : CompactSpace (ProbabilityMeasure (P.CtrlElem t)) :=
        compactSpace_probabilityMeasure (P.CtrlElem t)
      have hrand_cont := continuous_randValueFun hP hM t.succ
      have hpure_cont := continuous_pureValueFun hP hM t.succ
      have hbell_rand_cont : Continuous (P.randBellmanObj M t x h) :=
        (continuous_randBellmanObj hP hM t).comp
          ((continuous_const (y := (x, h))).prodMk continuous_id)
      rw [randValueFun_castSucc, pureValueFun_castSucc]
      refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨u, -, rfl⟩
      let δu : ProbabilityMeasure (P.CtrlElem t) :=
        ⟨Measure.dirac u, Measure.dirac.isProbabilityMeasure⟩
      refine (csInf_le (isCompact_univ.image hbell_rand_cont).bddBelow ⟨δu, mem_univ _, rfl⟩).trans
        (csSup_le (((hM.apply t).nonempty h).image _) ?_)
      rintro _ ⟨Pt, hPt, rfl⟩
      refine le_trans ?_ (le_csSup (bddAbove_pureStageExp hP hM t x h u) ⟨Pt, hPt, rfl⟩)
      let gProd : P.CtrlElem t × P.DistElem t → ℝ := fun q ↦
        P.stageCost t x q.1.1 q.2.1 +
          P.randValueFun M t.succ (P.transition t x q.1.1 q.2.1, P.appendHistory h q.2)
      have hin : Continuous (fun q : P.CtrlElem t × P.DistElem t ↦ (x, q.1.1, q.2.1)) :=
        continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      have hgProd_cont : Continuous gProd :=
        ((hP.continuous_stageCost t).comp hin).add (hrand_cont.comp
          (((hP.continuous_transition t).comp hin).prodMk
            ((P.continuous_appendHistory t).comp (continuous_const.prodMk continuous_snd))))
      have hfub : P.randStageExp M t x h δu Pt =
          ∫ u' : P.CtrlElem t, (∫ ξ : P.DistElem t, gProd (u', ξ)
            ∂(Pt : Measure (P.DistElem t))) ∂(Measure.dirac u) :=
        integral_prod gProd
          ((BoundedContinuousFunction.mkOfCompact ⟨gProd, hgProd_cont⟩).integrable _)
      have hinner_cont : Continuous (fun u' : P.CtrlElem t ↦
          ∫ ξ : P.DistElem t, gProd (u', ξ) ∂(Pt : Measure (P.DistElem t))) :=
        (continuous_integral_parametric hgProd_cont).comp
          ((continuous_const (y := Pt)).prodMk continuous_id)
      dsimp only; rw [hfub, integral_dirac' _ u hinner_cont.stronglyMeasurable]
      have hint_l : Integrable (fun ξ : P.DistElem t ↦ gProd (u, ξ))
          (Pt : Measure (P.DistElem t)) :=
        (BoundedContinuousFunction.mkOfCompact (⟨fun ξ ↦ gProd (u, ξ),
          hgProd_cont.comp ((continuous_const (y := u)).prodMk continuous_id)⟩ :
            C(P.DistElem t, ℝ))).integrable _
      have hint_r : Integrable (fun ξ : P.DistElem t ↦ P.stageCost t x u.1 ξ.1 +
          P.pureValueFun M t.succ (P.transition t x u.1 ξ.1, P.appendHistory h ξ))
          (Pt : Measure (P.DistElem t)) := by
        have h1 : Continuous (fun ξ : P.DistElem t ↦ (x, u.1, ξ.1)) :=
          continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
        have hcr := ((hP.continuous_stageCost t).comp h1).add (hpure_cont.comp
          (((hP.continuous_transition t).comp h1).prodMk
            ((P.continuous_appendHistory t).comp
              ((continuous_const (y := h)).prodMk continuous_id))))
        exact (BoundedContinuousFunction.mkOfCompact ⟨_, hcr⟩).integrable _
      exact integral_mono hint_l hint_r fun ξ ↦
        add_le_add le_rfl (ih (P.transition t x u.1 ξ.1, P.appendHistory h ξ))

/-- Concrete witness showing that under an optimal non-Dirac randomized action law
$\mu_1 \in \mathcal{P}(\mathcal{U}_1)$, the next state $x_2 = F_1(x_1, u_1, \xi_1)$ takes distinct
values $y_1 \ne y_2$ with positive probability for fixed $(x_1, \xi_1)$, so its conditional law
given $\xi_1$ is not a point mass. -/
theorem exists_random_nextState_of_randomizedPolicy :
    ∃ (P : StochasticControlProblem 1) (M : P.AmbiguityMultifunction)
      (μ : P.RandomizedPolicy) (x₁ : P.StateSpace 0) (ξ₁ : P.DistElem 0)
      (y₁ y₂ : P.StateSpace 1),
      P.IsCompactContinuousProblem ∧
      P.IsContinuousAmbiguity M ∧
      P.IsConvexValuedAmbiguity M ∧
      P.IsRandBellmanOptimalPolicy M μ ∧
      y₁ ≠ y₂ ∧
      (0 < ((μ 0 (x₁, P.emptyHistory) : Measure (P.CtrlElem 0)).map
        (fun u ↦ P.transition 0 x₁ u.1 ξ₁.1)) {y₁}) ∧
      (0 < ((μ 0 (x₁, P.emptyHistory) : Measure (P.CtrlElem 0)).map
        (fun u ↦ P.transition 0 x₁ u.1 ξ₁.1)) {y₂}) ∧
      (∀ y : P.StateSpace 1, ((μ 0 (x₁, P.emptyHistory) : Measure (P.CtrlElem 0)).map
        (fun u ↦ P.transition 0 x₁ u.1 ξ₁.1)) ≠ Measure.dirac y) := by
  let I11 : Set (EuclideanSpace ℝ (Fin 1)) := realToEucl1 '' Set.Icc (-1 : ℝ) 1
  have hI11_ne : I11.Nonempty := ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hI11_comp : IsCompact I11 := isCompact_Icc.image realToEucl1.continuous
  let P : StochasticControlProblem 1 :=
    { stateDim := fun _ ↦ 1, ctrlDim := fun _ ↦ 1, distDim := fun _ ↦ 1,
      ctrlSet := fun _ ↦ I11, distSet := fun _ ↦ I11,
      stageCost := fun _ _ u ξ ↦ 1 - (u 0 - ξ 0) ^ 2,
      terminalCost := fun _ ↦ 0, transition := fun _ _ u _ ↦ u }
  have hP : P.IsCompactContinuousProblem := by
    refine ⟨fun _ ↦ hI11_ne, fun _ ↦ hI11_comp, fun _ ↦ hI11_ne, fun _ ↦ hI11_comp,
      fun t ↦ ?_, continuous_const, fun _ ↦ continuous_snd.fst⟩
    exact continuous_const.sub (((continuous_eucl1_zero.comp
      (continuous_fst.comp continuous_snd)).sub
      (continuous_eucl1_zero.comp (continuous_snd.comp continuous_snd))).pow 2)
  let M : P.AmbiguityMultifunction := fun _ _ ↦ Set.univ
  have hM_cont : P.IsContinuousAmbiguity M := fun t ↦ by
    have : Nonempty (ProbabilityMeasure (P.DistElem t)) :=
      ⟨⟨Measure.dirac (hP.nonempty_distElem t).some, Measure.dirac.isProbabilityMeasure⟩⟩
    exact isContinuousMultifunction_const univ_nonempty isClosed_univ
  have hM_conv : P.IsConvexValuedAmbiguity M := fun _ _ ↦ convex_univ_probabilityMeasure _
  let uNeg : P.CtrlElem 0 := ⟨realToEucl1 (-1), -1, ⟨le_rfl, by norm_num⟩, rfl⟩
  let uPos : P.CtrlElem 0 := ⟨realToEucl1 1, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
  let δNeg : ProbabilityMeasure (P.CtrlElem 0) :=
    ⟨Measure.dirac uNeg, Measure.dirac.isProbabilityMeasure⟩
  let δPos : ProbabilityMeasure (P.CtrlElem 0) :=
    ⟨Measure.dirac uPos, Measure.dirac.isProbabilityMeasure⟩
  let μ₀ : ProbabilityMeasure (P.CtrlElem 0) :=
    ProbabilityMeasure.convexComb (ENNReal.add_halves 1) δNeg δPos
  let μ : P.RandomizedPolicy := ⟨fun _ _ ↦ μ₀, fun _ ↦ measurable_const⟩
  have hμ_opt : P.IsRandBellmanOptimalPolicy M μ := by
    intro t x h; fin_cases t; intro ν _
    change P.randBellmanObj M 0 x h μ₀ ≤ P.randBellmanObj M 0 x h ν
    have : CompactSpace (P.CtrlElem 0) := hP.compactSpace_ctrlElem 0
    have : CompactSpace (P.DistElem 0) := hP.compactSpace_distElem 0
    let g : P.CtrlElem 0 × P.DistElem 0 → ℝ := fun q ↦ 1 - (q.1.1 0 - q.2.1 0) ^ 2
    have hg_cont : Continuous g := continuous_const.sub (((continuous_eucl1_zero.comp
      (continuous_subtype_val.comp continuous_fst)).sub
      (continuous_eucl1_zero.comp (continuous_subtype_val.comp continuous_snd))).pow 2)
    have heq_g (Pt : ProbabilityMeasure (P.DistElem 0)) (μt : ProbabilityMeasure (P.CtrlElem 0)) :
        P.randStageExp M 0 x h μt Pt =
          ∫ q : P.CtrlElem 0 × P.DistElem 0, g q ∂((μt : Measure _).prod (Pt : Measure _)) := by
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have h0 : P.randValueFun M (0 : Fin 1).succ
          (P.transition 0 x q.1.1 q.2.1, P.appendHistory h q.2) = 0 := randValueFun_last P M _
      dsimp only; rw [h0, add_zero]
    have hμ0_le : P.randBellmanObj M 0 x h μ₀ ≤ 0 := by
      let ξ₀ : P.DistElem 0 := ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have : Nonempty (ProbabilityMeasure (P.DistElem 0)) :=
        ⟨⟨Measure.dirac ξ₀, Measure.dirac.isProbabilityMeasure⟩⟩
      refine csSup_le (univ_nonempty.image _) ?_
      rintro _ ⟨Pt, -, rfl⟩
      dsimp only
      rw [heq_g Pt μ₀, integral_prod_symm g
        ((BoundedContinuousFunction.mkOfCompact ⟨g, hg_cont⟩).integrable _)]
      refine integral_nonpos_of_ae (ae_of_all _ fun ξ ↦ ?_)
      have hμ0_coe : (μ₀ : Measure (P.CtrlElem 0)) =
          (1 / 2 : ℝ≥0∞) • Measure.dirac uNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac uPos := by
        dsimp only [μ₀]; rw [ProbabilityMeasure.toMeasure_convexComb]; simp [δNeg, δPos]
      have hint_slice : Integrable (fun u : P.CtrlElem 0 ↦ g (u, ξ))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac uNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac uPos) := by
        rw [← hμ0_coe]
        exact (BoundedContinuousFunction.mkOfCompact (⟨fun u ↦ g (u, ξ),
          hg_cont.comp (continuous_id.prodMk (continuous_const (y := ξ)))⟩ :
            C(P.CtrlElem 0, ℝ))).integrable _
      dsimp only
      rw [hμ0_coe, integral_add_measure (hint_slice.mono_measure (Measure.le_add_right le_rfl))
        (hint_slice.mono_measure (Measure.le_add_left le_rfl)),
        integral_smul_measure, integral_smul_measure]
      have hg_meas : StronglyMeasurable (fun u : P.CtrlElem 0 ↦ g (u, ξ)) :=
        (hg_cont.comp (continuous_id.prodMk (continuous_const (y := ξ)))).stronglyMeasurable
      rw [integral_dirac' _ uNeg hg_meas, integral_dirac' _ uPos hg_meas]
      have hcalc : (1 / 2 : ℝ≥0∞).toReal * g (uNeg, ξ) +
          (1 / 2 : ℝ≥0∞).toReal * g (uPos, ξ) = -(ξ.1 0) ^ 2 := by
        norm_num [g, uNeg, uPos]; ring
      simp only [smul_eq_mul, Pi.zero_apply]
      rw [hcalc]; exact neg_nonpos.mpr (sq_nonneg _)
    have hν_ge : 0 ≤ P.randBellmanObj M 0 x h ν := by
      let ξ₀ : P.DistElem 0 := ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      let P₀ : ProbabilityMeasure (P.DistElem 0) :=
        ⟨Measure.dirac ξ₀, Measure.dirac.isProbabilityMeasure⟩
      refine le_trans ?_ (le_csSup (bddAbove_randStageExp hP hM_cont 0 x h ν) ⟨P₀, mem_univ _, rfl⟩)
      dsimp only
      rw [heq_g P₀ ν, integral_prod g
        ((BoundedContinuousFunction.mkOfCompact ⟨g, hg_cont⟩).integrable _)]
      refine integral_nonneg fun u ↦ ?_
      change 0 ≤ ∫ y : P.DistElem 0, g (u, y) ∂(Measure.dirac ξ₀)
      rw [integral_dirac' (f := fun y : P.DistElem 0 ↦ g (u, y)) _ (hg_cont.comp
        ((continuous_const (y := u)).prodMk continuous_id)).stronglyMeasurable]
      rcases u.2 with ⟨r, hr, hreq⟩
      have hsq : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      simpa [g, ξ₀, ← hreq] using sub_nonneg.mpr hsq
    exact hμ0_le.trans hν_ge
  let x₁ : P.StateSpace 0 := 0
  let ξ₁ : P.DistElem 0 := ⟨realToEucl1 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  let y₁ : P.StateSpace 1 := realToEucl1 (-1)
  let y₂ : P.StateSpace 1 := realToEucl1 1
  have hy_ne : y₁ ≠ y₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num [y₁, y₂] at this
  let f : P.CtrlElem 0 → P.StateSpace 1 := fun u ↦ P.transition 0 x₁ u.1 ξ₁.1
  have hf_meas : Measurable f := continuous_subtype_val.measurable
  have hlaw (y : P.StateSpace 1) :
      ((μ 0 (x₁, P.emptyHistory) : Measure (P.CtrlElem 0)).map f) {y} =
        ((1 / 2 : ℝ≥0∞) • Measure.dirac uNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac uPos)
          (f ⁻¹' {y}) := by
    change ((μ₀ : Measure (P.CtrlElem 0)).map f) {y} = _
    rw [Measure.map_apply hf_meas (MeasurableSet.singleton y)]
    dsimp only [μ₀]; rw [ProbabilityMeasure.toMeasure_convexComb]; simp [δNeg, δPos]
  have hpos1 : 0 < ((μ 0 (x₁, P.emptyHistory) : Measure (P.CtrlElem 0)).map f) {y₁} := by
    rw [hlaw y₁, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ ((MeasurableSet.singleton y₁).preimage hf_meas),
      Measure.dirac_apply' _ ((MeasurableSet.singleton y₁).preimage hf_meas)]
    have h1 : uNeg ∈ f ⁻¹' {y₁} := rfl
    have h2 : uPos ∉ f ⁻¹' {y₁} := fun h ↦ hy_ne h.symm
    simp [h1, h2]
  have hpos2 : 0 < ((μ 0 (x₁, P.emptyHistory) : Measure (P.CtrlElem 0)).map f) {y₂} := by
    rw [hlaw y₂, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ ((MeasurableSet.singleton y₂).preimage hf_meas),
      Measure.dirac_apply' _ ((MeasurableSet.singleton y₂).preimage hf_meas)]
    have h1 : uNeg ∉ f ⁻¹' {y₂} := fun h ↦ hy_ne h
    have h2 : uPos ∈ f ⁻¹' {y₂} := rfl
    simp [h1, h2]
  have hnot_dirac (y : P.StateSpace 1) :
      ((μ 0 (x₁, P.emptyHistory) : Measure (P.CtrlElem 0)).map f) ≠ Measure.dirac y := by
    intro heq
    by_cases hy : y = y₁
    · subst hy; have h0 : (Measure.dirac y₁) {y₂} = 0 := by simp [hy_ne.symm]
      rw [← heq] at h0; exact hpos2.ne' h0
    · have h0 : (Measure.dirac y) {y₁} = 0 := by simp [hy]
      rw [← heq] at h0; exact hpos1.ne' h0
  exact ⟨P, M, μ, x₁, ξ₁, y₁, y₂, hP, hM_cont, hM_conv, hμ_opt, hy_ne, hpos1, hpos2, hnot_dirac⟩

end RandomizedDynamicEquations

end Papers.arxiv_2406_05648
