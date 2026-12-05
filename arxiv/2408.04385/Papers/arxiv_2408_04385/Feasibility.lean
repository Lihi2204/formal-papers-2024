module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v1), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2408_04385.Bellman

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Feasibility Sets, Aspiration Propagation, and Pure-Policy Convex Hulls

State and action feasibility sets $\mathcal{V}(s)$ and $\mathcal{Q}(s, a)$, recursive Minkowski
set-expectation equations (Equations 4–5), Algorithm 1 aspiration
propagation over general envelopes and reference simplices, Feinberg–Sonin occupancy-measure
Markovian reduction, directional pure maximizing policies, **Lemma 1**
($\mathcal{V}(s) = \mathrm{conv}\{V^\pi(s) \mid \pi \in \Pi^p\}$), polytope structure, and the
Carathéodory $(d + 1)$-tuple reference-policy existence corollary, formalizing Section 3
(lines 201–334) of Dima, Fischer, Heitzig, and Oliver (`arXiv:2408.04385v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2408_04385.stateFeasibilitySet`, `actionFeasibilitySet`: state and action
  feasibility sets $\mathcal{V}(s), \mathcal{Q}(s, a)$ and universe-polymorphic characterizations.
- `Papers.arxiv_2408_04385.actionFeasibilitySet_eq_pmfSetExpect`,
  `stateFeasibilitySet_eq_iUnion_pmfSetExpect`: recursive Equations (4)–(5).
- `Papers.arxiv_2408_04385.AspirationPropagationScheme`, `AspirationPropagationScheme.toPolicy`,
  `fulfillsAspiration_of_propagationScheme`: Algorithm 1 propagation
  schemes, induced finite-memory policies, and feasibility/reference-simplex instantiations.
- `Papers.arxiv_2408_04385.stateActionOccupancy`,
  `exists_markovPolicy_same_occupancy_and_stateVal`, `directionalPurePolicy`,
  `stateFeasibilitySet_eq_convexHull_pureStateVal`: occupancy-measure Markovian reduction,
  directional maximizers, and Lemma 1.
- `Papers.arxiv_2408_04385.isPolytope_stateFeasibilitySet`,
  `isCompactPolyhedron_stateFeasibilitySet`, `exists_pureRefTuple_inter_nonempty`: polytopality of
  feasibility sets and Carathéodory $(d + 1)$-tuple reference-policy existence.

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v1`, Section 3, lines 201–334):
- Feasibility sets & Equations (4)–(5) (`\label{Qsarec}`, lines 201–221):
  `stateFeasibilitySet`, `actionFeasibilitySet`, `stateFeasibilitySet_of_mem_termStates`,
  `actionFeasibilitySet_eq_pmfSetExpect`, `stateFeasibilitySet_eq_iUnion_pmfSetExpect`,
  `isPolytope_stateFeasibilitySet`, `isPolytope_actionFeasibilitySet`.
- Algorithm 1 (`\label{alg:generalaspset}`, lines 224–305): `AspirationPropagationScheme`,
  `AspirationPropagationScheme.toPolicy`, `fulfillsAspiration_of_propagationScheme`,
  `nonempty_feasibilityPropagationScheme`, `nonempty_refSimplexPropagationScheme`.
- Lemma 1 & $(d + 1)$-tuple reference policies (lines 306–323): `stateActionOccupancy`,
  `exists_markovPolicy_same_occupancy_and_stateVal`,
  `stateFeasibilitySet_eq_range_markovStateVal`, `directionalPurePolicy`,
  `stateFeasibilitySet_eq_convexHull_directionalMaximizers`,
  `stateFeasibilitySet_eq_convexHull_pureStateVal`, `exists_pureRefTuple_inter_nonempty`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_04385

open Set
open scoped Pointwise RealInnerProductSpace

/-! ### State and Action Feasibility Sets -/

section FeasibilityDefs

variable {S A : Type*} {d : ℕ}

/-- State feasibility set $\mathcal{V}(s) = \{V^\pi(m, s) \mid \mathcal{M}\text{ finite},
m \in \mathcal{M}, \pi \in \Pi_{\mathcal{M}}\}$, parameterized over `Fin (k + 1)` memories. -/
def stateFeasibilitySet [Finite S] (E : Environment S A) (f : EvalFn E d) (s : S) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))) (m : Fin (k + 1)), stateVal π f m s = v}

theorem stateFeasibilitySet_def [Finite S] (E : Environment S A) (f : EvalFn E d) (s : S) :
    stateFeasibilitySet E f s =
      {v | ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))) (m : Fin (k + 1)),
        stateVal π f m s = v} := by
  rfl

@[simp]
theorem mem_stateFeasibilitySet_iff [Finite S] {E : Environment S A} {f : EvalFn E d}
    {s : S} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ stateFeasibilitySet E f s ↔
      ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))) (m : Fin (k + 1)), stateVal π f m s = v := by
  rfl

/-- Action feasibility set $\mathcal{Q}(s, a) = \{Q^\pi(s, a, m) \mid \mathcal{M}\text{ finite},
m \in \mathcal{M}, \pi \in \Pi_{\mathcal{M}}\}$, parameterized over `Fin (k + 1)` memories. -/
def actionFeasibilitySet [Finite S] (E : Environment S A) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : Set (EuclideanSpace ℝ (Fin d)) :=
  {q | ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))) (m : Fin (k + 1)), actionVal π f s a m = q}

theorem actionFeasibilitySet_def [Finite S] (E : Environment S A) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    actionFeasibilitySet E f s a =
      {q | ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))) (m : Fin (k + 1)),
        actionVal π f s a m = q} := by
  rfl

@[simp]
theorem mem_actionFeasibilitySet_iff [Finite S] {E : Environment S A} {f : EvalFn E d}
    {s : E.NonTerminal} {a : A} {q : EuclideanSpace ℝ (Fin d)} :
    q ∈ actionFeasibilitySet E f s a ↔
      ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))) (m : Fin (k + 1)), actionVal π f s a m = q := by
  rfl

private lemma actionVal_mapEquiv {E : Environment S A} {M M' : Type*}
    [Finite S] [Finite A] [Finite M] [Finite M'] (π : MemoryPolicy E M) (e : M ≃ M')
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) (m : M) :
    actionVal (π.mapEquiv e) f s a (e m) = actionVal π f s a m := by
  simp only [actionVal_eq_expect_stateVal, stateVal_mapEquiv]

/-- Universe-polymorphic characterization of `stateFeasibilitySet` over arbitrary finite memory
types `M : Type u`. -/
theorem mem_stateFeasibilitySet_iff_exists_memoryPolicy.{u} [Finite S] [Finite A]
    {E : Environment S A} {f : EvalFn E d} {s : S} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ stateFeasibilitySet E f s ↔
      ∃ (M : Type u) (_ : Finite M) (π : MemoryPolicy E M) (m : M), stateVal π f m s = v := by
  rw [mem_stateFeasibilitySet_iff]
  refine ⟨fun ⟨k, π, m, hv⟩ ↦ ⟨ULift.{u} (Fin (k + 1)), inferInstance,
      π.mapEquiv Equiv.ulift.symm, Equiv.ulift.symm m,
      (stateVal_mapEquiv π Equiv.ulift.symm f m s).trans hv⟩, fun ⟨M, _, π, m, hv⟩ ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  cases n with
  | zero => exact False.elim (Fin.elim0 (e m))
  | succ k => exact ⟨k, π.mapEquiv e, e m, (stateVal_mapEquiv π e f m s).trans hv⟩

/-- Universe-polymorphic characterization of `actionFeasibilitySet` over arbitrary finite memory
types `M : Type u`. -/
theorem mem_actionFeasibilitySet_iff_exists_memoryPolicy.{u} [Finite S] [Finite A]
    {E : Environment S A} {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    {q : EuclideanSpace ℝ (Fin d)} :
    q ∈ actionFeasibilitySet E f s a ↔
      ∃ (M : Type u) (_ : Finite M) (π : MemoryPolicy E M) (m : M), actionVal π f s a m = q := by
  rw [mem_actionFeasibilitySet_iff]
  refine ⟨fun ⟨k, π, m, hq⟩ ↦ ⟨ULift.{u} (Fin (k + 1)), inferInstance,
      π.mapEquiv Equiv.ulift.symm, Equiv.ulift.symm m,
      (actionVal_mapEquiv π Equiv.ulift.symm f s a m).trans hq⟩, fun ⟨M, _, π, m, hq⟩ ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  cases n with
  | zero => exact False.elim (Fin.elim0 (e m))
  | succ k => exact ⟨k, π.mapEquiv e, e m, (actionVal_mapEquiv π e f s a m).trans hq⟩

theorem stateVal_mem_stateFeasibilitySet {E : Environment S A} {M : Type*}
    [Finite S] [Finite A] [Finite M] (π : MemoryPolicy E M) (f : EvalFn E d) (m : M) (s : S) :
    stateVal π f m s ∈ stateFeasibilitySet E f s :=
  mem_stateFeasibilitySet_iff_exists_memoryPolicy.mpr ⟨M, inferInstance, π, m, rfl⟩

theorem actionVal_mem_actionFeasibilitySet {E : Environment S A} {M : Type*}
    [Finite S] [Finite A] [Finite M] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) :
    actionVal π f s a m ∈ actionFeasibilitySet E f s a :=
  mem_actionFeasibilitySet_iff_exists_memoryPolicy.mpr ⟨M, inferInstance, π, m, rfl⟩

theorem markovStateVal_mem_stateFeasibilitySet {E : Environment S A} [Finite S] [Finite A]
    (π : MarkovPolicy E) (f : EvalFn E d) (s : S) :
    markovStateVal π f s ∈ stateFeasibilitySet E f s := by
  rw [markovStateVal_def]; exact stateVal_mem_stateFeasibilitySet π.toMemoryPolicy f () s

theorem markovActionVal_mem_actionFeasibilitySet {E : Environment S A} [Finite S] [Finite A]
    (π : MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    markovActionVal π f s a ∈ actionFeasibilitySet E f s a := by
  rw [markovActionVal_def]; exact actionVal_mem_actionFeasibilitySet π.toMemoryPolicy f s a ()

theorem pureStateVal_mem_stateFeasibilitySet {E : Environment S A} [Finite S] [Finite A]
    (π : PureMarkovPolicy E) (f : EvalFn E d) (s : S) :
    pureStateVal π f s ∈ stateFeasibilitySet E f s := by
  rw [pureStateVal_def]; exact markovStateVal_mem_stateFeasibilitySet π.toMarkovPolicy f s

theorem pureActionVal_mem_actionFeasibilitySet {E : Environment S A} [Finite S] [Finite A]
    (π : PureMarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    pureActionVal π f s a ∈ actionFeasibilitySet E f s a := by
  rw [pureActionVal_def]; exact markovActionVal_mem_actionFeasibilitySet π.toMarkovPolicy f s a

theorem stateFeasibilitySet_nonempty [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    (stateFeasibilitySet E f s).Nonempty :=
  let ⟨a₀⟩ := ‹Nonempty A›; ⟨_, pureStateVal_mem_stateFeasibilitySet (fun _ ↦ a₀) f s⟩

theorem actionFeasibilitySet_nonempty [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    (actionFeasibilitySet E f s a).Nonempty :=
  let ⟨a₀⟩ := ‹Nonempty A›; ⟨_, pureActionVal_mem_actionFeasibilitySet (fun _ ↦ a₀) f s a⟩

/-! ### Terminal Base Case and Recursive Equations (4)–(5) -/

/-- Terminal base case (`MAIN.tex` line 207): for $s \in \mathcal{S}_\top$,
$\mathcal{V}(s) = \{0\}$. -/
@[simp]
theorem stateFeasibilitySet_of_mem_termStates [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) {s : S} (hs : s ∈ E.termStates) :
    stateFeasibilitySet E f s = {0} := by
  refine Subset.antisymm (fun v ⟨_, _, _, hv⟩ ↦ by simp [← hv, hs]) ?_
  obtain ⟨v, hv⟩ := stateFeasibilitySet_nonempty E f s
  have hv' := hv
  obtain ⟨k, π, m, heq⟩ := hv'
  rw [stateVal_of_mem_termStates π f m hs] at heq
  exact singleton_subset_iff.mpr (heq ▸ hv)

private noncomputable def constFin1Policy (E : Environment S A) (a₀ : A) :
    MemoryPolicy E (Fin 1) where
  initMem := 0
  act _ _ := PMF.pure (a₀, 0)

/-- Equation (4) (`\label{Qsarec}`, `MAIN.tex` lines 210–212):
$\mathcal{Q}(s, a) = \mathbb{E}_{s' \sim \mathcal{T}(s, a)}[f(s, a, s') + \mathcal{V}(s')]$. -/
theorem actionFeasibilitySet_eq_pmfSetExpect [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    actionFeasibilitySet E f s a =
      pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + stateFeasibilitySet E f s'.1) := by
  classical
  refine Subset.antisymm ?_ fun q hq ↦ ?_
  · rintro q ⟨_, π, m, rfl⟩
    rw [actionVal_eq_expect_stateVal]
    exact pmfExpect_mem_pmfSetExpect fun s' _ ↦
      add_mem_add (mem_singleton _) (stateVal_mem_stateFeasibilitySet π f m s'.1)
  · rw [mem_pmfSetExpect_iff] at hq
    obtain ⟨g, hg, rfl⟩ := hq
    have hex : ∀ u : E.NonTerminal, ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1)))
        (m : Fin (k + 1)), ∀ (hu : u.1 ≠ E.initState), E.trans s a ⟨u.1, hu⟩ ≠ 0 →
          g ⟨u.1, hu⟩ = f s a ⟨u.1, hu⟩ + stateVal π f m u.1 := fun u ↦ by
      by_cases htr : ∃ hu : u.1 ≠ E.initState, E.trans s a ⟨u.1, hu⟩ ≠ 0
      · obtain ⟨hu, hne⟩ := htr
        obtain ⟨_, rfl, _, ⟨k, π, m, rfl⟩, hgv⟩ := hg ⟨u.1, hu⟩ hne
        exact ⟨k, π, m, fun _ _ ↦ hgv.symm⟩
      · exact ⟨0, constFin1Policy E a, 0, fun hu hne ↦ False.elim (htr ⟨hu, hne⟩)⟩
    choose k_u π_u m_u hg_u using hex
    let π_c : MemoryPolicy E (Option ((u : E.NonTerminal) × Fin (k_u u + 1))) :=
      { initMem := none
        act := fun m v ↦ match m with
          | none => ((π_u v).act (m_u v) v).map fun am ↦ (am.1, some ⟨v, am.2⟩)
          | some ⟨u₀, m₀⟩ => ((π_u u₀).act m₀ v).map fun am ↦ (am.1, some ⟨u₀, am.2⟩) }
    have hsub : ∀ (u₀ : E.NonTerminal) (w : S) (m₀ : Fin (k_u u₀ + 1)),
        stateVal π_c f (some ⟨u₀, m₀⟩) w = stateVal (π_u u₀) f m₀ w := fun u₀ w ↦
      E.wellFounded_inv_step.induction
        (C := fun z ↦ ∀ m₀, stateVal π_c f (some ⟨u₀, m₀⟩) z = stateVal (π_u u₀) f m₀ z)
        w fun z ih m₀ ↦ by
          by_cases hz : z ∈ E.termStates
          · simp [hz]
          · rw [stateVal_eq_expect_actionVal π_c f _ ⟨z, hz⟩,
              stateVal_eq_expect_actionVal (π_u u₀) f _ ⟨z, hz⟩]
            dsimp only [π_c]; rw [pmfExpect_map]
            refine pmfExpect_congr_support fun am _ ↦ ?_
            simp only [actionVal_eq_expect_stateVal]
            exact pmfExpect_congr_support fun s' hs' ↦
              congrArg (f ⟨z, hz⟩ am.1 s' + ·)
                (ih s'.1 (E.step_of_trans_ne_zero ⟨z, hz⟩ am.1 s' hs') am.2)
    have hact : actionVal π_c f s a none = pmfExpect (E.trans s a) g := by
      rw [actionVal_eq_expect_stateVal]
      refine pmfExpect_congr_support fun s' hs' ↦ ?_
      by_cases hterm : s'.1 ∈ E.termStates
      · obtain ⟨_, rfl, _, ⟨k, π, m, rfl⟩, hgv⟩ := hg s' hs'
        change f s a s' + stateVal π f m s'.1 = g s' at hgv
        rw [← hgv, stateVal_of_mem_termStates π f m hterm,
          stateVal_of_mem_termStates π_c f none hterm]
      · have hnone : stateVal π_c f none s'.1 =
            stateVal (π_u ⟨s'.1, hterm⟩) f (m_u ⟨s'.1, hterm⟩) s'.1 := by
          rw [stateVal_eq_expect_actionVal π_c f none ⟨s'.1, hterm⟩,
            stateVal_eq_expect_actionVal (π_u ⟨s'.1, hterm⟩) f _ ⟨s'.1, hterm⟩]
          dsimp only [π_c]; rw [pmfExpect_map]
          refine pmfExpect_congr_support fun am _ ↦ ?_
          simp only [actionVal_eq_expect_stateVal]
          exact pmfExpect_congr_support fun w _ ↦
            congrArg (f ⟨s'.1, hterm⟩ am.1 w + ·) (hsub _ _ _)
        rw [hnone, (hg_u ⟨s'.1, hterm⟩ s'.2 hs').symm]
    exact hact ▸ actionVal_mem_actionFeasibilitySet π_c f s a none

/-- Finite-sum Minkowski form of Equation (4) (`\label{Qsarec}`, `MAIN.tex` line 211). -/
theorem actionFeasibilitySet_eq_sum_smul [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) [Fintype E.NonInitial] (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    actionFeasibilitySet E f s a =
      ∑ s' : E.NonInitial, (E.trans s a s').toReal •
        ({f s a s'} + stateFeasibilitySet E f s'.1) := by
  rw [actionFeasibilitySet_eq_pmfSetExpect, pmfSetExpect_eq_sum_smul]
  exact fun s' ↦ (singleton_nonempty _).add (stateFeasibilitySet_nonempty E f s'.1)

private lemma stateFeasibilitySet_superset_iUnion [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) :
    (⋃ p : PMF A, pmfSetExpect p (actionFeasibilitySet E f s)) ⊆
      stateFeasibilitySet E f s.1 := by
  classical
  rw [iUnion_subset_iff]
  intro p v hv
  rw [mem_pmfSetExpect_iff] at hv
  obtain ⟨g, hg, rfl⟩ := hv
  obtain ⟨a_wit, _⟩ := p.support_nonempty
  have hex : ∀ a : A, ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))) (m : Fin (k + 1)),
      p a ≠ 0 → actionVal π f s a m = g a := fun a ↦
    if ha : p a ≠ 0 then let ⟨k, π, m, heq⟩ := hg a ha; ⟨k, π, m, fun _ ↦ heq⟩
    else ⟨0, constFin1Policy E a_wit, 0, fun h ↦ False.elim (ha h)⟩
  choose k_a π_a m_a hg_a using hex
  let π_c : MemoryPolicy E (Option ((a : A) × Fin (k_a a + 1))) :=
    { initMem := none
      act := fun m u ↦ match m with
        | none => p.map fun a ↦ (a, some ⟨a, m_a a⟩)
        | some ⟨a₀, m₀⟩ => ((π_a a₀).act m₀ u).map fun am ↦ (am.1, some ⟨a₀, am.2⟩) }
  have hsub : ∀ (a₀ : A) (w : S) (m₀ : Fin (k_a a₀ + 1)),
      stateVal π_c f (some ⟨a₀, m₀⟩) w = stateVal (π_a a₀) f m₀ w := fun a₀ w ↦
    E.wellFounded_inv_step.induction
      (C := fun z ↦ ∀ m₀, stateVal π_c f (some ⟨a₀, m₀⟩) z = stateVal (π_a a₀) f m₀ z)
      w fun z ih m₀ ↦ by
        by_cases hz : z ∈ E.termStates
        · simp [hz]
        · rw [stateVal_eq_expect_actionVal π_c f _ ⟨z, hz⟩,
            stateVal_eq_expect_actionVal (π_a a₀) f _ ⟨z, hz⟩]
          dsimp only [π_c]; rw [pmfExpect_map]
          refine pmfExpect_congr_support fun am _ ↦ ?_
          simp only [actionVal_eq_expect_stateVal]
          exact pmfExpect_congr_support fun s' hs' ↦
            congrArg (f ⟨z, hz⟩ am.1 s' + ·)
              (ih s'.1 (E.step_of_trans_ne_zero ⟨z, hz⟩ am.1 s' hs') am.2)
  have hval : stateVal π_c f none s.1 = pmfExpect p g := by
    rw [stateVal_eq_expect_actionVal π_c f none s]; dsimp only [π_c]; rw [pmfExpect_map]
    refine pmfExpect_congr_support fun a ha ↦ ?_
    have hact : actionVal π_c f s a (some ⟨a, m_a a⟩) = actionVal (π_a a) f s a (m_a a) := by
      rw [actionVal_def, actionVal_def]
      exact pmfExpect_congr_support fun s' _ ↦ congrArg (f s a s' + ·) (hsub a s'.1 (m_a a))
    rw [hact, hg_a a ha]
  exact hval ▸ stateVal_mem_stateFeasibilitySet π_c f none s.1

private lemma stateFeasibilitySet_rec_and_convex [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    Convex ℝ (stateFeasibilitySet E f s) ∧
      ∀ hs : s ∉ E.termStates, stateFeasibilitySet E f s =
        ⋃ p : PMF A, pmfSetExpect p (actionFeasibilitySet E f ⟨s, hs⟩) := by
  classical
  refine E.wellFounded_inv_step.induction
    (C := fun u ↦ Convex ℝ (stateFeasibilitySet E f u) ∧ ∀ hu : u ∉ E.termStates,
      stateFeasibilitySet E f u =
        ⋃ p : PMF A, pmfSetExpect p (actionFeasibilitySet E f ⟨u, hu⟩))
    s fun u ih ↦ ?_
  by_cases hu : u ∈ E.termStates
  · refine ⟨?_, fun h ↦ False.elim (h hu)⟩
    have hsub : stateFeasibilitySet E f u ⊆ {0} := fun _ ⟨_, _, _, hv⟩ ↦ by simp [← hv, hu]
    rcases (stateFeasibilitySet E f u).eq_empty_or_nonempty with heq | ⟨v, hv⟩
    · rw [heq]; exact convex_empty
    · rw [Subset.antisymm hsub (singleton_subset_iff.mpr (mem_singleton_iff.mp (hsub hv) ▸ hv))]
      exact convex_singleton 0
  · have hconv_Q : ∀ a : A, Convex ℝ (actionFeasibilitySet E f ⟨u, hu⟩ a) := fun a ↦ by
      rw [actionFeasibilitySet_eq_pmfSetExpect]
      exact pmfSetExpect_convex (E.trans ⟨u, hu⟩ a) fun s' hs' ↦
        (convex_singleton _).add (ih s'.1 (E.step_of_trans_ne_zero ⟨u, hu⟩ a s' hs')).1
    have hconv_U : Convex ℝ (⋃ p : PMF A, pmfSetExpect p (actionFeasibilitySet E f ⟨u, hu⟩)) :=
      convex_iUnion_pmfSetExpect hconv_Q
    have heq : stateFeasibilitySet E f u =
        ⋃ p : PMF A, pmfSetExpect p (actionFeasibilitySet E f ⟨u, hu⟩) := by
      refine Subset.antisymm (fun v ⟨k, π, m, hv⟩ ↦ ?_)
        (stateFeasibilitySet_superset_iUnion E f ⟨u, hu⟩)
      let _ : Fintype (A × Fin (k + 1)) := Fintype.ofFinite _
      rw [← hv, stateVal_eq_expect_actionVal π f m ⟨u, hu⟩, pmfExpect_apply_fintype]
      have hsum1 : ∑ am : A × Fin (k + 1), (π.act m ⟨u, hu⟩ am).toReal = 1 := by
        have h1 : ∑ am, π.act m ⟨u, hu⟩ am = 1 := by
          simpa [tsum_fintype] using (π.act m ⟨u, hu⟩).tsum_coe
        have htop : ∀ am ∈ (Finset.univ : Finset (A × Fin (k + 1))), π.act m ⟨u, hu⟩ am ≠ ⊤ :=
          fun am _ ↦ (π.act m ⟨u, hu⟩).apply_ne_top am
        have htr := (ENNReal.toReal_sum htop).symm
        rwa [h1, ENNReal.toReal_one] at htr
      refine hconv_U.sum_mem (fun _ _ ↦ ENNReal.toReal_nonneg) hsum1 fun am _ ↦ ?_
      rw [mem_iUnion]
      refine ⟨PMF.pure am.1, ?_⟩
      rw [mem_pmfSetExpect_iff]
      refine ⟨fun _ ↦ actionVal π f ⟨u, hu⟩ am.1 am.2, fun a ha ↦ ?_, by simp⟩
      have ha_eq : a = am.1 := by simpa [PMF.pure_apply] using ha
      exact ha_eq ▸ actionVal_mem_actionFeasibilitySet π f ⟨u, hu⟩ am.1 am.2
    exact ⟨heq ▸ hconv_U, fun _ ↦ heq⟩

/-- Equation (5) (`\label{Vsrec}`, `MAIN.tex` lines 213–216): for non-terminal states
$s \notin \mathcal{S}_\top$,
$\mathcal{V}(s) = \bigcup_{p \in \Delta(\mathcal{A})}
\mathbb{E}_{a \sim p}[\mathcal{Q}(s, a)]$. -/
theorem stateFeasibilitySet_eq_iUnion_pmfSetExpect [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) :
    stateFeasibilitySet E f s.1 =
      ⋃ p : PMF A, pmfSetExpect p (actionFeasibilitySet E f s) :=
  (stateFeasibilitySet_rec_and_convex E f s.1).2 s.2

/-- Finite-sum Minkowski form of Equation (5) (`\label{Vsrec}`, `MAIN.tex` line 214). -/
theorem stateFeasibilitySet_eq_iUnion_sum_smul [Finite S] [Fintype A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) :
    stateFeasibilitySet E f s.1 =
      ⋃ p : PMF A, ∑ a : A, (p a).toReal • actionFeasibilitySet E f s a := by
  rw [stateFeasibilitySet_eq_iUnion_pmfSetExpect]
  exact iUnion_congr fun p ↦ pmfSetExpect_eq_sum_smul p fun a ↦
    actionFeasibilitySet_nonempty E f s a

theorem convex_stateFeasibilitySet [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    Convex ℝ (stateFeasibilitySet E f s) :=
  (stateFeasibilitySet_rec_and_convex E f s).1

theorem convex_actionFeasibilitySet [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    Convex ℝ (actionFeasibilitySet E f s a) := by
  rw [actionFeasibilitySet_eq_pmfSetExpect]
  exact pmfSetExpect_convex (E.trans s a) fun s' _ ↦
    (convex_singleton _).add (convex_stateFeasibilitySet E f s'.1)

/-- Inclusion $\mathcal{V}^{\mathcal{R}}(s) \subseteq \mathcal{V}(s)$ (`MAIN.tex`
lines 293–294). -/
theorem refStateSimplex_subset_stateFeasibilitySet {E : Environment S A} {ι : Type*}
    [Finite S] [Finite A] (R : ι → MarkovPolicy E) (f : EvalFn E d) (s : S) :
    refStateSimplex R f s ⊆ stateFeasibilitySet E f s := by
  rw [refStateSimplex_def]
  refine convexHull_min ?_ (convex_stateFeasibilitySet E f s)
  rintro _ ⟨i, rfl⟩; exact markovStateVal_mem_stateFeasibilitySet (R i) f s

/-- Inclusion $\mathcal{Q}^{\mathcal{R}}(s, a) \subseteq \mathcal{Q}(s, a)$ (`MAIN.tex`
lines 293–294). -/
theorem refActionSimplex_subset_actionFeasibilitySet {E : Environment S A} {ι : Type*}
    [Finite S] [Finite A] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    refActionSimplex R f s a ⊆ actionFeasibilitySet E f s a := by
  rw [refActionSimplex_def]
  refine convexHull_min ?_ (convex_actionFeasibilitySet E f s a)
  rintro _ ⟨i, rfl⟩; exact markovActionVal_mem_actionFeasibilitySet (R i) f s a

end FeasibilityDefs

/-! ### Algorithm 1: Aspiration Propagation Scheme and Reference-Simplex Instantiation -/

section AspirationPropagation

variable {S A : Type*} {E : Environment S A} {d : ℕ}

/-- An aspiration propagation scheme implementing Algorithm 1 (`\label{alg:generalaspset}`,
`MAIN.tex` lines 226–242) over state and action feasibility envelopes `(V_env, Q_env)`. -/
structure AspirationPropagationScheme (E : Environment S A) (f : EvalFn E d)
    (V_env : S → Set (EuclideanSpace ℝ (Fin d)))
    (Q_env : E.NonTerminal → A → Set (EuclideanSpace ℝ (Fin d))) where
  /-- Terminal envelope condition: feasible aspirations at terminal states lie in `{0}`. -/
  term_subset_zero : ∀ {s : S}, s ∈ E.termStates → V_env s ⊆ {0}
  /-- Line 2 of `FulfillStateAspiration`: action distribution `p : PMF A` for state-to-action
  aspiration propagation. -/
  stateActDist : (s : E.NonTerminal) →
    {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env s.1} → PMF A
  /-- Line 2 of `FulfillStateAspiration`: propagated nonempty action-aspirations
  $\mathcal{E}_a \subseteq Q_{\mathrm{env}}(s, a)$. -/
  stateToAction : (s : E.NonTerminal) →
    {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env s.1} →
    (a : A) → {Y : Set (EuclideanSpace ℝ (Fin d)) // Y.Nonempty ∧ Y ⊆ Q_env s a}
  /-- Expectation inclusion $\mathbb{E}_{a \sim p}[\mathcal{E}_a] \subseteq \mathcal{E}$. -/
  stateToAction_expect_subset : ∀ (s : E.NonTerminal)
    (X : {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env s.1}),
    pmfSetExpect (stateActDist s X) (fun a ↦ (stateToAction s X a).1) ⊆ X.1
  /-- Line 7 of `FulfillActionAspiration`: propagated nonempty successor state-aspirations
  $\mathcal{E}_{s'} \subseteq V_{\mathrm{env}}(s')$. -/
  actionToState : (s : E.NonTerminal) → (a : A) →
    {Y : Set (EuclideanSpace ℝ (Fin d)) // Y.Nonempty ∧ Y ⊆ Q_env s a} →
    (s' : E.NonInitial) → {Z : Set (EuclideanSpace ℝ (Fin d)) // Z.Nonempty ∧ Z ⊆ V_env s'.1}
  /-- Expectation inclusion
  $\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[f(s, a, s') + \mathcal{E}_{s'}] \subseteq
  \mathcal{E}_a$. -/
  actionToState_expect_subset : ∀ (s : E.NonTerminal) (a : A)
    (Y : {Y : Set (EuclideanSpace ℝ (Fin d)) // Y.Nonempty ∧ Y ⊆ Q_env s a}),
    pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + (actionToState s a Y s').1) ⊆ Y.1

/-- Bounded state-action history memory type for Algorithm 1: histories of transitions `(u, a)` of
length at most `E.maxStepsToTerm E.initState`, which is finite whenever `S` and `A` are finite. -/
abbrev PropagationHistory [Finite S] (E : Environment S A) : Type _ :=
  (k : Fin (E.maxStepsToTerm E.initState + 1)) × (Fin k.1 → E.NonTerminal × A)

private noncomputable def traceStep {f : EvalFn E d}
    {V_env : S → Set (EuclideanSpace ℝ (Fin d))}
    {Q_env : E.NonTerminal → A → Set (EuclideanSpace ℝ (Fin d))}
    (scheme : AspirationPropagationScheme E f V_env Q_env)
    (prev : E.NonTerminal × A)
    (optX : Option {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env prev.1.1})
    (s : S) : Option {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env s} := by
  classical
  exact match optX with
    | none => none
    | some X_prev =>
      if hs : s ≠ E.initState then
        let Y := scheme.stateToAction prev.1 X_prev prev.2
        let Z := scheme.actionToState prev.1 prev.2 Y ⟨s, hs⟩
        some ⟨Z.1, Z.2.1, Z.2.2⟩
      else none

private noncomputable def traceAspiration {f : EvalFn E d}
    {V_env : S → Set (EuclideanSpace ℝ (Fin d))}
    {Q_env : E.NonTerminal → A → Set (EuclideanSpace ℝ (Fin d))}
    (scheme : AspirationPropagationScheme E f V_env Q_env)
    (E₀ : Set (EuclideanSpace ℝ (Fin d))) (hE₀_ne : E₀.Nonempty)
    (hE₀_sub : E₀ ⊆ V_env E.initState) :
    ∀ {n : ℕ}, (Fin n → E.NonTerminal × A) → (s : S) →
      Option {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env s}
  | 0, _, s => by
    classical
    exact if h : s = E.initState then some ⟨E₀, hE₀_ne, h ▸ hE₀_sub⟩ else none
  | n + 1, hist, s =>
    traceStep scheme (hist (Fin.last n))
      (traceAspiration scheme E₀ hE₀_ne hE₀_sub (Fin.init hist) (hist (Fin.last n)).1.1) s

private lemma traceAspiration_snoc {f : EvalFn E d}
    {V_env : S → Set (EuclideanSpace ℝ (Fin d))}
    {Q_env : E.NonTerminal → A → Set (EuclideanSpace ℝ (Fin d))}
    (scheme : AspirationPropagationScheme E f V_env Q_env)
    (E₀ : Set (EuclideanSpace ℝ (Fin d))) (hE₀_ne : E₀.Nonempty)
    (hE₀_sub : E₀ ⊆ V_env E.initState) {n : ℕ}
    (hist : Fin n → E.NonTerminal × A) (sa : E.NonTerminal × A) (s : S) :
    traceAspiration scheme E₀ hE₀_ne hE₀_sub (Fin.snoc hist sa) s =
      traceStep scheme sa (traceAspiration scheme E₀ hE₀_ne hE₀_sub hist sa.1.1) s := by
  dsimp only [traceAspiration]
  rw [Fin.init_snoc, Fin.snoc_last]

private noncomputable def appendHistory [Finite S] {E : Environment S A}
    (m : PropagationHistory E) (sa : E.NonTerminal × A) : PropagationHistory E :=
  if hlt : m.1.1 < E.maxStepsToTerm E.initState then
    ⟨⟨m.1.1 + 1, Nat.succ_lt_succ hlt⟩, Fin.snoc m.2 sa⟩
  else m

/-- Finite-memory policy $\pi \in \Pi_{\mathcal{M}}$ induced by an `AspirationPropagationScheme`
and feasible initial aspiration `E₀` (`MAIN.tex` lines 250–251). -/
noncomputable def AspirationPropagationScheme.toPolicy [Finite S] [Nonempty A]
    {f : EvalFn E d} {V_env : S → Set (EuclideanSpace ℝ (Fin d))}
    {Q_env : E.NonTerminal → A → Set (EuclideanSpace ℝ (Fin d))}
    (scheme : AspirationPropagationScheme E f V_env Q_env)
    (E₀ : Set (EuclideanSpace ℝ (Fin d))) (hE₀_ne : E₀.Nonempty)
    (hE₀_sub : E₀ ⊆ V_env E.initState) :
    MemoryPolicy E (PropagationHistory E) where
  initMem := ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩
  act m s := by
    classical
    exact match traceAspiration scheme E₀ hE₀_ne hE₀_sub m.2 s.1 with
      | some X => (scheme.stateActDist s X).map fun a ↦ (a, appendHistory m (s, a))
      | none => PMF.pure (Classical.arbitrary A, m)

/-- Correctness of Algorithm 1 (`MAIN.tex` lines 263–266): for any valid
`AspirationPropagationScheme`, the induced finite-memory policy maintains the aspiration inclusion
invariant across all reachable histories and fulfills `E₀`. -/
theorem fulfillsAspiration_of_propagationScheme [Finite S] [Finite A] [Nonempty A]
    {f : EvalFn E d} {V_env : S → Set (EuclideanSpace ℝ (Fin d))}
    {Q_env : E.NonTerminal → A → Set (EuclideanSpace ℝ (Fin d))}
    (scheme : AspirationPropagationScheme E f V_env Q_env)
    {E₀ : Set (EuclideanSpace ℝ (Fin d))} (hE₀_ne : E₀.Nonempty)
    (hE₀_sub : E₀ ⊆ V_env E.initState) :
    FulfillsAspiration (scheme.toPolicy E₀ hE₀_ne hE₀_sub) f E₀ := by
  set π := scheme.toPolicy E₀ hE₀_ne hE₀_sub
  have hinv : ∀ (s : S) (m : PropagationHistory E)
      (X : {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env s}),
      m.1.1 + E.maxStepsToTerm s ≤ E.maxStepsToTerm E.initState →
      traceAspiration scheme E₀ hE₀_ne hE₀_sub m.2 s = some X →
      stateVal π f m s ∈ X.1 := fun s ↦
    E.wellFounded_inv_step.induction
      (C := fun u ↦ ∀ (m : PropagationHistory E)
        (X : {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env u}),
        m.1.1 + E.maxStepsToTerm u ≤ E.maxStepsToTerm E.initState →
        traceAspiration scheme E₀ hE₀_ne hE₀_sub m.2 u = some X →
        stateVal π f m u ∈ X.1)
      s fun u ih m X hlen htr ↦ by
        by_cases hu : u ∈ E.termStates
        · rw [stateVal_of_mem_termStates π f m hu]
          obtain ⟨x, hx⟩ := X.2.1
          exact (mem_singleton_iff.mp (scheme.term_subset_zero hu (X.2.2 hx))) ▸ hx
        · have h1 : 1 ≤ E.maxStepsToTerm u := E.one_le_maxStepsToTerm_of_notMem hu
          have hlt_len : m.1.1 < E.maxStepsToTerm E.initState := by omega
          rw [stateVal_eq_expect_actionVal π f m ⟨u, hu⟩]
          have hact : π.act m ⟨u, hu⟩ =
              (scheme.stateActDist ⟨u, hu⟩ X).map fun a ↦ (a, appendHistory m (⟨u, hu⟩, a)) := by
            dsimp only [π, AspirationPropagationScheme.toPolicy]; rw [htr]
          rw [hact, pmfExpect_map]
          refine scheme.stateToAction_expect_subset ⟨u, hu⟩ X
            (pmfExpect_mem_pmfSetExpect fun a _ ↦ ?_)
          rw [actionVal_eq_expect_stateVal]
          refine scheme.actionToState_expect_subset ⟨u, hu⟩ a
            (scheme.stateToAction ⟨u, hu⟩ X a) (pmfExpect_mem_pmfSetExpect fun s' hs' ↦ ?_)
          refine add_mem_add (mem_singleton _) ?_
          have hstep : E.Step u s'.1 := E.step_of_trans_ne_zero ⟨u, hu⟩ a s' hs'
          have hlt_step : E.maxStepsToTerm s'.1 < E.maxStepsToTerm u :=
            E.lt_maxStepsToTerm_of_step hstep
          have happ_eq : appendHistory m (⟨u, hu⟩, a) =
              ⟨⟨m.1.1 + 1, Nat.succ_lt_succ hlt_len⟩, Fin.snoc m.2 (⟨u, hu⟩, a)⟩ := by
            dsimp only [appendHistory]; exact dite_eq_left_of_eq_true (eq_true hlt_len)
          have happ_len : (appendHistory m (⟨u, hu⟩, a)).1.1 = m.1.1 + 1 := by rw [happ_eq]
          have happ_tr : traceAspiration scheme E₀ hE₀_ne hE₀_sub
              (appendHistory m (⟨u, hu⟩, a)).2 s'.1 =
              some ⟨(scheme.actionToState ⟨u, hu⟩ a (scheme.stateToAction ⟨u, hu⟩ X a) s').1,
                (scheme.actionToState ⟨u, hu⟩ a (scheme.stateToAction ⟨u, hu⟩ X a) s').2.1,
                (scheme.actionToState ⟨u, hu⟩ a (scheme.stateToAction ⟨u, hu⟩ X a) s').2.2⟩ := by
            rw [happ_eq, traceAspiration_snoc, htr]
            dsimp only [traceStep]
            exact dite_eq_left_of_eq_true (eq_true s'.2)
          exact ih s'.1 hstep (appendHistory m (⟨u, hu⟩, a)) _ (by omega) happ_tr
  rw [fulfillsAspiration_iff]
  have htr0 : traceAspiration scheme E₀ hE₀_ne hE₀_sub
      (Fin.elim0 : Fin 0 → E.NonTerminal × A) E.initState = some ⟨E₀, hE₀_ne, hE₀_sub⟩ := by
    simp [traceAspiration]
  exact hinv E.initState π.initMem ⟨E₀, hE₀_ne, hE₀_sub⟩
    (by simp [π, AspirationPropagationScheme.toPolicy]) htr0

private lemma nonempty_propagationScheme_of_rec
    {f : EvalFn E d} {V_env : S → Set (EuclideanSpace ℝ (Fin d))}
    {Q_env : E.NonTerminal → A → Set (EuclideanSpace ℝ (Fin d))}
    (hterm : ∀ {s : S}, s ∈ E.termStates → V_env s ⊆ {0})
    (hVne : ∀ s : S, (V_env s).Nonempty)
    (hQne : ∀ (s : E.NonTerminal) (a : A), (Q_env s a).Nonempty)
    (hS : ∀ s : E.NonTerminal, V_env s.1 ⊆ ⋃ p : PMF A, pmfSetExpect p (Q_env s))
    (hA : ∀ (s : E.NonTerminal) (a : A),
      Q_env s a ⊆ pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + V_env s'.1)) :
    Nonempty (AspirationPropagationScheme E f V_env Q_env) := by
  classical
  have hS2A : ∀ (s : E.NonTerminal)
      (X : {X : Set (EuclideanSpace ℝ (Fin d)) // X.Nonempty ∧ X ⊆ V_env s.1}),
      ∃ (p : PMF A)
        (Y : (a : A) → {Y : Set (EuclideanSpace ℝ (Fin d)) // Y.Nonempty ∧ Y ⊆ Q_env s a}),
        pmfSetExpect p (fun a ↦ (Y a).1) ⊆ X.1 := fun s X ↦ by
    obtain ⟨x, hxX⟩ := X.2.1
    have hxV := hS s (X.2.2 hxX)
    rw [mem_iUnion] at hxV
    obtain ⟨p, hp⟩ := hxV
    rw [mem_pmfSetExpect_iff] at hp
    obtain ⟨g, hg, rfl⟩ := hp
    let q_def : A → EuclideanSpace ℝ (Fin d) := fun a ↦
      if p a ≠ 0 then g a else (hQne s a).some
    refine ⟨p, fun a ↦ ⟨{q_def a}, singleton_nonempty _, singleton_subset_iff.mpr ?_⟩, ?_⟩
    · dsimp only [q_def]
      split_ifs with ha
      · exact hg a ha
      · exact (hQne s a).some_mem
    · rw [pmfSetExpect_singleton,
        pmfExpect_congr_support fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)]
      exact singleton_subset_iff.mpr hxX
  have hA2S : ∀ (s : E.NonTerminal) (a : A)
      (Y : {Y : Set (EuclideanSpace ℝ (Fin d)) // Y.Nonempty ∧ Y ⊆ Q_env s a}),
      ∃ Z : (s' : E.NonInitial) →
          {Z : Set (EuclideanSpace ℝ (Fin d)) // Z.Nonempty ∧ Z ⊆ V_env s'.1},
        pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + (Z s').1) ⊆ Y.1 := fun s a Y ↦ by
    obtain ⟨y, hyY⟩ := Y.2.1
    have hyQ := hA s a (Y.2.2 hyY)
    rw [mem_pmfSetExpect_iff] at hyQ
    obtain ⟨g, hg, rfl⟩ := hyQ
    have hex : ∀ s' : E.NonInitial, ∃ v ∈ V_env s'.1,
        E.trans s a s' ≠ 0 → g s' = f s a s' + v := fun s' ↦ by
      by_cases hs' : E.trans s a s' ≠ 0
      · obtain ⟨_, rfl, v, hv, hgv⟩ := hg s' hs'; exact ⟨v, hv, fun _ ↦ hgv.symm⟩
      · exact ⟨(hVne s'.1).some, (hVne s'.1).some_mem, fun h ↦ False.elim (hs' h)⟩
    choose v_s' hv_mem hv_eq using hex
    refine ⟨fun s' ↦ ⟨{v_s' s'}, singleton_nonempty _, singleton_subset_iff.mpr (hv_mem s')⟩, ?_⟩
    have hadd : (fun s' ↦ {f s a s'} + ({v_s' s'} : Set _)) = fun s' ↦ {f s a s' + v_s' s'} := by
      ext; simp
    rw [hadd, pmfSetExpect_singleton,
      pmfExpect_congr_support fun s' hs' ↦ (hv_eq s' hs').symm]
    exact singleton_subset_iff.mpr hyY
  choose stateDist stateMap hstate_sub using hS2A
  choose actMap hact_sub using hA2S
  exact ⟨⟨hterm, stateDist, stateMap, hstate_sub, actMap, hact_sub⟩⟩

/-- Existence of a valid `AspirationPropagationScheme` on the exact feasibility sets
`(stateFeasibilitySet E f, actionFeasibilitySet E f)` via Equations (4)–(5) (`MAIN.tex`
line 265). -/
theorem nonempty_feasibilityPropagationScheme [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) :
    Nonempty (AspirationPropagationScheme E f
      (stateFeasibilitySet E f) (actionFeasibilitySet E f)) :=
  nonempty_propagationScheme_of_rec
    (fun hs ↦ by rw [stateFeasibilitySet_of_mem_termStates E f hs])
    (stateFeasibilitySet_nonempty E f) (actionFeasibilitySet_nonempty E f)
    (fun s ↦ (stateFeasibilitySet_eq_iUnion_pmfSetExpect E f s).le)
    (fun s a ↦ (actionFeasibilitySet_eq_pmfSetExpect E f s a).le)

/-- Existence of a valid `AspirationPropagationScheme` on the reference simplices
`(refStateSimplex R f, refActionSimplex R f)` via Equations (6)–(7) (`MAIN.tex` lines 301–305). -/
theorem nonempty_refSimplexPropagationScheme {ι : Type*} [Finite S] [Finite A] [Nonempty ι]
    (R : ι → MarkovPolicy E) (f : EvalFn E d) :
    Nonempty (AspirationPropagationScheme E f (refStateSimplex R f) (refActionSimplex R f)) :=
  nonempty_propagationScheme_of_rec
    (fun hs ↦ by rw [refStateSimplex_of_mem_termStates R f hs])
    (refStateSimplex_nonempty R f) (refActionSimplex_nonempty R f)
    (refStateSimplex_subset_iUnion_pmfSetExpect R f)
    (refActionSimplex_subset_pmfSetExpect R f)

/-- Reference-simplex fulfillment guarantee (`MAIN.tex` lines 301–305): whenever `E₀` intersects
`refStateSimplex R f E.initState`, there exists a finite-memory policy fulfilling `E₀`. -/
theorem exists_memoryPolicy_fulfillsAspiration_of_refSimplex_inter_nonempty {ι : Type*}
    [Finite S] [Finite A] [Nonempty A] [Nonempty ι]
    (R : ι → MarkovPolicy E) (f : EvalFn E d) {E₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hinter : (refStateSimplex R f E.initState ∩ E₀).Nonempty) :
    ∃ (k : ℕ) (π : MemoryPolicy E (Fin (k + 1))), FulfillsAspiration π f E₀ := by
  obtain ⟨scheme⟩ := nonempty_refSimplexPropagationScheme R f
  let π₀ := scheme.toPolicy (refStateSimplex R f E.initState ∩ E₀) hinter inter_subset_left
  have hful₀ := fulfillsAspiration_of_propagationScheme scheme hinter inter_subset_left
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (PropagationHistory E)
  cases n with
  | zero => exact False.elim (Fin.elim0 (e π₀.initMem))
  | succ k =>
    refine ⟨k, π₀.mapEquiv e, ?_⟩
    rw [fulfillsAspiration_iff, MemoryPolicy.mapEquiv_initMem, stateVal_mapEquiv]
    exact (fulfillsAspiration_iff.mp hful₀).2

end AspirationPropagation

/-! ### Occupancy-Measure Markovian Reduction, Lemma 1, and Polytope Structure -/

section OccupancyAndLemma1

variable {S A : Type*} {E : Environment S A} {d : ℕ}

/-- Visit count of state-action pair `(u, a)` along a finite trajectory `h`. In an acyclic
environment, each state `u` is visited at most once along `h`. -/
noncomputable def TrajectoryFrom.visitCount {M : Type*}
    (u : E.NonTerminal) (a : A) : ∀ {m : M} {s : S}, TrajectoryFrom E M m s → ℝ
  | _, _, .terminal _ => 0
  | _, s, .step _ hs a' _ _ _ rest => by
    classical
    exact (if (⟨s, hs⟩ : E.NonTerminal) = u ∧ a' = a then 1 else 0) + rest.visitCount u a

/-- State-action occupancy measure $\eta^\pi_{m_0, s_0}(u, a)$ of policy `π` starting from
`(m₀, s₀)`, defined as the expected number of visits to `(u, a)` along `trajPMF π m₀ s₀`. -/
noncomputable def stateActionOccupancy {M : Type*} [Finite S] (π : MemoryPolicy E M)
    (m₀ : M) (s₀ : S) (u : E.NonTerminal) (a : A) : ℝ :=
  pmfExpect (trajPMF π m₀ s₀) (TrajectoryFrom.visitCount u a)

private lemma stateActionOccupancy_of_mem_termStates {M : Type*} [Finite S]
    (π : MemoryPolicy E M) (m : M) {s : S} (hs : s ∈ E.termStates) (u : E.NonTerminal) (a : A) :
    stateActionOccupancy π m s u a = 0 := by
  change pmfExpect (trajPMF π m s) _ = 0
  rw [trajPMF_of_mem_termStates π m hs, pmfExpect_pure]; rfl

private lemma stateActionOccupancy_nonneg {M : Type*} [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (m₀ : M) (s₀ : S) (u : E.NonTerminal) (a : A) :
    0 ≤ stateActionOccupancy π m₀ s₀ u a := by
  have hvisit_nn : ∀ {m : M} {s : S} (h : TrajectoryFrom E M m s), 0 ≤ h.visitCount u a := by
    intro m s h; induction h with
    | terminal _ => simp [TrajectoryFrom.visitCount]
    | step _ _ _ _ _ _ _ ih =>
      simp only [TrajectoryFrom.visitCount]; refine add_nonneg ?_ ih; split_ifs <;> norm_num
  let _ : Fintype (TrajectoryFrom E M m₀ s₀) := Fintype.ofFinite _
  change 0 ≤ pmfExpect (trajPMF π m₀ s₀) _
  rw [pmfExpect_apply_fintype]
  exact Finset.sum_nonneg fun h _ ↦ mul_nonneg ENNReal.toReal_nonneg (hvisit_nn h)

private lemma stateActionOccupancy_bellman {M : Type*} [Finite S] [Finite A] [Finite M]
    [DecidableEq E.NonTerminal] (π : MemoryPolicy E M) (m₀ : M) (s u : E.NonTerminal) (a : A) :
    stateActionOccupancy π m₀ s.1 u a =
      (if s = u then ((π.act m₀ s).map Prod.fst a).toReal else 0) +
        pmfExpect (π.act m₀ s) (fun am ↦
          pmfExpect (E.trans s am.1) (fun s' ↦ stateActionOccupancy π am.2 s'.1 u a)) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq A := Classical.decEq A
  dsimp only [stateActionOccupancy]
  rw [trajPMF_of_notMem_termStates, pmfExpect_bind]
  have hinner : ∀ am : A × M,
      pmfExpect ((pmfSupport (E.trans s am.1)).bind fun s' ↦
          (trajPMF π am.2 s'.1.1).map (TrajectoryFrom.step m₀ s.2 am.1 am.2 s'.1 s'.2))
        (TrajectoryFrom.visitCount u a) =
        (if s = u ∧ am.1 = a then (1 : ℝ) else 0) +
          pmfExpect (E.trans s am.1) (fun s' ↦
            pmfExpect (trajPMF π am.2 s'.1) (TrajectoryFrom.visitCount u a)) := fun am ↦ by
    rw [pmfExpect_bind]
    have hstep_eq : ∀ s' : {x : E.NonInitial // E.trans s am.1 x ≠ 0},
        pmfExpect ((trajPMF π am.2 s'.1.1).map (TrajectoryFrom.step m₀ s.2 am.1 am.2 s'.1 s'.2))
          (TrajectoryFrom.visitCount u a) =
          (if s = u ∧ am.1 = a then (1 : ℝ) else 0) +
            pmfExpect (trajPMF π am.2 s'.1.1) (TrajectoryFrom.visitCount u a) := fun s' ↦ by
      rw [pmfExpect_map]
      have hvc : (fun h ↦ (TrajectoryFrom.step m₀ s.2 am.1 am.2 s'.1 s'.2 h).visitCount u a) =
          fun h ↦ (if s = u ∧ am.1 = a then (1 : ℝ) else 0) + h.visitCount u a := by
        ext h; dsimp only [TrajectoryFrom.visitCount]
        congr 1; split_ifs <;> rfl
      rw [hvc, pmfExpect_add, pmfExpect_const]
    rw [pmfExpect_pmfSupport (E.trans s am.1) _
      (fun x ↦ (if s = u ∧ am.1 = a then (1 : ℝ) else 0) +
        pmfExpect (trajPMF π am.2 x.1) (TrajectoryFrom.visitCount u a))
      (fun x hx ↦ hstep_eq ⟨x, hx⟩), pmfExpect_add, pmfExpect_const]
  rw [pmfExpect_congr_support fun am _ ↦ hinner am, pmfExpect_add]
  congr 1
  by_cases hsu : s = u
  · subst hsu
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), pmfExpect_apply_fintype, PMF.map_apply,
      tsum_fintype]
    have htop : ∀ am ∈ (Finset.univ : Finset (A × M)),
        (if a = am.1 then π.act m₀ s am else 0) ≠ ⊤ := fun am _ ↦ by
      split_ifs <;> simp [(π.act m₀ s).apply_ne_top]
    rw [ENNReal.toReal_sum htop]
    refine Finset.sum_congr rfl fun am _ ↦ ?_
    simp only [true_and, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases ha : am.1 = a
    · simp [ha]
    · have ha' : a ≠ am.1 := fun h ↦ ha h.symm
      simp [ha, ha']
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hsu h), pmfExpect_apply_fintype]
    simp [hsu]

/-- Expected cumulative Delta equals the occupancy-weighted sum of expected one-step Deltas:
$V^\pi(m_0, s_0) = \sum_{u, a} \eta^\pi_{m_0, s_0}(u, a)\,\mathbb{E}_{s' \sim \mathcal{T}(u, a)}
[f(u, a, s')]$. -/
theorem stateVal_eq_sum_stateActionOccupancy {M : Type*} [Finite S] [Fintype A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d) (m₀ : M) (s₀ : S)
    [Fintype E.NonTerminal] :
    stateVal π f m₀ s₀ =
      ∑ u : E.NonTerminal, ∑ a : A,
        stateActionOccupancy π m₀ s₀ u a • pmfExpect (E.trans u a) (f u a) := by
  classical
  have hall : ∀ (w : S) (m : M), stateVal π f m w =
      ∑ u : E.NonTerminal, ∑ a : A,
        stateActionOccupancy π m w u a • pmfExpect (E.trans u a) (f u a) := fun w ↦
    E.wellFounded_inv_step.induction
      (C := fun z ↦ ∀ m : M, stateVal π f m z =
        ∑ u : E.NonTerminal, ∑ a : A,
          stateActionOccupancy π m z u a • pmfExpect (E.trans u a) (f u a))
      w fun z ih m ↦ by
        by_cases hz : z ∈ E.termStates
        · rw [stateVal_of_mem_termStates π f m hz]
          simp [stateActionOccupancy_of_mem_termStates π m hz]
        · let s : E.NonTerminal := ⟨z, hz⟩
          let _ : Fintype M := Fintype.ofFinite M
          let _ : Fintype E.NonInitial := Fintype.ofFinite E.NonInitial
          have hexp : ∀ am : A × M, actionVal π f s am.1 am.2 =
              pmfExpect (E.trans s am.1) (f s am.1) +
                pmfExpect (E.trans s am.1) (fun s' ↦
                  ∑ u : E.NonTerminal, ∑ a : A,
                    stateActionOccupancy π am.2 s'.1 u a • pmfExpect (E.trans u a) (f u a)) :=
            fun am ↦ by
              rw [actionVal_eq_expect_stateVal, ← pmfExpect_add]
              exact pmfExpect_congr_support fun s' hs' ↦ by
                rw [ih s'.1 (E.step_of_trans_ne_zero s am.1 s' hs') am.2]
          have hfst_eq : ∀ a : A, ((π.act m s).map Prod.fst a).toReal =
              ∑ m' : M, (π.act m s (a, m')).toReal := fun a ↦ by
            rw [PMF.map_apply, tsum_fintype]
            have htop : ∀ am ∈ (Finset.univ : Finset (A × M)),
                (if a = am.1 then π.act m s am else 0) ≠ ⊤ := fun am _ ↦ by
              split_ifs <;> simp [(π.act m s).apply_ne_top]
            rw [ENNReal.toReal_sum htop, Fintype.sum_prod_type, Finset.sum_eq_single a]
            · simp
            · exact fun b _ hb ↦ by simp [hb.symm]
            · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
          rw [stateVal_eq_expect_actionVal π f m s, pmfExpect_congr_support fun am _ ↦ hexp am,
            pmfExpect_add]
          have hbell : ∀ u a, stateActionOccupancy π m z u a =
              (if s = u then ((π.act m s).map Prod.fst a).toReal else 0) +
                pmfExpect (π.act m s) (fun am ↦
                  pmfExpect (E.trans s am.1) (fun s' ↦ stateActionOccupancy π am.2 s'.1 u a)) :=
            stateActionOccupancy_bellman π m s
          simp_rw [hbell, add_smul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single s]
            · simp only [↓reduceIte, hfst_eq, pmfExpect_apply_fintype, Fintype.sum_prod_type,
                Finset.sum_smul]
            · intro u _ hu
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              have hne : s ≠ u := hu.symm
              simp [hne]
            · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
          · let g : E.NonTerminal → A → EuclideanSpace ℝ (Fin d) :=
              fun u a ↦ pmfExpect (E.trans u a) (f u a)
            change pmfExpect (π.act m s) (fun am ↦ pmfExpect (E.trans s am.1) (fun s' ↦
              ∑ u : E.NonTerminal, ∑ a : A, stateActionOccupancy π am.2 s'.1 u a • g u a)) =
              ∑ u : E.NonTerminal, ∑ a : A,
                (pmfExpect (π.act m s) (fun am ↦ pmfExpect (E.trans s am.1) (fun s' ↦
                  stateActionOccupancy π am.2 s'.1 u a))) • g u a
            simp only [pmfExpect_apply_fintype, Finset.smul_sum, Finset.sum_smul, Finset.mul_sum,
              smul_smul, smul_eq_mul]
            calc
              ∑ am : A × M, ∑ s' : E.NonInitial, ∑ u : E.NonTerminal, ∑ a : A,
                  ((π.act m s am).toReal * ((E.trans s am.1 s').toReal *
                    stateActionOccupancy π am.2 s'.1 u a)) • g u a
                = ∑ am : A × M, ∑ u : E.NonTerminal, ∑ a : A, ∑ s' : E.NonInitial,
                    ((π.act m s am).toReal * ((E.trans s am.1 s').toReal *
                      stateActionOccupancy π am.2 s'.1 u a)) • g u a :=
                  Finset.sum_congr rfl fun am _ ↦ by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
              _ = ∑ u : E.NonTerminal, ∑ a : A, ∑ am : A × M, ∑ s' : E.NonInitial,
                    ((π.act m s am).toReal * ((E.trans s am.1 s').toReal *
                      stateActionOccupancy π am.2 s'.1 u a)) • g u a := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  exact hall s₀ m₀

private lemma sum_stateActionOccupancy_eq_inflow {M : Type*} [Finite S] [Fintype A] [Finite M]
    [DecidableEq S] [Fintype E.NonTerminal]
    (π : MemoryPolicy E M) (m₀ : M) (s₀ : S) (u : E.NonTerminal) :
    ∑ a : A, stateActionOccupancy π m₀ s₀ u a =
      (if s₀ = u.1 then 1 else 0) +
        ∑ v : E.NonTerminal, ∑ b : A,
          stateActionOccupancy π m₀ s₀ v b *
            (if hu : u.1 ≠ E.initState then (E.trans v b ⟨u.1, hu⟩).toReal else 0) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype E.NonInitial := Fintype.ofFinite E.NonInitial
  let trU : E.NonTerminal → A → ℝ := fun v b ↦
    if hu : u.1 ≠ E.initState then (E.trans v b ⟨u.1, hu⟩).toReal else 0
  change _ = (if s₀ = u.1 then 1 else 0) + ∑ v, ∑ b, stateActionOccupancy π m₀ s₀ v b * trU v b
  have hall : ∀ (w : S) (m : M),
      ∑ a : A, stateActionOccupancy π m w u a =
        (if w = u.1 then 1 else 0) +
          ∑ v : E.NonTerminal, ∑ b : A, stateActionOccupancy π m w v b * trU v b := fun w ↦
    E.wellFounded_inv_step.induction
      (C := fun z ↦ ∀ m : M, ∑ a : A, stateActionOccupancy π m z u a =
        (if z = u.1 then 1 else 0) +
          ∑ v : E.NonTerminal, ∑ b : A, stateActionOccupancy π m z v b * trU v b)
      w fun z ih m ↦ by
        by_cases hz : z ∈ E.termStates
        · have hne : z ≠ u.1 := fun h ↦ u.2 (h ▸ hz)
          simp [hne, stateActionOccupancy_of_mem_termStates π m hz]
        · let s : E.NonTerminal := ⟨z, hz⟩
          have hbell : ∀ v b, stateActionOccupancy π m z v b =
              (if s = v then ((π.act m s).map Prod.fst b).toReal else 0) +
                pmfExpect (π.act m s) (fun am ↦
                  pmfExpect (E.trans s am.1) (fun s' ↦ stateActionOccupancy π am.2 s'.1 v b)) :=
            stateActionOccupancy_bellman π m s
          simp_rw [hbell]
          rw [Finset.sum_add_distrib]
          have hfst_sum : ∑ a : A, (if s = u then ((π.act m s).map Prod.fst a).toReal else 0) =
              if z = u.1 then 1 else 0 := by
            by_cases hsu : s = u
            · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (congrArg Subtype.val hsu))]
              simp only [hsu, ↓reduceIte]
              have h1 : ∑ a : A, (π.act m u).map Prod.fst a = 1 := by
                simpa [tsum_fintype] using ((π.act m u).map Prod.fst).tsum_coe
              have htop : ∀ a ∈ (Finset.univ : Finset A), (π.act m u).map Prod.fst a ≠ ⊤ :=
                fun a _ ↦ ((π.act m u).map Prod.fst).apply_ne_top a
              have htr := (ENNReal.toReal_sum htop).symm
              rwa [h1, ENNReal.toReal_one] at htr
            · have hzu : z ≠ u.1 := fun h ↦ hsu (Subtype.ext h)
              simp [hsu, hzu]
          rw [hfst_sum]
          congr 1
          have hlhs : ∑ a : A, pmfExpect (π.act m s) (fun am ↦
              pmfExpect (E.trans s am.1) (fun s' ↦ stateActionOccupancy π am.2 s'.1 u a)) =
              pmfExpect (π.act m s) (fun am ↦
                pmfExpect (E.trans s am.1) (fun s' ↦
                  (if s'.1 = u.1 then 1 else 0) +
                    ∑ v : E.NonTerminal, ∑ b : A,
                      stateActionOccupancy π am.2 s'.1 v b * trU v b)) := by
            simp only [pmfExpect_apply_fintype, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun am _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            by_cases hs' : E.trans s am.1 s' = 0
            · simp [hs']
            · rw [← Finset.mul_sum, ← Finset.mul_sum,
                ih s'.1 (E.step_of_trans_ne_zero s am.1 s' hs') am.2]
          rw [hlhs]
          simp only [add_mul, Finset.sum_add_distrib]
          let g1 : A × M → ℝ := fun am ↦
            pmfExpect (E.trans s am.1) (fun s' : E.NonInitial ↦ if s'.1 = u.1 then (1 : ℝ) else 0)
          let g2 : A × M → ℝ := fun am ↦
            pmfExpect (E.trans s am.1) (fun s' ↦
              ∑ v : E.NonTerminal, ∑ b : A, stateActionOccupancy π am.2 s'.1 v b * trU v b)
          rw [pmfExpect_congr_support (g₂ := fun am ↦ g1 am + g2 am)
            (fun am _ ↦ pmfExpect_add _ _ _), pmfExpect_add]
          congr 1
          · rw [Finset.sum_eq_single s]
            · simp only [g1, ↓reduceIte, pmfExpect_apply_fintype, smul_eq_mul]
              have hfst_eq : ∀ b : A, ((π.act m s).map Prod.fst b).toReal =
                  ∑ m' : M, (π.act m s (b, m')).toReal := fun b ↦ by
                rw [PMF.map_apply, tsum_fintype]
                have htop : ∀ am ∈ (Finset.univ : Finset (A × M)),
                    (if b = am.1 then π.act m s am else 0) ≠ ⊤ := fun am _ ↦ by
                  split_ifs <;> simp [(π.act m s).apply_ne_top]
                rw [ENNReal.toReal_sum htop, Fintype.sum_prod_type, Finset.sum_eq_single b]
                · simp
                · exact fun c _ hc ↦ by simp [hc.symm]
                · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
              simp_rw [hfst_eq, Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
              congr 1
              by_cases hu : u.1 ≠ E.initState
              · have htrU : trU s b = (E.trans s b ⟨u.1, hu⟩).toReal :=
                  dite_eq_left_of_eq_true (eq_true hu)
                rw [htrU, Finset.sum_eq_single ⟨u.1, hu⟩]
                · simp
                · intro s' _ hs'
                  have hne : s'.1 ≠ u.1 := fun h ↦ hs' (Subtype.ext h)
                  simp [hne]
                · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
              · have htrU : trU s b = 0 := dite_eq_right_of_eq_false (eq_false hu)
                push Not at hu
                rw [htrU]
                refine Finset.sum_eq_zero fun s' _ ↦ ?_
                have hne : s'.1 ≠ u.1 := fun h ↦ s'.2 (h.trans hu)
                simp [hne]
            · intro v _ hv
              have hne : s ≠ v := hv.symm
              simp [hne]
            · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
          · simp only [g2, pmfExpect_apply_fintype, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            calc
              ∑ am : A × M, ∑ s' : E.NonInitial, ∑ v : E.NonTerminal, ∑ b : A,
                  (π.act m s am).toReal *
                    ((E.trans s am.1 s').toReal * (stateActionOccupancy π am.2 s'.1 v b * trU v b))
                = ∑ am : A × M, ∑ v : E.NonTerminal, ∑ s' : E.NonInitial, ∑ b : A,
                    (π.act m s am).toReal * ((E.trans s am.1 s').toReal *
                      stateActionOccupancy π am.2 s'.1 v b) * trU v b :=
                  Finset.sum_congr rfl fun am _ ↦ by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun s' _ ↦
                      Finset.sum_congr rfl fun b _ ↦ by ring
              _ = ∑ v : E.NonTerminal, ∑ am : A × M, ∑ b : A, ∑ s' : E.NonInitial,
                    (π.act m s am).toReal * ((E.trans s am.1 s').toReal *
                      stateActionOccupancy π am.2 s'.1 v b) * trU v b := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun am _ ↦
                    Finset.sum_comm
              _ = ∑ v : E.NonTerminal, ∑ b : A, ∑ am : A × M, ∑ s' : E.NonInitial,
                    (π.act m s am).toReal * ((E.trans s am.1 s').toReal *
                      stateActionOccupancy π am.2 s'.1 v b) * trU v b :=
                  Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  exact hall s₀ m₀

/-- Feinberg–Sonin occupancy-measure Markovian reduction (`MAIN.tex` lines 313–314): every
memory-based policy `π` admits a Markovian policy `π' : MarkovPolicy E` with identical
state-action occupancy measure from `s₀` and identical expected Total
`markovStateVal π' f s₀ = stateVal π f m₀ s₀`. -/
theorem exists_markovPolicy_same_occupancy_and_stateVal {M : Type*}
    [Finite S] [Finite A] [Finite M] [Nonempty A]
    (π : MemoryPolicy E M) (f : EvalFn E d) (m₀ : M) (s₀ : S) :
    ∃ π' : MarkovPolicy E,
      (∀ u a, stateActionOccupancy π'.toMemoryPolicy () s₀ u a =
        stateActionOccupancy π m₀ s₀ u a) ∧
      markovStateVal π' f s₀ = stateVal π f m₀ s₀ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype E.NonTerminal := Fintype.ofFinite E.NonTerminal
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let tot : E.NonTerminal → ℝ := fun u ↦ ∑ a : A, stateActionOccupancy π m₀ s₀ u a
  let π' : MarkovPolicy E := fun u ↦
    if hpos : 0 < tot u then
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (stateActionOccupancy π m₀ s₀ u a / tot u)) (by
        have hnn : ∀ a : A, 0 ≤ stateActionOccupancy π m₀ s₀ u a / tot u := fun a ↦
          div_nonneg (stateActionOccupancy_nonneg π m₀ s₀ u a) hpos.le
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a, ← Finset.sum_div,
          div_self hpos.ne', ENNReal.ofReal_one])
    else PMF.pure a₀
  have hπ'_mul : ∀ (u : E.NonTerminal) (a : A),
      tot u * (π' u a).toReal = stateActionOccupancy π m₀ s₀ u a := fun u a ↦ by
    by_cases hpos : 0 < tot u
    · simp only [π', hpos, ↓reduceDIte, PMF.ofFintype_apply]
      rw [ENNReal.toReal_ofReal (div_nonneg (stateActionOccupancy_nonneg π m₀ s₀ u a) hpos.le),
        mul_div_cancel₀ _ hpos.ne']
    · have htot0 : tot u = 0 := le_antisymm (not_lt.mp hpos)
        (Finset.sum_nonneg fun b _ ↦ stateActionOccupancy_nonneg π m₀ s₀ u b)
      have ha0 : stateActionOccupancy π m₀ s₀ u a = 0 :=
        le_antisymm ((Finset.single_le_sum (fun b _ ↦ stateActionOccupancy_nonneg π m₀ s₀ u b)
          (Finset.mem_univ a)).trans htot0.le) (stateActionOccupancy_nonneg π m₀ s₀ u a)
      rw [htot0, ha0, zero_mul]
  have hmarkov_prop : ∀ (u : E.NonTerminal) (a : A) (x : S),
      stateActionOccupancy π'.toMemoryPolicy () x u a =
        (∑ b : A, stateActionOccupancy π'.toMemoryPolicy () x u b) * (π' u a).toReal :=
    fun u a x ↦
      E.wellFounded_inv_step.induction
        (C := fun y ↦ stateActionOccupancy π'.toMemoryPolicy () y u a =
          (∑ b : A, stateActionOccupancy π'.toMemoryPolicy () y u b) * (π' u a).toReal)
        x fun y ihy ↦ by
          by_cases hy : y ∈ E.termStates
          · simp [stateActionOccupancy_of_mem_termStates _ () hy]
          · let sy : E.NonTerminal := ⟨y, hy⟩
            have hfst : ∀ b : A, (π'.toMemoryPolicy.act () sy).map Prod.fst b = π' sy b :=
              fun b ↦ by simp [MarkovPolicy.toMemoryPolicy_act, PMF.map_comp, Function.comp_def]
            have hbell : ∀ b : A, stateActionOccupancy π'.toMemoryPolicy () y u b =
                (if sy = u then ((π'.toMemoryPolicy.act () sy).map Prod.fst b).toReal else 0) +
                  pmfExpect (π'.toMemoryPolicy.act () sy) (fun am ↦
                    pmfExpect (E.trans sy am.1) (fun s' ↦
                      stateActionOccupancy π'.toMemoryPolicy am.2 s'.1 u b)) :=
              stateActionOccupancy_bellman π'.toMemoryPolicy () sy u
            simp_rw [hbell, hfst]
            rw [Finset.sum_add_distrib, add_mul]
            congr 1
            · by_cases hsy : sy = u
              · subst hsy
                simp only [↓reduceIte]
                have h1 : ∑ b : A, π' sy b = 1 := by simpa [tsum_fintype] using (π' sy).tsum_coe
                have htop : ∀ b ∈ (Finset.univ : Finset A), π' sy b ≠ ⊤ :=
                  fun b _ ↦ (π' sy).apply_ne_top b
                have htr := (ENNReal.toReal_sum htop).symm
                rw [h1, ENNReal.toReal_one] at htr
                rw [htr, one_mul]
              · simp [hsy]
            · let _ : Fintype E.NonInitial := Fintype.ofFinite E.NonInitial
              have hexp_map : ∀ g : A × Unit → ℝ,
                  pmfExpect (π'.toMemoryPolicy.act () sy) g =
                    pmfExpect (π' sy) (fun c ↦ g (c, ())) := fun g ↦ by
                rw [MarkovPolicy.toMemoryPolicy_act, pmfExpect_map]
              simp_rw [hexp_map]
              simp only [pmfExpect_apply_fintype, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
              calc
                ∑ c : A, ∑ s' : E.NonInitial,
                    (π' sy c).toReal * ((E.trans sy c s').toReal *
                      stateActionOccupancy π'.toMemoryPolicy () s'.1 u a)
                  = ∑ c : A, ∑ s' : E.NonInitial, ∑ b : A,
                      (π' sy c).toReal * ((E.trans sy c s').toReal *
                        stateActionOccupancy π'.toMemoryPolicy () s'.1 u b) * (π' u a).toReal :=
                    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
                      by_cases hs' : E.trans sy c s' = 0
                      · simp [hs']
                      · rw [ihy s'.1 (E.step_of_trans_ne_zero sy c s' hs'),
                          Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                        exact Finset.sum_congr rfl fun b _ ↦ by ring
                _ = ∑ c : A, ∑ b : A, ∑ s' : E.NonInitial,
                      (π' sy c).toReal * ((E.trans sy c s').toReal *
                        stateActionOccupancy π'.toMemoryPolicy () s'.1 u b) * (π' u a).toReal :=
                    Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
                _ = ∑ b : A, ∑ c : A, ∑ s' : E.NonInitial,
                      (π' sy c).toReal * ((E.trans sy c s').toReal *
                        stateActionOccupancy π'.toMemoryPolicy () s'.1 u b) * (π' u a).toReal :=
                    Finset.sum_comm
  have hocc : ∀ w : S, ∀ (hw : w ∉ E.termStates) (a : A),
      stateActionOccupancy π'.toMemoryPolicy () s₀ ⟨w, hw⟩ a =
        stateActionOccupancy π m₀ s₀ ⟨w, hw⟩ a := fun w ↦
    E.wellFounded_step.induction
      (C := fun z ↦ ∀ (hz : z ∉ E.termStates) (a : A),
        stateActionOccupancy π'.toMemoryPolicy () s₀ ⟨z, hz⟩ a =
          stateActionOccupancy π m₀ s₀ ⟨z, hz⟩ a)
      w fun z ih hz a ↦ by
        let u : E.NonTerminal := ⟨z, hz⟩
        have hsum_eq : ∑ b : A, stateActionOccupancy π'.toMemoryPolicy () s₀ u b = tot u := by
          dsimp only [tot]
          rw [sum_stateActionOccupancy_eq_inflow π'.toMemoryPolicy () s₀ u,
            sum_stateActionOccupancy_eq_inflow π m₀ s₀ u]
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hu : u.1 ≠ E.initState
          · rw [dite_eq_left_of_eq_true (eq_true hu)]
            by_cases htr : E.trans v b ⟨u.1, hu⟩ = 0
            · rw [htr, ENNReal.toReal_zero, mul_zero, mul_zero]
            · rw [ih v.1 (E.step_of_trans_ne_zero v b ⟨u.1, hu⟩ htr) v.2 b]
          · rw [dite_eq_right_of_eq_false (eq_false hu), mul_zero, mul_zero]
        rw [hmarkov_prop u a s₀, hsum_eq, hπ'_mul]
  refine ⟨π', fun u a ↦ hocc u.1 u.2 a, ?_⟩
  rw [markovStateVal_def, stateVal_eq_sum_stateActionOccupancy,
    stateVal_eq_sum_stateActionOccupancy]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hocc u.1 u.2 a]

/-- Markovian sufficiency (`MAIN.tex` line 314):
$\mathcal{V}(s) = \{V^\pi(s) \mid \pi \in \Pi^0\}$. -/
theorem stateFeasibilitySet_eq_range_markovStateVal [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    stateFeasibilitySet E f s = Set.range fun π : MarkovPolicy E ↦ markovStateVal π f s := by
  refine Subset.antisymm (fun v ⟨k, π, m, hv⟩ ↦ ?_)
    (by rintro _ ⟨π, rfl⟩; exact markovStateVal_mem_stateFeasibilitySet π f s)
  obtain ⟨π', _, hval⟩ := exists_markovPolicy_same_occupancy_and_stateVal π f m s
  exact ⟨π', hval.trans hv⟩

private noncomputable def chooseMaxAction [Finite A] [Nonempty A]
    (y : EuclideanSpace ℝ (Fin d)) (q : A → EuclideanSpace ℝ (Fin d)) : A := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact (Finset.exists_max_image Finset.univ (fun a ↦ ⟪y, q a⟫) Finset.univ_nonempty).choose

private lemma le_chooseMaxAction [Finite A] [Nonempty A]
    (y : EuclideanSpace ℝ (Fin d)) (q : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    ⟪y, q a⟫ ≤ ⟪y, q (chooseMaxAction y q)⟫ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact (Finset.exists_max_image Finset.univ (fun b ↦ ⟪y, q b⟫)
    Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

private noncomputable def directionalStep [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (y : EuclideanSpace ℝ (Fin d))
    (u : S) (rec : ∀ w : S, E.Step u w → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hu : u ∈ E.termStates then 0
  else
    let q : A → EuclideanSpace ℝ (Fin d) := fun a ↦
      pmfExpect (E.trans ⟨u, hu⟩ a) fun s' ↦
        f ⟨u, hu⟩ a s' +
          if htr : E.trans ⟨u, hu⟩ a s' ≠ 0 then
            rec s'.1 (E.step_of_trans_ne_zero ⟨u, hu⟩ a s' htr)
          else 0
    q (chooseMaxAction y q)

private noncomputable def directionalValAux [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (y : EuclideanSpace ℝ (Fin d)) :
    S → EuclideanSpace ℝ (Fin d) :=
  E.wellFounded_inv_step.fix (directionalStep E f y)

/-- Directional pure maximizing policy $\pi_y \in \Pi^p$ maximizing $\langle y, V^\pi(s) \rangle$
simultaneously at all states $s \in \mathcal{S}$, constructed by backwards induction along
`E.wellFounded_inv_step`. -/
noncomputable def directionalPurePolicy [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (y : EuclideanSpace ℝ (Fin d)) :
    PureMarkovPolicy E :=
  fun s ↦ chooseMaxAction y fun a ↦
    pmfExpect (E.trans s a) fun s' ↦ f s a s' + directionalValAux E f y s'.1

/-- `directionalPurePolicy E f y` maximizes $\langle y, V^\pi(s) \rangle$ over all Markovian
policies $\pi \in \Pi^0$ (`MAIN.tex` lines 316–317). -/
theorem inner_markovStateVal_le_directionalPurePolicy [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (y : EuclideanSpace ℝ (Fin d))
    (π : MarkovPolicy E) (s : S) :
    ⟪y, markovStateVal π f s⟫ ≤ ⟪y, pureStateVal (directionalPurePolicy E f y) f s⟫ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype E.NonInitial := Fintype.ofFinite E.NonInitial
  set π_star := directionalPurePolicy E f y
  have hval_eq : ∀ u : S, pureStateVal π_star f u = directionalValAux E f y u := fun u ↦
    E.wellFounded_inv_step.induction
      (C := fun z ↦ pureStateVal π_star f z = directionalValAux E f y z) u fun z ih ↦ by
        have hfix : directionalValAux E f y z =
            directionalStep E f y z (fun w _ ↦ directionalValAux E f y w) :=
          WellFounded.fix_eq E.wellFounded_inv_step (directionalStep E f y) z
        by_cases hz : z ∈ E.termStates
        · rw [pureStateVal_of_mem_termStates π_star f hz, hfix]
          simp [directionalStep, hz]
        · rw [pureStateVal_eq_pureActionVal π_star f ⟨z, hz⟩, pureActionVal_eq_expect, hfix]
          unfold directionalStep
          simp only [hz, ↓reduceDIte]
          have hq_eq : (fun a : A ↦ pmfExpect (E.trans ⟨z, hz⟩ a) fun s' ↦
              f ⟨z, hz⟩ a s' +
                if htr : E.trans ⟨z, hz⟩ a s' ≠ 0 then directionalValAux E f y s'.1 else 0) =
              fun a : A ↦ pmfExpect (E.trans ⟨z, hz⟩ a) fun s' ↦
                f ⟨z, hz⟩ a s' + directionalValAux E f y s'.1 :=
            funext fun a ↦ pmfExpect_congr_support fun s' hs' ↦ by
              rw [dite_eq_left_of_eq_true (eq_true hs')]
          have ha_eq : chooseMaxAction y (fun a : A ↦ pmfExpect (E.trans ⟨z, hz⟩ a) fun s' ↦
              f ⟨z, hz⟩ a s' +
                if htr : E.trans ⟨z, hz⟩ a s' ≠ 0 then directionalValAux E f y s'.1 else 0) =
              π_star ⟨z, hz⟩ := congrArg (chooseMaxAction y) hq_eq
          rw [congrFun hq_eq, ha_eq]
          exact pmfExpect_congr_support fun s' hs' ↦
            congrArg (f ⟨z, hz⟩ (π_star ⟨z, hz⟩) s' + ·)
              (ih s'.1 (E.step_of_trans_ne_zero ⟨z, hz⟩ _ s' hs'))
  refine E.wellFounded_inv_step.induction
    (C := fun u ↦ ⟪y, markovStateVal π f u⟫ ≤ ⟪y, pureStateVal π_star f u⟫) s fun u ih ↦ ?_
  by_cases hu : u ∈ E.termStates
  · simp [hu]
  · let su : E.NonTerminal := ⟨u, hu⟩
    have hq_star : ∀ b : A, pureActionVal π_star f su b =
        pmfExpect (E.trans su b) fun s' ↦ f su b s' + directionalValAux E f y s'.1 := fun b ↦ by
      rw [pureActionVal_eq_expect]; exact pmfExpect_congr_support fun _ _ ↦ by rw [hval_eq]
    have hmax_a : ∀ a : A, ⟪y, pureActionVal π_star f su a⟫ ≤ ⟪y, pureStateVal π_star f u⟫ :=
      fun a ↦ by
        rw [pureStateVal_eq_pureActionVal π_star f su, hq_star, hq_star]
        exact le_chooseMaxAction y
          (fun b ↦ pmfExpect (E.trans su b) fun s' ↦ f su b s' + directionalValAux E f y s'.1) a
    have hact_le : ∀ a : A, ⟪y, markovActionVal π f su a⟫ ≤ ⟪y, pureActionVal π_star f su a⟫ :=
      fun a ↦ by
        rw [markovActionVal_eq_expect, pureActionVal_eq_expect]
        simp only [pmfExpect_apply_fintype, inner_sum, inner_smul_right, inner_add_right]
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        by_cases hs' : E.trans su a s' = 0
        · simp [hs']
        · exact mul_le_mul_of_nonneg_left
            (by linarith [ih s'.1 (E.step_of_trans_ne_zero su a s' hs')]) ENNReal.toReal_nonneg
    rw [markovStateVal_eq_expect_actionVal π f su, pmfExpect_apply_fintype, inner_sum]
    have hsum1 : ∑ a : A, (π su a).toReal = 1 := by
      have h1 : ∑ a : A, π su a = 1 := by simpa [tsum_fintype] using (π su).tsum_coe
      have htop : ∀ a ∈ (Finset.univ : Finset A), π su a ≠ ⊤ := fun a _ ↦ (π su).apply_ne_top a
      have htr := (ENNReal.toReal_sum htop).symm
      rwa [h1, ENNReal.toReal_one] at htr
    calc
      ∑ a : A, ⟪y, (π su a).toReal • markovActionVal π f su a⟫
        = ∑ a : A, (π su a).toReal * ⟪y, markovActionVal π f su a⟫ :=
          Finset.sum_congr rfl fun a _ ↦ inner_smul_right _ _ _
      _ ≤ ∑ a : A, (π su a).toReal * ⟪y, pureStateVal π_star f u⟫ :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ((hact_le a).trans (hmax_a a)) ENNReal.toReal_nonneg
      _ = ⟪y, pureStateVal π_star f u⟫ := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Directional-maximizer convex-hull formula (`MAIN.tex` line 316): $\mathcal{V}(s)$ is the
convex hull of the values of directional maximizing pure policies. -/
theorem stateFeasibilitySet_eq_convexHull_directionalMaximizers [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    stateFeasibilitySet E f s =
      convexHull ℝ (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦
        pureStateVal (directionalPurePolicy E f y) f s) := by
  let D : Set (EuclideanSpace ℝ (Fin d)) :=
    Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ pureStateVal (directionalPurePolicy E f y) f s
  have hD_fin : D.Finite := (Set.finite_range (fun π : PureMarkovPolicy E ↦ pureStateVal π f s)
    ).subset (by rintro _ ⟨y, rfl⟩; exact ⟨directionalPurePolicy E f y, rfl⟩)
  have hK_closed : IsClosed (convexHull ℝ D) := (hD_fin.isCompact_convexHull ℝ).isClosed
  refine Subset.antisymm (fun v hv ↦ ?_)
    (convexHull_min (by rintro _ ⟨y, rfl⟩; exact pureStateVal_mem_stateFeasibilitySet _ f s)
      (convex_stateFeasibilitySet E f s))
  rw [stateFeasibilitySet_eq_range_markovStateVal] at hv
  obtain ⟨π, rfl⟩ := hv
  by_contra hnot
  obtain ⟨l, _, hlc, hcl⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ D) hK_closed hnot
  let y : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm l
  have hlt1 : l (pureStateVal (directionalPurePolicy E f y) f s) < l (markovStateVal π f s) :=
    (hlc _ (subset_convexHull ℝ D ⟨y, rfl⟩)).trans hcl
  have hle : l (markovStateVal π f s) ≤ l (pureStateVal (directionalPurePolicy E f y) f s) := by
    simpa [y, InnerProductSpace.toDual_symm_apply] using
      inner_markovStateVal_le_directionalPurePolicy E f y π s
  exact hlt1.not_ge hle

/-- **Lemma 1** (`MAIN.tex` lines 308–311): for every state $s \in \mathcal{S}$,
$\mathcal{V}(s) = \mathrm{conv}\{V^\pi(s) \mid \pi \in \Pi^p\}$. -/
theorem stateFeasibilitySet_eq_convexHull_pureStateVal [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    stateFeasibilitySet E f s =
      convexHull ℝ (Set.range fun π : PureMarkovPolicy E ↦ pureStateVal π f s) := by
  by_cases hA : Nonempty A
  · refine Subset.antisymm ?_
      (convexHull_min (by rintro _ ⟨π, rfl⟩; exact pureStateVal_mem_stateFeasibilitySet π f s)
        (convex_stateFeasibilitySet E f s))
    rw [stateFeasibilitySet_eq_convexHull_directionalMaximizers]
    exact convexHull_mono (by rintro _ ⟨y, rfl⟩; exact ⟨directionalPurePolicy E f y, rfl⟩)
  · by_cases hs : s ∈ E.termStates
    · rcases isEmpty_or_nonempty (PureMarkovPolicy E) with hemp_P | hne_P
      · have hnt : Nonempty E.NonTerminal := by
          by_contra hno
          exact @IsEmpty.false _ hemp_P (fun u ↦ False.elim (hno ⟨u⟩))
        obtain ⟨u⟩ := hnt
        have hemp_V : stateFeasibilitySet E f s = ∅ := by
          ext v; rw [mem_stateFeasibilitySet_iff]
          exact ⟨fun ⟨_, π, _, _⟩ ↦ let ⟨am, _⟩ := (π.act 0 u).support_nonempty; hA ⟨am.1⟩,
            False.elim⟩
        have hemp_R : (Set.range fun π : PureMarkovPolicy E ↦ pureStateVal π f s) = ∅ := by
          ext; simp
        rw [hemp_V, hemp_R, convexHull_empty]
      · obtain ⟨π₀⟩ := hne_P
        have h0V : (0 : EuclideanSpace ℝ (Fin d)) ∈ stateFeasibilitySet E f s := by
          simpa [hs] using pureStateVal_mem_stateFeasibilitySet π₀ f s
        have hV_eq : stateFeasibilitySet E f s = {0} :=
          Subset.antisymm (fun _ ⟨_, _, _, hv⟩ ↦ by simp [← hv, hs])
            (singleton_subset_iff.mpr h0V)
        have hR_eq : (Set.range fun π : PureMarkovPolicy E ↦ pureStateVal π f s) = {0} :=
          Subset.antisymm (by rintro _ ⟨π, rfl⟩; simp [hs])
            (singleton_subset_iff.mpr ⟨π₀, by simp [hs]⟩)
        rw [hV_eq, hR_eq, convexHull_singleton]
    · have hemp_V : stateFeasibilitySet E f s = ∅ := by
        ext v; rw [mem_stateFeasibilitySet_iff]
        exact ⟨fun ⟨_, π, m, _⟩ ↦ let ⟨am, _⟩ := (π.act m ⟨s, hs⟩).support_nonempty; hA ⟨am.1⟩,
          False.elim⟩
      have hemp_R : (Set.range fun π : PureMarkovPolicy E ↦ pureStateVal π f s) = ∅ := by
        ext; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
        exact fun π _ ↦ hA ⟨π ⟨s, hs⟩⟩
      rw [hemp_V, hemp_R, convexHull_empty]

/-- Action analogue of Lemma 1:
$\mathcal{Q}(s, a) = \mathrm{conv}\{Q^\pi(s, a) \mid \pi \in \Pi^p\}$. -/
theorem actionFeasibilitySet_eq_convexHull_pureActionVal [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    actionFeasibilitySet E f s a =
      convexHull ℝ (Set.range fun π : PureMarkovPolicy E ↦ pureActionVal π f s a) := by
  have : Nonempty A := ⟨a⟩
  refine Subset.antisymm (fun q hq ↦ ?_)
    (convexHull_min (by rintro _ ⟨π, rfl⟩; exact pureActionVal_mem_actionFeasibilitySet π f s a)
      (convex_actionFeasibilitySet E f s a))
  let D : Set (EuclideanSpace ℝ (Fin d)) :=
    Set.range fun π : PureMarkovPolicy E ↦ pureActionVal π f s a
  have hK_closed : IsClosed (convexHull ℝ D) :=
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  by_contra hnot
  obtain ⟨l, _, hlc, hcl⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ D) hK_closed hnot
  let y : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm l
  let π_star := directionalPurePolicy E f y
  have hlt1 : l (pureActionVal π_star f s a) < l q :=
    (hlc _ (subset_convexHull ℝ D ⟨π_star, rfl⟩)).trans hcl
  rw [actionFeasibilitySet_eq_pmfSetExpect, mem_pmfSetExpect_iff] at hq
  obtain ⟨g, hg, rfl⟩ := hq
  let _ : Fintype E.NonInitial := Fintype.ofFinite E.NonInitial
  have hle : l (pmfExpect (E.trans s a) g) ≤ l (pureActionVal π_star f s a) := by
    have hinner_eq : ∀ z, l z = ⟪y, z⟫ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
    rw [hinner_eq, hinner_eq, pureActionVal_eq_expect]
    simp only [pmfExpect_apply_fintype, inner_sum, inner_smul_right]
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    by_cases hs' : E.trans s a s' = 0
    · simp [hs']
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      obtain ⟨_, rfl, v, hv, hgv⟩ := hg s' hs'
      change f s a s' + v = g s' at hgv
      rw [← hgv]
      rw [stateFeasibilitySet_eq_range_markovStateVal] at hv
      obtain ⟨π', rfl⟩ := hv
      simp only [inner_add_right]
      linarith [inner_markovStateVal_le_directionalPurePolicy E f y π' s'.1]
  exact hlt1.not_ge hle

/-- Every state feasibility set $\mathcal{V}(s)$ is a convex polytope (`MAIN.tex` line 221). -/
theorem isPolytope_stateFeasibilitySet [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    Convex.IsPolytope (stateFeasibilitySet E f s) := by
  classical
  let _ : Fintype (PureMarkovPolicy E) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun π : PureMarkovPolicy E ↦ pureStateVal π f s), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ,
    ← stateFeasibilitySet_eq_convexHull_pureStateVal]

/-- Every state feasibility set $\mathcal{V}(s)$ (when `A` is nonempty) is a compact convex
polyhedron (`MAIN.tex` line 221). -/
theorem isCompactPolyhedron_stateFeasibilitySet [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (s : S) :
    Convex.IsCompactPolyhedron (stateFeasibilitySet E f s) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨stateFeasibilitySet_nonempty E f s, isPolytope_stateFeasibilitySet E f s⟩

/-- Every action feasibility set $\mathcal{Q}(s, a)$ is a convex polytope (`MAIN.tex`
line 221). -/
theorem isPolytope_actionFeasibilitySet [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    Convex.IsPolytope (actionFeasibilitySet E f s a) := by
  classical
  let _ : Fintype (PureMarkovPolicy E) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun π : PureMarkovPolicy E ↦ pureActionVal π f s a), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ,
    ← actionFeasibilitySet_eq_convexHull_pureActionVal]

/-- Every action feasibility set $\mathcal{Q}(s, a)$ (when `A` is nonempty) is a compact convex
polyhedron (`MAIN.tex` line 221). -/
theorem isCompactPolyhedron_actionFeasibilitySet [Finite S] [Finite A] [Nonempty A]
    (E : Environment S A) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    Convex.IsCompactPolyhedron (actionFeasibilitySet E f s a) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨actionFeasibilitySet_nonempty E f s a, isPolytope_actionFeasibilitySet E f s a⟩

/-- Carathéodory $(d + 1)$-tuple reference-policy existence (`MAIN.tex` lines 320–322): for any
aspiration set `E_asp` intersecting $\mathcal{V}(s_0)$, there exists a $(d + 1)$-tuple
`R : Fin (d + 1) → PureMarkovPolicy E` of pure Markov reference policies whose reference simplex
intersects `E_asp`. -/
theorem exists_pureRefTuple_inter_nonempty [Finite S] [Finite A]
    (E : Environment S A) (f : EvalFn E d) {E_asp : Set (EuclideanSpace ℝ (Fin d))}
    (hinter : (stateFeasibilitySet E f E.initState ∩ E_asp).Nonempty) :
    ∃ R : Fin (d + 1) → PureMarkovPolicy E,
      (refStateSimplex (fun i ↦ (R i).toMarkovPolicy) f E.initState ∩ E_asp).Nonempty := by
  classical
  obtain ⟨x, hxV, hxE⟩ := hinter
  rw [stateFeasibilitySet_eq_convexHull_pureStateVal, convexHull_eq_union] at hxV
  simp only [mem_iUnion, exists_prop] at hxV
  obtain ⟨t, ht_sub, ht_aff, hxt⟩ := hxV
  have ht_ne : t.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hxt
  have hcard : t.card ≤ d + 1 := by
    have h1 := ht_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin d)))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at h2; rw [Fintype.card_coe] at h1; omega
  have hchoose : ∀ y : t, ∃ π : PureMarkovPolicy E, pureStateVal π f E.initState = y.1 :=
    fun y ↦ ht_sub y.2
  choose π_of hπ_of using hchoose
  obtain ⟨y₀, hy₀⟩ := ht_ne
  let e : Fin t.card ≃ t := t.equivFin.symm
  let R : Fin (d + 1) → PureMarkovPolicy E := fun i ↦
    if hi : i.1 < t.card then π_of (e ⟨i.1, hi⟩) else π_of ⟨y₀, hy₀⟩
  refine ⟨R, x, ?_, hxE⟩
  rw [refStateSimplex_def]
  refine convexHull_mono ?_ hxt
  intro z hz
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
  refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩, ?_⟩
  dsimp only
  have hR_eq : R ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩ = π_of (e i) :=
    dite_eq_left_of_eq_true (eq_true i.2)
  rw [hR_eq, ← pureStateVal_def, hπ_of (e i), hi]

end OccupancyAndLemma1

end Papers.arxiv_2408_04385
