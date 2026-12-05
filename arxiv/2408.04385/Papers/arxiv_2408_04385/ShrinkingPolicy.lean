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
public import Papers.arxiv_2408_04385.ActionSelection
public import Papers.arxiv_2408_04385.Propagation

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# End-to-End Shrinking Policy and $d = 2$ Multi-Step Witness

Finite-memory shrinking policy `shrinkingPolicy` combining Algorithms 1–2 with vertex-centered
action-to-state shrinking, end-to-end aspiration fulfillment `fulfillsAspiration_shrinkingPolicy`,
a concrete non-degenerate two-step $d = 2$ stochastic environment `twoStepEnv2D` instantiating all
hypotheses jointly on a non-singleton compact convex polyhedral aspiration, and a strictness
witness showing that direct tracing images strictly exceed $\mathcal{E}_a$, completing Section 4
(lines 364–370 and Algorithm 2 assembly) of Dima, Fischer, Heitzig, and Oliver
(`arXiv:2408.04385v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04385.ShrinkingMem`, `shrinkingPolicy`: finite memory space storing the
  most recent `(s, a, E_a)` triple and induced shrinking policy.
- `Papers.arxiv_2408_04385.fulfillsAspiration_shrinkingPolicy`: end-to-end theorem that
  `shrinkingPolicy` fulfills any compact convex polyhedral $\mathcal{E}_0 \subseteq
  \mathcal{V}^{\mathcal{R}}(s_0)$.
- `Papers.arxiv_2408_04385.twoStepEnv2D`, `twoStepPureRef2D`, `twoStepEval2D`,
  `isNondegenerateRefTuple_twoStep2D`, `joint_shrinkingPolicy_witness_twoStep2D`: non-vacuity
  witness jointly satisfying `IsNondegenerateRefTuple` and `fulfillsAspiration_shrinkingPolicy` on
  a nontrivial polytope in $\mathbb{R}^2$.
- `Papers.arxiv_2408_04385.strict_ssubset_pmfSetExpect_tracingMap_twoStep2D`: explicit witness
  for $\mathcal{E}_a \subsetneq \mathbb{E}_{s' \sim \mathcal{T}(s, a)}[\{f(s, a, s')\} +
  \rho_{s,a,s'}(\mathcal{E}_a)]$ (`MAIN.tex` lines 366–369).

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v1`, Section 4):
- Direct tracing-image strictness (Section 4.1, lines 366–369):
  `strict_ssubset_pmfSetExpect_tracingMap_twoStep2D`.
- End-to-end shrinking policy construction & fulfillment (Sections 3–4, lines 250–266, 371–387,
  409–515): `ShrinkingMem`, `shrinkingPolicy`, `fulfillsAspiration_shrinkingPolicy`,
  `joint_shrinkingPolicy_witness_twoStep2D`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_04385

open Set
open scoped Pointwise

/-! ### End-to-End Finite-Memory Shrinking Policy and Aspiration Fulfillment -/

section ShrinkingPolicy

variable {S A : Type*} {E : Environment S A} {d : ℕ} [Finite S]

private noncomputable def evalStoredAspiration {R : Fin (d + 1) → PureMarkovPolicy E}
    {f : EvalFn E d} (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    (E₀ : Set (EuclideanSpace ℝ (Fin d)))
    (m : Option (E.NonTerminal × A × Set (EuclideanSpace ℝ (Fin d)))) (s : S) :
    Set (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact match m with
  | none => E₀
  | some (s_prev, a_prev, E_a) =>
    if hcont : ∃ s' : E.NonInitial, E.trans s_prev a_prev s' ≠ 0 ∧ s'.1 ∉ E.termStates then
      shrinkStateAspiration ((isNondegenerateRefTuple_iff.mp hR).2 s_prev a_prev hcont)
        E_a (polytopeVertexCenter E_a) s
    else {0}

private noncomputable def shrinkingMemPool {R : Fin (d + 1) → PureMarkovPolicy E}
    {f : EvalFn E d} (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    (r_max : E.NonTerminal → ℝ) (E₀ : Set (EuclideanSpace ℝ (Fin d))) :
    ℕ → Set (Option (E.NonTerminal × A × Set (EuclideanSpace ℝ (Fin d))))
  | 0 => {none}
  | k + 1 =>
    let prev := shrinkingMemPool hR r_max E₀ k
    prev ∪ ⋃ (m ∈ prev) (s : E.NonTerminal) (a : A) (i : Fin (d + 2)),
      let E_s := evalStoredAspiration hR E₀ m s.1
      {some (s, a, shrinkActionAspiration (fun j ↦ (R j).toMarkovPolicy) f s (r_max s)
        E_s (polytopeVertexCenter E_s) a i)}

private lemma shrinkingMemPool_mono {R : Fin (d + 1) → PureMarkovPolicy E} {f : EvalFn E d}
    (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    (r_max : E.NonTerminal → ℝ) (E₀ : Set (EuclideanSpace ℝ (Fin d))) {k n : ℕ} (hkn : k ≤ n) :
    shrinkingMemPool hR r_max E₀ k ⊆ shrinkingMemPool hR r_max E₀ n := by
  induction hkn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private lemma finite_shrinkingMemPool [Finite A] {R : Fin (d + 1) → PureMarkovPolicy E}
    {f : EvalFn E d} (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    (r_max : E.NonTerminal → ℝ) (E₀ : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    (shrinkingMemPool hR r_max E₀ k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton none
  | succ _ ih =>
    exact ih.union (ih.biUnion fun _ _ ↦ Set.finite_iUnion fun _ ↦
      Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _)

/-- Reachable finite memory space of `shrinkingPolicy`, storing `none` initially or the most
recent triple `some (s, a, E_a)`. -/
def ShrinkingMem {R : Fin (d + 1) → PureMarkovPolicy E} {f : EvalFn E d}
    (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    (r_max : E.NonTerminal → ℝ) (E₀ : Set (EuclideanSpace ℝ (Fin d))) : Type _ :=
  ↥(shrinkingMemPool hR r_max E₀ (E.maxStepsToTerm E.initState))

instance instFiniteShrinkingMem [Finite A] {R : Fin (d + 1) → PureMarkovPolicy E} {f : EvalFn E d}
    (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    (r_max : E.NonTerminal → ℝ) (E₀ : Set (EuclideanSpace ℝ (Fin d))) :
    Finite (ShrinkingMem hR r_max E₀) := by
  exact (finite_shrinkingMemPool hR r_max E₀ (E.maxStepsToTerm E.initState)).to_subtype

private def ShrinkingStepReady (R' : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ Convex ℝ E_s ∧ IsCompact E_s ∧
    polytopeVertexCenter E_s ∈ E_s ∧ E_s ⊆ refStateSimplex R' f s.1

/-- Finite-memory shrinking policy assembling vertex-centered action-to-state shrinking,
candidate action sampling from directional action sets, state-to-action shifting/shrinking, and
$p_0$-optimal candidate mixture selection. -/
noncomputable def shrinkingPolicy {R : Fin (d + 1) → PureMarkovPolicy E}
    {f : EvalFn E d} (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    (r_max : E.NonTerminal → ℝ)
    (candSampler : (s : E.NonTerminal) → (E_s : Set (EuclideanSpace ℝ (Fin d))) →
      PMF ((i : Fin (d + 2)) →
        {a : A // a ∈ directionalActionSet (fun j ↦ (R j).toMarkovPolicy) f s
          (polytopeVertexCenter E_s) i}))
    (E₀ : Set (EuclideanSpace ℝ (Fin d))) :
    MemoryPolicy E (ShrinkingMem hR r_max E₀) where
  initMem := ⟨none, shrinkingMemPool_mono hR r_max E₀ (Nat.zero_le _) (mem_singleton none)⟩
  act m s := by
    classical
    let R' := fun j ↦ (R j).toMarkovPolicy
    let E_s := evalStoredAspiration hR E₀ m.1 s.1
    exact (candSampler s E_s).bind fun cand ↦
      let p_choice : PMF (Fin (d + 2)) :=
        if hgood : ShrinkingStepReady R' f s (r_max s) E_s then
          (exists_optimal_candidate_mixture_pmf R' f s hgood.1 hgood.2.1 hgood.2.2.1
            hgood.2.2.2.1 hgood.2.2.2.2.1 hgood.2.2.2.2.2 cand).choose
        else PMF.pure 0
      p_choice.map fun i ↦
        let nextRaw : Option (E.NonTerminal × A × Set (EuclideanSpace ℝ (Fin d))) :=
          some (s, (cand i).1, shrinkActionAspiration R' f s (r_max s) E_s
            (polytopeVertexCenter E_s) (cand i).1 i)
        if hmem : nextRaw ∈ shrinkingMemPool hR r_max E₀ (E.maxStepsToTerm E.initState) then
          ((cand i).1, ⟨nextRaw, hmem⟩)
        else
          ((cand i).1, ⟨none,
            shrinkingMemPool_mono hR r_max E₀ (Nat.zero_le _) (mem_singleton none)⟩)

/-- For any pure Markov reference tuple satisfying `IsNondegenerateRefTuple`, shrinking schedule
`r_max s ∈ [0, 1]`, probabilistic candidate sampler, and compact convex polyhedral initial
aspiration $\mathcal{E}_0 \subseteq \mathcal{V}^{\mathcal{R}}(s_0)$, `shrinkingPolicy` fulfills
$\mathcal{E}_0$. -/
theorem fulfillsAspiration_shrinkingPolicy [Finite A] {R : Fin (d + 1) → PureMarkovPolicy E}
    {f : EvalFn E d} (hR : IsNondegenerateRefTuple (fun j ↦ (R j).toMarkovPolicy) f)
    {r_max : E.NonTerminal → ℝ} (hr_max : ∀ s, r_max s ∈ Set.Icc (0 : ℝ) 1)
    (candSampler : (s : E.NonTerminal) → (E_s : Set (EuclideanSpace ℝ (Fin d))) →
      PMF ((i : Fin (d + 2)) →
        {a : A // a ∈ directionalActionSet (fun j ↦ (R j).toMarkovPolicy) f s
          (polytopeVertexCenter E_s) i}))
    {E₀ : Set (EuclideanSpace ℝ (Fin d))} (hE₀ : Convex.IsCompactPolyhedron E₀)
    (hE₀_sub : E₀ ⊆ refStateSimplex (fun j ↦ (R j).toMarkovPolicy) f E.initState) :
    FulfillsAspiration (shrinkingPolicy hR r_max candSampler E₀) f E₀ := by
  classical
  let R' := fun j ↦ (R j).toMarkovPolicy
  let π := shrinkingPolicy hR r_max candSampler E₀
  have hall : ∀ u : S, ∀ (t : ℕ) (m : Option (E.NonTerminal × A × Set (EuclideanSpace ℝ (Fin d))))
      (hmN : m ∈ shrinkingMemPool hR r_max E₀ (E.maxStepsToTerm E.initState)),
      m ∈ shrinkingMemPool hR r_max E₀ t →
      t + E.maxStepsToTerm u ≤ E.maxStepsToTerm E.initState →
      Convex.IsCompactPolyhedron (evalStoredAspiration hR E₀ m u) →
      evalStoredAspiration hR E₀ m u ⊆ refStateSimplex R' f u →
      stateVal π f ⟨m, hmN⟩ u ∈ evalStoredAspiration hR E₀ m u := by
    intro u
    refine E.wellFounded_inv_step.induction
      (C := fun u ↦ ∀ (t : ℕ)
        (m : Option (E.NonTerminal × A × Set (EuclideanSpace ℝ (Fin d))))
        (hmN : m ∈ shrinkingMemPool hR r_max E₀ (E.maxStepsToTerm E.initState)),
        m ∈ shrinkingMemPool hR r_max E₀ t →
        t + E.maxStepsToTerm u ≤ E.maxStepsToTerm E.initState →
        Convex.IsCompactPolyhedron (evalStoredAspiration hR E₀ m u) →
        evalStoredAspiration hR E₀ m u ⊆ refStateSimplex R' f u →
        stateVal π f ⟨m, hmN⟩ u ∈ evalStoredAspiration hR E₀ m u)
      u fun u ih t m hmN hmt ht_le hP_u hsub_u ↦ ?_
    by_cases hu : u ∈ E.termStates
    · rw [stateVal_of_mem_termStates π f ⟨m, hmN⟩ hu]
      obtain ⟨z, hz⟩ := hP_u.nonempty
      have hz0 : z = 0 := by simpa [refStateSimplex_of_mem_termStates R' f hu] using hsub_u hz
      exact hz0 ▸ hz
    · let s : E.NonTerminal := ⟨u, hu⟩
      let E_s := evalStoredAspiration hR E₀ m u
      have hx_mem : polytopeVertexCenter E_s ∈ E_s := polytopeVertexCenter_mem hP_u
      obtain ⟨hr0, hr1⟩ := hr_max s
      have hgood : ShrinkingStepReady R' f s (r_max s) E_s :=
        ⟨hr0, hr1, hP_u.convex, hP_u.isCompact, hx_mem, hsub_u⟩
      have hs_pos : 1 ≤ E.maxStepsToTerm u := E.one_le_maxStepsToTerm_of_notMem hu
      have ht1_le : t + 1 ≤ E.maxStepsToTerm E.initState := by omega
      change stateVal π f ⟨m, hmN⟩ s.1 ∈ E_s
      rw [stateVal_eq_expect_actionVal π f ⟨m, hmN⟩ s]
      suffices pmfExpect (π.act ⟨m, hmN⟩ s) (fun am ↦ actionVal π f s am.1 am.2) ∈
          pmfSetExpect (candSampler s E_s) (fun _ ↦ E_s) by
        rwa [pmfSetExpect_const_of_convex (candSampler s E_s) hP_u.convex hP_u.nonempty] at this
      dsimp only [π, shrinkingPolicy]
      rw [pmfExpect_bind]
      refine pmfExpect_mem_pmfSetExpect fun cand _ ↦ ?_
      split_ifs with hg'
      · have hp_spec := (exists_optimal_candidate_mixture_pmf R' f s hg'.1 hg'.2.1
          hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2.1 hg'.2.2.2.2.2 cand).choose_spec.1
        rw [pmfExpect_map]
        refine hp_spec (pmfExpect_mem_pmfSetExpect fun i _ ↦ ?_)
        let E_cand_i := shrinkActionAspiration R' f s (r_max s) E_s
          (polytopeVertexCenter E_s) (cand i).1 i
        let nextRaw : Option (E.NonTerminal × A × Set (EuclideanSpace ℝ (Fin d))) :=
          some (s, (cand i).1, E_cand_i)
        have hmt1 : nextRaw ∈ shrinkingMemPool hR r_max E₀ (t + 1) :=
          Or.inr (mem_iUnion₂.mpr ⟨m, hmt, mem_iUnion.mpr ⟨s, mem_iUnion.mpr
            ⟨(cand i).1, mem_iUnion.mpr ⟨i, rfl⟩⟩⟩⟩)
        have hm'_N : nextRaw ∈ shrinkingMemPool hR r_max E₀ (E.maxStepsToTerm E.initState) :=
          shrinkingMemPool_mono hR r_max E₀ ht1_le hmt1
        split_ifs with hmem'
        · have hP_cand : Convex.IsCompactPolyhedron E_cand_i :=
            isCompactPolyhedron_shrinkActionAspiration R' f s (r_max s) hP_u _ (cand i).1 i
          have hsub_cand : E_cand_i ⊆ refActionSimplex R' f s (cand i).1 :=
            shrinkActionAspiration_subset_refActionSimplex R' f s hr0 hx_mem (cand i).2
          by_cases hcont : ∃ s' : E.NonInitial, E.trans s (cand i).1 s' ≠ 0 ∧ s'.1 ∉ E.termStates
          · have hQ := (isNondegenerateRefTuple_iff.mp hR).2 s (cand i).1 hcont
            have he_cand := polytopeVertexCenter_mem hP_cand
            refine pmfSetExpect_shrinkStateAspiration_subset hQ hP_cand.convex he_cand
              hsub_cand ?_
            rw [actionVal_def]
            refine pmfExpect_mem_pmfSetExpect fun s' hs' ↦ add_mem_add (mem_singleton _) ?_
            have hlt := E.lt_maxStepsToTerm_of_step (E.step_of_trans_ne_zero s (cand i).1 s' hs')
            have heval_eq : evalStoredAspiration hR E₀ nextRaw s'.1 =
                shrinkStateAspiration hQ E_cand_i (polytopeVertexCenter E_cand_i) s'.1 := by
              simp [evalStoredAspiration, nextRaw, hcont]
            rw [← heval_eq]
            exact ih s'.1 (E.step_of_trans_ne_zero s (cand i).1 s' hs') (t + 1) nextRaw hmem'
              hmt1 (by dsimp [s] at hlt; omega)
              (heval_eq ▸ isCompactPolyhedron_shrinkStateAspiration hQ hP_cand _ s'.1)
              (heval_eq ▸ shrinkStateAspiration_subset_refStateSimplex hQ he_cand hsub_cand s'.1)
          · have hterm_all : ∀ s', E.trans s (cand i).1 s' ≠ 0 → s'.1 ∈ E.termStates :=
              fun s' hs' ↦ by_contra fun hnt ↦ hcont ⟨s', hs', hnt⟩
            let nextM : ShrinkingMem hR r_max E₀ := ⟨nextRaw, hmem'⟩
            have hact_val : actionVal π f s (cand i).1 nextM =
                pmfExpect (E.trans s (cand i).1) (f s (cand i).1) := by
              rw [actionVal_def]
              exact pmfExpect_congr_support fun s' hs' ↦ by
                rw [stateVal_of_mem_termStates π f _ (hterm_all s' hs'), add_zero]
            have href_sing : refActionSimplex R' f s (cand i).1 =
                {pmfExpect (E.trans s (cand i).1) (f s (cand i).1)} := by
              have hrng : (Set.range fun j ↦ markovActionVal (R' j) f s (cand i).1) =
                  {pmfExpect (E.trans s (cand i).1) (f s (cand i).1)} := by
                ext v
                simp only [mem_range, mem_singleton_iff,
                  markovActionVal_eq_of_forall_mem_termStates _ f s (cand i).1 hterm_all,
                  exists_const, eq_comm]
              rw [refActionSimplex_def, hrng, convexHull_singleton]
            obtain ⟨q₀, hq₀⟩ := hP_cand.nonempty
            have hq₀_eq : q₀ = pmfExpect (E.trans s (cand i).1) (f s (cand i).1) := by
              simpa [href_sing] using hsub_cand hq₀
            exact hact_val ▸ hq₀_eq ▸ hq₀
        · exact absurd hm'_N hmem'
      · exact absurd hgood hg'
  rw [fulfillsAspiration_iff]
  have heval0 : evalStoredAspiration hR E₀ none E.initState = E₀ := rfl
  exact hall E.initState 0 none
    (shrinkingMemPool_mono hR r_max E₀ (Nat.zero_le _) (mem_singleton none))
    (mem_singleton none) (Nat.zero_add _).le (heval0 ▸ hE₀) (heval0 ▸ hE₀_sub)

end ShrinkingPolicy

/-! ### Concrete $d = 2$ Multi-Step Stochastic Witness and Strict Tracing Inclusion -/

section TwoStepWitness

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private lemma affineIndependent_vec2_of_det {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdet : ((p 1 - p 0).ofLp 0) * ((p 2 - p 0).ofLp 1) -
      ((p 1 - p 0).ofLp 1) * ((p 2 - p 0).ofLp 0) ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
  intro g hg j
  have hg0 : g 0 * (p 1 - p 0).ofLp 0 + g 1 * (p 2 - p 0).ofLp 0 = 0 := by
    simpa [Fin.sum_univ_two] using congrFun (congrArg WithLp.ofLp hg) 0
  have hg1 : g 0 * (p 1 - p 0).ofLp 1 + g 1 * (p 2 - p 0).ofLp 1 = 0 := by
    simpa [Fin.sum_univ_two] using congrFun (congrArg WithLp.ofLp hg) 1
  have hdet0 : g 0 * (((p 1 - p 0).ofLp 0) * ((p 2 - p 0).ofLp 1) -
      ((p 1 - p 0).ofLp 1) * ((p 2 - p 0).ofLp 0)) = 0 := by
    linear_combination (p 2 - p 0).ofLp 1 * hg0 - (p 2 - p 0).ofLp 0 * hg1
  have h0 : g 0 = 0 := (mul_eq_zero.mp hdet0).resolve_right hdet
  have hdet1 : g 1 * (((p 1 - p 0).ofLp 0) * ((p 2 - p 0).ofLp 1) -
      ((p 1 - p 0).ofLp 1) * ((p 2 - p 0).ofLp 0)) = 0 := by
    linear_combination (p 1 - p 0).ofLp 0 * hg1 - (p 1 - p 0).ofLp 1 * hg0
  have h1 : g 1 = 0 := (mul_eq_zero.mp hdet1).resolve_right hdet
  fin_cases j <;> assumption

private noncomputable def twoStepZeroPMF : PMF {u : Fin 4 // u ≠ 0} :=
  PMF.ofFintype (fun s' ↦ if s'.1 = 1 ∨ s'.1 = 2 then (2 : ENNReal)⁻¹ else 0) (by
    have huniv : (Finset.univ : Finset {u : Fin 4 // u ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [ENNReal.inv_two_add_inv_two])

private lemma twoStepZeroPMF_apply (x : {u : Fin 4 // u ≠ 0}) :
    twoStepZeroPMF x = if x.1 = 1 ∨ x.1 = 2 then (2 : ENNReal)⁻¹ else 0 := rfl

/-- Concrete two-step stochastic acyclic environment on `Fin 4` (`0` initial, `1, 2` intermediate,
`3` terminal) with action space `Fin 3`. -/
noncomputable def twoStepEnv2D : Environment (Fin 4) (Fin 3) where
  initState := 0
  termStates := {3}
  termStates_nonempty := ⟨3, rfl⟩
  trans s _ := if s.1 = 0 then twoStepZeroPMF else PMF.pure ⟨3, by decide⟩
  acyclic := by
    let Rstep (u v : Fin 4) : Prop := ∃ (hu : u ∉ ({3} : Set (Fin 4))) (_ : Fin 3)
      (hv : v ≠ (0 : Fin 4)),
      (if (⟨u, hu⟩ : {s : Fin 4 // s ∉ ({3} : Set (Fin 4))}).1 = 0 then twoStepZeroPMF
        else PMF.pure ⟨3, by decide⟩) ⟨v, hv⟩ ≠ 0
    have hlt : ∀ {u v : Fin 4}, Rstep u v → u < v := by
      rintro u v ⟨hu, -, hv, hne⟩
      fin_cases u <;> dsimp only at hu hne
      · fin_cases v <;> first | exact (hv rfl).elim | decide
      · split_ifs at hne with h0
        · exact absurd h0 (by decide)
        · fin_cases v <;> simp_all [PMF.pure_apply]
      · split_ifs at hne with h0
        · exact absurd h0 (by decide)
        · fin_cases v <;> simp_all [PMF.pure_apply]
      · exact (hu rfl).elim
    have htr_lt : ∀ {u v : Fin 4}, Relation.TransGen Rstep u v → u < v := by
      intro u v h; induction h with
      | single h1 => exact hlt h1
      | tail _ h2 ih => exact ih.trans (hlt h2)
    exact fun s hs ↦ lt_irrefl s (htr_lt hs)

private lemma twoStepEnv2D_trans_zero {hs₀ : (0 : Fin 4) ∉ twoStepEnv2D.termStates}
    (a : Fin 3) (s' : twoStepEnv2D.NonInitial) :
    twoStepEnv2D.trans ⟨0, hs₀⟩ a s' =
      if s'.1 = 1 ∨ s'.1 = 2 then (2 : ENNReal)⁻¹ else 0 := by
  have h0 : twoStepEnv2D.trans ⟨0, hs₀⟩ a s' = twoStepZeroPMF ⟨s'.1, s'.2⟩ := rfl
  rw [h0, twoStepZeroPMF_apply]

/-- Pure Markov reference policies on `twoStepEnv2D`, where policy `i` plays constant action `i`. -/
def twoStepPureRef2D (i : Fin 3) : PureMarkovPolicy twoStepEnv2D := fun _ ↦ i

/-- Concrete $d = 2$ evaluation function on `twoStepEnv2D`. -/
def twoStepEval2D : EvalFn twoStepEnv2D 2 := fun s a _ ↦
  if s.1 = 1 then match a with | 0 => vec2 0 0 | 1 => vec2 4 0 | 2 => vec2 0 2
  else if s.1 = 2 then match a with | 0 => vec2 0 0 | 1 => vec2 0 4 | 2 => vec2 6 0
  else vec2 0 0

private lemma twoStep_stateVal_interm :
    (markovStateVal (twoStepPureRef2D 0).toMarkovPolicy twoStepEval2D 1 = vec2 0 0 ∧
      markovStateVal (twoStepPureRef2D 1).toMarkovPolicy twoStepEval2D 1 = vec2 4 0 ∧
      markovStateVal (twoStepPureRef2D 2).toMarkovPolicy twoStepEval2D 1 = vec2 0 2) ∧
    (markovStateVal (twoStepPureRef2D 0).toMarkovPolicy twoStepEval2D 2 = vec2 0 0 ∧
      markovStateVal (twoStepPureRef2D 1).toMarkovPolicy twoStepEval2D 2 = vec2 0 4 ∧
      markovStateVal (twoStepPureRef2D 2).toMarkovPolicy twoStepEval2D 2 = vec2 6 0) := by
  have heval : ∀ (u : Fin 4) (hu : u ∉ twoStepEnv2D.termStates) (hu0 : u ≠ 0) (i : Fin 3),
      markovStateVal (twoStepPureRef2D i).toMarkovPolicy twoStepEval2D u =
        twoStepEval2D ⟨u, hu⟩ i ⟨3, by decide⟩ := fun u hu hu0 i ↦ by
    change markovStateVal (twoStepPureRef2D i).toMarkovPolicy twoStepEval2D
      (⟨u, hu⟩ : twoStepEnv2D.NonTerminal).1 = _
    rw [← pureStateVal_def, pureStateVal_eq_pureActionVal, pureActionVal_eq_expect]
    have htr : twoStepEnv2D.trans ⟨u, hu⟩ (twoStepPureRef2D i ⟨u, hu⟩) =
        PMF.pure ⟨3, by decide⟩ := by simp [twoStepEnv2D, hu0]
    rw [htr, pmfExpect_pure, pureStateVal_of_mem_termStates _ _ (by simp [twoStepEnv2D]), add_zero]
    rfl
  have h1 : (1 : Fin 4) ∉ twoStepEnv2D.termStates := by simp [twoStepEnv2D]
  have h2 : (2 : Fin 4) ∉ twoStepEnv2D.termStates := by simp [twoStepEnv2D]
  exact ⟨⟨by rw [heval 1 h1 (by decide) 0]; rfl, by rw [heval 1 h1 (by decide) 1]; rfl,
      by rw [heval 1 h1 (by decide) 2]; rfl⟩,
    ⟨by rw [heval 2 h2 (by decide) 0]; rfl, by rw [heval 2 h2 (by decide) 1]; rfl,
      by rw [heval 2 h2 (by decide) 2]; rfl⟩⟩

private lemma twoStep_actionVal_zero {hs₀ : (0 : Fin 4) ∉ twoStepEnv2D.termStates} (a : Fin 3) :
    markovActionVal (twoStepPureRef2D 0).toMarkovPolicy twoStepEval2D ⟨0, hs₀⟩ a = vec2 0 0 ∧
    markovActionVal (twoStepPureRef2D 1).toMarkovPolicy twoStepEval2D ⟨0, hs₀⟩ a = vec2 2 2 ∧
    markovActionVal (twoStepPureRef2D 2).toMarkovPolicy twoStepEval2D ⟨0, hs₀⟩ a = vec2 3 1 := by
  obtain ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ := twoStep_stateVal_interm
  have huniv : (Finset.univ : Finset twoStepEnv2D.NonInitial) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have hexp : ∀ i : Fin 3,
      markovActionVal (twoStepPureRef2D i).toMarkovPolicy twoStepEval2D ⟨0, hs₀⟩ a =
        (2 : ℝ)⁻¹ • markovStateVal (twoStepPureRef2D i).toMarkovPolicy twoStepEval2D 1 +
          (2 : ℝ)⁻¹ • markovStateVal (twoStepPureRef2D i).toMarkovPolicy twoStepEval2D 2 := by
    intro i
    rw [markovActionVal_eq_expect, pmfExpect_apply_fintype, huniv,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hf0 : ∀ s', twoStepEval2D ⟨0, hs₀⟩ a s' = 0 := fun _ ↦ by ext k; fin_cases k <;> rfl
    have hterm3 : (3 : Fin 4) ∈ twoStepEnv2D.termStates := by simp [twoStepEnv2D]
    simp_rw [hf0, zero_add]
    rw [markovStateVal_of_mem_termStates _ _ hterm3,
      twoStepEnv2D_trans_zero, twoStepEnv2D_trans_zero, twoStepEnv2D_trans_zero]
    simp only [Fin.reduceEq, or_self, ↓reduceIte, true_or, or_true, ENNReal.toReal_zero,
      zero_smul, add_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  refine ⟨by rw [hexp 0, h10, h20]; ext k; fin_cases k <;> simp [vec2],
    by rw [hexp 1, h11, h21]; ext k; fin_cases k <;> simp [vec2] <;> norm_num, ?_⟩
  rw [hexp 2, h12, h22]; ext k; fin_cases k
  · simp [vec2]; norm_num
  · simp [vec2]

/-- `twoStepPureRef2D` and `twoStepEval2D` satisfy `IsNondegenerateRefTuple` on `twoStepEnv2D`. -/
theorem isNondegenerateRefTuple_twoStep2D :
    IsNondegenerateRefTuple (fun i ↦ (twoStepPureRef2D i).toMarkovPolicy) twoStepEval2D := by
  obtain ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ := twoStep_stateVal_interm
  rw [isNondegenerateRefTuple_iff]
  refine ⟨fun ⟨sv, hs⟩ ↦ ?_, fun ⟨sv, hs⟩ a hcont ↦ ?_⟩
  · fin_cases sv
    · change AffineIndependent ℝ (fun i ↦ markovStateVal (twoStepPureRef2D i).toMarkovPolicy
        twoStepEval2D 0)
      have hs0 : (0 : Fin 4) ∉ twoStepEnv2D.termStates := by simp [twoStepEnv2D]
      have hst : ∀ i : Fin 3, markovStateVal (twoStepPureRef2D i).toMarkovPolicy twoStepEval2D 0 =
          markovActionVal (twoStepPureRef2D i).toMarkovPolicy twoStepEval2D ⟨0, hs0⟩ i := fun i ↦ by
        change markovStateVal _ _ (⟨0, hs0⟩ : twoStepEnv2D.NonTerminal).1 = _
        rw [← pureStateVal_def, pureStateVal_eq_pureActionVal, pureActionVal_def]; rfl
      refine affineIndependent_vec2_of_det ?_
      rw [hst 0, hst 1, hst 2, (twoStep_actionVal_zero 0).1, (twoStep_actionVal_zero 1).2.1,
        (twoStep_actionVal_zero 2).2.2]
      simp [vec2]; norm_num
    · change AffineIndependent ℝ (fun i ↦ markovStateVal (twoStepPureRef2D i).toMarkovPolicy
        twoStepEval2D 1)
      refine affineIndependent_vec2_of_det ?_; rw [h10, h11, h12]; simp [vec2]
    · change AffineIndependent ℝ (fun i ↦ markovStateVal (twoStepPureRef2D i).toMarkovPolicy
        twoStepEval2D 2)
      refine affineIndependent_vec2_of_det ?_; rw [h20, h21, h22]; simp [vec2]
    · exact False.elim (hs (by simp [twoStepEnv2D]))
  · fin_cases sv
    · change AffineIndependent ℝ (fun i ↦ markovActionVal (twoStepPureRef2D i).toMarkovPolicy
        twoStepEval2D ⟨0, _⟩ a)
      obtain ⟨hq0, hq1, hq2⟩ := twoStep_actionVal_zero (hs₀ := by simp [twoStepEnv2D]) a
      refine affineIndependent_vec2_of_det ?_; rw [hq0, hq1, hq2]; simp [vec2]; norm_num
    · obtain ⟨s', htr, hnt⟩ := hcont
      have htr' : (PMF.pure ⟨3, by decide⟩ : PMF twoStepEnv2D.NonInitial) s' ≠ 0 := by
        simpa [twoStepEnv2D] using htr
      have hs'3 : s' = ⟨3, by decide⟩ := by_contra fun h ↦ htr' (by simp [PMF.pure_apply, h])
      exact False.elim (hnt (by simp [hs'3, twoStepEnv2D]))
    · obtain ⟨s', htr, hnt⟩ := hcont
      have htr' : (PMF.pure ⟨3, by decide⟩ : PMF twoStepEnv2D.NonInitial) s' ≠ 0 := by
        simpa [twoStepEnv2D] using htr
      have hs'3 : s' = ⟨3, by decide⟩ := by_contra fun h ↦ htr' (by simp [PMF.pure_apply, h])
      exact False.elim (hnt (by simp [hs'3, twoStepEnv2D]))
    · exact False.elim (hs (by simp [twoStepEnv2D]))

/-- Non-singleton initial polyhedral aspiration $\mathcal{E}_0 = \mathcal{V}^{\mathcal{R}}(s_0)$ on
`twoStepEnv2D`. -/
noncomputable def twoStepInitAspiration2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  refStateSimplex (fun i ↦ (twoStepPureRef2D i).toMarkovPolicy) twoStepEval2D
    twoStepEnv2D.initState

/-- Joint $d = 2$ non-vacuity witness instantiating `fulfillsAspiration_shrinkingPolicy` on a
non-singleton compact convex polyhedron in `twoStepEnv2D`. -/
theorem joint_shrinkingPolicy_witness_twoStep2D :
    Convex.IsCompactPolyhedron twoStepInitAspiration2D ∧
    twoStepInitAspiration2D.Nontrivial ∧
    ∃ π : MemoryPolicy twoStepEnv2D
        (ShrinkingMem isNondegenerateRefTuple_twoStep2D (fun _ ↦ (1 / 2 : ℝ))
          twoStepInitAspiration2D),
      FulfillsAspiration π twoStepEval2D twoStepInitAspiration2D := by
  classical
  let R' := fun i ↦ (twoStepPureRef2D i).toMarkovPolicy
  have hpoly : Convex.IsCompactPolyhedron twoStepInitAspiration2D :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨refStateSimplex_nonempty R' twoStepEval2D twoStepEnv2D.initState,
        Finset.univ.image (fun i ↦ markovStateVal (R' i) twoStepEval2D twoStepEnv2D.initState),
        by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, twoStepInitAspiration2D,
          refStateSimplex_def]⟩
  have hnontriv : twoStepInitAspiration2D.Nontrivial := by
    have hs₀ : (0 : Fin 4) ∉ twoStepEnv2D.termStates := by simp [twoStepEnv2D]
    refine ⟨markovStateVal (R' 0) twoStepEval2D 0,
      markovStateVal_mem_refStateSimplex R' twoStepEval2D 0 0,
      markovStateVal (R' 1) twoStepEval2D 0,
      markovStateVal_mem_refStateSimplex R' twoStepEval2D 0 1, ?_⟩
    have h0 : markovStateVal (R' 0) twoStepEval2D 0 = vec2 0 0 := by
      change markovStateVal _ _ (⟨0, hs₀⟩ : twoStepEnv2D.NonTerminal).1 = _
      rw [← pureStateVal_def, pureStateVal_eq_pureActionVal, pureActionVal_def]
      exact (twoStep_actionVal_zero 0).1
    have h1 : markovStateVal (R' 1) twoStepEval2D 0 = vec2 2 2 := by
      change markovStateVal _ _ (⟨0, hs₀⟩ : twoStepEnv2D.NonTerminal).1 = _
      rw [← pureStateVal_def, pureStateVal_eq_pureActionVal, pureActionVal_def]
      exact (twoStep_actionVal_zero 1).2.1
    rw [h0, h1]; intro heq
    have hc := congrFun (congrArg WithLp.ofLp heq) 0; simp [vec2] at hc
  let sampler : (s : twoStepEnv2D.NonTerminal) → (E_s : Set (EuclideanSpace ℝ (Fin 2))) →
      PMF ((i : Fin 4) →
        {a : Fin 3 // a ∈ directionalActionSet R' twoStepEval2D s (polytopeVertexCenter E_s) i}) :=
    fun s E_s ↦ PMF.pure fun i ↦
      ⟨(directionalActionSet_nonempty twoStepPureRef2D twoStepEval2D s
          (polytopeVertexCenter E_s) i).some,
        (directionalActionSet_nonempty twoStepPureRef2D twoStepEval2D s
          (polytopeVertexCenter E_s) i).some_mem⟩
  exact ⟨hpoly, hnontriv, shrinkingPolicy isNondegenerateRefTuple_twoStep2D (fun _ ↦ (1 / 2 : ℝ))
    sampler twoStepInitAspiration2D, fulfillsAspiration_shrinkingPolicy
      isNondegenerateRefTuple_twoStep2D (fun _ ↦ ⟨by norm_num, by norm_num⟩) sampler hpoly
      Subset.rfl⟩

/-- Concrete $d = 2$ strictness witness: on `twoStepEnv2D`, the segment
$\mathcal{E}_a = [Q^{\pi_0}(s_0, 0), Q^{\pi_1}(s_0, 0)] \subseteq \mathcal{Q}^{\mathcal{R}}(s_0, 0)$
satisfies $\mathcal{E}_a \subset \mathbb{E}_{s' \sim \mathcal{T}(s_0, 0)}[\{f(s_0, 0, s')\} +
\rho_{s_0, 0, s'}(\mathcal{E}_a)]$. -/
theorem strict_ssubset_pmfSetExpect_tracingMap_twoStep2D :
    let R' := fun i ↦ (twoStepPureRef2D i).toMarkovPolicy
    let s₀ : twoStepEnv2D.NonTerminal := ⟨0, by simp [twoStepEnv2D]⟩
    let hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R' i) twoStepEval2D s₀ 0) :=
      (isNondegenerateRefTuple_iff.mp isNondegenerateRefTuple_twoStep2D).2 s₀ 0
        ⟨⟨1, by decide⟩, by
          change twoStepEnv2D.trans ⟨0, s₀.2⟩ 0 ⟨1, _⟩ ≠ 0
          rw [twoStepEnv2D_trans_zero]; norm_num, by simp [twoStepEnv2D]⟩
    let E_a := segment ℝ (markovActionVal (R' 0) twoStepEval2D s₀ 0)
      (markovActionVal (R' 1) twoStepEval2D s₀ 0)
    E_a ⊆ refActionSimplex R' twoStepEval2D s₀ 0 ∧
      E_a ⊂ pmfSetExpect (twoStepEnv2D.trans s₀ 0)
        (fun s' ↦ {twoStepEval2D s₀ 0 s'} + tracingMap hQ s'.1 '' E_a) := by
  dsimp only
  set R' := fun i ↦ (twoStepPureRef2D i).toMarkovPolicy
  set s₀ : twoStepEnv2D.NonTerminal := ⟨0, by simp [twoStepEnv2D]⟩
  set hQ : AffineIndependent ℝ (fun i ↦ markovActionVal (R' i) twoStepEval2D s₀ 0) :=
    (isNondegenerateRefTuple_iff.mp isNondegenerateRefTuple_twoStep2D).2 s₀ 0
      ⟨⟨1, by decide⟩, by
        change twoStepEnv2D.trans ⟨0, s₀.2⟩ 0 ⟨1, _⟩ ≠ 0
        rw [twoStepEnv2D_trans_zero]; norm_num, by simp [twoStepEnv2D]⟩
  set E_a := segment ℝ (markovActionVal (R' 0) twoStepEval2D s₀ 0)
    (markovActionVal (R' 1) twoStepEval2D s₀ 0)
  obtain ⟨hq0, hq1, -⟩ := twoStep_actionVal_zero (hs₀ := s₀.2) 0
  obtain ⟨⟨-, h11, -⟩, ⟨h20, -, -⟩⟩ := twoStep_stateVal_interm
  have hEa_sub : E_a ⊆ refActionSimplex R' twoStepEval2D s₀ 0 :=
    (convex_refActionSimplex R' twoStepEval2D s₀ 0).segment_subset
      (markovActionVal_mem_refActionSimplex R' twoStepEval2D s₀ 0 0)
      (markovActionVal_mem_refActionSimplex R' twoStepEval2D s₀ 0 1)
  refine ⟨hEa_sub, (subset_pmfSetExpect_tracingMap_image hQ E_a).ssubset_of_ne fun heq ↦ ?_⟩
  let g : twoStepEnv2D.NonInitial → EuclideanSpace ℝ (Fin 2) := fun s' ↦
    if s'.1 = 1 then vec2 4 0 else vec2 0 0
  have hg_mem : pmfExpect (twoStepEnv2D.trans s₀ 0) g ∈
      pmfSetExpect (twoStepEnv2D.trans s₀ 0)
        (fun s' ↦ {twoStepEval2D s₀ 0 s'} + tracingMap hQ s'.1 '' E_a) := by
    refine pmfExpect_mem_pmfSetExpect fun ⟨sv, hsv⟩ hs' ↦ ?_
    have hf0 : twoStepEval2D s₀ 0 ⟨sv, hsv⟩ = 0 := by ext k; fin_cases k <;> rfl
    rw [hf0, singleton_zero, zero_add]
    fin_cases sv <;> dsimp only at hsv hs' ⊢
    · exact (hsv rfl).elim
    · refine ⟨_, right_mem_segment ℝ _ _, ?_⟩
      rw [tracingMap_markovActionVal]
      change markovStateVal (twoStepPureRef2D 1).toMarkovPolicy twoStepEval2D 1 =
        if (1 : Fin 4) = 1 then vec2 4 0 else vec2 0 0
      rw [h11]; simp
    · refine ⟨_, left_mem_segment ℝ _ _, ?_⟩
      rw [tracingMap_markovActionVal]
      change markovStateVal (twoStepPureRef2D 0).toMarkovPolicy twoStepEval2D 2 =
        if (2 : Fin 4) = 1 then vec2 4 0 else vec2 0 0
      rw [h20]; simp
    · exfalso
      change twoStepEnv2D.trans ⟨0, s₀.2⟩ 0 ⟨3, hsv⟩ ≠ 0 at hs'
      rw [twoStepEnv2D_trans_zero] at hs'
      simp at hs'
  have hg_val : pmfExpect (twoStepEnv2D.trans s₀ 0) g = vec2 2 0 := by
    have huniv : (Finset.univ : Finset twoStepEnv2D.NonInitial) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [pmfExpect_apply_fintype, huniv, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    change (twoStepEnv2D.trans ⟨0, s₀.2⟩ 0 ⟨1, _⟩).toReal • g ⟨1, _⟩ +
        ((twoStepEnv2D.trans ⟨0, s₀.2⟩ 0 ⟨2, _⟩).toReal • g ⟨2, _⟩ +
          (twoStepEnv2D.trans ⟨0, s₀.2⟩ 0 ⟨3, _⟩).toReal • g ⟨3, _⟩) = vec2 2 0
    rw [twoStepEnv2D_trans_zero, twoStepEnv2D_trans_zero, twoStepEnv2D_trans_zero]
    ext k; fin_cases k
    · simp [g, vec2]; norm_num
    · simp [g, vec2]
  rw [← heq, hg_val] at hg_mem
  obtain ⟨a, b, -, -, -, hab_eq⟩ := hg_mem
  rw [hq0, hq1] at hab_eq
  have hc0 := congrFun (congrArg WithLp.ofLp hab_eq) 0
  have hc1 := congrFun (congrArg WithLp.ofLp hab_eq) 1
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    vec2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  linarith

end TwoStepWitness

end Papers.arxiv_2408_04385
