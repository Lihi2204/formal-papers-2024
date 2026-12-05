module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, "Sequential choice
   functions and stability problems", arXiv:2401.00748 (v1), https://arxiv.org/abs/2401.00748v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_00748/README.md.
-/

public import Papers.arxiv_2401_00748.BipartiteLattice
public import Papers.arxiv_2401_00748.Disaggregation
public import Papers.arxiv_2401_00748.MultiDisaggregation
public import Papers.arxiv_2401_00748.WorkerInsertion
import Mathlib.Algebra.BigOperators.Fin

/-!
# Poset and Lattice Isomorphism, One-Sided Reductions, and Joint Intended-Domain Benchmark

This module completes the formalization of sequential-worker disaggregation under standard Lean
axioms: it proves that the stability equivalence `π_* : St(Ĩ) → St(I)` is an order isomorphism
(hence a lattice equivalence) for finite bipartite problems with sequential workers and cardinally
monotone firms, transfers existence, the explicit Alkan–Fleiner firm-join formula, bounded-lattice
structure, and Rural Hospitals cardinality invariance to `St(I)`, establishes the all-linear
reduction when one side is linear and the other side is sequential together with symmetric firm-side
disaggregation, and constructs a concrete non-degenerate intended-domain bipartite benchmark
witnessing all main theorems simultaneously on a non-singleton stability lattice.

## Main declarations

* `Papers.arxiv_2401_00748.Problem.image_proj_firmJoinContracts`,
  `Papers.arxiv_2401_00748.Problem.multiDisaggStableEquiv_le_iff`,
  `Papers.arxiv_2401_00748.Problem.multiDisaggStableOrderIso`,
  `Papers.arxiv_2401_00748.Problem.linearizeSequentialWorkers_stableOrderIso`: commutation of
  `MultiDisaggContract.proj` with `firmJoinContracts`, reflection of the firm-side Blair order
  `≼_M` under `multiDisaggStableEquiv`, and the canonical poset isomorphism `St(Ĩ) ≃o St(I)` for
  bipartite problems with sequential workers and cardinally monotone firms.
* `Papers.arxiv_2401_00748.Problem.nonempty_stableSystem_of_bipartite_sequential`,
  `Papers.arxiv_2401_00748.Problem.isStable_firmJoinContracts_of_sequential`,
  `Papers.arxiv_2401_00748.StableSystem.semilatticeSupOfBipartiteSequential`,
  `Papers.arxiv_2401_00748.StableSystem.contracts_sup_of_sequential`,
  `Papers.arxiv_2401_00748.StableSystem.agentMenu_sup_of_sequential_inl`,
  `Papers.arxiv_2401_00748.StableSystem.latticeOfBipartiteSequential`,
  `Papers.arxiv_2401_00748.StableSystem.boundedOrderOfBipartiteSequential`: existence of stable
  contract systems, stability of `firmJoinContracts`, and the transferred join-semilattice,
  lattice, and bounded-order structures on `St(I)` extending `partialOrderOfWorkersNonInteracting`
  definitionally.
* `Papers.arxiv_2401_00748.StableSystem.ncard_agentMenu_inl_eq_of_sequential`,
  `Papers.arxiv_2401_00748.StableSystem.ncard_agentMenu_inr_eq_of_sequential`,
  `Papers.arxiv_2401_00748.StableSystem.agentMenu_inr_eq_empty_iff_of_sequential`: Rural Hospitals
  firm/worker contract-count invariance and unmatched-worker invariance for sequential workers.
* `Papers.arxiv_2401_00748.Problem.linearizeSequentialWorkers_isLinearAgent`,
  `Papers.arxiv_2401_00748.Frame.swapSides`,
  `Papers.arxiv_2401_00748.Problem.swapSides`,
  `Papers.arxiv_2401_00748.Problem.swapSidesStableEquiv`,
  `Papers.arxiv_2401_00748.Problem.linearizeSequentialFirms`,
  `Papers.arxiv_2401_00748.Problem.linearizeSequentialFirms_stableEquiv`,
  `Papers.arxiv_2401_00748.Problem.linearizeSequentialFirms_isLinearAgent`: reduction to an
  all-linear classical matching problem when firms are linear and workers are sequential, and
  symmetric firm-side disaggregation via `swapSides`.
* `Papers.arxiv_2401_00748.intendedBenchmarkProblem`,
  `Papers.arxiv_2401_00748.intendedBenchmarkProblem_joint_witness`: explicit 2-firm, 2-worker,
  5-contract bipartite benchmark with a non-commutative quota-2 sequential worker, a quota-2
  cardinally monotone firm, and a 2-element stability lattice (`⊥ < ⊤`) simultaneously instantiating
  single-worker disaggregation, multi-worker disaggregation, and the poset/lattice isomorphism.

## Source correspondence

* Section 4 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 317–330):
  - Proposition 4 (`multiDisaggStableEquiv_le_iff`, `multiDisaggStableOrderIso`,
    `linearizeSequentialWorkers_stableOrderIso`) proved via the explicit Alkan–Fleiner join formula
    in the disaggregated problem (`image_proj_firmJoinContracts`).
  - Transferred existence and lattice equivalence on `St(I)`
    (`nonempty_stableSystem_of_bipartite_sequential`, `semilatticeSupOfBipartiteSequential`,
    `latticeOfBipartiteSequential`, `boundedOrderOfBipartiteSequential`,
    `linearizeSequentialWorkers_stableOrderIso_map_sup`).
* Section 5 of `arXiv:2401.00748v1` (`sequent-3.tex`,
  lines 334, 336, 403–404):
  - Rural Hospitals invariance when workers are sequential and firms are cardinally monotone
    (`ncard_agentMenu_inl_eq_of_sequential`, `ncard_agentMenu_inr_eq_of_sequential`,
    `agentMenu_inr_eq_empty_iff_of_sequential`).
  - Symmetric firm-side disaggregation (`Frame.swapSides`, `Problem.swapSides`,
    `swapSidesStableEquiv`, `linearizeSequentialFirms`, `linearizeSequentialFirms_stableEquiv`).
  - Reduction to all-linear agents when firms are linear and workers are sequential, or vice versa
    (`linearizeSequentialWorkers_isLinearAgent`, `linearizeSequentialFirms_isLinearAgent`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-! ### Order Isomorphism, Transferred Stability Lattice, and Rural Hospitals for Sequential
Workers -/

private theorem ncard_iUnion_fin_of_pairwise_disjoint {α : Type*} [Finite α] {n : ℕ}
    {A : Fin n → Set α} (hDisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    (⋃ i : Fin n, A i).ncard = ∑ i : Fin n, (A i).ncard := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hSplit : (⋃ i : Fin (n + 1), A i) = A 0 ∪ ⋃ j : Fin n, A j.succ := by
      ext x; simp [Fin.exists_fin_succ]
    have hDisj0 : Disjoint (A 0) (⋃ j : Fin n, A j.succ) :=
      Set.disjoint_iUnion_right.mpr fun j ↦ hDisj (Fin.succ_ne_zero j).symm
    have hDisjSucc : Pairwise fun i j : Fin n ↦ Disjoint (A i.succ) (A j.succ) :=
      fun _ _ hij ↦ hDisj (Fin.succ_inj.not.mpr hij)
    rw [hSplit, Set.ncard_union_eq hDisj0 (Set.toFinite _) (Set.toFinite _),
      ih hDisjSucc, Fin.sum_univ_succ]

namespace Problem

section PosetAndLatticeIsomorphism

variable {M W E : Type*}

/-- Projecting the Alkan–Fleiner firm-join `firmJoinContracts` of `multiDisaggProblem` along
`MultiDisaggContract.proj` yields the Alkan–Fleiner firm-join of the projected contract sets in
`I`. -/
theorem image_proj_firmJoinContracts (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (q : W → ℕ)
    (Cw : ∀ w : W, Fin (q w) → ChoiceFunction (I.AgentContract (Sum.inr w)))
    (hCwPlott : ∀ w j, (Cw w j).IsPlott) (A B : Set (MultiDisaggContract I q)) :
    MultiDisaggContract.proj ''
        ((I.multiDisaggProblem hBip.workersNonInteracting q Cw hCwPlott).firmJoinContracts
          (I.multiDisaggProblem_isBipartite q Cw hCwPlott hBip) A B) =
      I.firmJoinContracts hBip (MultiDisaggContract.proj '' A) (MultiDisaggContract.proj '' B) := by
  let hNI := hBip.workersNonInteracting
  let hBip' := I.multiDisaggProblem_isBipartite q Cw hCwPlott hBip
  have hMenus : ∀ m : M,
      I.agentMenu (Sum.inl m)
          (MultiDisaggContract.proj ''
            (I.multiDisaggProblem hNI q Cw hCwPlott).firmJoinContracts hBip' A B) =
        I.agentMenu (Sum.inl m)
          (I.firmJoinContracts hBip
            (MultiDisaggContract.proj '' A) (MultiDisaggContract.proj '' B)) := fun m ↦
    (I.image_proj_agentMenu_inl hNI q Cw hCwPlott m _).symm.trans <|
      (congrArg (I.multiFirmProj hNI q m '' ·)
        ((I.multiDisaggProblem hNI q Cw hCwPlott).agentMenu_firmJoinContracts_inl
          hBip' A B m)).trans <|
      (I.image_proj_choice_inl hNI q Cw hCwPlott m _).trans <|
      (congrArg (I.choice (Sum.inl m))
        ((Set.image_union _ _ _).trans (congrArg₂ Set.union
          (I.image_proj_agentMenu_inl hNI q Cw hCwPlott m A)
          (I.image_proj_agentMenu_inl hNI q Cw hCwPlott m B)))).trans
      (I.agentMenu_firmJoinContracts_inl hBip _ _ m).symm
  calc
    MultiDisaggContract.proj '' _ =
        ⋃ m : M, Subtype.val '' I.agentMenu (Sum.inl m) (MultiDisaggContract.proj '' _) :=
      (hBip.iUnion_image_agentMenu_inl _).symm
    _ = ⋃ m : M, Subtype.val '' I.agentMenu (Sum.inl m)
          (I.firmJoinContracts hBip
            (MultiDisaggContract.proj '' A) (MultiDisaggContract.proj '' B)) := by
      simp only [hMenus]
    _ = I.firmJoinContracts hBip
          (MultiDisaggContract.proj '' A) (MultiDisaggContract.proj '' B) :=
      hBip.iUnion_image_agentMenu_inl _

/-- For a finite bipartite problem with cardinally monotone firms and linear worker stages whose
sequential composition equals `I.choice (Sum.inr w)`, `multiDisaggStableEquiv` preserves and
reflects the firm-side Blair partial order `≤`. -/
theorem multiDisaggStableEquiv_le_iff [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (q : W → ℕ) (Cw : ∀ w : W, Fin (q w) → ChoiceFunction (I.AgentContract (Sum.inr w)))
    (hCwPlott : ∀ w j, (Cw w j).IsPlott) (hCwLin : ∀ w j, (Cw w j).IsLinear)
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (S' T' : StableSystem (I.multiDisaggProblem hBip.workersNonInteracting q Cw hCwPlott)) :
    I.multiDisaggStableEquiv hBip.workersNonInteracting q Cw hCwPlott hCwSeq S' ≤
        I.multiDisaggStableEquiv hBip.workersNonInteracting q Cw hCwPlott hCwSeq T' ↔
      S' ≤ T' := by
  let hNI := hBip.workersNonInteracting
  have : Finite (MultiDisaggContract I q) := MultiDisaggContract.finite_of_workersNonInteracting hNI
  let hBip' := I.multiDisaggProblem_isBipartite q Cw hCwPlott hBip
  have hLinW' : ∀ wj : MultiDisaggWorker W q,
      (I.multiDisaggProblem hNI q Cw hCwPlott).IsLinearAgent (Sum.inr wj) :=
    fun wj ↦ I.multiDisaggProblem_isLinearAgent_inr hNI q Cw hCwPlott (hCwLin wj.1 wj.2)
  have hCardM' : ∀ m : M,
      (I.multiDisaggProblem hNI q Cw hCwPlott).IsCardinallyMonotoneAgent (Sum.inl m) :=
    fun m ↦ I.multiDisaggProblem_isCardinallyMonotoneAgent_inl hNI q Cw hCwPlott (hCardM m)
  let supI' := StableSystem.semilatticeSupOfBipartite hBip' hLinW' hCardM'
  let eqv := I.multiDisaggStableEquiv hNI q Cw hCwPlott hCwSeq
  refine ⟨fun hLe ↦ ?_, fun hLe ↦ I.monotone_multiDisaggStableEquiv hNI q Cw hCwPlott hCwSeq hLe⟩
  let J' := supI'.sup S' T'
  have hSLeJ : S' ≤ J' := @SemilatticeSup.le_sup_left _ supI' S' T'
  let S := eqv S'
  let T := eqv T'
  have hMenuEq : ∀ m : M,
      I.agentMenu (Sum.inl m) (eqv J').contracts = I.agentMenu (Sum.inl m) T.contracts := fun m ↦ by
    have hBlair : (I.choice (Sum.inl m)).BlairLe
        (I.agentMenu (Sum.inl m) S.contracts) (I.agentMenu (Sum.inl m) T.contracts) :=
      (I.agentLe_iff _ _ _).mp ((I.firmLe_iff _ _).mp ((StableSystem.le_iff S T).mp hLe) m)
    rw [I.multiDisaggStableEquiv_apply_contracts,
      StableSystem.contracts_sup hBip' hLinW' hCardM' S' T',
      I.image_proj_firmJoinContracts hBip q Cw hCwPlott S'.contracts T'.contracts,
      ← I.multiDisaggStableEquiv_apply_contracts hNI q Cw hCwPlott hCwSeq S',
      ← I.multiDisaggStableEquiv_apply_contracts hNI q Cw hCwPlott hCwSeq T',
      I.agentMenu_firmJoinContracts_inl hBip S.contracts T.contracts m,
      (I.isConsistent (Sum.inl m)).apply_union_eq_of_blairLe hBlair,
      (T.isAcceptableFor (Sum.inl m)).choice_eq]
  have hContractsEq : (eqv J').contracts = T.contracts := by
    calc
      (eqv J').contracts = ⋃ m : M, Subtype.val '' I.agentMenu (Sum.inl m) (eqv J').contracts :=
        (hBip.iUnion_image_agentMenu_inl _).symm
      _ = ⋃ m : M, Subtype.val '' I.agentMenu (Sum.inl m) T.contracts := by simp only [hMenuEq]
      _ = T.contracts := hBip.iUnion_image_agentMenu_inl _
  exact eqv.injective (StableSystem.ext hContractsEq) ▸ hSLeJ

section MultiDisaggOrderIsoAPI

variable [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (q : W → ℕ)
  (Cw : ∀ w : W, Fin (q w) → ChoiceFunction (I.AgentContract (Sum.inr w)))
  (hCwLin : ∀ w j, (Cw w j).IsLinear)
  (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w))
  (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))

/-- Order isomorphism `St(Ĩ) ≃o St(I)` between stable contract systems of `multiDisaggProblem` and
stable contract systems of `I` (with respect to the firm-side Blair orders) for a finite bipartite
problem with linear worker stages and cardinally monotone firms. -/
noncomputable def multiDisaggStableOrderIso :
    StableSystem (I.multiDisaggProblem hBip.workersNonInteracting q Cw
      (fun w j ↦ (hCwLin w j).isPlott)) ≃o StableSystem I where
  toEquiv := I.multiDisaggStableEquiv hBip.workersNonInteracting q Cw
    (fun w j ↦ (hCwLin w j).isPlott) hCwSeq
  map_rel_iff' := I.multiDisaggStableEquiv_le_iff hBip q Cw
    (fun w j ↦ (hCwLin w j).isPlott) hCwLin hCwSeq hCardM _ _

/-- Underlying equivalence of `multiDisaggStableOrderIso`. -/
@[simp] theorem toEquiv_multiDisaggStableOrderIso :
    (I.multiDisaggStableOrderIso hBip q Cw hCwLin hCwSeq hCardM).toEquiv =
      I.multiDisaggStableEquiv hBip.workersNonInteracting q Cw
        (fun w j ↦ (hCwLin w j).isPlott) hCwSeq := by rfl

/-- Forward application of `multiDisaggStableOrderIso` agrees with `multiDisaggStableEquiv`. -/
@[simp, grind =] theorem multiDisaggStableOrderIso_apply
    (S' : StableSystem (I.multiDisaggProblem hBip.workersNonInteracting q Cw
      (fun w j ↦ (hCwLin w j).isPlott))) :
    I.multiDisaggStableOrderIso hBip q Cw hCwLin hCwSeq hCardM S' =
      I.multiDisaggStableEquiv hBip.workersNonInteracting q Cw
        (fun w j ↦ (hCwLin w j).isPlott) hCwSeq S' := by rfl

/-- Inverse application of `multiDisaggStableOrderIso` agrees with `multiDisaggStableEquiv.symm`. -/
@[simp, grind =] theorem multiDisaggStableOrderIso_symm_apply (S : StableSystem I) :
    (I.multiDisaggStableOrderIso hBip q Cw hCwLin hCwSeq hCardM).symm S =
      (I.multiDisaggStableEquiv hBip.workersNonInteracting q Cw
        (fun w j ↦ (hCwLin w j).isPlott) hCwSeq).symm S := by rfl

end MultiDisaggOrderIsoAPI

/-- Canonical poset isomorphism `St(linearizeSequentialWorkers) ≃o St(I)` (with respect to the
firm-side Blair orders) for any finite bipartite stability problem with sequential workers and
cardinally monotone firms. -/
noncomputable def linearizeSequentialWorkers_stableOrderIso [Finite E]
    (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m)) :
    StableSystem (I.linearizeSequentialWorkers hBip.workersNonInteracting hSeqW) ≃o
      StableSystem I where
  toEquiv := I.linearizeSequentialWorkers_stableEquiv hBip.workersNonInteracting hSeqW
  map_rel_iff' {S' T'} := by
    have hEq : ∀ U' : StableSystem (I.linearizeSequentialWorkers hBip.workersNonInteracting hSeqW),
        I.linearizeSequentialWorkers_stableEquiv hBip.workersNonInteracting hSeqW U' =
          I.multiDisaggStableEquiv hBip.workersNonInteracting (I.sequentialWorkerQuota hSeqW)
            (I.sequentialWorkerStageCF hSeqW)
            (fun w j ↦ (I.sequentialWorkerStageCF_isLinear hSeqW w j).isPlott)
            (I.choice_inr_eq_seqFin_sequentialWorkerStageCF hSeqW) U' := fun U' ↦
      StableSystem.ext <|
        (I.linearizeSequentialWorkers_stableEquiv_apply_contracts _ hSeqW U').trans
          (I.multiDisaggStableEquiv_apply_contracts _ _ _ _ _ U').symm
    rw [hEq S', hEq T']
    exact I.multiDisaggStableEquiv_le_iff hBip (I.sequentialWorkerQuota hSeqW)
      (I.sequentialWorkerStageCF hSeqW)
      (fun w j ↦ (I.sequentialWorkerStageCF_isLinear hSeqW w j).isPlott)
      (I.sequentialWorkerStageCF_isLinear hSeqW)
      (I.choice_inr_eq_seqFin_sequentialWorkerStageCF hSeqW) hCardM S' T'

section LinearizeWorkersOrderIsoAPI

variable [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
  (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
  (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))

/-- Underlying equivalence of `linearizeSequentialWorkers_stableOrderIso`. -/
@[simp] theorem toEquiv_linearizeSequentialWorkers_stableOrderIso :
    (I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM).toEquiv =
      I.linearizeSequentialWorkers_stableEquiv hBip.workersNonInteracting hSeqW := by rfl

/-- Forward application of `linearizeSequentialWorkers_stableOrderIso` agrees with
`linearizeSequentialWorkers_stableEquiv`. -/
@[simp, grind =] theorem linearizeSequentialWorkers_stableOrderIso_apply
    (S' : StableSystem (I.linearizeSequentialWorkers hBip.workersNonInteracting hSeqW)) :
    I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM S' =
      I.linearizeSequentialWorkers_stableEquiv hBip.workersNonInteracting hSeqW S' := by rfl

/-- Inverse application of `linearizeSequentialWorkers_stableOrderIso` agrees with
`linearizeSequentialWorkers_stableEquiv.symm`. -/
@[simp, grind =] theorem linearizeSequentialWorkers_stableOrderIso_symm_apply
    (S : StableSystem I) :
    (I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM).symm S =
      (I.linearizeSequentialWorkers_stableEquiv hBip.workersNonInteracting hSeqW).symm S := by rfl

/-- `linearizeSequentialWorkers_stableOrderIso` agrees with `multiDisaggStableOrderIso` applied to
`sequentialWorkerQuota` and `sequentialWorkerStageCF`. -/
theorem linearizeSequentialWorkers_stableOrderIso_eq :
    I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM =
      I.multiDisaggStableOrderIso hBip (I.sequentialWorkerQuota hSeqW)
        (I.sequentialWorkerStageCF hSeqW) (I.sequentialWorkerStageCF_isLinear hSeqW)
        (I.choice_inr_eq_seqFin_sequentialWorkerStageCF hSeqW) hCardM :=
  OrderIso.ext <| funext fun S' ↦ StableSystem.ext <|
    (I.linearizeSequentialWorkers_stableEquiv_apply_contracts _ hSeqW S').trans
      (I.multiDisaggStableEquiv_apply_contracts _ _ _ _ _ S').symm

end LinearizeWorkersOrderIsoAPI

/-- Existence of a stable contract system in any finite bipartite stability problem with sequential
workers and cardinally monotone firms, obtained by pushing forward
`nonempty_stableSystem_of_bipartite` along `linearizeSequentialWorkers_stableEquiv`. -/
theorem nonempty_stableSystem_of_bipartite_sequential [Finite E] (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m)) :
    Nonempty (StableSystem I) := by
  have : Finite (MultiDisaggContract I (I.sequentialWorkerQuota hSeqW)) :=
    MultiDisaggContract.finite_of_workersNonInteracting hBip.workersNonInteracting
  rcases (I.linearizeSequentialWorkers hBip.workersNonInteracting
      hSeqW).nonempty_stableSystem_of_bipartite
      (I.linearizeSequentialWorkers_isBipartite hBip hSeqW)
      (I.linearizeSequentialWorkers_isLinearAgent_inr hBip.workersNonInteracting hSeqW)
      (fun m ↦ I.linearizeSequentialWorkers_isCardinallyMonotoneAgent_inl
        hBip.workersNonInteracting hSeqW (hCardM m)) with ⟨S'⟩
  exact ⟨I.linearizeSequentialWorkers_stableEquiv hBip.workersNonInteracting hSeqW S'⟩

/-- For a finite bipartite problem with sequential workers and cardinally monotone firms, the
explicit Alkan–Fleiner firm-join `firmJoinContracts` of any two stable systems is stable in `I`. -/
theorem isStable_firmJoinContracts_of_sequential [Finite E] {I : Problem (M ⊕ W) E}
    (hBip : I.IsBipartite) (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (S T : StableSystem I) :
    I.IsStable (I.firmJoinContracts hBip S.contracts T.contracts) := by
  let hNI := hBip.workersNonInteracting
  have : Finite (MultiDisaggContract I (I.sequentialWorkerQuota hSeqW)) :=
    MultiDisaggContract.finite_of_workersNonInteracting hNI
  let eqv := I.linearizeSequentialWorkers_stableEquiv hNI hSeqW
  let S' := eqv.symm S
  let T' := eqv.symm T
  let J' : StableSystem (I.linearizeSequentialWorkers hNI hSeqW) :=
    (StableSystem.semilatticeSupOfBipartite
      (I.linearizeSequentialWorkers_isBipartite hBip hSeqW)
      (I.linearizeSequentialWorkers_isLinearAgent_inr hNI hSeqW)
      (fun m ↦ I.linearizeSequentialWorkers_isCardinallyMonotoneAgent_inl hNI hSeqW
        (hCardM m))).sup S' T'
  have hProj : ∀ U : StableSystem I,
      MultiDisaggContract.proj '' (eqv.symm U).contracts = U.contracts := fun U ↦ by
    rw [← I.linearizeSequentialWorkers_stableEquiv_apply_contracts hNI hSeqW (eqv.symm U)]
    exact congrArg StableSystem.contracts (eqv.apply_symm_apply U)
  have hEq : (eqv J').contracts = I.firmJoinContracts hBip S.contracts T.contracts := by
    rw [I.linearizeSequentialWorkers_stableEquiv_apply_contracts, StableSystem.contracts_sup]
    change MultiDisaggContract.proj ''
      (I.multiDisaggProblem hNI _ _ _).firmJoinContracts _ S'.contracts T'.contracts = _
    rw [I.image_proj_firmJoinContracts hBip _ _ _ S'.contracts T'.contracts, hProj S, hProj T]
  exact hEq ▸ (eqv J').isStable

end PosetAndLatticeIsomorphism

end Problem

namespace StableSystem

section FiniteBipartiteSequentialLattice

variable {M W E : Type*} [Finite E] {I : Problem (M ⊕ W) E}
  (hBip : I.IsBipartite)
  (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
  (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
include hBip hSeqW hCardM

/-- Explicit Alkan–Fleiner join-semilattice structure on `StableSystem I` for a finite bipartite
problem with sequential workers and cardinally monotone firms, extending
`partialOrderOfWorkersNonInteracting hBip.workersNonInteracting` definitionally. -/
@[expose, instance_reducible]
noncomputable def semilatticeSupOfBipartiteSequential : SemilatticeSup (StableSystem I) :=
  { partialOrderOfWorkersNonInteracting hBip.workersNonInteracting with
    sup S T := ⟨I.firmJoinContracts hBip S.contracts T.contracts, by
      exact I.isStable_firmJoinContracts_of_sequential hBip hSeqW hCardM S T⟩
    le_sup_left := by
      intro S T; rw [StableSystem.le_iff, Problem.firmLe_iff]; intro m
      rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_firmJoinContracts_inl,
        (I.isPlott _).apply_union_right, Set.union_eq_self_of_subset_left Set.subset_union_left]
    le_sup_right := by
      intro S T; rw [StableSystem.le_iff, Problem.firmLe_iff]; intro m
      rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_firmJoinContracts_inl,
        (I.isPlott _).apply_union_right, Set.union_eq_self_of_subset_left Set.subset_union_right]
    sup_le := by
      intro S T U hSU hTU
      rw [StableSystem.le_iff, Problem.firmLe_iff] at hSU hTU ⊢; intro m
      rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_firmJoinContracts_inl,
        (I.isPlott _).apply_union_left, Set.union_assoc, ← (I.isPlott _).apply_union_right,
        (I.isConsistent (Sum.inl m)).apply_union_eq_of_blairLe ((I.agentLe_iff _ _ _).mp (hTU m)),
        (U.isAcceptableFor (Sum.inl m)).choice_eq,
        (I.isConsistent (Sum.inl m)).apply_union_eq_of_blairLe ((I.agentLe_iff _ _ _).mp (hSU m))]
      exact (I.choice (Sum.inl m)).apply_subset _ }

/-- Underlying contract set of the join in `semilatticeSupOfBipartiteSequential`. -/
@[simp, grind =] theorem contracts_sup_of_sequential (S T : StableSystem I) :
    ((semilatticeSupOfBipartiteSequential hBip hSeqW hCardM).sup S T).contracts =
      I.firmJoinContracts hBip S.contracts T.contracts := by rfl

/-- Explicit Alkan–Fleiner firm-join menu formula `(S ⊔ T)(m) = C_m(S(m) ∪ T(m))` on
`StableSystem I` when workers are sequential and firms are cardinally monotone. -/
@[grind =] theorem agentMenu_sup_of_sequential_inl (S T : StableSystem I) (m : M) :
    I.agentMenu (Sum.inl m)
        ((semilatticeSupOfBipartiteSequential hBip hSeqW hCardM).sup S T).contracts =
      I.choice (Sum.inl m) (I.agentMenu (Sum.inl m) S.contracts ∪
        I.agentMenu (Sum.inl m) T.contracts) :=
  I.agentMenu_firmJoinContracts_inl hBip S.contracts T.contracts m

/-- `semilatticeSupOfBipartiteSequential` extends `partialOrderOfWorkersNonInteracting`
definitionally. -/
theorem toPartialOrder_semilatticeSupOfBipartiteSequential :
    (semilatticeSupOfBipartiteSequential hBip hSeqW hCardM).toPartialOrder =
      partialOrderOfWorkersNonInteracting hBip.workersNonInteracting := by rfl

/-- `linearizeSequentialWorkers_stableOrderIso` commutes with the explicit Alkan–Fleiner joins of
`semilatticeSupOfBipartite` and `semilatticeSupOfBipartiteSequential`. -/
theorem linearizeSequentialWorkers_stableOrderIso_map_sup
    (S' T' : StableSystem (I.linearizeSequentialWorkers hBip.workersNonInteracting hSeqW)) :
    have := MultiDisaggContract.finite_of_workersNonInteracting
      (q := I.sequentialWorkerQuota hSeqW) hBip.workersNonInteracting
    I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM
        ((semilatticeSupOfBipartite
          (I.linearizeSequentialWorkers_isBipartite hBip hSeqW)
          (I.linearizeSequentialWorkers_isLinearAgent_inr hBip.workersNonInteracting hSeqW)
          (fun m ↦ I.linearizeSequentialWorkers_isCardinallyMonotoneAgent_inl
            hBip.workersNonInteracting hSeqW (hCardM m))).sup S' T') =
      (semilatticeSupOfBipartiteSequential hBip hSeqW hCardM).sup
        (I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM S')
        (I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM T') := by
  have := MultiDisaggContract.finite_of_workersNonInteracting
    (q := I.sequentialWorkerQuota hSeqW) hBip.workersNonInteracting
  apply StableSystem.ext
  simp only [Problem.linearizeSequentialWorkers_stableOrderIso_apply,
    Problem.linearizeSequentialWorkers_stableEquiv_apply_contracts,
    contracts_sup, contracts_sup_of_sequential]
  exact I.image_proj_firmJoinContracts hBip _ _ _ S'.contracts T'.contracts

/-- Transferred bounded-order structure on `StableSystem I` for a finite bipartite problem with
sequential workers and cardinally monotone firms, obtained via
`linearizeSequentialWorkers_stableOrderIso`. -/
@[expose, instance_reducible]
noncomputable def boundedOrderOfBipartiteSequential : BoundedOrder (StableSystem I) :=
  let iso := I.linearizeSequentialWorkers_stableOrderIso hBip hSeqW hCardM
  let bo := boundedOrderOfBipartite (I.linearizeSequentialWorkers_isBipartite hBip hSeqW)
  { bot := iso bo.bot
    bot_le := by intro T; rw [← iso.apply_symm_apply T, iso.map_rel_iff]; exact bo.bot_le _
    top := iso bo.top
    le_top := by intro T; rw [← iso.apply_symm_apply T, iso.map_rel_iff]; exact bo.le_top _ }

/-- The bottom element of `boundedOrderOfBipartiteSequential` coincides with the Fleiner least-fixed
point stable system `(orderBotOfBipartite hBip).bot`. -/
theorem bot_boundedOrderOfBipartiteSequential_eq :
    (boundedOrderOfBipartiteSequential hBip hSeqW hCardM).bot = (orderBotOfBipartite hBip).bot :=
  @le_antisymm _ (partialOrderOfWorkersNonInteracting hBip.workersNonInteracting) _ _
    ((boundedOrderOfBipartiteSequential hBip hSeqW hCardM).bot_le _)
    ((orderBotOfBipartite hBip).bot_le _)

/-- The top element of `boundedOrderOfBipartiteSequential` coincides with the Fleiner greatest-fixed
point stable system `(orderTopOfBipartite hBip).top`. -/
theorem top_boundedOrderOfBipartiteSequential_eq :
    (boundedOrderOfBipartiteSequential hBip hSeqW hCardM).top = (orderTopOfBipartite hBip).top :=
  @le_antisymm _ (partialOrderOfWorkersNonInteracting hBip.workersNonInteracting) _ _
    ((orderTopOfBipartite hBip).le_top _)
    ((boundedOrderOfBipartiteSequential hBip hSeqW hCardM).le_top _)

/-- Lattice structure on `StableSystem I` for a finite bipartite problem with sequential workers
and cardinally monotone firms, extending `semilatticeSupOfBipartiteSequential` definitionally. -/
@[instance_reducible]
noncomputable def latticeOfBipartiteSequential : Lattice (StableSystem I) :=
  let supI := semilatticeSupOfBipartiteSequential hBip hSeqW hCardM
  let botI := (boundedOrderOfBipartiteSequential hBip hSeqW hCardM).toOrderBot
  let low (S T : StableSystem I) := (Set.toFinite {U : StableSystem I | U ≤ S ∧ U ≤ T}).toFinset
  { supI with
    inf S T := @Finset.sup _ _ supI botI (low S T) id
    inf_le_left S T := @Finset.sup_le _ _ supI botI (low S T) id S
      fun _ hU ↦ ((Set.Finite.mem_toFinset _).mp hU).1
    inf_le_right S T := @Finset.sup_le _ _ supI botI (low S T) id T
      fun _ hU ↦ ((Set.Finite.mem_toFinset _).mp hU).2
    le_inf U S T hUS hUT := @Finset.le_sup _ _ supI botI (low S T) id U
      ((Set.Finite.mem_toFinset _).mpr ⟨hUS, hUT⟩) }

/-- `latticeOfBipartiteSequential` extends `semilatticeSupOfBipartiteSequential` definitionally. -/
theorem toSemilatticeSup_latticeOfBipartiteSequential :
    (latticeOfBipartiteSequential hBip hSeqW hCardM).toSemilatticeSup =
      semilatticeSupOfBipartiteSequential hBip hSeqW hCardM := by rfl

/-- `latticeOfBipartiteSequential` extends `partialOrderOfWorkersNonInteracting` definitionally. -/
theorem toPartialOrder_latticeOfBipartiteSequential :
    (latticeOfBipartiteSequential hBip hSeqW hCardM).toPartialOrder =
      partialOrderOfWorkersNonInteracting hBip.workersNonInteracting := by rfl

/-- Rural Hospitals firm cardinality invariance for sequential workers: every firm `m : M` signs
the same number of contracts across all stable systems `S, T : StableSystem I`. -/
theorem ncard_agentMenu_inl_eq_of_sequential (S T : StableSystem I) (m : M) :
    (I.agentMenu (Sum.inl m) S.contracts).ncard = (I.agentMenu (Sum.inl m) T.contracts).ncard := by
  let hNI := hBip.workersNonInteracting
  let q := I.sequentialWorkerQuota hSeqW
  let Cw := I.sequentialWorkerStageCF hSeqW
  have : Finite (MultiDisaggContract I q) := MultiDisaggContract.finite_of_workersNonInteracting hNI
  let I' := I.linearizeSequentialWorkers hNI hSeqW
  let eqv := I.linearizeSequentialWorkers_stableEquiv hNI hSeqW
  have hCardLift : ∀ U : StableSystem I,
      (I.agentMenu (Sum.inl m) U.contracts).ncard =
        (I'.agentMenu (Sum.inl m) (eqv.symm U).contracts).ncard := fun U ↦ by
    have hProj : MultiDisaggContract.proj '' (eqv.symm U).contracts = U.contracts := by
      rw [← I.linearizeSequentialWorkers_stableEquiv_apply_contracts hNI hSeqW (eqv.symm U)]
      exact congrArg StableSystem.contracts (eqv.apply_symm_apply U)
    have hBij := (I.bijOn_proj_and_isStable_of_multiDisaggProblem hNI q Cw
      (fun w j ↦ (I.sequentialWorkerStageCF_isLinear hSeqW w j).isPlott)
      (I.choice_inr_eq_seqFin_sequentialWorkerStageCF hSeqW) (eqv.symm U).isStable).1
    have hInj : Set.InjOn (I.multiFirmProj hNI q m)
        ((I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) (eqv.symm U).contracts) :=
      fun x₁ h₁ x₂ h₂ hp ↦ Subtype.ext <| hBij.injOn
        (((I.multiDisaggFrame hNI q).mem_agentMenu_iff (Sum.inl m) _ x₁).mp h₁)
        (((I.multiDisaggFrame hNI q).mem_agentMenu_iff (Sum.inl m) _ x₂).mp h₂)
        (congrArg Subtype.val hp)
    rw [← hProj, ← I.image_multiFirmProj_agentMenu hNI q m]
    exact hInj.ncard_image
  rw [hCardLift S, hCardLift T]
  exact ncard_agentMenu_inl_eq (I.linearizeSequentialWorkers_isBipartite hBip hSeqW)
    (I.linearizeSequentialWorkers_isLinearAgent_inr hNI hSeqW)
    (fun m' ↦ I.linearizeSequentialWorkers_isCardinallyMonotoneAgent_inl hNI hSeqW (hCardM m'))
    (eqv.symm S) (eqv.symm T) m

/-- Rural Hospitals worker cardinality invariance for sequential workers: every sequential worker
`w : W` signs the same number of contracts across all stable systems `S, T : StableSystem I`. -/
theorem ncard_agentMenu_inr_eq_of_sequential (S T : StableSystem I) (w : W) :
    (I.agentMenu (Sum.inr w) S.contracts).ncard = (I.agentMenu (Sum.inr w) T.contracts).ncard := by
  let hNI := hBip.workersNonInteracting
  let q := I.sequentialWorkerQuota hSeqW
  let Cw := I.sequentialWorkerStageCF hSeqW
  have : Finite (MultiDisaggContract I q) := MultiDisaggContract.finite_of_workersNonInteracting hNI
  let I' := I.linearizeSequentialWorkers hNI hSeqW
  let eqv := I.linearizeSequentialWorkers_stableEquiv hNI hSeqW
  have hSumStages : ∀ U : StableSystem I,
      (I.agentMenu (Sum.inr w) U.contracts).ncard =
        ∑ j : Fin (q w), (I'.agentMenu (Sum.inr ⟨w, j⟩) (eqv.symm U).contracts).ncard := fun U ↦ by
    let U' := eqv.symm U
    have hProj : MultiDisaggContract.proj '' U'.contracts = U.contracts := by
      rw [← I.linearizeSequentialWorkers_stableEquiv_apply_contracts hNI hSeqW U']
      exact congrArg StableSystem.contracts (eqv.apply_symm_apply U)
    have hBij := (I.bijOn_proj_and_isStable_of_multiDisaggProblem hNI q Cw
      (fun w' j ↦ (I.sequentialWorkerStageCF_isLinear hSeqW w' j).isPlott)
      (I.choice_inr_eq_seqFin_sequentialWorkerStageCF hSeqW) U'.isStable).1
    have hUnion : I.agentMenu (Sum.inr w) U.contracts =
        ⋃ j : Fin (q w), I.multiStageMenu q w j U'.contracts := by
      rw [← hProj]
      ext ec; simp only [Frame.mem_agentMenu_iff, Set.mem_image, Set.mem_iUnion,
        Problem.mem_multiStageMenu_iff]
      refine ⟨fun ⟨te, hU, hp⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨.clone w j ec, hj, rfl⟩⟩
      cases te with
      | rest er => change er.val = ec.val at hp; exact False.elim (er.2 w (hp.symm ▸ ec.2))
      | clone w' j ec' =>
        change ec'.val = ec.val at hp
        have hw : w' = w := (Frame.workersNonInteracting_iff I.toFrame).mp hNI ec'.val
          ec'.2 (hp.symm ▸ ec.2)
        subst hw; exact ⟨j, Subtype.ext hp ▸ hU⟩
    have hDisj : Pairwise fun j₁ j₂ : Fin (q w) ↦
        Disjoint (I.multiStageMenu q w j₁ U'.contracts)
          (I.multiStageMenu q w j₂ U'.contracts) := fun j₁ j₂ hne ↦
      Set.disjoint_left.mpr fun ec h₁ h₂ ↦ hne <| Fin.ext <|
        congrArg MultiDisaggContract.stageIdx <| hBij.injOn
          ((I.mem_multiStageMenu_iff q w j₁ U'.contracts ec).mp h₁)
          ((I.mem_multiStageMenu_iff q w j₂ U'.contracts ec).mp h₂) rfl
    rw [hUnion, ncard_iUnion_fin_of_pairwise_disjoint hDisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hImg : I.multiCloneEquiv hNI q w j ''
        (I.multiDisaggFrame hNI q).agentMenu (Sum.inr ⟨w, j⟩) U'.contracts =
          I.multiStageMenu q w j U'.contracts := by
      ext ec; simp only [Set.mem_image, Problem.mem_multiStageMenu_iff]
      refine ⟨fun ⟨⟨_, ⟨ec', rfl⟩⟩, hS, hEq⟩ ↦ Subtype.ext (congrArg Subtype.val hEq) ▸
          ((I.multiDisaggFrame hNI q).mem_agentMenu_iff _ _ _).mp hS,
        fun hS ↦ ⟨⟨.clone w j ec, ⟨ec, rfl⟩⟩,
          ((I.multiDisaggFrame hNI q).mem_agentMenu_iff _ _ _).mpr hS, Subtype.ext rfl⟩⟩
    exact (congrArg Set.ncard hImg).symm.trans
      (Set.ncard_image_of_injective _ (I.multiCloneEquiv hNI q w j).injective)
  rw [hSumStages S, hSumStages T]
  refine Finset.sum_congr rfl fun j _ ↦
    ncard_agentMenu_inr_eq (I.linearizeSequentialWorkers_isBipartite hBip hSeqW)
      (I.linearizeSequentialWorkers_isLinearAgent_inr hNI hSeqW)
      (fun m' ↦ I.linearizeSequentialWorkers_isCardinallyMonotoneAgent_inl hNI hSeqW (hCardM m'))
      (eqv.symm S) (eqv.symm T) ⟨w, j⟩

/-- Rural Hospitals unmatched-worker invariance for sequential workers: the set of workers left
without contracts (`agentMenu = ∅`) is identical across all stable systems. -/
theorem agentMenu_inr_eq_empty_iff_of_sequential (S T : StableSystem I) (w : W) :
    I.agentMenu (Sum.inr w) S.contracts = ∅ ↔ I.agentMenu (Sum.inr w) T.contracts = ∅ := by
  rw [← Set.ncard_eq_zero (hs := Set.toFinite _), ← Set.ncard_eq_zero (hs := Set.toFinite _),
    ncard_agentMenu_inr_eq_of_sequential hBip hSeqW hCardM S T w]

end FiniteBipartiteSequentialLattice

end StableSystem

/-! ### All-Linear Reduction and Symmetric Firm-Side Disaggregation -/

section ReductionAndSymmetry

namespace Frame

variable {M W E : Type*}

/-- Swap the two agent sides `M` and `W` of a partitioned network frame `Frame (M ⊕ W) E` via
`Equiv.sumComm`. -/
@[expose]
def swapSides (F : Frame (M ⊕ W) E) : Frame (W ⊕ M) E where
  participates a e := F.participates (Equiv.sumComm W M a) e
  exists_ne_participates e := by
    rcases F.exists_ne_participates e with ⟨a₁, a₂, hne, ha₁, ha₂⟩
    exact ⟨Equiv.sumComm M W a₁, Equiv.sumComm M W a₂,
      fun h ↦ hne ((Equiv.sumComm M W).injective h),
      by simpa using ha₁, by simpa using ha₂⟩

/-- Definitional unfolding of `Frame.swapSides`. -/
theorem swapSides_def (F : Frame (M ⊕ W) E) :
    F.swapSides.participates = fun a e ↦ F.participates (Equiv.sumComm W M a) e := by rfl

/-- Left-side participation in `F.swapSides` is right-side participation in `F`. -/
@[simp, grind =] theorem participates_swapSides_inl (F : Frame (M ⊕ W) E) (w : W) (e : E) :
    F.swapSides.participates (Sum.inl w) e ↔ F.participates (Sum.inr w) e := Iff.rfl

/-- Right-side participation in `F.swapSides` is left-side participation in `F`. -/
@[simp, grind =] theorem participates_swapSides_inr (F : Frame (M ⊕ W) E) (m : M) (e : E) :
    F.swapSides.participates (Sum.inr m) e ↔ F.participates (Sum.inl m) e := Iff.rfl

/-- `Frame.swapSides` is involutive. -/
@[simp] theorem swapSides_swapSides (F : Frame (M ⊕ W) E) : F.swapSides.swapSides = F := by
  ext a e; cases a <;> rfl

/-- Restricted menu in `F.swapSides` agrees with the `Equiv.sumComm`-swapped menu in `F`. -/
theorem agentMenu_swapSides (F : Frame (M ⊕ W) E) (a : W ⊕ M) (S : Set E) :
    F.swapSides.agentMenu a S = F.agentMenu (Equiv.sumComm W M a) S :=
  Set.ext fun x ↦ (F.swapSides.mem_agentMenu_iff a S x).trans
    (F.mem_agentMenu_iff (Equiv.sumComm W M a) S x).symm

/-- Firms in `F` do not interact directly if and only if workers in `F.swapSides` do not interact
directly. -/
theorem firmsNonInteracting_iff_swapSides_workersNonInteracting (F : Frame (M ⊕ W) E) :
    F.FirmsNonInteracting ↔ F.swapSides.WorkersNonInteracting := by
  rw [Frame.firmsNonInteracting_iff, Frame.workersNonInteracting_iff]; rfl

/-- Workers in `F` do not interact directly if and only if firms in `F.swapSides` do not interact
directly. -/
theorem workersNonInteracting_iff_swapSides_firmsNonInteracting (F : Frame (M ⊕ W) E) :
    F.WorkersNonInteracting ↔ F.swapSides.FirmsNonInteracting := by
  rw [Frame.workersNonInteracting_iff, Frame.firmsNonInteracting_iff]; rfl

/-- Swapping agent sides preserves bipartiteness. -/
theorem isBipartite_swapSides_iff (F : Frame (M ⊕ W) E) :
    F.swapSides.IsBipartite ↔ F.IsBipartite := by
  rw [F.swapSides.isBipartite_iff_nonInteracting, F.isBipartite_iff_nonInteracting,
    ← F.workersNonInteracting_iff_swapSides_firmsNonInteracting,
    ← F.firmsNonInteracting_iff_swapSides_workersNonInteracting, and_comm]

end Frame

namespace Problem

variable {M W E : Type*}

/-- When all firms `M` are linear and all worker stage choice functions `Cw w j` are linear, every
agent in `multiDisaggProblem` is linear. -/
theorem multiDisaggProblem_isLinearAgent (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (Cw : ∀ w : W, Fin (q w) → ChoiceFunction (I.AgentContract (Sum.inr w)))
    (hCwPlott : ∀ w j, (Cw w j).IsPlott) (hLinM : ∀ m : M, I.IsLinearAgent (Sum.inl m))
    (hCwLin : ∀ w j, (Cw w j).IsLinear) (a : M ⊕ MultiDisaggWorker W q) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsLinearAgent a :=
  match a with
  | Sum.inl m => I.multiDisaggProblem_isLinearAgent_inl hNI q Cw hCwPlott (hLinM m)
  | Sum.inr wj => I.multiDisaggProblem_isLinearAgent_inr hNI q Cw hCwPlott (hCwLin wj.1 wj.2)

/-- All-linear reduction for sequential workers: when firms `M` are linear and non-interacting
workers `W` are sequential on a finite contract set `E`, every agent in
`I.linearizeSequentialWorkers hNI hSeqW` has a linear choice function. -/
theorem linearizeSequentialWorkers_isLinearAgent [Finite E] (I : Problem (M ⊕ W) E)
    (hNI : I.WorkersNonInteracting) (hLinM : ∀ m : M, I.IsLinearAgent (Sum.inl m))
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
    (a : M ⊕ MultiDisaggWorker W (I.sequentialWorkerQuota hSeqW)) :
    (I.linearizeSequentialWorkers hNI hSeqW).IsLinearAgent a :=
  match a with
  | Sum.inl m => I.linearizeSequentialWorkers_isLinearAgent_inl hNI hSeqW (hLinM m)
  | Sum.inr wj => I.linearizeSequentialWorkers_isLinearAgent_inr hNI hSeqW wj

/-- Swap the firm side `M` and worker side `W` of a stability problem `Problem (M ⊕ W) E`. -/
@[expose]
def swapSides (I : Problem (M ⊕ W) E) : Problem (W ⊕ M) E where
  toFrame := I.toFrame.swapSides
  choice a := I.choice (Equiv.sumComm W M a)
  isPlott a := I.isPlott (Equiv.sumComm W M a)

/-- Definitional unfolding of `Problem.swapSides`. -/
theorem swapSides_def (I : Problem (M ⊕ W) E) :
    I.swapSides = ⟨I.toFrame.swapSides, fun a ↦ I.choice (Equiv.sumComm W M a),
      fun a ↦ I.isPlott (Equiv.sumComm W M a)⟩ := by rfl

/-- Underlying frame of `I.swapSides`. -/
@[simp, grind =] theorem toFrame_swapSides (I : Problem (M ⊕ W) E) :
    I.swapSides.toFrame = I.toFrame.swapSides := by rfl

/-- Choice function of a left-side agent `Sum.inl w` in `I.swapSides`. -/
@[simp, grind =] theorem choice_swapSides_inl (I : Problem (M ⊕ W) E) (w : W) :
    I.swapSides.choice (Sum.inl w) = I.choice (Sum.inr w) := by rfl

/-- Choice function of a right-side agent `Sum.inr m` in `I.swapSides`. -/
@[simp, grind =] theorem choice_swapSides_inr (I : Problem (M ⊕ W) E) (m : M) :
    I.swapSides.choice (Sum.inr m) = I.choice (Sum.inl m) := by rfl

/-- `Problem.swapSides` is involutive. -/
@[simp] theorem swapSides_swapSides (I : Problem (M ⊕ W) E) : I.swapSides.swapSides = I :=
  Problem.ext (funext fun a ↦ funext fun _ ↦ by cases a <;> rfl)
    (Function.hfunext rfl fun a _ ha ↦ by cases ha; cases a <;> rfl)

/-- Firms in `I` do not interact directly if and only if workers in `I.swapSides` do not interact
directly. -/
theorem firmsNonInteracting_iff_swapSides_workersNonInteracting (I : Problem (M ⊕ W) E) :
    I.FirmsNonInteracting ↔ I.swapSides.WorkersNonInteracting :=
  I.toFrame.firmsNonInteracting_iff_swapSides_workersNonInteracting

/-- Workers in `I` do not interact directly if and only if firms in `I.swapSides` do not interact
directly. -/
theorem workersNonInteracting_iff_swapSides_firmsNonInteracting (I : Problem (M ⊕ W) E) :
    I.WorkersNonInteracting ↔ I.swapSides.FirmsNonInteracting :=
  I.toFrame.workersNonInteracting_iff_swapSides_firmsNonInteracting

/-- Right-side sequentiality in `I.swapSides` coincides with left-side sequentiality in `I`. -/
theorem swapSides_isSequentialAgent_inr_iff (I : Problem (M ⊕ W) E) (m : M) :
    I.swapSides.IsSequentialAgent (Sum.inr m) ↔ I.IsSequentialAgent (Sum.inl m) := by
  rw [Problem.isSequentialAgent_iff, Problem.isSequentialAgent_iff]; rfl

/-- Left-side linearity in `I.swapSides` coincides with right-side linearity in `I`. -/
theorem swapSides_isLinearAgent_inl_iff (I : Problem (M ⊕ W) E) (w : W) :
    I.swapSides.IsLinearAgent (Sum.inl w) ↔ I.IsLinearAgent (Sum.inr w) := by
  rw [Problem.isLinearAgent_iff, Problem.isLinearAgent_iff]; rfl

/-- Right-side linearity in `I.swapSides` coincides with left-side linearity in `I`. -/
theorem swapSides_isLinearAgent_inr_iff (I : Problem (M ⊕ W) E) (m : M) :
    I.swapSides.IsLinearAgent (Sum.inr m) ↔ I.IsLinearAgent (Sum.inl m) := by
  rw [Problem.isLinearAgent_iff, Problem.isLinearAgent_iff]; rfl

/-- Left-side cardinal monotonicity in `I.swapSides` coincides with right-side in `I`. -/
theorem swapSides_isCardinallyMonotoneAgent_inl_iff (I : Problem (M ⊕ W) E) (w : W) :
    I.swapSides.IsCardinallyMonotoneAgent (Sum.inl w) ↔ I.IsCardinallyMonotoneAgent (Sum.inr w) :=
  by rw [Problem.isCardinallyMonotoneAgent_iff, Problem.isCardinallyMonotoneAgent_iff]; rfl

/-- Right-side cardinal monotonicity in `I.swapSides` coincides with left-side in `I`. -/
theorem swapSides_isCardinallyMonotoneAgent_inr_iff (I : Problem (M ⊕ W) E) (m : M) :
    I.swapSides.IsCardinallyMonotoneAgent (Sum.inr m) ↔ I.IsCardinallyMonotoneAgent (Sum.inl m) :=
  by rw [Problem.isCardinallyMonotoneAgent_iff, Problem.isCardinallyMonotoneAgent_iff]; rfl

/-- Swapping sides preserves acceptability of any contract set `S` up to `Equiv.sumComm`. -/
theorem swapSides_isAcceptableFor_iff (I : Problem (M ⊕ W) E) (a : W ⊕ M) (S : Set E) :
    I.swapSides.IsAcceptableFor a S ↔ I.IsAcceptableFor (Equiv.sumComm W M a) S :=
  (I.swapSides.isAcceptableFor_iff a S).trans <|
    (Iff.of_eq (congrArg (I.choice (Equiv.sumComm W M a)).IsAcceptable
      (I.toFrame.agentMenu_swapSides a S))).trans (I.isAcceptableFor_iff _ S).symm

/-- Swapping sides preserves desirability of any contract `e` up to `Equiv.sumComm`. -/
theorem swapSides_isDesirableFor_iff (I : Problem (M ⊕ W) E) (a : W ⊕ M) (S : Set E) (e : E)
    (ha : I.swapSides.participates a e) :
    I.swapSides.IsDesirableFor a S e ha ↔ I.IsDesirableFor (Equiv.sumComm W M a) S e ha :=
  (I.swapSides.isDesirableFor_iff a S e ha).trans <|
    (Iff.of_eq (congrArg (fun M' ↦ (I.choice (Equiv.sumComm W M a)).IsDesirable M' ⟨e, ha⟩)
      (I.toFrame.agentMenu_swapSides a S))).trans (I.isDesirableFor_iff _ S e ha).symm

/-- Swapping sides preserves blocking contracts. -/
theorem swapSides_isBlocking_iff (I : Problem (M ⊕ W) E) (S : Set E) (e : E) :
    I.swapSides.IsBlocking S e ↔ I.IsBlocking S e := by
  rw [Problem.isBlocking_iff, Problem.isBlocking_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h a ha ↦ ?_,
      fun h a ha ↦ (I.swapSides_isDesirableFor_iff a S e ha).mpr (h (Equiv.sumComm W M a) ha)⟩
  cases a with
  | inl m => exact (I.swapSides_isDesirableFor_iff (Sum.inr m) S e ha).mp (h (Sum.inr m) ha)
  | inr w => exact (I.swapSides_isDesirableFor_iff (Sum.inl w) S e ha).mp (h (Sum.inl w) ha)

/-- A contract set `S` is stable in `I.swapSides` if and only if `S` is stable in `I`. -/
@[grind =] theorem swapSides_isStable_iff (I : Problem (M ⊕ W) E) (S : Set E) :
    I.swapSides.IsStable S ↔ I.IsStable S := by
  rw [Problem.isStable_iff, Problem.isStable_iff]
  refine and_congr
    ⟨fun h a ↦ ?_,
      fun h a ↦ (I.swapSides_isAcceptableFor_iff a S).mpr (h (Equiv.sumComm W M a))⟩
    (forall_congr' fun e ↦ not_congr (I.swapSides_isBlocking_iff S e))
  cases a with
  | inl m => exact (I.swapSides_isAcceptableFor_iff (Sum.inr m) S).mp (h (Sum.inr m))
  | inr w => exact (I.swapSides_isAcceptableFor_iff (Sum.inl w) S).mp (h (Sum.inl w))

/-- Identity-on-contracts equivalence `St(I.swapSides) ≃ St(I)`. -/
@[expose]
def swapSidesStableEquiv (I : Problem (M ⊕ W) E) : StableSystem I.swapSides ≃ StableSystem I where
  toFun S := ⟨S.contracts, (I.swapSides_isStable_iff S.contracts).mp S.isStable⟩
  invFun S := ⟨S.contracts, (I.swapSides_isStable_iff S.contracts).mpr S.isStable⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `swapSidesStableEquiv` acts as the identity on underlying contract sets. -/
@[simp, grind =] theorem swapSidesStableEquiv_apply_contracts (I : Problem (M ⊕ W) E)
    (S : StableSystem I.swapSides) :
    (I.swapSidesStableEquiv S).contracts = S.contracts := by rfl

/-- `swapSidesStableEquiv.symm` acts as the identity on underlying contract sets. -/
@[simp, grind =] theorem swapSidesStableEquiv_symm_apply_contracts (I : Problem (M ⊕ W) E)
    (S : StableSystem I) :
    (I.swapSidesStableEquiv.symm S).contracts = S.contracts := by rfl

/-- The firm-side Blair relation on `I.swapSides` coincides with the worker-side Blair relation on
`I`. -/
theorem swapSides_firmLe_iff (I : Problem (M ⊕ W) E) (S T : Set E) :
    I.swapSides.FirmLe S T ↔ I.WorkerLe S T := by
  rw [Problem.firmLe_iff, Problem.workerLe_iff]
  exact forall_congr' fun w ↦ (I.swapSides.agentLe_iff (Sum.inl w) S T).trans <|
    (Iff.of_eq (congrArg₂ (I.choice (Sum.inr w)).BlairLe
      (I.toFrame.agentMenu_swapSides (Sum.inl w) S)
      (I.toFrame.agentMenu_swapSides (Sum.inl w) T))).trans (I.agentLe_iff (Sum.inr w) S T).symm

/-- The worker-side Blair relation on `I.swapSides` coincides with the firm-side Blair relation on
`I`. -/
theorem swapSides_workerLe_iff (I : Problem (M ⊕ W) E) (S T : Set E) :
    I.swapSides.WorkerLe S T ↔ I.FirmLe S T := by
  rw [← I.swapSides.swapSides_firmLe_iff, I.swapSides_swapSides]

/-- Transport sequentiality of firms `M` in `I` to right-side sequentiality in `I.swapSides`. -/
theorem swapSides_isSequentialAgent_inr (I : Problem (M ⊕ W) E)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) (m : M) :
    I.swapSides.IsSequentialAgent (Sum.inr m) :=
  (I.swapSides_isSequentialAgent_inr_iff m).mpr (hSeqM m)

/-- Chosen positive stage quota `q(m)` for a profile of sequential firms `M`. -/
@[expose]
noncomputable def sequentialFirmQuota (I : Problem (M ⊕ W) E)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) (m : M) : ℕ :=
  I.swapSides.sequentialWorkerQuota (I.swapSides_isSequentialAgent_inr hSeqM) m

/-- Every sequential firm's chosen stage quota is strictly positive. -/
theorem sequentialFirmQuota_pos (I : Problem (M ⊕ W) E)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) (m : M) :
    0 < I.sequentialFirmQuota hSeqM m :=
  I.swapSides.sequentialWorkerQuota_pos (I.swapSides_isSequentialAgent_inr hSeqM) m

/-- Symmetric firm-side disaggregation on a finite contract set `E`: replaces non-interacting
sequential firms `M` by `sequentialFirmQuota hSeqM m` prioritized linear firm clones on the left
side while equipping workers `W` on the right side with fiber-integrated Plott choice functions. -/
@[expose]
noncomputable def linearizeSequentialFirms [Finite E] (I : Problem (M ⊕ W) E)
    (hFNI : I.FirmsNonInteracting) (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) :
    Problem (MultiDisaggWorker M (I.sequentialFirmQuota hSeqM) ⊕ W)
      (MultiDisaggContract I.swapSides (I.sequentialFirmQuota hSeqM)) :=
  (I.swapSides.linearizeSequentialWorkers
    (I.firmsNonInteracting_iff_swapSides_workersNonInteracting.mp hFNI)
    (I.swapSides_isSequentialAgent_inr hSeqM)).swapSides

section LinearizeFirmsAPI

variable [Finite E] (I : Problem (M ⊕ W) E)

/-- Definitional unfolding of `linearizeSequentialFirms`. -/
theorem linearizeSequentialFirms_def (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) :
    I.linearizeSequentialFirms hFNI hSeqM =
      (I.swapSides.linearizeSequentialWorkers
        (I.firmsNonInteracting_iff_swapSides_workersNonInteracting.mp hFNI)
        (I.swapSides_isSequentialAgent_inr hSeqM)).swapSides := by rfl

/-- Firm clones in `linearizeSequentialFirms` do not interact directly. -/
theorem linearizeSequentialFirms_firmsNonInteracting (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) :
    (I.linearizeSequentialFirms hFNI hSeqM).FirmsNonInteracting :=
  (workersNonInteracting_iff_swapSides_firmsNonInteracting _).mp
    (I.swapSides.multiDisaggProblem_workersNonInteracting _ _ _ _)

/-- Linearizing sequential firms preserves bipartiteness. -/
theorem linearizeSequentialFirms_isBipartite (hBip : I.IsBipartite)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) :
    (I.linearizeSequentialFirms hBip.firmsNonInteracting hSeqM).IsBipartite :=
  (Frame.isBipartite_swapSides_iff _).mpr <|
    I.swapSides.linearizeSequentialWorkers_isBipartite
      ((Frame.isBipartite_swapSides_iff I.toFrame).mpr hBip)
      (I.swapSides_isSequentialAgent_inr hSeqM)

/-- Every firm subagent `Sum.inl mj` in `linearizeSequentialFirms` is linear. -/
theorem linearizeSequentialFirms_isLinearAgent_inl (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m))
    (mj : MultiDisaggWorker M (I.sequentialFirmQuota hSeqM)) :
    (I.linearizeSequentialFirms hFNI hSeqM).IsLinearAgent (Sum.inl mj) :=
  (swapSides_isLinearAgent_inl_iff _ mj).mpr
    (I.swapSides.linearizeSequentialWorkers_isLinearAgent_inr _
      (I.swapSides_isSequentialAgent_inr hSeqM) mj)

/-- Linearizing sequential firms preserves cardinal monotonicity for every worker `Sum.inr w`. -/
theorem linearizeSequentialFirms_isCardinallyMonotoneAgent_inr (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) {w : W}
    (hCM : I.IsCardinallyMonotoneAgent (Sum.inr w)) :
    (I.linearizeSequentialFirms hFNI hSeqM).IsCardinallyMonotoneAgent (Sum.inr w) :=
  (swapSides_isCardinallyMonotoneAgent_inr_iff _ w).mpr
    (I.swapSides.linearizeSequentialWorkers_isCardinallyMonotoneAgent_inl _
      (I.swapSides_isSequentialAgent_inr hSeqM)
      ((I.swapSides_isCardinallyMonotoneAgent_inl_iff w).mpr hCM))

/-- Linearizing sequential firms preserves linearity for every worker `Sum.inr w`. -/
theorem linearizeSequentialFirms_isLinearAgent_inr (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) {w : W}
    (hLin : I.IsLinearAgent (Sum.inr w)) :
    (I.linearizeSequentialFirms hFNI hSeqM).IsLinearAgent (Sum.inr w) :=
  (swapSides_isLinearAgent_inr_iff _ w).mpr
    (I.swapSides.linearizeSequentialWorkers_isLinearAgent_inl _
      (I.swapSides_isSequentialAgent_inr hSeqM) ((I.swapSides_isLinearAgent_inl_iff w).mpr hLin))

/-- All-linear reduction for sequential firms and linear workers: when non-interacting firms `M`
are sequential and workers `W` are linear on a finite contract set `E`, every agent in
`I.linearizeSequentialFirms hFNI hSeqM` has a linear choice function. -/
theorem linearizeSequentialFirms_isLinearAgent (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m))
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (a : MultiDisaggWorker M (I.sequentialFirmQuota hSeqM) ⊕ W) :
    (I.linearizeSequentialFirms hFNI hSeqM).IsLinearAgent a :=
  match a with
  | Sum.inl mj => I.linearizeSequentialFirms_isLinearAgent_inl hFNI hSeqM mj
  | Sum.inr w => I.linearizeSequentialFirms_isLinearAgent_inr hFNI hSeqM (hLinW w)

/-- Canonical stability equivalence `St(linearizeSequentialFirms) ≃ St(I)` projecting disaggregated
firm-clone contracts onto `I`. -/
noncomputable def linearizeSequentialFirms_stableEquiv (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m)) :
    StableSystem (I.linearizeSequentialFirms hFNI hSeqM) ≃ StableSystem I :=
  ((I.swapSides.linearizeSequentialWorkers
      (I.firmsNonInteracting_iff_swapSides_workersNonInteracting.mp hFNI)
      (I.swapSides_isSequentialAgent_inr hSeqM)).swapSidesStableEquiv.trans
    (I.swapSides.linearizeSequentialWorkers_stableEquiv
      (I.firmsNonInteracting_iff_swapSides_workersNonInteracting.mp hFNI)
      (I.swapSides_isSequentialAgent_inr hSeqM))).trans
    I.swapSidesStableEquiv

/-- Underlying contract set of `linearizeSequentialFirms_stableEquiv S`. -/
@[simp, grind =] theorem linearizeSequentialFirms_stableEquiv_apply_contracts
    (hFNI : I.FirmsNonInteracting) (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m))
    (S : StableSystem (I.linearizeSequentialFirms hFNI hSeqM)) :
    (I.linearizeSequentialFirms_stableEquiv hFNI hSeqM S).contracts =
      MultiDisaggContract.proj '' S.contracts :=
  I.swapSides.linearizeSequentialWorkers_stableEquiv_apply_contracts _ _
    ((I.swapSides.linearizeSequentialWorkers _ _).swapSidesStableEquiv S)

/-- Underlying contract set of `(linearizeSequentialFirms_stableEquiv).symm S`. -/
@[simp, grind =] theorem linearizeSequentialFirms_stableEquiv_symm_apply_contracts
    (hFNI : I.FirmsNonInteracting) (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m))
    (S : StableSystem I) :
    ((I.linearizeSequentialFirms_stableEquiv hFNI hSeqM).symm S).contracts =
      I.swapSides.multiDisaggLift (I.sequentialFirmQuota hSeqM)
        (I.swapSides.sequentialWorkerStageCF (I.swapSides_isSequentialAgent_inr hSeqM))
        S.contracts :=
  I.swapSides.linearizeSequentialWorkers_stableEquiv_symm_apply_contracts _ _
    (I.swapSidesStableEquiv.symm S)

/-- Projecting along `linearizeSequentialFirms_stableEquiv` preserves the worker-side Blair
preorder `WorkerLe`. -/
theorem workerLe_of_linearizeSequentialFirms (hFNI : I.FirmsNonInteracting)
    (hSeqM : ∀ m : M, I.IsSequentialAgent (Sum.inl m))
    {S' T' : StableSystem (I.linearizeSequentialFirms hFNI hSeqM)}
    (hLe : (I.linearizeSequentialFirms hFNI hSeqM).WorkerLe S'.contracts T'.contracts) :
    I.WorkerLe (I.linearizeSequentialFirms_stableEquiv hFNI hSeqM S').contracts
      (I.linearizeSequentialFirms_stableEquiv hFNI hSeqM T').contracts := by
  rw [← I.swapSides_firmLe_iff, linearizeSequentialFirms_stableEquiv_apply_contracts,
    linearizeSequentialFirms_stableEquiv_apply_contracts]
  exact I.swapSides.firmLe_of_multiDisaggProblem _ _ _ _
    ((swapSides_workerLe_iff _ S'.contracts T'.contracts).mp hLe)

end LinearizeFirmsAPI
end Problem
end ReductionAndSymmetry

/-! ### Non-Degenerate Intended-Domain Joint Benchmark Witness -/

section IntendedBenchmark

/-- Two firms `m0` (quota-2 responsive) and `m1` (linear) in `intendedBenchmarkProblem`. -/
inductive BenchmarkFirm : Type | m0 | m1 deriving DecidableEq

/-- Two workers `w0` (non-commutative quota-2 sequential) and `w1` (linear) in
`intendedBenchmarkProblem`. -/
inductive BenchmarkWorker : Type | w0 | w1 deriving DecidableEq

/-- Five paired contracts in `intendedBenchmarkProblem`: anchor contract `d` (`m0`–`w0`) and
four cycle contracts `c00` (`m0`–`w0`), `c01` (`m0`–`w1`), `c10` (`m1`–`w0`), `c11` (`m1`–`w1`). -/
inductive BenchmarkContract : Type | d | c00 | c01 | c10 | c11 deriving DecidableEq

/-- `BenchmarkFirm` is finite. -/
instance instFiniteBenchmarkFirm : Finite BenchmarkFirm :=
  Finite.of_injective (fun | .m0 => false | .m1 => true)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- `BenchmarkWorker` is finite. -/
instance instFiniteBenchmarkWorker : Finite BenchmarkWorker :=
  Finite.of_injective (fun | .w0 => false | .w1 => true)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- `BenchmarkContract` is finite. -/
instance instFiniteBenchmarkContract : Finite BenchmarkContract :=
  Finite.of_injective (fun | .d => (0 : Fin 5) | .c00 => 1 | .c01 => 2 | .c10 => 3 | .c11 => 4)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- Firm endpoint map on `BenchmarkContract`. -/
@[expose] def benchmarkFirm : BenchmarkContract → BenchmarkFirm
  | .d => .m0 | .c00 => .m0 | .c01 => .m0 | .c10 => .m1 | .c11 => .m1

/-- Worker endpoint map on `BenchmarkContract`. -/
@[expose] def benchmarkWorker : BenchmarkContract → BenchmarkWorker
  | .d => .w0 | .c00 => .w0 | .c01 => .w1 | .c10 => .w0 | .c11 => .w1

/-- Numerical rank inducing firm preferences (`d > c00 > c01` for `m0`, `c11 > c10` for `m1`). -/
@[expose] def benchmarkFirmRank : BenchmarkContract → ℕ
  | .c01 => 0 | .c00 => 1 | .d => 2 | .c10 => 3 | .c11 => 4

/-- Numerical rank inducing worker `w0`'s first-stage order (`d > c00 > c10`). -/
@[expose] def benchmarkW0Rank1 : BenchmarkContract → ℕ
  | .c10 => 0 | .c00 => 1 | .d => 2 | .c01 => 3 | .c11 => 4

/-- Numerical rank inducing worker `w0`'s second-stage order (`d > c10 > c00`) and worker `w1`'s
linear order (`c01 > c11`). -/
@[expose] def benchmarkW0Rank2 : BenchmarkContract → ℕ
  | .c00 => 0 | .c10 => 1 | .d => 2 | .c11 => 3 | .c01 => 4

/-- Linear order on firm `m`'s contracts induced by `benchmarkFirmRank`. -/
@[expose, instance_reducible] def benchmarkFirmLinOrder (m : BenchmarkFirm) :
    LinearOrder {e : BenchmarkContract // benchmarkFirm e = m} :=
  LinearOrder.lift' (fun e ↦ benchmarkFirmRank e.val) (by
    rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext
    cases x <;> cases y <;> simp [benchmarkFirmRank] at h ⊢)

/-- First-stage linear order on worker `w0`'s contracts (`d > c00 > c10`). -/
@[expose, instance_reducible] def benchmarkW0LinOrder1 :
    LinearOrder {e : BenchmarkContract // benchmarkWorker e = .w0} :=
  LinearOrder.lift' (fun e ↦ benchmarkW0Rank1 e.val) (by
    rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext
    cases x <;> cases y <;> simp [benchmarkW0Rank1] at h ⊢)

/-- Second-stage linear order on worker `w0`'s contracts (`d > c10 > c00`). -/
@[expose, instance_reducible] def benchmarkW0LinOrder2 :
    LinearOrder {e : BenchmarkContract // benchmarkWorker e = .w0} :=
  LinearOrder.lift' (fun e ↦ benchmarkW0Rank2 e.val) (by
    rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext
    cases x <;> cases y <;> simp [benchmarkW0Rank2] at h ⊢)

/-- Linear order on worker `w1`'s contracts (`c01 > c11`). -/
@[expose, instance_reducible] def benchmarkW1LinOrder :
    LinearOrder {e : BenchmarkContract // benchmarkWorker e = .w1} :=
  LinearOrder.lift' (fun e ↦ benchmarkW0Rank2 e.val) (by
    rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext
    cases x <;> cases y <;> simp [benchmarkW0Rank2] at h ⊢)

/-- First-stage linear choice function `C₁` of worker `w0` (`d > c00 > c10`). -/
@[expose] def benchmarkW0Stage1 :
    ChoiceFunction {e : BenchmarkContract // benchmarkWorker e = .w0} :=
  ChoiceFunction.ofLinearOrder benchmarkW0LinOrder1

/-- Second-stage linear choice function `C₂` of worker `w0` (`d > c10 > c00`). -/
@[expose] def benchmarkW0Stage2 :
    ChoiceFunction {e : BenchmarkContract // benchmarkWorker e = .w0} :=
  ChoiceFunction.ofLinearOrder benchmarkW0LinOrder2

/-- `benchmarkW0Stage1` is linear. -/
theorem benchmarkW0Stage1_isLinear : benchmarkW0Stage1.IsLinear :=
  (ChoiceFunction.isLinear_iff _).mpr ⟨benchmarkW0LinOrder1, rfl⟩

/-- `benchmarkW0Stage2` is linear. -/
theorem benchmarkW0Stage2_isLinear : benchmarkW0Stage2.IsLinear :=
  (ChoiceFunction.isLinear_iff _).mpr ⟨benchmarkW0LinOrder2, rfl⟩

private theorem not_mem_seq_ofLinearOrder {X : Type*} {l₁ l₂ : LinearOrder X} {A : Set X}
    {x y z : X} (hy : y ∈ A) (hz : z ∈ A) (hyx₁ : @LT.lt X l₁.toLT x y)
    (hyz₁ : @LT.lt X l₁.toLT z y) (hzx₂ : @LT.lt X l₂.toLT x z) :
    x ∉ (ChoiceFunction.ofLinearOrder l₁).seq (ChoiceFunction.ofLinearOrder l₂) A := by
  rw [ChoiceFunction.seq_apply]; rintro (hx₁ | hx₂)
  · rw [ChoiceFunction.mem_ofLinearOrder_iff] at hx₁
    exact ((l₁.lt_iff_le_not_ge _ _).mp hyx₁).2 (hx₁.2 y hy)
  · rw [ChoiceFunction.mem_ofLinearOrder_iff] at hx₂
    have hzNot₁ : z ∉ ChoiceFunction.ofLinearOrder l₁ A := fun hz₁ ↦ by
      rw [ChoiceFunction.mem_ofLinearOrder_iff] at hz₁
      exact ((l₁.lt_iff_le_not_ge _ _).mp hyz₁).2 (hz₁.2 y hy)
    exact ((l₂.lt_iff_le_not_ge _ _).mp hzx₂).2 (hx₂.2 z ⟨hz, hzNot₁⟩)

/-- Worker `w0`'s two linear stage choice functions do not commute under sequential composition:
`(C₁ * C₂) E(w0) = {d, c10} ≠ {d, c00} = (C₂ * C₁) E(w0)`. -/
theorem benchmarkW0Stages_seq_ne_comm :
    benchmarkW0Stage1.seq benchmarkW0Stage2 ≠ benchmarkW0Stage2.seq benchmarkW0Stage1 := by
  intro hEq
  have hc00Not : (⟨.c00, rfl⟩ : {e : BenchmarkContract // benchmarkWorker e = .w0}) ∉
      benchmarkW0Stage1.seq benchmarkW0Stage2 Set.univ :=
    not_mem_seq_ofLinearOrder (y := ⟨.d, rfl⟩) (z := ⟨.c10, rfl⟩) trivial trivial
      (by decide) (by decide) (by decide)
  have hc00In : (⟨.c00, rfl⟩ : {e : BenchmarkContract // benchmarkWorker e = .w0}) ∈
      benchmarkW0Stage2.seq benchmarkW0Stage1 Set.univ := by
    dsimp only [benchmarkW0Stage1, benchmarkW0Stage2]; rw [ChoiceFunction.seq_apply]
    refine Or.inr ((ChoiceFunction.mem_ofLinearOrder_iff _ _ _).mpr
      ⟨⟨trivial, fun h0 ↦ ?_⟩, fun ⟨b, hb⟩ hbDiff ↦ ?_⟩)
    · rw [ChoiceFunction.mem_ofLinearOrder_iff] at h0
      have hle : benchmarkW0Rank2 .d ≤ benchmarkW0Rank2 .c00 := h0.2 ⟨.d, rfl⟩ trivial
      revert hle; decide
    · cases b with
      | d =>
        cases hb
        refine False.elim (hbDiff.2 ((ChoiceFunction.mem_ofLinearOrder_iff _ _ _).mpr
          ⟨trivial, fun ⟨u, hu⟩ _ ↦ ?_⟩))
        cases u <;> cases hu <;> decide
      | c00 => cases hb; decide
      | c10 => cases hb; decide
      | c01 => cases hb
      | c11 => cases hb
  exact hc00Not (hEq ▸ hc00In)

/-- Firm choice-function profile for `intendedBenchmarkProblem`: `m0` has quota-2 responsive choice
(`d > c00 > c01`) and `m1` has linear choice (`c11 > c10`). -/
@[expose] def benchmarkFirmChoice :
    ∀ m : BenchmarkFirm, ChoiceFunction {e : BenchmarkContract // benchmarkFirm e = m}
  | .m0 => ChoiceFunction.responsive (benchmarkFirmLinOrder .m0) 2
  | .m1 => ChoiceFunction.ofLinearOrder (benchmarkFirmLinOrder .m1)

/-- Worker choice-function profile for `intendedBenchmarkProblem`: `w0` has sequential choice
`C₁ * C₂` and `w1` has linear choice (`c01 > c11`). -/
@[expose] def benchmarkWorkerChoice :
    ∀ w : BenchmarkWorker, ChoiceFunction {e : BenchmarkContract // benchmarkWorker e = w}
  | .w0 => benchmarkW0Stage1.seq benchmarkW0Stage2
  | .w1 => ChoiceFunction.ofLinearOrder benchmarkW1LinOrder

/-- Explicit 2-firm, 2-worker, 5-contract bipartite Plott stability problem in which worker `w0` has
a non-commutative quota-2 sequential choice function and firm `m0` has a multi-contract cardinally
monotone choice function. -/
@[expose] def intendedBenchmarkProblem :
    Problem (BenchmarkFirm ⊕ BenchmarkWorker) BenchmarkContract :=
  Problem.ofBipartite benchmarkFirm benchmarkWorker benchmarkFirmChoice
    (fun | .m0 => ChoiceFunction.isPlott_responsive (benchmarkFirmLinOrder .m0) 2
         | .m1 => ChoiceFunction.isPlott_ofLinearOrder (benchmarkFirmLinOrder .m1))
    benchmarkWorkerChoice
    (fun | .w0 => benchmarkW0Stage1_isLinear.isPlott.seq benchmarkW0Stage2_isLinear.isPlott
         | .w1 => ChoiceFunction.isPlott_ofLinearOrder benchmarkW1LinOrder)

/-- `intendedBenchmarkProblem` is bipartite. -/
theorem intendedBenchmarkProblem_isBipartite : intendedBenchmarkProblem.IsBipartite :=
  Problem.isBipartite_ofBipartite _ _ _ _ _ _

/-- `Fact` instance witnessing `WorkersNonInteracting` for `intendedBenchmarkProblem`. -/
instance instFactIntendedBenchmarkWorkersNI :
    Fact intendedBenchmarkProblem.WorkersNonInteracting :=
  ⟨intendedBenchmarkProblem_isBipartite.workersNonInteracting⟩

/-- Worker `w0` in `intendedBenchmarkProblem` is sequential with quota `2` (and hence
sequential). -/
theorem intendedBenchmarkProblem_isSequentialWithQuota_w0 :
    intendedBenchmarkProblem.IsSequentialWithQuotaAgent (Sum.inr .w0) 2 := by
  rw [Problem.isSequentialWithQuotaAgent_iff, ChoiceFunction.isSequentialWithQuota_iff]
  exact ⟨by decide, Problem.disaggStageCF benchmarkW0Stage1 benchmarkW0Stage2,
    fun i ↦ Fin.cases benchmarkW0Stage1_isLinear (fun _ ↦ benchmarkW0Stage2_isLinear) i,
    (ChoiceFunction.seqFin_two (Problem.disaggStageCF benchmarkW0Stage1 benchmarkW0Stage2)).symm⟩

/-- Every worker in `intendedBenchmarkProblem` is a sequential agent. -/
theorem intendedBenchmarkProblem_isSequentialWorker (w : BenchmarkWorker) :
    intendedBenchmarkProblem.IsSequentialAgent (Sum.inr w) :=
  match w with
  | .w0 => intendedBenchmarkProblem_isSequentialWithQuota_w0.isSequentialAgent
  | .w1 => ((intendedBenchmarkProblem.isLinearAgent_iff (Sum.inr .w1)).mpr
      ((ChoiceFunction.isLinear_iff _).mpr ⟨benchmarkW1LinOrder, rfl⟩)).isSequentialAgent

/-- Every firm in `intendedBenchmarkProblem` is cardinally monotone. -/
theorem intendedBenchmarkProblem_isCardinallyMonotoneFirm (m : BenchmarkFirm) :
    intendedBenchmarkProblem.IsCardinallyMonotoneAgent (Sum.inl m) :=
  match m with
  | .m0 => (intendedBenchmarkProblem.isCardinallyMonotoneAgent_iff (Sum.inl .m0)).mpr
      (ChoiceFunction.isQuotable_responsive (benchmarkFirmLinOrder .m0) 2).isCardinallyMonotone
  | .m1 => ((intendedBenchmarkProblem.isLinearAgent_iff (Sum.inl .m1)).mpr
      ((ChoiceFunction.isLinear_iff _).mpr
        ⟨benchmarkFirmLinOrder .m1, rfl⟩)).isCardinallyMonotoneAgent

/-- Worker `w0` in `intendedBenchmarkProblem` is genuinely non-linear (`¬ IsLinearAgent`). -/
theorem intendedBenchmarkProblem_not_isLinear_w0 :
    ¬ intendedBenchmarkProblem.IsLinearAgent (Sum.inr .w0) := by
  intro hLin
  have hQ := (ChoiceFunction.isQuotable_iff_ncard 2 _).mp
    ((intendedBenchmarkProblem.isQuotableAgent_iff _ _).mp
      intendedBenchmarkProblem_isSequentialWithQuota_w0.isQuotableAgent)
  let e1 : intendedBenchmarkProblem.AgentContract (Sum.inr .w0) := ⟨.d, rfl⟩
  let e2 : intendedBenchmarkProblem.AgentContract (Sum.inr .w0) := ⟨.c10, rfl⟩
  have hNe : e1 ≠ e2 := fun h ↦ by cases congrArg Subtype.val h
  have hSub1 := ((intendedBenchmarkProblem.isLinearAgent_iff _).mp hLin).subsingleton_apply {e1, e2}
  rw [hQ.2 {e1, e2} (le_of_eq (Set.ncard_pair hNe))] at hSub1
  exact hNe (hSub1 (Set.mem_insert e1 {e2}) (Set.mem_insert_of_mem e1 (Set.mem_singleton e2)))

/-- Firm `m0` in `intendedBenchmarkProblem` is genuinely non-linear (`¬ IsLinearAgent`). -/
theorem intendedBenchmarkProblem_not_isLinear_m0 :
    ¬ intendedBenchmarkProblem.IsLinearAgent (Sum.inl .m0) := by
  intro hLin
  let e1 : intendedBenchmarkProblem.AgentContract (Sum.inl .m0) := ⟨.d, rfl⟩
  let e2 : intendedBenchmarkProblem.AgentContract (Sum.inl .m0) := ⟨.c00, rfl⟩
  have hNe : e1 ≠ e2 := fun h ↦ by cases congrArg Subtype.val h
  have hSub1 := ((intendedBenchmarkProblem.isLinearAgent_iff _).mp hLin).subsingleton_apply {e1, e2}
  have hQ := (ChoiceFunction.isQuotable_iff_ncard 2 _).mp
    (ChoiceFunction.isQuotable_responsive (benchmarkFirmLinOrder .m0) 2)
  change (ChoiceFunction.responsive (benchmarkFirmLinOrder .m0) 2 {e1, e2}).Subsingleton at hSub1
  rw [hQ.2 {e1, e2} (le_of_eq (Set.ncard_pair hNe))] at hSub1
  exact hNe (hSub1 (Set.mem_insert e1 {e2}) (Set.mem_insert_of_mem e1 (Set.mem_singleton e2)))

private def benchmarkAgentQuota : BenchmarkFirm ⊕ BenchmarkWorker → ℕ
  | Sum.inl .m0 => 2 | Sum.inl .m1 => 1 | Sum.inr .w0 => 2 | Sum.inr .w1 => 1

private theorem intendedBenchmarkProblem_isQuotableAgent (a : BenchmarkFirm ⊕ BenchmarkWorker) :
    intendedBenchmarkProblem.IsQuotableAgent a (benchmarkAgentQuota a) :=
  match a with
  | Sum.inl .m0 => (intendedBenchmarkProblem.isQuotableAgent_iff _ _).mpr
      (ChoiceFunction.isQuotable_responsive (benchmarkFirmLinOrder .m0) 2)
  | Sum.inl .m1 => ((intendedBenchmarkProblem.isLinearAgent_iff (Sum.inl .m1)).mpr
      ((ChoiceFunction.isLinear_iff _).mpr ⟨benchmarkFirmLinOrder .m1, rfl⟩)).isQuotableAgent_one
  | Sum.inr .w0 => intendedBenchmarkProblem_isSequentialWithQuota_w0.isQuotableAgent
  | Sum.inr .w1 => ((intendedBenchmarkProblem.isLinearAgent_iff (Sum.inr .w1)).mpr
      ((ChoiceFunction.isLinear_iff _).mpr ⟨benchmarkW1LinOrder, rfl⟩)).isQuotableAgent_one

private theorem intendedBenchmarkProblem_acc_of_ncard_le {S : Set BenchmarkContract}
    (a : BenchmarkFirm ⊕ BenchmarkWorker)
    (hle : (S ∩ intendedBenchmarkProblem.contractsOf a).ncard ≤ benchmarkAgentQuota a) :
    intendedBenchmarkProblem.IsAcceptableFor a S := by
  rw [Problem.isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff]
  have hQ := (ChoiceFunction.isQuotable_iff_ncard _ _).mp
    ((intendedBenchmarkProblem.isQuotableAgent_iff _ _).mp
      (intendedBenchmarkProblem_isQuotableAgent a))
  exact hQ.2 _ (by rwa [intendedBenchmarkProblem.ncard_agentMenu])

private theorem benchmark_inter_contractsOf {S T : Set BenchmarkContract}
    {a : BenchmarkFirm ⊕ BenchmarkWorker}
    (h : ∀ x : BenchmarkContract, (x ∈ S ∧ intendedBenchmarkProblem.participates a x) ↔ x ∈ T) :
    S ∩ intendedBenchmarkProblem.contractsOf a = T := by
  ext x; simp only [Set.mem_inter_iff, Frame.mem_contractsOf_iff, h]

/-- Worker-optimal (firm-pessimal) stable contract system `{d, c01, c10}` of
`intendedBenchmarkProblem`. -/
@[expose] def intendedBenchmarkBot : StableSystem intendedBenchmarkProblem where
  contracts := {.d, .c01, .c10}
  isStable := by
    rw [Problem.isStable_iff]
    refine ⟨fun a ↦ intendedBenchmarkProblem_acc_of_ncard_le a ?_, fun e hBlock ↦ ?_⟩
    · rcases a with (_ | _) | (_ | _)
      · rw [benchmark_inter_contractsOf (T := {.d, .c01})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkFirm]),
          Set.ncard_pair (by decide)]; decide
      · rw [benchmark_inter_contractsOf (T := {.c10})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkFirm]),
          Set.ncard_singleton]; decide
      · rw [benchmark_inter_contractsOf (T := {.d, .c10})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkWorker]),
          Set.ncard_pair (by decide)]; decide
      · rw [benchmark_inter_contractsOf (T := {.c01})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkWorker]),
          Set.ncard_singleton]; decide
    · rcases (intendedBenchmarkProblem.isBlocking_iff _ e).mp hBlock with ⟨heNot, hDes⟩
      cases e with
      | d => exact heNot (by simp)
      | c01 => exact heNot (by simp)
      | c10 => exact heNot (by simp)
      | c00 =>
        let hw0 : intendedBenchmarkProblem.participates (Sum.inr .w0) .c00 := rfl
        let yd : intendedBenchmarkProblem.AgentContract (Sum.inr .w0) := ⟨.d, rfl⟩
        let z10 : intendedBenchmarkProblem.AgentContract (Sum.inr .w0) := ⟨.c10, rfl⟩
        have hDes' := (ChoiceFunction.isDesirable_iff _ _ _).mp
          ((intendedBenchmarkProblem.isDesirableFor_iff _ _ _ hw0).mp (hDes (Sum.inr .w0) hw0))
        exact not_mem_seq_ofLinearOrder (l₁ := benchmarkW0LinOrder1) (l₂ := benchmarkW0LinOrder2)
          (y := yd) (z := z10)
          (Set.mem_union_left _ ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ yd).mpr
            (Or.inl rfl)))
          (Set.mem_union_left _ ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ z10).mpr
            (Or.inr (Or.inr rfl))))
          (by decide) (by decide) (by decide) hDes'
      | c11 =>
        let hw1 : intendedBenchmarkProblem.participates (Sum.inr .w1) .c11 := rfl
        let y01 : intendedBenchmarkProblem.AgentContract (Sum.inr .w1) := ⟨.c01, rfl⟩
        have hDes' := (ChoiceFunction.isDesirable_iff _ _ _).mp
          ((intendedBenchmarkProblem.isDesirableFor_iff _ _ _ hw1).mp (hDes (Sum.inr .w1) hw1))
        have hDes'' := (ChoiceFunction.mem_ofLinearOrder_iff benchmarkW1LinOrder _
          (⟨.c11, rfl⟩ : {x : BenchmarkContract // benchmarkWorker x = .w1})).mp hDes'
        have hle : benchmarkW0Rank2 .c01 ≤ benchmarkW0Rank2 .c11 :=
          hDes''.2 y01 (Set.mem_union_left _
            ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ y01).mpr (Or.inr (Or.inl rfl))))
        revert hle; decide

/-- Firm-optimal (worker-pessimal) stable contract system `{d, c00, c11}` of
`intendedBenchmarkProblem`. -/
@[expose] def intendedBenchmarkTop : StableSystem intendedBenchmarkProblem where
  contracts := {.d, .c00, .c11}
  isStable := by
    rw [Problem.isStable_iff]
    refine ⟨fun a ↦ intendedBenchmarkProblem_acc_of_ncard_le a ?_, fun e hBlock ↦ ?_⟩
    · rcases a with (_ | _) | (_ | _)
      · rw [benchmark_inter_contractsOf (T := {.d, .c00})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkFirm]),
          Set.ncard_pair (by decide)]; decide
      · rw [benchmark_inter_contractsOf (T := {.c11})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkFirm]),
          Set.ncard_singleton]; decide
      · rw [benchmark_inter_contractsOf (T := {.d, .c00})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkWorker]),
          Set.ncard_pair (by decide)]; decide
      · rw [benchmark_inter_contractsOf (T := {.c11})
          (by intro x; cases x <;> simp [intendedBenchmarkProblem, benchmarkWorker]),
          Set.ncard_singleton]; decide
    · rcases (intendedBenchmarkProblem.isBlocking_iff _ e).mp hBlock with ⟨heNot, hDes⟩
      cases e with
      | d => exact heNot (by simp)
      | c00 => exact heNot (by simp)
      | c11 => exact heNot (by simp)
      | c01 =>
        let hm0 : intendedBenchmarkProblem.participates (Sum.inl .m0) .c01 := rfl
        let yd : intendedBenchmarkProblem.AgentContract (Sum.inl .m0) := ⟨.d, rfl⟩
        let z00 : intendedBenchmarkProblem.AgentContract (Sum.inl .m0) := ⟨.c00, rfl⟩
        have hDes' := (ChoiceFunction.isDesirable_iff _ _ _).mp
          ((intendedBenchmarkProblem.isDesirableFor_iff _ _ _ hm0).mp (hDes (Sum.inl .m0) hm0))
        have hDes'' : (⟨.c01, rfl⟩ : {x : BenchmarkContract // benchmarkFirm x = .m0}) ∈
            ChoiceFunction.responsive (benchmarkFirmLinOrder .m0) 2 _ := hDes'
        rw [ChoiceFunction.responsive_def, ChoiceFunction.seqFin_two] at hDes''
        exact not_mem_seq_ofLinearOrder (l₁ := benchmarkFirmLinOrder .m0)
          (l₂ := benchmarkFirmLinOrder .m0) (y := yd) (z := z00)
          (Set.mem_union_left _ ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ yd).mpr
            (Or.inl rfl)))
          (Set.mem_union_left _ ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ z00).mpr
            (Or.inr (Or.inl rfl))))
          (by decide) (by decide) (by decide) hDes''
      | c10 =>
        let hm1 : intendedBenchmarkProblem.participates (Sum.inl .m1) .c10 := rfl
        let y11 : intendedBenchmarkProblem.AgentContract (Sum.inl .m1) := ⟨.c11, rfl⟩
        have hDes' := (ChoiceFunction.isDesirable_iff _ _ _).mp
          ((intendedBenchmarkProblem.isDesirableFor_iff _ _ _ hm1).mp (hDes (Sum.inl .m1) hm1))
        have hDes'' := (ChoiceFunction.mem_ofLinearOrder_iff (benchmarkFirmLinOrder .m1) _
          (⟨.c10, rfl⟩ : {x : BenchmarkContract // benchmarkFirm x = .m1})).mp hDes'
        have hle : benchmarkFirmRank .c11 ≤ benchmarkFirmRank .c10 :=
          hDes''.2 y11 (Set.mem_union_left _
            ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ y11).mpr (Or.inr (Or.inr rfl))))
        revert hle; decide

/-- `intendedBenchmarkBot` and `intendedBenchmarkTop` are distinct stable systems. -/
theorem intendedBenchmarkBot_ne_top : intendedBenchmarkBot ≠ intendedBenchmarkTop := by
  intro hEq
  have hMem : BenchmarkContract.c01 ∈ intendedBenchmarkBot.contracts := by
    simp [intendedBenchmarkBot]
  rw [hEq] at hMem; simp [intendedBenchmarkTop] at hMem

/-- `intendedBenchmarkBot` lies strictly below `intendedBenchmarkTop` in the firm-side Blair
partial order on `StableSystem intendedBenchmarkProblem`. -/
theorem intendedBenchmarkBot_lt_top : intendedBenchmarkBot < intendedBenchmarkTop := by
  have hLe : intendedBenchmarkBot ≤ intendedBenchmarkTop := by
    rw [StableSystem.le_iff, Problem.firmLe_iff]; intro m
    cases m with
    | m0 =>
      rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff]
      rintro ⟨x, hx⟩ hMem
      have hMem' : (⟨x, hx⟩ : {e : BenchmarkContract // benchmarkFirm e = .m0}) ∈
          ChoiceFunction.responsive (benchmarkFirmLinOrder .m0) 2 _ := hMem
      rw [ChoiceFunction.responsive_def, ChoiceFunction.seqFin_two] at hMem'
      cases x with
      | d => exact (intendedBenchmarkProblem.mem_agentMenu_iff _ _ _).mpr (Or.inl rfl)
      | c00 => exact (intendedBenchmarkProblem.mem_agentMenu_iff _ _ _).mpr (Or.inr (Or.inl rfl))
      | c01 =>
        let yd : intendedBenchmarkProblem.AgentContract (Sum.inl .m0) := ⟨.d, rfl⟩
        let z00 : intendedBenchmarkProblem.AgentContract (Sum.inl .m0) := ⟨.c00, rfl⟩
        have hMem01 : (⟨.c01, rfl⟩ : {e : BenchmarkContract // benchmarkFirm e = .m0}) ∈ _ := hMem'
        exact False.elim <| not_mem_seq_ofLinearOrder (l₁ := benchmarkFirmLinOrder .m0)
          (l₂ := benchmarkFirmLinOrder .m0) (y := yd) (z := z00)
          (Set.mem_union_left _ ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ yd).mpr
            (Or.inl rfl)))
          (Set.mem_union_right _ ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ z00).mpr
            (Or.inr (Or.inl rfl))))
          (by decide) (by decide) (by decide) hMem01
      | c10 | c11 => cases hx
    | m1 =>
      rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff]
      rintro ⟨x, hx⟩ hMem
      have hMem' := (ChoiceFunction.mem_ofLinearOrder_iff (benchmarkFirmLinOrder .m1) _
        (⟨x, hx⟩ : {e : BenchmarkContract // benchmarkFirm e = .m1})).mp hMem
      cases x with
      | c11 => exact (intendedBenchmarkProblem.mem_agentMenu_iff _ _ _).mpr (Or.inr (Or.inr rfl))
      | c10 =>
        let y11 : intendedBenchmarkProblem.AgentContract (Sum.inl .m1) := ⟨.c11, rfl⟩
        have hle : benchmarkFirmRank .c11 ≤ benchmarkFirmRank .c10 :=
          hMem'.2 y11 (Set.mem_union_right _
            ((intendedBenchmarkProblem.mem_agentMenu_iff _ _ y11).mpr (Or.inr (Or.inr rfl))))
        exact absurd hle (by decide)
      | d | c00 | c01 => cases hx
  exact lt_of_le_of_ne hLe intendedBenchmarkBot_ne_top

/-- `StableSystem intendedBenchmarkProblem` contains at least two distinct stable contract
systems. -/
theorem two_le_ncard_stableSystem_intendedBenchmarkProblem :
    2 ≤ (Set.univ : Set (StableSystem intendedBenchmarkProblem)).ncard :=
  (Set.ncard_pair intendedBenchmarkBot_ne_top).symm ▸
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Canonical two-stage single-worker disaggregation equivalence for worker `w0` on
`intendedBenchmarkProblem`. -/
noncomputable def intendedBenchmarkTwoStageEquiv :
    StableSystem (intendedBenchmarkProblem.disaggProblem (Sum.inr .w0)
      benchmarkW0Stage1 benchmarkW0Stage2
      benchmarkW0Stage1_isLinear.isPlott benchmarkW0Stage2_isLinear.isPlott) ≃
    StableSystem intendedBenchmarkProblem :=
  intendedBenchmarkProblem.disaggStableEquiv (Sum.inr .w0)
    benchmarkW0Stage1 benchmarkW0Stage2
    benchmarkW0Stage1_isLinear.isPlott benchmarkW0Stage2_isLinear.isPlott rfl

/-- Blair monotonicity of projection for firm `m0` under the two-stage disaggregation of worker `w0`
on `intendedBenchmarkProblem`. -/
theorem intendedBenchmarkTwoStage_agentLe_m0
    {S' T' : Set (DisaggContract intendedBenchmarkProblem (Sum.inr .w0))}
    (hLe : (intendedBenchmarkProblem.disaggProblem (Sum.inr .w0)
      benchmarkW0Stage1 benchmarkW0Stage2
      benchmarkW0Stage1_isLinear.isPlott benchmarkW0Stage2_isLinear.isPlott).AgentLe
      (Sum.inl ⟨Sum.inl .m0, Sum.inl_ne_inr⟩) S' T') :
    intendedBenchmarkProblem.AgentLe (Sum.inl .m0)
      (DisaggContract.proj '' S') (DisaggContract.proj '' T') :=
  intendedBenchmarkProblem.agentLe_of_disaggProblem_inl (Sum.inr .w0)
    benchmarkW0Stage1 benchmarkW0Stage2
    benchmarkW0Stage1_isLinear.isPlott benchmarkW0Stage2_isLinear.isPlott
    ⟨Sum.inl .m0, Sum.inl_ne_inr⟩ hLe

/-- Canonical poset isomorphism `St(linearizeSequentialWorkers) ≃o St(intendedBenchmarkProblem)` on
`intendedBenchmarkProblem`. -/
noncomputable def intendedBenchmarkLinearizedOrderIso :
    StableSystem (intendedBenchmarkProblem.linearizeSequentialWorkers
      intendedBenchmarkProblem_isBipartite.workersNonInteracting
      intendedBenchmarkProblem_isSequentialWorker) ≃o
    StableSystem intendedBenchmarkProblem :=
  intendedBenchmarkProblem.linearizeSequentialWorkers_stableOrderIso
    intendedBenchmarkProblem_isBipartite intendedBenchmarkProblem_isSequentialWorker
    intendedBenchmarkProblem_isCardinallyMonotoneFirm

/-- Joint intended-domain non-vacuity and multi-theorem synthesis on `intendedBenchmarkProblem`:
simultaneously witnesses bipartiteness, a genuinely non-commutative quota-2 sequential worker
(`¬ IsLinearAgent`), a multi-contract cardinally monotone Plott firm (`¬ IsLinearAgent`), a
non-singleton stability lattice (`ncard ≥ 2` and `⊥ < ⊤`), two-stage single-worker disaggregation
projection bijectivity and stability, and the multi-worker linearization poset isomorphism
preserving and reflecting strict order. -/
theorem intendedBenchmarkProblem_joint_witness :
    intendedBenchmarkProblem.IsBipartite ∧
      (∀ w, intendedBenchmarkProblem.IsSequentialAgent (Sum.inr w)) ∧
      (∀ m, intendedBenchmarkProblem.IsCardinallyMonotoneAgent (Sum.inl m)) ∧
      benchmarkW0Stage1.seq benchmarkW0Stage2 ≠ benchmarkW0Stage2.seq benchmarkW0Stage1 ∧
      ¬ intendedBenchmarkProblem.IsLinearAgent (Sum.inr .w0) ∧
      ¬ intendedBenchmarkProblem.IsLinearAgent (Sum.inl .m0) ∧
      2 ≤ (Set.univ : Set (StableSystem intendedBenchmarkProblem)).ncard ∧
      (StableSystem.boundedOrderOfBipartiteSequential intendedBenchmarkProblem_isBipartite
          intendedBenchmarkProblem_isSequentialWorker
          intendedBenchmarkProblem_isCardinallyMonotoneFirm).bot <
        (StableSystem.boundedOrderOfBipartiteSequential intendedBenchmarkProblem_isBipartite
          intendedBenchmarkProblem_isSequentialWorker
          intendedBenchmarkProblem_isCardinallyMonotoneFirm).top ∧
      Set.BijOn DisaggContract.proj
        (intendedBenchmarkTwoStageEquiv.symm intendedBenchmarkTop).contracts
        intendedBenchmarkTop.contracts ∧
      intendedBenchmarkLinearizedOrderIso.symm intendedBenchmarkBot <
        intendedBenchmarkLinearizedOrderIso.symm intendedBenchmarkTop := by
  let bo := StableSystem.boundedOrderOfBipartiteSequential intendedBenchmarkProblem_isBipartite
    intendedBenchmarkProblem_isSequentialWorker intendedBenchmarkProblem_isCardinallyMonotoneFirm
  have hBotLtTop : bo.bot < bo.top :=
    lt_of_le_of_lt (bo.bot_le intendedBenchmarkBot)
      (lt_of_lt_of_le intendedBenchmarkBot_lt_top (bo.le_top intendedBenchmarkTop))
  have hBijProj := (intendedBenchmarkProblem.bijOn_proj_and_isStable_of_disaggProblem
    (Sum.inr .w0) benchmarkW0Stage1 benchmarkW0Stage2
    benchmarkW0Stage1_isLinear.isPlott benchmarkW0Stage2_isLinear.isPlott rfl
    (intendedBenchmarkTwoStageEquiv.symm intendedBenchmarkTop).isStable).1
  have hImgTop : DisaggContract.proj ''
      (intendedBenchmarkTwoStageEquiv.symm intendedBenchmarkTop).contracts =
      intendedBenchmarkTop.contracts :=
    (intendedBenchmarkProblem.disaggStableEquiv_apply_contracts (Sum.inr .w0)
      benchmarkW0Stage1 benchmarkW0Stage2
      benchmarkW0Stage1_isLinear.isPlott benchmarkW0Stage2_isLinear.isPlott rfl _).symm.trans
      (congrArg StableSystem.contracts (intendedBenchmarkTwoStageEquiv.apply_symm_apply _))
  exact ⟨intendedBenchmarkProblem_isBipartite, intendedBenchmarkProblem_isSequentialWorker,
    intendedBenchmarkProblem_isCardinallyMonotoneFirm, benchmarkW0Stages_seq_ne_comm,
    intendedBenchmarkProblem_not_isLinear_w0, intendedBenchmarkProblem_not_isLinear_m0,
    two_le_ncard_stableSystem_intendedBenchmarkProblem, hBotLtTop, hImgTop ▸ hBijProj,
    intendedBenchmarkLinearizedOrderIso.symm.lt_iff_lt.mpr intendedBenchmarkBot_lt_top⟩

end IntendedBenchmark

end Papers.arxiv_2401_00748
