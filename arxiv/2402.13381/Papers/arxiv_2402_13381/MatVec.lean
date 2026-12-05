module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v1), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import Papers.arxiv_2402_13381.Construction

/-!
# Tree Semi-Separable State-Space Equations and Fast Matrix-Vector Products

Formalizes Section 6.1 of Govindarajan and Chandrasekaran, *Tree semi-separable matrices: a
simultaneous generalization of sequentially and hierarchically semi-separable representations*
(`arXiv:2402.13381v1`), under standard Lean axioms: tree chordality and perfect elimination
orderings, unrooted and rooted TSS state-space equations, unique solvability over arbitrary
semirings, and the three-stage level-by-level fast matrix-vector product algorithm.

## Main declarations

- **Tree combinatorics & perfect elimination**:
  `coe_erase_childrenFinset_eq_siblings`, `unitHankelFinset_subset_of_incoming`,
  `card_unitHankelFinset_lt_of_incoming`, `exists_isPerfectElimination`,
  `isChordal_and_exists_isPerfectElimination`,
  `subsingleton_later_adj_of_isPerfectElimination`.
- **State-space recurrences & fast matrix-vector product**:
  `TSSGenerator.SatisfiesStateEq`, `TSSGenerator.stateVec`, `TSSGenerator.outputVec`,
  `TSSGenerator.satisfiesStateEq_stateVec`, `TSSGenerator.eq_stateVec_of_satisfiesStateEq`,
  `TSSGenerator.satisfiesStateEq_iff_eq_stateVec`, `TSSGenerator.existsUnique_satisfiesStateEq`,
  `TSSGenerator.outputVec_stateVec_eq_mulVec`, `TSSGenerator.stateVec_upward`,
  `TSSGenerator.stateVec_upward_of_isRootedLeaf`, `TSSGenerator.stateVec_downward_root`,
  `TSSGenerator.stateVec_downward_of_isChild`, `TSSGenerator.outputVec_stateVec_root`,
  `TSSGenerator.outputVec_stateVec_of_isChild`, `TSSGenerator.diagStageVec`,
  `TSSGenerator.upsweepState`, `TSSGenerator.upsweepVec`, `TSSGenerator.downsweepState`,
  `TSSGenerator.downsweepVec`, `TSSGenerator.fastMulVec`, `TSSGenerator.fastMulVec_eq_mulVec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v1`):
`\label{sec:TSSsystems}`, and `main.tex` lines 1049–1077.

## Formalization Notes

None (minor bound-variable and spinner-index normalizations: $\mathrm{D}^j \boldsymbol{x}_i
\mapsto \mathrm{D}^j \boldsymbol{x}_j$ at `main.tex:1034,1044`, $\mathrm{B}^j_i \mapsto
\mathrm{C}^j_i$ at `main.tex:1044`, and downward parent-to-child dart indexing at
`main.tex:1067-1074`).
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

/-! ## Section 1. Rooted Siblings, Unit-Hankel Monotonicity, and Tree Perfect Elimination -/

section TreeHelpers

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Removing a child `j` from `hG.children r i` yields the sibling set `siblings hG r j`. -/
@[scoped simp] theorem coe_erase_childrenFinset_eq_siblings (hG : G.IsTree) {r i j : V}
    (hj : hG.IsChild r i j) : hG.children r i \ {j} = siblings hG r j := by
  ext w; rw [Set.mem_sdiff, Set.mem_singleton_iff, hG.mem_children_iff, mem_siblings_iff hG,
    hG.isAncestor_treeParent_of_isChild hj]
  exact ⟨fun ⟨hw, hne⟩ ↦ ⟨hne, hj.ne_root, hw.ne_root, hG.isAncestor_treeParent_of_isChild hw⟩,
    fun ⟨hne, _, hw_root, hpar⟩ ↦ ⟨(hG.treeParent_eq_iff hw_root).mp hpar, hne⟩⟩

/-- Incoming darts `d' ≠ d.symm` at `d.fst` satisfy `unitHankelFinset G d' ⊆ unitHankelFinset G d`.
-/
theorem unitHankelFinset_subset_of_incoming [Fintype V] (hG : G.IsTree) {d d' : G.Dart}
    (hd : d'.snd = d.fst) (hne : d' ≠ d.symm) :
    unitHankelFinset G d' ⊆ unitHankelFinset G d := fun v hv ↦ by
  have hv_set : v ∈ (unitHankelFinset G d : Set V) := by
    rw [coe_unitHankelFinset_eq_insert_iUnion hG d]
    exact Set.mem_insert_of_mem d.fst (Set.mem_iUnion.mpr ⟨⟨d', ⟨hd, hne⟩⟩, Finset.mem_coe.mpr hv⟩)
  exact Finset.mem_coe.mp hv_set

/-- Incoming darts `d' ≠ d.symm` at `d.fst` strictly decrease `(unitHankelFinset G ·).card`. -/
theorem card_unitHankelFinset_lt_of_incoming [Fintype V] (hG : G.IsTree) {d d' : G.Dart}
    (hd : d'.snd = d.fst) (hne : d' ≠ d.symm) :
    (unitHankelFinset G d').card < (unitHankelFinset G d).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (unitHankelFinset_subset_of_incoming hG hd hne)).mpr
      ⟨d.fst, fst_mem_unitHankelFinset G d, hd ▸ snd_notMem_unitHankelFinset hG d'⟩)

/-- Every finite tree admits a perfect elimination ordering `σ : Fin (Fintype.card V) ≃ V`. -/
theorem exists_isPerfectElimination [Fintype V] (hG : G.IsTree) :
    ∃ σ : Fin (Fintype.card V) ≃ V, G.IsPerfectElimination σ :=
  G.isChordal_iff_exists_isPerfectElimination.mp hG.isAcyclic.isChordal

/-- Every finite tree is chordal and admits a perfect elimination ordering. -/
theorem isChordal_and_exists_isPerfectElimination [Fintype V] (hG : G.IsTree) :
    G.IsChordal ∧ ∃ σ : Fin (Fintype.card V) ≃ V, G.IsPerfectElimination σ :=
  ⟨hG.isAcyclic.isChordal, exists_isPerfectElimination hG⟩

/-- Along any PEO `σ` of an acyclic graph `G`, each `σ i` has at most one later neighbor `σ j`. -/
theorem subsingleton_later_adj_of_isPerfectElimination {n : ℕ} (hG : G.IsAcyclic)
    {σ : Fin n ≃ V} (hσ : G.IsPerfectElimination σ) (i : Fin n) :
    {j : Fin n | i < j ∧ G.Adj (σ i) (σ j)}.Subsingleton := by
  classical
  rintro j ⟨hij, hadj_j⟩ k ⟨hik, hadj_k⟩; by_contra hjk
  exact hG.cliqueFree_three {σ i, σ j, σ k} (is3Clique_triple_iff.mpr
    ⟨hadj_j, hadj_k, isPerfectElimination_iff.mp hσ hij hik hjk hadj_j hadj_k⟩)

end TreeHelpers

/-! ## Section 2. Unrooted TSS State-Space Equations and Unique Solvability -/

open Matrix

section UnrootedStateSpace

variable {V R : Type*} {G : SimpleGraph V} {m n : V → Type*} {σ : G.Dart → Type*}

/-- Closed-form dart state vector `h_d` of a TSS generator `S` on tree `(G, hG)` driven by `x`. -/
noncomputable def TSSGenerator.stateVec [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) (d : G.Dart) : σ d → R :=
  ∑ k : unitHankelFinset G d, S.walkInput (hG.uniquePath k.1 d.fst) d rfl *ᵥ fun c ↦ x ⟨k.1, c⟩
theorem TSSGenerator.stateVec_def [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) (d : G.Dart) : S.stateVec hG x d = ∑ k : unitHankelFinset G d,
      S.walkInput (hG.uniquePath k.1 d.fst) d rfl *ᵥ fun c ↦ x ⟨k.1, c⟩ := rfl
@[simp, grind =] theorem TSSGenerator.stateVec_apply [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) (d : G.Dart) (a : σ d) : S.stateVec hG x d a =
      ∑ k : unitHankelFinset G d,
        (S.walkInput (hG.uniquePath k.1 d.fst) d rfl *ᵥ fun c ↦ x ⟨k.1, c⟩) a := by
  rw [S.stateVec_def, Finset.sum_apply]

/-- `S.stateVec hG x d` equals `S.unitHankelRight hG d` applied to `x` on `unitHankelFinset G d`. -/
theorem TSSGenerator.unitHankelRight_mulVec_eq_stateVec [Fintype V] [Semiring R]
    [∀ j, Fintype (n j)] [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) (d : G.Dart) :
    S.unitHankelRight hG d *ᵥ (fun q ↦ x ⟨q.1.1, q.2⟩) = S.stateVec hG x d := by
  ext a; simp [mulVec, dotProduct, Fintype.sum_sigma]

/-- Stage 1 (diagonal stage) initializing `b_i = S.diag i *ᵥ x_i` at each vertex `i : V`. -/
def TSSGenerator.diagStageVec [Semiring R] [∀ j, Fintype (n j)] (S : TSSGenerator G m n σ R)
    (x : (Σ j : V, n j) → R) (i : V) : m i → R := S.diag i *ᵥ fun c ↦ x ⟨i, c⟩
theorem TSSGenerator.diagStageVec_def [Semiring R] [∀ j, Fintype (n j)]
    (S : TSSGenerator G m n σ R) (x : (Σ j : V, n j) → R) (i : V) :
    S.diagStageVec x i = S.diag i *ᵥ fun c ↦ x ⟨i, c⟩ := rfl

section DecidableGraph

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R]
  [∀ j, Fintype (n j)] [∀ d, Fintype (σ d)]

/-- Predicate asserting that `h` satisfies the unrooted TSS state-space equations driven by `x`. -/
def TSSGenerator.SatisfiesStateEq (S : TSSGenerator G m n σ R) (x : (Σ j : V, n j) → R)
    (h : ∀ d : G.Dart, σ d → R) : Prop :=
  ∀ d : G.Dart, h d = ∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
    S.trans d d'.1 d'.2.1 *ᵥ h d'.1 + S.inp d *ᵥ fun c ↦ x ⟨d.fst, c⟩
theorem TSSGenerator.satisfiesStateEq_def (S : TSSGenerator G m n σ R) (x : (Σ j : V, n j) → R)
    (h : ∀ d : G.Dart, σ d → R) : S.SatisfiesStateEq x h = ∀ d : G.Dart,
      h d = ∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
        S.trans d d'.1 d'.2.1 *ᵥ h d'.1 + S.inp d *ᵥ fun c ↦ x ⟨d.fst, c⟩ := rfl
@[simp, grind =] theorem TSSGenerator.satisfiesStateEq_iff {S : TSSGenerator G m n σ R}
    {x : (Σ j : V, n j) → R} {h : ∀ d : G.Dart, σ d → R} :
    S.SatisfiesStateEq x h ↔ ∀ d : G.Dart,
      h d = ∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
        S.trans d d'.1 d'.2.1 *ᵥ h d'.1 + S.inp d *ᵥ fun c ↦ x ⟨d.fst, c⟩ := Iff.rfl

/-- Node output vector `b_j` produced from dart states `h` and node input `x`. -/
def TSSGenerator.outputVec (S : TSSGenerator G m n σ R) (h : ∀ d : G.Dart, σ d → R)
    (x : (Σ j : V, n j) → R) (j : V) : m j → R :=
  (∑ d : {d : G.Dart // d.snd = j}, d.2 ▸ (S.out d.1 *ᵥ h d.1)) + S.diag j *ᵥ fun c ↦ x ⟨j, c⟩
theorem TSSGenerator.outputVec_def (S : TSSGenerator G m n σ R) (h : ∀ d : G.Dart, σ d → R)
    (x : (Σ j : V, n j) → R) (j : V) : S.outputVec h x j =
      (∑ d : {d : G.Dart // d.snd = j}, d.2 ▸ (S.out d.1 *ᵥ h d.1)) +
        S.diag j *ᵥ fun c ↦ x ⟨j, c⟩ := rfl
@[simp, grind =] theorem TSSGenerator.outputVec_apply (S : TSSGenerator G m n σ R)
    (h : ∀ d : G.Dart, σ d → R) (x : (Σ j : V, n j) → R) (j : V) (r : m j) :
    S.outputVec h x j r = (∑ d : {d : G.Dart // d.snd = j}, (d.2 ▸ (S.out d.1 *ᵥ h d.1)) r) +
      (S.diag j *ᵥ fun c ↦ x ⟨j, c⟩) r := by rw [S.outputVec_def, Pi.add_apply, Finset.sum_apply]

/-- The closed-form state family `S.stateVec hG x` satisfies `S.SatisfiesStateEq x` on `(G, hG)`. -/
theorem TSSGenerator.satisfiesStateEq_stateVec (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) : S.SatisfiesStateEq x (S.stateVec hG x) := by
  rw [satisfiesStateEq_iff]; intro d
  let f : V → (σ d → R) := fun v ↦ S.walkInput (hG.uniquePath v d.fst) d rfl *ᵥ fun c ↦ x ⟨v, c⟩
  let I : Finset G.Dart := {d' : G.Dart | d'.snd = d.fst ∧ d' ≠ d.symm}.toFinite.toFinset
  have hmemI : ∀ d', d' ∈ I ↔ d'.snd = d.fst ∧ d' ≠ d.symm := fun _ ↦ Set.Finite.mem_toFinset _
  have hfst_not : d.fst ∉ I.biUnion (unitHankelFinset G) := by
    rw [Finset.mem_biUnion]; rintro ⟨d', hd', hmem⟩
    exact snd_notMem_unitHankelFinset hG d' ((hmemI d').mp hd' |>.1.symm ▸ hmem)
  have hdisj : (I : Set G.Dart).PairwiseDisjoint (unitHankelFinset G) := fun d₁ hd₁ d₂ hd₂ hne ↦
    pairwise_disjoint_unitHankelFinset hG d (i := ⟨d₁, (hmemI d₁).mp hd₁⟩)
      (j := ⟨d₂, (hmemI d₂).mp hd₂⟩) (fun h ↦ hne (congrArg Subtype.val h))
  rw [S.stateVec_def, Finset.sum_coe_sort (unitHankelFinset G d) f,
    unitHankelFinset_eq_disjUnion hG d, Finset.sum_insert hfst_not, Finset.sum_biUnion hdisj,
    add_comm]
  have hfst_eq : f d.fst = S.inp d *ᵥ fun c ↦ x ⟨d.fst, c⟩ := by
    dsimp only [f]; rw [hG.uniquePath_self, S.walkInput_nil]
  rw [hfst_eq]; refine congrArg (· + S.inp d *ᵥ fun c ↦ x ⟨d.fst, c⟩) ?_
  refine Finset.sum_bij (fun d' hd' ↦ (⟨d', (hmemI d').mp hd'⟩ :
      {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun d' _ ↦ ⟨d'.1, (hmemI d'.1).mpr d'.2, Subtype.ext rfl⟩) fun d' hd' ↦ ?_
  obtain ⟨hd_eq, hne⟩ := (hmemI d').mp hd'
  rw [S.stateVec_def, mulVec_sum, ← Finset.sum_coe_sort (unitHankelFinset G d') f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨_, htr⟩ := S.trans_mul_unitHankelRight hG hd_eq hne
  rw [mulVec_mulVec]; refine congrArg (· *ᵥ fun c ↦ x ⟨k.1, c⟩) (ext fun a c ↦ ?_)
  simpa [Matrix.mul_apply] using (congrFun (congrFun htr a) ⟨k, c⟩).symm

/-- Any dart state family satisfying `S.SatisfiesStateEq x h` on `(G, hG)` equals `S.stateVec hG x`
over any semiring `R`. -/
theorem TSSGenerator.eq_stateVec_of_satisfiesStateEq (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    {x : (Σ j : V, n j) → R} {h : ∀ d : G.Dart, σ d → R} (hh : S.SatisfiesStateEq x h) :
    h = S.stateVec hG x := by
  funext d
  refine (InvImage.wf (fun d : G.Dart ↦ (unitHankelFinset G d).card) wellFounded_lt).induction
    (C := fun d ↦ h d = S.stateVec hG x d) d fun d ih ↦ ?_
  rw [satisfiesStateEq_iff.mp hh d, satisfiesStateEq_iff.mp (S.satisfiesStateEq_stateVec hG x) d]
  refine congrArg (· + S.inp d *ᵥ fun c ↦ x ⟨d.fst, c⟩) (Finset.sum_congr rfl fun d' _ ↦ ?_)
  rw [ih d'.1 (card_unitHankelFinset_lt_of_incoming hG d'.2.1 d'.2.2)]

/-- `S.SatisfiesStateEq x h` holds on `(G, hG)` iff `h = S.stateVec hG x`. -/
theorem TSSGenerator.satisfiesStateEq_iff_eq_stateVec (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    {x : (Σ j : V, n j) → R} {h : ∀ d : G.Dart, σ d → R} :
    S.SatisfiesStateEq x h ↔ h = S.stateVec hG x :=
  ⟨S.eq_stateVec_of_satisfiesStateEq hG, fun heq ↦ heq ▸ S.satisfiesStateEq_stateVec hG x⟩

/-- Unique solvability of the unrooted TSS state-space equations over any semiring `R`. -/
theorem TSSGenerator.existsUnique_satisfiesStateEq (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) : ∃! h : ∀ d : G.Dart, σ d → R, S.SatisfiesStateEq x h :=
  ⟨S.stateVec hG x, S.satisfiesStateEq_stateVec hG x, fun _ ↦ S.eq_stateVec_of_satisfiesStateEq hG⟩

/-- Evaluating `S.outputVec` on `S.stateVec hG x` reproduces `(S.toMatrix hG *ᵥ x) ⟨j, r⟩`. -/
theorem TSSGenerator.outputVec_stateVec_eq_mulVec (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) (j : V) (r : m j) :
    S.outputVec (S.stateVec hG x) x j r = (S.toMatrix hG *ᵥ x) ⟨j, r⟩ := by
  rw [mulVec_sigma_eq_sum_sigmaBlock]
  let g : V → (m j → R) := fun k ↦ sigmaBlock (S.toMatrix hG) j k *ᵥ fun c ↦ x ⟨k, c⟩
  have hsum_univ : ∑ k : V, g k = g j + ∑ k ∈ Finset.univ.erase j, g k :=
    (Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)).symm
  have hdiag : g j = S.diag j *ᵥ fun c ↦ x ⟨j, c⟩ := by
    dsimp only [g]; rw [S.sigmaBlock_toMatrix_self hG j]
  rw [hsum_univ, Pi.add_apply, add_comm, S.outputVec_def, Pi.add_apply, hdiag]
  refine congrArg (· + (S.diag j *ᵥ fun c ↦ x ⟨j, c⟩) r) ?_
  let D : Finset {d : G.Dart // d.snd = j} := Finset.univ
  have hpart : Finset.univ.erase j = D.biUnion (fun d ↦ unitHankelFinset G d.1) := by
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, D, true_and,
      Subtype.exists, mem_unitHankelFinset_iff]
    have hbi := Set.ext_iff.mp (hG.biUnion_bridgeReachSet_neighborSet j) v
    simp only [Set.mem_iUnion, SimpleGraph.mem_neighborSet, Set.mem_compl_iff,
      Set.mem_singleton_iff] at hbi
    rw [ne_eq, ← hbi]
    exact ⟨fun ⟨y, hjy, hv⟩ ↦ ⟨⟨(y, j), hjy.symm⟩, rfl, hv⟩,
      fun ⟨d, hd, hv⟩ ↦ ⟨d.fst, hd ▸ d.adj.symm, hd ▸ hv⟩⟩
  have hdisj : (D : Set {d : G.Dart // d.snd = j}).PairwiseDisjoint
      (fun d ↦ unitHankelFinset G d.1) := fun d₁ _ d₂ _ hne ↦ by
    rw [Function.onFun, ← Finset.disjoint_coe, coe_unitHankelFinset G, coe_unitHankelFinset G]
    have hfst_ne : d₁.1.fst ≠ d₂.1.fst := fun hfst ↦
      hne (Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext hfst (d₁.2.trans d₂.2.symm))))
    rcases d₁ with ⟨d₁, rfl⟩; rcases d₂ with ⟨d₂, hd₂⟩
    change Disjoint (G.bridgeReachSet d₁.fst d₁.snd) (G.bridgeReachSet d₂.fst d₂.snd); rw [hd₂]
    exact hG.pairwise_disjoint_bridgeReachSet_neighborSet d₁.snd (i := ⟨d₁.fst, d₁.adj.symm⟩)
      (j := ⟨d₂.fst, hd₂ ▸ d₂.adj.symm⟩) (fun h ↦ hfst_ne (congrArg Subtype.val h))
  rw [hpart, Finset.sum_biUnion hdisj]; refine congrFun (Finset.sum_congr rfl fun d _ ↦ ?_) r
  rcases d with ⟨d, rfl⟩
  rw [S.stateVec_def, mulVec_sum, ← Finset.sum_coe_sort (unitHankelFinset G d) g]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulVec_mulVec]; refine congrArg (· *ᵥ fun c ↦ x ⟨k.1, c⟩) (ext fun r' c ↦ ?_)
  simpa [Matrix.mul_apply] using (congrFun (congrFun (S.unitHankelBlock_toMatrix_eq_mul hG d)
    ⟨⟨d.snd, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG d)⟩, r'⟩) ⟨k, c⟩).symm

end DecidableGraph

end UnrootedStateSpace

/-! ## Section 3. Rooted Spinner Recurrences and Fast Matrix-Vector Product Algorithm -/

section RootedFastMatVec

private lemma isChild_asymm_local {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {r a b : V}
    (hab : hG.IsChild r a b) (hba : hG.IsChild r b a) : False := by
  have h₁ := hab.vertexLength_eq; have h₂ := hba.vertexLength_eq; omega

section RootedDartSums

variable {V α : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [AddCommMonoid α]

private lemma sum_dart_snd_root (hG : G.IsTree) (r : V) (F : {d : G.Dart // d.snd = r} → α) :
    (∑ d : {d : G.Dart // d.snd = r}, F d) = ∑ w : hG.childrenFinset r r,
      F ⟨⟨(w.1, r), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩, rfl⟩ := by
  symm; refine Finset.sum_bij (fun (w : hG.childrenFinset r r) _ ↦
      ⟨⟨(w.1, r), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩, rfl⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {d : G.Dart // _} ↦ z.1.fst) h))
    (fun d _ ↦ ?_) (fun _ _ ↦ rfl)
  rcases d with ⟨⟨⟨w, u⟩, hadj⟩, hsnd⟩; dsimp only at hsnd; subst u
  exact ⟨⟨w, hG.mem_childrenFinset_iff.mpr ((hG.isChild_def r r w).mpr
    ⟨hadj.symm, hG.isAncestor_root r w⟩)⟩, Finset.mem_univ _, Subtype.ext rfl⟩

private lemma sum_dart_snd_of_isChild {hG : G.IsTree} {r p j : V} (hp : hG.IsChild r p j)
    (F : {d : G.Dart // d.snd = j} → α) :
    (∑ d : {d : G.Dart // d.snd = j}, F d) = F ⟨⟨(p, j), hp.adj⟩, rfl⟩ +
      ∑ w : hG.childrenFinset r j,
        F ⟨⟨(w.1, j), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩, rfl⟩ := by
  let dp : {d : G.Dart // d.snd = j} := ⟨⟨(p, j), hp.adj⟩, rfl⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ dp)]
  refine congrArg (F dp + ·) ?_; symm
  refine Finset.sum_bij (fun (w : hG.childrenFinset r j) _ ↦
      ⟨⟨(w.1, j), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩, rfl⟩)
    (fun w _ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
      have hfst : w.1 = p := congrArg (fun z : {d : G.Dart // _} ↦ z.1.fst) heq
      exact isChild_asymm_local hp (hfst ▸ hG.mem_childrenFinset_iff.mp w.2), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {d : G.Dart // _} ↦ z.1.fst) h))
    (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
  have hne_dp : d ≠ dp := (Finset.mem_erase.mp hd).1
  rcases d with ⟨⟨⟨w, u⟩, hadj⟩, hsnd⟩; dsimp only at hsnd; subst u
  rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hadj.symm with hcw | hpw
  · exact ⟨⟨w, hG.mem_childrenFinset_iff.mpr hcw⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · exact (hne_dp (Subtype.ext (SimpleGraph.Dart.ext _ _
      (Prod.ext (hpw.unique_parent hp) rfl)))).elim

private lemma sum_incoming_dart_eq (d : G.Dart)
    (F : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm} → α) :
    (∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm}, F d') =
      ∑ d' : {d' : G.Dart // d'.snd = d.fst},
        if hne : d'.1 ≠ d.symm then F ⟨d'.1, d'.2, hne⟩ else 0 := by
  symm; rw [← Finset.sum_filter_of_ne
    (p := fun d' : {d' : G.Dart // d'.snd = d.fst} ↦ d'.1 ≠ d.symm)
    fun _ _ h0 ↦ by_contra fun hne ↦ h0 (by simp [hne])]
  refine Finset.sum_bij (fun x hx ↦ ⟨x.1, x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun d' _ ↦ ⟨⟨d'.1, d'.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d'.2.2⟩,
      Subtype.ext rfl⟩) fun x hx ↦ ?_
  have hne := (Finset.mem_filter.mp hx).2; simp [hne]

end RootedDartSums

section UpwardRecurrences

variable {V R : Type*} {G : SimpleGraph V} {m n : V → Type*} {σ : G.Dart → Type*}
  [Fintype V] [Semiring R] [∀ j, Fintype (n j)] [∀ d, Fintype (σ d)]

/-- Rooted upward spinner recurrence from child `i` to parent `j` (`hj : hG.IsChild r j i`). -/
theorem TSSGenerator.stateVec_upward [DecidableRel G.Adj] (S : TSSGenerator G m n σ R)
    {hG : G.IsTree} {r j i : V} (hj : hG.IsChild r j i) (x : (Σ k : V, n k) → R) :
    S.stateVec hG x ⟨(i, j), hj.adj.symm⟩ =
      (∑ w : hG.childrenFinset r i, S.spinnerU hj (hG.mem_childrenFinset_iff.mp w.2) *ᵥ
        S.stateVec hG x ⟨(w.1, i), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩) +
        S.spinnerB hj *ᵥ fun c ↦ x ⟨i, c⟩ := by
  classical
  rw [satisfiesStateEq_iff.mp (S.satisfiesStateEq_stateVec hG x) ⟨(i, j), hj.adj.symm⟩,
    ← S.spinnerB_def hj, sum_incoming_dart_eq ⟨(i, j), hj.adj.symm⟩, sum_dart_snd_of_isChild hj]
  have h0 : ¬ (⟨(j, i), hj.adj⟩ : G.Dart) ≠ (⟨(i, j), hj.adj.symm⟩ : G.Dart).symm :=
    not_not.mpr rfl
  simp only [h0, ↓reduceDIte, zero_add]
  refine congrArg (· + S.spinnerB hj *ᵥ fun c ↦ x ⟨i, c⟩) (Finset.sum_congr rfl fun w _ ↦ ?_)
  have hw := hG.mem_childrenFinset_iff.mp w.2
  have hne : (⟨(w.1, i), hw.adj.symm⟩ : G.Dart) ≠ ⟨(j, i), hj.adj⟩ := fun heq ↦ by
    have hfst : w.1 = j := congrArg (fun z : G.Dart ↦ z.fst) heq
    exact isChild_asymm_local hj (hfst ▸ hw)
  rw [S.spinnerU_def]; split_ifs with h
  · rfl
  · exact (h hne).elim

/-- Rooted leaf base case (`IsRootedLeaf hG r i`): upward state equals `S.spinnerB hj *ᵥ x_i`. -/
theorem TSSGenerator.stateVec_upward_of_isRootedLeaf (S : TSSGenerator G m n σ R) {hG : G.IsTree}
    {r j i : V} (hj : hG.IsChild r j i) (hleaf : IsRootedLeaf hG r i) (x : (Σ k : V, n k) → R) :
    S.stateVec hG x ⟨(i, j), hj.adj.symm⟩ = S.spinnerB hj *ᵥ fun c ↦ x ⟨i, c⟩ := by
  classical
  have hemp : hG.childrenFinset r i = ∅ := by
    rw [← Finset.coe_eq_empty, hG.coe_childrenFinset]; exact (isRootedLeaf_iff hG).mp hleaf
  have hempty_univ : (Finset.univ : Finset (hG.childrenFinset r i)) = ∅ :=
    Finset.univ_eq_empty_iff.mpr ⟨fun w ↦ by simpa [hemp] using w.2⟩
  rw [S.stateVec_upward hj x, hempty_univ, Finset.sum_empty, zero_add]

/-- Stage 2 state recurrence (upsweep over levels `l = treeDepth G r, ..., 1` in decreasing order
as `s` runs from `0` to `treeDepth G r`). -/
noncomputable def TSSGenerator.upsweepState [DecidableRel G.Adj] (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (r : V) (x : (Σ j : V, n j) → R) : ℕ → ∀ d : G.Dart, σ d → R
  | 0 => fun _ ↦ 0
  | s + 1 =>
    let prev := S.upsweepState hG r x s; let l := treeDepth G r - s
    fun d ↦ by
      classical
      exact if h : 1 ≤ l ∧ G.vertexLength r d.fst = l ∧ hG.IsChild r d.snd d.fst then
        (∑ w : hG.childrenFinset r d.fst, S.spinnerU h.2.2 (hG.mem_childrenFinset_iff.mp w.2) *ᵥ
          prev ⟨(w.1, d.fst), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩) +
          S.spinnerB h.2.2 *ᵥ fun c ↦ x ⟨d.fst, c⟩
      else prev d

/-- Stage 2 output accumulation (upsweep over levels `l = treeDepth G r, ..., 1`). -/
noncomputable def TSSGenerator.upsweepVec [DecidableRel G.Adj] (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (r : V) (x : (Σ j : V, n j) → R) : ℕ → ∀ j : V, m j → R
  | 0 => S.diagStageVec x
  | s + 1 =>
    let bPrev := S.upsweepVec hG r x s; let hCur := S.upsweepState hG r x (s + 1)
    let l := treeDepth G r - s
    fun j ↦ if 1 ≤ l ∧ G.vertexLength r j = l - 1 then
      bPrev j + ∑ i : hG.childrenFinset r j, S.spinnerC (hG.mem_childrenFinset_iff.mp i.2) *ᵥ
        hCur ⟨(i.1, j), (hG.mem_childrenFinset_iff.mp i.2).adj.symm⟩
    else bPrev j

private lemma upsweepState_invariant [DecidableRel G.Adj] (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (r : V) (x : (Σ j : V, n j) → R) :
    ∀ s ≤ treeDepth G r, ∀ d : G.Dart, hG.IsChild r d.snd d.fst →
      treeDepth G r - s < G.vertexLength r d.fst → S.upsweepState hG r x s d = S.stateVec hG x d
  | 0, _, d, _, hlt => by have := vertexLength_le_treeDepth G r d.fst; omega
  | s + 1, hs, d, hchild, hlt => by
    classical
    dsimp only [TSSGenerator.upsweepState]; split_ifs with hg
    · rcases d with ⟨⟨i, j⟩, hadj⟩; rw [S.stateVec_upward hchild x]
      refine congrArg (· + S.spinnerB hchild *ᵥ fun c ↦ x ⟨i, c⟩)
        (Finset.sum_congr rfl fun w _ ↦ ?_)
      have hw := hG.mem_childrenFinset_iff.mp w.2
      have hlen_w : treeDepth G r - s < G.vertexLength r w.1 := by
        have hv := hw.vertexLength_eq; have hl := hg.2.1; dsimp only at hl; omega
      rw [upsweepState_invariant S hG r x s (by omega) ⟨(w.1, i), hw.adj.symm⟩ hw hlen_w]
    · have hne : G.vertexLength r d.fst ≠ treeDepth G r - s := fun hl ↦ hg ⟨by omega, hl, hchild⟩
      exact upsweepState_invariant S hG r x s (by omega) d hchild (by omega)

private lemma upsweepVec_invariant [DecidableRel G.Adj] (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (r : V) (x : (Σ j : V, n j) → R) :
    ∀ s ≤ treeDepth G r, ∀ j : V,
      (treeDepth G r - s ≤ G.vertexLength r j → S.upsweepVec hG r x s j =
        (∑ i : hG.childrenFinset r j, S.spinnerC (hG.mem_childrenFinset_iff.mp i.2) *ᵥ
          S.stateVec hG x ⟨(i.1, j), (hG.mem_childrenFinset_iff.mp i.2).adj.symm⟩) +
          S.diag j *ᵥ fun c ↦ x ⟨j, c⟩) ∧
      (G.vertexLength r j < treeDepth G r - s →
        S.upsweepVec hG r x s j = S.diag j *ᵥ fun c ↦ x ⟨j, c⟩)
  | 0, _, j => by
    refine ⟨fun hge ↦ ?_, fun _ ↦ rfl⟩
    have hemp : hG.childrenFinset r j = ∅ := by
      ext i; simp only [hG.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
      intro hi; have hv := hi.vertexLength_eq; have hle := vertexLength_le_treeDepth G r i; omega
    have hempty_univ : (Finset.univ : Finset (hG.childrenFinset r j)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ by simpa [hemp] using i.2⟩
    change S.diag j *ᵥ (fun c ↦ x ⟨j, c⟩) = _; rw [hempty_univ, Finset.sum_empty, zero_add]
  | s + 1, hs, j => by
    obtain ⟨ih_ge, ih_lt⟩ := upsweepVec_invariant S hG r x s (by omega) j
    dsimp only [TSSGenerator.upsweepVec]; refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
    · split_ifs with hg
      · rw [ih_lt (by omega), add_comm]
        refine congrArg (· + S.diag j *ᵥ fun c ↦ x ⟨j, c⟩) (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hi := hG.mem_childrenFinset_iff.mp i.2
        have hlen_i : treeDepth G r - (s + 1) < G.vertexLength r i.1 := by
          have hv := hi.vertexLength_eq; omega
        rw [upsweepState_invariant S hG r x (s + 1) hs ⟨(i.1, j), hi.adj.symm⟩ hi hlen_i]
      · have hne : G.vertexLength r j ≠ treeDepth G r - s - 1 := fun heq ↦ hg ⟨by omega, heq⟩
        exact ih_ge (by omega)
    · split_ifs with hg
      · omega
      · exact ih_lt (by omega)

end UpwardRecurrences

section DownwardAndFastMulVec

variable {V R : Type*} {G : SimpleGraph V} {m n : V → Type*} {σ : G.Dart → Type*}
  [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R]
  [∀ j, Fintype (n j)] [∀ d, Fintype (σ d)]

private lemma children_sibling_sum_eq {α : Type*} [AddCommMonoid α] {hG : G.IsTree} {r i j : V}
    (hj : hG.IsChild r i j) (F : ∀ w : V, hG.IsChild r i w → w ≠ j → α) :
    (∑ w : hG.childrenFinset r i,
      if hne : (⟨(w.1, i), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩ : G.Dart) ≠
          ⟨(j, i), hj.adj.symm⟩ then
        F w.1 (hG.mem_childrenFinset_iff.mp w.2)
          (fun h ↦ hne (SimpleGraph.Dart.ext _ _ (Prod.ext h rfl)))
      else 0) =
    ∑ w : (hG.childrenFinset r i).erase j,
      F w.1 (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2)
        (Finset.mem_erase.mp w.2).1 := by
  let w₀ : hG.childrenFinset r i := ⟨j, hG.mem_childrenFinset_iff.mpr hj⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]
  have hw₀ : ¬ (⟨(w₀.1, i), hj.adj.symm⟩ : G.Dart) ≠ ⟨(j, i), hj.adj.symm⟩ := not_not.mpr rfl
  simp only [hw₀, ↓reduceDIte, zero_add]
  refine Finset.sum_bij
    (fun w hw ↦ ⟨w.1, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h),
      w.2⟩⟩) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun w _ ↦ ⟨⟨w.1, (Finset.mem_erase.mp w.2).2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp w.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
      Subtype.ext rfl⟩) fun w hw ↦ ?_
  have hne_j : w.1 ≠ j := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
  have hne_d : (⟨(w.1, i), (hG.mem_childrenFinset_iff.mp w.2).adj.symm⟩ : G.Dart) ≠
      ⟨(j, i), hj.adj.symm⟩ := fun heq ↦ hne_j (congrArg (fun z : G.Dart ↦ z.fst) heq)
  simp [hne_d]

/-- Rooted downward spinner recurrence from root `r` to child `j` (`hj : hG.IsChild r r j`). -/
theorem TSSGenerator.stateVec_downward_root (S : TSSGenerator G m n σ R) {hG : G.IsTree}
    {r j : V} (hj : hG.IsChild r r j) (x : (Σ k : V, n k) → R) :
    S.stateVec hG x ⟨(r, j), hj.adj⟩ =
      (∑ w : (hG.childrenFinset r r).erase j,
        S.spinnerV hj (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2) *ᵥ
          S.stateVec hG x
            ⟨(w.1, r), (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2).adj.symm⟩) +
        S.spinnerP hj *ᵥ fun c ↦ x ⟨r, c⟩ := by
  rw [satisfiesStateEq_iff.mp (S.satisfiesStateEq_stateVec hG x) ⟨(r, j), hj.adj⟩,
    ← S.spinnerP_def hj, sum_incoming_dart_eq ⟨(r, j), hj.adj⟩, sum_dart_snd_root hG r]
  exact congrArg (· + S.spinnerP hj *ᵥ fun c ↦ x ⟨r, c⟩) (children_sibling_sum_eq hj
    (fun w hw _ ↦ S.spinnerV hj hw *ᵥ S.stateVec hG x ⟨(w, r), hw.adj.symm⟩))

/-- Rooted downward spinner recurrence from non-root parent `i` (`hk : hG.IsChild r k i`) to child
`j` (`hj : hG.IsChild r i j`). -/
theorem TSSGenerator.stateVec_downward_of_isChild (S : TSSGenerator G m n σ R) {hG : G.IsTree}
    {r k i j : V} (hk : hG.IsChild r k i) (hj : hG.IsChild r i j) (x : (Σ u : V, n u) → R) :
    S.stateVec hG x ⟨(i, j), hj.adj⟩ =
      S.spinnerW hj hk *ᵥ S.stateVec hG x ⟨(k, i), hk.adj⟩ +
        (∑ w : (hG.childrenFinset r i).erase j,
          S.spinnerV hj (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2) *ᵥ
            S.stateVec hG x
              ⟨(w.1, i), (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2).adj.symm⟩) +
        S.spinnerP hj *ᵥ fun c ↦ x ⟨i, c⟩ := by
  rw [satisfiesStateEq_iff.mp (S.satisfiesStateEq_stateVec hG x) ⟨(i, j), hj.adj⟩,
    ← S.spinnerP_def hj, sum_incoming_dart_eq ⟨(i, j), hj.adj⟩, sum_dart_snd_of_isChild hk]
  have hne_p : (⟨(k, i), hk.adj⟩ : G.Dart) ≠ ⟨(j, i), hj.adj.symm⟩ := fun heq ↦ by
    have hfst : k = j := congrArg (fun z : G.Dart ↦ z.fst) heq
    exact isChild_asymm_local hk (hfst ▸ hj)
  have hp_term : (if hne : (⟨(k, i), hk.adj⟩ : G.Dart) ≠ (⟨(i, j), hj.adj⟩ : G.Dart).symm then
      S.trans ⟨(i, j), hj.adj⟩ ⟨(k, i), hk.adj⟩ rfl *ᵥ S.stateVec hG x ⟨(k, i), hk.adj⟩ else 0) =
      S.spinnerW hj hk *ᵥ S.stateVec hG x ⟨(k, i), hk.adj⟩ := by
    rw [S.spinnerW_def]; split_ifs with h
    · rfl
    · exact (h hne_p).elim
  rw [hp_term]; refine congrArg (· + S.spinnerP hj *ᵥ fun c ↦ x ⟨i, c⟩)
    (congrArg (S.spinnerW hj hk *ᵥ S.stateVec hG x ⟨(k, i), hk.adj⟩ + ·) ?_)
  exact children_sibling_sum_eq hj
    (fun w hw _ ↦ S.spinnerV hj hw *ᵥ S.stateVec hG x ⟨(w, i), hw.adj.symm⟩)

/-- Rooted output formula at the root `r` in terms of `S.spinnerC` and `S.diag r`. -/
theorem TSSGenerator.outputVec_stateVec_root (S : TSSGenerator G m n σ R) {hG : G.IsTree}
    (r : V) (x : (Σ k : V, n k) → R) :
    S.outputVec (S.stateVec hG x) x r =
      (∑ i : hG.childrenFinset r r, S.spinnerC (hG.mem_childrenFinset_iff.mp i.2) *ᵥ
        S.stateVec hG x ⟨(i.1, r), (hG.mem_childrenFinset_iff.mp i.2).adj.symm⟩) +
        S.diag r *ᵥ fun c ↦ x ⟨r, c⟩ := by
  rw [S.outputVec_def, sum_dart_snd_root hG r]
  exact congrArg (· + S.diag r *ᵥ fun c ↦ x ⟨r, c⟩)
    (Finset.sum_congr rfl fun _ _ ↦ by rw [S.spinnerC_def])

/-- Rooted output formula at a non-root vertex `j` (`hp : hG.IsChild r p j`). -/
theorem TSSGenerator.outputVec_stateVec_of_isChild (S : TSSGenerator G m n σ R) {hG : G.IsTree}
    {r p j : V} (hp : hG.IsChild r p j) (x : (Σ k : V, n k) → R) :
    S.outputVec (S.stateVec hG x) x j =
      S.spinnerQ hp *ᵥ S.stateVec hG x ⟨(p, j), hp.adj⟩ +
        (∑ i : hG.childrenFinset r j, S.spinnerC (hG.mem_childrenFinset_iff.mp i.2) *ᵥ
          S.stateVec hG x ⟨(i.1, j), (hG.mem_childrenFinset_iff.mp i.2).adj.symm⟩) +
        S.diag j *ᵥ fun c ↦ x ⟨j, c⟩ := by
  rw [S.outputVec_def, sum_dart_snd_of_isChild hp, ← S.spinnerQ_def hp]
  exact congrArg (· + S.diag j *ᵥ fun c ↦ x ⟨j, c⟩)
    (congrArg (S.spinnerQ hp *ᵥ _ + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [S.spinnerC_def]))

/-- Stage 3 state recurrence (downsweep over levels `l = 1, ..., treeDepth G r` in increasing
order as `t` runs from `0` to `treeDepth G r`). -/
noncomputable def TSSGenerator.downsweepState (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) : ℕ → ∀ d : G.Dart, σ d → R
  | 0 => fun _ ↦ 0
  | t + 1 =>
    let prev := S.downsweepState hG r x t; let hUp := S.upsweepState hG r x (treeDepth G r)
    fun d ↦ by
      classical
      exact if h : G.vertexLength r d.snd = t + 1 ∧ hG.IsChild r d.fst d.snd then
        let sibSum := ∑ w : (hG.childrenFinset r d.fst).erase d.snd,
          S.spinnerV h.2 (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2) *ᵥ
            hUp ⟨(w.1, d.fst), (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2).adj.symm⟩
        if hi : d.fst = r then sibSum + S.spinnerP h.2 *ᵥ fun c ↦ x ⟨d.fst, c⟩
        else
          let hk := hG.isChild_treeParent hi
          S.spinnerW h.2 hk *ᵥ prev ⟨(hG.treeParent r d.fst, d.fst), hk.adj⟩ +
            sibSum + S.spinnerP h.2 *ᵥ fun c ↦ x ⟨d.fst, c⟩
      else prev d

/-- Stage 3 output accumulation (downsweep over levels `l = 1, ..., treeDepth G r`). -/
noncomputable def TSSGenerator.downsweepVec (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) : ℕ → ∀ j : V, m j → R
  | 0 => S.upsweepVec hG r x (treeDepth G r)
  | t + 1 =>
    let bPrev := S.downsweepVec hG r x t; let hCur := S.downsweepState hG r x (t + 1)
    fun j ↦ if h : G.vertexLength r j = t + 1 then
      have hj : j ≠ r := fun hr ↦ by rw [hr, G.vertexLength_self] at h; omega
      let hp := hG.isChild_treeParent hj
      bPrev j + S.spinnerQ hp *ᵥ hCur ⟨(hG.treeParent r j, j), hp.adj⟩
    else bPrev j

/-- Three-stage level-by-level rooted fast matrix-vector product algorithm on `(G, hG, r)`. -/
noncomputable def TSSGenerator.fastMulVec (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) : (Σ i : V, m i) → R :=
  fun p ↦ S.downsweepVec hG r x (treeDepth G r) p.1 p.2
theorem TSSGenerator.fastMulVec_def (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) :
    S.fastMulVec hG r x = fun p ↦ S.downsweepVec hG r x (treeDepth G r) p.1 p.2 := rfl
@[simp, grind =] theorem TSSGenerator.fastMulVec_apply (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) (i : V) (row : m i) :
    S.fastMulVec hG r x ⟨i, row⟩ = S.downsweepVec hG r x (treeDepth G r) i row := rfl

private lemma downsweepState_invariant (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) :
    ∀ t ≤ treeDepth G r, ∀ d : G.Dart, hG.IsChild r d.fst d.snd → G.vertexLength r d.snd ≤ t →
      S.downsweepState hG r x t d = S.stateVec hG x d
  | 0, _, d, hchild, hle => by have hv := hchild.vertexLength_eq; omega
  | t + 1, ht, d, hchild, hle => by
    classical
    have hup_eq : ∀ w : (hG.childrenFinset r d.fst).erase d.snd,
        S.upsweepState hG r x (treeDepth G r)
          ⟨(w.1, d.fst), (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2).adj.symm⟩ =
        S.stateVec hG x
          ⟨(w.1, d.fst), (hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2).adj.symm⟩ :=
      fun w ↦ by
        have hw := hG.mem_childrenFinset_iff.mp (Finset.mem_erase.mp w.2).2
        have hv : G.vertexLength r w.1 = G.vertexLength r d.fst + 1 := hw.vertexLength_eq
        exact upsweepState_invariant S hG r x (treeDepth G r) le_rfl
          ⟨(w.1, d.fst), hw.adj.symm⟩ hw (by rw [Nat.sub_self, hv]; exact Nat.succ_pos _)
    dsimp only [TSSGenerator.downsweepState]; split_ifs with hg hi
    · rcases d with ⟨⟨i, j⟩, hadj⟩; dsimp only at hi hchild hg hup_eq; subst i
      rw [S.stateVec_downward_root hchild x]
      exact congrArg (· + S.spinnerP hchild *ᵥ fun c ↦ x ⟨r, c⟩)
        (Finset.sum_congr rfl fun w _ ↦ by rw [hup_eq w])
    · rcases d with ⟨⟨i, j⟩, hadj⟩; dsimp only at hi hchild hg hup_eq
      let hk := hG.isChild_treeParent hi
      have hlen_i : G.vertexLength r i ≤ t := by
        have hv := hchild.vertexLength_eq; have hg1 := hg.1; omega
      rw [downsweepState_invariant S hG r x t (by omega) ⟨(hG.treeParent r i, i), hk.adj⟩
        hk hlen_i, S.stateVec_downward_of_isChild hk hchild x]
      exact congrArg (· + S.spinnerP hchild *ᵥ fun c ↦ x ⟨i, c⟩)
        (congrArg (S.spinnerW hchild hk *ᵥ _ + ·) (Finset.sum_congr rfl fun w _ ↦ by rw [hup_eq w]))
    · have hne : G.vertexLength r d.snd ≠ t + 1 := fun heq ↦ hg ⟨heq, hchild⟩
      exact downsweepState_invariant S hG r x t (by omega) d hchild (by omega)

private lemma downsweepVec_invariant (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) :
    ∀ t ≤ treeDepth G r, ∀ j : V,
      (G.vertexLength r j ≤ t → S.downsweepVec hG r x t j = S.outputVec (S.stateVec hG x) x j) ∧
      (t < G.vertexLength r j → S.downsweepVec hG r x t j = S.upsweepVec hG r x (treeDepth G r) j)
  | 0, _, j => by
    refine ⟨fun hle ↦ ?_, fun _ ↦ rfl⟩
    have hjr : j = r := hG.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle); subst j
    change S.upsweepVec hG r x (treeDepth G r) r = _
    rw [(upsweepVec_invariant S hG r x (treeDepth G r) le_rfl r).1 (by simp),
      S.outputVec_stateVec_root r x]
  | t + 1, ht, j => by
    obtain ⟨ih_le, ih_gt⟩ := downsweepVec_invariant S hG r x t (by omega) j
    dsimp only [TSSGenerator.downsweepVec]; refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
    · split_ifs with heq
      · have hj : j ≠ r := fun hr ↦ by rw [hr, G.vertexLength_self] at heq; omega
        let hp := hG.isChild_treeParent hj
        rw [ih_gt (by omega), (upsweepVec_invariant S hG r x (treeDepth G r) le_rfl j).1 (by simp),
          downsweepState_invariant S hG r x (t + 1) ht ⟨(hG.treeParent r j, j), hp.adj⟩ hp
            (by omega), S.outputVec_stateVec_of_isChild hp x]; abel
      · exact ih_le (by omega)
    · split_ifs with heq
      · omega
      · exact ih_gt (by omega)

/-- Exact correctness of the three-stage rooted TSS matrix-vector product algorithm over any
semiring `R`: `S.fastMulVec hG r x = S.toMatrix hG *ᵥ x`. -/
theorem TSSGenerator.fastMulVec_eq_mulVec (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (r : V) (x : (Σ j : V, n j) → R) : S.fastMulVec hG r x = S.toMatrix hG *ᵥ x := by
  ext ⟨j, row⟩
  rw [S.fastMulVec_apply,
    (downsweepVec_invariant S hG r x (treeDepth G r) le_rfl j).1 (vertexLength_le_treeDepth G r j),
    S.outputVec_stateVec_eq_mulVec hG x j row]

end DownwardAndFastMulVec

end RootedFastMatVec

end Papers.arxiv_2402_13381
