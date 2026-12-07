module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faical Yacine Issaka, Murad Özkoç,
   "Topologies derived from the old one via ideals", arXiv:2407.17612,
   https://arxiv.org/abs/2407.17612. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17612.QuotientAnnihilator
public import Papers.arxiv_2407_17612.MaximalMinimal
public import PaperLib.Topology.Sets.IdealTopology.LocalFunction

/-!
# Sharp Operator and Sharp Topology

This module formalizes the sharp operator $A^\sharp$, the sharp closure $\mathrm{cl}^\sharp$, the
sharp topology $\tau^\sharp(\mathcal{I})$, the dual sharp operator $\Psi^\sharp$, and the
open-set decomposition theorem from Issaka and Özkoç (`arXiv:2407.17612`, Section 6), together with
two counterexamples witnessing repaired hypotheses on annihilator-ideal invariance and the
$\Psi$-operator.

## Main declarations

- `Papers.arxiv_2407_17612.sharpFunction`, `sharpFunction_def`, `mem_sharpFunction_iff`: the
  sharp operator $A^\sharp(\mathcal{I}, \tau)$ consisting of points $x \in X$ every open
  neighborhood $U$ of which contains a nonempty ideal member $K \in \mathcal{I} \setminus
  \{\emptyset\}$ contained in $U \cap A$.
- `Papers.arxiv_2407_17612.sharpFunction_eq_localFunction_annihilator`: identification
  $A^\sharp(\mathcal{I}, \tau) = A^*(\mathrm{Ann}(\mathcal{I}), \tau)$.
- `Papers.arxiv_2407_17612.sharpFunction_mono`, `isClosed_sharpFunction`,
  `closure_sharpFunction_eq`, `sharpFunction_subset_closure`, `sharpFunction_inter_subset`,
  `sharpFunction_union`, `sharpFunction_sdiff_subset`,
  `sharpFunction_eq_empty_of_mem_annihilator`, `sharpFunction_union_of_mem_annihilator`,
  `sharpFunction_sdiff_of_mem_annihilator`, `sharpFunction_eq_closure_of_isFaithful`,
  `sharpFunction_empty`, `sharpFunction_mono_ideal`, `sharpFunction_sharpFunction_subset`:
  fundamental calculus of `sharpFunction`, including monotonicity in the ideal and annihilator
  invariance.
- `Papers.arxiv_2407_17612.sharpFunction_union_localFunction`,
  `sharpFunction_eq_closure_of_mem`, `localFunction_eq_closure_of_mem_annihilator`,
  `localFunction_eq_closure_of_sharpFunction_eq_empty`,
  `sharpFunction_eq_closure_of_localFunction_eq_empty`: the closure partition $A^\sharp \cup A^*
  = \overline{A}$ and its corollaries.
- `Papers.arxiv_2407_17612.sharpClosure`, `sharpClosure_def`, `mem_sharpClosure_iff`,
  `sharpClosure_eq_localClosure_annihilator`, `sharpClosure_empty`, `sharpClosure_univ`,
  `subset_sharpClosure`, `sharpClosure_mono`, `sharpClosure_union`, `sharpClosure_idem`,
  `isKuratowskiClosureOp_sharpClosure`: the Kuratowski closure operator $\mathrm{cl}^\sharp(A) =
  A \cup A^\sharp$.
- `Papers.arxiv_2407_17612.sharpTopology`, `sharpTopology_def`, `isOpen_sharpTopology_iff`,
  `isClosed_sharpTopology_iff`, `closure_sharpTopology_eq`,
  `sharpTopology_eq_idealTopology_annihilator`, `sharpTopology_le`, `IsOpen.isOpen_sharpTopology`,
  `example_star_sharp_independent`: the sharp topology $\tau^\sharp(\mathcal{I})$ refining
  $\tau$, its equality with $\tau^*(\mathrm{Ann}(\mathcal{I}))$, and the three-point witness
  showing independence of $\tau^*(\mathcal{I})$ and $\tau^\sharp(\mathcal{I})$.
- `Papers.arxiv_2407_17612.psiSharp`, `psiSharp_def`, `mem_psiSharp_iff`,
  `psiOp_annihilator_eq_psiSharp`, `isOpen_sharpTopology_iff_subset_psiSharp`,
  `psiSharp_inter_psiOp`, `psiSharp_eq_interior_of_compl_mem`,
  `psiOp_eq_interior_of_compl_mem_annihilator`, `isOpen_iff_idealTopology_and_sharpTopology`,
  `topology_eq_idealTopology_sup_sharpTopology`: the dual operator
  $\Psi^\sharp(A) = (A^c)^\sharp{}^c$, the interior identity $\Psi^\sharp(A) \cap \Psi(A) =
  \mathrm{int}(A)$, and the decomposition $\tau = \tau^*(\mathcal{I}) \cap
  \tau^\sharp(\mathcal{I})$.
- `Papers.arxiv_2407_17612.sharpFunction_eq_empty_or_compl_of_isMinimal`,
  `isClosed_or_isOpen_sharpTopology_of_isMinimal`,
  `sharpFunction_eq_closure_or_psiSharp_eq_interior_of_isMaximal`,
  `localFunction_eq_closure_or_psiOp_eq_interior_of_isMinimal`: consequences for minimal and
  maximal ideals.
- `Papers.arxiv_2407_17612.exists_mem_annihilator_sharpFunction_sdiff_ne`,
  `exists_mem_annihilator_psiOp_ne_interior`: Euclidean counterexamples on $\mathbb{R}$ showing
  necessity of the repaired hypotheses.

## Source correspondence

- Sharp operator: `sharpFunction`, `sharpFunction_eq_localFunction_annihilator`,
  `sharpFunction_mono`, `isClosed_sharpFunction`, `sharpFunction_subset_closure`,
  `sharpFunction_inter_subset`, `sharpFunction_union`, `sharpFunction_sdiff_subset`,
  `sharpFunction_eq_empty_of_mem_annihilator`, `sharpFunction_union_of_mem_annihilator`,
  `sharpFunction_sdiff_of_mem_annihilator`, `sharpFunction_eq_closure_of_isFaithful`,
  `sharpFunction_union_localFunction`, `sharpFunction_eq_closure_of_mem`,
  `localFunction_eq_closure_of_mem_annihilator`,
  `localFunction_eq_closure_of_sharpFunction_eq_empty`, and
  `sharpFunction_eq_closure_of_localFunction_eq_empty`.
- Sharp closure and sharp topology: `sharpClosure`, `sharpClosure_empty`, `sharpClosure_univ`,
  `subset_sharpClosure`, `sharpClosure_mono`, `sharpClosure_union`, `sharpClosure_idem`,
  `isKuratowskiClosureOp_sharpClosure`, `sharpTopology`, `sharpTopology_le`,
  `IsOpen.isOpen_sharpTopology`, and `example_star_sharp_independent`.
- Dual sharp operator, open-set decomposition, and minimal/maximal consequences: `psiSharp`,
  `psiOp_annihilator_eq_psiSharp`, `isOpen_sharpTopology_iff_subset_psiSharp`,
  `psiSharp_inter_psiOp`, `psiSharp_eq_interior_of_compl_mem`,
  `psiOp_eq_interior_of_compl_mem_annihilator`, `isOpen_iff_idealTopology_and_sharpTopology`,
  `topology_eq_idealTopology_sup_sharpTopology`, `sharpFunction_eq_empty_or_compl_of_isMinimal`,
  `isClosed_or_isOpen_sharpTopology_of_isMinimal`,
  `sharpFunction_eq_closure_or_psiSharp_eq_interior_of_isMaximal`, and
  `localFunction_eq_closure_or_psiOp_eq_interior_of_isMinimal`.

## Formalization Notes

Two statements in Section 6 require sharpened formulations, proved alongside Euclidean
counterexamples in this module:

1. Under $A \in \mathrm{Ann}(\mathcal{I})$, the invariance law holds for $(B \setminus A)^\sharp =
   B^\sharp$ (`sharpFunction_sdiff_of_mem_annihilator`) rather than $(A \setminus B)^\sharp =
   B^\sharp$; on $\mathbb{R}$ with $\mathcal{I} = \mathcal{I}(\{0\})$, $A = \{1\} \in
   \mathrm{Ann}(\mathcal{I})$, and $B = \{0\}$, one has $(A \setminus B)^\sharp = \emptyset \neq
   \{0\} = B^\sharp$ (`exists_mem_annihilator_sharpFunction_sdiff_ne`).
2. The interior identity $\Psi(A) = \mathrm{int}(A)$ holds under $X \setminus A \in
   \mathrm{Ann}(\mathcal{I})$ (`psiOp_eq_interior_of_compl_mem_annihilator`) rather than $A \in
   \mathrm{Ann}(\mathcal{I})$; on $\mathbb{R}$ with $\mathcal{I} = \mathcal{I}(\{0\})$ and $A =
   \{0\}^c \in \mathrm{Ann}(\mathcal{I})$, one has $\Psi(A) = \mathbb{R} \neq \{0\}^c =
   \mathrm{int}(A)$ (`exists_mem_annihilator_psiOp_ne_interior`).
-/

public section

namespace Papers.arxiv_2407_17612

open Set PaperLib

section SharpOperator

/-- The **sharp operator** $A^\sharp(\mathcal{I}, \tau)$ of a subset $A \subseteq X$ with
respect to an ideal $\mathcal{I}$ on a topological space $X$: the set of points $x \in X$ every
open neighborhood $U$ of which contains a nonempty member $K \in \mathcal{I}$ with
$K \cap (U \cap A)^c = \emptyset$ (equivalently, $K \subseteq U \cap A$). -/
def sharpFunction {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) (A : Set X) :
    Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → ∃ K ∈ I, K ≠ ∅ ∧ K ∩ (U ∩ A)ᶜ = ∅}

/-- Definitional equality unfolding `sharpFunction`. -/
lemma sharpFunction_def {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A : Set X) :
    sharpFunction I A =
      {x : X | ∀ U : Set X, IsOpen U → x ∈ U → ∃ K ∈ I, K ≠ ∅ ∧ K ∩ (U ∩ A)ᶜ = ∅} := by
  rfl

/-- Membership characterization for `sharpFunction`. -/
@[simp, grind =]
lemma mem_sharpFunction_iff {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set X)}
    {A : Set X} {x : X} :
    x ∈ sharpFunction I A ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ K ∈ I, K ≠ ∅ ∧ K ∩ (U ∩ A)ᶜ = ∅ := by
  rfl

/-- The sharp operator with respect to an ideal $\mathcal{I}$ coincides with the local function
with respect to the annihilator ideal $\mathrm{Ann}(\mathcal{I})$. -/
theorem sharpFunction_eq_localFunction_annihilator {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) (A : Set X) :
    sharpFunction I A = TopologicalSpace.localFunction (annihilator (I : Set (Set X))) A := by
  ext x
  rw [mem_sharpFunction_iff, TopologicalSpace.mem_localFunction_iff]
  constructor
  · intro hx U hU hxU hAann
    obtain ⟨K, hKI, hKne, hKsub⟩ := hx U hU hxU
    rw [mem_annihilator_iff] at hAann
    rw [← Set.sdiff_eq, Set.sdiff_eq_empty] at hKsub
    have hinter : (A ∩ U) ∩ K = K := by
      rw [Set.inter_comm A U]
      exact Set.inter_eq_self_of_subset_right hKsub
    exact hKne (hinter ▸ hAann K hKI)
  · intro hx U hU hxU
    have hnot : A ∩ U ∉ annihilator (I : Set (Set X)) := hx U hU hxU
    rw [mem_annihilator_iff] at hnot
    push Not at hnot
    obtain ⟨B, hBI, hBne⟩ := hnot
    refine ⟨(U ∩ A) ∩ B, I.lower Set.inter_subset_right hBI, ?_, ?_⟩
    · rw [Set.inter_comm U A]
      exact hBne.ne_empty
    · rw [← Set.sdiff_eq, Set.sdiff_eq_empty]
      exact Set.inter_subset_left

/-- Monotonicity of `sharpFunction` in the subset argument. -/
theorem sharpFunction_mono {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    {A B : Set X} (hAB : A ⊆ B) : sharpFunction I A ⊆ sharpFunction I B := by
  simp only [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.localFunction_mono (annihilator (I : Set (Set X))) hAB

/-- The sharp function of the empty set is empty for every ideal $\mathcal{I}$. -/
@[simp]
theorem sharpFunction_empty {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) :
    sharpFunction I (∅ : Set X) = ∅ := by
  rw [sharpFunction_eq_localFunction_annihilator, TopologicalSpace.localFunction_empty]

/-- Monotonicity of `sharpFunction` in the ideal argument: enlarging the ideal enlarges the sharp
function. -/
theorem sharpFunction_mono_ideal {X : Type*} [TopologicalSpace X]
    {I J : Order.Ideal (Set X)} (hIJ : I ≤ J) (A : Set X) :
    sharpFunction I A ⊆ sharpFunction J A := by
  intro x hx U hU hxU
  obtain ⟨K, hKI, hKne, hKeq⟩ := hx U hU hxU
  exact ⟨K, hIJ hKI, hKne, hKeq⟩

/-- For every ideal $\mathcal{I}$ and subset $A \subseteq X$, `sharpFunction I A` is closed. -/
theorem isClosed_sharpFunction {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A : Set X) : IsClosed (sharpFunction I A) := by
  rw [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.isClosed_localFunction (annihilator (I : Set (Set X))) A

/-- The closure of `sharpFunction I A` equals `sharpFunction I A`. -/
@[simp]
theorem closure_sharpFunction_eq {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A : Set X) : closure (sharpFunction I A) = sharpFunction I A :=
  (isClosed_sharpFunction I A).closure_eq

/-- For every ideal $\mathcal{I}$ and subset $A \subseteq X$, $A^\sharp \subseteq \overline{A}$.
-/
theorem sharpFunction_subset_closure {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A : Set X) : sharpFunction I A ⊆ closure A := by
  rw [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.localFunction_subset_closure (annihilator (I : Set (Set X))) A

/-- Idempotence-direction inclusion $(A^\sharp)^\sharp \subseteq A^\sharp$. -/
theorem sharpFunction_sharpFunction_subset {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) (A : Set X) :
    sharpFunction I (sharpFunction I A) ⊆ sharpFunction I A :=
  (sharpFunction_subset_closure I (sharpFunction I A)).trans_eq (closure_sharpFunction_eq I A)

/-- Intersection upper bound $(A \cap B)^\sharp \subseteq A^\sharp \cap B^\sharp$. -/
theorem sharpFunction_inter_subset {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A B : Set X) : sharpFunction I (A ∩ B) ⊆ sharpFunction I A ∩ sharpFunction I B := by
  simp only [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.localFunction_inter_subset (annihilator (I : Set (Set X))) A B

/-- Finite-union additivity of the sharp operator: $(A \cup B)^\sharp = A^\sharp \cup B^\sharp$.
-/
@[simp]
theorem sharpFunction_union {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A B : Set X) : sharpFunction I (A ∪ B) = sharpFunction I A ∪ sharpFunction I B := by
  simp only [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.localFunction_union (annihilator (I : Set (Set X))) A B

/-- Difference lower bound $A^\sharp \setminus B^\sharp \subseteq (A \setminus B)^\sharp$. -/
theorem sharpFunction_sdiff_subset {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A B : Set X) : sharpFunction I A \ sharpFunction I B ⊆ sharpFunction I (A \ B) := by
  simp only [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.localFunction_sdiff_subset (annihilator (I : Set (Set X))) A B

/-- Every member $A \in \mathrm{Ann}(\mathcal{I})$ satisfies $A^\sharp = \emptyset$. -/
theorem sharpFunction_eq_empty_of_mem_annihilator {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} (hA : A ∈ annihilator (I : Set (Set X))) :
    sharpFunction I A = ∅ := by
  rw [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.localFunction_mem_eq_empty hA

/-- Adding an annihilator member leaves the sharp function unchanged:
$(A \cup B)^\sharp = B^\sharp$ whenever $A \in \mathrm{Ann}(\mathcal{I})$. -/
theorem sharpFunction_union_of_mem_annihilator {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A B : Set X} (hA : A ∈ annihilator (I : Set (Set X))) :
    sharpFunction I (A ∪ B) = sharpFunction I B := by
  rw [sharpFunction_union, sharpFunction_eq_empty_of_mem_annihilator hA, Set.empty_union]

/-- Subtracting an annihilator member leaves the sharp function unchanged:
$(B \setminus A)^\sharp = B^\sharp$ whenever $A \in \mathrm{Ann}(\mathcal{I})$. -/
theorem sharpFunction_sdiff_of_mem_annihilator {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A B : Set X} (hA : A ∈ annihilator (I : Set (Set X))) :
    sharpFunction I (B \ A) = sharpFunction I B := by
  simp only [sharpFunction_eq_localFunction_annihilator]
  exact TopologicalSpace.localFunction_sdiff_of_mem B hA

/-- In general, $A \in \mathrm{Ann}(\mathcal{I})$ does not imply $(A \setminus B)^\sharp =
B^\sharp$: on Euclidean $\mathbb{R}$ with $\mathcal{I} = \mathcal{I}(\{0\})$, $A = \{1\}$, and
$B = \{0\}$, one has $(A \setminus B)^\sharp = \emptyset \neq \{0\} = B^\sharp$. -/
theorem exists_mem_annihilator_sharpFunction_sdiff_ne :
    ∃ (X : Type) (_ : TopologicalSpace X) (I : Order.Ideal (Set X)) (A B : Set X),
      A ∈ annihilator (I : Set (Set X)) ∧ sharpFunction I (A \ B) ≠ sharpFunction I B := by
  let I : Order.Ideal (Set ℝ) := Order.Ideal.principal ({0} : Set ℝ)
  let A : Set ℝ := {1}
  let B : Set ℝ := {0}
  have hA : A ∈ annihilator (I : Set (Set ℝ)) := by
    rw [annihilator_principal_eq_complPrincipal, mem_complPrincipal_iff]
    ext x
    simp only [A, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro rfl
    exact one_ne_zero
  have hsdiff : A \ B = A := by
    ext x
    simp only [A, B, Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    exact one_ne_zero
  have hleft : sharpFunction I (A \ B) = ∅ := by
    rw [hsdiff]
    exact sharpFunction_eq_empty_of_mem_annihilator hA
  have h0 : (0 : ℝ) ∈ sharpFunction I B := by
    rw [mem_sharpFunction_iff]
    intro U hU h0U
    refine ⟨{0}, Order.Ideal.mem_principal_self, Set.singleton_ne_empty 0, ?_⟩
    rw [← Set.sdiff_eq, Set.sdiff_eq_empty, Set.singleton_subset_iff]
    exact ⟨h0U, rfl⟩
  refine ⟨ℝ, inferInstance, I, A, B, hA, fun heq ↦ ?_⟩
  rw [hleft] at heq
  exact Set.notMem_empty (0 : ℝ) (heq ▸ h0)

/-- If $\mathcal{I}$ is faithful, then $A^\sharp = \overline{A}$ for every subset $A \subseteq X$.
-/
theorem sharpFunction_eq_closure_of_isFaithful {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} (hI : IsFaithful (I : Set (Set X))) (A : Set X) :
    sharpFunction I A = closure A := by
  rw [sharpFunction_eq_localFunction_annihilator, isFaithful_iff.mp hI,
    TopologicalSpace.localFunction_bot]

/-- Decomposition of topological closure into sharp and local functions:
$A^\sharp \cup A^* = \overline{A}$. -/
theorem sharpFunction_union_localFunction {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) (A : Set X) :
    sharpFunction I A ∪ TopologicalSpace.localFunction I A = closure A := by
  refine Set.Subset.antisymm
    (Set.union_subset (sharpFunction_subset_closure I A)
      (TopologicalSpace.localFunction_subset_closure I A)) ?_
  intro x hx
  by_contra hnot
  rw [Set.mem_union, not_or, sharpFunction_eq_localFunction_annihilator] at hnot
  obtain ⟨U, hU, hxU, hAU⟩ := TopologicalSpace.notMem_localFunction_iff.mp hnot.1
  obtain ⟨V, hV, hxV, hAV⟩ := TopologicalSpace.notMem_localFunction_iff.mp hnot.2
  have hW_ann : A ∩ (U ∩ V) ∈ annihilator (I : Set (Set X)) :=
    (annihilator (I : Set (Set X))).lower
      (Set.inter_subset_inter_right A Set.inter_subset_left) hAU
  have hW_I : A ∩ (U ∩ V) ∈ I :=
    I.lower (Set.inter_subset_inter_right A Set.inter_subset_right) hAV
  have hinter : A ∩ (U ∩ V) = ∅ := by
    have hmem : A ∩ (U ∩ V) ∈
        (I : Set (Set X)) ∩ (annihilator (I : Set (Set X)) : Set (Set X)) := ⟨hW_I, hW_ann⟩
    rwa [coe_inter_annihilator_eq_singleton, Set.mem_singleton_iff] at hmem
  obtain ⟨y, hyW, hyA⟩ := mem_closure_iff.mp hx (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩
  exact Set.eq_empty_iff_forall_notMem.mp hinter y ⟨hyA, hyW⟩

/-- If $A \in \mathcal{I}$, then $A^\sharp = \overline{A}$. -/
theorem sharpFunction_eq_closure_of_mem {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} (hA : A ∈ I) :
    sharpFunction I A = closure A := by
  rw [← sharpFunction_union_localFunction I A,
    TopologicalSpace.localFunction_mem_eq_empty hA, Set.union_empty]

/-- If $A \in \mathrm{Ann}(\mathcal{I})$, then $A^* = \overline{A}$. -/
theorem localFunction_eq_closure_of_mem_annihilator {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} (hA : A ∈ annihilator (I : Set (Set X))) :
    TopologicalSpace.localFunction I A = closure A := by
  rw [← sharpFunction_union_localFunction I A,
    sharpFunction_eq_empty_of_mem_annihilator hA, Set.empty_union]

/-- If $A^\sharp = \emptyset$, then $A^* = \overline{A}$. -/
theorem localFunction_eq_closure_of_sharpFunction_eq_empty {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} (hA : sharpFunction I A = ∅) :
    TopologicalSpace.localFunction I A = closure A := by
  rw [← sharpFunction_union_localFunction I A, hA, Set.empty_union]

/-- If $A^* = \emptyset$, then $A^\sharp = \overline{A}$. -/
theorem sharpFunction_eq_closure_of_localFunction_eq_empty {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} (hA : TopologicalSpace.localFunction I A = ∅) :
    sharpFunction I A = closure A := by
  rw [← sharpFunction_union_localFunction I A, hA, Set.union_empty]

end SharpOperator

section SharpClosureAndTopology

/-- The **sharp closure operator** $\mathrm{cl}^\sharp(A) := A \cup A^\sharp$ on an ideal
topological space. -/
def sharpClosure {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) (A : Set X) : Set X :=
  A ∪ sharpFunction I A

/-- Definitional equality unfolding `sharpClosure`. -/
lemma sharpClosure_def {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) (A : Set X) :
    sharpClosure I A = A ∪ sharpFunction I A := by
  rfl

/-- Membership characterization for `sharpClosure`. -/
@[simp, grind =]
lemma mem_sharpClosure_iff {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set X)}
    {A : Set X} {x : X} :
    x ∈ sharpClosure I A ↔ x ∈ A ∨ x ∈ sharpFunction I A := by
  rfl

/-- The sharp closure with respect to $\mathcal{I}$ coincides with the local closure with respect
to $\mathrm{Ann}(\mathcal{I})$. -/
theorem sharpClosure_eq_localClosure_annihilator {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) (A : Set X) :
    sharpClosure I A = TopologicalSpace.localClosure (annihilator (I : Set (Set X))) A := by
  rw [sharpClosure_def, TopologicalSpace.localClosure_def,
    sharpFunction_eq_localFunction_annihilator]

/-- Groundedness of `sharpClosure`: $\mathrm{cl}^\sharp(\emptyset) = \emptyset$. -/
@[simp]
theorem sharpClosure_empty {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) :
    sharpClosure I ∅ = ∅ := by
  rw [sharpClosure_def, sharpFunction_empty, Set.empty_union]

/-- The sharp closure preserves the ambient carrier: $\mathrm{cl}^\sharp(X) = X$. -/
@[simp]
theorem sharpClosure_univ {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) :
    sharpClosure I Set.univ = Set.univ := by
  exact Set.univ_subset_iff.mp Set.subset_union_left

/-- Extensivity of `sharpClosure`: $A \subseteq \mathrm{cl}^\sharp(A)$. -/
theorem subset_sharpClosure {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A : Set X) : A ⊆ sharpClosure I A := by
  exact Set.subset_union_left

/-- Monotonicity of `sharpClosure` under set inclusion. -/
theorem sharpClosure_mono {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    {A B : Set X} (hAB : A ⊆ B) : sharpClosure I A ⊆ sharpClosure I B := by
  exact Set.union_subset_union hAB (sharpFunction_mono I hAB)

/-- Binary union additivity of `sharpClosure`:
$\mathrm{cl}^\sharp(A \cup B) = \mathrm{cl}^\sharp(A) \cup \mathrm{cl}^\sharp(B)$. -/
@[simp]
theorem sharpClosure_union {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A B : Set X) : sharpClosure I (A ∪ B) = sharpClosure I A ∪ sharpClosure I B := by
  simp only [sharpClosure_def, sharpFunction_union]
  ext x
  simp only [Set.mem_union]
  tauto

/-- Idempotence of `sharpClosure`:
$\mathrm{cl}^\sharp(\mathrm{cl}^\sharp(A)) = \mathrm{cl}^\sharp(A)$. -/
@[simp]
theorem sharpClosure_idem {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A : Set X) : sharpClosure I (sharpClosure I A) = sharpClosure I A := by
  refine Set.Subset.antisymm ?_ (subset_sharpClosure I (sharpClosure I A))
  rw [sharpClosure_def, sharpClosure_def, sharpFunction_union, Set.union_subset_iff]
  refine ⟨Set.union_subset Set.subset_union_left Set.subset_union_right,
    Set.union_subset Set.subset_union_right ?_⟩
  exact (sharpFunction_sharpFunction_subset I A).trans Set.subset_union_right

/-- The sharp closure operator `sharpClosure I` is a Kuratowski closure operator on $X$. -/
theorem isKuratowskiClosureOp_sharpClosure {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) : TopologicalSpace.IsKuratowskiClosureOp (sharpClosure I) :=
  ⟨⟨sharpClosure_empty I, subset_sharpClosure I, sharpClosure_union I⟩, sharpClosure_idem I⟩

/-- The **sharp topology** $\tau^\sharp(\mathcal{I})$ on an ideal topological space $(X, \tau,
\mathcal{I})$, generated by the Kuratowski closure operator `sharpClosure I`. -/
@[instance_reducible]
def sharpTopology {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) :
    TopologicalSpace X :=
  TopologicalSpace.cechClosureTopology (sharpClosure I)
    (isKuratowskiClosureOp_sharpClosure I).isCechClosureOp

/-- Definitional equality unfolding `sharpTopology`. -/
lemma sharpTopology_def {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) :
    sharpTopology I =
      TopologicalSpace.cechClosureTopology (sharpClosure I)
        (isKuratowskiClosureOp_sharpClosure I).isCechClosureOp := by
  rfl

/-- A subset $U \subseteq X$ is open in `sharpTopology I` if and only if
$(X \setminus U)^\sharp \subseteq X \setminus U$. -/
theorem isOpen_sharpTopology_iff {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {U : Set X} :
    @IsOpen X (sharpTopology I) U ↔ sharpFunction I Uᶜ ⊆ Uᶜ := by
  rw [sharpTopology_def, TopologicalSpace.isOpen_cechClosureTopology_iff, sharpClosure_def]
  exact ⟨fun h ↦ Set.subset_union_right.trans h.subset,
    fun h ↦ Set.Subset.antisymm (Set.union_subset Set.Subset.rfl h) Set.subset_union_left⟩

/-- A subset $F \subseteq X$ is closed in `sharpTopology I` if and only if
$F^\sharp \subseteq F$. -/
theorem isClosed_sharpTopology_iff {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {F : Set X} :
    @IsClosed X (sharpTopology I) F ↔ sharpFunction I F ⊆ F := by
  rw [sharpTopology_def, TopologicalSpace.isClosed_cechClosureTopology_iff_subset,
    sharpClosure_def, Set.union_subset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.Subset.rfl, h⟩⟩

/-- Topological closure in `sharpTopology I` coincides with `sharpClosure I`. -/
theorem closure_sharpTopology_eq {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X))
    (A : Set X) : @closure X (sharpTopology I) A = sharpClosure I A := by
  exact TopologicalSpace.closure_cechClosureTopology_eq (isKuratowskiClosureOp_sharpClosure I) A

/-- The sharp topology $\tau^\sharp(\mathcal{I})$ coincides with the ideal topology
$\tau^*(\mathrm{Ann}(\mathcal{I}))$. -/
theorem sharpTopology_eq_idealTopology_annihilator {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) :
    sharpTopology I = TopologicalSpace.idealTopology (annihilator (I : Set (Set X))) := by
  rw [TopologicalSpace.ext_iff]
  intro U
  rw [isOpen_sharpTopology_iff, TopologicalSpace.isOpen_idealTopology_iff,
    sharpFunction_eq_localFunction_annihilator]

/-- The sharp topology $\tau^\sharp(\mathcal{I})$ is finer than the original topology $t$
(`sharpTopology I ≤ t`). -/
theorem sharpTopology_le {X : Type*} [t : TopologicalSpace X] (I : Order.Ideal (Set X)) :
    sharpTopology I ≤ t := by
  rw [sharpTopology_eq_idealTopology_annihilator]
  exact TopologicalSpace.idealTopology_le (annihilator (I : Set (Set X)))

/-- Every open subset in the ambient topology is open in `sharpTopology I`. -/
theorem IsOpen.isOpen_sharpTopology {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {U : Set X} (hU : IsOpen U) :
    @IsOpen X (sharpTopology I) U :=
  sharpTopology_le I U hU

/-- On `Fin 3` with $\tau = \{\emptyset, \{0, 2\}, X\}$ and $\mathcal{I} =
\mathcal{I}(\{0, 1\})$, one has $\mathrm{Ann}(\mathcal{I}) = \mathcal{I}(\{2\})$, and neither
$\tau^*(\mathcal{I})$ nor $\tau^\sharp(\mathcal{I})$ is contained in the other or equal to $\tau$.
-/
theorem example_star_sharp_independent :
    let t : TopologicalSpace (Fin 3) := TopologicalSpace.generateFrom {({0, 2} : Set (Fin 3))}
    let I : Order.Ideal (Set (Fin 3)) := Order.Ideal.principal ({0, 1} : Set (Fin 3))
    annihilator (I : Set (Set (Fin 3))) = Order.Ideal.principal ({2} : Set (Fin 3)) ∧
      (@IsOpen (Fin 3) (@TopologicalSpace.idealTopology (Fin 3) t I) {2} ∧
        ¬ @IsOpen (Fin 3) t {2}) ∧
      (@IsOpen (Fin 3) (@sharpTopology (Fin 3) t I) {0} ∧
        ¬ @IsOpen (Fin 3) t {0}) ∧
      (@IsOpen (Fin 3) (@TopologicalSpace.idealTopology (Fin 3) t I) {2} ∧
        ¬ @IsOpen (Fin 3) (@sharpTopology (Fin 3) t I) {2}) ∧
      (@IsOpen (Fin 3) (@sharpTopology (Fin 3) t I) {0} ∧
        ¬ @IsOpen (Fin 3) (@TopologicalSpace.idealTopology (Fin 3) t I) {0}) := by
  intro t I
  have hann : annihilator (I : Set (Set (Fin 3))) = Order.Ideal.principal ({2} : Set (Fin 3)) := by
    rw [annihilator_principal_eq_complPrincipal, complPrincipal_eq_principal_compl]
    have hcompl : ({0, 1} : Set (Fin 3))ᶜ = {2} := by
      ext x
      fin_cases x <;> simp
    rw [hcompl]
  have hmem_iff : ∀ U : Set (Fin 3), @IsOpen (Fin 3) t U →
      ((0 : Fin 3) ∈ U ↔ (2 : Fin 3) ∈ U) := by
    intro U hU
    change TopologicalSpace.GenerateOpen {({0, 2} : Set (Fin 3))} U at hU
    induction hU with
    | basic s hs =>
      rw [Set.mem_singleton_iff] at hs
      subst hs
      simp
    | univ => simp
    | inter s u _ _ ihs ihu =>
      simp only [Set.mem_inter_iff]
      exact and_congr ihs ihu
    | sUnion S _ ih =>
      simp only [Set.mem_sUnion]
      exact exists_congr fun s ↦ ⟨fun ⟨hs, h0⟩ ↦ ⟨hs, (ih s hs).mp h0⟩,
        fun ⟨hs, h2⟩ ↦ ⟨hs, (ih s hs).mpr h2⟩⟩
  have h1_closed : @IsClosed (Fin 3) t {1} := by
    refine ⟨?_⟩
    have hcompl : ({1} : Set (Fin 3))ᶜ = {0, 2} := by
      ext x
      fin_cases x <;> simp
    rw [hcompl]
    exact TopologicalSpace.GenerateOpen.basic _ rfl
  have h2_star : @IsOpen (Fin 3) (@TopologicalSpace.idealTopology (Fin 3) t I) {2} := by
    rw [@TopologicalSpace.isOpen_idealTopology_iff (Fin 3) t I {2}]
    have hcompl : ({2} : Set (Fin 3))ᶜ = {0, 1} := by
      ext x
      fin_cases x <;> simp
    rw [hcompl, @TopologicalSpace.localFunction_mem_eq_empty (Fin 3) t I _
      Order.Ideal.mem_principal_self]
    exact Set.empty_subset _
  have h2_not_t : ¬ @IsOpen (Fin 3) t {2} :=
    fun h ↦ absurd ((hmem_iff {2} h).mpr rfl) (by decide)
  have h0_sharp : @IsOpen (Fin 3) (@sharpTopology (Fin 3) t I) {0} := by
    rw [@isOpen_sharpTopology_iff (Fin 3) t I {0},
      @sharpFunction_eq_localFunction_annihilator (Fin 3) t I {0}ᶜ, hann,
      @TopologicalSpace.localFunction_principal (Fin 3) t {2} {0}ᶜ]
    have hdiff : ({0} : Set (Fin 3))ᶜ \ {2} = {1} := by
      ext x
      fin_cases x <;> simp
    rw [hdiff, @IsClosed.closure_eq (Fin 3) t {1} h1_closed]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    decide
  have h0_not_t : ¬ @IsOpen (Fin 3) t {0} :=
    fun h ↦ absurd ((hmem_iff {0} h).mp rfl) (by decide)
  have h2_not_sharp : ¬ @IsOpen (Fin 3) (@sharpTopology (Fin 3) t I) {2} := by
    intro h
    rw [@isOpen_sharpTopology_iff (Fin 3) t I {2},
      @sharpFunction_eq_localFunction_annihilator (Fin 3) t I {2}ᶜ, hann,
      @TopologicalSpace.localFunction_principal (Fin 3) t {2} {2}ᶜ] at h
    have hcl : (2 : Fin 3) ∈ @closure (Fin 3) t (({2} : Set (Fin 3))ᶜ \ {2}) := by
      rw [@mem_closure_iff (Fin 3) t]
      intro U hU h2U
      refine ⟨0, (hmem_iff U hU).mpr h2U, ?_⟩
      simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨by decide, by decide⟩
    exact h hcl rfl
  have h0_not_star : ¬ @IsOpen (Fin 3) (@TopologicalSpace.idealTopology (Fin 3) t I) {0} := by
    intro h
    rw [@TopologicalSpace.isOpen_idealTopology_iff (Fin 3) t I {0},
      @TopologicalSpace.localFunction_principal (Fin 3) t {0, 1} {0}ᶜ] at h
    have hcl : (0 : Fin 3) ∈ @closure (Fin 3) t (({0} : Set (Fin 3))ᶜ \ {0, 1}) := by
      rw [@mem_closure_iff (Fin 3) t]
      intro U hU h0U
      refine ⟨2, (hmem_iff U hU).mp h0U, ?_⟩
      simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      exact ⟨by decide, by decide⟩
    exact h hcl rfl
  exact ⟨hann, ⟨h2_star, h2_not_t⟩, ⟨h0_sharp, h0_not_t⟩, ⟨h2_star, h2_not_sharp⟩,
    ⟨h0_sharp, h0_not_star⟩⟩

end SharpClosureAndTopology

section PsiSharpAndDecompositions

/-- The **dual sharp operator** $\Psi^\sharp_{(\tau, \mathcal{I})}(A) := (A^c)^\sharp{}^c$
associated with an ideal $\mathcal{I}$ on a topological space $X$. -/
def psiSharp {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) (A : Set X) : Set X :=
  (sharpFunction I Aᶜ)ᶜ

/-- Definitional equality unfolding `psiSharp`. -/
lemma psiSharp_def {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) (A : Set X) :
    psiSharp I A = (sharpFunction I Aᶜ)ᶜ := by
  rfl

/-- Membership characterization for `psiSharp`. -/
@[simp, grind =]
lemma mem_psiSharp_iff {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set X)} {A : Set X}
    {x : X} : x ∈ psiSharp I A ↔ x ∉ sharpFunction I Aᶜ := by
  rfl

/-- The Natkaniec $\Psi$-operator with respect to $\mathrm{Ann}(\mathcal{I})$ coincides with
`psiSharp I`. -/
theorem psiOp_annihilator_eq_psiSharp {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) (A : Set X) :
    psiOp (annihilator (I : Set (Set X))) A = psiSharp I A := by
  rw [psiOp_def, psiSharp_def, sharpFunction_eq_localFunction_annihilator]

/-- A subset $A \subseteq X$ is open in `sharpTopology I` if and only if
$A \subseteq \Psi^\sharp(A)$. -/
theorem isOpen_sharpTopology_iff_subset_psiSharp {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} :
    @IsOpen X (sharpTopology I) A ↔ A ⊆ psiSharp I A := by
  rw [isOpen_sharpTopology_iff, psiSharp_def, Set.subset_compl_comm]

/-- Intersection decomposition of the topological interior:
$\Psi^\sharp(A) \cap \Psi(A) = \mathrm{int}(A)$. -/
theorem psiSharp_inter_psiOp {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set X)) (A : Set X) :
    psiSharp I A ∩ psiOp I A = interior A := by
  rw [psiSharp_def, psiOp_def, ← Set.compl_union, sharpFunction_union_localFunction,
    closure_compl, compl_compl]

/-- If $A^c \in \mathcal{I}$, then $\Psi^\sharp(A) = \mathrm{int}(A)$. -/
theorem psiSharp_eq_interior_of_compl_mem {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} (hA : Aᶜ ∈ I) :
    psiSharp I A = interior A := by
  rw [psiSharp_def, sharpFunction_eq_closure_of_mem hA, closure_compl, compl_compl]

/-- If $A^c \in \mathrm{Ann}(\mathcal{I})$, then $\Psi(A) = \mathrm{int}(A)$. -/
theorem psiOp_eq_interior_of_compl_mem_annihilator {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} (hA : Aᶜ ∈ annihilator (I : Set (Set X))) :
    psiOp I A = interior A := by
  rw [psiOp_def, localFunction_eq_closure_of_mem_annihilator hA, closure_compl, compl_compl]

/-- Without taking the complement, $A \in \mathrm{Ann}(\mathcal{I})$ does not imply $\Psi(A) =
\mathrm{int}(A)$: on Euclidean $\mathbb{R}$ with $\mathcal{I} = \mathcal{I}(\{0\})$ and
$A = \{0\}^c \in \mathrm{Ann}(\mathcal{I})$, one has $\Psi(A) = \mathbb{R} \neq \{0\}^c =
\mathrm{int}(A)$. -/
theorem exists_mem_annihilator_psiOp_ne_interior :
    ∃ (X : Type) (_ : TopologicalSpace X) (I : Order.Ideal (Set X)) (A : Set X),
      A ∈ annihilator (I : Set (Set X)) ∧ psiOp I A ≠ interior A := by
  let I : Order.Ideal (Set ℝ) := Order.Ideal.principal ({0} : Set ℝ)
  let A : Set ℝ := ({0} : Set ℝ)ᶜ
  have hA : A ∈ annihilator (I : Set (Set ℝ)) := by
    rw [annihilator_principal_eq_complPrincipal, mem_complPrincipal_iff]
    exact Set.compl_inter_self {0}
  have hpsi : psiOp I A = Set.univ := by
    rw [psiOp_def, show Aᶜ = ({0} : Set ℝ) from compl_compl {0},
      TopologicalSpace.localFunction_mem_eq_empty Order.Ideal.mem_principal_self, Set.compl_empty]
  have hint : interior A = A := (isClosed_singleton.isOpen_compl).interior_eq
  refine ⟨ℝ, inferInstance, I, A, hA, fun heq ↦ ?_⟩
  rw [hpsi, hint] at heq
  have h0 : (0 : ℝ) ∈ A := heq ▸ Set.mem_univ (0 : ℝ)
  exact h0 rfl

/-- Decomposition of openness: a subset $A \subseteq X$ is open in the original topology if and only
if it is both $\tau^*(\mathcal{I})$-open and $\tau^\sharp(\mathcal{I})$-open. -/
theorem isOpen_iff_idealTopology_and_sharpTopology {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} :
    IsOpen A ↔
      @IsOpen X (TopologicalSpace.idealTopology I) A ∧ @IsOpen X (sharpTopology I) A := by
  constructor
  · intro hA
    exact ⟨TopologicalSpace.IsOpen.isOpen_idealTopology hA, IsOpen.isOpen_sharpTopology hA⟩
  · rintro ⟨hstar, hsharp⟩
    rw [TopologicalSpace.isOpen_idealTopology_iff] at hstar
    rw [isOpen_sharpTopology_iff] at hsharp
    rw [← isClosed_compl_iff, ← closure_eq_iff_isClosed, ← sharpFunction_union_localFunction I Aᶜ]
    exact Set.Subset.antisymm (Set.union_subset hsharp hstar)
      (by rw [sharpFunction_union_localFunction]; exact subset_closure)

/-- The original topology $t$ equals the intersection of open-set families $\tau^*(\mathcal{I})
\cap \tau^\sharp(\mathcal{I})$, i.e., the lattice join `idealTopology I ⊔ sharpTopology I`. -/
theorem topology_eq_idealTopology_sup_sharpTopology {X : Type*} [t : TopologicalSpace X]
    (I : Order.Ideal (Set X)) :
    t = TopologicalSpace.idealTopology I ⊔ sharpTopology I := by
  calc
    t = TopologicalSpace.idealTopology (⊥ : Order.Ideal (Set X)) :=
      TopologicalSpace.idealTopology_bot.symm
    _ = TopologicalSpace.idealTopology (I ⊓ annihilator (I : Set (Set X))) := by
      rw [inf_annihilator_eq_bot]
    _ = TopologicalSpace.idealTopology I ⊔
        TopologicalSpace.idealTopology (annihilator (I : Set (Set X))) :=
      idealTopology_inf I (annihilator (I : Set (Set X)))
    _ = TopologicalSpace.idealTopology I ⊔ sharpTopology I := by
      rw [sharpTopology_eq_idealTopology_annihilator]

/-- If $\mathcal{I}$ is a minimal ideal on $X$, then for every subset $A \subseteq X$, either
$A^\sharp = \emptyset$ or $(A^c)^\sharp = \emptyset$. -/
theorem sharpFunction_eq_empty_or_compl_of_isMinimal {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} (hI : IsMinimal I) (A : Set X) :
    sharpFunction I A = ∅ ∨ sharpFunction I Aᶜ = ∅ := by
  have hmax : (annihilator (I : Set (Set X))).IsMaximal := hI.isMaximal_annihilator
  simpa only [← sharpFunction_eq_localFunction_annihilator] using
    localFunction_eq_empty_or_compl_of_isMaximal (I := annihilator (I : Set (Set X))) A

/-- If $\mathcal{I}$ is a minimal ideal on $X$, then every subset $A \subseteq X$ is either
closed or open in $\tau^\sharp(\mathcal{I})$. -/
theorem isClosed_or_isOpen_sharpTopology_of_isMinimal {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} (hI : IsMinimal I) (A : Set X) :
    @IsClosed X (sharpTopology I) A ∨ @IsOpen X (sharpTopology I) A := by
  rcases sharpFunction_eq_empty_or_compl_of_isMinimal hI A with hA | hAc
  · left
    rw [isClosed_sharpTopology_iff, hA]
    exact Set.empty_subset A
  · right
    rw [isOpen_sharpTopology_iff, hAc]
    exact Set.empty_subset Aᶜ

/-- If $\mathcal{I}$ is a maximal ideal on $X$, then for every subset $A \subseteq X$, either
$A^\sharp = \overline{A}$ or $\Psi^\sharp(A) = \mathrm{int}(A)$. -/
theorem sharpFunction_eq_closure_or_psiSharp_eq_interior_of_isMaximal {X : Type*}
    [TopologicalSpace X] {I : Order.Ideal (Set X)} [I.IsMaximal] (A : Set X) :
    sharpFunction I A = closure A ∨ psiSharp I A = interior A := by
  rcases (Order.Ideal.IsMaximal.isPrime (I := I)).mem_or_compl_mem (x := A) with hA | hAc
  · exact Or.inl (sharpFunction_eq_closure_of_mem hA)
  · exact Or.inr (psiSharp_eq_interior_of_compl_mem hAc)

/-- If $\mathcal{I}$ is a minimal ideal on $X$, then for every subset $A \subseteq X$, either
$A^* = \overline{A}$ or $\Psi(A) = \mathrm{int}(A)$. -/
theorem localFunction_eq_closure_or_psiOp_eq_interior_of_isMinimal {X : Type*}
    [TopologicalSpace X] {I : Order.Ideal (Set X)} (hI : IsMinimal I) (A : Set X) :
    TopologicalSpace.localFunction I A = closure A ∨ psiOp I A = interior A := by
  rcases sharpFunction_eq_empty_or_compl_of_isMinimal hI A with hA | hAc
  · exact Or.inl (localFunction_eq_closure_of_sharpFunction_eq_empty hA)
  · right
    have hloc : TopologicalSpace.localFunction I Aᶜ = closure Aᶜ := by
      rw [← sharpFunction_union_localFunction I Aᶜ, hAc, Set.empty_union]
    rw [psiOp_def, hloc, closure_compl, compl_compl]

end PsiSharpAndDecompositions

end Papers.arxiv_2407_17612
