module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Murad Özkoç and Büşra Köstel,
"On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces", arXiv:2402.08572 (v1),
https://arxiv.org/abs/2402.08572v1. Original paper copyright (c) 2024 Murad Özkoç, Büşra Köstel,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_08572.RegularDiamond

/-!
# The Regular Primal Closure Operator $\mathrm{cl}^{\diamond}_R$ and Topology $\tau^{\diamond}_R$

This module formalizes Section 4 (the Kuratowski closure operator $\mathrm{cl}^{\diamond}_R$ and
the induced topology $\tau^{\diamond}_R$) of Murad Özkoç and Büşra Köstel,
*"On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces"*, `arXiv:2402.08572v1`, together
with a continuum Hausdorff separation witness on Smirnov's $K$-topology:

1. **Regular primal closure operator (`Papers.arxiv_2402_08572.primalRegularClosure`)**: defines
   $\mathrm{cl}^{\diamond}_R(A) = A \cup A^{\diamond}_R$, bridges it to `Primal.closure` and
   `TopologicalSpace.localClosure` on `TopologicalSpace.deltaTopology`, proves
   $\mathrm{cl}^{\diamond}_R(A) = \mathrm{cl}^{\diamond}(A)$ on semiregular, regular, and compact
   Hausdorff spaces, and verifies groundedness, preservation of `Set.univ`, extensivity
   $A \subseteq \mathrm{cl}^{\diamond}(A) \subseteq \mathrm{cl}^{\diamond}_R(A)$, monotonicity,
   binary union additivity, idempotence, and Kuratowski's closure axioms.
2. **Regular primal topology (`Papers.arxiv_2402_08572.primalRegularTopology`)**: constructs
   $\tau^{\diamond}_R$ via `TopologicalSpace.cechClosureTopology`, characterizes open sets, closed
   sets, and closure, identifies $\tau^{\diamond}_R(X, \tau, \mathcal{P})$ with
   `Primal.topology` ($\tau^{\diamond}(X, \tau_\delta, \mathcal{P})$) and
   `TopologicalSpace.idealTopology` ($\tau^*(X, \tau_\delta, \mathcal{I}(\mathcal{P}))$) on
   `deltaTopology`, and proves $\tau^{\diamond}_R = \tau^{\diamond}$ on semiregular, regular, and
   compact Hausdorff spaces.
3. **Refinement diagram, neighborhood characterization, basis, and primal antitonicity**: proves
   $\tau_\delta \subseteq \tau^{\diamond}_R \subseteq \tau^{\diamond}$ and the four-arrow openness
   diagram relating $\tau_\delta$, $\tau^{\diamond}_R$, $\tau$, and $\tau^{\diamond}$, establishes
   the regular-open neighborhood criterion for $\tau^{\diamond}_R$-openness and openness of every
   $A \notin \mathcal{P}$, evaluates $\tau^{\diamond}_R$ at $\emptyset$ and $\mathcal{P}(X)
   \setminus \{X\}$, proves that $\{T \cap P' \mid T \in \tau_\delta,\, P' \notin \mathcal{P}\}$ is
   a topological basis for $\tau^{\diamond}_R$, and establishes monotonicity in the topological
   lattice order (`primalRegularTopology_mono`) and antitonicity of open-set families
   (`isOpen_primalRegularTopology_antitone`) in $\mathcal{P}$.
4. **Finite counterexamples and continuum Smirnov $K$-topology witness**: formalizes all four finite
   counterexamples on `Fin 3` refuting converse implications in Section 4, and proves on the
   uncountable functionally Hausdorff space $(\mathbb{R}, \tau_K)$ (`realKTopology`) that all four
   topologies $\tau_\delta$, $\tau^{\diamond}_R$, $\tau_K$, and $\tau^{\diamond}$ are strictly
   separated with $\tau^{\diamond}_R$ and $\tau_K$ mutually incomparable.

## Main declarations

- `Papers.arxiv_2402_08572.primalRegularClosure`,
  `Papers.arxiv_2402_08572.primalRegularClosure_eq_closure_deltaTopology`,
  `Papers.arxiv_2402_08572.primalRegularClosure_eq_localClosure_deltaTopology`,
  `Papers.arxiv_2402_08572.primalRegularClosure_eq_closure_of_isSemiregularSpace`,
  `Papers.arxiv_2402_08572.primalRegularClosure_eq_closure_of_regularSpace`,
  `Papers.arxiv_2402_08572.primalRegularClosure_eq_closure_of_compactSpace_t2Space`,
  `Papers.arxiv_2402_08572.isKuratowskiClosureOp_primalRegularClosure`.
- `Papers.arxiv_2402_08572.primalRegularTopology`,
  `Papers.arxiv_2402_08572.isOpen_primalRegularTopology_iff_compl_eq`,
  `Papers.arxiv_2402_08572.isOpen_primalRegularTopology_iff_subset`,
  `Papers.arxiv_2402_08572.isClosed_primalRegularTopology_iff`,
  `Papers.arxiv_2402_08572.closure_primalRegularTopology_eq`,
  `Papers.arxiv_2402_08572.primalRegularTopology_eq_topology_deltaTopology`,
  `Papers.arxiv_2402_08572.primalRegularTopology_eq_idealTopology_deltaTopology`,
  `Papers.arxiv_2402_08572.primalRegularTopology_eq_topology_of_isSemiregularSpace`,
  `Papers.arxiv_2402_08572.primalRegularTopology_eq_topology_of_regularSpace`,
  `Papers.arxiv_2402_08572.primalRegularTopology_eq_topology_of_compactSpace_t2Space`.
- `Papers.arxiv_2402_08572.primalRegularTopology_le_deltaTopology`,
  `Papers.arxiv_2402_08572.isOpen_primalRegularTopology_of_isDeltaOpen`,
  `Papers.arxiv_2402_08572.topology_le_primalRegularTopology`,
  `Papers.arxiv_2402_08572.isOpen_topology_of_isOpen_primalRegularTopology`,
  `Papers.arxiv_2402_08572.isOpen_primalTopology_diagram`,
  `Papers.arxiv_2402_08572.isOpen_primalRegularTopology_iff`,
  `Papers.arxiv_2402_08572.isOpen_primalRegularTopology_of_notMem`,
  `Papers.arxiv_2402_08572.primalRegularTopology_eq_bot_of_coe_eq_empty`,
  `Papers.arxiv_2402_08572.primalRegularTopology_eq_deltaTopology_of_coe_eq_compl_singleton_univ`,
  `Papers.arxiv_2402_08572.isTopologicalBasis_primalRegularTopology`,
  `Papers.arxiv_2402_08572.primalRegularTopology_mono`,
  `Papers.arxiv_2402_08572.isOpen_primalRegularTopology_antitone`.
- `Papers.arxiv_2402_08572.example41Topology`, `Papers.arxiv_2402_08572.example41Primal`,
  `Papers.arxiv_2402_08572.example42Topology`, `Papers.arxiv_2402_08572.example44Primal`,
  `Papers.arxiv_2402_08572.realKShiftedSeq`, `Papers.arxiv_2402_08572.realKSeparationPrimal`,
  `Papers.arxiv_2402_08572.realKTopology_primalRegularTopology_strict_separation`.

## Source correspondence

- **Section 4 (The $\mathrm{cl}^{\diamond}_R$ operator and $\tau^{\diamond}_R$ topology)**
  (`arXiv:2402.08572v1`):
  - Ambient primal operators (`Primal.localFun`, `Primal.closure`, `Primal.topology`) from
    `PaperLib.Topology.Proximity.Primal`.
  - Definition 4.1: `primalRegularClosure`, `primalRegularClosure_def`,
    `mem_primalRegularClosure_iff`, `primalRegularClosure_eq_closure_deltaTopology`,
    `primalRegularClosure_eq_localClosure_deltaTopology`.
  - Corollaries 4.0.1 (unlabelled) and 4.0.2:
    `primalRegularClosure_eq_closure_of_isSemiregularSpace`,
    `primalRegularClosure_eq_closure_of_regularSpace`,
    `primalRegularClosure_eq_closure_of_compactSpace_t2Space`.
  - Theorem 4.1(a)–(f): `primalRegularClosure_empty`, `primalRegularClosure_univ`,
    `subset_primalRegularClosure`, `closure_subset_primalRegularClosure`,
    `subset_closure_and_closure_subset_primalRegularClosure`,
    `primalRegularClosure_mono`, `primalRegularClosure_union`, `primalRegularClosure_idem`.
  - Corollary 4.1.1 (unlabelled): `isKuratowskiClosureOp_primalRegularClosure`.
  - Definition 4.2 (unlabelled): `primalRegularTopology`, `primalRegularTopology_def`,
    `isOpen_primalRegularTopology_iff_compl_eq`, `isOpen_primalRegularTopology_iff_subset`,
    `isClosed_primalRegularTopology_iff`, `closure_primalRegularTopology_eq`,
    `primalRegularTopology_eq_topology_deltaTopology`,
    `primalRegularTopology_eq_idealTopology_deltaTopology`.
  - Corollaries 4.1.2 and 4.1.3 (unlabelled; unused $A \subseteq X$ omitted from topology
    equality): `primalRegularTopology_eq_topology_of_isSemiregularSpace`,
    `primalRegularTopology_eq_topology_of_regularSpace`,
    `primalRegularTopology_eq_topology_of_compactSpace_t2Space`.
  - Theorem 4.2(a)–(b) and Corollary 4.2.1 (unlabelled):
    `primalRegularTopology_le_deltaTopology`, `isOpen_primalRegularTopology_of_isDeltaOpen`,
    `topology_le_primalRegularTopology`, `isOpen_topology_of_isOpen_primalRegularTopology`,
    `isOpen_primalTopology_diagram`.
  - Remark 4.1 and Example 4.1 (unlabelled): `example41Topology`, `example41Primal`,
    `coe_example41Primal`, `isDeltaOpen_example41Topology_iff`,
    `deltaTopology_example41Topology_eq_top`, `isOpen_primalRegularTopology_example41_iff`,
    `topology_example41_eq_bot`, `isOpen_primalRegularTopology_and_not_isDeltaOpen_example41`,
    `isOpen_topology_and_not_isOpen_primalRegularTopology_example41`,
    `isOpen_primalRegularTopology_and_not_isOpen_example41`,
    `isOpen_and_not_isOpen_primalRegularTopology_example41`.
  - Theorem 4.3(a)–(b): `isOpen_primalRegularTopology_iff`,
    `isOpen_primalRegularTopology_of_notMem`.
  - Remark 4.2 and Example 4.2 (unlabelled): `example42Topology`,
    `primalRegularTopology_example42_eq_bot`,
    `mem_primal_and_isOpen_primalRegularTopology_example42`.
  - Theorem 4.4(a)–(b): `primalRegularTopology_bot`,
    `primalRegularTopology_eq_bot_of_coe_eq_empty`,
    `setOf_isOpen_primalRegularTopology_eq_univ_of_coe_eq_empty`, `primalRegularTopology_top`,
    `primalRegularTopology_eq_deltaTopology_of_coe_eq_compl_singleton_univ`.
  - Remark 4.3, Example 4.3, and Example 4.4 (unlabelled): `coe_example41Primal_ne_empty`,
    `primalRegularTopology_eq_bot_and_coe_ne_empty_example43`, `example44Primal`,
    `coe_example44Primal`, `example42Topology_eq_deltaTopology`,
    `deltaTopology_eq_primalRegularTopology_example44`,
    `coe_example44Primal_ne_compl_singleton_univ`,
    `topologies_eq_and_coe_ne_compl_singleton_univ_example44`.
  - Theorem 4.5: `isTopologicalBasis_primalRegularTopology`.
  - Theorem 4.6 (unlabelled): `primalRegularTopology_mono`,
    `isOpen_primalRegularTopology_antitone`.

## Formalization Notes

None.
-/

@[expose] public section

open Set TopologicalSpace PaperLib.TopologicalSpace

namespace Papers.arxiv_2402_08572

/-! ### The regular primal closure operator $\mathrm{cl}^{\diamond}_R$ -/

section PrimalRegularClosure

variable {X : Type*} [TopologicalSpace X]

/-- The **regular primal closure operator** $\mathrm{cl}^{\diamond}_R(A) := A \cup A^{\diamond}_R$
associated to a primal $\mathcal{P}$ (`Primal X`) on a topological space $X$. -/
def primalRegularClosure (P : Primal X) (A : Set X) : Set X :=
  A ∪ primalRegularDiamond P A

/-- Definitional equality unfolding `primalRegularClosure`. -/
lemma primalRegularClosure_def (P : Primal X) (A : Set X) :
    primalRegularClosure P A = A ∪ primalRegularDiamond P A :=
  rfl

/-- Membership characterization of `primalRegularClosure`. -/
@[simp, grind =]
theorem mem_primalRegularClosure_iff {P : Primal X} {A : Set X} {x : X} :
    x ∈ primalRegularClosure P A ↔ x ∈ A ∨ x ∈ primalRegularDiamond P A :=
  Iff.rfl

/-- Semiregularization bridge: $\mathrm{cl}^{\diamond}_R(A)$ on $(X, \tau)$ coincides with
`Primal.closure` ($\mathrm{cl}^{\diamond}(A)$) evaluated in `deltaTopology` ($\tau_\delta$). -/
theorem primalRegularClosure_eq_closure_deltaTopology (P : Primal X) (A : Set X) :
    primalRegularClosure P A = @Primal.closure X deltaTopology P A := by
  rw [primalRegularClosure_def, @Primal.closure_def X deltaTopology,
    primalRegularDiamond_eq_localFun_deltaTopology]

/-- Semiregularization local-closure bridge: $\mathrm{cl}^{\diamond}_R(A)$ coincides with
`localClosure P.toIdeal A` evaluated in `deltaTopology`. -/
theorem primalRegularClosure_eq_localClosure_deltaTopology (P : Primal X) (A : Set X) :
    primalRegularClosure P A = @localClosure X deltaTopology P.toIdeal A :=
  (primalRegularClosure_eq_closure_deltaTopology P A).trans
    (@Primal.closure_eq_localClosure X deltaTopology P A)

/-- In a semiregular space, $\mathrm{cl}^{\diamond}_R(A) = \mathrm{cl}^{\diamond}(A)$ for every
primal $\mathcal{P}$ and subset $A \subseteq X$. -/
theorem primalRegularClosure_eq_closure_of_isSemiregularSpace [IsSemiregularSpace X]
    (P : Primal X) (A : Set X) :
    primalRegularClosure P A = P.closure A := by
  rw [primalRegularClosure_eq_closure_deltaTopology, deltaTopology_eq_self]

/-- In a regular space, $\mathrm{cl}^{\diamond}_R(A) = \mathrm{cl}^{\diamond}(A)$ for every primal
$\mathcal{P}$ and subset $A \subseteq X$. -/
theorem primalRegularClosure_eq_closure_of_regularSpace [RegularSpace X]
    (P : Primal X) (A : Set X) :
    primalRegularClosure P A = P.closure A :=
  primalRegularClosure_eq_closure_of_isSemiregularSpace P A

/-- In a compact Hausdorff space, $\mathrm{cl}^{\diamond}_R(A) = \mathrm{cl}^{\diamond}(A)$ for
every primal $\mathcal{P}$ and subset $A \subseteq X$. -/
theorem primalRegularClosure_eq_closure_of_compactSpace_t2Space [CompactSpace X] [T2Space X]
    (P : Primal X) (A : Set X) :
    primalRegularClosure P A = P.closure A :=
  primalRegularClosure_eq_closure_of_regularSpace P A

/-- Groundedness of `primalRegularClosure`: $\mathrm{cl}^{\diamond}_R(\emptyset) = \emptyset$. -/
@[simp]
theorem primalRegularClosure_empty (P : Primal X) :
    primalRegularClosure P (∅ : Set X) = ∅ := by
  rw [primalRegularClosure_def, primalRegularDiamond_empty, Set.union_empty]

/-- Whole-space preservation: $\mathrm{cl}^{\diamond}_R(X) = X$. -/
@[simp]
theorem primalRegularClosure_univ (P : Primal X) :
    primalRegularClosure P (Set.univ : Set X) = Set.univ := by
  rw [primalRegularClosure_def, Set.univ_union]

/-- Extensivity of `primalRegularClosure`: $A \subseteq \mathrm{cl}^{\diamond}_R(A)$. -/
theorem subset_primalRegularClosure (P : Primal X) (A : Set X) :
    A ⊆ primalRegularClosure P A :=
  Set.subset_union_left

/-- Inclusion $\mathrm{cl}^{\diamond}(A) \subseteq \mathrm{cl}^{\diamond}_R(A)$ for every primal
$\mathcal{P}$ and subset $A \subseteq X$. -/
theorem closure_subset_primalRegularClosure (P : Primal X) (A : Set X) :
    P.closure A ⊆ primalRegularClosure P A := by
  rw [Primal.closure_def, primalRegularClosure_def]
  exact Set.union_subset_union_right A (localFun_subset_primalRegularDiamond P A)

/-- Chained inclusion $A \subseteq \mathrm{cl}^{\diamond}(A) \subseteq \mathrm{cl}^{\diamond}_R(A)$
for every primal $\mathcal{P}$ and subset $A \subseteq X$. -/
theorem subset_closure_and_closure_subset_primalRegularClosure
    (P : Primal X) (A : Set X) :
    A ⊆ P.closure A ∧ P.closure A ⊆ primalRegularClosure P A :=
  ⟨P.subset_closure A, closure_subset_primalRegularClosure P A⟩

/-- Monotonicity of `primalRegularClosure` under subset inclusion. -/
theorem primalRegularClosure_mono (P : Primal X) {A B : Set X} (hAB : A ⊆ B) :
    primalRegularClosure P A ⊆ primalRegularClosure P B :=
  Set.union_subset_union hAB (primalRegularDiamond_mono P hAB)

/-- Binary union additivity $\mathrm{cl}^{\diamond}_R(A \cup B) = \mathrm{cl}^{\diamond}_R(A) \cup
\mathrm{cl}^{\diamond}_R(B)$. -/
@[simp]
theorem primalRegularClosure_union (P : Primal X) (A B : Set X) :
    primalRegularClosure P (A ∪ B) = primalRegularClosure P A ∪ primalRegularClosure P B := by
  simp only [primalRegularClosure_eq_closure_deltaTopology,
    @Primal.closure_union X deltaTopology]

/-- Idempotence $\mathrm{cl}^{\diamond}_R(\mathrm{cl}^{\diamond}_R(A)) =
\mathrm{cl}^{\diamond}_R(A)$. -/
@[simp]
theorem primalRegularClosure_idem (P : Primal X) (A : Set X) :
    primalRegularClosure P (primalRegularClosure P A) = primalRegularClosure P A := by
  simp only [primalRegularClosure_eq_closure_deltaTopology,
    @Primal.closure_idem X deltaTopology]

/-- For every primal $\mathcal{P}$ on $X$, `primalRegularClosure P` is a Kuratowski closure
operator. -/
theorem isKuratowskiClosureOp_primalRegularClosure (P : Primal X) :
    IsKuratowskiClosureOp (primalRegularClosure P) :=
  isKuratowskiClosureOp_iff.mpr
    ⟨isCechClosureOp_iff.mpr
      ⟨primalRegularClosure_empty P, subset_primalRegularClosure P, primalRegularClosure_union P⟩,
      primalRegularClosure_idem P⟩

end PrimalRegularClosure

/-! ### The regular primal topology $\tau^{\diamond}_R$ and its fundamental properties -/

section PrimalRegularTopology

variable {X : Type*} [TopologicalSpace X]

/-- The **regular primal topology** $\tau^{\diamond}_R(\mathcal{P})$ on a primal topological space
$(X, \tau, \mathcal{P})$, induced via `cechClosureTopology` by `primalRegularClosure P`. -/
@[instance_reducible]
def primalRegularTopology (P : Primal X) : TopologicalSpace X :=
  cechClosureTopology (primalRegularClosure P)
    (isKuratowskiClosureOp_primalRegularClosure P).isCechClosureOp

/-- Definitional equality unfolding `primalRegularTopology`. -/
lemma primalRegularTopology_def (P : Primal X) :
    primalRegularTopology P =
      cechClosureTopology (primalRegularClosure P)
        (isKuratowskiClosureOp_primalRegularClosure P).isCechClosureOp :=
  rfl

/-- Complement-closure criterion: $A$ is open in `primalRegularTopology P` if and only if
$\mathrm{cl}^{\diamond}_R(A^c) = A^c$. -/
theorem isOpen_primalRegularTopology_iff_compl_eq {P : Primal X} {A : Set X} :
    @IsOpen X (primalRegularTopology P) A ↔ primalRegularClosure P Aᶜ = Aᶜ := by
  rw [primalRegularTopology_def, isOpen_cechClosureTopology_iff]

/-- Diamond-inclusion criterion: $A$ is open in `primalRegularTopology P` if and only if
$(A^c)^{\diamond}_R \subseteq A^c$. -/
theorem isOpen_primalRegularTopology_iff_subset {P : Primal X} {A : Set X} :
    @IsOpen X (primalRegularTopology P) A ↔ primalRegularDiamond P Aᶜ ⊆ Aᶜ := by
  rw [isOpen_primalRegularTopology_iff_compl_eq, primalRegularClosure_def, Set.union_eq_left]

/-- Closedness criterion: $F$ is closed in `primalRegularTopology P` if and only if
$F^{\diamond}_R \subseteq F$. -/
theorem isClosed_primalRegularTopology_iff {P : Primal X} {F : Set X} :
    @IsClosed X (primalRegularTopology P) F ↔ primalRegularDiamond P F ⊆ F := by
  rw [primalRegularTopology_def, isClosed_cechClosureTopology_iff_subset,
    primalRegularClosure_def, Set.union_subset_iff]
  exact ⟨And.right, fun h ↦ ⟨Set.Subset.rfl, h⟩⟩

/-- Topological closure in `primalRegularTopology P` coincides with `primalRegularClosure P`. -/
theorem closure_primalRegularTopology_eq (P : Primal X) (A : Set X) :
    @closure X (primalRegularTopology P) A = primalRegularClosure P A :=
  closure_cechClosureTopology_eq (isKuratowskiClosureOp_primalRegularClosure P) A

/-- Semiregularization bridge: `primalRegularTopology P` on $(X, \tau)$ coincides with
`Primal.topology P` evaluated on `(X, deltaTopology)`. -/
theorem primalRegularTopology_eq_topology_deltaTopology (P : Primal X) :
    primalRegularTopology P = @Primal.topology X deltaTopology P := by
  rw [TopologicalSpace.ext_iff]
  intro A
  rw [isOpen_primalRegularTopology_iff_compl_eq, @Primal.topology_def X deltaTopology,
    isOpen_cechClosureTopology_iff, primalRegularClosure_eq_closure_deltaTopology]

/-- Semiregularization ideal-topology bridge: `primalRegularTopology P` coincides with
`idealTopology P.toIdeal` evaluated on `(X, deltaTopology)`. -/
theorem primalRegularTopology_eq_idealTopology_deltaTopology (P : Primal X) :
    primalRegularTopology P = @idealTopology X deltaTopology P.toIdeal :=
  (primalRegularTopology_eq_topology_deltaTopology P).trans
    (@Primal.topology_eq_idealTopology X deltaTopology P)

/-- In a semiregular space, `primalRegularTopology P = P.topology` for every primal
$\mathcal{P}$ on $X$. -/
theorem primalRegularTopology_eq_topology_of_isSemiregularSpace [IsSemiregularSpace X]
    (P : Primal X) : primalRegularTopology P = P.topology := by
  rw [primalRegularTopology_eq_topology_deltaTopology, deltaTopology_eq_self]

/-- In a regular space, `primalRegularTopology P = P.topology` for every primal $\mathcal{P}$
on $X$. -/
theorem primalRegularTopology_eq_topology_of_regularSpace [RegularSpace X]
    (P : Primal X) : primalRegularTopology P = P.topology :=
  primalRegularTopology_eq_topology_of_isSemiregularSpace P

/-- In a compact Hausdorff space, `primalRegularTopology P = P.topology` for every primal
$\mathcal{P}$ on $X$. -/
theorem primalRegularTopology_eq_topology_of_compactSpace_t2Space [CompactSpace X] [T2Space X]
    (P : Primal X) : primalRegularTopology P = P.topology :=
  primalRegularTopology_eq_topology_of_regularSpace P

/-- Refinement `primalRegularTopology P ≤ deltaTopology` ($\tau_\delta \subseteq
\tau^{\diamond}_R$; in Mathlib's order on `TopologicalSpace X`, `t₁ ≤ t₂` means every `t₂`-open set
is `t₁`-open). -/
theorem primalRegularTopology_le_deltaTopology (P : Primal X) :
    primalRegularTopology P ≤ deltaTopology := by
  rw [primalRegularTopology_eq_topology_deltaTopology]
  exact @Primal.topology_le X deltaTopology P

/-- Every $\delta$-open subset of $X$ is open in `primalRegularTopology P`. -/
theorem isOpen_primalRegularTopology_of_isDeltaOpen {P : Primal X} {A : Set X}
    (hA : IsDeltaOpen A) : @IsOpen X (primalRegularTopology P) A :=
  primalRegularTopology_le_deltaTopology P A (isOpen_deltaTopology_iff.mpr hA)

/-- Refinement `P.topology ≤ primalRegularTopology P` ($\tau^{\diamond}_R \subseteq
\tau^{\diamond}$). -/
theorem topology_le_primalRegularTopology (P : Primal X) :
    P.topology ≤ primalRegularTopology P :=
  cechClosureTopology_mono P.isKuratowskiClosureOp_closure.isCechClosureOp
    (isKuratowskiClosureOp_primalRegularClosure P).isCechClosureOp
    (closure_subset_primalRegularClosure P)

/-- Every subset open in `primalRegularTopology P` is open in `P.topology`. -/
theorem isOpen_topology_of_isOpen_primalRegularTopology {P : Primal X} {A : Set X}
    (hA : @IsOpen X (primalRegularTopology P) A) : @IsOpen X P.topology A :=
  topology_le_primalRegularTopology P A hA

/-- Four-arrow openness implication diagram relating $\delta$-open, $\tau^{\diamond}_R$-open,
$\tau$-open, and $\tau^{\diamond}$-open subsets of a primal topological space. -/
theorem isOpen_primalTopology_diagram (P : Primal X) (A : Set X) :
    (IsDeltaOpen A → @IsOpen X (primalRegularTopology P) A) ∧
      (@IsOpen X (primalRegularTopology P) A → @IsOpen X P.topology A) ∧
      (IsDeltaOpen A → IsOpen A) ∧
      (IsOpen A → @IsOpen X P.topology A) :=
  ⟨isOpen_primalRegularTopology_of_isDeltaOpen, isOpen_topology_of_isOpen_primalRegularTopology,
    IsDeltaOpen.isOpen, P.isOpen_topology_of_isOpen⟩

/-- Regular-open neighborhood characterization: $A \subseteq X$ is open in
`primalRegularTopology P` if and only if every $x \in A$ admits a regular open neighborhood $U$
with $U^c \cup A \notin \mathcal{P}$. -/
theorem isOpen_primalRegularTopology_iff {P : Primal X} {A : Set X} :
    @IsOpen X (primalRegularTopology P) A ↔
      ∀ x ∈ A, ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ Uᶜ ∪ A ∉ P := by
  rw [isOpen_primalRegularTopology_iff_subset]
  constructor
  · intro h x hxA
    rcases notMem_primalRegularDiamond_iff.mp (fun hmem ↦ h hmem hxA) with ⟨U, hU, hxU, hnot⟩
    exact ⟨U, hU, hxU, by rwa [compl_compl, Set.union_comm] at hnot⟩
  · intro h x hx hxA
    rcases h x hxA with ⟨U, hU, hxU, hnot⟩
    have hmem := mem_primalRegularDiamond_iff.mp hx U hU hxU
    rw [compl_compl, Set.union_comm] at hmem
    exact hnot hmem

/-- Every subset $A \notin \mathcal{P}$ is open in `primalRegularTopology P`. -/
theorem isOpen_primalRegularTopology_of_notMem {P : Primal X} {A : Set X} (hA : A ∉ P) :
    @IsOpen X (primalRegularTopology P) A := by
  rw [isOpen_primalRegularTopology_iff_subset,
    primalRegularDiamond_eq_empty_of_compl_notMem (by rwa [compl_compl])]
  exact Set.empty_subset _

/-- At the bottom primal $\bot = \emptyset$, `primalRegularTopology ⊥` is the discrete topology. -/
@[simp]
theorem primalRegularTopology_bot : primalRegularTopology (⊥ : Primal X) = ⊥ := by
  rw [primalRegularTopology_eq_topology_deltaTopology, @Primal.topology_bot X deltaTopology]

/-- If `(P : Set (Set X)) = ∅`, then `primalRegularTopology P` is the discrete topology `⊥`. -/
theorem primalRegularTopology_eq_bot_of_coe_eq_empty {P : Primal X}
    (hP : (P : Set (Set X)) = ∅) : primalRegularTopology P = ⊥ := by
  have hbot : P = ⊥ := SetLike.coe_injective (hP.trans Primal.coe_bot.symm)
  rw [hbot, primalRegularTopology_bot]

/-- If `(P : Set (Set X)) = ∅`, then the family of `primalRegularTopology P`-open sets is
`Set.univ`. -/
theorem setOf_isOpen_primalRegularTopology_eq_univ_of_coe_eq_empty {P : Primal X}
    (hP : (P : Set (Set X)) = ∅) :
    {A : Set X | @IsOpen X (primalRegularTopology P) A} = Set.univ := by
  rw [primalRegularTopology_eq_bot_of_coe_eq_empty hP]
  exact Set.eq_univ_of_forall fun _ ↦ trivial

/-- At the top primal $\top = \mathcal{P}(X) \setminus \{X\}$, `primalRegularTopology ⊤` recovers
`deltaTopology`. -/
@[simp]
theorem primalRegularTopology_top : primalRegularTopology (⊤ : Primal X) = deltaTopology := by
  rw [primalRegularTopology_eq_topology_deltaTopology, @Primal.topology_top X deltaTopology]

/-- If `(P : Set (Set X)) = Set.univ \ {Set.univ}`, then `primalRegularTopology P =
deltaTopology`. -/
theorem primalRegularTopology_eq_deltaTopology_of_coe_eq_compl_singleton_univ {P : Primal X}
    (hP : (P : Set (Set X)) = Set.univ \ {Set.univ}) :
    primalRegularTopology P = deltaTopology := by
  have htop : P = ⊤ := SetLike.coe_injective (hP.trans Primal.coe_top_eq_sdiff.symm)
  rw [htop, primalRegularTopology_top]

/-- The family $\{T \cap P' \mid T \in \tau_\delta,\, P' \notin \mathcal{P}\}$ forms a topological
basis for `primalRegularTopology P`. -/
theorem isTopologicalBasis_primalRegularTopology (P : Primal X) :
    @IsTopologicalBasis X (primalRegularTopology P)
      {B : Set X | ∃ T P', IsDeltaOpen T ∧ P' ∉ P ∧ B = T ∩ P'} := by
  rw [primalRegularTopology_eq_topology_deltaTopology]
  have hset : {B : Set X | ∃ T P', IsDeltaOpen T ∧ P' ∉ P ∧ B = T ∩ P'} =
      {B : Set X | ∃ T P', @IsOpen X deltaTopology T ∧ P' ∉ P ∧ B = T ∩ P'} := by
    ext B
    simp only [Set.mem_ofPred_eq, isOpen_deltaTopology_iff]
  rw [hset]
  exact @Primal.isTopologicalBasis_topology X deltaTopology P

/-- Monotonicity of `primalRegularTopology` in Mathlib's topological lattice order: if
$\mathcal{P} \subseteq \mathcal{Q}$, then `primalRegularTopology P ≤ primalRegularTopology Q`. In
Mathlib, `t₁ ≤ t₂` means every `t₂`-open set is `t₁`-open, so this expresses the open-family
inclusion $\tau^{\diamond}_{R(\mathcal{Q})} \subseteq \tau^{\diamond}_{R(\mathcal{P})}$. -/
theorem primalRegularTopology_mono {P Q : Primal X}
    (hPQ : (P : Set (Set X)) ⊆ (Q : Set (Set X))) :
    primalRegularTopology P ≤ primalRegularTopology Q := by
  rw [primalRegularTopology_eq_topology_deltaTopology,
    primalRegularTopology_eq_topology_deltaTopology]
  exact @Primal.topology_mono X deltaTopology P Q hPQ

/-- Open-set antitonicity in the primal: if $\mathcal{P} \subseteq \mathcal{Q}$, then every
$\tau^{\diamond}_{R(\mathcal{Q})}$-open set is $\tau^{\diamond}_{R(\mathcal{P})}$-open
(reflecting that `t₁ ≤ t₂` in Mathlib means every `t₂`-open set is `t₁`-open). -/
theorem isOpen_primalRegularTopology_antitone {P Q : Primal X}
    (hPQ : (P : Set (Set X)) ⊆ (Q : Set (Set X))) {A : Set X}
    (hA : @IsOpen X (primalRegularTopology Q) A) : @IsOpen X (primalRegularTopology P) A :=
  primalRegularTopology_mono hPQ A hA

end PrimalRegularTopology

/-! ### Finite three-point counterexamples (`Fin 3`) -/

section FiniteCounterexamples

private lemma fin3_eq_iff {U V : Set (Fin 3)} :
    U = V ↔ ((0 : Fin 3) ∈ U ↔ (0 : Fin 3) ∈ V) ∧
      ((1 : Fin 3) ∈ U ↔ (1 : Fin 3) ∈ V) ∧ ((2 : Fin 3) ∈ U ↔ (2 : Fin 3) ∈ V) := by
  refine ⟨fun h ↦ by subst h; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

private lemma fin3_forall_iff {p : Fin 3 → Prop} :
    (∀ x : Fin 3, p x) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ x ↦ by fin_cases x <;> assumption⟩

private lemma example41_open_iff_mem_one (U : Set (Fin 3)) :
    (U = ∅ ∨ U = Set.univ ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = {1}) ↔ ∀ x ∈ U, (1 : Fin 3) ∈ U := by
  rw [fin3_forall_iff]
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
    by_cases h2 : (2 : Fin 3) ∈ U <;> simp [fin3_eq_iff, h0, h1, h2]

private lemma example41_primalRegular_iff_mem_two (U : Set (Fin 3)) :
    (U = ∅ ∨ U = Set.univ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2}) ↔ ∀ x ∈ U, (2 : Fin 3) ∈ U := by
  rw [fin3_forall_iff]
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
    by_cases h2 : (2 : Fin 3) ∈ U <;> simp [fin3_eq_iff, h0, h1, h2]

private lemma example42_open_iff_mem_two (U : Set (Fin 3)) :
    (U = ∅ ∨ U = Set.univ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1}) ↔ ((2 : Fin 3) ∈ U → U = Set.univ) := by
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
    by_cases h2 : (2 : Fin 3) ∈ U <;> simp [fin3_eq_iff, h0, h1, h2]

/-- Topology on `Fin 3` (`0 = a`, `1 = b`, `2 = c`) with open sets
`{∅, Set.univ, {0, 1}, {1, 2}, {1}}`. -/
@[instance_reducible]
def example41Topology : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = Set.univ ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = {1}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter U V hU hV := by
    rw [example41_open_iff_mem_one] at hU hV ⊢
    exact fun x ⟨hxU, hxV⟩ ↦ ⟨hU x hxU, hV x hxV⟩
  isOpen_sUnion S hS := by
    rw [example41_open_iff_mem_one]
    rintro x ⟨U, hUS, hxU⟩
    exact ⟨U, hUS, (example41_open_iff_mem_one U).mp (hS U hUS) x hxU⟩

/-- Definitional unfolding of `IsOpen` for `example41Topology`. -/
lemma example41Topology_def (U : Set (Fin 3)) :
    example41Topology.IsOpen U = (U = ∅ ∨ U = Set.univ ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = {1}) :=
  rfl

/-- Explicit open-set characterization for `example41Topology`. -/
@[grind =]
theorem isOpen_example41Topology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) example41Topology U ↔
      U = ∅ ∨ U = Set.univ ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = {1} :=
  Iff.rfl

/-- Point-avoiding primal `Primal.avoidPoint 2` on `Fin 3` (`{∅, {0}, {1}, {0, 1}}`). -/
def example41Primal : Primal (Fin 3) :=
  Primal.avoidPoint (2 : Fin 3)

/-- Definitional equality unfolding `example41Primal`. -/
lemma example41Primal_def : example41Primal = Primal.avoidPoint (2 : Fin 3) :=
  rfl

/-- Membership characterization for `example41Primal`. -/
@[simp, grind =]
theorem mem_example41Primal_iff {A : Set (Fin 3)} :
    A ∈ example41Primal ↔ (2 : Fin 3) ∉ A :=
  Iff.rfl

/-- Explicit four-set roster `(example41Primal : Set (Set (Fin 3))) = {∅, {0}, {1}, {0, 1}}`. -/
theorem coe_example41Primal :
    (example41Primal : Set (Set (Fin 3))) = {∅, {0}, {1}, {0, 1}} := by
  ext U
  change (2 : Fin 3) ∉ U ↔ U ∈ ({∅, {0}, {1}, {0, 1}} : Set (Set (Fin 3)))
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
    by_cases h2 : (2 : Fin 3) ∈ U <;> simp [fin3_eq_iff, h0, h1, h2]

private lemma isRegularOpen_example41Topology_iff {U : Set (Fin 3)} :
    @IsRegularOpen (Fin 3) example41Topology U ↔ U = ∅ ∨ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · by_cases hne : U.Nonempty
    · rcases hne with ⟨x, hxU⟩
      have h1U : (1 : Fin 3) ∈ U :=
        (example41_open_iff_mem_one U).mp (@IsRegularOpen.isOpen _ example41Topology U hU) x hxU
      have hcl : @closure (Fin 3) example41Topology U = Set.univ :=
        Set.eq_univ_of_forall fun y ↦
          (@mem_closure_iff (Fin 3) example41Topology).mpr fun V hV hyV ↦
            ⟨1, (example41_open_iff_mem_one V).mp hV y hyV, h1U⟩
      have heq := (@isRegularOpen_iff (Fin 3) example41Topology U).mp hU
      rw [hcl, @interior_univ (Fin 3) example41Topology] at heq
      exact Or.inr heq.symm
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | rfl)
    · exact @isRegularOpen_empty (Fin 3) example41Topology
    · exact @isRegularOpen_univ (Fin 3) example41Topology

/-- On `(Fin 3, example41Topology)`, $\delta$-open sets are `∅` and `Set.univ`. -/
theorem isDeltaOpen_example41Topology_iff {U : Set (Fin 3)} :
    @IsDeltaOpen (Fin 3) example41Topology U ↔ U = ∅ ∨ U = Set.univ := by
  rw [@isDeltaOpen_iff (Fin 3) example41Topology]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hne : U.Nonempty
    · rcases hne with ⟨x, hxU⟩
      rcases h x hxU with ⟨V, hV, hxV, hVU⟩
      rcases isRegularOpen_example41Topology_iff.mp hV with rfl | rfl
      · exact False.elim hxV
      · exact Or.inr (Set.univ_subset_iff.mp hVU)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | rfl) x hx
    · exact False.elim hx
    · exact ⟨Set.univ, @isRegularOpen_univ (Fin 3) example41Topology, hx, Set.Subset.rfl⟩

/-- The semiregularization `@deltaTopology (Fin 3) example41Topology` is the indiscrete topology
`⊤`. -/
theorem deltaTopology_example41Topology_eq_top :
    @deltaTopology (Fin 3) example41Topology = ⊤ := by
  refine eq_top_iff.mpr fun U hU ↦ ?_
  rw [@isOpen_deltaTopology_iff (Fin 3) example41Topology, isDeltaOpen_example41Topology_iff] at hU
  rcases hU with rfl | rfl
  · exact @isOpen_empty (Fin 3) ⊤
  · exact @isOpen_univ (Fin 3) ⊤

/-- Explicit five-set open-family characterization of $\tau^{\diamond}_R$ on
`(Fin 3, example41Topology, example41Primal)`. -/
theorem isOpen_primalRegularTopology_example41_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) (@primalRegularTopology (Fin 3) example41Topology example41Primal) U ↔
      U = ∅ ∨ U = Set.univ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2} := by
  rw [@isOpen_primalRegularTopology_iff (Fin 3) example41Topology,
    example41_primalRegular_iff_mem_two]
  constructor
  · intro h x hxU
    rcases h x hxU with ⟨V, hV, hxV, hnot⟩
    rcases isRegularOpen_example41Topology_iff.mp hV with rfl | rfl
    · exact False.elim hxV
    · simpa [mem_example41Primal_iff] using hnot
  · exact fun h x hxU ↦ ⟨Set.univ, @isRegularOpen_univ (Fin 3) example41Topology, trivial,
      by simpa [mem_example41Primal_iff] using h x hxU⟩

/-- On `(Fin 3, example41Topology, example41Primal)`, `Primal.topology` is discrete (`⊥`). -/
theorem topology_example41_eq_bot :
    @Primal.topology (Fin 3) example41Topology example41Primal = ⊥ := by
  rw [eq_bot_iff]
  intro U _
  rw [@Primal.isOpen_topology_iff_forall_exists_isOpen (Fin 3) example41Topology]
  intro x hxU
  fin_cases x
  · exact ⟨{0, 1}, Or.inr (Or.inr (Or.inl rfl)), by simp, by simp [mem_example41Primal_iff]⟩
  · exact ⟨{1}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp, by simp [mem_example41Primal_iff]⟩
  · exact ⟨Set.univ, Or.inr (Or.inl rfl), trivial, by simpa [mem_example41Primal_iff] using hxU⟩

/-- Non-implication witness (1): `{2}` is $\tau^{\diamond}_R$-open and not $\tau_\delta$-open on
`(Fin 3, example41Topology, example41Primal)`. -/
theorem isOpen_primalRegularTopology_and_not_isDeltaOpen_example41 :
    @IsOpen (Fin 3) (@primalRegularTopology (Fin 3) example41Topology example41Primal)
        ({2} : Set (Fin 3)) ∧
      ¬ @IsDeltaOpen (Fin 3) example41Topology ({2} : Set (Fin 3)) := by
  rw [isOpen_primalRegularTopology_example41_iff, isDeltaOpen_example41Topology_iff]
  exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩

/-- Non-implication witness (2): `{0}` is $\tau^{\diamond}$-open and not $\tau^{\diamond}_R$-open
on `(Fin 3, example41Topology, example41Primal)`. -/
theorem isOpen_topology_and_not_isOpen_primalRegularTopology_example41 :
    @IsOpen (Fin 3) (@Primal.topology (Fin 3) example41Topology example41Primal)
        ({0} : Set (Fin 3)) ∧
      ¬ @IsOpen (Fin 3) (@primalRegularTopology (Fin 3) example41Topology example41Primal)
        ({0} : Set (Fin 3)) := by
  rw [topology_example41_eq_bot, isOpen_primalRegularTopology_example41_iff]
  exact ⟨trivial, by simp [fin3_eq_iff]⟩

/-- Non-implication witness (3): `{2}` is $\tau^{\diamond}_R$-open and not $\tau$-open on
`(Fin 3, example41Topology, example41Primal)`. -/
theorem isOpen_primalRegularTopology_and_not_isOpen_example41 :
    @IsOpen (Fin 3) (@primalRegularTopology (Fin 3) example41Topology example41Primal)
        ({2} : Set (Fin 3)) ∧
      ¬ @IsOpen (Fin 3) example41Topology ({2} : Set (Fin 3)) := by
  rw [isOpen_primalRegularTopology_example41_iff, isOpen_example41Topology_iff]
  exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [fin3_eq_iff]⟩

/-- Non-implication witness (4): `{1}` is $\tau$-open and not $\tau^{\diamond}_R$-open on
`(Fin 3, example41Topology, example41Primal)`. -/
theorem isOpen_and_not_isOpen_primalRegularTopology_example41 :
    @IsOpen (Fin 3) example41Topology ({1} : Set (Fin 3)) ∧
      ¬ @IsOpen (Fin 3) (@primalRegularTopology (Fin 3) example41Topology example41Primal)
        ({1} : Set (Fin 3)) := by
  rw [isOpen_example41Topology_iff, isOpen_primalRegularTopology_example41_iff]
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp [fin3_eq_iff]⟩

/-- Topology on `Fin 3` (`0 = a`, `1 = b`, `2 = c`) with open sets
`{∅, Set.univ, {0}, {1}, {0, 1}}`. -/
@[instance_reducible]
def example42Topology : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = Set.univ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter U V hU hV := by
    rw [example42_open_iff_mem_two] at hU hV ⊢
    exact fun ⟨h2U, h2V⟩ ↦ by rw [hU h2U, hV h2V, Set.univ_inter]
  isOpen_sUnion S hS := by
    rw [example42_open_iff_mem_two]
    rintro ⟨U, hUS, h2U⟩
    have hU_univ : U = Set.univ := (example42_open_iff_mem_two U).mp (hS U hUS) h2U
    exact Set.univ_subset_iff.mp (hU_univ ▸ Set.subset_sUnion_of_mem hUS)

/-- Definitional unfolding of `IsOpen` for `example42Topology`. -/
lemma example42Topology_def (U : Set (Fin 3)) :
    example42Topology.IsOpen U = (U = ∅ ∨ U = Set.univ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1}) :=
  rfl

/-- Explicit open-set characterization for `example42Topology`. -/
@[grind =]
theorem isOpen_example42Topology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) example42Topology U ↔
      U = ∅ ∨ U = Set.univ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} :=
  Iff.rfl

private lemma isRegularOpen_singleton_example42Topology {i : Fin 3} (hi : i ≠ 2) :
    @IsRegularOpen (Fin 3) example42Topology ({i} : Set (Fin 3)) := by
  let _ : TopologicalSpace (Fin 3) := example42Topology
  let j : Fin 3 := if i = 0 then 1 else 0
  have hj_ne_two : j ≠ 2 := by fin_cases i <;> decide
  have hj_ne_i : j ≠ i := by fin_cases i <;> decide
  have hopen_singleton {k : Fin 3} (hk : k ≠ 2) : IsOpen ({k} : Set (Fin 3)) :=
    (example42_open_iff_mem_two {k}).mpr fun h2 ↦
      False.elim (hk (Set.mem_singleton_iff.mp h2).symm)
  have hcl_sub : closure ({i} : Set (Fin 3)) ⊆ {i, 2} := by
    refine closure_minimal (by simp) (isOpen_compl_iff.mp ?_)
    have hcompl : ({i, 2} : Set (Fin 3))ᶜ = {j} := by
      fin_cases i
      · simp [j, fin3_eq_iff]
      · simp [j, fin3_eq_iff]
      · exact False.elim (hi rfl)
    exact hcompl ▸ hopen_singleton hj_ne_two
  have hint_sub : interior (closure ({i} : Set (Fin 3))) ⊆ {i, 2} :=
    interior_subset.trans hcl_sub
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨hopen_singleton hi, fun y hy ↦ ?_⟩
  have hy_ne_two : y ≠ 2 := fun hy2 ↦ by
    have hint_univ : interior (closure ({i} : Set (Fin 3))) = Set.univ :=
      (example42_open_iff_mem_two _).mp
        (isOpen_example42Topology_iff.mp isOpen_interior) (hy2 ▸ hy)
    rcases hint_sub (hint_univ.symm ▸ Set.mem_univ j) with hji | h
    · exact hj_ne_i hji
    · exact hj_ne_two (Set.mem_singleton_iff.mp h)
  rcases hint_sub hy with rfl | hy2
  · rfl
  · exact False.elim (hy_ne_two (Set.mem_singleton_iff.mp hy2))

/-- On `(Fin 3, example42Topology, example41Primal)`, `primalRegularTopology` is discrete (`⊥`). -/
theorem primalRegularTopology_example42_eq_bot :
    @primalRegularTopology (Fin 3) example42Topology example41Primal = ⊥ := by
  rw [eq_bot_iff]
  intro U _
  rw [@isOpen_primalRegularTopology_iff (Fin 3) example42Topology]
  intro x hxU
  fin_cases x
  · exact ⟨{0}, isRegularOpen_singleton_example42Topology (by decide), rfl,
      by simp [mem_example41Primal_iff]⟩
  · exact ⟨{1}, isRegularOpen_singleton_example42Topology (by decide), rfl,
      by simp [mem_example41Primal_iff]⟩
  · exact ⟨Set.univ, @isRegularOpen_univ (Fin 3) example42Topology, trivial,
      by simpa [mem_example41Primal_iff] using hxU⟩

/-- Converse-refutation witness: `{1}` belongs to `example41Primal` and is open in
`@primalRegularTopology (Fin 3) example42Topology example41Primal`. -/
theorem mem_primal_and_isOpen_primalRegularTopology_example42 :
    ({1} : Set (Fin 3)) ∈ example41Primal ∧
      @IsOpen (Fin 3) (@primalRegularTopology (Fin 3) example42Topology example41Primal)
        ({1} : Set (Fin 3)) := by
  rw [primalRegularTopology_example42_eq_bot]
  exact ⟨by simp [mem_example41Primal_iff], trivial⟩

/-- The primal `example41Primal` has nonempty carrier (`∅ ∈ example41Primal`). -/
theorem coe_example41Primal_ne_empty : (example41Primal : Set (Set (Fin 3))) ≠ ∅ := by
  intro h
  have hmem : (∅ : Set (Fin 3)) ∈ (example41Primal : Set (Set (Fin 3))) := by
    simp [mem_example41Primal_iff]
  rw [h] at hmem
  exact hmem

/-- Converse-refutation witness: on `(Fin 3, example42Topology, example41Primal)`,
`primalRegularTopology = ⊥` while `(example41Primal : Set (Set (Fin 3))) ≠ ∅`. -/
theorem primalRegularTopology_eq_bot_and_coe_ne_empty_example43 :
    @primalRegularTopology (Fin 3) example42Topology example41Primal = ⊥ ∧
      (example41Primal : Set (Set (Fin 3))) ≠ ∅ :=
  ⟨primalRegularTopology_example42_eq_bot, coe_example41Primal_ne_empty⟩

/-- Primal `Primal.avoidSet {0, 1}` on `Fin 3` (`Set.univ \ {Set.univ, {0, 1}}`). -/
def example44Primal : Primal (Fin 3) :=
  Primal.avoidSet ({0, 1} : Set (Fin 3))

/-- Definitional equality unfolding `example44Primal`. -/
lemma example44Primal_def : example44Primal = Primal.avoidSet ({0, 1} : Set (Fin 3)) :=
  rfl

/-- Membership characterization for `example44Primal`. -/
@[simp, grind =]
theorem mem_example44Primal_iff {A : Set (Fin 3)} :
    A ∈ example44Primal ↔ ¬ ({0, 1} : Set (Fin 3)) ⊆ A :=
  Iff.rfl

/-- Explicit carrier identity `(example44Primal : Set (Set (Fin 3))) =
Set.univ \ {Set.univ, {0, 1}}`. -/
theorem coe_example44Primal :
    (example44Primal : Set (Set (Fin 3))) = Set.univ \ {Set.univ, {0, 1}} := by
  ext U
  change ¬ ({0, 1} : Set (Fin 3)) ⊆ U ↔ U ∈ Set.univ \ ({Set.univ, {0, 1}} : Set (Set (Fin 3)))
  rw [Set.subset_def, fin3_forall_iff]
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
    by_cases h2 : (2 : Fin 3) ∈ U <;> simp [fin3_eq_iff, h0, h1, h2]

/-- Semiregularity identity `example42Topology = @deltaTopology (Fin 3) example42Topology`. -/
theorem example42Topology_eq_deltaTopology :
    example42Topology = @deltaTopology (Fin 3) example42Topology := by
  refine le_antisymm (@le_deltaTopology (Fin 3) example42Topology) fun U hU ↦ ?_
  rw [@isOpen_deltaTopology_iff (Fin 3) example42Topology,
    @isDeltaOpen_iff (Fin 3) example42Topology]
  intro x hxU
  fin_cases x
  · exact ⟨{0}, isRegularOpen_singleton_example42Topology (by decide), rfl,
      Set.singleton_subset_iff.mpr hxU⟩
  · exact ⟨{1}, isRegularOpen_singleton_example42Topology (by decide), rfl,
      Set.singleton_subset_iff.mpr hxU⟩
  · have hU_univ : U = Set.univ := (example42_open_iff_mem_two U).mp hU hxU
    exact ⟨Set.univ, @isRegularOpen_univ (Fin 3) example42Topology, trivial, hU_univ.symm.subset⟩

/-- On `(Fin 3, example42Topology, example44Primal)`, `deltaTopology` equals
`primalRegularTopology example44Primal`. -/
theorem deltaTopology_eq_primalRegularTopology_example44 :
    @deltaTopology (Fin 3) example42Topology =
      @primalRegularTopology (Fin 3) example42Topology example44Primal := by
  refine le_antisymm ?_
    (@primalRegularTopology_le_deltaTopology (Fin 3) example42Topology example44Primal)
  rw [← example42Topology_eq_deltaTopology]
  intro U hU
  rw [@isOpen_primalRegularTopology_iff (Fin 3) example42Topology] at hU
  rw [isOpen_example42Topology_iff, example42_open_iff_mem_two]
  intro h2U
  rcases hU 2 h2U with ⟨V, hV, h2V, hnot⟩
  have hV_univ : V = Set.univ :=
    (example42_open_iff_mem_two V).mp (@IsRegularOpen.isOpen (Fin 3) example42Topology V hV) h2V
  rw [hV_univ, Set.compl_univ, Set.empty_union, mem_example44Primal_iff, not_not] at hnot
  refine Set.eq_univ_of_forall fun x ↦ ?_
  fin_cases x
  · exact hnot (by simp)
  · exact hnot (by simp)
  · exact h2U

/-- Strict non-maximality `(example44Primal : Set (Set (Fin 3))) ≠ Set.univ \ {Set.univ}`. -/
theorem coe_example44Primal_ne_compl_singleton_univ :
    (example44Primal : Set (Set (Fin 3))) ≠ Set.univ \ {Set.univ} := by
  intro h
  have hmem : ({0, 1} : Set (Fin 3)) ∈ (Set.univ \ {Set.univ} : Set (Set (Fin 3))) := by
    simp [fin3_eq_iff]
  rw [← h] at hmem
  exact hmem Subset.rfl

/-- Converse-refutation witness: on `(Fin 3, example42Topology, example44Primal)`,
$\tau = \tau_\delta = \tau^{\diamond}_R$ while $\mathcal{P} \neq \mathcal{P}(X) \setminus \{X\}$. -/
theorem topologies_eq_and_coe_ne_compl_singleton_univ_example44 :
    example42Topology = @deltaTopology (Fin 3) example42Topology ∧
      @deltaTopology (Fin 3) example42Topology =
        @primalRegularTopology (Fin 3) example42Topology example44Primal ∧
      (example44Primal : Set (Set (Fin 3))) ≠ Set.univ \ {Set.univ} :=
  ⟨example42Topology_eq_deltaTopology, deltaTopology_eq_primalRegularTopology_example44,
    coe_example44Primal_ne_compl_singleton_univ⟩

end FiniteCounterexamples

/-! ### Continuum Hausdorff separation witness on Smirnov's $K$-topology `realKTopology` -/

section SmirnovKTopologyWitness

/-- The shifted reciprocal sequence $S = \{2 + 1 / (n + 1) \mid n \in \mathbb{N}\} \subseteq
\mathbb{R}$. -/
def realKShiftedSeq : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = 2 + 1 / ((n : ℝ) + 1)}

/-- Definitional equality unfolding `realKShiftedSeq`. -/
lemma realKShiftedSeq_def :
    realKShiftedSeq = {x : ℝ | ∃ n : ℕ, x = 2 + 1 / ((n : ℝ) + 1)} :=
  rfl

/-- Membership characterization for `realKShiftedSeq`. -/
@[simp, grind =]
theorem mem_realKShiftedSeq_iff {x : ℝ} :
    x ∈ realKShiftedSeq ↔ ∃ n : ℕ, x = 2 + 1 / ((n : ℝ) + 1) :=
  Iff.rfl

/-- The primal `Primal.ofIdeal (Order.Ideal.principal realKShiftedSeq)` on $\mathbb{R}$. -/
def realKSeparationPrimal : Primal ℝ :=
  Primal.ofIdeal (Order.Ideal.principal realKShiftedSeq)

/-- Definitional equality unfolding `realKSeparationPrimal`. -/
lemma realKSeparationPrimal_def :
    realKSeparationPrimal = Primal.ofIdeal (Order.Ideal.principal realKShiftedSeq) :=
  rfl

/-- Membership characterization for `realKSeparationPrimal`. -/
@[simp, grind =]
theorem mem_realKSeparationPrimal_iff {A : Set ℝ} :
    A ∈ realKSeparationPrimal ↔ ¬ Aᶜ ⊆ realKShiftedSeq := by
  rw [realKSeparationPrimal_def, Primal.mem_ofIdeal_iff, Order.Ideal.mem_principal]

/-- Equality between `{x : ℝ | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}` and `realKSeq`. -/
theorem setOf_one_div_eq_realKSeq :
    {x : ℝ | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)} = realKSeq := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_realKSeq, one_div]

private lemma two_lt_of_mem_realKShiftedSeq {x : ℝ} (hx : x ∈ realKShiftedSeq) : 2 < x := by
  rcases mem_realKShiftedSeq_iff.mp hx with ⟨n, rfl⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma le_one_of_mem_realKSeq {x : ℝ} (hx : x ∈ realKSeq) : x ≤ 1 := by
  rcases mem_realKSeq.mp hx with ⟨n, rfl⟩
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- On `(ℝ, realKTopology)`, `realKShiftedSeqᶜ` is open in
`@primalRegularTopology ℝ realKTopology realKSeparationPrimal`. -/
theorem isOpen_primalRegularTopology_compl_realKShiftedSeq :
    @IsOpen ℝ (@primalRegularTopology ℝ realKTopology realKSeparationPrimal) realKShiftedSeqᶜ := by
  refine @isOpen_primalRegularTopology_of_notMem ℝ realKTopology realKSeparationPrimal _ ?_
  rw [mem_realKSeparationPrimal_iff, compl_compl, not_not]

/-- On `(ℝ, realKTopology)`, `realKShiftedSeqᶜ` is not open in `realKTopology`. -/
theorem not_isOpen_realKTopology_compl_realKShiftedSeq :
    ¬ @IsOpen ℝ realKTopology realKShiftedSeqᶜ := by
  intro hopen
  rcases isOpen_realKTopology_iff.mp hopen with ⟨U, V, hU, hV, heq⟩
  have h2_mem : (2 : ℝ) ∈ realKShiftedSeqᶜ :=
    fun h2 ↦ (lt_irrefl (2 : ℝ)) (two_lt_of_mem_realKShiftedSeq h2)
  rw [heq] at h2_mem
  rcases Metric.isOpen_iff.mp (hU.union hV) 2 (h2_mem.imp_right And.left) with ⟨ε, hε, hball⟩
  rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
  let y : ℝ := 2 + 1 / ((n : ℝ) + 1)
  have hy_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hy_ball : y ∈ Metric.ball (2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hy_pos]
    exact hn
  have hy_notK : y ∉ realKSeq := fun hyK ↦ by linarith [le_one_of_mem_realKSeq hyK]
  have hy_compl : y ∈ realKShiftedSeqᶜ :=
    heq ▸ (hball hy_ball).imp_right fun hyV ↦ ⟨hyV, hy_notK⟩
  exact hy_compl ⟨n, rfl⟩

/-- On `(ℝ, realKTopology)`, `realKShiftedSeqᶜ` is not open in `@deltaTopology ℝ realKTopology`. -/
theorem not_isOpen_deltaTopology_realKTopology_compl_realKShiftedSeq :
    ¬ @IsOpen ℝ (@deltaTopology ℝ realKTopology) realKShiftedSeqᶜ :=
  fun h ↦ not_isOpen_realKTopology_compl_realKShiftedSeq (@le_deltaTopology ℝ realKTopology _ h)

/-- On `(ℝ, realKTopology)`, `realKSeqᶜ` is open in `realKTopology`. -/
theorem isOpen_realKTopology_compl_realKSeq : @IsOpen ℝ realKTopology realKSeqᶜ :=
  isOpen_realKTopology_iff.mpr
    ⟨∅, Set.univ, isOpen_empty, isOpen_univ, by rw [Set.empty_union, Set.compl_eq_univ_sdiff]⟩

/-- On `(ℝ, realKTopology)`, `realKSeqᶜ` is open in
`@Primal.topology ℝ realKTopology realKSeparationPrimal`. -/
theorem isOpen_topology_compl_realKSeq :
    @IsOpen ℝ (@Primal.topology ℝ realKTopology realKSeparationPrimal) realKSeqᶜ :=
  @Primal.isOpen_topology_of_isOpen ℝ realKTopology realKSeparationPrimal realKSeqᶜ
    isOpen_realKTopology_compl_realKSeq

/-- On `(ℝ, realKTopology)`, `realKSeqᶜ` is not open in
`@primalRegularTopology ℝ realKTopology realKSeparationPrimal`. -/
theorem not_isOpen_primalRegularTopology_compl_realKSeq :
    ¬ @IsOpen ℝ (@primalRegularTopology ℝ realKTopology realKSeparationPrimal) realKSeqᶜ := by
  rw [@primalRegularTopology_eq_idealTopology_deltaTopology ℝ realKTopology,
    deltaTopology_realKTopology_eq, realKSeparationPrimal_def, Primal.toIdeal_ofIdeal,
    isOpen_idealTopology_iff, localFunction_principal, compl_compl]
  intro hsub
  have h0_cl : (0 : ℝ) ∈ closure (realKSeq \ realKShiftedSeq) := by
    rw [mem_closure_iff]
    intro U hU h0U
    rcases Metric.isOpen_iff.mp hU 0 h0U with ⟨ε, hε, hball⟩
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    let y : ℝ := ((n : ℝ) + 1)⁻¹
    have hy_pos : 0 < y := by positivity
    have hy_ball : y ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      simpa [y, one_div] using hn
    have hyK : y ∈ realKSeq := mem_realKSeq.mpr ⟨n, rfl⟩
    have hy_notS : y ∉ realKShiftedSeq := fun hyS ↦ by
      linarith [two_lt_of_mem_realKShiftedSeq hyS, le_one_of_mem_realKSeq hyK]
    exact ⟨y, hball hy_ball, hyK, hy_notS⟩
  exact zero_notMem_realKSeq (hsub h0_cl)

/-- Simultaneous continuum Hausdorff witness on `(ℝ, realKTopology)` equipped with
`P = Primal.ofIdeal (Order.Ideal.principal S)` (where
$S = \{x \in \mathbb{R} \mid \exists n \in \mathbb{N},\, x = 2 + 1 / (n + 1)\}$ and
$K = \{x \in \mathbb{R} \mid \exists n \in \mathbb{N},\, x = 1 / (n + 1)\}$):
$S^c$ is $\tau^{\diamond}_R$-open, not $\tau_\delta$-open, and not $\tau_K$-open, while $K^c$ is
$\tau_K$-open and $\tau^{\diamond}$-open, and not $\tau^{\diamond}_R$-open. -/
theorem realKTopology_primalRegularTopology_strict_separation :
    let S : Set ℝ := {x : ℝ | ∃ n : ℕ, x = 2 + 1 / ((n : ℝ) + 1)}
    let K : Set ℝ := {x : ℝ | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}
    let P : Primal ℝ := Primal.ofIdeal (Order.Ideal.principal S)
    Uncountable ℝ ∧
      T2Space (WithTopology ℝ realKTopology) ∧
      (@IsOpen ℝ (@primalRegularTopology ℝ realKTopology P) Sᶜ ∧
        ¬ @IsOpen ℝ (@deltaTopology ℝ realKTopology) Sᶜ ∧
        ¬ @IsOpen ℝ realKTopology Sᶜ) ∧
      (@IsOpen ℝ realKTopology Kᶜ ∧
        @IsOpen ℝ (@Primal.topology ℝ realKTopology P) Kᶜ ∧
        ¬ @IsOpen ℝ (@primalRegularTopology ℝ realKTopology P) Kᶜ) := by
  refine ⟨inferInstance, t2Space_realK, ?_, ?_⟩
  · exact ⟨isOpen_primalRegularTopology_compl_realKShiftedSeq,
      not_isOpen_deltaTopology_realKTopology_compl_realKShiftedSeq,
      not_isOpen_realKTopology_compl_realKShiftedSeq⟩
  · rw [setOf_one_div_eq_realKSeq]
    exact ⟨isOpen_realKTopology_compl_realKSeq,
      isOpen_topology_compl_realKSeq,
      not_isOpen_primalRegularTopology_compl_realKSeq⟩

end SmirnovKTopologyWitness

end Papers.arxiv_2402_08572
