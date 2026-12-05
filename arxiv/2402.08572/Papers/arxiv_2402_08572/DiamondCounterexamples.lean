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
# Finite Counterexamples and Non-Kuratowski Witnesses for the Regular Primal Diamond Operator

This module formalizes the finite counterexamples and remarks of Section 3 together with the
non-Kuratowski closure claim from the Abstract, Section 4, and Section 5 of Murad Özkoç and
Büşra Köstel, *"On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces"*,
`arXiv:2402.08572v1`, modeled on genuine three-point topological spaces `Fin 3` (identifying
$a, b, c$ with `0, 1, 2`) and concrete primals `Primal (Fin 3)`:

1. **Failure of extensivity $A \subseteq A^{\diamond}_R$ and of the Kuratowski closure axioms**:
   constructs `Papers.arxiv_2402_08572.example31Topology` with open sets
   $\{\emptyset, \{1\}, \{2\}, \{1, 2\}, \{0, 2\}, \mathrm{univ}\}$ and
   `Papers.arxiv_2402_08572.example31Primal` ($\mathcal{P} = \{\emptyset, \{1\}, \{2\},
   \{1, 2\}\}$), proves $\{1, 2\}^{\diamond}_R = \emptyset$ and
   $\{1, 2\} \not\subseteq \{1, 2\}^{\diamond}_R$, and deduces that
   `Papers.arxiv_2402_08572.primalRegularDiamond` is neither a Čech closure operator nor a
   Kuratowski closure operator.
2. **Failure of $A^{\diamond}_R \subseteq A$ on the indiscrete three-point space**: on
   `(Fin 3, ⊤)` with open sets $\{\emptyset, \mathrm{univ}\}$ and `example31Primal`, proves
   $\{0\}^{\diamond}_R = \mathrm{univ}$ and $\{0\}^{\diamond}_R \not\subseteq \{0\}$, and combines
   both directions to show that neither $A \subseteq A^{\diamond}_R$ nor
   $A^{\diamond}_R \subseteq A$ holds in general.
3. **Failure of binary-intersection preservation**: constructs
   `Papers.arxiv_2402_08572.example33Topology` with open sets
   $\{\emptyset, \{0\}, \{2\}, \{0, 2\}, \mathrm{univ}\}$ and
   `Papers.arxiv_2402_08572.example33Primal` ($\mathcal{P} = \{\emptyset, \{0\}, \{1\}, \{2\},
   \{0, 1\}, \{0, 2\}\}$), evaluates $\{1\}^{\diamond}_R = \{1\}$, $\{2\}^{\diamond}_R = \{1, 2\}$,
   and $(\{1\} \cap \{2\})^{\diamond}_R = \emptyset$, and shows
   $\{1\}^{\diamond}_R \cap \{2\}^{\diamond}_R = \{1\} \not\subseteq
   (\{1\} \cap \{2\})^{\diamond}_R$.

## Main declarations

- `Papers.arxiv_2402_08572.example31Topology`,
  `Papers.arxiv_2402_08572.isOpen_example31Topology_iff`,
  `Papers.arxiv_2402_08572.setOf_isOpen_example31Topology`: the six-open-set topology on `Fin 3`.
- `Papers.arxiv_2402_08572.example31Primal`,
  `Papers.arxiv_2402_08572.example31Primal_def`,
  `Papers.arxiv_2402_08572.mem_example31Primal_iff`,
  `Papers.arxiv_2402_08572.coe_example31Primal`: the primal `Primal.avoidPoint 0` on `Fin 3` with
  carrier $\{\emptyset, \{1\}, \{2\}, \{1, 2\}\}$.
- `Papers.arxiv_2402_08572.primalRegularDiamond_example31_pair_eq_empty`,
  `Papers.arxiv_2402_08572.not_subset_primalRegularDiamond_example31_pair`: evaluation
  $\{1, 2\}^{\diamond}_R = \emptyset$ and non-inclusion $\{1, 2\} \not\subseteq
  \{1, 2\}^{\diamond}_R$.
- `Papers.arxiv_2402_08572.not_isCechClosureOp_primalRegularDiamond_example31`,
  `Papers.arxiv_2402_08572.not_isKuratowskiClosureOp_primalRegularDiamond_example31`,
  `Papers.arxiv_2402_08572.exists_nontrivial_not_isCechClosureOp_primalRegularDiamond`,
  `Papers.arxiv_2402_08572.exists_nontrivial_not_isKuratowskiClosureOp_primalRegularDiamond`:
  failure of the Čech and Kuratowski closure axioms for `primalRegularDiamond`.
- `Papers.arxiv_2402_08572.setOf_isOpen_top_fin3`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_top_topology_example31Primal_singleton_zero`:
  indiscrete evaluation $\{0\}^{\diamond}_R = \mathrm{univ}$ on `(Fin 3, ⊤)`.
- `not_primalRegularDiamond_top_topology_example31Primal_singleton_zero_subset`,
  `exists_not_subset_primalRegularDiamond_and_exists_not_primalRegularDiamond_subset`
  (in `namespace Papers.arxiv_2402_08572`): combined counterexample to both inclusions
  $A \subseteq A^{\diamond}_R$ and $A^{\diamond}_R \subseteq A$.
- `Papers.arxiv_2402_08572.example33Topology`,
  `Papers.arxiv_2402_08572.isOpen_example33Topology_iff`,
  `Papers.arxiv_2402_08572.setOf_isOpen_example33Topology`: the five-open-set topology on
  `Fin 3`.
- `Papers.arxiv_2402_08572.example33Primal`,
  `Papers.arxiv_2402_08572.example33Primal_def`,
  `Papers.arxiv_2402_08572.mem_example33Primal_iff`,
  `Papers.arxiv_2402_08572.coe_example33Primal`: the primal `Primal.avoidSet {1, 2}` on `Fin 3`
  with carrier $\{\emptyset, \{0\}, \{1\}, \{2\}, \{0, 1\}, \{0, 2\}\}$.
- `Papers.arxiv_2402_08572.primalRegularDiamond_example33_singleton_one`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_example33_singleton_two`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_example33_inter_eq_empty`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_example33_singleton_one_inter_singleton_two`,
  `Papers.arxiv_2402_08572.not_inter_primalRegularDiamond_subset_example33`,
  `Papers.arxiv_2402_08572.inter_primalRegularDiamond_ne_example33`,
  `Papers.arxiv_2402_08572.exists_not_inter_primalRegularDiamond_subset`: evaluations on `{1}`
  and `{2}` and refutation of $A^{\diamond}_R \cap B^{\diamond}_R \subseteq
  (A \cap B)^{\diamond}_R$.

## Source correspondence

- **Abstract, Section 4 introductory paragraph, and Section 5 Conclusion** (`arXiv:2402.08572v1`,
  non-Kuratowski property of $(\cdot)^{\diamond}_R$):
  `not_isCechClosureOp_primalRegularDiamond_example31`,
  `not_isKuratowskiClosureOp_primalRegularDiamond_example31`,
  `exists_nontrivial_not_isCechClosureOp_primalRegularDiamond`,
  `exists_nontrivial_not_isKuratowskiClosureOp_primalRegularDiamond`.
- **Section 3** (`arXiv:2402.08572v1`):
  - Remark 3.1 (unlabelled):
    `exists_not_subset_primalRegularDiamond_and_exists_not_primalRegularDiamond_subset`.
  - Example 3.1 (unlabelled): `example31Topology`, `isOpen_example31Topology_iff`,
    `setOf_isOpen_example31Topology`, `example31Primal`, `coe_example31Primal`,
    `primalRegularDiamond_example31_pair_eq_empty`,
    `not_subset_primalRegularDiamond_example31_pair`.
  - Example 3.2 (unlabelled): `setOf_isOpen_top_fin3`,
    `primalRegularDiamond_top_topology_example31Primal_singleton_zero`,
    `not_primalRegularDiamond_top_topology_example31Primal_singleton_zero_subset`.
  - Remark 3.2 (unlabelled): `not_inter_primalRegularDiamond_subset_example33`,
    `exists_not_inter_primalRegularDiamond_subset`.
  - Example 3.3 (unlabelled): `example33Topology`, `isOpen_example33Topology_iff`,
    `setOf_isOpen_example33Topology`, `example33Primal`, `coe_example33Primal`,
    `primalRegularDiamond_example33_singleton_one`, `primalRegularDiamond_example33_singleton_two`,
    `primalRegularDiamond_example33_inter_eq_empty`,
    `primalRegularDiamond_example33_singleton_one_inter_singleton_two`,
    `not_inter_primalRegularDiamond_subset_example33`,
    `inter_primalRegularDiamond_ne_example33`.

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace

namespace Papers.arxiv_2402_08572

/-! ### Finite subset helpers on `Fin 3` -/

private lemma fin3_eq_zero_or_one_or_two (x : Fin 3) :
    x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma set_eq_iff_fin3 {U V : Set (Fin 3)} :
    U = V ↔
      ((0 : Fin 3) ∈ U ↔ (0 : Fin 3) ∈ V) ∧
        ((1 : Fin 3) ∈ U ↔ (1 : Fin 3) ∈ V) ∧
        ((2 : Fin 3) ∈ U ↔ (2 : Fin 3) ∈ V) := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ Set.ext fun x ↦ ?_⟩
  rcases fin3_eq_zero_or_one_or_two x with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private lemma set_fin3_cases (U : Set (Fin 3)) :
    U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {2} ∨
      U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = Set.univ := by
  by_cases h0 : (0 : Fin 3) ∈ U <;>
    by_cases h1 : (1 : Fin 3) ∈ U <;>
    by_cases h2 : (2 : Fin 3) ∈ U <;>
    simp [set_eq_iff_fin3, h0, h1, h2]

/-! ### First three-point counterexample and non-Kuratowski closure witnesses -/

section Example31AndNonKuratowski

private lemma mem_example31Opens_iff {U : Set (Fin 3)} :
    (U = ∅ ∨ U = {1} ∨ U = {2} ∨ U = {1, 2} ∨ U = {0, 2} ∨ U = Set.univ) ↔
      ((0 : Fin 3) ∈ U → (2 : Fin 3) ∈ U) := by
  rcases set_fin3_cases U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [set_eq_iff_fin3]

/-- The six-open-set topology
$\tau = \{\emptyset, \{1\}, \{2\}, \{1, 2\}, \{0, 2\}, \mathrm{univ}\}$ on `Fin 3`
(identifying $a, b, c$ with `0, 1, 2`). -/
@[instance_reducible]
def example31Topology : TopologicalSpace (Fin 3) where
  IsOpen U :=
    U = ∅ ∨ U = {1} ∨ U = {2} ∨ U = {1, 2} ∨ U = {0, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  isOpen_inter _ _ hU hV :=
    mem_example31Opens_iff.mpr fun ⟨h0U, h0V⟩ ↦
      ⟨mem_example31Opens_iff.mp hU h0U, mem_example31Opens_iff.mp hV h0V⟩
  isOpen_sUnion _ hS :=
    mem_example31Opens_iff.mpr fun ⟨U, hUS, h0U⟩ ↦
      ⟨U, hUS, mem_example31Opens_iff.mp (hS U hUS) h0U⟩

/-- Open-set characterization of `example31Topology`. -/
theorem isOpen_example31Topology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) example31Topology U ↔
      U = ∅ ∨ U = {1} ∨ U = {2} ∨ U = {1, 2} ∨ U = {0, 2} ∨ U = Set.univ :=
  Iff.rfl

/-- The family of open sets of `example31Topology` equals
`{∅, {1}, {2}, {1, 2}, {0, 2}, Set.univ}`. -/
theorem setOf_isOpen_example31Topology :
    {U : Set (Fin 3) | @IsOpen (Fin 3) example31Topology U} =
      {∅, {1}, {2}, {1, 2}, {0, 2}, Set.univ} := by
  ext U
  simp only [Set.mem_ofPred_eq, isOpen_example31Topology_iff, mem_insert_iff, mem_singleton_iff]

/-- The point-avoiding primal `Primal.avoidPoint 0` on `Fin 3`, consisting of all subsets of
`Fin 3` not containing `0`. -/
@[expose]
def example31Primal : Primal (Fin 3) :=
  Primal.avoidPoint 0

/-- Definitional unfolding of `example31Primal`. -/
lemma example31Primal_def : example31Primal = Primal.avoidPoint 0 :=
  rfl

/-- Membership characterization of `example31Primal`. -/
@[simp, grind =]
theorem mem_example31Primal_iff {A : Set (Fin 3)} :
    A ∈ example31Primal ↔ (0 : Fin 3) ∉ A :=
  Primal.mem_avoidPoint_iff

/-- Explicit set enumeration of `example31Primal`:
$(\mathcal{P} : \mathrm{Set}(\mathrm{Set}(\mathrm{Fin}\ 3))) =
\{\emptyset, \{1\}, \{2\}, \{1, 2\}\}$. -/
theorem coe_example31Primal :
    (example31Primal : Set (Set (Fin 3))) = {∅, {1}, {2}, {1, 2}} := by
  ext U
  rcases set_fin3_cases U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [set_eq_iff_fin3]

/-- On `(Fin 3, example31Topology)` with `example31Primal`, the regular primal diamond of `{1, 2}`
is empty. -/
theorem primalRegularDiamond_example31_pair_eq_empty :
    @primalRegularDiamond (Fin 3) example31Topology example31Primal {1, 2} = ∅ := by
  refine @primalRegularDiamond_eq_empty_of_compl_notMem (Fin 3) example31Topology
    example31Primal {1, 2} ?_
  rw [mem_example31Primal_iff, mem_compl_iff, not_not]
  simp

/-- On `(Fin 3, example31Topology)` with `example31Primal`, the subset `{1, 2}` is not contained in
its regular primal diamond `{1, 2} ^ ⋄_R`. -/
theorem not_subset_primalRegularDiamond_example31_pair :
    ¬ ({1, 2} : Set (Fin 3)) ⊆
        @primalRegularDiamond (Fin 3) example31Topology example31Primal {1, 2} := by
  rw [primalRegularDiamond_example31_pair_eq_empty]
  intro h
  exact notMem_empty (1 : Fin 3) (h (by simp))

/-- On `(Fin 3, example31Topology)` with `example31Primal`, the operator
`primalRegularDiamond example31Primal` is not a Čech closure operator because extensivity fails on
`{1, 2}`. -/
theorem not_isCechClosureOp_primalRegularDiamond_example31 :
    ¬ IsCechClosureOp (@primalRegularDiamond (Fin 3) example31Topology example31Primal) :=
  fun h ↦ not_subset_primalRegularDiamond_example31_pair (h.subset {1, 2})

/-- On `(Fin 3, example31Topology)` with `example31Primal`, the operator
`primalRegularDiamond example31Primal` is not a Kuratowski closure operator. -/
theorem not_isKuratowskiClosureOp_primalRegularDiamond_example31 :
    ¬ IsKuratowskiClosureOp (@primalRegularDiamond (Fin 3) example31Topology example31Primal) :=
  fun h ↦ not_isCechClosureOp_primalRegularDiamond_example31 h.isCechClosureOp

/-- There exists a nontrivial primal topological space `(X, t, P)` on which the regular primal
diamond operator `primalRegularDiamond P` fails to be a Čech closure operator. -/
theorem exists_nontrivial_not_isCechClosureOp_primalRegularDiamond :
    ∃ (X : Type) (t : TopologicalSpace X) (P : Primal X),
      Nontrivial X ∧ ¬ IsCechClosureOp (@primalRegularDiamond X t P) :=
  ⟨Fin 3, example31Topology, example31Primal, inferInstance,
    not_isCechClosureOp_primalRegularDiamond_example31⟩

/-- There exists a nontrivial primal topological space `(X, t, P)` on which the regular primal
diamond operator `primalRegularDiamond P` fails to be a Kuratowski closure operator. -/
theorem exists_nontrivial_not_isKuratowskiClosureOp_primalRegularDiamond :
    ∃ (X : Type) (t : TopologicalSpace X) (P : Primal X),
      Nontrivial X ∧ ¬ IsKuratowskiClosureOp (@primalRegularDiamond X t P) :=
  ⟨Fin 3, example31Topology, example31Primal, inferInstance,
    not_isKuratowskiClosureOp_primalRegularDiamond_example31⟩

end Example31AndNonKuratowski

/-! ### Indiscrete three-point counterexample and incomparability with identity -/

section Example32AndRemark31

/-- In the indiscrete topology `⊤` on `Fin 3`, the open sets are precisely `∅` and `Set.univ`. -/
theorem setOf_isOpen_top_fin3 :
    {U : Set (Fin 3) | @IsOpen (Fin 3) ⊤ U} = {∅, Set.univ} := by
  ext U
  simp [TopologicalSpace.isOpen_top_iff]

/-- On `(Fin 3, ⊤)` equipped with `example31Primal`, the regular primal diamond of `{0}` equals the
whole space `Set.univ`. -/
theorem primalRegularDiamond_top_topology_example31Primal_singleton_zero :
    @primalRegularDiamond (Fin 3) ⊤ example31Primal {0} = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [@mem_primalRegularDiamond_iff (Fin 3) ⊤]
  intro U hU hxU
  have hUo : @IsOpen (Fin 3) ⊤ U := @IsRegularOpen.isOpen (Fin 3) ⊤ U hU
  rcases (TopologicalSpace.isOpen_top_iff U).mp hUo with rfl | rfl
  · exact False.elim hxU
  · simp [mem_example31Primal_iff]

/-- On `(Fin 3, ⊤)` equipped with `example31Primal`, the regular primal diamond of `{0}` is not
contained in `{0}`. -/
theorem not_primalRegularDiamond_top_topology_example31Primal_singleton_zero_subset :
    ¬ @primalRegularDiamond (Fin 3) ⊤ example31Primal {0} ⊆ {0} := by
  rw [primalRegularDiamond_top_topology_example31Primal_singleton_zero]
  intro h
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (mem_univ 1)
  simp at h1

/-- Neither $A \subseteq A^{\diamond}_R$ nor $A^{\diamond}_R \subseteq A$ holds for all primal
topological spaces `(X, t, P)` and subsets $A \subseteq X$. -/
theorem exists_not_subset_primalRegularDiamond_and_exists_not_primalRegularDiamond_subset :
    (∃ (X : Type) (t : TopologicalSpace X) (P : Primal X) (A : Set X),
      ¬ A ⊆ @primalRegularDiamond X t P A) ∧
    (∃ (X : Type) (t : TopologicalSpace X) (P : Primal X) (A : Set X),
      ¬ @primalRegularDiamond X t P A ⊆ A) :=
  ⟨⟨Fin 3, example31Topology, example31Primal, {1, 2},
      not_subset_primalRegularDiamond_example31_pair⟩,
    ⟨Fin 3, ⊤, example31Primal, {0},
      not_primalRegularDiamond_top_topology_example31Primal_singleton_zero_subset⟩⟩

end Example32AndRemark31

/-! ### Intersection non-preservation counterexample -/

section Example33AndRemark32

private lemma mem_example33Opens_iff {U : Set (Fin 3)} :
    (U = ∅ ∨ U = {0} ∨ U = {2} ∨ U = {0, 2} ∨ U = Set.univ) ↔
      ((1 : Fin 3) ∈ U → U = Set.univ) := by
  rcases set_fin3_cases U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [set_eq_iff_fin3]

/-- The five-open-set topology $\tau = \{\emptyset, \{0\}, \{2\}, \{0, 2\}, \mathrm{univ}\}$ on
`Fin 3` (identifying $a, b, c$ with `0, 1, 2`). -/
@[instance_reducible]
def example33Topology : TopologicalSpace (Fin 3) where
  IsOpen U :=
    U = ∅ ∨ U = {0} ∨ U = {2} ∨ U = {0, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter U V hU hV :=
    mem_example33Opens_iff.mpr fun ⟨h1U, h1V⟩ ↦ by
      rw [mem_example33Opens_iff.mp hU h1U, mem_example33Opens_iff.mp hV h1V, univ_inter]
  isOpen_sUnion S hS :=
    mem_example33Opens_iff.mpr fun ⟨U, hUS, h1U⟩ ↦
      univ_subset_iff.mp ((mem_example33Opens_iff.mp (hS U hUS) h1U) ▸ subset_sUnion_of_mem hUS)

/-- Open-set characterization of `example33Topology`. -/
theorem isOpen_example33Topology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) example33Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {2} ∨ U = {0, 2} ∨ U = Set.univ :=
  Iff.rfl

/-- The family of open sets of `example33Topology` equals
`{∅, {0}, {2}, {0, 2}, Set.univ}`. -/
theorem setOf_isOpen_example33Topology :
    {U : Set (Fin 3) | @IsOpen (Fin 3) example33Topology U} =
      {∅, {0}, {2}, {0, 2}, Set.univ} := by
  ext U
  simp only [Set.mem_ofPred_eq, isOpen_example33Topology_iff, mem_insert_iff, mem_singleton_iff]

/-- The set-avoiding primal `Primal.avoidSet {1, 2}` on `Fin 3`, consisting of all subsets of
`Fin 3` that do not contain `{1, 2}`. -/
@[expose]
def example33Primal : Primal (Fin 3) :=
  Primal.avoidSet {1, 2}

/-- Definitional unfolding of `example33Primal`. -/
lemma example33Primal_def : example33Primal = Primal.avoidSet {1, 2} :=
  rfl

/-- Membership characterization of `example33Primal`. -/
@[simp, grind =]
theorem mem_example33Primal_iff {A : Set (Fin 3)} :
    A ∈ example33Primal ↔ ¬ ({1, 2} : Set (Fin 3)) ⊆ A :=
  Primal.mem_avoidSet_iff

/-- Explicit set enumeration of `example33Primal`:
$(\mathcal{P} : \mathrm{Set}(\mathrm{Set}(\mathrm{Fin}\ 3))) =
\{\emptyset, \{0\}, \{1\}, \{2\}, \{0, 1\}, \{0, 2\}\}$. -/
theorem coe_example33Primal :
    (example33Primal : Set (Set (Fin 3))) = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}} := by
  ext U
  have hsub : ({1, 2} : Set (Fin 3)) ⊆ U ↔ (1 : Fin 3) ∈ U ∧ (2 : Fin 3) ∈ U := by
    simp [insert_subset_iff]
  rw [SetLike.mem_coe, mem_example33Primal_iff, hsub]
  rcases set_fin3_cases U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [set_eq_iff_fin3]

private lemma isRegularOpen_example33_singleton_of_ne_one (i : Fin 3) (hi : i ≠ 1) :
    @IsRegularOpen (Fin 3) example33Topology {i} := by
  let _ : TopologicalSpace (Fin 3) := example33Topology
  have hi_open : IsOpen ({i} : Set (Fin 3)) :=
    mem_example33Opens_iff.mpr fun h1 ↦ False.elim (hi (mem_singleton_iff.mp h1).symm)
  have hcl_closed : IsClosed ({i, 1} : Set (Fin 3)) := by
    rw [← isOpen_compl_iff]
    exact mem_example33Opens_iff.mpr fun h1 ↦ False.elim (h1 (mem_insert_of_mem i rfl))
  have hne_univ : ({i, 1} : Set (Fin 3)) ≠ Set.univ := by
    rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl
    · intro h
      have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h.symm ▸ mem_univ 2
      simp at h2
    · exact False.elim (hi rfl)
    · intro h
      have h0 : (0 : Fin 3) ∈ ({2, 1} : Set (Fin 3)) := h.symm ▸ mem_univ 0
      simp at h0
  rw [isRegularOpen_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) hi_open.subset_interior_closure
  have hsub : interior (closure ({i} : Set (Fin 3))) ⊆ {i, 1} :=
    interior_subset.trans (closure_minimal (singleton_subset_iff.mpr (mem_insert i {1})) hcl_closed)
  have h1_not : (1 : Fin 3) ∉ interior (closure ({i} : Set (Fin 3))) := fun h1 ↦ by
    have heq := mem_example33Opens_iff.mp (isOpen_example33Topology_iff.mp isOpen_interior) h1
    exact hne_univ (univ_subset_iff.mp (heq ▸ hsub))
  rcases hsub hx with rfl | hx1
  · rfl
  · exact False.elim (h1_not (mem_singleton_iff.mp hx1 ▸ hx))

private lemma notMem_primalRegularDiamond_example33_of_ne (i j : Fin 3) (hi : i ≠ 1)
    (hij : i ≠ j) :
    i ∉ @primalRegularDiamond (Fin 3) example33Topology example33Primal {j} := by
  rw [@notMem_primalRegularDiamond_iff (Fin 3) example33Topology]
  refine ⟨{i}, isRegularOpen_example33_singleton_of_ne_one i hi, rfl, ?_⟩
  have huniv : ({j} : Set (Fin 3))ᶜ ∪ ({i} : Set (Fin 3))ᶜ = Set.univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    exact by_cases (fun hxj : x = j ↦ Or.inr (hxj ▸ hij.symm)) Or.inl
  rw [huniv]
  exact example33Primal.univ_notMem

private lemma one_mem_primalRegularDiamond_example33_of_mem_pair (j : Fin 3)
    (hj : j ∈ ({1, 2} : Set (Fin 3))) :
    (1 : Fin 3) ∈ @primalRegularDiamond (Fin 3) example33Topology example33Primal {j} := by
  rw [@mem_primalRegularDiamond_iff (Fin 3) example33Topology]
  intro U hU h1U
  have hU_univ : U = Set.univ :=
    mem_example33Opens_iff.mp (@IsRegularOpen.isOpen (Fin 3) example33Topology U hU) h1U
  rw [hU_univ, compl_univ, union_empty, mem_example33Primal_iff]
  exact fun hsub ↦ hsub hj rfl

private lemma mem_primalRegularDiamond_example33_self_of_mem_pair (j : Fin 3)
    (hj : j ∈ ({1, 2} : Set (Fin 3))) :
    j ∈ @primalRegularDiamond (Fin 3) example33Topology example33Primal {j} := by
  rw [@mem_primalRegularDiamond_iff (Fin 3) example33Topology]
  intro U _ hjU
  rw [mem_example33Primal_iff]
  intro hsub
  rcases hsub hj with hjc | hUc
  · exact hjc rfl
  · exact hUc hjU

/-- On `(Fin 3, example33Topology)` with `example33Primal`, `{1} ^ ⋄_R = {1}`. -/
theorem primalRegularDiamond_example33_singleton_one :
    @primalRegularDiamond (Fin 3) example33Topology example33Primal {1} = {1} := by
  rw [set_eq_iff_fin3]
  refine ⟨⟨fun h ↦ False.elim (notMem_primalRegularDiamond_example33_of_ne 0 1
      (by decide) (by decide) h), by simp⟩,
    ⟨fun _ ↦ rfl, fun _ ↦ one_mem_primalRegularDiamond_example33_of_mem_pair 1 (by simp)⟩,
    ⟨fun h ↦ False.elim (notMem_primalRegularDiamond_example33_of_ne 2 1
      (by decide) (by decide) h), by simp⟩⟩

/-- On `(Fin 3, example33Topology)` with `example33Primal`, `{2} ^ ⋄_R = {1, 2}`. -/
theorem primalRegularDiamond_example33_singleton_two :
    @primalRegularDiamond (Fin 3) example33Topology example33Primal {2} = {1, 2} := by
  rw [set_eq_iff_fin3]
  refine ⟨⟨fun h ↦ False.elim (notMem_primalRegularDiamond_example33_of_ne 0 2
      (by decide) (by decide) h), by simp⟩,
    ⟨fun _ ↦ by simp, fun _ ↦ one_mem_primalRegularDiamond_example33_of_mem_pair 2 (by simp)⟩,
    ⟨fun _ ↦ by simp,
      fun _ ↦ mem_primalRegularDiamond_example33_self_of_mem_pair 2 (by simp)⟩⟩

/-- On `(Fin 3, example33Topology)` with `example33Primal`, `({1} ∩ {2}) ^ ⋄_R = ∅`. -/
theorem primalRegularDiamond_example33_inter_eq_empty :
    @primalRegularDiamond (Fin 3) example33Topology example33Primal ({1} ∩ {2}) = ∅ := by
  have hinter : (({1} : Set (Fin 3)) ∩ {2}) = ∅ := by
    ext x
    simp
  rw [hinter]
  exact @primalRegularDiamond_empty (Fin 3) example33Topology example33Primal

/-- On `(Fin 3, example33Topology)` with `example33Primal`,
`{1} ^ ⋄_R ∩ {2} ^ ⋄_R = {1}`. -/
theorem primalRegularDiamond_example33_singleton_one_inter_singleton_two :
    @primalRegularDiamond (Fin 3) example33Topology example33Primal {1} ∩
        @primalRegularDiamond (Fin 3) example33Topology example33Primal {2} =
      {1} := by
  rw [primalRegularDiamond_example33_singleton_one, primalRegularDiamond_example33_singleton_two]
  ext x
  simp

/-- On `(Fin 3, example33Topology)` with `example33Primal`, the reverse intersection inclusion
`{1} ^ ⋄_R ∩ {2} ^ ⋄_R ⊆ ({1} ∩ {2}) ^ ⋄_R` does not hold. -/
theorem not_inter_primalRegularDiamond_subset_example33 :
    ¬ (@primalRegularDiamond (Fin 3) example33Topology example33Primal {1} ∩
          @primalRegularDiamond (Fin 3) example33Topology example33Primal {2} ⊆
        @primalRegularDiamond (Fin 3) example33Topology example33Primal ({1} ∩ {2})) := by
  rw [primalRegularDiamond_example33_singleton_one_inter_singleton_two,
    primalRegularDiamond_example33_inter_eq_empty]
  intro h
  exact notMem_empty (1 : Fin 3) (h rfl)

/-- On `(Fin 3, example33Topology)` with `example33Primal`,
`{1} ^ ⋄_R ∩ {2} ^ ⋄_R ≠ ({1} ∩ {2}) ^ ⋄_R`. -/
theorem inter_primalRegularDiamond_ne_example33 :
    @primalRegularDiamond (Fin 3) example33Topology example33Primal {1} ∩
        @primalRegularDiamond (Fin 3) example33Topology example33Primal {2} ≠
      @primalRegularDiamond (Fin 3) example33Topology example33Primal ({1} ∩ {2}) :=
  fun heq ↦ not_inter_primalRegularDiamond_subset_example33 heq.subset

/-- The inclusion $A^{\diamond}_R \cap B^{\diamond}_R \subseteq (A \cap B)^{\diamond}_R$ does not
hold for all primal topological spaces `(X, t, P)` and subsets $A, B \subseteq X$. -/
theorem exists_not_inter_primalRegularDiamond_subset :
    ∃ (X : Type) (t : TopologicalSpace X) (P : Primal X) (A B : Set X),
      ¬ (@primalRegularDiamond X t P A ∩ @primalRegularDiamond X t P B ⊆
          @primalRegularDiamond X t P (A ∩ B)) :=
  ⟨Fin 3, example33Topology, example33Primal, {1}, {2},
    not_inter_primalRegularDiamond_subset_example33⟩

end Example33AndRemark32

end Papers.arxiv_2402_08572
