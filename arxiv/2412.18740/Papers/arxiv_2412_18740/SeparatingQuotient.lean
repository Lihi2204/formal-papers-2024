module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory H. Colbert, "Chain Conditions and
   Optimal Elements in Generalized Union-Closed Families of Sets", arXiv:2412.18740,
   https://arxiv.org/abs/2412.18740, DOI: https://doi.org/10.1007/s11083-025-09717-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18740.Basic

/-!
# Separating Quotient of a Family of Sets

This module formalizes the separating quotient reduction from Section 3.4 of Cory H. Colbert,
*Chain Conditions and Optimal Elements in Generalized Union-Closed Families of Sets*
(`arXiv:2412.18740`).

Given any family of sets $\mathcal{F} \subseteq \mathcal{P}(\alpha)$ with universe
$U_{\mathcal{F}} = \bigcup_{A \in \mathcal{F}} A$, two points $x, y \in U_{\mathcal{F}}$ are
declared equivalent ($x \sim y$) when $\mathcal{F}_x = \mathcal{F}_y$. Writing
$V = U_{\mathcal{F}} / {\sim}$ (`Papers.arxiv_2412_18740.SeparatingCarrier`) with quotient
projection $[\cdot] : U_{\mathcal{F}} \to V$ (`Papers.arxiv_2412_18740.separatingQuotMap`),
each set $A \subseteq \alpha$ induces $[A] = \{[x] : x \in U_{\mathcal{F}} \cap A\} \subseteq V$
(`Papers.arxiv_2412_18740.separatingQuotSet`), and $\mathcal{F}$ induces the quotient family
$\mathcal{S} = \{[A] : A \in \mathcal{F}\}$ (`Papers.arxiv_2412_18740.separatingQuotFamily`).

All constructions and transfer results hold for an arbitrary family $\mathcal{F} :
\mathrm{Set}(\mathrm{Set}\,\alpha)$ without assuming union-closure in advance:
- For $A \in \mathcal{F}$ and $x \in U_{\mathcal{F}}$, $[x] \in [A] \iff x \in A$, so
  $\mathcal{S}_{[x]} = [\mathcal{F}_x]$ and $\mathcal{S}_{[x]}^c = [\mathcal{F}_x^c]$.
- $\mathcal{S}$ has universe $V$, is separating, and is order-isomorphic to $\mathcal{F}$ via
  $A \mapsto [A]$ (`Papers.arxiv_2412_18740.separatingQuotOrderIso`), preserving Krull
  dimension as well as the descending and ascending chain conditions.
- $A \mapsto [A]$ commutes with arbitrary unions of subsets of $\alpha$ and with arbitrary
  intersections of members of $\mathcal{F}$, transferring finite, countable, and arbitrary
  union-closure as well as intersection-closure between $\mathcal{F}$ and $\mathcal{S}$.
- Abundance and optimality of elements transfer equivalently along $x \mapsto [x]$ between
  $\mathcal{F}$ and $\mathcal{S}$.

## Main declarations

- `Papers.arxiv_2412_18740.separatingSetoid`, `Papers.arxiv_2412_18740.SeparatingCarrier`,
  `Papers.arxiv_2412_18740.separatingQuotMap`: the equivalence relation
  $x \sim y \iff \mathcal{F}_x = \mathcal{F}_y$ on `⋃₀ ℱ`, its quotient type
  $V = U_{\mathcal{F}} / {\sim}$, and the surjective quotient map $[\cdot] : \bigcup_0 \mathcal{F}
  \to V$.
- `Papers.arxiv_2412_18740.separatingQuotSet`,
  `Papers.arxiv_2412_18740.separatingQuotMap_mem_separatingQuotSet_iff`,
  `Papers.arxiv_2412_18740.separatingQuotFamily`: induced quotient sets $[A] \subseteq V$, exact
  membership saturation for $A \in \mathcal{F}$, and the quotient family
  $\mathcal{S} = \{[A] : A \in \mathcal{F}\}$.
- `Papers.arxiv_2412_18740.containingSubfamily_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.avoidingSubfamily_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.isSeparatingFamily_separatingQuotFamily`: images of $\mathcal{F}_x$
  and $\mathcal{F}_x^c$ and the separating property of $\mathcal{S}$.
- `Papers.arxiv_2412_18740.separatingQuotSet_subset_iff`,
  `Papers.arxiv_2412_18740.separatingQuotSet_injOn`,
  `Papers.arxiv_2412_18740.separatingQuotOrderIso`,
  `Papers.arxiv_2412_18740.krullDim_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.wellFoundedLT_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.wellFoundedGT_separatingQuotFamily_iff`: the poset isomorphism
  $(\mathcal{F}, \subseteq) \simeq_o (\mathcal{S}, \subseteq)$ and invariance of dimension and
  chain conditions.
- `Papers.arxiv_2412_18740.separatingQuotSet_iUnion`,
  `Papers.arxiv_2412_18740.separatingQuotSet_sUnion_eq`,
  `Papers.arxiv_2412_18740.separatingQuotSet_iInter`,
  `Papers.arxiv_2412_18740.separatingQuotSet_sInter`,
  `Papers.arxiv_2412_18740.isUnionClosed_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.isCountablyUnionClosed_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.isArbitrarilyUnionClosed_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.forall_inter_mem_separatingQuotFamily_iff`: preservation of unions,
  intersections, and closure properties.
- `Papers.arxiv_2412_18740.isAbundant_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.exists_isAbundant_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.isOptimal_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.exists_isOptimal_separatingQuotFamily_iff`: equivalence of elementwise
  and existential abundance and optimality between $\mathcal{F}$ and $\mathcal{S}$.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 3.4 `\label{separatingSection}`
  (line 274): `Papers.arxiv_2412_18740.separatingSetoid`,
  `Papers.arxiv_2412_18740.SeparatingCarrier`, `Papers.arxiv_2412_18740.separatingQuotMap`,
  `Papers.arxiv_2412_18740.separatingQuotSet`, `Papers.arxiv_2412_18740.separatingQuotFamily`,
  `Papers.arxiv_2412_18740.sUnion_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.isSeparatingFamily_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.separatingQuotSet_subset_iff`,
  `Papers.arxiv_2412_18740.separatingQuotSet_injOn`,
  `Papers.arxiv_2412_18740.separatingQuotOrderIso`,
  `Papers.arxiv_2412_18740.krullDim_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.wellFoundedLT_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.wellFoundedGT_separatingQuotFamily_iff`.
- Section 3.4 `\label{separatingSection}` (lines 278–279):
  `Papers.arxiv_2412_18740.separatingQuotSet_iUnion`,
  `Papers.arxiv_2412_18740.separatingQuotSet_sUnion_eq`,
  `Papers.arxiv_2412_18740.separatingQuotSet_iInter`,
  `Papers.arxiv_2412_18740.separatingQuotSet_sInter`,
  `Papers.arxiv_2412_18740.isUnionClosed_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.isCountablyUnionClosed_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.isArbitrarilyUnionClosed_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.forall_inter_mem_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.forall_sInter_mem_separatingQuotFamily_iff`.
- Section 3.4 `\label{separatingSection}` (lines 280–282):
  `Papers.arxiv_2412_18740.separatingQuotMap_mem_separatingQuotSet_iff`,
  `Papers.arxiv_2412_18740.containingSubfamily_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.avoidingSubfamily_separatingQuotFamily`,
  `Papers.arxiv_2412_18740.isAbundant_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.exists_isAbundant_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.isOptimal_separatingQuotFamily_iff`,
  `Papers.arxiv_2412_18740.exists_isOptimal_separatingQuotFamily_iff`.

## Formalization Notes

None. (Section 3.4 introduces $\mathcal{F}$ as union-closed at the start of the subsection, but
none of the constructions or proofs in Section 3.4 invoke union-closure until transferring closure
properties; all results here are stated for arbitrary set families $\mathcal{F}$.)
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

section SeparatingQuotient

variable {α : Type u} {ℱ : Set (Set α)}

/-! ### Equivalence relation and quotient universe -/

/-- The equivalence relation on the universe `⋃₀ ℱ` of a set family `ℱ` identifying two elements
`x, y : ⋃₀ ℱ` whenever they belong to the exact same members of `ℱ`
(`containingSubfamily ℱ x.1 = containingSubfamily ℱ y.1`). -/
def separatingSetoid (ℱ : Set (Set α)) : Setoid (⋃₀ ℱ) :=
  Setoid.ker fun x : ⋃₀ ℱ ↦ containingSubfamily ℱ x.1

theorem separatingSetoid_def (ℱ : Set (Set α)) :
    separatingSetoid ℱ = Setoid.ker fun x : ⋃₀ ℱ ↦ containingSubfamily ℱ x.1 := by
  rfl

@[simp, grind =]
theorem separatingSetoid_rel {x y : ⋃₀ ℱ} :
    separatingSetoid ℱ x y ↔ containingSubfamily ℱ x.1 = containingSubfamily ℱ y.1 :=
  Iff.rfl

/-- The quotient universe $V = U_{\mathcal{F}} / {\sim}$ of `⋃₀ ℱ` modulo
`separatingSetoid ℱ`. -/
abbrev SeparatingCarrier (ℱ : Set (Set α)) : Type u :=
  Quotient (separatingSetoid ℱ)

/-- The canonical quotient projection $[\cdot] : \bigcup_0 \mathcal{F} \to V$ onto
`SeparatingCarrier ℱ`. -/
def separatingQuotMap (ℱ : Set (Set α)) (x : ⋃₀ ℱ) : SeparatingCarrier ℱ :=
  Quotient.mk (separatingSetoid ℱ) x

theorem separatingQuotMap_def (ℱ : Set (Set α)) (x : ⋃₀ ℱ) :
    separatingQuotMap ℱ x = Quotient.mk (separatingSetoid ℱ) x := by
  rfl

/-- The quotient projection `separatingQuotMap ℱ` onto `SeparatingCarrier ℱ` is surjective. -/
theorem separatingQuotMap_surjective : Function.Surjective (separatingQuotMap ℱ) :=
  Quotient.mk_surjective

@[simp, grind =]
theorem separatingQuotMap_eq_iff {x y : ⋃₀ ℱ} :
    separatingQuotMap ℱ x = separatingQuotMap ℱ y ↔
      containingSubfamily ℱ x.1 = containingSubfamily ℱ y.1 :=
  Quotient.eq

/-! ### Induced quotient sets and quotient family -/

/-- The quotient image $[A] = \{[x] : x \in U_{\mathcal{F}} \cap A\} \subseteq V$ of a set
`A : Set α` in `SeparatingCarrier ℱ`. -/
def separatingQuotSet (ℱ : Set (Set α)) (A : Set α) : Set (SeparatingCarrier ℱ) :=
  {v | ∃ x : ⋃₀ ℱ, (x : α) ∈ A ∧ separatingQuotMap ℱ x = v}

theorem separatingQuotSet_def (ℱ : Set (Set α)) (A : Set α) :
    separatingQuotSet ℱ A = {v | ∃ x : ⋃₀ ℱ, (x : α) ∈ A ∧ separatingQuotMap ℱ x = v} := by
  rfl

@[grind =]
theorem mem_separatingQuotSet_iff {A : Set α} {v : SeparatingCarrier ℱ} :
    v ∈ separatingQuotSet ℱ A ↔ ∃ x : ⋃₀ ℱ, (x : α) ∈ A ∧ separatingQuotMap ℱ x = v :=
  Iff.rfl

/-- The induced set map `separatingQuotSet ℱ` is monotone with respect to inclusion. -/
theorem separatingQuotSet_mono {A B : Set α} (hAB : A ⊆ B) :
    separatingQuotSet ℱ A ⊆ separatingQuotSet ℱ B := by
  rintro _ ⟨x, hxA, rfl⟩
  exact ⟨x, hAB hxA, rfl⟩

@[simp]
theorem separatingQuotSet_empty : separatingQuotSet ℱ ∅ = ∅ := by
  ext v
  simp [mem_separatingQuotSet_iff]

@[simp]
theorem separatingQuotSet_univ : separatingQuotSet ℱ Set.univ = Set.univ := by
  ext v
  obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨x, mem_univ _, rfl⟩⟩

@[simp]
theorem separatingQuotSet_sUnion : separatingQuotSet ℱ (⋃₀ ℱ) = Set.univ := by
  ext v
  obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨x, x.2, rfl⟩⟩

/-- Membership saturation for members of `ℱ`: for `A ∈ ℱ` and `x : ⋃₀ ℱ`, `[x] ∈ [A]` holds if and
only if `(x : α) ∈ A`. -/
@[simp, grind =]
theorem separatingQuotMap_mem_separatingQuotSet_iff {A : Set α} (hA : A ∈ ℱ) (x : ⋃₀ ℱ) :
    separatingQuotMap ℱ x ∈ separatingQuotSet ℱ A ↔ (x : α) ∈ A := by
  refine ⟨fun ⟨y, hyA, hyx⟩ ↦ ?_, fun hxA ↦ ⟨x, hxA, rfl⟩⟩
  rw [separatingQuotMap_eq_iff] at hyx
  have hmem : A ∈ containingSubfamily ℱ y.1 := mem_containingSubfamily.mpr ⟨hA, hyA⟩
  rw [hyx] at hmem
  exact (mem_containingSubfamily.mp hmem).2

@[simp]
theorem separatingQuotSet_image_preimage (T : Set (SeparatingCarrier ℱ)) :
    separatingQuotSet ℱ (Subtype.val '' (separatingQuotMap ℱ ⁻¹' T)) = T := by
  ext v
  obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  constructor
  · rintro ⟨y, hy, hyx⟩
    rcases hy with ⟨z, hzT, hzy⟩
    have hzx : z = y := Subtype.ext hzy
    rw [← hyx, ← hzx]
    exact hzT
  · intro hxT
    exact ⟨x, ⟨x, hxT, rfl⟩, rfl⟩

/-- The quotient set family $\mathcal{S} = \{[A] : A \in \mathcal{F}\}$ on
`SeparatingCarrier ℱ`. -/
def separatingQuotFamily (ℱ : Set (Set α)) : Set (Set (SeparatingCarrier ℱ)) :=
  separatingQuotSet ℱ '' ℱ

theorem separatingQuotFamily_def (ℱ : Set (Set α)) :
    separatingQuotFamily ℱ = separatingQuotSet ℱ '' ℱ := by
  rfl

@[simp, grind =]
theorem mem_separatingQuotFamily {S : Set (SeparatingCarrier ℱ)} :
    S ∈ separatingQuotFamily ℱ ↔ ∃ A ∈ ℱ, separatingQuotSet ℱ A = S :=
  Iff.rfl

/-- For every `A ∈ ℱ`, `[A]` belongs to `separatingQuotFamily ℱ`. -/
theorem separatingQuotSet_mem_separatingQuotFamily {A : Set α} (hA : A ∈ ℱ) :
    separatingQuotSet ℱ A ∈ separatingQuotFamily ℱ :=
  mem_image_of_mem _ hA

/-- The universe `⋃₀ separatingQuotFamily ℱ` of the quotient family equals the entire quotient
carrier `Set.univ`. -/
@[simp]
theorem sUnion_separatingQuotFamily : ⋃₀ separatingQuotFamily ℱ = Set.univ := by
  ext v
  obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp x.2
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦
    mem_sUnion.mpr ⟨separatingQuotSet ℱ A, separatingQuotSet_mem_separatingQuotFamily hA,
      ⟨x, hxA, rfl⟩⟩⟩

/-- The empty set belongs to `separatingQuotFamily ℱ` if and only if `∅ ∈ ℱ`. -/
@[grind =]
theorem empty_mem_separatingQuotFamily_iff : ∅ ∈ separatingQuotFamily ℱ ↔ ∅ ∈ ℱ := by
  refine ⟨fun ⟨A, hA, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hA_empty : A = ∅ := by
      ext a
      refine ⟨fun haA ↦ ?_, False.elim⟩
      have haU : a ∈ ⋃₀ ℱ := mem_sUnion.mpr ⟨A, hA, haA⟩
      have hmem : separatingQuotMap ℱ ⟨a, haU⟩ ∈ (∅ : Set (SeparatingCarrier ℱ)) :=
        hEq ▸ ⟨⟨a, haU⟩, haA, rfl⟩
      exact hmem
    rwa [← hA_empty]
  · rw [← separatingQuotSet_empty (ℱ := ℱ)]
    exact separatingQuotSet_mem_separatingQuotFamily h

/-- The full carrier `Set.univ` belongs to `separatingQuotFamily ℱ` if and only if
`⋃₀ ℱ ∈ ℱ`. -/
@[grind =]
theorem univ_mem_separatingQuotFamily_iff : Set.univ ∈ separatingQuotFamily ℱ ↔ ⋃₀ ℱ ∈ ℱ := by
  refine ⟨fun ⟨A, hA, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hAU : A = ⋃₀ ℱ := by
      refine Subset.antisymm (subset_sUnion_of_mem hA) fun a haU ↦ ?_
      have hmem : separatingQuotMap ℱ ⟨a, haU⟩ ∈ separatingQuotSet ℱ A := by
        rw [hEq]
        exact mem_univ _
      exact (separatingQuotMap_mem_separatingQuotSet_iff hA ⟨a, haU⟩).mp hmem
    rwa [← hAU]
  · rw [← separatingQuotSet_sUnion (ℱ := ℱ)]
    exact separatingQuotSet_mem_separatingQuotFamily h

@[simp]
theorem univ_separatingCarrier_nonempty_iff :
    (Set.univ : Set (SeparatingCarrier ℱ)).Nonempty ↔ (⋃₀ ℱ).Nonempty := by
  refine ⟨fun ⟨v, _⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨separatingQuotMap ℱ ⟨a, ha⟩, mem_univ _⟩⟩
  obtain ⟨x, -⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  exact ⟨x.1, x.2⟩

/-- The quotient family `separatingQuotFamily ℱ` is nontrivial if and only if `ℱ` is
nontrivial. -/
@[grind =]
theorem isNontrivialFamily_separatingQuotFamily_iff :
    IsNontrivialFamily (separatingQuotFamily ℱ) ↔ IsNontrivialFamily ℱ := by
  simp

/-! ### Separating property and poset isomorphism -/

/-- For every `x : ⋃₀ ℱ`, the containing subfamily of `separatingQuotFamily ℱ` at `[x]` is the
image under `separatingQuotSet ℱ` of `containingSubfamily ℱ x.1`. -/
theorem containingSubfamily_separatingQuotFamily (x : ⋃₀ ℱ) :
    containingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ x) =
      separatingQuotSet ℱ '' containingSubfamily ℱ x.1 := by
  ext S
  constructor
  · intro hS
    rw [mem_containingSubfamily] at hS
    rcases hS with ⟨⟨A, hA, rfl⟩, hxS⟩
    rw [separatingQuotMap_mem_separatingQuotSet_iff hA] at hxS
    exact ⟨A, mem_containingSubfamily.mpr ⟨hA, hxS⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    rw [mem_containingSubfamily] at hA ⊢
    exact ⟨separatingQuotSet_mem_separatingQuotFamily hA.1,
      (separatingQuotMap_mem_separatingQuotSet_iff hA.1 x).mpr hA.2⟩

/-- For every `x : ⋃₀ ℱ`, the avoiding subfamily of `separatingQuotFamily ℱ` at `[x]` is the image
under `separatingQuotSet ℱ` of `avoidingSubfamily ℱ x.1`. -/
theorem avoidingSubfamily_separatingQuotFamily (x : ⋃₀ ℱ) :
    avoidingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ x) =
      separatingQuotSet ℱ '' avoidingSubfamily ℱ x.1 := by
  ext S
  constructor
  · intro hS
    rw [mem_avoidingSubfamily] at hS
    rcases hS with ⟨⟨A, hA, rfl⟩, hxS⟩
    rw [separatingQuotMap_mem_separatingQuotSet_iff hA] at hxS
    exact ⟨A, mem_avoidingSubfamily.mpr ⟨hA, hxS⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    rw [mem_avoidingSubfamily] at hA ⊢
    exact ⟨separatingQuotSet_mem_separatingQuotFamily hA.1,
      mt (separatingQuotMap_mem_separatingQuotSet_iff hA.1 x).mp hA.2⟩

/-- For every family of sets `ℱ`, the quotient family `separatingQuotFamily ℱ` is separating. -/
theorem isSeparatingFamily_separatingQuotFamily (ℱ : Set (Set α)) :
    IsSeparatingFamily (separatingQuotFamily ℱ) := by
  rw [isSeparatingFamily_iff]
  intro u _ v _ huv
  obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) u
  obtain ⟨y, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  rw [separatingQuotMap_eq_iff]
  ext A
  by_cases hA : A ∈ ℱ
  · have hmem :
        separatingQuotSet ℱ A ∈
          containingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ x) ↔
        separatingQuotSet ℱ A ∈
          containingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ y) := by
      rw [huv]
    simpa only [mem_containingSubfamily, separatingQuotSet_mem_separatingQuotFamily hA, true_and,
      separatingQuotMap_mem_separatingQuotSet_iff hA, hA] using hmem
  · simp [hA]

/-- On members of `ℱ`, `separatingQuotSet ℱ` reflects and preserves set inclusion. -/
theorem separatingQuotSet_subset_iff {A B : Set α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) :
    separatingQuotSet ℱ A ⊆ separatingQuotSet ℱ B ↔ A ⊆ B := by
  refine ⟨fun hsub a haA ↦ ?_, separatingQuotSet_mono⟩
  have haU : a ∈ ⋃₀ ℱ := mem_sUnion.mpr ⟨A, hA, haA⟩
  have hmem : separatingQuotMap ℱ ⟨a, haU⟩ ∈ separatingQuotSet ℱ B :=
    hsub ⟨⟨a, haU⟩, haA, rfl⟩
  exact (separatingQuotMap_mem_separatingQuotSet_iff hB ⟨a, haU⟩).mp hmem

/-- The quotient set map `separatingQuotSet ℱ` is injective on `ℱ`. -/
theorem separatingQuotSet_injOn : Set.InjOn (separatingQuotSet ℱ) ℱ := by
  intro A hA B hB hAB
  exact Subset.antisymm
    ((separatingQuotSet_subset_iff hA hB).mp hAB.subset)
    ((separatingQuotSet_subset_iff hB hA).mp hAB.symm.subset)

theorem separatingQuotSet_eq_iff {A B : Set α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) :
    separatingQuotSet ℱ A = separatingQuotSet ℱ B ↔ A = B :=
  separatingQuotSet_injOn.eq_iff hA hB

/-- For any `A ∈ ℱ`, pulling `[A]` back along `separatingQuotMap ℱ` and projecting to `α` recovers
`A`. -/
theorem image_preimage_separatingQuotSet_eq {A : Set α} (hA : A ∈ ℱ) :
    Subtype.val '' (separatingQuotMap ℱ ⁻¹' separatingQuotSet ℱ A) = A := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (separatingQuotMap_mem_separatingQuotSet_iff hA x).mp hx
  · intro haA
    have haU : a ∈ ⋃₀ ℱ := mem_sUnion.mpr ⟨A, hA, haA⟩
    exact ⟨⟨a, haU⟩, (separatingQuotMap_mem_separatingQuotSet_iff hA ⟨a, haU⟩).mpr haA, rfl⟩

/-- The canonical order isomorphism $(\mathcal{F}, \subseteq) \simeq_o (\mathcal{S}, \subseteq)$
sending `A ∈ ℱ` to `[A] ∈ separatingQuotFamily ℱ`. -/
def separatingQuotOrderIso (ℱ : Set (Set α)) : ℱ ≃o separatingQuotFamily ℱ where
  toFun A := ⟨separatingQuotSet ℱ A.1, separatingQuotSet_mem_separatingQuotFamily A.2⟩
  invFun S :=
    ⟨Subtype.val '' (separatingQuotMap ℱ ⁻¹' S.1), by
      obtain ⟨A, hA, hEq⟩ := S.2
      rw [← hEq, image_preimage_separatingQuotSet_eq hA]
      exact hA⟩
  left_inv A := Subtype.ext (image_preimage_separatingQuotSet_eq A.2)
  right_inv S := Subtype.ext (separatingQuotSet_image_preimage S.1)
  map_rel_iff' {A B} := separatingQuotSet_subset_iff A.2 B.2

@[simp]
theorem separatingQuotOrderIso_apply (A : ℱ) :
    separatingQuotOrderIso ℱ A =
      ⟨separatingQuotSet ℱ A.1, separatingQuotSet_mem_separatingQuotFamily A.2⟩ := by
  rfl

theorem separatingQuotOrderIso_apply_coe (A : ℱ) :
    (separatingQuotOrderIso ℱ A : Set (SeparatingCarrier ℱ)) = separatingQuotSet ℱ A.1 := by
  rfl

@[simp]
theorem separatingQuotOrderIso_symm_apply_coe (S : separatingQuotFamily ℱ) :
    ((separatingQuotOrderIso ℱ).symm S : Set α) =
      Subtype.val '' (separatingQuotMap ℱ ⁻¹' S.1) := by
  rfl

theorem separatingQuotSet_separatingQuotOrderIso_symm (S : separatingQuotFamily ℱ) :
    separatingQuotSet ℱ ((separatingQuotOrderIso ℱ).symm S : Set α) = S.1 :=
  separatingQuotSet_image_preimage S.1

@[simp]
theorem separatingQuotOrderIso_symm_mk {A : Set α} (hA : A ∈ ℱ)
    (h : separatingQuotSet ℱ A ∈ separatingQuotFamily ℱ) :
    (separatingQuotOrderIso ℱ).symm ⟨separatingQuotSet ℱ A, h⟩ = ⟨A, hA⟩ :=
  ((separatingQuotOrderIso ℱ).symm_apply_eq).mpr rfl

/-- Passing from `ℱ` to its separating quotient family `separatingQuotFamily ℱ` preserves Krull
dimension. -/
@[simp]
theorem krullDim_separatingQuotFamily (ℱ : Set (Set α)) :
    Order.krullDim (separatingQuotFamily ℱ) = Order.krullDim ℱ :=
  Order.krullDim_eq_of_orderIso (separatingQuotOrderIso ℱ).symm

/-- The quotient family `separatingQuotFamily ℱ` satisfies the descending chain condition if and
only if `ℱ` does. -/
@[simp]
theorem wellFoundedLT_separatingQuotFamily_iff :
    WellFoundedLT (separatingQuotFamily ℱ) ↔ WellFoundedLT ℱ :=
  ⟨fun _ ↦ (separatingQuotOrderIso ℱ).toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (separatingQuotOrderIso ℱ).symm.toOrderEmbedding.wellFoundedLT⟩

/-- The quotient family `separatingQuotFamily ℱ` satisfies the ascending chain condition if and
only if `ℱ` does. -/
@[simp]
theorem wellFoundedGT_separatingQuotFamily_iff :
    WellFoundedGT (separatingQuotFamily ℱ) ↔ WellFoundedGT ℱ :=
  ⟨fun _ ↦ (separatingQuotOrderIso ℱ).toOrderEmbedding.wellFoundedGT,
    fun _ ↦ (separatingQuotOrderIso ℱ).symm.toOrderEmbedding.wellFoundedGT⟩

/-! ### Preservation of unions, intersections, and closure properties -/

@[simp]
theorem separatingQuotSet_union (A B : Set α) :
    separatingQuotSet ℱ (A ∪ B) = separatingQuotSet ℱ A ∪ separatingQuotSet ℱ B := by
  ext v
  simp only [mem_separatingQuotSet_iff, mem_union]
  exact ⟨fun ⟨x, hx, hv⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hv⟩) (fun h ↦ Or.inr ⟨x, h, hv⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hv⟩ ↦ ⟨x, Or.inl hx, hv⟩)
      (fun ⟨x, hx, hv⟩ ↦ ⟨x, Or.inr hx, hv⟩)⟩

/-- For any indexed collection `X : ι → Set α`, `separatingQuotSet ℱ` commutes with indexed
unions `⋃ i, X i`. -/
theorem separatingQuotSet_iUnion {ι : Sort*} (X : ι → Set α) :
    separatingQuotSet ℱ (⋃ i, X i) = ⋃ i, separatingQuotSet ℱ (X i) := by
  ext v
  simp only [mem_separatingQuotSet_iff, mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hxi⟩, hv⟩ ↦ ⟨i, x, hxi, hv⟩, fun ⟨i, x, hxi, hv⟩ ↦ ⟨x, ⟨i, hxi⟩, hv⟩⟩

/-- For any collection `S : Set (Set α)`, `separatingQuotSet ℱ (⋃₀ S)` equals
`⋃₀ (separatingQuotSet ℱ '' S)`. -/
theorem separatingQuotSet_sUnion_eq (S : Set (Set α)) :
    separatingQuotSet ℱ (⋃₀ S) = ⋃₀ (separatingQuotSet ℱ '' S) := by
  ext v
  simp only [mem_separatingQuotSet_iff, mem_sUnion, mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, ⟨A, hAS, hxA⟩, hv⟩ ↦ ⟨A, hAS, x, hxA, hv⟩,
    fun ⟨A, hAS, x, hxA, hv⟩ ↦ ⟨x, ⟨A, hAS, hxA⟩, hv⟩⟩

/-- On members of `ℱ`, `separatingQuotSet ℱ` commutes with binary intersections. -/
theorem separatingQuotSet_inter {A B : Set α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) :
    separatingQuotSet ℱ (A ∩ B) = separatingQuotSet ℱ A ∩ separatingQuotSet ℱ B := by
  ext v
  obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  refine ⟨fun hx ↦ ⟨separatingQuotSet_mono inter_subset_left hx,
      separatingQuotSet_mono inter_subset_right hx⟩, fun ⟨hxA, hxB⟩ ↦ ?_⟩
  exact ⟨x, ⟨(separatingQuotMap_mem_separatingQuotSet_iff hA x).mp hxA,
    (separatingQuotMap_mem_separatingQuotSet_iff hB x).mp hxB⟩, rfl⟩

/-- For any indexed collection `X : ι → Set α` of members of `ℱ`, `separatingQuotSet ℱ` commutes
with indexed intersections `⋂ i, X i`. -/
theorem separatingQuotSet_iInter {ι : Sort*} {X : ι → Set α} (hX : ∀ i, X i ∈ ℱ) :
    separatingQuotSet ℱ (⋂ i, X i) = ⋂ i, separatingQuotSet ℱ (X i) := by
  ext v
  obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
  refine ⟨fun hx ↦ mem_iInter.mpr fun i ↦ separatingQuotSet_mono (iInter_subset X i) hx,
    fun hx ↦ ?_⟩
  rw [mem_iInter] at hx
  exact ⟨x, mem_iInter.mpr fun i ↦
    (separatingQuotMap_mem_separatingQuotSet_iff (hX i) x).mp (hx i), rfl⟩

/-- For any subcollection `S ⊆ ℱ`, `separatingQuotSet ℱ (⋂₀ S)` equals
`⋂₀ (separatingQuotSet ℱ '' S)`. -/
theorem separatingQuotSet_sInter {S : Set (Set α)} (hS : S ⊆ ℱ) :
    separatingQuotSet ℱ (⋂₀ S) = ⋂₀ (separatingQuotSet ℱ '' S) := by
  rw [sInter_eq_iInter, sInter_image]
  simpa only [iInter_coe_set] using
    separatingQuotSet_iInter (X := fun A : S ↦ A.1) fun A ↦ hS A.2

private lemma eq_iUnion_of_separatingQuotSet_eq {ι : Sort*} {C : Set α} (hC : C ∈ ℱ)
    {X : ι → Set α} (hX : ∀ i, X i ∈ ℱ)
    (hEq : separatingQuotSet ℱ C = ⋃ i, separatingQuotSet ℱ (X i)) :
    C = ⋃ i, X i := by
  ext a
  by_cases ha : a ∈ ⋃₀ ℱ
  · have hmem : (⟨a, ha⟩ : ⋃₀ ℱ).1 ∈ C ↔
        separatingQuotMap ℱ ⟨a, ha⟩ ∈ ⋃ i, separatingQuotSet ℱ (X i) := by
      rw [← hEq, separatingQuotMap_mem_separatingQuotSet_iff hC]
    simp only [mem_iUnion] at hmem ⊢
    exact hmem.trans
      (exists_congr fun i ↦ separatingQuotMap_mem_separatingQuotSet_iff (hX i) ⟨a, ha⟩)
  · exact iff_of_false (fun haC ↦ ha (mem_sUnion.mpr ⟨C, hC, haC⟩))
      (fun ⟨_, ⟨i, rfl⟩, haX⟩ ↦ ha (mem_sUnion.mpr ⟨X i, hX i, haX⟩))

/-- The quotient family `separatingQuotFamily ℱ` is union-closed if and only if `ℱ` is
union-closed. -/
@[simp]
theorem isUnionClosed_separatingQuotFamily_iff :
    IsUnionClosed (separatingQuotFamily ℱ) ↔ IsUnionClosed ℱ := by
  rw [isUnionClosed_def, isUnionClosed_def]
  constructor
  · intro h A hA B hB
    obtain ⟨C, hC, hEq⟩ :=
      h (separatingQuotSet_mem_separatingQuotFamily hA)
        (separatingQuotSet_mem_separatingQuotFamily hB)
    have hC_eq : C = A ∪ B := by
      ext a
      by_cases ha : a ∈ ⋃₀ ℱ
      · have hmem : (⟨a, ha⟩ : ⋃₀ ℱ).1 ∈ C ↔
            separatingQuotMap ℱ ⟨a, ha⟩ ∈
              separatingQuotSet ℱ A ∪ separatingQuotSet ℱ B := by
          rw [← hEq, separatingQuotMap_mem_separatingQuotSet_iff hC]
        rw [mem_union, separatingQuotMap_mem_separatingQuotSet_iff hA,
          separatingQuotMap_mem_separatingQuotSet_iff hB] at hmem
        exact hmem
      · exact iff_of_false (fun haC ↦ ha (mem_sUnion.mpr ⟨C, hC, haC⟩))
          (fun haAB ↦ haAB.elim (fun haA ↦ ha (mem_sUnion.mpr ⟨A, hA, haA⟩))
            (fun haB ↦ ha (mem_sUnion.mpr ⟨B, hB, haB⟩)))
    exact hC_eq ▸ hC
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    rw [← separatingQuotSet_union]
    exact separatingQuotSet_mem_separatingQuotFamily (h hA hB)

/-- The quotient family `separatingQuotFamily ℱ` is countably union-closed if and only if `ℱ` is
countably union-closed. -/
@[simp]
theorem isCountablyUnionClosed_separatingQuotFamily_iff :
    IsCountablyUnionClosed (separatingQuotFamily ℱ) ↔ IsCountablyUnionClosed ℱ := by
  rw [isCountablyUnionClosed_iff_nat_iUnion, isCountablyUnionClosed_iff_nat_iUnion]
  constructor
  · intro h f hf
    obtain ⟨C, hC, hEq⟩ := h (fun n ↦ separatingQuotSet ℱ (f n))
      fun n ↦ separatingQuotSet_mem_separatingQuotFamily (hf n)
    exact eq_iUnion_of_separatingQuotSet_eq hC hf hEq ▸ hC
  · intro h g hg
    let f : ℕ → Set α := fun n ↦ ((separatingQuotOrderIso ℱ).symm ⟨g n, hg n⟩ : Set α)
    have hf : ∀ n, f n ∈ ℱ := fun n ↦ ((separatingQuotOrderIso ℱ).symm ⟨g n, hg n⟩).2
    have hEq : (⋃ n, g n) = separatingQuotSet ℱ (⋃ n, f n) := by
      rw [separatingQuotSet_iUnion]
      exact iUnion_congr fun n ↦
        (separatingQuotSet_separatingQuotOrderIso_symm ⟨g n, hg n⟩).symm
    rw [hEq]
    exact separatingQuotSet_mem_separatingQuotFamily (h f hf)

/-- The quotient family `separatingQuotFamily ℱ` is arbitrarily union-closed if and only if `ℱ` is
arbitrarily union-closed. -/
@[simp]
theorem isArbitrarilyUnionClosed_separatingQuotFamily_iff :
    IsArbitrarilyUnionClosed (separatingQuotFamily ℱ) ↔ IsArbitrarilyUnionClosed ℱ := by
  rw [isArbitrarilyUnionClosed_iff_iUnion, isArbitrarilyUnionClosed_iff_iUnion]
  constructor
  · intro h ι _ f hf
    obtain ⟨C, hC, hEq⟩ := h ι (fun i ↦ separatingQuotSet ℱ (f i))
      fun i ↦ separatingQuotSet_mem_separatingQuotFamily (hf i)
    exact eq_iUnion_of_separatingQuotSet_eq hC hf hEq ▸ hC
  · intro h ι _ g hg
    let f : ι → Set α := fun i ↦ ((separatingQuotOrderIso ℱ).symm ⟨g i, hg i⟩ : Set α)
    have hf : ∀ i, f i ∈ ℱ := fun i ↦ ((separatingQuotOrderIso ℱ).symm ⟨g i, hg i⟩).2
    have hEq : (⋃ i, g i) = separatingQuotSet ℱ (⋃ i, f i) := by
      rw [separatingQuotSet_iUnion]
      exact iUnion_congr fun i ↦
        (separatingQuotSet_separatingQuotOrderIso_symm ⟨g i, hg i⟩).symm
    rw [hEq]
    exact separatingQuotSet_mem_separatingQuotFamily (h ι f hf)

/-- Closure under binary intersections transfers equivalently between `separatingQuotFamily ℱ` and
`ℱ`. -/
theorem forall_inter_mem_separatingQuotFamily_iff :
    (∀ ⦃A⦄, A ∈ separatingQuotFamily ℱ → ∀ ⦃B⦄, B ∈ separatingQuotFamily ℱ →
        A ∩ B ∈ separatingQuotFamily ℱ) ↔
      (∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ∩ B ∈ ℱ) := by
  constructor
  · intro h A hA B hB
    obtain ⟨C, hC, hEq⟩ :=
      h (separatingQuotSet_mem_separatingQuotFamily hA)
        (separatingQuotSet_mem_separatingQuotFamily hB)
    rw [← separatingQuotSet_inter hA hB] at hEq
    have hC_eq : C = A ∩ B := by
      ext a
      by_cases ha : a ∈ ⋃₀ ℱ
      · have hmem : (⟨a, ha⟩ : ⋃₀ ℱ).1 ∈ C ↔
            separatingQuotMap ℱ ⟨a, ha⟩ ∈
              separatingQuotSet ℱ A ∩ separatingQuotSet ℱ B := by
          rw [← separatingQuotSet_inter hA hB, ← hEq,
            separatingQuotMap_mem_separatingQuotSet_iff hC]
        rw [mem_inter_iff, separatingQuotMap_mem_separatingQuotSet_iff hA,
          separatingQuotMap_mem_separatingQuotSet_iff hB] at hmem
        exact hmem
      · exact iff_of_false (fun haC ↦ ha (mem_sUnion.mpr ⟨C, hC, haC⟩))
          (fun haAB ↦ ha (mem_sUnion.mpr ⟨A, hA, haAB.1⟩))
    exact hC_eq ▸ hC
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    rw [← separatingQuotSet_inter hA hB]
    exact separatingQuotSet_mem_separatingQuotFamily (h hA hB)

/-- Closure under nonempty intersections transfers equivalently between `separatingQuotFamily ℱ`
and `ℱ`. -/
theorem forall_sInter_mem_separatingQuotFamily_iff :
    (∀ ⦃S⦄, S ⊆ separatingQuotFamily ℱ → S.Nonempty → ⋂₀ S ∈ separatingQuotFamily ℱ) ↔
      (∀ ⦃S⦄, S ⊆ ℱ → S.Nonempty → ⋂₀ S ∈ ℱ) := by
  constructor
  · intro h S hS hne
    obtain ⟨C, hC, hEq⟩ := h (image_mono hS) (hne.image _)
    rw [← separatingQuotSet_sInter hS] at hEq
    obtain ⟨A₀, hA₀⟩ := hne
    have hC_eq : C = ⋂₀ S := by
      ext a
      by_cases ha : a ∈ ⋃₀ ℱ
      · have hmem : (⟨a, ha⟩ : ⋃₀ ℱ).1 ∈ C ↔
            separatingQuotMap ℱ ⟨a, ha⟩ ∈ ⋂₀ (separatingQuotSet ℱ '' S) := by
          rw [← separatingQuotSet_sInter hS, ← hEq,
            separatingQuotMap_mem_separatingQuotSet_iff hC]
        rw [mem_sInter] at hmem
        refine hmem.trans ⟨fun hall B hB ↦
          (separatingQuotMap_mem_separatingQuotSet_iff (hS hB) ⟨a, ha⟩).mp
            (hall _ (mem_image_of_mem _ hB)), ?_⟩
        rintro hall _ ⟨B, hB, rfl⟩
        exact (separatingQuotMap_mem_separatingQuotSet_iff (hS hB) ⟨a, ha⟩).mpr (hall B hB)
      · exact iff_of_false (fun haC ↦ ha (mem_sUnion.mpr ⟨C, hC, haC⟩))
          (fun haS ↦ ha (mem_sUnion.mpr ⟨A₀, hS hA₀, haS A₀ hA₀⟩))
    exact hC_eq ▸ hC
  · intro h T hT hne
    let S : Set (Set α) :=
      (fun U : T ↦ ((separatingQuotOrderIso ℱ).symm ⟨U.1, hT U.2⟩ : Set α)) '' Set.univ
    have hS : S ⊆ ℱ := by
      rintro _ ⟨U, -, rfl⟩
      exact ((separatingQuotOrderIso ℱ).symm ⟨U.1, hT U.2⟩).2
    have hSne : S.Nonempty := by
      obtain ⟨U₀, hU₀⟩ := hne
      exact ⟨_, ⟨⟨U₀, hU₀⟩, mem_univ _, rfl⟩⟩
    have himg : separatingQuotSet ℱ '' S = T := by
      ext U
      constructor
      · rintro ⟨_, ⟨⟨V, hV⟩, -, rfl⟩, rfl⟩
        simpa only [separatingQuotSet_separatingQuotOrderIso_symm] using hV
      · intro hU
        exact ⟨_, ⟨⟨U, hU⟩, mem_univ _, rfl⟩,
          separatingQuotSet_separatingQuotOrderIso_symm ⟨U, hT hU⟩⟩
    rw [← himg, ← separatingQuotSet_sInter hS]
    exact separatingQuotSet_mem_separatingQuotFamily (h hS hSne)

/-! ### Preservation of abundance and optimality -/

@[simp]
theorem nonempty_embedding_separatingQuotFamily_iff (x : ⋃₀ ℱ) :
    Nonempty
        (avoidingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ x) ↪
          containingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ x)) ↔
      Nonempty (avoidingSubfamily ℱ x.1 ↪ containingSubfamily ℱ x.1) := by
  rw [avoidingSubfamily_separatingQuotFamily, containingSubfamily_separatingQuotFamily]
  have eAvoid :
      avoidingSubfamily ℱ x.1 ≃ separatingQuotSet ℱ '' avoidingSubfamily ℱ x.1 :=
    Equiv.Set.imageOfInjOn (separatingQuotSet ℱ) (avoidingSubfamily ℱ x.1)
      (separatingQuotSet_injOn.mono avoidingSubfamily_subset)
  have eCont :
      containingSubfamily ℱ x.1 ≃ separatingQuotSet ℱ '' containingSubfamily ℱ x.1 :=
    Equiv.Set.imageOfInjOn (separatingQuotSet ℱ) (containingSubfamily ℱ x.1)
      (separatingQuotSet_injOn.mono containingSubfamily_subset)
  exact ⟨fun ⟨f⟩ ↦ ⟨eAvoid.toEmbedding.trans (f.trans eCont.symm.toEmbedding)⟩,
    fun ⟨g⟩ ↦ ⟨eAvoid.symm.toEmbedding.trans (g.trans eCont.toEmbedding)⟩⟩

/-- For every `x : ⋃₀ ℱ`, `[x]` is abundant in `separatingQuotFamily ℱ` if and only if `x.1` is
abundant in `ℱ`. -/
@[grind =]
theorem isAbundant_separatingQuotFamily_iff (x : ⋃₀ ℱ) :
    IsAbundant (separatingQuotFamily ℱ) (separatingQuotMap ℱ x) ↔ IsAbundant ℱ x.1 := by
  simp

/-- The quotient family `separatingQuotFamily ℱ` possesses an abundant element if and only if `ℱ`
possesses an abundant element. -/
theorem exists_isAbundant_separatingQuotFamily_iff :
    (∃ v, IsAbundant (separatingQuotFamily ℱ) v) ↔ (∃ x, IsAbundant ℱ x) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
    exact ⟨x.1, (isAbundant_separatingQuotFamily_iff x).mp hv⟩
  · rintro ⟨a, ha⟩
    exact ⟨separatingQuotMap ℱ ⟨a, ha.mem_sUnion⟩,
      (isAbundant_separatingQuotFamily_iff ⟨a, ha.mem_sUnion⟩).mpr ha⟩

/-- For every `x : ⋃₀ ℱ`, `[x]` is optimal in `separatingQuotFamily ℱ` if and only if `x.1` is
optimal in `ℱ`. -/
@[simp]
theorem isOptimal_separatingQuotFamily_iff (x : ⋃₀ ℱ) :
    IsOptimal (separatingQuotFamily ℱ) (separatingQuotMap ℱ x) ↔ IsOptimal ℱ x.1 := by
  rw [isOptimal_iff, isOptimal_iff, sUnion_separatingQuotFamily]
  constructor
  · rintro ⟨-, hmax⟩
    refine ⟨x.2, fun y hy hsub ↦ ?_⟩
    have hsubQ :
        containingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ x) ⊆
          containingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ ⟨y, hy⟩) := by
      rw [containingSubfamily_separatingQuotFamily, containingSubfamily_separatingQuotFamily]
      exact image_mono hsub
    have heqQ := hmax (mem_univ _) hsubQ
    have hmap_eq : separatingQuotMap ℱ x = separatingQuotMap ℱ ⟨y, hy⟩ :=
      (isSeparatingFamily_separatingQuotFamily ℱ).eq_of_containingSubfamily_eq
        (by simp) (by simp) heqQ
    exact separatingQuotMap_eq_iff.mp hmap_eq
  · rintro ⟨-, hmax⟩
    refine ⟨mem_univ _, fun v _ hsubQ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
    have hsub : containingSubfamily ℱ x.1 ⊆ containingSubfamily ℱ y.1 := by
      intro A hA
      have hmemQ : separatingQuotSet ℱ A ∈
          containingSubfamily (separatingQuotFamily ℱ) (separatingQuotMap ℱ y) := by
        apply hsubQ
        rw [containingSubfamily_separatingQuotFamily]
        exact mem_image_of_mem _ hA
      rw [mem_containingSubfamily] at hA hmemQ ⊢
      exact ⟨hA.1, (separatingQuotMap_mem_separatingQuotSet_iff hA.1 y).mp hmemQ.2⟩
    have heq := hmax y.2 hsub
    have hmap_eq : separatingQuotMap ℱ x = separatingQuotMap ℱ y :=
      separatingQuotMap_eq_iff.mpr heq
    rw [hmap_eq]

/-- The quotient family `separatingQuotFamily ℱ` possesses an optimal element if and only if `ℱ`
possesses an optimal element. -/
theorem exists_isOptimal_separatingQuotFamily_iff :
    (∃ v, IsOptimal (separatingQuotFamily ℱ) v) ↔ (∃ x, IsOptimal ℱ x) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := separatingQuotMap_surjective (ℱ := ℱ) v
    exact ⟨x.1, (isOptimal_separatingQuotFamily_iff x).mp hv⟩
  · rintro ⟨a, ha⟩
    exact ⟨separatingQuotMap ℱ ⟨a, ha.mem_sUnion⟩,
      (isOptimal_separatingQuotFamily_iff ⟨a, ha.mem_sUnion⟩).mpr ha⟩

end SeparatingQuotient

end Papers.arxiv_2412_18740
