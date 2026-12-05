module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Carr, Nicholas Leisegang, Thomas
   Meyer, Sebastian Rudolph, "Non-monotonic Extensions to Formal Concept Analysis via Object
   Preferences", arXiv:2410.04184, https://arxiv.org/abs/2410.04184. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04184.NonMonotonic
public import Mathlib.Order.SupClosed

/-!
# Typical Concepts and Meet-Subsemilattice Structure

This module formalizes Section 5 of *Non-monotonic Extensions to Formal Concept Analysis via
Object Preferences* (`arXiv:2410.04184`):

## Main results

* Properties of the typicality map `φ` (Definition 14, `map`, `main.tex:388-396`):
  `ExtendedFormalContext.typicalMap_mem_typicalConcepts`,
  `ExtendedFormalContext.typicalMap_eq_self_of_mem`,
  `ExtendedFormalContext.typicalMap_idempotent`,
  `ExtendedFormalContext.typicalMap_le` (anti-extensivity), and
  `ExtendedFormalContext.bot_mem_typicalConcepts` (`main.tex:574`).
* **Theorem 3** (`verify`, `main.tex:398-404`):
  `ExtendedFormalContext.mem_typicalConcepts_iff_extent`, characterizing `(A, B) ∈ 𝔗(𝕂^⪯)` by
  `(B̲')'' = A`, together with its simplified form under valid partial orders
  `ExtendedFormalContext.mem_typicalConcepts_iff_minDeriv_eq_extent` (`main.tex:559`).
* **Theorem 4** (meet-subsemilattice theorem, `main.tex:561-573`):
  under `K.IsValidOrder`, `ExtendedFormalContext.minDeriv_inter_eq_minDeriv_of_isValidOrder`,
  `ExtendedFormalContext.inf_mem_typicalConcepts_of_isValidOrder`,
  `ExtendedFormalContext.infClosed_typicalConcepts_of_isValidOrder`,
  `ExtendedFormalContext.typicalConceptsSemilatticeInf` (genuine `SemilatticeInf` structure on
  `K.typicalConcepts` inheriting the concept-lattice meet), and the arbitrary nonempty meet
  generalization `ExtendedFormalContext.sInf_mem_typicalConcepts_of_isValidOrder`.
-/

public section

namespace Papers.arxiv_2410_04184

namespace ExtendedFormalContext

variable {G M : Type*} (K : ExtendedFormalContext G M)

/-! ### Properties of the typicality map `φ` (Section 5.1) -/

/-- The image `φ(c)` of any formal concept is a typical concept (Definition 14, `map`). -/
theorem typicalMap_mem_typicalConcepts (c : K.FormalConcept) :
    K.typicalMap c ∈ K.typicalConcepts :=
  K.mem_typicalConcepts_iff.2 ⟨c.intent,
    Concept.ext' ((K.intent_typicalConceptOf c.intent).trans (K.intent_typicalMap c).symm)⟩

/-- Typical concepts are fixed points of `φ` (`main.tex:396`): if `c ∈ 𝔗(𝕂^⪯)`, then
`φ(c) = c`. -/
theorem typicalMap_eq_self_of_mem {c : K.FormalConcept} (hc : c ∈ K.typicalConcepts) :
    K.typicalMap c = c := by
  obtain ⟨A, rfl⟩ := K.mem_typicalConcepts_iff.1 hc
  apply Concept.ext'
  rw [K.intent_typicalMap, K.intent_typicalConceptOf]
  exact K.minReturn_idempotent A

/-- `φ` is idempotent (`main.tex:396`): `φ(φ(c)) = φ(c)`. -/
theorem typicalMap_idempotent (c : K.FormalConcept) :
    K.typicalMap (K.typicalMap c) = K.typicalMap c :=
  K.typicalMap_eq_self_of_mem (K.typicalMap_mem_typicalConcepts c)

/-- `φ` is anti-extensive (`main.tex:396`): `φ(c) ≤ c` in the concept lattice. -/
theorem typicalMap_le (c : K.FormalConcept) : K.typicalMap c ≤ c := by
  rw [← Concept.intent_subset_intent_iff, K.intent_typicalMap]
  exact K.minReturn_extensive c.intent

/-- The range of `φ` is precisely the set `𝔗(𝕂^⪯)` of typical concepts. -/
theorem range_typicalMap : Set.range K.typicalMap = K.typicalConcepts := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, rfl⟩
    exact K.typicalMap_mem_typicalConcepts c
  · intro c hc
    exact ⟨c, K.typicalMap_eq_self_of_mem hc⟩

/-- The subtype-valued typicality map `φ : 𝔅(𝕂) → 𝔗(𝕂^⪯)` is surjective. -/
theorem surjective_typicalMapSubtype : Function.Surjective K.typicalMapSubtype := by
  rintro ⟨c, hc⟩
  refine ⟨c, Subtype.ext ?_⟩
  rw [K.coe_typicalMapSubtype]
  exact K.typicalMap_eq_self_of_mem hc

/-- `φ` fixes the bottom concept `⊥` (`main.tex:574`). -/
theorem typicalMap_bot : K.typicalMap (⊥ : K.FormalConcept) = ⊥ :=
  le_bot_iff.1 (K.typicalMap_le ⊥)

/-- The bottom element `⊥` of the concept lattice is always a typical concept (`main.tex:574`). -/
theorem bot_mem_typicalConcepts : (⊥ : K.FormalConcept) ∈ K.typicalConcepts :=
  K.typicalMap_bot ▸ K.typicalMap_mem_typicalConcepts ⊥

/-- The subtype of typical concepts always has a bottom element coinciding with `⊥` in `𝔅(𝕂)`. -/
@[instance_reducible]
def typicalConceptsOrderBot : OrderBot K.typicalConcepts where
  bot := ⟨⊥, K.bot_mem_typicalConcepts⟩
  bot_le c := bot_le (a := (c : K.FormalConcept))

/-! ### Theorem 3 (`verify`): Characterization of Typical Concepts -/

/-- **Theorem 3** (`verify`, `main.tex:398-404`): a formal concept `(A, B) ∈ 𝔅(𝕂)` belongs to
`𝔗(𝕂^⪯)` iff `(B̲')'' = A`. -/
theorem mem_typicalConcepts_iff_extent {c : K.FormalConcept} :
    c ∈ K.typicalConcepts ↔ K.attrDeriv (K.minReturn c.intent) = c.extent := by
  constructor
  · intro hc
    have hFix : K.typicalMap c = c := K.typicalMap_eq_self_of_mem hc
    rw [← K.extent_typicalMap c, hFix]
  · intro hExt
    refine K.mem_typicalConcepts_iff.2 ⟨c.intent, ?_⟩
    apply Concept.ext
    rw [K.extent_typicalConceptOf]
    exact hExt

/-- Equivalent fixed-point characterization: `c ∈ 𝔗(𝕂^⪯)` iff `φ(c) = c`. -/
theorem mem_typicalConcepts_iff_typicalMap_eq {c : K.FormalConcept} :
    c ∈ K.typicalConcepts ↔ K.typicalMap c = c := by
  constructor
  · exact K.typicalMap_eq_self_of_mem
  · intro hFix
    exact hFix ▸ K.typicalMap_mem_typicalConcepts c

/-! ### Valid Partial Orders and Theorem 4 (Meet-Subsemilattice) -/

/-- Under a valid partial order (Definition 15), the extent of `typicalConceptOf A` is simply
`A̲'` (`main.tex:559`). -/
theorem extent_typicalConceptOf_of_isValidOrder (hValid : K.IsValidOrder) (A : Set M) :
    (K.typicalConceptOf A).extent = K.minDeriv A := by
  rw [K.extent_typicalConceptOf, ← K.isValidOrder_iff.1 hValid A]

/-- Under a valid partial order, a formal concept `(A, B)` is typical iff `B̲' = A`
(`main.tex:559`). -/
theorem mem_typicalConcepts_iff_minDeriv_eq_extent (hValid : K.IsValidOrder)
    {c : K.FormalConcept} :
    c ∈ K.typicalConcepts ↔ K.minDeriv c.intent = c.extent := by
  rw [K.mem_typicalConcepts_iff_extent, ← K.isValidOrder_iff.1 hValid c.intent]

/-- Core intersection identity for Theorem 4 (`main.tex:566-572`): under a valid partial order,
`A̲' ∩ B̲' = ((A̲')' ∪ (B̲')')̲'`. -/
theorem minDeriv_inter_eq_minDeriv_of_isValidOrder (hValid : K.IsValidOrder) (A B : Set M) :
    K.minDeriv A ∩ K.minDeriv B = K.minDeriv (K.minReturn A ∪ K.minReturn B) := by
  have hC : K.attrDeriv (K.minReturn A ∪ K.minReturn B) = K.minDeriv A ∩ K.minDeriv B := by
    rw [← K.toFormalContext.attrDeriv_union, ← K.isValidOrder_iff.1 hValid A,
      ← K.isValidOrder_iff.1 hValid B]
  apply Set.Subset.antisymm
  · intro g ⟨hgA, hgB⟩
    refine K.mem_minDeriv_iff.2 ⟨hC.symm ▸ ⟨hgA, hgB⟩, fun h hh ↦ ?_⟩
    rw [hC] at hh
    exact (K.mem_minDeriv_iff.1 hgA).2 h (K.minDeriv_subset_attrDeriv A hh.1)
  · intro g hg
    exact hC ▸ K.minDeriv_subset_attrDeriv _ hg

/-- **Theorem 4 (binary meet closure)** (`main.tex:561-573`): under a valid partial order,
the greatest common sub-concept `c₁ ⊓ c₂` of two typical concepts is itself a typical concept. -/
theorem inf_mem_typicalConcepts_of_isValidOrder (hValid : K.IsValidOrder)
    {c₁ c₂ : K.FormalConcept} (hc₁ : c₁ ∈ K.typicalConcepts) (hc₂ : c₂ ∈ K.typicalConcepts) :
    c₁ ⊓ c₂ ∈ K.typicalConcepts := by
  obtain ⟨A, rfl⟩ := K.mem_typicalConcepts_iff.1 hc₁
  obtain ⟨B, rfl⟩ := K.mem_typicalConcepts_iff.1 hc₂
  refine K.mem_typicalConcepts_iff.2 ⟨K.minReturn A ∪ K.minReturn B, ?_⟩
  apply Concept.ext
  rw [K.extent_typicalConceptOf_of_isValidOrder hValid,
    ← K.minDeriv_inter_eq_minDeriv_of_isValidOrder hValid A B,
    Concept.extent_inf, K.extent_typicalConceptOf_of_isValidOrder hValid,
    K.extent_typicalConceptOf_of_isValidOrder hValid]

/-- **Theorem 4 (`InfClosed` formulation)** (`main.tex:561-573`): under a valid partial order,
the set `𝔗(𝕂^⪯)` of typical concepts is closed under binary meets (`InfClosed`), forming a
`∧`-subsemilattice of the concept lattice `𝔅(𝕂)`. -/
theorem infClosed_typicalConcepts_of_isValidOrder (hValid : K.IsValidOrder) :
    InfClosed K.typicalConcepts :=
  fun _ hc₁ _ hc₂ ↦ K.inf_mem_typicalConcepts_of_isValidOrder hValid hc₁ hc₂

/-- **Theorem 4 (bundled `SemilatticeInf`)** (`main.tex:561-573`): under a valid partial order,
the subtype `𝔗(𝕂^⪯)` carries a `SemilatticeInf` structure whose meet coincides with the ambient
concept lattice meet. -/
@[instance_reducible]
def typicalConceptsSemilatticeInf (hValid : K.IsValidOrder) : SemilatticeInf K.typicalConcepts :=
  let _ : Min K.typicalConcepts :=
    ⟨fun c₁ c₂ ↦ ⟨(c₁ : K.FormalConcept) ⊓ (c₂ : K.FormalConcept),
      K.inf_mem_typicalConcepts_of_isValidOrder hValid c₁.2 c₂.2⟩⟩
  Subtype.val_injective.semilatticeInf Subtype.val .rfl .rfl fun _ _ ↦ rfl

/-- The meet in `K.typicalConceptsSemilatticeInf hValid` agrees with the concept lattice meet. -/
theorem coe_typicalConceptsSemilatticeInf_inf (hValid : K.IsValidOrder)
    (c₁ c₂ : K.typicalConcepts) :
    ((@Min.min _ (K.typicalConceptsSemilatticeInf hValid).toMin c₁ c₂ : K.typicalConcepts) :
      K.FormalConcept) = (c₁ : K.FormalConcept) ⊓ (c₂ : K.FormalConcept) := by
  rfl

/-- Generalization of Theorem 4 to arbitrary nonempty meets: under a valid partial order, the
infimum `sInf S` of any nonempty set `S ⊆ 𝔗(𝕂^⪯)` of typical concepts is a typical concept. -/
theorem sInf_mem_typicalConcepts_of_isValidOrder (hValid : K.IsValidOrder)
    {S : Set K.FormalConcept} (hS : S ⊆ K.typicalConcepts) (hSne : S.Nonempty) :
    sInf S ∈ K.typicalConcepts := by
  let C : Set M := ⋃ c ∈ S, c.intent
  have hC : K.attrDeriv C = (sInf S).extent := by
    rw [K.toFormalContext.attrDeriv_iUnion₂]
    ext g
    simp only [Concept.extent_sInf, Set.mem_iInter, K.toFormalContext.attrDeriv_intent]
  have hMinC : K.minDeriv C = K.attrDeriv C := by
    apply Set.Subset.antisymm (K.minDeriv_subset_attrDeriv C)
    intro g hg
    refine K.mem_minDeriv_iff.2 ⟨hg, fun h hh ↦ ?_⟩
    obtain ⟨c₀, hc₀⟩ := hSne
    have hc₀Min : K.minDeriv c₀.intent = c₀.extent :=
      (K.mem_typicalConcepts_iff_minDeriv_eq_extent hValid).1 (hS hc₀)
    have hg₀ : g ∈ K.minDeriv c₀.intent := by
      rw [hc₀Min]
      have hg' : g ∈ (sInf S).extent := hC ▸ hg
      simp only [Concept.extent_sInf, Set.mem_iInter] at hg'
      exact hg' c₀ hc₀
    have hh₀ : h ∈ K.attrDeriv c₀.intent := by
      rw [K.toFormalContext.attrDeriv_intent]
      have hh' : h ∈ (sInf S).extent := hC ▸ hh
      simp only [Concept.extent_sInf, Set.mem_iInter] at hh'
      exact hh' c₀ hc₀
    exact (K.mem_minDeriv_iff.1 hg₀).2 h hh₀
  refine K.mem_typicalConcepts_iff.2 ⟨C, ?_⟩
  apply Concept.ext
  rw [K.extent_typicalConceptOf_of_isValidOrder hValid, hMinC, hC]

end ExtendedFormalContext

end Papers.arxiv_2410_04184

end
