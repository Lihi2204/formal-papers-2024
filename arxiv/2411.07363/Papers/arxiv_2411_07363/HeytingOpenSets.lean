module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safal Raman Aryal, "Intuitionistic logic,
   dual intuitionistic logic, and modality", arXiv:2411.07363 (v4),
   https://arxiv.org/abs/2411.07363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import PaperLib.Order.Heyting.Subdirect
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Topology.Sets.Opens

import PaperLib.Logic.NonClassical.EsakiaDuality

/-!
# Section 1: Open Sets, Heyting Algebras, and Intuitionistic Logic

This module formalizes Section 1 of Safal Raman Aryal, *Intuitionistic logic, dual intuitionistic
logic, and modality* (`arXiv:2411.07363v4`), under standard Lean axioms.

Starting from the lattice `TopologicalSpace.Opens X` of open subsets of a topological space `X`,
we establish its bounded distributive lattice and Heyting algebra operations, construct the
three-point space witnessing the failure of double-negation elimination in open-set semantics,
formalize algebraic models of intuitionistic propositional logic and validity reflection along
injective Heyting homomorphisms, construct the prime-filter topological spectrum `PrimeFilterSpec H`
with its Stone basis and prove Stone's representation theorem for Heyting algebras (together with
the finite-algebra isomorphism onto open sets), and formalize truth-value assignments, zero-kernels,
filter quotients, maximal-filter quotients to `{0, 1}`, and general Heyting congruences.

## Main declarations

- `opens_le_iff_subset`, `opens_coe_sup`, `opens_coe_inf`, `opens_coe_top`, `opens_coe_bot`,
  `opens_top_sup`, `opens_bot_inf`, `opens_sup_inf_left`, `opens_inf_sup_left`,
  `opens_himp_eq_sSup`, `opens_le_himp_iff`, `opens_coe_himp`, `opens_himp_eq_top_iff`,
  `opens_biimp_eq_top_iff`, `closure_eq_sInter_isClosed`, `opens_coe_compl`: bounded distributive
  lattice and Heyting operations on `Opens X`.
- `ThreePointSpace`, `threePointOpenA`, `threePointOpenA_compl`, `threePointOpenA_compl_compl`,
  `threePointOpenA_ne_compl_compl`, `exists_opens_ne_compl_compl`: three-point topological space
  refuting double-negation elimination.
- `IntAlgebraicModel`, `IntAlgebraicModel.eval`, `IntAlgebraicModel.eval_eq_intFormula_eval`,
  `IntAlgebraicModel.eval_eq_top_of_intProvable`, `eval_eq_top_iff_of_injective`: algebraic models
  of intuitionistic propositional logic and validity preservation/reflection.
- `PrimeFilterSpec`, `stoneBasisSet`, `instTopologicalSpacePrimeFilterSpec`,
  `isTopologicalBasis_stoneBasis`, `isOpen_stoneBasisSet`, `stoneHeytingHom`,
  `stoneHeytingHom_le_iff`, `stoneHeytingHom_injective`, `stoneOrderIsoOfFinite`: prime-filter
  spectrum and Stone's representation theorem for Heyting algebras.
- `IsTruthValueAssignment`, `heytingZeroKer`, `heytingZeroKerIdeal`, `idealIffRel`,
  `idealInfHimpRel`, `not_refl_idealInfHimpRel`, `fin3Ideal`, `idealIffRel_fin3_eq`,
  `heytingHom_fin3_one_ne_bot`: truth-value assignments, zero-kernels, and counterexamples to the
  literal ideal-quotient formulas.
- `filterQuotientMk`, `filterQuotientMk_eq_iff`, `filterQuotientMk_le_himp_iff`,
  `filterQuotientMk_eq_top_iff`, `maximalFilterQuotientOrderIsoBool`,
  `nonempty_maximalFilter_quotient_orderIso_bool`, `HeytingCongruence`,
  `HeytingCongruence.Quotient`, `HeytingCongruence.mkHom`: repaired filter quotients, quotients onto
  `Bool`, and general Heyting algebra congruences.

## Source correspondence

- Definitions 1.0.1–1.0.7 & Propositions 1.0.1–1.0.2 (`coheyting.tex`, lines 65–168, 188–190):
  `opens_le_iff_subset`, `opens_coe_sup`, `opens_coe_inf`, `opens_coe_top`, `opens_coe_bot`,
  `opens_top_sup`, `opens_bot_inf`, `opens_sup_inf_left`, `opens_inf_sup_left`,
  `opens_himp_eq_sSup`, `opens_le_himp_iff`, `opens_coe_himp`, `opens_himp_eq_top_iff`,
  `opens_biimp_eq_top_iff`, `interior_eq_sUnion_isOpen`, `opens_interior_coe`,
  `opens_isClosed_compl`, `closure_eq_sInter_isClosed`, `opens_compl_eq_himp_bot`,
  `opens_compl_eq_sSup_disjoint`, `opens_coe_compl`.
- Proposition 1.0.3 (`coheyting.tex`, lines 169–181): `ThreePointSpace`,
  `not_discreteTopology_threePointSpace`, `threePointOpenA`, `threePointOpenA_compl`,
  `threePointOpenA_compl_compl`, `threePointOpenA_ne_compl_compl`, `exists_opens_ne_compl_compl`.
- Definition 1.0.8 & topological completeness transfer (`coheyting.tex`, lines 197–210, 271–273):
  `IntAlgebraicModel`, `IntAlgebraicModel.eval`, `IntAlgebraicModel.eval_eq_intFormula_eval`,
  `IntAlgebraicModel.eval_eq_top_of_intProvable`, `eval_eq_top_iff_of_injective`,
  `stoneHeytingHom_eval_eq_top_iff`.
- Definitions 1.0.9–1.0.10, Proposition 1.0.4, Theorem 1.0.1 & finite-algebra remark
  (`coheyting.tex`, lines 218–270): `PrimeFilterSpec`, `stoneBasisSet`,
  `isTopologicalBasis_stoneBasis`, `stoneHeytingHom`, `stoneHeytingHom_injective`,
  `stoneOrderIsoOfFinite`.
- Definitions 1.0.11–1.0.16, Proposition 1.0.5 & quotient tower (`coheyting.tex`, lines 278–372):
  `IsTruthValueAssignment`, `heytingZeroKer`, `heytingZeroKerIdeal`, `idealIffRel`,
  `idealInfHimpRel`, `not_refl_idealInfHimpRel`, `fin3Ideal`, `idealIffRel_fin3_eq`,
  `heytingHom_fin3_one_ne_bot`, `filterQuotientMk`, `filterQuotientMk_eq_iff`,
  `filterQuotientMk_le_himp_iff`, `maximalFilterQuotientOrderIsoBool`,
  `nonempty_maximalFilter_quotient_orderIso_bool`, `HeytingCongruence`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07363

universe u v w

/-! ### Open Sets as a Bounded Distributive Lattice and Heyting Algebra -/

section OpenSetsHeyting

variable {X : Type u} [TopologicalSpace X]

/-- Inclusion partial order on bundled open sets: `U ≤ V` holds if and only if `(U : Set X) ⊆ V`. -/
@[grind =]
theorem opens_le_iff_subset (U V : TopologicalSpace.Opens X) :
    U ≤ V ↔ (U : Set X) ⊆ V := Iff.rfl

/-- Carrier of the binary join `A ⊔ B` in `Opens X` is the set union `(A : Set X) ∪ B`. -/
theorem opens_coe_sup (A B : TopologicalSpace.Opens X) :
    ((A ⊔ B : TopologicalSpace.Opens X) : Set X) = (A : Set X) ∪ B := rfl

/-- Carrier of the binary meet `A ⊓ B` in `Opens X` is the set intersection `(A : Set X) ∩ B`. -/
theorem opens_coe_inf (A B : TopologicalSpace.Opens X) :
    ((A ⊓ B : TopologicalSpace.Opens X) : Set X) = (A : Set X) ∩ B := rfl

variable (X) in
/-- Carrier of the top open set `⊤` in `Opens X` is the whole space `Set.univ`. -/
theorem opens_coe_top : ((⊤ : TopologicalSpace.Opens X) : Set X) = Set.univ := rfl

variable (X) in
/-- Carrier of the bottom open set `⊥` in `Opens X` is the empty set `∅`. -/
theorem opens_coe_bot : ((⊥ : TopologicalSpace.Opens X) : Set X) = ∅ := rfl

/-- Joining any open set `A` with the whole space `⊤` yields `⊤`. -/
theorem opens_top_sup (A : TopologicalSpace.Opens X) : (⊤ : TopologicalSpace.Opens X) ⊔ A = ⊤ :=
  top_sup_eq A

/-- Meeting any open set `A` with the empty open set `⊥` yields `⊥`. -/
theorem opens_bot_inf (A : TopologicalSpace.Opens X) : (⊥ : TopologicalSpace.Opens X) ⊓ A = ⊥ :=
  bot_inf_eq A

/-- Left distributivity of binary join over binary meet in `Opens X`. -/
theorem opens_sup_inf_left (A B C : TopologicalSpace.Opens X) :
    A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) := sup_inf_left A B C

/-- Left distributivity of binary meet over binary join in `Opens X`. -/
theorem opens_inf_sup_left (A B C : TopologicalSpace.Opens X) :
    A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := inf_sup_left A B C

/-- Supremum characterization of Heyting implication in `Opens X`: `A ⇨ B` is the supremum of all
open sets `C` satisfying `A ⊓ C ≤ B`. -/
theorem opens_himp_eq_sSup (A B : TopologicalSpace.Opens X) :
    (A ⇨ B : TopologicalSpace.Opens X) = sSup {C : TopologicalSpace.Opens X | A ⊓ C ≤ B} :=
  le_antisymm (le_sSup (show A ⊓ (A ⇨ B) ≤ B from inf_himp_le))
    (sSup_le fun _ hC ↦ le_himp_iff.mpr ((inf_comm _ _).trans_le hC))

/-- Residuation law for Heyting implication in `Opens X`: `C ≤ A ⇨ B` iff `A ⊓ C ≤ B`. -/
theorem opens_le_himp_iff (A B C : TopologicalSpace.Opens X) :
    C ≤ A ⇨ B ↔ A ⊓ C ≤ B := by
  rw [le_himp_iff, inf_comm]

/-- Topological carrier formula for Heyting implication in `Opens X`: the underlying set of `A ⇨ B`
is `interior ((A : Set X)ᶜ ∪ B)`. -/
theorem opens_coe_himp (A B : TopologicalSpace.Opens X) :
    ((A ⇨ B : TopologicalSpace.Opens X) : Set X) = interior ((A : Set X)ᶜ ∪ B) := by
  rw [TopologicalSpace.Opens.coe_himp, BooleanAlgebra.himp_eq, Set.union_comm]

/-- In `Opens X`, the Heyting implication `A ⇨ B` equals the top element `⊤` iff `A ≤ B`. -/
theorem opens_himp_eq_top_iff (A B : TopologicalSpace.Opens X) :
    A ⇨ B = ⊤ ↔ A ≤ B := himp_eq_top_iff

/-- Mutual Heyting implication `A ⇨ B = ⊤ ∧ B ⇨ A = ⊤` in `Opens X` characterizes equality `A = B`.
-/
theorem opens_biimp_eq_top_iff (A B : TopologicalSpace.Opens X) :
    (A ⇨ B = ⊤ ∧ B ⇨ A = ⊤) ↔ A = B := by
  rw [himp_eq_top_iff, himp_eq_top_iff, le_antisymm_iff]

/-- The interior of any subset `s : Set X` is the union of all open subsets contained in `s`. -/
theorem interior_eq_sUnion_isOpen (s : Set X) :
    interior s = ⋃₀ {U : Set X | IsOpen U ∧ U ⊆ s} :=
  le_antisymm (fun _ hx ↦ ⟨interior s, ⟨isOpen_interior, interior_subset⟩, hx⟩)
    (Set.sUnion_subset fun _ ⟨hU, hUs⟩ ↦ interior_maximal hUs hU)

/-- Every bundled open set `A : Opens X` equals its own interior. -/
@[simp]
theorem opens_interior_coe (A : TopologicalSpace.Opens X) :
    interior (A : Set X) = A := A.isOpen.interior_eq

/-- The set-theoretic complement of any open set `A : Opens X` is closed. -/
theorem opens_isClosed_compl (A : TopologicalSpace.Opens X) :
    IsClosed ((A : Set X)ᶜ) := A.isOpen.isClosed_compl

/-- Characterization of topological closure as the intersection of all closed supersets. -/
theorem closure_eq_sInter_isClosed (s : Set X) :
    closure s = ⋂₀ {F : Set X | IsClosed F ∧ s ⊆ F} :=
  le_antisymm (Set.subset_sInter fun _ ⟨hF, hsF⟩ ↦ closure_minimal hsF hF)
    (Set.sInter_subset_of_mem ⟨isClosed_closure, subset_closure⟩)

/-- Intuitionistic negation `Aᶜ` in `Opens X` coincides with `A ⇨ ⊥`. -/
theorem opens_compl_eq_himp_bot (A : TopologicalSpace.Opens X) :
    (Aᶜ : TopologicalSpace.Opens X) = A ⇨ ⊥ := (himp_bot A).symm

/-- Intuitionistic negation `Aᶜ` in `Opens X` is the supremum of all open sets disjoint from `A`. -/
theorem opens_compl_eq_sSup_disjoint (A : TopologicalSpace.Opens X) :
    (Aᶜ : TopologicalSpace.Opens X) = sSup {U : TopologicalSpace.Opens X | A ⊓ U = ⊥} := by
  rw [opens_compl_eq_himp_bot, opens_himp_eq_sSup]
  congr 1; ext U; exact @le_bot_iff (TopologicalSpace.Opens X) _ _ _

/-- Carrier formula for open-set negation: the underlying set of `Aᶜ` in `Opens X` is the interior
of the set-theoretic complement `(A : Set X)ᶜ`. -/
theorem opens_coe_compl (A : TopologicalSpace.Opens X) :
    ((Aᶜ : TopologicalSpace.Opens X) : Set X) = interior ((A : Set X)ᶜ) :=
  TopologicalSpace.Opens.coe_compl_eq_interior_compl

end OpenSetsHeyting

/-! ### Failure of Double-Negation Elimination in Lattices of Open Sets -/

section DoubleNegationCounterexample

/-- Three-point carrier `Fin 3` equipped with the four-open chain topology
`{∅, {0}, {0, 1}, Set.univ}` refuting double-negation elimination. -/
def ThreePointSpace : Type := Fin 3

/-- Definitional unfolding of `ThreePointSpace`. -/
lemma threePointSpace_def : ThreePointSpace = Fin 3 := rfl

/-- Decidable equality on `ThreePointSpace` inherited from `Fin 3`. -/
instance instDecidableEqThreePointSpace : DecidableEq ThreePointSpace :=
  inferInstanceAs (DecidableEq (Fin 3))

/-- Finite enumeration of `ThreePointSpace` inherited from `Fin 3`. -/
instance instFintypeThreePointSpace : Fintype ThreePointSpace :=
  inferInstanceAs (Fintype (Fin 3))

/-- Numeral literals `0, 1, 2` on `ThreePointSpace`. -/
instance instOfNatThreePointSpace (n : ℕ) : OfNat ThreePointSpace n :=
  inferInstanceAs (OfNat (Fin 3) n)

private lemma threePoint_open_iff_downward (U : Set ThreePointSpace) :
    (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ) ↔
      ((1 : ThreePointSpace) ∈ U → (0 : ThreePointSpace) ∈ U) ∧
        ((2 : ThreePointSpace) ∈ U → (1 : ThreePointSpace) ∈ U) := by
  refine ⟨by rintro (rfl | rfl | rfl | rfl) <;> decide, fun ⟨h10, h21⟩ ↦ ?_⟩
  by_cases h2 : (2 : ThreePointSpace) ∈ U
  · exact Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun
      | (0 : Fin 3) => h10 (h21 h2) | (1 : Fin 3) => h21 h2 | (2 : Fin 3) => h2)))
  · by_cases h1 : (1 : ThreePointSpace) ∈ U
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_)))
      match x with
      | (0 : Fin 3) => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h10 h1⟩
      | (1 : Fin 3) => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h1⟩
      | (2 : Fin 3) => exact ⟨fun h ↦ (h2 h).elim, fun h ↦ ((by decide : (2 : Fin 3) ∉ ({0, 1} :
          Set (Fin 3))) h).elim⟩
    · by_cases h0 : (0 : ThreePointSpace) ∈ U
      · refine Or.inr (Or.inl (Set.ext fun x ↦ ?_))
        match x with
        | (0 : Fin 3) => exact ⟨fun _ ↦ rfl, fun _ ↦ h0⟩
        | (1 : Fin 3) => exact ⟨fun h ↦ (h1 h).elim, fun h ↦ ((by decide : (1 : Fin 3) ≠ 0) h).elim⟩
        | (2 : Fin 3) => exact ⟨fun h ↦ (h2 h).elim, fun h ↦ ((by decide : (2 : Fin 3) ≠ 0) h).elim⟩
      · exact Or.inl (Set.eq_empty_of_forall_notMem fun
          | (0 : Fin 3) => h0 | (1 : Fin 3) => h1 | (2 : Fin 3) => h2)

/-- Topology on `ThreePointSpace` whose open sets are precisely `∅`, `{0}`, `{0, 1}`, and
`Set.univ`. -/
instance instTopologicalSpaceThreePointSpace : TopologicalSpace ThreePointSpace where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr rfl))
  isOpen_inter s t hs ht := by
    rw [threePoint_open_iff_downward] at hs ht ⊢
    exact ⟨fun ⟨h1s, h1t⟩ ↦ ⟨hs.1 h1s, ht.1 h1t⟩, fun ⟨h2s, h2t⟩ ↦ ⟨hs.2 h2s, ht.2 h2t⟩⟩
  isOpen_sUnion S hS := by
    rw [threePoint_open_iff_downward]
    exact ⟨fun ⟨U, hUS, h1U⟩ ↦ ⟨U, hUS, ((threePoint_open_iff_downward U).mp (hS U hUS)).1 h1U⟩,
      fun ⟨U, hUS, h2U⟩ ↦ ⟨U, hUS, ((threePoint_open_iff_downward U).mp (hS U hUS)).2 h2U⟩⟩

/-- Characterization of open sets in `ThreePointSpace`. -/
@[simp, grind =]
theorem isOpen_threePointSpace_iff (U : Set ThreePointSpace) :
    IsOpen U ↔ U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ := Iff.rfl

/-- The singleton `{2}` is not open in `ThreePointSpace`. -/
theorem not_isOpen_threePoint_singleton_two : ¬ IsOpen ({2} : Set ThreePointSpace) := by
  rw [isOpen_threePointSpace_iff]
  rintro (h | h | h | h)
  · exact Set.singleton_ne_empty 2 h
  · exact (by decide : (2 : ThreePointSpace) ≠ 0) (h.subset rfl)
  · exact (by decide : (2 : ThreePointSpace) ∉ ({0, 1} : Set ThreePointSpace)) (h.subset rfl)
  · exact (by decide : (0 : ThreePointSpace) ≠ 2) (h.symm.subset trivial)

/-- The topology on `ThreePointSpace` is not the discrete topology. -/
theorem not_discreteTopology_threePointSpace : ¬ DiscreteTopology ThreePointSpace := fun h ↦
  not_isOpen_threePoint_singleton_two (@isOpen_discrete _ _ h {2})

/-- The open subset `A = {0, 1}` of `ThreePointSpace` whose double pseudocomplement is `⊤ ≠ A`. -/
def threePointOpenA : TopologicalSpace.Opens ThreePointSpace :=
  ⟨{0, 1}, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Definitional unfolding of `threePointOpenA`. -/
lemma threePointOpenA_def :
    threePointOpenA = ⟨{0, 1}, Or.inr (Or.inr (Or.inl rfl))⟩ := rfl

/-- Underlying set of `threePointOpenA` is `{0, 1}`. -/
@[simp, grind =]
lemma coe_threePointOpenA : (threePointOpenA : Set ThreePointSpace) = {0, 1} := rfl

/-- The open-set negation `threePointOpenAᶜ` in `Opens ThreePointSpace` is `⊥` (`∅`). -/
@[simp, grind =]
theorem threePointOpenA_compl :
    (threePointOpenAᶜ : TopologicalSpace.Opens ThreePointSpace) = ⊥ := by
  have hdisj : threePointOpenA ⊓ threePointOpenAᶜ = ⊥ := inf_compl_eq_bot
  have h0A : (0 : ThreePointSpace) ∈ threePointOpenA := by
    rw [← SetLike.mem_coe, coe_threePointOpenA]; decide
  let s : Set ThreePointSpace := ((threePointOpenAᶜ : TopologicalSpace.Opens ThreePointSpace) :
    Set ThreePointSpace)
  have h0not : (0 : ThreePointSpace) ∉ s := fun h0c ↦ by
    have h0 : (0 : ThreePointSpace) ∈ (threePointOpenA ⊓ threePointOpenAᶜ :
        TopologicalSpace.Opens ThreePointSpace) := TopologicalSpace.Opens.mem_inf.mpr ⟨h0A, h0c⟩
    rw [hdisj] at h0; exact h0
  rcases (isOpen_threePointSpace_iff s).mp threePointOpenAᶜ.isOpen with h | h | h | h
  · exact TopologicalSpace.Opens.ext h
  · exact (h0not (h.symm.subset rfl)).elim
  · exact (h0not (h.symm.subset (by decide))).elim
  · exact (h0not (h.symm.subset trivial)).elim

/-- The double open-set negation `threePointOpenAᶜᶜ` in `Opens ThreePointSpace` is `⊤` (`Set.univ`).
-/
@[grind =]
theorem threePointOpenA_compl_compl :
    (threePointOpenAᶜᶜ : TopologicalSpace.Opens ThreePointSpace) = ⊤ := by
  rw [threePointOpenA_compl, compl_bot]

/-- Failure of double-negation elimination on `ThreePointSpace`: `threePointOpenA ≠
threePointOpenAᶜᶜ`. -/
theorem threePointOpenA_ne_compl_compl : threePointOpenA ≠ threePointOpenAᶜᶜ := by
  rw [threePointOpenA_compl_compl]
  intro h
  have h2 : (2 : ThreePointSpace) ∈ (threePointOpenA : Set ThreePointSpace) := by
    rw [h]; trivial
  exact (by decide : (2 : ThreePointSpace) ∉ ({0, 1} : Set ThreePointSpace)) h2

/-- Double-negation elimination fails in general in lattices of open sets: there exist a topological
space `X` and an open set `A : Opens X` with `A ≠ Aᶜᶜ`. -/
theorem exists_opens_ne_compl_compl :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : TopologicalSpace.Opens X), A ≠ Aᶜᶜ :=
  ⟨ThreePointSpace, inferInstance, threePointOpenA, threePointOpenA_ne_compl_compl⟩

end DoubleNegationCounterexample

/-! ### Algebraic Models of Intuitionistic Propositional Logic -/

section AlgebraicModels

/-- An algebraic model $\mathbf{M} = \langle H, T, V \rangle$ of an intuitionistic propositional
theory over atomic variables `P` in a Heyting algebra `H`, bundling the theory `theory` and atomic
valuation `val : P → H`. -/
structure IntAlgebraicModel (P : Type u) (H : Type v) [HeytingAlgebra H] where
  /-- The intuitionistic propositional theory `T` interpreted in `H`. -/
  theory : Set (IntFormula P)
  /-- Atomic variable valuation `V : P → H`. -/
  val : P → H

namespace IntAlgebraicModel

variable {P : Type u} {H : Type v} {K : Type w} [HeytingAlgebra H] [HeytingAlgebra K]

/-- Inductive Heyting-algebraic interpretation $[\varphi]_{\mathbf{M}}$ of an intuitionistic
propositional formula $\varphi$ in an algebraic model $\mathbf{M}$. -/
def eval (M : IntAlgebraicModel P H) : IntFormula P → H
  | .bot => ⊥
  | .var p => M.val p
  | .or φ ψ => M.eval φ ⊔ M.eval ψ
  | .and φ ψ => M.eval φ ⊓ M.eval ψ
  | .imp φ ψ => M.eval φ ⇨ M.eval ψ

/-- Falsum evaluates to `⊥` in `M`. -/
lemma eval_bot (M : IntAlgebraicModel P H) : M.eval .bot = ⊥ := rfl

/-- An atomic variable `p` evaluates to `M.val p` in `M`. -/
lemma eval_var (M : IntAlgebraicModel P H) (p : P) : M.eval (.var p) = M.val p := rfl

/-- Disjunction evaluates to binary join `⊔` in `M`. -/
lemma eval_or (M : IntAlgebraicModel P H) (φ ψ : IntFormula P) :
    M.eval (.or φ ψ) = M.eval φ ⊔ M.eval ψ := rfl

/-- Conjunction evaluates to binary meet `⊓` in `M`. -/
lemma eval_and (M : IntAlgebraicModel P H) (φ ψ : IntFormula P) :
    M.eval (.and φ ψ) = M.eval φ ⊓ M.eval ψ := rfl

/-- Implication evaluates to Heyting implication `⇨` in `M`. -/
lemma eval_imp (M : IntAlgebraicModel P H) (φ ψ : IntFormula P) :
    M.eval (.imp φ ψ) = M.eval φ ⇨ M.eval ψ := rfl

/-- Verum `IntFormula.top` evaluates to `⊤` in `M`. -/
lemma eval_top (M : IntAlgebraicModel P H) : M.eval IntFormula.top = ⊤ := by
  change M.eval .bot ⇨ M.eval .bot = ⊤
  simp [eval_bot]

/-- Intuitionistic negation `φ.neg` evaluates to Heyting pseudocomplement `(M.eval φ)ᶜ` in `M`. -/
lemma eval_neg (M : IntAlgebraicModel P H) (φ : IntFormula P) :
    M.eval φ.neg = (M.eval φ)ᶜ := by
  change M.eval φ ⇨ ⊥ = (M.eval φ)ᶜ
  exact himp_bot (M.eval φ)

/-- Bridge identifying `IntAlgebraicModel.eval` with `IntFormula.eval M.val`. -/
@[simp, grind =]
theorem eval_eq_intFormula_eval (M : IntAlgebraicModel P H) (φ : IntFormula P) :
    M.eval φ = φ.eval M.val := by
  induction φ with
  | bot | var _ => rfl
  | or φ ψ ihφ ihψ => exact congrArg₂ (· ⊔ ·) ihφ ihψ
  | and φ ψ ihφ ihψ => exact congrArg₂ (· ⊓ ·) ihφ ihψ
  | imp φ ψ ihφ ihψ => exact congrArg₂ (· ⇨ ·) ihφ ihψ

/-- An algebraic model `M` satisfies its bundled theory `M.theory` when every formula in `M.theory`
evaluates to `⊤`. -/
def Models (M : IntAlgebraicModel P H) : Prop :=
  ∀ ψ ∈ M.theory, M.eval ψ = ⊤

/-- Definitional unfolding of `IntAlgebraicModel.Models`. -/
lemma models_def (M : IntAlgebraicModel P H) :
    M.Models = ∀ ψ ∈ M.theory, M.eval ψ = ⊤ := rfl

/-- Equivalence between `M.Models` and `IntFormula.ModelsTheory M.val M.theory`. -/
@[simp, grind =]
theorem models_iff_modelsTheory (M : IntAlgebraicModel P H) :
    M.Models ↔ IntFormula.ModelsTheory M.val M.theory := by
  rw [models_def, IntFormula.modelsTheory_iff]
  simp only [eval_eq_intFormula_eval]

/-- Soundness of intuitionistic provability `IntProvable` with respect to `IntAlgebraicModel`:
every formula provable from `M.theory` evaluates to `⊤` whenever `M.Models` holds. -/
theorem eval_eq_top_of_intProvable {M : IntAlgebraicModel P H} {φ : IntFormula P}
    (hprov : IntProvable M.theory φ) (hM : M.Models) : M.eval φ = ⊤ := by
  rw [eval_eq_intFormula_eval]
  exact hprov.eval_eq_top (models_iff_modelsTheory M |>.mp hM)

/-- Pushforward of an algebraic model `M : IntAlgebraicModel P H` along a Heyting algebra
homomorphism `f : HeytingHom H K`. -/
def mapHom (M : IntAlgebraicModel P H) (f : HeytingHom H K) : IntAlgebraicModel P K where
  theory := M.theory
  val := f ∘ M.val

/-- Definitional unfolding of `IntAlgebraicModel.mapHom`. -/
lemma mapHom_def (M : IntAlgebraicModel P H) (f : HeytingHom H K) :
    M.mapHom f = ⟨M.theory, f ∘ M.val⟩ := rfl

/-- Evaluation in `M.mapHom f` equals the image under `f` of evaluation in `M`. -/
@[grind =]
theorem mapHom_eval (M : IntAlgebraicModel P H) (f : HeytingHom H K) (φ : IntFormula P) :
    (M.mapHom f).eval φ = f (M.eval φ) := by
  rw [eval_eq_intFormula_eval, mapHom_def, eval_eq_intFormula_eval,
    HeytingHomClass.map_intFormula_eval]

end IntAlgebraicModel

/-- Validity preservation and reflection along an injective Heyting homomorphism: for any injective
`f : HeytingHom H K`, a formula `φ` evaluates to `⊤` in `M.mapHom f` if and only if `φ` evaluates
to `⊤` in `M`. -/
theorem eval_eq_top_iff_of_injective {P : Type u} {H : Type v} {K : Type w}
    [HeytingAlgebra H] [HeytingAlgebra K] (M : IntAlgebraicModel P H) (f : HeytingHom H K)
    (hf : Function.Injective f) (φ : IntFormula P) :
    (M.mapHom f).eval φ = ⊤ ↔ M.eval φ = ⊤ := by
  rw [IntAlgebraicModel.mapHom_eval, ← map_top f]
  exact hf.eq_iff

/-- Concrete open-set algebraic model over `ThreePointSpace` assigning the unique atomic variable
to `threePointOpenA`. -/
def threePointAlgebraicModel :
    IntAlgebraicModel Unit (TopologicalSpace.Opens ThreePointSpace) where
  theory := ∅
  val _ := threePointOpenA

/-- `threePointAlgebraicModel` satisfies its empty theory yet refutes double-negation elimination
`¬¬p → p`. -/
theorem threePointAlgebraicModel_not_dne :
    threePointAlgebraicModel.Models ∧
      threePointAlgebraicModel.eval ((IntFormula.var ()).neg.neg.imp (IntFormula.var ())) ≠ ⊤ := by
  refine ⟨by simp [threePointAlgebraicModel], ?_⟩
  simp only [threePointAlgebraicModel, IntAlgebraicModel.eval_eq_intFormula_eval,
    IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_var, threePointOpenA_compl_compl,
    top_himp]
  intro h
  exact threePointOpenA_ne_compl_compl (by rw [threePointOpenA_compl_compl, h])

end AlgebraicModels

/-! ### Prime Filter Spectrum and Stone's Representation Theorem -/

section StoneRepresentation

/-- The prime-filter spectrum of a distributive lattice `H`: the subtype of all prime order filters
`P : Order.PFilter H`. -/
def PrimeFilterSpec (H : Type u) [DistribLattice H] : Type u :=
  {P : Order.PFilter H // P.IsPrime}

/-- Definitional unfolding of `PrimeFilterSpec`. -/
lemma primeFilterSpec_def (H : Type u) [DistribLattice H] :
    PrimeFilterSpec H = {P : Order.PFilter H // P.IsPrime} := rfl

/-- Every point `P : PrimeFilterSpec H` has a prime underlying filter `P.1`. -/
instance instIsPrimePrimeFilterSpec {H : Type u} [DistribLattice H] (P : PrimeFilterSpec H) :
    P.1.IsPrime := P.2

/-- Extensionality for points of `PrimeFilterSpec H`. -/
@[ext]
theorem PrimeFilterSpec.ext {H : Type u} [DistribLattice H] {P Q : PrimeFilterSpec H}
    (h : P.1 = Q.1) : P = Q := Subtype.ext h

/-- Inclusion partial order on `PrimeFilterSpec H` inherited from `Order.PFilter H`. -/
instance instPartialOrderPrimeFilterSpec {H : Type u} [DistribLattice H] :
    PartialOrder (PrimeFilterSpec H) :=
  inferInstanceAs (PartialOrder {P : Order.PFilter H // P.IsPrime})

/-- Order comparison on `PrimeFilterSpec H` is filter inclusion `P.1 ≤ Q.1`. -/
@[simp, grind =]
lemma PrimeFilterSpec.le_iff {H : Type u} [DistribLattice H] {P Q : PrimeFilterSpec H} :
    P ≤ Q ↔ P.1 ≤ Q.1 := Iff.rfl

/-- Every nontrivial Heyting algebra admits at least one prime filter. -/
theorem nonempty_primeFilterSpec_of_nontrivial (H : Type u) [HeytingAlgebra H] [Nontrivial H] :
    Nonempty (PrimeFilterSpec H) := by
  have hnot : ¬ ((⊤ : H) ≤ ⊥) := fun h ↦ bot_ne_top (le_bot_iff.mp h).symm
  obtain ⟨P, hP, -, -⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact ⟨⟨P, hP⟩⟩

/-- Basic Stone open set $\beta(h) = \{P \in \mathrm{Spec}(H) \mid h \in P\}$ associated to an
element `h : H`. -/
def stoneBasisSet {H : Type u} [DistribLattice H] (h : H) : Set (PrimeFilterSpec H) :=
  {P | h ∈ P.1}

/-- Definitional unfolding of `stoneBasisSet`. -/
lemma stoneBasisSet_def {H : Type u} [DistribLattice H] (h : H) :
    stoneBasisSet h = {P : PrimeFilterSpec H | h ∈ P.1} := rfl

/-- Membership in `stoneBasisSet h` holds if and only if `h ∈ P.1`. -/
@[simp, grind =]
lemma mem_stoneBasisSet_iff {H : Type u} [DistribLattice H] {h : H} {P : PrimeFilterSpec H} :
    P ∈ stoneBasisSet h ↔ h ∈ P.1 := Iff.rfl

/-- `stoneBasisSet` maps binary meets to set intersections. -/
@[simp, grind =]
theorem stoneBasisSet_inf {H : Type u} [DistribLattice H] (a b : H) :
    stoneBasisSet (a ⊓ b) = stoneBasisSet a ∩ stoneBasisSet b := by
  ext P; exact P.1.inf_mem_iff

/-- `stoneBasisSet` maps binary joins to set unions by primality of points in `PrimeFilterSpec H`.
-/
@[simp, grind =]
theorem stoneBasisSet_sup {H : Type u} [DistribLattice H] (a b : H) :
    stoneBasisSet (a ⊔ b) = stoneBasisSet a ∪ stoneBasisSet b := by
  ext P; exact Order.PFilter.sup_mem_iff

/-- `stoneBasisSet ⊤` covers the entire spectrum `PrimeFilterSpec H`. -/
@[simp, grind =]
theorem stoneBasisSet_top {H : Type u} [DistribLattice H] [BoundedOrder H] :
    stoneBasisSet (⊤ : H) = Set.univ := by
  ext P; simp [P.1.top_mem]

/-- `stoneBasisSet ⊥` is the empty subset of `PrimeFilterSpec H`. -/
@[simp, grind =]
theorem stoneBasisSet_bot {H : Type u} [DistribLattice H] [BoundedOrder H] :
    stoneBasisSet (⊥ : H) = ∅ := by
  ext P; simp [P.1.bot_notMem]

/-- `stoneBasisSet` maps finite suprema to finite indexed unions. -/
theorem stoneBasisSet_finsetSup {H : Type u} [DistribLattice H] [BoundedOrder H] {ι : Type*}
    (s : Finset ι) (f : ι → H) :
    stoneBasisSet (s.sup f) = ⋃ i ∈ s, stoneBasisSet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [Finset.sup_insert, stoneBasisSet_sup, ih]

/-- Monotonicity of `stoneBasisSet` with respect to the lattice order on `H`. -/
theorem stoneBasisSet_mono {H : Type u} [DistribLattice H] {a b : H} (hab : a ≤ b) :
    stoneBasisSet a ⊆ stoneBasisSet b :=
  fun P ha ↦ P.1.mem_of_le hab ha

/-- Order-reflection equivalence for `stoneBasisSet`: `stoneBasisSet a ⊆ stoneBasisSet b` holds if
and only if `a ≤ b` in `H`. -/
theorem stoneBasisSet_subset_iff {H : Type u} [DistribLattice H] {a b : H} :
    stoneBasisSet a ⊆ stoneBasisSet b ↔ a ≤ b :=
  ⟨fun h ↦ Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ @h ⟨P, hP⟩ ha,
    stoneBasisSet_mono⟩

/-- Spectral Stone topology on `PrimeFilterSpec H` generated by `Set.range stoneBasisSet`. -/
instance instTopologicalSpacePrimeFilterSpec {H : Type u} [DistribLattice H] :
    TopologicalSpace (PrimeFilterSpec H) :=
  TopologicalSpace.generateFrom (Set.range (stoneBasisSet (H := H)))

/-- Definitional unfolding of the Stone topology on `PrimeFilterSpec H`. -/
lemma topologicalSpacePrimeFilterSpec_def (H : Type u) [DistribLattice H] :
    instTopologicalSpacePrimeFilterSpec (H := H) =
      TopologicalSpace.generateFrom (Set.range (stoneBasisSet (H := H))) := rfl

/-- The family `Set.range stoneBasisSet = {β(h) | h ∈ H}` forms a topological basis for the
topology on `PrimeFilterSpec H`. -/
theorem isTopologicalBasis_stoneBasis (H : Type u) [DistribLattice H] :
    TopologicalSpace.IsTopologicalBasis (Set.range (stoneBasisSet (H := H))) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ P ⟨ha, hb⟩
    exact ⟨stoneBasisSet (a ⊓ b), ⟨a ⊓ b, rfl⟩, P.1.inf_mem ha hb,
      (stoneBasisSet_inf a b).subset⟩
  sUnion_eq := by
    ext P
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, mem_stoneBasisSet_iff,
      Set.mem_univ, iff_true]
    exact P.1.nonempty
  eq_generateFrom := rfl

/-- Every basic set `stoneBasisSet h` is open in `PrimeFilterSpec H`. -/
theorem isOpen_stoneBasisSet {H : Type u} [DistribLattice H] (h : H) :
    IsOpen (stoneBasisSet h) :=
  (isTopologicalBasis_stoneBasis H).isOpen ⟨h, rfl⟩

/-- Stone's representation homomorphism for a Heyting algebra `H`, sending each `h : H` to the open
subset `⟨stoneBasisSet h, isOpen_stoneBasisSet h⟩` of `PrimeFilterSpec H`. -/
def stoneHeytingHom (H : Type u) [HeytingAlgebra H] :
    HeytingHom H (TopologicalSpace.Opens (PrimeFilterSpec H)) where
  toFun h := ⟨stoneBasisSet h, isOpen_stoneBasisSet h⟩
  map_sup' a b := TopologicalSpace.Opens.ext (stoneBasisSet_sup a b)
  map_inf' a b := TopologicalSpace.Opens.ext (stoneBasisSet_inf a b)
  map_bot' := TopologicalSpace.Opens.ext stoneBasisSet_bot
  map_himp' a b := by
    let Oa : TopologicalSpace.Opens (PrimeFilterSpec H) :=
      ⟨stoneBasisSet a, isOpen_stoneBasisSet a⟩
    let Ob : TopologicalSpace.Opens (PrimeFilterSpec H) :=
      ⟨stoneBasisSet b, isOpen_stoneBasisSet b⟩
    refine le_antisymm ?_ ?_
    · rw [le_himp_iff]
      change stoneBasisSet (a ⇨ b) ∩ stoneBasisSet a ⊆ stoneBasisSet b
      rw [← stoneBasisSet_inf]
      exact stoneBasisSet_mono himp_inf_le
    · intro P hP
      have hle : (Oa ⇨ Ob) ⊓ Oa ≤ Ob := himp_inf_le
      have hU : ((Oa ⇨ Ob : TopologicalSpace.Opens (PrimeFilterSpec H)) : Set (PrimeFilterSpec H))
          ∩ stoneBasisSet a ⊆ stoneBasisSet b := hle
      obtain ⟨_, ⟨c, rfl⟩, hPc, hcU⟩ :=
        (isTopologicalBasis_stoneBasis H).isOpen_iff.mp (Oa ⇨ Ob).isOpen P hP
      have hca : c ⊓ a ≤ b := by
        rw [← stoneBasisSet_subset_iff, stoneBasisSet_inf]
        exact (Set.inter_subset_inter_left _ hcU).trans hU
      exact P.1.mem_of_le (le_himp_iff.mpr hca) hPc

/-- Explicit evaluation of `stoneHeytingHom H` on `h : H`. -/
lemma stoneHeytingHom_apply (H : Type u) [HeytingAlgebra H] (h : H) :
    stoneHeytingHom H h = ⟨stoneBasisSet h, isOpen_stoneBasisSet h⟩ := rfl

/-- Underlying set of `stoneHeytingHom H h` is `stoneBasisSet h`. -/
@[simp, grind =]
lemma coe_stoneHeytingHom (H : Type u) [HeytingAlgebra H] (h : H) :
    ((stoneHeytingHom H h : TopologicalSpace.Opens (PrimeFilterSpec H)) :
      Set (PrimeFilterSpec H)) = stoneBasisSet h := rfl

/-- Point membership in `stoneHeytingHom H h` coincides with `h ∈ P.1`. -/
@[simp, grind =]
lemma mem_stoneHeytingHom_iff {H : Type u} [HeytingAlgebra H] {h : H} {P : PrimeFilterSpec H} :
    P ∈ stoneHeytingHom H h ↔ h ∈ P.1 := Iff.rfl

/-- `stoneHeytingHom H` reflects and preserves the partial order: `stoneHeytingHom H a ≤
stoneHeytingHom H b ↔ a ≤ b`. -/
@[grind =]
theorem stoneHeytingHom_le_iff {H : Type u} [HeytingAlgebra H] {a b : H} :
    stoneHeytingHom H a ≤ stoneHeytingHom H b ↔ a ≤ b :=
  stoneBasisSet_subset_iff

/-- Stone's representation theorem for Heyting algebras: `stoneHeytingHom H` is an injective Heyting
algebra homomorphism from `H` into `Opens (PrimeFilterSpec H)`. -/
theorem stoneHeytingHom_injective (H : Type u) [HeytingAlgebra H] :
    Function.Injective (stoneHeytingHom H) :=
  fun _ _ hab ↦ le_antisymm (stoneHeytingHom_le_iff.mp hab.le) (stoneHeytingHom_le_iff.mp hab.ge)

/-- Validity equivalence between any Heyting-algebraic model `M` on `H` and its topologized model
on `Opens (PrimeFilterSpec H)` along `stoneHeytingHom H`. -/
theorem stoneHeytingHom_eval_eq_top_iff {P : Type u} {H : Type v} [HeytingAlgebra H]
    (M : IntAlgebraicModel P H) (φ : IntFormula P) :
    (M.mapHom (stoneHeytingHom H)).eval φ = ⊤ ↔ M.eval φ = ⊤ :=
  eval_eq_top_iff_of_injective M (stoneHeytingHom H) (stoneHeytingHom_injective H) φ

/-- When the Heyting algebra `H` is finite, `stoneHeytingHom H` is surjective onto
`Opens (PrimeFilterSpec H)`. -/
theorem stoneHeytingHom_surjective_of_finite (H : Type u) [HeytingAlgebra H] [Finite H] :
    Function.Surjective (stoneHeytingHom H) := by
  intro U
  let hfin : {a : H | stoneBasisSet a ⊆ U}.Finite := Set.toFinite _
  refine ⟨hfin.toFinset.sup id, TopologicalSpace.Opens.ext ?_⟩
  rw [coe_stoneHeytingHom, stoneBasisSet_finsetSup]
  refine Set.Subset.antisymm ?_ fun P hPU ↦ ?_
  · exact Set.iUnion₂_subset fun a ha ↦ hfin.mem_toFinset.mp ha
  · obtain ⟨_, ⟨a, rfl⟩, hPa, haU⟩ :=
      (isTopologicalBasis_stoneBasis H).isOpen_iff.mp U.isOpen P hPU
    exact Set.mem_iUnion₂.mpr ⟨a, hfin.mem_toFinset.mpr haU, hPa⟩

/-- For any finite Heyting algebra `H`, Stone's representation map yields an order isomorphism
(hence Heyting algebra isomorphism) `H ≃o Opens (PrimeFilterSpec H)`. -/
noncomputable def stoneOrderIsoOfFinite (H : Type u) [HeytingAlgebra H] [Finite H] :
    H ≃o TopologicalSpace.Opens (PrimeFilterSpec H) :=
  { Equiv.ofBijective (stoneHeytingHom H)
      ⟨stoneHeytingHom_injective H, stoneHeytingHom_surjective_of_finite H⟩ with
    map_rel_iff' := stoneHeytingHom_le_iff }

/-- Forward evaluation of `stoneOrderIsoOfFinite H` agrees with `stoneHeytingHom H`. -/
@[simp, grind =]
lemma stoneOrderIsoOfFinite_apply (H : Type u) [HeytingAlgebra H] [Finite H] (h : H) :
    stoneOrderIsoOfFinite H h = stoneHeytingHom H h := rfl

end StoneRepresentation

/-! ### Truth-Value Assignments, Zero-Kernels, Quotients, and Congruences -/

section HomomorphismsAndQuotients

/-- A truth-value assignment (extensional homomorphism) on a Heyting algebra `H` is a surjective
Heyting algebra homomorphism `φ : HeytingHom H Bool` onto the two-element algebra `Bool`. -/
def IsTruthValueAssignment {H : Type u} [HeytingAlgebra H] (φ : HeytingHom H Bool) : Prop :=
  Function.Surjective φ

/-- Definitional unfolding of `IsTruthValueAssignment`. -/
lemma isTruthValueAssignment_def {H : Type u} [HeytingAlgebra H] (φ : HeytingHom H Bool) :
    IsTruthValueAssignment φ = Function.Surjective φ := rfl

/-- Characterization of `IsTruthValueAssignment φ` as surjectivity of `φ`. -/
@[simp, grind =]
lemma isTruthValueAssignment_iff {H : Type u} [HeytingAlgebra H] {φ : HeytingHom H Bool} :
    IsTruthValueAssignment φ ↔ Function.Surjective φ := Iff.rfl

/-- Every Heyting algebra homomorphism `φ : HeytingHom H Bool` into `Bool` is automatically
surjective, since `φ ⊥ = false` and `φ ⊤ = true`. -/
theorem heytingHom_bool_surjective {H : Type u} [HeytingAlgebra H] (φ : HeytingHom H Bool) :
    Function.Surjective φ
  | false => ⟨⊥, map_bot φ⟩
  | true => ⟨⊤, map_top φ⟩

/-- Every `φ : HeytingHom H Bool` satisfies `IsTruthValueAssignment φ`. -/
theorem isTruthValueAssignment_of_heytingHom {H : Type u} [HeytingAlgebra H]
    (φ : HeytingHom H Bool) : IsTruthValueAssignment φ :=
  heytingHom_bool_surjective φ

/-- The zero-kernel `{h : H | φ h = ⊥}` of a Heyting algebra homomorphism `φ : HeytingHom H K`,
consisting of all elements falsified by `φ`. -/
def heytingZeroKer {H : Type u} {K : Type v} [HeytingAlgebra H] [HeytingAlgebra K]
    (φ : HeytingHom H K) : Set H :=
  {h : H | φ h = ⊥}

/-- Definitional unfolding of `heytingZeroKer`. -/
lemma heytingZeroKer_def {H : Type u} {K : Type v} [HeytingAlgebra H] [HeytingAlgebra K]
    (φ : HeytingHom H K) : heytingZeroKer φ = {h : H | φ h = ⊥} := rfl

/-- Membership in `heytingZeroKer φ` holds iff `φ h = ⊥`. -/
@[simp, grind =]
lemma mem_heytingZeroKer_iff {H : Type u} {K : Type v} [HeytingAlgebra H] [HeytingAlgebra K]
    {φ : HeytingHom H K} {h : H} : h ∈ heytingZeroKer φ ↔ φ h = ⊥ := Iff.rfl

/-- The zero-kernel `heytingZeroKer φ` bundled as an `Order.Ideal H`. -/
def heytingZeroKerIdeal {H : Type u} {K : Type v} [HeytingAlgebra H] [HeytingAlgebra K]
    (φ : HeytingHom H K) : Order.Ideal H where
  carrier := heytingZeroKer φ
  lower' _ _ hab hb := le_bot_iff.mp ((OrderHomClass.mono φ hab).trans_eq hb)
  nonempty' := ⟨⊥, map_bot φ⟩
  directed' a ha b hb := ⟨a ⊔ b, by rw [mem_heytingZeroKer_iff, map_sup, ha, hb, bot_sup_eq],
    le_sup_left, le_sup_right⟩

/-- Underlying set of `heytingZeroKerIdeal φ` is `heytingZeroKer φ`. -/
@[simp, grind =]
lemma coe_heytingZeroKerIdeal {H : Type u} {K : Type v} [HeytingAlgebra H] [HeytingAlgebra K]
    (φ : HeytingHom H K) : (heytingZeroKerIdeal φ : Set H) = heytingZeroKer φ := rfl

/-- Membership in `heytingZeroKerIdeal φ` holds iff `φ h = ⊥`. -/
@[simp, grind =]
lemma mem_heytingZeroKerIdeal_iff {H : Type u} {K : Type v} [HeytingAlgebra H] [HeytingAlgebra K]
    {φ : HeytingHom H K} {h : H} : h ∈ heytingZeroKerIdeal φ ↔ φ h = ⊥ := Iff.rfl

/-- When the codomain `K` is nontrivial, `heytingZeroKerIdeal φ` is a proper ideal of `H`. -/
instance isProper_heytingZeroKerIdeal {H : Type u} {K : Type v} [HeytingAlgebra H]
    [HeytingAlgebra K] [Nontrivial K] (φ : HeytingHom H K) :
    (heytingZeroKerIdeal φ).IsProper :=
  Order.Ideal.isProper_of_notMem (p := (⊤ : H)) <| by
    rw [mem_heytingZeroKerIdeal_iff, map_top]
    exact top_ne_bot

/-- For any truth-value homomorphism `φ : HeytingHom H Bool`, its zero-kernel ideal is prime. -/
instance isPrime_heytingZeroKerIdeal_bool {H : Type u} [HeytingAlgebra H]
    (φ : HeytingHom H Bool) : (heytingZeroKerIdeal φ).IsPrime := by
  refine Order.Ideal.IsPrime.of_mem_or_mem fun {x y} hxy ↦ ?_
  rw [mem_heytingZeroKerIdeal_iff, map_inf] at hxy
  cases hx : φ x <;> cases hy : φ y
  · exact Or.inl hx
  · exact Or.inl hx
  · exact Or.inr hy
  · rw [hx, hy] at hxy; cases hxy

/-! #### Counterexamples to Literal Ideal-Quotient Relations -/

/-- First literal ideal relation $x R y \iff (x \Rightarrow y \in I \leftrightarrow
y \Rightarrow x \in I)$ on a Heyting algebra `H`. -/
def idealIffRel {H : Type u} [HeytingAlgebra H] (I : Order.Ideal H) (x y : H) : Prop :=
  x ⇨ y ∈ I ↔ y ⇨ x ∈ I

/-- Definitional unfolding of `idealIffRel`. -/
lemma idealIffRel_def {H : Type u} [HeytingAlgebra H] (I : Order.Ideal H) (x y : H) :
    idealIffRel I x y = (x ⇨ y ∈ I ↔ y ⇨ x ∈ I) := rfl

/-- Pointwise characterization of `idealIffRel`. -/
@[simp, grind =]
lemma idealIffRel_iff {H : Type u} [HeytingAlgebra H] {I : Order.Ideal H} {x y : H} :
    idealIffRel I x y ↔ (x ⇨ y ∈ I ↔ y ⇨ x ∈ I) := Iff.rfl

/-- Second literal ideal relation $x R y \iff (x \Rightarrow y) \wedge (y \Rightarrow x) \in I$ on
a Heyting algebra `H`. -/
def idealInfHimpRel {H : Type u} [HeytingAlgebra H] (I : Order.Ideal H) (x y : H) : Prop :=
  (x ⇨ y) ⊓ (y ⇨ x) ∈ I

/-- Definitional unfolding of `idealInfHimpRel`. -/
lemma idealInfHimpRel_def {H : Type u} [HeytingAlgebra H] (I : Order.Ideal H) (x y : H) :
    idealInfHimpRel I x y = ((x ⇨ y) ⊓ (y ⇨ x) ∈ I) := rfl

/-- Pointwise characterization of `idealInfHimpRel`. -/
@[simp, grind =]
lemma idealInfHimpRel_iff {H : Type u} [HeytingAlgebra H] {I : Order.Ideal H} {x y : H} :
    idealInfHimpRel I x y ↔ (x ⇨ y) ⊓ (y ⇨ x) ∈ I := Iff.rfl

/-- Whenever `(⊤ : H) ∉ I` (i.e. `I` is a proper ideal), `idealInfHimpRel I` is irreflexive at
every element `x : H`, hence is never an equivalence relation on a nonempty carrier. -/
theorem not_refl_idealInfHimpRel {H : Type u} [HeytingAlgebra H] {I : Order.Ideal H}
    (hI : (⊤ : H) ∉ I) (x : H) : ¬ idealInfHimpRel I x x := by
  rw [idealInfHimpRel_iff, himp_self, inf_idem]
  exact hI

/-- Principal proper ideal `{0, 1}` generated by `1` in the three-element Heyting algebra `Fin 3`.
-/
def fin3Ideal : Order.Ideal (Fin 3) := Order.Ideal.principal 1

/-- Definitional unfolding of `fin3Ideal`. -/
lemma fin3Ideal_def : fin3Ideal = Order.Ideal.principal 1 := rfl

/-- Membership in `fin3Ideal` holds iff `x ≤ 1`. -/
@[simp, grind =]
lemma mem_fin3Ideal_iff {x : Fin 3} : x ∈ fin3Ideal ↔ x ≤ 1 := Order.Ideal.mem_principal

/-- The intermediate element `1 : Fin 3` belongs to `fin3Ideal`. -/
theorem one_mem_fin3Ideal : (1 : Fin 3) ∈ fin3Ideal := Order.Ideal.mem_principal_self

/-- The top element `⊤ = 2` of `Fin 3` does not belong to `fin3Ideal`. -/
theorem top_notMem_fin3Ideal : (⊤ : Fin 3) ∉ fin3Ideal := by
  rw [mem_fin3Ideal_iff]; decide

/-- `fin3Ideal` is a proper ideal of `Fin 3`. -/
instance instIsProperFin3Ideal : fin3Ideal.IsProper :=
  Order.Ideal.isProper_of_notMem top_notMem_fin3Ideal

/-- On `Fin 3`, the relation `idealIffRel fin3Ideal` reduces to equality `x = y`, so `1 ∈ fin3Ideal`
is not identified with `0 = ⊥`. -/
theorem idealIffRel_fin3_eq (x y : Fin 3) : idealIffRel fin3Ideal x y ↔ x = y := by
  rw [idealIffRel_iff, mem_fin3Ideal_iff, mem_fin3Ideal_iff]
  revert x y; decide

/-- Every Heyting algebra homomorphism from `Fin 3` into a nontrivial Heyting algebra `K` sends the
dense element `1 : Fin 3` to a nonzero element (`φ 1 ≠ ⊥`), so no nontrivial quotient of `Fin 3`
can collapse `fin3Ideal = {0, 1}` to `⊥`. -/
theorem heytingHom_fin3_one_ne_bot {K : Type u} [HeytingAlgebra K] [Nontrivial K]
    (φ : HeytingHom (Fin 3) K) : φ 1 ≠ ⊥ := by
  intro h1
  have hc : (1 : Fin 3)ᶜ = ⊥ := by decide
  have htop_eq_bot : (⊤ : K) = ⊥ := by
    calc (⊤ : K) = (⊥ : K)ᶜ := compl_bot.symm
      _ = (φ 1)ᶜ := by rw [h1]
      _ = φ ((1 : Fin 3)ᶜ) := (map_compl φ 1).symm
      _ = φ ⊥ := by rw [hc]
      _ = ⊥ := map_bot φ
  exact bot_ne_top htop_eq_bot.symm

/-- No Heyting algebra homomorphism from `Fin 3` into a nontrivial Heyting algebra `K` has
zero-kernel containing `fin3Ideal`. -/
theorem not_exists_heytingHom_fin3_zeroKer_superset (K : Type u) [HeytingAlgebra K] [Nontrivial K] :
    ¬ ∃ φ : HeytingHom (Fin 3) K, (fin3Ideal : Set (Fin 3)) ⊆ heytingZeroKer φ := by
  rintro ⟨φ, hsub⟩
  exact heytingHom_fin3_one_ne_bot φ (hsub one_mem_fin3Ideal)

/-! #### Repaired Filter Quotients and Quotient Chains to `Bool` -/

/-- Canonical quotient homomorphism `H → H ⧸ F` modulo an order filter `F : Order.PFilter H`. -/
def filterQuotientMk {H : Type u} [HeytingAlgebra H] (F : Order.PFilter H) :
    HeytingHom H (H ⧸ F) :=
  Order.PFilter.heytingMk F

/-- Definitional unfolding of `filterQuotientMk`. -/
lemma filterQuotientMk_def {H : Type u} [HeytingAlgebra H] (F : Order.PFilter H) :
    filterQuotientMk F = Order.PFilter.heytingMk F := rfl

/-- For any order filter `F` on a Heyting algebra `H`, `filterQuotientMk F : HeytingHom H (H ⧸ F)`
is surjective. -/
theorem filterQuotientMk_surjective {H : Type u} [HeytingAlgebra H] (F : Order.PFilter H) :
    Function.Surjective (filterQuotientMk F) :=
  F.heytingMk_surjective

/-- Equivalence-class equality in `H ⧸ F`: `filterQuotientMk F x = filterQuotientMk F y` holds if
and only if `(x ⇨ y) ⊓ (y ⇨ x) ∈ F`. -/
@[simp, grind =]
theorem filterQuotientMk_eq_iff {H : Type u} [HeytingAlgebra H] {F : Order.PFilter H} {x y : H} :
    filterQuotientMk F x = filterQuotientMk F y ↔ (x ⇨ y) ⊓ (y ⇨ x) ∈ F := by
  rw [filterQuotientMk_def, Order.PFilter.heytingMk_eq_heytingMk_iff, F.inf_mem_iff]

/-- Order comparison in `H ⧸ F`: `filterQuotientMk F x ≤ filterQuotientMk F y` iff `x ⇨ y ∈ F`. -/
@[simp, grind =]
theorem filterQuotientMk_le_iff {H : Type u} [HeytingAlgebra H] {F : Order.PFilter H} {x y : H} :
    filterQuotientMk F x ≤ filterQuotientMk F y ↔ x ⇨ y ∈ F :=
  Order.PFilter.heytingMk_le_heytingMk

/-- Repaired implication characterization in `H ⧸ F`: `[z]_F ≤ [x]_F ⇨ [y]_F` holds if and only if
`z ⇨ (x ⇨ y) ∈ F`. -/
@[grind =]
theorem filterQuotientMk_le_himp_iff {H : Type u} [HeytingAlgebra H] {F : Order.PFilter H}
    {x y z : H} :
    filterQuotientMk F z ≤ filterQuotientMk F x ⇨ filterQuotientMk F y ↔ z ⇨ (x ⇨ y) ∈ F := by
  rw [← map_himp, filterQuotientMk_le_iff]

/-- An element `x : H` collapses to `⊤` in `H ⧸ F` if and only if `x ∈ F`. -/
@[simp, grind =]
theorem filterQuotientMk_eq_top_iff {H : Type u} [HeytingAlgebra H] {F : Order.PFilter H}
    {x : H} : filterQuotientMk F x = ⊤ ↔ x ∈ F :=
  Order.PFilter.heytingMk_eq_top

/-- In the quotient `H ⧸ M` by a maximal proper filter `M`, `⊥ ≠ ⊤` and every class equals either
`⊤` or `⊥`. -/
theorem maximalFilter_quotient_dichotomy {H : Type u} [HeytingAlgebra H] {M : Order.PFilter H}
    (hM : Maximal (fun G : Order.PFilter H ↦ (⊥ : H) ∉ G) M) :
    (⊥ : H ⧸ M) ≠ ⊤ ∧ ∀ q : H ⧸ M, q = ⊤ ∨ q = ⊥ := by
  have hop : HeytingAlgebra.IsOpremum (⊥ : H ⧸ M) := by
    rw [← map_bot M.heytingMk]
    exact Order.PFilter.isOpremum_heytingMk_of_maximal_notMem hM
  obtain ⟨hlt, hmax⟩ := HeytingAlgebra.isOpremum_iff.mp hop
  refine ⟨hlt.ne, fun q ↦ ?_⟩
  by_cases hq : q = ⊤
  · exact Or.inl hq
  · exact Or.inr (le_bot_iff.mp (hmax q (lt_top_iff_ne_top.mpr hq)))

/-- For any maximal proper filter `M` of a Heyting algebra `H`, the quotient `H ⧸ M` is
order-isomorphic to the two-element Boolean/Heyting algebra `Bool`. -/
noncomputable def maximalFilterQuotientOrderIsoBool {H : Type u} [HeytingAlgebra H]
    {M : Order.PFilter H} (hM : Maximal (fun G : Order.PFilter H ↦ (⊥ : H) ∉ G) M) :
    (H ⧸ M) ≃o Bool where
  toFun q := by classical exact decide (q = ⊤)
  invFun b := if b then ⊤ else ⊥
  left_inv q := by
    classical
    obtain ⟨hne, hdich⟩ := maximalFilter_quotient_dichotomy hM
    rcases hdich q with rfl | rfl <;> simp [hne]
  right_inv b := by
    classical
    obtain ⟨hne, -⟩ := maximalFilter_quotient_dichotomy hM
    cases b <;> simp [hne]
  map_rel_iff' {q₁ q₂} := by
    classical
    obtain ⟨hne, hdich⟩ := maximalFilter_quotient_dichotomy hM
    rcases hdich q₁ with rfl | rfl <;> rcases hdich q₂ with rfl | rfl <;> simp [hne, hne.symm]

/-- Every proper filter `F₀` on a Heyting algebra `H` extends to a maximal proper filter `M ≥ F₀`
whose quotient `H ⧸ M` is order-isomorphic to `Bool`. -/
theorem exists_maximalFilter_quotient_orderIso_bool_of_notMem {H : Type u} [HeytingAlgebra H]
    {F₀ : Order.PFilter H} (hF₀ : (⊥ : H) ∉ F₀) :
    ∃ M : Order.PFilter H,
      F₀ ≤ M ∧ Maximal (fun G : Order.PFilter H ↦ (⊥ : H) ∉ G) M ∧ Nonempty ((H ⧸ M) ≃o Bool) := by
  obtain ⟨M, hle, hM⟩ := Order.PFilter.exists_le_maximal_notMem hF₀
  exact ⟨M, hle, hM, ⟨maximalFilterQuotientOrderIsoBool hM⟩⟩

/-- Every nontrivial Heyting algebra `H` admits a maximal proper filter `M` whose quotient `H ⧸ M`
is order-isomorphic to the two-element algebra `Bool`. -/
theorem nonempty_maximalFilter_quotient_orderIso_bool (H : Type u) [HeytingAlgebra H]
    [Nontrivial H] :
    ∃ M : Order.PFilter H,
      Maximal (fun G : Order.PFilter H ↦ (⊥ : H) ∉ G) M ∧ Nonempty ((H ⧸ M) ≃o Bool) := by
  have hbot : (⊥ : H) ∉ (⊥ : Order.PFilter H) := by
    rw [Order.PFilter.mem_bot]; exact bot_ne_top
  obtain ⟨M, -, hM, hiso⟩ := exists_maximalFilter_quotient_orderIso_bool_of_notMem hbot
  exact ⟨M, hM, hiso⟩

private noncomputable def heytingHomOfOrderIso {A : Type u} {B : Type v} [HeytingAlgebra A]
    [HeytingAlgebra B] (e : A ≃o B) : HeytingHom A B where
  toFun := e
  map_sup' := e.map_sup
  map_inf' := e.map_inf
  map_bot' := e.map_bot
  map_himp' a b := by
    refine le_antisymm
      (le_himp_iff.mpr ((e.map_inf (a ⇨ b) a).symm.trans_le (e.monotone himp_inf_le))) ?_
    have hle : e.symm (e a ⇨ e b) ≤ a ⇨ b := le_himp_iff.mpr <| calc
      e.symm (e a ⇨ e b) ⊓ a
          = e.symm (e a ⇨ e b) ⊓ e.symm (e a) := by rw [e.symm_apply_apply]
        _ = e.symm ((e a ⇨ e b) ⊓ e a) := (e.symm.map_inf _ _).symm
        _ ≤ e.symm (e b) := e.symm.monotone himp_inf_le
        _ = b := e.symm_apply_apply b
    calc e a ⇨ e b = e (e.symm (e a ⇨ e b)) := (e.apply_symm_apply _).symm
      _ ≤ e (a ⇨ b) := e.monotone hle

/-- Every proper filter `F₀` on `H` admits a surjective truth-value assignment `H ⧸ F₀ → Bool`
whose composite with `filterQuotientMk F₀` sends all of `F₀` to `true`. -/
theorem exists_truthValueAssignment_factoring_filterQuotient {H : Type u} [HeytingAlgebra H]
    {F₀ : Order.PFilter H} (hF₀ : (⊥ : H) ∉ F₀) :
    ∃ ψ : HeytingHom (H ⧸ F₀) Bool,
      IsTruthValueAssignment (ψ.comp (filterQuotientMk F₀)) ∧
        ∀ x ∈ F₀, ψ (filterQuotientMk F₀ x) = true := by
  obtain ⟨M, hle, hM⟩ := Order.PFilter.exists_le_maximal_notMem hF₀
  let πM : HeytingHom H Bool :=
    (heytingHomOfOrderIso (maximalFilterQuotientOrderIsoBool hM)).comp M.heytingMk
  have hker : F₀ ≤ πM.ker := fun x hx ↦ by
    rw [HeytingHom.mem_ker, HeytingHom.comp_apply]
    change maximalFilterQuotientOrderIsoBool hM (M.heytingMk x) = (⊤ : Bool)
    rw [Order.PFilter.heytingMk_eq_top.mpr (hle hx), OrderIso.map_top]
  refine ⟨F₀.heytingLift πM hker, isTruthValueAssignment_of_heytingHom _, fun x hx ↦ ?_⟩
  change F₀.heytingLift πM hker (F₀.heytingMk x) = (⊤ : Bool)
  rw [Order.PFilter.heytingLift_mk, ← HeytingHom.mem_ker]
  exact hker hx

/-- A Heyting algebra `H` admits a truth-value assignment `HeytingHom H Bool` if and only if `H` is
nontrivial. -/
theorem nonempty_heytingHom_bool_iff_nontrivial (H : Type u) [HeytingAlgebra H] :
    Nonempty (HeytingHom H Bool) ↔ Nontrivial H := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ Bool.false_ne_true ?_⟩⟩, fun _ ↦ ?_⟩
  · calc false = φ ⊥ := (map_bot φ).symm
      _ = φ ⊤ := congrArg φ h
      _ = true := map_top φ
  · have hbot : (⊥ : H) ∉ (⊥ : Order.PFilter H) := by
      rw [Order.PFilter.mem_bot]; exact bot_ne_top
    obtain ⟨ψ, -, -⟩ := exists_truthValueAssignment_factoring_filterQuotient hbot
    exact ⟨ψ.comp (filterQuotientMk ⊥)⟩

/-! #### General Heyting Algebra Congruences and Quotients -/

/-- A congruence relation on a Heyting algebra `H`: an equivalence relation (`Setoid H`) respecting
binary joins `⊔`, binary meets `⊓`, and Heyting implications `⇨`. -/
structure HeytingCongruence (H : Type u) [HeytingAlgebra H] extends Setoid H where
  /-- Compatibility of the equivalence relation with binary joins `⊔`. -/
  sup' : ∀ {a b c d : H}, r a b → r c d → r (a ⊔ c) (b ⊔ d)
  /-- Compatibility of the equivalence relation with binary meets `⊓`. -/
  inf' : ∀ {a b c d : H}, r a b → r c d → r (a ⊓ c) (b ⊓ d)
  /-- Compatibility of the equivalence relation with Heyting implications `⇨`. -/
  himp' : ∀ {a b c d : H}, r a b → r c d → r (a ⇨ c) (b ⇨ d)

namespace HeytingCongruence

variable {H : Type u} [HeytingAlgebra H]

/-- Two Heyting congruences are equal iff they relate the same pairs of elements. -/
@[ext]
theorem ext {C₁ C₂ : HeytingCongruence H} (h : ∀ a b, C₁.r a b ↔ C₂.r a b) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; exact Setoid.ext h

/-- Quotient carrier of a Heyting algebra `H` modulo a congruence `C : HeytingCongruence H`. -/
abbrev Quotient (C : HeytingCongruence H) : Type u :=
  _root_.Quotient C.toSetoid

/-- Definitional unfolding of `HeytingCongruence.Quotient`. -/
lemma quotient_def (C : HeytingCongruence H) :
    C.Quotient = _root_.Quotient C.toSetoid := rfl

private lemma inf_himp_inf_eq (a b c : H) : a ⊓ (b ⇨ ((a ⊓ b) ⊓ c)) = a ⊓ (b ⇨ c) :=
  le_antisymm (inf_le_inf_left a (himp_le_himp_left inf_le_right))
    (le_inf inf_le_left (le_himp_iff.mpr <| calc
      (a ⊓ (b ⇨ c)) ⊓ b = (a ⊓ b) ⊓ (b ⊓ (b ⇨ c)) := by ac_rfl
      _ ≤ (a ⊓ b) ⊓ c := inf_le_inf_left _ inf_himp_le))

/-- Constructive `HeytingAlgebra` structure on `C.Quotient` induced by `C : HeytingCongruence H`.
-/
instance instHeytingAlgebraQuotient (C : HeytingCongruence H) : HeytingAlgebra C.Quotient where
  sup := _root_.Quotient.map₂ (sa := C.toSetoid) (sb := C.toSetoid) (sc := C.toSetoid)
    (· ⊔ ·) fun _ _ hab _ _ hcd ↦ C.sup' hab hcd
  inf := _root_.Quotient.map₂ (sa := C.toSetoid) (sb := C.toSetoid) (sc := C.toSetoid)
    (· ⊓ ·) fun _ _ hab _ _ hcd ↦ C.inf' hab hcd
  himp := _root_.Quotient.map₂ (sa := C.toSetoid) (sb := C.toSetoid) (sc := C.toSetoid)
    (· ⇨ ·) fun _ _ hab _ _ hcd ↦ C.himp' hab hcd
  compl q := _root_.Quotient.map₂ (sa := C.toSetoid) (sb := C.toSetoid) (sc := C.toSetoid)
    (· ⇨ ·) (fun _ _ hab _ _ hcd ↦ C.himp' hab hcd) q (_root_.Quotient.mk C.toSetoid ⊥)
  top := _root_.Quotient.mk C.toSetoid ⊤
  bot := _root_.Quotient.mk C.toSetoid ⊥
  le := _root_.Quotient.lift₂ (s₁ := C.toSetoid) (s₂ := C.toSetoid)
    (fun a b ↦ C.r (a ⊓ b) a) fun _ _ _ _ ha hb ↦ propext
      ⟨fun h ↦ C.iseqv.trans (C.inf' (C.iseqv.symm ha) (C.iseqv.symm hb)) (C.iseqv.trans h ha),
        fun h ↦ C.iseqv.trans (C.inf' ha hb) (C.iseqv.trans h (C.iseqv.symm ha))⟩
  le_refl := _root_.Quotient.ind fun a ↦ by
    change C.r (a ⊓ a) a; rw [inf_idem]
  le_trans q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    induction q₃ using _root_.Quotient.ind with | _ c =>
    intro (hab : C.r (a ⊓ b) a) (hbc : C.r (b ⊓ c) b)
    change C.r (a ⊓ c) a
    have h1 : C.r (a ⊓ c) ((a ⊓ b) ⊓ c) := C.inf' (C.iseqv.symm hab) (C.iseqv.refl c)
    have h2 : C.r (a ⊓ (b ⊓ c)) (a ⊓ b) := C.inf' (C.iseqv.refl a) hbc
    rw [← inf_assoc] at h2
    exact C.iseqv.trans h1 (C.iseqv.trans h2 hab)
  le_antisymm q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    intro (hab : C.r (a ⊓ b) a) (hba : C.r (b ⊓ a) b)
    apply _root_.Quotient.sound
    rw [inf_comm] at hba
    exact C.iseqv.trans (C.iseqv.symm hab) hba
  le_sup_left q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    change C.r (a ⊓ (a ⊔ b)) a
    rw [inf_sup_self]
  le_sup_right q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    change C.r (b ⊓ (a ⊔ b)) b
    rw [sup_comm, inf_sup_self]
  sup_le q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    induction q₃ using _root_.Quotient.ind with | _ c =>
    intro (hac : C.r (a ⊓ c) a) (hbc : C.r (b ⊓ c) b)
    change C.r ((a ⊔ b) ⊓ c) (a ⊔ b)
    rw [inf_sup_right]
    exact C.sup' hac hbc
  inf_le_left q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    change C.r ((a ⊓ b) ⊓ a) (a ⊓ b)
    have heq : (a ⊓ b) ⊓ a = a ⊓ b := by ac_rfl
    rw [heq]
  inf_le_right q₁ q₂ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    change C.r ((a ⊓ b) ⊓ b) (a ⊓ b)
    have heq : (a ⊓ b) ⊓ b = a ⊓ b := by ac_rfl
    rw [heq]
  le_inf q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind with | _ c =>
    induction q₂ using _root_.Quotient.ind with | _ a =>
    induction q₃ using _root_.Quotient.ind with | _ b =>
    intro (hca : C.r (c ⊓ a) c) (hcb : C.r (c ⊓ b) c)
    change C.r (c ⊓ (a ⊓ b)) c
    rw [← inf_assoc]
    exact C.iseqv.trans (C.inf' hca (C.iseqv.refl b)) hcb
  le_top := _root_.Quotient.ind fun a ↦ by
    change C.r (a ⊓ ⊤) a; rw [inf_top_eq]
  bot_le := _root_.Quotient.ind fun a ↦ by
    change C.r (⊥ ⊓ a) ⊥; rw [bot_inf_eq]
  le_himp_iff q₁ q₂ q₃ := by
    induction q₁ using _root_.Quotient.ind with | _ a =>
    induction q₂ using _root_.Quotient.ind with | _ b =>
    induction q₃ using _root_.Quotient.ind with | _ c =>
    change C.r (a ⊓ (b ⇨ c)) a ↔ C.r ((a ⊓ b) ⊓ c) (a ⊓ b)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : C.r ((a ⊓ b) ⊓ c) (((a ⊓ (b ⇨ c)) ⊓ b) ⊓ c) :=
        C.inf' (C.inf' (C.iseqv.symm h) (C.iseqv.refl b)) (C.iseqv.refl c)
      have hstep : ((a ⊓ (b ⇨ c)) ⊓ b) ⊓ c = (a ⊓ (b ⇨ c)) ⊓ b :=
        inf_eq_left.mpr ((inf_assoc a (b ⇨ c) b).trans_le (inf_le_right.trans himp_inf_le))
      rw [hstep] at h1
      exact C.iseqv.trans h1 (C.inf' h (C.iseqv.refl b))
    · have h1 : C.r (a ⊓ (b ⇨ ((a ⊓ b) ⊓ c))) (a ⊓ (b ⇨ (a ⊓ b))) :=
        C.inf' (C.iseqv.refl a) (C.himp' (C.iseqv.refl b) h)
      have ha : a ⊓ (b ⇨ (a ⊓ b)) = a := inf_eq_left.mpr (le_himp_iff.mpr le_rfl)
      rw [inf_himp_inf_eq a b c, ha] at h1
      exact h1
  himp_bot _ := rfl

/-- Canonical surjective Heyting algebra homomorphism `H → C.Quotient` modulo `C`. -/
def mkHom (C : HeytingCongruence H) : HeytingHom H C.Quotient where
  toFun := _root_.Quotient.mk C.toSetoid
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

/-- Definitional unfolding of `HeytingCongruence.mkHom`. -/
lemma mkHom_def (C : HeytingCongruence H) :
    (C.mkHom : H → C.Quotient) = _root_.Quotient.mk C.toSetoid := rfl

/-- The quotient projection `C.mkHom : HeytingHom H C.Quotient` is surjective. -/
theorem mkHom_surjective (C : HeytingCongruence H) : Function.Surjective C.mkHom :=
  _root_.Quotient.mk_surjective

/-- Two elements map to the same quotient class under `C.mkHom` iff they are related by `C`. -/
@[simp, grind =]
theorem mkHom_eq_iff (C : HeytingCongruence H) {a b : H} :
    C.mkHom a = C.mkHom b ↔ C.r a b :=
  _root_.Quotient.eq

/-- Canonical instantiation of `HeytingCongruence H` from an order filter `F : Order.PFilter H`. -/
def ofPFilter (F : Order.PFilter H) : HeytingCongruence H where
  toSetoid := F.heytingSetoid
  sup' ha hb := ⟨F.sup_himp_sup_mem ha.1 hb.1, F.sup_himp_sup_mem ha.2 hb.2⟩
  inf' ha hb := ⟨F.inf_himp_inf_mem ha.1 hb.1, F.inf_himp_inf_mem ha.2 hb.2⟩
  himp' ha hb := ⟨F.himp_himp_himp_mem ha.2 hb.1, F.himp_himp_himp_mem ha.1 hb.2⟩

/-- Relational characterization of `HeytingCongruence.ofPFilter F`. -/
@[simp]
lemma ofPFilter_rel {F : Order.PFilter H} {a b : H} :
    (ofPFilter F).r a b ↔ a ⇨ b ∈ F ∧ b ⇨ a ∈ F := Iff.rfl

variable (H) in
/-- Bijection between Heyting congruences on `H` and order filters on `H` via `C ↦ C.mkHom.ker` and
`HeytingCongruence.ofPFilter`. -/
def equivPFilter : HeytingCongruence H ≃ Order.PFilter H where
  toFun C := C.mkHom.ker
  invFun := ofPFilter
  left_inv C := ext fun a b ↦ by
    rw [ofPFilter_rel, HeytingHom.mem_ker, HeytingHom.mem_ker, ← map_top C.mkHom,
      mkHom_eq_iff, mkHom_eq_iff]
    refine ⟨fun ⟨hab, hba⟩ ↦ ?_, fun hab ↦ ?_⟩
    · have ha : a ⊓ (a ⇨ b) = a ⊓ b := le_antisymm (le_inf inf_le_left inf_himp_le)
        (inf_le_inf_left a le_himp)
      have hb : b ⊓ (b ⇨ a) = a ⊓ b := le_antisymm (le_inf inf_himp_le inf_le_left)
        ((inf_comm a b).trans_le (inf_le_inf_left b le_himp))
      have h1 : C.r a (a ⊓ b) := by
        have h1' := C.inf' (C.iseqv.refl a) (C.iseqv.symm hab)
        rwa [inf_top_eq, ha] at h1'
      have h2 : C.r b (a ⊓ b) := by
        have h2' := C.inf' (C.iseqv.refl b) (C.iseqv.symm hba)
        rwa [inf_top_eq, hb] at h2'
      exact C.iseqv.trans h1 (C.iseqv.symm h2)
    · refine ⟨?_, ?_⟩
      · have h1 := C.himp' hab (C.iseqv.refl b)
        rwa [himp_self] at h1
      · have h2 := C.himp' (C.iseqv.symm hab) (C.iseqv.refl a)
        rwa [himp_self] at h2
  right_inv F := SetLike.ext fun a ↦ by
    rw [HeytingHom.mem_ker, ← map_top (ofPFilter F).mkHom, mkHom_eq_iff, ofPFilter_rel,
      himp_top, top_himp]
    exact ⟨fun h ↦ h.2, fun ha ↦ ⟨F.top_mem, ha⟩⟩

end HeytingCongruence

end HomomorphismsAndQuotients

end Papers.arxiv_2411_07363
