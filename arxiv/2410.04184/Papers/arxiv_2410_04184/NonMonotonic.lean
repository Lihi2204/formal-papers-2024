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

public import Papers.arxiv_2410_04184.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Order
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases

/-!
# Non-monotonic Conditionals and KLM Postulates in Extended Formal Contexts

This module formalizes Section 4 and the Appendix of *Non-monotonic Extensions to Formal Concept
Analysis via Object Preferences* (`arXiv:2410.04184`):

## Main results

* **Theorem 1** (`properties minimised-return operator`, `main.tex:293-304`):
  `ExtendedFormalContext.minReturn_extensive`, `ExtendedFormalContext.minReturn_idempotent`,
  `ExtendedFormalContext.minDeriv_minReturn_eq`, and `exists_minReturn_not_monotone`.
* **Appendix Lemma 1** (`lemma 1`, `main.tex:706-715`): `FormalContext.attrDeriv_union`.
* **Appendix Lemma 2** (`lemma-imp`, `main.tex:717-726`):
  `ExtendedFormalContext.minDeriv_union_eq_of_respectsNonMonCond`.
* **Theorem 2** (`Satisfies rational consequence`, `main.tex:363-366`, Appendix
  `main.tex:681-762`):
  - The six postulates Reflexivity, Left Logical Equivalence, Right Weakening, Cut, And, and
    Cautious Monotonicity hold for every finite extended formal context
    (`ExtendedFormalContext.respectsNonMonCond_isCumulative`).
  - Rational Monotonicity does **not** hold for arbitrary partial orders
    (`exists_extendedFormalContext_not_rationalMonotonicity`, even under `IsValidOrder`).
  - Under modularity of the object preference order (`IsModular`), Rational Monotonicity and all
    seven postulates of `IsRationalAttrConsequenceStar` hold
    (`ExtendedFormalContext.respectsNonMonCond_isRationalStar_of_modular`), and modularity is
    exact/sharp (`not_isModular_exists_not_rationalMonotonicity`).
* **Section 3.4 instantiation**: `rankedValuation_isRationalConsequence` witnesses all eight KLM
  postulates of `IsRationalConsequence` on a finite ranked valuation space.
-/

public section

namespace Papers.arxiv_2410_04184

/-! ### Appendix Lemma 1: Union-intersection law for attribute derivation -/

/-- **Appendix Lemma 1** (`lemma 1`, `main.tex:706-715`): for any attribute sets `A, B ⊆ M`,
`A' ∩ B' = (A ∪ B)'`. -/
theorem FormalContext.attrDeriv_union {G M : Type*} (K : FormalContext G M) (A B : Set M) :
    K.attrDeriv A ∩ K.attrDeriv B = K.attrDeriv (A ∪ B) :=
  (lowerPolar_union K.incidence A B).symm

/-- Context-level negation remark (`main.tex:360`): `¬ (𝕂 ⊨ A → B)` does not imply
`𝕂 ⊨ A → ¬B`. -/
theorem exists_not_respectsImp_and_not_respectsNegImp :
    ∃ (G M : Type) (_ : Finite G) (_ : Nonempty G) (_ : Finite M) (_ : Nonempty M)
      (K : FormalContext G M) (A B : Set M),
      ¬ K.RespectsImp A B ∧ ¬ K.RespectsNegImp A B := by
  let K : FormalContext (Fin 2) (Fin 2) :=
    ⟨fun g m ↦ m = 0 ∨ g = 0⟩
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    K, {0}, {1}, ?_, ?_⟩
  · rw [K.respectsImp_iff_attrDeriv_subset]
    intro hSub
    have h1 : (1 : Fin 2) ∈ K.attrDeriv {0} := by
      intro m hm
      simp only [Set.mem_singleton_iff] at hm
      exact Or.inl hm
    have h1' : (1 : Fin 2) ∈ K.attrDeriv {1} := hSub h1
    have hbad : K.incidence 1 1 := h1' rfl
    rcases hbad with h01 | h10
    · exact absurd h01 (by decide)
    · exact absurd h10 (by decide)
  · rw [K.respectsNegImp_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    push Not
    refine ⟨0, ?_, ?_⟩
    · intro m hm
      simp only [Set.mem_singleton_iff] at hm
      exact Or.inl hm
    · intro m _
      exact Or.inr rfl

namespace ExtendedFormalContext

variable {G M : Type*} (K : ExtendedFormalContext G M)

/-! ### Stopperedness (existence of minimal elements below every object) -/

/-- Under a well-founded preference order on objects, every `g ∈ A'` dominates some minimal
object `m ∈ A̲'`. -/
theorem exists_mem_minDeriv_le_of_wellFounded (hwf : WellFounded K.order.lt) {A : Set M} {g : G}
    (hg : g ∈ K.attrDeriv A) :
    ∃ m ∈ K.minDeriv A, K.order.le m g := by
  let _ : PartialOrder G := K.order
  let S : Set G := {x | x ∈ K.attrDeriv A ∧ K.order.le x g}
  have hSne : S.Nonempty := ⟨g, hg, K.order.le_refl g⟩
  obtain ⟨m, ⟨hmA, hmle⟩, hmMin⟩ := hwf.has_min S hSne
  refine ⟨m, K.mem_minDeriv_iff.2 ⟨hmA, fun h hh hlt ↦ ?_⟩, hmle⟩
  have hle : K.order.le h g := le_trans (le_of_lt hlt) hmle
  exact hmMin h ⟨hh, hle⟩ hlt

/-- In any finite extended formal context (`Finite G`, Definition 1), every `g ∈ A'` dominates
some minimal object `m ∈ A̲'`. -/
theorem exists_mem_minDeriv_le [Finite G] {A : Set M} {g : G} (hg : g ∈ K.attrDeriv A) :
    ∃ m ∈ K.minDeriv A, K.order.le m g := by
  let _ : PartialOrder G := K.order
  exact K.exists_mem_minDeriv_le_of_wellFounded Finite.to_wellFoundedLT hg

/-! ### Theorem 1: Properties of the minimised-return operator -/

/-- **Theorem 1 (extensivity)** (`properties minimised-return operator`, `main.tex:293-301`):
for any attribute set `A ⊆ M`, `A ⊆ (A̲')'`. -/
theorem minReturn_extensive (A : Set M) : A ⊆ K.minReturn A := by
  have hSub : K.minDeriv A ⊆ K.attrDeriv A := K.minDeriv_subset_attrDeriv A
  exact (subset_upperPolar_lowerPolar K.incidence A).trans (upperPolar_anti K.incidence hSub)

/-- Monotonic inclusion `A̲' ⊆ ((A̲')')̲'` used in the proof of idempotence. -/
theorem minDeriv_subset_minDeriv_minReturn (A : Set M) :
    K.minDeriv A ⊆ K.minDeriv (K.minReturn A) := by
  intro g hg
  have hExt : A ⊆ K.minReturn A := K.minReturn_extensive A
  have hSubA : K.attrDeriv (K.minReturn A) ⊆ K.attrDeriv A :=
    lowerPolar_anti K.incidence hExt
  refine K.mem_minDeriv_iff.2 ⟨?_, ?_⟩
  · exact subset_lowerPolar_upperPolar K.incidence (K.minDeriv A) hg
  · intro h hh
    exact (K.mem_minDeriv_iff.1 hg).2 h (hSubA hh)

/-- Under a well-founded preference order, `((A̲')')̲' = A̲'` (`main.tex:303`). -/
theorem minDeriv_minReturn_eq_of_wellFounded (hwf : WellFounded K.order.lt) (A : Set M) :
    K.minDeriv (K.minReturn A) = K.minDeriv A := by
  apply Set.Subset.antisymm _ (K.minDeriv_subset_minDeriv_minReturn A)
  intro h hh
  have hExt : A ⊆ K.minReturn A := K.minReturn_extensive A
  have hSubA : K.attrDeriv (K.minReturn A) ⊆ K.attrDeriv A :=
    lowerPolar_anti K.incidence hExt
  have hhA : h ∈ K.attrDeriv A := hSubA (K.mem_minDeriv_iff.1 hh).1
  obtain ⟨g, hgMin, hgle⟩ := K.exists_mem_minDeriv_le_of_wellFounded hwf hhA
  have hgC : g ∈ K.attrDeriv (K.minReturn A) :=
    subset_lowerPolar_upperPolar K.incidence (K.minDeriv A) hgMin
  have hnotlt : ¬ K.order.lt g h := (K.mem_minDeriv_iff.1 hh).2 g hgC
  have hEq : g = h := by
    let _ : PartialOrder G := K.order
    exact eq_of_le_of_not_lt hgle hnotlt
  exact hEq ▸ hgMin

/-- In any finite extended formal context, `((A̲')')̲' = A̲'` (`main.tex:303`). -/
theorem minDeriv_minReturn_eq [Finite G] (A : Set M) :
    K.minDeriv (K.minReturn A) = K.minDeriv A := by
  let _ : PartialOrder G := K.order
  exact K.minDeriv_minReturn_eq_of_wellFounded Finite.to_wellFoundedLT A

/-- **Theorem 1 (idempotence)** (`properties minimised-return operator`, `main.tex:293-304`):
for any attribute set `A ⊆ M`, `(((A̲')')̲')' = (A̲')'`. Note that this holds even without
finiteness of `G`. -/
theorem minReturn_idempotent (A : Set M) : K.minReturn (K.minReturn A) = K.minReturn A := by
  apply Set.Subset.antisymm
  · exact upperPolar_anti K.incidence (K.minDeriv_subset_minDeriv_minReturn A)
  · have hSub : K.minDeriv (K.minReturn A) ⊆ K.attrDeriv (K.minReturn A) :=
      K.minDeriv_subset_attrDeriv (K.minReturn A)
    have hAnt : K.objDeriv (K.attrDeriv (K.minReturn A)) ⊆ K.minReturn (K.minReturn A) :=
      upperPolar_anti K.incidence hSub
    have hEq : K.objDeriv (K.attrDeriv (K.minReturn A)) = K.minReturn A :=
      upperPolar_lowerPolar_upperPolar K.incidence (K.minDeriv A)
    exact hEq.symm.subset.trans hAnt

/-! ### Appendix Lemma 2 -/

/-- **Appendix Lemma 2** (well-founded form, `lemma-imp`, `main.tex:717-726`):
if `𝕂^⪯ ⊨ A ⇝ B`, then `A̲' = (A ∪ B)̲'`. -/
theorem minDeriv_union_eq_of_respectsNonMonCond_of_wellFounded (hwf : WellFounded K.order.lt)
    {A B : Set M} (hAB : K.RespectsNonMonCond A B) :
    K.minDeriv A = K.minDeriv (A ∪ B) := by
  have hSubB : K.minDeriv A ⊆ K.attrDeriv B :=
    K.respectsNonMonCond_iff_minDeriv_subset.1 hAB
  have hLeft : K.minDeriv A ⊆ K.minDeriv (A ∪ B) := by
    intro g hg
    have hgA : g ∈ K.attrDeriv A := (K.mem_minDeriv_iff.1 hg).1
    have hgAB : g ∈ K.attrDeriv (A ∪ B) := by
      rw [← K.toFormalContext.attrDeriv_union]
      exact ⟨hgA, hSubB hg⟩
    refine K.mem_minDeriv_iff.2 ⟨hgAB, fun h hh ↦ ?_⟩
    rw [← K.toFormalContext.attrDeriv_union] at hh
    exact (K.mem_minDeriv_iff.1 hg).2 h hh.1
  apply Set.Subset.antisymm hLeft
  intro j hj
  have hjAB : j ∈ K.attrDeriv (A ∪ B) := (K.mem_minDeriv_iff.1 hj).1
  rw [← K.toFormalContext.attrDeriv_union] at hjAB
  obtain ⟨k, hkMin, hkle⟩ := K.exists_mem_minDeriv_le_of_wellFounded hwf hjAB.1
  have hkAB : k ∈ K.attrDeriv (A ∪ B) := K.minDeriv_subset_attrDeriv (A ∪ B) (hLeft hkMin)
  have hnotlt : ¬ K.order.lt k j := (K.mem_minDeriv_iff.1 hj).2 k hkAB
  have hEq : k = j := by
    let _ : PartialOrder G := K.order
    exact eq_of_le_of_not_lt hkle hnotlt
  exact hEq ▸ hkMin

/-- **Appendix Lemma 2** (`lemma-imp`, `main.tex:717-726`): in a finite extended formal context,
if `𝕂^⪯ ⊨ A ⇝ B`, then `A̲' = (A ∪ B)̲'`. -/
theorem minDeriv_union_eq_of_respectsNonMonCond [Finite G] {A B : Set M}
    (hAB : K.RespectsNonMonCond A B) :
    K.minDeriv A = K.minDeriv (A ∪ B) := by
  let _ : PartialOrder G := K.order
  exact K.minDeriv_union_eq_of_respectsNonMonCond_of_wellFounded Finite.to_wellFoundedLT hAB

/-! ### Theorem 2: KLM Postulates for Non-monotonic Conditionals -/

/-- **Reflexivity** (`main.tex:363-366`, Appendix `main.tex:682-687`): `𝕂^⪯ ⊨ A ⇝ A`. -/
theorem respectsNonMonCond_refl (A : Set M) : K.RespectsNonMonCond A A :=
  K.respectsNonMonCond_iff_minDeriv_subset.2 (K.minDeriv_subset_attrDeriv A)

/-- **Left Logical Equivalence (LLE)** under semantic equivalence `A' = B'`
(`main.tex:347`, `main.tex:363-366`, Appendix `main.tex:690-696`). -/
theorem respectsNonMonCond_lle {A B C : Set M}
    (hEq : K.AttrEquiv A B) (hAC : K.RespectsNonMonCond A C) :
    K.RespectsNonMonCond B C := by
  rw [K.respectsNonMonCond_iff_minDeriv_subset] at hAC ⊢
  have hMinEq : K.minDeriv A = K.minDeriv B := by
    ext g
    simp only [K.mem_minDeriv_iff, K.attrEquiv_iff_attrDeriv_eq.1 hEq]
  exact hMinEq ▸ hAC

/-- **Left Logical Equivalence (LLE)** under syntactic equality `A = B`
(Appendix `main.tex:693-696`). -/
theorem respectsNonMonCond_lle_eq {A B C : Set M}
    (hEq : A = B) (hAC : K.RespectsNonMonCond A C) :
    K.RespectsNonMonCond B C :=
  K.respectsNonMonCond_lle (K.attrEquiv_iff_attrDeriv_eq.2 (hEq ▸ rfl)) hAC

/-- **Right Weakening (RW)** (`main.tex:363-366`, Appendix `main.tex:699-704`):
from `𝕂 ⊨ A → B` and `𝕂^⪯ ⊨ C ⇝ A`, infer `𝕂^⪯ ⊨ C ⇝ B`. -/
theorem respectsNonMonCond_rw {A B C : Set M}
    (hAB : K.RespectsImp A B) (hCA : K.RespectsNonMonCond C A) :
    K.RespectsNonMonCond C B := by
  rw [K.respectsNonMonCond_iff_minDeriv_subset] at hCA ⊢
  rw [K.respectsImp_iff_attrDeriv_subset] at hAB
  exact hCA.trans hAB

/-- **Cut** (`main.tex:363-366`, Appendix `main.tex:729-736`):
from `𝕂^⪯ ⊨ A ∪ B ⇝ C` and `𝕂^⪯ ⊨ A ⇝ B`, infer `𝕂^⪯ ⊨ A ⇝ C`. -/
theorem respectsNonMonCond_cut [Finite G] {A B C : Set M}
    (hABC : K.RespectsNonMonCond (A ∪ B) C) (hAB : K.RespectsNonMonCond A B) :
    K.RespectsNonMonCond A C := by
  rw [K.respectsNonMonCond_iff_minDeriv_subset] at hABC ⊢
  rw [K.minDeriv_union_eq_of_respectsNonMonCond hAB]
  exact hABC

/-- **And** (`main.tex:363-366`, Appendix `main.tex:739-746`):
from `𝕂^⪯ ⊨ A ⇝ B` and `𝕂^⪯ ⊨ A ⇝ C`, infer `𝕂^⪯ ⊨ A ⇝ B ∪ C`. -/
theorem respectsNonMonCond_and {A B C : Set M}
    (hAB : K.RespectsNonMonCond A B) (hAC : K.RespectsNonMonCond A C) :
    K.RespectsNonMonCond A (B ∪ C) := by
  rw [K.respectsNonMonCond_iff_minDeriv_subset] at hAB hAC ⊢
  rw [← K.toFormalContext.attrDeriv_union]
  exact Set.subset_inter hAB hAC

/-- **Cautious Monotonicity (CM)** (`main.tex:363-366`, Appendix `main.tex:749-754`):
from `𝕂^⪯ ⊨ A ⇝ B` and `𝕂^⪯ ⊨ A ⇝ C`, infer `𝕂^⪯ ⊨ A ∪ B ⇝ C`. -/
theorem respectsNonMonCond_cm [Finite G] {A B C : Set M}
    (hAB : K.RespectsNonMonCond A B) (hAC : K.RespectsNonMonCond A C) :
    K.RespectsNonMonCond (A ∪ B) C := by
  rw [K.respectsNonMonCond_iff_minDeriv_subset] at hAC ⊢
  rw [← K.minDeriv_union_eq_of_respectsNonMonCond hAB]
  exact hAC

/-- **Theorem 2 (cumulative part)** (`Satisfies rational consequence`, `main.tex:363-366`):
for every finite extended formal context `K`, the non-monotonic conditional `⇝` satisfies
Reflexivity, Left Logical Equivalence, Right Weakening, Cut, And, and Cautious Monotonicity. -/
theorem respectsNonMonCond_isCumulative [Finite G] :
    IsCumulativeAttrConsequence K.toFormalContext K.RespectsNonMonCond where
  refl := K.respectsNonMonCond_refl
  lle := K.respectsNonMonCond_lle
  rw := K.respectsNonMonCond_rw
  cut := K.respectsNonMonCond_cut
  and_rule := K.respectsNonMonCond_and
  cm := K.respectsNonMonCond_cm

/-- Classical implications are preserved by non-monotonic conditionals (`main.tex:368`):
if `𝕂 ⊨ A → B`, then `𝕂^⪯ ⊨ A ⇝ B`. -/
theorem respectsNonMonCond_of_respectsImp {A B : Set M} (hAB : K.RespectsImp A B) :
    K.RespectsNonMonCond A B :=
  K.respectsNonMonCond_rw hAB (K.respectsNonMonCond_refl A)

/-! ### Sharp Repair of Rational Monotonicity under Modular Preference Orders -/

/-- Under a modular preference order (`IsModular`), if `¬(𝕂^⪯ ⊨ A ⇝ ¬C)`, then
`(A ∪ C)̲' = A̲' ∩ C'`. This repairs the step claimed in Appendix `main.tex:761`. -/
theorem minDeriv_union_eq_inter_of_isModular (hMod : K.IsModular) {A C : Set M}
    (hNeg : ¬ K.RespectsNegNonMonCond A C) :
    K.minDeriv (A ∪ C) = K.minDeriv A ∩ K.attrDeriv C := by
  rw [K.respectsNegNonMonCond_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem] at hNeg
  push Not at hNeg
  obtain ⟨g₀, hg₀Min, hg₀C⟩ := hNeg
  have hg₀AC : g₀ ∈ K.attrDeriv (A ∪ C) := by
    rw [← K.toFormalContext.attrDeriv_union]
    exact ⟨(K.mem_minDeriv_iff.1 hg₀Min).1, hg₀C⟩
  apply Set.Subset.antisymm
  · intro h hh
    have hhAC : h ∈ K.attrDeriv (A ∪ C) := (K.mem_minDeriv_iff.1 hh).1
    rw [← K.toFormalContext.attrDeriv_union] at hhAC
    refine ⟨K.mem_minDeriv_iff.2 ⟨hhAC.1, fun k hkA hlt ↦ ?_⟩, hhAC.2⟩
    rcases K.isModular_iff.1 hMod k h g₀ hlt with hkg₀ | hg₀h
    · exact (K.mem_minDeriv_iff.1 hg₀Min).2 k hkA hkg₀
    · exact (K.mem_minDeriv_iff.1 hh).2 g₀ hg₀AC hg₀h
  · intro g ⟨hgMin, hgC⟩
    have hgAC : g ∈ K.attrDeriv (A ∪ C) := by
      rw [← K.toFormalContext.attrDeriv_union]
      exact ⟨(K.mem_minDeriv_iff.1 hgMin).1, hgC⟩
    refine K.mem_minDeriv_iff.2 ⟨hgAC, fun h hh ↦ ?_⟩
    rw [← K.toFormalContext.attrDeriv_union] at hh
    exact (K.mem_minDeriv_iff.1 hgMin).2 h hh.1

/-- **Rational Monotonicity (repaired under modularity)** (`main.tex:363-366`, `main.tex:756-762`):
if `K.IsModular`, then `𝕂^⪯ ⊨ A ⇝ B` and `¬(𝕂^⪯ ⊨ A ⇝ ¬C)` imply `𝕂^⪯ ⊨ A ∪ C ⇝ B`. -/
theorem respectsNonMonCond_rm_of_isModular (hMod : K.IsModular) {A B C : Set M}
    (hAB : K.RespectsNonMonCond A B) (hNeg : ¬ K.RespectsNegNonMonCond A C) :
    K.RespectsNonMonCond (A ∪ C) B := by
  rw [K.respectsNonMonCond_iff_minDeriv_subset] at hAB ⊢
  rw [K.minDeriv_union_eq_inter_of_isModular hMod hNeg]
  exact Set.inter_subset_left.trans hAB

/-- **Theorem 2 (sharp repair)** (`Satisfies rational consequence`, `main.tex:363-366`):
for every finite extended formal context `K` whose object preference order is modular
(`K.IsModular`), `⇝` constitutes a rational consequence relation* satisfying all seven KLM
postulates (Reflexivity, LLE, RW, Cut, And, CM, and RM). -/
theorem respectsNonMonCond_isRationalStar_of_isModular [Finite G] (hMod : K.IsModular) :
    IsRationalAttrConsequenceStar K.toFormalContext
      K.RespectsNonMonCond K.RespectsNegNonMonCond where
  toIsCumulativeAttrConsequence := K.respectsNonMonCond_isCumulative
  rm := K.respectsNonMonCond_rm_of_isModular hMod

end ExtendedFormalContext

/-! ### Counterexamples & Sharpness Results -/

/-- **Theorem 1 (non-monotonicity)** (`properties minimised-return operator`, `main.tex:293-299`):
there exists a finite, nonempty extended formal context and attribute sets `A ⊆ B` such that
`(A̲')' ⊄ (B̲')'`. (See `Examples.lean` for the same witness on Example 1 from `main.tex:299`.) -/
theorem exists_minReturn_not_monotone :
    ∃ (G M : Type) (_ : Finite G) (_ : Nonempty G) (_ : Finite M) (_ : Nonempty M)
      (K : ExtendedFormalContext G M) (A B : Set M),
      A ⊆ B ∧ ¬ K.minReturn A ⊆ K.minReturn B := by
  let K : ExtendedFormalContext (Fin 2) (Fin 2) :=
    ⟨⟨fun g m ↦ g = m⟩, inferInstance⟩
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    K, ∅, {1}, Set.empty_subset _, ?_⟩
  intro hSub
  have h0_mem : (0 : Fin 2) ∈ K.minReturn ∅ := by
    intro g hg
    have hgMin := (K.mem_minDeriv_iff.1 hg).2
    have h0_in : (0 : Fin 2) ∈ K.attrDeriv ∅ := by
      rw [K.toFormalContext.attrDeriv_empty]
      exact Set.mem_univ _
    have hnot : ¬ (0 : Fin 2) < g := hgMin 0 h0_in
    fin_cases g
    · rfl
    · exact absurd (by decide) hnot
  have h0_in_1 : (0 : Fin 2) ∈ K.minReturn {1} := hSub h0_mem
  have h1_min : (1 : Fin 2) ∈ K.minDeriv {1} := by
    refine K.mem_minDeriv_iff.2 ⟨?_, ?_⟩
    · intro m hm
      simp only [Set.mem_singleton_iff] at hm
      exact hm.symm
    · intro h hh hlt
      have h1 : h = 1 := hh rfl
      exact (lt_irrefl (1 : Fin 2)) (h1 ▸ hlt)
  have hbad : K.incidence 1 0 := h0_in_1 h1_min
  exact absurd hbad (by decide)

/-- Helper partial order on `Fin 3` with `0 < 1` and `2` incomparable to both `0` and `1`
(the canonical non-modular `2 + 1` poset). -/
@[instance_reducible]
private def posetTwoPlusOne : PartialOrder (Fin 3) where
  le x y := x = y ∨ (x = 0 ∧ y = 1)
  lt x y := x = 0 ∧ y = 1
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨h10, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h10 (by decide)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · rfl
    · rcases hyx with h10 | ⟨h10, _⟩ <;> exact absurd h10 (by decide)
  lt_iff_le_not_ge x y := by
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
      rintro (h10 | ⟨h10, _⟩) <;> exact absurd h10 (by decide)
    · rintro ⟨rfl | h01, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h01

/-- **Disproof of unguarded Rational Monotonicity** (`Satisfies rational consequence`,
`main.tex:363-366`, Appendix `main.tex:756-762`): there exists a finite, nonempty extended formal
context (even with a valid partial order, Definition 15) satisfying all standing hypotheses of
Definitions 1 and 8 for which Rational Monotonicity fails, hence `⇝` is not a rational
consequence relation* in general. -/
theorem exists_extendedFormalContext_not_rationalMonotonicity :
    ∃ (G M : Type) (_ : Finite G) (_ : Nonempty G) (_ : Finite M) (_ : Nonempty M)
      (K : ExtendedFormalContext G M),
      K.IsValidOrder ∧
      (∃ A B C : Set M,
        K.RespectsNonMonCond A B ∧
        ¬ K.RespectsNegNonMonCond A C ∧
        ¬ K.RespectsNonMonCond (A ∪ C) B) ∧
      ¬ ExtendedFormalContext.IsRationalAttrConsequenceStar K.toFormalContext
          K.RespectsNonMonCond K.RespectsNegNonMonCond := by
  -- Objects: 0 has {0, 1}, 1 has {0, 2}, 2 has {0, 1, 2}; order: 0 < 1, 2 incomparable.
  let I : Fin 3 → Fin 3 → Prop := fun g m ↦
    m = 0 ∨ (m = 1 ∧ (g = 0 ∨ g = 2)) ∨ (m = 2 ∧ (g = 1 ∨ g = 2))
  let K : ExtendedFormalContext (Fin 3) (Fin 3) := ⟨⟨I⟩, posetTwoPlusOne⟩
  have hlt01 : K.order.lt 0 1 := ⟨rfl, rfl⟩
  have hlt_iff : ∀ x y : Fin 3, K.order.lt x y ↔ x = 0 ∧ y = 1 := fun _ _ ↦ Iff.rfl
  -- Proof of IsValidOrder: for any X ⊆ Fin 3, minDeriv X = attrDeriv (minReturn X).
  have hValid : K.IsValidOrder := by
    rw [K.isValidOrder_iff]
    intro X
    apply Set.Subset.antisymm (subset_lowerPolar_upperPolar K.incidence (K.minDeriv X))
    intro g hg
    by_cases h1 : g = 1
    · subst h1
      by_cases h1in : (1 : Fin 3) ∈ K.minDeriv X
      · exact h1in
      · exfalso
        have hm1 : (1 : Fin 3) ∈ K.minReturn X := by
          intro u hu
          have hu_ne : u ≠ 1 := fun hEq ↦ h1in (hEq ▸ hu)
          fin_cases u
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact absurd rfl hu_ne
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        have hbad : K.incidence 1 1 := hg hm1
        rcases hbad with h0 | ⟨_, h0 | h2⟩ | ⟨h2, _⟩
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
    · have hgX : g ∈ K.attrDeriv X :=
        lowerPolar_anti K.incidence (K.minReturn_extensive X) hg
      refine K.mem_minDeriv_iff.2 ⟨hgX, fun h _ hlt ↦ ?_⟩
      exact h1 ((hlt_iff h g).1 hlt).2
  -- Witness for RM failure: A = {0}, B = {1}, C = {2}.
  have hAB : K.RespectsNonMonCond {0} {1} := by
    rw [K.respectsNonMonCond_iff_minDeriv_subset]
    intro g hg
    have h0_in : (0 : Fin 3) ∈ K.attrDeriv {0} := by
      intro m hm; simp only [Set.mem_singleton_iff] at hm; exact Or.inl hm
    have hg_ne1 : g ≠ 1 := by
      intro hEq
      subst hEq
      exact (K.mem_minDeriv_iff.1 hg).2 0 h0_in hlt01
    intro m hm
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    fin_cases g
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact absurd rfl hg_ne1
    · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hNotNeg : ¬ K.RespectsNegNonMonCond {0} {2} := by
    rw [K.respectsNegNonMonCond_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    push Not
    refine ⟨2, ?_, ?_⟩
    · refine K.mem_minDeriv_iff.2 ⟨?_, ?_⟩
      · intro m hm; simp only [Set.mem_singleton_iff] at hm; exact Or.inl hm
      · intro h _ hlt
        exact absurd ((hlt_iff h 2).1 hlt).2 (by decide)
    · intro m hm
      simp only [Set.mem_singleton_iff] at hm
      exact Or.inr (Or.inr ⟨hm, Or.inr rfl⟩)
  have hNotRM : ¬ K.RespectsNonMonCond ({0} ∪ {2}) {1} := by
    rw [K.respectsNonMonCond_iff_minDeriv_subset]
    intro hSub
    have h1_min : (1 : Fin 3) ∈ K.minDeriv ({0} ∪ {2}) := by
      refine K.mem_minDeriv_iff.2 ⟨?_, ?_⟩
      · intro m hm
        rcases hm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · intro h hh hlt
        have hh0 : h = 0 := ((hlt_iff h 1).1 hlt).1
        subst hh0
        have hbad : K.incidence 0 2 := hh (Or.inr rfl)
        rcases hbad with h20 | ⟨h21, _⟩ | ⟨_, h01 | h02⟩
        · exact absurd h20 (by decide)
        · exact absurd h21 (by decide)
        · exact absurd h01 (by decide)
        · exact absurd h02 (by decide)
    have hbad : K.incidence 1 1 := hSub h1_min rfl
    rcases hbad with h10 | ⟨_, h10 | h12⟩ | ⟨h12, _⟩
    · exact absurd h10 (by decide)
    · exact absurd h10 (by decide)
    · exact absurd h12 (by decide)
    · exact absurd h12 (by decide)
  exact ⟨Fin 3, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance, K, hValid,
    ⟨{0}, {1}, {2}, hAB, hNotNeg, hNotRM⟩, fun hRat ↦ hNotRM (hRat.rm hAB hNotNeg)⟩

/-- **Sharpness (converse) of the modular-order repair**: for any partial order `p` on `G` that is
not modular, there exists an incidence relation `I : G → Fin 3 → Prop` on `(G, Fin 3)` such that
the extended formal context `⟨⟨I⟩, p⟩` violates Rational Monotonicity. -/
theorem not_isModular_exists_not_rationalMonotonicity {G : Type*} (p : PartialOrder G)
    (hNotMod : ¬ ∀ x y z : G, p.lt x y → p.lt x z ∨ p.lt z y) :
    ∃ (I : G → Fin 3 → Prop) (A B C : Set (Fin 3)),
      ExtendedFormalContext.RespectsNonMonCond ⟨⟨I⟩, p⟩ A B ∧
      ¬ ExtendedFormalContext.RespectsNegNonMonCond ⟨⟨I⟩, p⟩ A C ∧
      ¬ ExtendedFormalContext.RespectsNonMonCond ⟨⟨I⟩, p⟩ (A ∪ C) B := by
  classical
  push Not at hNotMod
  obtain ⟨x, y, z, hxy, hnotxz, hnotzy⟩ := hNotMod
  let _ : PartialOrder G := p
  have hxz_ne : x ≠ z := fun h ↦ hnotzy (h ▸ hxy)
  have hyz_ne : y ≠ z := fun h ↦ hnotxz (h ▸ hxy)
  have hxy_ne : x ≠ y := ne_of_lt hxy
  have hnotzx : ¬ z < x := fun hzx ↦ hnotzy (lt_trans hzx hxy)
  have hnotyz : ¬ y < z := fun hyz ↦ hnotxz (lt_trans hxy hyz)
  let I : G → Fin 3 → Prop := fun g m ↦
    (m = 0 ∧ (g = x ∨ g = y ∨ g = z)) ∨
    (m = 1 ∧ (g = x ∨ g = z)) ∨
    (m = 2 ∧ (g = y ∨ g = z))
  let K : ExtendedFormalContext G (Fin 3) := ⟨⟨I⟩, p⟩
  refine ⟨I, {0}, {1}, {2}, ?_, ?_, ?_⟩
  · rw [K.respectsNonMonCond_iff_minDeriv_subset]
    intro g hg
    have hg0 : g = x ∨ g = y ∨ g = z := by
      have hgI : K.incidence g 0 := (K.mem_minDeriv_iff.1 hg).1 rfl
      rcases hgI with ⟨_, h⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
      · exact h
      · exact absurd h01 (by decide)
      · exact absurd h02 (by decide)
    have hx0 : x ∈ K.attrDeriv {0} := by
      intro m hm; simp only [Set.mem_singleton_iff] at hm
      exact Or.inl ⟨hm, Or.inl rfl⟩
    have hgx_or_z : g = x ∨ g = z := by
      rcases hg0 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hxy ((K.mem_minDeriv_iff.1 hg).2 x hx0)
      · exact Or.inr rfl
    intro m hm
    simp only [Set.mem_singleton_iff] at hm
    exact Or.inr (Or.inl ⟨hm, hgx_or_z⟩)
  · rw [K.respectsNegNonMonCond_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    push Not
    refine ⟨z, ?_, ?_⟩
    · refine K.mem_minDeriv_iff.2 ⟨?_, ?_⟩
      · intro m hm; simp only [Set.mem_singleton_iff] at hm
        exact Or.inl ⟨hm, Or.inr (Or.inr rfl)⟩
      · intro h hh hlt
        have hh0 : K.incidence h 0 := hh rfl
        rcases hh0 with ⟨_, rfl | rfl | rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
        · exact hnotxz hlt
        · exact hnotyz hlt
        · exact lt_irrefl _ hlt
        · exact absurd h01 (by decide)
        · exact absurd h02 (by decide)
    · intro m hm; simp only [Set.mem_singleton_iff] at hm
      exact Or.inr (Or.inr ⟨hm, Or.inr rfl⟩)
  · rw [K.respectsNonMonCond_iff_minDeriv_subset]
    intro hSub
    have hyMin : y ∈ K.minDeriv ({0} ∪ {2}) := by
      refine K.mem_minDeriv_iff.2 ⟨?_, ?_⟩
      · intro m hm
        rcases hm with rfl | rfl
        · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
        · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · intro h hh hlt
        have hh2 : K.incidence h 2 := hh (Or.inr rfl)
        rcases hh2 with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, rfl | rfl⟩
        · exact absurd h20 (by decide)
        · exact absurd h21 (by decide)
        · exact lt_irrefl _ hlt
        · exact hnotzy hlt
    have hy1 : K.incidence y 1 := hSub hyMin rfl
    rcases hy1 with ⟨h10, _⟩ | ⟨_, hyx | hyz⟩ | ⟨h12, _⟩
    · exact absurd h10 (by decide)
    · exact hxy_ne hyx.symm
    · exact hyz_ne hyz
    · exact absurd h12 (by decide)

/-! ### Section 3.4 Non-vacuity Witness for General KLM `IsRationalConsequence` -/

/-- The rank-minimal valuations satisfying `A` under a ranking `rank : U → ℕ`. -/
def rankedMinModels {U : Type*} (rank : U → ℕ) (A : Set U) : Set U :=
  {u ∈ A | ∀ v ∈ A, rank u ≤ rank v}

/-- A ranked valuation model `(U, rank)` induces a genuine KLM rational consequence relation
on `Set U` satisfying all eight postulates of Definition 7 (`definition: rational consequence`,
`main.tex:232-259`). -/
theorem rankedValuation_isRationalConsequence {U : Type*} (rank : U → ℕ) :
    IsRationalConsequence (F := Set U) (· ⊆ ·) (fun A B ↦ rankedMinModels rank A ⊆ B) := by
  have exists_min : ∀ {A : Set U} {u : U}, u ∈ A →
      ∃ m ∈ rankedMinModels rank A, rank m ≤ rank u := by
    intro A u hu
    let P : ℕ → Prop := fun n ↦ ∃ w ∈ A, rank w = n
    have hP : ∃ n, P n := ⟨rank u, u, hu, rfl⟩
    classical
    obtain ⟨m, hmA, hmr⟩ := Nat.find_spec hP
    refine ⟨m, ⟨hmA, fun v hv ↦ ?_⟩, ?_⟩
    · rw [hmr]
      exact Nat.find_min' hP ⟨v, hv, rfl⟩
    · rw [hmr]
      exact Nat.find_min' hP ⟨u, hu, rfl⟩
  have minModels_inter : ∀ {A B : Set U},
      rankedMinModels rank A ⊆ B → rankedMinModels rank (A ∩ B) = rankedMinModels rank A := by
    intro A B hAB
    apply Set.Subset.antisymm
    · intro u ⟨⟨huA, _⟩, huMin⟩
      refine ⟨huA, fun v hvA ↦ ?_⟩
      obtain ⟨m, hmMin, hmv⟩ := exists_min hvA
      exact (huMin m ⟨hmMin.1, hAB hmMin⟩).trans hmv
    · intro u huMin
      exact ⟨⟨huMin.1, hAB huMin⟩, fun v hv ↦ huMin.2 v hv.1⟩
  refine
    { refl := fun _ _ hu ↦ hu.1
      lle := fun hAB hBA hAC ↦ (Set.Subset.antisymm hAB hBA) ▸ hAC
      rw := fun hAB hCA ↦ hCA.trans hAB
      cut := fun hABC hAB ↦ (minModels_inter hAB) ▸ hABC
      or_rule := fun hAC hBC u ⟨huAB, huMin⟩ ↦ by
        rcases huAB with huA | huB
        · exact hAC ⟨huA, fun v hv ↦ huMin v (Or.inl hv)⟩
        · exact hBC ⟨huB, fun v hv ↦ huMin v (Or.inr hv)⟩
      and_rule := fun hAB hAC ↦ Set.subset_inter hAB hAC
      cm := fun hAB hAC ↦ (minModels_inter hAB).symm ▸ hAC
      rm := fun {A B C} hAB hNeg u ⟨⟨huA, huC⟩, huMin⟩ ↦ ?_ }
  have hNotSub : ¬ rankedMinModels rank A ⊆ Cᶜ := hNeg
  rw [Set.not_subset] at hNotSub
  obtain ⟨w, hwMin, hwNotCompl⟩ := hNotSub
  have hwC : w ∈ C := by
    classical
    exact Classical.byContradiction hwNotCompl
  have huMinA : u ∈ rankedMinModels rank A :=
    ⟨huA, fun v hvA ↦ (huMin w ⟨hwMin.1, hwC⟩).trans (hwMin.2 v hvA)⟩
  exact hAB huMinA

end Papers.arxiv_2410_04184

end
