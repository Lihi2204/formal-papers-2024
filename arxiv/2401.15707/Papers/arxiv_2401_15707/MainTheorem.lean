module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, "On profinite groups
   admitting a word with only few values", arXiv:2401.15707v2, https://arxiv.org/abs/2401.15707v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15707.Preliminaries

/-!
# Strong Conciseness in FC-Generated Profinite Groups and the Second Verbal Subgroup

This module completes the formalization of Pavel Shumyatsky's paper *On profinite groups admitting
a word with only few values* (`arXiv:2401.15707`, Monatshefte für Mathematik 2024):

1. Every group-word `w : FreeGroup α` is strongly concise (and hence concise) in the class of
   FC-generated profinite groups (`ProfiniteGrp.isStronglyConciseIn_isFCGenerated`,
   `ProfiniteGrp.isConciseIn_isFCGenerated`).
2. Whenever a word `w : FreeGroup α` takes strictly fewer than `𝔠 = 2 ^ ℵ₀` values in a profinite
   group `G`, the closed verbal subgroup `w(G)` is FC-generated, so the second closed verbal
   subgroup `w(w(G))` is finite (`ProfiniteGrp.finite_second_closedVerbalSubgroup_bundled`,
   `ProfiniteGrp.finite_map_second_closedVerbalSubgroup_bundled`, together with the unbundled forms
   re-exported from `PaperLib.GroupTheory.Profinite.StrongConciseness`).
3. For every `n : ℕ`, if `{g ^ n | g ∈ G}` has cardinality strictly smaller than `𝔠`, then both
   `(G^n)^n` and `G^(n^2)` are finite (`ProfiniteGrp.finite_second_closedPowerSubgroup_and_sq`,
   `ProfiniteGrp.finite_second_closedPowerSubgroup_and_sq_bundled`).
4. Concrete infinite non-abelian bundled `ProfiniteGrp` witnesses verify joint non-vacuity of the
   hypotheses for both commutator words and power words
   (`ProfiniteGrp.bundled_nonvacuity_commutatorWord`,
   `ProfiniteGrp.bundled_nonvacuity_powerWord`).

## Main declarations

* `ProfiniteGrp.isStronglyConciseIn_isFCGenerated`, `ProfiniteGrp.isConciseIn_isFCGenerated`
* `ProfiniteGrp.finite_second_closedVerbalSubgroup_bundled`,
  `ProfiniteGrp.finite_map_second_closedVerbalSubgroup_bundled`
* `ProfiniteGrp.finite_second_closedPowerSubgroup_and_sq`,
  `ProfiniteGrp.finite_second_closedPowerSubgroup_and_sq_bundled`
* `ProfiniteGrp.bundled_nonvacuity_commutatorWord`,
  `ProfiniteGrp.bundled_nonvacuity_powerWord`

## Source correspondence

* `main.tex` (`arXiv:2401.15707`, Sections 1 and 3):
  - Section 3, l. 88 (commutator word): `FreeGroup.varExponent`, `FreeGroup.IsCommutatorWord`,
    `FreeGroup.isCommutatorWord_iff_mem_commutator` (re-exported from
    `PaperLib.GroupTheory.Profinite.StrongConciseness`).
  - Section 3, `\label{main2}` (Proposition 3.1, ll. 45, 90--105):
    `ProfiniteGrp.isStronglyConciseIn_isFCGenerated`, `ProfiniteGrp.isConciseIn_isFCGenerated`
    (backed by `ProfiniteGrp.IsFCGenerated.finite_closedVerbalSubgroup_of_lt_continuum`).
  - Section 3, l. 107 (`w(G)` is FC-generated):
    `ProfiniteGrp.evalWord_mem_fcCenter_of_mk_range_lt_continuum`,
    `ProfiniteGrp.isFCGenerated_closedVerbalSubgroup_of_lt_continuum`.
  - Section 1, `\label{main}` (Theorem 1.1, ll. 41, 107):
    `ProfiniteGrp.finite_second_closedVerbalSubgroup_bundled`,
    `ProfiniteGrp.finite_map_second_closedVerbalSubgroup_bundled` (and unbundled
    `ProfiniteGrp.finite_second_closedVerbalSubgroup_of_lt_continuum`,
    `ProfiniteGrp.finite_map_second_closedVerbalSubgroup_of_lt_continuum`).
  - Section 1, l. 43 (power-word application):
    `ProfiniteGrp.finite_second_closedPowerSubgroup_and_sq`,
    `ProfiniteGrp.finite_second_closedPowerSubgroup_and_sq_bundled` (and component theorems
    `ProfiniteGrp.finite_second_closedPowerSubgroup_of_lt_continuum`,
    `ProfiniteGrp.finite_closedPowerSubgroup_sq_of_lt_continuum`).
-/

@[expose] public section

open Cardinal

namespace Papers.arxiv_2401_15707

namespace ProfiniteGrp

section MainResults

open _root_.ProfiniteGrp

/-- Every group-word `w : FreeGroup α` over an arbitrary variable alphabet is strongly concise in
the class of FC-generated profinite groups (`ProfiniteGrp.IsFCGenerated`). -/
theorem isStronglyConciseIn_isFCGenerated.{u, v} {α : Type v} (w : FreeGroup α) :
    IsStronglyConciseIn.{u, v} IsFCGenerated w :=
  fun _ _ _ _ _ _ hG hlt ↦ hG.finite_closedVerbalSubgroup_of_lt_continuum w hlt

/-- Every group-word `w : FreeGroup α` over an arbitrary variable alphabet is concise in the class
of FC-generated profinite groups (`ProfiniteGrp.IsFCGenerated`). -/
theorem isConciseIn_isFCGenerated.{u, v} {α : Type v} (w : FreeGroup α) :
    IsConciseIn.{u, v} IsFCGenerated w :=
  (isStronglyConciseIn_isFCGenerated w).isConciseIn

/-- If a word `w : FreeGroup α` takes strictly fewer than `𝔠` values in a profinite group
`G : ProfiniteGrp`, then the second closed verbal subgroup `w(w(G))` is finite. -/
theorem finite_second_closedVerbalSubgroup_bundled.{u, v} {α : Type v}
    (G : ProfiniteGrp.{u}) (w : FreeGroup α)
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠) :
    Finite ↥(_root_.Group.closedVerbalSubgroup (_root_.Group.closedVerbalSubgroup G {w}) {w}) := by
  let K : _root_.Subgroup G := _root_.Group.closedVerbalSubgroup G {w}
  have hKfc : IsFCGenerated K := isFCGenerated_closedVerbalSubgroup_of_lt_continuum w hlt
  have _ : CompactSpace K := hKfc.compactSpace
  have hltK : #(Set.range (FreeGroup.evalWord w : (α → K) → K)) < 𝔠 := by
    let ι : Set.range (FreeGroup.evalWord w : (α → K) → K) →
        Set.range (FreeGroup.evalWord w : (α → G) → G) := fun y ↦
      ⟨(y.1 : G), by
        obtain ⟨g, hg⟩ := y.2
        exact ⟨K.subtype ∘ g, by rw [← FreeGroup.map_evalWord K.subtype w g, hg]; rfl⟩⟩
    have hinj : Function.Injective ι := fun y₁ y₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun p ↦ (p.1 : G)) h))
    exact (Cardinal.mk_le_of_injective hinj).trans_lt hlt
  exact isStronglyConciseIn_isFCGenerated w K hKfc hltK

/-- Ambient-subgroup formulation of finiteness of `w(w(G))` inside `G : ProfiniteGrp`. -/
theorem finite_map_second_closedVerbalSubgroup_bundled.{u, v} {α : Type v}
    (G : ProfiniteGrp.{u}) (w : FreeGroup α)
    (hlt : #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠) :
    Finite ↥((_root_.Group.closedVerbalSubgroup (_root_.Group.closedVerbalSubgroup G {w}) {w}).map
      (_root_.Group.closedVerbalSubgroup G {w}).subtype) :=
  finite_map_second_closedVerbalSubgroup_of_lt_continuum w hlt

/-- If `g ↦ g ^ n` takes strictly fewer than `𝔠` values in a profinite group `G`, then both
`(G^n)^n` and `G^(n^2)` are finite. -/
theorem finite_second_closedPowerSubgroup_and_sq.{u} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ)
    (hlt : #(Set.range (fun g : G ↦ g ^ n)) < 𝔠) :
    Finite ↥(_root_.Group.closedPowerSubgroup (_root_.Group.closedPowerSubgroup G n) n) ∧
      Finite ↥(_root_.Group.closedPowerSubgroup G (n ^ 2)) :=
  ⟨finite_second_closedPowerSubgroup_of_lt_continuum n hlt,
    finite_closedPowerSubgroup_sq_of_lt_continuum n hlt⟩

/-- Bundled `ProfiniteGrp` formulation: if `g ↦ g ^ n` takes strictly fewer than `𝔠` values in
`G : ProfiniteGrp`, then both `(G^n)^n` and `G^(n^2)` are finite. -/
theorem finite_second_closedPowerSubgroup_and_sq_bundled.{u} (G : ProfiniteGrp.{u}) (n : ℕ)
    (hlt : #(Set.range (fun g : G ↦ g ^ n)) < 𝔠) :
    Finite ↥(_root_.Group.closedPowerSubgroup (_root_.Group.closedPowerSubgroup G n) n) ∧
      Finite ↥(_root_.Group.closedPowerSubgroup G (n ^ 2)) :=
  finite_second_closedPowerSubgroup_and_sq n hlt

end MainResults

section IntendedDomainWitnesses

open _root_.ProfiniteGrp

/-- Joint intended-domain non-vacuity witness for commutator words on a bundled `ProfiniteGrp`:
`G₁ = (ℕ → Multiplicative (ZMod 3)) × S₅` is infinite, non-abelian, and FC-generated,
`FreeGroup.commutatorWord` takes strictly fewer than `𝔠` values in `G₁`, and its second closed
verbal subgroup `w(w(G₁))` is finite and nontrivial. -/
theorem bundled_nonvacuity_commutatorWord :
    let S5 := _root_.ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin 5)))
    let G₁ : ProfiniteGrp.{0} := _root_.ProfiniteGrp.of ((ℕ → Multiplicative (ZMod 3)) × ↥S5)
    Infinite G₁ ∧ (∃ x y : G₁, x * y ≠ y * x) ∧ IsFCGenerated G₁ ∧
      #(Set.range (FreeGroup.evalWord FreeGroup.commutatorWord : (Fin 2 → G₁) → G₁)) < 𝔠 ∧
      Finite ↥(_root_.Group.closedVerbalSubgroup (_root_.Group.closedVerbalSubgroup G₁
        {FreeGroup.commutatorWord}) {FreeGroup.commutatorWord}) ∧
      Nontrivial ↥(_root_.Group.closedVerbalSubgroup (_root_.Group.closedVerbalSubgroup G₁
        {FreeGroup.commutatorWord}) {FreeGroup.commutatorWord}) := by
  intro S5 G₁
  obtain ⟨hinf, hnc, hfc, hlt, -, hnt⟩ := strongConciseness_nat_fun_zmodThree_prod_perm_fin_five
  exact ⟨hinf, hnc, hfc, hlt,
    finite_second_closedVerbalSubgroup_bundled G₁ FreeGroup.commutatorWord hlt, hnt⟩

/-- Joint intended-domain non-vacuity witness for power words on a bundled `ProfiniteGrp`:
`G₂ = (ℕ → Multiplicative (ZMod 3)) × S₃` is infinite, non-abelian, and FC-generated, `g ↦ g ^ 3`
takes strictly fewer than `𝔠` values in `G₂`, and both `(G₂^3)^3` and `G₂^(3^2)` are finite and
nontrivial. -/
theorem bundled_nonvacuity_powerWord :
    let S3 := _root_.ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin 3)))
    let G₂ : ProfiniteGrp.{0} := _root_.ProfiniteGrp.of ((ℕ → Multiplicative (ZMod 3)) × ↥S3)
    Infinite G₂ ∧ (∃ x y : G₂, x * y ≠ y * x) ∧ IsFCGenerated G₂ ∧
      #(Set.range (fun g : G₂ ↦ g ^ 3)) < 𝔠 ∧
      Finite ↥(_root_.Group.closedPowerSubgroup (_root_.Group.closedPowerSubgroup G₂ 3) 3) ∧
      Nontrivial ↥(_root_.Group.closedPowerSubgroup (_root_.Group.closedPowerSubgroup G₂ 3) 3) ∧
      Finite ↥(_root_.Group.closedPowerSubgroup G₂ (3 ^ 2)) ∧
      Nontrivial ↥(_root_.Group.closedPowerSubgroup G₂ (3 ^ 2)) := by
  intro S3 G₂
  obtain ⟨hinf, hnc, hfc, hlt, -, hnt1, -, hnt2⟩ :=
    strongConciseness_nat_fun_zmodThree_prod_perm_fin_three_power
  obtain ⟨hfin1, hfin2⟩ := finite_second_closedPowerSubgroup_and_sq_bundled G₂ 3 hlt
  exact ⟨hinf, hnc, hfc, hlt, hfin1, hnt1, hfin2, hnt2⟩

end IntendedDomainWitnesses

end ProfiniteGrp

end Papers.arxiv_2401_15707
