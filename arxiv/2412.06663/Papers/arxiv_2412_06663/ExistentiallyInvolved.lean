module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pietruszczak, "Different Theories
   of Parts", arXiv:2412.06663, https://arxiv.org/abs/2412.06663, DOI:
   https://doi.org/10.24425/pfns.2023.146786. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.PartialOrder.Mereology.LatticeCorrespondence
public import Papers.arxiv_2412_06663.NeutralSeparation

/-!
# Existentially Involved Theories: MSPO, MEM, and MCM

This module formalizes Sections 5.1–5.3 of Andrzej Pietruszczak, *"Different Theories of Parts"*
(`arXiv:2412.06663`):
1. **Two theories of mereological strict partial orders (Section 5.1)**: `SumEqSup` /
   `IsMereologicalStrictPartialOrder` and `SumEqNonemptySup` (`\ddag`) /
   `IsWeakMereologicalStrictPartialOrder`, their characterizations via `SatisfiesSSP`, `SupSubSum`,
   and `NonemptySupSubSum` (`\dag`), the 4-element separating counterexample `fourEltThreeAtoms` and
   its 7-element completion `SevenEltCarrier`, forced non-degeneracy of `SupSubSum`, and singleton
   separation on `Unit`.
2. **Simons' Minimal Extensional Mereology (Section 5.2, `sec:memS`)**: `HasCondProd`
   (`\eqref{ax-B3}`), `IsMinimalExtensionalMereology` (redundancy of irreflexivity under `WSP`,
   strengthening to an equivalence, derivation of `SatisfiesSSP` and `HasUniqueSum`, unique product
   sum `condProd`, failure of `HasCondProd` in `fourteenEltNonProd`), mutual incomparability of
   `MEM` with both mereological strict partial order theories, and joint extensions on
   `NonemptyFinsetNat`.
3. **Minimal Closure Mereology (Section 5.3)**: `HasCondBinSum` (`\eqref{cEs}`), equivalence
   with `HasCondBinSumOv` via `\eqref{DolarOv}`, uniqueness of conditional binary sums, strict
   separation from `MEM` via `fourEltThreeAtoms`, and a counterexample to the universal-quantifier
   typo printed in `\eqref{cEs}` (`main.tex:499`).

All declarations use shared `Mereology` primitives (`PaperLib.Order.Mereology.*`) and
Mathlib's `IsStrictOrder`.

## Main declarations

- Mereological strict partial orders (Section 5.1):
  `Papers.arxiv_2412_06663.sumEqSup_iff_sumSubSup_and_supSubSum`,
  `Papers.arxiv_2412_06663.sumEqNonemptySup_iff_ssp_and_nonemptySupSubSum`,
  `Papers.arxiv_2412_06663.isMereologicalStrictPartialOrder_iff_ssp_and_supSubSum`,
  `Papers.arxiv_2412_06663.isWeakMereologicalStrictPartialOrder_iff_ssp_and_nonemptySupSubSum`,
  `Papers.arxiv_2412_06663.fourEltThreeAtoms`, `fourEltThreeAtoms_counterexample`,
  `Papers.arxiv_2412_06663.SevenEltCarrier`, `sevenEltPart`, `sevenEltRepair_model`,
  `Papers.arxiv_2412_06663.nontrivial_of_supSubSum`,
  `Papers.arxiv_2412_06663.sumEqSup_iff_of_nontrivial`,
  `Papers.arxiv_2412_06663.unit_weakMSPO_not_MSPO`.
- Minimal Extensional Mereology (Section 5.2):
  `Papers.arxiv_2412_06663.isMinimalExtensionalMereology_iff_strictOrder`,
  `Papers.arxiv_2412_06663.hasCondProd_iff_overlaps_iff_exists_prod`,
  `Papers.arxiv_2412_06663.mem_entails_ssp_and_uniqueSum`,
  `Papers.arxiv_2412_06663.existsUnique_prod_and_isSum_common_ingredienses_of_hasCondProd`,
  `Papers.arxiv_2412_06663.FourteenEltCarrier`, `fourteenEltNonProd`,
  `Papers.arxiv_2412_06663.not_hasCondProd_fourteenEltNonProd`,
  `Papers.arxiv_2412_06663.mem_and_mspo_incomparable`,
  `Papers.arxiv_2412_06663.IsMEMWithSupSubSum`, `IsMEMWithNonemptySupSubSum`,
  `Papers.arxiv_2412_06663.mem_with_supSubSum_nonemptyFinsetStrictSubset`.
- Minimal Closure Mereology (Section 5.3):
  `Papers.arxiv_2412_06663.hasCondBinSum_iff_hasCondBinSumOv_of_ssp`,
  `Papers.arxiv_2412_06663.isMinimalClosureMereology_iff_ov`,
  `Papers.arxiv_2412_06663.existsUnique_condBinSum_of_isMinimalClosureMereology`,
  `Papers.arxiv_2412_06663.mcm_strictly_stronger_than_mem`,
  `Papers.arxiv_2412_06663.erratum_cEs_forall_false`.

## Source correspondence

- `main.tex` (`arXiv:2412.06663`, Sections 5.1–5.3):
  - Section 5.1 (`\eqref{eq:Sup=>Sum+}` `\dag`, `\eqref{eq:Sup=Sum+}` `\ddag`):
    `sumEqSup_iff_sumSubSup_and_supSubSum`, `sumEqNonemptySup_iff_ssp_and_nonemptySupSubSum`,
    `isMereologicalStrictPartialOrder_iff_ssp_and_supSubSum`,
    `isWeakMereologicalStrictPartialOrder_iff_ssp_and_nonemptySupSubSum`,
    `fourEltThreeAtoms_counterexample`, `sevenEltRepair_model`, `nontrivial_of_supSubSum`,
    `sumEqSup_iff_of_nontrivial`, `unit_weakMSPO_not_MSPO`.
  - Section 5.2 (`sec:memS`, `\eqref{ax-B3}`): `isMinimalExtensionalMereology_iff_strictOrder`,
    `hasCondProd_iff_overlaps_iff_exists_prod`, `mem_entails_ssp_and_uniqueSum`,
    `existsUnique_prod_and_isSum_common_ingredienses_of_hasCondProd`,
    `not_hasCondProd_fourteenEltNonProd`, `mem_and_mspo_incomparable`, `IsMEMWithSupSubSum`,
    `IsMEMWithNonemptySupSubSum`, `mem_with_supSubSum_nonemptyFinsetStrictSubset`.
  - Section 5.3 (`\eqref{cEs}`): `hasCondBinSum_iff_hasCondBinSumOv_of_ssp`,
    `isMinimalClosureMereology_iff_ov`, `existsUnique_condBinSum_of_isMinimalClosureMereology`,
    `mcm_strictly_stronger_than_mem`, `erratum_cEs_forall_false`.

## Formalization Notes

- `main.tex:499` (Section 5.3, `\eqref{cEs}`): printed `\Ko_{z\in U}\; z\Sum \{x, y\}` instead of
  `\Ks_{z\in U}\; z\Sum \{x, y\}`; disproved on `NonemptyFinsetNat` in `erratum_cEs_forall_false`.
-/

public section

namespace Papers.arxiv_2412_06663

open PaperLib.Mereology

section MereologicalStrictPartialOrders

variable {U : Type*}

/-! ### Section 5.1: Two theories of mereological strict partial orders -/

/-- `SumEqSup P` holds if and only if both `SumSubSup P` and `SupSubSum P` hold. -/
theorem sumEqSup_iff_sumSubSup_and_supSubSum (P : U → U → Prop) :
    SumEqSup P ↔ SumSubSup P ∧ SupSubSum P := by
  rw [sumEqSup_def, sumSubSup_def, supSubSum_def]
  exact ⟨fun h ↦ ⟨fun S x hx ↦ (h S x).1 hx, fun S x hx ↦ (h S x).2 hx⟩,
    fun ⟨h1, h2⟩ S x ↦ ⟨h1 S x, h2 S x⟩⟩

/-- Under transitivity of `P`, `SumEqNonemptySup P` (`\eqref{eq:Sup=Sum+}`, `\ddag`) is
equivalent to `SatisfiesSSP P ∧ NonemptySupSubSum P` (`\eqref{eq:Sup=>Sum+}`, `\dag`). -/
theorem sumEqNonemptySup_iff_ssp_and_nonemptySupSubSum {P : U → U → Prop} (htr : IsTrans U P) :
    SumEqNonemptySup P ↔ SatisfiesSSP P ∧ NonemptySupSubSum P := by
  rw [sumEqNonemptySup_def, satisfiesSSP_iff_sumSubSup htr, sumSubSup_def, nonemptySupSubSum_def]
  exact ⟨fun h ↦ ⟨fun S x hx ↦ ((h S x).1 hx).2, fun S x hne hx ↦ (h S x).2 ⟨hne, hx⟩⟩,
    fun ⟨hsub, hsup⟩ S x ↦ ⟨fun hx ↦ ⟨hx.nonempty, hsub S x hx⟩, fun ⟨hne, hx⟩ ↦ hsup S x hne hx⟩⟩

/-- Characterization of the non-degenerate theory of mereological strict partial orders via
`SatisfiesSSP` and `SupSubSum`. -/
theorem isMereologicalStrictPartialOrder_iff_ssp_and_supSubSum (P : U → U → Prop) :
    IsMereologicalStrictPartialOrder P ↔ IsStrictOrder U P ∧ SatisfiesSSP P ∧ SupSubSum P := by
  rw [isMereologicalStrictPartialOrder_def]
  refine ⟨fun ⟨hspo, heq⟩ ↦ ?_, fun ⟨hspo, hssp, hsup⟩ ↦ ?_⟩
  · have ⟨h1, h2⟩ := (sumEqSup_iff_sumSubSup_and_supSubSum P).1 heq
    exact ⟨hspo, (satisfiesSSP_iff_sumSubSup hspo.toIsTrans).2 h1, h2⟩
  · exact ⟨hspo, (sumEqSup_iff_sumSubSup_and_supSubSum P).2
      ⟨(satisfiesSSP_iff_sumSubSup hspo.toIsTrans).1 hssp, hsup⟩⟩

/-- Characterization of the weak theory of mereological strict partial orders (`\ddag`) via
`SatisfiesSSP` and `NonemptySupSubSum` (`\dag`). -/
theorem isWeakMereologicalStrictPartialOrder_iff_ssp_and_nonemptySupSubSum (P : U → U → Prop) :
    IsWeakMereologicalStrictPartialOrder P ↔
      IsStrictOrder U P ∧ SatisfiesSSP P ∧ NonemptySupSubSum P := by
  rw [isWeakMereologicalStrictPartialOrder_def]
  refine ⟨fun ⟨hspo, heq⟩ ↦
      ⟨hspo, (sumEqNonemptySup_iff_ssp_and_nonemptySupSubSum hspo.toIsTrans).1 heq⟩,
    fun ⟨hspo, hssp, hsup⟩ ↦
      ⟨hspo, (sumEqNonemptySup_iff_ssp_and_nonemptySupSubSum hspo.toIsTrans).2 ⟨hssp, hsup⟩⟩⟩

/-- A 4-element strict partial order on `Fin 4` with three pairwise exterior atoms `0, 1, 2`
strictly below unity `3` (`main.tex:465`). -/
def fourEltThreeAtoms (x y : Fin 4) : Prop := x ≠ 3 ∧ y = 3

@[simp, grind =]
theorem fourEltThreeAtoms_iff (x y : Fin 4) : fourEltThreeAtoms x y ↔ x ≠ 3 ∧ y = 3 :=
  Iff.rfl

private lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  rcases a with ⟨_ | _ | _ | _ | n, hn⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl)), by omega]

@[simp, grind =]
theorem ingrediens_fourEltThreeAtoms_iff (x y : Fin 4) :
    ingrediens fourEltThreeAtoms x y ↔ x = y ∨ y = 3 := by
  rw [ingrediens_def, fourEltThreeAtoms_iff]
  by_cases hx : x = 3 <;> by_cases hy : y = 3 <;> simp [hx, hy]

@[simp, grind =]
theorem overlaps_fourEltThreeAtoms_iff (x y : Fin 4) :
    overlaps fourEltThreeAtoms x y ↔ x = y ∨ x = 3 ∨ y = 3 := by
  rw [overlaps_part_def]
  simp only [ingrediens_fourEltThreeAtoms_iff]
  constructor
  · rintro ⟨z, rfl | rfl, hzy⟩
    · rcases hzy with rfl | rfl <;> tauto
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨x, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨y, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨x, Or.inl rfl, Or.inr rfl⟩

@[simp, grind =]
theorem exterior_fourEltThreeAtoms_iff (x y : Fin 4) :
    exterior fourEltThreeAtoms x y ↔ x ≠ y ∧ x ≠ 3 ∧ y ≠ 3 := by
  rw [← not_overlaps_iff_exterior, overlaps_fourEltThreeAtoms_iff]
  tauto

private lemma isStrictOrder_fourEltThreeAtoms : IsStrictOrder (Fin 4) fourEltThreeAtoms :=
  { irrefl := fun _ hx ↦ hx.1 hx.2, trans := fun _ _ _ hxy hyz ↦ (hyz.1 hxy.2).elim }

private lemma isSup_fourEltThreeAtoms_pair_of_ne {a b : Fin 4} (hab : a ≠ b) :
    IsSup fourEltThreeAtoms 3 ({a, b} : Set (Fin 4)) := by
  rw [isSup_def]
  refine ⟨fun s _ ↦ (ingrediens_fourEltThreeAtoms_iff s 3).2 (Or.inr rfl), fun u hu ↦ ?_⟩
  have ha := (ingrediens_fourEltThreeAtoms_iff a u).1 (hu a (Set.mem_insert a {b}))
  have hb := (ingrediens_fourEltThreeAtoms_iff b u).1 (hu b (Set.mem_insert_of_mem a rfl))
  rcases ha with rfl | rfl
  · rcases hb with hba | rfl
    · exact absurd hba.symm hab
    · exact (ingrediens_fourEltThreeAtoms_iff 3 3).2 (Or.inr rfl)
  · exact (ingrediens_fourEltThreeAtoms_iff 3 3).2 (Or.inr rfl)

private lemma not_exists_isSum_fourEltThreeAtoms_of_atoms (a b c : Fin 4)
    (ha3 : a ≠ 3) (hb3 : b ≠ 3) (hab : a ≠ b) (hc3 : c ≠ 3) (hca : c ≠ a) (hcb : c ≠ b) :
    ¬ ∃ x, IsPartSum fourEltThreeAtoms x ({a, b} : Set (Fin 4)) := by
  rintro ⟨x, hx⟩
  rw [isPartSum_def] at hx
  have ha := (ingrediens_fourEltThreeAtoms_iff a x).1 (hx.1 a (Set.mem_insert a {b}))
  have hb := (ingrediens_fourEltThreeAtoms_iff b x).1 (hx.1 b (Set.mem_insert_of_mem a rfl))
  have hx3 : x = 3 := by
    rcases ha with rfl | rfl
    · rcases hb with hba | rfl
      · exact absurd hba.symm hab
      · rfl
    · rfl
  subst hx3
  rcases hx.2 c ((ingrediens_fourEltThreeAtoms_iff c 3).2 (Or.inr rfl)) with ⟨s, hs, hsc⟩
  rw [overlaps_fourEltThreeAtoms_iff] at hsc
  rcases hs with rfl | hs_eq
  · rcases hsc with h | h | h
    · exact hca h.symm
    · exact ha3 h
    · exact hc3 h
  · rw [Set.mem_singleton_iff] at hs_eq; subst hs_eq
    rcases hsc with h | h | h
    · exact hcb h.symm
    · exact hb3 h
    · exact hc3 h

/-- Full verification of the 4-element counterexample (`main.tex:465`): `fourEltThreeAtoms` is a
strict partial order satisfying `SSP` with unity `3` and three pairwise exterior atoms `0, 1, 2`
such that `3` is a supremum of each pair `{0, 1}`, `{0, 2}`, and `{1, 2}`, yet none of those
three pairs has a mereological sum, refuting `NonemptySupSubSum`, `SupSubSum`, and both MSPO
theories. -/
theorem fourEltThreeAtoms_counterexample :
    IsStrictOrder (Fin 4) fourEltThreeAtoms ∧ SatisfiesSSP fourEltThreeAtoms ∧
      IsUnity fourEltThreeAtoms 3 ∧
      (IsAtom fourEltThreeAtoms 0 ∧ IsAtom fourEltThreeAtoms 1 ∧ IsAtom fourEltThreeAtoms 2) ∧
      (exterior fourEltThreeAtoms 0 1 ∧ exterior fourEltThreeAtoms 0 2 ∧
        exterior fourEltThreeAtoms 1 2) ∧
      (IsSup fourEltThreeAtoms 3 ({0, 1} : Set (Fin 4)) ∧
        IsSup fourEltThreeAtoms 3 ({0, 2} : Set (Fin 4)) ∧
        IsSup fourEltThreeAtoms 3 ({1, 2} : Set (Fin 4))) ∧
      ((¬ ∃ z, IsPartSum fourEltThreeAtoms z ({0, 1} : Set (Fin 4))) ∧
        (¬ ∃ z, IsPartSum fourEltThreeAtoms z ({0, 2} : Set (Fin 4))) ∧
        (¬ ∃ z, IsPartSum fourEltThreeAtoms z ({1, 2} : Set (Fin 4)))) ∧
      ¬ NonemptySupSubSum fourEltThreeAtoms ∧ ¬ SupSubSum fourEltThreeAtoms ∧
      ¬ IsWeakMereologicalStrictPartialOrder fourEltThreeAtoms ∧
      ¬ IsMereologicalStrictPartialOrder fourEltThreeAtoms := by
  have hssp : SatisfiesSSP fourEltThreeAtoms := by
    rw [satisfiesSSP_def]
    intro x y hnxy
    rw [ingrediens_fourEltThreeAtoms_iff, not_or] at hnxy
    rcases hnxy with ⟨hne, hy3⟩
    by_cases hx3 : x = 3
    · subst hx3
      let z : Fin 4 := if y = 0 then 1 else 0
      have hz : z ≠ y ∧ z ≠ 3 := by rcases fin4_cases y with rfl | rfl | rfl | rfl <;> decide
      exact ⟨z, (ingrediens_fourEltThreeAtoms_iff z 3).2 (Or.inr rfl),
        (exterior_fourEltThreeAtoms_iff z y).2 ⟨hz.1, hz.2, hy3⟩⟩
    · exact ⟨x, ingrediens_refl _ x, (exterior_fourEltThreeAtoms_iff x y).2 ⟨hne, hx3, hy3⟩⟩
  have h01_nosum := not_exists_isSum_fourEltThreeAtoms_of_atoms 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne_sup : ¬ NonemptySupSubSum fourEltThreeAtoms := by
    rw [nonemptySupSubSum_def]
    intro h
    exact h01_nosum ⟨3, h {0, 1} 3 (Set.insert_nonempty 0 {1})
      (isSup_fourEltThreeAtoms_pair_of_ne (by decide))⟩
  have hsup : ¬ SupSubSum fourEltThreeAtoms := by
    rw [supSubSum_def]
    exact fun h ↦ hne_sup ((nonemptySupSubSum_def _).2 fun S x _ hx ↦ h S x hx)
  have hnw : ¬ IsWeakMereologicalStrictPartialOrder fourEltThreeAtoms := fun h ↦
    hne_sup ((sumEqNonemptySup_iff_ssp_and_nonemptySupSubSum
      isStrictOrder_fourEltThreeAtoms.toIsTrans).1 h.sumEqNonemptySup).2
  have hn : ¬ IsMereologicalStrictPartialOrder fourEltThreeAtoms := fun h ↦
    hsup ((sumEqSup_iff_sumSubSup_and_supSubSum _).1 h.sumEqSup).2
  refine ⟨isStrictOrder_fourEltThreeAtoms, hssp,
    (isUnity_def _ 3).2 fun x ↦ (ingrediens_fourEltThreeAtoms_iff x 3).2 (Or.inr rfl),
    ?_, ?_, ?_, ?_, hne_sup, hsup, hnw, hn⟩
  · refine ⟨?_, ?_, ?_⟩ <;> exact (isAtom_def _ _).2 fun ⟨_, hz⟩ ↦ absurd hz.2 (by decide)
  · exact ⟨(exterior_fourEltThreeAtoms_iff 0 1).2 (by decide),
      (exterior_fourEltThreeAtoms_iff 0 2).2 (by decide),
      (exterior_fourEltThreeAtoms_iff 1 2).2 (by decide)⟩
  · exact ⟨isSup_fourEltThreeAtoms_pair_of_ne (by decide),
      isSup_fourEltThreeAtoms_pair_of_ne (by decide),
      isSup_fourEltThreeAtoms_pair_of_ne (by decide)⟩
  · exact ⟨h01_nosum,
      not_exists_isSum_fourEltThreeAtoms_of_atoms 0 2 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      not_exists_isSum_fourEltThreeAtoms_of_atoms 1 2 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- In a nonempty universe, `SupSubSum P` forces `Nontrivial U` (`main.tex:467`). -/
theorem nontrivial_of_supSubSum [Nonempty U] {P : U → U → Prop}
    (h : SupSubSum P) : Nontrivial U := by
  rw [supSubSum_def] at h
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  let u : U := Classical.arbitrary U
  have hsup : IsSup P u ∅ := by
    rw [isSup_def]
    exact ⟨fun _ hs ↦ hs.elim, fun v _ ↦
      (isZero_def P u).1 (isZero_and_isUnity_of_subsingleton P u).1 v⟩
  exact Set.not_nonempty_empty (h ∅ u hsup).nonempty

/-- In a non-degenerate strict partial order, `SumEqSup P` (`sum = sup`) coincides with
`SumEqNonemptySup P` (`\eqref{eq:Sup=Sum+}`, `\ddag`), and `IsMereologicalStrictPartialOrder P`
coincides with `IsWeakMereologicalStrictPartialOrder P` (`main.tex:467`). -/
theorem sumEqSup_iff_of_nontrivial [Nontrivial U] {P : U → U → Prop}
    (hspo : IsStrictOrder U P) :
    (SumEqSup P ↔ SumEqNonemptySup P) ∧
      (IsMereologicalStrictPartialOrder P ↔ IsWeakMereologicalStrictPartialOrder P) := by
  have heq : SumEqSup P ↔ SumEqNonemptySup P := by
    rw [sumEqSup_def, sumEqNonemptySup_def]
    constructor
    · intro h S x
      exact ⟨fun hx ↦ ⟨hx.nonempty, (h S x).1 hx⟩, fun ⟨_, hx⟩ ↦ (h S x).2 hx⟩
    · intro h S x
      have hssp : SatisfiesSSP P :=
        ((sumEqNonemptySup_iff_ssp_and_nonemptySupSubSum hspo.toIsTrans).1
          ((sumEqNonemptySup_def P).2 h)).1
      have hnozero : NoZero P :=
        have _ := hspo
        (hssp.satisfiesWSP inferInstance).noZero
      refine ⟨fun hx ↦ ((h S x).1 hx).2, fun hsup ↦ ?_⟩
      rcases S.eq_empty_or_nonempty with rfl | hne
      · rw [isSup_def] at hsup
        exact ((noZero_def P).1 hnozero inferInstance
          ⟨x, (isZero_def P x).2 fun u ↦ hsup.2 u fun _ hs ↦ hs.elim⟩).elim
      · exact (h S x).2 ⟨hne, hsup⟩
  rw [isMereologicalStrictPartialOrder_def, isWeakMereologicalStrictPartialOrder_def]
  exact ⟨heq, ⟨fun ⟨hs, h⟩ ↦ ⟨hs, heq.1 h⟩, fun ⟨hs, h⟩ ↦ ⟨hs, heq.2 h⟩⟩⟩

/-- Seven-element universe `{s : Finset (Fin 3) // s.Nonempty}` repairing `fourEltThreeAtoms` by
adjoining `{0, 1}`, `{0, 2}`, and `{1, 2}` (`main.tex:465`). -/
abbrev SevenEltCarrier : Type := {s : Finset (Fin 3) // s.Nonempty}

/-- Strict subset parthood on `SevenEltCarrier`. -/
def sevenEltPart (x y : SevenEltCarrier) : Prop := x.1 ⊂ y.1

private lemma ingrediens_sevenEltPart_iff (x y : SevenEltCarrier) :
    ingrediens sevenEltPart x y ↔ x.1 ⊆ y.1 := by
  rw [ingrediens_def, sevenEltPart, Subtype.ext_iff, Finset.ssubset_iff_subset_ne]
  by_cases h : x.1 = y.1 <;> simp [h]

private lemma sevenEltPart_isSum_pair (a b : Fin 3) :
    IsPartSum sevenEltPart ⟨{a, b}, Finset.insert_nonempty a {b}⟩
      ({⟨{a}, Finset.singleton_nonempty a⟩, ⟨{b}, Finset.singleton_nonempty b⟩} :
        Set SevenEltCarrier) := by
  rw [isPartSum_def]
  refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
  · rw [ingrediens_sevenEltPart_iff]
    rcases hs with rfl | hsb
    · exact fun i hi ↦ by simp [Finset.mem_singleton.1 hi]
    · rw [Set.mem_singleton_iff] at hsb; subst hsb
      exact fun i hi ↦ by simp [Finset.mem_singleton.1 hi]
  · rw [ingrediens_sevenEltPart_iff] at hu
    rcases u.2 with ⟨i, hiu⟩
    have hiab := hu hiu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiab
    rcases hiab with rfl | rfl
    · refine ⟨⟨{i}, Finset.singleton_nonempty i⟩, Set.mem_insert _ _,
        (overlaps_part_def _ _ _).2 ⟨⟨{i}, Finset.singleton_nonempty i⟩, ingrediens_refl _ _, ?_⟩⟩
      exact (ingrediens_sevenEltPart_iff _ _).2 (Finset.singleton_subset_iff.2 hiu)
    · refine ⟨⟨{i}, Finset.singleton_nonempty i⟩, Set.mem_insert_of_mem _ rfl,
        (overlaps_part_def _ _ _).2 ⟨⟨{i}, Finset.singleton_nonempty i⟩, ingrediens_refl _ _, ?_⟩⟩
      exact (ingrediens_sevenEltPart_iff _ _).2 (Finset.singleton_subset_iff.2 hiu)

/-- The 7-element completion `SevenEltCarrier` (`main.tex:465`) has cardinality `7 = 2^3 - 1`,
is a non-degenerate mereological strict partial order (`IsMereologicalStrictPartialOrder`),
embeds `fourEltThreeAtoms` on `{0}, {1}, {2}, {0,1,2}`, and supplies sums `{0,1}, {0,2}, {1,2}`
for all three atom pairs. -/
theorem sevenEltRepair_model :
    Fintype.card SevenEltCarrier = 7 ∧
      IsMereologicalStrictPartialOrder sevenEltPart ∧
      (∃ f : Fin 4 → SevenEltCarrier, Function.Injective f ∧
        (∀ i j, fourEltThreeAtoms i j ↔ sevenEltPart (f i) (f j)) ∧
        IsPartSum sevenEltPart ⟨{0, 1}, by decide⟩ {f 0, f 1} ∧
        IsPartSum sevenEltPart ⟨{0, 2}, by decide⟩ {f 0, f 2} ∧
        IsPartSum sevenEltPart ⟨{1, 2}, by decide⟩ {f 1, f 2}) := by
  have hcm : IsClassicalMereology sevenEltPart := isClassicalMereology_nonemptyFinsetFinite
  have _ : Nontrivial SevenEltCarrier := ⟨⟨⟨{0}, by decide⟩, ⟨{1}, by decide⟩, by decide⟩⟩
  have hmspo : IsMereologicalStrictPartialOrder sevenEltPart :=
    ((sumEqSup_iff_of_nontrivial hcm.isStrictOrder).2).2
      ((isWeakMereologicalStrictPartialOrder_def _).2 ⟨hcm.isStrictOrder, hcm.sumEqNonemptySup⟩)
  have hcard : Fintype.card SevenEltCarrier = 7 := by
    have hopt : Option SevenEltCarrier ≃ Finset (Fin 3) :=
      { toFun := fun o ↦ o.elim ∅ Subtype.val
        invFun := fun s ↦ if h : s = ∅ then none else some ⟨s, Finset.nonempty_iff_ne_empty.2 h⟩
        left_inv := fun o ↦ by cases o with | none => simp | some s => simp [s.2.ne_empty]
        right_inv := fun s ↦ by by_cases h : s = ∅ <;> simp [h] }
    have hc := Fintype.card_congr hopt
    rw [Fintype.card_option, Fintype.card_finset, Fintype.card_fin] at hc
    omega
  let f : Fin 4 → SevenEltCarrier := fun i ↦
    match i with
    | 0 => ⟨{0}, by decide⟩
    | 1 => ⟨{1}, by decide⟩
    | 2 => ⟨{2}, by decide⟩
    | 3 => ⟨{0, 1, 2}, by decide⟩
  refine ⟨hcard, hmspo, f, fun i j h ↦ ?_, fun i j ↦ ?_,
    sevenEltPart_isSum_pair 0 1, sevenEltPart_isSum_pair 0 2, sevenEltPart_isSum_pair 1 2⟩
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      · dsimp only [f]; rw [fourEltThreeAtoms_iff, sevenEltPart]; decide

/-- On the degenerate one-element universe `Unit`, the empty strict partial order satisfies
`IsWeakMereologicalStrictPartialOrder` (`\ddag`) and `NonemptySupSubSum` (`\dag`), while failing
`IsMereologicalStrictPartialOrder` and `SupSubSum` (`main.tex:467–469`). -/
theorem unit_weakMSPO_not_MSPO :
    let P : Unit → Unit → Prop := fun _ _ ↦ False
    IsWeakMereologicalStrictPartialOrder P ∧ NonemptySupSubSum P ∧
      ¬ SupSubSum P ∧ ¬ IsMereologicalStrictPartialOrder P := by
  intro P
  have hspo : IsStrictOrder Unit P := { irrefl := fun _ h ↦ h, trans := fun _ _ _ h ↦ h.elim }
  have hssp : SatisfiesSSP P := by
    rw [satisfiesSSP_def]
    intro x y hnxy
    exact (hnxy (Subsingleton.elim x y ▸ ingrediens_refl P x)).elim
  have hne_sup : NonemptySupSubSum P := by
    rw [nonemptySupSubSum_def]
    intro S x ⟨s₀, hs₀⟩ _
    rw [isPartSum_def, Subsingleton.elim x s₀]
    refine ⟨fun s _ ↦ (ingrediens_def P s s₀).2 (Or.inl (Subsingleton.elim s s₀)),
      fun u _ ↦ ⟨s₀, hs₀, overlaps_refl P _⟩⟩
  have hnsup : ¬ SupSubSum P := fun h ↦ by
    rcases (nontrivial_of_supSubSum h).exists_pair_ne with ⟨a, b, hab⟩
    exact hab (Subsingleton.elim a b)
  refine ⟨(isWeakMereologicalStrictPartialOrder_iff_ssp_and_nonemptySupSubSum P).2
    ⟨hspo, hssp, hne_sup⟩, hne_sup, hnsup, fun h ↦
    hnsup ((sumEqSup_iff_sumSubSup_and_supSubSum P).1 h.sumEqSup).2⟩

end MereologicalStrictPartialOrders

section MinimalExtensionalMereology

variable {U : Type*}

/-! ### Section 5.2: Simons' Minimal Extensional Mereology (`sec:memS`, `\eqref{ax-B3}`) -/

/-- Because Weak Supplementation entails irreflexivity, `IsMinimalExtensionalMereology P` is
equivalent to requiring `IsStrictOrder U P`, `SatisfiesWSP P`, and `HasCondProd P`
(`main.tex:488`). -/
theorem isMinimalExtensionalMereology_iff_strictOrder (P : U → U → Prop) :
    IsMinimalExtensionalMereology P ↔ IsStrictOrder U P ∧ SatisfiesWSP P ∧ HasCondProd P := by
  rw [isMinimalExtensionalMereology_def]
  exact ⟨fun ⟨htr, hwsp, hcp⟩ ↦ ⟨@IsStrictOrder.mk U P hwsp.irrefl htr, hwsp, hcp⟩,
    fun ⟨hspo, hwsp, hcp⟩ ↦ ⟨hspo.toIsTrans, hwsp, hcp⟩⟩

/-- Conditional binary product axiom `\eqref{ax-B3}` can be strengthened to an equivalence
(`main.tex:486`). -/
theorem hasCondProd_iff_overlaps_iff_exists_prod (P : U → U → Prop) :
    HasCondProd P ↔
      ∀ x y, overlaps P x y ↔
        ∃ z, ∀ u, ingrediens P u z ↔ ingrediens P u x ∧ ingrediens P u y := by
  rw [hasCondProd_def]
  refine ⟨fun h x y ↦ ⟨h x y, fun ⟨z, hz⟩ ↦ ?_⟩, fun h x y hov ↦ (h x y).1 hov⟩
  rcases (hz z).1 (ingrediens_refl P z) with ⟨hzx, hzy⟩
  exact (overlaps_part_def P x y).2 ⟨z, hzx, hzy⟩

/-- Every model of Minimal Extensional Mereology satisfies Strong Supplementation (`\eqref{SSP}`)
and uniqueness of mereological sums (`\eqref{fun-Sum}`, `main.tex:490`). -/
theorem mem_entails_ssp_and_uniqueSum {P : U → U → Prop} (h : IsMinimalExtensionalMereology P) :
    SatisfiesSSP P ∧ HasUniqueSum P := by
  have _ := h.trans
  have hssp : SatisfiesSSP P := by
    rw [satisfiesSSP_def]
    intro x y hnxy
    by_cases hext : exterior P x y
    · exact ⟨x, ingrediens_refl P x, hext⟩
    · rw [not_exterior_iff_overlaps] at hext
      rcases (hasCondProd_def P).1 h.hasCondProd x y hext with ⟨p, hp⟩
      rcases (hp p).1 (ingrediens_refl P p) with ⟨hpx, hpy⟩
      rcases (ingrediens_def P p x).1 hpx with rfl | hpx_part
      · exact (hnxy hpy).elim
      · rcases (satisfiesWSP_def P).1 h.satisfiesWSP x p hpx_part with ⟨z, hzx, hzext⟩
        refine ⟨z, ingrediens_of_part hzx, (not_overlaps_iff_exterior P z y).1 ?_⟩
        rw [overlaps_part_def]
        rintro ⟨w, hwz, hwy⟩
        exact (not_overlaps_iff_exterior P z p).2 hzext
          ((overlaps_part_def P z p).2 ⟨w, hwz,
            (hp w).2 ⟨ingrediens_trans hwz (ingrediens_of_part hzx), hwy⟩⟩)
  have _ := h.isStrictOrder
  exact ⟨hssp, hssp.hasUniqueSum isAntisymmStrict_of_isStrictOrder h.trans⟩

/-- For any overlapping `x` and `y` in a strictly antisymmetric model of `HasCondProd P`, there is
a unique mereological product `z` (`x ⊓ y`), and `z` is the unique mereological sum of
`{u : U | ingrediens P u x ∧ ingrediens P u y}` (`main.tex:490`). -/
theorem existsUnique_prod_and_isSum_common_ingredienses_of_hasCondProd {P : U → U → Prop}
    (hant : IsAntisymmStrict P) (htr : IsTrans U P) (hssp : SatisfiesSSP P)
    (hcp : HasCondProd P) {x y : U} (hov : overlaps P x y) :
    (∃! z, ∀ u, ingrediens P u z ↔ ingrediens P u x ∧ ingrediens P u y) ∧
      (∃! z, IsPartSum P z {u : U | ingrediens P u x ∧ ingrediens P u y}) ∧
      IsPartSum P (condProd hcp hov) {u : U | ingrediens P u x ∧ ingrediens P u y} := by
  have hsum : IsPartSum P (condProd hcp hov) {u : U | ingrediens P u x ∧ ingrediens P u y} := by
    have hset : {u : U | ingrediens P u x ∧ ingrediens P u y} =
        {u : U | ingrediens P u (condProd hcp hov)} :=
      Set.ext fun u ↦ (condProd_spec hcp hov u).symm
    rw [hset]
    exact isPartSum_ingredienses P (condProd hcp hov)
  refine ⟨⟨condProd hcp hov, condProd_spec hcp hov, fun _ hz ↦ condProd_eq hant hcp hov hz⟩,
    ⟨condProd hcp hov, hsum, fun z hz ↦
      (hasUniqueSum_def P).1 (hssp.hasUniqueSum hant htr) _ z _ hz hsum⟩,
    hsum⟩

/-- The 14-element carrier `𝒫(Fin 4) \ {∅, {0, 1}}` separating mereological strict partial orders
from Minimal Extensional Mereology (`main.tex:490–492`). -/
abbrev FourteenEltCarrier : Type :=
  {s : Finset (Fin 4) // s.Nonempty ∧ s ≠ ({0, 1} : Finset (Fin 4))}

/-- Strict subset parthood on `FourteenEltCarrier`. -/
def fourteenEltNonProd (x y : FourteenEltCarrier) : Prop := x.1 ⊂ y.1

@[simp, grind =]
theorem fourteenEltNonProd_iff (x y : FourteenEltCarrier) :
    fourteenEltNonProd x y ↔ x.1 ⊂ y.1 := Iff.rfl

@[simp, grind =]
theorem ingrediens_fourteenEltNonProd_iff (x y : FourteenEltCarrier) :
    ingrediens fourteenEltNonProd x y ↔ x.1 ⊆ y.1 := by
  rw [ingrediens_def, fourteenEltNonProd_iff, Subtype.ext_iff, Finset.ssubset_iff_subset_ne]
  by_cases h : x.1 = y.1 <;> simp [h]

private lemma singleton_ne_pair01 (i : Fin 4) :
    ({i} : Finset (Fin 4)) ≠ ({0, 1} : Finset (Fin 4)) := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> decide

@[simp, grind =]
theorem overlaps_fourteenEltNonProd_iff (x y : FourteenEltCarrier) :
    overlaps fourteenEltNonProd x y ↔ ∃ i : Fin 4, i ∈ x.1 ∧ i ∈ y.1 := by
  rw [overlaps_part_def]
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [ingrediens_fourteenEltNonProd_iff] at hzx hzy
    rcases z.2.1 with ⟨i, hi⟩
    exact ⟨i, hzx hi, hzy hi⟩
  · rintro ⟨i, hix, hiy⟩
    exact ⟨⟨{i}, Finset.singleton_nonempty i, singleton_ne_pair01 i⟩,
      (ingrediens_fourteenEltNonProd_iff _ _).2 (Finset.singleton_subset_iff.2 hix),
      (ingrediens_fourteenEltNonProd_iff _ _).2 (Finset.singleton_subset_iff.2 hiy)⟩

@[simp, grind =]
theorem exterior_fourteenEltNonProd_iff (x y : FourteenEltCarrier) :
    exterior fourteenEltNonProd x y ↔ ∀ i : Fin 4, i ∈ x.1 → i ∉ y.1 := by
  rw [← not_overlaps_iff_exterior, overlaps_fourteenEltNonProd_iff]
  push Not
  rfl

/-- `fourteenEltNonProd` is a non-degenerate strict partial order satisfying Strong Supplementation,
`NonemptySupSubSum`, and `SumEqSup`, while violating `HasCondProd` (`\eqref{ax-B3}`,
`main.tex:490`). -/
theorem not_hasCondProd_fourteenEltNonProd :
    IsMereologicalStrictPartialOrder fourteenEltNonProd ∧
      IsWeakMereologicalStrictPartialOrder fourteenEltNonProd ∧
      SatisfiesSSP fourteenEltNonProd ∧
      ¬ HasCondProd fourteenEltNonProd := by
  have _ : Nontrivial FourteenEltCarrier :=
    ⟨⟨{0}, Finset.singleton_nonempty 0, by decide⟩,
      ⟨{1}, Finset.singleton_nonempty 1, by decide⟩, by decide⟩
  have hspo : IsStrictOrder FourteenEltCarrier fourteenEltNonProd :=
    { irrefl := fun x hx ↦ ssubset_irrefl x.1 hx, trans := fun _ _ _ hxy hyz ↦ hxy.trans hyz }
  have hssp : SatisfiesSSP fourteenEltNonProd := by
    rw [satisfiesSSP_def]
    intro x y hnxy
    rw [ingrediens_fourteenEltNonProd_iff, Finset.not_subset] at hnxy
    rcases hnxy with ⟨i, hix, hiy⟩
    refine ⟨⟨{i}, Finset.singleton_nonempty i, singleton_ne_pair01 i⟩,
      (ingrediens_fourteenEltNonProd_iff _ _).2 (Finset.singleton_subset_iff.2 hix), ?_⟩
    rw [exterior_fourteenEltNonProd_iff]
    intro j hj
    rw [Finset.mem_singleton] at hj
    exact hj ▸ hiy
  have hne_sup : NonemptySupSubSum fourteenEltNonProd := by
    classical
    rw [nonemptySupSubSum_def]
    intro S x ⟨s₀, hs₀⟩ hsup
    rw [isSup_def] at hsup
    let A : Finset (Fin 4) := Finset.univ.filter fun i ↦ ∃ s ∈ S, i ∈ s.1
    have hA_ne : A.Nonempty :=
      let ⟨i, hi⟩ := s₀.2.1; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, s₀, hs₀, hi⟩⟩
    have hAx : A ⊆ x.1 := fun i hi ↦
      let ⟨s, hsS, his⟩ := (Finset.mem_filter.1 hi).2
      (ingrediens_fourteenEltNonProd_iff s x).1 (hsup.1 s hsS) his
    have hA_not01 : A ≠ ({0, 1} : Finset (Fin 4)) := by
      intro hA01
      have hsub : ∀ u : FourteenEltCarrier, ({0, 1} : Finset (Fin 4)) ⊆ u.1 → x.1 ⊆ u.1 :=
        fun u hu ↦ (ingrediens_fourteenEltNonProd_iff x u).1
          (hsup.2 u fun s hsS ↦ (ingrediens_fourteenEltNonProd_iff s u).2 fun i his ↦
            hu (hA01 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, s, hsS, his⟩))
      have hxu2 := hsub ⟨{0, 1, 2}, by decide, by decide⟩ (by decide)
      have hxu3 := hsub ⟨{0, 1, 3}, by decide, by decide⟩ (by decide)
      refine x.2.2 (Finset.Subset.antisymm (fun i hi ↦ ?_) (by rw [hA01] at hAx; exact hAx))
      have h2 := hxu2 hi; have h3 := hxu3 hi
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp_all
    let A_elt : FourteenEltCarrier := ⟨A, hA_ne, hA_not01⟩
    have hx_eq : x.1 = A := Finset.Subset.antisymm
      ((ingrediens_fourteenEltNonProd_iff x A_elt).1
        (hsup.2 A_elt fun s hsS ↦ (ingrediens_fourteenEltNonProd_iff s A_elt).2 fun i his ↦
          Finset.mem_filter.2 ⟨Finset.mem_univ i, s, hsS, his⟩)) hAx
    rw [isPartSum_def]
    refine ⟨hsup.1, fun u hux ↦ ?_⟩
    rcases u.2.1 with ⟨i, hiu⟩
    have hiA : i ∈ A := hx_eq ▸ (ingrediens_fourteenEltNonProd_iff u x).1 hux hiu
    rcases (Finset.mem_filter.1 hiA).2 with ⟨s, hsS, his⟩
    exact ⟨s, hsS, (overlaps_fourteenEltNonProd_iff s u).2 ⟨i, his, hiu⟩⟩
  have hwmspo : IsWeakMereologicalStrictPartialOrder fourteenEltNonProd :=
    (isWeakMereologicalStrictPartialOrder_iff_ssp_and_nonemptySupSubSum _).2
      ⟨hspo, hssp, hne_sup⟩
  have hmspo : IsMereologicalStrictPartialOrder fourteenEltNonProd :=
    ((sumEqSup_iff_of_nontrivial hspo).2).2 hwmspo
  have hncp : ¬ HasCondProd fourteenEltNonProd := by
    rw [hasCondProd_def]
    intro hcp
    let x : FourteenEltCarrier := ⟨{0, 1, 2}, by decide, by decide⟩
    let y : FourteenEltCarrier := ⟨{0, 1, 3}, by decide, by decide⟩
    rcases hcp x y ((overlaps_fourteenEltNonProd_iff x y).2 ⟨0, by decide, by decide⟩) with ⟨z, hz⟩
    have hzx : z.1 ⊆ {0, 1, 2} :=
      (ingrediens_fourteenEltNonProd_iff z x).1 ((hz z).1 (ingrediens_refl _ z)).1
    have hzy : z.1 ⊆ {0, 1, 3} :=
      (ingrediens_fourteenEltNonProd_iff z y).1 ((hz z).1 (ingrediens_refl _ z)).2
    have hmem : ∀ a : Fin 4, ({a} : Finset (Fin 4)) ⊆ x.1 → ({a} : Finset (Fin 4)) ⊆ y.1 →
        a ∈ z.1 := fun a hax hay ↦ by
      let u : FourteenEltCarrier := ⟨{a}, Finset.singleton_nonempty a, singleton_ne_pair01 a⟩
      exact ((ingrediens_fourteenEltNonProd_iff u z).1
        ((hz u).2 ⟨(ingrediens_fourteenEltNonProd_iff u x).2 hax,
          (ingrediens_fourteenEltNonProd_iff u y).2 hay⟩)) (Finset.mem_singleton_self a)
    refine z.2.2 (Finset.Subset.antisymm (fun i hi ↦ ?_) (fun i hi ↦ ?_))
    · have hi2 := hzx hi; have hi3 := hzy hi
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp_all
    · rcases Finset.mem_insert.1 hi with rfl | hi1
      · exact hmem 0 (by decide) (by decide)
      · rw [Finset.mem_singleton.1 hi1]; exact hmem 1 (by decide) (by decide)
  exact ⟨hmspo, hwmspo, hssp, hncp⟩

private lemma isMinimalExtensionalMereology_fourEltThreeAtoms :
    IsMinimalExtensionalMereology fourEltThreeAtoms := by
  have hwsp : SatisfiesWSP fourEltThreeAtoms :=
    have _ := fourEltThreeAtoms_counterexample.1
    fourEltThreeAtoms_counterexample.2.1.satisfiesWSP inferInstance
  have hcp : HasCondProd fourEltThreeAtoms := by
    rw [hasCondProd_def]
    intro x y hov
    rw [overlaps_fourEltThreeAtoms_iff] at hov
    rcases hov with rfl | rfl | rfl
    · exact ⟨x, fun u ↦ ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩⟩
    · exact ⟨y, fun u ↦ by simp only [ingrediens_fourEltThreeAtoms_iff]; tauto⟩
    · exact ⟨x, fun u ↦ by simp only [ingrediens_fourEltThreeAtoms_iff]; tauto⟩
  exact (isMinimalExtensionalMereology_def _).2
    ⟨fourEltThreeAtoms_counterexample.1.toIsTrans, hwsp, hcp⟩

/-- Minimal Extensional Mereology (`MEM`) and both theories of mereological strict partial orders
are mutually incomparable (`main.tex:492`): `fourEltThreeAtoms` models `MEM` while violating both
MSPO theories, whereas `fourteenEltNonProd` models both MSPO theories while violating `MEM`. -/
theorem mem_and_mspo_incomparable :
    (IsMinimalExtensionalMereology fourEltThreeAtoms ∧
        ¬ IsWeakMereologicalStrictPartialOrder fourEltThreeAtoms ∧
        ¬ IsMereologicalStrictPartialOrder fourEltThreeAtoms) ∧
      (IsMereologicalStrictPartialOrder fourteenEltNonProd ∧
        IsWeakMereologicalStrictPartialOrder fourteenEltNonProd ∧
        ¬ IsMinimalExtensionalMereology fourteenEltNonProd) :=
  ⟨⟨isMinimalExtensionalMereology_fourEltThreeAtoms,
      fourEltThreeAtoms_counterexample.2.2.2.2.2.2.2.2.2.1,
      fourEltThreeAtoms_counterexample.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨not_hasCondProd_fourteenEltNonProd.1, not_hasCondProd_fourteenEltNonProd.2.1,
      fun h ↦ not_hasCondProd_fourteenEltNonProd.2.2.2 h.hasCondProd⟩⟩

/-- Minimal Extensional Mereology strengthened with `SupSubSum`
(`\mathrm{sup} \subseteq \mathrm{sum}`). -/
def IsMEMWithSupSubSum (P : U → U → Prop) : Prop :=
  IsMinimalExtensionalMereology P ∧ SupSubSum P

/-- Minimal Extensional Mereology strengthened with `NonemptySupSubSum` (`\eqref{eq:Sup=>Sum+}`,
`\dag`). -/
def IsMEMWithNonemptySupSubSum (P : U → U → Prop) : Prop :=
  IsMinimalExtensionalMereology P ∧ NonemptySupSubSum P

private lemma hasCondProd_nonemptyFinsetStrictSubset : HasCondProd nonemptyFinsetStrictSubset := by
  classical
  rw [hasCondProd_def]
  intro x y hov
  rw [overlaps_part_def] at hov
  rcases hov with ⟨w, hwx, hwy⟩
  rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hwx hwy
  rcases w.2 with ⟨a, ha⟩
  refine ⟨⟨x.1 ∩ y.1, ⟨a, Finset.mem_inter.2 ⟨hwx ha, hwy ha⟩⟩⟩, fun u ↦ ?_⟩
  rw [ingrediens_nonemptyFinsetStrictSubset_iff, ingrediens_nonemptyFinsetStrictSubset_iff,
    ingrediens_nonemptyFinsetStrictSubset_iff]
  exact Finset.subset_inter_iff

/-- `NonemptyFinsetNat` under strict subset inclusion models both `IsMEMWithSupSubSum` and
`IsMEMWithNonemptySupSubSum` (`main.tex:492`). -/
theorem mem_with_supSubSum_nonemptyFinsetStrictSubset :
    IsMEMWithSupSubSum nonemptyFinsetStrictSubset ∧
      IsMEMWithNonemptySupSubSum nonemptyFinsetStrictSubset := by
  classical
  have hssp := satisfiesSSP_nonemptyFinsetStrictSubset.1
  have hwsp : SatisfiesWSP nonemptyFinsetStrictSubset :=
    have _ := isStrictOrder_nonemptyFinsetStrictSubset
    hssp.satisfiesWSP inferInstance
  have hmem : IsMinimalExtensionalMereology nonemptyFinsetStrictSubset :=
    (isMinimalExtensionalMereology_def _).2
      ⟨isStrictOrder_nonemptyFinsetStrictSubset.toIsTrans, hwsp,
        hasCondProd_nonemptyFinsetStrictSubset⟩
  have hsup : SupSubSum nonemptyFinsetStrictSubset := by
    rw [supSubSum_def]
    intro S x hx
    rw [isSup_def] at hx
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ((noZero_def _).1 noZero_nonemptyFinsetStrictSubset nontrivial_nonemptyFinsetNat
        ⟨x, (isZero_def _ x).2 fun u ↦ hx.2 u fun _ hs ↦ hs.elim⟩).elim
    · have hne_mem : ∃ s ∈ S, s = s := let ⟨s, hs⟩ := hne; ⟨s, hs, rfl⟩
      rcases hne_mem with ⟨s₀, hs₀, -⟩
      rw [isPartSum_def]
      refine ⟨hx.1, fun u hux ↦ ?_⟩
      rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hux
      rcases u.2 with ⟨a, ha⟩
      by_contra hno
      push Not at hno
      have ha_not : ∀ s ∈ S, a ∉ s.1 := fun s hs has ↦
        hno s hs ((overlaps_part_def _ _ _).2 ⟨⟨{a}, Finset.singleton_nonempty a⟩,
          (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 has),
          (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 ha)⟩)
      have hsub_s₀ : (x.1 \ {a}).Nonempty := by
        rcases s₀.2 with ⟨b, hb⟩
        have hbx := (ingrediens_nonemptyFinsetStrictSubset_iff s₀ x).1 (hx.1 s₀ hs₀) hb
        have hba : b ≠ a := fun h ↦ ha_not s₀ hs₀ (h ▸ hb)
        exact ⟨b, Finset.mem_sdiff.2 ⟨hbx, by simp [hba]⟩⟩
      let x' : NonemptyFinsetNat := ⟨x.1 \ {a}, hsub_s₀⟩
      have hx_le : x.1 ⊆ x'.1 :=
        (ingrediens_nonemptyFinsetStrictSubset_iff x x').1 (hx.2 x' fun s hs ↦
          (ingrediens_nonemptyFinsetStrictSubset_iff s x').2 fun c hc ↦
            Finset.mem_sdiff.2 ⟨(ingrediens_nonemptyFinsetStrictSubset_iff s x).1 (hx.1 s hs) hc,
              fun hca ↦ ha_not s hs (Finset.mem_singleton.1 hca ▸ hc)⟩)
      exact (Finset.mem_sdiff.1 (hx_le (hux ha))).2 (Finset.mem_singleton_self a)
  exact ⟨⟨hmem, hsup⟩,
    ⟨hmem, (nonemptySupSubSum_def _).2 fun S x _ hx ↦ (supSubSum_def _).1 hsup S x hx⟩⟩

end MinimalExtensionalMereology

section MinimalClosureMereology

variable {U : Type*}

/-! ### Section 5.3: Minimal Closure Mereology (`\eqref{cEs}`) -/

private lemma lesniewskiSumOv_pair_iff (P : U → U → Prop) (z x y : U) :
    LesniewskiSumOv P z ({x, y} : Set U) ↔
      ∀ u, overlaps P u z ↔ overlaps P u x ∨ overlaps P u y := by
  rw [lesniewskiSumOv_def]
  refine forall_congr' fun u ↦ iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨s, hs, hsu⟩
    rcases hs with rfl | hsy
    · exact Or.inl (overlaps_symm hsu)
    · rw [Set.mem_singleton_iff] at hsy; subst hsy; exact Or.inr (overlaps_symm hsu)
  · rintro (hux | huy)
    · exact ⟨x, Set.mem_insert x {y}, overlaps_symm hux⟩
    · exact ⟨y, Set.mem_insert_of_mem x rfl, overlaps_symm huy⟩

/-- Under transitivity and Strong Supplementation (`\eqref{SSP}`), the conditional binary sum axiom
`HasCondBinSum` (`\eqref{cEs}`) is equivalent via `\eqref{DolarOv}` to `HasCondBinSumOv`
(`main.tex:503`). -/
theorem hasCondBinSum_iff_hasCondBinSumOv_of_ssp {P : U → U → Prop} (htr : IsTrans U P)
    (hssp : SatisfiesSSP P) :
    HasCondBinSum P ↔ HasCondBinSumOv P := by
  rw [hasCondBinSum_def, hasCondBinSumOv_def]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ exists_congr fun z ↦ ?_
  exact (hssp.isPartSum_iff_lesniewskiSumOv htr {x, y} z).trans (lesniewskiSumOv_pair_iff P z x y)

/-- Minimal Closure Mereology is equivalently characterized by replacing `z \Sum {x, y}` in
`\eqref{cEs}` with `∀ u, u \Ov z ↔ u \Ov x ∨ u \Ov y` (`main.tex:503`). -/
theorem isMinimalClosureMereology_iff_ov (P : U → U → Prop) :
    IsMinimalClosureMereology P ↔ IsMinimalExtensionalMereology P ∧ HasCondBinSumOv P := by
  rw [isMinimalClosureMereology_def]
  exact ⟨fun ⟨hmem, hcb⟩ ↦
      ⟨hmem, (hasCondBinSum_iff_hasCondBinSumOv_of_ssp hmem.trans
        (mem_entails_ssp_and_uniqueSum hmem).1).1 hcb⟩,
    fun ⟨hmem, hov⟩ ↦
      ⟨hmem, (hasCondBinSum_iff_hasCondBinSumOv_of_ssp hmem.trans
        (mem_entails_ssp_and_uniqueSum hmem).1).2 hov⟩⟩

/-- In Minimal Closure Mereology, any two elements `x, y` bounded above by a common `u` admit a
unique mereological sum `condBinSum h.hasCondBinSum hbdd` (`main.tex:501`). -/
theorem existsUnique_condBinSum_of_isMinimalClosureMereology {P : U → U → Prop}
    (h : IsMinimalClosureMereology P) {x y : U} (hbdd : ∃ u, ingrediens P x u ∧ ingrediens P y u) :
    ∃! z, IsPartSum P z ({x, y} : Set U) :=
  ⟨condBinSum h.hasCondBinSum hbdd, condBinSum_spec h.hasCondBinSum hbdd, fun _ hz ↦
    (hasUniqueSum_def P).1 (mem_entails_ssp_and_uniqueSum h.isMinimalExtensionalMereology).2
      {x, y} _ _ hz (condBinSum_spec h.hasCondBinSum hbdd)⟩

/-- Minimal Closure Mereology is strictly stronger than Minimal Extensional Mereology:
`fourEltThreeAtoms` models `MEM` while violating `MCM`, whereas `NonemptyFinsetNat` models `MCM`
(`main.tex:500`). -/
theorem mcm_strictly_stronger_than_mem :
    IsMinimalExtensionalMereology fourEltThreeAtoms ∧
      ¬ IsMinimalClosureMereology fourEltThreeAtoms ∧
      IsMinimalClosureMereology nonemptyFinsetStrictSubset := by
  classical
  have hnot : ¬ IsMinimalClosureMereology fourEltThreeAtoms := fun h ↦
    fourEltThreeAtoms_counterexample.2.2.2.2.2.2.1.1 ((hasCondBinSum_def _).1 h.hasCondBinSum 0 1
      ⟨3, (ingrediens_fourEltThreeAtoms_iff 0 3).2 (Or.inr rfl),
        (ingrediens_fourEltThreeAtoms_iff 1 3).2 (Or.inr rfl)⟩)
  have hmcm : IsMinimalClosureMereology nonemptyFinsetStrictSubset := by
    refine (isMinimalClosureMereology_def _).2
      ⟨mem_with_supSubSum_nonemptyFinsetStrictSubset.1.1, (hasCondBinSum_def _).2 fun x y _ ↦ ?_⟩
    refine ⟨⟨x.1 ∪ y.1, x.2.mono Finset.subset_union_left⟩, (isPartSum_def _ _ _).2 ⟨?_, ?_⟩⟩
    · intro s hs
      rw [ingrediens_nonemptyFinsetStrictSubset_iff]
      rcases hs with rfl | hsy
      · exact Finset.subset_union_left
      · rw [Set.mem_singleton_iff] at hsy; subst hsy; exact Finset.subset_union_right
    · intro u hux
      rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hux
      rcases u.2 with ⟨a, hau⟩
      rcases Finset.mem_union.1 (hux hau) with hax | hay
      · exact ⟨x, Set.mem_insert x {y}, (overlaps_part_def _ _ _).2
          ⟨⟨{a}, Finset.singleton_nonempty a⟩,
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hax),
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hau)⟩⟩
      · exact ⟨y, Set.mem_insert_of_mem x rfl, (overlaps_part_def _ _ _).2
          ⟨⟨{a}, Finset.singleton_nonempty a⟩,
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hay),
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hau)⟩⟩
  exact ⟨isMinimalExtensionalMereology_fourEltThreeAtoms, hnot, hmcm⟩

/-- Counterexample to `main.tex:499` (`\eqref{cEs}`): in `NonemptyFinsetNat` under strict subset
inclusion (which satisfies `IsMinimalClosureMereology`), the elements `{0}` and `{1}` share the
upper bound `{0, 1}`, yet `∀ z, IsPartSum nonemptyFinsetStrictSubset z {{0}, {1}}` fails at
`z = {0}`, refuting the printed universal quantifier `\forall z` in place of `\exists z`. -/
theorem erratum_cEs_forall_false :
    IsMinimalClosureMereology nonemptyFinsetStrictSubset ∧
      ¬ (∀ x y : NonemptyFinsetNat,
        (∃ u, ingrediens nonemptyFinsetStrictSubset x u ∧
          ingrediens nonemptyFinsetStrictSubset y u) →
        ∀ z, IsPartSum nonemptyFinsetStrictSubset z ({x, y} : Set NonemptyFinsetNat)) := by
  refine ⟨mcm_strictly_stronger_than_mem.2.2, fun h ↦ ?_⟩
  let x : NonemptyFinsetNat := ⟨{0}, Finset.singleton_nonempty 0⟩
  let y : NonemptyFinsetNat := ⟨{1}, Finset.singleton_nonempty 1⟩
  let u : NonemptyFinsetNat := ⟨{0, 1}, by decide⟩
  have hxsum := h x y ⟨u, (ingrediens_nonemptyFinsetStrictSubset_iff x u).2 (by decide),
    (ingrediens_nonemptyFinsetStrictSubset_iff y u).2 (by decide)⟩ x
  rw [isPartSum_def] at hxsum
  have hyx := (ingrediens_nonemptyFinsetStrictSubset_iff y x).1
    (hxsum.1 y (Set.mem_insert_of_mem x rfl))
  exact absurd (hyx (Finset.mem_singleton_self 1)) (by decide)

end MinimalClosureMereology

end Papers.arxiv_2412_06663
