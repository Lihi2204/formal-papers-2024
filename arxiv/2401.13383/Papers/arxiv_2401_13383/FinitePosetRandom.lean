module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Bosi, Asier Estevan, Magali Zuanon,
   "Partial representations of orderings", arXiv:2401.13383, https://arxiv.org/abs/2401.13383,
   DOI: https://doi.org/10.1142/S0218488518500228. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13383.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite Poset Random Structures and Subset Richter–Peleg Perturbations

This module formalizes Section 3 (`main.tex` L369–542) of Bosi, Estevan, and Zuanon,
*Partial representations of orderings* (`arXiv:2401.13383`), covering the subset Richter–Peleg
perturbation construction, the correspondence between bijective labelings and linear extensions
(`randomStructure`), the total Richter–Peleg representation induced by `randomStructure`, and the
4-element finite poset example `ExamplePoset4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_13383.partialRichterPelegFamily`,
  `Papers.arxiv_2401_13383.isPartialRichterPelegRep_partialRichterPelegFamily`,
  `Papers.arxiv_2401_13383.isContinuousPartialRichterPelegRep_partialRichterPelegFamily`,
  `Papers.arxiv_2401_13383.isUpperSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily`,
  `Papers.arxiv_2401_13383.isLowerSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily`:
  positive rational perturbation of a partial multi-utility representation by a Richter–Peleg
  utility on `(isolatedPoints R)ᶜ ⊆ Y`.
- `Papers.arxiv_2401_13383.mem_randomStructure_iff_exists_isLinearExtension`,
  `Papers.arxiv_2401_13383.randomStructureEquivLinearExtension`,
  `Papers.arxiv_2401_13383.natCard_randomStructure_eq_linearExtensionCount`,
  `Papers.arxiv_2401_13383.le_iff_forall_randomStructure`,
  `Papers.arxiv_2401_13383.randomStructure_eq_iff`,
  `Papers.arxiv_2401_13383.randomStructureReal`,
  `Papers.arxiv_2401_13383.isBijectiveRichterPelegMultiUtility_randomStructureReal`,
  `Papers.arxiv_2401_13383.isRichterPelegMultiUtilityRep_randomStructureReal`:
  bijective linear-extension characterization, order recovery, uniqueness, and 1-based real-valued
  bijective Richter–Peleg multi-utility representation of `randomStructure X`.
- `Papers.arxiv_2401_13383.ExamplePoset4`, `Papers.arxiv_2401_13383.examplePoset4_le_iff`,
  `Papers.arxiv_2401_13383.randomStructure_examplePoset4`,
  `Papers.arxiv_2401_13383.encard_randomStructure_examplePoset4`,
  `Papers.arxiv_2401_13383.isPartialRichterPelegRep_examplePoset4`:
  4-element poset carrier, its 3-element random structure, and its 2-element partial
  Richter–Peleg multi-utility representation.

## Source correspondence

- `main.tex` L369–379: `partialRichterPelegFamily`,
  `isPartialRichterPelegRep_partialRichterPelegFamily`,
  `exists_isPartialRichterPelegRep_of_subset_utility`,
  `isContinuousPartialRichterPelegRep_partialRichterPelegFamily`,
  `exists_isContinuousPartialRichterPelegRep_of_subset_utility`,
  `isUpperSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily`,
  `exists_isUpperSemicontinuousPartialRichterPelegRep_of_subset_utility`,
  `isLowerSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily`,
  `exists_isLowerSemicontinuousPartialRichterPelegRep_of_subset_utility`.
- `main.tex` L416–439:
  `mem_randomStructure_iff_exists_isLinearExtension`, `randomStructureEquivLinearExtension`,
  `natCard_randomStructure_eq_linearExtensionCount`, `randomStructure_nonempty`,
  `le_iff_forall_randomStructure`, `randomStructure_eq_iff`, `randomStructureReal`,
  `isBijectiveRichterPelegMultiUtility_randomStructureReal`,
  `isRichterPelegMultiUtilityRep_randomStructureReal`.
- `main.tex` L456–542: `ExamplePoset4`, `examplePoset4Labeling₁`,
  `examplePoset4Labeling₂`, `examplePoset4Labeling₃`, `randomStructure_examplePoset4`,
  `encard_randomStructure_examplePoset4`, `examplePoset4PartialU₁`, `examplePoset4PartialU₂`,
  `isPartialRichterPelegRep_examplePoset4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13383

open Order Set

section SubsetRichterPelegPerturbation

variable {X : Type*}

/-- Perturbed family
$\mathcal{U} = \{v + q f \mid v \in \mathcal{V},\, q \in \mathbb{Q},\, q > 0\}$. -/
def partialRichterPelegFamily (V : Set (X →. ℝ)) (Y : Set X) (f : Y → ℝ) : Set (X →. ℝ) :=
  {u | ∃ v ∈ V, ∃ q : ℚ, 0 < q ∧ u = addPFun v (smulPFun (q : ℝ) (mkPFun Y f))}

lemma partialRichterPelegFamily_def (V : Set (X →. ℝ)) (Y : Set X) (f : Y → ℝ) :
    partialRichterPelegFamily V Y f =
      {u | ∃ v ∈ V, ∃ q : ℚ, 0 < q ∧ u = addPFun v (smulPFun (q : ℝ) (mkPFun Y f))} := by rfl

@[simp, grind =]
lemma mem_partialRichterPelegFamily_iff {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ}
    {u : X →. ℝ} :
    u ∈ partialRichterPelegFamily V Y f ↔
      ∃ v ∈ V, ∃ q : ℚ, 0 < q ∧ u = addPFun v (smulPFun (q : ℝ) (mkPFun Y f)) := Iff.rfl

private lemma mem_of_compl_isolatedPoints_subset {R : X → X → Prop} {Y : Set X}
    (hY : (isolatedPoints R)ᶜ ⊆ Y) {x y : X} (hne : x ≠ y) (hxy : R x y) : x ∈ Y ∧ y ∈ Y :=
  ⟨by by_contra hx
      exact (isRelIsolated_iff.mp
        (by_contra fun h ↦ hx (hY (mem_isolatedPoints_iff.not.mpr h))) hne.symm).1 hxy,
    by by_contra hy
       exact (isRelIsolated_iff.mp
         (by_contra fun h ↦ hy (hY (mem_isolatedPoints_iff.not.mpr h))) hne).2 hxy⟩

private lemma le_of_forall_pos_rat_add_mul_le {a b c d : ℝ}
    (h : ∀ q : ℚ, 0 < q → a + (q : ℝ) * c ≤ b + (q : ℝ) * d) : a ≤ b := by
  by_contra hlt
  have hab : 0 < a - b := sub_pos.mpr (not_le.mp hlt)
  by_cases hcd : d - c ≤ 0
  · have h1 := h 1 zero_lt_one; push_cast at h1; linarith
  · replace hcd : 0 < d - c := not_le.mp hcd
    rcases exists_rat_btwn (div_pos hab hcd) with ⟨q, hq0, hqlt⟩
    linarith [(lt_div_iff₀ hcd).mp hqlt, h q (Rat.cast_pos.mp hq0)]

/-- Perturbing a partial multi-utility representation `V` of `R` by positive rational multiples of a
Richter–Peleg utility `f` on `Y ⊇ (isolatedPoints R)ᶜ` yields a partial Richter–Peleg
representation. -/
theorem isPartialRichterPelegRep_partialRichterPelegFamily {R : X → X → Prop}
    {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ} (hV : IsPartialMultiUtilityRep R V)
    (hY : (isolatedPoints R)ᶜ ⊆ Y) (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) :
    IsPartialRichterPelegRep R (partialRichterPelegFamily V Y f) := by
  rcases isPartialMultiUtilityRep_iff.mp hV with ⟨hVrefl, hVrel⟩
  rw [isPartialRichterPelegRep_iff, isPartialMultiUtilityRep_iff]
  refine ⟨⟨hVrefl, fun x y hne ↦ ?_⟩, fun x y hstrict ↦ ?_⟩
  · refine ⟨fun hxy ↦ ?_, fun ⟨⟨u₀, hu₀, hle₀⟩, hallU⟩ ↦ ?_⟩
    · rcases mem_of_compl_isolatedPoints_subset hY hne hxy with ⟨hxY, hyY⟩
      rcases (hVrel hne).mp hxy with ⟨⟨v₀, hv₀, hv₀le⟩, hallV⟩
      rcases pFunLeAt_iff.mp hv₀le with ⟨hxv₀, hyv₀, hv₀le⟩
      refine ⟨⟨addPFun v₀ (smulPFun ((1 : ℚ) : ℝ) (mkPFun Y f)),
        ⟨v₀, hv₀, 1, zero_lt_one, rfl⟩,
        pFunLeAt_iff.mpr ⟨⟨hxv₀, hxY⟩, ⟨hyv₀, hyY⟩, ?_⟩⟩, ?_⟩
      · simp only [asSubtype_addPFun, asSubtype_smulPFun, Rat.cast_one, one_mul]
        exact add_le_add hv₀le (hf.le_of_rel hxy)
      · rintro _ ⟨v, hv, q, hq, rfl⟩ ⟨hxv, _⟩ ⟨hyv, _⟩
        simp only [asSubtype_addPFun, asSubtype_smulPFun]
        exact add_le_add (hallV v hv hxv hyv)
          (mul_le_mul_of_nonneg_left (hf.le_of_rel hxy) (Rat.cast_nonneg.mpr hq.le))
    · rcases mem_partialRichterPelegFamily_iff.mp hu₀ with ⟨v₀, hv₀, _, _, rfl⟩
      rcases pFunLeAt_iff.mp hle₀ with ⟨⟨hxv₀, hxY⟩, ⟨hyv₀, hyY⟩, _⟩
      have hallV : ∀ v ∈ V, ∀ (hxv : x ∈ v.Dom) (hyv : y ∈ v.Dom),
          v.asSubtype ⟨x, hxv⟩ ≤ v.asSubtype ⟨y, hyv⟩ := fun v hv hxv hyv ↦
        le_of_forall_pos_rat_add_mul_le (c := f ⟨x, hxY⟩) (d := f ⟨y, hyY⟩) fun q hq ↦ by
          have hle := hallU (addPFun v (smulPFun (q : ℝ) (mkPFun Y f)))
            ⟨v, hv, q, hq, rfl⟩ ⟨hxv, hxY⟩ ⟨hyv, hyY⟩
          exact hle
      exact (hVrel hne).mpr
        ⟨⟨v₀, hv₀, pFunLeAt_iff.mpr ⟨hxv₀, hyv₀, hallV v₀ hv₀ hxv₀ hyv₀⟩⟩, hallV⟩
  · have hne : x ≠ y := fun heq ↦ strictPart_irrefl R x (heq ▸ hstrict)
    rcases mem_of_compl_isolatedPoints_subset hY hne hstrict.1 with ⟨hxY, hyY⟩
    rcases hV.strictPart_iff.mp hstrict with ⟨⟨v₀, hv₀, hv₀lt⟩, hallV⟩
    rcases pFunLtAt_iff.mp hv₀lt with ⟨hxv₀, hyv₀, hv₀lt⟩
    have hflt : f ⟨x, hxY⟩ < f ⟨y, hyY⟩ :=
      hf.lt_of_strict ⟨hstrict.1, hstrict.2⟩
    refine ⟨⟨addPFun v₀ (smulPFun ((1 : ℚ) : ℝ) (mkPFun Y f)),
      ⟨v₀, hv₀, 1, zero_lt_one, rfl⟩,
      pFunLtAt_iff.mpr ⟨⟨hxv₀, hxY⟩, ⟨hyv₀, hyY⟩, ?_⟩⟩, ?_⟩
    · simp only [asSubtype_addPFun, asSubtype_smulPFun, Rat.cast_one, one_mul]
      exact add_lt_add hv₀lt hflt
    · rintro _ ⟨v, hv, q, hq, rfl⟩ ⟨hxv, _⟩ ⟨hyv, _⟩
      simp only [asSubtype_addPFun, asSubtype_smulPFun]
      exact add_lt_add_of_le_of_lt (hallV v hv hxv hyv)
        (mul_lt_mul_of_pos_left hflt (Rat.cast_pos.mpr hq))

/-- Existential partial Richter–Peleg representation from a subset Richter–Peleg utility. -/
theorem exists_isPartialRichterPelegRep_of_subset_utility {R : X → X → Prop}
    {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ} (hV : IsPartialMultiUtilityRep R V)
    (hY : (isolatedPoints R)ᶜ ⊆ Y) (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) :
    ∃ U : Set (X →. ℝ), IsPartialRichterPelegRep R U :=
  ⟨partialRichterPelegFamily V Y f, isPartialRichterPelegRep_partialRichterPelegFamily hV hY hf⟩

/-- Continuous perturbation theorem for `partialRichterPelegFamily`. -/
theorem isContinuousPartialRichterPelegRep_partialRichterPelegFamily [TopologicalSpace X]
    {R : X → X → Prop} {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ}
    (hV : IsContinuousPartialMultiUtilityRep R V) (hY : (isolatedPoints R)ᶜ ⊆ Y)
    (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) (hf_cont : Continuous f) :
    IsContinuousPartialRichterPelegRep R (partialRichterPelegFamily V Y f) := by
  rw [isContinuousPartialMultiUtilityRep_iff] at hV
  refine isContinuousPartialRichterPelegRep_iff.mpr
    ⟨isPartialRichterPelegRep_partialRichterPelegFamily hV.1 hY hf, ?_⟩
  rintro _ ⟨v, hv, q, _, rfl⟩
  exact (hV.2 v hv).add ((isContinuousPFun_mkPFun_iff.mpr hf_cont).smul (q : ℝ))

/-- Existential continuous partial Richter–Peleg representation from a subset utility. -/
theorem exists_isContinuousPartialRichterPelegRep_of_subset_utility [TopologicalSpace X]
    {R : X → X → Prop} {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ}
    (hV : IsContinuousPartialMultiUtilityRep R V) (hY : (isolatedPoints R)ᶜ ⊆ Y)
    (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) (hf_cont : Continuous f) :
    ∃ U : Set (X →. ℝ), IsContinuousPartialRichterPelegRep R U :=
  ⟨partialRichterPelegFamily V Y f,
    isContinuousPartialRichterPelegRep_partialRichterPelegFamily hV hY hf hf_cont⟩

/-- Upper semicontinuous perturbation theorem for `partialRichterPelegFamily`. -/
theorem isUpperSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily [TopologicalSpace X]
    {R : X → X → Prop} {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ}
    (hV : IsUpperSemicontinuousPartialMultiUtilityRep R V) (hY : (isolatedPoints R)ᶜ ⊆ Y)
    (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) (hf_usc : UpperSemicontinuous f) :
    IsUpperSemicontinuousPartialRichterPelegRep R (partialRichterPelegFamily V Y f) := by
  rw [isUpperSemicontinuousPartialMultiUtilityRep_iff] at hV
  refine isUpperSemicontinuousPartialRichterPelegRep_iff.mpr
    ⟨isPartialRichterPelegRep_partialRichterPelegFamily hV.1 hY hf, ?_⟩
  rintro _ ⟨v, hv, q, hq, rfl⟩
  exact (hV.2 v hv).add
    ((isUpperSemicontinuousPFun_mkPFun_iff.mpr hf_usc).smul (Rat.cast_nonneg.mpr hq.le))

/-- Existential upper semicontinuous partial Richter–Peleg representation from a subset utility. -/
theorem exists_isUpperSemicontinuousPartialRichterPelegRep_of_subset_utility [TopologicalSpace X]
    {R : X → X → Prop} {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ}
    (hV : IsUpperSemicontinuousPartialMultiUtilityRep R V) (hY : (isolatedPoints R)ᶜ ⊆ Y)
    (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) (hf_usc : UpperSemicontinuous f) :
    ∃ U : Set (X →. ℝ), IsUpperSemicontinuousPartialRichterPelegRep R U :=
  ⟨partialRichterPelegFamily V Y f,
    isUpperSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily hV hY hf hf_usc⟩

/-- Lower semicontinuous perturbation theorem for `partialRichterPelegFamily`. -/
theorem isLowerSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily [TopologicalSpace X]
    {R : X → X → Prop} {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ}
    (hV : IsLowerSemicontinuousPartialMultiUtilityRep R V) (hY : (isolatedPoints R)ᶜ ⊆ Y)
    (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) (hf_lsc : LowerSemicontinuous f) :
    IsLowerSemicontinuousPartialRichterPelegRep R (partialRichterPelegFamily V Y f) := by
  rw [isLowerSemicontinuousPartialMultiUtilityRep_iff] at hV
  refine isLowerSemicontinuousPartialRichterPelegRep_iff.mpr
    ⟨isPartialRichterPelegRep_partialRichterPelegFamily hV.1 hY hf, ?_⟩
  rintro _ ⟨v, hv, q, hq, rfl⟩
  exact (hV.2 v hv).add
    ((isLowerSemicontinuousPFun_mkPFun_iff.mpr hf_lsc).smul (Rat.cast_nonneg.mpr hq.le))

/-- Existential lower semicontinuous partial Richter–Peleg representation from a subset utility. -/
theorem exists_isLowerSemicontinuousPartialRichterPelegRep_of_subset_utility [TopologicalSpace X]
    {R : X → X → Prop} {V : Set (X →. ℝ)} {Y : Set X} {f : Y → ℝ}
    (hV : IsLowerSemicontinuousPartialMultiUtilityRep R V) (hY : (isolatedPoints R)ᶜ ⊆ Y)
    (hf : IsRichterPelegUtility (InvImage R Subtype.val) f) (hf_lsc : LowerSemicontinuous f) :
    ∃ U : Set (X →. ℝ), IsLowerSemicontinuousPartialRichterPelegRep R U :=
  ⟨partialRichterPelegFamily V Y f,
    isLowerSemicontinuousPartialRichterPelegRep_partialRichterPelegFamily hV hY hf hf_lsc⟩

end SubsetRichterPelegPerturbation

section LabelingsAndRandomStructure

/-- Membership in `randomStructure X` iff `u` is the inverse of a linear extension of `X`. -/
theorem mem_randomStructure_iff_exists_isLinearExtension {X : Type*} [PartialOrder X] [Fintype X]
    {u : X → Fin (Fintype.card X)} :
    u ∈ randomStructure X ↔
      ∃ e : Fin (Fintype.card X) ≃ X, e.IsLinearExtension ∧ u = e.symm := by
  rw [mem_randomStructure_iff, isBijectiveLabeling_iff]
  refine ⟨fun ⟨hbij, hlbl⟩ ↦ ?_, fun ⟨e, he, h⟩ ↦ h ▸ ⟨e.symm.bijective,
    isPosetLabeling_iff.mpr fun _ _ hlt ↦ (Equiv.isLinearExtension_iff_strictMono_symm.mp he) hlt⟩⟩
  let e : Fin (Fintype.card X) ≃ X := (Equiv.ofBijective u hbij).symm
  have hsymm : (e.symm : X → Fin (Fintype.card X)) = u :=
    funext fun x ↦ Equiv.ofBijective_apply u hbij x
  exact ⟨e, Equiv.isLinearExtension_iff_strictMono_symm.mpr
    (hsymm ▸ fun _ _ hlt ↦ isPosetLabeling_iff.mp hlbl hlt), hsymm.symm⟩

/-- Canonical bijection between `randomStructure X` and linear extensions of `X`. -/
noncomputable def randomStructureEquivLinearExtension (X : Type*) [PartialOrder X] [Fintype X] :
    randomStructure X ≃ {e : Fin (Fintype.card X) ≃ X // e.IsLinearExtension} where
  toFun u :=
    let h := isBijectiveLabeling_iff.mp (mem_randomStructure_iff.mp u.2)
    ⟨(Equiv.ofBijective u.1 h.1).symm,
      Equiv.isLinearExtension_iff_strictMono_symm.mpr fun _ _ hlt ↦ isPosetLabeling_iff.mp h.2 hlt⟩
  invFun e := ⟨e.1.symm, mem_randomStructure_iff_exists_isLinearExtension.mpr ⟨e.1, e.2, rfl⟩⟩
  left_inv u := by ext x; rfl
  right_inv e := by
    ext i; apply e.1.symm.injective
    exact (Equiv.apply_symm_apply (Equiv.ofBijective (⇑e.1.symm) _) i).trans
      (e.1.symm_apply_apply i).symm

/-- The cardinality of `randomStructure X` equals `Order.linearExtensionCount X`. -/
theorem natCard_randomStructure_eq_linearExtensionCount (X : Type*) [PartialOrder X] [Fintype X] :
    Nat.card (randomStructure X) = linearExtensionCount X :=
  linearExtensionCount_eq_natCard X ▸ Nat.card_congr (randomStructureEquivLinearExtension X)

/-- Every finite poset admits at least one bijective labeling in its random structure. -/
theorem randomStructure_nonempty (X : Type*) [PartialOrder X] [Fintype X] :
    (randomStructure X).Nonempty :=
  let ⟨e, he⟩ := Equiv.exists_isLinearExtension X
  ⟨e.symm, mem_randomStructure_iff_exists_isLinearExtension.mpr ⟨e, he, rfl⟩⟩

private lemma exists_randomStructure_lt_of_not_le {X : Type*} [PartialOrder X] [Fintype X]
    {x y : X} (hnxy : ¬ x ≤ y) : ∃ u ∈ randomStructure X, u y < u x := by
  classical
  let p : X → Prop := fun z ↦ ¬ x ≤ z
  rcases Equiv.exists_isLinearExtension {z : X // p z} with ⟨eA, heA⟩
  rcases Equiv.exists_isLinearExtension {z : X // ¬ p z} with ⟨eB, heB⟩
  have hcard : Fintype.card {z : X // p z} + Fintype.card {z : X // ¬ p z} = Fintype.card X :=
    Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl p))
  let eSum := finSumFinEquiv.symm.trans ((Equiv.sumCongr eA eB).trans (Equiv.sumCompl p))
  let e : Fin (Fintype.card X) ≃ X := (finCongr hcard).symm.trans eSum
  have he : e.IsLinearExtension := Equiv.isLinearExtension_iff.mpr fun i j hij ↦ by
    suffices hsum : (finCongr hcard).symm i ≤ (finCongr hcard).symm j by
      simpa only [finCongr_symm, finCongr_apply, Fin.le_def, Fin.val_cast] using hsum
    obtain ⟨si, hsi⟩ := finSumFinEquiv.surjective ((finCongr hcard).symm i)
    obtain ⟨sj, hsj⟩ := finSumFinEquiv.surjective ((finCongr hcard).symm j)
    have hij' : eSum (finSumFinEquiv si) ≤ eSum (finSumFinEquiv sj) := by
      simpa only [e, Equiv.trans_apply, hsi, hsj] using hij
    simp only [eSum, Equiv.trans_apply, Equiv.symm_apply_apply] at hij'
    rw [← hsi, ← hsj]
    rcases si with ai | bi <;> rcases sj with aj | bj
    · simpa only [finSumFinEquiv_apply_left, Fin.le_def, Fin.val_castAdd] using heA.le_of_le hij'
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.le_def,
        Fin.val_castAdd, Fin.val_natAdd]
      exact (ai.isLt.trans_le (Nat.le_add_right _ _)).le
    · exact False.elim ((eA aj).2 ((not_not.mp (eB bi).2).trans hij'))
    · simp only [finSumFinEquiv_apply_right, Fin.le_def, Fin.val_natAdd]
      exact Nat.add_le_add_left (heB.le_of_le hij') _
  refine ⟨e.symm, mem_randomStructure_iff_exists_isLinearExtension.mpr ⟨e, he, rfl⟩, ?_⟩
  let iy : Fin (Fintype.card X) := finCongr hcard (finSumFinEquiv (Sum.inl (eA.symm ⟨y, hnxy⟩)))
  let ix : Fin (Fintype.card X) :=
    finCongr hcard (finSumFinEquiv (Sum.inr (eB.symm ⟨x, not_not.mpr le_rfl⟩)))
  have hey : e iy = y := by simp [e, eSum, iy]
  have hex : e ix = x := by simp [e, eSum, ix]
  rw [← hey, ← hex, e.symm_apply_apply, e.symm_apply_apply]
  simp only [iy, ix, finCongr_apply, Fin.lt_def, Fin.val_cast, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
  exact (eA.symm ⟨y, hnxy⟩).isLt.trans_le (Nat.le_add_right _ _)

/-- On a finite poset `X`, `x ≤ y` holds iff `u x ≤ u y` for every `u ∈ randomStructure X`. -/
theorem le_iff_forall_randomStructure {X : Type*} [PartialOrder X] [Fintype X] {x y : X} :
    x ≤ y ↔ ∀ u ∈ randomStructure X, u x ≤ u y := by
  refine ⟨fun hxy u hu ↦ ?_, fun hall ↦ by_contra fun hnxy ↦ ?_⟩
  · have hlbl := (isBijectiveLabeling_iff.mp (mem_randomStructure_iff.mp hu)).2
    exact (StrictMono.monotone fun _ _ hlt ↦ isPosetLabeling_iff.mp hlbl hlt) hxy
  · rcases exists_randomStructure_lt_of_not_le hnxy with ⟨u, hu, hlt⟩
    exact hlt.not_ge (hall u hu)

/-- Two `PartialOrder X` structures on a finite type have the same `randomStructure` iff equal. -/
theorem randomStructure_eq_iff {X : Type*} [Fintype X] (P₁ P₂ : PartialOrder X) :
    @randomStructure X P₁ _ = @randomStructure X P₂ _ ↔ P₁ = P₂ :=
  ⟨fun h ↦ PartialOrder.ext fun x y ↦ by
    rw [@le_iff_forall_randomStructure X P₁ _ x y, @le_iff_forall_randomStructure X P₂ _ x y, h],
    fun h ↦ h ▸ rfl⟩

/-- Real-valued utility family obtained by shifting and casting each labeling in
`randomStructure X` onto `{1, ..., Nat.card X} ⊆ ℝ` via `x ↦ (u x : ℕ) + 1`. -/
def randomStructureReal (X : Type*) [PartialOrder X] [Fintype X] : Set (X → ℝ) :=
  (fun (u : X → Fin (Fintype.card X)) x ↦ ((u x : ℕ) + 1 : ℝ)) '' randomStructure X

lemma randomStructureReal_def (X : Type*) [PartialOrder X] [Fintype X] :
    randomStructureReal X =
      (fun (u : X → Fin (Fintype.card X)) x ↦ ((u x : ℕ) + 1 : ℝ)) '' randomStructure X := by
  rfl

@[simp, grind =]
lemma mem_randomStructureReal_iff {X : Type*} [PartialOrder X] [Fintype X] {v : X → ℝ} :
    v ∈ randomStructureReal X ↔
      ∃ u ∈ randomStructure X, (fun x ↦ ((u x : ℕ) + 1 : ℝ)) = v := Iff.rfl

/-- Shifting and casting `randomStructure X` onto `{1, ..., Nat.card X} ⊆ ℝ` yields a bijective
Richter–Peleg multi-utility representation (`Order.IsBijectiveRichterPelegMultiUtility`). -/
theorem isBijectiveRichterPelegMultiUtility_randomStructureReal (X : Type*) [PartialOrder X]
    [Fintype X] :
    IsBijectiveRichterPelegMultiUtility (randomStructureReal X) := by
  rw [isBijectiveRichterPelegMultiUtility_iff, isRichterPelegMultiUtility_iff]
  refine ⟨⟨IsMultiUtility.of_forall_iff fun x y ↦ ?_, ?_⟩, ?_⟩
  · rw [le_iff_forall_randomStructure]
    refine ⟨by
        rintro h _ ⟨u, hu, rfl⟩
        exact add_le_add_left (Nat.cast_le.mpr (Fin.le_def.mp (h u hu))) 1,
      fun h u hu ↦ Fin.le_def.mpr ?_⟩
    exact Nat.cast_le.mp (le_of_add_le_add_right (h _ ⟨u, hu, rfl⟩))
  · rintro _ ⟨u, hu, rfl⟩
    have hlbl := (isBijectiveLabeling_iff.mp (mem_randomStructure_iff.mp hu)).2
    have hsm : StrictMono u := fun _ _ hlt ↦ isPosetLabeling_iff.mp hlbl hlt
    exact isRichterPelegUtility_le_iff_strictMono.mpr fun _ _ hlt ↦
      add_lt_add_left (Nat.cast_lt.mpr (Fin.lt_def.mp (hsm hlt))) 1
  · rintro _ ⟨u, hu, rfl⟩
    have hbij : Function.Bijective u :=
      (isBijectiveLabeling_iff.mp (mem_randomStructure_iff.mp hu)).1
    refine ⟨fun x _ ↦ ⟨(u x : ℕ) + 1, ⟨Nat.succ_pos _, ?_⟩, by simp⟩,
      fun x _ y _ hxy ↦ hbij.1 (Fin.ext (Nat.cast_injective (add_right_cancel hxy))), ?_⟩
    · rw [Nat.card_eq_fintype_card]; exact (u x).isLt
    · rintro _ ⟨k, ⟨hk1, hkn⟩, rfl⟩
      have hklt : k - 1 < Fintype.card X := by
        rw [Nat.card_eq_fintype_card] at hkn; omega
      obtain ⟨x, hx⟩ := hbij.2 ⟨k - 1, hklt⟩
      refine ⟨x, mem_univ x, ?_⟩
      simp only [hx]
      rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]

/-- Casting `randomStructure X` into `ℝ` yields a Richter–Peleg multi-utility representation. -/
theorem isRichterPelegMultiUtilityRep_randomStructureReal (X : Type*) [PartialOrder X]
    [Fintype X] :
    IsRichterPelegMultiUtility (· ≤ · : X → X → Prop) (randomStructureReal X) :=
  (isBijectiveRichterPelegMultiUtility_randomStructureReal X).isRichterPelegMultiUtility

private lemma isBijectiveLabeling_of_inj {X : Type*} [PartialOrder X] [Fintype X]
    {u : X → Fin (Fintype.card X)} (hinj : Function.Injective u)
    (hlt : ∀ a b : X, a < b → (u a).val < (u b).val) : IsBijectiveLabeling u :=
  isBijectiveLabeling_iff.mpr
    ⟨(Fintype.bijective_iff_injective_and_card u).mpr ⟨hinj, (Fintype.card_fin _).symm⟩,
      isPosetLabeling_iff.mpr fun a b hab ↦ Fin.lt_def.mpr (hlt a b hab)⟩

end LabelingsAndRandomStructure

section ExamplePoset4Section

/-- Four-element carrier $\{x_1, x_2, x_3, x_4\}$ with $x_1 \sqsubset x_2 \sqsubset x_4$ and
$x_3 \sqsubset x_4$. -/
inductive ExamplePoset4 : Type | x₁ | x₂ | x₃ | x₄ deriving DecidableEq, Repr

/-- Canonical `Fintype` structure on `ExamplePoset4` of cardinality `4`. -/
instance instFintypeExamplePoset4 : Fintype ExamplePoset4 :=
  ⟨⟨[ExamplePoset4.x₁, .x₂, .x₃, .x₄], by decide⟩, fun x ↦ by cases x <;> decide⟩

@[simp] lemma card_examplePoset4 : Fintype.card ExamplePoset4 = 4 := rfl

/-- Partial order on `ExamplePoset4` generated by $x_1 < x_2 < x_4$ and $x_3 < x_4$. -/
instance instPartialOrderExamplePoset4 : PartialOrder ExamplePoset4 where
  le x y := x = y ∨ (x = .x₁ ∧ (y = .x₂ ∨ y = .x₄)) ∨ (x = .x₂ ∧ y = .x₄) ∨ (x = .x₃ ∧ y = .x₄)
  le_refl _ := Or.inl rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

/-- Decidable weak order relation on `ExamplePoset4`. -/
instance instDecidableLEExamplePoset4 :
    DecidableRel (· ≤ · : ExamplePoset4 → ExamplePoset4 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ _))

/-- Decidable strict order relation on `ExamplePoset4`. -/
instance instDecidableLTExamplePoset4 :
    DecidableRel (· < · : ExamplePoset4 → ExamplePoset4 → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Explicit characterization of the partial order on `ExamplePoset4`. -/
lemma examplePoset4_le_iff {x y : ExamplePoset4} :
    x ≤ y ↔
      x = y ∨ (x = .x₁ ∧ (y = .x₂ ∨ y = .x₄)) ∨ (x = .x₂ ∧ y = .x₄) ∨ (x = .x₃ ∧ y = .x₄) :=
  Iff.rfl

/-- First bijective labeling $(x_1, x_2, x_3, x_4) \mapsto (0, 1, 2, 3)$ of `ExamplePoset4`. -/
def examplePoset4Labeling₁ : ExamplePoset4 → Fin (Fintype.card ExamplePoset4)
  | .x₁ => ⟨0, by decide⟩ | .x₂ => ⟨1, by decide⟩ | .x₃ => ⟨2, by decide⟩ | .x₄ => ⟨3, by decide⟩

/-- Second bijective labeling $(x_1, x_2, x_3, x_4) \mapsto (0, 2, 1, 3)$ of `ExamplePoset4`. -/
def examplePoset4Labeling₂ : ExamplePoset4 → Fin (Fintype.card ExamplePoset4)
  | .x₁ => ⟨0, by decide⟩ | .x₂ => ⟨2, by decide⟩ | .x₃ => ⟨1, by decide⟩ | .x₄ => ⟨3, by decide⟩

/-- Third bijective labeling $(x_1, x_2, x_3, x_4) \mapsto (1, 2, 0, 3)$ of `ExamplePoset4`. -/
def examplePoset4Labeling₃ : ExamplePoset4 → Fin (Fintype.card ExamplePoset4)
  | .x₁ => ⟨1, by decide⟩ | .x₂ => ⟨2, by decide⟩ | .x₃ => ⟨0, by decide⟩ | .x₄ => ⟨3, by decide⟩

/-- `randomStructure ExamplePoset4` consists of the three labelings `examplePoset4Labeling₁..₃`. -/
theorem randomStructure_examplePoset4 :
    randomStructure ExamplePoset4 =
      {examplePoset4Labeling₁, examplePoset4Labeling₂, examplePoset4Labeling₃} := by
  ext u; rw [mem_randomStructure_iff]; simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rcases isBijectiveLabeling_iff.mp hu with ⟨⟨hinj, _⟩, hlbl⟩
    have hlt := fun ⦃x y : ExamplePoset4⦄ ↦ isPosetLabeling_iff.mp hlbl (x := x) (y := y)
    have h12 : (u .x₁).val < (u .x₂).val := Fin.lt_def.mp (hlt (by decide))
    have h24 : (u .x₂).val < (u .x₄).val := Fin.lt_def.mp (hlt (by decide))
    have h34 : (u .x₃).val < (u .x₄).val := Fin.lt_def.mp (hlt (by decide))
    have h13 : (u .x₁).val ≠ (u .x₃).val := fun h ↦ absurd (hinj (Fin.ext h)) (by decide)
    have h23 : (u .x₂).val ≠ (u .x₃).val := fun h ↦ absurd (hinj (Fin.ext h)) (by decide)
    have hv4 := (u .x₄).isLt; have hcard : Fintype.card ExamplePoset4 = 4 := rfl
    have hcases :
        ((u .x₁).val = 0 ∧ (u .x₂).val = 1 ∧ (u .x₃).val = 2 ∧ (u .x₄).val = 3) ∨
        ((u .x₁).val = 0 ∧ (u .x₂).val = 2 ∧ (u .x₃).val = 1 ∧ (u .x₄).val = 3) ∨
        ((u .x₁).val = 1 ∧ (u .x₂).val = 2 ∧ (u .x₃).val = 0 ∧ (u .x₄).val = 3) := by omega
    rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; ext z; cases z <;> simp [examplePoset4Labeling₁, h1, h2, h3, h4]
    · right; left; ext z; cases z <;> simp [examplePoset4Labeling₂, h1, h2, h3, h4]
    · right; right; ext z; cases z <;> simp [examplePoset4Labeling₃, h1, h2, h3, h4]
  · rintro (rfl | rfl | rfl) <;>
      exact isBijectiveLabeling_of_inj
        (fun a b h ↦ by
          have hv := congrArg Fin.val h
          cases a <;> cases b <;> simp_all [examplePoset4Labeling₁, examplePoset4Labeling₂,
            examplePoset4Labeling₃])
        (fun a b hab ↦ by cases a <;> cases b <;> revert hab <;> decide)

/-- The random structure of `ExamplePoset4` has extended cardinality `3`. -/
theorem encard_randomStructure_examplePoset4 : (randomStructure ExamplePoset4).encard = 3 := by
  rw [randomStructure_examplePoset4]
  have h12 : examplePoset4Labeling₁ ≠ examplePoset4Labeling₂ :=
    fun h ↦ absurd (congrArg Fin.val (congrFun h .x₃)) (by decide)
  have h13 : examplePoset4Labeling₁ ≠ examplePoset4Labeling₃ :=
    fun h ↦ absurd (congrArg Fin.val (congrFun h .x₃)) (by decide)
  have h23 : examplePoset4Labeling₂ ≠ examplePoset4Labeling₃ :=
    fun h ↦ absurd (congrArg Fin.val (congrFun h .x₃)) (by decide)
  have hnot :
      examplePoset4Labeling₁ ∉ ({examplePoset4Labeling₂, examplePoset4Labeling₃} : Set _) :=
    fun h ↦ h.elim h12 h13
  rw [encard_insert_of_notMem hnot, encard_pair h23]; norm_num

/-- First partial utility on `ExamplePoset4`, defined on `{x₁, x₂, x₄}` with values `(1, 2, 3)`. -/
def examplePoset4PartialU₁ : ExamplePoset4 →. ℝ :=
  mkPFun {.x₁, .x₂, .x₄} fun x ↦ match x.1 with | .x₁ => 1 | .x₂ => 2 | .x₃ => 0 | .x₄ => 3

/-- Second partial utility on `ExamplePoset4`, defined on `{x₃, x₄}` with values `(1, 2)`. -/
def examplePoset4PartialU₂ : ExamplePoset4 →. ℝ :=
  mkPFun {.x₃, .x₄} fun x ↦ match x.1 with | .x₃ => 1 | .x₄ => 2 | _ => 0

/-- `{examplePoset4PartialU₁, examplePoset4PartialU₂}` is a two-element partial Richter–Peleg
multi-utility representation of `ExamplePoset4`. -/
theorem isPartialRichterPelegRep_examplePoset4 :
    IsPartialRichterPelegRep (· ≤ · : ExamplePoset4 → ExamplePoset4 → Prop)
      {examplePoset4PartialU₁, examplePoset4PartialU₂} ∧
      ({examplePoset4PartialU₁, examplePoset4PartialU₂} : Set (ExamplePoset4 →. ℝ)).encard =
        2 := by
  refine ⟨?_, encard_pair fun h ↦ ?_⟩
  · rw [isPartialRichterPelegRep_iff, isPartialMultiUtilityRep_iff]
    refine ⟨⟨inferInstance, fun x y hne ↦ ?_⟩, fun x y hstrict ↦ ?_⟩
    · cases x <;> cases y <;> simp only [ne_eq, not_true_eq_false] at hne ⊢
      all_goals
        simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq, examplePoset4PartialU₁, examplePoset4PartialU₂]
        norm_num [examplePoset4_le_iff]
    · have hlt : x < y := lt_of_le_not_ge hstrict.1 hstrict.2
      cases x <;> cases y <;> (try exact absurd hlt (by decide))
      all_goals
        simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq, examplePoset4PartialU₁, examplePoset4PartialU₂]
        norm_num
  · have hx1 : ExamplePoset4.x₁ ∈ examplePoset4PartialU₁.Dom := by simp [examplePoset4PartialU₁]
    rw [congrArg PFun.Dom h] at hx1; simp [examplePoset4PartialU₂] at hx1

end ExamplePoset4Section

end Papers.arxiv_2401_13383
