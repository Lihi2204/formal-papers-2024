module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Samanta, S. Jana, S. Kar, "Quotient of
   Topological Ternary Semigroup", arXiv:2408.09747, https://arxiv.org/abs/2408.09747v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09747.QuotientSemigroup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quotient Topological Ternary Groups

This module formalizes Definition 2.17 and the topological ternary group results in Section 3
(lines 332–387) of S. Samanta, S. Jana, and S. Kar, *Quotient of Topological Ternary Semigroup*
(`arXiv:2408.09747`), under standard Lean axioms, together with concrete intended-domain
instantiations on `(ℝ, a + b + c)` modulo `ℤ` and `(ℤ, a - b + c)` modulo `2ℤ`.

## Main declarations

* `TopologicalTernaryGroup`, `TopologicalTernaryGroup.toTopologicalTernarySemigroup`,
  `continuous_tinv_iff_nhds`: topological ternary groups (Definition 2.17) and neighborhood
  characterization of continuous ternary inversion.
* `leftTranslationHomeomorph`, `rightTranslationHomeomorph`, `lateralTranslationHomeomorph`,
  `inversionHomeomorph`, `isOpen_tmul_left_pair`, `isOpen_tmul_right_pair`,
  `isOpen_tmul_mid_pair`, `isOpen_tinv_image`: homeomorphism of translations and inversion and
  openness of images of open sets.
* `isOpen_ternaryMulSet_right`, `isOpen_ternaryMulSet_mid`, `isOpen_ternaryMulSet_left`: openness
  of triple products `AAU`, `AUA`, `UAA` when `U` is open.
* `isOpen_leftCoset`, `IsTernarySubgroup.isClosed_of_isOpen`: openness of left cosets of an open
  subset and closedness of every open ternary subgroup.
* `isOpenMap_quotientMk_cosetSetoid`, `isQuotientMap_prod3_cosetSetoid`,
  `continuous_quotient_tmul_cosetSetoid`, `continuous_quotient_tinv_cosetSetoid`,
  `isClosedRel_cosetSetoid`, `t2Space_quotient_cosetSetoid`, `quotientTopologicalTernaryGroup`:
  three-step proof that `S / H` is a topological ternary group for any closed normal ternary
  subgroup `H` of `S`.
* Concrete witnesses: `realAddTernaryGroup`, `realAddTopologicalTernaryGroup`, `intSet`,
  `intSet_isNormalTernarySubgroup`, `realAddQuotientIntTopologicalTernaryGroup`,
  `nontrivial_realAddQuotientInt`, `realSubAddTernaryGroup`, `realSubAddTopologicalTernaryGroup`,
  `not_isNormalTernarySubgroup_intSet_subAdd`, and `intSubAddTopologicalTernaryGroup`.

## Source correspondence

* `main.tex` Definition 2.17 (`TopologicalTernaryGroup`,
  `continuous_tinv_iff_nhds`), Theorem `\ref{ch2:t:tg_homeo}` (`leftTranslationHomeomorph`,
  `rightTranslationHomeomorph`, `lateralTranslationHomeomorph`, `inversionHomeomorph`),
  Corollary `\ref{ch2:c:closurecor}` (`isOpen_ternaryMulSet_right`, `isOpen_ternaryMulSet_mid`,
  `isOpen_ternaryMulSet_left`), Theorem `\ref{ch2:t:clopen}`
  (`IsTernarySubgroup.isClosed_of_isOpen`), and the main quotient theorem at line 370
  (`quotientTopologicalTernaryGroup`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09747

open Filter Set Topology

/-! ### 1. Topological ternary groups (Definition 2.17) -/

/-- A topological ternary group is a ternary group equipped with a Hausdorff topology making both
the ternary multiplication $S \times S \times S \to S$ and the ternary inversion $S \to S$
continuous. -/
class TopologicalTernaryGroup (S : Type*) [TopologicalSpace S] extends TernaryGroup S where
  /-- Hausdorff separation on `S`. -/
  t2Space : T2Space S
  /-- Continuity of uncurried ternary multiplication `S × S × S → S`. -/
  continuous_tmul : Continuous (tmulUncurry S)
  /-- Continuity of the ternary inversion map `S → S`. -/
  continuous_tinv : Continuous (tinv : S → S)

/-- Every topological ternary group is a topological ternary semigroup. -/
instance (priority := 100) TopologicalTernaryGroup.toTopologicalTernarySemigroup
    {S : Type*} [TopologicalSpace S] [h : TopologicalTernaryGroup S] :
    TopologicalTernarySemigroup S where
  toTernarySemigroup := h.toTernarySemigroup
  nonempty := h.nonempty
  t2Space := h.t2Space
  continuous_tmul := h.continuous_tmul

/-- Continuity of ternary multiplication in the triple-product form `(a, b, c) ↦ abc`. -/
theorem TopologicalTernaryGroup.continuous_tmul₃ {S : Type*} [TopologicalSpace S]
    [TopologicalTernaryGroup S] :
    Continuous (fun p : S × S × S ↦ tmul p.1 p.2.1 p.2.2) :=
  TopologicalTernaryGroup.continuous_tmul

/-- Neighborhood characterization of continuous ternary inversion: `tinv` is continuous iff for
every `x` and every open neighborhood `W` of `tinv x`, there exists an open neighborhood `V` of
`x` with `tinv '' V ⊆ W`. -/
theorem continuous_tinv_iff_nhds {S : Type*} [TopologicalSpace S] [TernaryGroup S] :
    Continuous (tinv : S → S) ↔
      ∀ x : S, ∀ W : Set S, IsOpen W → tinv x ∈ W →
        ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ tinv '' V ⊆ W := by
  constructor
  · intro hcont x W hWo hxW
    exact ⟨tinv ⁻¹' W, hWo.preimage hcont, hxW, Set.image_preimage_subset tinv W⟩
  · intro hnhds
    refine continuous_def.mpr fun W hWo ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    obtain ⟨V, hVo, hxV, hVW⟩ := hnhds x W hWo hx
    exact ⟨V, Set.image_subset_iff.mp hVW, hVo, hxV⟩

/-- In a topological ternary group, every open neighborhood `W` of `tinv x` contains `tinv '' V`
for some open neighborhood `V` of `x`. -/
theorem TopologicalTernaryGroup.exists_isOpen_tinv_image_subset {S : Type*} [TopologicalSpace S]
    [TopologicalTernaryGroup S] (x : S) {W : Set S} (hWo : IsOpen W) (hxW : tinv x ∈ W) :
    ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ tinv '' V ⊆ W :=
  continuous_tinv_iff_nhds.mp TopologicalTernaryGroup.continuous_tinv x W hWo hxW

/-! ### 2. Translations and inversion as homeomorphisms -/

section TranslationsAndInversion

variable {S : Type*} [TopologicalSpace S] [TopologicalTernaryGroup S]

/-- The left translation `x ↦ abx` is a self-homeomorphism of a topological ternary group `S`. -/
noncomputable def leftTranslationHomeomorph (a b : S) : S ≃ₜ S where
  toFun x := tmul a b x
  invFun x := tmul (tinv b) (tinv a) x
  left_inv x := by
    calc
      tmul (tinv b) (tinv a) (tmul a b x)
          = tmul (tmul (tinv b) (tinv a) a) b x :=
            (tmul_assoc_left_right (tinv b) (tinv a) a b x).symm
      _ = tmul (tinv b) b x := by rw [tinv_tmul_right]
      _ = x := tinv_tmul_left b x
  right_inv x := by
    calc
      tmul a b (tmul (tinv b) (tinv a) x)
          = tmul (tmul a b (tinv b)) (tinv a) x :=
            (tmul_assoc_left_right a b (tinv b) (tinv a) x).symm
      _ = tmul a (tinv a) x := by rw [tmul_tinv_right]
      _ = x := tmul_tinv_left a x
  continuous_toFun :=
    TopologicalTernaryGroup.continuous_tmul.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  continuous_invFun :=
    TopologicalTernaryGroup.continuous_tmul.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))

@[simp]
theorem leftTranslationHomeomorph_apply (a b x : S) :
    leftTranslationHomeomorph a b x = tmul a b x := rfl

@[simp]
theorem leftTranslationHomeomorph_symm_apply (a b x : S) :
    (leftTranslationHomeomorph a b).symm x = tmul (tinv b) (tinv a) x := rfl

/-- The right translation `x ↦ xab` is a self-homeomorphism of a topological ternary group `S`. -/
noncomputable def rightTranslationHomeomorph (a b : S) : S ≃ₜ S where
  toFun x := tmul x a b
  invFun x := tmul x (tinv b) (tinv a)
  left_inv x := by
    calc
      tmul (tmul x a b) (tinv b) (tinv a)
          = tmul x a (tmul b (tinv b) (tinv a)) :=
            tmul_assoc_left_right x a b (tinv b) (tinv a)
      _ = tmul x a (tinv a) := by rw [tmul_tinv_left]
      _ = x := tmul_tinv_right x a
  right_inv x := by
    calc
      tmul (tmul x (tinv b) (tinv a)) a b
          = tmul x (tinv b) (tmul (tinv a) a b) :=
            tmul_assoc_left_right x (tinv b) (tinv a) a b
      _ = tmul x (tinv b) b := by rw [tinv_tmul_left]
      _ = x := tinv_tmul_right x b
  continuous_toFun :=
    TopologicalTernaryGroup.continuous_tmul.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  continuous_invFun :=
    TopologicalTernaryGroup.continuous_tmul.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))

@[simp]
theorem rightTranslationHomeomorph_apply (a b x : S) :
    rightTranslationHomeomorph a b x = tmul x a b := rfl

@[simp]
theorem rightTranslationHomeomorph_symm_apply (a b x : S) :
    (rightTranslationHomeomorph a b).symm x = tmul x (tinv b) (tinv a) := rfl

/-- The lateral translation `x ↦ axb` is a self-homeomorphism of a topological ternary group
`S`. -/
noncomputable def lateralTranslationHomeomorph (a b : S) : S ≃ₜ S where
  toFun x := tmul a x b
  invFun x := tmul (tinv a) x (tinv b)
  left_inv x := by
    calc
      tmul (tinv a) (tmul a x b) (tinv b)
          = tmul (tmul (tinv a) a x) b (tinv b) := (tmul_assoc_left (tinv a) a x b (tinv b)).symm
      _ = tmul x b (tinv b) := by rw [tinv_tmul_left]
      _ = x := tmul_tinv_right x b
  right_inv x := by
    calc
      tmul a (tmul (tinv a) x (tinv b)) b
          = tmul (tmul a (tinv a) x) (tinv b) b := (tmul_assoc_left a (tinv a) x (tinv b) b).symm
      _ = tmul x (tinv b) b := by rw [tmul_tinv_left]
      _ = x := tinv_tmul_right x b
  continuous_toFun :=
    TopologicalTernaryGroup.continuous_tmul.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  continuous_invFun :=
    TopologicalTernaryGroup.continuous_tmul.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))

@[simp]
theorem lateralTranslationHomeomorph_apply (a b x : S) :
    lateralTranslationHomeomorph a b x = tmul a x b := rfl

@[simp]
theorem lateralTranslationHomeomorph_symm_apply (a b x : S) :
    (lateralTranslationHomeomorph a b).symm x = tmul (tinv a) x (tinv b) := rfl

end TranslationsAndInversion

/-- The ternary inversion `x ↦ x⁻¹` is an involutive self-homeomorphism of a topological ternary
group `S`. -/
noncomputable def inversionHomeomorph (S : Type*) [TopologicalSpace S]
    [TopologicalTernaryGroup S] : S ≃ₜ S where
  toFun := tinv
  invFun := tinv
  left_inv := tinv_tinv
  right_inv := tinv_tinv
  continuous_toFun := TopologicalTernaryGroup.continuous_tinv
  continuous_invFun := TopologicalTernaryGroup.continuous_tinv

@[simp]
theorem inversionHomeomorph_apply {S : Type*} [TopologicalSpace S] [TopologicalTernaryGroup S]
    (x : S) : inversionHomeomorph S x = tinv x := rfl

@[simp]
theorem inversionHomeomorph_symm_apply {S : Type*} [TopologicalSpace S]
    [TopologicalTernaryGroup S] (x : S) : (inversionHomeomorph S).symm x = tinv x := rfl

section ImageOpenness

variable {S : Type*} [TopologicalSpace S] [TopologicalTernaryGroup S]

theorem ternaryMulSet_singleton_left_pair (a b : S) (U : Set S) :
    ternaryMulSet {a} {b} U = leftTranslationHomeomorph a b '' U := by
  ext x
  simp [mem_ternaryMulSet, eq_comm]

theorem ternaryMulSet_singleton_right_pair (a b : S) (U : Set S) :
    ternaryMulSet U {a} {b} = rightTranslationHomeomorph a b '' U := by
  ext x
  simp [mem_ternaryMulSet, eq_comm]

theorem ternaryMulSet_singleton_mid_pair (a b : S) (U : Set S) :
    ternaryMulSet {a} U {b} = lateralTranslationHomeomorph a b '' U := by
  ext x
  simp [mem_ternaryMulSet, eq_comm]

/-- For an open subset `U` and elements `a, b : S`, the left translate `abU` is open in `S`. -/
theorem isOpen_tmul_left_pair (a b : S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet {a} {b} U) := by
  rw [ternaryMulSet_singleton_left_pair]
  exact (leftTranslationHomeomorph a b).isOpenMap U hU

/-- For an open subset `U` and elements `a, b : S`, the right translate `Uab` is open in `S`. -/
theorem isOpen_tmul_right_pair (a b : S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet U {a} {b}) := by
  rw [ternaryMulSet_singleton_right_pair]
  exact (rightTranslationHomeomorph a b).isOpenMap U hU

/-- For an open subset `U` and elements `a, b : S`, the lateral translate `aUb` is open in
`S`. -/
theorem isOpen_tmul_mid_pair (a b : S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet {a} U {b}) := by
  rw [ternaryMulSet_singleton_mid_pair]
  exact (lateralTranslationHomeomorph a b).isOpenMap U hU

/-- For an open subset `U` of `S`, its ternary inverse image `U⁻¹` is open in `S`. -/
theorem isOpen_tinv_image {U : Set S} (hU : IsOpen U) : IsOpen (tinv '' U) :=
  (inversionHomeomorph S).isOpenMap U hU

end ImageOpenness

/-! ### 3. Openness of triple set products with an open factor -/

section OpenTripleProducts

variable {S : Type*} [TopologicalSpace S] [TopologicalTernaryGroup S]

private lemma ternaryMulSet_eq_biUnion_left_pair (A B U : Set S) :
    ternaryMulSet A B U = ⋃ a ∈ A, ⋃ b ∈ B, ternaryMulSet {a} {b} U := by
  ext x
  simp [mem_ternaryMulSet]

private lemma ternaryMulSet_eq_biUnion_mid_pair (A U B : Set S) :
    ternaryMulSet A U B = ⋃ a ∈ A, ⋃ b ∈ B, ternaryMulSet {a} U {b} := by
  ext x
  constructor
  · rintro ⟨a, ha, u, hu, b, hb, rfl⟩
    exact Set.mem_iUnion₂.mpr
      ⟨a, ha, Set.mem_iUnion₂.mpr ⟨b, hb, tmul_mem_ternaryMulSet rfl hu rfl⟩⟩
  · intro hx
    obtain ⟨a, ha, b, hb, u, hu, rfl⟩ := by simpa using hx
    exact tmul_mem_ternaryMulSet ha hu hb

private lemma ternaryMulSet_eq_biUnion_right_pair (U A B : Set S) :
    ternaryMulSet U A B = ⋃ a ∈ A, ⋃ b ∈ B, ternaryMulSet U {a} {b} := by
  ext x
  constructor
  · rintro ⟨u, hu, a, ha, b, hb, rfl⟩
    exact Set.mem_iUnion₂.mpr
      ⟨a, ha, Set.mem_iUnion₂.mpr ⟨b, hb, tmul_mem_ternaryMulSet hu rfl rfl⟩⟩
  · intro hx
    obtain ⟨a, ha, b, hb, u, hu, rfl⟩ := by simpa using hx
    exact tmul_mem_ternaryMulSet hu ha hb

/-- If `U` is open in `S`, then `ABU` is open for arbitrary subsets `A, B ⊆ S`. -/
theorem isOpen_ternaryMulSet_of_isOpen_right (A B : Set S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet A B U) := by
  rw [ternaryMulSet_eq_biUnion_left_pair]
  exact isOpen_biUnion fun a _ ↦ isOpen_biUnion fun b _ ↦ isOpen_tmul_left_pair a b hU

/-- If `U` is open in `S`, then `AUB` is open for arbitrary subsets `A, B ⊆ S`. -/
theorem isOpen_ternaryMulSet_of_isOpen_mid (A B : Set S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet A U B) := by
  rw [ternaryMulSet_eq_biUnion_mid_pair]
  exact isOpen_biUnion fun a _ ↦ isOpen_biUnion fun b _ ↦ isOpen_tmul_mid_pair a b hU

/-- If `U` is open in `S`, then `UAB` is open for arbitrary subsets `A, B ⊆ S`. -/
theorem isOpen_ternaryMulSet_of_isOpen_left (A B : Set S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet U A B) := by
  rw [ternaryMulSet_eq_biUnion_right_pair]
  exact isOpen_biUnion fun a _ ↦ isOpen_biUnion fun b _ ↦ isOpen_tmul_right_pair a b hU

/-- For any subset `A` and open subset `U` of `S`, `AAU` is open in `S`. -/
theorem isOpen_ternaryMulSet_right (A : Set S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet A A U) :=
  isOpen_ternaryMulSet_of_isOpen_right A A hU

/-- For any subset `A` and open subset `U` of `S`, `AUA` is open in `S`. -/
theorem isOpen_ternaryMulSet_mid (A : Set S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet A U A) :=
  isOpen_ternaryMulSet_of_isOpen_mid A A hU

/-- For any subset `A` and open subset `U` of `S`, `UAA` is open in `S`. -/
theorem isOpen_ternaryMulSet_left (A : Set S) {U : Set S} (hU : IsOpen U) :
    IsOpen (ternaryMulSet U A A) :=
  isOpen_ternaryMulSet_of_isOpen_left A A hU

end OpenTripleProducts

/-! ### 4. Open ternary subgroups are closed -/

section OpenSubgroupsClosed

variable {S : Type*} [TopologicalSpace S] [TopologicalTernaryGroup S]

/-- Every left coset `sHH` of an open subset `H` of `S` is open in `S`. -/
theorem isOpen_leftCoset (s : S) {H : Set S} (hHo : IsOpen H) :
    IsOpen (leftCoset s H) :=
  isOpen_ternaryMulSet_of_isOpen_right {s} H hHo

/-- For a ternary subgroup `H` of `S`, the complement `Hᶜ` is the union of all left cosets `aHH`
with `a ∈ Hᶜ`. -/
theorem compl_eq_biUnion_leftCoset {H : Set S} (hH : IsTernarySubgroup H) :
    Hᶜ = ⋃ a ∈ Hᶜ, leftCoset a H := by
  ext x
  constructor
  · intro hx
    exact Set.mem_biUnion hx (mem_leftCoset_self hH x)
  · intro hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (disjoint_leftCoset_of_not_mem hH ha) hxa

/-- Every open ternary subgroup `H` of a topological ternary group `S` is closed in `S`. -/
theorem IsTernarySubgroup.isClosed_of_isOpen {H : Set S} (hH : IsTernarySubgroup H)
    (hHo : IsOpen H) : IsClosed H := by
  rw [← isOpen_compl_iff, compl_eq_biUnion_leftCoset hH]
  exact isOpen_biUnion fun a _ ↦ isOpen_leftCoset a hHo

end OpenSubgroupsClosed

/-! ### 5. Quotient topological ternary group `S / H` -/

section QuotientTopologicalTernaryGroup

variable {S : Type*} [TopologicalSpace S] [TopologicalTernaryGroup S]

/-- For a ternary subgroup `H`, the `cosetSetoid H`-saturation of `U ⊆ S` is `UHH`. -/
theorem preimage_image_quotientMk_cosetSetoid {H : Set S} (hH : IsTernarySubgroup H)
    (U : Set S) :
    Quotient.mk (cosetSetoid H) ⁻¹' (Quotient.mk (cosetSetoid H) '' U) =
      ternaryMulSet U H H := by
  ext x
  constructor
  · rintro ⟨u, huU, hux⟩
    have hrel : cosetRel H u x := Quotient.eq.mp hux
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := (cosetRel_iff_exists_tmul hH u x).mp hrel
    exact tmul_mem_ternaryMulSet huU hh₁ hh₂
  · intro hx
    obtain ⟨u, huU, h₁, hh₁, h₂, hh₂, rfl⟩ := mem_ternaryMulSet.mp hx
    refine ⟨u, huU, Quotient.eq.mpr ?_⟩
    exact (cosetRel_iff_exists_tmul hH u _).mpr ⟨h₁, hh₁, h₂, hh₂, rfl⟩

/-- Step I(a): The canonical projection `S → Quotient (cosetSetoid H)` is an open map. -/
theorem isOpenMap_quotientMk_cosetSetoid {H : Set S} (hH : IsTernarySubgroup H) :
    IsOpenMap (Quotient.mk (cosetSetoid H)) := by
  intro U hUo
  have hq : Topology.IsQuotientMap (Quotient.mk (cosetSetoid H)) := isQuotientMap_quotient_mk'
  rw [← hq.isOpen_preimage, preimage_image_quotientMk_cosetSetoid hH U]
  exact isOpen_ternaryMulSet_left H hUo

/-- Step I(b): The three-fold product projection `π_H × π_H × π_H` is a quotient map. -/
theorem isQuotientMap_prod3_cosetSetoid {H : Set S} (hH : IsTernarySubgroup H) :
    Topology.IsQuotientMap
      (Prod.map (Quotient.mk (cosetSetoid H))
        (Prod.map (Quotient.mk (cosetSetoid H)) (Quotient.mk (cosetSetoid H)))) := by
  have ho : IsOpenMap (Quotient.mk (cosetSetoid H)) := isOpenMap_quotientMk_cosetSetoid hH
  exact (ho.prodMap (ho.prodMap ho)).isQuotientMap
    (continuous_quotient_mk'.prodMap (continuous_quotient_mk'.prodMap continuous_quotient_mk'))
    (Quotient.mk_surjective.prodMap (Quotient.mk_surjective.prodMap Quotient.mk_surjective))

/-- Step I(c): The induced ternary multiplication on `Quotient (cosetSetoid H)` is
continuous. -/
theorem continuous_quotient_tmul_cosetSetoid {H : Set S} (hN : IsNormalTernarySubgroup H) :
    @Continuous _ _ _ inferInstance
      (@tmulUncurry (Quotient (cosetSetoid H)) (quotientTernaryGroup hN).toTernarySemigroup) :=
  continuous_quotient_tmul_of_isQuotientMap
    (isTernaryCongruence_cosetSetoid hN)
    (isQuotientMap_prod3_cosetSetoid hN.toIsTernarySubgroup)

/-- Step II: The ternary inversion map on `Quotient (cosetSetoid H)` is continuous. -/
theorem continuous_quotient_tinv_cosetSetoid {H : Set S} (hN : IsNormalTernarySubgroup H) :
    Continuous (@tinv (Quotient (cosetSetoid H)) (quotientTernaryGroup hN)) := by
  let _ := quotientTernaryGroup hN
  have hq : Topology.IsQuotientMap (Quotient.mk (cosetSetoid H)) := isQuotientMap_quotient_mk'
  rw [hq.continuous_iff]
  have hcomp : tinv ∘ Quotient.mk (cosetSetoid H) =
      Quotient.mk (cosetSetoid H) ∘ tinv := by
    funext a
    exact quotient_tinv_mk hN a
  rw [hcomp]
  exact continuous_quotient_mk'.comp TopologicalTernaryGroup.continuous_tinv

/-- Step III(a): If `H` is a closed ternary subgroup of `S`, then `cosetSetoid H` is a closed
equivalence relation on `S × S`. -/
theorem isClosedRel_cosetSetoid {H : Set S} (hH : IsTernarySubgroup H) (hHc : IsClosed H) :
    IsClosedRel (cosetSetoid H) := by
  obtain ⟨h₀, hh₀⟩ := hH.nonempty
  let φ : S × S → S := fun p ↦ tmul (tinv p.1) p.2 h₀
  have hφ : Continuous φ :=
    TopologicalTernaryGroup.continuous_tmul.comp
      ((TopologicalTernaryGroup.continuous_tinv.comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const))
  have heq : {p : S × S | (cosetSetoid H).r p.1 p.2} = φ ⁻¹' H := by
    ext ⟨a, b⟩
    change cosetRel H a b ↔ tmul (tinv a) b h₀ ∈ H
    rw [cosetRel_iff_tinv_mul_mem hH]
    constructor
    · intro hall
      exact hall h₀ hh₀
    · intro hmem h hh
      have heq_mul : tmul (tinv a) b h = tmul (tmul (tinv a) b h₀) (tinv h₀) h := by
        calc
          tmul (tinv a) b h = tmul (tinv a) b (tmul h₀ (tinv h₀) h) := by rw [tmul_tinv_left]
          _ = tmul (tmul (tinv a) b h₀) (tinv h₀) h :=
              (tmul_assoc_left_right (tinv a) b h₀ (tinv h₀) h).symm
      rw [heq_mul]
      exact hH.tmul_mem hmem (hH.tinv_mem hh₀) hh
  change IsClosed {p : S × S | (cosetSetoid H).r p.1 p.2}
  rw [heq]
  exact hHc.preimage hφ

/-- Step III(b): If `H` is a closed ternary subgroup of `S`, then `Quotient (cosetSetoid H)` is
Hausdorff. -/
theorem t2Space_quotient_cosetSetoid {H : Set S} (hH : IsTernarySubgroup H) (hHc : IsClosed H) :
    T2Space (Quotient (cosetSetoid H)) := by
  have ho : IsOpenMap (Quotient.mk (cosetSetoid H)) := isOpenMap_quotientMk_cosetSetoid hH
  have hq2 : Topology.IsQuotientMap
      (Prod.map (Quotient.mk (cosetSetoid H)) (Quotient.mk (cosetSetoid H))) :=
    (ho.prodMap ho).isQuotientMap
      (continuous_quotient_mk'.prodMap continuous_quotient_mk')
      (Quotient.mk_surjective.prodMap Quotient.mk_surjective)
  rw [t2_iff_isClosed_diagonal, ← hq2.isClosed_preimage, preimage_diagonal_quotientMk]
  exact isClosedRel_cosetSetoid hH hHc

/-- Main quotient theorem: if `H` is a closed normal ternary subgroup of a topological ternary
group `S`, then `S / H` (`Quotient (cosetSetoid H)`) with the quotient topology is a topological
ternary group. -/
@[instance_reducible]
def quotientTopologicalTernaryGroup {H : Set S} (hN : IsNormalTernarySubgroup H)
    (hHc : IsClosed H) :
    TopologicalTernaryGroup (Quotient (cosetSetoid H)) where
  toTernaryGroup := quotientTernaryGroup hN
  t2Space := t2Space_quotient_cosetSetoid hN.toIsTernarySubgroup hHc
  continuous_tmul := continuous_quotient_tmul_cosetSetoid hN
  continuous_tinv := continuous_quotient_tinv_cosetSetoid hN

end QuotientTopologicalTernaryGroup

/-! ### 6. Concrete non-trivial intended-domain witnesses -/

section Witnesses

/-- The real numbers `ℝ` under ternary addition `tmul a b c := a + b + c` form a ternary
group. -/
@[instance_reducible]
def realAddTernaryGroup : TernaryGroup ℝ where
  tmul a b c := a + b + c
  nonempty := ⟨0⟩
  tmul_assoc_left _ _ _ _ _ := by ring
  tmul_assoc_right _ _ _ _ _ := by ring
  exists_tmul_right a b c := ⟨c - a - b, by ring⟩
  exists_tmul_mid a b c := ⟨c - a - b, by ring⟩
  exists_tmul_left a b c := ⟨c - a - b, by ring⟩

@[simp]
theorem realAddTernaryGroup_tinv (a : ℝ) :
    @tinv ℝ realAddTernaryGroup a = -a := by
  let _ := realAddTernaryGroup
  refine tinv_eq_of_isTernaryInverse fun x ↦ ?_
  change a + (-a) + x = x ∧ (-a) + a + x = x ∧ x + a + (-a) = x ∧ x + (-a) + a = x
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- `(ℝ, a + b + c)` with the Euclidean topology is a topological ternary group. -/
@[instance_reducible]
def realAddTopologicalTernaryGroup : TopologicalTernaryGroup ℝ where
  toTernaryGroup := realAddTernaryGroup
  t2Space := inferInstance
  continuous_tmul :=
    (continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)
  continuous_tinv := by
    have hfun : @tinv ℝ realAddTernaryGroup = Neg.neg := funext realAddTernaryGroup_tinv
    rw [hfun]
    exact continuous_neg

/-- The embedded integers `ℤ ⊆ ℝ`. -/
def intSet : Set ℝ := Set.range ((↑) : ℤ → ℝ)

/-- `ℤ` is closed in `ℝ`. -/
theorem isClosed_intSet : IsClosed intSet :=
  Int.isClosedEmbedding_coe_real.isClosed_range

/-- `ℤ` is a ternary subgroup of `(ℝ, a + b + c)`. -/
theorem intSet_isTernarySubgroup :
    @IsTernarySubgroup ℝ realAddTernaryGroup.toTernarySemigroup intSet := by
  let _ := realAddTernaryGroup
  refine (isTernarySubgroup_iff_tinv_closed).mpr
    ⟨⟨(0 : ℝ), (0 : ℤ), Int.cast_zero⟩, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _ ⟨k, rfl⟩
    refine ⟨m + n + k, ?_⟩
    push_cast
    rfl
  · rintro _ ⟨m, rfl⟩
    rw [realAddTernaryGroup_tinv]
    exact ⟨-m, by push_cast; rfl⟩

/-- `ℤ` is a normal ternary subgroup of `(ℝ, a + b + c)`. -/
theorem intSet_isNormalTernarySubgroup :
    @IsNormalTernarySubgroup ℝ realAddTernaryGroup intSet := by
  let _ := realAddTernaryGroup
  refine ⟨intSet_isTernarySubgroup, fun g _ ⟨m, hm⟩ ↦ ?_⟩
  rw [realAddTernaryGroup_tinv, ← hm]
  refine ⟨m, ?_⟩
  change ((m : ℤ) : ℝ) = g + (m : ℝ) + (-g)
  ring

/-- The quotient `(ℝ, a + b + c) / ℤ` is a topological ternary group. -/
@[instance_reducible]
def realAddQuotientIntTopologicalTernaryGroup :
    @TopologicalTernaryGroup
      (Quotient (@cosetSetoid ℝ realAddTernaryGroup intSet)) inferInstance :=
  @quotientTopologicalTernaryGroup ℝ _ realAddTopologicalTernaryGroup intSet
    intSet_isNormalTernarySubgroup isClosed_intSet

/-- The quotient topological ternary group `(ℝ, a + b + c) / ℤ` is nontrivial, witnessed by
the distinct cosets of `0` and `1 / 2`. -/
theorem nontrivial_realAddQuotientInt :
    Nontrivial (Quotient (@cosetSetoid ℝ realAddTernaryGroup intSet)) := by
  let _ := realAddTernaryGroup
  refine ⟨⟨Quotient.mk (cosetSetoid intSet) 0,
    Quotient.mk (cosetSetoid intSet) (1 / 2 : ℝ), fun h ↦ ?_⟩⟩
  have hrel : cosetRel intSet (0 : ℝ) (1 / 2 : ℝ) := Quotient.exact h
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, heq⟩ :=
    (cosetRel_iff_exists_tmul intSet_isTernarySubgroup (0 : ℝ) (1 / 2 : ℝ)).mp hrel
  have heq' : (1 / 2 : ℝ) = (m : ℝ) + (n : ℝ) := by
    change (1 / 2 : ℝ) = (0 : ℝ) + (m : ℝ) + (n : ℝ) at heq
    linarith
  have hcast : ((1 : ℤ) : ℝ) = ((2 * (m + n) : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : (1 : ℤ) = 2 * (m + n) := Int.cast_injective hcast
  omega

/-- The real numbers `ℝ` under the affine heap operation `tmul a b c := a - b + c` also form a
ternary group, with every element equal to its own ternary inverse. -/
@[instance_reducible]
def realSubAddTernaryGroup : TernaryGroup ℝ where
  tmul a b c := a - b + c
  nonempty := ⟨0⟩
  tmul_assoc_left _ _ _ _ _ := by ring
  tmul_assoc_right _ _ _ _ _ := by ring
  exists_tmul_right a b c := ⟨c - a + b, by ring⟩
  exists_tmul_mid a b c := ⟨a + b - c, by ring⟩
  exists_tmul_left a b c := ⟨c + a - b, by ring⟩

@[simp]
theorem realSubAddTernaryGroup_tinv (a : ℝ) :
    @tinv ℝ realSubAddTernaryGroup a = a := by
  let _ := realSubAddTernaryGroup
  refine tinv_eq_of_isTernaryInverse fun x ↦ ?_
  change a - a + x = x ∧ a - a + x = x ∧ x - a + a = x ∧ x - a + a = x
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- `(ℝ, a - b + c)` with the Euclidean topology is a topological ternary group. -/
@[instance_reducible]
def realSubAddTopologicalTernaryGroup : TopologicalTernaryGroup ℝ where
  toTernaryGroup := realSubAddTernaryGroup
  t2Space := inferInstance
  continuous_tmul :=
    (continuous_fst.sub (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)
  continuous_tinv := by
    have hfun : @tinv ℝ realSubAddTernaryGroup = id := funext realSubAddTernaryGroup_tinv
    rw [hfun]
    exact continuous_id

/-- `ℤ` is a ternary subgroup of `(ℝ, a - b + c)`, though not normal since
`tmul (1/4) 0 (tinv (1/4)) = 1/2 ∉ ℤ`. -/
theorem isTernarySubgroup_intSet_subAdd :
    @IsTernarySubgroup ℝ realSubAddTernaryGroup.toTernarySemigroup intSet := by
  let _ := realSubAddTernaryGroup
  refine (isTernarySubgroup_iff_tinv_closed).mpr
    ⟨⟨(0 : ℝ), (0 : ℤ), Int.cast_zero⟩, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _ ⟨k, rfl⟩
    refine ⟨m - n + k, ?_⟩
    push_cast
    rfl
  · rintro _ ⟨m, rfl⟩
    rw [realSubAddTernaryGroup_tinv]
    exact ⟨m, rfl⟩

/-- `ℤ` is not a normal ternary subgroup of `(ℝ, a - b + c)`. -/
theorem not_isNormalTernarySubgroup_intSet_subAdd :
    ¬ @IsNormalTernarySubgroup ℝ realSubAddTernaryGroup intSet := by
  let _ := realSubAddTernaryGroup
  intro hN
  have hmem : tmul (1 / 4 : ℝ) 0 (tinv (1 / 4 : ℝ)) ∈ intSet :=
    hN.conj_mem (1 / 4 : ℝ) ⟨0, by norm_num⟩
  rw [realSubAddTernaryGroup_tinv] at hmem
  rcases hmem with ⟨k, hk⟩
  have hhalf : (k : ℝ) = 1 / 2 := by
    change (k : ℝ) = (1 / 4 : ℝ) - 0 + (1 / 4 : ℝ) at hk
    linarith
  have hcast : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : 2 * k = 1 := Int.cast_injective hcast
  omega

/-- The discrete integers `(ℤ, a - b + c)` form a topological ternary group. -/
@[instance_reducible]
def intSubAddTopologicalTernaryGroup : TopologicalTernaryGroup ℤ where
  toTernaryGroup := intSubAddTernaryGroup
  t2Space := inferInstance
  continuous_tmul := continuous_of_discreteTopology
  continuous_tinv := continuous_of_discreteTopology

/-- The even integers `2ℤ` are open (and hence closed) in discrete `(ℤ, a - b + c)`, forming a
nontrivial quotient topological ternary group `ℤ / 2ℤ`. -/
theorem evenInt_isClosed_via_clopen :
    IsClosed {k : ℤ | ∃ m : ℤ, k = 2 * m} := by
  let _ := intSubAddTopologicalTernaryGroup
  exact evenInt_isNormalTernarySubgroup.toIsTernarySubgroup.isClosed_of_isOpen
    (isOpen_discrete _)

/-- Quotient topological ternary group `(ℤ, a - b + c) / 2ℤ`. -/
@[instance_reducible]
def intQuotientEvenTopologicalTernaryGroup :
    @TopologicalTernaryGroup
      (Quotient (@cosetSetoid ℤ intSubAddTernaryGroup {k : ℤ | ∃ m : ℤ, k = 2 * m}))
      inferInstance :=
  @quotientTopologicalTernaryGroup ℤ _ intSubAddTopologicalTernaryGroup
    {k : ℤ | ∃ m : ℤ, k = 2 * m} evenInt_isNormalTernarySubgroup evenInt_isClosed_via_clopen

/-- The quotient `(ℤ, a - b + c) / 2ℤ` is nontrivial, witnessed by `⟦0⟧ ≠ ⟦1⟧`. -/
theorem nontrivial_intQuotientEven :
    Nontrivial
      (Quotient (@cosetSetoid ℤ intSubAddTernaryGroup {k : ℤ | ∃ m : ℤ, k = 2 * m})) := by
  let _ := intSubAddTernaryGroup
  let H : Set ℤ := {k : ℤ | ∃ m : ℤ, k = 2 * m}
  refine ⟨⟨Quotient.mk (cosetSetoid H) 0, Quotient.mk (cosetSetoid H) 1, fun h ↦ ?_⟩⟩
  have hrel : cosetRel H (0 : ℤ) 1 := Quotient.exact h
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, heq⟩ :=
    (@cosetRel_iff_exists_tmul ℤ intSubAddTernaryGroup H
      (@IsNormalTernarySubgroup.toIsTernarySubgroup ℤ intSubAddTernaryGroup H
        evenInt_isNormalTernarySubgroup) 0 1).mp hrel
  change (1 : ℤ) = 0 - 2 * m + 2 * n at heq
  omega

end Witnesses

end Papers.arxiv_2408_09747
