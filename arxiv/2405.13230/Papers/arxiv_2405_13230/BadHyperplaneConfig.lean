module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.BadHyperplaneExample

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases

/-!
# Orbit Structure and Solid Counting of `\label{prop-badex}`–`\label{l3}`

Orbit-counting statements of Remark `\label{prop-badex}` and Lemmas `\label{l2}`, `\label{l3}`
(`main.tex` lines 634–665) of Crnković, De Boeck,
Pavese, and Švob, *$q$-Analogs of divisible design graphs and Deza graphs* (`arXiv:2405.13230`),
formalized under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`).

## Main declarations

- Remark `\label{prop-badex}`: `natCard_projEquiv_orbit_badexLines`,
  `badex_double_counting_eq`, `natCard_badex_flag_orbit`, `natCard_badex_solid_orbit`.
- Lemmas `\label{l2}`–`\label{l3}`: `hyperplaneSpecialPts_inter_eq_one`,
  `hyperplaneSpecialPts_exists_cover`, `hyperplaneSpecialPts_inter_ncard_mem`,
  `ncard_hyperplaneSpecialPts_le_solid_eq`.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph
open scoped Matrix

section SubmoduleMapHelpers

private lemma map_submodule_injective {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (e : V ≃ₗ[K] V) : Function.Injective (Submodule.map e.toLinearMap) :=
  fun _ _ h ↦ by
    ext x; simpa using Submodule.ext_iff.mp (congrArg (Submodule.map e.symm.toLinearMap) h) x

private lemma map_le_map_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (U V' : Submodule K V) :
    U.map e.toLinearMap ≤ V'.map e.toLinearMap ↔ U ≤ V' :=
  ⟨fun h x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (h (Submodule.mem_map_of_mem hx))
    exact e.injective hyx ▸ hy, Submodule.map_mono⟩

private lemma map_symm_map {K V₁ V₂ : Type*} [DivisionRing K] [AddCommGroup V₁]
    [AddCommGroup V₂] [Module K V₁] [Module K V₂] (e : V₁ ≃ₗ[K] V₂) (U : Submodule K V₂) :
    (U.map e.symm.toLinearMap).map e.toLinearMap = U := by ext x; simp

private lemma map_map_symm {K V₁ V₂ : Type*} [DivisionRing K] [AddCommGroup V₁]
    [AddCommGroup V₂] [Module K V₁] [Module K V₂] (e : V₁ ≃ₗ[K] V₂) (U : Submodule K V₁) :
    (U.map e.toLinearMap).map e.symm.toLinearMap = U := by ext x; simp

private lemma ncard_sdiff_singleton {α : Type*} [Finite α] {S : Set α} {x : α} (hx : x ∈ S) :
    (S \ {x}).ncard = S.ncard - 1 := by
  have hsum := Set.ncard_sdiff_add_ncard_of_subset
    (Set.singleton_subset_iff.mpr hx : ({x} : Set α) ⊆ S) (Set.toFinite S)
  rw [Set.ncard_singleton] at hsum; omega

private lemma smul_eq_zero_of_notMem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : V} {U : Submodule (ZMod 2) V} (hv : v ∉ U) {c : ZMod 2} (hc : c • v ∈ U) : c = 0 := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · rfl
  · exact absurd (by simpa using hc) hv

private lemma linearIndependent_five_of_notMem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : Fin 5 → V} (hv0 : v 0 ≠ 0) (hv1 : v 1 ∉ (ZMod 2) ∙ v 0)
    (hv2 : v 2 ∉ (ZMod 2) ∙ v 0 ⊔ (ZMod 2) ∙ v 1)
    (hv3 : v 3 ∉ (ZMod 2) ∙ v 0 ⊔ (ZMod 2) ∙ v 1 ⊔ (ZMod 2) ∙ v 2)
    (hv4 : v 4 ∉ (ZMod 2) ∙ v 0 ⊔ (ZMod 2) ∙ v 1 ⊔ (ZMod 2) ∙ v 2 ⊔ (ZMod 2) ∙ v 3) :
    LinearIndependent (ZMod 2) v :=
  Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    rw [Fin.sum_univ_five] at hg
    have hm (i : Fin 5) : g i • v i ∈ (ZMod 2) ∙ v i :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hneg {a b : V} {U : Submodule (ZMod 2) V} (hab : a + b = 0) (ha : a ∈ U) : b ∈ U :=
      eq_neg_of_add_eq_zero_right hab ▸ Submodule.neg_mem _ ha
    have hadd {A B : Submodule (ZMod 2) V} {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
        a + b ∈ A ⊔ B :=
      Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
    have hg4 : g 4 = 0 := smul_eq_zero_of_notMem hv4
      (hneg hg (hadd (hadd (hadd (hm 0) (hm 1)) (hm 2)) (hm 3)))
    have hg3 : g 3 = 0 := smul_eq_zero_of_notMem hv3
      (hneg (by simpa [hg4] using hg) (hadd (hadd (hm 0) (hm 1)) (hm 2)))
    have hg2 : g 2 = 0 := smul_eq_zero_of_notMem hv2
      (hneg (by simpa [hg4, hg3] using hg) (hadd (hm 0) (hm 1)))
    have hg1 : g 1 = 0 := smul_eq_zero_of_notMem hv1
      (hneg (by simpa [hg4, hg3, hg2] using hg) (hm 0))
    have hg0 : g 0 = 0 :=
      (smul_eq_zero.mp (by simpa [hg4, hg3, hg2, hg1] using hg)).resolve_right hv0
    intro i; fin_cases i <;> assumption

end SubmoduleMapHelpers

section RemarkPropBadex

private lemma image_rowEquiv_mul (u v : GL (Fin 5) (ZMod 2))
    (L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) :
    (Submodule.map (rowEquiv v).toLinearMap) ''
      ((Submodule.map (rowEquiv u).toLinearMap) '' L) =
    (Submodule.map (rowEquiv (u * v)).toLinearMap) '' L := by
  ext U; simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor <;> rintro ⟨W, hW, rfl⟩ <;> refine ⟨W, hW, ?_⟩ <;> ext x <;> simp

/-- The orbit of `badexLines` under $\mathrm{GL}(5, 2)$ (equivalently $\mathrm{PGL}(5, 2)$) has
cardinality `1666560`. -/
theorem natCard_projEquiv_orbit_badexLines :
    ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) | ProjEquiv badexLines L}).ncard =
      1666560 := by
  have hquot : Nat.card (GL (Fin 5) (ZMod 2) ⧸ stabilizerGL badexLines) =
      ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) | ProjEquiv badexLines L}).ncard := by
    rw [← Nat.card_coe_set_eq]
    let f : GL (Fin 5) (ZMod 2) →
        {L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) // ProjEquiv badexLines L} :=
      fun g ↦ ⟨(Submodule.map (rowEquiv g⁻¹).toLinearMap) '' badexLines,
        projEquiv_iff.mpr ⟨rowEquiv g⁻¹, rfl⟩⟩
    have hrel : ∀ a b : GL (Fin 5) (ZMod 2),
        (QuotientGroup.leftRel (stabilizerGL badexLines)) a b → f a = f b := fun a b hab ↦
      Subtype.ext (by
        have hm := mem_stabilizerGL_iff.mp (QuotientGroup.leftRel_apply.mp hab)
        dsimp only [f]; rw [show a⁻¹ = (a⁻¹ * b) * b⁻¹ by group, ← image_rowEquiv_mul, hm])
    refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f hrel) ⟨?_, ?_⟩)
    · rintro ⟨a⟩ ⟨b⟩ heq; apply QuotientGroup.eq.mpr
      have him := congrArg (fun S ↦ (Submodule.map (rowEquiv b).toLinearMap) '' S.1) heq
      dsimp only [f] at him
      rw [image_rowEquiv_mul, image_rowEquiv_mul, inv_mul_cancel] at him
      exact mem_stabilizerGL_iff.mpr (him.trans (by ext U; simp [rowEquiv_one]))
    · rintro ⟨L, hL⟩; obtain ⟨e, rfl⟩ := projEquiv_iff.mp hL
      obtain ⟨g, rfl, -⟩ := linearEquiv_iff_exists_rowEquiv e
      exact ⟨⟦g⁻¹⟧, Subtype.ext (by simp [f])⟩
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizerGL badexLines)
  have hgl : Nat.card (GL (Fin 5) (ZMod 2)) = 9999360 := by
    rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_five]; decide
  rw [hgl, hquot, natCard_stabilizerGL_badexLines] at hmul; omega

/-- Double-counting identity of Remark `\ref{prop-badex}`:
`1666560 * 3 = 1536 * 31 * 35 * 3`. -/
theorem badex_double_counting_eq : 1666560 * 3 = 1536 * 31 * 35 * 3 := by decide

private abbrev PG4Flag :=
  {f : Vertex (ZMod 2) (Fin 5 → ZMod 2) × Submodule (ZMod 2) (Fin 5 → ZMod 2) ×
    Submodule (ZMod 2) (Fin 5 → ZMod 2) // f.1.1 ≤ f.2.1 ∧ f.2.1 ≤ f.2.2 ∧
    Module.finrank (ZMod 2) f.2.1 = 2 ∧ Module.finrank (ZMod 2) f.2.2 = 4}

private def matchesFlag (P : Vertex (ZMod 2) (Fin 5 → ZMod 2))
    (r S : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) : Prop :=
  {e ∈ L | e ≤ S} = {r} ∧ ({e ∈ L | P.1 ≤ e}).ncard = 3

private lemma matchesFlag_map_iff (e : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) (r S : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) :
    matchesFlag (mapVertex e P) (r.map e.toLinearMap) (S.map e.toLinearMap)
        ((Submodule.map e.toLinearMap) '' L) ↔ matchesFlag P r S L := by
  have hinj := map_submodule_injective e
  have h1 : {u ∈ (Submodule.map e.toLinearMap) '' L | u ≤ S.map e.toLinearMap} =
      (Submodule.map e.toLinearMap) '' {u ∈ L | u ≤ S} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨by rintro ⟨⟨v, hv, rfl⟩, hvS⟩; exact ⟨v, ⟨hv, (map_le_map_iff e v S).mp hvS⟩, rfl⟩,
      by rintro ⟨v, ⟨hv, hvS⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, Submodule.map_mono hvS⟩⟩
  have h2 : {u ∈ (Submodule.map e.toLinearMap) '' L | (mapVertex e P).1 ≤ u} =
      (Submodule.map e.toLinearMap) '' {u ∈ L | P.1 ≤ u} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, coe_mapVertex]
    exact ⟨by rintro ⟨⟨v, hv, rfl⟩, hPv⟩; exact ⟨v, ⟨hv, (map_le_map_iff e P.1 v).mp hPv⟩, rfl⟩,
      by rintro ⟨v, ⟨hv, hPv⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, Submodule.map_mono hPv⟩⟩
  simp only [matchesFlag, h1, h2, Set.ncard_image_of_injective _ hinj, ← Set.image_singleton,
    Set.image_eq_image hinj]

private lemma exists_linearEquiv_flag {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)}
    {r S : Submodule (ZMod 2) (Fin 5 → ZMod 2)} (hPr : P.1 ≤ r) (hrS : r ≤ S)
    (hr : Module.finrank (ZMod 2) r = 2) (hS : Module.finrank (ZMod 2) S = 4) :
    ∃ e : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2),
      mapVertex e badexP1 = P ∧
      (Submodule.span (ZMod 2) {![(1 : ZMod 2), 0, 0, 0, 0], ![0, 1, 0, 0, 0]}).map
        e.toLinearMap = r ∧
      (Submodule.span (ZMod 2) {![(1 : ZMod 2), 0, 0, 0, 0], ![0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]}).map e.toLinearMap = S := by
  have hpick (A B : Submodule (ZMod 2) (Fin 5 → ZMod 2))
      (hlt : Module.finrank (ZMod 2) A < Module.finrank (ZMod 2) B) : ∃ w ∈ B, w ∉ A :=
    IsConcreteLE.not_le_iff_exists.mp fun h ↦ absurd (Submodule.finrank_mono h) hlt.not_ge
  obtain ⟨v0, hv0, hPspan⟩ := exists_span_singleton_eq P
  obtain ⟨v1, hv1r, hv1P⟩ := hpick P.1 r (by rw [P.2, hr]; omega)
  have hr1 : (ZMod 2) ∙ v0 ⊔ (ZMod 2) ∙ v1 = r := hPspan.symm ▸
    Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hPr hv1r hv1P (by rw [hr, P.2])
  obtain ⟨v2, hv2S, hv2r⟩ := hpick r S (by rw [hr, hS]; omega)
  have hr2_dim : Module.finrank (ZMod 2) ↥(r ⊔ (ZMod 2) ∙ v2) = 3 := by
    rw [Submodule.finrank_sup_span_singleton hv2r, hr]
  obtain ⟨v3, hv3S, hv3r2⟩ := hpick (r ⊔ (ZMod 2) ∙ v2) S (by rw [hr2_dim, hS]; omega)
  have hS_eq : (ZMod 2) ∙ v0 ⊔ (ZMod 2) ∙ v1 ⊔ (ZMod 2) ∙ v2 ⊔ (ZMod 2) ∙ v3 = S := hr1 ▸
    Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
      (sup_le hrS (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv2S)))
      hv3S hv3r2 (by rw [hr2_dim, hS])
  obtain ⟨v4, -, hv4S⟩ := hpick S ⊤ (by rw [hS, finrank_top, Module.finrank_fin_fun]; omega)
  let vs : Fin 5 → Fin 5 → ZMod 2 := ![v0, v1, v2, v3, v4]
  have hli : LinearIndependent (ZMod 2) vs := linearIndependent_five_of_notMem hv0
    (hPspan ▸ hv1P) (hr1.symm ▸ hv2r) (hr1.symm ▸ hv3r2) (hS_eq.symm ▸ hv4S)
  let e : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2) := (Pi.basisFun (ZMod 2) (Fin 5)).equiv
    (basisOfLinearIndependentOfCardEqFinrank hli (by simp)) (Equiv.refl _)
  have he (i : Fin 5) w (hw : w = Pi.single i 1) : e w = vs i := by
    rw [hw, ← Pi.basisFun_apply (ZMod 2) (Fin 5) i]; dsimp only [e]
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  have he0 : e ![1, 0, 0, 0, 0] = v0 := he 0 ![1, 0, 0, 0, 0] (by decide)
  have he1 : e ![0, 1, 0, 0, 0] = v1 := he 1 ![0, 1, 0, 0, 0] (by decide)
  have he2 : e ![0, 0, 1, 0, 0] = v2 := he 2 ![0, 0, 1, 0, 0] (by decide)
  have he3 : e ![0, 0, 0, 1, 0] = v3 := he 3 ![0, 0, 0, 1, 0] (by decide)
  refine ⟨e, Subtype.ext (by
      rw [coe_mapVertex, badexP1_def, coe_lineVertex, Submodule.map_span, Set.image_singleton]
      exact hPspan ▸ congrArg (Submodule.span (ZMod 2) ∘ ({·})) he0),
    by rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton, LinearEquiv.coe_coe,
         he0, he1, ← hr1, ← Submodule.span_union, Set.singleton_union],
    by rw [Submodule.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq,
         Set.image_singleton, LinearEquiv.coe_coe, he0, he1, he2, he3, ← hS_eq]
       simp only [Set.insert_eq, Submodule.span_union, sup_assoc]⟩

private lemma badexLines_matchesFlag_card :
    ∃ Ps : Finset (Vertex (ZMod 2) (Fin 5 → ZMod 2) ×
        Submodule (ZMod 2) (Fin 5 → ZMod 2) × Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      Ps.card = 3 ∧
      ∀ (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) (r S : Submodule (ZMod 2) (Fin 5 → ZMod 2)),
        (P.1 ≤ r ∧ r ≤ S ∧ Module.finrank (ZMod 2) r = 2 ∧
          Module.finrank (ZMod 2) S = 4 ∧ matchesFlag P r S badexLines) ↔ (P, r, S) ∈ Ps := by
  classical
  let r1 := Submodule.span (ZMod 2) {![(0 : ZMod 2), 0, 1, 0, 0], ![0, 1, 0, 1, 0]}
  let r2 := Submodule.span (ZMod 2) {![(0 : ZMod 2), 0, 0, 1, 0], ![0, 0, 1, 0, 1]}
  let r3 := Submodule.span (ZMod 2) {![(0 : ZMod 2), 0, 1, 1, 0], ![1, 1, 1, 0, 1]}
  have hr1 : r1 ∈ badexLines := by simp [mem_badexLines_iff, r1]
  have hr2 : r2 ∈ badexLines := by simp [mem_badexLines_iff, r2]
  have hr3 : r3 ∈ badexLines := by simp [mem_badexLines_iff, r3]
  have hr1S : r1 ≤ badexSolid1 := Submodule.span_le.mpr fun _ hx ↦ by
    rcases hx with rfl | rfl <;> rw [SetLike.mem_coe, mem_badexSolid1_iff] <;> decide
  have hr2S : r2 ≤ badexSolid2 := Submodule.span_le.mpr fun _ hx ↦ by
    rcases hx with rfl | rfl <;> rw [SetLike.mem_coe, mem_badexSolid2_iff] <;> decide
  have hr3S : r3 ≤ badexSolid3 := Submodule.span_le.mpr fun _ hx ↦ by
    rcases hx with rfl | rfl <;> rw [SetLike.mem_coe, mem_badexSolid3_iff] <;> decide
  have hp_mem : ∀ {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)} {a b w : Fin 5 → ZMod 2},
      P.1 = (ZMod 2) ∙ w → w ∈ Submodule.span (ZMod 2) {a, b} →
      P.1 ≤ Submodule.span (ZMod 2) {a, b} := fun hP hw ↦
    hP ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
  have hp1r : badexP3.1 ≤ r1 := hp_mem coe_badexP3 (mem_span_pair_zmod_two.mpr (by decide))
  have hp2r : badexP4.1 ≤ r2 := hp_mem coe_badexP4 (mem_span_pair_zmod_two.mpr (by decide))
  have hp3r : badexP7.1 ≤ r3 := hp_mem coe_badexP7 (mem_span_pair_zmod_two.mpr (by decide))
  have hneS {S₁ S₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2)} (v) (h1 : v ∈ S₁) (h2 : v ∉ S₂) :
      S₁ ≠ S₂ := fun h ↦ h2 (h ▸ h1)
  have h12 : badexSolid1 ≠ badexSolid2 := hneS ![0, 0, 1, 0, 0]
    (by rw [mem_badexSolid1_iff]; decide) (by rw [mem_badexSolid2_iff]; decide)
  have h13 : badexSolid1 ≠ badexSolid3 := hneS ![0, 0, 1, 0, 0]
    (by rw [mem_badexSolid1_iff]; decide) (by rw [mem_badexSolid3_iff]; decide)
  have h23 : badexSolid2 ≠ badexSolid3 := hneS ![0, 0, 0, 1, 0]
    (by rw [mem_badexSolid2_iff]; decide) (by rw [mem_badexSolid3_iff]; decide)
  have hchar : ∀ {P₀ : Vertex (ZMod 2) (Fin 5 → ZMod 2)}
      {r₀ S₀ : Submodule (ZMod 2) (Fin 5 → ZMod 2)}, P₀ ∈ badexQ → r₀ ∈ badexLines →
      S₀ ∈ ({badexSolid1, badexSolid2, badexSolid3} : Set _) → P₀.1 ≤ r₀ → r₀ ≤ S₀ →
      {e ∈ badexLines | e ≤ S₀} = {r₀} ∧ {Q ∈ badexQ | Q.1 ≤ r₀} = {P₀} :=
    fun {P₀ r₀ S₀} hP₀ hr₀ hS₀ hPr hrS ↦ by
      have hc := badexSolid_characterization.2 S₀ hS₀
      exact ⟨(Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr
          (Set.mem_ofPred_eq.mpr ⟨hr₀, hrS⟩))
          (by rw [Set.ncard_singleton, hc.2.1]) (Set.toFinite _)).symm,
        (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr
          (Set.mem_ofPred_eq.mpr ⟨hP₀, hPr⟩))
          (by rw [Set.ncard_singleton, hc.2.2.2.2.2.2.2.2 r₀ hr₀ hrS]) (Set.toFinite _)).symm⟩
  let Ps : Finset (Vertex (ZMod 2) (Fin 5 → ZMod 2) ×
      Submodule (ZMod 2) (Fin 5 → ZMod 2) × Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    {(badexP3, r1, badexSolid1), (badexP4, r2, badexSolid2), (badexP7, r3, badexSolid3)}
  refine ⟨Ps, by dsimp [Ps]; rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton], fun P r S ↦ ?_⟩
  simp only [Ps, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hmemQ : ∀ {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)},
      ({e ∈ badexLines | P.1 ≤ e}).ncard = 3 → P ∈ badexQ := fun h3 ↦ by_contra fun hn ↦ by
    have := ncard_badexLines_through_eq_one_of_notMem_badexQ hn; omega
  constructor
  · rintro ⟨hPr, _, _, hS4, hm1, hm2⟩
    have hSmem : S ∈ ({badexSolid1, badexSolid2, badexSolid3} :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) :=
      badexSolid_characterization.1 ▸ ⟨hS4, by rw [hm1, Set.ncard_singleton]⟩
    have hstep : ∀ {P₀ r₀}, P₀ ∈ badexQ → r₀ ∈ badexLines → P₀.1 ≤ r₀ → r₀ ≤ S →
        P = P₀ ∧ r = r₀ := fun {P₀ r₀} hP₀ hr₀ hPr₀ hrS₀ ↦ by
      obtain ⟨hrs, hps⟩ := hchar hP₀ hr₀ hSmem hPr₀ hrS₀
      have hr_eq : r = r₀ :=
        Set.singleton_eq_singleton_iff.mp (hm1.symm.trans hrs)
      subst hr_eq
      exact ⟨Set.mem_singleton_iff.mp
        (hps ▸ (⟨hmemQ hm2, hPr⟩ : P ∈ {Q ∈ badexQ | Q.1 ≤ r})), rfl⟩
    rcases hSmem with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hstep (by simp) hr1 hp1r hr1S; exact Or.inl ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hstep (by simp) hr2 hp2r hr2S; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := hstep (by simp) hr3 hp3r hr3S; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · have hmk : ∀ {P₀ r₀ S₀}, P₀ ∈ badexQ → r₀ ∈ badexLines →
        S₀ ∈ ({badexSolid1, badexSolid2, badexSolid3} : Set _) → P₀.1 ≤ r₀ → r₀ ≤ S₀ →
        P₀.1 ≤ r₀ ∧ r₀ ≤ S₀ ∧ Module.finrank (ZMod 2) r₀ = 2 ∧
          Module.finrank (ZMod 2) S₀ = 4 ∧ matchesFlag P₀ r₀ S₀ badexLines :=
      fun hP₀ hr₀ hS₀ hPr₀ hrS₀ ↦ ⟨hPr₀, hrS₀, isSubspaceGraph_badexLines.finrank_eq hr₀,
        (badexSolid_characterization.2 _ hS₀).1, (hchar hP₀ hr₀ hS₀ hPr₀ hrS₀).1,
        (ncard_badexLines_through_eq_three_of_mem_badexQ hP₀).1⟩
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    exacts [hmk (by simp) hr1 (Or.inl rfl) hp1r hr1S,
      hmk (by simp) hr2 (Or.inr (Or.inl rfl)) hp2r hr2S,
      hmk (by simp) hr3 (Or.inr (Or.inr rfl)) hp3r hr3S]

private lemma card_lines_in_solid {S : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hS : Module.finrank (ZMod 2) S = 4) :
    Nat.card {r : Submodule (ZMod 2) (Fin 5 → ZMod 2) //
      r ≤ S ∧ Module.finrank (ZMod 2) r = 2} = 35 := by
  have : Finite (Fin 5 → ZMod 2) := Module.finite_of_finite (ZMod 2)
  rw [Submodule.natCard_le_and_finrank_eq S 2, Nat.card_zmod, hS]; decide

private lemma card_pts_on_line {r : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hr : Module.finrank (ZMod 2) r = 2) :
    Nat.card {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) // P.1 ≤ r} = 3 := by
  have : Finite (Fin 5 → ZMod 2) := Module.finite_of_finite (ZMod 2)
  rw [← Set.ncard_ofPred, ncard_vertex_le, ZMod.card, hr]; decide

private lemma natCard_flags_fin5 : Nat.card PG4Flag = 31 * 35 * 3 := by
  classical
  have : Finite (Fin 5 → ZMod 2) := Module.finite_of_finite (ZMod 2)
  let Solid := {S : Submodule (ZMod 2) (Fin 5 → ZMod 2) // Module.finrank (ZMod 2) S = 4}
  let Line (S : Solid) := {r : Submodule (ZMod 2) (Fin 5 → ZMod 2) //
    r ≤ S.1 ∧ Module.finrank (ZMod 2) r = 2}
  let e1 : PG4Flag ≃ Σ (S : Solid) (r : Line S),
      {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) // P.1 ≤ r.1} :=
    { toFun := fun f ↦ ⟨⟨f.1.2.2, f.2.2.2.2⟩, ⟨f.1.2.1, f.2.2.1, f.2.2.2.1⟩, ⟨f.1.1, f.2.1⟩⟩
      invFun := fun g ↦ ⟨(g.2.2.1, g.2.1.1, g.1.1), g.2.2.2, g.2.1.2.1, g.2.1.2.2, g.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hR (S : Solid) : Fintype.card (Line S) = 35 := by
    rw [← Nat.card_eq_fintype_card]; exact card_lines_in_solid S.2
  have hQ (S : Solid) (r : Line S) :
      Fintype.card {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) // P.1 ≤ r.1} = 3 := by
    rw [← Nat.card_eq_fintype_card]; exact card_pts_on_line r.2.2
  have hS : Fintype.card Solid = 31 := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq, Nat.card_zmod,
      Module.finrank_fin_fun]; decide
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_sigma, hQ, Finset.sum_const, Finset.card_univ, smul_eq_mul, hR, hS]

/-- For any fixed flag $(P, r, \Sigma)$ in $\mathrm{PG}(4, 2)$ ($P \le r \le \Sigma$,
$\dim \Sigma = 4$), there are precisely `1536` line sets $\mathcal{L}$ projectively equivalent to
`badexLines` whose unique line in $\Sigma$ is $r$ and whose unique point of degree `3` on $r$
is $P$. -/
theorem natCard_badex_flag_orbit {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)}
    {r S : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hPr : P.1 ≤ r) (hrS : r ≤ S)
    (hr : Module.finrank (ZMod 2) r = 2) (hS : Module.finrank (ZMod 2) S = 4) :
    ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) |
      ProjEquiv badexLines L ∧ {e ∈ L | e ≤ S} = {r} ∧
        ({e ∈ L | P.1 ≤ e}).ncard = 3}).ncard = 1536 := by
  classical
  have : Finite (Fin 5 → ZMod 2) := Module.finite_of_finite (ZMod 2)
  have hflag_eq (f₁ f₂ : PG4Flag) :
      ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) |
          ProjEquiv badexLines L ∧ matchesFlag f₁.1.1 f₁.1.2.1 f₁.1.2.2 L}).ncard =
        ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) |
          ProjEquiv badexLines L ∧ matchesFlag f₂.1.1 f₂.1.2.1 f₂.1.2.2 L}).ncard := by
    obtain ⟨e₁, he₁P, he₁r, he₁S⟩ := exists_linearEquiv_flag f₁.2.1 f₁.2.2.1 f₁.2.2.2.1 f₁.2.2.2.2
    obtain ⟨e₂, he₂P, he₂r, he₂S⟩ := exists_linearEquiv_flag f₂.2.1 f₂.2.2.1 f₂.2.2.2.1 f₂.2.2.2.2
    let e := e₁.symm.trans e₂
    have heP : mapVertex e f₁.1.1 = f₂.1.1 :=
      Subtype.ext (by rw [coe_mapVertex, ← he₁P, coe_mapVertex, ← he₂P]; ext x; simp [e])
    have her : f₁.1.2.1.map e.toLinearMap = f₂.1.2.1 := by rw [← he₁r, ← he₂r]; ext x; simp [e]
    have heS : f₁.1.2.2.map e.toLinearMap = f₂.1.2.2 := by rw [← he₁S, ← he₂S]; ext x; simp [e]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun L ↦ ⟨(Submodule.map e.toLinearMap) '' L.1,
          L.2.1.trans (projEquiv_iff.mpr ⟨e, rfl⟩),
          by rw [← heP, ← her, ← heS, matchesFlag_map_iff]; exact L.2.2⟩
        invFun := fun L ↦ ⟨(Submodule.map e.symm.toLinearMap) '' L.1,
          L.2.1.trans (projEquiv_iff.mpr ⟨e.symm, rfl⟩),
          by rw [← matchesFlag_map_iff e, heP, her, heS, show (Submodule.map e.toLinearMap) ''
                ((Submodule.map e.symm.toLinearMap) '' L.1) = L.1 from by
              ext U; simp [Set.mem_image, map_symm_map]]; exact L.2.2⟩
        left_inv := fun L ↦ Subtype.ext (by ext U; simp [Set.mem_image, map_map_symm])
        right_inv := fun L ↦ Subtype.ext (by ext U; simp [Set.mem_image, map_symm_map]) }
  let Ls := (Set.toFinite {L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) |
    ProjEquiv badexLines L}).toFinset
  let Fs : Finset PG4Flag := Finset.univ
  have hLs_card : Ls.card = 1666560 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact natCard_projEquiv_orbit_badexLines
  have hFs_card : Fs.card = 31 * 35 * 3 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact natCard_flags_fin5
  let f₀ : PG4Flag := ⟨(P, r, S), hPr, hrS, hr, hS⟩
  set c0 := ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) |
    ProjEquiv badexLines L ∧ matchesFlag P r S L}).ncard
  have hlhs : ∑ L ∈ Ls, (Fs.filter (fun f ↦ matchesFlag f.1.1 f.1.2.1 f.1.2.2 L)).card =
      1666560 * 3 := by
    have hin : ∀ L ∈ Ls, (Fs.filter (fun f ↦ matchesFlag f.1.1 f.1.2.1 f.1.2.2 L)).card = 3 := by
      intro L hL; obtain ⟨e, rfl⟩ := projEquiv_iff.mp ((Set.Finite.mem_toFinset _).mp hL)
      obtain ⟨Ps, hPcard, hPiff⟩ := badexLines_matchesFlag_card
      let g : PG4Flag → _ := fun f ↦
        ((mapVertex e).symm f.1.1, f.1.2.1.map e.symm.toLinearMap, f.1.2.2.map e.symm.toLinearMap)
      have hmap : Set.BijOn g (Fs.filter (fun f ↦ matchesFlag f.1.1 f.1.2.1 f.1.2.2
          ((Submodule.map e.toLinearMap) '' badexLines)) : Set _) Ps := by
        refine ⟨fun f hf ↦ ?_, fun f₁ _ f₂ _ heq ↦ ?_, fun t ht ↦ ?_⟩
        · have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
          rw [← (mapVertex e).apply_symm_apply f.1.1, ← map_symm_map e f.1.2.1,
            ← map_symm_map e f.1.2.2, matchesFlag_map_iff] at hm
          exact Finset.mem_coe.mpr ((hPiff _ _ _).mp ⟨coe_mapVertex_symm e f.1.1 ▸
              Submodule.map_mono f.2.1, Submodule.map_mono f.2.2.1,
            by rw [LinearEquiv.finrank_map_eq, f.2.2.2.1],
            by rw [LinearEquiv.finrank_map_eq, f.2.2.2.2], hm⟩)
        · apply Subtype.ext
          have hP := congrArg (fun x ↦ mapVertex e x.1) heq
          have hr' := congrArg (fun x ↦ x.2.1.map e.toLinearMap) heq
          have hS' := congrArg (fun x ↦ x.2.2.map e.toLinearMap) heq
          simp only [g, (mapVertex e).apply_symm_apply, map_symm_map] at hP hr' hS'
          exact Prod.ext hP (Prod.ext hr' hS')
        · obtain ⟨h1, h2, h3, h4, hm⟩ := (hPiff t.1 t.2.1 t.2.2).mpr (Finset.mem_coe.mp ht)
          refine ⟨⟨(mapVertex e t.1, t.2.1.map e.toLinearMap, t.2.2.map e.toLinearMap),
              coe_mapVertex e t.1 ▸ Submodule.map_mono h1, Submodule.map_mono h2,
              by rw [LinearEquiv.finrank_map_eq, h3], by rw [LinearEquiv.finrank_map_eq, h4]⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (matchesFlag_map_iff e t.1 t.2.1 t.2.2 badexLines).mpr hm⟩),
            Prod.ext ((mapVertex e).symm_apply_apply _)
              (Prod.ext (map_map_symm e _) (map_map_symm e _))⟩
      rw [← hPcard, ← Set.ncard_coe_finset, hmap.ncard_eq, Set.ncard_coe_finset]
    rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, hLs_card]
  have hrhs : ∑ f ∈ Fs, (Ls.filter (fun L ↦ matchesFlag f.1.1 f.1.2.1 f.1.2.2 L)).card =
      (31 * 35 * 3) * c0 := by
    have hin : ∀ f ∈ Fs, (Ls.filter (fun L ↦ matchesFlag f.1.1 f.1.2.1 f.1.2.2 L)).card = c0 := by
      intro f _; rw [← Set.ncard_coe_finset, show ((Ls.filter (fun L ↦
          matchesFlag f.1.1 f.1.2.1 f.1.2.2 L) : Finset _) :
          Set (Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)))) =
          {L | ProjEquiv badexLines L ∧ matchesFlag f.1.1 f.1.2.1 f.1.2.2 L} from by
        ext; simp [Ls]]
      exact hflag_eq f f₀
    rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, hFs_card]
  have hdc := Finset.sum_comm (s := Ls) (t := Fs)
    (f := fun L f ↦ if matchesFlag f.1.1 f.1.2.1 f.1.2.2 L then 1 else 0)
  simp_rw [← Finset.card_filter] at hdc; rw [hlhs, hrhs] at hdc
  exact (by omega : c0 = 1536)

/-- For any fixed solid $\Sigma$ in $\mathrm{PG}(4, 2)$ ($\dim \Sigma = 4$), there are precisely
`161280 = 1536 * 35 * 3` line sets $\mathcal{L}$ projectively equivalent to `badexLines`
containing a unique line in $\Sigma$. -/
theorem natCard_badex_solid_orbit {S : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hS : Module.finrank (ZMod 2) S = 4) :
    ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) |
      ProjEquiv badexLines L ∧ ({e ∈ L | e ≤ S}).ncard = 1}).ncard = 161280 := by
  classical
  have : Finite (Fin 5 → ZMod 2) := Module.finite_of_finite (ZMod 2)
  let R := {r : Submodule (ZMod 2) (Fin 5 → ZMod 2) // r ≤ S ∧ Module.finrank (ZMod 2) r = 2}
  let Pair := Σ r : R, {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) // P.1 ≤ r.1}
  let Ss : Finset (Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) :=
    (Set.toFinite {L | ProjEquiv badexLines L ∧ ({e ∈ L | e ≤ S}).ncard = 1}).toFinset
  have hex_unique : ∀ L ∈ Ss, ∃! p : Pair, matchesFlag p.2.1 p.1.1 S L := by
    intro L hL; obtain ⟨hL_eq, hL1⟩ := (Set.Finite.mem_toFinset _).mp hL
    obtain ⟨e, rfl⟩ := projEquiv_iff.mp hL_eq
    let S₀ := S.map e.symm.toLinearMap
    have hS₀ : Module.finrank (ZMod 2) S₀ = 4 := by rw [LinearEquiv.finrank_map_eq, hS]
    have h1₀ : ({u ∈ badexLines | u ≤ S₀}).ncard = 1 := by
      have him : {u ∈ (Submodule.map e.toLinearMap) '' badexLines | u ≤ S} =
          (Submodule.map e.toLinearMap) '' {u ∈ badexLines | u ≤ S₀} := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_image]
        exact ⟨by rintro ⟨⟨v, hv, rfl⟩, hvS⟩; exact ⟨v, ⟨hv, (map_le_map_iff e v S₀).mp
            (map_symm_map e S ▸ hvS)⟩, rfl⟩,
          by rintro ⟨v, ⟨hv, hvS₀⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, map_symm_map e S ▸
            Submodule.map_mono hvS₀⟩⟩
      rw [him, Set.ncard_image_of_injective _ (map_submodule_injective e)] at hL1; exact hL1
    have hS₀_mem : S₀ ∈ ({badexSolid1, badexSolid2, badexSolid3} : Set _) :=
      badexSolid_characterization.1 ▸ ⟨hS₀, h1₀⟩
    obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp h1₀
    have hu₀_mem : u₀ ∈ badexLines ∧ u₀ ≤ S₀ :=
      Set.mem_ofPred_eq.mp (hu₀ ▸ Set.mem_singleton u₀ : u₀ ∈ {u ∈ badexLines | u ≤ S₀})
    obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp
      ((badexSolid_characterization.2 S₀ hS₀_mem).2.2.2.2.2.2.2.2 u₀ hu₀_mem.1 hu₀_mem.2)
    have hP₀_mem : P₀ ∈ badexQ ∧ P₀.1 ≤ u₀ :=
      Set.mem_ofPred_eq.mp (hP₀ ▸ Set.mem_singleton P₀ : P₀ ∈ {P ∈ badexQ | P.1 ≤ u₀})
    let rL := u₀.map e.toLinearMap; let PL := mapVertex e P₀
    have hrL_le : rL ≤ S := map_symm_map e S ▸ Submodule.map_mono hu₀_mem.2
    have hrL_dim : Module.finrank (ZMod 2) rL = 2 := by
      rw [LinearEquiv.finrank_map_eq]; exact isSubspaceGraph_badexLines.finrank_eq hu₀_mem.1
    refine ⟨⟨⟨rL, hrL_le, hrL_dim⟩, ⟨PL, coe_mapVertex e P₀ ▸ Submodule.map_mono hP₀_mem.2⟩⟩,
      by dsimp [PL, rL]; rw [← map_symm_map e S, matchesFlag_map_iff]
         exact ⟨hu₀, (ncard_badexLines_through_eq_three_of_mem_badexQ hP₀_mem.1).1⟩,
      fun q hq ↦ ?_⟩
    have hq' := (matchesFlag_map_iff e.symm q.2.1 q.1.1 S
      ((Submodule.map e.toLinearMap) '' badexLines)).mpr hq
    rw [show (Submodule.map e.symm.toLinearMap) '' ((Submodule.map e.toLinearMap) '' badexLines) =
        badexLines from by
      ext U; simp only [Set.mem_image, exists_exists_and_eq_and, map_map_symm, exists_eq_right]]
      at hq'
    dsimp only [matchesFlag] at hq'
    have hu_eq : q.1.1.map e.symm.toLinearMap = u₀ :=
      Set.singleton_eq_singleton_iff.mp (hq'.1.symm.trans hu₀)
    have hP_eq : mapVertex e.symm q.2.1 = P₀ := by
      have hm : mapVertex e.symm q.2.1 ∈ ({Q ∈ badexQ | Q.1 ≤ u₀}) :=
        ⟨by_contra fun hn ↦ by
          have := ncard_badexLines_through_eq_one_of_notMem_badexQ hn; have := hq'.2; omega,
         by rw [← hu_eq, coe_mapVertex]; exact Submodule.map_mono q.2.2⟩
      rwa [hP₀] at hm
    have hr_eq : q.1.1 = rL := by
      simpa [rL, map_symm_map] using congrArg (Submodule.map e.toLinearMap) hu_eq
    have hPL_eq : q.2.1 = PL := Subtype.ext (by
      simpa [PL, coe_mapVertex, map_symm_map] using
        congrArg (fun Q : Vertex (ZMod 2) (Fin 5 → ZMod 2) ↦ Q.1.map e.toLinearMap) hP_eq)
    cases q with | mk q1 q2 =>
      have h1 : q1 = ⟨rL, hrL_le, hrL_dim⟩ := Subtype.ext hr_eq
      subst h1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hPL_eq))
  let pick : Ss → Pair := fun L ↦ (hex_unique L.1 L.2).choose
  have hfib (p : Pair) : ((Finset.univ : Finset Ss).filter (fun L ↦ pick L = p)).card = 1536 := by
    have him : ((Finset.univ : Finset Ss).filter (fun L ↦ pick L = p) : Set Ss).ncard =
        ({L : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) |
          ProjEquiv badexLines L ∧ {e ∈ L | e ≤ S} = {p.1.1} ∧
            ({e ∈ L | p.2.1.1 ≤ e}).ncard = 3}).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      refine Nat.card_congr
        { toFun := fun L ↦ ⟨L.1.1, by
            have hm := (hex_unique L.1.1 L.1.2).choose_spec.1
            rw [show (hex_unique L.1.1 L.1.2).choose = p from (Finset.mem_filter.mp L.2).2] at hm
            exact ⟨((Set.Finite.mem_toFinset _).mp L.1.2).1, hm.1, hm.2⟩⟩
          invFun := fun L ↦
            let L' : Ss := ⟨L.1, (Set.Finite.mem_toFinset _).mpr
              ⟨L.2.1, by rw [L.2.2.1, Set.ncard_singleton]⟩⟩
            ⟨L', Finset.mem_filter.mpr ⟨Finset.mem_univ L',
              ((hex_unique L'.1 L'.2).choose_spec.2 p ⟨L.2.2.1, L.2.2.2⟩).symm⟩⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Set.ncard_coe_finset, him]; exact natCard_badex_flag_orbit p.2.2 p.1.2.1 p.1.2.2 hS
  have hpair_card : (Finset.univ : Finset Pair).card = 35 * 3 := by
    rw [Finset.card_univ, Fintype.card_sigma]
    have hR : Fintype.card R = 35 := by
      rw [← Nat.card_eq_fintype_card]; exact card_lines_in_solid hS
    have hQ (r : R) : Fintype.card {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) // P.1 ≤ r.1} = 3 := by
      rw [← Nat.card_eq_fintype_card]; exact card_pts_on_line r.2.2
    simp only [hQ, Finset.sum_const, Finset.card_univ, smul_eq_mul, hR]
  rw [← Set.Finite.coe_toFinset (Set.toFinite
      {L | ProjEquiv badexLines L ∧ ({e ∈ L | e ≤ S}).ncard = 1}), Set.ncard_coe_finset,
    ← Fintype.card_coe Ss, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := pick) (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_congr rfl fun p _ ↦ hfib p, Finset.sum_const, smul_eq_mul, hpair_card]

end RemarkPropBadex

section LemmaL2

private lemma qBinom_two_right (c : ℕ) : qBinom 2 c 1 = 2 ^ c - 1 := by
  simpa using qBinom_one_right_mul_sub_one 2 c

private lemma ncard_vertex_finrank {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {U : Submodule (ZMod 2) W} {c : ℕ}
    (hU : Module.finrank (ZMod 2) U = c) :
    ({P : Vertex (ZMod 2) W | P.1 ≤ U}).ncard = 2 ^ c - 1 := by
  rw [ncard_vertex_le, ZMod.card, hU, qBinom_two_right]

/-- Any two non-adjacent special points $T, Q \in \mathcal{S}_H$ have a unique common special
neighbor $X \in \mathcal{S}_H$ given by $\pi_T \sqcap \pi_Q = X$. -/
theorem hyperplaneSpecialPts_inter_eq_one {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {T Q : Vertex (ZMod 2) W} (hT : T ∈ hyperplaneSpecialPts hE.isRegular H)
    (hQ : Q ∈ hyperplaneSpecialPts hE.isRegular H)
    (hQT : ¬ Q.1 ≤ hE.isRegular.nhdSubspace T) :
    ∃ X ∈ hyperplaneSpecialPts hE.isRegular H,
      X ≠ T ∧ X.1 ≤ hE.isRegular.nhdSubspace T ∧ Q.1 ≤ hE.isRegular.nhdSubspace X ∧
      hE.isRegular.nhdSubspace T ⊓ hE.isRegular.nhdSubspace Q = X.1 ∧
      ∀ Y : Vertex (ZMod 2) W,
        Y.1 ≤ hE.isRegular.nhdSubspace T → Q.1 ≤ hE.isRegular.nhdSubspace Y → Y = X := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  let nhd := hE.isRegular.nhdSubspace
  have hTle : nhd T ≤ H := mem_hyperplaneSpecialPts_iff.mp hT
  have hQle : nhd Q ≤ H := mem_hyperplaneSpecialPts_iff.mp hQ
  have hTQ : T ≠ Q := fun h ↦ hQT (h ▸ hE.isRegular.le_nhdSubspace_self T)
  have hnadj : ¬ Adj E T Q := fun h ↦ hQT (hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mp h).2
  have hsup_dim : Module.finrank (ZMod 2) ↥(nhd T ⊔ nhd Q) ≤ 5 :=
    (Submodule.finrank_mono (sup_le hTle hQle)).trans_eq hH
  have hid := Submodule.finrank_sup_add_finrank_inf_eq (nhd T) (nhd Q)
  rw [hE.isRegular.finrank_nhdSubspace T, hE.isRegular.finrank_nhdSubspace Q] at hid
  dsimp only [nhd] at hsup_dim hid
  have hcn := hE.commonNeighbors_eq hTQ
  rw [hE.isRegular.ncard_commonNeighbors_of_not_adj hTQ hnadj, ZMod.card, qBinom_two_right] at hcn
  have hdim1 : Module.finrank (ZMod 2) ↥(nhd T ⊓ nhd Q) = 1 := by
    dsimp only [nhd]; by_contra hne
    have h4 : 4 ≤ 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace T ⊓
        hE.isRegular.nhdSubspace Q) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  let X : Vertex (ZMod 2) W := ⟨nhd T ⊓ nhd Q, hdim1⟩
  have hXT : X ≠ T := fun h ↦ hQT (hE.isRegular.le_nhdSubspace_comm.mp (h ▸ inf_le_right))
  have hXT_le : X.1 ≤ nhd T := inf_le_left
  have hQX_le : Q.1 ≤ nhd X := hE.isRegular.le_nhdSubspace_comm.mp inf_le_right
  have hnotQ_TX : ¬ Q.1 ≤ T.1 ⊔ X.1 := fun h ↦
    hQT (h.trans (sup_le (hE.isRegular.le_nhdSubspace_self T) hXT_le))
  have hlt_dim := Submodule.finrank_strictMono
    (lt_of_le_of_ne le_sup_left fun h ↦ hnotQ_TX (h ▸ le_sup_right) :
      T.1 ⊔ X.1 < T.1 ⊔ X.1 ⊔ Q.1)
  dsimp only at hlt_dim; rw [finrank_sup_vertex hXT.symm] at hlt_dim
  have hU_le : T.1 ⊔ X.1 ⊔ Q.1 ≤ nhd X := sup_le (sup_le
    (hE.isRegular.le_nhdSubspace_comm.mp hXT_le) (hE.isRegular.le_nhdSubspace_self X)) hQX_le
  have hU_dim := Submodule.finrank_mono hU_le
  have hX_dim : Module.finrank (ZMod 2) ↥(nhd X) = 3 := hE.isRegular.finrank_nhdSubspace X
  have hU_eq : T.1 ⊔ X.1 ⊔ Q.1 = nhd X := Submodule.eq_of_le_of_finrank_eq hU_le (by omega)
  have hXH : X ∈ hyperplaneSpecialPts hE.isRegular H := by
    rw [mem_hyperplaneSpecialPts_iff,
      ← show T.1 ⊔ X.1 ⊔ Q.1 = hE.isRegular.nhdSubspace X from hU_eq]
    exact sup_le (sup_le (hyperplaneSpecialPts_subset_le hT) (hXT_le.trans hTle))
      (hyperplaneSpecialPts_subset_le hQ)
  exact ⟨X, hXH, hXT, hXT_le, hQX_le, rfl, fun Y hYT hQY ↦
    vertex_le_iff_eq.mp (le_inf hYT (hE.isRegular.le_nhdSubspace_comm.mpr hQY))⟩

/-- Under the hypothesis of Lemma `\ref{l2}`, any $Q \in \mathcal{S}_H$ lies in $\pi_X$ for
some $X \in (\mathcal{S}_H \cap \pi_T) \setminus \{T\}$. -/
theorem hyperplaneSpecialPts_exists_cover {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    (hnot : ∀ P ∈ hyperplaneSpecialPts hE.isRegular H,
      ¬ hyperplaneSpecialPts hE.isRegular H ⊆
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P})
    {T Q : Vertex (ZMod 2) W} (hT : T ∈ hyperplaneSpecialPts hE.isRegular H)
    (hQ : Q ∈ hyperplaneSpecialPts hE.isRegular H) :
    ∃ X ∈ hyperplaneSpecialPts hE.isRegular H,
      X ≠ T ∧ X.1 ≤ hE.isRegular.nhdSubspace T ∧ Q.1 ≤ hE.isRegular.nhdSubspace X := by
  by_cases hQT : Q.1 ≤ hE.isRegular.nhdSubspace T
  · by_cases hEq : Q = T
    · obtain ⟨R, hR, hRT⟩ := Set.not_subset.mp (hnot T hT)
      obtain ⟨X, hX, hXT, hXT_le, -, -, -⟩ :=
        hyperplaneSpecialPts_inter_eq_one hW hE hH hT hR hRT
      exact ⟨X, hX, hXT, hXT_le, hEq ▸ hE.isRegular.le_nhdSubspace_comm.mp hXT_le⟩
    · exact ⟨Q, hQ, hEq, hQT, hE.isRegular.le_nhdSubspace_self Q⟩
  · obtain ⟨X, hX, hXT, hXT_le, hQX_le, -, -⟩ :=
      hyperplaneSpecialPts_inter_eq_one hW hE hH hT hQ hQT
    exact ⟨X, hX, hXT, hXT_le, hQX_le⟩

/-- **Lemma `\ref{l2}`**: if $\mathcal{S}_H \not\subseteq \pi_P$ for every
$P \in \mathcal{S}_H$, then $|\mathcal{S}_H \cap \pi_T| \in \{3, 4\}$ for every
$T \in \mathcal{S}_H$, and both `3` and `4` occur. -/
theorem hyperplaneSpecialPts_inter_ncard_mem {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    (hnot : ∀ P ∈ hyperplaneSpecialPts hE.isRegular H,
      ¬ hyperplaneSpecialPts hE.isRegular H ⊆
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    (∀ T ∈ hyperplaneSpecialPts hE.isRegular H,
      ({Q ∈ hyperplaneSpecialPts hE.isRegular H |
        Q.1 ≤ hE.isRegular.nhdSubspace T}).ncard = 3 ∨
      ({Q ∈ hyperplaneSpecialPts hE.isRegular H |
        Q.1 ≤ hE.isRegular.nhdSubspace T}).ncard = 4) ∧
    (∃ T ∈ hyperplaneSpecialPts hE.isRegular H,
      ({Q ∈ hyperplaneSpecialPts hE.isRegular H |
        Q.1 ≤ hE.isRegular.nhdSubspace T}).ncard = 3) ∧
    (∃ T ∈ hyperplaneSpecialPts hE.isRegular H,
      ({Q ∈ hyperplaneSpecialPts hE.isRegular H |
        Q.1 ≤ hE.isRegular.nhdSubspace T}).ncard = 4) := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  cases nonempty_fintype W
  let sh := hyperplaneSpecialPts hE.isRegular H
  let nhd := hE.isRegular.nhdSubspace
  let A : Vertex (ZMod 2) W → Set (Vertex (ZMod 2) W) := fun T ↦ {Q ∈ sh | Q.1 ≤ nhd T}
  have hsh7 : sh.ncard = 7 := ncard_hyperplaneSpecialPts hW hE hH
  have hge3 : ∀ T ∈ sh, 3 ≤ (A T).ncard := fun T hT ↦ by
    obtain ⟨R₀, hR₀, hR₀T⟩ := Set.not_subset.mp (hnot T hT)
    obtain ⟨X₀, hX₀, hX₀T, hX₀_le, -⟩ :=
      hyperplaneSpecialPts_inter_eq_one hW hE hH hT hR₀ hR₀T
    have hpair : ({T, X₀} : Set (Vertex (ZMod 2) W)) ⊆ A T := by
      rintro Z (rfl | rfl); exacts [⟨hT, hE.isRegular.le_nhdSubspace_self _⟩, ⟨hX₀, hX₀_le⟩]
    have h2 : 2 ≤ (A T).ncard :=
      (Set.ncard_pair hX₀T.symm).symm.trans_le (Set.ncard_le_ncard hpair (Set.toFinite _))
    have hne2 : (A T).ncard ≠ 2 := fun hc2 ↦ by
      have hdiff : (A T \ {T}).ncard = 1 := by
        rw [ncard_sdiff_singleton (⟨hT, hE.isRegular.le_nhdSubspace_self T⟩ : T ∈ A T), hc2]
      obtain ⟨R, hR_eq⟩ := Set.ncard_eq_one.mp hdiff
      refine hnot R ((hR_eq ▸ Set.mem_singleton R : R ∈ A T \ {T}).1.1) fun Q hQ ↦ ?_
      obtain ⟨X, hX, hXT, hXT_le, hQX_le⟩ := hyperplaneSpecialPts_exists_cover hW hE hH hnot hT hQ
      have hXR : X = R := Set.mem_singleton_iff.mp (hR_eq ▸ (⟨⟨hX, hXT_le⟩, hXT⟩ : X ∈ A T \ {T}))
      exact hXR ▸ hQX_le
    omega
  have hle4 : ∀ T ∈ sh, (A T).ncard ≤ 4 := fun T hT ↦ by_contra fun hgt4 ↦ by
    obtain ⟨Q, hQ, hQT⟩ := Set.not_subset.mp (hnot T hT)
    obtain ⟨Q', hQ', hQ'T, hQ'_le, _, hQ'inf, hQ'uniq⟩ :=
      hyperplaneSpecialPts_inter_eq_one hW hE hH hT hQ hQT
    let L : Set (Vertex (ZMod 2) W) := {Z | Z.1 ≤ T.1 ⊔ Q'.1}
    have hL_card : L.ncard = 3 := by
      rw [show L = {Z | Z.1 ≤ T.1 ⊔ Q'.1} from rfl,
        ncard_vertex_finrank (finrank_sup_vertex hQ'T.symm)]; decide
    have hle_un := (Set.ncard_le_ncard (fun Z hZ ↦ if hZL : Z ∈ L then Or.inr hZL else
      Or.inl ⟨hZ, hZL⟩ : A T ⊆ (A T \ L) ∪ L) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    obtain ⟨X₁, X₂, hX₁, hX₂, hX₁₂⟩ :=
      (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega : 1 < (A T \ L).ncard)
    have hlift : ∀ X ∈ A T \ L, ∃ X' ∈ sh, ¬ X'.1 ≤ nhd T ∧ X' ≠ Q ∧
        nhd T ⊓ nhd X' = X.1 := fun X ⟨⟨hXsh, hXT⟩, hXL⟩ ↦ by
      have hnQX : ¬ Q.1 ≤ nhd X := fun hQX ↦
        hXL (show X.1 ≤ T.1 ⊔ Q'.1 from hQ'uniq X hXT hQX ▸ le_sup_right)
      obtain ⟨X', hX'sh, _, hX'X_le, hQX'_le, -, -⟩ :=
        hyperplaneSpecialPts_inter_eq_one hW hE hH hXsh hQ hnQX
      have hX'T : ¬ X'.1 ≤ nhd T := fun hX'T_le ↦ by
        have hX'Q' : X' = Q' := vertex_le_iff_eq.mp
          (hQ'inf ▸ le_inf hX'T_le (hE.isRegular.le_nhdSubspace_comm.mp hQX'_le))
        have hTQ' := (nhdSubspace_inf_eq_sup_of_adj hW hE hQ'T hQ'_le).1
        exact hXL (show X.1 ≤ T.1 ⊔ Q'.1 from by
          rw [← hTQ']; exact le_inf hXT (hE.isRegular.le_nhdSubspace_comm.mp (hX'Q' ▸ hX'X_le)))
      obtain ⟨W₀, -, -, -, -, hW₀inf, hW₀uniq⟩ :=
        hyperplaneSpecialPts_inter_eq_one hW hE hH hT hX'sh hX'T
      exact ⟨X', hX'sh, hX'T, fun h ↦ hnQX (h ▸ hX'X_le), hW₀uniq X hXT hX'X_le ▸ hW₀inf⟩
    obtain ⟨X'₁, hX'₁sh, hX'₁T, hX'₁Q, hX'₁inf⟩ := hlift X₁ hX₁
    obtain ⟨X'₂, hX'₂sh, hX'₂T, hX'₂Q, hX'₂inf⟩ := hlift X₂ hX₂
    have hX'₁₂ : X'₁ ≠ X'₂ := fun h ↦ hX₁₂ (vertex_le_iff_eq.mp (by rw [← hX'₁inf, ← hX'₂inf, h]))
    have h3card : ({Q, X'₁, X'₂} : Set (Vertex (ZMod 2) W)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hX'₁Q.symm, hX'₂Q.symm]), Set.ncard_pair hX'₁₂]
    have h3set : ({Q, X'₁, X'₂} : Set (Vertex (ZMod 2) W)) ⊆ sh \ A T := by
      rintro Z (rfl | rfl | rfl)
      exacts [⟨hQ, fun h ↦ hQT h.2⟩, ⟨hX'₁sh, fun h ↦ hX'₁T h.2⟩, ⟨hX'₂sh, fun h ↦ hX'₂T h.2⟩]
    have h3le : 3 ≤ (sh \ A T).ncard := h3card ▸ Set.ncard_le_ncard h3set (Set.toFinite _)
    have hle7 : (A T).ncard + (sh \ A T).ncard ≤ 7 := by
      rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
        ← hsh7]
      exact Set.ncard_le_ncard (Set.union_subset (fun _ h ↦ h.1) Set.sdiff_subset)
        (Set.toFinite _)
    omega
  have h3or4 : ∀ T ∈ sh, (A T).ncard = 3 ∨ (A T).ncard = 4 := fun T hT ↦ by
    have := hge3 T hT; have := hle4 T hT; omega
  have hex3 : ∃ T ∈ sh, (A T).ncard = 3 := by
    by_contra hall4
    have h4 : ∀ T ∈ sh, (A T).ncard = 4 :=
      fun T hT ↦ (h3or4 T hT).resolve_left fun h ↦ hall4 ⟨T, hT, h⟩
    by_cases hnoncol : ∃ T ∈ sh, ∀ R ∈ A T \ {T}, ∀ U ∈ A T \ {T}, R ≠ U → ¬ U.1 ≤ T.1 ⊔ R.1
    · obtain ⟨T, hT, hTnon⟩ := hnoncol
      have hdiff3 : (A T \ {T}).ncard = 3 := by
        rw [ncard_sdiff_singleton (⟨hT, hE.isRegular.le_nhdSubspace_self T⟩ : T ∈ A T), h4 T hT]
      obtain ⟨X₁, X₂, hX₁, hX₂, hX₁₂⟩ :=
        (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega : 1 < (A T \ {T}).ncard)
      have hdiff2 : ∀ X ∈ A T \ {T}, (A X \ A T).ncard = 2 := fun X ⟨hX, hXT⟩ ↦ by
        have hXT' : X ≠ T := fun h ↦ hXT (Set.mem_singleton_iff.mpr h)
        have hinter : A X ∩ A T = {T, X} := by
          ext Y; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hYX, hYT⟩; by_contra hn; push Not at hn
            exact hTnon X ⟨hX, hXT⟩ Y ⟨hYT, hn.1⟩ hn.2.symm
              ((nhdSubspace_inf_eq_sup_of_adj hW hE hXT' hX.2).1 ▸ le_inf hYT.2 hYX.2)
          · rintro (rfl | rfl)
            exacts [⟨⟨hT, hE.isRegular.le_nhdSubspace_comm.mp hX.2⟩,
              ⟨hT, hE.isRegular.le_nhdSubspace_self _⟩⟩,
              ⟨⟨hX.1, hE.isRegular.le_nhdSubspace_self _⟩, hX⟩]
        have hsum := Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2 :
          Disjoint (A X \ A T) (A X ∩ A T)) (Set.toFinite _) (Set.toFinite _)
        rw [Set.sdiff_union_inter, hinter, Set.ncard_pair hXT'.symm, h4 X hX.1] at hsum; omega
      have hdisj12 : Disjoint (A X₁ \ A T) (A X₂ \ A T) :=
        Set.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ by
        obtain ⟨W₀, -, -, -, -, -, huniq⟩ :=
          hyperplaneSpecialPts_inter_eq_one hW hE hH hT hQ₁.1.1 fun h ↦ hQ₁.2 ⟨hQ₁.1.1, h⟩
        exact hX₁₂ ((huniq X₁ hX₁.1.2 hQ₁.1.2).trans (huniq X₂ hX₂.1.2 hQ₂.1.2).symm)
      have hdisjT : Disjoint (A T) ((A X₁ \ A T) ∪ (A X₂ \ A T)) :=
        Set.disjoint_left.mpr fun _ hQT hQ12 ↦ hQ12.elim (fun h ↦ h.2 hQT) (fun h ↦ h.2 hQT)
      have hle7 := Set.ncard_le_ncard (Set.union_subset (fun _ h ↦ h.1)
        (Set.union_subset (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.1)) :
        A T ∪ ((A X₁ \ A T) ∪ (A X₂ \ A T)) ⊆ sh) (Set.toFinite _)
      rw [Set.ncard_union_eq hdisjT (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _),
        h4 T hT, hdiff2 X₁ hX₁, hdiff2 X₂ hX₂, hsh7] at hle7; omega
    · push Not at hnoncol
      let fullLines : Set (Submodule (ZMod 2) W) :=
        {e ∈ hyperplaneLines E H | ∀ Z : Vertex (ZMod 2) W, Z.1 ≤ e → Z ∈ sh}
      have hex_uniq : ∀ T ∈ sh, ∃! e ∈ fullLines, T.1 ≤ e := fun T hT ↦ by
        obtain ⟨R, hR, U, hU, hRU, hUle⟩ := hnoncol T hT
        have hRT : R ≠ T := fun h ↦ hR.2 (Set.mem_singleton_iff.mpr h)
        have hUT : U ≠ T := fun h ↦ hU.2 (Set.mem_singleton_iff.mpr h)
        let e := T.1 ⊔ R.1
        have heE : e ∈ E := (nhdSubspace_inf_eq_sup_of_adj hW hE hRT hR.1.2).2
        have he2 : Module.finrank (ZMod 2) e = 2 := finrank_sup_vertex hRT.symm
        have hsub_e : ({T, R, U} : Set (Vertex (ZMod 2) W)) ⊆ {Z | Z.1 ≤ e} := fun Z hZ ↦ by
          change Z.1 ≤ e; rcases hZ with rfl | rfl | rfl; exacts [le_sup_left, le_sup_right, hUle]
        have heq_e : {Z : Vertex (ZMod 2) W | Z.1 ≤ e} = {T, R, U} :=
          (Set.eq_of_subset_of_ncard_le hsub_e (by
            rw [ncard_vertex_finrank he2,
              Set.ncard_insert_of_notMem (by simp [hRT.symm, hUT.symm]),
              Set.ncard_pair hRU]; decide) (Set.toFinite _)).symm
        have he_full : e ∈ fullLines :=
          ⟨mem_hyperplaneLines_iff.mpr ⟨heE, sup_le (hyperplaneSpecialPts_subset_le hT)
            (hyperplaneSpecialPts_subset_le hR.1.1)⟩, fun Z hZe ↦ by
            have hZm : Z ∈ ({Z : Vertex (ZMod 2) W | Z.1 ≤ e}) := hZe; rw [heq_e] at hZm
            rcases hZm with rfl | rfl | rfl <;> first | exact hT | exact hR.1.1 | exact hU.1.1⟩
        refine ⟨e, ⟨he_full, le_sup_left⟩, fun e' ⟨he'_full, hTe'⟩ ↦ by_contra fun hne ↦ ?_⟩
        have he'_EH := mem_hyperplaneLines_iff.mp he'_full.1
        have hsub_A : {Z : Vertex (ZMod 2) W | Z.1 ≤ e} ∪ {Z | Z.1 ≤ e'} ⊆ A T := fun Z hZ ↦
          hZ.elim (fun h ↦ ⟨he_full.2 Z h, h.trans
              (le_nhdSubspace_of_mem_of_le hE.isRegular heE le_sup_left)⟩)
            (fun h ↦ ⟨he'_full.2 Z h, h.trans
              (le_nhdSubspace_of_mem_of_le hE.isRegular he'_EH.1 hTe')⟩)
        have hinter_T : {Z : Vertex (ZMod 2) W | Z.1 ≤ e} ∩ {Z | Z.1 ≤ e'} = {T} := by
          ext Z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          refine ⟨fun ⟨hZe, hZe'⟩ ↦ by_contra fun hZT ↦ hne ?_, fun h ↦ h ▸ ⟨le_sup_left, hTe'⟩⟩
          exact ((Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left hZe)
            ((finrank_sup_vertex (Ne.symm hZT)).trans he2.symm)).symm.trans
            (Submodule.eq_of_le_of_finrank_eq (sup_le hTe' hZe') ((finrank_sup_vertex
              (Ne.symm hZT)).trans (hE.isSubspaceGraph.finrank_eq he'_EH.1).symm))).symm
        have hun_card := Set.ncard_union_add_ncard_inter
          {Z : Vertex (ZMod 2) W | Z.1 ≤ e} {Z | Z.1 ≤ e'}
        rw [hinter_T, Set.ncard_singleton, ncard_vertex_finrank he2,
          ncard_vertex_finrank (hE.isSubspaceGraph.finrank_eq he'_EH.1)] at hun_card
        have hle4' := Set.ncard_le_ncard hsub_A (Set.toFinite _); rw [h4 T hT] at hle4'; omega
      let Sh := (Set.toFinite sh).toFinset; let Fl := (Set.toFinite fullLines).toFinset
      have hSh7 : Sh.card = 7 := by
        rw [← Set.ncard_coe_finset, (Set.toFinite sh).coe_toFinset]; exact hsh7
      have hlhs : ∑ T ∈ Sh, (Fl.filter (fun e ↦ T.1 ≤ e)).card = 7 := by
        have hin : ∀ T ∈ Sh, (Fl.filter (fun e ↦ T.1 ≤ e)).card = 1 := fun T hT ↦ by
          obtain ⟨e, he, he_uniq⟩ := hex_uniq T ((Set.toFinite sh).mem_toFinset.mp hT)
          exact Finset.card_eq_one.mpr ⟨e, Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_filter.mpr ⟨(Set.toFinite fullLines).mem_toFinset.mpr he.1, he.2⟩,
              fun e' he' ↦ he_uniq e' ⟨(Set.toFinite fullLines).mem_toFinset.mp
                (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩⟩⟩
        rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, mul_one, hSh7]
      have hrhs : ∑ e ∈ Fl, (Sh.filter (fun T ↦ T.1 ≤ e)).card = 3 * Fl.card := by
        have hin : ∀ e ∈ Fl, (Sh.filter (fun T ↦ T.1 ≤ e)).card = 3 := fun e he ↦ by
          have he_full := (Set.toFinite fullLines).mem_toFinset.mp he
          rw [← Set.ncard_coe_finset, show ((Sh.filter (fun T ↦ T.1 ≤ e) : Finset _) :
              Set (Vertex (ZMod 2) W)) = {T | T.1 ≤ e} from by
            ext T; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, Sh,
              Set.Finite.mem_toFinset]; exact ⟨And.right, fun h ↦ ⟨he_full.2 T h, h⟩⟩,
            ncard_vertex_finrank (hE.isSubspaceGraph.finrank_eq
              (mem_hyperplaneLines_iff.mp he_full.1).1)]; decide
        rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, mul_comm]
      have hdc := Finset.sum_comm (s := Sh) (t := Fl) (f := fun T e ↦ if T.1 ≤ e then 1 else 0)
      simp_rw [← Finset.card_filter] at hdc; rw [hlhs, hrhs] at hdc; omega
  have ⟨T₀, hT₀, hT₀_3⟩ := hex3
  have hex4 : ∃ T ∈ sh, (A T).ncard = 4 := by
    have hdiff2 : (A T₀ \ {T₀}).ncard = 2 := by
      rw [ncard_sdiff_singleton (⟨hT₀, hE.isRegular.le_nhdSubspace_self T₀⟩ : T₀ ∈ A T₀), hT₀_3]
    obtain ⟨R, U, _, hRU_eq⟩ := Set.ncard_eq_two.mp hdiff2
    have hRmem : R ∈ A T₀ \ {T₀} := hRU_eq ▸ Set.mem_insert _ _
    have hUmem : U ∈ A T₀ \ {T₀} := hRU_eq ▸ Set.mem_insert_of_mem _ rfl
    have hsub_un : sh ⊆ A R ∪ A U := fun Q hQ ↦ by
      obtain ⟨X, hX, hXT₀, hXT₀_le, hQX⟩ := hyperplaneSpecialPts_exists_cover hW hE hH hnot hT₀ hQ
      have hXm : X ∈ A T₀ \ {T₀} := ⟨⟨hX, hXT₀_le⟩, hXT₀⟩
      rw [hRU_eq] at hXm; rcases hXm with rfl | rfl; exacts [Or.inl ⟨hQ, hQX⟩, Or.inr ⟨hQ, hQX⟩]
    have hT₀_inter : T₀ ∈ A R ∩ A U :=
      ⟨⟨hT₀, hE.isRegular.le_nhdSubspace_comm.mp hRmem.1.2⟩,
       ⟨hT₀, hE.isRegular.le_nhdSubspace_comm.mp hUmem.1.2⟩⟩
    have h1_inter : 1 ≤ (A R ∩ A U).ncard := (Set.ncard_singleton T₀).symm.trans_le
      (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hT₀_inter) (Set.toFinite _))
    have h7_le : 7 ≤ (A R ∪ A U).ncard := hsh7 ▸ Set.ncard_le_ncard hsub_un (Set.toFinite _)
    have hun := Set.ncard_union_add_ncard_inter (A R) (A U)
    have hR4 := hle4 R hRmem.1.1; have hU4 := hle4 U hUmem.1.1
    exact ⟨R, hRmem.1.1, by omega⟩
  exact ⟨h3or4, hex3, hex4⟩

end LemmaL2

section LemmaL3

/-- **Lemma `\ref{l3}`**: any solid $\Sigma \le H$ ($\dim \Sigma = 4$) contains as many points of
$\mathcal{S}_H$ as lines of $\mathcal{E}_H$. -/
theorem ncard_hyperplaneSpecialPts_le_solid_eq {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {S : Submodule (ZMod 2) W} (hSH : S ≤ H) (hS : Module.finrank (ZMod 2) S = 4) :
    ({P ∈ hyperplaneSpecialPts hE.isRegular H | P.1 ≤ S}).ncard =
      ({e ∈ hyperplaneLines E H | e ≤ S}).ncard := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  cases nonempty_fintype W
  let Ps : Finset (Vertex (ZMod 2) W) := Finset.univ.filter (fun P ↦ P.1 ≤ S)
  let Ls : Finset (Submodule (ZMod 2) W) := (Set.toFinite (hyperplaneLines E H)).toFinset
  have hPs_card : Ps.card = 15 := by
    rw [← Set.ncard_coe_finset, show (Ps : Set (Vertex (ZMod 2) W)) = {P | P.1 ≤ S} from by
      ext; simp [Ps], ncard_vertex_finrank hS]; decide
  have hLs_card : Ls.card = 15 := by
    rw [← Set.ncard_coe_finset, (Set.toFinite (hyperplaneLines E H)).coe_toFinset]
    exact ncard_hyperplaneLines hW hE hH
  let x := (Ps.filter (fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H)).card
  let y := (Ls.filter (fun e ↦ e ≤ S)).card
  have hx_eq : x = ({P ∈ hyperplaneSpecialPts hE.isRegular H | P.1 ≤ S}).ncard := by
    dsimp only [x]; rw [← Set.ncard_coe_finset]; congr 1; ext P
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Ps, and_comm]
  have hy_eq : y = ({e ∈ hyperplaneLines E H | e ≤ S}).ncard := by
    dsimp only [y]; rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, Ls, Set.Finite.mem_toFinset]
  have hlhs : ∑ P ∈ Ps, (Ls.filter (fun e ↦ P.1 ≤ e)).card = 3 * x + (15 - x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Ps
      (fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H)]
    have hdeg (P : Vertex (ZMod 2) W) : (Ls.filter (fun e ↦ P.1 ≤ e)).card =
        ({e ∈ hyperplaneLines E H | P.1 ≤ e}).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp [Ls]
    have hin1 : ∀ P ∈ Ps.filter (fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H),
        (Ls.filter (fun e ↦ P.1 ≤ e)).card = 3 := fun P hP ↦ by
      rw [Finset.mem_filter] at hP; rw [hdeg]
      exact (ncard_hyperplaneLines_through_eq_three_iff hW hE hH
        ((Finset.mem_filter.mp hP.1).2.trans hSH)).mpr hP.2
    have hin2 : ∀ P ∈ Ps.filter (fun P ↦ P ∉ hyperplaneSpecialPts hE.isRegular H),
        (Ls.filter (fun e ↦ P.1 ≤ e)).card = 1 := fun P hP ↦ by
      rw [Finset.mem_filter] at hP; have hPH := (Finset.mem_filter.mp hP.1).2.trans hSH
      rw [hdeg]; rcases ncard_hyperplaneLines_through_eq_one_or_three hW hE hH hPH with h | h
      · exact h
      · exact absurd ((ncard_hyperplaneLines_through_eq_three_iff hW hE hH hPH).mp h) hP.2
    have hsplit := Finset.card_filter_add_card_filter_not (s := Ps)
      (p := fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H)
    rw [hPs_card] at hsplit
    rw [Finset.sum_congr rfl hin1, Finset.sum_congr rfl hin2, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_comm, mul_one]; omega
  have hrhs : ∑ e ∈ Ls, (Ps.filter (fun P ↦ P.1 ≤ e)).card = 3 * y + (15 - y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Ls (fun e ↦ e ≤ S)]
    have hin1 : ∀ e ∈ Ls.filter (fun e ↦ e ≤ S), (Ps.filter (fun P ↦ P.1 ≤ e)).card = 3 :=
      fun e he ↦ by
        rw [Finset.mem_filter] at he
        have heEH := mem_hyperplaneLines_iff.mp ((Set.toFinite _).mem_toFinset.mp he.1)
        rw [← Set.ncard_coe_finset, show ((Ps.filter (fun P ↦ P.1 ≤ e) : Finset _) :
            Set (Vertex (ZMod 2) W)) = {P | P.1 ≤ e} from by
          ext; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq, Ps]; exact ⟨And.right, fun h ↦ ⟨h.trans he.2, h⟩⟩,
          ncard_vertex_finrank (hE.isSubspaceGraph.finrank_eq heEH.1)]; decide
    have hin2 : ∀ e ∈ Ls.filter (fun e ↦ ¬ e ≤ S),
        (Ps.filter (fun P ↦ P.1 ≤ e)).card = 1 := fun e he ↦ by
      rw [Finset.mem_filter] at he
      have heEH := mem_hyperplaneLines_iff.mp ((Set.toFinite _).mem_toFinset.mp he.1)
      have he2 := hE.isSubspaceGraph.finrank_eq heEH.1
      have hlt_dim := Submodule.finrank_strictMono
        (lt_of_le_of_ne le_sup_right fun h ↦ he.2 (h ▸ le_sup_left) : S < e ⊔ S)
      dsimp only at hlt_dim
      have hsup_le : Module.finrank (ZMod 2) ↥(e ⊔ S) ≤ 5 :=
        (Submodule.finrank_mono (sup_le heEH.2 hSH)).trans_eq hH
      have hid := Submodule.finrank_sup_add_finrank_inf_eq e S; rw [he2, hS] at hid
      rw [← Set.ncard_coe_finset, show ((Ps.filter (fun P ↦ P.1 ≤ e) : Finset _) :
          Set (Vertex (ZMod 2) W)) = {P | P.1 ≤ e ⊓ S} from by
        ext; simp [Ps, le_inf_iff, and_comm], ncard_vertex_finrank (by omega :
          Module.finrank (ZMod 2) ↥(e ⊓ S) = 1)]; decide
    have hsplit := Finset.card_filter_add_card_filter_not (s := Ls) (p := fun e ↦ e ≤ S)
    rw [hLs_card] at hsplit
    rw [Finset.sum_congr rfl hin1, Finset.sum_congr rfl hin2, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_comm, mul_one]; omega
  have hdc := Finset.sum_comm (s := Ps) (t := Ls) (f := fun P e ↦ if P.1 ≤ e then 1 else 0)
  simp_rw [← Finset.card_filter] at hdc
  have hx15 : x ≤ 15 := hPs_card ▸ Finset.card_filter_le _ _
  have hy15 : y ≤ 15 := hLs_card ▸ Finset.card_filter_le _ _
  rw [hlhs, hrhs] at hdc; rw [← hx_eq, ← hy_eq]; omega

end LemmaL3

end Papers.arxiv_2405_13230
