module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.BadHyperplaneConfig

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.FinCases

/-!
# Equivalence Characterization of `\label{l4}` (`\mathcal{E}_H \simeq \mathrm{badex}`)

Formalizes Lemma `\label{l4}` (`main.tex` lines 667–673) of
Crnković, De Boeck, Pavese, and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`arXiv:2405.13230`), under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`).

## Main declarations

- `Papers.arxiv_2405_13230.projEquiv_comapLines_badexLines`: Lemma `\label{l4}`.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section LocalHelpers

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

private lemma qBinom_two_right (c : ℕ) : qBinom 2 c 1 = 2 ^ c - 1 := by
  simpa using qBinom_one_right_mul_sub_one 2 c

private lemma ncard_vertex_finrank {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {U : Submodule (ZMod 2) W} {c : ℕ}
    (hU : Module.finrank (ZMod 2) U = c) :
    ({P : Vertex (ZMod 2) W | P.1 ≤ U}).ncard = 2 ^ c - 1 := by
  rw [ncard_vertex_le, ZMod.card, hU, qBinom_two_right]

end LocalHelpers

section LemmaL4

private abbrev spNhd {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) (H : Submodule (ZMod 2) W)
    (T : Vertex (ZMod 2) W) : Set (Vertex (ZMod 2) W) :=
  {Q ∈ hyperplaneSpecialPts hE.isRegular H | Q.1 ≤ hE.isRegular.nhdSubspace T}

private lemma eq_sup_of_mem_hyperplaneLines {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) {H e : Submodule (ZMod 2) W}
    (he : e ∈ hyperplaneLines E H) {A B : Vertex (ZMod 2) W} (hAB : A ≠ B)
    (hAe : A.1 ≤ e) (hBe : B.1 ≤ e) : e = A.1 ⊔ B.1 := by
  have he2 := hE.isSubspaceGraph.finrank_eq (mem_hyperplaneLines_iff.mp he).1
  have : FiniteDimensional (ZMod 2) e := Module.finite_of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hAe hBe)
    ((finrank_sup_vertex hAB).trans he2.symm)).symm

private lemma ncard_hyperplaneLines_through_ne {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Vertex (ZMod 2) W} (hP : P ∈ hyperplaneSpecialPts hE.isRegular H)
    {e₀ : Submodule (ZMod 2) W} (he₀ : e₀ ∈ hyperplaneLines E H) (hPe₀ : P.1 ≤ e₀) :
    ({e ∈ hyperplaneLines E H | P.1 ≤ e ∧ e ≠ e₀}).ncard = 2 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  rw [show {e ∈ hyperplaneLines E H | P.1 ≤ e ∧ e ≠ e₀} =
      {e ∈ hyperplaneLines E H | P.1 ≤ e} \ {e₀} from by ext; simp; tauto,
    ncard_sdiff_singleton (⟨he₀, hPe₀⟩ : e₀ ∈ {e ∈ hyperplaneLines E H | P.1 ≤ e}),
    (ncard_hyperplaneLines_through_eq_three_iff hW hE hH
      (hyperplaneSpecialPts_subset_le hP)).mpr hP]

private lemma finrank_sup_vertex_of_not_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {U : Submodule (ZMod 2) W} {X : Vertex (ZMod 2) W}
    (hXU : ¬ X.1 ≤ U) :
    Module.finrank (ZMod 2) ↥(U ⊔ X.1) = Module.finrank (ZMod 2) U + 1 := by
  obtain ⟨v, -, hvspan⟩ := exists_span_singleton_eq X
  rw [← hvspan, Submodule.finrank_sup_span_singleton fun hv ↦
    hXU (hvspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))]

private lemma not_le_sup_of_not_nhd {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {A B C : Vertex (ZMod 2) W} (hAB : A ≠ B)
    (hBA : B.1 ≤ hE.isRegular.nhdSubspace A)
    (hC : ¬ C.1 ≤ hE.isRegular.nhdSubspace A) : ¬ C.1 ≤ A.1 ⊔ B.1 := fun h ↦
  hC (h.trans ((nhdSubspace_inf_eq_sup_of_adj hW hE hAB.symm hBA).1 ▸ inf_le_left))

private lemma eq_nhd_of_noncol {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {A B C X : Vertex (ZMod 2) W} (hAB : A ≠ B) (hAX : A.1 ≤ hE.isRegular.nhdSubspace X)
    (hBX : B.1 ≤ hE.isRegular.nhdSubspace X) (hCX : C.1 ≤ hE.isRegular.nhdSubspace X)
    (hnot : ¬ C.1 ≤ A.1 ⊔ B.1) : A.1 ⊔ B.1 ⊔ C.1 = hE.isRegular.nhdSubspace X := by
  refine Submodule.eq_of_le_of_finrank_eq (sup_le (sup_le hAX hBX) hCX) ?_
  rw [finrank_sup_vertex_of_not_le hnot, finrank_sup_vertex hAB,
    hE.isRegular.finrank_nhdSubspace X]

private lemma sup_mem_hyperplaneLines {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} {A B : Vertex (ZMod 2) W}
    (hA : A.1 ≤ H) (hB : B.1 ≤ H) (hAB : A ≠ B) (hBA : B.1 ≤ hE.isRegular.nhdSubspace A) :
    A.1 ⊔ B.1 ∈ hyperplaneLines E H :=
  mem_hyperplaneLines_iff.mpr
    ⟨(nhdSubspace_inf_eq_sup_of_adj hW hE hAB.symm hBA).2, sup_le hA hB⟩

private lemma ncard_union4_eq {α : Type*} [Finite α] (A B C D : Set α)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C) (hABCD : Disjoint (A ∪ B ∪ C) D) :
    (A ∪ B ∪ C ∪ D).ncard = A.ncard + B.ncard + C.ncard + D.ncard := by
  rw [Set.ncard_union_eq hABCD (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hABC (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hAB (Set.toFinite _) (Set.toFinite _)]

private lemma l4_not_mem_S1 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Fin 7 → Vertex (ZMod 2) W} (hPmem : ∀ i, P i ∈ hyperplaneSpecialPts hE.isRegular H)
    (hPne : ∀ {i j : Fin 7}, i ≠ j → P i ≠ P j)
    (hA2 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 1) ↔ i = 0 ∨ i = 1 ∨ i = 2)
    (hA1 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 0) ↔
      i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5)
    (hA3 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 2) ↔
      i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6)
    (h45 : (P 3).1 ≤ hE.isRegular.nhdSubspace (P 4))
    (hpi1 : (P 0).1 ⊔ (P 1).1 ⊔ (P 4).1 = hE.isRegular.nhdSubspace (P 0))
    (hpi2 : (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 = hE.isRegular.nhdSubspace (P 1))
    (hpi3 : (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1 = hE.isRegular.nhdSubspace (P 2))
    (hS₁_dim : Module.finrank (ZMod 2) ↥((P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1) = 4) :
    ¬ (P 4).1 ≤ (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1 := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  intro h5S₁
  let nhd := hE.isRegular.nhdSubspace
  let S₁ := (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1
  have hPleH : ∀ i, (P i).1 ≤ H := fun i ↦ hyperplaneSpecialPts_subset_le (hPmem i)
  have hS₁_H : S₁ ≤ H := sup_le (sup_le (sup_le (hPleH 0) (hPleH 1)) (hPleH 2)) (hPleH 3)
  have hpi1_S₁ : nhd (P 0) ≤ S₁ := by
    dsimp only [nhd]; rw [← hpi1]
    exact sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
      (le_sup_right.trans (le_sup_left.trans le_sup_left))) h5S₁
  have hpi2_S₁ : nhd (P 1) ≤ S₁ := by dsimp only [nhd]; rw [← hpi2]; exact le_sup_left
  have hpi3_S₁ : nhd (P 2) ≤ S₁ := by
    dsimp only [nhd]; rw [← hpi3]
    exact sup_le (sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
      (le_sup_right.trans le_sup_left)) le_sup_right
  let La := {e ∈ hyperplaneLines E H | (P 0).1 ≤ e}
  let Lb := {e ∈ hyperplaneLines E H | (P 1).1 ≤ e ∧ e ≠ (P 1).1 ⊔ (P 0).1}
  let Lc := {e ∈ hyperplaneLines E H | (P 2).1 ≤ e ∧ e ≠ (P 2).1 ⊔ (P 1).1}
  let Ld : Set (Submodule (ZMod 2) W) := {(P 3).1 ⊔ (P 4).1}
  have h10 := sup_mem_hyperplaneLines hW hE (hPleH 1) (hPleH 0) (hPne (by decide))
    ((hA2 0).mpr (Or.inl rfl))
  have h21 := sup_mem_hyperplaneLines hW hE (hPleH 2) (hPleH 1) (hPne (by decide))
    ((hA3 1).mpr (Or.inl rfl))
  have h45E := sup_mem_hyperplaneLines hW hE (hPleH 3) (hPleH 4) (hPne (by decide))
    (hE.isRegular.le_nhdSubspace_comm.mp h45)
  have hLa : La.ncard = 3 :=
    (ncard_hyperplaneLines_through_eq_three_iff hW hE hH (hPleH 0)).mpr (hPmem 0)
  have hLb : Lb.ncard = 2 :=
    ncard_hyperplaneLines_through_ne hW hE hH (hPmem 1) h10 le_sup_left
  have hLc : Lc.ncard = 2 :=
    ncard_hyperplaneLines_through_ne hW hE hH (hPmem 2) h21 le_sup_left
  have hle_nhd : ∀ {e X}, e ∈ hyperplaneLines E H → X.1 ≤ e → e ≤ nhd X := fun he hX ↦
    le_nhdSubspace_of_mem_of_le hE.isRegular (mem_hyperplaneLines_iff.mp he).1 hX
  have hdisj_ab : Disjoint La Lb := Set.disjoint_left.mpr fun e ha hb ↦
    hb.2.2 (eq_sup_of_mem_hyperplaneLines hE hb.1 (hPne (by decide)) hb.2.1 ha.2)
  have hdisj_abc : Disjoint (La ∪ Lb) Lc := Set.disjoint_left.mpr fun e hab hc ↦ hab.elim
    (fun ha ↦ absurd ((hA1 2).mp (hc.2.1.trans (hle_nhd ha.1 ha.2))) (by decide))
    (fun hb ↦ hc.2.2 (eq_sup_of_mem_hyperplaneLines hE hc.1 (hPne (by decide)) hc.2.1 hb.2.1))
  have hdisj_abcd : Disjoint (La ∪ Lb ∪ Lc) Ld := Set.disjoint_right.mpr fun e hd habc ↦ by
    rcases hd with rfl; rcases habc with (ha | hb) | hc
    · exact absurd ((hA1 3).mp (le_sup_left.trans (hle_nhd ha.1 ha.2))) (by decide)
    · exact absurd ((hA2 3).mp (le_sup_left.trans (hle_nhd hb.1 hb.2.1))) (by decide)
    · exact absurd ((hA3 4).mp (le_sup_right.trans (hle_nhd hc.1 hc.2.1))) (by decide)
  have hsub_S₁ : La ∪ Lb ∪ Lc ∪ Ld ⊆ {e ∈ hyperplaneLines E H | e ≤ S₁} := by
    rintro e (((he | he) | he) | rfl)
    exacts [⟨he.1, (hle_nhd he.1 he.2).trans hpi1_S₁⟩,
      ⟨he.1, (hle_nhd he.1 he.2.1).trans hpi2_S₁⟩,
      ⟨he.1, (hle_nhd he.1 he.2.1).trans hpi3_S₁⟩, ⟨h45E, sup_le le_sup_right h5S₁⟩]
  have h8 := (Set.ncard_le_ncard hsub_S₁ (Set.toFinite _)).trans_eq'
    (ncard_union4_eq La Lb Lc Ld hdisj_ab hdisj_abc hdisj_abcd)
  rw [hLa, hLb, hLc, Set.ncard_singleton] at h8
  have hl3 := ncard_hyperplaneSpecialPts_le_solid_eq hW hE hH hS₁_H hS₁_dim
  have hle7 := Set.ncard_le_ncard (fun _ h ↦ h.1 :
    {Q ∈ hyperplaneSpecialPts hE.isRegular H | Q.1 ≤ S₁} ⊆ _) (Set.toFinite _)
  rw [ncard_hyperplaneSpecialPts hW hE hH] at hle7; omega

private lemma l4_not_mem_25 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Fin 7 → Vertex (ZMod 2) W} (hPmem : ∀ i, P i ∈ hyperplaneSpecialPts hE.isRegular H)
    (hPne : ∀ {i j : Fin 7}, i ≠ j → P i ≠ P j)
    (hA3 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 2) ↔
      i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6)
    (h45 : (P 3).1 ≤ hE.isRegular.nhdSubspace (P 4))
    (h76 : (P 6).1 ≤ hE.isRegular.nhdSubspace (P 5))
    (hle7 : (P 6).1 ≤ (P 2).1 ⊔ (P 3).1)
    (hpi3 : (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1 = hE.isRegular.nhdSubspace (P 2))
    (hS₁_dim : Module.finrank (ZMod 2) ↥((P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1) = 4)
    (hnot5_S₁ : ¬ (P 4).1 ≤ (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1) :
    ¬ (P 5).1 ≤ (P 1).1 ⊔ (P 4).1 := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  intro h6_25
  let nhd := hE.isRegular.nhdSubspace; let sh := hyperplaneSpecialPts hE.isRegular H
  let S₂ := (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1 ⊔ (P 4).1
  have hPleH : ∀ i, (P i).1 ≤ H := fun i ↦ hyperplaneSpecialPts_subset_le (hPmem i)
  have hnot5_pi3 : ¬ (P 4).1 ≤ nhd (P 2) := fun h ↦ absurd ((hA3 4).mp h) (by decide)
  have hS₂_dim : Module.finrank (ZMod 2) S₂ = 4 := by
    dsimp [S₂]; rw [finrank_sup_vertex_of_not_le (by rwa [hpi3]), hpi3,
      hE.isRegular.finrank_nhdSubspace]
  have hS₂_H : S₂ ≤ H := sup_le (sup_le (sup_le (hPleH 1) (hPleH 2)) (hPleH 3)) (hPleH 4)
  have hnot1_S₂ : ¬ (P 0).1 ≤ S₂ := fun h1 ↦ hnot5_S₁ (Submodule.eq_of_le_of_finrank_eq
    (sup_le (sup_le (sup_le h1 (le_sup_left.trans (le_sup_left.trans le_sup_left)))
      (le_sup_right.trans (le_sup_left.trans le_sup_left))) (le_sup_right.trans le_sup_left))
    (hS₁_dim.trans hS₂_dim.symm) ▸ le_sup_right)
  let ell := (P 2).1 ⊔ (P 3).1
  have hell_EH := sup_mem_hyperplaneLines hW hE (hPleH 2) (hPleH 3) (hPne (by decide))
    ((hA3 3).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hpi4 : ell ⊔ (P 4).1 = nhd (P 3) := eq_nhd_of_noncol hE (hPne (by decide))
    (hE.isRegular.le_nhdSubspace_comm.mp ((hA3 3).mpr (Or.inr (Or.inr (Or.inl rfl)))))
    (hE.isRegular.le_nhdSubspace_self _) (hE.isRegular.le_nhdSubspace_comm.mp h45)
    fun h ↦ hnot5_pi3 (h.trans (by
      dsimp only [ell, nhd]; rw [← hpi3]
      exact sup_le (le_sup_right.trans le_sup_left) le_sup_right))
  have h74 : (P 6).1 ≤ nhd (P 3) := hpi4 ▸ hle7.trans le_sup_left
  have hpi7 : ell ⊔ (P 5).1 = nhd (P 6) := eq_nhd_of_noncol hE (hPne (by decide))
    (hE.isRegular.le_nhdSubspace_comm.mp ((hA3 6).mpr (Or.inr (Or.inr (Or.inr rfl)))))
    (hE.isRegular.le_nhdSubspace_comm.mp h74) (hE.isRegular.le_nhdSubspace_comm.mp h76)
    fun h ↦ absurd ((hA3 5).mp (h.trans (by
      rw [← hpi3]; exact sup_le (le_sup_right.trans le_sup_left) le_sup_right))) (by decide)
  have hpi3_S₂ : nhd (P 2) ≤ S₂ := by dsimp only [nhd]; rw [← hpi3]; exact le_sup_left
  have hell_S₂ : ell ≤ S₂ := sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
    (le_sup_right.trans le_sup_left)
  have hpi4_S₂ : nhd (P 3) ≤ S₂ := by rw [← hpi4]; exact sup_le hell_S₂ le_sup_right
  have hpi7_S₂ : nhd (P 6) ≤ S₂ := by
    rw [← hpi7]
    exact sup_le hell_S₂ (h6_25.trans (sup_le (le_sup_left.trans
      (le_sup_left.trans le_sup_left)) le_sup_right))
  let L3 := {e ∈ hyperplaneLines E H | (P 2).1 ≤ e ∧ e ≠ ell}
  let L4 := {e ∈ hyperplaneLines E H | (P 3).1 ≤ e ∧ e ≠ ell}
  let L7 := {e ∈ hyperplaneLines E H | (P 6).1 ≤ e ∧ e ≠ ell}
  have hL3 : L3.ncard = 2 :=
    ncard_hyperplaneLines_through_ne hW hE hH (hPmem 2) hell_EH le_sup_left
  have hL4 : L4.ncard = 2 :=
    ncard_hyperplaneLines_through_ne hW hE hH (hPmem 3) hell_EH le_sup_right
  have hL7 : L7.ncard = 2 :=
    ncard_hyperplaneLines_through_ne hW hE hH (hPmem 6) hell_EH hle7
  have hell_dim : Module.finrank (ZMod 2) ell = 2 := finrank_sup_vertex (hPne (by decide))
  have huniq : ∀ {A B : Vertex (ZMod 2) W}, A ≠ B → A.1 ≤ ell → B.1 ≤ ell →
      ∀ {e : Submodule (ZMod 2) W}, e ∈ hyperplaneLines E H → A.1 ≤ e → B.1 ≤ e → e = ell :=
    fun {A B} hAB hAe hBe {e} he hAe' hBe' ↦
      (eq_sup_of_mem_hyperplaneLines hE he hAB hAe' hBe').trans
        (Submodule.eq_of_le_of_finrank_eq (sup_le hAe hBe)
          ((finrank_sup_vertex hAB).trans hell_dim.symm))
  have hd34 : Disjoint L3 L4 := Set.disjoint_left.mpr fun e h3 h4 ↦ h3.2.2
    (huniq (hPne (by decide)) le_sup_left le_sup_right h3.1 h3.2.1 h4.2.1)
  have hd34_7 : Disjoint (L3 ∪ L4) L7 := Set.disjoint_left.mpr fun e h34 h7 ↦ h34.elim
    (fun h3 ↦ h3.2.2 (huniq (hPne (by decide)) le_sup_left hle7 h3.1 h3.2.1 h7.2.1))
    (fun h4 ↦ h4.2.2 (huniq (hPne (by decide)) le_sup_right hle7 h4.1 h4.2.1 h7.2.1))
  have hd_ell : Disjoint (L3 ∪ L4 ∪ L7) ({ell} : Set _) :=
    Set.disjoint_right.mpr fun e he h347 ↦ by
      rw [Set.mem_singleton_iff] at he; subst he
      rcases h347 with (h3 | h4) | h7; exacts [h3.2.2 rfl, h4.2.2 rfl, h7.2.2 rfl]
  have hle_nhd : ∀ {e X}, e ∈ hyperplaneLines E H → X.1 ≤ e → e ≤ nhd X := fun he hX ↦
    le_nhdSubspace_of_mem_of_le hE.isRegular (mem_hyperplaneLines_iff.mp he).1 hX
  have hsub_S₂ : L3 ∪ L4 ∪ L7 ∪ {ell} ⊆ {e ∈ hyperplaneLines E H | e ≤ S₂} := by
    rintro e (((he | he) | he) | rfl)
    exacts [⟨he.1, (hle_nhd he.1 he.2.1).trans hpi3_S₂⟩,
      ⟨he.1, (hle_nhd he.1 he.2.1).trans hpi4_S₂⟩,
      ⟨he.1, (hle_nhd he.1 he.2.1).trans hpi7_S₂⟩, ⟨hell_EH, hell_S₂⟩]
  have h7 := (Set.ncard_le_ncard hsub_S₂ (Set.toFinite _)).trans_eq'
    (ncard_union4_eq L3 L4 L7 {ell} hd34 hd34_7 hd_ell)
  rw [hL3, hL4, hL7, Set.ncard_singleton] at h7
  have hl3 := ncard_hyperplaneSpecialPts_le_solid_eq hW hE hH hS₂_H hS₂_dim
  have hle6 := Set.ncard_le_ncard (fun Q ⟨hQ, hQS₂⟩ ↦
    ⟨hQ, fun h0 ↦ hnot1_S₂ (Set.mem_singleton_iff.mp h0 ▸ hQS₂)⟩ :
    {Q ∈ sh | Q.1 ≤ S₂} ⊆ sh \ {P 0}) (Set.toFinite _)
  dsimp only [sh] at hle6
  rw [ncard_sdiff_singleton (hPmem 0), ncard_hyperplaneSpecialPts hW hE hH] at hle6; omega

private lemma l4_linear_equiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Fin 7 → Vertex (ZMod 2) W} (hPleH : ∀ i, (P i).1 ≤ H)
    (hPne : ∀ {i j : Fin 7}, i ≠ j → P i ≠ P j)
    (hnot3_12 : ¬ (P 2).1 ≤ (P 0).1 ⊔ (P 1).1)
    (hnot4_123 : ¬ (P 3).1 ≤ (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1)
    (hnot5_S₁ : ¬ (P 4).1 ≤ (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1)
    (hpi1 : (P 0).1 ⊔ (P 1).1 ⊔ (P 4).1 = hE.isRegular.nhdSubspace (P 0))
    (hpi2 : (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 = hE.isRegular.nhdSubspace (P 1))
    (h6pi1 : (P 5).1 ≤ hE.isRegular.nhdSubspace (P 0))
    (hn6pi2 : ¬ (P 5).1 ≤ hE.isRegular.nhdSubspace (P 1))
    (hnot6 : ¬ (P 5).1 ≤ (P 0).1 ⊔ (P 4).1)
    (hnot6_25 : ¬ (P 5).1 ≤ (P 1).1 ⊔ (P 4).1)
    (hle7 : (P 6).1 ≤ (P 2).1 ⊔ (P 3).1) :
    ∃ φ : H ≃ₗ[ZMod 2] (Fin 5 → ZMod 2),
      ∀ i : Fin 7, mapVertex φ (comapVertexH H (hPleH i)) =
        ![badexP1, badexP2, badexP3, badexP4, badexP5, badexP6, badexP7] i := by
  have hex_v : ∀ i : Fin 5, ∃ v : W, v ≠ 0 ∧ (ZMod 2) ∙ v = (P (i.castAdd 2)).1 :=
    fun i ↦ exists_span_singleton_eq (P (i.castAdd 2))
  let v : Fin 5 → W := fun i ↦ (hex_v i).choose
  have hv0 : ∀ i : Fin 5, v i ≠ 0 := fun i ↦ (hex_v i).choose_spec.1
  have hvspan : ∀ i : Fin 5, (ZMod 2) ∙ v i = (P (i.castAdd 2)).1 :=
    fun i ↦ (hex_v i).choose_spec.2
  have hvmem : ∀ i : Fin 5, v i ∈ (P (i.castAdd 2)).1 := fun i ↦
    hvspan i ▸ Submodule.mem_span_singleton_self (v i)
  let u : Fin 5 → H := fun i ↦ ⟨v i, hPleH (i.castAdd 2) (hvmem i)⟩
  have hnot1 : v 1 ∉ (ZMod 2) ∙ v 0 := fun h ↦
    hPne (by decide : (1 : Fin 7) ≠ 0) (vertex_le_iff_eq.mp (by
      change (P (Fin.castAdd 2 1)).1 ≤ (P (Fin.castAdd 2 0)).1
      rw [← hvspan 1, ← hvspan 0, Submodule.span_le, Set.singleton_subset_iff]; exact h))
  have hli_v : LinearIndependent (ZMod 2) v := linearIndependent_five_of_notMem (hv0 0) hnot1
    (fun h ↦ hnot3_12 (hvspan 2 ▸ hvspan 0 ▸ hvspan 1 ▸
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)))
    (fun h ↦ hnot4_123 (hvspan 3 ▸ hvspan 0 ▸ hvspan 1 ▸ hvspan 2 ▸
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)))
    (fun h ↦ hnot5_S₁ (hvspan 4 ▸ hvspan 0 ▸ hvspan 1 ▸ hvspan 2 ▸ hvspan 3 ▸
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)))
  have hli : LinearIndependent (ZMod 2) u := LinearIndependent.of_comp H.subtype hli_v
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hH])
  let φ : H ≃ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
    b.equiv (Pi.basisFun (ZMod 2) (Fin 5)) (Equiv.refl _)
  have hφu : ∀ i : Fin 5, φ (u i) = Pi.single i 1 := fun i ↦ by
    have hbu : u i = b i :=
      (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hH])) i).symm
    dsimp only [φ]
    rw [hbu, Module.Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]
  have hmap_pt : ∀ {Q : Vertex (ZMod 2) W} (hQH : Q.1 ≤ H) {w : W} (hw0 : w ≠ 0)
      (hwQ : w ∈ Q.1) {z : Fin 5 → ZMod 2} (hz0 : z ≠ 0) (hz : φ ⟨w, hQH hwQ⟩ = z),
      mapVertex φ (comapVertexH H hQH) = lineVertex (ZMod 2) hz0 :=
    fun {Q} hQH {w} hw0 hwQ {_} hz0 hz ↦ by
    apply Subtype.ext; rw [coe_mapVertex, coe_comapVertexH, coe_lineVertex]
    have hcom : Q.1.comap H.subtype = (ZMod 2) ∙ (⟨w, hQH hwQ⟩ : H) := by
      ext x; rw [Submodule.mem_comap, ← span_singleton_eq_of_mem hw0 hwQ,
        Submodule.coe_subtype,
        mem_span_singleton_zmod_two, mem_span_singleton_zmod_two,
        Subtype.ext_iff, Subtype.ext_iff]
      rfl
    rw [hcom, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, hz]
  have hmap_5 : mapVertex φ (comapVertexH H (hPleH 5)) = badexP6 := by
    obtain ⟨w, hw0, hwspan⟩ := exists_span_singleton_eq (P 5)
    obtain ⟨a, ha, b', hb, rfl⟩ := Submodule.mem_sup.mp
      ((hpi1 ▸ h6pi1) (hwspan ▸ Submodule.mem_span_singleton_self w))
    change a ∈ (P (Fin.castAdd 2 0)).1 ⊔ (P (Fin.castAdd 2 1)).1 at ha
    change b' ∈ (P (Fin.castAdd 2 4)).1 at hb
    rw [← hvspan 4, mem_span_singleton_zmod_two] at hb
    rcases hb with rfl | rfl
    · refine absurd (show (P 5).1 ≤ hE.isRegular.nhdSubspace (P 1) from by
        rw [← hwspan, Submodule.span_le, Set.singleton_subset_iff, add_zero, ← hpi2]
        exact Submodule.mem_sup_left (show a ∈ (P 0).1 ⊔ (P 1).1 from ha)) hn6pi2
    · rw [← hvspan 0, ← hvspan 1, ← Submodule.span_union, Set.singleton_union,
        mem_span_pair_zmod_two] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact absurd (Subtype.ext (hwspan.symm.trans (by simpa using hvspan 4)))
          (hPne (by decide))
      · exact absurd (show (P 5).1 ≤ (P 0).1 ⊔ (P 4).1 from by
          rw [← hwspan, Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (hvmem 0))
            (Submodule.mem_sup_right (hvmem 4))) hnot6
      · exact absurd (show (P 5).1 ≤ (P 1).1 ⊔ (P 4).1 from by
          rw [← hwspan, Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (hvmem 1))
            (Submodule.mem_sup_right (hvmem 4))) hnot6_25
      · have hwQ : v 0 + v 1 + v 4 ∈ (P 5).1 := hwspan ▸ Submodule.mem_span_singleton_self _
        have hφw : φ ⟨v 0 + v 1 + v 4, hPleH 5 hwQ⟩ = ![1, 1, 0, 0, 1] := by
          rw [show (⟨v 0 + v 1 + v 4, hPleH 5 hwQ⟩ : H) = u 0 + u 1 + u 4 from rfl,
            map_add, map_add, hφu 0, hφu 1, hφu 4]; decide
        exact (hmap_pt (hPleH 5) hw0 hwQ (by decide) hφw).trans
          (Subtype.ext (by rw [coe_lineVertex, coe_badexP6]))
  have hmap_6 : mapVertex φ (comapVertexH H (hPleH 6)) = badexP7 := by
    obtain ⟨w, hw0, hwspan⟩ := exists_span_singleton_eq (P 6)
    have hwmem : w ∈ (P (Fin.castAdd 2 2)).1 ⊔ (P (Fin.castAdd 2 3)).1 :=
      hle7 (hwspan ▸ Submodule.mem_span_singleton_self w)
    rw [← hvspan 2, ← hvspan 3, ← Submodule.span_union, Set.singleton_union,
      mem_span_pair_zmod_two] at hwmem
    rcases hwmem with rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · exact absurd (Subtype.ext (hwspan.symm.trans (hvspan 2))) (hPne (by decide))
    · exact absurd (Subtype.ext (hwspan.symm.trans (hvspan 3))) (hPne (by decide))
    · have hwQ : v 2 + v 3 ∈ (P 6).1 := hwspan ▸ Submodule.mem_span_singleton_self _
      have hφw : φ ⟨v 2 + v 3, hPleH 6 hwQ⟩ = ![0, 0, 1, 1, 0] := by
        rw [show (⟨v 2 + v 3, hPleH 6 hwQ⟩ : H) = u 2 + u 3 from rfl,
          map_add, hφu 2, hφu 3]; decide
      exact (hmap_pt (hPleH 6) hw0 hwQ (by decide) hφw).trans
        (Subtype.ext (by rw [coe_lineVertex, coe_badexP7]))
  have hstd : ∀ (i : Fin 5) (Q : Vertex (ZMod 2) (Fin 5 → ZMod 2)) (z : Fin 5 → ZMod 2),
      z = Pi.single i 1 → Q.1 = (ZMod 2) ∙ z →
      mapVertex φ (comapVertexH H (hPleH (i.castAdd 2))) = Q := fun i Q z hz hQ ↦
    (hmap_pt (hPleH _) (hv0 i) (hvmem i)
      (by rw [hz]; exact fun h ↦ by have := congrFun h i; simp at this)
      ((hφu i).trans hz.symm)).trans (Subtype.ext (by rw [coe_lineVertex, hQ]))
  refine ⟨φ, fun i ↦ ?_⟩
  fin_cases i
  · exact hstd 0 badexP1 ![1, 0, 0, 0, 0] (by decide) coe_badexP1
  · exact hstd 1 badexP2 ![0, 1, 0, 0, 0] (by decide) coe_badexP2
  · exact hstd 2 badexP3 ![0, 0, 1, 0, 0] (by decide) coe_badexP3
  · exact hstd 3 badexP4 ![0, 0, 0, 1, 0] (by decide) coe_badexP4
  · exact hstd 4 badexP5 ![0, 0, 0, 0, 1] (by decide) coe_badexP5
  · exact hmap_5
  · exact hmap_6

private lemma l4_match_badexLines {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Fin 7 → Vertex (ZMod 2) W} (hPleH : ∀ i, (P i).1 ≤ H)
    (hPsh : ∀ Q, Q ∈ hyperplaneSpecialPts hE.isRegular H ↔ ∃ i, P i = Q)
    (φ : H ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    (hmap_at : ∀ i : Fin 7, mapVertex φ (comapVertexH H (hPleH i)) =
      ![badexP1, badexP2, badexP3, badexP4, badexP5, badexP6, badexP7] i)
    (hA2 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 1) ↔ i = 0 ∨ i = 1 ∨ i = 2)
    (hA1 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 0) ↔
      i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5)
    (hA3 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 2) ↔
      i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6)
    (h45 : (P 3).1 ≤ hE.isRegular.nhdSubspace (P 4))
    (h76 : (P 6).1 ≤ hE.isRegular.nhdSubspace (P 5)) :
    ProjEquiv (comapLines H E) badexLines := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  let nhd := hE.isRegular.nhdSubspace
  let badexAt : Fin 7 → Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
    ![badexP1, badexP2, badexP3, badexP4, badexP5, badexP6, badexP7]
  let badexVec : Fin 7 → Fin 5 → ZMod 2 :=
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1], ![1, 1, 0, 0, 1], ![0, 0, 1, 1, 0]]
  have hcoe_at : ∀ i : Fin 7, (badexAt i).1 = (ZMod 2) ∙ badexVec i := fun i ↦ by
    fin_cases i
    exacts [coe_badexP1, coe_badexP2, coe_badexP3, coe_badexP4,
      coe_badexP5, coe_badexP6, coe_badexP7]
  have hbadexQ_at : ∀ X, X ∈ badexQ ↔ ∃ i : Fin 7, badexAt i = X := fun X ↦ by
    rw [mem_badexQ_iff]; constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [badexAt]
  have hXW_at : ∀ i : Fin 7, liftVertex H ((mapVertex φ).symm (badexAt i)) = P i := fun i ↦ by
    dsimp only [badexAt]
    rw [← hmap_at i, (mapVertex φ).symm_apply_apply, liftVertex_comapVertexH]
  let L' : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    (Submodule.map φ.toLinearMap) '' comapLines H E
  have hL'_deg : ∀ X : Vertex (ZMod 2) (Fin 5 → ZMod 2),
      ({e ∈ L' | X.1 ≤ e}).ncard = if X ∈ badexQ then 3 else 1 := fun X ↦ by
    let XW := liftVertex H ((mapVertex φ).symm X); have hXWH : XW.1 ≤ H := liftVertex_le H _
    have hdeg_eq : ({e ∈ L' | X.1 ≤ e}).ncard = ({e ∈ hyperplaneLines E H | XW.1 ≤ e}).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      refine Nat.card_congr
        { toFun := fun e ↦ ⟨(e.1.map φ.symm.toLinearMap).map H.subtype, by
            obtain ⟨⟨eH, heH, heH_eq⟩, hXe⟩ := e.2
            rw [← heH_eq] at hXe; rw [← heH_eq, map_map_symm]
            refine ⟨mem_hyperplaneLines_iff.mpr
              ⟨mem_comapLines_iff.mp heH, Submodule.map_subtype_le H _⟩, ?_⟩
            rw [coe_liftVertex, coe_mapVertex_symm]
            rintro _ ⟨z, hz, rfl⟩
            obtain ⟨w, hw, hzw⟩ := Submodule.mem_map.mp
              (hXe (map_symm_map φ X.1 ▸ Submodule.mem_map_of_mem hz))
            exact Submodule.mem_map_of_mem (φ.injective hzw ▸ hw)⟩
          invFun := fun eW ↦ ⟨(eW.1.comap H.subtype).map φ.toLinearMap, by
            obtain ⟨heW, hXW⟩ := eW.2
            refine ⟨⟨eW.1.comap H.subtype, ?_, rfl⟩, ?_⟩
            · rw [mem_comapLines_iff, Submodule.map_comap_subtype,
                inf_eq_right.mpr (mem_hyperplaneLines_iff.mp heW).2]
              exact (mem_hyperplaneLines_iff.mp heW).1
            · rw [← (mapVertex φ).apply_symm_apply X, coe_mapVertex]
              exact Submodule.map_mono fun z hz ↦
                hXW (coe_liftVertex H _ ▸ Submodule.mem_map_of_mem hz)⟩
          left_inv := fun e ↦ Subtype.ext (by
            obtain ⟨⟨_, _, _⟩, _⟩ := e.2
            dsimp; rw [Submodule.comap_map_eq_of_injective H.injective_subtype, map_symm_map])
          right_inv := fun eW ↦ Subtype.ext (by
            dsimp; rw [map_map_symm, Submodule.map_comap_subtype,
              inf_eq_right.mpr (mem_hyperplaneLines_iff.mp eW.2.1).2]) }
    have hsh_iff : XW ∈ hyperplaneSpecialPts hE.isRegular H ↔ X ∈ badexQ := by
      rw [hPsh, hbadexQ_at]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (mapVertex φ).symm.injective (liftVertex_injective H
        ((hXW_at i).trans hi))⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hi ▸ hXW_at i).symm⟩⟩
    rw [hdeg_eq]; split_ifs with hXQ
    · exact (ncard_hyperplaneLines_through_eq_three_iff hW hE hH hXWH).mpr (hsh_iff.mpr hXQ)
    · exact (ncard_hyperplaneLines_through_eq_one_or_three hW hE hH hXWH).resolve_right fun h3 ↦
        hXQ (hsh_iff.mp ((ncard_hyperplaneLines_through_eq_three_iff hW hE hH hXWH).mp h3))
  let pi' : Fin 7 → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    fun i ↦ ((nhd (P i)).comap H.subtype).map φ.toLinearMap
  have hvec_pi' : ∀ (i j : Fin 7), (P j).1 ≤ nhd (P i) → badexVec j ∈ pi' i := fun i j hji ↦
    (show (badexAt j).1 ≤ pi' i from by
      dsimp only [badexAt]; rw [← hmap_at j, coe_mapVertex, coe_comapVertexH]
      exact Submodule.map_mono (Submodule.comap_mono hji))
      (hcoe_at j ▸ Submodule.mem_span_singleton_self _)
  have hL'_of_plane : ∀ (i : Fin 7) {e' : Submodule (ZMod 2) (Fin 5 → ZMod 2)},
      Module.finrank (ZMod 2) e' = 2 → (badexAt i).1 ≤ e' → e' ≤ pi' i → e' ∈ L' :=
    fun i e' he'2 hQi he'pi ↦ by
      let eH := e'.map φ.symm.toLinearMap; let eW := eH.map H.subtype
      have heW2 : Module.finrank (ZMod 2) eW = 2 := by
        rw [(Submodule.equivMapOfInjective H.subtype H.injective_subtype eH).symm.finrank_eq,
          LinearEquiv.finrank_map_eq, he'2]
      have hPi_eW : (P i).1 ≤ eW := by
        rw [← liftVertex_comapVertexH H (hPleH i), coe_liftVertex]
        refine Submodule.map_mono ?_
        rw [← (mapVertex φ).symm_apply_apply (comapVertexH H (hPleH i)), coe_mapVertex_symm,
          hmap_at i]
        exact Submodule.map_mono hQi
      have heW_pi : eW ≤ nhd (P i) := (Submodule.map_mono (by
        have h2 := Submodule.map_mono (f := φ.symm.toLinearMap) he'pi
        rwa [map_map_symm] at h2 : eH ≤ (nhd (P i)).comap H.subtype)).trans
        (Submodule.map_comap_le H.subtype _)
      exact ⟨eH, mem_comapLines_iff.mpr ((hE.isRegular.mem_iff_le_nhdSubspace heW2 hPi_eW).mpr
        heW_pi), map_symm_map φ e'⟩
  have mkSpan : ∀ (i : Fin 7) {v : Fin 5 → ZMod 2} {e : Submodule (ZMod 2) (Fin 5 → ZMod 2)},
      Module.finrank (ZMod 2) e = 2 → v ∈ pi' i →
      e = Submodule.span (ZMod 2) {badexVec i, v} → e ∈ L' := by
    rintro i v e he2 hv rfl
    exact hL'_of_plane i he2
      (by rw [hcoe_at i, Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨hvec_pi' i i (hE.isRegular.le_nhdSubspace_self _), Set.singleton_subset_iff.mpr hv⟩))
  have mk1 : ∀ (i j : Fin 7) {e : Submodule (ZMod 2) (Fin 5 → ZMod 2)},
      Module.finrank (ZMod 2) e = 2 → (P j).1 ≤ nhd (P i) →
      e = Submodule.span (ZMod 2) {badexVec i, badexVec j} → e ∈ L' :=
    fun i j _ he2 hji he ↦ mkSpan i he2 (hvec_pi' i j hji) he
  have mk2 : ∀ (i a b : Fin 7) {e : Submodule (ZMod 2) (Fin 5 → ZMod 2)},
      Module.finrank (ZMod 2) e = 2 → (P a).1 ≤ nhd (P i) → (P b).1 ≤ nhd (P i) →
      e = Submodule.span (ZMod 2) {badexVec i, badexVec a + badexVec b} → e ∈ L' :=
    fun i a b _ he2 hai hbi he ↦ mkSpan i he2 (Submodule.add_mem _ (hvec_pi' i a hai)
      (hvec_pi' i b hbi)) he
  have hspan_eq : ∀ {u v w : Fin 5 → ZMod 2}, v = w →
      Submodule.span (ZMod 2) {u, v} = Submodule.span (ZMod 2) {u, w} := fun h ↦ h ▸ rfl
  let B₁₃ := {e ∈ badexLines | ∃ Q ∈ badexQ, Q.1 ≤ e}
  have h01 : (P 1).1 ≤ nhd (P 0) := (hA1 1).mpr (Or.inr (Or.inl rfl))
  have h04 : (P 4).1 ≤ nhd (P 0) := (hA1 4).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h05 : (P 5).1 ≤ nhd (P 0) := (hA1 5).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h10 : (P 0).1 ≤ nhd (P 1) := (hA2 0).mpr (Or.inl rfl)
  have h12 : (P 2).1 ≤ nhd (P 1) := (hA2 2).mpr (Or.inr (Or.inr rfl))
  have h21 : (P 1).1 ≤ nhd (P 2) := (hA3 1).mpr (Or.inl rfl)
  have h23 : (P 3).1 ≤ nhd (P 2) := (hA3 3).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h26 : (P 6).1 ≤ nhd (P 2) := (hA3 6).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hpart := badexLines_thirteen_two_partition.2.2.2
  have hB₁₃_sub : B₁₃ ⊆ L' := by
    intro e ⟨he, Q, hQ, hQe⟩; have he2 := isSubspaceGraph_badexLines.finrank_eq he
    have hc : ∀ {X Y : Vertex (ZMod 2) W}, X.1 ≤ nhd Y → Y.1 ≤ nhd X :=
      fun h ↦ hE.isRegular.le_nhdSubspace_comm.mp h
    rcases mem_badexLines_iff.mp he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk1 0 1 he2 h01 rfl
    · exact mk1 1 2 he2 h12 rfl
    · exact mk1 2 3 he2 h23 rfl
    · exact mk1 3 4 he2 (hc h45) rfl
    · exact mk1 4 0 he2 (hc h04) rfl
    · exact mk1 0 5 he2 h05 rfl
    · exact mk1 5 6 he2 h76 rfl
    · exact mk2 1 0 2 he2 h10 h12 (hspan_eq (by decide))
    · exact mk2 2 1 3 he2 h21 h23 (hspan_eq (by decide))
    · exact mk2 6 2 5 he2 (hc h26) (hc h76) (hspan_eq (by decide))
    · exact mk2 3 2 4 he2 (hc h23) (hc h45) (hspan_eq (by decide))
    · exact mk2 4 0 3 he2 (hc h04) h45 (hspan_eq (by decide))
    · exact mk2 5 0 6 he2 (hc h05) h76 (hspan_eq (by decide))
    · exact absurd ⟨Q, hQ, hQe⟩ (hpart.1 ▸ Set.mem_insert _ _).2
    · exact absurd ⟨Q, hQ, hQe⟩ (hpart.1 ▸ Set.mem_insert_of_mem _ rfl).2
  have hL'_sub : L' ⊆ badexLines := by
    intro e heL'; by_cases heB : e ∈ B₁₃
    · exact heB.1
    · have he2 : Module.finrank (ZMod 2) e = 2 :=
        ((ProjEquiv.isSubspaceGraph_iff (projEquiv_iff.mpr ⟨φ, rfl⟩)).mp
          (isSubspaceGraph_comapLines hE.isSubspaceGraph)).finrank_eq heL'
      have hnotQ : ∀ Q ∈ badexQ, ¬ Q.1 ≤ e := fun Q hQ hQe ↦ by
        have hsub : insert e {l ∈ B₁₃ | Q.1 ≤ l} ⊆ {l ∈ L' | Q.1 ≤ l} := by
          rintro l (rfl | ⟨hlB, hQl⟩); exacts [⟨heL', hQe⟩, ⟨hB₁₃_sub hlB, hQl⟩]
        have hB_eq : {l ∈ B₁₃ | Q.1 ≤ l} = {l ∈ badexLines | Q.1 ≤ l} := by
          ext l; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Q, hQ, h.2⟩, h.2⟩⟩
        have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem (fun (h : e ∈ {l ∈ B₁₃ | Q.1 ≤ l}) ↦ heB h.1), hB_eq,
          (ncard_badexLines_through_eq_three_of_mem_badexQ hQ).1] at h4
        have h3 := hL'_deg Q; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hQ hn)] at h3; omega
      have huncov : ∀ R : Vertex (ZMod 2) (Fin 5 → ZMod 2), R.1 ≤ e →
          ∀ l ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ l) → ¬ R.1 ≤ l := fun R hRe l hl hex hRl ↦ by
        have hRB : R ∉ badexQ := fun hRQ ↦ hnotQ R hRQ hRe
        have hsub : ({l, e} : Set _) ⊆ {u ∈ L' | R.1 ≤ u} := by
          rintro u (rfl | rfl); exacts [⟨hB₁₃_sub ⟨hl, hex⟩, hRl⟩, ⟨heL', hRe⟩]
        have h2 := (Set.ncard_pair fun (h : l = e) ↦
            heB (h ▸ (⟨hl, hex⟩ : l ∈ B₁₃))).symm.trans_le
          (Set.ncard_le_ncard hsub (Set.toFinite _))
        have h1 := hL'_deg R; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hRB)] at h1; omega
      let L14 := Submodule.span (ZMod 2) {![(1 : ZMod 2), 1, 0, 1, 0], ![0, 1, 1, 0, 1]}
      let L15 := Submodule.span (ZMod 2) {![(1 : ZMod 2), 0, 1, 0, 1], ![0, 1, 0, 1, 1]}
      have hL14 : L14 ∈ badexLines := (hpart.1 ▸ Set.mem_insert _ _).1
      have hL15 : L15 ∈ badexLines := (hpart.1 ▸ Set.mem_insert_of_mem _ rfl).1
      have hcover : {R : Vertex (ZMod 2) (Fin 5 → ZMod 2) | R.1 ≤ e} =
          {R | R.1 ≤ e ∧ R.1 ≤ L14} ∪ {R | R.1 ≤ e ∧ R.1 ≤ L15} := by
        ext R; refine ⟨fun hRe ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        have hm := huncov R hRe
        change R ∈ {P | ∀ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) → ¬ P.1 ≤ e} at hm
        rw [hpart.2] at hm; exact hm.imp (And.intro hRe) (And.intro hRe)
      have h3 : ({R : Vertex (ZMod 2) (Fin 5 → ZMod 2) | R.1 ≤ e}).ncard = 3 := by
        rw [ncard_vertex_finrank he2]; decide
      have hun_le := (hcover ▸ h3) ▸ Set.ncard_union_le
        {R : Vertex (ZMod 2) (Fin 5 → ZMod 2) | R.1 ≤ e ∧ R.1 ≤ L14}
        {R | R.1 ≤ e ∧ R.1 ≤ L15}
      have hfit : ∀ {L0 : Submodule (ZMod 2) (Fin 5 → ZMod 2)}, L0 ∈ badexLines →
          1 < ({R : Vertex (ZMod 2) (Fin 5 → ZMod 2) | R.1 ≤ e ∧ R.1 ≤ L0}).ncard → e = L0 :=
        fun hL0 hlt ↦ by
          obtain ⟨R₁, R₂, hR₁, hR₂, hR₁₂⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hlt
          exact (Submodule.eq_of_le_of_finrank_eq (sup_le hR₁.1 hR₂.1)
            ((finrank_sup_vertex hR₁₂).trans he2.symm)).symm.trans
            (Submodule.eq_of_le_of_finrank_eq (sup_le hR₁.2 hR₂.2)
              ((finrank_sup_vertex hR₁₂).trans
                (isSubspaceGraph_badexLines.finrank_eq hL0).symm))
      by_cases h14 : 1 < ({R : Vertex (ZMod 2) (Fin 5 → ZMod 2) | R.1 ≤ e ∧ R.1 ≤ L14}).ncard
      · rw [hfit hL14 h14]; exact hL14
      · rw [hfit hL15 (by omega)]; exact hL15
  have hcard_eq : L'.ncard = badexLines.ncard := by
    rw [← (ProjEquiv.ncard_eq (projEquiv_iff.mpr ⟨φ, rfl⟩)), ncard_comapLines_eq,
      ncard_hyperplaneLines hW hE hH, ncard_badexLines]
  exact projEquiv_iff.mpr
    ⟨φ, Set.eq_of_subset_of_ncard_le hL'_sub hcard_eq.ge (Set.toFinite _)⟩

private lemma l4_oriented {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    (P : Fin 7 → Vertex (ZMod 2) W) (hPinj : Function.Injective P)
    (hPsh : ∀ Q, Q ∈ hyperplaneSpecialPts hE.isRegular H ↔ ∃ i, P i = Q)
    (hA2 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 1) ↔ i = 0 ∨ i = 1 ∨ i = 2)
    (hA1 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 0) ↔
      i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5)
    (hA3 : ∀ i : Fin 7, (P i).1 ≤ hE.isRegular.nhdSubspace (P 2) ↔
      i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6)
    (h45 : (P 3).1 ≤ hE.isRegular.nhdSubspace (P 4))
    (h76 : (P 6).1 ≤ hE.isRegular.nhdSubspace (P 5))
    (hnot6 : ¬ (P 5).1 ≤ (P 0).1 ⊔ (P 4).1)
    (hle7 : (P 6).1 ≤ (P 2).1 ⊔ (P 3).1) :
    ProjEquiv (comapLines H E) badexLines := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  let nhd := hE.isRegular.nhdSubspace
  have hPmem : ∀ i : Fin 7, P i ∈ hyperplaneSpecialPts hE.isRegular H :=
    fun i ↦ (hPsh (P i)).mpr ⟨i, rfl⟩
  have hPleH : ∀ i : Fin 7, (P i).1 ≤ H := fun i ↦ hyperplaneSpecialPts_subset_le (hPmem i)
  have hPne : ∀ {i j : Fin 7}, i ≠ j → P i ≠ P j := fun h ↦ hPinj.ne h
  have hnot3_12 : ¬ (P 2).1 ≤ (P 0).1 ⊔ (P 1).1 := not_le_sup_of_not_nhd hW hE (hPne (by decide))
    ((hA1 1).mpr (Or.inr (Or.inl rfl))) fun h ↦ absurd ((hA1 2).mp h) (by decide)
  have hnot5_12 : ¬ (P 4).1 ≤ (P 0).1 ⊔ (P 1).1 := by
    rw [sup_comm]; exact not_le_sup_of_not_nhd hW hE (hPne (by decide))
      ((hA2 0).mpr (Or.inl rfl)) fun h ↦ absurd ((hA2 4).mp h) (by decide)
  have hnot4_23 : ¬ (P 3).1 ≤ (P 1).1 ⊔ (P 2).1 := not_le_sup_of_not_nhd hW hE (hPne (by decide))
    ((hA2 2).mpr (Or.inr (Or.inr rfl))) fun h ↦ absurd ((hA2 3).mp h) (by decide)
  have hpi1 : (P 0).1 ⊔ (P 1).1 ⊔ (P 4).1 = nhd (P 0) := eq_nhd_of_noncol hE (hPne (by decide))
    (hE.isRegular.le_nhdSubspace_self _) ((hA1 1).mpr (Or.inr (Or.inl rfl)))
    ((hA1 4).mpr (Or.inr (Or.inr (Or.inl rfl)))) hnot5_12
  have hpi2 : (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 = nhd (P 1) := eq_nhd_of_noncol hE (hPne (by decide))
    ((hA2 0).mpr (Or.inl rfl)) (hE.isRegular.le_nhdSubspace_self _)
    ((hA2 2).mpr (Or.inr (Or.inr rfl))) hnot3_12
  have hpi3 : (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1 = nhd (P 2) := eq_nhd_of_noncol hE (hPne (by decide))
    ((hA3 1).mpr (Or.inl rfl)) (hE.isRegular.le_nhdSubspace_self _)
    ((hA3 3).mpr (Or.inr (Or.inr (Or.inl rfl)))) hnot4_23
  have hnot4_123 : ¬ (P 3).1 ≤ (P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 := fun h ↦ by
    have heq : nhd (P 2) = nhd (P 1) := Submodule.eq_of_le_of_finrank_eq
      (hpi3 ▸ hpi2 ▸ sup_le (sup_le (le_sup_right.trans le_sup_left) le_sup_right) h)
      (by rw [hE.isRegular.finrank_nhdSubspace, hE.isRegular.finrank_nhdSubspace])
    dsimp only [nhd] at heq
    exact absurd ((hA3 0).mp (heq ▸ (hA2 0).mpr (Or.inl rfl))) (by decide)
  have hS₁_dim : Module.finrank (ZMod 2) ↥((P 0).1 ⊔ (P 1).1 ⊔ (P 2).1 ⊔ (P 3).1) = 4 := by
    rw [finrank_sup_vertex_of_not_le hnot4_123, finrank_sup_vertex_of_not_le hnot3_12,
      finrank_sup_vertex (hPne (by decide))]
  have hnot5_S₁ := l4_not_mem_S1 hW hE hH hPmem hPne hA2 hA1 hA3 h45 hpi1 hpi2 hpi3 hS₁_dim
  have hnot6_25 := l4_not_mem_25 hW hE hH hPmem hPne hA3 h45 h76 hle7 hpi3 hS₁_dim hnot5_S₁
  obtain ⟨φ, hmap⟩ := l4_linear_equiv hE hH hPleH hPne hnot3_12 hnot4_123 hnot5_S₁ hpi1 hpi2
    ((hA1 5).mpr (Or.inr (Or.inr (Or.inr rfl)))) (fun h ↦ absurd ((hA2 5).mp h) (by decide))
    hnot6 hnot6_25 hle7
  exact l4_match_badexLines hW hE hH hPleH hPsh φ hmap hA2 hA1 hA3 h45 h76

private lemma l4_distinct_47 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    (hnot : ∀ P ∈ hyperplaneSpecialPts hE.isRegular H,
      ¬ hyperplaneSpecialPts hE.isRegular H ⊆
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P})
    (h3or4 : ∀ T ∈ hyperplaneSpecialPts hE.isRegular H,
      (spNhd hE H T).ncard = 3 ∨ (spNhd hE H T).ncard = 4)
    {P₁ P₂ P₃ P₅ P₆ P₄ P₇ P₄' P₇' : Vertex (ZMod 2) W}
    (hP₁₃ : P₁ ≠ P₃) (hP₅₆ : P₅ ≠ P₆) (hP₄₇' : P₄' ≠ P₇')
    (hn53 : ¬ P₅.1 ≤ hE.isRegular.nhdSubspace P₃) (hn63 : ¬ P₆.1 ≤ hE.isRegular.nhdSubspace P₃)
    (hP₂_eq : spNhd hE H P₂ \ {P₂} = {P₁, P₃})
    (h13_inter : spNhd hE H P₁ ∩ spNhd hE H P₃ = {P₂})
    (hsh_eq : hyperplaneSpecialPts hE.isRegular H = spNhd hE H P₁ ∪ spNhd hE H P₃)
    (hA1_eq : spNhd hE H P₁ \ {P₁, P₂} = {P₅, P₆})
    (hA3_eq : spNhd hE H P₃ \ {P₂, P₃} = {P₄', P₇'})
    (huniq35 : ∀ Y : Vertex (ZMod 2) W,
      Y.1 ≤ hE.isRegular.nhdSubspace P₃ → P₅.1 ≤ hE.isRegular.nhdSubspace Y → Y = P₄)
    (huniq36 : ∀ Y : Vertex (ZMod 2) W,
      Y.1 ≤ hE.isRegular.nhdSubspace P₃ → P₆.1 ≤ hE.isRegular.nhdSubspace Y → Y = P₇)
    (hP₄_A3 : P₄ ∈ ({P₄', P₇'} : Set _)) : P₄ ≠ P₇ := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  let sh := hyperplaneSpecialPts hE.isRegular H
  let nhd := hE.isRegular.nhdSubspace
  have h1m : P₁ ∈ spNhd hE H P₂ \ {P₂} := hP₂_eq ▸ Set.mem_insert _ _
  have h3m : P₃ ∈ spNhd hE H P₂ \ {P₂} := hP₂_eq ▸ Set.mem_insert_of_mem _ rfl
  have h5m : P₅ ∈ spNhd hE H P₁ \ {P₁, P₂} := hA1_eq ▸ Set.mem_insert _ _
  have h6m : P₆ ∈ spNhd hE H P₁ \ {P₁, P₂} := hA1_eq ▸ Set.mem_insert_of_mem _ rfl
  have h4m : P₄ ∈ spNhd hE H P₃ \ {P₂, P₃} := hA3_eq ▸ hP₄_A3
  have hP₁₂ : P₁ ≠ P₂ := fun h ↦ h1m.2 (Set.mem_singleton_iff.mpr h)
  have hP₄₃ : P₄ ≠ P₃ := fun h ↦ h4m.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
  intro heq
  let Q := if P₄ = P₄' then P₇' else P₄'
  have hQ_mem : Q ∈ ({P₄', P₇'} : Set _) := by dsimp [Q]; split_ifs <;> simp
  have hQP₄ : Q ≠ P₄ := by
    dsimp [Q]; split_ifs with h; exacts [h ▸ hP₄₇'.symm, fun hq ↦ h hq.symm]
  have hQ_A3 : Q ∈ spNhd hE H P₃ \ {P₂, P₃} := hA3_eq ▸ hQ_mem
  have hQ3 : Q ≠ P₃ := fun h ↦ hQ_A3.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
  have hQ2 : Q ≠ P₂ := fun h ↦ hQ_A3.2 (h ▸ Set.mem_insert P₂ {P₃})
  have hQ_A1 : Q ∉ spNhd hE H P₁ := fun h1 ↦
    hQ2 (Set.mem_singleton_iff.mp (h13_inter ▸ (⟨h1, hQ_A3.1⟩ : Q ∈ spNhd hE H P₁ ∩ _)))
  have hn5Q : ¬ P₅.1 ≤ nhd Q := fun h ↦ hQP₄ (huniq35 Q hQ_A3.1.2 h)
  have hn6Q : ¬ P₆.1 ≤ nhd Q := fun h ↦ (heq ▸ hQP₄) (huniq36 Q hQ_A3.1.2 h)
  have hn2Q : ¬ P₂.1 ≤ nhd Q := fun h ↦ by
    have hm : Q ∈ spNhd hE H P₂ \ {P₂} :=
      ⟨⟨hQ_A3.1.1, hE.isRegular.le_nhdSubspace_comm.mp h⟩, hQ2⟩
    rw [hP₂_eq] at hm; rcases hm with rfl | rfl
    · exact hQ_A1 ⟨hQ_A3.1.1, hE.isRegular.le_nhdSubspace_self _⟩
    · exact hQ3 rfl
  have hAQ_sub : spNhd hE H Q ⊆ {P₃, P₄, Q} := fun Z ⟨hZsh, hZQ⟩ ↦ by
    have hZsh' : Z ∈ spNhd hE H P₁ ∪ spNhd hE H P₃ := hsh_eq ▸ hZsh
    rcases hZsh' with hZ1 | hZ3
    · by_cases hZ2 : Z = P₂
      · exact absurd (hZ2 ▸ hZQ) hn2Q
      · have hZ1' : Z ∈ spNhd hE H P₁ \ {P₁, P₂} := ⟨hZ1, by
          rintro (rfl | rfl)
          · exact hQ_A1 ⟨hQ_A3.1.1, hE.isRegular.le_nhdSubspace_comm.mp hZQ⟩
          · exact hZ2 rfl⟩
        rw [hA1_eq] at hZ1'; rcases hZ1' with rfl | rfl
        exacts [absurd hZQ hn5Q, absurd hZQ hn6Q]
    · by_cases hZ2 : Z = P₂
      · exact absurd (hZ2 ▸ hZQ) hn2Q
      · by_cases hZ3' : Z = P₃
        · exact Or.inl hZ3'
        · have hm : Z ∈ spNhd hE H P₃ \ {P₂, P₃} := ⟨hZ3, by simp [hZ2, hZ3']⟩
          rw [hA3_eq] at hm
          by_cases hZQ' : Z = Q
          · exact Or.inr (Or.inr hZQ')
          · refine Or.inr (Or.inl ?_)
            dsimp [Q] at hZQ'; split_ifs at hZQ' with h'
            · exact (hm.resolve_right hZQ').trans h'.symm
            · exact (hm.resolve_left hZQ').trans (hP₄_A3.resolve_left h').symm
  have hAQ_3 : (spNhd hE H Q).ncard = 3 := by
    rcases h3or4 Q hQ_A3.1.1 with h | h
    · exact h
    · have hle3 := Set.ncard_le_ncard hAQ_sub (Set.toFinite _)
      have hcard3 : ({P₃, P₄, Q} : Set (Vertex (ZMod 2) W)).ncard ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])))
      omega
  have hAQ_eq : spNhd hE H Q \ {Q} = {P₃, P₄} := Set.eq_of_subset_of_ncard_le
    (fun Z hZ ↦ (hAQ_sub hZ.1).elim Or.inl fun h ↦ h.elim Or.inr (absurd · hZ.2))
    (by rw [Set.ncard_pair hP₄₃.symm, ncard_sdiff_singleton
      (⟨hQ_A3.1.1, hE.isRegular.le_nhdSubspace_self Q⟩ : Q ∈ spNhd hE H Q), hAQ_3])
    (Set.toFinite _)
  have hsh_34 : sh ⊆ spNhd hE H P₃ ∪ spNhd hE H P₄ := fun Z hZ ↦ by
    obtain ⟨X, hX, hXQ, hXQ_le, hZX⟩ :=
      hyperplaneSpecialPts_exists_cover hW hE hH hnot hQ_A3.1.1 hZ
    have hXm : X ∈ spNhd hE H Q \ {Q} := ⟨⟨hX, hXQ_le⟩, hXQ⟩
    rw [hAQ_eq] at hXm; rcases hXm with rfl | rfl
    exacts [Or.inl ⟨hZ, hZX⟩, Or.inr ⟨hZ, hZX⟩]
  have hnot_A3 : ∀ Z ∈ ({P₁, P₅, P₆} : Set (Vertex (ZMod 2) W)), Z ∉ spNhd hE H P₃ := by
    rintro Z (hZ | hZ | hZ) hZ3
    · rw [hZ] at hZ3; exact hP₁₂ (Set.mem_singleton_iff.mp (h13_inter ▸
        (⟨⟨h1m.1.1, hE.isRegular.le_nhdSubspace_self _⟩, hZ3⟩ : P₁ ∈ spNhd hE H P₁ ∩ _)))
    · exact hn53 (hZ ▸ hZ3.2 : P₅.1 ≤ nhd P₃)
    · exact hn63 (hZ ▸ hZ3.2 : P₆.1 ≤ nhd P₃)
  have h5_disj : ({P₁, P₅, P₆, P₃, Q} : Set (Vertex (ZMod 2) W)) ⊆ spNhd hE H P₄ := by
    rintro Z (hZ | hZ | hZ | hZ | hZ) <;> rw [hZ]
    · exact (hsh_34 h1m.1.1).resolve_left (hnot_A3 P₁ (Or.inl rfl))
    · exact (hsh_34 h5m.1.1).resolve_left (hnot_A3 P₅ (Or.inr (Or.inl rfl)))
    · exact (hsh_34 h6m.1.1).resolve_left (hnot_A3 P₆ (Or.inr (Or.inr rfl)))
    · exact ⟨h3m.1.1, hE.isRegular.le_nhdSubspace_comm.mp h4m.1.2⟩
    · exact ⟨hQ_A3.1.1, hE.isRegular.le_nhdSubspace_comm.mp
        ((hAQ_eq ▸ Set.mem_insert_of_mem _ rfl : P₄ ∈ spNhd hE H Q \ {Q}).1.2)⟩
  have hc5 : ({P₁, P₅, P₆, P₃, Q} : Set (Vertex (ZMod 2) W)).ncard = 5 := by
    have hn1 : P₁ ∉ ({P₅, P₆, P₃, Q} : Set _) := by
      rintro (h | h | h | h)
      exacts [h5m.2 (h ▸ Set.mem_insert _ _), h6m.2 (h ▸ Set.mem_insert _ _), hP₁₃ h,
        hQ_A1 (h ▸ (⟨h1m.1.1, hE.isRegular.le_nhdSubspace_self _⟩ : P₁ ∈ spNhd hE H P₁))]
    have hn5 : P₅ ∉ ({P₆, P₃, Q} : Set _) := by
      rintro (h | h | h)
      exacts [hP₅₆ h, hn53 (h ▸ hE.isRegular.le_nhdSubspace_self _), hQ_A1 (h ▸ h5m.1)]
    have hn6 : P₆ ∉ ({P₃, Q} : Set _) := by
      rintro (h | h)
      exacts [hn63 (h ▸ hE.isRegular.le_nhdSubspace_self _), hQ_A1 (h ▸ h6m.1)]
    rw [Set.ncard_insert_of_notMem hn1, Set.ncard_insert_of_notMem hn5,
      Set.ncard_insert_of_notMem hn6, Set.ncard_pair hQ3.symm]
  have h5_le := hc5 ▸ Set.ncard_le_ncard h5_disj (Set.toFinite _)
  have h4le := h3or4 P₄ h4m.1.1; change (spNhd hE H P₄).ncard = 3 ∨ _ at h4le; omega

private lemma l4_one_collinear {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P₁ P₂ P₃ P₄ P₅ P₆ P₇ : Vertex (ZMod 2) W} (hP₄₇ : P₄ ≠ P₇)
    (h54 : P₅.1 ≤ hE.isRegular.nhdSubspace P₄) (h67 : P₆.1 ≤ hE.isRegular.nhdSubspace P₇)
    (hn53 : ¬ P₅.1 ≤ hE.isRegular.nhdSubspace P₃) (hn63 : ¬ P₆.1 ≤ hE.isRegular.nhdSubspace P₃)
    (huniq36 : ∀ Y : Vertex (ZMod 2) W,
      Y.1 ≤ hE.isRegular.nhdSubspace P₃ → P₆.1 ≤ hE.isRegular.nhdSubspace Y → Y = P₇)
    (hP₂_eq : spNhd hE H P₂ \ {P₂} = {P₁, P₃})
    (h13_inter : spNhd hE H P₁ ∩ spNhd hE H P₃ = {P₂})
    (hsh_eq : hyperplaneSpecialPts hE.isRegular H = spNhd hE H P₁ ∪ spNhd hE H P₃)
    (hA1_eq : spNhd hE H P₁ \ {P₁, P₂} = {P₅, P₆})
    (hA3_47 : spNhd hE H P₃ \ {P₂, P₃} = {P₄, P₇}) :
    ¬ (P₆.1 ≤ P₁.1 ⊔ P₅.1 ∧ P₇.1 ≤ P₃.1 ⊔ P₄.1) ∧
    (P₆.1 ≤ P₁.1 ⊔ P₅.1 ∨ P₇.1 ≤ P₃.1 ⊔ P₄.1) := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  let nhd := hE.isRegular.nhdSubspace
  have h1m : P₁ ∈ spNhd hE H P₂ \ {P₂} := hP₂_eq ▸ Set.mem_insert _ _
  have h5m : P₅ ∈ spNhd hE H P₁ \ {P₁, P₂} := hA1_eq ▸ Set.mem_insert _ _
  have h6m : P₆ ∈ spNhd hE H P₁ \ {P₁, P₂} := hA1_eq ▸ Set.mem_insert_of_mem _ rfl
  have h4m : P₄ ∈ spNhd hE H P₃ \ {P₂, P₃} := hA3_47 ▸ Set.mem_insert _ _
  have h7m : P₇ ∈ spNhd hE H P₃ \ {P₂, P₃} := hA3_47 ▸ Set.mem_insert_of_mem _ rfl
  have hP₁₂ : P₁ ≠ P₂ := fun h ↦ h1m.2 (Set.mem_singleton_iff.mpr h)
  have hP₅₁ : P₅ ≠ P₁ := fun h ↦ h5m.2 (h ▸ Set.mem_insert _ _)
  have hP₄₂ : P₄ ≠ P₂ := fun h ↦ h4m.2 (h ▸ Set.mem_insert _ _)
  have hP₄₃ : P₄ ≠ P₃ := fun h ↦ h4m.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
  have hn46 : ¬ P₄.1 ≤ nhd P₆ := fun h ↦
    hP₄₇ (huniq36 P₄ h4m.1.2 (hE.isRegular.le_nhdSubspace_comm.mp h))
  obtain ⟨Z, hZsh, hZ6, hZ6_le, h4Z_le, hinf64, -⟩ :=
    hyperplaneSpecialPts_inter_eq_one hW hE hH h6m.1.1 h4m.1.1 hn46
  have hnot_both : ¬ (P₆.1 ≤ P₁.1 ⊔ P₅.1 ∧ P₇.1 ≤ P₃.1 ⊔ P₄.1) := by
    rintro ⟨h6_15, h7_34⟩
    have h65 : P₆.1 ≤ nhd P₅ :=
      (h6_15.trans_eq
        (nhdSubspace_inf_eq_sup_of_adj hW hE hP₅₁ h5m.1.2).1.symm).trans inf_le_right
    have h74 : P₇.1 ≤ nhd P₄ :=
      (h7_34.trans_eq
        (nhdSubspace_inf_eq_sup_of_adj hW hE hP₄₃ h4m.1.2).1.symm).trans inf_le_right
    have h57 : P₅ ≠ P₇ := fun h ↦ hn53 (h ▸ h7m.1.2)
    have hdim2 : 2 ≤ Module.finrank (ZMod 2) ↥(nhd P₆ ⊓ nhd P₄) :=
      (finrank_sup_vertex h57).symm.trans_le (Submodule.finrank_mono (sup_le
        (le_inf (hE.isRegular.le_nhdSubspace_comm.mp h65) h54)
        (le_inf (hE.isRegular.le_nhdSubspace_comm.mp h67) h74)))
    have hdim1 : Module.finrank (ZMod 2) ↥(nhd P₆ ⊓ nhd P₄) = 1 := hinf64 ▸ Z.2
    omega
  refine ⟨hnot_both, ?_⟩; by_contra hneither; push Not at hneither
  have hZ4_le : Z.1 ≤ nhd P₄ := hE.isRegular.le_nhdSubspace_comm.mp h4Z_le
  rcases (show Z ∈ spNhd hE H P₁ ∪ spNhd hE H P₃ from hsh_eq ▸ hZsh) with hZ1 | hZ3
  · by_cases hZ12 : Z ∈ ({P₁, P₂} : Set _)
    · rcases hZ12 with h1 | h2
      · exact hP₄₂ (Set.mem_singleton_iff.mp (h13_inter ▸ (⟨⟨h4m.1.1,
          hE.isRegular.le_nhdSubspace_comm.mp (h1 ▸ hZ4_le)⟩, h4m.1⟩ : P₄ ∈ spNhd hE H P₁ ∩ _)))
      · have hm : P₄ ∈ spNhd hE H P₂ \ {P₂} :=
          ⟨⟨h4m.1.1, hE.isRegular.le_nhdSubspace_comm.mp (h2 ▸ hZ4_le)⟩, hP₄₂⟩
        rw [hP₂_eq] at hm; rcases hm with h41 | h43
        · exact hP₁₂ (Set.mem_singleton_iff.mp (h13_inter ▸ (⟨⟨h1m.1.1,
            hE.isRegular.le_nhdSubspace_self _⟩, ⟨h1m.1.1, h41 ▸ h4m.1.2⟩⟩ :
            P₁ ∈ spNhd hE H P₁ ∩ spNhd hE H P₃)))
        · exact hP₄₃ h43
    · have hm : Z ∈ spNhd hE H P₁ \ {P₁, P₂} := ⟨hZ1, hZ12⟩
      rw [hA1_eq] at hm; rcases hm with h5 | h6
      · exact hneither.1 ((nhdSubspace_inf_eq_sup_of_adj hW hE hP₅₁ h5m.1.2).1 ▸
          le_inf h6m.1.2 (hE.isRegular.le_nhdSubspace_comm.mp (h5 ▸ hZ6_le)))
      · exact hZ6 h6
  · by_cases hZ23 : Z ∈ ({P₂, P₃} : Set _)
    · rcases hZ23 with h2 | h3
      · have hm : P₆ ∈ spNhd hE H P₂ \ {P₂} :=
          ⟨⟨h6m.1.1, hE.isRegular.le_nhdSubspace_comm.mp (h2 ▸ hZ6_le)⟩,
           fun h ↦ h6m.2 (Set.mem_insert_of_mem _ h)⟩
        rw [hP₂_eq] at hm; rcases hm with h61 | h63
        · exact h6m.2 (h61 ▸ Set.mem_insert _ _)
        · exact hn63 (h63 ▸ hE.isRegular.le_nhdSubspace_self _)
      · exact hn63 (hE.isRegular.le_nhdSubspace_comm.mp (h3 ▸ hZ6_le))
    · have hm : Z ∈ spNhd hE H P₃ \ {P₂, P₃} := ⟨hZ3, hZ23⟩
      rw [hA3_47] at hm; rcases hm with h4 | h7
      · exact hn46 (h4 ▸ hZ6_le)
      · exact hneither.2 ((nhdSubspace_inf_eq_sup_of_adj hW hE hP₄₃ h4m.1.2).1 ▸
          le_inf h7m.1.2 (h7 ▸ hZ4_le))

/-- **Lemma `\ref{l4}`**: if $\mathcal{S}_H \not\subseteq \pi_P$ for every
$P \in \mathcal{S}_H$, then $\mathcal{E}_H$ (pulled back to $H$) is projectively equivalent to
Example `\ref{badex}` (`badexLines`). -/
theorem projEquiv_comapLines_badexLines {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {E : Set (Submodule (ZMod 2) W)}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    (hnot : ∀ P ∈ hyperplaneSpecialPts hE.isRegular H,
      ¬ hyperplaneSpecialPts hE.isRegular H ⊆
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ProjEquiv (comapLines H E) badexLines := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  let sh := hyperplaneSpecialPts hE.isRegular H
  let nhd := hE.isRegular.nhdSubspace
  have hsh7 : sh.ncard = 7 := ncard_hyperplaneSpecialPts hW hE hH
  obtain ⟨h3or4, ⟨P₂, hP₂sh, hP₂_3⟩, -⟩ := hyperplaneSpecialPts_inter_ncard_mem hW hE hH hnot
  have hdiff2 : (spNhd hE H P₂ \ {P₂}).ncard = 2 := by
    rw [ncard_sdiff_singleton
      (⟨hP₂sh, hE.isRegular.le_nhdSubspace_self P₂⟩ : P₂ ∈ spNhd hE H P₂), hP₂_3]
  obtain ⟨P₁, P₃, hP₁₃, hP₂_eq⟩ := Set.ncard_eq_two.mp hdiff2
  have hP₁mem : P₁ ∈ spNhd hE H P₂ \ {P₂} := hP₂_eq ▸ Set.mem_insert _ _
  have hP₃mem : P₃ ∈ spNhd hE H P₂ \ {P₂} := hP₂_eq ▸ Set.mem_insert_of_mem _ rfl
  have hP₁₂ : P₁ ≠ P₂ := fun h ↦ hP₁mem.2 (Set.mem_singleton_iff.mpr h)
  have hP₃₂ : P₃ ≠ P₂ := fun h ↦ hP₃mem.2 (Set.mem_singleton_iff.mpr h)
  have hsub_13 : sh ⊆ spNhd hE H P₁ ∪ spNhd hE H P₃ := fun Q hQ ↦ by
    obtain ⟨X, hX, hXP₂, hXP₂_le, hQX⟩ := hyperplaneSpecialPts_exists_cover hW hE hH hnot hP₂sh hQ
    have hXm : X ∈ spNhd hE H P₂ \ {P₂} := ⟨⟨hX, hXP₂_le⟩, hXP₂⟩
    rw [hP₂_eq] at hXm; rcases hXm with rfl | rfl; exacts [Or.inl ⟨hQ, hQX⟩, Or.inr ⟨hQ, hQX⟩]
  have hP₂_inter : P₂ ∈ spNhd hE H P₁ ∩ spNhd hE H P₃ :=
    ⟨⟨hP₂sh, hE.isRegular.le_nhdSubspace_comm.mp hP₁mem.1.2⟩,
     ⟨hP₂sh, hE.isRegular.le_nhdSubspace_comm.mp hP₃mem.1.2⟩⟩
  have h1_inter : 1 ≤ (spNhd hE H P₁ ∩ spNhd hE H P₃).ncard :=
    (Set.ncard_singleton P₂).symm.trans_le
      (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hP₂_inter) (Set.toFinite _))
  have h7_le : 7 ≤ (spNhd hE H P₁ ∪ spNhd hE H P₃).ncard :=
    hsh7 ▸ Set.ncard_le_ncard hsub_13 (Set.toFinite _)
  have hle4 : ∀ T ∈ sh, (spNhd hE H T).ncard ≤ 4 := fun T hT ↦ by
    have h := h3or4 T hT; change (spNhd hE H T).ncard = 3 ∨ (spNhd hE H T).ncard = 4 at h; omega
  have hP₁_le4 := hle4 P₁ hP₁mem.1.1; have hP₃_le4 := hle4 P₃ hP₃mem.1.1
  have hun13 := Set.ncard_union_add_ncard_inter (spNhd hE H P₁) (spNhd hE H P₃)
  have hA1_4 : (spNhd hE H P₁).ncard = 4 := by omega
  have hA3_4 : (spNhd hE H P₃).ncard = 4 := by omega
  have h13_inter_eq : spNhd hE H P₁ ∩ spNhd hE H P₃ = {P₂} :=
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hP₂_inter)
      (by rw [Set.ncard_singleton]; omega) (Set.toFinite _)).symm
  have hsh_eq_13 : sh = spNhd hE H P₁ ∪ spNhd hE H P₃ :=
    Set.Subset.antisymm hsub_13 (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
  have hdiff2_of : ∀ {T R : Vertex (ZMod 2) W},
      ({T, R} : Set _) ⊆ spNhd hE H T → T ≠ R → (spNhd hE H T).ncard = 4 →
      (spNhd hE H T \ {T, R}).ncard = 2 := fun {T R} hsub hne h4 ↦ by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [Set.ncard_pair hne, h4] at hsum; omega
  have hdiff_1 : (spNhd hE H P₁ \ {P₁, P₂}).ncard = 2 := hdiff2_of (by
    rintro Z (rfl | rfl); exacts [⟨hP₁mem.1.1, hE.isRegular.le_nhdSubspace_self _⟩, hP₂_inter.1])
    hP₁₂ hA1_4
  have hdiff_3 : (spNhd hE H P₃ \ {P₂, P₃}).ncard = 2 := by
    rw [Set.pair_comm]; exact hdiff2_of (by
      rintro Z (rfl | rfl)
      exacts [⟨hP₃mem.1.1, hE.isRegular.le_nhdSubspace_self _⟩, hP₂_inter.2])
      hP₃₂ hA3_4
  obtain ⟨P₅, P₆, hP₅₆, hA1_eq⟩ := Set.ncard_eq_two.mp hdiff_1
  obtain ⟨P₄', P₇', hP₄₇', hA3_eq⟩ := Set.ncard_eq_two.mp hdiff_3
  have hP₅mem : P₅ ∈ spNhd hE H P₁ \ {P₁, P₂} := hA1_eq ▸ Set.mem_insert _ _
  have hP₆mem : P₆ ∈ spNhd hE H P₁ \ {P₁, P₂} := hA1_eq ▸ Set.mem_insert_of_mem _ rfl
  have hnot3 : ∀ {Q : Vertex (ZMod 2) W}, Q ∈ spNhd hE H P₁ \ {P₁, P₂} → ¬ Q.1 ≤ nhd P₃ :=
    fun {Q} hQ h ↦ hQ.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
      (Set.mem_singleton_iff.mp
      (h13_inter_eq ▸ (⟨hQ.1, ⟨hQ.1.1, h⟩⟩ : Q ∈ spNhd hE H P₁ ∩ spNhd hE H P₃)))))
  have hn53 := hnot3 hP₅mem; have hn63 := hnot3 hP₆mem
  obtain ⟨P₄, hP₄sh, hP₄₃, hP₄_3, h54, -, huniq35⟩ :=
    hyperplaneSpecialPts_inter_eq_one hW hE hH hP₃mem.1.1 hP₅mem.1.1 hn53
  obtain ⟨P₇, hP₇sh, hP₇₃, hP₇_3, h67, -, huniq36⟩ :=
    hyperplaneSpecialPts_inter_eq_one hW hE hH hP₃mem.1.1 hP₆mem.1.1 hn63
  have hne2_of : ∀ {Q R : Vertex (ZMod 2) W}, Q ∈ spNhd hE H P₁ \ {P₁, P₂} →
      ¬ Q.1 ≤ nhd P₃ → Q.1 ≤ nhd R → R ≠ P₂ := fun {Q R} hQ hn3 hQR h ↦ by
    have hm : Q ∈ spNhd hE H P₂ \ {P₂} :=
      ⟨⟨hQ.1.1, h ▸ hQR⟩, fun heq ↦ hQ.2 (Set.mem_insert_of_mem _ heq)⟩
    rw [hP₂_eq] at hm; rcases hm with h1 | h3
    exacts [hQ.2 (h1 ▸ Set.mem_insert _ _), hn3 (h3 ▸ hE.isRegular.le_nhdSubspace_self _)]
  have hP₄₂ := hne2_of hP₅mem hn53 h54; have hP₇₂ := hne2_of hP₆mem hn63 h67
  have hmem_A3 : ∀ {R : Vertex (ZMod 2) W}, R ∈ sh → R.1 ≤ nhd P₃ → R ≠ P₂ → R ≠ P₃ →
      R ∈ ({P₄', P₇'} : Set _) := fun hRsh hR3 hR2 hR3' ↦ by
    rw [← hA3_eq]; exact ⟨⟨hRsh, hR3⟩, fun h ↦ h.elim hR2 hR3'⟩
  have hP₄_A3 := hmem_A3 hP₄sh hP₄_3 hP₄₂ hP₄₃
  have hP₇_A3 := hmem_A3 hP₇sh hP₇_3 hP₇₂ hP₇₃
  have hP₄₇ : P₄ ≠ P₇ := l4_distinct_47 hW hE hH hnot h3or4 hP₁₃ hP₅₆ hP₄₇' hn53 hn63
    hP₂_eq h13_inter_eq hsh_eq_13 hA1_eq hA3_eq huniq35 huniq36 hP₄_A3
  have hA3_47 : spNhd hE H P₃ \ {P₂, P₃} = {P₄, P₇} := hA3_eq.trans
    (Set.eq_of_subset_of_ncard_le (by rintro Z (h | h); exacts [h ▸ hP₄_A3, h ▸ hP₇_A3])
      (by rw [Set.ncard_pair hP₄₇, Set.ncard_pair hP₄₇']) (Set.toFinite _)).symm
  obtain ⟨hnot_both, hone_col⟩ := l4_one_collinear hW hE hH hP₄₇ h54 h67 hn53 hn63
    huniq36 hP₂_eq h13_inter_eq hsh_eq_13 hA1_eq hA3_47
  let P : Fin 7 → Vertex (ZMod 2) W := ![P₁, P₂, P₃, P₄, P₅, P₆, P₇]
  have hPsh : ∀ Q, Q ∈ sh ↔ ∃ i, P i = Q := fun Q ↦ by
    constructor
    · intro hQ; rcases (show Q ∈ spNhd hE H P₁ ∪ spNhd hE H P₃ from hsh_eq_13 ▸ hQ) with hQ1 | hQ3
      · by_cases h12 : Q ∈ ({P₁, P₂} : Set _)
        · rcases h12 with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
        · have hm : Q ∈ spNhd hE H P₁ \ {P₁, P₂} := ⟨hQ1, h12⟩
          rw [hA1_eq] at hm; rcases hm with rfl | rfl; exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
      · by_cases h23 : Q ∈ ({P₂, P₃} : Set _)
        · rcases h23 with rfl | rfl; exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
        · have hm : Q ∈ spNhd hE H P₃ \ {P₂, P₃} := ⟨hQ3, h23⟩
          rw [hA3_47] at hm; rcases hm with rfl | rfl; exacts [⟨3, rfl⟩, ⟨6, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i
      exacts [hP₁mem.1.1, hP₂sh, hP₃mem.1.1, hP₄sh, hP₅mem.1.1, hP₆mem.1.1, hP₇sh]
  have hPinj : Function.Injective P := by
    have : Finite sh := Set.toFinite sh
    have : Fintype sh := Fintype.ofFinite sh
    have hcard_sh : Fintype.card sh = 7 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsh7]
    let f : Fin 7 → sh := fun i ↦ ⟨P i, (hPsh (P i)).mpr ⟨i, rfl⟩⟩
    have hsurj : Function.Surjective f := fun Q ↦ by
      obtain ⟨i, hi⟩ := (hPsh Q.1).mp Q.2; exact ⟨i, Subtype.ext hi⟩
    exact fun i j h ↦ ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hsurj, by simp [hcard_sh]⟩).1 (Subtype.ext h)
  have hA2_idx : ∀ j : Fin 7, (P j).1 ≤ nhd (P 1) ↔ j = 0 ∨ j = 1 ∨ j = 2 := fun j ↦
    ⟨fun h2 ↦ by
      by_cases hq : P j = P₂
      · exact Or.inr (Or.inl (hPinj hq))
      · have hm : P j ∈ spNhd hE H P₂ \ {P₂} := ⟨⟨(hPsh _).mpr ⟨j, rfl⟩, h2⟩, hq⟩
        rw [hP₂_eq] at hm; exact hm.elim (fun h ↦ Or.inl (hPinj h))
          (fun h ↦ Or.inr (Or.inr (hPinj h))),
     by rintro (rfl | rfl | rfl)
        exacts [hP₁mem.1.2, hE.isRegular.le_nhdSubspace_self _, hP₃mem.1.2]⟩
  have hA1_idx : ∀ j : Fin 7, (P j).1 ≤ nhd (P 0) ↔ j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 := fun j ↦
    ⟨fun h1 ↦ by
      by_cases h12 : P j ∈ ({P₁, P₂} : Set _)
      · exact h12.elim (fun h ↦ Or.inl (hPinj h)) (fun h ↦ Or.inr (Or.inl (hPinj h)))
      · have hm : P j ∈ spNhd hE H P₁ \ {P₁, P₂} := ⟨⟨(hPsh _).mpr ⟨j, rfl⟩, h1⟩, h12⟩
        rw [hA1_eq] at hm; exact hm.elim (fun h ↦ Or.inr (Or.inr (Or.inl (hPinj h))))
          (fun h ↦ Or.inr (Or.inr (Or.inr (hPinj h)))),
     by rintro (rfl | rfl | rfl | rfl)
        exacts [hE.isRegular.le_nhdSubspace_self _, hP₂_inter.1.2, hP₅mem.1.2, hP₆mem.1.2]⟩
  have hA3_idx : ∀ j : Fin 7, (P j).1 ≤ nhd (P 2) ↔ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6 := fun j ↦
    ⟨fun h3 ↦ by
      by_cases h23 : P j ∈ ({P₂, P₃} : Set _)
      · exact h23.elim (fun h ↦ Or.inl (hPinj h)) (fun h ↦ Or.inr (Or.inl (hPinj h)))
      · have hm : P j ∈ spNhd hE H P₃ \ {P₂, P₃} := ⟨⟨(hPsh _).mpr ⟨j, rfl⟩, h3⟩, h23⟩
        rw [hA3_47] at hm; exact hm.elim (fun h ↦ Or.inr (Or.inr (Or.inl (hPinj h))))
          (fun h ↦ Or.inr (Or.inr (Or.inr (hPinj h)))),
     by rintro (rfl | rfl | rfl | rfl)
        exacts [hP₂_inter.2.2, hE.isRegular.le_nhdSubspace_self _, hP₄_3, hP₇_3]⟩
  rcases hone_col with h6 | h7
  · let σ : Fin 7 → Fin 7 := ![2, 1, 0, 4, 3, 6, 5]
    let P' : Fin 7 → Vertex (ZMod 2) W := P ∘ σ
    have hP'inj : Function.Injective P' := hPinj.comp (by decide : Function.Injective σ)
    have hP'sh : ∀ Q, Q ∈ sh ↔ ∃ i, P' i = Q := fun Q ↦ by
      rw [hPsh]; exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, by
        rw [← hi]; change P (σ (σ i)) = P i; rw [show σ (σ i) = i by fin_cases i <;> decide]⟩,
        fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩⟩
    refine l4_oriented hW hE hH P' hP'inj hP'sh ?_ ?_ ?_ h54 h67 (fun h ↦ hnot_both ⟨h6, h⟩) h6
    · intro i; rw [show P' 1 = P 1 from rfl, show P' i = P (σ i) from rfl, hA2_idx (σ i)]
      fin_cases i <;> decide
    · intro i; rw [show P' 0 = P 2 from rfl, show P' i = P (σ i) from rfl, hA3_idx (σ i)]
      fin_cases i <;> decide
    · intro i; rw [show P' 2 = P 0 from rfl, show P' i = P (σ i) from rfl, hA1_idx (σ i)]
      fin_cases i <;> decide
  · exact l4_oriented hW hE hH P hPinj hPsh hA2_idx hA1_idx hA3_idx
      (hE.isRegular.le_nhdSubspace_comm.mp h54) (hE.isRegular.le_nhdSubspace_comm.mp h67)
      (fun h ↦ hnot_both ⟨h, h7⟩) h7

end LemmaL4

end Papers.arxiv_2405_13230
