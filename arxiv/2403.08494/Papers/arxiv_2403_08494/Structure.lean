module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import Papers.arxiv_2403_08494.SmallSupport
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Global Structure Decomposition of Group-Graded Lie Superalgebras

This module formalizes the main global decomposition result (`\label{teo4}`) in Section 3 of
Antonio J. Calderón Martín and José M. Sánchez Delgado, *On the Structure of Graded Lie
Superalgebras* (`arXiv:2403.08494v1`, `main.tex`), proving that any
centerless symmetric group-graded Lie superalgebra of maximal length and `Σ_G`-multiplicativity
satisfying `𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]` decomposes as the internal direct sum
`L = (⨁_{k ∈ K} I_k) ⊕ (⨁_{q ∈ Q} I_q)` of gr-simple graded ideals `I_k` with connected
`G`-supports and pairwise commuting non-gr-simple small-support graded ideals `I_q` of types
(2)–(4).

## Main declarations

- `Papers.arxiv_2403_08494.support_subGroupGrading_connIdeal_eq`: identifies the induced
  `G`-support of `connIdeal ℒ 𝔏 g` with `connClass (support 𝔏) g`.
- `Papers.arxiv_2403_08494.exists_grSimple_and_smallSupport_decomposition`: global internal
  direct-sum decomposition `L = (⨁_{k ∈ K} I_k) ⊕ (⨁_{q ∈ Q} I_q)` (`\label{teo4}`).

## Source correspondence

- `main.tex`, Section 3 (lines 1420–1507): `\label{teo4}`.
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### Induced properties on connected-component graded ideals `I_{[g]}` -/

section ComponentInfMem

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- If `h ∈ connClass (support 𝔏) g`, then `(connIdeal ℒ 𝔏 g) ⊓ 𝔏 h = 𝔏 h`. -/
private lemma connIdeal_inf_piece_of_mem {g h : G} (hmem : h ∈ connClass (support 𝔏) g) :
    connIdeal ℒ 𝔏 g ⊓ 𝔏 h = 𝔏 h :=
  inf_of_le_right (le_sup_of_le_right (le_iSup₂_of_le h hmem le_rfl))

end ComponentInfMem

section ComponentPieces

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]
variable [IsGroupGraded ℒ 𝔏]

/-- If `h ≠ 1` and `h ∉ connClass (support 𝔏) g`, then `(connIdeal ℒ 𝔏 g) ⊓ 𝔏 h = ⊥`. -/
private lemma connIdeal_inf_piece_of_notMem {g h : G} (hh1 : h ≠ 1)
    (hnot : h ∉ connClass (support 𝔏) g) :
    connIdeal ℒ 𝔏 g ⊓ 𝔏 h = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hxI, hxh⟩
  rcases Submodule.mem_sup.mp hxI with ⟨a, ha, b, hb, hab⟩
  have ha1 : a ∈ 𝔏 1 := connOneSubmodule_le_one ℒ 𝔏 g ha
  have hb0 : (DirectSum.decompose 𝔏 b h : L) = 0 := by
    let kerH : Submodule K L :=
      { carrier := {z : L | (DirectSum.decompose 𝔏 z h : L) = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by simp_all [DirectSum.decompose_add]
        smul_mem' := fun r z hz ↦ by
          change (DirectSum.decompose 𝔏 (r • z) h : L) = 0
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, hz, smul_zero] }
    have hle : connSupportSubmodule 𝔏 g ≤ kerH := by
      refine iSup₂_le fun g' hg' z hz ↦ ?_
      have hne : g' ≠ h := fun heq ↦ hnot (heq ▸ hg')
      exact DirectSum.decompose_of_mem_ne 𝔏 hz hne
    exact hle hb
  have hdec := congrArg (fun z : L ↦ (DirectSum.decompose 𝔏 z h : L)) hab.symm
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_same 𝔏 hxh,
    DirectSum.decompose_of_mem_ne 𝔏 ha1 hh1.symm, hb0, add_zero] at hdec
  exact hdec

/-- The `1`-piece `(connIdeal ℒ 𝔏 g) ⊓ 𝔏 1` equals `connOneSubmodule ℒ 𝔏 g`. -/
private lemma connIdeal_inf_one_eq (g : G) :
    connIdeal ℒ 𝔏 g ⊓ 𝔏 1 = connOneSubmodule ℒ 𝔏 g := by
  refine le_antisymm ?_ (le_inf le_sup_left (connOneSubmodule_le_one ℒ 𝔏 g))
  rintro x ⟨hxI, hx1⟩
  rcases Submodule.mem_sup.mp hxI with ⟨a, ha, b, hb, hab⟩
  have ha1 : a ∈ 𝔏 1 := connOneSubmodule_le_one ℒ 𝔏 g ha
  have h1not : (1 : G) ∉ connClass (support 𝔏) g := fun h1 ↦ h1.2.1.1 rfl
  have hb0 : (DirectSum.decompose 𝔏 b 1 : L) = 0 := by
    let ker1 : Submodule K L :=
      { carrier := {z : L | (DirectSum.decompose 𝔏 z 1 : L) = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by simp_all [DirectSum.decompose_add]
        smul_mem' := fun r z hz ↦ by
          change (DirectSum.decompose 𝔏 (r • z) 1 : L) = 0
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, hz, smul_zero] }
    have hle : connSupportSubmodule 𝔏 g ≤ ker1 := by
      refine iSup₂_le fun g' hg' z hz ↦ ?_
      have hne : g' ≠ 1 := fun heq ↦ h1not (heq ▸ hg')
      exact DirectSum.decompose_of_mem_ne 𝔏 hz hne
    exact hle hb
  have hdec := congrArg (fun z : L ↦ (DirectSum.decompose 𝔏 z 1 : L)) hab.symm
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_same 𝔏 hx1,
    DirectSum.decompose_of_mem_same 𝔏 ha1, hb0, add_zero] at hdec
  exact hdec ▸ ha

/-- The induced `G`-support of `connIdeal ℒ 𝔏 g` equals `connClass (support 𝔏) g`. -/
theorem support_subGroupGrading_connIdeal_eq (g : G) :
    support (subGroupGrading 𝔏 (connIdeal ℒ 𝔏 g)) = connClass (support 𝔏) g := by
  ext h
  rw [mem_support_subGroupGrading_iff, mem_connClass_iff]
  constructor
  · rintro ⟨hh1, hne⟩
    by_contra hnot
    exact hne (connIdeal_inf_piece_of_notMem ℒ 𝔏 hh1 hnot)
  · intro hconn
    have hh_sup : h ∈ support 𝔏 := hconn.2.1
    rw [connIdeal_inf_piece_of_mem ℒ 𝔏 hconn]
    exact ⟨hh_sup.1, hh_sup.2⟩

/-- The induced parity-`i` support of `connIdeal ℒ 𝔏 g` equals
`connClass (support 𝔏) g ∩ paritySupport ℒ 𝔏 i`. -/
private lemma paritySupport_subGroupGrading_connIdeal_eq (g : G) (i : ZMod 2) :
    paritySupport (Superalgebra.subGrading ℒ (connIdeal ℒ 𝔏 g))
        (subGroupGrading 𝔏 (connIdeal ℒ 𝔏 g)) i =
      connClass (support 𝔏) g ∩ paritySupport ℒ 𝔏 i := by
  ext h
  rw [mem_paritySupport_subGroupGrading_iff, Set.mem_inter_iff, mem_connClass_iff,
    mem_paritySupport_iff]
  constructor
  · rintro ⟨hh1, hne⟩
    by_cases hconn : IsConnected (support 𝔏) g h
    · rw [connIdeal_inf_piece_of_mem ℒ 𝔏 hconn] at hne
      exact ⟨hconn, hh1, hne⟩
    · rw [connIdeal_inf_piece_of_notMem ℒ 𝔏 hh1 hconn, bot_inf_eq] at hne
      exact (hne rfl).elim
  · rintro ⟨hconn, hh1, hne⟩
    rw [connIdeal_inf_piece_of_mem ℒ 𝔏 hconn]
    exact ⟨hh1, hne⟩

/-- Mapping `bracketSubmodule` of induced subspaces on a graded subalgebra `S` under `S.subtype`
equals `bracketSubmodule` of the mapped subspaces in `L`. -/
private lemma map_subtype_bracketSubmodule {S : Submodule K L}
    (hS_Z : Superalgebra.IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, LieSuperalgebra.bracket ℒ x y ∈ S)
    (A B : Submodule K ↥S) :
    let _ := Superalgebra.decompositionSubGrading ℒ hS_Z
    let _ := LieSuperalgebra.subalgebra ℒ hS_Z hbr
    (bracketSubmodule (Superalgebra.subGrading ℒ S) A B).map S.subtype =
      bracketSubmodule ℒ (A.map S.subtype) (B.map S.subtype) := by
  let _ := Superalgebra.decompositionSubGrading ℒ hS_Z
  let _ := LieSuperalgebra.subalgebra ℒ hS_Z hbr
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff]
    intro a ha b hb
    change LieSuperalgebra.bracket ℒ (a : L) (b : L) ∈
      bracketSubmodule ℒ (A.map S.subtype) (B.map S.subtype)
    exact bracket_mem_bracketSubmodule ℒ
      (Submodule.mem_map.mpr ⟨a, ha, rfl⟩) (Submodule.mem_map.mpr ⟨b, hb, rfl⟩)
  · rw [bracketSubmodule_le_iff]
    intro x hx y hy
    rcases Submodule.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨b, hb, rfl⟩
    refine Submodule.mem_map.mpr
      ⟨(LieSuperalgebra.subalgebra ℒ hS_Z hbr).bracket a b,
        bracket_mem_bracketSubmodule (Superalgebra.subGrading ℒ S) ha hb, ?_⟩
    exact LieSuperalgebra.coe_subalgebra_bracket ℒ hS_Z hbr a b

end ComponentPieces

section ConnClassConnected

variable {G : Type*} [CommGroup G] {S : Set G}

/-- Every element of `connClass S g` is `connClass S g`-connected to every other element of
`connClass S g` when `S` is closed under inversion. -/
private lemma isConnected_connClass_of_mem (hinv : ∀ x ∈ S, x⁻¹ ∈ S)
    {g h₁ h₂ : G} (hh₁ : h₁ ∈ connClass S g) (hh₂ : h₂ ∈ connClass S g) :
    IsConnected (connClass S g) h₁ h₂ := by
  have hconn12 : IsConnected S h₁ h₂ :=
    isConnected_trans hinv (isConnected_symm hinv hh₁) hh₂
  rcases hconn12 with ⟨_, _, gs, hne_gs, hmem_gs, hhead_gs, hpref_gs, hprod_gs⟩
  have hprod_sup : gs.prod ∈ S := by
    rcases hprod_gs with hp | hp
    · exact hp ▸ hh₂.2.1
    · exact hp ▸ hinv h₂ hh₂.2.1
  have hall_step : ∀ k : ℕ, 1 ≤ k → k ≤ gs.length →
      (gs.take k).prod ∈ connClass S g ∧
        (∀ hlt : k - 1 < gs.length, gs[k - 1]'hlt ∈ connClass S g) := by
    intro k hk1 hklen
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        cases gs with
        | nil => exact absurd rfl hne_gs
        | cons a t =>
          have ha : a = h₁ := by simpa using hhead_gs
          subst a
          exact ⟨by simpa using hh₁, fun _ ↦ hh₁⟩
      · obtain ⟨hm_in, _⟩ := ih (by omega) (by omega)
        have htake_succ : (gs.take (m + 1)).prod = (gs.take m).prod * gs[m] := by
          rw [List.take_succ_eq_append_getElem (by omega), List.prod_append, List.prod_singleton]
        have hgm_sup : gs[m] ∈ S := hmem_gs gs[m] (List.getElem_mem _)
        have hnext_sup : (gs.take (m + 1)).prod ∈ S := by
          by_cases hmeq : m + 1 = gs.length
          · rw [hmeq, List.take_length]; exact hprod_sup
          · exact hpref_gs (m + 1) (by omega) (by omega)
        rw [htake_succ] at hnext_sup ⊢
        obtain ⟨hgm_cls, hnext_cls⟩ := connClass_closed hinv hm_in hgm_sup hnext_sup
        exact ⟨hnext_cls, fun _ ↦ hgm_cls⟩
  refine ⟨hh₁, hh₂, gs, hne_gs, ?_, hhead_gs, ?_, hprod_gs⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hstep := (hall_step (i + 1) (by omega) (by omega)).2
    simpa using hstep hi
  · intro k hk1 hklen
    exact (hall_step k hk1 hklen.le).1

end ConnClassConnected

section ComponentProperties

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]
variable [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]

/-- The connected-component ideal `connIdeal ℒ 𝔏 g` inherits `IsSymmetricSupport`. -/
private lemma isSymmetricSupport_connIdeal (g : G) :
    IsSymmetricSupport (Superalgebra.subGrading ℒ (connIdeal ℒ 𝔏 g))
      (subGroupGrading 𝔏 (connIdeal ℒ 𝔏 g)) := by
  have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
    fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
  refine ⟨fun i h hh ↦ ?_⟩
  rw [paritySupport_subGroupGrading_connIdeal_eq] at hh ⊢
  exact ⟨inv_mem_connClass hinv hh.1, IsSymmetricSupport.inv_mem_paritySupport hh.2⟩

/-- The connected-component ideal `connIdeal ℒ 𝔏 g` inherits `IsSupportMultiplicative`. -/
private lemma isSupportMultiplicative_connIdeal [IsSupportMultiplicative ℒ 𝔏] (g : G) :
    let hI := isGradedIdeal_connIdeal ℒ 𝔏 g
    let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
    let hbr : ∀ x ∈ connIdeal ℒ 𝔏 g, ∀ y ∈ connIdeal ℒ 𝔏 g,
        LieSuperalgebra.bracket ℒ x y ∈ connIdeal ℒ 𝔏 g :=
      fun _ hx y _ ↦ hI.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
    IsSupportMultiplicative (Superalgebra.subGrading ℒ (connIdeal ℒ 𝔏 g))
      (subGroupGrading 𝔏 (connIdeal ℒ 𝔏 g)) := by
  let I := connIdeal ℒ 𝔏 g
  let hI := isGradedIdeal_connIdeal ℒ 𝔏 g
  let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
  let hbr : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
    fun _ hx y _ ↦ hI.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
  refine ⟨fun i j h₁ h₂ hh₁ hh₂ hmul hbot ↦ ?_⟩
  have hh₁' : h₁ ∈ connClass (support 𝔏) g ∧ h₁ ∈ paritySupport ℒ 𝔏 i := by
    rwa [paritySupport_subGroupGrading_connIdeal_eq] at hh₁
  have hh₂' : h₂ ∈ connClass (support 𝔏) g ∧ h₂ ∈ paritySupport ℒ 𝔏 j := by
    rwa [paritySupport_subGroupGrading_connIdeal_eq] at hh₂
  have hmul' : h₁ * h₂ ∈ connClass (support 𝔏) g := by
    rwa [support_subGroupGrading_connIdeal_eq] at hmul
  apply IsSupportMultiplicative.bracket_ne_bot hh₁'.2 hh₂'.2 hmul'.2.1
  have hmap : (bracketSubmodule (Superalgebra.subGrading ℒ I)
      (subGroupGrading 𝔏 I h₁ ⊓ Superalgebra.subGrading ℒ I i)
      (subGroupGrading 𝔏 I h₂ ⊓ Superalgebra.subGrading ℒ I j)).map I.subtype =
      bracketSubmodule ℒ
        ((subGroupGrading 𝔏 I h₁ ⊓ Superalgebra.subGrading ℒ I i).map I.subtype)
        ((subGroupGrading 𝔏 I h₂ ⊓ Superalgebra.subGrading ℒ I j).map I.subtype) :=
    map_subtype_bracketSubmodule ℒ hI.isGradedSubmodule hbr _ _
  change bracketSubmodule (Superalgebra.subGrading ℒ I)
    (subGroupGrading 𝔏 I h₁ ⊓ Superalgebra.subGrading ℒ I i)
    (subGroupGrading 𝔏 I h₂ ⊓ Superalgebra.subGrading ℒ I j) = ⊥ at hbot
  rw [hbot, Submodule.map_bot] at hmap
  have hp₁ : (subGroupGrading 𝔏 I h₁ ⊓ Superalgebra.subGrading ℒ I i).map I.subtype =
      𝔏 h₁ ⊓ ℒ i := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hxG, hxZ⟩, rfl⟩; exact ⟨hxG, hxZ⟩
    · intro x ⟨hxG, hxZ⟩
      have hxI : x ∈ I := (le_sup_of_le_right (le_iSup₂_of_le h₁ hh₁'.1 le_rfl) : 𝔏 h₁ ≤ I) hxG
      exact Submodule.mem_map.mpr ⟨⟨x, hxI⟩, ⟨hxG, hxZ⟩, rfl⟩
  have hp₂ : (subGroupGrading 𝔏 I h₂ ⊓ Superalgebra.subGrading ℒ I j).map I.subtype =
      𝔏 h₂ ⊓ ℒ j := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hxG, hxZ⟩, rfl⟩; exact ⟨hxG, hxZ⟩
    · intro x ⟨hxG, hxZ⟩
      have hxI : x ∈ I := (le_sup_of_le_right (le_iSup₂_of_le h₂ hh₂'.1 le_rfl) : 𝔏 h₂ ≤ I) hxG
      exact Submodule.mem_map.mpr ⟨⟨x, hxI⟩, ⟨hxG, hxZ⟩, rfl⟩
  rw [hp₁, hp₂] at hmap
  exact hmap.symm

/-- On `I := connIdeal ℒ 𝔏 g`, the identity component `subGroupGrading 𝔏 I 1` equals
`supportOneSubmodule (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I)`. -/
private lemma subGroupGrading_one_eq_supportOneSubmodule_connIdeal (g : G) :
    let hI := isGradedIdeal_connIdeal ℒ 𝔏 g
    let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
    let hbr : ∀ x ∈ connIdeal ℒ 𝔏 g, ∀ y ∈ connIdeal ℒ 𝔏 g,
        LieSuperalgebra.bracket ℒ x y ∈ connIdeal ℒ 𝔏 g :=
      fun _ hx y _ ↦ hI.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
    subGroupGrading 𝔏 (connIdeal ℒ 𝔏 g) 1 =
      supportOneSubmodule (Superalgebra.subGrading ℒ (connIdeal ℒ 𝔏 g))
        (subGroupGrading 𝔏 (connIdeal ℒ 𝔏 g)) := by
  let I := connIdeal ℒ 𝔏 g
  let hI := isGradedIdeal_connIdeal ℒ 𝔏 g
  let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
  let hbr : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
    fun _ hx y _ ↦ hI.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
  have _ : IsGroupGraded (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I) :=
    isGroupGraded_subalgebra ℒ 𝔏 hI.isGradedSubmodule hbr
  have hinv : ∀ x ∈ support 𝔏, x⁻¹ ∈ support 𝔏 :=
    fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx
  apply Submodule.map_injective_of_injective I.injective_subtype
  have hlhs : (subGroupGrading 𝔏 I 1).map I.subtype = connOneSubmodule ℒ 𝔏 g := by
    rw [← connIdeal_inf_one_eq ℒ 𝔏 g]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx1, rfl⟩; exact ⟨x.2, hx1⟩
    · rintro x ⟨hxI, hx1⟩; exact Submodule.mem_map.mpr ⟨⟨x, hxI⟩, hx1, rfl⟩
  have hrhs : (supportOneSubmodule (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I)).map
      I.subtype = connOneSubmodule ℒ 𝔏 g := by
    rw [supportOneSubmodule_def, Submodule.map_iSup,
      support_subGroupGrading_connIdeal_eq ℒ 𝔏 g, connOneSubmodule_def]
    refine le_antisymm (iSup_le fun h ↦ ?_) (iSup₂_le fun h hh ↦ ?_)
    · rw [Submodule.map_iSup]
      refine iSup_le fun hh ↦ ?_
      rw [map_subtype_bracketSubmodule ℒ hI.isGradedSubmodule hbr]
      have hp₁ : (subGroupGrading 𝔏 I h).map I.subtype ≤ 𝔏 h := by
        rintro _ ⟨x, hx, rfl⟩; exact hx
      have hp₂ : (subGroupGrading 𝔏 I h⁻¹).map I.subtype ≤ 𝔏 h⁻¹ := by
        rintro _ ⟨x, hx, rfl⟩; exact hx
      exact (bracketSubmodule_mono ℒ hp₁ hp₂).trans (le_iSup₂_of_le h hh le_rfl)
    · refine le_iSup_of_le h ?_
      rw [Submodule.map_iSup]
      refine le_iSup_of_le hh ?_
      rw [map_subtype_bracketSubmodule ℒ hI.isGradedSubmodule hbr]
      have hle_h : 𝔏 h ≤ I := le_sup_of_le_right (le_iSup₂_of_le h hh le_rfl)
      have hle_hi : 𝔏 h⁻¹ ≤ I :=
        le_sup_of_le_right (le_iSup₂_of_le h⁻¹ (inv_mem_connClass hinv hh) le_rfl)
      have hp₁ : 𝔏 h ≤ (subGroupGrading 𝔏 I h).map I.subtype := fun x hx ↦
        Submodule.mem_map.mpr ⟨⟨x, hle_h hx⟩, hx, rfl⟩
      have hp₂ : 𝔏 h⁻¹ ≤ (subGroupGrading 𝔏 I h⁻¹).map I.subtype := fun x hx ↦
        Submodule.mem_map.mpr ⟨⟨x, hle_hi hx⟩, hx, rfl⟩
      exact bracketSubmodule_mono ℒ hp₁ hp₂
  rw [hlhs, hrhs]

end ComponentProperties

/-! ### Pushing gr-simplicity and connected supports along `map subtype` -/

section SubtypeTransfer

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L] [CommGroup G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)

/-- Any graded subalgebra `S ≤ L` inherits `IsMaximalLength` when `(L, ℒ, 𝔏)` has maximal length. -/
private lemma isMaximalLength_subalgebra [IsMaximalLength ℒ 𝔏] {S : Submodule K L} :
    IsMaximalLength (Superalgebra.subGrading ℒ S) (subGroupGrading 𝔏 S) := by
  refine ⟨fun h hh i ↦ ?_, fun h hh i ↦ ?_⟩
  · have hh_sup : h ∈ support 𝔏 := by
      rw [mem_support_subGroupGrading_iff] at hh
      exact ⟨hh.1, fun hb ↦ hh.2 (by rw [hb, inf_bot_eq])⟩
    have _ : Module.Finite K ↥(𝔏 h ⊓ ℒ i) := IsMaximalLength.finite_piece (ℒ := ℒ) hh_sup i
    let f : ↥(subGroupGrading 𝔏 S h ⊓ Superalgebra.subGrading ℒ S i) →ₗ[K] ↥(𝔏 h ⊓ ℒ i) :=
      { toFun := fun x ↦ ⟨(x.1 : L), x.2.1, x.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥(𝔏 h ⊓ ℒ i) ↦ (z : L)) hxy))
    exact Module.Finite.of_injective f hinj
  · have hh_sup : h ∈ support 𝔏 := by
      rw [mem_support_subGroupGrading_iff] at hh
      exact ⟨hh.1, fun hb ↦ hh.2 (by rw [hb, inf_bot_eq])⟩
    have _ : Module.Finite K ↥(𝔏 h ⊓ ℒ i) := IsMaximalLength.finite_piece (ℒ := ℒ) hh_sup i
    let f : ↥(subGroupGrading 𝔏 S h ⊓ Superalgebra.subGrading ℒ S i) →ₗ[K] ↥(𝔏 h ⊓ ℒ i) :=
      { toFun := fun x ↦ ⟨(x.1 : L), x.2.1, x.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥(𝔏 h ⊓ ℒ i) ↦ (z : L)) hxy))
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans
      (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hh_sup i)

end SubtypeTransfer

section SubtypeGrSimple

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]

/-- If `M` is a graded ideal of a graded ideal `I` of `L` such that `M' := M.map I.subtype` is a
graded ideal of `L`, then `IsGrSimple` transfers from `M` (under the grading induced from `I`) to
`M'` (under the grading induced from `L`). -/
private lemma isGrSimple_map_subtype {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {M : Submodule K ↥I}
    (hM : let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
          let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
          let hbrI : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
            fun _ hx y _ ↦ hI.bracket_mem_right hx y
          let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbrI
          IsGradedIdeal (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I) M)
    (hM' : IsGradedIdeal ℒ 𝔏 (M.map I.subtype))
    (hsimple : let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
               let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
               let hbrI : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
                 fun _ hx y _ ↦ hI.bracket_mem_right hx y
               let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbrI
               let _ := Superalgebra.decompositionSubGrading
                 (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule
               let _ := decompositionSubGroupGrading (subGroupGrading 𝔏 I) hM.isHomogeneous
               let hbrM : ∀ x ∈ M, ∀ y ∈ M,
                   (LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbrI).bracket x y ∈ M :=
                 fun _ hx y _ ↦ hM.bracket_mem_right hx y
               let _ := LieSuperalgebra.subalgebra
                 (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule hbrM
               IsGrSimple (Superalgebra.subGrading (Superalgebra.subGrading ℒ I) M)
                 (subGroupGrading (subGroupGrading 𝔏 I) M)) :
    let _ := Superalgebra.decompositionSubGrading ℒ hM'.isGradedSubmodule
    let _ := decompositionSubGroupGrading 𝔏 hM'.isHomogeneous
    let hbrM' : ∀ x ∈ M.map I.subtype, ∀ y ∈ M.map I.subtype,
        LieSuperalgebra.bracket ℒ x y ∈ M.map I.subtype :=
      fun _ hx y _ ↦ hM'.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hM'.isGradedSubmodule hbrM'
    IsGrSimple (Superalgebra.subGrading ℒ (M.map I.subtype))
      (subGroupGrading 𝔏 (M.map I.subtype)) := by
  let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
  let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
  let hbrI : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
    fun _ hx y _ ↦ hI.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbrI
  let _ := Superalgebra.decompositionSubGrading
    (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule
  let _ := decompositionSubGroupGrading (subGroupGrading 𝔏 I) hM.isHomogeneous
  let hbrM : ∀ x ∈ M, ∀ y ∈ M,
      (LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbrI).bracket x y ∈ M :=
    fun _ hx y _ ↦ hM.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule hbrM
  let M' := M.map I.subtype
  let _ := Superalgebra.decompositionSubGrading ℒ hM'.isGradedSubmodule
  let _ := decompositionSubGroupGrading 𝔏 hM'.isHomogeneous
  let hbrM' : ∀ x ∈ M', ∀ y ∈ M', LieSuperalgebra.bracket ℒ x y ∈ M' :=
    fun _ hx y _ ↦ hM'.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra ℒ hM'.isGradedSubmodule hbrM'
  let e : ↥M ≃ₗ[K] ↥M' := Submodule.equivMapOfInjective I.subtype I.injective_subtype M
  have he_val : ∀ x : ↥M, ((e x : ↥M') : L) = ((x : ↥I) : L) :=
    fun x ↦ Submodule.coe_equivMapOfInjective_apply I.subtype I.injective_subtype M x
  refine ⟨?_, fun N' hN' ↦ ?_⟩
  · intro hder'
    apply hsimple.1
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hsub : LieSuperalgebra.derivedSubmodule
        (Superalgebra.subGrading (Superalgebra.subGrading ℒ I) M) ≤
        (LieSuperalgebra.derivedSubmodule (Superalgebra.subGrading ℒ M')).comap e.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, b, rfl⟩
      change e ((LieSuperalgebra.subalgebra
        (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule hbrM).bracket a b) ∈
        LieSuperalgebra.derivedSubmodule (Superalgebra.subGrading ℒ M')
      have heq_br : e ((LieSuperalgebra.subalgebra
          (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule hbrM).bracket a b) =
          (LieSuperalgebra.subalgebra ℒ hM'.isGradedSubmodule hbrM').bracket (e a) (e b) := by
        apply Subtype.ext
        rw [he_val]
        change LieSuperalgebra.bracket ℒ ((a : ↥I) : L) ((b : ↥I) : L) =
          LieSuperalgebra.bracket ℒ ((e a : ↥M') : L) ((e b : ↥M') : L)
        rw [he_val, he_val]
      rw [heq_br]
      exact LieSuperalgebra.bracket_mem_derivedSubmodule (Superalgebra.subGrading ℒ M') (e a) (e b)
    have hez : e z = 0 := (Submodule.mem_bot K).mp (hder' ▸ hsub hz)
    exact e.injective (hez.trans (map_zero e).symm)
  · let N : Submodule K ↥M := N'.comap e.toLinearMap
    have hN_ideal : IsGradedIdeal (Superalgebra.subGrading (Superalgebra.subGrading ℒ I) M)
        (subGroupGrading (subGroupGrading 𝔏 I) M) N := by
      refine ⟨fun x hx y ↦ ?_, fun g x hx ↦ ?_, fun i x hx ↦ ?_⟩
      · change e ((LieSuperalgebra.subalgebra
          (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule hbrM).bracket x y) ∈ N'
        have heq_br : e ((LieSuperalgebra.subalgebra
            (Superalgebra.subGrading ℒ I) hM.isGradedSubmodule hbrM).bracket x y) =
            (LieSuperalgebra.subalgebra ℒ hM'.isGradedSubmodule hbrM').bracket (e x) (e y) := by
          apply Subtype.ext
          rw [he_val]
          change LieSuperalgebra.bracket ℒ ((x : ↥I) : L) ((y : ↥I) : L) =
            LieSuperalgebra.bracket ℒ ((e x : ↥M') : L) ((e y : ↥M') : L)
          rw [he_val, he_val]
        rw [heq_br]
        exact hN'.1 (e x) hx (e y)
      · change e (DirectSum.decompose (subGroupGrading (subGroupGrading 𝔏 I) M) x g : ↥M) ∈ N'
        have hcomp : e (DirectSum.decompose (subGroupGrading (subGroupGrading 𝔏 I) M) x g : ↥M) =
            (DirectSum.decompose (subGroupGrading 𝔏 M') (e x) g : ↥M') := by
          apply Subtype.ext
          rw [he_val, coe_decompose_subGroupGrading, coe_decompose_subGroupGrading,
            coe_decompose_subGroupGrading, he_val]
        rw [hcomp]
        exact hN'.isHomogeneous g hx
      · change e (proj (Superalgebra.subGrading (Superalgebra.subGrading ℒ I) M) i x) ∈ N'
        have hcomp : e (proj (Superalgebra.subGrading (Superalgebra.subGrading ℒ I) M) i x) =
            proj (Superalgebra.subGrading ℒ M') i (e x) := by
          apply Subtype.ext
          rw [he_val, Superalgebra.coe_proj_subGrading, Superalgebra.coe_proj_subGrading,
            Superalgebra.coe_proj_subGrading, he_val]
        rw [hcomp]
        exact hN'.isGradedSubmodule i (e x) hx
    rcases hsimple.2 N hN_ideal with hNb | hNt
    · left
      rw [Submodule.eq_bot_iff]
      intro y hy
      have hpre : e.symm y ∈ N := by
        change e (e.symm y) ∈ N'
        simpa using hy
      have h0 : e.symm y = 0 := (Submodule.mem_bot K).mp (hNb ▸ hpre)
      exact e.symm.injective (h0.trans (map_zero e.symm).symm)
    · right
      rw [eq_top_iff]
      intro y _
      have hpre : e.symm y ∈ N := hNt ▸ trivial
      change e (e.symm y) ∈ N' at hpre
      simpa using hpre

end SubtypeGrSimple

section SubtypeSupport

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]

/-- For `M : Submodule K ↥I` satisfying
`M = ⨆ g ∈ idealSupport (subGroupGrading 𝔏 I) M, subGroupGrading 𝔏 I g`, the `G`-support of
`M.map I.subtype` equals `idealSupport (subGroupGrading 𝔏 I) M`. -/
private lemma support_map_subtype_eq_idealSupport {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {M : Submodule K ↥I}
    (hM_eq : M = ⨆ g ∈ idealSupport (subGroupGrading 𝔏 I) M, subGroupGrading 𝔏 I g) :
    support (subGroupGrading 𝔏 (M.map I.subtype)) = idealSupport (subGroupGrading 𝔏 I) M := by
  let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
  ext h
  rw [mem_support_subGroupGrading_iff, mem_idealSupport_iff]
  constructor
  · rintro ⟨_, hne⟩
    obtain ⟨x, ⟨hxM', hxh⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rcases Submodule.mem_map.mp hxM' with ⟨y, hyM, rfl⟩
    have hyh : y ∈ subGroupGrading 𝔏 I h := hxh
    by_contra hnot
    let kerH : Submodule K ↥I :=
      { carrier := {z : ↥I | (DirectSum.decompose (subGroupGrading 𝔏 I) z h : ↥I) = 0}
        zero_mem' := by
          change (DirectSum.decompose (subGroupGrading 𝔏 I) 0 h : ↥I) = 0
          rw [DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
        add_mem' := fun {a b} ha hb ↦ by
          change (DirectSum.decompose (subGroupGrading 𝔏 I) (a + b) h : ↥I) = 0
          have ha' : (DirectSum.decompose (subGroupGrading 𝔏 I) a h : ↥I) = 0 := ha
          have hb' : (DirectSum.decompose (subGroupGrading 𝔏 I) b h : ↥I) = 0 := hb
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ha', hb', add_zero]
        smul_mem' := fun r z hz ↦ by
          change (DirectSum.decompose (subGroupGrading 𝔏 I) (r • z) h : ↥I) = 0
          have hz' : (DirectSum.decompose (subGroupGrading 𝔏 I) z h : ↥I) = 0 := hz
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, hz', smul_zero] }
    have hker : M ≤ kerH := by
      rw [hM_eq]
      refine iSup₂_le fun g hg z hz ↦ ?_
      have hne_gh : g ≠ h := fun heq ↦ hnot (heq ▸ hg)
      exact DirectSum.decompose_of_mem_ne (subGroupGrading 𝔏 I) hz hne_gh
    have hy_dec0 : (DirectSum.decompose (subGroupGrading 𝔏 I) y h : ↥I) = 0 := hker hyM
    rw [DirectSum.decompose_of_mem_same (subGroupGrading 𝔏 I) hyh] at hy_dec0
    exact hx0 (congrArg Subtype.val hy_dec0)
  · rintro ⟨hh_sup, hle_M⟩
    refine ⟨hh_sup.1, fun hb ↦ hh_sup.2 ?_⟩
    rw [Submodule.eq_bot_iff]
    intro y hyh
    have hm : (y : L) ∈ M.map I.subtype ⊓ 𝔏 h :=
      ⟨Submodule.mem_map.mpr ⟨y, hle_M hyh, rfl⟩, hyh⟩
    have hy0 : (y : L) = 0 := (Submodule.mem_bot K).mp (hb ▸ hm)
    exact Subtype.ext hy0

end SubtypeSupport

/-! ### Global structure decomposition (`\label{teo4}`) -/

section GlobalDecomposition

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]
variable [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
variable [IsMaximalLength ℒ 𝔏] [IsSupportMultiplicative ℒ 𝔏]

/-- Per-component dichotomy on `I_c := idealOfQuotient ℒ 𝔏 c` combining `\label{lema4I}` and
`\label{cardinal2}`: either `I_c` is gr-simple with connected `G`-support, or `I_c` belongs to the
non-gr-simple small-support classes `(2)–(4)`, or `I_c` splits as a direct sum `A ⊕ B` of two
commuting gr-simple graded ideals of `L` each having connected `G`-support. -/
private lemma idealOfQuotient_trichotomy
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (c : Quotient (supportConnSetoid ℒ 𝔏)) :
    let hIc := isGradedIdeal_idealOfQuotient ℒ 𝔏 c
    let _ := Superalgebra.decompositionSubGrading ℒ hIc.isGradedSubmodule
    let _ := decompositionSubGroupGrading 𝔏 hIc.isHomogeneous
    let hbrIc : ∀ x ∈ idealOfQuotient ℒ 𝔏 c, ∀ y ∈ idealOfQuotient ℒ 𝔏 c,
        LieSuperalgebra.bracket ℒ x y ∈ idealOfQuotient ℒ 𝔏 c :=
      fun _ hx y _ ↦ hIc.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hIc.isGradedSubmodule hbrIc
    (IsGrSimple (Superalgebra.subGrading ℒ (idealOfQuotient ℒ 𝔏 c))
        (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c)) ∧
      ∀ g₁ ∈ support (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c)),
        ∀ g₂ ∈ support (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c)),
          IsConnected (support (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c))) g₁ g₂) ∨
    IsSmallSupportNonSimple (Superalgebra.subGrading ℒ (idealOfQuotient ℒ 𝔏 c))
      (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c)) ∨
    (∃ A B : Submodule K L,
      ∃ (hA : IsGradedIdeal ℒ 𝔏 A) (hB : IsGradedIdeal ℒ 𝔏 B),
        A ⊔ B = idealOfQuotient ℒ 𝔏 c ∧ Disjoint A B ∧
          (let _ := Superalgebra.decompositionSubGrading ℒ hA.isGradedSubmodule
           let _ := decompositionSubGroupGrading 𝔏 hA.isHomogeneous
           let hbrA : ∀ x ∈ A, ∀ y ∈ A, LieSuperalgebra.bracket ℒ x y ∈ A :=
             fun _ hx y _ ↦ hA.bracket_mem_right hx y
           let _ := LieSuperalgebra.subalgebra ℒ hA.isGradedSubmodule hbrA
           IsGrSimple (Superalgebra.subGrading ℒ A) (subGroupGrading 𝔏 A) ∧
             ∀ g₁ ∈ support (subGroupGrading 𝔏 A), ∀ g₂ ∈ support (subGroupGrading 𝔏 A),
               IsConnected (support (subGroupGrading 𝔏 A)) g₁ g₂) ∧
          (let _ := Superalgebra.decompositionSubGrading ℒ hB.isGradedSubmodule
           let _ := decompositionSubGroupGrading 𝔏 hB.isHomogeneous
           let hbrB : ∀ x ∈ B, ∀ y ∈ B, LieSuperalgebra.bracket ℒ x y ∈ B :=
             fun _ hx y _ ↦ hB.bracket_mem_right hx y
           let _ := LieSuperalgebra.subalgebra ℒ hB.isGradedSubmodule hbrB
           IsGrSimple (Superalgebra.subGrading ℒ B) (subGroupGrading 𝔏 B) ∧
             ∀ g₁ ∈ support (subGroupGrading 𝔏 B), ∀ g₂ ∈ support (subGroupGrading 𝔏 B),
               IsConnected (support (subGroupGrading 𝔏 B)) g₁ g₂)) := by
  obtain ⟨_, htop_all, _, hcomm_all⟩ := isInternal_idealOfQuotient_of_center_eq_bot ℒ 𝔏 hZ hone
  refine Quotient.inductionOn c fun g₀ ↦ ?_
  let c₀ : Quotient (supportConnSetoid ℒ 𝔏) := Quotient.mk (supportConnSetoid ℒ 𝔏) g₀
  let Ic := connIdeal ℒ 𝔏 g₀.1
  let hIc := isGradedIdeal_connIdeal ℒ 𝔏 g₀.1
  let _ := Superalgebra.decompositionSubGrading ℒ hIc.isGradedSubmodule
  let _ := decompositionSubGroupGrading 𝔏 hIc.isHomogeneous
  let hbrIc : ∀ x ∈ Ic, ∀ y ∈ Ic, LieSuperalgebra.bracket ℒ x y ∈ Ic :=
    fun _ hx y _ ↦ hIc.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra ℒ hIc.isGradedSubmodule hbrIc
  let Jc := ⨆ c' ≠ c₀, idealOfQuotient ℒ 𝔏 c'
  have hIc_Jc_top : Ic ⊔ Jc = ⊤ := by
    rw [eq_top_iff, ← htop_all]
    refine iSup_le fun c' ↦ ?_
    by_cases hcc : c' = c₀
    · subst hcc; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le c' hcc le_rfl)
  have hIc_Jc_comm : bracketSubmodule ℒ Ic Jc = ⊥ := by
    rw [eq_bot_iff, bracketSubmodule_iSup_right]
    refine iSup_le fun c' ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun hne ↦ ?_
    change bracketSubmodule ℒ (idealOfQuotient ℒ 𝔏 c₀) (idealOfQuotient ℒ 𝔏 c') ≤ ⊥
    rw [hcomm_all c₀ c' (Ne.symm hne)]
  have hZIc : LieSuperalgebra.centerSubmodule (Superalgebra.subGrading ℒ Ic) = ⊥ :=
    centerSubmodule_subalgebra_eq_bot ℒ 𝔏 hIc hIc_Jc_top hIc_Jc_comm hZ
  have _ : IsGroupGraded (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic) :=
    isGroupGraded_subalgebra ℒ 𝔏 hIc.isGradedSubmodule hbrIc
  have _ : IsSymmetricSupport (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic) :=
    isSymmetricSupport_connIdeal ℒ 𝔏 g₀.1
  have _ : IsMaximalLength (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic) :=
    isMaximalLength_subalgebra ℒ 𝔏
  have _ : IsSupportMultiplicative (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic) :=
    isSupportMultiplicative_connIdeal ℒ 𝔏 g₀.1
  have hone_Ic : subGroupGrading 𝔏 Ic 1 =
      supportOneSubmodule (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic) :=
    subGroupGrading_one_eq_supportOneSubmodule_connIdeal ℒ 𝔏 g₀.1
  have hsup_Ic : support (subGroupGrading 𝔏 Ic) = connClass (support 𝔏) g₀.1 :=
    support_subGroupGrading_connIdeal_eq ℒ 𝔏 g₀.1
  have hconn_Ic : ∀ g₁ ∈ support (subGroupGrading 𝔏 Ic), ∀ g₂ ∈ support (subGroupGrading 𝔏 Ic),
      IsConnected (support (subGroupGrading 𝔏 Ic)) g₁ g₂ := by
    rw [hsup_Ic]
    exact fun g₁ hg₁ g₂ hg₂ ↦
      isConnected_connClass_of_mem (fun _ hx ↦ IsSymmetricSupport.inv_mem_support ℒ hx) hg₁ hg₂
  have hne_sup_Ic : (support (subGroupGrading 𝔏 Ic)).Nonempty :=
    ⟨g₀.1, hsup_Ic ▸ isConnected_refl g₀.2⟩
  change (IsGrSimple (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic) ∧
      ∀ g₁ ∈ support (subGroupGrading 𝔏 Ic), ∀ g₂ ∈ support (subGroupGrading 𝔏 Ic),
        IsConnected (support (subGroupGrading 𝔏 Ic)) g₁ g₂) ∨
    IsSmallSupportNonSimple (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic) ∨
    (∃ A B : Submodule K L,
      ∃ (hA : IsGradedIdeal ℒ 𝔏 A) (hB : IsGradedIdeal ℒ 𝔏 B),
        A ⊔ B = Ic ∧ Disjoint A B ∧ _ ∧ _)
  by_cases hcard : (support (subGroupGrading 𝔏 Ic)).encard ≤ 2
  · rcases isGrSimple_or_smallSupport_of_encard_le_two
        (Superalgebra.subGrading ℒ Ic) (subGroupGrading 𝔏 Ic)
        hZIc hone_Ic hne_sup_Ic hcard hconn_Ic with hsimple | hsmall
    · exact Or.inl ⟨hsimple, hconn_Ic⟩
    · exact Or.inr (Or.inl hsmall)
  · have hgt2 : 2 < (support (subGroupGrading 𝔏 Ic)).encard := not_le.mp hcard
    rcases isGrSimple_or_eq_sup_grSimple_of_encard_gt_two hZIc hone_Ic hconn_Ic hgt2 with
        hsimple | ⟨M₁, M₂, hM₁, hM₂, hM₁_ne, hM₂_ne, hM_sup, hM_disj, _, _,
          hM₁_eq, hM₂_eq, hM₁_simple, hM₂_simple⟩
    · exact Or.inl ⟨hsimple, hconn_Ic⟩
    · right; right
      let A := M₁.map Ic.subtype
      let B := M₂.map Ic.subtype
      have hA : IsGradedIdeal ℒ 𝔏 A :=
        isGradedIdeal_map_subtype_of_bracket_eq_bot ℒ 𝔏 hIc hIc_Jc_top hIc_Jc_comm hM₁
      have hB : IsGradedIdeal ℒ 𝔏 B :=
        isGradedIdeal_map_subtype_of_bracket_eq_bot ℒ 𝔏 hIc hIc_Jc_top hIc_Jc_comm hM₂
      have hAB_sup : A ⊔ B = Ic := by
        dsimp only [A, B]
        rw [← Submodule.map_sup, hM_sup]
        simp
      have hAB_disj : Disjoint A B := by
        dsimp only [A, B]
        rw [Submodule.disjoint_def]
        intro x hxA hxB
        rcases Submodule.mem_map.mp hxA with ⟨a, ha, rfl⟩
        rcases Submodule.mem_map.mp hxB with ⟨b, hb, hab⟩
        have heq_ab : a = b := Subtype.ext hab.symm
        subst heq_ab
        have ha0 : a = 0 := Submodule.disjoint_def.mp hM_disj a ha hb
        simp [ha0]
      have hM₁_not_top : M₁ ≠ ⊤ := by
        intro ht
        apply hM₂_ne
        exact disjoint_top.mp ((ht ▸ hM_disj).symm)
      have hM₂_not_top : M₂ ≠ ⊤ := by
        intro ht
        apply hM₁_ne
        exact disjoint_top.mp (ht ▸ hM_disj)
      have hA_simple := isGrSimple_map_subtype ℒ 𝔏 hIc hM₁ hA hM₁_simple
      have hB_simple := isGrSimple_map_subtype ℒ 𝔏 hIc hM₂ hB hM₂_simple
      have hA_sup_eq : support (subGroupGrading 𝔏 A) = idealSupport (subGroupGrading 𝔏 Ic) M₁ :=
        support_map_subtype_eq_idealSupport ℒ 𝔏 hIc hM₁_eq
      have hB_sup_eq : support (subGroupGrading 𝔏 B) = idealSupport (subGroupGrading 𝔏 Ic) M₂ :=
        support_map_subtype_eq_idealSupport ℒ 𝔏 hIc hM₂_eq
      have hA_conn : ∀ g₁ ∈ support (subGroupGrading 𝔏 A), ∀ g₂ ∈ support (subGroupGrading 𝔏 A),
          IsConnected (support (subGroupGrading 𝔏 A)) g₁ g₂ := by
        rw [hA_sup_eq]
        intro g₁ hg₁ g₂ hg₂
        obtain ⟨gs, hseq, _⟩ :=
          isConnected_idealSupport_of_ne_top hZIc hone_Ic hconn_Ic hgt2 hM₁ hM₁_not_top hg₁ hg₂
        exact ⟨hg₁, hg₂, gs, hseq⟩
      have hB_conn : ∀ g₁ ∈ support (subGroupGrading 𝔏 B), ∀ g₂ ∈ support (subGroupGrading 𝔏 B),
          IsConnected (support (subGroupGrading 𝔏 B)) g₁ g₂ := by
        rw [hB_sup_eq]
        intro g₁ hg₁ g₂ hg₂
        obtain ⟨gs, hseq, _⟩ :=
          isConnected_idealSupport_of_ne_top hZIc hone_Ic hconn_Ic hgt2 hM₂ hM₂_not_top hg₁ hg₂
        exact ⟨hg₁, hg₂, gs, hseq⟩
      exact ⟨A, B, hA, hB, hAB_sup, hAB_disj, ⟨hA_simple, hA_conn⟩, ⟨hB_simple, hB_conn⟩⟩

end GlobalDecomposition

section LatticeIndepHelper

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- Lattice-independence helper for indexing direct summands where some components stay unsplit and
others split into two disjoint summands `A_x ⊔ B_x = P x`. -/
private lemma iSupIndep_inl_inr_bool {C : Type*} {P : C → Submodule K L} (hindep : iSupIndep P)
    {p₁ p₂ : C → Prop} (hdisj_p : ∀ c, p₁ c → p₂ c → False)
    {A B : {c : C // p₂ c} → Submodule K L}
    (hAB_le : ∀ x : {c : C // p₂ c}, A x ⊔ B x ≤ P x.1)
    (hAB_disj : ∀ x : {c : C // p₂ c}, Disjoint (A x) (B x)) :
    iSupIndep (fun k : {c : C // p₁ c} ⊕ ({c : C // p₂ c} × Bool) ↦ match k with
      | Sum.inl c => P c.1
      | Sum.inr (x, false) => A x
      | Sum.inr (x, true) => B x) := by
  let F : {c : C // p₁ c} ⊕ ({c : C // p₂ c} × Bool) → Submodule K L := fun k ↦ match k with
    | Sum.inl c => P c.1
    | Sum.inr (x, false) => A x
    | Sum.inr (x, true) => B x
  let par : {c : C // p₁ c} ⊕ ({c : C // p₂ c} × Bool) → C := fun k ↦ match k with
    | Sum.inl c => c.1
    | Sum.inr (x, _) => x.1
  have hF_le : ∀ k, F k ≤ P (par k) := by
    rintro (c | ⟨x, b⟩)
    · exact le_rfl
    · cases b
      · exact le_sup_left.trans (hAB_le x)
      · exact le_sup_right.trans (hAB_le x)
  rw [iSupIndep_def]
  rintro (c | ⟨x, b⟩)
  · have hrest : (⨆ k' ≠ Sum.inl c, F k') ≤ ⨆ c' ≠ c.1, P c' := by
      refine iSup₂_le fun k' hne ↦ (hF_le k').trans ?_
      have hne_c : par k' ≠ c.1 := by
        rcases k' with c' | ⟨y, _⟩
        · exact fun heq ↦ hne (congrArg Sum.inl (Subtype.ext heq))
        · intro heq
          change y.1 = c.1 at heq
          exact hdisj_p c.1 c.2 (heq ▸ y.2)
      exact le_iSup₂_of_le (par k') hne_c le_rfl
    exact (iSupIndep_def.mp hindep c.1).mono_right hrest
  · have hrest : (⨆ k' ≠ Sum.inr (x, b), F k') ≤
        F (Sum.inr (x, !b)) ⊔ ⨆ c' ≠ x.1, P c' := by
      refine iSup₂_le fun k' hne ↦ ?_
      by_cases hpar : par k' = x.1
      · rcases k' with c' | ⟨y, b'⟩
        · exfalso
          change c'.1 = x.1 at hpar
          exact hdisj_p x.1 (hpar ▸ c'.2) x.2
        · have hyx : y = x := Subtype.ext hpar
          subst hyx
          have hb' : b' = !b := by
            cases b <;> cases b'
            · exact absurd rfl hne
            · rfl
            · rfl
            · exact absurd rfl hne
          subst hb'
          exact le_sup_left
      · exact (hF_le k').trans (le_sup_of_le_right (le_iSup₂_of_le _ hpar le_rfl))
    refine Disjoint.mono_right hrest ?_
    rw [Submodule.disjoint_def]
    intro z hzb hzrest
    rcases Submodule.mem_sup.mp hzrest with ⟨u, hu, v, hv, huv⟩
    have hzu_in_x : z - u ∈ P x.1 :=
      sub_mem (hF_le (Sum.inr (x, b)) hzb) (hF_le (Sum.inr (x, !b)) hu)
    have hv_eq : z - u = v := (eq_sub_iff_add_eq'.mpr huv).symm
    have hv0 : v = 0 :=
      Submodule.disjoint_def.mp (iSupIndep_def.mp hindep x.1) v (hv_eq ▸ hzu_in_x) hv
    have hzu : z = u := sub_eq_zero.mp (hv_eq.trans hv0)
    subst hzu
    cases b
    · exact Submodule.disjoint_def.mp (hAB_disj x) z hzb hu
    · exact Submodule.disjoint_def.mp (hAB_disj x).symm z hzb hu

end LatticeIndepHelper

section MainTheorem

universe uG

variable {K L : Type*} {G : Type uG} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]
variable [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏]
variable [IsMaximalLength ℒ 𝔏] [IsSupportMultiplicative ℒ 𝔏]

/-- Global structure decomposition (`\label{teo4}`): let `(L, ℒ, 𝔏)` be a symmetric group-graded
Lie superalgebra over a field `K` of maximal length and `Σ_G`-multiplicative, with
`centerSubmodule ℒ = ⊥` and `𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]`. Then `L` decomposes as an internal
direct sum `L = (⨁_{k ∈ K_idx} I_k) ⊕ (⨁_{q ∈ Q_idx} I_q)` where:
1. Each `I_k` is a graded ideal of `(L, ℒ, 𝔏)` that is gr-simple under its induced grading and has
   all elements of its induced `G`-support `Σ_{I_k}`-connected.
2. Each `I_q` is a graded ideal of `(L, ℒ, 𝔏)` belonging to the non-gr-simple small-support classes
   `(2)–(4)` (`IsSmallSupportNonSimple`) and satisfying `[I_q, I_{q'}] = ⊥` for `q ≠ q'`. -/
theorem exists_grSimple_and_smallSupport_decomposition
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏) :
    ∃ (K_idx Q_idx : Type uG) (I_K : K_idx → Submodule K L) (I_Q : Q_idx → Submodule K L)
      (hIK : ∀ k, IsGradedIdeal ℒ 𝔏 (I_K k)) (hIQ : ∀ q, IsGradedIdeal ℒ 𝔏 (I_Q q)),
      iSupIndep I_K ∧
        iSupIndep I_Q ∧
        Disjoint (⨆ k, I_K k) (⨆ q, I_Q q) ∧
        (⨆ k, I_K k) ⊔ (⨆ q, I_Q q) = ⊤ ∧
        (∀ k,
          let _ := Superalgebra.decompositionSubGrading ℒ (hIK k).isGradedSubmodule
          let _ := decompositionSubGroupGrading 𝔏 (hIK k).isHomogeneous
          let hbr : ∀ x ∈ I_K k, ∀ y ∈ I_K k, LieSuperalgebra.bracket ℒ x y ∈ I_K k :=
            fun _ hx y _ ↦ (hIK k).bracket_mem_right hx y
          let _ := LieSuperalgebra.subalgebra ℒ (hIK k).isGradedSubmodule hbr
          IsGrSimple (Superalgebra.subGrading ℒ (I_K k)) (subGroupGrading 𝔏 (I_K k)) ∧
            ∀ g₁ ∈ support (subGroupGrading 𝔏 (I_K k)),
              ∀ g₂ ∈ support (subGroupGrading 𝔏 (I_K k)),
                IsConnected (support (subGroupGrading 𝔏 (I_K k))) g₁ g₂) ∧
        (∀ q,
          let _ := Superalgebra.decompositionSubGrading ℒ (hIQ q).isGradedSubmodule
          let _ := decompositionSubGroupGrading 𝔏 (hIQ q).isHomogeneous
          let hbr : ∀ x ∈ I_Q q, ∀ y ∈ I_Q q, LieSuperalgebra.bracket ℒ x y ∈ I_Q q :=
            fun _ hx y _ ↦ (hIQ q).bracket_mem_right hx y
          let _ := LieSuperalgebra.subalgebra ℒ (hIQ q).isGradedSubmodule hbr
          IsSmallSupportNonSimple (Superalgebra.subGrading ℒ (I_Q q))
            (subGroupGrading 𝔏 (I_Q q))) ∧
        (∀ q q', q ≠ q' → bracketSubmodule ℒ (I_Q q) (I_Q q') = ⊥) := by
  classical
  let C := Quotient (supportConnSetoid ℒ 𝔏)
  obtain ⟨hindep_C, htop_C, _, hcomm_C⟩ :=
    isInternal_idealOfQuotient_of_center_eq_bot ℒ 𝔏 hZ hone
  have htri := fun c : C ↦ idealOfQuotient_trichotomy ℒ 𝔏 hZ hone c
  let isK1 (c : C) : Prop :=
    let hIc := isGradedIdeal_idealOfQuotient ℒ 𝔏 c
    let _ := Superalgebra.decompositionSubGrading ℒ hIc.isGradedSubmodule
    let _ := decompositionSubGroupGrading 𝔏 hIc.isHomogeneous
    let hbrIc : ∀ x ∈ idealOfQuotient ℒ 𝔏 c, ∀ y ∈ idealOfQuotient ℒ 𝔏 c,
        LieSuperalgebra.bracket ℒ x y ∈ idealOfQuotient ℒ 𝔏 c :=
      fun _ hx y _ ↦ hIc.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hIc.isGradedSubmodule hbrIc
    IsGrSimple (Superalgebra.subGrading ℒ (idealOfQuotient ℒ 𝔏 c))
        (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c)) ∧
      ∀ g₁ ∈ support (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c)),
        ∀ g₂ ∈ support (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c)),
          IsConnected (support (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c))) g₁ g₂
  let isQ (c : C) : Prop :=
    ¬ isK1 c ∧
      let hIc := isGradedIdeal_idealOfQuotient ℒ 𝔏 c
      let _ := Superalgebra.decompositionSubGrading ℒ hIc.isGradedSubmodule
      let _ := decompositionSubGroupGrading 𝔏 hIc.isHomogeneous
      let hbrIc : ∀ x ∈ idealOfQuotient ℒ 𝔏 c, ∀ y ∈ idealOfQuotient ℒ 𝔏 c,
          LieSuperalgebra.bracket ℒ x y ∈ idealOfQuotient ℒ 𝔏 c :=
        fun _ hx y _ ↦ hIc.bracket_mem_right hx y
      let _ := LieSuperalgebra.subalgebra ℒ hIc.isGradedSubmodule hbrIc
      IsSmallSupportNonSimple (Superalgebra.subGrading ℒ (idealOfQuotient ℒ 𝔏 c))
        (subGroupGrading 𝔏 (idealOfQuotient ℒ 𝔏 c))
  let isSplit (c : C) : Prop := ¬ isK1 c ∧ ¬ isQ c
  have hex_split : ∀ c : C, isSplit c →
      ∃ A B : Submodule K L,
        ∃ (hA : IsGradedIdeal ℒ 𝔏 A) (hB : IsGradedIdeal ℒ 𝔏 B),
          A ⊔ B = idealOfQuotient ℒ 𝔏 c ∧ Disjoint A B ∧
            (let _ := Superalgebra.decompositionSubGrading ℒ hA.isGradedSubmodule
             let _ := decompositionSubGroupGrading 𝔏 hA.isHomogeneous
             let hbrA : ∀ x ∈ A, ∀ y ∈ A, LieSuperalgebra.bracket ℒ x y ∈ A :=
               fun _ hx y _ ↦ hA.bracket_mem_right hx y
             let _ := LieSuperalgebra.subalgebra ℒ hA.isGradedSubmodule hbrA
             IsGrSimple (Superalgebra.subGrading ℒ A) (subGroupGrading 𝔏 A) ∧
               ∀ g₁ ∈ support (subGroupGrading 𝔏 A), ∀ g₂ ∈ support (subGroupGrading 𝔏 A),
                 IsConnected (support (subGroupGrading 𝔏 A)) g₁ g₂) ∧
            (let _ := Superalgebra.decompositionSubGrading ℒ hB.isGradedSubmodule
             let _ := decompositionSubGroupGrading 𝔏 hB.isHomogeneous
             let hbrB : ∀ x ∈ B, ∀ y ∈ B, LieSuperalgebra.bracket ℒ x y ∈ B :=
               fun _ hx y _ ↦ hB.bracket_mem_right hx y
             let _ := LieSuperalgebra.subalgebra ℒ hB.isGradedSubmodule hbrB
             IsGrSimple (Superalgebra.subGrading ℒ B) (subGroupGrading 𝔏 B) ∧
               ∀ g₁ ∈ support (subGroupGrading 𝔏 B), ∀ g₂ ∈ support (subGroupGrading 𝔏 B),
                 IsConnected (support (subGroupGrading 𝔏 B)) g₁ g₂) := by
    intro c ⟨hn1, hn2⟩
    rcases htri c with h1 | h2 | h3
    · exact absurd h1 hn1
    · exact absurd ⟨hn1, h2⟩ hn2
    · exact h3
  let K_idx : Type uG := {c : C // isK1 c} ⊕ ({c : C // isSplit c} × Bool)
  let Q_idx : Type uG := {c : C // isQ c}
  let splitA (x : {c : C // isSplit c}) : Submodule K L := (hex_split x.1 x.2).choose
  let splitB (x : {c : C // isSplit c}) : Submodule K L := (hex_split x.1 x.2).choose_spec.choose
  let I_K : K_idx → Submodule K L := fun k ↦ match k with
    | Sum.inl c => idealOfQuotient ℒ 𝔏 c.1
    | Sum.inr (x, false) => splitA x
    | Sum.inr (x, true) => splitB x
  let I_Q : Q_idx → Submodule K L := fun q ↦ idealOfQuotient ℒ 𝔏 q.1
  let hIK : ∀ k, IsGradedIdeal ℒ 𝔏 (I_K k) := fun k ↦ match k with
    | Sum.inl c => isGradedIdeal_idealOfQuotient ℒ 𝔏 c.1
    | Sum.inr (x, false) => (hex_split x.1 x.2).choose_spec.choose_spec.choose
    | Sum.inr (x, true) => (hex_split x.1 x.2).choose_spec.choose_spec.choose_spec.choose
  let hIQ : ∀ q, IsGradedIdeal ℒ 𝔏 (I_Q q) := fun q ↦ isGradedIdeal_idealOfQuotient ℒ 𝔏 q.1
  let parentK : K_idx → C := fun k ↦ match k with
    | Sum.inl c => c.1
    | Sum.inr (x, _) => x.1
  have hIK_le_parent : ∀ k : K_idx, I_K k ≤ idealOfQuotient ℒ 𝔏 (parentK k) := by
    rintro (c | ⟨x, b⟩)
    · exact le_rfl
    · obtain ⟨hsup_ab, _, _, _⟩ :=
        (hex_split x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec
      cases b
      · exact le_sup_left.trans hsup_ab.le
      · exact le_sup_right.trans hsup_ab.le
  refine ⟨K_idx, Q_idx, I_K, I_Q, hIK, hIQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iSupIndep_inl_inr_bool hindep_C (fun _ h1 h2 ↦ h2.1 h1)
      (fun x ↦ (hex_split x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec.1.le)
      (fun x ↦ (hex_split x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec.2.1)
  · exact hindep_C.comp Subtype.val_injective
  · have hK_le : (⨆ k, I_K k) ≤ ⨆ c ∈ {c : C | ¬ isQ c}, idealOfQuotient ℒ 𝔏 c := by
      refine iSup_le fun k ↦ (hIK_le_parent k).trans ?_
      have hnotQ : parentK k ∈ {c : C | ¬ isQ c} := by
        cases k with
        | inl c => exact fun hq ↦ hq.1 c.2
        | inr xb => exact xb.1.2.2
      exact le_iSup₂_of_le (parentK k) hnotQ le_rfl
    have hQ_le : (⨆ q, I_Q q) ≤ ⨆ c ∈ {c : C | isQ c}, idealOfQuotient ℒ 𝔏 c :=
      iSup_le fun q ↦ le_iSup₂_of_le q.1 q.2 le_rfl
    have hset_disj : Disjoint {c : C | ¬ isQ c} {c : C | isQ c} :=
      Set.disjoint_left.mpr fun _ hn hq ↦ hn hq
    exact (hindep_C.disjoint_biSup_biSup hset_disj).mono hK_le hQ_le
  · rw [eq_top_iff, ← htop_C]
    refine iSup_le fun c ↦ ?_
    by_cases hk1 : isK1 c
    · let k₀ : K_idx := Sum.inl ⟨c, hk1⟩
      exact le_sup_of_le_left (le_iSup I_K k₀)
    · by_cases hq : isQ c
      · let q₀ : Q_idx := ⟨c, hq⟩
        exact le_sup_of_le_right (le_iSup I_Q q₀)
      · have hsp : isSplit c := ⟨hk1, hq⟩
        obtain ⟨hsup_ab, _, _, _⟩ :=
          (hex_split c hsp).choose_spec.choose_spec.choose_spec.choose_spec
        rw [← hsup_ab]
        let kA : K_idx := Sum.inr (⟨c, hsp⟩, false)
        let kB : K_idx := Sum.inr (⟨c, hsp⟩, true)
        exact sup_le
          (le_sup_of_le_left (le_iSup I_K kA))
          (le_sup_of_le_left (le_iSup I_K kB))
  · rintro (c | ⟨x, b⟩)
    · exact c.2
    · obtain ⟨_, _, hA_prop, hB_prop⟩ :=
        (hex_split x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec
      cases b
      · exact hA_prop
      · exact hB_prop
  · intro q
    exact q.2.2
  · intro q q' hne
    exact hcomm_C q.1 q'.1 fun heq ↦ hne (Subtype.ext heq)

end MainTheorem

end Papers.arxiv_2403_08494
