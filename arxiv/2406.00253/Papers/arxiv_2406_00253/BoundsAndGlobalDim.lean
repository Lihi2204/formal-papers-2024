module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.Defs
public import TauCeti.RingTheory.GlobalDimension.MulOpposite

import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Length
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.Ext.Syzygy
import TauCeti.Algebra.Module.CharacterModule.Range
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Homological Bounds and Finite Global Dimension

This module formalizes Section 2 of Ruoyu Guo's *Symmetry of Derived Delooping Level*
(`arXiv:2406.00253v2`), establishing the inequality chain bounding the big finitistic dimension of
the opposite algebra by the derived delooping level, delooping level, and `k`-delooping level,
as well as the collapse of all six invariants when the global dimension is finite.

## Main results

* `Papers.arxiv_2406_00253.FindimLeft_le_ddellAlg`: `Findim Λᵒᵖ ≤ ddell Λ` over an Artin
  algebra `Λ` (Theorem 2.2, first inequality).
* `Papers.arxiv_2406_00253.ddellAlg_le_dellAlg`,
  `Papers.arxiv_2406_00253.dellAlg_le_kdellAlg`,
  `Papers.arxiv_2406_00253.FindimLeft_le_ddellAlg_le_dellAlg_le_kdellAlg`: the full inequality
  chain `Findim Λᵒᵖ ≤ ddell Λ ≤ dell Λ ≤ kdell Λ` for `k ≥ 1` (Theorem 2.2).
* `Papers.arxiv_2406_00253.all_invariants_eq_of_gldimRight_lt_top`: when `gldim Λ < ∞`, all six
  invariants `gldim Λᵒᵖ`, `kdell Λᵒᵖ`, `ddell Λᵒᵖ`, `gldim Λ`, `kdell Λ`, and `ddell Λ` coincide
  (Proposition 2.3).

## Source correspondence

* `Submission_v3.tex` (`arXiv:2406.00253v2`):
  * Theorem `\label{thm:dell, ddell bounds Findim}`
    (Equation `\eqref{eq:dell, ddell bounds Findim}`).
  * Proposition `\label{prop:kddell is gldim when finite}`
    (Equation `\eqref{eq:kddell is gldim when finite}`).
-/

public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian

open scoped CharacterModule

universe u v

/-! ### 1. `Ext` Dimension Shifting and Syzygies -/

section ExtSyzygy

variable {S : Type u} [Ring S]

private lemma ext_X₃_eq_zero_of_contravariant {T : ShortComplex (ModuleCat.{u} S)}
    (hT : T.ShortExact) (Y : ModuleCat.{u} S) (k : ℕ)
    (h₂ : ∀ x : Ext.{u} T.X₂ Y (k + 1), x = 0)
    (h₁ : ∀ z : Ext.{u} T.X₁ Y k, z = 0)
    (y : Ext.{u} T.X₃ Y (k + 1)) : y = 0 := by
  let := HasExt.standard (ModuleCat.{u} S)
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hT Y y (h₂ _) (add_comm 1 k)
  rw [h₁ z, Ext.comp_zero]

private lemma ext_X₂_eq_zero_of_contravariant {T : ShortComplex (ModuleCat.{u} S)}
    (hT : T.ShortExact) (Y : ModuleCat.{u} S) (m : ℕ)
    (h₁ : ∀ x : Ext.{u} T.X₁ Y m, x = 0)
    (h₃ : ∀ y : Ext.{u} T.X₃ Y m, y = 0)
    (z : Ext.{u} T.X₂ Y m) : z = 0 := by
  let := HasExt.standard (ModuleCat.{u} S)
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hT Y z (h₁ _)
  rw [h₃ y, Ext.comp_zero]

private lemma ext_eq_zero_of_linearEquiv {X₁ X₂ : Type u} [AddCommGroup X₁] [Module S X₁]
    [AddCommGroup X₂] [Module S X₂] (e : X₁ ≃ₗ[S] X₂) (Y : ModuleCat.{u} S) (m : ℕ)
    (h : ∀ x : Ext.{u} (ModuleCat.of S X₁) Y m, x = 0)
    (x : Ext.{u} (ModuleCat.of S X₂) Y m) : x = 0 := by
  let := HasExt.standard (ModuleCat.{u} S)
  have iso : ModuleCat.of S X₁ ≅ ModuleCat.of S X₂ := e.toModuleIso
  exact TauCeti.ext_eq_zero_of_iso iso.symm h x

private lemma ext_eq_zero_of_isDirectSummand {X₁ X₂ : Type u} [AddCommGroup X₁] [Module S X₁]
    [AddCommGroup X₂] [Module S X₂] (hd : IsDirectSummand S X₁ X₂) (Y : ModuleCat.{u} S)
    (m : ℕ) (h : ∀ x : Ext.{u} (ModuleCat.of S X₂) Y m, x = 0)
    (x : Ext.{u} (ModuleCat.of S X₁) Y m) : x = 0 := by
  let := HasExt.standard (ModuleCat.{u} S)
  rcases hd with ⟨s, r, hsr⟩
  have hcomp : ModuleCat.ofHom s ≫ ModuleCat.ofHom r = 𝟙 (ModuleCat.of S X₁) := by
    ext a
    exact LinearMap.congr_fun hsr a
  calc x = (Ext.mk₀.{u} (𝟙 (ModuleCat.of S X₁))).comp x (zero_add m) := (Ext.mk₀_id_comp x).symm
    _ = (Ext.mk₀.{u} (ModuleCat.ofHom s ≫ ModuleCat.ofHom r)).comp x (zero_add m) := by
      rw [hcomp]
    _ = (Ext.mk₀.{u} (ModuleCat.ofHom s)).comp
          ((Ext.mk₀.{u} (ModuleCat.ofHom r)).comp x (zero_add m)) (zero_add m) :=
      (Ext.mk₀_comp_mk₀_assoc (ModuleCat.ofHom s) (ModuleCat.ofHom r) x).symm
    _ = 0 := by
      rw [h ((Ext.mk₀.{u} (ModuleCat.ofHom r)).comp x (zero_add m)), Ext.comp_zero]

private lemma ext_eq_zero_of_isStableDirectSummand {X₁ X₂ : Type u} [AddCommGroup X₁] [Module S X₁]
    [AddCommGroup X₂] [Module S X₂] (hd : IsStableDirectSummand S X₁ X₂) (Y : ModuleCat.{u} S)
    {a : ℕ} (h : ∀ x : Ext.{u} (ModuleCat.of S X₂) Y (a + 1), x = 0)
    (x : Ext.{u} (ModuleCat.of S X₁) Y (a + 1)) : x = 0 := by
  let := HasExt.standard (ModuleCat.{u} S)
  rcases hd with ⟨P, _, _, _, _, hd'⟩
  rcases exists_finite_model_linearEquiv S P with ⟨P₀, _, _, _, ⟨eP⟩⟩
  have hP₀_proj : Module.Projective S P₀ := Module.Projective.of_equiv eP
  have hd'' : IsDirectSummand S X₁ (X₂ × P₀) :=
    hd'.of_linearEquiv_right ((LinearEquiv.refl S X₂).prodCongr eP)
  refine ext_eq_zero_of_isDirectSummand hd'' Y (a + 1) (fun z ↦ ?_) x
  let T : ShortComplex (ModuleCat.{u} S) :=
    ModuleCat.shortComplexOfCompEqZero
      (LinearMap.inl S X₂ P₀)
      (LinearMap.snd S X₂ P₀)
      (by ext p; rfl)
  have hT : T.ShortExact :=
    ModuleCat.shortComplex_shortExact T
      Function.Exact.inl_snd
      LinearMap.inl_injective
      LinearMap.snd_surjective
  have : Projective (ModuleCat.of S P₀) :=
    (IsProjective.iff_projective P₀).mp hP₀_proj
  exact ext_X₂_eq_zero_of_contravariant hT Y (a + 1) h Ext.eq_zero_of_projective z

private lemma syzygy1_shortExact [IsSemiprimaryRing S] (M : Type u) [AddCommGroup M] [Module S M] :
    ∃ (T : ShortComplex (ModuleCat.{u} S)),
      T.ShortExact ∧ Projective T.X₂ ∧
      Nonempty (T.X₁ ≃ₗ[S] syzygy1 S M) ∧ Nonempty (T.X₃ ≃ₗ[S] M) := by
  let T : ShortComplex (ModuleCat.{u} S) :=
    { X₁ := ModuleCat.of S (syzygy1 S M)
      X₂ := ModuleCat.of S (projCoverMod S M)
      X₃ := ModuleCat.of S M
      f := ModuleCat.ofHom (syzygy1Subtype S M)
      g := ModuleCat.ofHom (projCoverMap S M)
      zero := by ext x; exact (syzygy1_exact S M).apply_apply_eq_zero x }
  have hT : T.ShortExact :=
    ModuleCat.shortComplex_shortExact T
      (syzygy1_exact S M)
      Subtype.val_injective
      (isProjectiveCover_projCoverMap S M).surjective
  have : Module.Projective S (projCoverMod S M) :=
    (isProjectiveCover_projCoverMap S M).projective
  have hP : Projective T.X₂ := (IsProjective.iff_projective _).mp inferInstance
  exact ⟨T, hT, hP, ⟨LinearEquiv.refl S _⟩, ⟨LinearEquiv.refl S _⟩⟩

private lemma isSyzygy_of_iso {k : ℕ} {X Y : ModuleCat.{u} S} (e : X ≅ Y)
    (h : (isProjective (ModuleCat.{u} S)).IsSyzygy k X) :
    (isProjective (ModuleCat.{u} S)).IsSyzygy k Y := by
  cases k with
  | zero => exact ObjectProperty.isSyzygy_zero _ _
  | succ k =>
    rw [ObjectProperty.isSyzygy_succ_iff] at h ⊢
    rcases h with ⟨T, hT, ⟨hX⟩, hP, h3⟩
    exact ⟨T, hT, ⟨e.symm.trans hX⟩, hP, h3⟩

private lemma syzygy_isSyzygy [IsSemiprimaryRing S] :
    ∀ (k : ℕ) (Z : Type u) [AddCommGroup Z] [Module S Z],
      (isProjective (ModuleCat.{u} S)).IsSyzygy k (ModuleCat.of S (syzygy S k Z))
  | 0, Z, _, _ => ObjectProperty.isSyzygy_zero _ _
  | k + 1, Z, _, _ => by
    rw [ObjectProperty.isSyzygy_succ_iff]
    obtain ⟨T, hT, hP, ⟨e₁⟩, ⟨e₃⟩⟩ := syzygy1_shortExact (S := S) (syzygy S k Z)
    have hX₁ : ModuleCat.of S (syzygy S (k + 1) Z) ≅ T.X₁ :=
      ((syzygySuccEquiv S k Z).trans e₁.symm).toModuleIso
    exact ⟨T, hT, ⟨hX₁⟩, hP, isSyzygy_of_iso e₃.symm.toModuleIso (syzygy_isSyzygy k Z)⟩

private lemma ext_syzygy_eq_zero_of_hasInjectiveDimensionLE [IsSemiprimaryRing S]
    {k d a : ℕ} (hd : d ≤ a + k) (Z : Type u) [AddCommGroup Z] [Module S Z]
    (Y : ModuleCat.{u} S) [HasInjectiveDimensionLE Y d]
    (e : Ext.{u} (ModuleCat.of S (syzygy S k Z)) Y (a + 1)) : e = 0 := by
  let := HasExt.standard (ModuleCat.{u} S)
  exact (syzygy_isSyzygy k Z).ext_eq_zero (fun _ hQ ↦ hQ) hd e

private lemma ext_eq_zero_of_ext_syzygy_eq_zero [IsSemiprimaryRing S] :
    ∀ (q a : ℕ) (C : Type u) [AddCommGroup C] [Module S C] (Y : ModuleCat.{u} S),
      (∀ x : Ext.{u} (ModuleCat.of S (syzygy S q C)) Y (a + 1), x = 0) →
      ∀ e : Ext.{u} (ModuleCat.of S C) Y (a + q + 1), e = 0
  | 0, a, C, _, _, Y, h, e => by
    have h' : ∀ x : Ext.{u} (ModuleCat.of S C) Y (a + 1), x = 0 :=
      fun x ↦ ext_eq_zero_of_linearEquiv (syzygyZeroEquiv S C) Y (a + 1) h x
    simpa [Nat.add_zero] using h' e
  | q + 1, a, C, _, _, Y, h, e => by
    obtain ⟨T, hT, hP, ⟨e₁⟩, ⟨e₃⟩⟩ := syzygy1_shortExact (S := S) (syzygy S q C)
    have hX₁ : ∀ x : Ext.{u} T.X₁ Y (a + 1), x = 0 := fun x ↦
      ext_eq_zero_of_linearEquiv ((syzygySuccEquiv S q C).trans e₁.symm) Y (a + 1) h x
    have hX₃ : ∀ z : Ext.{u} (ModuleCat.of S (syzygy S q C)) Y (a + 2), z = 0 := fun z ↦
      ext_eq_zero_of_linearEquiv e₃ Y (a + 2) (hT.ext_X₃_eq_zero_of_ext_X₁_eq_zero hX₁) z
    have hstep := ext_eq_zero_of_ext_syzygy_eq_zero q (a + 1) C Y hX₃
    have heq : a + 1 + q + 1 = a + (q + 1) + 1 := by lia
    have hcast : ∀ {m₁ m₂ : ℕ}, m₁ = m₂ →
        (∀ z : Ext.{u} (ModuleCat.of S C) Y m₁, z = 0) →
        ∀ z : Ext.{u} (ModuleCat.of S C) Y m₂, z = 0 := by
      rintro _ _ rfl hz z
      exact hz z
    exact hcast heq hstep e

end ExtSyzygy

/-! ### 2. `Findim Λᵒᵖ ≤ ddell Λ` over an Artin Algebra (Theorem 2.2) -/

section Theorem22

private lemma ext_eq_zero_of_simple_ext_eq_zero {R : Type u} [Ring R] [IsArtinianRing R]
    (Y : ModuleCat.{u} R) (m : ℕ)
    (hsimple : ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      ∀ x : Ext.{u} (ModuleCat.of R S) Y m, x = 0) :
    ∀ (l : ℕ) (X : Type u) [AddCommGroup X] [Module R X] [Module.Finite R X],
      Module.length R X ≤ l → ∀ x : Ext.{u} (ModuleCat.of R X) Y m, x = 0
  | l, X, _, _, _, hlen, x => by
    let := HasExt.standard (ModuleCat.{u} R)
    by_cases hsub : Subsingleton X
    · have hzero : Limits.IsZero (ModuleCat.of R X) :=
        ModuleCat.isZero_iff_subsingleton.mpr hsub
      rw [← Ext.mk₀_id_comp x, hzero.eq_zero_of_src (𝟙 _), Ext.mk₀_zero, Ext.zero_comp]
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have hw : WellFounded (fun (P Q : Submodule R X) ↦ P < Q) := wellFounded_lt
      have hne : { P : Submodule R X | P ≠ ⊥ }.Nonempty := ⟨⊤, top_ne_bot⟩
      let S₀ : Submodule R X := hw.min { P : Submodule R X | P ≠ ⊥ } hne
      have hS₀_ne : S₀ ≠ ⊥ := hw.min_mem { P : Submodule R X | P ≠ ⊥ } hne
      have hatom : IsAtom S₀ := ⟨hS₀_ne, fun P hP ↦ by
        by_contra hP_ne
        exact hw.not_lt_min { Q : Submodule R X | Q ≠ ⊥ } hP_ne hP⟩
      have hS₀_simple : IsSimpleModule R S₀ := isSimpleModule_iff_isAtom.mpr hatom
      let T : ShortComplex (ModuleCat.{u} R) :=
        ModuleCat.shortComplexOfCompEqZero
          S₀.subtype
          S₀.mkQ
          (by ext ⟨v, hv⟩; exact (Submodule.Quotient.mk_eq_zero S₀).mpr hv)
      have hT : T.ShortExact :=
        ModuleCat.shortComplex_shortExact T
          (LinearMap.exact_subtype_mkQ S₀)
          (Submodule.subtype_injective S₀)
          (Submodule.mkQ_surjective S₀)
      have hlen_quot : Module.length R (X ⧸ S₀) < Module.length R X :=
        Submodule.length_quotient_lt S₀ hS₀_ne
      obtain ⟨l', hl'⟩ : ∃ l' : ℕ, l = l' + 1 := by
        cases l with
        | zero =>
          have hpos : (0 : ℕ∞) < Module.length R X := Module.length_pos
          exact absurd (lt_of_lt_of_le hpos hlen) (lt_irrefl 0)
        | succ l' => exact ⟨l', rfl⟩
      have hlen_quot' : Module.length R (X ⧸ S₀) ≤ (l' : ℕ∞) := by
        have hlt : Module.length R (X ⧸ S₀) < ((l' + 1 : ℕ) : ℕ∞) :=
          lt_of_lt_of_le hlen_quot (hl' ▸ hlen)
        exact Order.le_of_lt_add_one hlt
      exact ext_X₂_eq_zero_of_contravariant hT Y m
        (hsimple S₀)
        (ext_eq_zero_of_simple_ext_eq_zero Y m hsimple l' (X ⧸ S₀) hlen_quot')
        x

private lemma ext_chain_shift {A : Type u} [Ring A]
    {r : ℕ} {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M r) (Y : ModuleCat.{u} Aᵐᵒᵖ) :
    ∀ {n : ℕ}, r ≤ n →
      (∀ (i : ℕ) (hi : i ≤ r)
        (e : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (ch.term i hi)) Y ((n - i) + 1)), e = 0) →
      ∀ (e : Ext.{u} (ModuleCat.of Aᵐᵒᵖ M) Y (n + 1)), e = 0 := by
  induction ch with
  | zero C₀ equiv =>
    intro n _ hterms e
    have h0 := hterms 0 le_rfl
    simp only [Nat.sub_zero, ExactResolutionChain.term_zero_chain] at h0
    exact ext_eq_zero_of_linearEquiv equiv Y (n + 1) h0 e
  | succ C₀ π hπ tail ih =>
    intro n hr hterms e
    let := HasExt.standard (ModuleCat.{u} Aᵐᵒᵖ)
    let T : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ) :=
      ModuleCat.shortComplexOfCompEqZero
        (LinearMap.ker π).subtype
        π
        (by ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx)
    have hT : T.ShortExact :=
      ModuleCat.shortComplex_shortExact T
        (LinearMap.exact_subtype_ker_map π)
        (Submodule.subtype_injective _)
        hπ
    have hC₀ : ∀ z : Ext.{u} (ModuleCat.of Aᵐᵒᵖ C₀) Y (n + 1), z = 0 := by
      have h0 := hterms 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, ExactResolutionChain.term_succ_zero] at h0
      exact h0
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hr' : _ ≤ n' := Nat.le_of_succ_le_succ hr
    have hker_vanish : ∀ z : Ext.{u} T.X₁ Y (n' + 1), z = 0 := by
      refine ih hr' fun j hj z ↦ ?_
      have heq : (n' + 1 - (j + 1)) + 1 = (n' - j) + 1 := by omega
      have hcast : ∀ {m₁ m₂ : ℕ}, m₁ = m₂ →
          (∀ w : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (tail.term j hj)) Y m₁, w = 0) →
          ∀ w : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (tail.term j hj)) Y m₂, w = 0 := by
        rintro _ _ rfl hw w
        exact hw w
      exact hcast heq (hterms (j + 1) (Nat.succ_le_succ hj)) z
    exact ext_X₃_eq_zero_of_contravariant hT Y (n' + 1) hC₀ hker_vanish e

private lemma hasInjectiveDimensionLE_of_ddellAlg_le {A : Type u} [Ring A]
    [IsArtinianRing Aᵐᵒᵖ] {d : ℕ} (hdd : ddellAlg A ≤ (d : ℕ))
    {N : ℕ} (Y : ModuleCat.{u} Aᵐᵒᵖ) [HasInjectiveDimensionLE Y N] :
    HasInjectiveDimensionLE Y d := by
  induction N generalizing Y with
  | zero => exact hasInjectiveDimensionLT_of_ge Y 1 (d + 1) (by lia)
  | succ n ih =>
    by_cases hnd : n + 1 ≤ d
    · exact hasInjectiveDimensionLT_of_ge Y (n + 1 + 1) (d + 1) (by lia)
    · have hdn : d ≤ n := by lia
      have hYn : HasInjectiveDimensionLE Y n := by
        refine ModuleCat.hasInjectiveDimensionLE_of_quotients Y n fun I ↦ ?_
        refine ⟨fun x y ↦ ?_⟩
        have hsimple : ∀ (S : Type u) [AddCommGroup S] [Module Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S],
            ∀ e : Ext.{u} (ModuleCat.of Aᵐᵒᵖ S) Y (n + 1), e = 0 := by
          intro S _ _ _
          have hS_dd : (ddellMod A S : WithBot ℕ∞) ≤ (d : ℕ) :=
            le_trans (le_iSup_of_le S (le_iSup_of_le ‹AddCommGroup S› (le_iSup_of_le ‹Module Aᵐᵒᵖ S›
              (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ S ↦ (ddellMod A S : WithBot ℕ∞))
                ‹IsSimpleModule Aᵐᵒᵖ S›)))) hdd
          have hS_dd' : ddellMod A S ≤ (d : ℕ) := WithBot.coe_le_coe.mp hS_dd
          have hlt : ddellMod A S < ((d + 1 : ℕ) : ℕ∞) :=
            lt_of_le_of_lt hS_dd' (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d))
          rcases (sInf_lt_iff.mp hlt) with ⟨x_dd, ⟨m, r, rfl, hrm, M₀, _, _, eM, ch, hterms⟩, hxd⟩
          have hmd : m ≤ d := ENat.natCast_lt_natCast.mp hxd |> Nat.lt_succ_iff.mp
          have hrn : r ≤ n := le_trans hrm (le_trans hmd hdn)
          refine ext_eq_zero_of_linearEquiv eM Y (n + 1)
            (ext_chain_shift ch Y hrn (fun i hi e ↦ ?_))
          have hk_le : kdellMod A (i + 1) (ch.term i hi) ≤ ((m - i : ℕ) : ℕ∞) := hterms i hi
          have hk_lt : kdellMod A (i + 1) (ch.term i hi) < ((m - i + 1 : ℕ) : ℕ∞) :=
            lt_of_le_of_lt hk_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
          rcases (sInf_lt_iff.mp hk_lt) with ⟨x_k, ⟨q, rfl, Z, _, _, _, hsum⟩, hxq⟩
          have hq_le : q ≤ m - i := ENat.natCast_lt_natCast.mp hxq |> Nat.lt_succ_iff.mp
          have hir : i ≤ d := le_trans hi (le_trans hrm hmd)
          have hmn : m ≤ n := le_trans hmd hdn
          have hq_ni : q ≤ n - i := le_trans hq_le (Nat.sub_le_sub_right hmn i)
          have hin : i ≤ n := le_trans hir hdn
          let b : ℕ := n - i - q
          have hb_eq : (n - i) + 1 = b + q + 1 := by dsimp only [b]; omega
          have hd_le : n + 1 ≤ b + (q + (i + 1)) := by dsimp only [b]; omega
          have hsyz_Z : ∀ z : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (syzygy Aᵐᵒᵖ (q + (i + 1)) Z))
              Y (b + 1), z = 0 :=
            ext_syzygy_eq_zero_of_hasInjectiveDimensionLE hd_le Z Y
          have hsyz_C : ∀ z : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (syzygy Aᵐᵒᵖ q (ch.term i hi)))
              Y (b + 1), z = 0 :=
            ext_eq_zero_of_isStableDirectSummand hsum Y hsyz_Z
          have hshift : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
              (z : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (ch.term i hi)) Y k₁),
              (∀ w : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (ch.term i hi)) Y k₂, w = 0) → z = 0 := by
            rintro _ _ rfl z hz
            exact hz z
          exact hshift ((n - i) + 1) (b + q + 1) hb_eq e
            (ext_eq_zero_of_ext_syzygy_eq_zero q b (ch.term i hi) Y hsyz_C)
        have hlen_lt : Module.length Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I) < ⊤ := Module.length_ne_top.lt_top
        let l := (Module.length Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I)).toNat
        have hl : Module.length Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I) ≤ (l : ℕ∞) :=
          (ENat.natCast_toNat hlen_lt.ne).ge
        have hquot : ∀ z : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I)) Y (n + 1), z = 0 :=
          ext_eq_zero_of_simple_ext_eq_zero Y (n + 1) hsimple l (Aᵐᵒᵖ ⧸ I) hl
        have hshrink : ∀ z : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Shrink.{u} (Aᵐᵒᵖ ⧸ I))) Y (n + 1),
            z = 0 :=
          ext_eq_zero_of_linearEquiv (Shrink.linearEquiv Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I)).symm Y (n + 1) hquot
        rw [hshrink x, hshrink y]
      exact ih Y

/-- Over a semiprimary ring `B`, any module `M` whose character module `M⁺` is injective is
projective (Bass's theorem for semiprimary rings). -/
private lemma moduleProjective_of_injective_characterModule {B : Type u} [Ring B]
    [IsSemiprimaryRing B] (M : Type u) [AddCommGroup M] [Module B M]
    [Module.Injective Bᵐᵒᵖ (CharacterModule M)] : Module.Projective B M := by
  classical
  have hker_of_cover : ∀ (P : Type u) [AddCommGroup P] [Module B P] [Module.Projective B P]
      (p : P →ₗ[B] M), Function.Surjective p → LinearMap.ker p ≤ Module.jacobson B P →
      LinearMap.ker p = ⊥ := by
    intro P _ _ _ p hp_surj hp_jac
    let K : Submodule B P := LinearMap.ker p
    have hex : Function.Exact K.subtype p := LinearMap.exact_subtype_ker_map p
    obtain ⟨ρ, hρ⟩ := Module.Injective.extension_property Bᵐᵒᵖ (CharacterModule M) _ _
      (CharacterModule.opDual p)
      (CharacterModule.opDual_injective_of_surjective p hp_surj) LinearMap.id
    have hdual := (Function.Exact.split_tfae'
      (@CharacterModule.exact_opDual B _ P _ _ M _ _ K _ _ K.subtype p hex)).out 2 1
    obtain ⟨-, σ, hσ0⟩ := hdual.mp
      ⟨CharacterModule.opDual_surjective_of_injective _ (Submodule.injective_subtype _), ρ, hρ⟩
    have hσ : ∀ (χ : CharacterModule K) (w : K), σ χ w.1 = χ w := fun χ w ↦ by
      simpa [LinearMap.comp_apply, CharacterModule.opDual_apply] using
        DFunLike.congr_fun (LinearMap.congr_fun hσ0 χ) w
    let eB : Module.Basis P B (P →₀ B) := Finsupp.basisSingleOne
    let rP : (P →₀ B) →ₗ[B] P := eB.constr ℕ _root_.id
    have hrP_surj : Function.Surjective rP := fun y ↦ ⟨eB y, eB.constr_basis ℕ _root_.id y⟩
    obtain ⟨sP, hsP⟩ := Module.projective_lifting_property rP LinearMap.id hrP_surj
    have hjac_map : ∀ (f : P →ₗ[B] B) (z : P), z ∈ Module.jacobson B P → f z ∈ Ring.jacobson B := by
      intro f z hz
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro I hI
      by_cases htop : Submodule.comap f I = ⊤
      · have hmem : z ∈ Submodule.comap f I := htop ▸ trivial
        exact hmem
      · have hcoatom : IsCoatom (Submodule.comap f I) := by
          refine ⟨htop, fun N hlt ↦ ?_⟩
          rw [eq_top_iff]
          intro v _
          have hex_u : ∃ u ∈ N, u ∉ Submodule.comap f I := by
            by_contra hall
            push Not at hall
            exact not_le_of_gt hlt hall
          rcases hex_u with ⟨u, huN, huI⟩
          have hfu : f u ∉ I := huI
          change Ideal.IsMaximal I at hI
          rw [Ideal.isMaximal_iff] at hI
          have h1I : (1 : B) ∈ Ideal.span {f u} ⊔ I :=
            hI.2 (Ideal.span {f u} ⊔ I) (f u) le_sup_right hfu
              (Submodule.mem_sup_left (Ideal.subset_span rfl))
          rw [Submodule.mem_sup] at h1I
          rcases h1I with ⟨a, ha, j, hj, haj⟩
          rw [Submodule.mem_span_singleton] at ha
          rcases ha with ⟨c, rfl⟩
          have hfv : f v = f ((f v * c) • u) + f v * j := by
            calc f v = f v * 1 := (mul_one _).symm
              _ = f v * (c • f u + j) := by rw [haj]
              _ = (f v * c) * f u + f v * j := by
                rw [smul_eq_mul, mul_add, mul_assoc]
              _ = f ((f v * c) • u) + f v * j := by
                rw [map_smul, smul_eq_mul]
          have hdiff : v - (f v * c) • u ∈ Submodule.comap f I := by
            have heq : f v - f ((f v * c) • u) = f v * j := by
              calc f v - f ((f v * c) • u)
                  = (f ((f v * c) • u) + f v * j) - f ((f v * c) • u) :=
                    congr_arg (· - f ((f v * c) • u)) hfv
                _ = f v * j := add_sub_cancel_left _ _
            rw [Submodule.mem_comap, map_sub, heq]
            exact I.smul_mem (f v) hj
          have hdiffN : v - (f v * c) • u ∈ N := le_of_lt hlt hdiff
          have hsmulN : (f v * c) • u ∈ N := N.smul_mem (f v * c) huN
          simpa using N.add_mem hdiffN hsmulN
        have hz_le : Module.jacobson B P ≤ Submodule.comap f I := sInf_le hcoatom
        exact hz_le hz
    have hK_le : K ≤ Ring.jacobson B • K := by
      intro z hz
      have hz_jac : z ∈ Module.jacobson B P := hp_jac hz
      let S : Finset P := (sP z).support
      have ha_jac : ∀ j : S, sP z j.1 ∈ Ring.jacobson B := fun j ↦
        hjac_map ((Finsupp.lapply j.1).comp sP) z hz_jac
      let Φ : (S → K) →+ K :=
        AddMonoidHom.mk' (fun y ↦ ∑ j : S, (sP z j.1) • y j) fun y y' ↦ by
          simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      have hz_mem : (⟨z, hz⟩ : K) ∈ Φ.range :=
        (Φ.mem_range_iff_forall_characterModule ⟨z, hz⟩).mpr fun χ hχ ↦ by
          have hkill : ∀ j : S, MulOpposite.op (sP z j.1) • χ = 0 := fun j ↦
            DFunLike.ext _ _ fun w ↦ by
              let sing : S → K := Pi.single (M := fun _ : S ↦ K) j w
              have hΦ : Φ sing = (sP z j.1) • w := by
                change ∑ k : S, (sP z k.1) • sing k = (sP z j.1) • w
                rw [Finset.sum_eq_single j]
                · simp [sing]
                · intro k _ hk
                  simp [sing, hk]
                · intro hnot
                  exact absurd (Finset.mem_univ j) hnot
              change χ ((sP z j.1) • w) = 0
              rw [← hΦ]
              exact hχ sing
          have hz_eq : z = ∑ j : S, (sP z j.1) • rP (eB j.1) := by
            have hsPz : sP z = ∑ j : S, (sP z j.1) • eB j.1 := by
              calc sP z = ∑ q ∈ S, Finsupp.single q (sP z q) := (Finsupp.sum_single (sP z)).symm
                _ = ∑ q ∈ S, (sP z q) • eB q :=
                  Finset.sum_congr rfl fun q _ ↦ by
                    change Finsupp.single q (sP z q) = (sP z q) • Finsupp.single q 1
                    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
                _ = ∑ j : S, (sP z j.1) • eB j.1 :=
                  (Finset.sum_coe_sort S fun q ↦ (sP z q) • eB q).symm
            calc z = rP (sP z) := (LinearMap.congr_fun hsP z).symm
              _ = rP (∑ j : S, (sP z j.1) • eB j.1) := by
                conv_lhs => rw [hsPz]
              _ = ∑ j : S, rP ((sP z j.1) • eB j.1) := map_sum rP _ _
              _ = ∑ j : S, (sP z j.1) • rP (eB j.1) :=
                Finset.sum_congr rfl fun j _ ↦ map_smul rP _ _
          calc χ ⟨z, hz⟩ = σ χ z := (hσ χ ⟨z, hz⟩).symm
            _ = σ χ (∑ j : S, (sP z j.1) • rP (eB j.1)) := by
              conv_lhs => rw [hz_eq]
            _ = ∑ j : S, σ χ ((sP z j.1) • rP (eB j.1)) := map_sum _ _ _
            _ = ∑ j : S, (MulOpposite.op (sP z j.1) • σ χ) (rP (eB j.1)) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [CharacterModule.mulOpposite_smul_apply, MulOpposite.unop_op]
            _ = ∑ j : S, σ (MulOpposite.op (sP z j.1) • χ) (rP (eB j.1)) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
            _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
              rw [hkill j, map_zero]
              rfl
      obtain ⟨y, hy⟩ := hz_mem
      have hz_sum : z = ∑ j : S, (sP z j.1) • (y j).1 := by
        simpa [Φ] using congr_arg Subtype.val hy.symm
      rw [hz_sum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul (ha_jac j) (y j).2
    have hK_pow : ∀ n : ℕ, K ≤ (Ring.jacobson B ^ n) • K := by
      intro n
      induction n with
      | zero =>
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact fun z hz ↦ by
          rw [← one_smul B z]
          exact Submodule.smul_mem_smul trivial hz
      | succ n ih =>
        rw [Submodule.pow_succ, Submodule.mul_smul]
        exact le_trans ih (Submodule.smul_le.mpr fun r hr x hx ↦
          Submodule.smul_mem_smul hr (hK_le hx))
    rcases IsSemiprimaryRing.isNilpotent (R := B) with ⟨k, hk⟩
    rw [eq_bot_iff]
    have hk' := hK_pow k
    rw [hk, Submodule.zero_eq_bot, Submodule.bot_smul] at hk'
    exact hk'
  have hcov := isProjectiveCover_projCoverMap B M
  have _ : Module.Projective B (projCoverMod B M) := hcov.projective
  let p : projCoverMod B M →ₗ[B] M := projCoverMap B M
  have hK_bot : LinearMap.ker p = ⊥ :=
    hker_of_cover (projCoverMod B M) p hcov.surjective fun x hx ↦ hcov.ker_le_jacobson hx
  have hinj : Function.Injective p := fun a b hab ↦ by
    have hpab : p (a - b) = 0 :=
      (LinearMap.map_sub (projCoverMap B M) a b).trans (sub_eq_zero.mpr hab)
    have hsub : a - b ∈ LinearMap.ker p := LinearMap.mem_ker.mpr hpab
    rw [hK_bot, Submodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective p ⟨hinj, hcov.surjective⟩)

private lemma hasProjectiveDimensionLE_of_characterModule {B : Type u} [Ring B]
    [IsSemiprimaryRing B] :
    ∀ (d : ℕ) (M : ModuleCat.{u} B)
      [HasInjectiveDimensionLE (ModuleCat.of Bᵐᵒᵖ (CharacterModule M)) d],
      HasProjectiveDimensionLE M d
  | 0, M, h => by
    simp only [HasInjectiveDimensionLE, zero_add] at h
    rw [← injective_iff_hasInjectiveDimensionLT_one,
      ← Module.injective_iff_injective_object Bᵐᵒᵖ _] at h
    have hp : Module.Projective B M := moduleProjective_of_injective_characterModule M
    have : Projective M := (IsProjective.iff_projective M).mp hp
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    infer_instance
  | d + 1, M, h => by
    let S := M.projectiveShortComplex
    have hS := M.shortExact_projectiveShortComplex
    have hSexact : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    refine (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr ?_
    let DS : ShortComplex (ModuleCat.{u} Bᵐᵒᵖ) :=
      ModuleCat.shortComplexOfCompEqZero
        (CharacterModule.opDual S.g.hom)
        (CharacterModule.opDual S.f.hom)
        (by
          ext χ x
          exact DFunLike.congr_fun
            ((CharacterModule.exact_opDual hSexact).apply_apply_eq_zero χ) x)
    have hDS : DS.ShortExact :=
      ModuleCat.shortComplex_shortExact DS
        (CharacterModule.exact_opDual hSexact)
        (CharacterModule.opDual_injective_of_surjective _
          ((ModuleCat.epi_iff_surjective _).mp hS.epi_g))
        (CharacterModule.opDual_surjective_of_injective _
          ((ModuleCat.mono_iff_injective _).mp hS.mono_f))
    have hinj : Injective DS.X₂ :=
      have : Module.Injective Bᵐᵒᵖ (CharacterModule S.X₂) :=
        CharacterModule.injective_of_projective
      Module.injective_object_of_injective_module _ _
    have hX₁_inj : HasInjectiveDimensionLE DS.X₃ d :=
      (hDS.hasInjectiveDimensionLT_X₃_iff d hinj).mpr
        (h : HasInjectiveDimensionLT DS.X₁ (d + 1 + 1))
    exact hasProjectiveDimensionLE_of_characterModule d S.X₁

private lemma hasInjectiveDimensionLE_characterModule_of_hasProjectiveDimensionLE
    {B : Type u} [Ring B] :
    ∀ (d : ℕ) (M : ModuleCat.{u} B) [HasProjectiveDimensionLE M d],
      HasInjectiveDimensionLE (ModuleCat.of Bᵐᵒᵖ (CharacterModule M)) d
  | 0, M, h => by
    simp only [HasProjectiveDimensionLE, zero_add] at h
    rw [← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective] at h
    have hinj : Module.Injective Bᵐᵒᵖ (CharacterModule M) :=
      CharacterModule.injective_of_projective
    have : Injective (ModuleCat.of Bᵐᵒᵖ (CharacterModule M)) :=
      Module.injective_object_of_injective_module _ _
    rw [HasInjectiveDimensionLE, zero_add, ← injective_iff_hasInjectiveDimensionLT_one]
    infer_instance
  | d + 1, M, h => by
    let S := M.projectiveShortComplex
    have hS := M.shortExact_projectiveShortComplex
    have hSexact : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    have hX₁ : HasProjectiveDimensionLE S.X₁ d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp h
    let DS : ShortComplex (ModuleCat.{u} Bᵐᵒᵖ) :=
      ModuleCat.shortComplexOfCompEqZero
        (CharacterModule.opDual S.g.hom)
        (CharacterModule.opDual S.f.hom)
        (by
          ext χ x
          exact DFunLike.congr_fun
            ((CharacterModule.exact_opDual hSexact).apply_apply_eq_zero χ) x)
    have hDS : DS.ShortExact :=
      ModuleCat.shortComplex_shortExact DS
        (CharacterModule.exact_opDual hSexact)
        (CharacterModule.opDual_injective_of_surjective _
          ((ModuleCat.epi_iff_surjective _).mp hS.epi_g))
        (CharacterModule.opDual_surjective_of_injective _
          ((ModuleCat.mono_iff_injective _).mp hS.mono_f))
    have hinj : Injective DS.X₂ :=
      have : Module.Injective Bᵐᵒᵖ (CharacterModule S.X₂) :=
        CharacterModule.injective_of_projective
      Module.injective_object_of_injective_module _ _
    have _ := hasInjectiveDimensionLE_characterModule_of_hasProjectiveDimensionLE d S.X₁
    exact (hDS.hasInjectiveDimensionLT_X₃_iff d hinj).mp
      (‹HasInjectiveDimensionLE (ModuleCat.of Bᵐᵒᵖ (CharacterModule S.X₁)) d› :
        HasInjectiveDimensionLT DS.X₃ (d + 1))

private lemma comap_isMaximal_of_ringEquiv {A₁ : Type*} {A₂ : Type*} [Ring A₁] [Ring A₂]
    (f : A₁ ≃+* A₂) (J : Ideal A₂) (hJ : J.IsMaximal) :
    (Ideal.comap f.toRingHom J).IsMaximal := by
  rw [Ideal.isMaximal_iff] at hJ ⊢
  refine ⟨fun h1J ↦ hJ.1 (by simpa using h1J), fun I y hle hy hyI ↦ ?_⟩
  have hfy : f y ∉ J := fun hmem ↦ hy hmem
  have hspan : (1 : A₂) ∈ Ideal.span {f y} ⊔ J :=
    hJ.2 (Ideal.span {f y} ⊔ J) (f y) le_sup_right hfy
      (Submodule.mem_sup_left (Ideal.subset_span rfl))
  rw [Submodule.mem_sup] at hspan
  rcases hspan with ⟨u, hu, j, hj, huj⟩
  rw [Submodule.mem_span_singleton] at hu
  rcases hu with ⟨c, rfl⟩
  have h1_eq : (1 : A₁) = f.symm c * y + f.symm j := by
    apply f.injective
    simpa [map_add, map_mul] using huj.symm
  rw [h1_eq]
  refine Submodule.add_mem _ (Submodule.smul_mem I (f.symm c) hyI) ?_
  have hj' : f.symm j ∈ Ideal.comap f.toRingHom J := by
    rw [Ideal.mem_comap]
    change f (f.symm j) ∈ J
    rwa [f.apply_symm_apply]
  exact hle hj'

/-- Transfer `IsSemiprimaryRing` along a ring equivalence. -/
lemma isSemiprimaryRing_of_ringEquiv {R₁ : Type u} {R₂ : Type v} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) [h1 : IsSemiprimaryRing R₁] : IsSemiprimaryRing R₂ := by
  have hjac : Ring.jacobson R₂ = Ideal.map e.toRingHom (Ring.jacobson R₁) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    rw [Ring.jacobson_eq_sInf_isMaximal, Ring.jacobson_eq_sInf_isMaximal]
    simp only [Submodule.mem_sInf]
    constructor
    · intro hx
      refine ⟨x, fun I hI ↦ ?_, rfl⟩
      have hmax : (Ideal.comap e.symm.toRingHom I).IsMaximal :=
        comap_isMaximal_of_ringEquiv e.symm I hI
      have hmem := hx (Ideal.comap e.symm.toRingHom I) hmax
      simpa using hmem
    · rintro ⟨x', hx', hxx'⟩ J hJ
      have hxeq : x' = x := e.injective hxx'
      subst hxeq
      have hmax : (Ideal.comap e.toRingHom J).IsMaximal := comap_isMaximal_of_ringEquiv e J hJ
      exact hx' (Ideal.comap e.toRingHom J) hmax
  have hquot : R₁ ⧸ Ring.jacobson R₁ ≃+* R₂ ⧸ Ring.jacobson R₂ :=
    Ideal.quotientEquiv (Ring.jacobson R₁) (Ring.jacobson R₂) e hjac
  refine ⟨hquot.isSemisimpleRing_iff.mp h1.isSemisimpleRing, ?_⟩
  rcases h1.isNilpotent with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpow : ∀ n : ℕ, Ideal.map e.toRingHom (Ring.jacobson R₁ ^ n) =
      (Ideal.map e.toRingHom (Ring.jacobson R₁)) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
      exact Ideal.map_top e.toRingHom
    | succ n ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ, ← ih]
      refine le_antisymm ?_ ?_
      · rw [Ideal.map_le_iff_le_comap, Ideal.mul_le]
        intro a ha b hb
        rw [Ideal.mem_comap, map_mul e.toRingHom a b]
        exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb)
      · rw [Ideal.mul_le]
        intro x' hx' y' hy'
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx' hy'
        rcases hx' with ⟨a, ha, rfl⟩
        rcases hy' with ⟨b, hb, rfl⟩
        rw [← map_mul e.toRingHom a b]
        exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul ha hb)
  rw [hjac, ← hpow, hk, Submodule.zero_eq_bot, Ideal.map_bot]
  rfl

/-- Theorem 2.2 (first inequality): for any Artin algebra `A`,
`Findim Aᵒᵖ ≤ ddell A`. -/
theorem FindimLeft_le_ddellAlg (A : Type u) [Ring A] [IsSemiprimaryRing A]
    [IsArtinianRing Aᵐᵒᵖ] :
    FindimLeft.{u, u} A ≤ ddellAlg A := by
  refine iSup_le fun M ↦ iSup_le fun _ ↦ ?_
  induction hdd : ddellAlg A using WithBot.recBotCoe with
  | bot =>
    have hno_simple :
        ∀ (S : Type u) [AddCommGroup S] [Module Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S], False := by
      intro S _ _ _
      have hle : (ddellMod A S : WithBot ℕ∞) ≤ ddellAlg A :=
        le_iSup_of_le S (le_iSup_of_le ‹AddCommGroup S› (le_iSup_of_le ‹Module Aᵐᵒᵖ S›
          (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ S ↦ (ddellMod A S : WithBot ℕ∞))
            ‹IsSimpleModule Aᵐᵒᵖ S›)))
      rw [hdd, le_bot_iff] at hle
      exact WithBot.coe_ne_bot hle
    have hsubA : Subsingleton Aᵐᵒᵖ := by
      by_contra hnot
      rw [not_subsingleton_iff_nontrivial] at hnot
      have hw : WellFounded (fun (I J : Ideal Aᵐᵒᵖ) ↦ I < J) := wellFounded_lt
      have hne : { I : Ideal Aᵐᵒᵖ | I ≠ ⊥ }.Nonempty := ⟨⊤, top_ne_bot⟩
      let I₀ := hw.min { I : Ideal Aᵐᵒᵖ | I ≠ ⊥ } hne
      have hatom : IsAtom I₀ := ⟨hw.min_mem _ hne, fun J hJ ↦ by
        by_contra hJ_ne
        exact hw.not_lt_min { I : Ideal Aᵐᵒᵖ | I ≠ ⊥ } hJ_ne hJ⟩
      have : IsSimpleModule Aᵐᵒᵖ I₀ := isSimpleModule_iff_isAtom.mpr hatom
      exact hno_simple I₀
    have hsubM : Subsingleton M := ⟨fun a b ↦ by
      have h10 : (1 : Aᵐᵒᵖᵐᵒᵖ) = 0 := congr_arg MulOpposite.op (hsubA.elim (1 : Aᵐᵒᵖ) 0)
      have h01 : (0 : Aᵐᵒᵖᵐᵒᵖ) = 1 := congr_arg MulOpposite.op (hsubA.elim (0 : Aᵐᵒᵖ) 1)
      calc a = (1 : Aᵐᵒᵖᵐᵒᵖ) • a := (one_smul Aᵐᵒᵖᵐᵒᵖ a).symm
        _ = (0 : Aᵐᵒᵖᵐᵒᵖ) • a := by rw [h10]
        _ = 0 := zero_smul Aᵐᵒᵖᵐᵒᵖ a
        _ = (0 : Aᵐᵒᵖᵐᵒᵖ) • b := (zero_smul Aᵐᵒᵖᵐᵒᵖ b).symm
        _ = (1 : Aᵐᵒᵖᵐᵒᵖ) • b := by rw [h01]
        _ = b := one_smul Aᵐᵒᵖᵐᵒᵖ b⟩
    have hzero : Limits.IsZero M := ModuleCat.isZero_iff_subsingleton.mpr hsubM
    rw [(projectiveDimension_eq_bot_iff M).mpr hzero]
  | coe d =>
    induction d with
    | top => exact le_top
    | coe d =>
      suffices hle : HasProjectiveDimensionLE M d from
        (projectiveDimension_le_iff M d).mpr hle
      obtain ⟨N, hN⟩ : ∃ N : ℕ, projectiveDimension M ≤ (N : ℕ) := by
        induction hpd : projectiveDimension M using WithBot.recBotCoe with
        | bot => exact ⟨0, bot_le⟩
        | coe k =>
          induction k with
          | top => exact absurd hpd ‹_›
          | coe k => exact ⟨k, le_rfl⟩
      have hpdN : HasProjectiveDimensionLE M N := (projectiveDimension_le_iff M N).mp hN
      have _ : IsSemiprimaryRing Aᵐᵒᵖᵐᵒᵖ := isSemiprimaryRing_of_ringEquiv (RingEquiv.opOp A)
      have hcharN : HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖᵐᵒᵖᵐᵒᵖ (CharacterModule M)) N :=
        hasInjectiveDimensionLE_characterModule_of_hasProjectiveDimensionLE N M
      let e3 : Aᵐᵒᵖᵐᵒᵖᵐᵒᵖ ≃+* Aᵐᵒᵖ := (RingEquiv.opOp Aᵐᵒᵖ).symm
      have _ : RingHomInvPair (RingHomClass.toRingHom e3) (RingHomClass.toRingHom e3.symm) :=
        RingHomInvPair.of_ringEquiv e3
      have _ : RingHomInvPair (RingHomClass.toRingHom e3.symm) (RingHomClass.toRingHom e3) :=
        RingHomInvPair.of_ringEquiv e3.symm
      let modY : Module Aᵐᵒᵖ (CharacterModule M) :=
        Module.compHom (CharacterModule M) e3.symm.toRingHom
      let Y : ModuleCat.{u} Aᵐᵒᵖ := @ModuleCat.of Aᵐᵒᵖ _ (CharacterModule M) _ modY
      let φ : (ModuleCat.of Aᵐᵒᵖᵐᵒᵖᵐᵒᵖ (CharacterModule M)) ≃ₛₗ[RingHomClass.toRingHom e3] Y :=
        @LinearEquiv.mk Aᵐᵒᵖᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖ _ _
          (RingHomClass.toRingHom e3) (RingHomClass.toRingHom e3.symm) _ _
          (CharacterModule M) (CharacterModule M) _ _ _ modY
          ⟨⟨_root_.id, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ _root_.id (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hYN : HasInjectiveDimensionLE Y N :=
        (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv e3 φ N).mp hcharN
      have hYd : HasInjectiveDimensionLE Y d :=
        hasInjectiveDimensionLE_of_ddellAlg_le hdd.le (N := N) Y
      have hchard : HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖᵐᵒᵖᵐᵒᵖ (CharacterModule M)) d :=
        (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv e3 φ d).mpr hYd
      exact hasProjectiveDimensionLE_of_characterModule d M

/-- Theorem 2.2 (second inequality): `ddell A ≤ dell A`. -/
theorem ddellAlg_le_dellAlg (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ] :
    ddellAlg A ≤ dellAlg A := by
  refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  have hfinTop : Module.Finite Aᵐᵒᵖ (⊤ : Submodule Aᵐᵒᵖ S) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (⊤ : Submodule Aᵐᵒᵖ S))
  have : Module.Finite Aᵐᵒᵖ S := Module.Finite.equiv Submodule.topEquiv
  exact le_trans (WithBot.coe_le_coe.mpr (ddellMod_le_dellMod A S))
    (le_iSup_of_le S (le_iSup_of_le ‹AddCommGroup S› (le_iSup_of_le ‹Module Aᵐᵒᵖ S›
      (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ S ↦ (dellMod A S : WithBot ℕ∞))
        ‹IsSimpleModule Aᵐᵒᵖ S›))))

/-- Theorem 2.2 (third inequality): `dell A ≤ kdell A` for all `k ≥ 1`. -/
theorem dellAlg_le_kdellAlg (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    [IsNoetherianRing Aᵐᵒᵖ] {k : ℕ} (hk : 1 ≤ k) :
    dellAlg A ≤ kdellAlg A k := by
  refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  exact le_trans (WithBot.coe_le_coe.mpr (dellMod_le_kdellMod A hk S))
    (le_iSup_of_le S (le_iSup_of_le ‹AddCommGroup S› (le_iSup_of_le ‹Module Aᵐᵒᵖ S›
      (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ S ↦ (kdellMod A k S : WithBot ℕ∞))
        ‹IsSimpleModule Aᵐᵒᵖ S›))))

/-- Theorem 2.2 (`thm:dell, ddell bounds Findim`): for any Artin algebra `A` and `k ≥ 1`,
`Findim Aᵒᵖ ≤ ddell A ≤ dell A ≤ kdell A`. -/
theorem FindimLeft_le_ddellAlg_le_dellAlg_le_kdellAlg (A : Type u) [Ring A]
    [IsSemiprimaryRing A] [IsArtinianRing Aᵐᵒᵖ] {k : ℕ} (hk : 1 ≤ k) :
    FindimLeft.{u, u} A ≤ ddellAlg A ∧ ddellAlg A ≤ dellAlg A ∧ dellAlg A ≤ kdellAlg A k :=
  ⟨FindimLeft_le_ddellAlg A, ddellAlg_le_dellAlg A, dellAlg_le_kdellAlg A hk⟩

end Theorem22

/-! ### 3. Collapse of Invariants When Global Dimension Is Finite (Proposition 2.3) -/

section Proposition23

private lemma kdellMod_le_projectiveDimension {A : Type u} [Ring A] [IsArtinianRing Aᵐᵒᵖ]
    (k : ℕ) (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] {n : ℕ} [HasProjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ M) n] :
    kdellMod A k M ≤ (n : ℕ∞) := by
  have hproj : Module.Projective Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M) := by
    induction n generalizing M with
    | zero =>
      have : HasProjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ M) 0 := ‹_›
      simp only [HasProjectiveDimensionLE, zero_add] at this
      rw [← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective] at this
      exact Module.Projective.of_equiv (syzygyZeroEquiv Aᵐᵒᵖ M).symm
    | succ d ih =>
      obtain ⟨T, hT, hP, ⟨e₁⟩, ⟨e₃⟩⟩ := syzygy1_shortExact (S := Aᵐᵒᵖ) M
      have hX₃ : HasProjectiveDimensionLE T.X₃ (d + 1) :=
        ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
          (M := ModuleCat.of Aᵐᵒᵖ M) e₃.symm (d + 1)
      have hX₁ : HasProjectiveDimensionLE T.X₁ d :=
        (hT.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp hX₃
      have hsyz1 : HasProjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M)) d :=
        ModuleCat.hasProjectiveDimensionLE_of_linearEquiv e₁ d
      have : Module.Finite Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M) := by
        obtain ⟨e0⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (syzygyZeroEquiv Aᵐᵒᵖ M)
        have e1 : syzygy Aᵐᵒᵖ 1 M ≃ₗ[Aᵐᵒᵖ] syzygy1 Aᵐᵒᵖ M :=
          (syzygySuccEquiv Aᵐᵒᵖ 0 M).trans e0
        have : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 1 M) := moduleFinite_syzygy Aᵐᵒᵖ 1 M
        exact Module.Finite.equiv e1
      have hp : Module.Projective Aᵐᵒᵖ (syzygy Aᵐᵒᵖ d (syzygy1 Aᵐᵒᵖ M)) :=
        ih (syzygy1 Aᵐᵒᵖ M)
      obtain ⟨eadd⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ d 1 M
      obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (syzygyZeroEquiv Aᵐᵒᵖ M)
      have e1' : syzygy Aᵐᵒᵖ 1 M ≃ₗ[Aᵐᵒᵖ] syzygy1 Aᵐᵒᵖ M :=
        (syzygySuccEquiv Aᵐᵒᵖ 0 M).trans e1
      obtain ⟨ed⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ d e1'
      exact Module.Projective.of_equiv (eadd.trans ed).symm
  refine kdellMod_le_of_exists A (PUnit.{u + 1}) ?_
  have hfin_syz : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M) := moduleFinite_syzygy Aᵐᵒᵖ n M
  refine ⟨syzygy Aᵐᵒᵖ n M, inferInstance, inferInstance, hfin_syz, hproj, ?_⟩
  exact ⟨LinearMap.inr Aᵐᵒᵖ (syzygy Aᵐᵒᵖ (n + k) (PUnit.{u + 1})) (syzygy Aᵐᵒᵖ n M),
    LinearMap.snd Aᵐᵒᵖ (syzygy Aᵐᵒᵖ (n + k) (PUnit.{u + 1})) (syzygy Aᵐᵒᵖ n M),
    by ext x; rfl⟩

/-- `kdell A k ≤ gldim A` for every `k : ℕ`. -/
theorem kdellAlg_le_gldimRight (A : Type u) [Ring A] [IsArtinianRing Aᵐᵒᵖ] (k : ℕ) :
    kdellAlg A k ≤ gldimRight.{u, u} A := by
  induction hg : gldimRight.{u, u} A using WithBot.recBotCoe with
  | bot =>
    have hsub : Subsingleton Aᵐᵒᵖ := (TauCeti.globalDimension_eq_bot_iff.{u} Aᵐᵒᵖ).mp hg
    refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hS ↦ ?_
    exfalso
    have _ := IsSimpleModule.nontrivial Aᵐᵒᵖ S
    exact not_subsingleton S (Module.subsingleton Aᵐᵒᵖ S)
  | coe d =>
    induction d with
    | top => exact le_top
    | coe n =>
      refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
      have hfinTop : Module.Finite Aᵐᵒᵖ (⊤ : Submodule Aᵐᵒᵖ S) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (⊤ : Submodule Aᵐᵒᵖ S))
      have : Module.Finite Aᵐᵒᵖ S := Module.Finite.equiv Submodule.topEquiv
      have : HasProjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ S) n :=
        (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u} Aᵐᵒᵖ n).mp hg.le _
      exact WithBot.coe_le_coe.mpr (kdellMod_le_projectiveDimension k S)

/-- Proposition 2.3 (`prop:kddell is gldim when finite`): if `gldim A < ∞` for an Artin algebra
`A`, then for every `k ≥ 1`,
`gldim Aᵒᵖ = kdell Aᵒᵖ = ddell Aᵒᵖ = gldim A = kdell A = ddell A`. -/
theorem all_invariants_eq_of_gldimRight_lt_top (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (hg : gldimRight.{u, u} A < ⊤) {k : ℕ} (hk : 1 ≤ k) :
    have _ : IsArtinianRing A := isArtinian_of_tower R (S := A) (M := A) inferInstance
    have _ : IsArtinianRing Aᵐᵒᵖ := isArtinian_of_tower R (S := Aᵐᵒᵖ) (M := Aᵐᵒᵖ) inferInstance
    have _ : IsSemiprimaryRing Aᵐᵒᵖᵐᵒᵖ := isSemiprimaryRing_of_ringEquiv (RingEquiv.opOp A)
    gldimLeft.{u, u} A = kdellAlg Aᵐᵒᵖ k ∧
    kdellAlg Aᵐᵒᵖ k = ddellAlg Aᵐᵒᵖ ∧
    ddellAlg Aᵐᵒᵖ = gldimRight.{u, u} A ∧
    gldimRight.{u, u} A = kdellAlg A k ∧
    kdellAlg A k = ddellAlg A := by
  have : IsArtinianRing A := isArtinian_of_tower R (S := A) (M := A) inferInstance
  have : IsArtinianRing Aᵐᵒᵖ := isArtinian_of_tower R (S := Aᵐᵒᵖ) (M := Aᵐᵒᵖ) inferInstance
  have : IsArtinianRing Aᵐᵒᵖᵐᵒᵖ :=
    isArtinian_of_tower R (S := Aᵐᵒᵖᵐᵒᵖ) (M := Aᵐᵒᵖᵐᵒᵖ) inferInstance
  have hg_eq : gldimLeft.{u, u} A = gldimRight.{u, u} A := by
    rw [gldimLeft_def, gldimRight_def]
    exact (TauCeti.globalDimension_mulOpposite_of_moduleFinite R A).symm
  have hgR_op : gldimRight.{u, u} Aᵐᵒᵖ = gldimLeft.{u, u} A := by
    rw [gldimRight_def, gldimLeft_def]
    exact (TauCeti.globalDimension_mulOpposite_of_moduleFinite R Aᵐᵒᵖ).trans
      (TauCeti.globalDimension_mulOpposite_of_moduleFinite R A)
  have hchainR := FindimLeft_le_ddellAlg_le_dellAlg_le_kdellAlg A hk
  have hchainL := FindimLeft_le_ddellAlg_le_dellAlg_le_kdellAlg Aᵐᵒᵖ hk
  have hkdellR : kdellAlg A k ≤ gldimRight.{u, u} A := kdellAlg_le_gldimRight A k
  have hkdellL : kdellAlg Aᵐᵒᵖ k ≤ gldimRight.{u, u} Aᵐᵒᵖ := kdellAlg_le_gldimRight Aᵐᵒᵖ k
  have hFindimR : FindimLeft.{u, u} A = gldimRight.{u, u} A :=
    (FindimRight_eq_gldimRight_of_ne_top Aᵐᵒᵖ (hgR_op ▸ hg_eq ▸ hg.ne)).trans
      (hgR_op.trans hg_eq)
  have hFindimL : FindimLeft.{u, u} Aᵐᵒᵖ = gldimLeft.{u, u} A := by
    have hopop : gldimRight.{u, u} Aᵐᵒᵖᵐᵒᵖ = gldimLeft.{u, u} A := by
      rw [gldimRight_def, gldimLeft_def]
      exact ((TauCeti.globalDimension_mulOpposite_of_moduleFinite R Aᵐᵒᵖᵐᵒᵖ).trans
        (TauCeti.globalDimension_mulOpposite_of_moduleFinite R Aᵐᵒᵖ)).trans
        (TauCeti.globalDimension_mulOpposite_of_moduleFinite R A)
    exact (FindimRight_eq_gldimRight_of_ne_top Aᵐᵒᵖᵐᵒᵖ
      (hopop ▸ hg_eq ▸ hg.ne)).trans hopop
  have h1 : gldimLeft.{u, u} A = kdellAlg Aᵐᵒᵖ k :=
    le_antisymm (hFindimL ▸ le_trans hchainL.1 (le_trans hchainL.2.1 hchainL.2.2))
      (hgR_op ▸ hkdellL)
  have h2 : kdellAlg Aᵐᵒᵖ k = ddellAlg Aᵐᵒᵖ :=
    le_antisymm (le_trans (hgR_op ▸ hkdellL) (hFindimL ▸ hchainL.1))
      (le_trans hchainL.2.1 hchainL.2.2)
  have h3 : ddellAlg Aᵐᵒᵖ = gldimRight.{u, u} A :=
    le_antisymm ((le_trans hchainL.2.1 hchainL.2.2).trans ((hgR_op ▸ hkdellL).trans hg_eq.le))
      (hg_eq ▸ hFindimL ▸ hchainL.1)
  have h4 : gldimRight.{u, u} A = kdellAlg A k :=
    le_antisymm (hFindimR ▸ le_trans hchainR.1 (le_trans hchainR.2.1 hchainR.2.2)) hkdellR
  have h5 : kdellAlg A k = ddellAlg A :=
    le_antisymm (le_trans hkdellR (hFindimR ▸ hchainR.1)) (le_trans hchainR.2.1 hchainR.2.2)
  exact ⟨h1, h2, h3, h4, h5⟩

end Proposition23

end Papers.arxiv_2406_00253
