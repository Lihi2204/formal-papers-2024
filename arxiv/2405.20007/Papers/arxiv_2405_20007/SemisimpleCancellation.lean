module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20007.CharacterTheory

import PaperLib.RingTheory.KrullSchmidt.Multiplicity
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Semisimplification Dimension Criterion, Krull–Schmidt Cancellation, and Schur Pairing

This module continues Section 2.1 of Shubhanshi Gupta, *"On the restriction of some irreducible
mod $p$ representations"* (`arXiv:2405.20007`), proving Corollary `\label{C}` together with the
Krull–Schmidt cancellation and Schur pairing lemmas used in Sections 3–4:

* `semisimplification_equiv_directSum_iff_finrank_eq` (`\label{C}`): dimension criterion for
  $V^{\mathrm{ss}} \cong \bigoplus_{i} W_i$ when $V$ and $\bigoplus_i W_i$ share the same
  ordinary character over $\overline{\mathbb{F}}_p$.
* `nonempty_equiv_of_prod_equiv_prod_left`, `nonempty_equiv_of_prod_equiv_prod_right`:
  Krull–Schmidt cancellation for finite-dimensional representations.
* `equivProdOfSurjectiveOfSemisimplification`: Schur pairing surjectivity criterion used in
  `\label{L2}` to deduce $V \cong W_1 \times W_2$ from $V^{\mathrm{ss}} \cong W_1 \times W_2$
  and surjective intertwining maps $V \twoheadrightarrow W_1$, $V \twoheadrightarrow W_2$.
-/

public section

namespace Papers.arxiv_2405_20007

open scoped MonoidAlgebra DirectSum

universe u v w w₁ w₂ z

section CorollaryC

variable {k : Type u} {G : Type v} {V : Type w} {ι : Type z} {U : ι → Type w₁}
  [Field k] [IsAlgClosed k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Fintype ι]
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)] [∀ i, FiniteDimensional k (U i)]

/-- **Corollary `\label{C}` (Gupta, Section 2.1).**
Let `W : ι → ...` be a finite family of pairwise non-isomorphic irreducible representations over an
algebraically closed field, such that `V` and `⨁ i, W i` have equal ordinary characters. Then
$V^{\mathrm{ss}} \cong \bigoplus_i W_i$ if and only if $\dim V = \sum_i \dim W_i$.

Note: we do not pre-assume `[V : W_i] ≥ 1`, since character equality together with
Theorem `\label{T5}` yields `[V : W_i] ≡ 1 (mod p)` (`p = ringChar k`) and hence `[V : W_i] ≥ 1`
(using `p ≠ 1` for any field). -/
theorem semisimplification_equiv_directSum_iff_finrank_eq
    (ρ : Representation k G V) (W : ∀ i, Representation k G (U i))
    (hW_irred : ∀ i, (W i).IsIrreducible)
    (hW_pair : Pairwise fun i j ↦ IsEmpty ((W i).Equiv (W j)))
    (hchar : ρ.character = (Representation.directSum W).character) :
    Nonempty ((semisimplification ρ).Equiv (Representation.directSum W)) ↔
      Module.finrank k V = ∑ i : ι, Module.finrank k (U i) := by
  classical
  have _ : CharP k (ringChar k) := ringChar.charP k
  have _ : IsSemisimpleModule k[G] (semisimplification ρ).asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
      (semisimplification ρ)).mp (isSemisimpleRepresentation_semisimplification ρ)
  have _ : Representation.IsSemisimpleRepresentation (Representation.directSum W) :=
    isSemisimpleRepresentation_directSum W hW_irred
  have hfinDS : Module.finrank k (⨁ i, U i) = ∑ i, Module.finrank k (U i) := by
    rw [(DirectSum.linearEquivFunOnFintype k ι U).finrank_eq, Module.finrank_pi_fintype]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hdim ↦ ?_⟩
  · rw [← finrank_semisimplification ρ, e.toLinearEquiv.finrank_eq, hfinDS]
  · have _ : IsNoetherian k[G] ρ.asModule := isNoetherian_asModule ρ
    have _ : IsArtinian k[G] ρ.asModule := isArtinian_asModule ρ
    have _ : IsNoetherian k[G] (Representation.directSum W).asModule :=
      isNoetherian_asModule (Representation.directSum W)
    have _ : IsArtinian k[G] (Representation.directSum W).asModule :=
      isArtinian_asModule (Representation.directSum W)
    have hge1 : ∀ i : ι,
        1 ≤ TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule := by
      intro i
      have hmod := brauerNesbitt_modEq_of_character_eq (ringChar k) hchar (W i) (hW_irred i)
      have hds_one : TauCeti.jordanHolderMultiplicity k[G]
          (Representation.directSum W).asModule (W i).asModule = 1 := by
        have _ : IsSimpleModule k[G] (W i).asModule :=
          (Representation.irreducible_iff_isSimpleModule_asModule (W i)).mp (hW_irred i)
        rw [jordanHolderMultiplicity_directSum_eq_natCard W hW_irred (W i).asModule]
        have hsub : {j : ι // Nonempty ((W i).asModule ≃ₗ[k[G]] (W j).asModule)} ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ ⟨i, ⟨LinearEquiv.refl k[G] _⟩⟩
            left_inv := fun ⟨j, hj⟩ ↦ by
              have hji : j = i := by
                by_contra hne
                rw [← TauCeti.Representation.nonempty_equiv_iff] at hj
                exact (hW_pair (Ne.symm hne)).false hj.some
              subst hji
              rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr hsub, Nat.card_unique]
      dsimp only at hmod
      rw [hds_one] at hmod
      by_contra! hlt
      have h0 : TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule = 0 := by omega
      rw [h0] at hmod
      have hmod1 : 1 % ringChar k = 0 := by simpa [Nat.ModEq, Nat.zero_mod] using hmod.symm
      rcases eq_or_ne (ringChar k) 0 with hp0 | hp0
      · simp [hp0] at hmod1
      · have hp1 : ringChar k ≤ 1 := Nat.le_of_dvd Nat.one_pos (Nat.dvd_of_mod_eq_zero hmod1)
        have hp_ne_one : ringChar k ≠ 1 := by
          intro hp1'
          have h1 : (1 : k) = 0 := by
            simpa only [Nat.cast_one] using
              (CharP.cast_eq_zero_iff k (ringChar k) 1).mpr (hp1' ▸ dvd_rfl)
          exact one_ne_zero h1
        omega
    let s := semisimplificationSeries ρ
    have hs_bot := semisimplificationSeries_head ρ
    have hs_top := semisimplificationSeries_last ρ
    have hpair_as : Pairwise fun i j : ι ↦
        IsEmpty ((W i).asModule ≃ₗ[k[G]] (W j).asModule) := by
      intro i j hij
      exact ⟨fun e ↦ (hW_pair hij).false ((TauCeti.Representation.nonempty_equiv_iff).mpr ⟨e⟩).some⟩
    have hcov_r : ∀ r : Fin s.length,
        ∃ j : ι, TauCeti.IsCompositionFactorAt s r (W j).asModule := by
      have hle_sum : ∑ i : ι,
          TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule *
            Module.finrank k (U i) ≤
          ∑ r : Fin s.length, Module.finrank k (SemisimplificationFactor ρ r) := by
        have hmult_sum : ∀ i : ι,
            TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule *
              Module.finrank k (U i) =
            ∑ r : Fin s.length,
              if TauCeti.IsCompositionFactorAt s r (W i).asModule
              then Module.finrank k (SemisimplificationFactor ρ r) else 0 := by
          intro i
          rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hs_bot hs_top
            (W i).asModule, TauCeti.compositionMultiplicity_eq_sum_ite, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs with hr
          · obtain ⟨er⟩ := TauCeti.isCompositionFactorAt_iff.mp hr
            rw [one_mul, (er.restrictScalars k).finrank_eq, (W i).asModuleEquiv.finrank_eq]
          · rw [zero_mul]
        simp_rw [hmult_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases hex : ∃ i : ι, TauCeti.IsCompositionFactorAt s r (W i).asModule
        · obtain ⟨i₀, hi₀⟩ := hex
          have huniq : ∀ i : ι, TauCeti.IsCompositionFactorAt s r (W i).asModule ↔ i = i₀ := by
            intro i
            refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ hi₀⟩
            by_contra hne
            obtain ⟨ei⟩ := TauCeti.isCompositionFactorAt_iff.mp hi
            obtain ⟨ei₀⟩ := TauCeti.isCompositionFactorAt_iff.mp hi₀
            exact (hpair_as hne).false (ei.symm.trans ei₀)
          simp_rw [huniq]
          simp only [Finset.sum_ite_eq' Finset.univ i₀, Finset.mem_univ, ↓reduceIte, le_rfl]
        · push Not at hex
          simp only [hex, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
      have hge_sum : ∑ i : ι, Module.finrank k (U i) ≤
          ∑ i : ι,
            TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule *
              Module.finrank k (U i) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left _ (hge1 i)
      have hV_sum : Module.finrank k V =
          ∑ r : Fin s.length, Module.finrank k (SemisimplificationFactor ρ r) := by
        rw [← finrank_semisimplification ρ]
        let eDir : SemisimplificationSpace ρ ≃ₗ[k]
            (∀ i : Fin s.length, SemisimplificationFactor ρ i) :=
          DirectSum.linearEquivFunOnFintype k (Fin s.length) (SemisimplificationFactor ρ)
        rw [eDir.finrank_eq, Module.finrank_pi_fintype]
      have heq_total : ∑ i : ι,
          (∑ r : Fin s.length,
            if TauCeti.IsCompositionFactorAt s r (W i).asModule
            then Module.finrank k (SemisimplificationFactor ρ r) else 0) =
          ∑ r : Fin s.length, Module.finrank k (SemisimplificationFactor ρ r) := by
        have : ∑ i : ι,
            TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule *
              Module.finrank k (U i) =
            ∑ r : Fin s.length, Module.finrank k (SemisimplificationFactor ρ r) :=
          le_antisymm hle_sum (by rw [← hV_sum, hdim]; exact hge_sum)
        rw [← this]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hs_bot hs_top
          (W i).asModule, TauCeti.compositionMultiplicity_eq_sum_ite, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hr
        · obtain ⟨er⟩ := TauCeti.isCompositionFactorAt_iff.mp hr
          rw [one_mul, (er.restrictScalars k).finrank_eq, (W i).asModuleEquiv.finrank_eq]
        · rw [zero_mul]
      rw [Finset.sum_comm] at heq_total
      have hterm_le : ∀ r ∈ (Finset.univ : Finset (Fin s.length)),
          (∑ i : ι, if TauCeti.IsCompositionFactorAt s r (W i).asModule
            then Module.finrank k (SemisimplificationFactor ρ r) else 0) ≤
          Module.finrank k (SemisimplificationFactor ρ r) := by
        intro r _
        by_cases hex : ∃ i : ι, TauCeti.IsCompositionFactorAt s r (W i).asModule
        · obtain ⟨i₀, hi₀⟩ := hex
          have huniq : ∀ i : ι, TauCeti.IsCompositionFactorAt s r (W i).asModule ↔ i = i₀ := by
            intro i
            refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ hi₀⟩
            by_contra hne
            obtain ⟨ei⟩ := TauCeti.isCompositionFactorAt_iff.mp hi
            obtain ⟨ei₀⟩ := TauCeti.isCompositionFactorAt_iff.mp hi₀
            exact (hpair_as hne).false (ei.symm.trans ei₀)
          simp_rw [huniq]
          simp only [Finset.sum_ite_eq' Finset.univ i₀, Finset.mem_univ, ↓reduceIte, le_rfl]
        · push Not at hex
          simp only [hex, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
      have hall_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq_total
      intro r
      have hr_eq := hall_eq r (Finset.mem_univ r)
      have _ : Nontrivial (SemisimplificationFactor ρ r) :=
        IsSimpleModule.nontrivial k[G] (SemisimplificationFactor ρ r)
      have hr_pos : 0 < Module.finrank k (SemisimplificationFactor ρ r) := Module.finrank_pos
      by_contra hno
      push Not at hno
      simp only [hno, ↓reduceIte, Finset.sum_const_zero] at hr_eq
      omega
    have hmult_eq_one : ∀ i : ι,
        TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule = 1 := by
      intro i
      have hmult_sum : ∀ j : ι,
          TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W j).asModule *
            Module.finrank k (U j) =
          ∑ r : Fin s.length,
            if TauCeti.IsCompositionFactorAt s r (W j).asModule
            then Module.finrank k (SemisimplificationFactor ρ r) else 0 := by
        intro j
        rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hs_bot hs_top
          (W j).asModule, TauCeti.compositionMultiplicity_eq_sum_ite, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hr
        · obtain ⟨er⟩ := TauCeti.isCompositionFactorAt_iff.mp hr
          rw [one_mul, (er.restrictScalars k).finrank_eq, (W j).asModuleEquiv.finrank_eq]
        · rw [zero_mul]
      have hterm_eq : ∀ r : Fin s.length,
          (∑ j : ι, if TauCeti.IsCompositionFactorAt s r (W j).asModule
            then Module.finrank k (SemisimplificationFactor ρ r) else 0) =
          Module.finrank k (SemisimplificationFactor ρ r) := by
        intro r
        obtain ⟨j₀, hj₀⟩ := hcov_r r
        have huniq : ∀ j : ι, TauCeti.IsCompositionFactorAt s r (W j).asModule ↔ j = j₀ := by
          intro j
          refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ hj₀⟩
          by_contra hne
          obtain ⟨ej⟩ := TauCeti.isCompositionFactorAt_iff.mp hj
          obtain ⟨ej₀⟩ := TauCeti.isCompositionFactorAt_iff.mp hj₀
          exact (hpair_as hne).false (ej.symm.trans ej₀)
        simp_rw [huniq]
        simp only [Finset.sum_ite_eq' Finset.univ j₀, Finset.mem_univ, ↓reduceIte]
      have htot : ∑ j : ι,
          TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W j).asModule *
            Module.finrank k (U j) =
          ∑ j : ι, Module.finrank k (U j) := by
        simp_rw [hmult_sum]
        rw [Finset.sum_comm]
        simp_rw [hterm_eq]
        rw [← finrank_eq_sum_compositionSeries s hs_bot hs_top, ρ.asModuleEquiv.finrank_eq, hdim]
      have hle_j : ∀ j ∈ (Finset.univ : Finset ι),
          Module.finrank k (U j) ≤
            TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W j).asModule *
              Module.finrank k (U j) :=
        fun j _ ↦ Nat.le_mul_of_pos_left _ (hge1 j)
      have hall := (Finset.sum_eq_sum_iff_of_le hle_j).mp htot.symm i (Finset.mem_univ i)
      have hi_pos : 0 < Module.finrank k (U i) := (hW_irred i).finrank_pos
      have : TauCeti.jordanHolderMultiplicity k[G] ρ.asModule (W i).asModule *
          Module.finrank k (U i) = 1 * Module.finrank k (U i) := by
        simpa only [one_mul] using hall.symm
      exact Nat.mul_right_cancel hi_pos this
    have _ : (semisimplification ρ).IsSemisimpleRepresentation :=
      isSemisimpleRepresentation_semisimplification ρ
    have _ : IsNoetherian k[G] (semisimplification ρ).asModule :=
      isNoetherian_asModule (semisimplification ρ)
    have _ : IsArtinian k[G] (semisimplification ρ).asModule :=
      isArtinian_asModule (semisimplification ρ)
    refine nonempty_equiv_of_isSemisimple_of_jordanHolderMultiplicity_eq
      (semisimplification ρ) (Representation.directSum W) fun S _ _ hS ↦ ?_
    rw [jordanHolderMultiplicity_semisimplification ρ S]
    by_cases hhit : ∃ i : ι, Nonempty (S ≃ₗ[k[G]] (W i).asModule)
    · obtain ⟨i, ⟨e⟩⟩ := hhit
      have _ : IsSimpleModule k[G] (W i).asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule (W i)).mp (hW_irred i)
      rw [TauCeti.jordanHolderMultiplicity_congr (M := ρ.asModule) e,
        TauCeti.jordanHolderMultiplicity_congr (M := (Representation.directSum W).asModule) e,
        hmult_eq_one i, jordanHolderMultiplicity_directSum_eq_natCard W hW_irred (W i).asModule]
      have hsub : {j : ι // Nonempty ((W i).asModule ≃ₗ[k[G]] (W j).asModule)} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨i, ⟨LinearEquiv.refl k[G] _⟩⟩
          left_inv := fun ⟨j, hj⟩ ↦ by
            have hji : j = i := by
              by_contra hne
              rw [← TauCeti.Representation.nonempty_equiv_iff] at hj
              exact (hW_pair (Ne.symm hne)).false hj.some
            subst hji
            rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr hsub, Nat.card_unique]
    · push Not at hhit
      have hds0 : TauCeti.jordanHolderMultiplicity k[G]
          (Representation.directSum W).asModule S = 0 := by
        rw [jordanHolderMultiplicity_directSum_eq_natCard W hW_irred S]
        have _ : IsEmpty {i : ι // Nonempty (S ≃ₗ[k[G]] (W i).asModule)} :=
          ⟨fun ⟨i, hi⟩ ↦ (hhit i).false hi.some⟩
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      have hrho0 : TauCeti.jordanHolderMultiplicity k[G] ρ.asModule S = 0 := by
        by_contra hne
        obtain ⟨r, hr⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hs_bot hs_top S).mp hne
        obtain ⟨i, hi⟩ := hcov_r r
        obtain ⟨er⟩ := TauCeti.isCompositionFactorAt_iff.mp hr
        obtain ⟨ei⟩ := TauCeti.isCompositionFactorAt_iff.mp hi
        exact (hhit i).false (er.symm.trans ei)
      rw [hrho0, hds0]

end CorollaryC

section KrullSchmidtAndSchur

variable {k : Type u} {G : Type v}
  {V : Type w} {W₁ : Type w₁} {W₂ : Type w₂}
  [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
  [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]

/-- Left Krull–Schmidt cancellation for finite-dimensional representations:
if $V \times W_1 \cong V \times W_2$, then $W_1 \cong W_2$. -/
theorem nonempty_equiv_of_prod_equiv_prod_left
    {ρ : Representation k G V} {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (h : Nonempty ((ρ.prod σ₁).Equiv (ρ.prod σ₂))) :
    Nonempty (σ₁.Equiv σ₂) := by
  rw [TauCeti.Representation.nonempty_equiv_iff] at h ⊢
  obtain ⟨e⟩ := h
  have e' : (ρ.asModule × σ₁.asModule) ≃ₗ[k[G]] (ρ.asModule × σ₂.asModule) :=
    (Representation.prodAsModuleEquiv ρ σ₁).symm.trans
      (e.trans (Representation.prodAsModuleEquiv ρ σ₂))
  have _ : IsNoetherian k[G] ρ.asModule := isNoetherian_asModule ρ
  have _ : IsArtinian k[G] ρ.asModule := isArtinian_asModule ρ
  have _ : IsNoetherian k[G] σ₁.asModule := isNoetherian_asModule σ₁
  have _ : IsArtinian k[G] σ₁.asModule := isArtinian_asModule σ₁
  have _ : IsNoetherian k[G] σ₂.asModule := isNoetherian_asModule σ₂
  have _ : IsArtinian k[G] σ₂.asModule := isArtinian_asModule σ₂
  let eLift₁ : ULift.{w₂} σ₁.asModule ≃ₗ[k[G]] σ₁.asModule := ULift.moduleEquiv
  let eLift₂ : ULift.{w₁} σ₂.asModule ≃ₗ[k[G]] σ₂.asModule := ULift.moduleEquiv
  have _ : FiniteDimensional k (ULift.{w₂} σ₁.asModule) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := k) (M := σ₁.asModule)).symm
  have _ : FiniteDimensional k (ULift.{w₁} σ₂.asModule) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := k) (M := σ₂.asModule)).symm
  have _ : IsNoetherian k[G] (ULift.{w₂} σ₁.asModule) := isNoetherian_of_tower k inferInstance
  have _ : IsArtinian k[G] (ULift.{w₂} σ₁.asModule) := isArtinian_of_tower k inferInstance
  have _ : IsNoetherian k[G] (ULift.{w₁} σ₂.asModule) := isNoetherian_of_tower k inferInstance
  have _ : IsArtinian k[G] (ULift.{w₁} σ₂.asModule) := isArtinian_of_tower k inferInstance
  suffices hLift : Nonempty (ULift.{w₂} σ₁.asModule ≃ₗ[k[G]] ULift.{w₁} σ₂.asModule) by
    obtain ⟨f⟩ := hLift
    exact ⟨eLift₁.symm.trans (f.trans eLift₂)⟩
  rw [Module.nonempty_linearEquiv_iff_forall_isIndecomposableModule_multiplicity_eq]
  intro Q hQ
  have hmult := TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (N := ↥Q) e'
  rw [TauCeti.indecomposableMultiplicity_prod, TauCeti.indecomposableMultiplicity_prod] at hmult
  have h1 : TauCeti.indecomposableMultiplicity k[G] (ULift.{w₂} σ₁.asModule) Q =
      TauCeti.indecomposableMultiplicity k[G] σ₁.asModule Q :=
    TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (N := ↥Q) eLift₁
  have h2 : TauCeti.indecomposableMultiplicity k[G] (ULift.{w₁} σ₂.asModule) Q =
      TauCeti.indecomposableMultiplicity k[G] σ₂.asModule Q :=
    TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (N := ↥Q) eLift₂
  omega

/-- Right Krull–Schmidt cancellation for finite-dimensional representations:
if $W_1 \times V \cong W_2 \times V$, then $W_1 \cong W_2$. -/
theorem nonempty_equiv_of_prod_equiv_prod_right
    {ρ : Representation k G V} {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (h : Nonempty ((σ₁.prod ρ).Equiv (σ₂.prod ρ))) :
    Nonempty (σ₁.Equiv σ₂) := by
  obtain ⟨e⟩ := h
  let s₁ : (ρ.prod σ₁).Equiv (σ₁.prod ρ) :=
    Representation.Equiv.mk (LinearEquiv.prodComm k V W₁) fun g ↦ rfl
  let s₂ : (σ₂.prod ρ).Equiv (ρ.prod σ₂) :=
    Representation.Equiv.mk (LinearEquiv.prodComm k W₂ V) fun g ↦ rfl
  exact nonempty_equiv_of_prod_equiv_prod_left ⟨s₁.trans (e.trans s₂)⟩

/-- **Schur pairing surjectivity criterion (used in Lemma `\label{L2}`).**
If `V` has `dim V = dim W₁ + dim W₂` (for instance when `V^ss ≅ W₁ ⊕ W₂`), where `W₁, W₂` are
non-isomorphic irreducible representations, and `f₁ : V →ₗ W₁`, `f₂ : V →ₗ W₂` are both surjective
`G`-intertwining maps, then `f₁.prod f₂` is an equivalence `V ≃ W₁ × W₂`. -/
noncomputable def equivProdOfSurjective
    {ρ : Representation k G V} {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (h₁ : σ₁.IsIrreducible) (h₂ : σ₂.IsIrreducible)
    (hne : IsEmpty (σ₁.Equiv σ₂))
    (hdim : Module.finrank k V = Module.finrank k W₁ + Module.finrank k W₂)
    (f₁ : ρ.IntertwiningMap σ₁) (hf₁ : Function.Surjective f₁)
    (f₂ : ρ.IntertwiningMap σ₂) (hf₂ : Function.Surjective f₂) :
    ρ.Equiv (σ₁.prod σ₂) := by
  let f : ρ.IntertwiningMap (σ₁.prod σ₂) := f₁.prod f₂
  have hf_surj : Function.Surjective f := by
    let eP := σ₁.prodAsModuleEquiv σ₂
    let R : Submodule k[G] (σ₁.prod σ₂).asModule := f.range.asSubmodule
    have hR1 : ∀ w₁ : σ₁.asModule, ∃ w₂ : σ₂.asModule, eP.symm (w₁, w₂) ∈ R := by
      intro w₁
      obtain ⟨v, hv⟩ := hf₁ (σ₁.asModuleEquiv w₁)
      refine ⟨σ₂.asModuleEquiv.symm (f₂ v), v, ?_⟩
      dsimp only [eP]
      rw [Representation.prodAsModuleEquiv_symm_apply]
      change (σ₁.prod σ₂).asModuleEquiv.symm (f v) =
        (σ₁.prod σ₂).asModuleEquiv.symm
          (σ₁.asModuleEquiv w₁, σ₂.asModuleEquiv (σ₂.asModuleEquiv.symm (f₂ v)))
      congr 1
      rw [LinearEquiv.apply_symm_apply]
      exact Prod.ext hv rfl
    have hR2 : ∀ w₂ : σ₂.asModule, ∃ w₁ : σ₁.asModule, eP.symm (w₁, w₂) ∈ R := by
      intro w₂
      obtain ⟨v, hv⟩ := hf₂ (σ₂.asModuleEquiv w₂)
      refine ⟨σ₁.asModuleEquiv.symm (f₁ v), v, ?_⟩
      dsimp only [eP]
      rw [Representation.prodAsModuleEquiv_symm_apply]
      change (σ₁.prod σ₂).asModuleEquiv.symm (f v) =
        (σ₁.prod σ₂).asModuleEquiv.symm
          (σ₁.asModuleEquiv (σ₁.asModuleEquiv.symm (f₁ v)), σ₂.asModuleEquiv w₂)
      congr 1
      rw [LinearEquiv.apply_symm_apply]
      exact Prod.ext rfl hv
    let i₁ : σ₁.asModule →ₗ[k[G]] (σ₁.prod σ₂).asModule :=
      eP.symm.toLinearMap ∘ₗ LinearMap.inl k[G] σ₁.asModule σ₂.asModule
    let p₁ : (σ₁.prod σ₂).asModule →ₗ[k[G]] σ₁.asModule :=
      LinearMap.fst k[G] σ₁.asModule σ₂.asModule ∘ₗ eP.toLinearMap
    let p₂ : (σ₁.prod σ₂).asModule →ₗ[k[G]] σ₂.asModule :=
      LinearMap.snd k[G] σ₁.asModule σ₂.asModule ∘ₗ eP.toLinearMap
    have hi₁_inj : Function.Injective i₁ := eP.symm.injective.comp LinearMap.inl_injective
    have _ : IsSimpleModule k[G] σ₁.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ₁).mp h₁
    have _ : IsSimpleModule k[G] σ₂.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ₂).mp h₂
    have _ : IsSimpleModule k[G] (LinearMap.range i₁) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective i₁ hi₁_inj).symm
    have hi₁_disj_or_le : LinearMap.range i₁ ≤ R ∨ LinearMap.range i₁ ⊓ R = ⊥ := by
      by_cases hle : LinearMap.range i₁ ≤ R
      · exact Or.inl hle
      · right
        have ha : IsAtom (LinearMap.range i₁) := IsSimpleModule.isAtom
        rcases ha.le_iff.mp inf_le_left with hbot | heq
        · exact hbot
        · exact absurd (inf_eq_left.mp heq) hle
    have hR_top : R = ⊤ := by
      rcases hi₁_disj_or_le with hle | hdisj
      · rw [eq_top_iff]
        intro x _
        obtain ⟨w₁', hw₁'⟩ := hR2 (eP x).2
        have hdiff_in_i₁ : eP.symm ((eP x).1 - w₁', 0) ∈ LinearMap.range i₁ :=
          ⟨(eP x).1 - w₁', rfl⟩
        have hx_decomp : x = eP.symm ((eP x).1 - w₁', 0) + eP.symm (w₁', (eP x).2) := by
          apply eP.injective
          rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          ext <;> simp
        rw [hx_decomp]
        exact R.add_mem (hle hdiff_in_i₁) hw₁'
      · exfalso
        let q₂ : R →ₗ[k[G]] σ₂.asModule := p₂ ∘ₗ R.subtype
        let q₁ : R →ₗ[k[G]] σ₁.asModule := p₁ ∘ₗ R.subtype
        have hq₂_inj : Function.Injective q₂ := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro ⟨x, hxR⟩ hker
          rw [LinearMap.mem_ker] at hker
          have hx2 : (eP x).2 = 0 := hker
          have hx_in_i₁ : x ∈ LinearMap.range i₁ := by
            refine ⟨(eP x).1, ?_⟩
            apply eP.injective
            change eP (eP.symm ((eP x).1, 0)) = eP x
            rw [LinearEquiv.apply_symm_apply]
            exact Prod.ext rfl hx2.symm
          have hbot : x ∈ LinearMap.range i₁ ⊓ R := ⟨hx_in_i₁, hxR⟩
          rw [hdisj, Submodule.mem_bot] at hbot
          exact Subtype.ext hbot
        have hq₂_surj : Function.Surjective q₂ := by
          intro w₂
          obtain ⟨w₁, hw₁⟩ := hR2 w₂
          refine ⟨⟨_, hw₁⟩, ?_⟩
          change (eP (eP.symm (w₁, w₂))).2 = w₂
          rw [LinearEquiv.apply_symm_apply]
        have hq₁_surj : Function.Surjective q₁ := by
          intro w₁
          obtain ⟨w₂, hw₂⟩ := hR1 w₁
          refine ⟨⟨_, hw₂⟩, ?_⟩
          change (eP (eP.symm (w₁, w₂))).1 = w₁
          rw [LinearEquiv.apply_symm_apply]
        have _ : IsSimpleModule k[G] R :=
          IsSimpleModule.congr (LinearEquiv.ofBijective q₂ ⟨hq₂_inj, hq₂_surj⟩)
        have _ : Nontrivial σ₁.asModule := IsSimpleModule.nontrivial k[G] σ₁.asModule
        have hq₁_ne : q₁ ≠ 0 := by
          intro hz
          obtain ⟨x, hx⟩ := hq₁_surj (exists_ne (0 : σ₁.asModule)).choose
          rw [hz, LinearMap.zero_apply] at hx
          exact (exists_ne (0 : σ₁.asModule)).choose_spec hx.symm
        have hq₁_bij := LinearMap.bijective_of_ne_zero hq₁_ne
        let e₁₂ : σ₁.asModule ≃ₗ[k[G]] σ₂.asModule :=
          (LinearEquiv.ofBijective q₁ hq₁_bij).symm.trans
            (LinearEquiv.ofBijective q₂ ⟨hq₂_inj, hq₂_surj⟩)
        exact hne.false ((TauCeti.Representation.nonempty_equiv_iff).mpr ⟨e₁₂⟩).some
    intro y
    have hy : (σ₁.prod σ₂).asModuleEquiv.symm y ∈ R := by rw [hR_top]; trivial
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, (σ₁.prod σ₂).asModuleEquiv.symm.injective hv⟩
  have hbij : Function.Bijective f := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hf_surj, hf_surj⟩
    rw [Module.finrank_prod, hdim]
  exact Representation.IntertwiningMap.ofBijective f hbij

/-- Specialization of `equivProdOfSurjective` taking
`Nonempty ((semisimplification ρ).Equiv (σ₁.prod σ₂))`. -/
noncomputable def equivProdOfSurjectiveOfSemisimplification
    {ρ : Representation k G V} {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (h₁ : σ₁.IsIrreducible) (h₂ : σ₂.IsIrreducible)
    (hne : IsEmpty (σ₁.Equiv σ₂))
    (hss : Nonempty ((semisimplification ρ).Equiv (σ₁.prod σ₂)))
    (f₁ : ρ.IntertwiningMap σ₁) (hf₁ : Function.Surjective f₁)
    (f₂ : ρ.IntertwiningMap σ₂) (hf₂ : Function.Surjective f₂) :
    ρ.Equiv (σ₁.prod σ₂) :=
  equivProdOfSurjective h₁ h₂ hne
    (by
      obtain ⟨e⟩ := hss
      rw [← finrank_semisimplification ρ, e.toLinearEquiv.finrank_eq, Module.finrank_prod])
    f₁ hf₁ f₂ hf₂

end KrullSchmidtAndSchur

end Papers.arxiv_2405_20007

end
