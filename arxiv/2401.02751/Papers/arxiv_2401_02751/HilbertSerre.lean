module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal, "A convenient
   category to study asymptotic primes and related questions", arXiv:2401.02751,
   https://arxiv.org/abs/2401.02751, DOI: https://doi.org/10.1016/j.jpaa.2025.108071. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2401_02751.Defs
public import Papers.arxiv_2401_02751.PolynomialType

import PaperLib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Hilbert–Serre Polynomial Theorem over an Artinian Local Base

This module formalizes Bruns–Herzog Theorem 4.1.3 for a finitely generated `ℤ`-graded module `M`
over a standard graded algebra `B` over an Artinian local ring `A`, used in Sections 5 and 6 of
Tony J. Puthenpurakal, *A convenient category to study asymptotic primes and related questions*
(`arXiv:2401.02751`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.02751».hilbertPoly_gradedModule_of_artinian`: finite length of every graded
  piece, vanishing in sufficiently negative degrees, and polynomial type of `n ↦ ℓ_A(M_n)` of
  degree `< ringKrullDim B`.

## Source correspondence

* `main.tex`:
  * Section 5 (`\label{amao}`, lines 595–596) and Section 6 (line 636), citing Bruns–Herzog
    Theorem 4.1.3.

## Formalization notes

None.
-/

public section

open scoped DirectSum BigOperators

namespace Papers.arxiv_2401_02751

section HilbertSerre

private lemma finiteType_of_adjoin_grade_one {A B : Type*} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] (ℬ : ℕ → Submodule A B) (hB₁ : Algebra.adjoin A (ℬ 1 : Set B) = ⊤)
    (hB₁_fg : Module.Finite A (ℬ 1)) :
    Algebra.FiniteType A B ∧
      ∃ r : ℕ, ringKrullDim B ≤ ringKrullDim A + (r : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := ℬ 1)
  let s' : Finset B := s.image Subtype.val
  have hadj : Algebra.adjoin A (s' : Set B) = ⊤ := by
    rw [← top_le_iff, ← hB₁, Algebra.adjoin_le_iff]
    intro x hx
    have hmem : ∀ w : ℬ 1, w ∈ Submodule.span A (s : Set (ℬ 1)) →
        (w : B) ∈ Algebra.adjoin A (s' : Set B) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul a y _ hy => exact Subalgebra.smul_mem _ hy a
    exact hmem ⟨x, hx⟩ (hs ▸ Submodule.mem_top)
  refine ⟨⟨⟨s', hadj⟩⟩, s'.card, ?_⟩
  have hev : Function.Surjective (MvPolynomial.aeval (R := A) (Subtype.val : s' → B)) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_coe, hadj]
  have hle := ringKrullDim_le_of_surjective _ hev
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card,
    Fintype.card_coe] at hle
  exact hle

private lemma moduleFinite_grade_of_artinian_base {A B : Type*} [CommRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ]
    (hB₀ : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra A B)) (hB₁ : Algebra.adjoin A (ℬ 1 : Set B) = ⊤)
    (hB₁_fg : Module.Finite A (ℬ 1)) (k : ℕ) :
    Module.Finite A (ℬ k) := by
  have hft : Algebra.FiniteType A B := (finiteType_of_adjoin_grade_one ℬ hB₁ hB₁_fg).1
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have hk0 : Module.Finite (ℬ 0) (ℬ k) := GradedRing.moduleFinite_grade_of_isNoetherianRing ℬ k
  let φ : A →ₗ[A] ℬ 0 :=
    { toFun := fun a ↦ ⟨algebraMap A B a, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ a SetLike.GradedOne.one_mem⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (algebraMap A B) a b)
      map_smul' := fun a b ↦ Subtype.ext (by simp [Algebra.smul_def]) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp (hB₀ x hx)
    exact ⟨a, rfl⟩
  have h0 : Module.Finite A (ℬ 0) := Module.Finite.of_surjective φ hsurj
  have : IsScalarTower A (ℬ 0) (ℬ k) := ⟨fun a r x ↦ Subtype.ext <| by
    change (a • (r : B)) * (x : B) = a • ((r : B) * (x : B))
    rw [smul_mul_assoc]⟩
  exact Module.Finite.trans (ℬ 0) (ℬ k)

private lemma le_fold_min_of_mem {α : Type*} (s : Finset α) (f : α → ℤ) (c : ℤ)
    {x : α} (hx : x ∈ s) :
    s.fold min c f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx')

private lemma le_fold_max_of_mem {α : Type*} (s : Finset α) (f : α → ℤ) (c : ℤ)
    {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max c f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact (ih hx').trans (le_max_right _ _)

private lemma gradedModule_finiteness_and_lower_bound {A B M : Type*}
    [CommRing A] [IsArtinianRing A] [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ]
    (hB₀ : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra A B)) (hB₁ : Algebra.adjoin A (ℬ 1 : Set B) = ⊤)
    (hB₁_fg : Module.Finite A (ℬ 1))
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul ℬ ℳ] [Module.Finite B M] :
    (∀ n : ℤ, IsFiniteLength A (ℳ n)) ∧ (∃ n₀ : ℤ, ∀ n < n₀, ℳ n = ⊥) := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := B) (M := M)
  let P_idx : Finset (M × ℤ) :=
    G.biUnion fun g ↦ (DirectSum.decompose ℳ g).support.image fun j ↦ (g, j)
  let genSet (n : ℤ) : Set M :=
    { y : M | ∃ (p : P_idx) (b : ℬ (n - p.1.2).toNat),
      (n - p.1.2).toNat +ᵥ p.1.2 = n ∧ y = (b : B) • (DirectSum.decompose ℳ p.1.1 p.1.2 : M) }
  have hsmul_span : ∀ (n : ℤ) (w : M), w ∈ Submodule.span B (G : Set M) →
      ∀ (d₀ : ℕ) (r : ℬ d₀),
        (DirectSum.decompose ℳ ((r : B) • w) n : M) ∈ Submodule.span A (genSet n) := by
    intro n w hw
    induction hw using Submodule.span_induction with
    | mem g hg =>
      intro d₀ r
      have hdecomp_eq : (r : B) • g =
          ∑ j ∈ (DirectSum.decompose ℳ g).support,
            (r : B) • (DirectSum.decompose ℳ g j : M) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose ℳ g]
        rw [Finset.smul_sum]
      rw [hdecomp_eq, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hsmul_mem : (r : B) • (DirectSum.decompose ℳ g j : M) ∈ ℳ (d₀ +ᵥ j) :=
        SetLike.GradedSMul.smul_mem r.2 (DirectSum.decompose ℳ g j).2
      by_cases hdeg : d₀ +ᵥ j = n
      · rw [DirectSum.decompose_of_mem_same ℳ (hdeg ▸ hsmul_mem)]
        have hp_mem : (g, j) ∈ P_idx :=
          Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
        have hd₀_eq : (n - j).toNat = d₀ := by
          change (d₀ : ℤ) + j = n at hdeg
          omega
        refine Submodule.subset_span ⟨⟨(g, j), hp_mem⟩, ⟨(r : B), hd₀_eq ▸ r.2⟩, ?_, rfl⟩
        rw [hd₀_eq]; exact hdeg
      · rw [DirectSum.decompose_of_mem_ne ℳ hsmul_mem hdeg]
        exact Submodule.zero_mem _
    | zero => intro _ _; simp
    | add u v _ _ hu hv =>
      intro d₀ r
      rw [smul_add, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
      exact Submodule.add_mem _ (hu d₀ r) (hv d₀ r)
    | smul c u _ hu =>
      intro d₀ r
      rw [← mul_smul]
      have hdecomp_eq : ((r : B) * c) • u =
          ∑ k ∈ (DirectSum.decompose ℬ c).support,
            ((r : B) * (DirectSum.decompose ℬ c k : B)) • u := by
        conv_lhs => rw [← DirectSum.sum_support_decompose ℬ c]
        rw [Finset.mul_sum, Finset.sum_smul]
      rw [hdecomp_eq, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      have hmul_mem : (r : B) * (DirectSum.decompose ℬ c k : B) ∈ ℬ (d₀ + k) :=
        SetLike.mul_mem_graded r.2 (DirectSum.decompose ℬ c k).2
      exact hu (d₀ + k) ⟨(r : B) * (DirectSum.decompose ℬ c k : B), hmul_mem⟩
  have hmem_span : ∀ (n : ℤ) (x : M), x ∈ ℳ n → x ∈ Submodule.span A (genSet n) := by
    intro n x hxn
    have hx_top : x ∈ Submodule.span B (G : Set M) := by rw [hG]; exact Submodule.mem_top
    have hx_eq : x = (DirectSum.decompose ℳ ((1 : B) • x) n : M) := by
      rw [one_smul]
      exact (DirectSum.decompose_of_mem_same ℳ hxn).symm
    rw [hx_eq]
    exact hsmul_span n x hx_top 0 ⟨1, SetLike.GradedOne.one_mem⟩
  refine ⟨fun n ↦ ?_, ⟨P_idx.fold min 0 (fun p ↦ p.2), fun n hn ↦ ?_⟩⟩
  · have : ∀ p : P_idx, Module.Finite A (ℬ (n - p.1.2).toNat) := fun p ↦
      moduleFinite_grade_of_artinian_base ℬ hB₀ hB₁ hB₁_fg _
    let ψ : (Π p : P_idx, ℬ (n - p.1.2).toNat) →ₗ[A] ℳ n :=
      { toFun := fun f ↦ ⟨∑ p : P_idx,
          if (n - p.1.2).toNat +ᵥ p.1.2 = n then
            (f p : B) • (DirectSum.decompose ℳ p.1.1 p.1.2 : M)
          else 0,
          Submodule.sum_mem _ fun p _ ↦ by
            split_ifs with h
            · have hsmul : ∀ m, m = (n - p.1.2).toNat +ᵥ p.1.2 →
                  (f p : B) • (DirectSum.decompose ℳ p.1.1 p.1.2 : M) ∈ ℳ m := by
                rintro m rfl
                exact SetLike.GradedSMul.smul_mem (f p).2 (DirectSum.decompose ℳ p.1.1 p.1.2).2
              exact hsmul n h.symm
            · exact Submodule.zero_mem _⟩
        map_add' := fun f g ↦ Subtype.ext <| by
          simp only [Pi.add_apply, AddMemClass.coe_add]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> simp [add_smul]
        map_smul' := fun a f ↦ Subtype.ext <| by
          simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs
          · rw [smul_assoc]
          · rw [smul_zero] }
    have hsurj : Function.Surjective ψ := by
      rintro ⟨x, hxn⟩
      have himg : ∀ y : M, y ∈ Submodule.span A (genSet n) →
          ∃ f : Π p : P_idx, ℬ (n - p.1.2).toNat, (ψ f : M) = y := by
        intro y hy_span
        induction hy_span using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨p, b, hdeg, rfl⟩ := hz
          refine ⟨Function.update 0 p b, ?_⟩
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single p]
          · simp [hdeg]
          · intro q _ hqp
            simp [hqp]
          · intro hp_not
            exact absurd (Finset.mem_univ p) hp_not
        | zero => exact ⟨0, by rw [map_zero]; rfl⟩
        | add u v _ _ hu hv =>
          obtain ⟨fu, hfu⟩ := hu
          obtain ⟨fv, hfv⟩ := hv
          exact ⟨fu + fv, by rw [map_add, Submodule.coe_add, hfu, hfv]⟩
        | smul a u _ hu =>
          obtain ⟨fu, hfu⟩ := hu
          exact ⟨a • fu, by rw [map_smul, SetLike.val_smul, hfu]⟩
      obtain ⟨f, hf⟩ := himg x (hmem_span n x hxn)
      exact ⟨f, Subtype.ext hf⟩
    have : Module.Finite A (ℳ n) := Module.Finite.of_surjective ψ hsurj
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  · rw [Submodule.eq_bot_iff]
    intro x hxn
    have hzero : ∀ y : M, y ∈ Submodule.span A (genSet n) → y = 0 := by
      intro y hy_span
      induction hy_span using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨p, _, hdeg, _⟩ := hz
        have hle : P_idx.fold min 0 (fun q ↦ q.2) ≤ p.1.2 :=
          le_fold_min_of_mem P_idx (fun q ↦ q.2) 0 p.2
        change ((n - p.1.2).toNat : ℤ) + p.1.2 = n at hdeg
        omega
      | zero => rfl
      | add u v _ _ hu hv => rw [hu, hv, add_zero]
      | smul a u _ hu => rw [hu, smul_zero]
    exact hzero x (hmem_span n x hxn)

private lemma quotientPiece_props {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) (hB₀ : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra A B))
    (hB₁ : Algebra.adjoin A (ℬ 1 : Set B) = ⊤) (hB₁_fg : Module.Finite A (ℬ 1)) (I : Ideal B) :
    (∀ y ∈ TauCeti.GradedAlgebra.quotientPiece ℬ I 0, y ∈ (⊥ : Subalgebra A (B ⧸ I))) ∧
      Algebra.adjoin A (TauCeti.GradedAlgebra.quotientPiece ℬ I 1 : Set (B ⧸ I)) = ⊤ ∧
      Module.Finite A (TauCeti.GradedAlgebra.quotientPiece ℬ I 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ I).mp hy
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp (hB₀ x hx)
    exact Subalgebra.algebraMap_mem _ a
  · rw [← top_le_iff]
    intro q hq
    clear hq
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hb : b ∈ Algebra.adjoin A (ℬ 1 : Set B) := by rw [hB₁]; exact Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (TauCeti.GradedAlgebra.mk_mem_quotientPiece ℬ I hx)
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _ a
    | add x y _ _ hx hy =>
      rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]; exact mul_mem hx hy
  · let f : ℬ 1 →ₗ[A] TauCeti.GradedAlgebra.quotientPiece ℬ I 1 :=
      { toFun := fun x ↦
          ⟨Ideal.Quotient.mk I x.1, TauCeti.GradedAlgebra.mk_mem_quotientPiece ℬ I x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (Ideal.Quotient.mk I) x.1 y.1)
        map_smul' := fun a x ↦ Subtype.ext (map_smul ((I.mkQ).restrictScalars A) a x.1) }
    have hsurj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ I).mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact Module.Finite.of_surjective f hsurj

private def IsHomSubmod {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ] {B : Type*} [CommRing B]
    [Module B M] (N : Submodule B M) : Prop :=
  ∀ m ∈ N, ∀ j : ℤ, (DirectSum.decompose ℳ m j : M) ∈ N

private def subGrade {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (ℳ : ℤ → Submodule A M) {B : Type*} [CommRing B] [Algebra A B] [Module B M]
    [IsScalarTower A B M] (N : Submodule B M) (j : ℤ) : Submodule A N :=
  (ℳ j).comap (N.restrictScalars A).subtype

private noncomputable def quotGrade {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (ℳ : ℤ → Submodule A M) {B : Type*} [CommRing B] [Algebra A B] [Module B M]
    [IsScalarTower A B M] (N : Submodule B M) (j : ℤ) : Submodule A (M ⧸ N) :=
  (ℳ j).map ((N.restrictScalars A).mkQ)

@[instance_reducible]
private noncomputable def decompositionQuotGrade {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ] {N : Submodule B M}
    (hN : IsHomSubmod ℳ N) :
    DirectSum.Decomposition (quotGrade ℳ N) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_ |>.chooseDecomposition
  · rw [iSupIndep_def]
    intro n
    rw [disjoint_iff]
    ext q
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hq1, hq2⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · rcases hq1 with ⟨x, hxn, rfl⟩
      have hsup : ⨆ m ≠ n, quotGrade ℳ N m =
          (⨆ m ≠ n, ℳ m).map (N.restrictScalars A).mkQ := by
        simp only [quotGrade, Submodule.map_iSup]
        rfl
      rw [hsup] at hq2
      rcases hq2 with ⟨y, hy, hyq⟩
      have hdiff : x - y ∈ N := (Submodule.Quotient.eq (p := N)).mp hyq.symm
      have hcomp : (DirectSum.decompose ℳ (x - y) n : M) ∈ N := hN (x - y) hdiff n
      let projN : M →ₗ[A] ℳ n :=
        (DFinsupp.lapply n).comp (DirectSum.decomposeLinearEquiv ℳ).toLinearMap
      have hker_le : (⨆ m ≠ n, ℳ m) ≤ LinearMap.ker projN :=
        iSup₂_le fun m hmn z hzm ↦
          LinearMap.mem_ker.mpr (Subtype.ext (DirectSum.decompose_of_mem_ne ℳ hzm hmn))
      have hyn0 : (DirectSum.decompose ℳ y n : M) = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp (hker_le hy))
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        DirectSum.decompose_of_mem_same ℳ hxn, hyn0, sub_zero] at hcomp
      exact (Submodule.Quotient.mk_eq_zero N).mpr hcomp
    · subst h0; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · rw [eq_top_iff]
    rintro q _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
    have h_int : DirectSum.IsInternal ℳ := DirectSum.Decomposition.isInternal ℳ
    have hx : x ∈ ⨆ n, ℳ n := h_int.submodule_iSup_eq_top ▸ Submodule.mem_top
    have hmap := Submodule.mem_map_of_mem (f := (N.restrictScalars A).mkQ) hx
    rw [Submodule.map_iSup] at hmap
    exact hmap

private lemma gradedSMulQuotGrade {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (ℬ : ℕ → Submodule A B) (ℳ : ℤ → Submodule A M) [SetLike.GradedSMul ℬ ℳ]
    (N : Submodule B M) :
    SetLike.GradedSMul ℬ (quotGrade ℳ N) where
  smul_mem := by
    rintro i j b _ hb ⟨m, hm, rfl⟩
    exact ⟨b • m, SetLike.GradedSMul.smul_mem hb hm, rfl⟩

private lemma length_grade_eq_add_of_homogeneousSubmodule {A B M : Type*}
    [CommRing A] [IsArtinianRing A] [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ]
    (hB₀ : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra A B)) (hB₁ : Algebra.adjoin A (ℬ 1 : Set B) = ⊤)
    (hB₁_fg : Module.Finite A (ℬ 1))
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul ℬ ℳ] [Module.Finite B M] (N : Submodule B M) (j : ℤ) :
    (Module.length A (ℳ j)).toNat =
      (Module.length A (subGrade ℳ N j)).toNat + (Module.length A (quotGrade ℳ N j)).toNat := by
  let f : subGrade ℳ N j →ₗ[A] ℳ j :=
    { toFun := fun y ↦ ⟨y.1.1, y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g : ℳ j →ₗ[A] quotGrade ℳ N j :=
    { toFun := fun y ↦ ⟨Submodule.Quotient.mk y.1, ⟨y.1, y.2, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := fun x y h ↦
    Subtype.ext (Subtype.ext (congr_arg (fun z : ℳ j ↦ (z : M)) h))
  have hg : Function.Surjective g := by
    rintro ⟨_, ⟨m, hm, rfl⟩⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  have hex : Function.Exact f g := by
    intro y
    rw [Set.mem_range]
    refine ⟨fun hy0 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hmk : (Submodule.Quotient.mk y.1 : M ⧸ N) = 0 := congr_arg Subtype.val hy0
      have hyN : y.1 ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hmk
      exact ⟨⟨⟨y.1, hyN⟩, y.2⟩, rfl⟩
    · subst hz
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero N).mpr z.1.2
  have hlen := Module.length_eq_add_of_exact f g hf hg hex
  have hfl : IsFiniteLength A (ℳ j) :=
    (gradedModule_finiteness_and_lower_bound ℬ hB₀ hB₁ hB₁_fg ℳ).1 j
  have hne_top : Module.length A (ℳ j) ≠ ⊤ := Module.length_ne_top_iff.mpr hfl
  have h1 : Module.length A (subGrade ℳ N j) ≠ ⊤ := by
    intro htop
    rw [hlen, htop, top_add] at hne_top
    exact hne_top rfl
  have h2 : Module.length A (quotGrade ℳ N j) ≠ ⊤ := by
    intro htop
    rw [hlen, htop, add_top] at hne_top
    exact hne_top rfl
  rw [hlen, ENat.toNat_add h1 h2]

private lemma exists_homogeneousPrime_submodule {A B M : Type*}
    [CommRing A] [CommRing B] [IsNoetherianRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul ℬ ℳ] [Nontrivial M] :
    ∃ (P : Ideal B) (d : ℤ) (N₁ : Submodule B M),
      P.IsPrime ∧ P.IsHomogeneous ℬ ∧ IsHomSubmod ℳ N₁ ∧ N₁ ≠ ⊥ ∧
      (∀ n < d, subGrade ℳ N₁ n = ⊥) ∧
      (∀ m : ℕ, Nonempty (TauCeti.GradedAlgebra.quotientPiece ℬ P m ≃ₗ[A]
        subGrade ℳ N₁ ((m : ℤ) + d))) := by
  classical
  let 𝒮 : Set (Ideal B) :=
    { I | ∃ (d : ℤ) (x : M), x ∈ ℳ d ∧ x ≠ 0 ∧ I = (⊥ : Submodule B M).colon {x} }
  have h𝒮_ne : 𝒮.Nonempty := by
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hex : ∃ d ∈ (DirectSum.decompose ℳ m).support, (DirectSum.decompose ℳ m d : M) ≠ 0 := by
      by_contra! hall
      apply hm
      rw [← DirectSum.sum_support_decompose ℳ m]
      exact Finset.sum_eq_zero hall
    obtain ⟨d, _, hd_ne⟩ := hex
    exact ⟨_, d, (DirectSum.decompose ℳ m d : M), (DirectSum.decompose ℳ m d).2, hd_ne, rfl⟩
  obtain ⟨P, ⟨d, x, hxd, hx_ne, rfl⟩, hP_max⟩ :=
    set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing B› 𝒮 h𝒮_ne
  have hP_prime : ((⊥ : Submodule B M).colon {x}).IsPrime := by
    refine ⟨fun htop ↦ hx_ne ?_, fun {a b} hab ↦ ?_⟩
    · have h1 : (1 : B) ∈ (⊥ : Submodule B M).colon {x} := htop ▸ Submodule.mem_top
      simpa [Submodule.mem_colon_singleton] using h1
    · by_contra! hnot
      obtain ⟨ha, hb⟩ := hnot
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at ha hb hab
      have hex_a : ∃ i : ℕ, (DirectSum.decompose ℬ a i : B) • x ≠ 0 := by
        by_contra! hall
        apply ha
        rw [← DirectSum.sum_support_decompose ℬ a, Finset.sum_smul]
        exact Finset.sum_eq_zero fun i _ ↦ hall i
      have hex_b : ∃ j : ℕ, (DirectSum.decompose ℬ b j : B) • x ≠ 0 := by
        by_contra! hall
        apply hb
        rw [← DirectSum.sum_support_decompose ℬ b, Finset.sum_smul]
        exact Finset.sum_eq_zero fun j _ ↦ hall j
      let i₀ := Nat.find hex_a
      let j₀ := Nat.find hex_b
      have hi₀ : (DirectSum.decompose ℬ a i₀ : B) • x ≠ 0 := Nat.find_spec hex_a
      have hj₀ : (DirectSum.decompose ℬ b j₀ : B) • x ≠ 0 := Nat.find_spec hex_b
      let y : M := (DirectSum.decompose ℬ a i₀ : B) • x
      have hyd : y ∈ ℳ ((i₀ : ℤ) + d) :=
        SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ a i₀).2 hxd
      have hle_y : (⊥ : Submodule B M).colon {x} ≤ (⊥ : Submodule B M).colon {y} := by
        intro c hc
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hc ⊢
        change c • ((DirectSum.decompose ℬ a i₀ : B) • x) = 0
        rw [smul_comm, hc, smul_zero]
      have heq_y : (⊥ : Submodule B M).colon {y} = (⊥ : Submodule B M).colon {x} := by
        by_contra hne
        exact hP_max _ ⟨(i₀ : ℤ) + d, y, hyd, hi₀, rfl⟩ (lt_of_le_of_ne hle_y (Ne.symm hne))
      have hprod_zero : ((DirectSum.decompose ℬ a i₀ : B) *
          (DirectSum.decompose ℬ b j₀ : B)) • x = 0 := by
        have hdecomp_ab :
            (DirectSum.decompose ℳ ((a * b) • x) (((i₀ + j₀ : ℕ) : ℤ) + d) : M) = 0 := by
          rw [hab, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
        conv_lhs at hdecomp_ab =>
          rw [← DirectSum.sum_support_decompose ℬ a, ← DirectSum.sum_support_decompose ℬ b,
            Finset.sum_mul, Finset.sum_smul]
        rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at hdecomp_ab
        have hinner : ∀ i ∈ (DirectSum.decompose ℬ a).support,
            (DirectSum.decompose ℳ (((DirectSum.decompose ℬ a i : B) *
              ∑ j ∈ (DirectSum.decompose ℬ b).support, (DirectSum.decompose ℬ b j : B)) • x)
              (((i₀ + j₀ : ℕ) : ℤ) + d) : M) =
            if i = i₀ then ((DirectSum.decompose ℬ a i₀ : B) *
              (DirectSum.decompose ℬ b j₀ : B)) • x else 0 := by
          intro i _
          rw [Finset.mul_sum, Finset.sum_smul, DirectSum.decompose_sum,
            DFinsupp.finsetSum_apply, Submodule.coe_sum]
          by_cases hii₀ : i = i₀
          · subst hii₀
            simp only [↓reduceIte]
            by_cases hj₀_supp : j₀ ∈ (DirectSum.decompose ℬ b).support
            · rw [Finset.sum_eq_single j₀]
              · have hmem : ((DirectSum.decompose ℬ a i₀ : B) *
                    (DirectSum.decompose ℬ b j₀ : B)) • x ∈ ℳ (((i₀ + j₀ : ℕ) : ℤ) + d) := by
                  rw [mul_smul]
                  have h1 := SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b j₀).2 hxd
                  have h2 := SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ a i₀).2 h1
                  convert h2 using 2
                  simp only [nat_vadd_int]; push_cast; ring
                rw [DirectSum.decompose_of_mem_same ℳ hmem]
              · intro j _ hjj₀
                have hmem : ((DirectSum.decompose ℬ a i₀ : B) *
                    (DirectSum.decompose ℬ b j : B)) • x ∈ ℳ (((i₀ + j : ℕ) : ℤ) + d) := by
                  rw [mul_smul]
                  have h1 := SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b j).2 hxd
                  have h2 := SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ a i₀).2 h1
                  convert h2 using 2
                  simp only [nat_vadd_int]; push_cast; ring
                rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
              · intro hnot_supp
                exact absurd hj₀_supp hnot_supp
            · have hsupp0 : DirectSum.decompose ℬ b j₀ = 0 :=
                DFinsupp.notMem_support_iff.mp hj₀_supp
              have hb_j₀_zero : (DirectSum.decompose ℬ b j₀ : B) = 0 := by
                rw [hsupp0, ZeroMemClass.coe_zero]
              simp [hb_j₀_zero] at hj₀
          · simp only [hii₀, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hsum : i + j = i₀ + j₀
            · rcases Nat.lt_or_gt_of_ne hii₀ with hlt_i | hgt_i
              · have hai_zero : (DirectSum.decompose ℬ a i : B) • x = 0 :=
                  not_not.mp (Nat.find_min hex_a hlt_i)
                have hterm : ((DirectSum.decompose ℬ a i : B) *
                    (DirectSum.decompose ℬ b j : B)) • x = 0 := by
                  rw [mul_comm, mul_smul, hai_zero, smul_zero]
                simp [hterm]
              · have hlt_j : j < j₀ := by omega
                have hbj_zero : (DirectSum.decompose ℬ b j : B) • x = 0 :=
                  not_not.mp (Nat.find_min hex_b hlt_j)
                have hterm : ((DirectSum.decompose ℬ a i : B) *
                    (DirectSum.decompose ℬ b j : B)) • x = 0 := by
                  rw [mul_smul, hbj_zero, smul_zero]
                simp [hterm]
            · have hmem : ((DirectSum.decompose ℬ a i : B) *
                  (DirectSum.decompose ℬ b j : B)) • x ∈ ℳ (((i + j : ℕ) : ℤ) + d) := by
                rw [mul_smul]
                have h1 := SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b j).2 hxd
                have h2 := SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ a i).2 h1
                convert h2 using 2
                simp only [nat_vadd_int]; push_cast; ring
              rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
        rw [Finset.sum_congr rfl hinner] at hdecomp_ab
        by_cases hi₀_supp : i₀ ∈ (DirectSum.decompose ℬ a).support
        · rw [Finset.sum_eq_single i₀] at hdecomp_ab
          · simpa using hdecomp_ab
          · intro i _ hii₀
            simp only [hii₀, ↓reduceIte]
          · intro hnot_supp
            exact absurd hi₀_supp hnot_supp
        · have hsupp0 : DirectSum.decompose ℬ a i₀ = 0 :=
            DFinsupp.notMem_support_iff.mp hi₀_supp
          have ha_i₀_zero : (DirectSum.decompose ℬ a i₀ : B) = 0 := by
            rw [hsupp0, ZeroMemClass.coe_zero]
          simp [ha_i₀_zero] at hi₀
      have hbj_in : (DirectSum.decompose ℬ b j₀ : B) ∈ (⊥ : Submodule B M).colon {y} := by
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
        change (DirectSum.decompose ℬ b j₀ : B) • ((DirectSum.decompose ℬ a i₀ : B) • x) = 0
        rw [← mul_smul, mul_comm, hprod_zero]
      rw [heq_y, Submodule.mem_colon_singleton, Submodule.mem_bot] at hbj_in
      exact hj₀ hbj_in
  have hP_hom : ((⊥ : Submodule B M).colon {x}).IsHomogeneous ℬ := by
    intro i c hc
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hc ⊢
    have h0 : (DirectSum.decompose ℳ (c • x) ((i : ℤ) + d) : M) = 0 := by
      rw [hc, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
    conv_lhs at h0 => rw [← DirectSum.sum_support_decompose ℬ c, Finset.sum_smul]
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at h0
    by_cases hi_supp : i ∈ (DirectSum.decompose ℬ c).support
    · rw [Finset.sum_eq_single i] at h0
      · have hmem : (DirectSum.decompose ℬ c i : B) • x ∈ ℳ ((i : ℤ) + d) :=
          SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ c i).2 hxd
        rwa [DirectSum.decompose_of_mem_same ℳ hmem] at h0
      · intro k _ hki
        have hmem : (DirectSum.decompose ℬ c k : B) • x ∈ ℳ ((k : ℤ) + d) :=
          SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ c k).2 hxd
        rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
      · intro hnot_supp
        exact absurd hi_supp hnot_supp
    · have hsupp0 : DirectSum.decompose ℬ c i = 0 :=
        DFinsupp.notMem_support_iff.mp hi_supp
      have hci_zero : (DirectSum.decompose ℬ c i : B) = 0 := by
        rw [hsupp0, ZeroMemClass.coe_zero]
      rw [hci_zero, zero_smul]
  let N₁ : Submodule B M := Submodule.span B ({x} : Set M)
  have hN₁_hom : IsHomSubmod ℳ N₁ := by
    intro m hm j
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hm
    have hbx_eq : b • x =
        ∑ i ∈ (DirectSum.decompose ℬ b).support, (DirectSum.decompose ℬ b i : B) • x := by
      conv_lhs => rw [← DirectSum.sum_support_decompose ℬ b]
      rw [Finset.sum_smul]
    rw [hbx_eq, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hmem : (DirectSum.decompose ℬ b i : B) • x ∈ ℳ ((i : ℤ) + d) :=
      SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b i).2 hxd
    by_cases hij : (i : ℤ) + d = j
    · subst hij
      rw [DirectSum.decompose_of_mem_same ℳ hmem]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne ℳ hmem hij]
      exact N₁.zero_mem
  have hN₁_ne : N₁ ≠ ⊥ := by
    intro hbot
    apply hx_ne
    have hxN₁ : x ∈ N₁ := Submodule.mem_span_singleton_self x
    rw [hbot] at hxN₁
    exact (Submodule.mem_bot B).mp hxN₁
  refine ⟨(⊥ : Submodule B M).colon {x}, d, N₁, hP_prime, hP_hom, hN₁_hom, hN₁_ne,
    fun n hn ↦ ?_, fun m ↦ ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro ⟨y, hyN₁⟩ hyn
    apply Subtype.ext
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hyN₁
    have hyn' : b • x ∈ ℳ n := hyn
    have hy_eq : b • x = (DirectSum.decompose ℳ (b • x) n : M) :=
      (DirectSum.decompose_of_mem_same ℳ hyn').symm
    change b • x = 0
    rw [hy_eq]
    conv_lhs => rw [← DirectSum.sum_support_decompose ℬ b, Finset.sum_smul]
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : (DirectSum.decompose ℬ b i : B) • x ∈ ℳ ((i : ℤ) + d) :=
      SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b i).2 hxd
    rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
  · let P := (⊥ : Submodule B M).colon {x}
    let g₀ : B ⧸ P →ₗ[A] M :=
      { toFun := fun y ↦ Quotient.liftOn' y (fun b ↦ b • x) fun b₁ b₂ hrel ↦ by
          have hdiff : b₁ - b₂ ∈ P := by simpa [Submodule.quotientRel_def] using hrel
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot, sub_smul, sub_eq_zero] at hdiff
          exact hdiff
        map_add' := fun y₁ y₂ ↦ by
          obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
          obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
          exact add_smul b₁ b₂ x
        map_smul' := fun a y ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hsmul : a • Ideal.Quotient.mk P b = Ideal.Quotient.mk P (algebraMap A B a * b) := by
            rw [Algebra.smul_def]
            change Ideal.Quotient.mk P (algebraMap A B a) * Ideal.Quotient.mk P b =
              Ideal.Quotient.mk P (algebraMap A B a * b)
            rw [← map_mul]
          rw [hsmul]
          change (algebraMap A B a * b) • x = a • (b • x)
          rw [mul_smul, algebraMap_smul] }
    have hg₀_mk : ∀ b : B, g₀ (Ideal.Quotient.mk P b) = b • x := fun _ ↦ rfl
    let φ_map : TauCeti.GradedAlgebra.quotientPiece ℬ P m →ₗ[A] subGrade ℳ N₁ ((m : ℤ) + d) :=
      { toFun := fun q ↦
          ⟨⟨g₀ q.1, by
            obtain ⟨b, _, hb⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ P).mp q.2
            rw [← hb, hg₀_mk]
            exact Submodule.mem_span_singleton.mpr ⟨b, rfl⟩⟩,
          by
            obtain ⟨b, hbm, hb⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ P).mp q.2
            change g₀ q.1 ∈ ℳ ((m : ℤ) + d)
            rw [← hb, hg₀_mk]
            exact SetLike.GradedSMul.smul_mem hbm hxd⟩
        map_add' := fun q₁ q₂ ↦ Subtype.ext (Subtype.ext (g₀.map_add q₁.1 q₂.1))
        map_smul' := fun a q ↦ Subtype.ext (Subtype.ext (g₀.map_smul a q.1)) }
    have hφ_inj : Function.Injective φ_map := by
      intro q₁ q₂ heq
      obtain ⟨b₁, _, hb₁⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ P).mp q₁.2
      obtain ⟨b₂, _, hb₂⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ P).mp q₂.2
      apply Subtype.ext
      rw [← hb₁, ← hb₂]
      apply Ideal.Quotient.eq.mpr
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, sub_smul, sub_eq_zero]
      have hval := congr_arg (fun z ↦ z.1.1) heq
      change g₀ q₁.1 = g₀ q₂.1 at hval
      rwa [← hb₁, ← hb₂, hg₀_mk, hg₀_mk] at hval
    have hφ_surj : Function.Surjective φ_map := by
      rintro ⟨⟨y, hyN₁⟩, hymd⟩
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hyN₁
      refine ⟨⟨Ideal.Quotient.mk P (DirectSum.decompose ℬ b m : B),
        TauCeti.GradedAlgebra.mk_mem_quotientPiece ℬ P (DirectSum.decompose ℬ b m).2⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change g₀ (Ideal.Quotient.mk P (DirectSum.decompose ℬ b m : B)) = b • x
      rw [hg₀_mk]
      have hy_eq : b • x = (DirectSum.decompose ℳ (b • x) ((m : ℤ) + d) : M) :=
        (DirectSum.decompose_of_mem_same ℳ hymd).symm
      rw [hy_eq]
      conv_rhs => rw [← DirectSum.sum_support_decompose ℬ b, Finset.sum_smul]
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      by_cases hm_supp : m ∈ (DirectSum.decompose ℬ b).support
      · rw [Finset.sum_eq_single m]
        · have hmem : (DirectSum.decompose ℬ b m : B) • x ∈ ℳ ((m : ℤ) + d) :=
            SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b m).2 hxd
          rw [DirectSum.decompose_of_mem_same ℳ hmem]
        · intro i _ him
          have hmem : (DirectSum.decompose ℬ b i : B) • x ∈ ℳ ((i : ℤ) + d) :=
            SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b i).2 hxd
          rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
        · intro hnot_supp
          exact absurd hm_supp hnot_supp
      · have hsupp0 : DirectSum.decompose ℬ b m = 0 :=
          DFinsupp.notMem_support_iff.mp hm_supp
        have hbm_zero : (DirectSum.decompose ℬ b m : B) = 0 := by
          rw [hsupp0, ZeroMemClass.coe_zero]
        rw [hbm_zero, zero_smul]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        have him : i ≠ m := fun h ↦ hm_supp (h ▸ hi)
        have hmem : (DirectSum.decompose ℬ b i : B) • x ∈ ℳ ((i : ℤ) + d) :=
          SetLike.GradedSMul.smul_mem (DirectSum.decompose ℬ b i).2 hxd
        rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
    exact ⟨LinearEquiv.ofBijective φ_map ⟨hφ_inj, hφ_surj⟩⟩

private lemma hilbertPoly_reduction_to_prime_quotients.{u, v}
    {A : Type*} [CommRing A] [IsArtinianRing A]
    {B : Type u} [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ]
    (hB₀ : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra A B))
    (hB₁ : Algebra.adjoin A (ℬ 1 : Set B) = ⊤)
    (hB₁_fg : Module.Finite A (ℬ 1))
    (hprime : ∀ (P : Ideal B), P.IsPrime → P.IsHomogeneous ℬ →
      IsPolynomialTypeOfDimBound (ringKrullDim B)
        (fun n : ℕ ↦ (Module.length A (TauCeti.GradedAlgebra.quotientPiece ℬ P n)).toNat))
    {M : Type v} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul ℬ ℳ] [Module.Finite B M] :
    IsPolynomialTypeOfDimBound (ringKrullDim B)
      (fun n : ℕ ↦ (Module.length A (ℳ (n : ℤ))).toNat) := by
  have hft : Algebra.FiniteType A B := (finiteType_of_adjoin_grade_one ℬ hB₁ hB₁_fg).1
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have hwf : WellFoundedGT (Submodule B M) := IsNoetherian.wellFoundedGT
  suffices hquot : ∀ N : Submodule B M, IsHomSubmod ℳ N →
      IsPolynomialTypeOfDimBound (ringKrullDim B)
        (fun n : ℕ ↦ (Module.length A (quotGrade ℳ N (n : ℤ))).toNat) by
    have hbot := hquot ⊥ (fun x hx j ↦ by rw [(Submodule.mem_bot B).mp hx]; simp)
    refine hbot.of_eventually_eq ⟨0, fun n _ ↦ ?_⟩
    let f0 : ℳ (n : ℤ) →ₗ[A] quotGrade ℳ (⊥ : Submodule B M) (n : ℤ) :=
      { toFun := fun y ↦ ⟨Submodule.Quotient.mk y.1, ⟨y.1, y.2, rfl⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let e : ℳ (n : ℤ) ≃ₗ[A] quotGrade ℳ (⊥ : Submodule B M) (n : ℤ) :=
      LinearEquiv.ofBijective f0
        ⟨fun x y h ↦ Subtype.ext <| sub_eq_zero.mp <| (Submodule.mem_bot B).mp <|
          (Submodule.Quotient.eq (p := (⊥ : Submodule B M))).mp
            (congr_arg (fun z : quotGrade ℳ (⊥ : Submodule B M) (n : ℤ) ↦
              (z : M ⧸ (⊥ : Submodule B M))) h),
         fun ⟨_, ⟨m, hm, rfl⟩⟩ ↦ ⟨⟨m, hm⟩, rfl⟩⟩
    rw [e.length_eq]
  intro N
  refine hwf.induction (motive := fun N ↦ IsHomSubmod ℳ N →
      IsPolynomialTypeOfDimBound (ringKrullDim B)
        (fun n : ℕ ↦ (Module.length A (quotGrade ℳ N (n : ℤ))).toNat)) N fun N ih ↦ ?_
  · intro hN
    by_cases hNtop : N = ⊤
    · subst hNtop
      refine IsPolynomialTypeOfDimBound.of_eventually_zero _ ⟨0, fun n _ ↦ ?_⟩
      have : Subsingleton (quotGrade ℳ (⊤ : Submodule B M) (n : ℤ)) :=
        ⟨fun x y ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      simp
    · have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hNtop
      let _ : DirectSum.Decomposition (quotGrade ℳ N) := decompositionQuotGrade ℳ hN
      have _ : SetLike.GradedSMul ℬ (quotGrade ℳ N) := gradedSMulQuotGrade ℬ ℳ N
      obtain ⟨P, d, N₁', hP_prime, hP_hom, hN₁'_hom, hN₁'_ne, hlt_d, hge_d⟩ :=
        exists_homogeneousPrime_submodule ℬ (quotGrade ℳ N)
      let N' : Submodule B M := N₁'.comap N.mkQ
      have hN_lt_N' : N < N' := by
        refine lt_of_le_of_ne (fun m hm ↦ ?_) (fun heq ↦ hN₁'_ne ?_)
        · change N.mkQ m ∈ N₁'
          rw [(Submodule.mkQ_apply N m), (Submodule.Quotient.mk_eq_zero N).mpr hm]
          exact N₁'.zero_mem
        · rw [eq_bot_iff]
          intro q hq
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
          have hmN' : m ∈ N' := hq
          rw [← heq] at hmN'
          exact (Submodule.Quotient.mk_eq_zero N).mpr hmN'
      have hN'_hom : IsHomSubmod ℳ N' := by
        classical
        intro m hm j
        change N.mkQ (DirectSum.decompose ℳ m j : M) ∈ N₁'
        have h1 : (DirectSum.decompose (quotGrade ℳ N) (N.mkQ m) j : M ⧸ N) ∈ N₁' :=
          hN₁'_hom (N.mkQ m) hm j
        have h2 : (DirectSum.decompose (quotGrade ℳ N) (N.mkQ m) j : M ⧸ N) =
            N.mkQ (DirectSum.decompose ℳ m j : M) := by
          conv_lhs => rw [← DirectSum.sum_support_decompose ℳ m, map_sum]
          rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
            Finset.sum_eq_single j]
          · exact DirectSum.decompose_of_mem_same (quotGrade ℳ N)
              ⟨(DirectSum.decompose ℳ m j : M), (DirectSum.decompose ℳ m j).2, rfl⟩
          · intro k _ hkj
            exact DirectSum.decompose_of_mem_ne (quotGrade ℳ N)
              ⟨(DirectSum.decompose ℳ m k : M), (DirectSum.decompose ℳ m k).2, rfl⟩ hkj
          · intro hj_not
            have hm0 : DirectSum.decompose ℳ m j = 0 := DFinsupp.notMem_support_iff.mp hj_not
            simp [hm0]
        rwa [← h2]
      have hIH_N' := ih N' hN_lt_N' hN'_hom
      have hN₁'_poly : IsPolynomialTypeOfDimBound (ringKrullDim B)
          (fun n : ℕ ↦ (Module.length A (subGrade (quotGrade ℳ N) N₁' (n : ℤ))).toNat) := by
        have hP_poly := hprime P hP_prime hP_hom
        by_cases hd_nonneg : 0 ≤ d
        · lift d to ℕ using hd_nonneg
          refine IsPolynomialTypeOfDimBound.shift d (hP_poly.of_eventually_eq ⟨0, fun n _ ↦ ?_⟩)
          obtain ⟨e⟩ := hge_d n
          have hcast : ((n + d : ℕ) : ℤ) = (n : ℤ) + (d : ℤ) := by push_cast; ring
          rw [hcast, ← e.length_eq]
        · push Not at hd_nonneg
          let k : ℕ := (-d).toNat
          have hkd : (k : ℤ) + d = 0 := by omega
          obtain ⟨Q, n₀, hQ, hdeg⟩ := (isPolynomialTypeOfDimBound_iff _ _).mp hP_poly
          let Xk : Polynomial ℚ := Polynomial.X + Polynomial.C (k : ℚ)
          refine (isPolynomialTypeOfDimBound_iff _ _).mpr
            ⟨Q.comp Xk, n₀, fun n hn ↦ ?_, fun m hm ↦ ?_⟩
          · obtain ⟨e⟩ := hge_d (n + k)
            have hcast : (n : ℤ) = ((n + k : ℕ) : ℤ) + d := by omega
            rw [hcast, ← e.length_eq]
            have hQk := hQ (n + k) (by omega)
            simpa [Xk, Polynomial.eval_comp, Nat.cast_add] using hQk
          · have hQ_ne : Q ≠ 0 := by rintro rfl; simp at hm
            have hm_le_Q : m ≤ (Q.comp Xk).natDegree :=
              Polynomial.le_natDegree_of_ne_zero hm
            have hcomp_le : (Q.comp Xk).natDegree ≤ Q.natDegree := by
              calc (Q.comp Xk).natDegree ≤ Q.natDegree * Xk.natDegree :=
                    Polynomial.natDegree_comp_le (p := Q) (q := Xk)
                _ = Q.natDegree * 1 := by rw [Polynomial.natDegree_X_add_C]
                _ = Q.natDegree := mul_one _
            have hlead : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
            exact (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))).trans
              (hdeg Q.natDegree hlead)
      have hsum := hN₁'_poly.add hIH_N'
      refine hsum.of_eventually_eq ⟨0, fun n _ ↦ ?_⟩
      rw [length_grade_eq_add_of_homogeneousSubmodule ℬ hB₀ hB₁ hB₁_fg (quotGrade ℳ N) N₁' (n : ℤ)]
      congr 1
      have hN_le_N' : N ≤ LinearMap.ker N'.mkQ := fun x hx ↦
        (Submodule.Quotient.mk_eq_zero N').mpr (hN_lt_N'.le hx)
      let toMModN' : (M ⧸ N) →ₗ[B] M ⧸ N' := N.liftQ N'.mkQ hN_le_N'
      have hN₁'_ker : N₁' ≤ LinearMap.ker toMModN' := fun x hx ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N x
        change N'.mkQ m = 0
        exact (Submodule.Quotient.mk_eq_zero N').mpr hx
      let quotMap : ((M ⧸ N) ⧸ N₁') →ₗ[B] M ⧸ N' := N₁'.liftQ toMModN' hN₁'_ker
      have hquotMap_inj : Function.Injective quotMap := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro q hq
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N₁' q
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N x
        have hmN' : m ∈ N' := (Submodule.Quotient.mk_eq_zero N').mp hq
        rw [Submodule.mem_bot]
        exact (Submodule.Quotient.mk_eq_zero N₁').mpr hmN'
      let toPiece : quotGrade (quotGrade ℳ N) N₁' (n : ℤ) →ₗ[A] quotGrade ℳ N' (n : ℤ) :=
        { toFun := fun q ↦ ⟨quotMap q.1, by
            rcases q.2 with ⟨x, ⟨m, hm, rfl⟩, hqx⟩
            refine ⟨m, hm, ?_⟩
            rw [← hqx]
            rfl⟩
          map_add' := fun q₁ q₂ ↦ Subtype.ext (quotMap.map_add q₁.1 q₂.1)
          map_smul' := fun a q ↦ Subtype.ext (by
            simp [RingHom.id_apply]) }
      let e_quot : quotGrade (quotGrade ℳ N) N₁' (n : ℤ) ≃ₗ[A] quotGrade ℳ N' (n : ℤ) :=
        LinearEquiv.ofBijective toPiece
          ⟨fun q₁ q₂ h ↦ Subtype.ext (hquotMap_inj (congr_arg Subtype.val h)),
           fun ⟨_, ⟨m, hm, rfl⟩⟩ ↦
            ⟨⟨Submodule.Quotient.mk (Submodule.Quotient.mk m),
              ⟨Submodule.Quotient.mk m, ⟨m, hm, rfl⟩, rfl⟩⟩, rfl⟩⟩
      rw [e_quot.length_eq]

private lemma ringKrullDim_quotient_span_singleton_add_one_le_of_isDomain {D : Type*} [CommRing D]
    [IsDomain D] {x : D} (hx : x ≠ 0) :
    ringKrullDim (D ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim D := by
  cases subsingleton_or_nontrivial (D ⧸ Ideal.span {x})
  · have hbot : ringKrullDim (D ⧸ Ideal.span {x}) = ⊥ := ringKrullDim_eq_bot_of_subsingleton
    rw [hbot]
    simp
  · have : Nonempty (PrimeSpectrum (D ⧸ Ideal.span {x})) := inferInstance
    let f : D →+* D ⧸ Ideal.span {x} := Ideal.Quotient.mk (Ideal.span {x})
    have hcomap_strictMono : StrictMono (PrimeSpectrum.comap f) := by
      intro p q hpq
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
      refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq ↦ hpq.ne ?_
      ext y
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : d ∈ (PrimeSpectrum.comap f p).asIdeal ↔ d ∈ (PrimeSpectrum.comap f q).asIdeal := by
        rw [heq]
      simpa [f] using h1
    have hbot_lt : ∀ p : PrimeSpectrum (D ⧸ Ideal.span {x}),
        (⟨⊥, inferInstance⟩ : PrimeSpectrum D) < PrimeSpectrum.comap f p := by
      intro p
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      refine lt_of_le_of_ne bot_le fun heq ↦ hx ?_
      have hxp : x ∈ (PrimeSpectrum.comap f p).asIdeal := by
        change f x ∈ p.asIdeal
        have hx0 : f x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
        rw [hx0]
        exact p.asIdeal.zero_mem
      rw [← heq] at hxp
      exact (Submodule.mem_bot D).mp hxp
    have hle_chain : ∀ l : LTSeries (PrimeSpectrum (D ⧸ Ideal.span {x})),
        (l.length : WithBot ℕ∞) + 1 ≤ ringKrullDim D := by
      intro l
      let l' : LTSeries (PrimeSpectrum D) :=
        (l.map (PrimeSpectrum.comap f) hcomap_strictMono).cons
          ⟨⊥, inferInstance⟩ (hbot_lt l.head)
      have hl' : l'.length = l.length + 1 := by
        dsimp [l', RelSeries.cons, RelSeries.append, RelSeries.singleton, LTSeries.map, LTSeries.mk]
        omega
      have hlen : ((l.length : WithBot ℕ∞) + 1) = (l'.length : WithBot ℕ∞) := by
        rw [hl', Nat.cast_add, Nat.cast_one]
      rw [hlen]
      exact Order.LTSeries.length_le_krullDim l'
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_le_ne_bot WithBot.zero_ne_bot
        (ringKrullDim_nonneg_of_nontrivial (R := D ⧸ Ideal.span {x})))
    rw [← hd]
    cases d with
    | top =>
      have hDtop : ringKrullDim D = ⊤ := by
        rw [eq_top_iff]
        by_contra hlt
        obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp
          (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := D)))
        have hc_ne_top : c ≠ ⊤ := fun htop ↦ hlt (by rw [← hc, htop]; rfl)
        obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hc_ne_top
        have hbound : ringKrullDim (D ⧸ Ideal.span {x}) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
          rw [ringKrullDim, Order.krullDim]
          refine iSup_le fun l ↦ ?_
          have hl : (l.length : WithBot ℕ∞) + 1 ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
            rw [hc]; exact hle_chain l
          have hl' : (l.length : ℕ) + 1 ≤ n := by exact_mod_cast hl
          exact_mod_cast (Nat.le_of_succ_le hl')
        rw [← hd] at hbound
        exact (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)).not_ge hbound
      rw [hDtop]; exact le_top
    | coe n =>
      by_cases hex : ∃ l : LTSeries (PrimeSpectrum (D ⧸ Ideal.span {x})), l.length = n
      · obtain ⟨l, rfl⟩ := hex
        exact hle_chain l
      · exfalso
        have hle_n : ∀ l : LTSeries (PrimeSpectrum (D ⧸ Ideal.span {x})), l.length ≤ n := fun l ↦ by
          have hl : (l.length : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) :=
            hd ▸ Order.LTSeries.length_le_krullDim l
          exact_mod_cast hl
        rcases n with _ | m
        · exact hex ⟨RelSeries.singleton _ (Classical.arbitrary _), rfl⟩
        · have hle_m : ringKrullDim (D ⧸ Ideal.span {x}) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
            rw [ringKrullDim, Order.krullDim]
            refine iSup_le fun l ↦ ?_
            have hlt : l.length < m + 1 :=
              lt_of_le_of_ne (hle_n l) fun heq ↦ hex ⟨l, heq⟩
            exact_mod_cast Nat.lt_succ_iff.mp hlt
          rw [← hd] at hle_m
          have hnm : m + 1 ≤ m := by exact_mod_cast hle_m
          omega

private noncomputable def natToIntGrade {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) (j : ℤ) : Submodule A B :=
  if 0 ≤ j then ℬ j.toNat else ⊥

@[instance_reducible]
private noncomputable def decompositionNatToIntGrade {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ] :
    DirectSum.Decomposition (natToIntGrade ℬ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_ |>.chooseDecomposition
  · rw [iSupIndep_def]
    intro j
    rw [disjoint_iff]
    ext b
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hb1, hb2⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · rcases lt_or_ge j 0 with hj_neg | hj_nonneg
      · have hj : ¬ (0 ≤ j) := not_le.mpr hj_neg
        simpa [natToIntGrade, hj] using hb1
      · lift j to ℕ using hj_nonneg
        have hb1' : b ∈ ℬ j := by simpa [natToIntGrade] using hb1
        have hsup_le : (⨆ m ≠ (j : ℤ), natToIntGrade ℬ m) ≤ ⨆ k ≠ j, ℬ k := by
          refine iSup₂_le fun m hmj ↦ ?_
          rcases lt_or_ge m 0 with hm_neg | hm_nonneg
          · have hm : ¬ (0 ≤ m) := not_le.mpr hm_neg
            simp [natToIntGrade, hm]
          · lift m to ℕ using hm_nonneg
            have hmj_nat : m ≠ j := fun h ↦ hmj (congr_arg Nat.cast h)
            simp only [natToIntGrade, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
            exact le_iSup₂ (f := fun k _ ↦ ℬ k) m hmj_nat
        have hdisj : Disjoint (ℬ j) (⨆ k ≠ j, ℬ k) :=
          (iSupIndep_def.mp (DirectSum.Decomposition.isInternal ℬ).submodule_iSupIndep) j
        have hinf : b ∈ ℬ j ⊓ ⨆ k ≠ j, ℬ k := ⟨hb1', hsup_le hb2⟩
        rwa [disjoint_iff.mp hdisj, Submodule.mem_bot] at hinf
    · subst h0; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · rw [eq_top_iff]
    intro b _
    have hb_top : b ∈ ⨆ i : ℕ, ℬ i :=
      (DirectSum.Decomposition.isInternal ℬ).submodule_iSup_eq_top ▸ Submodule.mem_top
    have hsup_le : (⨆ i : ℕ, ℬ i) ≤ ⨆ j : ℤ, natToIntGrade ℬ j := by
      refine iSup_le fun i ↦ le_iSup_of_le (i : ℤ) ?_
      simp [natToIntGrade]
    exact hsup_le hb_top

private lemma gradedSMulNatToIntGrade {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [SetLike.GradedMonoid ℬ] :
    SetLike.GradedSMul ℬ (natToIntGrade ℬ) where
  smul_mem {i j} b y hb hy := by
    by_cases hj : 0 ≤ j
    · have hy' : y ∈ ℬ j.toNat := by simpa [natToIntGrade, hj] using hy
      have hij : 0 ≤ i +ᵥ j := by change 0 ≤ (i : ℤ) + j; omega
      have hij_nat : (i +ᵥ j).toNat = i + j.toNat := by
        change ((i : ℤ) + j).toNat = i + j.toNat; omega
      simp only [natToIntGrade, hij, ↓reduceIte, hij_nat]
      exact SetLike.mul_mem_graded hb hy'
    · have hy0 : y = 0 := by simpa [natToIntGrade, hj] using hy
      subst hy0
      simp

private lemma ringKrullDim_le_zero_of_isArtinianRing {A : Type*} [CommRing A] [IsArtinianRing A] :
    ringKrullDim A ≤ 0 := by
  have : Ring.KrullDimLE 0 A :=
    Ring.KrullDimLE.mk₀ fun p _ ↦ IsArtinianRing.isMaximal_of_isPrime p
  exact Ring.krullDimLE_iff.mp inferInstance

private lemma hilbertPoly_domain_induction.{u}
    {A : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A] :
    ∀ (k : ℕ) (B : Type u) [CommRing B] [Algebra A B]
      (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ],
      (∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra A B)) →
      Algebra.adjoin A (ℬ 1 : Set B) = ⊤ →
      Module.Finite A (ℬ 1) →
      ringKrullDim B ≤ (k : WithBot ℕ∞) →
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
        (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ]
        [SetLike.GradedSMul ℬ ℳ] [Module.Finite B M],
        IsPolynomialTypeOfDimBound (ringKrullDim B)
          (fun n : ℕ ↦ (Module.length A (ℳ (n : ℤ))).toNat)
  | 0, B, _, _, ℬ, _, hB₀, hB₁, hB₁_fg, hdim, M, _, _, _, _, ℳ, _, _, _ => by
    classical
    have hft : Algebra.FiniteType A B := (finiteType_of_adjoin_grade_one ℬ hB₁ hB₁_fg).1
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
    have hle0 : Ring.KrullDimLE 0 B := Ring.krullDimLE_iff.mpr hdim
    have : IsArtinianRing B := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have hArtB : IsNoetherianRing B ∧ IsArtinianRing (ℬ 0) ∧ ∃ N : ℕ, ∀ n ≥ N, ℬ n = ⊥ :=
      ((GradedAlgebra.isArtinianRing_tfae ℬ).out 1 2).mp ‹IsArtinianRing B›
    obtain ⟨N, hN⟩ := hArtB.2.2
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := B) (M := M)
    let P_idx : Finset (M × ℤ) :=
      G.biUnion fun g ↦ (DirectSum.decompose ℳ g).support.image fun j ↦ (g, j)
    let M_max : ℤ := P_idx.fold max 0 (fun p ↦ p.2)
    have hle_max : ∀ p ∈ P_idx, p.2 ≤ M_max := fun p hp ↦
      le_fold_max_of_mem P_idx (fun q ↦ q.2) 0 hp
    refine IsPolynomialTypeOfDimBound.of_eventually_zero _ ⟨(N + M_max).toNat + 1, fun n hn ↦ ?_⟩
    have hℳ_bot : ℳ (n : ℤ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hxn
      have hmul_span : ∀ (w : M), w ∈ Submodule.span B (G : Set M) →
          ∀ (d₀ : ℕ) (r : ℬ d₀), (DirectSum.decompose ℳ ((r : B) • w) (n : ℤ) : M) = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem g hg =>
          intro d₀ r
          by_cases hd₀N : N ≤ d₀
          · have hr0 : (r : B) = 0 := (Submodule.mem_bot A).mp (hN d₀ hd₀N ▸ r.2)
            simp [hr0]
          · conv_lhs => rw [← DirectSum.sum_support_decompose ℳ g, Finset.smul_sum]
            rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hp_mem : (g, j) ∈ P_idx :=
              Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
            have hmem : (r : B) • (DirectSum.decompose ℳ g j : M) ∈ ℳ (d₀ +ᵥ j) :=
              SetLike.GradedSMul.smul_mem r.2 (DirectSum.decompose ℳ g j).2
            have hdeg_ne : d₀ +ᵥ j ≠ (n : ℤ) := by
              have := hle_max (g, j) hp_mem
              change (d₀ : ℤ) + j ≠ (n : ℤ)
              omega
            rw [DirectSum.decompose_of_mem_ne ℳ hmem hdeg_ne]
        | zero => intro _ _; simp
        | add u v _ _ hu hv =>
          intro d₀ r
          rw [smul_add, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
            hu d₀ r, hv d₀ r, add_zero]
        | smul c u _ hu =>
          intro d₀ r
          rw [← mul_smul]
          conv_lhs => rw [← DirectSum.sum_support_decompose ℬ c, Finset.mul_sum, Finset.sum_smul]
          rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hmem : (r : B) * (DirectSum.decompose ℬ c l : B) ∈ ℬ (d₀ + l) :=
            SetLike.mul_mem_graded r.2 (DirectSum.decompose ℬ c l).2
          exact hu (d₀ + l) ⟨(r : B) * (DirectSum.decompose ℬ c l : B), hmem⟩
      rw [← DirectSum.decompose_of_mem_same ℳ hxn, ← one_smul B x]
      exact hmul_span x (hG ▸ Submodule.mem_top) 0 ⟨1, SetLike.GradedOne.one_mem⟩
    rw [hℳ_bot]
    simp
  | k + 1, B, _, _, ℬ, _, hB₀, hB₁, hB₁_fg, hdim, M, _, _, _, _, ℳ, _, _, _ => by
    by_cases hdim_le : ringKrullDim B ≤ (k : WithBot ℕ∞)
    · exact hilbertPoly_domain_induction k B ℬ hB₀ hB₁ hB₁_fg hdim_le M ℳ
    · refine hilbertPoly_reduction_to_prime_quotients ℬ hB₀ hB₁ hB₁_fg
        (fun P hP_prime hP_hom ↦ ?_) ℳ
      let B' := B ⧸ P
      let ℬ' := TauCeti.GradedAlgebra.quotientPiece ℬ P
      let _ : GradedAlgebra ℬ' := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece ℬ P hP_hom
      let _ : IsDomain B' := Ideal.Quotient.isDomain P
      obtain ⟨hB'₀, hB'₁, hB'₁_fg⟩ := quotientPiece_props ℬ hB₀ hB₁ hB₁_fg P
      have hdim_B' : ringKrullDim B' ≤ ((k + 1 : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_quotient_le P).trans hdim
      by_cases hdim_B'_le : ringKrullDim B' ≤ (k : WithBot ℕ∞)
      · let _ : DirectSum.Decomposition (natToIntGrade ℬ') := decompositionNatToIntGrade ℬ'
        have _ : SetLike.GradedSMul ℬ' (natToIntGrade ℬ') := gradedSMulNatToIntGrade ℬ'
        have hIH :=
          hilbertPoly_domain_induction
            k B' ℬ' hB'₀ hB'₁ hB'₁_fg hdim_B'_le B' (natToIntGrade ℬ')
        refine (hIH.mono (ringKrullDim_quotient_le P)).of_eventually_eq ⟨0, fun n _ ↦ ?_⟩
        have heq : natToIntGrade ℬ' (n : ℤ) = ℬ' n := by simp [natToIntGrade]
        rw [heq]
      · have hB'_one_ne_bot : ℬ' 1 ≠ ⊥ := by
          intro hbot
          apply hdim_B'_le
          have hadj_bot : Algebra.adjoin A (ℬ' 1 : Set B') = ⊥ := by
            rw [hbot]; simp
          rw [hB'₁] at hadj_bot
          have hev : Function.Surjective (algebraMap A B') := fun y ↦
            Algebra.mem_bot.mp (hadj_bot ▸ Algebra.mem_top)
          calc ringKrullDim B' ≤ ringKrullDim A := ringKrullDim_le_of_surjective _ hev
            _ ≤ 0 := ringKrullDim_le_zero_of_isArtinianRing
            _ ≤ (k : WithBot ℕ∞) := Nat.cast_nonneg k
        obtain ⟨x, hx1, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB'_one_ne_bot
        let Ix : Ideal B' := Ideal.span {x}
        have hIx_hom : Ix.IsHomogeneous ℬ' :=
          Ideal.homogeneous_span ℬ' {x} (fun _ hy ↦ Set.mem_singleton_iff.mp hy ▸ ⟨1, hx1⟩)
        let B'' := B' ⧸ Ix
        let ℬ'' := TauCeti.GradedAlgebra.quotientPiece ℬ' Ix
        let _ : GradedAlgebra ℬ'' :=
          TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece ℬ' Ix hIx_hom
        obtain ⟨hB''₀, hB''₁, hB''₁_fg⟩ := quotientPiece_props ℬ' hB'₀ hB'₁ hB'₁_fg Ix
        have hdim_drop : ringKrullDim B'' + 1 ≤ ringKrullDim B' :=
          ringKrullDim_quotient_span_singleton_add_one_le_of_isDomain hx_ne
        have hdim_B'' : ringKrullDim B'' ≤ (k : WithBot ℕ∞) := by
          have h1 : ringKrullDim B'' + 1 ≤ ((k : WithBot ℕ∞) + 1) := by
            calc ringKrullDim B'' + 1 ≤ ringKrullDim B' := hdim_drop
              _ ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := hdim_B'
              _ = (k : WithBot ℕ∞) + 1 := by simp [Nat.cast_add]
          cases hr : ringKrullDim B'' with
          | bot => simp
          | coe e =>
            cases e with
            | top =>
              rw [hr] at h1
              simp only [WithBot.coe_top] at h1
              have h1' : (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
                simpa [Nat.cast_add, WithBot.coe_top] using h1
              exact absurd (WithBot.coe_eq_coe.mp h1') (ENat.natCast_ne_top (k + 1))
            | coe m =>
              rw [hr] at h1
              have hm : m + 1 ≤ k + 1 := by exact_mod_cast h1
              exact_mod_cast Nat.le_of_succ_le_succ hm
        let _ : DirectSum.Decomposition (natToIntGrade ℬ'') := decompositionNatToIntGrade ℬ''
        have _ : SetLike.GradedSMul ℬ'' (natToIntGrade ℬ'') := gradedSMulNatToIntGrade ℬ''
        have hIH_B'' :=
          hilbertPoly_domain_induction
            k B'' ℬ'' hB''₀ hB''₁ hB''₁_fg hdim_B'' B'' (natToIntGrade ℬ'')
        have hquot_poly : IsPolynomialTypeOfDimBound (k : WithBot ℕ∞)
            (fun n : ℕ ↦ (Module.length A (ℬ'' (n + 1))).toNat) := by
          obtain ⟨Q, n₀, hQ, hdeg⟩ :=
            (isPolynomialTypeOfDimBound_iff _ _).mp (hIH_B''.mono hdim_B'')
          let X1 : Polynomial ℚ := Polynomial.X + Polynomial.C 1
          refine (isPolynomialTypeOfDimBound_iff _ _).mpr
            ⟨Q.comp X1, n₀, fun n hn ↦ ?_, fun m hm ↦ ?_⟩
          · have heq : natToIntGrade ℬ'' ((n + 1 : ℕ) : ℤ) = ℬ'' (n + 1) := by
              dsimp [natToIntGrade]
              split_ifs with h
              · rfl
              · omega
            rw [← heq]
            have hQ' := hQ (n + 1) (by omega)
            simpa [X1, Polynomial.eval_comp, Nat.cast_add] using hQ'
          · have hQ_ne : Q ≠ 0 := by rintro rfl; simp at hm
            have hm_le_Q : m ≤ (Q.comp X1).natDegree :=
              Polynomial.le_natDegree_of_ne_zero hm
            have hcomp_le : (Q.comp X1).natDegree ≤ Q.natDegree := by
              calc (Q.comp X1).natDegree
                  ≤ Q.natDegree * X1.natDegree :=
                    Polynomial.natDegree_comp_le (p := Q) (q := X1)
                _ = Q.natDegree * 1 := by rw [Polynomial.natDegree_X_add_C]
                _ = Q.natDegree := mul_one _
            have hlead : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
            exact (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))).trans
              (hdeg Q.natDegree hlead)
        obtain ⟨Q, n₀, hQ_eval, hQ_deg⟩ := (isPolynomialTypeOfDimBound_iff _ _).mp hquot_poly
        have hadd_len : ∀ n : ℕ,
            (Module.length A (ℬ' (n + 1))).toNat =
              (Module.length A (ℬ' n)).toNat + (Module.length A (ℬ'' (n + 1))).toNat := by
          intro n
          let mulX : ℬ' n →ₗ[A] ℬ' (n + 1) :=
            { toFun := fun y ↦ ⟨x * y.1, by
                have hmem := SetLike.mul_mem_graded hx1 y.2
                rwa [add_comm] at hmem⟩
              map_add' := fun y z ↦ Subtype.ext (mul_add x y.1 z.1)
              map_smul' := fun a y ↦ Subtype.ext (by
                simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def, mul_left_comm]) }
          let proj : ℬ' (n + 1) →ₗ[A] ℬ'' (n + 1) :=
            { toFun := fun y ↦
                ⟨Ideal.Quotient.mk Ix y.1, TauCeti.GradedAlgebra.mk_mem_quotientPiece ℬ' Ix y.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hmul_inj : Function.Injective mulX := fun y z h ↦
            Subtype.ext (mul_left_cancel₀ hx_ne (congr_arg Subtype.val h))
          have hproj_surj : Function.Surjective proj := by
            rintro ⟨q, hq⟩
            obtain ⟨y, hy, hqy⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℬ' Ix).mp hq
            subst hqy
            exact ⟨⟨y, hy⟩, rfl⟩
          have hex : Function.Exact mulX proj := by
            intro y
            rw [Set.mem_range]
            refine ⟨fun hy0 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
            · have hyIx : y.1 ∈ Ix :=
                (Ideal.Quotient.eq_zero_iff_mem).mp (congr_arg Subtype.val hy0)
              obtain ⟨b, hby⟩ := Ideal.mem_span_singleton.mp hyIx
              have hbn : b ∈ ℬ' n := by
                classical
                have hdec : (DirectSum.decompose ℬ' (x * b) (n + 1) : B') =
                    x * (DirectSum.decompose ℬ' b n : B') := by
                  conv_lhs => rw [← DirectSum.sum_support_decompose ℬ' b, Finset.mul_sum]
                  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
                    Finset.sum_eq_single n]
                  · have hmem := SetLike.mul_mem_graded hx1 (DirectSum.decompose ℬ' b n).2
                    rw [add_comm] at hmem
                    exact DirectSum.decompose_of_mem_same ℬ' hmem
                  · intro i _ hin
                    have hmem := SetLike.mul_mem_graded hx1 (DirectSum.decompose ℬ' b i).2
                    rw [add_comm] at hmem
                    exact DirectSum.decompose_of_mem_ne ℬ' hmem (by omega)
                  · intro hnot
                    have hb0 : DirectSum.decompose ℬ' b n = 0 :=
                      DFinsupp.notMem_support_iff.mp hnot
                    simp [hb0]
                have hxb : x * b = x * (DirectSum.decompose ℬ' b n : B') :=
                  (DirectSum.decompose_of_mem_same ℬ' (hby ▸ y.2)).symm.trans hdec
                have hcancel : b = (DirectSum.decompose ℬ' b n : B') := mul_left_cancel₀ hx_ne hxb
                rw [hcancel]
                exact (DirectSum.decompose ℬ' b n).2
              exact ⟨⟨b, hbn⟩, Subtype.ext hby.symm⟩
            · subst hz
              apply Subtype.ext
              exact (Ideal.Quotient.eq_zero_iff_mem).mpr
                (Ideal.mem_span_singleton.mpr ⟨z.1, rfl⟩)
          have hlen := Module.length_eq_add_of_exact mulX proj hmul_inj hproj_surj hex
          have hft_B' : Algebra.FiniteType A B' :=
            (finiteType_of_adjoin_grade_one ℬ' hB'₁ hB'₁_fg).1
          have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing A B'
          have : Module.Finite A (ℬ' (n + 1)) :=
            moduleFinite_grade_of_artinian_base ℬ' hB'₀ hB'₁ hB'₁_fg (n + 1)
          have hfl1 : IsFiniteLength A (ℬ' (n + 1)) :=
            isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
          have hne_top : Module.length A (ℬ' (n + 1)) ≠ ⊤ := Module.length_ne_top_iff.mpr hfl1
          have h1 : Module.length A (ℬ' n) ≠ ⊤ := by
            intro htop; rw [hlen, htop, top_add] at hne_top; exact hne_top rfl
          have h2 : Module.length A (ℬ'' (n + 1)) ≠ ⊤ := by
            intro htop; rw [hlen, htop, add_top] at hne_top; exact hne_top rfl
          rw [hlen, ENat.toNat_add h1 h2]
        have hdiff_rat : ∀ n ≥ n₀,
            ((Module.length A (ℬ' (n + 1))).toNat : ℚ) -
              ((Module.length A (ℬ' n)).toNat : ℚ) = Q.eval (n : ℚ) := by
          intro n hn
          have hnat := hadd_len n
          have hcast : ((Module.length A (ℬ' (n + 1))).toNat : ℚ) =
              ((Module.length A (ℬ' n)).toNat : ℚ) +
                ((Module.length A (ℬ'' (n + 1))).toNat : ℚ) := by exact_mod_cast hnat
          rw [hcast, add_sub_cancel_left, hQ_eval n hn]
        have hstep := IsPolynomialTypeOfDimBound.of_succ_sub
          (f := fun n : ℕ ↦ (Module.length A (ℬ' n)).toNat) (Nat.cast_nonneg k) hdiff_rat hQ_deg
        refine (hstep.mono ?_).mono (ringKrullDim_quotient_le P)
        have hdim_lt : (k : WithBot ℕ∞) < ringKrullDim B' := lt_of_not_ge hdim_B'_le
        cases hr : ringKrullDim B' with
        | bot =>
          rw [hr] at hdim_lt
          exact False.elim ((not_lt_of_ge (bot_le : (⊥ : WithBot ℕ∞) ≤ (k : WithBot ℕ∞))) hdim_lt)
        | coe e =>
          cases e with
          | top => exact le_top
          | coe m =>
            rw [hr] at hdim_lt
            have hkm : k < m := by exact_mod_cast hdim_lt
            have hle_nat : k + 1 ≤ m := hkm
            exact_mod_cast hle_nat

/-- **Hilbert–Serre polynomial theorem (Bruns–Herzog Theorem 4.1.3).** Let `(A, 𝔪)` be an
Artinian local ring, let `B = ⨁_{n ≥ 0} B_n` be a standard graded `A`-algebra (`B_0 = A`,
`B = A[B_1]`, `B_1` finitely generated over `A`), and let `M = ⨁_{n ∈ ℤ} M_n` be a finitely
generated `ℤ`-graded `B`-module. Then:
1. Each graded component `M_n` has finite length over `A`;
2. `M_n = 0` for all `n ≪ 0`;
3. The Hilbert function `n ↦ ℓ_A(M_n)` is of polynomial type of degree `< ringKrullDim B`
   (`IsPolynomialTypeOfDimBound (ringKrullDim B)`). -/
theorem hilbertPoly_gradedModule_of_artinian
    {A B M : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ]
    (hB₀ : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra A B))
    (hB₁ : Algebra.adjoin A (ℬ 1 : Set B) = ⊤)
    (hB₁_fg : Module.Finite A (ℬ 1))
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul ℬ ℳ] [Module.Finite B M] :
    (∀ n : ℤ, IsFiniteLength A (ℳ n)) ∧
      (∃ n₀ : ℤ, ∀ n < n₀, ℳ n = ⊥) ∧
      IsPolynomialType (fun n : ℕ ↦ (Module.length A (ℳ (n : ℤ))).toNat) ∧
      IsPolynomialTypeOfDimBound (ringKrullDim B)
        (fun n : ℕ ↦ (Module.length A (ℳ (n : ℤ))).toNat) := by
  obtain ⟨hfl, hlow⟩ := gradedModule_finiteness_and_lower_bound ℬ hB₀ hB₁ hB₁_fg ℳ
  obtain ⟨_, r, hr⟩ := finiteType_of_adjoin_grade_one ℬ hB₁ hB₁_fg
  have hdim_le : ringKrullDim B ≤ (r : WithBot ℕ∞) := by
    calc ringKrullDim B ≤ ringKrullDim A + (r : WithBot ℕ∞) := hr
      _ ≤ 0 + (r : WithBot ℕ∞) := add_le_add_left ringKrullDim_le_zero_of_isArtinianRing _
      _ = (r : WithBot ℕ∞) := zero_add _
  have hpoly_dim : IsPolynomialTypeOfDimBound (ringKrullDim B)
      (fun n : ℕ ↦ (Module.length A (ℳ (n : ℤ))).toNat) := by
    refine hilbertPoly_reduction_to_prime_quotients ℬ hB₀ hB₁ hB₁_fg (fun P hP_prime hP_hom ↦ ?_) ℳ
    let B' := B ⧸ P
    let ℬ' := TauCeti.GradedAlgebra.quotientPiece ℬ P
    let _ : GradedAlgebra ℬ' := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece ℬ P hP_hom
    obtain ⟨hB'₀, hB'₁, hB'₁_fg⟩ := quotientPiece_props ℬ hB₀ hB₁ hB₁_fg P
    have hdim_B' : ringKrullDim B' ≤ (r : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le P).trans hdim_le
    let _ : DirectSum.Decomposition (natToIntGrade ℬ') := decompositionNatToIntGrade ℬ'
    have _ : SetLike.GradedSMul ℬ' (natToIntGrade ℬ') := gradedSMulNatToIntGrade ℬ'
    have hIH :=
      hilbertPoly_domain_induction
        r B' ℬ' hB'₀ hB'₁ hB'₁_fg hdim_B' B' (natToIntGrade ℬ')
    refine (hIH.mono (ringKrullDim_quotient_le P)).of_eventually_eq ⟨0, fun n _ ↦ ?_⟩
    have heq : natToIntGrade ℬ' (n : ℤ) = ℬ' n := by simp [natToIntGrade]
    rw [heq]
  exact ⟨hfl, hlow, hpoly_dim.isPolynomialType, hpoly_dim⟩

end HilbertSerre

end Papers.arxiv_2401_02751
