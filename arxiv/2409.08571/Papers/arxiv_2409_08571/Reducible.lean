module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08571.ReducibleBasic

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.SpecificGroups.CyclicSubgroupLattice
import PaperLib.RepresentationTheory.Character.GroupDeterminant.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Conjugacy Classes of Reducible Cube-Free $p'$-Subgroups of $\mathrm{GL}(2, q)$

This module completes Section 2 of Kumar--Venkataraman (`arXiv:2409.08571`) on top of
`ReducibleBasic`, decomposing `DiagSubgroup` and its Weyl fixed-point set over prime factors of
$m$ and matching them with $\rho(m, H)$ and $\delta(m, H)$ to establish:

$$2 \cdot N_{\mathrm{red}}(m, H) = \rho(m, H) + \delta(m, H).$$

## Main declarations

- `cnjugcy_clss_of_rducble_sbgrps`: main reducible conjugacy-class counting theorem
  (`main.tex:230-254`).

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 1, lines 230--254, and
  Section 2, lines 267--313): Theorem `\label{cnjugcy_clss_of_rducble_sbgrps}` and its proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Sylow factorization of `DiagSubgroup` and matching $\rho(m, H), \delta(m, H)$ -/

section SylowFactorization

private def diagSylow (F : Type*) [Field F] (r : ℕ) : Subgroup (GL (Fin 2) F) :=
  (Subgroup.piCore {r} (TauCeti.diagonalTorus F 2)).map (TauCeti.diagonalTorus F 2).subtype

private lemma diagSylow_le_diagonalTorus (F : Type*) [Field F] (r : ℕ) :
    diagSylow F r ≤ TauCeti.diagonalTorus F 2 :=
  Subgroup.map_subtype_le _

private lemma isPiGroup_diagSylow (F : Type*) [Field F] [Finite F] (r : ℕ) :
    IsPiGroup {r} ↥(diagSylow F r) := by
  have _ : Finite (TauCeti.diagonalTorus F 2) :=
    Finite.of_equiv (Fin 2 → Fˣ) (TauCeti.diagonalTorusEquiv F 2).toEquiv
  exact (Subgroup.isPiGroup_piCore {r} (TauCeti.diagonalTorus F 2)).map _

private lemma mem_diagSylow_iff {F : Type*} [Field F] [Finite F] {r : ℕ} (hr : r.Prime)
    {g : GL (Fin 2) F} :
    g ∈ diagSylow F r ↔ g ∈ TauCeti.diagonalTorus F 2 ∧ ∃ k : ℕ, orderOf g = r ^ k := by
  have : Fact r.Prime := ⟨hr⟩
  have _ : Finite (TauCeti.diagonalTorus F 2) :=
    Finite.of_equiv (Fin 2 → Fˣ) (TauCeti.diagonalTorusEquiv F 2).toEquiv
  have _ := isMulCommutative_diagonalTorus F
  let _ : CommGroup (TauCeti.diagonalTorus F 2) :=
    { (inferInstance : Group (TauCeti.diagonalTorus F 2)) with mul_comm := mul_comm' }
  constructor
  · intro hg
    obtain ⟨⟨x, hxD⟩, hx_pi, rfl⟩ := Subgroup.mem_map.mp hg
    have hpg : IsPGroup r (Subgroup.zpowers (⟨x, hxD⟩ : TauCeti.diagonalTorus F 2)) :=
      isPiGroup_singleton_iff_isPGroup.mp
        (Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mp hx_pi)
    obtain ⟨k, hk⟩ := hpg.exists_card_eq
    refine ⟨hxD, k, ?_⟩
    simpa [Nat.card_zpowers, Subgroup.orderOf_mk] using hk
  · rintro ⟨hgD, k, hk⟩
    have hpg : IsPGroup r (Subgroup.zpowers (⟨g, hgD⟩ : TauCeti.diagonalTorus F 2)) :=
      IsPGroup.iff_card.mpr ⟨k, by simpa [Nat.card_zpowers, Subgroup.orderOf_mk] using hk⟩
    have hpi : IsPiGroup {r} (Subgroup.zpowers (⟨g, hgD⟩ : TauCeti.diagonalTorus F 2)) :=
      isPiGroup_singleton_iff_isPGroup.mpr hpg
    exact Subgroup.mem_map.mpr ⟨⟨g, hgD⟩,
      Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr hpi, rfl⟩

private lemma conj_smul_diagSylow_of_mem_monomialSubgroup {F : Type*} [Field F] [Finite F]
    {g : GL (Fin 2) F} (hg : g ∈ monomialSubgroup F) {r : ℕ} (hr : r.Prime) :
    MulAut.conj g • diagSylow F r = diagSylow F r := by
  have hsub (x : GL (Fin 2) F) (hx : x ∈ monomialSubgroup F) :
      MulAut.conj x • diagSylow F r ≤ diagSylow F r := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyD, k, hk⟩ := (mem_diagSylow_iff hr).mp hy
    refine (mem_diagSylow_iff hr).mpr ⟨?_, k, ?_⟩
    · have hconj : MulAut.conj x • diagSylow F r ≤ TauCeti.diagonalTorus F 2 :=
        conj_smul_le_diagonalTorus_of_mem_monomialSubgroup hx (diagSylow_le_diagonalTorus F r)
      exact hconj (Subgroup.smul_mem_pointwise_smul y (MulAut.conj x) (diagSylow F r) hy)
    · change orderOf ((MulAut.conj x) y) = r ^ k
      rw [(MulAut.conj x).orderOf_eq, hk]
  refine le_antisymm (hsub g hg) ?_
  have hinv := hsub g⁻¹ ((monomialSubgroup F).inv_mem hg)
  have h1 := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g) |>.mpr hinv
  rwa [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h1

private lemma le_diagSylow_of_card_eq_prime_pow {F : Type*} [Field F] [Finite F]
    {S : Subgroup (GL (Fin 2) F)} {r β : ℕ} (hr : r.Prime)
    (hSD : S ≤ TauCeti.diagonalTorus F 2) (hScard : Nat.card S = r ^ β) :
    S ≤ diagSylow F r := by
  intro x hx
  refine (mem_diagSylow_iff hr).mpr ⟨hSD hx, ?_⟩
  have hdvd : orderOf x ∣ r ^ β := by
    simpa [Subgroup.orderOf_mk, hScard] using orderOf_dvd_natCard (⟨x, hx⟩ : S)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hr).mp hdvd
  exact ⟨k, hk⟩

private lemma isPiGroup_sup_diag {F : Type*} [Field F] {π : Set ℕ} {A B : Subgroup (GL (Fin 2) F)}
    (hAD : A ≤ TauCeti.diagonalTorus F 2) (hBD : B ≤ TauCeti.diagonalTorus F 2)
    (hA : IsPiGroup π A) (hB : IsPiGroup π B) :
    IsPiGroup π ↥(A ⊔ B) := by
  have _ := isMulCommutative_diagonalTorus F
  let f : ↥A × ↥B →* GL (Fin 2) F :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := mul_one 1
      map_mul' := fun p₁ p₂ ↦ by
        have hcomm : p₂.1.1 * p₁.2.1 = p₁.2.1 * p₂.1.1 :=
          congrArg Subtype.val (mul_comm' (⟨p₂.1.1, hAD p₂.1.2⟩ : TauCeti.diagonalTorus F 2)
            ⟨p₁.2.1, hBD p₁.2.2⟩)
        calc (p₁.1.1 * p₂.1.1) * (p₁.2.1 * p₂.2.1)
            = p₁.1.1 * (p₂.1.1 * p₁.2.1) * p₂.2.1 := by group
          _ = p₁.1.1 * (p₁.2.1 * p₂.1.1) * p₂.2.1 := by rw [hcomm]
          _ = (p₁.1.1 * p₁.2.1) * (p₂.1.1 * p₂.2.1) := by group }
  have hrange : f.range = A ⊔ B := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      exact (A ⊔ B).mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)
    · intro a ha
      exact ⟨(⟨a, ha⟩, 1), mul_one a⟩
    · intro b hb
      exact ⟨(1, ⟨b, hb⟩), one_mul b⟩
  have hpi_prod : IsPiGroup π (↥A × ↥B) := IsPiGroup.prod hA hB
  have hpi_range : IsPiGroup π ↥f.range :=
    hpi_prod.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  exact hpi_range.of_equiv (MulEquiv.subgroupCongr hrange)

private lemma mem_diag_sup_iff {F : Type*} [Field F] {A B : Subgroup (GL (Fin 2) F)}
    (hAD : A ≤ TauCeti.diagonalTorus F 2) (hBD : B ≤ TauCeti.diagonalTorus F 2)
    {x : GL (Fin 2) F} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  have _ := isMulCommutative_diagonalTorus F
  constructor
  · intro hx
    have hx_top : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈ A.subgroupOf (A ⊔ B) ⊔ B.subgroupOf (A ⊔ B) := by
      have htop : A.subgroupOf (A ⊔ B) ⊔ B.subgroupOf (A ⊔ B) = ⊤ := by
        rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype,
          Subgroup.map_subgroupOf_eq_of_le (le_sup_left : A ≤ A ⊔ B),
          Subgroup.map_subgroupOf_eq_of_le (le_sup_right : B ≤ A ⊔ B)]
      rw [htop]
      exact Subgroup.mem_top _
    have hnorm : (A.subgroupOf (A ⊔ B)).Normal := ⟨fun ⟨a, _⟩ ha ⟨y, _⟩ ↦ by
      rw [Subgroup.mem_subgroupOf] at ha ⊢
      have hyD : y ∈ TauCeti.diagonalTorus F 2 := sup_le hAD hBD ‹_›
      have haD : a ∈ TauCeti.diagonalTorus F 2 := hAD ha
      have hm := congrArg Subtype.val
        (mul_comm' (⟨y, hyD⟩ : TauCeti.diagonalTorus F 2) ⟨a, haD⟩)
      change y * a = a * y at hm
      change y * a * y⁻¹ ∈ A
      rw [hm, mul_inv_cancel_right]
      exact ha⟩
    have hx_mul : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈
        ((A.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B)) * (B.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B))) := by
      rwa [← Subgroup.normal_mul (A.subgroupOf (A ⊔ B)) (B.subgroupOf (A ⊔ B))]
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hx_mul
    exact ⟨a.1, Subgroup.mem_subgroupOf.mp ha, b.1, Subgroup.mem_subgroupOf.mp hb,
      (congrArg Subtype.val hab).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (A ⊔ B).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

private lemma diag_sup_mulEquiv_prod {F : Type*} [Field F] {A B : Subgroup (GL (Fin 2) F)}
    (hAD : A ≤ TauCeti.diagonalTorus F 2) (hBD : B ≤ TauCeti.diagonalTorus F 2)
    (hdisj : Disjoint A B) :
    Nonempty (↥A × ↥B ≃* ↥(A ⊔ B)) := by
  have _ := isMulCommutative_diagonalTorus F
  let f : ↥A × ↥B →* ↥(A ⊔ B) :=
    { toFun := fun p ↦
        ⟨p.1.1 * p.2.1, (A ⊔ B).mul_mem (Subgroup.mem_sup_left p.1.2)
          (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p₁ p₂ ↦ by
        apply Subtype.ext
        have hcomm : p₂.1.1 * p₁.2.1 = p₁.2.1 * p₂.1.1 :=
          congrArg Subtype.val (mul_comm' (⟨p₂.1.1, hAD p₂.1.2⟩ : TauCeti.diagonalTorus F 2)
            ⟨p₁.2.1, hBD p₁.2.2⟩)
        calc (p₁.1.1 * p₂.1.1) * (p₁.2.1 * p₂.2.1)
            = p₁.1.1 * (p₂.1.1 * p₁.2.1) * p₂.2.1 := by group
          _ = p₁.1.1 * (p₁.2.1 * p₂.1.1) * p₂.2.1 := by rw [hcomm]
          _ = (p₁.1.1 * p₁.2.1) * (p₂.1.1 * p₂.2.1) := by group }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨a, b⟩ hab
    have hmul : a.1 * b.1 = 1 := congrArg Subtype.val hab
    have ha_inv : a.1 = b.1⁻¹ := eq_inv_of_mul_eq_one_left hmul
    have hinf : a.1 ∈ A ⊓ B := ⟨a.2, ha_inv ▸ B.inv_mem b.2⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hinf
    have hb1 : b.1 = 1 := by rw [hinf, one_mul] at hmul; exact hmul
    exact Prod.ext (Subtype.ext hinf) (Subtype.ext hb1)
  have hsurj : Function.Surjective f := by
    intro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_diag_sup_iff hAD hBD).mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

private lemma diag_sup_isPiGroup_of_finset {F : Type*} [Field F] [Finite F]
    (s : Finset ℕ) (S : ℕ → Subgroup (GL (Fin 2) F))
    (hS : ∀ r ∈ s, S r ≤ diagSylow F r) :
    IsPiGroup (s : Set ℕ) ↥(s.sup S) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    simpa using IsPiGroup.of_bot (∅ : Set ℕ) (GL (Fin 2) F)
  | @insert r s hr ih =>
    rw [Finset.sup_insert]
    have hrS : S r ≤ diagSylow F r := hS r (Finset.mem_insert_self r s)
    have hsS : ∀ q ∈ s, S q ≤ diagSylow F q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hD1 : S r ≤ TauCeti.diagonalTorus F 2 := hrS.trans (diagSylow_le_diagonalTorus F r)
    have hD2 : s.sup S ≤ TauCeti.diagonalTorus F 2 :=
      Finset.sup_le fun q hq ↦ (hsS q hq).trans (diagSylow_le_diagonalTorus F q)
    have hpi1 : IsPiGroup (insert r (s : Set ℕ)) ↥(S r) :=
      ((isPiGroup_diagSylow F r).to_le hrS).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have hpi2 : IsPiGroup (insert r (s : Set ℕ)) ↥(s.sup S) :=
      (ih hsS).mono (Set.subset_insert r (s : Set ℕ))
    simpa [Finset.coe_insert] using isPiGroup_sup_diag hD1 hD2 hpi1 hpi2

private lemma diag_finset_sup_inf_eq {F : Type*} [Field F] [Finite F]
    (s : Finset ℕ) (S : ℕ → Subgroup (GL (Fin 2) F))
    (hS : ∀ r ∈ s, S r ≤ diagSylow F r) {q : ℕ} (hq : q ∈ s) :
    (s.sup S) ⊓ diagSylow F q = S q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hq (Finset.notMem_empty q)
  | @insert r s hr ih =>
    rw [Finset.sup_insert]
    have hrS : S r ≤ diagSylow F r := hS r (Finset.mem_insert_self r s)
    have hsS : ∀ t ∈ s, S t ≤ diagSylow F t := fun t ht ↦ hS t (Finset.mem_insert_of_mem ht)
    have hDr : S r ≤ TauCeti.diagonalTorus F 2 := hrS.trans (diagSylow_le_diagonalTorus F r)
    have hDs : s.sup S ≤ TauCeti.diagonalTorus F 2 :=
      Finset.sup_le fun t ht ↦ (hsS t ht).trans (diagSylow_le_diagonalTorus F t)
    rcases Finset.mem_insert.mp hq with rfl | hq_s
    · refine le_antisymm ?_ (le_inf le_sup_left hrS)
      intro x ⟨hx_sup, hx_q⟩
      obtain ⟨a, ha, b, hb, hx_eq⟩ := (mem_diag_sup_iff hDr hDs).mp hx_sup
      have hb_q : b ∈ diagSylow F q := by
        have hba : b = a⁻¹ * x := by rw [hx_eq]; group
        rw [hba]
        exact (diagSylow F q).mul_mem ((diagSylow F q).inv_mem (hrS ha)) hx_q
      have hdisj_qs : Disjoint (diagSylow F q) (s.sup S) :=
        IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton_left.mpr hr)
          (isPiGroup_diagSylow F q) (diag_sup_isPiGroup_of_finset s S hsS)
      have hb1 : b = 1 := by
        have hinf : b ∈ diagSylow F q ⊓ s.sup S := ⟨hb_q, hb⟩
        rwa [hdisj_qs.eq_bot, Subgroup.mem_bot] at hinf
      rw [hx_eq, hb1, mul_one]
      exact ha
    · have hih := ih hsS hq_s
      rw [← hih]
      refine le_antisymm ?_ (inf_le_inf_right _ le_sup_right)
      intro x ⟨hx_sup, hx_q⟩
      obtain ⟨a, ha, b, hb, hx_eq⟩ := (mem_diag_sup_iff hDr hDs).mp hx_sup
      have ha_mem : a ∈ diagSylow F q ⊔ s.sup S := by
        have hax : a = x * b⁻¹ := by rw [hx_eq]; group
        rw [hax]
        exact (diagSylow F q ⊔ s.sup S).mul_mem (Subgroup.mem_sup_left hx_q)
          (Subgroup.mem_sup_right ((s.sup S).inv_mem hb))
      have hpi_rhs : IsPiGroup (s : Set ℕ) ↥(diagSylow F q ⊔ s.sup S) :=
        isPiGroup_sup_diag (diagSylow_le_diagonalTorus F q) hDs
          ((isPiGroup_diagSylow F q).mono (Set.singleton_subset_iff.mpr hq_s))
          (diag_sup_isPiGroup_of_finset s S hsS)
      have hdisj_rhs : Disjoint (S r) (diagSylow F q ⊔ s.sup S) :=
        IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton_left.mpr hr)
          ((isPiGroup_diagSylow F r).to_le hrS) hpi_rhs
      have ha1 : a = 1 := by
        have hinf : a ∈ S r ⊓ (diagSylow F q ⊔ s.sup S) := ⟨ha, ha_mem⟩
        rwa [hdisj_rhs.eq_bot, Subgroup.mem_bot] at hinf
      have hxb : x = b := by rw [hx_eq, ha1, one_mul]
      exact ⟨hxb ▸ hb, hx_q⟩

private lemma diag_finset_sup_nonempty_mulEquiv {F : Type*} [Field F] [Finite F]
    (s : Finset ℕ) (S₁ S₂ : ℕ → Subgroup (GL (Fin 2) F))
    (hS₁ : ∀ r ∈ s, S₁ r ≤ diagSylow F r) (hS₂ : ∀ r ∈ s, S₂ r ≤ diagSylow F r)
    (heq : ∀ r ∈ s, Nonempty (S₁ r ≃* S₂ r)) :
    Nonempty (↥(s.sup S₁) ≃* ↥(s.sup S₂)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨MulEquiv.refl _⟩
  | @insert r s hr ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    have hS₁s : ∀ q ∈ s, S₁ q ≤ diagSylow F q := fun q hq ↦ hS₁ q (Finset.mem_insert_of_mem hq)
    have hS₂s : ∀ q ∈ s, S₂ q ≤ diagSylow F q := fun q hq ↦ hS₂ q (Finset.mem_insert_of_mem hq)
    obtain ⟨er⟩ := heq r (Finset.mem_insert_self r s)
    obtain ⟨es⟩ := ih hS₁s hS₂s fun q hq ↦ heq q (Finset.mem_insert_of_mem hq)
    have hdisj₁ : Disjoint (S₁ r) (s.sup S₁) :=
      IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton_left.mpr hr)
        ((isPiGroup_diagSylow F r).to_le (hS₁ r (Finset.mem_insert_self r s)))
        (diag_sup_isPiGroup_of_finset s S₁ hS₁s)
    have hdisj₂ : Disjoint (S₂ r) (s.sup S₂) :=
      IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton_left.mpr hr)
        ((isPiGroup_diagSylow F r).to_le (hS₂ r (Finset.mem_insert_self r s)))
        (diag_sup_isPiGroup_of_finset s S₂ hS₂s)
    obtain ⟨e₁⟩ := diag_sup_mulEquiv_prod
      ((hS₁ r (Finset.mem_insert_self r s)).trans (diagSylow_le_diagonalTorus F r))
      (Finset.sup_le fun q hq ↦ (hS₁s q hq).trans (diagSylow_le_diagonalTorus F q)) hdisj₁
    obtain ⟨e₂⟩ := diag_sup_mulEquiv_prod
      ((hS₂ r (Finset.mem_insert_self r s)).trans (diagSylow_le_diagonalTorus F r))
      (Finset.sup_le fun q hq ↦ (hS₂s q hq).trans (diagSylow_le_diagonalTorus F q)) hdisj₂
    exact ⟨e₁.symm.trans ((er.prodCongr es).trans e₂)⟩

private lemma natCard_diag_finset_sup {F : Type*} [Field F] [Finite F]
    (s : Finset ℕ) (S : ℕ → Subgroup (GL (Fin 2) F))
    (hS : ∀ r ∈ s, S r ≤ diagSylow F r) :
    Nat.card ↥(s.sup S) = ∏ r ∈ s, Nat.card ↥(S r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.sup_insert, Finset.prod_insert hr]
    have hsS : ∀ q ∈ s, S q ≤ diagSylow F q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hdisj : Disjoint (S r) (s.sup S) :=
      IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton_left.mpr hr)
        ((isPiGroup_diagSylow F r).to_le (hS r (Finset.mem_insert_self r s)))
        (diag_sup_isPiGroup_of_finset s S hsS)
    obtain ⟨e⟩ := diag_sup_mulEquiv_prod
      ((hS r (Finset.mem_insert_self r s)).trans (diagSylow_le_diagonalTorus F r))
      (Finset.sup_le fun q hq ↦ (hsS q hq).trans (diagSylow_le_diagonalTorus F q)) hdisj
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, ih hsS]

private lemma smul_finset_sup {G : Type*} [Group G] (g : G) (s : Finset ℕ)
    (S : ℕ → Subgroup G) :
    MulAut.conj g • s.sup S = s.sup (fun r ↦ MulAut.conj g • S r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty]
    ext x
    simp
  | @insert r s hr ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Subgroup.smul_sup, ih]

private lemma diag_eq_finset_sup_of_isPiGroup {F : Type*} [Field F] [Finite F]
    (s : Finset ℕ) (T : Subgroup (GL (Fin 2) F)) (hTD : T ≤ TauCeti.diagonalTorus F 2)
    (hpi : IsPiGroup (s : Set ℕ) T) :
    T = s.sup (fun r ↦ T ⊓ diagSylow F r) := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun _ _ ↦ inf_le_left)
  revert T hTD hpi
  induction s using Finset.induction_on with
  | empty =>
    intro T hTD hpi
    rw [Finset.sup_empty]
    have hsub : Subsingleton T := isPiGroup_empty_iff_subsingleton.mp (by simpa using hpi)
    intro x hx
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : T) 1))
  | @insert r s hr ih =>
    intro T hTD hpi
    rw [Finset.sup_insert]
    have _ : Finite T :=
      Finite.of_injective (Subgroup.inclusion hTD) (Subgroup.inclusion_injective hTD)
    have _ := isMulCommutative_diagonalTorus F
    have _ : IsMulCommutative T :=
      ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : ↥(TauCeti.diagonalTorus F 2) → GL (Fin 2) F)
        (mul_comm' (⟨a.1, hTD a.2⟩ : TauCeti.diagonalTorus F 2) ⟨b.1, hTD b.2⟩))⟩⟩
    have _ : Group.IsNilpotent T := by
      let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := mul_comm' }
      infer_instance
    let Tr := (Subgroup.piCore {r} T).map T.subtype
    let Tc := (Subgroup.piCore ({r}ᶜ : Set ℕ) T).map T.subtype
    have hTr_le : Tr ≤ T ⊓ diagSylow F r := by
      refine le_inf (Subgroup.map_subtype_le _) ?_
      rintro _ ⟨⟨x, hxT⟩, hx_pi, rfl⟩
      have hx_piD : IsPiGroup {r} (Subgroup.zpowers (⟨x, hTD hxT⟩ : TauCeti.diagonalTorus F 2)) :=
        (Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mp hx_pi).of_equiv
          { toFun := fun z ↦ ⟨⟨z.1.1, hTD z.1.2⟩, by
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
              refine Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext ?_⟩
              simpa [Subgroup.coe_zpow] using congrArg (fun u : T ↦ (u : GL (Fin 2) F)) hk⟩
            invFun := fun z ↦ ⟨⟨z.1.1, by
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
              have h1 : x ^ k = z.1.1 := by
                simpa [Subgroup.coe_zpow] using
                  congrArg (fun u : TauCeti.diagonalTorus F 2 ↦ (u : GL (Fin 2) F)) hk
              exact h1 ▸ T.zpow_mem hxT k⟩, by
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
              refine Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext ?_⟩
              simpa [Subgroup.coe_zpow] using
                congrArg (fun u : TauCeti.diagonalTorus F 2 ↦ (u : GL (Fin 2) F)) hk⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            map_mul' := fun _ _ ↦ rfl }
      have _ : Finite (TauCeti.diagonalTorus F 2) :=
        Finite.of_equiv (Fin 2 → Fˣ) (TauCeti.diagonalTorusEquiv F 2).toEquiv
      have _ : Group.IsNilpotent (TauCeti.diagonalTorus F 2) := by
        let _ : CommGroup (TauCeti.diagonalTorus F 2) :=
          { (inferInstance : Group _) with mul_comm := mul_comm' }
        infer_instance
      exact Subgroup.mem_map.mpr ⟨⟨x, hTD hxT⟩,
        Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr hx_piD, rfl⟩
    have hTc_le_T : Tc ≤ T := Subgroup.map_subtype_le _
    have hTc_pi : IsPiGroup (s : Set ℕ) ↥Tc := by
      have hpi0 : IsPiGroup (insert r (s : Set ℕ)) ↥T := by
        simpa [Finset.coe_insert] using hpi
      have hpi1 : IsPiGroup (insert r (s : Set ℕ)) ↥Tc := hpi0.to_le hTc_le_T
      have hpi2 : IsPiGroup ({r}ᶜ : Set ℕ) ↥Tc :=
        (Subgroup.isPiGroup_piCore ({r}ᶜ : Set ℕ) T).map T.subtype
      rw [isPiGroup_iff] at hpi1 hpi2 ⊢
      intro g
      refine ⟨(hpi1 g).1, fun p hp hdvd ↦ ?_⟩
      have h1 := (hpi1 g).2 p hp hdvd
      have h2 := (hpi2 g).2 p hp hdvd
      rcases Set.mem_insert_iff.mp h1 with rfl | hmem
      · exact absurd rfl h2
      · exact hmem
    have hTc_ih : Tc ≤ s.sup (fun q ↦ Tc ⊓ diagSylow F q) :=
      ih Tc (hTc_le_T.trans hTD) hTc_pi
    have hTc_le_sup : Tc ≤ s.sup (fun q ↦ T ⊓ diagSylow F q) :=
      hTc_ih.trans (Finset.sup_mono_fun fun q _ ↦ inf_le_inf_right _ hTc_le_T)
    intro x hxT
    obtain ⟨⟨a, b⟩, hab⟩ := (Subgroup.piCoreProdComplMulEquiv {r} T).surjective ⟨x, hxT⟩
    rw [Subgroup.piCoreProdComplMulEquiv_apply] at hab
    have hx_eq : x = a.1.1 * b.1.1 := (congrArg Subtype.val hab).symm
    rw [hx_eq]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left (hTr_le (Subgroup.mem_map_of_mem T.subtype a.2)))
      (Subgroup.mem_sup_right (hTc_le_sup (Subgroup.mem_map_of_mem T.subtype b.2)))

private lemma card_sylow_part_and_isCyclic_iff {F : Type*} [Field F] [Finite F]
    {T : Subgroup (GL (Fin 2) F)} (hTD : T ≤ TauCeti.diagonalTorus F 2)
    {r : ℕ} (hr : r.Prime) :
    Nat.card ↥(T ⊓ diagSylow F r) = r ^ (Nat.card T).factorization r ∧
      (IsCyclic ↥(T ⊓ diagSylow F r) ↔ ∀ P : Sylow r T, IsCyclic P) := by
  have : Fact r.Prime := ⟨hr⟩
  have _ : Finite T :=
    Finite.of_injective (Subgroup.inclusion hTD) (Subgroup.inclusion_injective hTD)
  have _ := isMulCommutative_diagonalTorus F
  have _ : IsMulCommutative T :=
    ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : ↥(TauCeti.diagonalTorus F 2) → GL (Fin 2) F)
      (mul_comm' (⟨a.1, hTD a.2⟩ : TauCeti.diagonalTorus F 2) ⟨b.1, hTD b.2⟩))⟩⟩
  have _ : Group.IsNilpotent T := by
    let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := mul_comm' }
    infer_instance
  have hsub_eq : (T ⊓ diagSylow F r).subgroupOf T = Subgroup.piCore {r} T := by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf,
      Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent, isPiGroup_singleton_iff_isPGroup,
      IsPGroup.iff_card, Nat.card_zpowers, Subgroup.orderOf_mk, mem_diagSylow_iff hr]
    exact ⟨fun ⟨_, _, k, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨hx, hTD hx, k, hk⟩⟩
  have hcard_eq : Nat.card ↥(T ⊓ diagSylow F r) = Nat.card (Subgroup.piCore {r} T) := by
    rw [← hsub_eq]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (inf_le_left : T ⊓ diagSylow F r ≤ T)).toEquiv.symm
  have hhall := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent {r} T
  have hcard_prod := hhall.natCard_eq_prod
  have hcard_r : Nat.card (Subgroup.piCore {r} T) = r ^ (Nat.card T).factorization r := by
    rw [hcard_prod]
    by_cases hr_mem : r ∈ (Nat.card T).primeFactors
    · have hfilt : (Nat.card T).primeFactors.filter (· ∈ ({r} : Set ℕ)) = {r} := by
        ext p
        simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hr_mem, rfl⟩⟩
      rw [hfilt, Finset.prod_singleton]
    · have hfilt : (Nat.card T).primeFactors.filter (· ∈ ({r} : Set ℕ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        simpa using fun (heq : p = r) ↦ hr_mem (heq ▸ hp)
      have hf0 : (Nat.card T).factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr_mem)
      rw [hfilt, Finset.prod_empty, hf0, pow_zero]
  refine ⟨hcard_eq.trans hcard_r, ?_⟩
  obtain ⟨P₀, hP₀⟩ := (Subgroup.isHallPiSubgroup_singleton_iff (p := r)).mp hhall
  have hcyc_iff : IsCyclic ↥(T ⊓ diagSylow F r) ↔ IsCyclic P₀ := by
    have he := (Subgroup.subgroupOfEquivOfLe (inf_le_left : T ⊓ diagSylow F r ≤ T)).symm.trans
      (MulEquiv.subgroupCongr (hsub_eq.trans hP₀.symm))
    exact MulEquiv.isCyclic he
  rw [hcyc_iff]
  exact ⟨fun h P ↦ (MulEquiv.isCyclic (Sylow.equiv P₀ P)).mp h, fun h ↦ h P₀⟩

private lemma nonempty_mulEquiv_prime_pow_cubefree {A B : Type*} [Group A] [Group B]
    {r β : ℕ} (hr : r.Prime) (hβ : β = 1 ∨ β = 2)
    (hA : Nat.card A = r ^ β) (hB : Nat.card B = r ^ β) (hcyc : IsCyclic A ↔ IsCyclic B) :
    Nonempty (A ≃* B) := by
  by_cases hcA : IsCyclic A
  · have hcB : IsCyclic B := hcyc.mp hcA
    let eA := zmodCyclicMulEquiv hcA
    let eB := zmodCyclicMulEquiv hcB
    rw [hA] at eA
    rw [hB] at eB
    exact ⟨eA.symm.trans eB⟩
  · have hcB : ¬ IsCyclic B := fun h ↦ hcA (hcyc.mpr h)
    have hβ2 : β = 2 := by
      have : Fact r.Prime := ⟨hr⟩
      rcases hβ with rfl | rfl
      · exact absurd (isCyclic_of_prime_card (by simpa using hA)) hcA
      · rfl
    subst hβ2
    obtain ⟨_, hcasesA⟩ :=
      PaperLib.Group.isMulCommutative_and_exists_mulEquiv_of_card_eq_prime_sq hr hA
    obtain ⟨_, hcasesB⟩ :=
      PaperLib.Group.isMulCommutative_and_exists_mulEquiv_of_card_eq_prime_sq hr hB
    rcases hcasesA with heA | heA
    · obtain ⟨eA⟩ := heA
      exfalso; exact hcA ((MulEquiv.isCyclic eA).mpr inferInstance)
    · rcases hcasesB with heB | heB
      · obtain ⟨eB⟩ := heB
        exfalso; exact hcB ((MulEquiv.isCyclic eB).mpr inferInstance)
      · obtain ⟨eA⟩ := heA
        obtain ⟨eB⟩ := heB
        exact ⟨eA.trans eB.symm⟩

private lemma isCyclic_sylow_of_mulEquiv_red {A B : Type*} [Group A] [Group B] [Finite A]
    [Finite B] {p : ℕ} [Fact p.Prime] (φ : A ≃* B) (hA : ∀ P : Sylow p A, IsCyclic P) :
    ∀ Q : Sylow p B, IsCyclic Q := by
  intro Q
  let K : Subgroup A := (Q : Subgroup B).comap φ.toMonoidHom
  let eSub : (Q : Subgroup B) ≃* K :=
    { toFun := fun x ↦ ⟨φ.symm x.1, by
        change φ (φ.symm x.1) ∈ (Q : Subgroup B)
        rw [φ.apply_symm_apply]; exact x.2⟩
      invFun := fun x ↦ ⟨φ x.1, x.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x.1)
      right_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (φ.symm.map_mul x.1 y.1) }
  have hP : IsPGroup p K := Q.isPGroup.of_equiv eSub
  obtain ⟨P, hle⟩ := hP.exists_le_sylow
  have hcard : Nat.card K = Nat.card P := by
    have hcardA := Nat.card_congr φ.toEquiv
    rw [← Nat.card_congr eSub.toEquiv, Q.card_eq_multiplicity, P.card_eq_multiplicity, hcardA]
  have heq : K = P := Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard.symm)
  have hcP : IsCyclic P := hA P
  rw [← heq] at hcP
  exact isCyclic_of_surjective eSub.symm eSub.symm.surjective

private def DiagSylowFactor (F : Type*) [Field F] (m : ℕ) (H : Type*) [Group H] (r : ℕ) :=
  { S : Subgroup (GL (Fin 2) F) //
    S ≤ diagSylow F r ∧ Nat.card S = r ^ m.factorization r ∧
      (IsCyclic S ↔ ∀ P : Sylow r H, IsCyclic P) }

private lemma diagSubgroup_equiv_pi {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hm_gt : 1 < m) (hcube : Nat.Cubefree m) :
    ∃ e : DiagSubgroup F m H ≃ ∀ r : ↥m.primeFactors, DiagSylowFactor F m H r.1,
      ∀ T r, (e T r).1 = T.val ⊓ diagSylow F r.1 := by
  classical
  have hm_pos : 0 < m := by omega
  have _ : Finite H := Nat.finite_of_card_ne_zero (by rw [hm]; exact hm_pos.ne')
  have hfact_range (r : ℕ) (hr : r ∈ m.primeFactors) :
      m.factorization r = 1 ∨ m.factorization r = 2 := by
    have h1 : 1 ≤ m.factorization r :=
      (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hm_pos.ne'
        (Nat.dvd_of_mem_primeFactors hr)
    have h2 : m.factorization r ≤ 2 :=
      (Nat.cubefree_iff_factorization_le_two hcube.ne_zero).mp hcube r
    omega
  let toFun : DiagSubgroup F m H → ∀ r : ↥m.primeFactors, DiagSylowFactor F m H r.1 :=
    fun T r ↦ ⟨T.val ⊓ diagSylow F r.1, inf_le_right, by
      have hr : r.1.Prime := Nat.prime_of_mem_primeFactors r.2
      have := (card_sylow_part_and_isCyclic_iff T.le_diagonalTorus hr).1
      rwa [T.card_eq] at this, by
      have hr : r.1.Prime := Nat.prime_of_mem_primeFactors r.2
      have : Fact r.1.Prime := ⟨hr⟩
      have _ : Finite T.val := Nat.finite_of_card_ne_zero (by rw [T.card_eq]; exact hm_pos.ne')
      rw [(card_sylow_part_and_isCyclic_iff T.le_diagonalTorus hr).2]
      obtain ⟨e⟩ := T.nonempty_mulEquiv
      exact ⟨isCyclic_sylow_of_mulEquiv_red e, isCyclic_sylow_of_mulEquiv_red e.symm⟩⟩
  let invFun : (∀ r : ↥m.primeFactors, DiagSylowFactor F m H r.1) → DiagSubgroup F m H :=
    fun f ↦
      let Sfun : ℕ → Subgroup (GL (Fin 2) F) := fun r ↦
        if hr : r ∈ m.primeFactors then (f ⟨r, hr⟩).1 else ⊥
      let T := m.primeFactors.sup Sfun
      have hSr (r : ℕ) (hr : r ∈ m.primeFactors) : Sfun r = (f ⟨r, hr⟩).1 :=
        dite_eq_left hr
      have hSfun (r : ℕ) (hr : r ∈ m.primeFactors) : Sfun r ≤ diagSylow F r := by
        rw [hSr r hr]; exact (f ⟨r, hr⟩).2.1
      have hTD : T ≤ TauCeti.diagonalTorus F 2 :=
        Finset.sup_le fun r hr ↦ (hSfun r hr).trans (diagSylow_le_diagonalTorus F r)
      have hTcard : Nat.card T = m := by
        rw [natCard_diag_finset_sup m.primeFactors Sfun hSfun]
        have hprod : (∏ r ∈ m.primeFactors, Nat.card ↥(Sfun r)) =
            ∏ r ∈ m.primeFactors, r ^ m.factorization r := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          exact (Nat.card_congr (MulEquiv.subgroupCongr (hSr r hr)).toEquiv).trans
            (f ⟨r, hr⟩).2.2.1
        rw [hprod]
        exact (Nat.prod_primeFactors_pow_factorization hm_pos.ne').symm
      have hH_pi : IsPiGroup (m.primeFactors : Set ℕ) H :=
        isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦
          Nat.mem_primeFactors.mpr ⟨hp, hm ▸ hdvd, hm_pos.ne'⟩
      have hH_eq : H = m.primeFactors.sup (fun r ↦ H ⊓ diagSylow F r) :=
        diag_eq_finset_sup_of_isPiGroup m.primeFactors H hHD hH_pi
      have hequiv_r (r : ℕ) (hr : r ∈ m.primeFactors) :
          Nonempty (↥(Sfun r) ≃* ↥(H ⊓ diagSylow F r)) := by
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hSc : Nat.card ↥(Sfun r) = r ^ m.factorization r :=
          (Nat.card_congr (MulEquiv.subgroupCongr (hSr r hr)).toEquiv).trans (f ⟨r, hr⟩).2.2.1
        have hHc : Nat.card ↥(H ⊓ diagSylow F r) = r ^ m.factorization r := by
          have := (card_sylow_part_and_isCyclic_iff hHD hrp).1
          rwa [hm] at this
        have hcyc_iff : IsCyclic ↥(Sfun r) ↔ IsCyclic ↥(H ⊓ diagSylow F r) := by
          have h1 : IsCyclic ↥(Sfun r) ↔ ∀ P : Sylow r H, IsCyclic P :=
            (MulEquiv.isCyclic (MulEquiv.subgroupCongr (hSr r hr))).trans (f ⟨r, hr⟩).2.2.2
          exact h1.trans ((card_sylow_part_and_isCyclic_iff hHD hrp).2).symm
        exact nonempty_mulEquiv_prime_pow_cubefree hrp (hfact_range r hr) hSc hHc hcyc_iff
      have hT_iso : Nonempty (↥T ≃* H) := by
        obtain ⟨e⟩ := diag_finset_sup_nonempty_mulEquiv m.primeFactors Sfun
          (fun r ↦ H ⊓ diagSylow F r) hSfun (fun _ _ ↦ inf_le_right) hequiv_r
        exact ⟨e.trans (MulEquiv.subgroupCongr hH_eq.symm)⟩
      { val := T
        le_diagonalTorus := hTD
        card_eq := hTcard
        nonempty_mulEquiv := hT_iso }
  refine ⟨⟨toFun, invFun, fun T ↦ ?_, fun f ↦ ?_⟩, fun _ _ ↦ rfl⟩
  · apply DiagSubgroup.ext
    dsimp only [toFun, invFun]
    have hT_pi : IsPiGroup (m.primeFactors : Set ℕ) T.val := by
      have _ : Finite T.val := Nat.finite_of_card_ne_zero (by rw [T.card_eq]; exact hm_pos.ne')
      exact isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦
        Nat.mem_primeFactors.mpr ⟨hp, T.card_eq ▸ hdvd, hm_pos.ne'⟩
    have hT_eq := diag_eq_finset_sup_of_isPiGroup m.primeFactors T.val T.le_diagonalTorus hT_pi
    conv_rhs => rw [hT_eq]
    refine Finset.sup_congr rfl fun r hr ↦ ?_
    exact dite_eq_left hr
  · ext1 r
    apply Subtype.ext
    dsimp only [toFun, invFun]
    let Sfun : ℕ → Subgroup (GL (Fin 2) F) := fun q ↦
      if hq : q ∈ m.primeFactors then (f ⟨q, hq⟩).1 else ⊥
    have hSfun (q : ℕ) (hq : q ∈ m.primeFactors) : Sfun q ≤ diagSylow F q := by
      dsimp only [Sfun]; rw [dite_eq_left hq]; exact (f ⟨q, hq⟩).2.1
    rw [diag_finset_sup_inf_eq m.primeFactors Sfun hSfun r.2]
    dsimp only [Sfun]
    exact dite_eq_left r.2

private lemma fixedBy_weyl_diagSubgroup_equiv_pi {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hm_gt : 1 < m) (hcube : Nat.Cubefree m) :
    Nonempty (MulAction.fixedBy (DiagSubgroup F m H)
      (⟨TauCeti.GL2WeylElement F, gl2WeylElement_mem_monomialSubgroup F⟩ :
        monomialSubgroup F) ≃
      ∀ r : ↥m.primeFactors,
        { S : DiagSylowFactor F m H r.1 //
          MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 }) := by
  classical
  obtain ⟨e, he⟩ := diagSubgroup_equiv_pi hHD hm hm_gt hcube
  let a := TauCeti.GL2WeylElement F
  let aM : monomialSubgroup F := ⟨a, gl2WeylElement_mem_monomialSubgroup F⟩
  have hfix_iff (T : DiagSubgroup F m H) :
      T ∈ MulAction.fixedBy (DiagSubgroup F m H) aM ↔
        ∀ r : ↥m.primeFactors, MulAut.conj a • (e T r).1 = (e T r).1 := by
    rw [MulAction.mem_fixedBy]
    have hm_pos : 0 < m := by omega
    have hT_pi : IsPiGroup (m.primeFactors : Set ℕ) T.val := by
      have _ : Finite T.val := Nat.finite_of_card_ne_zero (by rw [T.card_eq]; exact hm_pos.ne')
      exact isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦
        Nat.mem_primeFactors.mpr ⟨hp, T.card_eq ▸ hdvd, hm_pos.ne'⟩
    have hT_eq := diag_eq_finset_sup_of_isPiGroup m.primeFactors T.val T.le_diagonalTorus hT_pi
    have hsmul_sup : MulAut.conj a • T.val =
        m.primeFactors.sup (fun r ↦ MulAut.conj a • (T.val ⊓ diagSylow F r)) := by
      conv_lhs => rw [hT_eq]
      exact smul_finset_sup a m.primeFactors (fun r ↦ T.val ⊓ diagSylow F r)
    constructor
    · intro hfix r
      have hrp : r.1.Prime := Nat.prime_of_mem_primeFactors r.2
      have hval : MulAut.conj a • T.val = T.val := by
        simpa [smul_val_diagSubgroup] using congrArg DiagSubgroup.val hfix
      have hinf_eq : MulAut.conj a • (T.val ⊓ diagSylow F r.1) = T.val ⊓ diagSylow F r.1 := by
        rw [Subgroup.smul_inf, hval,
          conj_smul_diagSylow_of_mem_monomialSubgroup (gl2WeylElement_mem_monomialSubgroup F) hrp]
      rw [he T r]
      exact hinf_eq
    · intro hfix
      apply DiagSubgroup.ext
      rw [smul_val_diagSubgroup]
      change MulAut.conj a • T.val = T.val
      rw [hsmul_sup]
      conv_rhs => rw [hT_eq]
      refine Finset.sup_congr rfl fun r hr ↦ ?_
      have h1 := hfix ⟨r, hr⟩
      rwa [he T ⟨r, hr⟩] at h1
  refine ⟨{ toFun := fun T r ↦ ⟨e T.1 r, (hfix_iff T.1).mp T.2 r⟩
            invFun := fun f ↦ ⟨e.symm (fun r ↦ (f r).1), (hfix_iff _).mpr fun r ↦ ?_⟩
            left_inv := fun T ↦ Subtype.ext (e.symm_apply_apply T.1)
            right_inv := fun f ↦ by ext1 r; simp }⟩
  have h1 : e (e.symm (fun r ↦ (f r).1)) r = (f r).1 :=
    congrFun (e.apply_symm_apply (fun r ↦ (f r).1)) r
  exact (congrArg (fun S : DiagSylowFactor F m H r.1 ↦ MulAut.conj a • S.1 = S.1) h1).mpr
    (f r).2

private lemma factor_dvd_sub_one_of_le_diagonalTorus {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hcube : Nat.Cubefree m)
    {r : ℕ} (hr : r ∈ m.primeFactors) :
    ((∀ P : Sylow r H, IsCyclic P) → r ^ m.factorization r ∣ Nat.card F - 1) ∧
      (¬ (∀ P : Sylow r H, IsCyclic P) → m.factorization r = 2 ∧ r ∣ Nat.card F - 1) := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have : Fact r.Prime := ⟨hrp⟩
  have hm_pos : 0 < m := hcube.ne_zero.bot_lt
  have _ : Finite H := Nat.finite_of_card_ne_zero (hm ▸ hm_pos.ne')
  obtain ⟨hcard_part, hcyc_iff⟩ := card_sylow_part_and_isCyclic_iff hHD hrp
  rw [hm] at hcard_part
  have h1 : 1 ≤ m.factorization r :=
    hrp.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors hr)
  have h2 : m.factorization r ≤ 2 :=
    (Nat.cubefree_iff_factorization_le_two hcube.ne_zero).mp hcube r
  refine ⟨fun hcyc ↦ ?_, fun hncyc ↦ ?_⟩
  · have hcyc_sub : IsCyclic ↥(H ⊓ diagSylow F r) := hcyc_iff.mpr hcyc
    obtain ⟨⟨g, hg⟩, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ↥(H ⊓ diagSylow F r))
    obtain ⟨d₁, d₂, hd⟩ := mem_diagonalTorus_iff_exists_dia.mp (hHD hg.1)
    have hg_ord_r : orderOf g = r ^ m.factorization r :=
      (Subgroup.orderOf_mk (H := H ⊓ diagSylow F r) g hg).symm.trans (hg_ord.trans hcard_part)
    have hd1 : orderOf d₁ ∣ Nat.card F - 1 := by rw [← Nat.card_units]; exact orderOf_dvd_natCard d₁
    have hd2 : orderOf d₂ ∣ Nat.card F - 1 := by rw [← Nat.card_units]; exact orderOf_dvd_natCard d₂
    rw [← hg_ord_r, hd, orderOf_dia]
    exact Nat.lcm_dvd hd1 hd2
  · have hncyc_sub : ¬ IsCyclic ↥(H ⊓ diagSylow F r) := mt hcyc_iff.mp hncyc
    have hβ2 : m.factorization r = 2 := by
      by_contra hne
      have hβ1 : m.factorization r = 1 := by omega
      rw [hβ1, pow_one] at hcard_part
      exact hncyc_sub (isCyclic_of_prime_card hcard_part)
    refine ⟨hβ2, ?_⟩
    have hgt1 : 1 < Nat.card ↥(H ⊓ diagSylow F r) := by
      rw [hcard_part, hβ2]
      exact one_lt_pow₀ hrp.one_lt (by decide)
    have hnt : Nontrivial ↥(H ⊓ diagSylow F r) := Finite.one_lt_card_iff_nontrivial.mp hgt1
    obtain ⟨⟨g, hg⟩, hg_ne1⟩ := exists_ne (1 : ↥(H ⊓ diagSylow F r))
    have hg_ne : g ≠ 1 := fun h ↦ hg_ne1 (Subtype.ext h)
    have hg_ord_dvd : orderOf g ∣ r ^ 2 := by
      calc orderOf g
          = orderOf (⟨g, hg⟩ : ↥(H ⊓ diagSylow F r)) :=
            (Subgroup.orderOf_mk (H := H ⊓ diagSylow F r) g hg).symm
        _ ∣ Nat.card ↥(H ⊓ diagSylow F r) := orderOf_dvd_natCard _
        _ = r ^ 2 := by rw [hcard_part, hβ2]
    have hr_dvd_g : r ∣ orderOf g := by
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hrp).mp hg_ord_dvd
      have hj0 : j ≠ 0 := fun h0 ↦ hg_ne (orderOf_eq_one_iff.mp (by rw [hj, h0, pow_zero]))
      rw [hj]
      exact dvd_pow_self r hj0
    obtain ⟨d₁, d₂, hd⟩ := mem_diagonalTorus_iff_exists_dia.mp (hHD hg.1)
    have hd1 : orderOf d₁ ∣ Nat.card F - 1 := by rw [← Nat.card_units]; exact orderOf_dvd_natCard d₁
    have hd2 : orderOf d₂ ∣ Nat.card F - 1 := by rw [← Nat.card_units]; exact orderOf_dvd_natCard d₂
    exact hr_dvd_g.trans (hd ▸ orderOf_dia d₁ d₂ ▸ Nat.lcm_dvd hd1 hd2)

private lemma diagSylowFactor_card {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hcube : Nat.Cubefree m)
    {r : ℕ} (hr : r ∈ m.primeFactors) :
    ((∀ P : Sylow r H, IsCyclic P) →
      Nat.card (DiagSylowFactor F m H r) =
        r ^ m.factorization r + r ^ (m.factorization r - 1)) ∧
    (¬ (∀ P : Sylow r H, IsCyclic P) →
      Nat.card (DiagSylowFactor F m H r) = 1) := by
  classical
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hm_pos : 0 < m := hcube.ne_zero.bot_lt
  have h1 : 1 ≤ m.factorization r :=
    hrp.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨hdvd_cyc, hdvd_ncyc⟩ := factor_dvd_sub_one_of_le_diagonalTorus hHD hm hcube hr
  refine ⟨fun hcyc ↦ ?_, fun hcyc ↦ ?_⟩
  · let e : DiagSylowFactor F m H r ≃
        { S : Subgroup (GL (Fin 2) F) //
          S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ m.factorization r ∧ IsCyclic S } :=
      { toFun := fun S ↦ ⟨S.1, S.2.1.trans (diagSylow_le_diagonalTorus F r),
          S.2.2.1, S.2.2.2.mpr hcyc⟩
        invFun := fun S ↦ ⟨S.1, le_diagSylow_of_card_eq_prime_pow hrp S.2.1 S.2.2.1,
          S.2.2.1, ⟨fun _ ↦ hcyc, fun _ ↦ S.2.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    exact natCard_cyclic_subgroups_diagonalTorus hrp h1 (hdvd_cyc hcyc)
  · obtain ⟨hβ2, hr_dvd⟩ := hdvd_ncyc hcyc
    let e : DiagSylowFactor F m H r ≃
        { S : Subgroup (GL (Fin 2) F) //
          S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ 2 ∧ ¬ IsCyclic S } :=
      { toFun := fun S ↦ ⟨S.1, S.2.1.trans (diagSylow_le_diagonalTorus F r),
          S.2.2.1.trans (by rw [hβ2]), fun h ↦ hcyc (S.2.2.2.mp h)⟩
        invFun := fun S ↦ ⟨S.1, le_diagSylow_of_card_eq_prime_pow hrp S.2.1
        (S.2.2.1.trans (congrArg (r ^ ·) hβ2.symm)),
          S.2.2.1.trans (by rw [hβ2]), ⟨fun h ↦ absurd h S.2.2.2, fun hc ↦ absurd hc hcyc⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    obtain ⟨Q, hQ, hQuniq⟩ := unique_noncyclic_prime_sq_le_diagonalTorus hrp hr_dvd
    have huniq : Unique { S : Subgroup (GL (Fin 2) F) //
        S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ 2 ∧ ¬ IsCyclic S } :=
      ⟨⟨⟨Q, hQ⟩⟩, fun S ↦ Subtype.ext (hQuniq S.1 S.2)⟩
    exact Nat.card_unique

private lemma weyl_fixed_diagSylowFactor_card {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hcube : Nat.Cubefree m)
    {r : ℕ} (hr : r ∈ m.primeFactors) :
    ((∀ P : Sylow r H, IsCyclic P) → 2 < r →
      Nat.card { S : DiagSylowFactor F m H r //
        MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 } = 2) ∧
    ((∀ P : Sylow r H, IsCyclic P) → r = 2 → m.factorization 2 = 2 →
      Nat.card { S : DiagSylowFactor F m H r //
        MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 } = 2) ∧
    ((∀ P : Sylow r H, IsCyclic P) → r = 2 → m.factorization 2 ≠ 2 →
      Nat.card { S : DiagSylowFactor F m H r //
        MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 } = 1) ∧
    (¬ (∀ P : Sylow r H, IsCyclic P) →
      Nat.card { S : DiagSylowFactor F m H r //
        MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 } = 1) := by
  classical
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hm_pos : 0 < m := hcube.ne_zero.bot_lt
  have h1 : 1 ≤ m.factorization r :=
    hrp.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors hr)
  have h2 : m.factorization r ≤ 2 :=
    (Nat.cubefree_iff_factorization_le_two hcube.ne_zero).mp hcube r
  obtain ⟨hdvd_cyc, hdvd_ncyc⟩ := factor_dvd_sub_one_of_le_diagonalTorus hHD hm hcube hr
  have hcyc_aux (hcyc : ∀ P : Sylow r H, IsCyclic P) :
      Nat.card { S : DiagSylowFactor F m H r //
          MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 } =
        if 2 < r then 2 else if m.factorization r = 2 then 2 else 1 := by
    let e : { S : DiagSylowFactor F m H r //
          MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 } ≃
        { S : Subgroup (GL (Fin 2) F) //
          S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ m.factorization r ∧ IsCyclic S ∧
          MulAut.conj (TauCeti.GL2WeylElement F) • S = S } :=
      { toFun := fun S ↦ ⟨S.1.1, S.1.2.1.trans (diagSylow_le_diagonalTorus F r),
          S.1.2.2.1, S.1.2.2.2.mpr hcyc, S.2⟩
        invFun := fun S ↦ ⟨⟨S.1, le_diagSylow_of_card_eq_prime_pow hrp S.2.1 S.2.2.1,
          S.2.2.1, ⟨fun _ ↦ hcyc, fun _ ↦ S.2.2.2.1⟩⟩, S.2.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    have hcase : 2 < r ∨ m.factorization r = 1 ∨ m.factorization r = 2 := by
      by_cases hr2 : 2 < r
      · exact Or.inl hr2
      · right; omega
    have hres := natCard_weyl_fixed_cyclic_subgroups_diagonalTorus hrp h1 (hdvd_cyc hcyc) hcase
    rw [hres]
    by_cases hr2 : 2 < r
    · rw [ite_eq_left hr2, ite_eq_left hr2]
    · rw [ite_eq_right hr2, ite_eq_right hr2]
      have h12 : m.factorization r = 1 ∨ m.factorization r = 2 := by omega
      rcases h12 with h | h <;> rw [h] <;> decide
  refine ⟨fun hcyc hr2 ↦ ?_, fun hcyc hr2 hm2 ↦ ?_, fun hcyc hr2 hm2 ↦ ?_, fun hcyc ↦ ?_⟩
  · rw [hcyc_aux hcyc, ite_eq_left hr2]
  · rw [hcyc_aux hcyc, ite_eq_right (by omega), ite_eq_left (hr2 ▸ hm2)]
  · rw [hcyc_aux hcyc, ite_eq_right (by omega), ite_eq_right (hr2 ▸ hm2)]
  · obtain ⟨hβ2, hr_dvd⟩ := hdvd_ncyc hcyc
    let e : { S : DiagSylowFactor F m H r //
          MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 } ≃
        { S : Subgroup (GL (Fin 2) F) //
          S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ 2 ∧ ¬ IsCyclic S } :=
      { toFun := fun S ↦ ⟨S.1.1, S.1.2.1.trans (diagSylow_le_diagonalTorus F r),
          S.1.2.2.1.trans (by rw [hβ2]), fun h ↦ hcyc (S.1.2.2.2.mp h)⟩
        invFun := fun S ↦ ⟨⟨S.1, le_diagSylow_of_card_eq_prime_pow hrp S.2.1
            (S.2.2.1.trans (congrArg (r ^ ·) hβ2.symm)),
          S.2.2.1.trans (by rw [hβ2]), ⟨fun h ↦ absurd h S.2.2.2, fun hc ↦ absurd hc hcyc⟩⟩,
          weyl_conj_eq_self_of_noncyclic_prime_sq hrp hr_dvd S.2.1 S.2.2.1 S.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    obtain ⟨Q, hQ, hQuniq⟩ := unique_noncyclic_prime_sq_le_diagonalTorus hrp hr_dvd
    have huniq : Unique { S : Subgroup (GL (Fin 2) F) //
        S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ 2 ∧ ¬ IsCyclic S } :=
      ⟨⟨⟨Q, hQ⟩⟩, fun S ↦ Subtype.ext (hQuniq S.1 S.2)⟩
    exact Nat.card_unique

private lemma natCard_diagSubgroup_eq_rhoFormula {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hm_gt : 1 < m) (hcube : Nat.Cubefree m) :
    Nat.card (DiagSubgroup F m H) = rhoFormula m H := by
  classical
  obtain ⟨e, -⟩ := diagSubgroup_equiv_pi hHD hm hm_gt hcube
  rw [Nat.card_congr e, Nat.card_pi,
    Finset.prod_coe_sort (s := m.primeFactors) (f := fun r ↦
      Nat.card (DiagSylowFactor F m H r))]
  have hprod_eq :
      (∏ r ∈ m.primeFactors, Nat.card (DiagSylowFactor F m H r)) =
        ∏ r ∈ m.primeFactors,
          if (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
              (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P) then
            r ^ m.factorization r + r ^ (m.factorization r - 1)
          else 1 := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    obtain ⟨hcard_cyc, hcard_ncyc⟩ := diagSylowFactor_card hHD hm hcube hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    by_cases hc : ∀ P : Sylow r H, IsCyclic P
    · rw [hcard_cyc hc]
      have hdisj : (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
          (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P) := by
        by_cases hr2 : r = 2
        · right; refine ⟨hr2, ?_⟩; subst hr2; exact hc
        · left; exact ⟨by have := hrp.two_le; omega, hc⟩
      exact (ite_eq_left hdisj).symm
    · rw [hcard_ncyc hc]
      have hndisj : ¬ ((2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
          (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P)) := by
        rintro (⟨_, h⟩ | ⟨rfl, h⟩) <;> exact hc h
      exact (ite_eq_right hndisj).symm
  rw [hprod_eq, rhoFormula_def]
  let I := oddCyclicPrimes m H
  have hI_sub : I ⊆ m.primeFactors := fun r hr ↦ (mem_oddCyclicPrimes.mp hr).1
  by_cases heven : Even m ∧ isSylowTwoCyclic H
  · have hm2 : 2 ≤ m := by
      rcases heven.1 with ⟨k, hk⟩
      omega
    have h2_mem : 2 ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven.1, by omega⟩
    have hcond_rho : 2 ≤ m ∧ Even m ∧ isSylowTwoCyclic H := ⟨hm2, heven.1, heven.2⟩
    rw [ite_eq_left hcond_rho]
    rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun r ↦ (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨ (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P))]
    have hfilt_eq : m.primeFactors.filter
        (fun r ↦ (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
          (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P)) = insert 2 I := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert, mem_oddCyclicPrimes, I]
      constructor
      · rintro ⟨hr, ⟨hr2, hc⟩ | ⟨rfl, _⟩⟩
        · exact Or.inr ⟨hr, hr2, hc⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hr, hr2, hc⟩)
        · exact ⟨h2_mem, Or.inr ⟨rfl, isSylowTwoCyclic_iff.mp heven.2⟩⟩
        · exact ⟨hr, Or.inl ⟨hr2, hc⟩⟩
    have hprod_not :
        (∏ r ∈ m.primeFactors.filter (fun r ↦ ¬ ((2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
            (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P))),
          if (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨ (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P) then
            r ^ m.factorization r + r ^ (m.factorization r - 1)
          else 1) = 1 :=
      Finset.prod_eq_one fun _ hr ↦ ite_eq_right (Finset.mem_filter.mp hr).2
    have hprod_yes :
        (∏ r ∈ insert 2 I,
          if (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨ (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P) then
            r ^ m.factorization r + r ^ (m.factorization r - 1)
          else 1) =
        ∏ r ∈ insert 2 I, (r ^ m.factorization r + r ^ (m.factorization r - 1)) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [← hfilt_eq] at hr
      exact ite_eq_left (Finset.mem_filter.mp hr).2
    rw [hfilt_eq, hprod_yes, hprod_not, mul_one]
    exact Finset.prod_congr (by ext; simp [I]) fun _ _ ↦ rfl
  · have hnot_rho : ¬ (2 ≤ m ∧ Even m ∧ isSylowTwoCyclic H) := fun ⟨_, h2, h3⟩ ↦ heven ⟨h2, h3⟩
    rw [ite_eq_right hnot_rho]
    have hcond_false (r : ℕ) (hr : r ∈ m.primeFactors) :
        ((2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨ (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P)) ↔
          r ∈ I := by
      simp only [mem_oddCyclicPrimes, I]
      constructor
      · rintro (⟨hr2, hc⟩ | ⟨rfl, hc⟩)
        · exact ⟨hr, hr2, hc⟩
        · exfalso
          have hdvd2 : 2 ∣ m := Nat.dvd_of_mem_primeFactors hr
          exact heven ⟨even_iff_two_dvd.mpr hdvd2, isSylowTwoCyclic_iff.mpr hc⟩
      · rintro ⟨_, hr2, hc⟩
        exact Or.inl ⟨hr2, hc⟩
    have hprod_I :
        (∏ r ∈ m.primeFactors,
          if (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨ (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P) then
            r ^ m.factorization r + r ^ (m.factorization r - 1)
          else 1) =
        ∏ r ∈ I, (r ^ m.factorization r + r ^ (m.factorization r - 1)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors
        (fun r ↦ (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
          (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P))]
      have hfilt_eq : m.primeFactors.filter
          (fun r ↦ (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
            (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P)) = I := by
        ext r
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hr, h⟩ ↦ (hcond_false r hr).mp h,
          fun h ↦ ⟨hI_sub h, (hcond_false r (hI_sub h)).mpr h⟩⟩
      have hprod_not :
          (∏ r ∈ m.primeFactors.filter (fun r ↦ ¬ ((2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
              (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P))),
            if (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
                (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P) then
              r ^ m.factorization r + r ^ (m.factorization r - 1)
            else 1) = 1 :=
        Finset.prod_eq_one fun _ hr ↦ ite_eq_right (Finset.mem_filter.mp hr).2
      have hprod_yes :
          (∏ r ∈ I,
            if (2 < r ∧ ∀ P : Sylow r H, IsCyclic P) ∨
                (r = 2 ∧ ∀ P : Sylow 2 H, IsCyclic P) then
              r ^ m.factorization r + r ^ (m.factorization r - 1)
            else 1) =
          ∏ r ∈ I, (r ^ m.factorization r + r ^ (m.factorization r - 1)) :=
        Finset.prod_congr rfl fun r hr ↦ ite_eq_left ((hcond_false r (hI_sub hr)).mpr hr)
      rw [hfilt_eq, hprod_yes, hprod_not, mul_one]
    rw [hprod_I]
    by_cases hI_pos : 0 < I.card
    · have hright : (2 < m ∧ Odd m) ∨ ¬ isSylowTwoCyclic H := by
        by_cases hm_odd : Odd m
        · left
          refine ⟨?_, hm_odd⟩
          by_contra hm_le2
          have hm2 : m = 2 := by omega
          subst hm2
          exact Nat.not_even_iff_odd.mpr hm_odd even_two
        · right
          intro hcyc2
          exact heven ⟨Nat.not_odd_iff_even.mp hm_odd, hcyc2⟩
      have hcond2 : 0 < I.card ∧ ((2 < m ∧ Odd m) ∨ ¬ isSylowTwoCyclic H) := ⟨hI_pos, hright⟩
      rw [ite_eq_left hcond2]
    · have hI_empty : I = ∅ := Finset.card_eq_zero.mp (by omega)
      have hnot2 : ¬ (0 < I.card ∧ ((2 < m ∧ Odd m) ∨ ¬ isSylowTwoCyclic H)) :=
        fun ⟨hc, _⟩ ↦ hI_pos hc
      rw [ite_eq_right hnot2, hI_empty, Finset.prod_empty]

private lemma natCard_fixedBy_weyl_diagSubgroup_eq_deltaFormula {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hm_gt : 1 < m) (hcube : Nat.Cubefree m) :
    Nat.card (MulAction.fixedBy (DiagSubgroup F m H)
      (⟨TauCeti.GL2WeylElement F, gl2WeylElement_mem_monomialSubgroup F⟩ :
        monomialSubgroup F)) =
      deltaFormula m H := by
  classical
  obtain ⟨e⟩ := fixedBy_weyl_diagSubgroup_equiv_pi hHD hm hm_gt hcube
  rw [Nat.card_congr e, Nat.card_pi,
    Finset.prod_coe_sort (s := m.primeFactors) (f := fun r ↦
      Nat.card { S : DiagSylowFactor F m H r //
        MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 })]
  let I := oddCyclicPrimes m H
  have hI_sub : I ⊆ m.primeFactors := fun r hr ↦ (mem_oddCyclicPrimes.mp hr).1
  have hprod_eq :
      (∏ r ∈ m.primeFactors,
        Nat.card { S : DiagSylowFactor F m H r //
          MulAut.conj (TauCeti.GL2WeylElement F) • S.1 = S.1 }) =
      ∏ r ∈ m.primeFactors,
        if r ∈ I then 2
        else if r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2
        else 1 := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    obtain ⟨hc_gt2, hc_22, hc_21, hnc⟩ := weyl_fixed_diagSylowFactor_card hHD hm hcube hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    by_cases hr_I : r ∈ I
    · have hrI' := mem_oddCyclicPrimes.mp hr_I
      rw [hc_gt2 hrI'.2.2 hrI'.2.1, ite_eq_left hr_I]
    · rw [ite_eq_right hr_I]
      by_cases hr2 : r = 2
      · by_cases hc : m.factorization 2 = 2 ∧ isSylowTwoCyclic H
        · have hc2 : ∀ P : Sylow r H, IsCyclic P := by
            subst hr2; exact isSylowTwoCyclic_iff.mp hc.2
          rw [hc_22 hc2 hr2 hc.1, ite_eq_left ⟨hr2, hc⟩]
        · have hnot : ¬ (r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H) :=
            fun ⟨_, h1, h2⟩ ↦ hc ⟨h1, h2⟩
          rw [ite_eq_right hnot]
          by_cases hcyc : ∀ P : Sylow r H, IsCyclic P
          · have hcyc2 : ∀ P : Sylow 2 H, IsCyclic P := by subst hr2; exact hcyc
            have hne2 : m.factorization 2 ≠ 2 := fun h1 ↦
              hc ⟨h1, isSylowTwoCyclic_iff.mpr hcyc2⟩
            exact hc_21 hcyc hr2 hne2
          · exact hnc hcyc
      · have hr_gt2 : 2 < r := by have := hrp.two_le; omega
        have hncyc : ¬ (∀ P : Sylow r H, IsCyclic P) := fun h ↦
          hr_I (mem_oddCyclicPrimes.mpr ⟨hr, hr_gt2, h⟩)
        have hnot2 : ¬ (r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H) := fun ⟨h, _⟩ ↦ hr2 h
        rw [hnc hncyc, ite_eq_right hnot2]
  rw [hprod_eq, deltaFormula_def]
  have hprod_split :=
    (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ∈ I)
      (fun r ↦ if r ∈ I then 2
        else if r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2
        else 1)).symm
  rw [hprod_split]
  have hfilt_I : m.primeFactors.filter (· ∈ I) = I := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hI_sub h, h⟩⟩
  have hfirst :
      (∏ r ∈ I,
        if r ∈ I then 2
        else if r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2
        else 1) = 2 ^ I.card := by
    calc (∏ r ∈ I,
          if r ∈ I then 2
          else if r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2
          else 1) = ∏ _r ∈ I, 2 := Finset.prod_congr rfl fun r hr ↦ ite_eq_left hr
      _ = 2 ^ I.card := Finset.prod_const 2
  rw [hfilt_I, hfirst]
  by_cases hcond : m.factorization 2 = 2 ∧ isSylowTwoCyclic H
  · rw [ite_eq_left hcond]
    have h2_mem : 2 ∈ m.primeFactors.filter (· ∉ I) := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨Nat.prime_two, ?_, by omega⟩, fun hI ↦ ?_⟩
      · exact Nat.dvd_of_factorization_pos (by rw [hcond.1]; decide)
      · exact absurd (mem_oddCyclicPrimes.mp hI).2.1 (by omega)
    have hrest :
        (∏ r ∈ m.primeFactors.filter (· ∉ I),
          if r ∈ I then 2
          else if r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2
          else 1) = 2 := by
      rw [← Finset.mul_prod_erase _ _ h2_mem]
      have h2_val : (if (2 : ℕ) ∈ I then 2
          else if (2 : ℕ) = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2 else 1) = 2 := by
        have hnot2 : (2 : ℕ) ∉ I := (Finset.mem_filter.mp h2_mem).2
        have hfull : (2 : ℕ) = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H := ⟨rfl, hcond⟩
        rw [ite_eq_right hnot2, ite_eq_left hfull]
      have hothers :
          (∏ r ∈ (m.primeFactors.filter (· ∉ I)).erase 2,
            if r ∈ I then 2
            else if r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2
            else 1) = 1 := by
        refine Finset.prod_eq_one fun r hr ↦ ?_
        have hne2 : r ≠ 2 := Finset.ne_of_mem_erase hr
        have hnotI : r ∉ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
        have hnot2 : ¬ (r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H) := fun ⟨h, _⟩ ↦ hne2 h
        rw [ite_eq_right hnotI, ite_eq_right hnot2]
      rw [h2_val, hothers, mul_one]
    rw [hrest, ← pow_succ]
  · rw [ite_eq_right hcond]
    have hrest :
        (∏ r ∈ m.primeFactors.filter (· ∉ I),
          if r ∈ I then 2
          else if r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H then 2
          else 1) = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hnotI : r ∉ I := (Finset.mem_filter.mp hr).2
      have hnot2 : ¬ (r = 2 ∧ m.factorization 2 = 2 ∧ isSylowTwoCyclic H) := fun ⟨_, hc⟩ ↦ hcond hc
      rw [ite_eq_right hnotI, ite_eq_right hnot2]
    rw [hrest, mul_one]

end SylowFactorization

/-! ### Main Theorem (`cnjugcy_clss_of_rducble_sbgrps`) -/

section MainTheorem

/-- **Theorem (`cnjugcy_clss_of_rducble_sbgrps`, `main.tex:230-254`)**:
Let $H \le D(2, q)$ be a subgroup of cube-free order $m > 1$ with $p \nmid m$. Then the number
$N_{\mathrm{red}}(m, H)$ of $\mathrm{GL}(2, q)$-conjugacy classes of reducible subgroups of
order $m$ isomorphic to $H$ satisfies $2 \cdot N_{\mathrm{red}}(m, H) = \rho(m, H) + \delta(m, H)$
and hence $N_{\mathrm{red}}(m, H) = (\rho(m, H) + \delta(m, H)) / 2$. -/
theorem cnjugcy_clss_of_rducble_sbgrps {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    {m : ℕ} (hm : Nat.card H = m) (hm_gt : 1 < m) (hcube : Nat.Cubefree m)
    (hcop : (ringChar F).Coprime m) :
    2 * numRedClasses F m H = rhoFormula m H + deltaFormula m H ∧
      numRedClasses F m H = (rhoFormula m H + deltaFormula m H) / 2 := by
  have h2 := two_mul_numRedClasses_eq_card_add_fixedBy (F := F) (H := H) hcop
  rw [natCard_diagSubgroup_eq_rhoFormula hHD hm hm_gt hcube,
    natCard_fixedBy_weyl_diagSubgroup_eq_deltaFormula hHD hm hm_gt hcube] at h2
  exact ⟨h2, by omega⟩

end MainTheorem

end Papers.arxiv_2409_08571
