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

public import Papers.arxiv_2409_08571.Structure

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.SpecificGroups.CyclicSubgroupLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Solvable
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Imprimitive Cube-Free $p'$-Subgroups of $\mathrm{GL}(2, q)$

This module formalizes Section 3 of Kumar–Venkataraman (`arXiv:2409.08571`), classifying the
conjugacy classes of imprimitive cube-free $p'$-subgroups of $\mathrm{GL}(2, q)$:

- `elmnts_of_ordr_4_in_M`: elements of order $2$ or $4$ in the monomial coset $D(2, F) a$ form a
  single $D(2, F)$-conjugacy class.
- `sbgrps_of_M`: two imprimitive cube-free subgroups $H_1 = L_1 \rtimes P_1$ and
  $H_2 = L_2 \rtimes P_2$ of $M(2, q)$ are isomorphic iff $L_1 = L_2$ and $P_1 \cong P_2$, proved
  using Hall $2'$-subgroups and Sylow $2$-subgroup structure (`isSylowTwoCyclic`) to handle all
  abelian and $2$-part cases cleanly.
- `not_sbgrps_of_M_without_cubefree`: concrete $q = 5$, $m = 8$ counterexample showing that the
  standing cube-free hypothesis of Section 3 is essential in `sbgrps_of_M`.
- `conjgcy_clases_of_imprmtve_sbgrps`: for any cube-free imprimitive $p'$-subgroup $H \le M(2, q)$
  of order $m$, $N_{\mathrm{imp}}(m, H) = 1$.

## Main declarations

- `isSolvable_of_le_monomialSubgroup`: every subgroup of $M(2, F)$ is solvable.
- `elmnts_of_ordr_4_in_M`: $D(2, F)$-conjugacy of order-$2$ and order-$4$ elements in $D(2, F) a$.
- `sbgrps_of_M`: isomorphism classification of cube-free imprimitive subgroups of $M(2, q)$.
- `not_sbgrps_of_M_without_cubefree`: non-cube-free sharpness counterexample over $\mathbb{F}_5$.
- `conjgcy_clases_of_imprmtve_sbgrps`: $N_{\mathrm{imp}}(m, H) = 1$.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`):
  - Section 1, lines 256--258:
    `conjgcy_clases_of_imprmtve_sbgrps`.
  - Section 3, lines 326--328: `elmnts_of_ordr_4_in_M`.
  - Section 3, lines 337--339: `sbgrps_of_M` and
    `not_sbgrps_of_M_without_cubefree`.
  - Section 3, lines 358--366 (proof of `\label{Conjgcy_clases_of_imprmtve_sbgrps}`):
    `conjgcy_clases_of_imprmtve_sbgrps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Solvability of monomial subgroups and elements of order $2$ and $4$ in $D(2, F) a$ -/

section MonomialCosetOrders

/-- Every subgroup of the monomial group $M(2, F)$ over a field $F$ is solvable. -/
theorem isSolvable_of_le_monomialSubgroup {F : Type*} [Field F]
    {H : Subgroup (GL (Fin 2) F)} (hHM : H ≤ monomialSubgroup F) :
    Group.IsSolvable H := by
  let D : Subgroup (monomialSubgroup F) :=
    (TauCeti.diagonalTorus F 2).subgroupOf (monomialSubgroup F)
  have _ : D.Normal := diagonalTorus_normal_in_monomialSubgroup F
  let eD : D ≃* (Fin 2 → Fˣ) :=
    (Subgroup.subgroupOfEquivOfLe (diagonalTorus_le_monomialSubgroup F)).trans
      (TauCeti.diagonalTorusEquiv F 2).symm
  have hD_solv : Group.IsSolvable D := eD.isSolvable_congr.mpr inferInstance
  have hcardQ : Nat.card (monomialSubgroup F ⧸ D) = 2 := by
    rw [← Subgroup.index_eq_card]
    exact relIndex_diagonalTorus_monomialSubgroup
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclic (monomialSubgroup F ⧸ D) := isCyclic_of_prime_card hcardQ
  let _ : CommGroup (monomialSubgroup F ⧸ D) := IsCyclic.commGroup
  have _ : Group.IsSolvable (monomialSubgroup F) :=
    (Group.isSolvable_iff_subgroup_quotient D).mpr ⟨hD_solv, inferInstance⟩
  exact (Subgroup.subgroupOfEquivOfLe hHM).isSolvable_congr.mp inferInstance

private lemma dia_mul_weyl_sq {R : Type*} [CommSemiring R] (d₁ d₂ : Rˣ) :
    (dia d₁ d₂ * TauCeti.GL2WeylElement R) ^ 2 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (d₁ * d₂) := by
  rw [sq]
  have heq : dia d₁ d₂ * TauCeti.GL2WeylElement R * (dia d₁ d₂ * TauCeti.GL2WeylElement R) =
      dia d₁ d₂ * (TauCeti.GL2WeylElement R * dia d₁ d₂ * TauCeti.GL2WeylElement R) := by
    group
  rw [heq, weyl_mul_dia_mul_weyl, dia_mul_dia, mul_comm d₂ d₁, ← dia_self]

private lemma conj_dia_mul_weyl {R : Type*} [CommSemiring R] (u d₁ d₂ : Rˣ) :
    dia u 1 * (dia d₁ d₂ * TauCeti.GL2WeylElement R) * (dia u 1)⁻¹ =
      dia (u * d₁) (u⁻¹ * d₂) * TauCeti.GL2WeylElement R := by
  rw [dia_inv, inv_one]
  calc dia u 1 * (dia d₁ d₂ * TauCeti.GL2WeylElement R) * dia u⁻¹ 1
      = dia u 1 * dia d₁ d₂ * (TauCeti.GL2WeylElement R * dia u⁻¹ 1 *
          TauCeti.GL2WeylElement R) * TauCeti.GL2WeylElement R := by
        rw [← mul_one (dia u 1 * (dia d₁ d₂ * TauCeti.GL2WeylElement R) * dia u⁻¹ 1),
          ← TauCeti.gl2WeylElement_mul_self R]; group
    _ = dia (u * d₁) (u⁻¹ * d₂) * TauCeti.GL2WeylElement R := by
        rw [weyl_mul_dia_mul_weyl]; simp [mul_comm d₂ u⁻¹]

private lemma dia_mul_weyl_conj_dia {R : Type*} [CommSemiring R] (u₁ u₂ x₁ x₂ : Rˣ) :
    (dia u₁ u₂ * TauCeti.GL2WeylElement R) * dia x₁ x₂ *
      (dia u₁ u₂ * TauCeti.GL2WeylElement R)⁻¹ = dia x₂ x₁ := by
  have heq : (dia u₁ u₂ * TauCeti.GL2WeylElement R) * dia x₁ x₂ *
      (dia u₁ u₂ * TauCeti.GL2WeylElement R)⁻¹ =
      dia u₁ u₂ * (TauCeti.GL2WeylElement R * dia x₁ x₂ * (TauCeti.GL2WeylElement R)⁻¹) *
        (dia u₁ u₂)⁻¹ := by
    rw [_root_.mul_inv_rev]; group
  rw [heq, weyl_mul_dia_mul_weyl_inv, dia_inv, dia_mul_dia, dia_mul_dia]
  congr 1 <;> simp

private lemma unit_eq_neg_one_of_sq_eq_one_of_ne_one {F : Type*} [Field F] {u : Fˣ}
    (hsq : u ^ 2 = 1) (hne : u ≠ 1) : u = -1 := by
  have hsqF : (u : F) ^ 2 = 1 := by simpa using congrArg Units.val hsq
  have hneF : (u : F) ≠ 1 := fun h ↦ hne (Units.ext h)
  have hmul : ((u : F) - 1) * ((u : F) + 1) = 0 := by linear_combination hsqF
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hneF
  · exact Units.ext (eq_neg_of_add_eq_zero_left h2)

/-- **Lemma (`elmnts_of_ordr_4_in_M`)**: Any two elements of order $2$ or $4$ in the coset
$D(2, F) a$ are conjugate by an element of $D(2, F)$. -/
theorem elmnts_of_ordr_4_in_M {F : Type*} [Field F] {g h : GL (Fin 2) F}
    (hg : inMonomialCoset g) (hh : inMonomialCoset h) {t : ℕ} (ht : t = 2 ∨ t = 4)
    (hog : orderOf g = t) (hoh : orderOf h = t) :
    ∃ d ∈ TauCeti.diagonalTorus F 2, d * g * d⁻¹ = h := by
  obtain ⟨g₁, g₂, rfl⟩ := inMonomialCoset_iff_exists_dia.mp hg
  obtain ⟨h₁, h₂, rfl⟩ := inMonomialCoset_iff_exists_dia.mp hh
  rcases ht with rfl | rfl
  · have hg_sq : (dia g₁ g₂ * TauCeti.GL2WeylElement F) ^ 2 = 1 := by
      simpa [hog] using pow_orderOf_eq_one (dia g₁ g₂ * TauCeti.GL2WeylElement F)
    have hh_sq : (dia h₁ h₂ * TauCeti.GL2WeylElement F) ^ 2 = 1 := by
      simpa [hoh] using pow_orderOf_eq_one (dia h₁ h₂ * TauCeti.GL2WeylElement F)
    rw [dia_mul_weyl_sq, ← dia_self, ← dia_one_one] at hg_sq hh_sq
    have hg2 : g₂ = g₁⁻¹ := eq_inv_of_mul_eq_one_right (dia_inj hg_sq).1
    have hh2 : h₂ = h₁⁻¹ := eq_inv_of_mul_eq_one_right (dia_inj hh_sq).1
    refine ⟨dia (h₁ * g₁⁻¹) 1, dia_mem_diagonalTorus _ _, ?_⟩
    rw [conj_dia_mul_weyl, hg2, hh2]
    congr 1
    simp [mul_comm, mul_left_comm, _root_.mul_inv_rev]
  · have hprod_neg {d₁ d₂ : Fˣ} (ho : orderOf (dia d₁ d₂ * TauCeti.GL2WeylElement F) = 4) :
        d₂ = (-1 : Fˣ) * d₁⁻¹ := by
      have h4 : (dia d₁ d₂ * TauCeti.GL2WeylElement F) ^ 4 = 1 := by
        simpa [ho] using pow_orderOf_eq_one (dia d₁ d₂ * TauCeti.GL2WeylElement F)
      have hsq : ((dia d₁ d₂ * TauCeti.GL2WeylElement F) ^ 2) ^ 2 = 1 := by rwa [← pow_mul]
      rw [dia_mul_weyl_sq, ← map_pow, ← dia_self, ← dia_one_one] at hsq
      have hne1 : d₁ * d₂ ≠ 1 := fun heq ↦ by
        have h2 : (dia d₁ d₂ * TauCeti.GL2WeylElement F) ^ 2 = 1 := by
          rw [dia_mul_weyl_sq, heq, ← dia_self, dia_one_one]
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h2; rw [ho] at hdvd; omega
      have hprod := unit_eq_neg_one_of_sq_eq_one_of_ne_one (dia_inj hsq).1 hne1
      calc d₂ = d₁⁻¹ * (d₁ * d₂) := by group
        _ = (-1 : Fˣ) * d₁⁻¹ := by rw [hprod, mul_comm]
    refine ⟨dia (h₁ * g₁⁻¹) 1, dia_mem_diagonalTorus _ _, ?_⟩
    rw [conj_dia_mul_weyl, hprod_neg hog, hprod_neg hoh]
    congr 1
    simp [mul_left_comm, mul_comm, _root_.mul_inv_rev]

end MonomialCosetOrders

/-! ### Shared structural helpers for imprimitive subgroups of $M(2, q)$ -/

section ClassificationHelpers

private lemma isMulCommutative_of_le_diagonalTorus {F : Type*} [Field F]
    {K : Subgroup (GL (Fin 2) F)} (hKD : K ≤ TauCeti.diagonalTorus F 2) :
    IsMulCommutative K :=
  ⟨⟨fun a b ↦ by
    let eD := (TauCeti.diagonalTorusEquiv F 2).symm
    have h : eD ⟨a.1, hKD a.2⟩ * eD ⟨b.1, hKD b.2⟩ =
        eD ⟨b.1, hKD b.2⟩ * eD ⟨a.1, hKD a.2⟩ := mul_comm _ _
    rw [← map_mul, ← map_mul] at h
    exact Subtype.ext
      (congrArg (Subtype.val : ↥(TauCeti.diagonalTorus F 2) → GL (Fin 2) F)
        (eD.injective h))⟩⟩

private lemma isNilpotent_of_le_diagonalTorus {F : Type*} [Field F]
    {K : Subgroup (GL (Fin 2) F)} (hKD : K ≤ TauCeti.diagonalTorus F 2) :
    Group.IsNilpotent K := by
  have _ : IsMulCommutative K := isMulCommutative_of_le_diagonalTorus hKD
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := mul_comm' (M := K) }
  infer_instance

private lemma zpowers_eq_of_isCyclic_generator {G : Type*} [Group G]
    {K : Subgroup G} [Finite K] {g : K} (hg : orderOf g = Nat.card K) :
    K = Subgroup.zpowers (g : G) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ K.zpow_mem g.2 m⟩
  have htop : Subgroup.zpowers g = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : K))
  exact ⟨m, congrArg Subtype.val hm⟩

private lemma nonempty_mulEquiv_of_isCyclic_of_natCard_eq {A B : Type*} [Group A] [Group B]
    [IsCyclic A] [IsCyclic B] (hcard : Nat.card A = Nat.card B) :
    Nonempty (A ≃* B) := by
  let eA := zmodCyclicMulEquiv (inferInstance : IsCyclic A)
  let eB := zmodCyclicMulEquiv (inferInstance : IsCyclic B)
  rw [← hcard] at eB
  exact ⟨eA.symm.trans eB⟩

private lemma conj_diagonalTorus_eq_self {F : Type*} [Field F] {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) {L : Subgroup (GL (Fin 2) F)}
    (hLD : L ≤ TauCeti.diagonalTorus F 2) :
    MulAut.conj d • L = L := by
  have _ := isMulCommutative_of_le_diagonalTorus (F := F) (le_refl (TauCeti.diagonalTorus F 2))
  have hfix {y : GL (Fin 2) F} (hy : y ∈ TauCeti.diagonalTorus F 2) : d * y * d⁻¹ = y := by
    have hc := congrArg Subtype.val (mul_comm' (⟨d, hd⟩ : TauCeti.diagonalTorus F 2) ⟨y, hy⟩)
    change d * y = y * d at hc; rw [hc, mul_inv_cancel_right]
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h2 : d * (d⁻¹ * x * d) * d⁻¹ = x := by group
    rw [hfix (hLD hx)] at h2
    rwa [← h2]
  · have h1 : d⁻¹ * x * d = x := by
      calc d⁻¹ * x * d = d⁻¹ * (d * x * d⁻¹) * d := by rw [hfix (hLD hx)]
        _ = x := by group
    rwa [h1]

private lemma exists_conj_diagonalTorus_eq_of_decomp_eq {F : Type*} [Field F]
    {H₁ H₂ L₁ L₂ P₁ P₂ : Subgroup (GL (Fin 2) F)} {β₁ : ℕ}
    (hH₁M : H₁ ≤ monomialSubgroup F) (hH₂M : H₂ ≤ monomialSubgroup F)
    (himp₁ : IsImprimitiveGL2Subgroup H₁) (himp₂ : IsImprimitiveGL2Subgroup H₂)
    (hL₁D : L₁ ≤ TauCeti.diagonalTorus F 2) (hL₂D : L₂ ≤ TauCeti.diagonalTorus F 2)
    (hP₁H : P₁ ≤ H₁) (hP₂H : P₂ ≤ H₂)
    (hsup₁ : L₁ ⊔ P₁ = H₁) (hsup₂ : L₂ ⊔ P₂ = H₂)
    (hP₁cyc : IsCyclic P₁) (hP₂cyc : IsCyclic P₂)
    (hβ₁ : β₁ = 1 ∨ β₁ = 2) (hP₁card : Nat.card P₁ = 2 ^ β₁)
    (hL : L₁ = L₂) (hP : Nonempty (P₁ ≃* P₂)) :
    ∃ d ∈ TauCeti.diagonalTorus F 2, MulAut.conj d • H₁ = H₂ := by
  have _ : Finite P₁ := Nat.finite_of_card_ne_zero (hP₁card ▸ (pow_pos (by decide) β₁).ne')
  obtain ⟨eP⟩ := hP
  have _ : Finite P₂ := Finite.of_equiv P₁ eP.toEquiv
  have hnotD {H L P : Subgroup (GL (Fin 2) F)} (himp : IsImprimitiveGL2Subgroup H)
      (hLD : L ≤ TauCeti.diagonalTorus F 2) (hsup : L ⊔ P = H) :
      ¬ P ≤ TauCeti.diagonalTorus F 2 := fun hPD ↦
    (isImprimitiveGL2Subgroup_iff.mp himp).1
      (isReducibleGL2Subgroup_of_le_diagonalTorus (hsup ▸ sup_le hLD hPD))
  obtain ⟨g₁, hg₁⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P₁)
  obtain ⟨g₂, hg₂⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P₂)
  have hz₁ := zpowers_eq_of_isCyclic_generator hg₁
  have hz₂ := zpowers_eq_of_isCyclic_generator hg₂
  have hg₁_coset : inMonomialCoset (g₁ : GL (Fin 2) F) :=
    inMonomialCoset_iff.mpr ((mem_monomialSubgroup_iff.mp (hH₁M (hP₁H g₁.2))).resolve_left
      fun hm ↦ hnotD himp₁ hL₁D hsup₁ (hz₁ ▸ Subgroup.zpowers_le.mpr hm))
  have hg₂_coset : inMonomialCoset (g₂ : GL (Fin 2) F) :=
    inMonomialCoset_iff.mpr ((mem_monomialSubgroup_iff.mp (hH₂M (hP₂H g₂.2))).resolve_left
      fun hm ↦ hnotD himp₂ hL₂D hsup₂ (hz₂ ▸ Subgroup.zpowers_le.mpr hm))
  have hcardP : Nat.card P₁ = Nat.card P₂ := Nat.card_congr eP.toEquiv
  have hog₁ : orderOf (g₁ : GL (Fin 2) F) = Nat.card P₁ := by simpa [Subgroup.orderOf_mk] using hg₁
  have hog₂ : orderOf (g₂ : GL (Fin 2) F) = Nat.card P₁ := by
    rw [hcardP]; simpa [Subgroup.orderOf_mk] using hg₂
  have ht : Nat.card P₁ = 2 ∨ Nat.card P₁ = 4 := by
    rcases hβ₁ with rfl | rfl <;> simp [hP₁card]
  obtain ⟨d, hdD, hd_conj⟩ := elmnts_of_ordr_4_in_M hg₁_coset hg₂_coset ht hog₁ hog₂
  refine ⟨d, hdD, ?_⟩
  have hconj_P : MulAut.conj d • P₁ = P₂ := by
    rw [hz₁, hz₂]
    change (Subgroup.zpowers (g₁ : GL (Fin 2) F)).map (MulAut.conj d).toMonoidHom = _
    rw [MonoidHom.map_zpowers]
    exact congrArg Subgroup.zpowers hd_conj
  rw [← hsup₁, ← hsup₂, Subgroup.smul_sup, conj_diagonalTorus_eq_self hdD hL₁D, hL, hconj_P]

private lemma card_mul_of_normal_disjoint_sup {G : Type*} [Group G]
    {H L P : Subgroup G} (hPH : P ≤ H) (hnorm : (L.subgroupOf H).Normal)
    (hdisj : Disjoint L P) (hsup : L ⊔ P = H) :
    Nat.card H = Nat.card L * Nat.card P := by
  have hLH : L ≤ H := hsup ▸ le_sup_left
  have _ : (L.subgroupOf H).Normal := hnorm
  have hdisj' : Disjoint (L.subgroupOf H) (P.subgroupOf H) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨hxL, hxP⟩
    have hxbot : x ∈ L ⊓ P := ⟨Subgroup.mem_subgroupOf.mp hxL, Subgroup.mem_subgroupOf.mp hxP⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hxbot
    exact Subtype.ext hxbot
  have htop : (L.subgroupOf H) ⊔ (P.subgroupOf H) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype,
      Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
      inf_eq_left.mpr hLH, inf_eq_left.mpr hPH, hsup]
  have hmul : ((L.subgroupOf H : Set H) * (P.subgroupOf H : Set H)) = Set.univ := by
    rw [← Subgroup.normal_mul (L.subgroupOf H) (P.subgroupOf H), htop, Subgroup.coe_top]
  have hcomp := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj' hmul
  rw [← hcomp.card_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLH).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv]

private lemma weyl_conj_smul_eq_iff {F : Type*} [Field F] {A : Subgroup (GL (Fin 2) F)} :
    MulAut.conj (TauCeti.GL2WeylElement F) • A = A ↔
      ∀ x ∈ A, TauCeti.GL2WeylElement F * x * (TauCeti.GL2WeylElement F)⁻¹ ∈ A := by
  refine ⟨fun hw x hx ↦ ?_, fun hstep ↦ ?_⟩
  · have hmem : MulAut.conj (TauCeti.GL2WeylElement F) x ∈
        MulAut.conj (TauCeti.GL2WeylElement F) • A :=
      Subgroup.smul_mem_pointwise_smul x _ A hx
    rwa [hw] at hmem
  · ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv, TauCeti.gl2WeylElement_inv]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa [TauCeti.gl2WeylElement_inv] using hstep x hx⟩
    have h1 := hstep _ hx
    rw [TauCeti.gl2WeylElement_inv] at h1
    have hs := TauCeti.gl2WeylElement_mul_self F
    have heq : TauCeti.GL2WeylElement F * (TauCeti.GL2WeylElement F * x *
        TauCeti.GL2WeylElement F) * TauCeti.GL2WeylElement F = x := by
      calc _ = (TauCeti.GL2WeylElement F * TauCeti.GL2WeylElement F) * x *
            (TauCeti.GL2WeylElement F * TauCeti.GL2WeylElement F) := by group
        _ = x := by rw [hs, one_mul, mul_one]
    rwa [heq] at h1

private lemma weyl_conj_eq_self_of_decomp {F : Type*} [Field F]
    {H L P : Subgroup (GL (Fin 2) F)} (hHM : H ≤ monomialSubgroup F)
    (himp : IsImprimitiveGL2Subgroup H) (hLD : L ≤ TauCeti.diagonalTorus F 2)
    (hLnorm : (L.subgroupOf H).Normal) (hPH : P ≤ H) (hsup : L ⊔ P = H) :
    MulAut.conj (TauCeti.GL2WeylElement F) • L = L := by
  have hnotPD : ¬ P ≤ TauCeti.diagonalTorus F 2 := fun hPD ↦
    (isImprimitiveGL2Subgroup_iff.mp himp).1
      (isReducibleGL2Subgroup_of_le_diagonalTorus (hsup ▸ sup_le hLD hPD))
  obtain ⟨g, hgP, hg_notD⟩ : ∃ g ∈ P, g ∉ TauCeti.diagonalTorus F 2 := by
    by_contra hall; push Not at hall; exact hnotPD hall
  obtain ⟨u₁, u₂, rfl⟩ := inMonomialCoset_iff_exists_dia.mp (inMonomialCoset_iff.mpr
    ((mem_monomialSubgroup_iff.mp (hHM (hPH hgP))).resolve_left hg_notD))
  refine weyl_conj_smul_eq_iff.mpr fun x hx ↦ ?_
  obtain ⟨x₁, x₂, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp (hLD hx)
  have hc := Subgroup.mem_subgroupOf.mp (hLnorm.conj_mem ⟨dia x₁ x₂, (hsup ▸ le_sup_left) hx⟩
    (Subgroup.mem_subgroupOf.mpr hx) ⟨dia u₁ u₂ * TauCeti.GL2WeylElement F, hPH hgP⟩)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hc
  rwa [dia_mul_weyl_conj_dia, ← weyl_mul_dia_mul_weyl_inv] at hc

private lemma subgroupOf_map_subtype {G : Type*} [Group G] (H : Subgroup G) (K : Subgroup H) :
    (K.map H.subtype).subgroupOf H = K := by
  ext ⟨x, hx⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hk ↦ ⟨⟨x, hx⟩, hk, rfl⟩⟩

private lemma normal_map_piCore_of_normal {G : Type*} [Group G]
    {H N : Subgroup G} (hNH : N ≤ H) (hnorm : (N.subgroupOf H).Normal) (π : Set ℕ) :
    (((Subgroup.piCore π N).map N.subtype).subgroupOf H).Normal := by
  have _ : (N.subgroupOf H).Normal := hnorm
  let e : N ≃* ↥(N.subgroupOf H) := (Subgroup.subgroupOfEquivOfLe hNH).symm
  let L_sub : Subgroup ↥(N.subgroupOf H) := Subgroup.piCore π ↥(N.subgroupOf H)
  have hpi : (Subgroup.piCore π N).map e.toMonoidHom = L_sub := e.map_piCore π
  have heq : L_sub.map (N.subgroupOf H).subtype =
      ((Subgroup.piCore π N).map N.subtype).subgroupOf H := by
    ext ⟨x, hx⟩; rw [Subgroup.mem_subgroupOf]; constructor
    · rintro ⟨⟨y, hy⟩, hyL, hyx⟩
      have hy' : (⟨y, hy⟩ : N.subgroupOf H) ∈ L_sub := hyL
      rw [← hpi] at hy'; obtain ⟨z, hz, hze⟩ := Subgroup.mem_map.mp hy'
      exact ⟨z, hz, (congrArg (fun t : ↥(N.subgroupOf H) ↦ (t : G)) hze).trans
        (congrArg Subtype.val hyx)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨⟨z.1, hNH z.2⟩, Subgroup.mem_subgroupOf.mpr z.2⟩,
        hpi ▸ Subgroup.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩
  exact heq ▸ (ConjAct.normal_of_characteristic_of_normal :
    (L_sub.map (N.subgroupOf H).subtype).Normal)

private lemma conj_weyl_map_piCore {F : Type*} [Field F]
    {A : Subgroup (GL (Fin 2) F)} (hwA : MulAut.conj (TauCeti.GL2WeylElement F) • A = A)
    (π : Set ℕ) :
    MulAut.conj (TauCeti.GL2WeylElement F) • ((Subgroup.piCore π A).map A.subtype) =
      (Subgroup.piCore π A).map A.subtype := by
  let eA : A ≃* A :=
    ((MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
      (MulAut.conj (TauCeti.GL2WeylElement F))).subgroupMap A).trans (MulEquiv.subgroupCongr hwA)
  have hpi := eA.map_piCore π
  refine weyl_conj_smul_eq_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  have hy' : eA y ∈ Subgroup.piCore π A := hpi ▸ Subgroup.mem_map_of_mem eA.toMonoidHom hy
  exact Subgroup.mem_map.mpr ⟨eA y, hy', rfl⟩

private noncomputable def mulEquiv_of_piCore_eq {G : Type*} [Group G]
    {H₁ H₂ K₁ K₂ : Subgroup G} (φ : H₁ ≃* H₂) (hK₁ : K₁ ≤ H₁) (hK₂ : K₂ ≤ H₂)
    (hmap : (K₁.subgroupOf H₁).map φ.toMonoidHom = K₂.subgroupOf H₂) :
    K₁ ≃* K₂ :=
  ((Subgroup.subgroupOfEquivOfLe hK₁).symm.trans
    (((K₁.subgroupOf H₁).equivMapOfInjective φ.toMonoidHom φ.injective).trans
      (MulEquiv.subgroupCongr hmap))).trans (Subgroup.subgroupOfEquivOfLe hK₂)

private lemma piCore_compl_two_eq_diagonal {F : Type*} [Field F] [Finite F]
    {H L P : Subgroup (GL (Fin 2) F)} {β : ℕ} (hLD : L ≤ TauCeti.diagonalTorus F 2)
    (hLnorm : (L.subgroupOf H).Normal) (hPH : P ≤ H) (hdisj : Disjoint L P)
    (hsup : L ⊔ P = H) (hPcard : Nat.card P = 2 ^ β) :
    (Subgroup.piCore ({2}ᶜ : Set ℕ) H).map H.subtype =
      (Subgroup.piCore ({2}ᶜ : Set ℕ) L).map L.subtype := by
  have hLH : L ≤ H := hsup ▸ le_sup_left
  let O_H := (Subgroup.piCore ({2}ᶜ : Set ℕ) H).map H.subtype
  let O_L := (Subgroup.piCore ({2}ᶜ : Set ℕ) L).map L.subtype
  have hOL_le_OH : O_L ≤ O_H := by
    have _ : (O_L.subgroupOf H).Normal := normal_map_piCore_of_normal hLH hLnorm _
    have hOL_pi : IsPiGroup ({2}ᶜ : Set ℕ) (O_L.subgroupOf H) :=
      ((Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) L).map L.subtype).of_equiv
        (Subgroup.subgroupOfEquivOfLe ((Subgroup.map_subtype_le _).trans hLH)).symm
    have hm := Subgroup.map_mono (f := H.subtype) (Subgroup.le_piCore_iff_of_normal.mpr hOL_pi)
    rw [Subgroup.subgroupOf_map_subtype,
      inf_eq_left.mpr ((Subgroup.map_subtype_le _).trans hLH)] at hm
    exact hm
  have hOH_le_L : O_H ≤ L := by
    rintro x hx
    obtain ⟨⟨y, hyH⟩, hy_pi, rfl⟩ := Subgroup.mem_map.mp hx
    let q : H →* (H ⧸ L.subgroupOf H) := QuotientGroup.mk' (L.subgroupOf H)
    have hcard_Q : Nat.card (H ⧸ L.subgroupOf H) = 2 ^ β := by
      have hmul := (L.subgroupOf H).card_mul_index
      have hcardH := card_mul_of_normal_disjoint_sup hPH hLnorm hdisj hsup
      rw [Subgroup.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLH).toEquiv]
        at hmul
      exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans hcardH)).trans hPcard
    have hdvd1 : orderOf (q ⟨y, hyH⟩) ∣ 2 ^ β := hcard_Q ▸ orderOf_dvd_natCard _
    have hdvd2 : orderOf (q ⟨y, hyH⟩) ∣ orderOf (⟨y, hyH⟩ : H) := orderOf_map_dvd q ⟨y, hyH⟩
    have h2not : ¬ 2 ∣ orderOf (⟨y, hyH⟩ : H) := fun h2 ↦
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) H).mem_of_prime_dvd_orderOf
        Nat.prime_two (g := ⟨⟨y, hyH⟩, hy_pi⟩) (by simpa [Subgroup.orderOf_mk] using h2) rfl
    have hcop : (orderOf (⟨y, hyH⟩ : H)).Coprime (2 ^ β) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2not).symm.pow_right β
    have hq1 : q ⟨y, hyH⟩ = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd2 hdvd1))
    exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq1)
  have hOH_le_OL : O_H ≤ O_L := by
    have _ : IsMulCommutative L := isMulCommutative_of_le_diagonalTorus hLD
    have hpi : IsPiGroup ({2}ᶜ : Set ℕ) (O_H.subgroupOf L) :=
      ((Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) H).map H.subtype).of_equiv
        (Subgroup.subgroupOfEquivOfLe hOH_le_L).symm
    have hm := Subgroup.map_mono (f := L.subtype) (Subgroup.le_piCore_iff_of_normal.mpr hpi)
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hOH_le_L] at hm
    exact hm
  exact le_antisymm hOH_le_OL hOL_le_OH

private lemma piCore_prime_eq_of_compl_two {G : Type*} [Group G] {H O : Subgroup G}
    [Finite H] {s : ℕ} (hs2 : 2 < s)
    (hO_eq : (Subgroup.piCore ({2}ᶜ : Set ℕ) H).map H.subtype = O)
    (hOH : O ≤ H) (hOnorm : (O.subgroupOf H).Normal) :
    (Subgroup.piCore {s} H).map H.subtype = (Subgroup.piCore {s} O).map O.subtype := by
  have _ : Finite O :=
    Finite.of_injective (Subgroup.inclusion hOH) (Subgroup.inclusion_injective hOH)
  let S_H := (Subgroup.piCore {s} H).map H.subtype
  let S_O := (Subgroup.piCore {s} O).map O.subtype
  have hSO_le : S_O ≤ S_H := by
    have _ : (S_O.subgroupOf H).Normal := normal_map_piCore_of_normal hOH hOnorm _
    have hpi : IsPiGroup {s} (S_O.subgroupOf H) :=
      ((Subgroup.isPiGroup_piCore {s} O).map O.subtype).of_equiv
        (Subgroup.subgroupOfEquivOfLe ((Subgroup.map_subtype_le _).trans hOH)).symm
    have hm := Subgroup.map_mono (f := H.subtype) (Subgroup.le_piCore_iff_of_normal.mpr hpi)
    rw [Subgroup.subgroupOf_map_subtype,
      inf_eq_left.mpr ((Subgroup.map_subtype_le _).trans hOH)] at hm
    exact hm
  have hSH_le_O : S_H ≤ O := by
    have hpi : IsPiGroup ({2}ᶜ : Set ℕ) (Subgroup.piCore {s} H) :=
      (Subgroup.isPiGroup_piCore {s} H).mono (Set.singleton_subset_iff.mpr hs2.ne')
    exact hO_eq ▸ Subgroup.map_mono (Subgroup.le_piCore_iff_of_normal.mpr hpi)
  have hSH_le : S_H ≤ S_O := by
    have hSH_normH : (S_H.subgroupOf H).Normal := by
      change (((Subgroup.piCore {s} H).map H.subtype).subgroupOf H).Normal
      rw [subgroupOf_map_subtype]
      exact Subgroup.instNormalPiCore _ _
    have _ : (S_H.subgroupOf O).Normal :=
      ⟨fun ⟨a, ha⟩ haS ⟨b, hb⟩ ↦ hSH_normH.conj_mem ⟨a, hOH ha⟩ haS ⟨b, hOH hb⟩⟩
    have hpi : IsPiGroup {s} (S_H.subgroupOf O) :=
      ((Subgroup.isPiGroup_piCore {s} H).map H.subtype).of_equiv
        (Subgroup.subgroupOfEquivOfLe hSH_le_O).symm
    have hm := Subgroup.map_mono (f := O.subtype) (Subgroup.le_piCore_iff_of_normal.mpr hpi)
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hSH_le_O] at hm
    exact hm
  exact le_antisymm hSH_le hSO_le

private lemma cyclic_odd_weyl_invariant_sub_eq {F : Type*} [Field F] [Finite F]
    {H L P S : Subgroup (GL (Fin 2) F)} {s k : ℕ} (hs : s.Prime) (hs2 : 2 < s) (hk : 1 ≤ k)
    [IsCyclic S] (hHM : H ≤ monomialSubgroup F) (himp : IsImprimitiveGL2Subgroup H)
    (hLD : L ≤ TauCeti.diagonalTorus F 2) (hPH : P ≤ H) (hsup : L ⊔ P = H)
    (hSH : S ≤ H) (hSD : S ≤ TauCeti.diagonalTorus F 2)
    (hwS : MulAut.conj (TauCeti.GL2WeylElement F) • S = S) (hScard : Nat.card S = s ^ k) :
    ∃ d : Fˣ, orderOf d = s ^ k ∧
      ((S.subgroupOf H ≤ Subgroup.center H ∧ S = Subgroup.zpowers (dia d d)) ∨
        (¬ S.subgroupOf H ≤ Subgroup.center H ∧ S = Subgroup.zpowers (dia d d⁻¹))) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
  let x : GL (Fin 2) F := g.1
  have hzS : S = Subgroup.zpowers x := zpowers_eq_of_isCyclic_generator hg
  obtain ⟨d₁, d₂, hd_eq⟩ := mem_diagonalTorus_iff_exists_dia.mp (hSD g.2)
  have hconj_in : TauCeti.GL2WeylElement F * x * (TauCeti.GL2WeylElement F)⁻¹ ∈ S :=
    (weyl_conj_smul_eq_iff.mp hwS) x g.2
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hzS ▸ hconj_in)
  have hox : orderOf x = s ^ k := by
    simpa [x, Subgroup.orderOf_mk] using hg.trans hScard
  have hox_pos : 0 < orderOf x := hox ▸ pow_pos hs.pos k
  let r : ℕ := (m % (orderOf x : ℤ)).toNat
  have hm_mod : x ^ m = x ^ r := by
    have hr0 : 0 ≤ m % (orderOf x : ℤ) := Int.emod_nonneg m (by omega)
    have hmod : x ^ m = x ^ (m % (orderOf x : ℤ)) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod m (orderOf x)]
      rw [_root_.zpow_add, _root_.zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        _root_.one_zpow, one_mul]
    rw [hmod]
    conv_lhs => rw [← Int.toNat_of_nonneg hr0]
    rw [zpow_natCast]
  have hd_eq' : x = dia d₁ d₂ := hd_eq
  rw [hm_mod, hd_eq', weyl_mul_dia_mul_weyl_inv, dia_pow] at hm
  obtain ⟨hr1, hr2⟩ := dia_inj hm
  have heq_ord : orderOf d₁ = orderOf d₂ := Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [← hr2, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]))
    (orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [← hr1, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]))
  have hord1 : orderOf d₁ = s ^ k := by
    have ho := orderOf_dia d₁ d₂
    rw [← hd_eq', hox, ← heq_ord, Nat.lcm_self] at ho
    exact ho.symm
  have hr_sq : d₁ ^ (r ^ 2) = d₁ := by rw [sq, pow_mul, hr1, hr2]
  have hr_pos : 1 ≤ r := by
    by_contra hr0; have hr_zero : r = 0 := by omega
    rw [hr_zero, pow_zero] at hr1
    rw [hord1, ← hr1, orderOf_one] at heq_ord
    have hsk1 : 1 < s ^ k := one_lt_pow₀ hs.one_lt (by omega)
    omega
  have hsk_dvd : s ^ k ∣ (r - 1) * (r + 1) := by
    have hr2_pos : 1 ≤ r ^ 2 := by nlinarith
    have h1 : d₁ ^ (r ^ 2 - 1) * d₁ = d₁ := by
      rw [← pow_succ, Nat.sub_add_cancel hr2_pos, hr_sq]
    have hpow_sub : d₁ ^ (r ^ 2 - 1) = 1 := mul_right_cancel (b := d₁) (by simpa using h1)
    have hdvd : s ^ k ∣ r ^ 2 - 1 := hord1 ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow_sub
    have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by zify [hr2_pos, hr_pos]; ring
    rwa [hfac] at hdvd
  have hnot_both : ¬ s ∣ r - 1 ∨ ¬ s ∣ r + 1 := by
    by_contra hboth; push Not at hboth
    have hdvd2 : s ∣ (r + 1) - (r - 1) := Nat.dvd_sub hboth.2 hboth.1
    rw [show (r + 1) - (r - 1) = 2 by omega] at hdvd2
    have := Nat.le_of_dvd (by decide) hdvd2; omega
  have hd_sk : d₁ ^ (s ^ k) = 1 := hord1 ▸ pow_orderOf_eq_one d₁
  refine ⟨d₁, hord1, ?_⟩
  rcases hnot_both with hnot1 | hnot2
  · have hcop : (s ^ k).Coprime (r - 1) := ((hs.coprime_iff_not_dvd).mpr hnot1).pow_left k
    obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left hsk_dvd
    have hd2_eq : d₂ = d₁⁻¹ := by
      have hpow : d₁ ^ (r + 1) = 1 := by rw [ht, pow_mul, hd_sk, one_pow]
      rw [pow_succ, hr1] at hpow
      exact eq_inv_of_mul_eq_one_left hpow
    have hS_eq : S = Subgroup.zpowers (dia d₁ d₁⁻¹) := by rw [hzS, hd_eq', hd2_eq]
    right; refine ⟨?_, hS_eq⟩
    intro hcent
    have hnotPD : ¬ P ≤ TauCeti.diagonalTorus F 2 := fun hPD ↦
      (isImprimitiveGL2Subgroup_iff.mp himp).1
        (isReducibleGL2Subgroup_of_le_diagonalTorus (hsup ▸ sup_le hLD hPD))
    obtain ⟨p₁, hp₁P, hp₁_notD⟩ : ∃ p₁ ∈ P, p₁ ∉ TauCeti.diagonalTorus F 2 := by
      by_contra hall; push Not at hall; exact hnotPD hall
    obtain ⟨u₁, u₂, rfl⟩ := inMonomialCoset_iff_exists_dia.mp (inMonomialCoset_iff.mpr
      ((mem_monomialSubgroup_iff.mp (hHM (hPH hp₁P))).resolve_left hp₁_notD))
    have hd_mem : dia d₁ d₁⁻¹ ∈ S := hS_eq ▸ Subgroup.mem_zpowers _
    have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp
      (hcent (x := ⟨dia d₁ d₁⁻¹, hSH hd_mem⟩) (Subgroup.mem_subgroupOf.mpr hd_mem))
      ⟨dia u₁ u₂ * TauCeti.GL2WeylElement F, hPH hp₁P⟩)
    change (dia u₁ u₂ * TauCeti.GL2WeylElement F) * dia d₁ d₁⁻¹ =
      dia d₁ d₁⁻¹ * (dia u₁ u₂ * TauCeti.GL2WeylElement F) at hcomm
    have hconj := dia_mul_weyl_conj_dia u₁ u₂ d₁ d₁⁻¹
    rw [hcomm, mul_inv_cancel_right] at hconj
    have hsq1 : d₁ ^ 2 = 1 := by
      rw [sq]; nth_rw 2 [(dia_inj hconj).1]; exact mul_inv_cancel d₁
    have hdvd2 : s ^ k ∣ 2 := hord1 ▸ orderOf_dvd_iff_pow_eq_one.mpr hsq1
    have := Nat.le_of_dvd (by decide) ((dvd_pow_self s (by omega)).trans hdvd2); omega
  · have hcop : (s ^ k).Coprime (r + 1) := ((hs.coprime_iff_not_dvd).mpr hnot2).pow_left k
    obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right hsk_dvd
    have hr_eq : r = 1 + s ^ k * t := by omega
    have hd2_eq : d₂ = d₁ := by
      rw [← hr1, hr_eq, pow_add, pow_one, pow_mul, hd_sk, one_pow, mul_one]
    have hS_eq : S = Subgroup.zpowers (dia d₁ d₁) := by rw [hzS, hd_eq', hd2_eq]
    left; refine ⟨?_, hS_eq⟩
    intro x hx; rw [Subgroup.mem_center_iff]; intro y
    apply Subtype.ext; simp only [Subgroup.coe_mul]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hS_eq ▸ Subgroup.mem_subgroupOf.mp hx)
    have hc : (x : GL (Fin 2) F) ∈ Subgroup.center (GL (Fin 2) F) :=
      hj ▸ (Subgroup.center (GL (Fin 2) F)).zpow_mem (dia_mem_center_iff.mpr rfl) j
    exact Subgroup.mem_center_iff.mp hc (y : GL (Fin 2) F)

private lemma noncyclic_prime_sq_sub_eq {F : Type*} [Field F] [Finite F]
    {S₁ S₂ : Subgroup (GL (Fin 2) F)} {s : ℕ} (hs : s.Prime)
    (hS₁D : S₁ ≤ TauCeti.diagonalTorus F 2) (hS₂D : S₂ ≤ TauCeti.diagonalTorus F 2)
    (hnc₁ : ¬ IsCyclic S₁) (hnc₂ : ¬ IsCyclic S₂)
    (hc₁ : Nat.card S₁ = s ^ 2) (hc₂ : Nat.card S₂ = s ^ 2) :
    S₁ = S₂ := by
  have hexp_s {S : Subgroup (GL (Fin 2) F)} (hnc : ¬ IsCyclic S) (hc : Nat.card S = s ^ 2)
      (x : S) : x ^ s = 1 := by
    obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow hs).mp (hc ▸ orderOf_dvd_natCard x)
    have hj_le1 : j ≤ 1 := by
      by_contra hj_gt; have hj2' : j = 2 := by omega
      apply hnc; refine ⟨⟨x, fun y ↦ ?_⟩⟩
      have htop : Subgroup.zpowers x = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hj, hj2', hc])
      exact Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top y)
    rw [← orderOf_dvd_iff_pow_eq_one, hj]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj_le1 with rfl | rfl <;> simp
  have _ := isMulCommutative_of_le_diagonalTorus (F := F) (le_refl (TauCeti.diagonalTorus F 2))
  let T : Subgroup (GL (Fin 2) F) :=
    { carrier := { g | g ∈ TauCeti.diagonalTorus F 2 ∧ g ^ s = 1 }
      one_mem' := ⟨(TauCeti.diagonalTorus F 2).one_mem, one_pow s⟩
      mul_mem' := fun {a b} ⟨haD, has⟩ ⟨hbD, hbs⟩ ↦ by
        refine ⟨(TauCeti.diagonalTorus F 2).mul_mem haD hbD, ?_⟩
        have hc : Commute a b := congrArg Subtype.val
          (mul_comm' (⟨a, haD⟩ : TauCeti.diagonalTorus F 2) ⟨b, hbD⟩)
        rw [hc.mul_pow, has, hbs, mul_one]
      inv_mem' := fun {a} ⟨haD, has⟩ ↦
        ⟨(TauCeti.diagonalTorus F 2).inv_mem haD, by rw [inv_pow, has, inv_one]⟩ }
  let U : Subgroup Fˣ :=
    { carrier := { u : Fˣ | u ^ s = 1 }
      one_mem' := one_pow s
      mul_mem' := fun {a b} (ha : a ^ s = 1) (hb : b ^ s = 1) ↦ by
        change (a * b) ^ s = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} (ha : a ^ s = 1) ↦ by
        change a⁻¹ ^ s = 1; rw [inv_pow, ha, inv_one] }
  let eD := (TauCeti.diagonalTorusEquiv F 2).symm
  let f : T → U × U := fun x ↦
    let t := eD ⟨x.1, x.2.1⟩
    have hpow : t ^ s = 1 := by
      have hxs : (⟨x.1, x.2.1⟩ : TauCeti.diagonalTorus F 2) ^ s = 1 := Subtype.ext x.2.2
      rw [← map_pow, hxs, map_one]
    (⟨t 0, congrFun hpow 0⟩, ⟨t 1, congrFun hpow 1⟩)
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have h0 : eD ⟨x.1, x.2.1⟩ 0 = eD ⟨y.1, y.2.1⟩ 0 := congrArg (fun p ↦ p.1.1) hxy
    have h1 : eD ⟨x.1, x.2.1⟩ 1 = eD ⟨y.1, y.2.1⟩ 1 := congrArg (fun p ↦ p.2.1) hxy
    have ht : eD ⟨x.1, x.2.1⟩ = eD ⟨y.1, y.2.1⟩ := funext fun i ↦ by
      fin_cases i
      · exact h0
      · exact h1
    exact Subtype.ext (congrArg (Subtype.val : ↥(TauCeti.diagonalTorus F 2) → GL (Fin 2) F)
      (eD.injective ht))
  have hU_le : Nat.card U ≤ s := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := U)
    rw [← hu, Subgroup.orderOf_mk]
    exact Nat.le_of_dvd hs.pos (orderOf_dvd_iff_pow_eq_one.mpr u.2)
  have hT_le : Nat.card T ≤ s ^ 2 := by
    calc Nat.card T ≤ Nat.card (U × U) := Nat.card_le_card_of_injective f hf_inj
      _ = Nat.card U * Nat.card U := Nat.card_prod U U
      _ ≤ s * s := Nat.mul_le_mul hU_le hU_le
      _ = s ^ 2 := (sq s).symm
  have h1 : S₁ = T := Subgroup.eq_of_le_of_card_ge
    (fun g hg ↦ ⟨hS₁D hg, congrArg Subtype.val (hexp_s hnc₁ hc₁ ⟨g, hg⟩)⟩) (hc₁ ▸ hT_le)
  have h2 : S₂ = T := Subgroup.eq_of_le_of_card_ge
    (fun g hg ↦ ⟨hS₂D hg, congrArg Subtype.val (hexp_s hnc₂ hc₂ ⟨g, hg⟩)⟩) (hc₂ ▸ hT_le)
  exact h1.trans h2.symm

private lemma piCore_prime_eq_of_decomp_mulEquiv {F : Type*} [Field F] [Finite F]
    {H₁ H₂ L₁ L₂ P₁ P₂ : Subgroup (GL (Fin 2) F)} {β₁ β₂ s : ℕ}
    (hs : s.Prime) (hs2 : 2 < s) (φ : H₁ ≃* H₂)
    (hH₁M : H₁ ≤ monomialSubgroup F) (hH₂M : H₂ ≤ monomialSubgroup F)
    (himp₁ : IsImprimitiveGL2Subgroup H₁) (himp₂ : IsImprimitiveGL2Subgroup H₂)
    (hcube₁ : Nat.Cubefree (Nat.card H₁))
    (hL₁D : L₁ ≤ TauCeti.diagonalTorus F 2) (hL₁norm : (L₁.subgroupOf H₁).Normal)
    (hP₁H : P₁ ≤ H₁) (hdisj₁ : Disjoint L₁ P₁) (hsup₁ : L₁ ⊔ P₁ = H₁)
    (hP₁card : Nat.card P₁ = 2 ^ β₁)
    (hL₂D : L₂ ≤ TauCeti.diagonalTorus F 2) (hL₂norm : (L₂.subgroupOf H₂).Normal)
    (hP₂H : P₂ ≤ H₂) (hdisj₂ : Disjoint L₂ P₂) (hsup₂ : L₂ ⊔ P₂ = H₂)
    (hP₂card : Nat.card P₂ = 2 ^ β₂)
    (hs_dvd : s ∣ Nat.card ((Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype)) :
    (Subgroup.piCore {s} ((Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype)).map
        ((Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype).subtype =
      (Subgroup.piCore {s} ((Subgroup.piCore ({2}ᶜ : Set ℕ) L₂).map L₂.subtype)).map
        ((Subgroup.piCore ({2}ᶜ : Set ℕ) L₂).map L₂.subtype).subtype := by
  have : Fact s.Prime := ⟨hs⟩
  let O₁ := (Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype
  let O₂ := (Subgroup.piCore ({2}ᶜ : Set ℕ) L₂).map L₂.subtype
  have hO₁_eq_H := piCore_compl_two_eq_diagonal hL₁D hL₁norm hP₁H hdisj₁ hsup₁ hP₁card
  have hO₂_eq_H := piCore_compl_two_eq_diagonal hL₂D hL₂norm hP₂H hdisj₂ hsup₂ hP₂card
  have hO₁_le_H₁ : O₁ ≤ H₁ := (Subgroup.map_subtype_le _).trans (hsup₁ ▸ le_sup_left)
  have hO₂_le_H₂ : O₂ ≤ H₂ := (Subgroup.map_subtype_le _).trans (hsup₂ ▸ le_sup_left)
  have hO₁_norm : (O₁.subgroupOf H₁).Normal := by
    have : O₁.subgroupOf H₁ = Subgroup.piCore ({2}ᶜ : Set ℕ) H₁ := by
      change ((Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype).subgroupOf H₁ = _
      rw [← hO₁_eq_H, subgroupOf_map_subtype]
    exact this ▸ Subgroup.instNormalPiCore _ _
  have hO₂_norm : (O₂.subgroupOf H₂).Normal := by
    have : O₂.subgroupOf H₂ = Subgroup.piCore ({2}ᶜ : Set ℕ) H₂ := by
      change ((Subgroup.piCore ({2}ᶜ : Set ℕ) L₂).map L₂.subtype).subgroupOf H₂ = _
      rw [← hO₂_eq_H, subgroupOf_map_subtype]
    exact this ▸ Subgroup.instNormalPiCore _ _
  let S₁ := (Subgroup.piCore {s} O₁).map O₁.subtype
  let S₂ := (Subgroup.piCore {s} O₂).map O₂.subtype
  have hS₁_eq := piCore_prime_eq_of_compl_two hs2 hO₁_eq_H hO₁_le_H₁ hO₁_norm
  have hS₂_eq := piCore_prime_eq_of_compl_two hs2 hO₂_eq_H hO₂_le_H₂ hO₂_norm
  have hpi_map : (Subgroup.piCore {s} H₁).map φ.toMonoidHom = Subgroup.piCore {s} H₂ :=
    φ.map_piCore {s}
  have hS_map : (S₁.subgroupOf H₁).map φ.toMonoidHom = S₂.subgroupOf H₂ := by
    change ((((Subgroup.piCore {s} O₁).map O₁.subtype).subgroupOf H₁).map φ.toMonoidHom) =
      (((Subgroup.piCore {s} O₂).map O₂.subtype).subgroupOf H₂)
    rw [← hS₁_eq, ← hS₂_eq, subgroupOf_map_subtype, subgroupOf_map_subtype, hpi_map]
  have hS₁_le_H₁ : S₁ ≤ H₁ := (Subgroup.map_subtype_le _).trans hO₁_le_H₁
  have hS₂_le_H₂ : S₂ ≤ H₂ := (Subgroup.map_subtype_le _).trans hO₂_le_H₂
  let eS : S₁ ≃* S₂ := mulEquiv_of_piCore_eq φ hS₁_le_H₁ hS₂_le_H₂ hS_map
  have hS_card_eq : Nat.card S₁ = Nat.card S₂ := Nat.card_congr eS.toEquiv
  have hS₁_pg : IsPGroup s S₁ :=
    isPiGroup_singleton_iff_isPGroup.mp ((Subgroup.isPiGroup_piCore {s} O₁).map O₁.subtype)
  have hS₁_le_D : S₁ ≤ TauCeti.diagonalTorus F 2 :=
    (Subgroup.map_subtype_le _).trans ((Subgroup.map_subtype_le _).trans hL₁D)
  have hS₂_le_D : S₂ ≤ TauCeti.diagonalTorus F 2 :=
    (Subgroup.map_subtype_le _).trans ((Subgroup.map_subtype_le _).trans hL₂D)
  have hO₁_nil : Group.IsNilpotent O₁ :=
    isNilpotent_of_le_diagonalTorus ((Subgroup.map_subtype_le _).trans hL₁D)
  have hS₁_gt_one : 1 < Nat.card S₁ := by
    have hhall := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent {s} O₁
    have hcard_S : Nat.card S₁ = Nat.card (Subgroup.piCore {s} O₁) :=
      (Nat.card_congr ((Subgroup.piCore {s} O₁).equivMapOfInjective
        O₁.subtype O₁.subtype_injective).toEquiv).symm
    have hfact_pos : 1 ≤ (Nat.card O₁).factorization s :=
      hs.factorization_pos_of_dvd Nat.card_pos.ne' hs_dvd
    have hcard_pow : Nat.card S₁ = s ^ (Nat.card O₁).factorization s := by
      rw [hcard_S, hhall.natCard_eq_prod]
      have hfilt : (Nat.card O₁).primeFactors.filter (· ∈ ({s} : Set ℕ)) = {s} := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Set.mem_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hs, h ▸ hs_dvd, Nat.card_pos.ne'⟩, h⟩⟩
      rw [hfilt, Finset.prod_singleton]
    rw [hcard_pow]; exact one_lt_pow₀ hs.one_lt (by omega)
  have hS₁_dvd : Nat.card S₁ ∣ Nat.card H₁ :=
    (Subgroup.card_dvd_of_le (Subgroup.map_subtype_le _)).trans (Subgroup.card_dvd_of_le hO₁_le_H₁)
  obtain ⟨k, hk_card⟩ := hS₁_pg.exists_card_eq
  have hk_range : k = 1 ∨ k = 2 := by
    have hpos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, pow_zero] at hk_card; omega
    have hle : k ≤ 2 := by
      by_contra h3; have hk3 : 3 ≤ k := by omega
      exact Nat.cubefree_iff.mp hcube₁ s hs ((pow_dvd_pow s hk3).trans (hk_card ▸ hS₁_dvd))
    omega
  have hk_pos : 1 ≤ k := by rcases hk_range with rfl | rfl <;> omega
  by_cases hS₁_cyc : IsCyclic S₁
  · have hS₂_cyc : IsCyclic S₂ := (MulEquiv.isCyclic eS).mp hS₁_cyc
    have hwS₁ := conj_weyl_map_piCore
      (conj_weyl_map_piCore (weyl_conj_eq_self_of_decomp hH₁M himp₁ hL₁D hL₁norm hP₁H hsup₁)
        ({2}ᶜ : Set ℕ)) {s}
    have hwS₂ := conj_weyl_map_piCore
      (conj_weyl_map_piCore (weyl_conj_eq_self_of_decomp hH₂M himp₂ hL₂D hL₂norm hP₂H hsup₂)
        ({2}ᶜ : Set ℕ)) {s}
    obtain ⟨d₁, hod₁, hcase₁⟩ := cyclic_odd_weyl_invariant_sub_eq hs hs2 hk_pos hH₁M himp₁
      hL₁D hP₁H hsup₁ hS₁_le_H₁ hS₁_le_D hwS₁ hk_card
    obtain ⟨d₂, hod₂, hcase₂⟩ := cyclic_odd_weyl_invariant_sub_eq hs hs2 hk_pos hH₂M himp₂
      hL₂D hP₂H hsup₂ hS₂_le_H₂ hS₂_le_D hwS₂ (hS_card_eq ▸ hk_card)
    have hcent_iff : S₁.subgroupOf H₁ ≤ Subgroup.center H₁ ↔
        S₂.subgroupOf H₂ ≤ Subgroup.center H₂ := by
      change ((Subgroup.piCore {s} O₁).map O₁.subtype).subgroupOf H₁ ≤ _ ↔
        ((Subgroup.piCore {s} O₂).map O₂.subtype).subgroupOf H₂ ≤ _
      rw [← hS₁_eq, ← hS₂_eq, subgroupOf_map_subtype, subgroupOf_map_subtype, ← hpi_map]
      constructor
      · intro hc y hy
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
        rw [Subgroup.mem_center_iff]; intro z
        simpa [map_mul] using congrArg φ (Subgroup.mem_center_iff.mp (hc hx) (φ.symm z))
      · intro hc x hx
        rw [Subgroup.mem_center_iff]; intro y
        exact φ.injective (by
          simpa [map_mul] using Subgroup.mem_center_iff.mp
            (hc (Subgroup.mem_map_of_mem φ.toMonoidHom hx)) (φ y))
    have hzp_eq : Subgroup.zpowers d₁ = Subgroup.zpowers d₂ := by
      have hd1_dvd : s ^ k ∣ Nat.card Fˣ :=
        hod₁ ▸ Nat.card_zpowers d₁ ▸ (Subgroup.zpowers d₁).card_subgroup_dvd_card
      obtain ⟨U, _, hU⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard hd1_dvd
      exact (hU (Subgroup.zpowers d₁) ((Nat.card_zpowers d₁).trans hod₁)).trans
        (hU (Subgroup.zpowers d₂) ((Nat.card_zpowers d₂).trans hod₂)).symm
    let f_plus : Fˣ →* GL (Fin 2) F :=
      { toFun := fun d ↦ dia d d, map_one' := dia_one_one,
        map_mul' := fun x y ↦ (dia_mul_dia x x y y).symm }
    let f_minus : Fˣ →* GL (Fin 2) F :=
      { toFun := fun d ↦ dia d d⁻¹, map_one' := by simp,
        map_mul' := fun x y ↦ by simp [_root_.mul_inv_rev, mul_comm] }
    rcases hcase₁ with ⟨hc₁, hS₁z⟩ | ⟨hnc₁, hS₁z⟩ <;> rcases hcase₂ with ⟨hc₂, hS₂z⟩ | ⟨hnc₂, hS₂z⟩
    · change S₁ = S₂; rw [hS₁z, hS₂z]
      change Subgroup.zpowers (f_plus d₁) = Subgroup.zpowers (f_plus d₂)
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers, hzp_eq]
    · exact absurd (hcent_iff.mp hc₁) hnc₂
    · exact absurd (hcent_iff.mpr hc₂) hnc₁
    · change S₁ = S₂; rw [hS₁z, hS₂z]
      change Subgroup.zpowers (f_minus d₁) = Subgroup.zpowers (f_minus d₂)
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers, hzp_eq]
  · have hS₂_ncyc : ¬ IsCyclic S₂ := fun hc ↦ hS₁_cyc ((MulEquiv.isCyclic eS).mpr hc)
    have hk2 : k = 2 := by
      rcases hk_range with rfl | rfl
      · rw [pow_one] at hk_card; exact absurd (isCyclic_of_prime_card hk_card) hS₁_cyc
      · rfl
    exact noncyclic_prime_sq_sub_eq hs hS₁_le_D hS₂_le_D hS₁_cyc hS₂_ncyc
      (hk_card.trans (by rw [hk2])) ((hS_card_eq ▸ hk_card).trans (by rw [hk2]))

private lemma odd_part_eq_of_decomp_mulEquiv {F : Type*} [Field F] [Finite F]
    {H₁ H₂ L₁ L₂ P₁ P₂ : Subgroup (GL (Fin 2) F)} {β₁ β₂ : ℕ} (φ : H₁ ≃* H₂)
    (hH₁M : H₁ ≤ monomialSubgroup F) (hH₂M : H₂ ≤ monomialSubgroup F)
    (himp₁ : IsImprimitiveGL2Subgroup H₁) (himp₂ : IsImprimitiveGL2Subgroup H₂)
    (hcube₁ : Nat.Cubefree (Nat.card H₁))
    (hL₁D : L₁ ≤ TauCeti.diagonalTorus F 2) (hL₁norm : (L₁.subgroupOf H₁).Normal)
    (hP₁H : P₁ ≤ H₁) (hdisj₁ : Disjoint L₁ P₁) (hsup₁ : L₁ ⊔ P₁ = H₁)
    (hP₁card : Nat.card P₁ = 2 ^ β₁)
    (hL₂D : L₂ ≤ TauCeti.diagonalTorus F 2) (hL₂norm : (L₂.subgroupOf H₂).Normal)
    (hP₂H : P₂ ≤ H₂) (hdisj₂ : Disjoint L₂ P₂) (hsup₂ : L₂ ⊔ P₂ = H₂)
    (hP₂card : Nat.card P₂ = 2 ^ β₂) :
    (Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype =
      (Subgroup.piCore ({2}ᶜ : Set ℕ) L₂).map L₂.subtype := by
  let O₁ := (Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype
  let O₂ := (Subgroup.piCore ({2}ᶜ : Set ℕ) L₂).map L₂.subtype
  have hO₁_eq_H := piCore_compl_two_eq_diagonal hL₁D hL₁norm hP₁H hdisj₁ hsup₁ hP₁card
  have hO₂_eq_H := piCore_compl_two_eq_diagonal hL₂D hL₂norm hP₂H hdisj₂ hsup₂ hP₂card
  have hO_map : (O₁.subgroupOf H₁).map φ.toMonoidHom = O₂.subgroupOf H₂ := by
    change ((((Subgroup.piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype).subgroupOf H₁).map
      φ.toMonoidHom) = (((Subgroup.piCore ({2}ᶜ : Set ℕ) L₂).map L₂.subtype).subgroupOf H₂)
    rw [← hO₁_eq_H, ← hO₂_eq_H, subgroupOf_map_subtype, subgroupOf_map_subtype,
      φ.map_piCore ({2}ᶜ : Set ℕ)]
  let eO : O₁ ≃* O₂ := mulEquiv_of_piCore_eq φ
    ((Subgroup.map_subtype_le _).trans (hsup₁ ▸ le_sup_left))
    ((Subgroup.map_subtype_le _).trans (hsup₂ ▸ le_sup_left)) hO_map
  have hO_card_eq : Nat.card O₁ = Nat.card O₂ := Nat.card_congr eO.toEquiv
  have hO₁_nil : Group.IsNilpotent O₁ :=
    isNilpotent_of_le_diagonalTorus ((Subgroup.map_subtype_le _).trans hL₁D)
  have hO₁_le_O₂ : O₁ ≤ O₂ := by
    suffices h : ∀ (n : ℕ) (x : GL (Fin 2) F), x ∈ O₁ → orderOf x = n → x ∈ O₂ from
      fun x hx ↦ h (orderOf x) x hx rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hn
      by_cases hn0 : n = 0
      · exfalso; have := (isOfFinOrder_of_finite x).orderOf_pos; omega
      · by_cases hn1 : n = 1
        · exact (orderOf_eq_one_iff.mp (hn.trans hn1)) ▸ O₂.one_mem
        · have hn_gt : 1 < n := by omega
          let s := n.minFac
          have hs : s.Prime := Nat.minFac_prime hn_gt.ne'
          have hs_dvd_n : s ∣ n := Nat.minFac_dvd n
          have hord_dvd : orderOf x ∣ Nat.card O₁ := by
            simpa [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨x, hx⟩ : O₁)
          have hs_dvd_O₁ : s ∣ Nat.card O₁ := hs_dvd_n.trans (hn ▸ hord_dvd)
          have h2_not_O₁ : ¬ 2 ∣ Nat.card O₁ := fun h2 ↦
            (isPiGroup_iff_prime_dvd_card.mp
              ((Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) L₁).map L₁.subtype))
              2 Nat.prime_two h2 rfl
          have hs2 : 2 < s := by
            have hne2 : s ≠ 2 := fun h ↦ h2_not_O₁ (by rw [h] at hs_dvd_O₁; exact hs_dvd_O₁)
            have := hs.two_le; omega
          have hS_eq := piCore_prime_eq_of_decomp_mulEquiv hs hs2 φ hH₁M hH₂M himp₁ himp₂
            hcube₁ hL₁D hL₁norm hP₁H hdisj₁ hsup₁ hP₁card hL₂D hL₂norm hP₂H hdisj₂ hsup₂
            hP₂card hs_dvd_O₁
          let k := n.factorization s
          have hk_pos : 1 ≤ k := hs.factorization_pos_of_dvd hn0 hs_dvd_n
          let m := n / s ^ k
          have hnm : s ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n s)
          have hsk_pos : 0 < s ^ k := pow_pos hs.pos k
          have hm_pos : 0 < m :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n s)) hsk_pos
          have hcop : (s ^ k).Coprime m := (Nat.coprime_ordCompl hs hn0).pow_left k
          have hbez : (1 : ℤ) = (s ^ k : ℤ) * (s ^ k).gcdA m + (m : ℤ) * (s ^ k).gcdB m := by
            have hg := Nat.gcd_eq_gcd_ab (s ^ k) m
            rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
          let x₁ := (x ^ (s ^ k : ℤ)) ^ (s ^ k).gcdA m
          let x₂ := (x ^ (m : ℤ)) ^ (s ^ k).gcdB m
          have hx_prod : x = x₁ * x₂ := by
            dsimp [x₁, x₂]
            rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, ← hbez, zpow_one]
          have hxn : x ^ n = 1 := by rw [← hn, pow_orderOf_eq_one]
          have hx₁_m : x₁ ^ m = 1 := by
            dsimp [x₁]
            rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
              show ((s : ℤ) ^ k) * ((s ^ k).gcdA m * (m : ℤ)) = (n : ℤ) * (s ^ k).gcdA m by
                rw [← Nat.cast_pow, ← hnm, Nat.cast_mul]; ring,
              _root_.zpow_mul, zpow_natCast, hxn, _root_.one_zpow]
          have hsk_gt1 : 1 < s ^ k := one_lt_pow₀ hs.one_lt (by omega)
          have hm_lt : m < n := by rw [← hnm]; nlinarith
          have hx₁_O₂ : x₁ ∈ O₂ :=
            ih (orderOf x₁)
              (lt_of_le_of_lt (Nat.le_of_dvd hm_pos (orderOf_dvd_iff_pow_eq_one.mpr hx₁_m)) hm_lt)
              x₁ (O₁.zpow_mem (O₁.zpow_mem hx _) _) rfl
          have hx₂_sk : x₂ ^ (s ^ k) = 1 := by
            dsimp [x₂]
            rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
              show (m : ℤ) * ((s ^ k).gcdB m * ((s ^ k : ℕ) : ℤ)) =
                (n : ℤ) * (s ^ k).gcdB m by rw [← hnm, Nat.cast_mul]; ring,
              _root_.zpow_mul, zpow_natCast, hxn, _root_.one_zpow]
          have hx₂_O₁ : x₂ ∈ O₁ := O₁.zpow_mem (O₁.zpow_mem hx _) _
          have hx₂_pi : IsPiGroup {s} (Subgroup.zpowers (⟨x₂, hx₂_O₁⟩ : O₁)) := by
            have : Fact s.Prime := ⟨hs⟩
            rw [isPiGroup_singleton_iff_isPGroup, IsPGroup.iff_card]
            obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hs).mp (orderOf_dvd_iff_pow_eq_one.mpr hx₂_sk)
            exact ⟨j, by simpa [Nat.card_zpowers, Subgroup.orderOf_mk] using hj⟩
          have hx₂_O₂ : x₂ ∈ O₂ :=
            (Subgroup.map_subtype_le _) (hS_eq ▸ Subgroup.mem_map_of_mem O₁.subtype
              (Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr hx₂_pi))
          rw [hx_prod]; exact O₂.mul_mem hx₁_O₂ hx₂_O₂
  exact Subgroup.eq_of_le_of_card_ge hO₁_le_O₂ (le_of_eq hO_card_eq.symm)

private lemma two_part_eq_zpowers_neg_one_of_card_two {F : Type*} [Field F] [Finite F]
    {H L P : Subgroup (GL (Fin 2) F)} (hHM : H ≤ monomialSubgroup F)
    (himp : IsImprimitiveGL2Subgroup H) (hLD : L ≤ TauCeti.diagonalTorus F 2)
    (hLnorm : (L.subgroupOf H).Normal) (hPH : P ≤ H) (hsup : L ⊔ P = H)
    (hcardT : Nat.card ↥((Subgroup.piCore {2} L).map L.subtype) = 2) :
    (Subgroup.piCore {2} L).map L.subtype = Subgroup.zpowers (dia (-1 : Fˣ) (-1 : Fˣ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := (Subgroup.piCore {2} L).map L.subtype
  have _ : IsCyclic T := isCyclic_of_prime_card hcardT
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := T)
  let z₀ : GL (Fin 2) F := z.1
  have hzT : T = Subgroup.zpowers z₀ := zpowers_eq_of_isCyclic_generator hz
  have hoz : orderOf z₀ = 2 := by simpa [z₀, Subgroup.orderOf_mk] using hz.trans hcardT
  have hz_sq0 : z₀ ^ 2 = 1 := by simpa [hoz] using pow_orderOf_eq_one z₀
  have hz_ne1 : z₀ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hoz; omega
  have hwT := conj_weyl_map_piCore (weyl_conj_eq_self_of_decomp hHM himp hLD hLnorm hPH hsup) {2}
  have hconj_in : TauCeti.GL2WeylElement F * z₀ * (TauCeti.GL2WeylElement F)⁻¹ ∈ T :=
    (weyl_conj_smul_eq_iff.mp hwT) z₀ z.2
  have hconj_ne1 : TauCeti.GL2WeylElement F * z₀ * (TauCeti.GL2WeylElement F)⁻¹ ≠ 1 := by
    intro h1; apply hz_ne1
    calc z₀ = (TauCeti.GL2WeylElement F)⁻¹ * (TauCeti.GL2WeylElement F * z₀ *
          (TauCeti.GL2WeylElement F)⁻¹) * TauCeti.GL2WeylElement F := by group
      _ = 1 := by rw [h1]; group
  have hconj_eq_z : TauCeti.GL2WeylElement F * z₀ * (TauCeti.GL2WeylElement F)⁻¹ = z₀ := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hzT ▸ hconj_in)
    have hm_mod : z₀ ^ m = z₀ ^ (m % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod m 2]
      rw [_root_.zpow_add, _root_.zpow_mul,
        show z₀ ^ (2 : ℤ) = 1 from by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, hz_sq0],
        _root_.one_zpow, one_mul]
    rw [hm_mod] at hm
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
    · rw [h0, zpow_zero] at hm; exact absurd hm.symm hconj_ne1
    · rw [h1, zpow_one] at hm; exact hm.symm
  obtain ⟨z₁, z₂, hz_dia⟩ := mem_diagonalTorus_iff_exists_dia.mp
    (hLD ((Subgroup.map_subtype_le _) z.2))
  have hz_dia' : z₀ = dia z₁ z₂ := hz_dia
  rw [hz_dia', weyl_mul_dia_mul_weyl_inv] at hconj_eq_z
  have hz12 : z₂ = z₁ := (dia_inj hconj_eq_z).1
  have hz_dia1 : z₀ = dia z₁ z₁ := hz_dia'.trans (congrArg (dia z₁) hz12)
  have hz_sq : (dia z₁ z₁) ^ 2 = 1 := hz_dia1 ▸ hz_sq0
  rw [dia_pow, ← dia_one_one] at hz_sq
  have hz1_eq : z₁ = -1 := unit_eq_neg_one_of_sq_eq_one_of_ne_one (dia_inj hz_sq).1
    (fun h1 ↦ hz_ne1 (by rw [hz_dia1, h1, dia_one_one]))
  change T = _
  rw [hzT, hz_dia1, hz1_eq]

private lemma odd_card_L_iff_isSylowTwoCyclic {F : Type*} [Field F] [Finite F]
    {H L P : Subgroup (GL (Fin 2) F)} {β : ℕ}
    (hHM : H ≤ monomialSubgroup F) (himp : IsImprimitiveGL2Subgroup H)
    (hcube : Nat.Cubefree (Nat.card H))
    (hLD : L ≤ TauCeti.diagonalTorus F 2) (hLnorm : (L.subgroupOf H).Normal)
    (hPH : P ≤ H) (hdisj : Disjoint L P) (hsup : L ⊔ P = H)
    (hPcyc : IsCyclic P) (hβ : β = 1 ∨ β = 2) (hPcard : Nat.card P = 2 ^ β) :
    (Odd (Nat.card L) ↔ isSylowTwoCyclic H) ∧
      (¬ Odd (Nat.card L) →
        (Subgroup.piCore {2} L).map L.subtype =
          Subgroup.zpowers (dia (-1 : Fˣ) (-1 : Fˣ))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hLH : L ≤ H := hsup ▸ le_sup_left
  have _ : IsMulCommutative L := isMulCommutative_of_le_diagonalTorus hLD
  have _ : Group.IsNilpotent L := isNilpotent_of_le_diagonalTorus hLD
  let T := (Subgroup.piCore {2} L).map L.subtype
  let O := (Subgroup.piCore ({2}ᶜ : Set ℕ) L).map L.subtype
  have hT_pg : IsPGroup 2 T :=
    isPiGroup_singleton_iff_isPGroup.mp ((Subgroup.isPiGroup_piCore {2} L).map L.subtype)
  have hcard_prod : Nat.card T * Nat.card O = Nat.card L := by
    have h1 := Nat.card_congr (Subgroup.piCoreProdComplMulEquiv ({2} : Set ℕ) L).toEquiv
    have hT_eq : Nat.card T = Nat.card (Subgroup.piCore {2} L) :=
      (Nat.card_congr ((Subgroup.piCore {2} L).equivMapOfInjective
        L.subtype L.subtype_injective).toEquiv).symm
    have hO_eq : Nat.card O = Nat.card (Subgroup.piCore ({2}ᶜ : Set ℕ) L) :=
      (Nat.card_congr ((Subgroup.piCore ({2}ᶜ : Set ℕ) L).equivMapOfInjective
        L.subtype L.subtype_injective).toEquiv).symm
    simpa [Nat.card_prod, hT_eq, hO_eq] using h1
  have h2_not_O : ¬ 2 ∣ Nat.card O := fun h2 ↦
    (isPiGroup_iff_prime_dvd_card.mp
      ((Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) L).map L.subtype)) 2 Nat.prime_two h2 rfl
  have hO_odd : Odd (Nat.card O) := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2_not_O)
  obtain ⟨k, hk⟩ := hT_pg.exists_card_eq
  have hcardH : Nat.card H = Nat.card L * Nat.card P :=
    card_mul_of_normal_disjoint_sup hPH hLnorm hdisj hsup
  have hpow_dvd_H : 2 ^ (k + β) ∣ Nat.card H := by
    rw [hcardH, ← hcard_prod, hk, hPcard, pow_add]; exact ⟨Nat.card O, by ring⟩
  have hk_le : k + β ≤ 2 := by
    by_contra hgt; have h3 : 3 ≤ k + β := by omega
    exact Nat.cubefree_iff.mp hcube 2 Nat.prime_two ((pow_dvd_pow 2 h3).trans hpow_dvd_H)
  have hk_cases : k = 0 ∨ (k = 1 ∧ β = 1) := by rcases hβ with rfl | rfl <;> omega
  have hodd_iff_k0 : Odd (Nat.card L) ↔ k = 0 := by
    rw [← hcard_prod, hk, Nat.odd_mul]
    refine ⟨fun ⟨h2k, _⟩ ↦ ?_, fun hk0 ↦ by subst hk0; exact ⟨by simp, hO_odd⟩⟩
    by_contra hk0
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_pow_self 2 hk0))) h2k
  have hsylow_iff : Odd (Nat.card L) ↔ isSylowTwoCyclic H := by
    rw [hodd_iff_k0]
    rcases hk_cases with hk0 | ⟨hk1, hβ1⟩
    · simp only [hk0, true_iff]
      have hP_pg : IsPGroup 2 (P.subgroupOf H) :=
        IsPGroup.iff_card.mpr ⟨β, by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv, hPcard]⟩
      have hnot_idx : ¬ 2 ∣ (P.subgroupOf H).index := by
        have hmul := (P.subgroupOf H).card_mul_index
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv, hPcard, hcardH,
          ← hcard_prod, hk, hk0, pow_zero, one_mul, hPcard] at hmul
        rwa [Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) β) (hmul.trans (mul_comm _ _))]
      let P_syl : Sylow 2 H := hP_pg.toSylow hnot_idx
      have hP_syl_cyc : IsCyclic P_syl :=
        (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hPH)).mpr hPcyc
      rw [isSylowTwoCyclic_iff]
      exact fun Q ↦ (MulEquiv.isCyclic (Sylow.equiv P_syl Q)).mp hP_syl_cyc
    · have hk_ne0 : k ≠ 0 := by omega
      simp only [hk_ne0, false_iff]
      intro hcyc
      have hT_eq := two_part_eq_zpowers_neg_one_of_card_two hHM himp hLD hLnorm hPH hsup
        (by rw [hk, hk1, pow_one])
      have hT_le_Z : T ≤ Subgroup.center (GL (Fin 2) F) := by
        change T = _ at hT_eq; rw [hT_eq, Subgroup.zpowers_le]; exact dia_mem_center_iff.mpr rfl
      have hTP_le_H : T ⊔ P ≤ H := sup_le ((Subgroup.map_subtype_le _).trans hLH) hPH
      have hT_norm : (T.subgroupOf (T ⊔ P)).Normal := by
        constructor; intro ⟨t, _⟩ ht ⟨y, _⟩
        rw [Subgroup.mem_subgroupOf] at ht ⊢
        change y * t * y⁻¹ ∈ T
        rw [Subgroup.mem_center_iff.mp (hT_le_Z ht) y, mul_inv_cancel_right]
        exact ht
      have hcardTP : Nat.card ↥(T ⊔ P) = 4 := by
        rw [card_mul_of_normal_disjoint_sup le_sup_right hT_norm
          (hdisj.mono_left (Subgroup.map_subtype_le _)) rfl, hk, hk1, pow_one, hPcard, hβ1, pow_one]
      have hTP_pg : IsPGroup 2 ((T ⊔ P).subgroupOf H) :=
        IsPGroup.iff_card.mpr ⟨2, by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTP_le_H).toEquiv, hcardTP]; norm_num⟩
      have hnot_idx : ¬ 2 ∣ ((T ⊔ P).subgroupOf H).index := by
        have hmul := ((T ⊔ P).subgroupOf H).card_mul_index
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTP_le_H).toEquiv, hcardTP,
          hcardH, ← hcard_prod, hk, hk1, pow_one, hPcard, hβ1, pow_one] at hmul
        have hidx_eq : ((T ⊔ P).subgroupOf H).index = Nat.card O :=
          Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by linarith)
        rwa [hidx_eq]
      have hTP_cyc : IsCyclic ↥(T ⊔ P) :=
        (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hTP_le_H)).mp
          (isSylowTwoCyclic_iff.mp hcyc (hTP_pg.toSylow hnot_idx))
      obtain ⟨w, hw⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ↥(T ⊔ P))
      have hwo : orderOf w = 4 := hw.trans hcardTP
      have hsq_one : w ^ 2 = 1 := by
        have htop : (P.subgroupOf (T ⊔ P)) ⊔ (T.subgroupOf (T ⊔ P)) = ⊤ := by
          rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top,
            Subgroup.range_subtype, Subgroup.subgroupOf_map_subtype,
            Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr le_sup_right,
            inf_eq_left.mpr le_sup_left, sup_comm]
        have hmul : w ∈ ((P.subgroupOf (T ⊔ P) : Set ↥(T ⊔ P)) *
            (T.subgroupOf (T ⊔ P) : Set ↥(T ⊔ P))) := by
          rw [← Subgroup.mul_normal (P.subgroupOf (T ⊔ P)) (T.subgroupOf (T ⊔ P)), htop]
          exact Subgroup.mem_top w
        rcases hmul with ⟨k', hk', t', ht', rfl⟩
        have hcomm : Commute k' t' := by
          apply Subtype.ext; simp only [Subgroup.coe_mul]
          exact Subgroup.mem_center_iff.mp (hT_le_Z (Subgroup.mem_subgroupOf.mp ht')) k'.1
        have hk2 : k' ^ 2 = 1 := by
          apply Subtype.ext
          have ho : orderOf (⟨k'.1, Subgroup.mem_subgroupOf.mp hk'⟩ : P) ∣ 2 := by
            simpa [hPcard, hβ1] using
              orderOf_dvd_natCard (⟨k'.1, Subgroup.mem_subgroupOf.mp hk'⟩ : P)
          exact orderOf_dvd_iff_pow_eq_one.mp (by simpa [Subgroup.orderOf_mk] using ho)
        have ht2 : t' ^ 2 = 1 := by
          apply Subtype.ext
          have ho : orderOf (⟨t'.1, Subgroup.mem_subgroupOf.mp ht'⟩ : T) ∣ 2 := by
            simpa [hk, hk1] using orderOf_dvd_natCard (⟨t'.1, Subgroup.mem_subgroupOf.mp ht'⟩ : T)
          exact orderOf_dvd_iff_pow_eq_one.mp (by simpa [Subgroup.orderOf_mk] using ho)
        rw [hcomm.mul_pow, hk2, ht2, mul_one]
      have hdvd2 : orderOf w ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq_one
      rw [hwo] at hdvd2; omega
  refine ⟨hsylow_iff, fun hnot ↦ ?_⟩
  have hk_ne0 : k ≠ 0 := mt hodd_iff_k0.mpr hnot
  rcases hk_cases with hk0 | ⟨hk1, _⟩
  · exact absurd hk0 hk_ne0
  · exact two_part_eq_zpowers_neg_one_of_card_two hHM himp hLD hLnorm hPH hsup
      (by rw [hk, hk1, pow_one])

end ClassificationHelpers

/-! ### Main results of Section 3 (`sbgrps_of_M`, counterexample, `conjgcy_clases`) -/

section MainTheorems

/-- **Lemma (`sbgrps_of_M`)**: Two cube-free imprimitive subgroups $H_1 = L_1 \rtimes P_1$ and
$H_2 = L_2 \rtimes P_2$ of $M(2, q)$ (with $L_i \le D(2, q)$ normal in $H_i$ and $P_i$ cyclic of
order $2^{\beta_i}$, $\beta_i \in \{1, 2\}$) are isomorphic if and only if $L_1 = L_2$ and
$P_1 \cong P_2$. -/
theorem sbgrps_of_M {F : Type*} [Field F] [Finite F]
    {H₁ H₂ L₁ L₂ P₁ P₂ : Subgroup (GL (Fin 2) F)} {β₁ β₂ : ℕ}
    (hH₁M : H₁ ≤ monomialSubgroup F) (hH₂M : H₂ ≤ monomialSubgroup F)
    (himp₁ : IsImprimitiveGL2Subgroup H₁) (himp₂ : IsImprimitiveGL2Subgroup H₂)
    (hcube₁ : Nat.Cubefree (Nat.card H₁))
    (hL₁D : L₁ ≤ TauCeti.diagonalTorus F 2) (hL₁norm : (L₁.subgroupOf H₁).Normal)
    (hP₁H : P₁ ≤ H₁) (hdisj₁ : Disjoint L₁ P₁) (hsup₁ : L₁ ⊔ P₁ = H₁)
    (hP₁cyc : IsCyclic P₁) (hβ₁ : β₁ = 1 ∨ β₁ = 2) (hP₁card : Nat.card P₁ = 2 ^ β₁)
    (hL₂D : L₂ ≤ TauCeti.diagonalTorus F 2) (hL₂norm : (L₂.subgroupOf H₂).Normal)
    (hP₂H : P₂ ≤ H₂) (hdisj₂ : Disjoint L₂ P₂) (hsup₂ : L₂ ⊔ P₂ = H₂)
    (hP₂cyc : IsCyclic P₂) (hβ₂ : β₂ = 1 ∨ β₂ = 2) (hP₂card : Nat.card P₂ = 2 ^ β₂) :
    Nonempty (H₁ ≃* H₂) ↔ L₁ = L₂ ∧ Nonempty (P₁ ≃* P₂) := by
  constructor
  · rintro ⟨φ⟩
    have hcardH : Nat.card H₁ = Nat.card H₂ := Nat.card_congr φ.toEquiv
    have hcube₂ : Nat.Cubefree (Nat.card H₂) := hcardH ▸ hcube₁
    have hO_eq := odd_part_eq_of_decomp_mulEquiv φ hH₁M hH₂M himp₁ himp₂ hcube₁ hL₁D hL₁norm hP₁H
      hdisj₁ hsup₁ hP₁card hL₂D hL₂norm hP₂H hdisj₂ hsup₂ hP₂card
    obtain ⟨h1_iff, h1_two⟩ := odd_card_L_iff_isSylowTwoCyclic hH₁M himp₁ hcube₁ hL₁D hL₁norm
      hP₁H hdisj₁ hsup₁ hP₁cyc hβ₁ hP₁card
    obtain ⟨h2_iff, h2_two⟩ := odd_card_L_iff_isSylowTwoCyclic hH₂M himp₂ hcube₂ hL₂D hL₂norm
      hP₂H hdisj₂ hsup₂ hP₂cyc hβ₂ hP₂card
    have hodd_iff : Odd (Nat.card L₁) ↔ Odd (Nat.card L₂) :=
      h1_iff.trans ((isSylowTwoCyclic_congr φ).trans h2_iff.symm)
    have hL_decomp (L : Subgroup (GL (Fin 2) F)) (hLD : L ≤ TauCeti.diagonalTorus F 2) :
        (Subgroup.piCore {2} L).map L.subtype ⊔
          (Subgroup.piCore ({2}ᶜ : Set ℕ) L).map L.subtype = L := by
      have _ : IsMulCommutative L := isMulCommutative_of_le_diagonalTorus hLD
      have _ : Group.IsNilpotent L := isNilpotent_of_le_diagonalTorus hLD
      refine le_antisymm (sup_le (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _))
        fun x hx ↦ ?_
      obtain ⟨⟨a, b⟩, hab⟩ := (Subgroup.piCoreProdComplMulEquiv ({2} : Set ℕ) L).surjective
        ⟨x, hx⟩
      rw [Subgroup.piCoreProdComplMulEquiv_apply] at hab
      have hx_eq : x = (a : GL (Fin 2) F) * (b : GL (Fin 2) F) := (congrArg Subtype.val hab).symm
      rw [hx_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem L.subtype a.2))
        (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem L.subtype b.2))
    have hL_eq : L₁ = L₂ := by
      rw [← hL_decomp L₁ hL₁D, ← hL_decomp L₂ hL₂D, hO_eq]
      congr 1
      by_cases hodd₁ : Odd (Nat.card L₁)
      · have hodd₂ : Odd (Nat.card L₂) := hodd_iff.mp hodd₁
        have hbot {L : Subgroup (GL (Fin 2) F)} (hodd : Odd (Nat.card L)) :
            (Subgroup.piCore {2} L).map L.subtype = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          have hx_ord : orderOf x ∣ Nat.card ↥((Subgroup.piCore {2} L).map L.subtype) := by
            simpa [Subgroup.orderOf_mk] using
              orderOf_dvd_natCard (⟨x, hx⟩ : ↥((Subgroup.piCore {2} L).map L.subtype))
          have h2_pg : IsPGroup 2 ↥((Subgroup.piCore {2} L).map L.subtype) :=
            isPiGroup_singleton_iff_isPGroup.mp ((Subgroup.isPiGroup_piCore {2} L).map L.subtype)
          obtain ⟨j, hj⟩ := h2_pg.exists_card_eq
          have hj_dvd : 2 ^ j ∣ Nat.card L :=
            hj ▸ Subgroup.card_dvd_of_le (Subgroup.map_subtype_le _)
          have hj0 : j = 0 := by
            by_contra hj_ne
            exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
              ((dvd_pow_self 2 hj_ne).trans hj_dvd))) hodd
          rw [hj, hj0, pow_zero] at hx_ord
          exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hx_ord)
        rw [hbot hodd₁, hbot hodd₂]
      · have hodd₂ : ¬ Odd (Nat.card L₂) := fun h ↦ hodd₁ (hodd_iff.mpr h)
        rw [h1_two hodd₁, h2_two hodd₂]
    refine ⟨hL_eq, nonempty_mulEquiv_of_isCyclic_of_natCard_eq ?_⟩
    have hm₁ := card_mul_of_normal_disjoint_sup hP₁H hL₁norm hdisj₁ hsup₁
    have hm₂ := card_mul_of_normal_disjoint_sup hP₂H hL₂norm hdisj₂ hsup₂
    rw [hcardH, hm₂, ← hL_eq] at hm₁
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hm₁.symm
  · rintro ⟨hL, hP⟩
    obtain ⟨d, _, hd_conj⟩ := exists_conj_diagonalTorus_eq_of_decomp_eq hH₁M hH₂M himp₁ himp₂
      hL₁D hL₂D hP₁H hP₂H hsup₁ hsup₂ hP₁cyc hP₂cyc hβ₁ hP₁card hL hP
    exact ⟨((MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
      (MulAut.conj d)).subgroupMap H₁).trans (MulEquiv.subgroupCongr hd_conj)⟩

private lemma isImprimitive_of_dia_weyl {F : Type*} [Field F] {H : Subgroup (GL (Fin 2) F)}
    (hHM : H ≤ monomialSubgroup F) {d₁ d₂ : Fˣ} (hne : d₁ ≠ d₂)
    (hd : dia d₁ d₂ ∈ H) (ha : TauCeti.GL2WeylElement F ∈ H) :
    IsImprimitiveGL2Subgroup H := by
  refine isImprimitiveGL2Subgroup_of_le_monomialSubgroup_of_isIrreducible hHM ?_
  rintro ⟨v, hv0, hv⟩
  obtain ⟨c, hc⟩ := hv (dia d₁ d₂) hd
  obtain ⟨c', hc'⟩ := hv (TauCeti.GL2WeylElement F) ha
  have hc0 : (d₁ : F) * v 0 = c * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc 0
  have hc1 : (d₂ : F) * v 1 = c * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc 1
  have ha0 : v 1 = c' * v 0 := by
    simpa [TauCeti.coe_gl2WeylElement, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun hc' 0
  have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun i ↦ by
    fin_cases i
    · exact h0
    · simp [ha0, h0])
  have ha1 : v 0 = c' * v 1 := by
    simpa [TauCeti.coe_gl2WeylElement, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun hc' 1
  have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv0_ne (by rw [ha1, h1, mul_zero])
  have h1 : (d₁ : F) = c := mul_right_cancel₀ hv0_ne hc0
  have h2 : (d₂ : F) = c := mul_right_cancel₀ hv1_ne hc1
  exact hne (Units.ext (h1.trans h2.symm))

private lemma normal_sup_zpowers_weyl {F : Type*} [Field F] (L : Subgroup (GL (Fin 2) F))
    (haL : ∀ x ∈ L, TauCeti.GL2WeylElement F * x * (TauCeti.GL2WeylElement F)⁻¹ ∈ L) :
    (L.subgroupOf (L ⊔ Subgroup.zpowers (TauCeti.GL2WeylElement F))).Normal := by
  let a := TauCeti.GL2WeylElement F
  have haN : a ∈ Subgroup.normalizer (L : Set (GL (Fin 2) F)) := by
    rw [Subgroup.mem_normalizer_iff]
    refine fun x ↦ ⟨haL x, fun hx ↦ ?_⟩
    have h1 := haL _ hx
    have hs := TauCeti.gl2WeylElement_mul_self F
    have heq : a * (a * x * a⁻¹) * a⁻¹ = x := by
      rw [show a = TauCeti.GL2WeylElement F from rfl, TauCeti.gl2WeylElement_inv]
      calc _ = (TauCeti.GL2WeylElement F * TauCeti.GL2WeylElement F) * x *
            (TauCeti.GL2WeylElement F * TauCeti.GL2WeylElement F) := by group
        _ = x := by rw [hs, one_mul, mul_one]
    rwa [heq] at h1
  have hle := sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr haN)
  exact ⟨fun ⟨x, _⟩ hx ⟨y, hy⟩ ↦
    Subgroup.mem_subgroupOf.mpr ((Subgroup.mem_normalizer_iff.mp (hle hy) x).mp hx)⟩

private lemma disjoint_diagonalTorus_zpowers_weyl (F : Type*) [Field F] :
    Disjoint (TauCeti.diagonalTorus F 2) (Subgroup.zpowers (TauCeti.GL2WeylElement F)) := by
  let a := TauCeti.GL2WeylElement F
  have hsq : a ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact TauCeti.gl2WeylElement_mul_self F
  rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxD, hxP⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxP
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm1 : a ^ m = 1 := by rw [hk, ← two_mul, _root_.zpow_mul, hsq, _root_.one_zpow]
    exact hm1 ▸ Subgroup.mem_bot.mpr rfl
  · have hma : a ^ m = a := by
      rw [hk, _root_.zpow_add, _root_.zpow_mul, hsq, _root_.one_zpow, one_mul, zpow_one]
    rw [hma] at hxD
    exact absurd hxD (gl2WeylElement_notMem_diagonalTorus F)

private lemma zmod5_2_ne_3 : (2 : ZMod 5) ≠ 3 := by decide
private lemma zmod5_neg1_ne_one : (-1 : ZMod 5) ≠ 1 := by decide
private lemma zmod5_4_ne_1 : (2 ^ 2 : ZMod 5) ≠ 1 := by decide

private lemma zmod5_u2_ord : orderOf (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ) = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨Units.ext (by decide), fun m hm hm0 hm1 ↦ ?_⟩
  interval_cases m <;> exact absurd (congrArg Units.val hm1) (by decide)

/-- **Sharpness counterexample (`not_sbgrps_of_M_without_cubefree`)**: Without the standing
cube-free hypothesis of Section 3 (`Nat.Cubefree (Nat.card H₁)`), Lemma `sbgrps_of_M` fails:
over $\mathbb{F}_5$, the order-$8$ imprimitive subgroups
$H_1 = \langle \mathrm{dia}(2, 3) \rangle \rtimes \langle a \rangle$ and
$H_2 = (\langle \mathrm{dia}(-1, 1) \rangle \times \langle \mathrm{dia}(1, -1) \rangle)
\rtimes \langle a \rangle$ satisfy $H_1 \cong H_2$ and $P_1 = P_2 = \langle a \rangle$ yet
$L_1 \ne L_2$. -/
theorem not_sbgrps_of_M_without_cubefree :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (H₁ H₂ L₁ L₂ P₁ P₂ : Subgroup (GL (Fin 2) (ZMod 5))) (β₁ β₂ : ℕ),
      H₁ ≤ monomialSubgroup (ZMod 5) ∧ H₂ ≤ monomialSubgroup (ZMod 5) ∧
      IsImprimitiveGL2Subgroup H₁ ∧ IsImprimitiveGL2Subgroup H₂ ∧
      L₁ ≤ TauCeti.diagonalTorus (ZMod 5) 2 ∧ (L₁.subgroupOf H₁).Normal ∧
      P₁ ≤ H₁ ∧ Disjoint L₁ P₁ ∧ L₁ ⊔ P₁ = H₁ ∧
      IsCyclic P₁ ∧ (β₁ = 1 ∨ β₁ = 2) ∧ Nat.card P₁ = 2 ^ β₁ ∧
      L₂ ≤ TauCeti.diagonalTorus (ZMod 5) 2 ∧ (L₂.subgroupOf H₂).Normal ∧
      P₂ ≤ H₂ ∧ Disjoint L₂ P₂ ∧ L₂ ⊔ P₂ = H₂ ∧
      IsCyclic P₂ ∧ (β₂ = 1 ∨ β₂ = 2) ∧ Nat.card P₂ = 2 ^ β₂ ∧
      Nat.card H₁ = 8 ∧ Nat.card H₂ = 8 ∧
      Nonempty (H₁ ≃* H₂) ∧ P₁ = P₂ ∧ L₁ ≠ L₂ := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u₂ : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
  let u₃ : (ZMod 5)ˣ := u₂⁻¹
  let a := TauCeti.GL2WeylElement (ZMod 5)
  let L₁ := Subgroup.zpowers (dia u₂ u₃)
  let P₁ := Subgroup.zpowers a
  let H₁ := L₁ ⊔ P₁
  let L₂ := Subgroup.zpowers (dia (-1 : (ZMod 5)ˣ) 1) ⊔
    Subgroup.zpowers (dia (1 : (ZMod 5)ˣ) (-1))
  let P₂ := Subgroup.zpowers a
  let H₂ := L₂ ⊔ P₂
  have hu₂_ord : orderOf u₂ = 4 := zmod5_u2_ord
  have hu₃_ord : orderOf u₃ = 4 := by rw [orderOf_inv, hu₂_ord]
  have hord_dia23 : orderOf (dia u₂ u₃) = 4 := by rw [orderOf_dia, hu₂_ord, hu₃_ord, Nat.lcm_self]
  have hord_a : orderOf a = 2 :=
    orderOf_eq_prime (by rw [sq]; exact TauCeti.gl2WeylElement_mul_self (ZMod 5)) fun h1 ↦
      gl2WeylElement_notMem_diagonalTorus (ZMod 5) (by
        rw [← show a = TauCeti.GL2WeylElement (ZMod 5) from rfl, h1]
        exact (TauCeti.diagonalTorus (ZMod 5) 2).one_mem)
  have hL₁D : L₁ ≤ TauCeti.diagonalTorus (ZMod 5) 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus u₂ u₃)
  have hL₂D : L₂ ≤ TauCeti.diagonalTorus (ZMod 5) 2 :=
    sup_le (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _))
      (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _))
  have hH₁M : H₁ ≤ monomialSubgroup (ZMod 5) :=
    sup_le (hL₁D.trans (diagonalTorus_le_monomialSubgroup _))
      (Subgroup.zpowers_le.mpr (gl2WeylElement_mem_monomialSubgroup _))
  have hH₂M : H₂ ≤ monomialSubgroup (ZMod 5) :=
    sup_le (hL₂D.trans (diagonalTorus_le_monomialSubgroup _))
      (Subgroup.zpowers_le.mpr (gl2WeylElement_mem_monomialSubgroup _))
  have hdisj₁ : Disjoint L₁ P₁ := (disjoint_diagonalTorus_zpowers_weyl (ZMod 5)).mono_left hL₁D
  have hdisj₂ : Disjoint L₂ P₂ := (disjoint_diagonalTorus_zpowers_weyl (ZMod 5)).mono_left hL₂D
  have hL₁_norm : (L₁.subgroupOf H₁).Normal := normal_sup_zpowers_weyl L₁ fun x hx ↦ by
    have hsub : L₁ ≤ L₁.comap (MulAut.conj a).toMonoidHom := by
      dsimp only [L₁]
      simp only [Subgroup.zpowers_le, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      rw [show a = TauCeti.GL2WeylElement (ZMod 5) from rfl, weyl_mul_dia_mul_weyl_inv,
        show dia u₃ u₂ = (dia u₂ u₃)⁻¹ from by rw [dia_inv]; simp [u₃]]
      exact L₁.inv_mem (Subgroup.mem_zpowers _)
    exact hsub hx
  have hL₂_norm : (L₂.subgroupOf H₂).Normal := normal_sup_zpowers_weyl L₂ fun x hx ↦ by
    have hsub : L₂ ≤ L₂.comap (MulAut.conj a).toMonoidHom := by
      dsimp only [L₂]
      refine sup_le ?_ ?_ <;>
        simp only [Subgroup.zpowers_le, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply] <;>
        rw [show a = TauCeti.GL2WeylElement (ZMod 5) from rfl, weyl_mul_dia_mul_weyl_inv]
      · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    exact hsub hx
  have himp₁ : IsImprimitiveGL2Subgroup H₁ := isImprimitive_of_dia_weyl hH₁M
    (fun h ↦ zmod5_2_ne_3 (congrArg Units.val h))
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  have himp₂ : IsImprimitiveGL2Subgroup H₂ := isImprimitive_of_dia_weyl hH₂M
    (fun h ↦ zmod5_neg1_ne_one (congrArg Units.val h))
    (Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  have hcard_L₁ : Nat.card L₁ = 4 := by rw [Nat.card_zpowers, hord_dia23]
  have hcard_P₁ : Nat.card P₁ = 2 ^ 1 := by rw [Nat.card_zpowers, hord_a, pow_one]
  have hcard_H₁ : Nat.card H₁ = 8 := by
    rw [card_mul_of_normal_disjoint_sup le_sup_right hL₁_norm hdisj₁ rfl, hcard_L₁, hcard_P₁]
    norm_num
  have hneg1_ord : orderOf (-1 : (ZMod 5)ˣ) = 2 :=
    orderOf_eq_prime (by simp [sq]) (fun h1 ↦ zmod5_neg1_ne_one (congrArg Units.val h1))
  have hdisj_L₂ : Disjoint (Subgroup.zpowers (dia (-1 : (ZMod 5)ˣ) 1))
      (Subgroup.zpowers (dia (1 : (ZMod 5)ˣ) (-1))) := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hx1, hx2⟩
    obtain ⟨m₁, hm₁⟩ := Subgroup.mem_zpowers_iff.mp hx1
    obtain ⟨m₂, hm₂⟩ := Subgroup.mem_zpowers_iff.mp hx2
    rw [dia_zpow, _root_.one_zpow] at hm₁ hm₂
    rw [← hm₁, (dia_inj (hm₁.trans hm₂.symm)).1, dia_one_one]
    exact Subgroup.mem_bot.mpr rfl
  have hL₂a_norm : ((Subgroup.zpowers (dia (-1 : (ZMod 5)ˣ) 1)).subgroupOf L₂).Normal := by
    have _ := isMulCommutative_of_le_diagonalTorus hL₂D
    exact ⟨fun ⟨x, _⟩ hx ⟨y, _⟩ ↦ Subgroup.mem_subgroupOf.mpr (by
      have hc := congrArg Subtype.val (mul_comm' (⟨y, ‹_›⟩ : L₂) ⟨x, ‹_›⟩)
      change (y : GL (Fin 2) (ZMod 5)) * x = x * y at hc
      change (y : GL (Fin 2) (ZMod 5)) * x * y⁻¹ ∈ _
      rw [hc, mul_inv_cancel_right]; exact hx)⟩
  have hcard_L₂ : Nat.card L₂ = 4 := by
    have ha2 : Nat.card ↥(Subgroup.zpowers (dia (-1 : (ZMod 5)ˣ) 1)) = 2 := by
      rw [Nat.card_zpowers, orderOf_dia, hneg1_ord, orderOf_one, Nat.lcm_one_right]
    have hb2 : Nat.card ↥(Subgroup.zpowers (dia (1 : (ZMod 5)ˣ) (-1))) = 2 := by
      rw [Nat.card_zpowers, orderOf_dia, orderOf_one, hneg1_ord, Nat.lcm_one_left]
    rw [card_mul_of_normal_disjoint_sup le_sup_right hL₂a_norm hdisj_L₂ rfl, ha2, hb2]
  have hcard_H₂ : Nat.card H₂ = 8 := by
    rw [card_mul_of_normal_disjoint_sup le_sup_right hL₂_norm hdisj₂ rfl, hcard_L₂, hcard_P₁]
    norm_num
  have he₁ : Nonempty (DihedralGroup 4 ≃* H₁) := by
    let s₁ : H₁ := ⟨a, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
    let t₁ : H₁ := ⟨dia u₂ u₃ * a, H₁.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))⟩
    refine TauCeti.nonempty_dihedralGroup_mulEquiv (s := s₁) (t := t₁)
      (Subtype.ext (TauCeti.gl2WeylElement_mul_self (ZMod 5))) (Subtype.ext (by
        change (dia u₂ u₃ * a) * (dia u₂ u₃ * a) = 1
        rw [← sq, dia_mul_weyl_sq, show u₂ * u₃ = 1 from mul_inv_cancel u₂, ← dia_self,
          dia_one_one])) ?_ ?_ ?_ ?_
    · exact fun hs ↦ gl2WeylElement_notMem_diagonalTorus (ZMod 5) (by
        have hs' : a = 1 := congrArg Subtype.val hs
        rw [← show a = TauCeti.GL2WeylElement (ZMod 5) from rfl, hs']
        exact (TauCeti.diagonalTorus (ZMod 5) 2).one_mem)
    · intro ht; apply gl2WeylElement_notMem_diagonalTorus (ZMod 5)
      have heq : (dia u₂ u₃ * a : GL (Fin 2) (ZMod 5)) = 1 := congrArg Subtype.val ht
      have ha_eq : a = (dia u₂ u₃)⁻¹ := by
        calc a = (dia u₂ u₃)⁻¹ * (dia u₂ u₃ * a) := by group
          _ = (dia u₂ u₃)⁻¹ := by rw [heq, mul_one]
      rw [← show a = TauCeti.GL2WeylElement (ZMod 5) from rfl, ha_eq]
      exact (TauCeti.diagonalTorus (ZMod 5) 2).inv_mem (dia_mem_diagonalTorus u₂ u₃)
    · have hst : (s₁ * t₁ : H₁).1 = dia u₃ u₂ := by
        change a * (dia u₂ u₃ * a) = dia u₃ u₂; rw [← mul_assoc, weyl_mul_dia_mul_weyl]
      rw [Subgroup.orderOf_mk, hst, orderOf_dia, hu₃_ord, hu₂_ord, Nat.lcm_self]
    · rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      have hle : H₁ ≤ (Subgroup.closure ({s₁, t₁} : Set H₁)).map H₁.subtype := by
        refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
        · refine ⟨t₁ * s₁, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp)), ?_⟩
          change (dia u₂ u₃ * a) * a = dia u₂ u₃
          rw [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
        · exact ⟨s₁, Subgroup.subset_closure (by simp), rfl⟩
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hle hx)
      exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  have he₂ : Nonempty (DihedralGroup 4 ≃* H₂) := by
    let s₂ : H₂ := ⟨dia (-1 : (ZMod 5)ˣ) 1,
      Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))⟩
    let t₂ : H₂ := ⟨a, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
    refine TauCeti.nonempty_dihedralGroup_mulEquiv (s := s₂) (t := t₂) (Subtype.ext (by
        change dia (-1 : (ZMod 5)ˣ) 1 * dia (-1 : (ZMod 5)ˣ) 1 = 1
        rw [← sq, dia_pow, show (-1 : (ZMod 5)ˣ) ^ 2 = 1 by simp, one_pow, dia_one_one]))
      (Subtype.ext (TauCeti.gl2WeylElement_mul_self (ZMod 5))) ?_ ?_ ?_ ?_
    · exact fun hs ↦ zmod5_neg1_ne_one
        (congrArg Units.val (dia_inj ((congrArg Subtype.val hs).trans dia_one_one.symm)).1)
    · exact fun ht ↦ gl2WeylElement_notMem_diagonalTorus (ZMod 5) (by
        have ht' : a = 1 := congrArg Subtype.val ht
        rw [← show a = TauCeti.GL2WeylElement (ZMod 5) from rfl, ht']
        exact (TauCeti.diagonalTorus (ZMod 5) 2).one_mem)
    · rw [Subgroup.orderOf_mk]; change orderOf (dia (-1 : (ZMod 5)ˣ) 1 * a) = 4
      have hsq : (dia (-1 : (ZMod 5)ˣ) 1 * a) ^ 2 =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 5)ˣ) := by
        rw [dia_mul_weyl_sq, mul_one]
      have hne2 : (dia (-1 : (ZMod 5)ˣ) 1 * a) ^ 2 ≠ 1 := fun heq ↦ by
        rw [hsq, ← dia_self, ← dia_one_one] at heq
        exact zmod5_neg1_ne_one (congrArg Units.val (dia_inj heq).1)
      have h4 : (dia (-1 : (ZMod 5)ˣ) 1 * a) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, ← map_pow, ← dia_self]
        simp [dia_one_one]
      obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (orderOf_dvd_iff_pow_eq_one.mpr h4 : orderOf (dia (-1 : (ZMod 5)ˣ) 1 * a) ∣ 2 ^ 2)
      have hj_gt1 : 1 < j := by
        by_contra hj_le
        exact hne2 (orderOf_dvd_iff_pow_eq_one.mp
          (by rw [hj, ← pow_one 2]; exact pow_dvd_pow 2 (by omega)))
      rw [hj, show j = 2 by omega]; norm_num
    · rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      have hle : H₂ ≤ (Subgroup.closure ({s₂, t₂} : Set H₂)).map H₂.subtype := by
        refine sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
          (Subgroup.zpowers_le.mpr ?_)
        · exact ⟨s₂, Subgroup.subset_closure (by simp), rfl⟩
        · refine ⟨t₂ * s₂ * t₂, Subgroup.mul_mem _ (Subgroup.mul_mem _
            (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
            (Subgroup.subset_closure (by simp)), ?_⟩
          change a * dia (-1 : (ZMod 5)ˣ) 1 * a = dia 1 (-1)
          exact weyl_mul_dia_mul_weyl _ _
        · exact ⟨t₂, Subgroup.subset_closure (by simp), rfl⟩
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hle hx)
      exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  have hL_ne : L₁ ≠ L₂ := by
    intro heq
    have hmem : dia u₂ u₃ ∈ L₂ := heq ▸ Subgroup.mem_zpowers _
    have _ := isMulCommutative_of_le_diagonalTorus (F := ZMod 5)
      (le_refl (TauCeti.diagonalTorus (ZMod 5) 2))
    let sqSub : Subgroup (GL (Fin 2) (ZMod 5)) :=
      { carrier := { g | g ∈ TauCeti.diagonalTorus (ZMod 5) 2 ∧ g ^ 2 = 1 }
        one_mem' := ⟨(TauCeti.diagonalTorus (ZMod 5) 2).one_mem, one_pow 2⟩
        mul_mem' := fun {x y} ⟨hxD, hx2⟩ ⟨hyD, hy2⟩ ↦ by
          refine ⟨(TauCeti.diagonalTorus (ZMod 5) 2).mul_mem hxD hyD, ?_⟩
          have hc : Commute x y := congrArg Subtype.val
            (mul_comm' (⟨x, hxD⟩ : TauCeti.diagonalTorus (ZMod 5) 2) ⟨y, hyD⟩)
          rw [hc.mul_pow, hx2, hy2, mul_one]
        inv_mem' := fun {x} ⟨hxD, hx2⟩ ↦
          ⟨(TauCeti.diagonalTorus (ZMod 5) 2).inv_mem hxD, by rw [inv_pow, hx2, inv_one]⟩ }
    have hL₂_le : L₂ ≤ sqSub := sup_le
      (Subgroup.zpowers_le.mpr ⟨dia_mem_diagonalTorus _ _, by simp [dia_pow, dia_one_one]⟩)
      (Subgroup.zpowers_le.mpr ⟨dia_mem_diagonalTorus _ _, by simp [dia_pow, dia_one_one]⟩)
    have hsq1 : dia (u₂ ^ 2) (u₃ ^ 2) = dia 1 1 := by
      simpa [dia_pow, dia_one_one] using (hL₂_le hmem).2
    exact zmod5_4_ne_1 (congrArg Units.val (dia_inj hsq1).1)
  exact ⟨H₁, H₂, L₁, L₂, P₁, P₂, 1, 1, hH₁M, hH₂M, himp₁, himp₂, hL₁D, hL₁_norm, le_sup_right,
    hdisj₁, rfl, inferInstance, Or.inl rfl, hcard_P₁, hL₂D, hL₂_norm, le_sup_right, hdisj₂, rfl,
    inferInstance, Or.inl rfl, hcard_P₁, hcard_H₁, hcard_H₂, ⟨he₁.some.symm.trans he₂.some⟩,
    rfl, hL_ne⟩

/-- **Theorem (`conjgcy_clases_of_imprmtve_sbgrps`)**: Let $H \le M(2, q)$ be a cube-free
imprimitive $p'$-subgroup of order $m$. Then $N_{\mathrm{imp}}(m, H) = 1$, i.e., all imprimitive
subgroups of $\mathrm{GL}(2, q)$ of order $m$ isomorphic to $H$ form a single conjugacy class. -/
theorem conjgcy_clases_of_imprmtve_sbgrps {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHM : H ≤ monomialSubgroup F)
    (himp : IsImprimitiveGL2Subgroup H) {m : ℕ} (hm : Nat.card H = m)
    (hcube : Nat.Cubefree m) (hcop : (ringChar F).Coprime m) :
    numImpClasses F m H = 1 := by
  rw [numImpClasses_def]
  refine numConjClasses_eq_one_of_forall_conj himp hm ?_
  intro K hKimp hKm ⟨eKH⟩
  have hH_cube : Nat.Cubefree (Nat.card H) := hm ▸ hcube
  obtain ⟨L, P, β, hβ, hLD, hLnorm, hPH, _, hPcyc, hPcard, hdisj, hsup⟩ :=
    imprimitive_decomp_of_le_monomialSubgroup hHM himp hH_cube
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension F
  have hH_solv : Group.IsSolvable H := isSolvable_of_le_monomialSubgroup hHM
  have hK_solv : Group.IsSolvable K := eKH.isSolvable_congr.mpr hH_solv
  have hK_cube : Nat.Cubefree (Nat.card K) := hKm ▸ hcube
  have hK_cop : (ringChar F).Coprime (Nat.card K) := hKm ▸ hcop
  obtain ⟨C, L₁, P₁, β₁, hCM, hβ₁, hL₁D, hL₁norm, hP₁H, _, hP₁cyc, hP₁card, hdisj₁, hsup₁⟩ :=
    (strctre_of_cbe_fre_sbgrps_of_GL (E := E) hK_solv hK_cube hK_cop).2.1 hKimp
  let H₁ := MulAut.conj C • K
  have hH₁_imp : IsImprimitiveGL2Subgroup H₁ :=
    (isImprimitiveGL2Subgroup_conj_smul_iff C K).mpr hKimp
  let eKH₁ : K ≃* H₁ :=
    (MulDistribMulAction.toMulEquiv (GL (Fin 2) F) (MulAut.conj C)).subgroupMap K
  have hHH₁ : Nonempty (H ≃* H₁) := ⟨eKH.symm.trans eKH₁⟩
  obtain ⟨hL_eq, hP_equiv⟩ := (sbgrps_of_M hHM hCM himp hH₁_imp hH_cube hLD hLnorm hPH hdisj hsup
    hPcyc hβ hPcard hL₁D hL₁norm hP₁H hdisj₁ hsup₁ hP₁cyc hβ₁ hP₁card).mp hHH₁
  obtain ⟨d, _, hd_conj⟩ := exists_conj_diagonalTorus_eq_of_decomp_eq hHM hCM himp hH₁_imp hLD hL₁D
    hPH hP₁H hsup hsup₁ hPcyc hP₁cyc hβ hPcard hL_eq hP_equiv
  refine ⟨C⁻¹ * d, ?_⟩
  rw [map_mul, mul_smul, hd_conj, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

end MainTheorems

end Papers.arxiv_2409_08571
