module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.Basic
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Subgroup Isolators and Lattice Index Asymptotics

Formalization of the isolator finiteness property, Lemma 5.2, and
Theorem 5.3 from Section 5 of Dekimpe and Lathouwers,
*The twisted conjugacy growth of virtually abelian groups* (`arXiv:2401.05046`), in Lean with
standard axioms.

## Main declarations

- **Isolator subgroups and quotient finiteness**: `addIsolator`, `addIsolator_def`,
  `mem_addIsolator_iff`, `le_addIsolator`, `addIsolator_ofSubgroup_eq_isolator`,
  `isolator_toAddSubgroup_eq_addIsolator`, `addIsolator_toSubgroup_eq_isolator`,
  `finite_quotient_addIsolator`, `finite_quotient_isolator`.
- **Basis-element order lower bound**:
  `le_card_isolator_quotient_mul_of_mem_span_add_nsmul`,
  `le_card_isolator_quotient_mul_of_mem_zpowers_mul_pow`.
- **Subgroup index asymptotics**:
  `bigThetaNat_relIndex_addSubgroup_sup_nsmul`, `bigThetaNat_index_addSubgroup_sup_nsmul`,
  `bigThetaNat_index_addSubgroup_sup_nsmul_rank`, `bigThetaNat_index_intPi_sup_nsmul`,
  `bigThetaNat_index_subgroup_sup_pow`, `bigThetaNat_index_subgroup_sup_pow_rank`.

## Source correspondence

- `main.tex` (Section 5, lines 579–612):
  - Isolator subgroup $\sqrt{H}$ and finiteness of $\sqrt{H}/H$: `addIsolator`,
    `addIsolator_ofSubgroup_eq_isolator`, `finite_quotient_addIsolator`,
    `finite_quotient_isolator`.
  - `\label{lem:order v_r}`:
    `le_card_isolator_quotient_mul_of_mem_span_add_nsmul`,
    `le_card_isolator_quotient_mul_of_mem_zpowers_mul_pow`.
  - `\label{thm:index subgroup Z^n}`:
    `bigThetaNat_relIndex_addSubgroup_sup_nsmul`, `bigThetaNat_index_addSubgroup_sup_nsmul`,
    `bigThetaNat_index_intPi_sup_nsmul`, `bigThetaNat_index_subgroup_sup_pow`,
    `bigThetaNat_index_subgroup_sup_pow_rank`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05046

/-! ### Isolator Subgroup and Finiteness of $\sqrt{H}/H$ -/

section Isolator

/-- The isolator subgroup $\sqrt{H} = \{z \in M \mid \exists m > 0,\, m \cdot z \in H\}$ of an
additive subgroup `H ≤ M`. -/
def addIsolator {M : Type*} [AddCommGroup M] (H : AddSubgroup M) : AddSubgroup M where
  carrier := {z : M | ∃ m : ℕ, 0 < m ∧ m • z ∈ H}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' {x y} := fun ⟨m, hm, hxm⟩ ⟨n, hn, hyn⟩ ↦
    ⟨m * n, Nat.mul_pos hm hn, by
      rw [nsmul_add]
      exact H.add_mem
        (by rw [mul_nsmul]; exact H.nsmul_mem hxm n)
        (by rw [mul_comm, mul_nsmul]; exact H.nsmul_mem hyn m)⟩
  neg_mem' {x} := fun ⟨m, hm, hxm⟩ ↦ ⟨m, hm, by simpa using H.neg_mem hxm⟩

/-- Definitional carrier equation for `addIsolator`. -/
theorem addIsolator_def {M : Type*} [AddCommGroup M] (H : AddSubgroup M) :
    (addIsolator H : Set M) = {z : M | ∃ m : ℕ, 0 < m ∧ m • z ∈ H} := rfl

/-- Membership characterization for `addIsolator`. -/
@[simp, grind =] theorem mem_addIsolator_iff {M : Type*} [AddCommGroup M]
    {H : AddSubgroup M} {z : M} :
    z ∈ addIsolator H ↔ ∃ m : ℕ, 0 < m ∧ m • z ∈ H := Iff.rfl

/-- Every additive subgroup is contained in its isolator. -/
theorem le_addIsolator {M : Type*} [AddCommGroup M] (H : AddSubgroup M) :
    H ≤ addIsolator H := fun _ hz ↦ ⟨1, Nat.one_pos, by simpa using hz⟩

/-- Monotonicity of `addIsolator` under subgroup inclusion. -/
@[gcongr] theorem addIsolator_mono {M : Type*} [AddCommGroup M] {H K : AddSubgroup M}
    (hHK : H ≤ K) : addIsolator H ≤ addIsolator K := fun _ ⟨m, hm, hxm⟩ ↦ ⟨m, hm, hHK hxm⟩

/-- Idempotence of `addIsolator`. -/
@[simp] theorem addIsolator_idem {M : Type*} [AddCommGroup M] (H : AddSubgroup M) :
    addIsolator (addIsolator H) = addIsolator H := by
  refine le_antisymm (fun z ⟨m, hm, ⟨n, hn, hmn⟩⟩ ↦ ⟨m * n, Nat.mul_pos hm hn, ?_⟩)
    (le_addIsolator _)
  rwa [mul_nsmul]

/-- The additive isolator of `H.toAddSubgroup` corresponds to `H.isolator` in an abelian group. -/
theorem addIsolator_ofSubgroup_eq_isolator {N : Type*} [CommGroup N] (H : Subgroup N) :
    (addIsolator H.toAddSubgroup).toSubgroup' = H.isolator := by
  ext g
  rw [AddSubgroup.mem_toSubgroup', mem_addIsolator_iff, Subgroup.mem_isolator_iff_exists_pow_mem]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ Iff.rfl

/-- `H.isolator.toAddSubgroup` coincides with `addIsolator H.toAddSubgroup` in an abelian group. -/
theorem isolator_toAddSubgroup_eq_addIsolator {N : Type*} [CommGroup N] (H : Subgroup N) :
    H.isolator.toAddSubgroup = addIsolator H.toAddSubgroup :=
  Subgroup.toAddSubgroup.symm.injective (addIsolator_ofSubgroup_eq_isolator H).symm

/-- `(addIsolator H).toSubgroup` coincides with `H.toSubgroup.isolator` in an additive abelian
group. -/
theorem addIsolator_toSubgroup_eq_isolator {M : Type*} [AddCommGroup M] (H : AddSubgroup M) :
    (addIsolator H).toSubgroup = H.toSubgroup.isolator := by
  ext x
  rw [Multiplicative.mem_toSubgroup, mem_addIsolator_iff, Subgroup.mem_isolator_iff_exists_pow_mem]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ Iff.rfl

/-- Every additive subgroup of a finite-rank free `ℤ`-module admits a `ℤ`-basis indexed by its
`ℤ`-rank. -/
theorem exists_basis_toIntSubmodule {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (H : AddSubgroup M) :
    Nonempty (Module.Basis (Fin (Module.finrank ℤ H.toIntSubmodule)) ℤ H.toIntSubmodule) := by
  obtain ⟨r, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Module.finBasis ℤ M) H.toIntSubmodule
  have hr : r = Module.finrank ℤ H.toIntSubmodule := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact ⟨b.reindex (finCongr hr)⟩

private def quotientToIntSubmoduleEquiv {M : Type*} [AddCommGroup M] (H I : AddSubgroup M) :
    (↥I.toIntSubmodule ⧸ H.toIntSubmodule.comap I.toIntSubmodule.subtype) ≃+
      (I ⧸ H.addSubgroupOf I) :=
  let e : ↥I.toIntSubmodule ≃+ I :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  QuotientAddGroup.congr
    (H.toIntSubmodule.comap I.toIntSubmodule.subtype).toAddSubgroup
    (H.addSubgroupOf I) e (by
      ext ⟨x, hx⟩
      exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun h ↦ ⟨e.symm ⟨x, hx⟩, h, rfl⟩⟩)

/-- In a finite-rank free `ℤ`-module, the isolator quotient $\sqrt{H}/H$ is finite for every
additive subgroup `H`. -/
theorem finite_quotient_addIsolator {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (H : AddSubgroup M) :
    Finite (addIsolator H ⧸ H.addSubgroupOf (addIsolator H)) := by
  classical
  let I := addIsolator H
  obtain ⟨bI⟩ := exists_basis_toIntSubmodule I
  have hfree : Module.Free ℤ I.toIntSubmodule := Module.Free.of_basis bI
  have hfin : Module.Finite ℤ I.toIntSubmodule := Module.Finite.of_basis bI
  let N : Submodule ℤ I.toIntSubmodule := H.toIntSubmodule.comap I.toIntSubmodule.subtype
  choose m hm_pos hm_mem using fun i : Fin (Module.finrank ℤ I.toIntSubmodule) ↦
    mem_addIsolator_iff.mp (bI i).2
  let M₀ : ℕ := ∏ i : Fin (Module.finrank ℤ I.toIntSubmodule), m i
  have hM₀_pos : 0 < M₀ := Finset.prod_pos fun i _ ↦ hm_pos i
  have hm_basis : ∀ i, (M₀ : ℤ) • bI i ∈ N := fun i ↦ by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    change ((M₀ : ℤ) • bI i : M) ∈ H
    rw [natCast_zsmul]
    rw [show M₀ = m i * q from hq, mul_nsmul]
    exact H.nsmul_mem (hm_mem i) q
  have hm_all : ∀ x : I.toIntSubmodule, (M₀ : ℤ) • x ∈ N := fun x ↦ by
    rw [← bI.sum_repr x, Finset.smul_sum]
    refine N.sum_mem fun i _ ↦ ?_
    rw [smul_comm]
    exact N.smul_mem (bI.repr x i) (hm_basis i)
  have hinj : Function.Injective
      ((LinearMap.lsmul ℤ I.toIntSubmodule (M₀ : ℤ)).codRestrict N hm_all) :=
    (LinearMap.lsmul_injective (Int.natCast_ne_zero.mpr hM₀_pos.ne')).codRestrict _
  have hrank : Module.finrank ℤ N = Module.finrank ℤ I.toIntSubmodule :=
    le_antisymm N.finrank_le (LinearMap.finrank_le_finrank_of_injective hinj)
  have hquot : Finite (↥I.toIntSubmodule ⧸ N) := (Submodule.finiteQuotient_iff N).mpr hrank
  exact Finite.of_equiv _ (quotientToIntSubmoduleEquiv H I).toEquiv

/-- In a finite-rank free `ℤ`-module, `Nat.card (addIsolator H ⧸ H.addSubgroupOf (addIsolator H))`
is positive. -/
theorem card_quotient_addIsolator_pos {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (H : AddSubgroup M) :
    0 < Nat.card (addIsolator H ⧸ H.addSubgroupOf (addIsolator H)) :=
  let _ := finite_quotient_addIsolator H
  Nat.card_pos

private lemma exists_additiveLinearEquiv_intPi {N : Type*} [CommGroup N]
    [IsMulTorsionFree N] [Group.FG N] :
    ∃ m : ℕ, Nonempty (Additive N ≃ₗ[ℤ] (Fin m → ℤ)) := by
  obtain ⟨_, s, _, hs⟩ := Group.fg_iff'.mp ‹Group.FG N›
  obtain ⟨m, _, ⟨e⟩⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree hs
  exact ⟨m, ⟨((MulEquiv.toAdditive e).trans (AddEquiv.additiveMultiplicative _)).toIntLinearEquiv⟩⟩

private lemma free_additive_of_fg_of_isMulTorsionFree {N : Type*} [CommGroup N]
    [IsMulTorsionFree N] [Group.FG N] : Module.Free ℤ (Additive N) := by
  obtain ⟨_, ⟨e⟩⟩ := exists_additiveLinearEquiv_intPi (N := N)
  exact Module.Free.of_equiv e.symm

private lemma finite_additive_of_fg_of_isMulTorsionFree {N : Type*} [CommGroup N]
    [IsMulTorsionFree N] [Group.FG N] : Module.Finite ℤ (Additive N) := by
  obtain ⟨_, ⟨e⟩⟩ := exists_additiveLinearEquiv_intPi (N := N)
  exact Module.Finite.equiv e.symm

private def quotientSubgroupOfEquivToAddSubgroup {N : Type*} [CommGroup N]
    (H K : Subgroup N) :
    (K ⧸ H.subgroupOf K) ≃
      (K.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf K.toAddSubgroup) :=
  let e : Additive K ≃+ K.toAddSubgroup :=
    { toFun := fun x ↦ ⟨Additive.ofMul (Additive.toMul x).1, (Additive.toMul x).2⟩
      invFun := fun y ↦ Additive.ofMul ⟨Additive.toMul y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e1 : (K ⧸ H.subgroupOf K) ≃ (Additive K ⧸ (H.subgroupOf K).toAddSubgroup) :=
    Quotient.congr (Additive.ofMul : K ≃ Additive K) fun x y ↦ by
      simp only [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
      rfl
  e1.trans (QuotientAddGroup.congr (H.subgroupOf K).toAddSubgroup
    (H.toAddSubgroup.addSubgroupOf K.toAddSubgroup) e (by
      ext ⟨x, hx⟩
      exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun h ↦ ⟨e.symm ⟨x, hx⟩, h, rfl⟩⟩)).toEquiv

/-- Cardinality of `H.isolator / H` equals that of `addIsolator H.toAddSubgroup / H.toAddSubgroup`.
-/
theorem card_quotient_isolator_eq_addIsolator {N : Type*} [CommGroup N] (H : Subgroup N) :
    Nat.card (H.isolator ⧸ H.subgroupOf H.isolator) =
      Nat.card (addIsolator H.toAddSubgroup ⧸
        H.toAddSubgroup.addSubgroupOf (addIsolator H.toAddSubgroup)) := by
  have heq := isolator_toAddSubgroup_eq_addIsolator H
  refine Nat.card_congr ((quotientSubgroupOfEquivToAddSubgroup H H.isolator).trans ?_)
  exact Equiv.cast (by rw [heq])

/-- In a finitely generated torsion-free abelian group `N`, the isolator quotient `H.isolator ⧸ H`
is finite for every subgroup `H ≤ N`. -/
theorem finite_quotient_isolator {N : Type*} [CommGroup N]
    [IsMulTorsionFree N] [Group.FG N] (H : Subgroup N) :
    Finite (H.isolator ⧸ H.subgroupOf H.isolator) := by
  have _ := free_additive_of_fg_of_isMulTorsionFree (N := N)
  have _ := finite_additive_of_fg_of_isMulTorsionFree (N := N)
  have _ := finite_quotient_addIsolator H.toAddSubgroup
  have heq := isolator_toAddSubgroup_eq_addIsolator H
  let eCast : (H.isolator.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf H.isolator.toAddSubgroup) ≃
      (addIsolator H.toAddSubgroup ⧸
        H.toAddSubgroup.addSubgroupOf (addIsolator H.toAddSubgroup)) :=
    Equiv.cast (by rw [heq])
  exact Finite.of_equiv _ ((quotientSubgroupOfEquivToAddSubgroup H H.isolator).trans eCast).symm

/-- In a finitely generated torsion-free abelian group `N`, `Nat.card (H.isolator ⧸ H)` is
positive. -/
theorem card_quotient_isolator_pos {N : Type*} [CommGroup N]
    [IsMulTorsionFree N] [Group.FG N] (H : Subgroup N) :
    0 < Nat.card (H.isolator ⧸ H.subgroupOf H.isolator) :=
  let _ := finite_quotient_isolator H
  Nat.card_pos

end Isolator

/-! ### Basis-Element Order Lower Bound -/

section Lemma52

/-- Given a nonzero additive subgroup `H` of a finite-rank free `ℤ`-module `M` with `ℤ`-basis
`b` of length `r = rank(H) > 0`, if `l • v_last` lies in `⟨v_1, ..., v_{r-1}⟩ + k • M` for
positive integers `k, l`, then `k ≤ |\sqrt{H}/H| * l`. -/
theorem le_card_isolator_quotient_mul_of_mem_span_add_nsmul
    {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {H : AddSubgroup M} (hr : 0 < Module.finrank ℤ H.toIntSubmodule)
    (b : Module.Basis (Fin (Module.finrank ℤ H.toIntSubmodule)) ℤ H.toIntSubmodule)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hmem : l • (b ⟨Module.finrank ℤ H.toIntSubmodule - 1,
        Nat.sub_lt hr zero_lt_one⟩ : M) ∈
      (Submodule.span ℤ (Set.range fun i : Fin (Module.finrank ℤ H.toIntSubmodule - 1) ↦
        (b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : M))).toAddSubgroup ⊔
        (nsmulAddMonoidHom (α := M) k).range) :
    k ≤ Nat.card (addIsolator H ⧸ H.addSubgroupOf (addIsolator H)) * l := by
  let r := Module.finrank ℤ H.toIntSubmodule
  let iLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  let Sprev : Submodule ℤ H.toIntSubmodule :=
    Submodule.span ℤ (Set.range fun i : Fin (r - 1) ↦
      b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)
  have hSprev_map : Sprev.map H.toIntSubmodule.subtype =
      Submodule.span ℤ (Set.range fun i : Fin (r - 1) ↦
        (b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : M)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨w, hw, y, ⟨z, rfl⟩, hwy⟩ := AddSubgroup.mem_sup.mp hmem
  have hw_map : w ∈ Sprev.map H.toIntSubmodule.subtype := by
    rw [hSprev_map]
    exact hw
  obtain ⟨wH, hwH_mem, hwH_coe⟩ := Submodule.mem_map.mp hw_map
  have hwH_coord : b.coord iLast wH = 0 := by
    have hle : Sprev ≤ LinearMap.ker (b.coord iLast) := Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (Fin.ext_iff.ne.mpr (Nat.ne_of_gt i.isLt))
    exact LinearMap.mem_ker.mp (hle hwH_mem)
  have hkz : k • z ∈ H := by
    have hsub : k • z = l • (b iLast : M) - w := eq_sub_of_add_eq' hwy
    rw [hsub]
    exact H.sub_mem (H.nsmul_mem (b iLast).2 l) (hwH_coe ▸ wH.2)
  let I := addIsolator H
  let zI : I := ⟨z, ⟨k, hk, hkz⟩⟩
  let q : I ⧸ H.addSubgroupOf I := (zI : I ⧸ H.addSubgroupOf I)
  let d : ℕ := addOrderOf q
  let C : ℕ := Nat.card (I ⧸ H.addSubgroupOf I)
  have _ : Finite (I ⧸ H.addSubgroupOf I) := finite_quotient_addIsolator H
  have hC_pos : 0 < C := Nat.card_pos
  have hd_dvd_C : d ∣ C := addOrderOf_dvd_natCard q
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_C hC_pos
  have hd_le_C : d ≤ C := Nat.le_of_dvd hC_pos hd_dvd_C
  have hd_dvd_k : d ∣ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr <| by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hkz
  have hdz : d • z ∈ H := by
    have hdq : d • q = 0 := addOrderOf_nsmul_eq_zero q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hdq
    exact hdq
  let dzH : H.toIntSubmodule := ⟨d • z, hdz⟩
  let m : ℕ := k / d
  have hdm : d * m = k := Nat.mul_div_cancel' hd_dvd_k
  have heq_H : wH + (m : ℤ) • dzH = (l : ℤ) • b iLast := Subtype.ext <| by
    simp only [Submodule.coe_add, SetLike.val_smul]
    rw [show (wH : M) = w from hwH_coe, natCast_zsmul, natCast_zsmul]
    change w + m • (d • z) = l • (b iLast : M)
    rw [← mul_nsmul, hdm]
    simpa only [nsmulAddMonoidHom_apply] using hwy
  have hcoord : (m : ℤ) * b.coord iLast dzH = (l : ℤ) := by
    have h := congrArg (b.coord iLast) heq_H
    have hb_self : b.coord iLast (b iLast) = 1 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp only [map_add, hwH_coord, zero_add, map_smul, smul_eq_mul, hb_self, mul_one] at h
    exact h
  have hm_le_l : m ≤ l := by
    have hμ_pos : (0 : ℤ) < b.coord iLast dzH := by
      by_contra hle
      push Not at hle
      have hmul : (m : ℤ) * b.coord iLast dzH ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hle
      have hl_pos : (0 : ℤ) < (l : ℤ) := Int.natCast_pos.mpr hl
      omega
    have hle_z : (m : ℤ) ≤ (l : ℤ) := by
      calc (m : ℤ) = (m : ℤ) * 1 := (mul_one _).symm
        _ ≤ (m : ℤ) * b.coord iLast dzH :=
          mul_le_mul_of_nonneg_left hμ_pos (Int.natCast_nonneg m)
        _ = (l : ℤ) := hcoord
    exact Int.ofNat_le.mp hle_z
  calc k = d * m := hdm.symm
    _ ≤ C * l := Nat.mul_le_mul hd_le_C hm_le_l

/-- Specialization of `le_card_isolator_quotient_mul_of_mem_span_add_nsmul` to subgroups of rank
`1`. -/
theorem le_card_isolator_quotient_mul_of_mem_nsmul_of_finrank_eq_one
    {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {H : AddSubgroup M} (hr : Module.finrank ℤ H.toIntSubmodule = 1)
    (b : Module.Basis (Fin 1) ℤ H.toIntSubmodule)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hmem : l • (b 0 : M) ∈ (nsmulAddMonoidHom (α := M) k).range) :
    k ≤ Nat.card (addIsolator H ⧸ H.addSubgroupOf (addIsolator H)) * l := by
  have hr_pos : 0 < Module.finrank ℤ H.toIntSubmodule := hr ▸ zero_lt_one
  let b' := b.reindex (finCongr hr.symm)
  have hmem' : l • (b' ⟨Module.finrank ℤ H.toIntSubmodule - 1,
      Nat.sub_lt hr_pos zero_lt_one⟩ : M) ∈
      (Submodule.span ℤ (Set.range fun i : Fin (Module.finrank ℤ H.toIntSubmodule - 1) ↦
        (b' ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : M))).toAddSubgroup ⊔
        (nsmulAddMonoidHom (α := M) k).range := by
    have hsp : (Submodule.span ℤ (Set.range fun i : Fin (Module.finrank ℤ H.toIntSubmodule - 1) ↦
        (b' ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : M))).toAddSubgroup = ⊥ := by
      have hemp : (Set.range fun i : Fin (Module.finrank ℤ H.toIntSubmodule - 1) ↦
          (b' ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : M)) = ∅ := by
        ext x
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i
        have := i.isLt
        omega
      rw [hemp, Submodule.span_empty, Submodule.bot_toAddSubgroup]
    rw [hsp, bot_sup_eq]
    convert hmem using 2
    simp [b', hr]
  exact le_card_isolator_quotient_mul_of_mem_span_add_nsmul hr_pos b' hk hl hmem'

private def additiveSubgroupEquivToIntSubmodule {N : Type*} [CommGroup N] (H : Subgroup N) :
    Additive H ≃ₗ[ℤ] H.toAddSubgroup.toIntSubmodule :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun x ↦ ⟨Additive.ofMul (Additive.toMul x).1, (Additive.toMul x).2⟩
      invFun := fun y ↦ Additive.ofMul ⟨Additive.toMul y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Rank of `Additive H` equals rank of `H.toAddSubgroup.toIntSubmodule`. -/
theorem finrank_additive_subgroup_eq {N : Type*} [CommGroup N] (H : Subgroup N) :
    Module.finrank ℤ (Additive H) = Module.finrank ℤ H.toAddSubgroup.toIntSubmodule :=
  (additiveSubgroupEquivToIntSubmodule H).finrank_eq

/-- Multiplicative basis-element order bound in a finitely generated torsion-free abelian group
`N`. -/
theorem le_card_isolator_quotient_mul_of_mem_zpowers_mul_pow
    {N : Type*} [CommGroup N] [IsMulTorsionFree N] [Group.FG N]
    {H : Subgroup N} (hr : 0 < Module.finrank ℤ (Additive H))
    (b : Module.Basis (Fin (Module.finrank ℤ (Additive H))) ℤ (Additive H))
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hmem : (Additive.toMul (b ⟨Module.finrank ℤ (Additive H) - 1,
        Nat.sub_lt hr zero_lt_one⟩)).1 ^ l ∈
      Subgroup.closure (Set.range fun i : Fin (Module.finrank ℤ (Additive H) - 1) ↦
        (Additive.toMul (b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)).1) ⊔
        (powMonoidHom (α := N) k).range) :
    k ≤ Nat.card (H.isolator ⧸ H.subgroupOf H.isolator) * l := by
  have _ := free_additive_of_fg_of_isMulTorsionFree (N := N)
  have _ := finite_additive_of_fg_of_isMulTorsionFree (N := N)
  have hr_eq : Module.finrank ℤ (Additive H) = Module.finrank ℤ H.toAddSubgroup.toIntSubmodule :=
    finrank_additive_subgroup_eq H
  have hr' : 0 < Module.finrank ℤ H.toAddSubgroup.toIntSubmodule := hr_eq ▸ hr
  let b' : Module.Basis (Fin (Module.finrank ℤ H.toAddSubgroup.toIntSubmodule)) ℤ
      H.toAddSubgroup.toIntSubmodule :=
    (b.map (additiveSubgroupEquivToIntSubmodule H)).reindex (finCongr hr_eq)
  have hmem_add : Additive.ofMul ((Additive.toMul (b ⟨Module.finrank ℤ (Additive H) - 1,
      Nat.sub_lt hr zero_lt_one⟩)).1 ^ l) ∈
      (Subgroup.closure (Set.range fun i : Fin (Module.finrank ℤ (Additive H) - 1) ↦
        (Additive.toMul (b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)).1)).toAddSubgroup ⊔
        ((powMonoidHom (α := N) k).range).toAddSubgroup := by
    rw [← Subgroup.toAddSubgroup.map_sup]
    exact hmem
  have hmem' : l • (b' ⟨Module.finrank ℤ H.toAddSubgroup.toIntSubmodule - 1,
      Nat.sub_lt hr' zero_lt_one⟩ : Additive N) ∈
      (Submodule.span ℤ (Set.range fun i :
          Fin (Module.finrank ℤ H.toAddSubgroup.toIntSubmodule - 1) ↦
        (b' ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : Additive N))).toAddSubgroup ⊔
        (nsmulAddMonoidHom (α := Additive N) k).range := by
    have hpow_range : ((powMonoidHom (α := N) k).range).toAddSubgroup =
        (nsmulAddMonoidHom (α := Additive N) k).range := by
      ext x
      rw [Additive.mem_toAddSubgroup, MonoidHom.mem_range, AddMonoidHom.mem_range]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, by
          change k • Additive.ofMul y = x; rw [← ofMul_pow]; exact hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨Additive.toMul y, by
          change (Additive.toMul y) ^ k = Additive.toMul x; rw [← toMul_nsmul]; exact hy⟩⟩
    have hcl : (Subgroup.closure (Set.range fun i : Fin (Module.finrank ℤ (Additive H) - 1) ↦
        (Additive.toMul (b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)).1)).toAddSubgroup =
        (Submodule.span ℤ (Set.range fun i :
          Fin (Module.finrank ℤ H.toAddSubgroup.toIntSubmodule - 1) ↦
          (b' ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : Additive N))).toAddSubgroup := by
      rw [Subgroup.toAddSubgroup_closure,
        ← AddSubgroup.toIntSubmodule_toAddSubgroup (AddSubgroup.closure _),
        AddSubgroup.toIntSubmodule_closure]
      refine congrArg Submodule.toAddSubgroup (congrArg (Submodule.span ℤ) ?_)
      ext x
      simp only [Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨⟨i.1, Nat.lt_of_lt_of_eq i.isLt (congrArg (· - 1) hr_eq)⟩, ?_⟩
        simp only [b', Module.Basis.reindex_apply, Module.Basis.map_apply]
        change Additive.ofMul (Additive.toMul (b ((finCongr hr_eq).symm _))).1 = x
        have hidx : (finCongr hr_eq).symm
            ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq i.isLt (congrArg (· - 1) hr_eq))
              (Nat.sub_le _ 1)⟩ =
            ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ := Fin.ext rfl
        rw [hidx, hi, ofMul_toMul]
      · rintro ⟨i, hi⟩
        refine ⟨⟨i.1, Nat.lt_of_lt_of_eq i.isLt (congrArg (· - 1) hr_eq.symm)⟩, ?_⟩
        simp only [b', Module.Basis.reindex_apply, Module.Basis.map_apply] at hi
        change Additive.ofMul (Additive.toMul (b ((finCongr hr_eq).symm _))).1 = x at hi
        have hidx : (finCongr hr_eq).symm
            ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ =
            ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq i.isLt (congrArg (· - 1) hr_eq.symm))
              (Nat.sub_le _ 1)⟩ := Fin.ext rfl
        rw [hidx] at hi
        rw [← hi, toMul_ofMul]
    have hlast : (b' ⟨Module.finrank ℤ H.toAddSubgroup.toIntSubmodule - 1,
        Nat.sub_lt hr' zero_lt_one⟩ : Additive N) =
        Additive.ofMul (Additive.toMul (b ⟨Module.finrank ℤ (Additive H) - 1,
          Nat.sub_lt hr zero_lt_one⟩)).1 := by
      simp only [b', Module.Basis.reindex_apply, Module.Basis.map_apply]
      exact congrArg (fun j ↦ Additive.ofMul (Additive.toMul (b j)).1)
        (Fin.ext (congrArg (· - 1) hr_eq.symm))
    rw [← hpow_range, ← hcl, hlast, ← ofMul_pow]
    exact hmem_add
  rw [card_quotient_isolator_eq_addIsolator]
  exact le_card_isolator_quotient_mul_of_mem_span_add_nsmul hr' b' hk hl hmem'

end Lemma52

/-! ### Subgroup Index Asymptotics -/

section Theorem53

private lemma addSubgroup_eq_bot_of_finrank_eq_zero {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {H : AddSubgroup M}
    (hr : Module.finrank ℤ H.toIntSubmodule = 0) : H = ⊥ := by
  obtain ⟨b⟩ := exists_basis_toIntSubmodule H
  rw [hr] at b
  rw [eq_bot_iff]
  intro x hx
  have hrepr := (b.sum_repr ⟨x, hx⟩).symm
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hrepr
  exact congrArg Subtype.val hrepr

/-- Relative index growth of `H + k • M` over `k • M` in a finite-rank free `ℤ`-module `M`:
`[(H + k • M) : k • M] = Θ(k ^ rank(H))`. -/
theorem bigThetaNat_relIndex_addSubgroup_sup_nsmul
    (M : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (H : AddSubgroup M) :
    BigThetaNat
      (fun k ↦ (nsmulAddMonoidHom (α := M) k).range.relIndex
        (H ⊔ (nsmulAddMonoidHom (α := M) k).range))
      (fun k ↦ k ^ Module.finrank ℤ H.toIntSubmodule) := by
  suffices h : ∀ (r : ℕ) (H : AddSubgroup M), Module.finrank ℤ H.toIntSubmodule = r →
      BigThetaNat
        (fun k ↦ (nsmulAddMonoidHom (α := M) k).range.relIndex
          (H ⊔ (nsmulAddMonoidHom (α := M) k).range))
        (fun k ↦ k ^ r) by
    exact h (Module.finrank ℤ H.toIntSubmodule) H rfl
  intro r
  induction r with
  | zero =>
    intro H hr
    have hbot : H = ⊥ := addSubgroup_eq_bot_of_finrank_eq_zero hr
    subst hbot
    simp only [bot_sup_eq, AddSubgroup.relIndex_self, pow_zero]
    exact BigThetaNat.refl _
  | succ r ih =>
    intro H hr
    have hr_pos : 0 < Module.finrank ℤ H.toIntSubmodule := hr ▸ Nat.succ_pos r
    obtain ⟨b⟩ := exists_basis_toIntSubmodule H
    let iLast : Fin (Module.finrank ℤ H.toIntSubmodule) := ⟨Module.finrank ℤ H.toIntSubmodule - 1,
      Nat.sub_lt hr_pos zero_lt_one⟩
    let vLast : M := (b iLast : M)
    let H' : AddSubgroup M :=
      (Submodule.span ℤ (Set.range fun i : Fin (Module.finrank ℤ H.toIntSubmodule - 1) ↦
        (b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : M))).toAddSubgroup
    have hH'_le : H' ≤ H := by
      rw [← AddSubgroup.toIntSubmodule.map_rel_iff, Submodule.toAddSubgroup_toIntSubmodule,
        Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b _).2
    have hH'_rank : Module.finrank ℤ H'.toIntSubmodule = r := by
      let v : Fin (Module.finrank ℤ H.toIntSubmodule - 1) → M :=
        fun i ↦ (b ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : M)
      have hv_inj : Function.Injective
          (fun i : Fin (Module.finrank ℤ H.toIntSubmodule - 1) ↦
            (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ :
              Fin (Module.finrank ℤ H.toIntSubmodule))) :=
        fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
      have hv_indep : LinearIndependent ℤ v :=
        (b.linearIndependent.comp _ hv_inj).map' H.toIntSubmodule.subtype
          (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
      let b' : Module.Basis (Fin (Module.finrank ℤ H.toIntSubmodule - 1)) ℤ H'.toIntSubmodule :=
        Module.Basis.span hv_indep
      rw [Module.finrank_eq_card_basis b', Fintype.card_fin, hr, Nat.succ_sub_one]
    have hH_sup : H = H' ⊔ AddSubgroup.zmultiples vLast := by
      refine le_antisymm ?_ (sup_le hH'_le (AddSubgroup.zmultiples_le.mpr (b iLast).2))
      intro x hx
      let b_succ : Module.Basis (Fin (r + 1)) ℤ H.toIntSubmodule := b.reindex (finCongr hr)
      have hrepr : (⟨x, hx⟩ : H.toIntSubmodule) =
          (∑ i : Fin r, b_succ.repr ⟨x, hx⟩ i.castSucc • b_succ i.castSucc) +
          b_succ.repr ⟨x, hx⟩ (Fin.last r) • b_succ (Fin.last r) := by
        rw [← Fin.sum_univ_castSucc (fun j ↦ b_succ.repr ⟨x, hx⟩ j • b_succ j),
          b_succ.sum_repr]
      have hlast : b_succ (Fin.last r) = b iLast := by
        rw [Module.Basis.reindex_apply]
        exact congrArg b (Fin.ext (by simp [iLast, hr]))
      have hcoe : x =
          (∑ i : Fin r, b_succ.repr ⟨x, hx⟩ i.castSucc • (b_succ i.castSucc : M)) +
            b_succ.repr ⟨x, hx⟩ (Fin.last r) • vLast := by
        have h := congrArg Subtype.val hrepr
        dsimp only at h
        refine h.trans ?_
        rw [Submodule.coe_add, Submodule.coe_sum, hlast]
        rfl
      rw [AddSubgroup.mem_sup]
      refine ⟨∑ i : Fin r, b_succ.repr ⟨x, hx⟩ i.castSucc • (b_succ i.castSucc : M), ?_,
        b_succ.repr ⟨x, hx⟩ (Fin.last r) • vLast,
        AddSubgroup.zsmul_mem_zmultiples vLast _, hcoe.symm⟩
      change _ ∈ H'.toIntSubmodule
      rw [Submodule.toAddSubgroup_toIntSubmodule]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      rw [Module.Basis.reindex_apply]
      exact congrArg (fun j ↦ (b j : M)) (Fin.ext rfl)
    let C : ℕ := Nat.card (addIsolator H ⧸ H.addSubgroupOf (addIsolator H))
    have hC_pos : 0 < C := card_quotient_addIsolator_pos H
    have hstep : BigThetaNat
        (fun k ↦ (H' ⊔ (nsmulAddMonoidHom (α := M) k).range).relIndex
          (H ⊔ (nsmulAddMonoidHom (α := M) k).range))
        (fun k ↦ k ^ 1) := by
      refine ⟨(C : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hC_pos), 1, zero_lt_one, 1, zero_lt_one,
        fun k hk ↦ ?_⟩
      let K : AddSubgroup M := (nsmulAddMonoidHom (α := M) k).range
      have hK_idx : K.index ≠ 0 := by
        rw [AddSubgroup.index_range_nsmul M k]
        exact pow_ne_zero _ (Nat.ne_of_gt hk)
      have hHK_idx : (H' ⊔ K).index ≠ 0 := by
        intro hzero
        exact hK_idx (eq_zero_of_zero_dvd (hzero ▸ AddSubgroup.index_dvd_of_le le_sup_right))
      have hrel_ne : (H' ⊔ K).relIndex (H ⊔ K) ≠ 0 := by
        intro hzero
        exact hHK_idx (eq_zero_of_zero_dvd
          (hzero ▸ AddSubgroup.relIndex_dvd_index_of_le (sup_le_sup_right hH'_le K)))
      let q : ↥(H ⊔ K) ⧸ (H' ⊔ K).addSubgroupOf (H ⊔ K) :=
        ((⟨vLast, AddSubgroup.mem_sup_left (b iLast).2⟩ : ↥(H ⊔ K)) : _)
      have hgen_q : AddSubgroup.zmultiples q = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ _
        have hx' : x ∈ (H' ⊔ K) ⊔ AddSubgroup.zmultiples vLast := by
          rw [sup_right_comm, ← hH_sup]
          exact hx
        obtain ⟨u, hu, t, ht, hut⟩ := AddSubgroup.mem_sup.mp hx'
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
        change QuotientAddGroup.mk (n • (⟨vLast, _⟩ : ↥(H ⊔ K))) = QuotientAddGroup.mk ⟨x, hx⟩
        rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
        change -(x : M) + n • vLast ∈ H' ⊔ K
        have heq : -(x : M) + n • vLast = -u := by
          have : u + n • vLast = x := hut
          calc -(x : M) + n • vLast = -(u + n • vLast) + n • vLast := by rw [this]
            _ = -u := by abel
        rw [heq]
        exact (H' ⊔ K).neg_mem hu
      have hcard_eq : (H' ⊔ K).relIndex (H ⊔ K) = addOrderOf q := by
        change Nat.card (↥(H ⊔ K) ⧸ (H' ⊔ K).addSubgroupOf (H ⊔ K)) = addOrderOf q
        rw [← Nat.card_zmultiples q, hgen_q]
        exact Nat.card_congr AddSubgroup.topEquiv.toEquiv.symm
      have hl_pos : 0 < addOrderOf q := by
        rw [← hcard_eq]
        exact Nat.pos_of_ne_zero hrel_ne
      have hk_q : k • q = 0 := by
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf]
        exact AddSubgroup.mem_sup_right ⟨vLast, rfl⟩
      have hl_dvd_k : addOrderOf q ∣ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk_q
      have hl_le_k : addOrderOf q ≤ k := Nat.le_of_dvd hk hl_dvd_k
      have hmem_l : addOrderOf q • vLast ∈ H' ⊔ K := by
        have hlq : addOrderOf q • q = 0 := addOrderOf_nsmul_eq_zero q
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf] at hlq
        exact hlq
      have hk_le_Cl : k ≤ C * addOrderOf q :=
        le_card_isolator_quotient_mul_of_mem_span_add_nsmul hr_pos b hk hl_pos hmem_l
      dsimp only
      change (C : ℝ)⁻¹ * ((k ^ 1 : ℕ) : ℝ) ≤ ((H' ⊔ K).relIndex (H ⊔ K) : ℝ) ∧
        ((H' ⊔ K).relIndex (H ⊔ K) : ℝ) ≤ 1 * ((k ^ 1 : ℕ) : ℝ)
      rw [hcard_eq]
      refine ⟨?_, ?_⟩
      · have hk_le' : (k : ℝ) ≤ (C : ℝ) * (addOrderOf q : ℝ) := by exact_mod_cast hk_le_Cl
        calc (C : ℝ)⁻¹ * ((k ^ 1 : ℕ) : ℝ) = (C : ℝ)⁻¹ * (k : ℝ) := by simp
          _ ≤ (C : ℝ)⁻¹ * ((C : ℝ) * (addOrderOf q : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_le' (inv_nonneg.mpr (Nat.cast_nonneg C))
          _ = (addOrderOf q : ℝ) :=
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hC_pos.ne') _
      · simp only [one_mul, pow_one]
        exact_mod_cast hl_le_k
    have hmul := (ih H' hH'_rank).mul hstep
    have hcongr_l : (fun k ↦ (nsmulAddMonoidHom (α := M) k).range.relIndex
          (H ⊔ (nsmulAddMonoidHom (α := M) k).range)) =
        (fun k ↦ (nsmulAddMonoidHom (α := M) k).range.relIndex
            (H' ⊔ (nsmulAddMonoidHom (α := M) k).range) *
          (H' ⊔ (nsmulAddMonoidHom (α := M) k).range).relIndex
            (H ⊔ (nsmulAddMonoidHom (α := M) k).range)) := by
      funext k
      exact (AddSubgroup.relIndex_mul_relIndex (nsmulAddMonoidHom (α := M) k).range
        (H' ⊔ (nsmulAddMonoidHom (α := M) k).range)
        (H ⊔ (nsmulAddMonoidHom (α := M) k).range)
        le_sup_right (sup_le_sup_right hH'_le _)).symm
    have hcongr_r : (fun k : ℕ ↦ k ^ (r + 1)) = (fun k : ℕ ↦ k ^ r * k ^ 1) := by
      funext k; simp [pow_succ]
    rw [hcongr_l, hcongr_r]
    exact hmul

/-- Index growth of `H + k • M` in a finite-rank free `ℤ`-module `M`:
`[M : H + k • M] = Θ(k ^ (rank(M) - rank(H)))`. -/
theorem bigThetaNat_index_addSubgroup_sup_nsmul
    (M : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (H : AddSubgroup M) :
    BigThetaNat
      (fun k ↦ (H ⊔ (nsmulAddMonoidHom (α := M) k).range).index)
      (fun k ↦ k ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := bigThetaNat_relIndex_addSubgroup_sup_nsmul M H
  have hr_le : Module.finrank ℤ H.toIntSubmodule ≤ Module.finrank ℤ M :=
    H.toIntSubmodule.finrank_le
  refine ⟨c₂⁻¹, inv_pos.mpr hc₂, c₁⁻¹, inv_pos.mpr hc₁, n₀, hn₀, fun k hk ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd k hk
  simp only [Nat.cast_pow] at hlo hhi ⊢
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn₀ hk)
  have hkr_pos : (0 : ℝ) < (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule := pow_pos hk_pos _
  have hprod : ((nsmulAddMonoidHom (α := M) k).range.relIndex
        (H ⊔ (nsmulAddMonoidHom (α := M) k).range) : ℝ) *
      ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) =
      (k : ℝ) ^ Module.finrank ℤ M := by
    norm_cast
    rw [AddSubgroup.relIndex_mul_index le_sup_right, AddSubgroup.index_range_nsmul]
  have hpow : (k : ℝ) ^ Module.finrank ℤ M =
      (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
        (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule) := by
    rw [← pow_add, Nat.add_sub_of_le hr_le]
  rw [hpow] at hprod
  refine ⟨?_, ?_⟩
  · have hmul_le : (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
        (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule) ≤
        c₂ * (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
          ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
    have hle1 : (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule) ≤
        c₂ * ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hkr_pos
      calc (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
            (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule)
          ≤ c₂ * (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
              ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) := hmul_le
        _ = (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
              (c₂ * ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ)) := by ring
    calc c₂⁻¹ * (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule)
        ≤ c₂⁻¹ * (c₂ * ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ)) :=
          mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hc₂.le)
      _ = ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) :=
          inv_mul_cancel_left₀ hc₂.ne' _
  · have hmul_le : c₁ * (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
        ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) ≤
        (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
          (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule) := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg _)
    have hle1 : c₁ * ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) ≤
        (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule) := by
      refine le_of_mul_le_mul_left ?_ hkr_pos
      calc (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
            (c₁ * ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ))
          = c₁ * (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
              ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ) := by ring
        _ ≤ (k : ℝ) ^ Module.finrank ℤ H.toIntSubmodule *
              (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule) := hmul_le
    calc ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ)
        = c₁⁻¹ * (c₁ * ((H ⊔ (nsmulAddMonoidHom (α := M) k).range).index : ℝ)) :=
          (inv_mul_cancel_left₀ hc₁.ne' _).symm
      _ ≤ c₁⁻¹ * (k : ℝ) ^ (Module.finrank ℤ M - Module.finrank ℤ H.toIntSubmodule) :=
          mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hc₁.le)

/-- Lattice index growth on `Fin n → ℤ`: `[ℤⁿ : H + (kℤ)ⁿ] = Θ(k ^ (n - rank(H)))`. -/
theorem bigThetaNat_index_intPi_sup_nsmul (n : ℕ) (H : AddSubgroup (Fin n → ℤ)) :
    BigThetaNat
      (fun k ↦ (H ⊔ (nsmulAddMonoidHom (α := Fin n → ℤ) k).range).index)
      (fun k ↦ k ^ (n - Module.finrank ℤ H.toIntSubmodule)) := by
  simpa only [Module.finrank_fin_fun] using bigThetaNat_index_addSubgroup_sup_nsmul (Fin n → ℤ) H

/-- Rank of `H.toIntSubmodule` equals rank of `H` as an abstract `ℤ`-module. -/
theorem finrank_toIntSubmodule_eq {M : Type*} [AddCommGroup M] (H : AddSubgroup M) :
    Module.finrank ℤ H.toIntSubmodule = Module.finrank ℤ H := by
  let e : H.toIntSubmodule ≃ₗ[ℤ] H := AddEquiv.toIntLinearEquiv
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/-- Additive range-rank index asymptotics for a group homomorphism `ψ : M₁ →+ M`. -/
theorem bigThetaNat_index_addSubgroup_sup_nsmul_rank
    {M₁ : Type*} (M : Type*) [AddCommGroup M₁] [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (ψ : M₁ →+ M) :
    BigThetaNat
      (fun k ↦ (ψ.range ⊔ (nsmulAddMonoidHom (α := M) k).range).index)
      (fun k ↦ k ^ (Module.finrank ℤ M -
        Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap ψ)))) := by
  have hr : LinearMap.range (AddMonoidHom.toIntLinearMap ψ) = ψ.range.toIntSubmodule := rfl
  rw [hr]
  exact bigThetaNat_index_addSubgroup_sup_nsmul M ψ.range

/-- Rank of `LinearMap.range (AddMonoidHom.toIntLinearMap ψ.toAdditive)` coincides with
`Module.finrank ℤ (Additive ψ.range)`. -/
theorem finrank_linearMap_range_toAdditive_eq {N₁ N : Type*} [CommGroup N₁] [CommGroup N]
    (ψ : N₁ →* N) :
    Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap ψ.toAdditive)) =
      Module.finrank ℤ (Additive ψ.range) := by
  have hr : LinearMap.range (AddMonoidHom.toIntLinearMap ψ.toAdditive) =
      ψ.range.toAddSubgroup.toIntSubmodule := by
    ext x
    simp only [LinearMap.mem_range, AddMonoidHom.coe_toIntLinearMap]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨Additive.toMul a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨Additive.ofMul a, ha⟩⟩
  rw [hr, finrank_additive_subgroup_eq]

/-- Multiplicative index asymptotics for a subgroup `H` of a finitely generated torsion-free
abelian group `N`: `[N : H ⋅ Nᵏ] = Θ(k ^ (rank(N) - rank(H)))`. -/
theorem bigThetaNat_index_subgroup_sup_pow
    (N : Type*) [CommGroup N] [IsMulTorsionFree N] [Group.FG N] (H : Subgroup N) :
    BigThetaNat
      (fun k ↦ (H ⊔ (powMonoidHom (α := N) k).range).index)
      (fun k ↦ k ^ (Module.finrank ℤ (Additive N) - Module.finrank ℤ (Additive H))) := by
  have _ := free_additive_of_fg_of_isMulTorsionFree (N := N)
  have _ := finite_additive_of_fg_of_isMulTorsionFree (N := N)
  have hcongr : (fun k ↦ (H ⊔ (powMonoidHom (α := N) k).range).index) =
      (fun k ↦ (H.toAddSubgroup ⊔ (nsmulAddMonoidHom (α := Additive N) k).range).index) := by
    funext k
    rw [← Subgroup.index_toAddSubgroup, Subgroup.toAddSubgroup.map_sup]
    rfl
  rw [hcongr, finrank_additive_subgroup_eq H]
  exact bigThetaNat_index_addSubgroup_sup_nsmul (Additive N) H.toAddSubgroup

/-- Multiplicative range-rank index asymptotics for a group homomorphism `ψ : N₁ →* N`. -/
theorem bigThetaNat_index_subgroup_sup_pow_rank
    {N₁ : Type*} (N : Type*) [CommGroup N₁] [CommGroup N]
    [IsMulTorsionFree N] [Group.FG N] (ψ : N₁ →* N) :
    BigThetaNat
      (fun k ↦ (ψ.range ⊔ (powMonoidHom (α := N) k).range).index)
      (fun k ↦ k ^ (Module.finrank ℤ (Additive N) -
        Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap ψ.toAdditive)))) := by
  rw [finrank_linearMap_range_toAdditive_eq ψ]
  exact bigThetaNat_index_subgroup_sup_pow N ψ.range

end Theorem53

end Papers.arxiv_2401_05046

end
