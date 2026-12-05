module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.MinimalNonAbelian
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Subgroup.Cover.Splitting
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.Order.Atoms.Finite

/-!
# Definitions and Basic Characterizations of Exponent-Critical Groups

This module formalizes the foundational definitions, characterizations, and introductory examples
from Section 1 of Simon R. Blackburn, William Cocke, Andrew Misseldine, and Geetha Venkataraman,
*Exponent-Critical Groups* (`arXiv:2401.07834`):

* Definition 1.1: `IsExponentCritical` (exponent not equal to the lcm of exponents of proper
  non-abelian subgroups), together with isomorphism invariance, the abelian characterization,
  the minimal non-abelian implication, the abelian-maximal-subgroup and solvability theorem
  (via Herstein's theorem), and the remark dropping the non-abelian condition.
* Definition 1.2: `IsPWitness` (proper non-abelian subgroup matching the $p$-part of the exponent),
  the prime-witness characterization `isExponentCritical_iff_exists_prime_no_pWitness`, and
  Sylow/element-order witness builders.
* Type $\mathcal{A}$ (`IsTypeA`) and Type $\mathcal{B}$ (`IsTypeB`) for exponent-critical
  $p$-groups, their mutual exclusivity and dichotomy, and the maximal-order characterization.
* Concrete introductory examples: `DihedralGroup 8` ($D_{16}$) is exponent-critical and
  `DihedralGroup 12` ($D_{24}$) is not exponent-critical.

## Main declarations

* `Papers.arxiv_2401_07834.properNonAbelianExpLcm`,
  `Papers.arxiv_2401_07834.IsExponentCritical`,
  `Papers.arxiv_2401_07834.isExponentCritical_iff_nontrivial_of_isMulCommutative`,
  `Papers.arxiv_2401_07834.isExponentCritical_of_isMinimalNonAbelian`,
  `Papers.arxiv_2401_07834.exists_abelian_isCoatom_of_isExponentCritical`,
  `Papers.arxiv_2401_07834.isSolvable_of_isExponentCritical`.
* `Papers.arxiv_2401_07834.properExpLcm`,
  `Papers.arxiv_2401_07834.properExpLcm_ne_exponent_iff`.
* `Papers.arxiv_2401_07834.IsPWitness`,
  `Papers.arxiv_2401_07834.isExponentCritical_iff_exists_prime_no_pWitness`.
* `Papers.arxiv_2401_07834.IsTypeA`, `Papers.arxiv_2401_07834.IsTypeB`,
  `Papers.arxiv_2401_07834.not_isTypeA_and_isTypeB`,
  `Papers.arxiv_2401_07834.isTypeA_or_isTypeB_of_isExponentCritical`.
* `Papers.arxiv_2401_07834.isExponentCritical_dihedralGroup_eight`,
  `Papers.arxiv_2401_07834.not_isExponentCritical_dihedralGroup_twelve`.

## Source correspondence

* `main.tex` (`arXiv:2401.07834`):
  * Definition 1.1 (lines 45–47): `IsExponentCritical`, `properNonAbelianExpLcm`.
  * Introductory examples $D_{16}, D_{24}$ (line 48): `isExponentCritical_dihedralGroup_eight`,
    `not_isExponentCritical_dihedralGroup_twelve`.
  * Trivial-without-non-abelian remark (line 50): `properExpLcm`, `properExpLcm_ne_exponent_iff`.
  * Abelian / minimal non-abelian / Herstein solvability observations (lines 52–54):
    `isExponentCritical_iff_nontrivial_of_isMulCommutative`,
    `isExponentCritical_of_isMinimalNonAbelian`,
    `exists_abelian_isCoatom_of_isExponentCritical`, `isSolvable_of_isExponentCritical`.
  * Definition 1.2 and prime-witness equivalence (lines 72–76): `IsPWitness`,
    `isExponentCritical_iff_exists_prime_no_pWitness`.
  * Type $\mathcal{A}$ / Type $\mathcal{B}$ definitions and dichotomy (line 89):
    `IsTypeA`, `IsTypeB`, `not_isTypeA_and_isTypeB`,
    `isTypeA_or_isTypeB_of_isExponentCritical`.
  * Maximal-order characterization for $p$-groups (line 254):
    `isExponentCritical_pGroup_iff_forall_isCoatom`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open scoped IsMulCommutative

/-! ### 1. General Subgroup Exponent and $p$-Witness Predicates -/

/-- A subgroup `H` of `G` is a *$p$-witness for `G`* if `H` is non-abelian, proper, and the
$p$-parts of $\exp(H)$ and $\exp(G)$ are equal. -/
def IsPWitness (G : Type*) [Group G] (p : ℕ) (H : Subgroup G) : Prop :=
  ¬ IsMulCommutative H ∧ H < ⊤ ∧
    ordProj[p] (Monoid.exponent H) = ordProj[p] (Monoid.exponent G)

/-- Definitional expansion of `IsPWitness`. -/
theorem isPWitness_def (G : Type*) [Group G] (p : ℕ) (H : Subgroup G) :
    IsPWitness G p H =
      (¬ IsMulCommutative H ∧ H < ⊤ ∧
        ordProj[p] (Monoid.exponent H) = ordProj[p] (Monoid.exponent G)) := by rfl

section GeneralGroup

variable {G G' : Type*} [Group G] [Group G']

private def subgroupOrderIsoOfMulEquiv (e : G ≃* G') : Subgroup G ≃o Subgroup G' where
  toFun K := K.map e.toMonoidHom
  invFun L := L.comap e.toMonoidHom
  left_inv K := Subgroup.comap_map_eq_self_of_injective e.injective K
  right_inv L := Subgroup.map_comap_eq_self_of_surjective e.surjective L
  map_rel_iff' := by
    intro K₁ K₂
    constructor
    · intro h x hx
      have hx' : e x ∈ K₂.map e.toMonoidHom := h ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hx'
      exact e.injective hyx ▸ hy
    · exact Subgroup.map_mono

/-- The exponent of any subgroup divides the exponent of the ambient group. -/
theorem exponent_subgroup_dvd (H : Subgroup G) : Monoid.exponent H ∣ Monoid.exponent G :=
  Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective

/-- Unfolding equivalence for `IsPWitness`. -/
@[simp]
theorem isPWitness_iff {p : ℕ} {H : Subgroup G} :
    IsPWitness G p H ↔
      ¬ IsMulCommutative H ∧ H < ⊤ ∧
        ordProj[p] (Monoid.exponent H) = ordProj[p] (Monoid.exponent G) := by rfl

/-- A proper non-abelian subgroup with the same exponent as `G` is a $p$-witness for every `p`. -/
theorem isPWitness_of_exponent_eq {p : ℕ} {H : Subgroup G} (hnc : ¬ IsMulCommutative H)
    (hH : H < ⊤) (hexp : Monoid.exponent H = Monoid.exponent G) :
    IsPWitness G p H :=
  ⟨hnc, hH, by rw [hexp]⟩

/-- A conjugate of a $p$-witness is a $p$-witness. -/
theorem IsPWitness.conj {p : ℕ} {H : Subgroup G} (hW : IsPWitness G p H) (g : G) :
    IsPWitness G p (H.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨hnc, hH, hord⟩ := hW
  let e : H ≃* ↥(H.map (MulAut.conj g).toMonoidHom) :=
    Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  refine ⟨fun hcomm ↦ hnc ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
    ?_, ?_⟩
  · refine lt_of_le_of_ne le_top fun htop ↦ hH.ne (eq_top_iff.mpr fun x _ ↦ ?_)
    have hx : (MulAut.conj g) x ∈ H.map (MulAut.conj g).toMonoidHom := htop ▸ Subgroup.mem_top _
    obtain ⟨y, hyH, hyx⟩ := hx
    exact (MulAut.conj g).injective hyx ▸ hyH
  · rw [← Monoid.exponent_eq_of_mulEquiv e, hord]

end GeneralGroup

/-! ### 2. Proper Non-Abelian Exponent LCM and Definition 1.1 -/

/-- Least common multiple of the exponents of all proper non-abelian subgroups of a finite
group `G` (equal to `1` when `G` has no proper non-abelian subgroups). -/
noncomputable def properNonAbelianExpLcm (G : Type*) [Group G] [Finite G] : ℕ := by
  classical
  exact (Set.toFinite {H : Subgroup G | H < ⊤ ∧ ¬ IsMulCommutative H}).toFinset.lcm
    (fun H : Subgroup G ↦ Monoid.exponent H)

/-- A finite group `G` is *exponent-critical* if its exponent is not equal to the least common
multiple of the exponents of its proper non-abelian subgroups. -/
def IsExponentCritical (G : Type*) [Group G] [Finite G] : Prop :=
  Monoid.exponent G ≠ properNonAbelianExpLcm G

/-- Definitional expansion of `IsExponentCritical`. -/
theorem isExponentCritical_def (G : Type*) [Group G] [Finite G] :
    IsExponentCritical G = (Monoid.exponent G ≠ properNonAbelianExpLcm G) := by rfl

section ExponentCritical

variable {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']

private lemma exists_le_coatom_of_lt_top' {H : Subgroup G} (hH : H < ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M :=
  (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH.ne

/-- Divisibility characterization of `properNonAbelianExpLcm G`. -/
theorem properNonAbelianExpLcm_dvd_iff {k : ℕ} :
    properNonAbelianExpLcm G ∣ k ↔
      ∀ H : Subgroup G, H < ⊤ → ¬ IsMulCommutative H → Monoid.exponent H ∣ k := by
  classical
  simp only [properNonAbelianExpLcm, Finset.lcm_dvd_iff, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, and_imp]

/-- Every proper non-abelian subgroup's exponent divides `properNonAbelianExpLcm G`. -/
theorem exponent_dvd_properNonAbelianExpLcm {H : Subgroup G} (hH : H < ⊤)
    (hnc : ¬ IsMulCommutative H) :
    Monoid.exponent H ∣ properNonAbelianExpLcm G :=
  properNonAbelianExpLcm_dvd_iff.mp dvd_rfl H hH hnc

/-- `properNonAbelianExpLcm G` always divides `Monoid.exponent G`. -/
theorem properNonAbelianExpLcm_dvd_exponent :
    properNonAbelianExpLcm G ∣ Monoid.exponent G :=
  properNonAbelianExpLcm_dvd_iff.mpr fun H _ _ ↦ exponent_subgroup_dvd H

/-- `properNonAbelianExpLcm G` is strictly positive for any finite group `G`. -/
theorem properNonAbelianExpLcm_pos : 0 < properNonAbelianExpLcm G :=
  Nat.pos_of_dvd_of_pos properNonAbelianExpLcm_dvd_exponent
    (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)

/-- For a commutative finite group `G`, `properNonAbelianExpLcm G = 1`. -/
theorem properNonAbelianExpLcm_eq_one_of_isMulCommutative [IsMulCommutative G] :
    properNonAbelianExpLcm G = 1 :=
  Nat.dvd_one.mp (properNonAbelianExpLcm_dvd_iff.mpr fun _ _ hnc ↦
    False.elim (hnc inferInstance))

private lemma properNonAbelianExpLcm_dvd_of_mulEquiv (e : G ≃* G') :
    properNonAbelianExpLcm G ∣ properNonAbelianExpLcm G' := by
  refine properNonAbelianExpLcm_dvd_iff.mpr fun H hH hnc ↦ ?_
  have hmap_lt : H.map e.toMonoidHom < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ hH.ne (eq_top_iff.mpr fun x _ ↦ ?_)
    have hx : e x ∈ H.map e.toMonoidHom := htop ▸ Subgroup.mem_top (e x)
    obtain ⟨y, hyH, hyx⟩ := hx
    exact e.injective hyx ▸ hyH
  let eH : H ≃* H.map e.toMonoidHom := Subgroup.equivMapOfInjective H e.toMonoidHom e.injective
  have hmap_nc : ¬ IsMulCommutative (H.map e.toMonoidHom) := fun hcomm ↦
    hnc ⟨⟨fun x y ↦ eH.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  have hexp : Monoid.exponent H = Monoid.exponent (H.map e.toMonoidHom) :=
    Monoid.exponent_eq_of_mulEquiv eH
  exact hexp ▸ exponent_dvd_properNonAbelianExpLcm hmap_lt hmap_nc

/-- Isomorphic finite groups have equal `properNonAbelianExpLcm`. -/
theorem properNonAbelianExpLcm_congr (e : G ≃* G') :
    properNonAbelianExpLcm G = properNonAbelianExpLcm G' :=
  Nat.dvd_antisymm (properNonAbelianExpLcm_dvd_of_mulEquiv e)
    (properNonAbelianExpLcm_dvd_of_mulEquiv e.symm)

/-- Characterization of `IsExponentCritical` in terms of `properNonAbelianExpLcm`. -/
@[simp]
theorem isExponentCritical_iff :
    IsExponentCritical G ↔ Monoid.exponent G ≠ properNonAbelianExpLcm G := by rfl

/-- A finite group is exponent-critical iff its exponent does not divide
`properNonAbelianExpLcm G`. -/
theorem isExponentCritical_iff_not_dvd :
    IsExponentCritical G ↔ ¬ Monoid.exponent G ∣ properNonAbelianExpLcm G :=
  ⟨fun h hdvd ↦ h (Nat.dvd_antisymm hdvd properNonAbelianExpLcm_dvd_exponent),
    fun h heq ↦ h (heq ▸ dvd_rfl)⟩

/-- `IsExponentCritical` transfers along group isomorphisms. -/
theorem IsExponentCritical.of_mulEquiv (hG : IsExponentCritical G) (e : G ≃* G') :
    IsExponentCritical G' := by
  rw [isExponentCritical_iff, ← Monoid.exponent_eq_of_mulEquiv e,
    ← properNonAbelianExpLcm_congr e]
  exact hG

/-- `IsExponentCritical` is invariant under group isomorphism. -/
theorem isExponentCritical_congr (e : G ≃* G') :
    IsExponentCritical G ↔ IsExponentCritical G' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- A commutative finite group is exponent-critical if and only if it is nontrivial. -/
theorem isExponentCritical_iff_nontrivial_of_isMulCommutative [IsMulCommutative G] :
    IsExponentCritical G ↔ Nontrivial G := by
  rw [isExponentCritical_iff, properNonAbelianExpLcm_eq_one_of_isMulCommutative,
    ne_eq, Monoid.exp_eq_one_iff, not_subsingleton_iff_nontrivial]

/-- Every finite minimal non-abelian group is exponent-critical. -/
theorem isExponentCritical_of_isMinimalNonAbelian (hG : Group.IsMinimalNonAbelian G) :
    IsExponentCritical G := by
  have hlcm : properNonAbelianExpLcm G = 1 :=
    Nat.dvd_one.mp (properNonAbelianExpLcm_dvd_iff.mpr fun H hH hnc ↦
      False.elim (hnc (hG.isMulCommutative_of_lt_top hH)))
  rw [isExponentCritical_iff, hlcm, ne_eq, Monoid.exp_eq_one_iff, not_subsingleton_iff_nontrivial]
  exact hG.nontrivial

/-! ### 3. Prime-Witness Characterization and Sylow Witness Builders -/

/-- The $p$-part of `Monoid.exponent H` divides the $p$-part of `Monoid.exponent G`. -/
theorem ordProj_exponent_subgroup_dvd (p : ℕ) (H : Subgroup G) :
    ordProj[p] (Monoid.exponent H) ∣ ordProj[p] (Monoid.exponent G) :=
  Nat.ordProj_dvd_ordProj_of_dvd Monoid.exponent_ne_zero_of_finite (exponent_subgroup_dvd H) p

/-- A proper non-abelian subgroup whose exponent is divisible by the $p$-part of `Monoid.exponent G`
is a $p$-witness for `G`. -/
theorem isPWitness_of_ordProj_dvd {p : ℕ} {H : Subgroup G} (hnc : ¬ IsMulCommutative H)
    (hH : H < ⊤) (hdvd : ordProj[p] (Monoid.exponent G) ∣ Monoid.exponent H) :
    IsPWitness G p H := by
  refine ⟨hnc, hH, Nat.dvd_antisymm (ordProj_exponent_subgroup_dvd p H) ?_⟩
  by_cases hp : p.Prime
  · exact (hp.pow_dvd_iff_dvd_ordProj Monoid.exponent_ne_zero_of_finite).mp hdvd
  · simp [Nat.ordProj_of_not_prime _ _ hp]

/-- A proper non-abelian subgroup containing an element whose order is divisible by the $p$-part
of `Monoid.exponent G` is a $p$-witness for `G`. -/
theorem isPWitness_of_exists_ordProj_dvd_orderOf {p : ℕ} {H : Subgroup G}
    (hnc : ¬ IsMulCommutative H) (hH : H < ⊤)
    (hx : ∃ x ∈ H, ordProj[p] (Monoid.exponent G) ∣ orderOf x) :
    IsPWitness G p H := by
  obtain ⟨x, hxH, hxdvd⟩ := hx
  refine isPWitness_of_ordProj_dvd hnc hH (hxdvd.trans ?_)
  have hord : orderOf (⟨x, hxH⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hxH⟩).symm
  exact hord ▸ Monoid.order_dvd_exponent (⟨x, hxH⟩ : H)

/-- In a finite group `G`, the $p$-part of `Monoid.exponent G` divides `Monoid.exponent P` for any
Sylow $p$-subgroup `P` of `G`. -/
theorem ordProj_exponent_dvd_exponent_sylow {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    ordProj[p] (Monoid.exponent G) ∣ Monoid.exponent (P : Subgroup G) := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, hx_ord⟩ := hp.exists_orderOf_eq_pow_factorization_exponent (G := G)
  have hpx : IsPGroup p (Subgroup.zpowers x) := by
    refine IsPGroup.of_card (n := (Monoid.exponent G).factorization p) ?_
    rw [Nat.card_zpowers, hx_ord]
  obtain ⟨Q, hQ⟩ := hpx.exists_le_sylow
  obtain ⟨z, hz⟩ := MulAction.exists_smul_eq G Q P
  have hxz : z * x * z⁻¹ ∈ (P : Subgroup G) := by
    have hxQ : x ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers x)
    have hmem : z * x * z⁻¹ ∈ ((z • Q : Sylow p G) : Subgroup G) := ⟨x, hxQ, rfl⟩
    exact hz ▸ hmem
  let x' : P := ⟨z * x * z⁻¹, hxz⟩
  have hord_x' : orderOf x' = ordProj[p] (Monoid.exponent G) := by
    rw [← Subgroup.orderOf_coe x']
    change orderOf ((MulAut.conj z).toMonoidHom x) = _
    rw [orderOf_injective (MulAut.conj z).toMonoidHom (MulAut.conj z).injective x, hx_ord]
  exact hord_x' ▸ Monoid.order_dvd_exponent x'

/-- Any proper non-abelian subgroup containing a Sylow $p$-subgroup is a $p$-witness for `G`. -/
theorem isPWitness_of_sylow_le {p : ℕ} [Fact p.Prime] {H : Subgroup G} (P : Sylow p G)
    (hnc : ¬ IsMulCommutative H) (hH : H < ⊤) (hPH : (P : Subgroup G) ≤ H) :
    IsPWitness G p H := by
  refine isPWitness_of_ordProj_dvd hnc hH ((ordProj_exponent_dvd_exponent_sylow P).trans ?_)
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
  ext
  have hxH : (x : G) ∈ H := hPH x.2
  have hpow := congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨(x : G), hxH⟩ : H))
  simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hpow

/-- A finite group `G` is exponent-critical if and only if there exists a prime `p` dividing
`|G|` for which `G` has no $p$-witness. -/
theorem isExponentCritical_iff_exists_prime_no_pWitness :
    IsExponentCritical G ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ¬ ∃ H : Subgroup G, IsPWitness G p H := by
  have hexp_ne : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hlcm_pos : 0 < properNonAbelianExpLcm G := properNonAbelianExpLcm_pos
  rw [isExponentCritical_iff_not_dvd]
  constructor
  · intro hnotdvd
    rw [← Nat.factorization_le_iff_dvd hexp_ne hlcm_pos.ne'] at hnotdvd
    have hex : ∃ p, (properNonAbelianExpLcm G).factorization p <
        (Monoid.exponent G).factorization p := by
      by_contra hall
      push Not at hall
      exact hnotdvd hall
    obtain ⟨p, hlt⟩ := hex
    have hp_pos : 0 < (Monoid.exponent G).factorization p := Nat.zero_lt_of_lt hlt
    have hp : p.Prime := Nat.prime_of_mem_primeFactors
      (Finsupp.mem_support_iff.mpr hp_pos.ne')
    have hpdvd_exp : p ∣ Monoid.exponent G :=
      (hp.dvd_iff_one_le_factorization hexp_ne).mpr hp_pos
    have hpdvd_card : p ∣ Nat.card G := hpdvd_exp.trans Group.exponent_dvd_nat_card
    refine ⟨p, hp, hpdvd_card, ?_⟩
    rintro ⟨H, hnc, hH, hord⟩
    have hdvdH : Monoid.exponent H ∣ properNonAbelianExpLcm G :=
      exponent_dvd_properNonAbelianExpLcm hH hnc
    have hleH : (Monoid.exponent H).factorization p ≤ (properNonAbelianExpLcm G).factorization p :=
      (Nat.factorization_le_iff_dvd Monoid.exponent_ne_zero_of_finite hlcm_pos.ne').mpr hdvdH p
    have heq_fac : (Monoid.exponent H).factorization p = (Monoid.exponent G).factorization p :=
      Nat.pow_right_injective hp.two_le hord
    omega
  · rintro ⟨p, hp, hpdvd, hno⟩ hdvd
    have : Fact p.Prime := ⟨hp⟩
    have hexp_ge : 1 ≤ (Monoid.exponent G).factorization p := by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpdvd
      have hpdvd_exp : p ∣ Monoid.exponent G := hx ▸ Monoid.order_dvd_exponent x
      exact (hp.dvd_iff_one_le_factorization hexp_ne).mp hpdvd_exp
    have hfac_eq : (properNonAbelianExpLcm G).factorization p =
        (Monoid.exponent G).factorization p :=
      le_antisymm
        ((Nat.factorization_le_iff_dvd hlcm_pos.ne' hexp_ne).mpr
          properNonAbelianExpLcm_dvd_exponent p)
        ((Nat.factorization_le_iff_dvd hexp_ne hlcm_pos.ne').mpr hdvd p)
    have hpdvd_lcm : p ∣ properNonAbelianExpLcm G :=
      (hp.dvd_iff_one_le_factorization hlcm_pos.ne').mpr (hfac_eq ▸ hexp_ge)
    classical
    let S := (Set.toFinite {H : Subgroup G | H < ⊤ ∧ ¬ IsMulCommutative H}).toFinset
    have hexH : ∃ H ∈ S, p ^ (Monoid.exponent G).factorization p ∣ Monoid.exponent H := by
      by_contra hnone
      push Not at hnone
      have hdiv_pos : 0 < properNonAbelianExpLcm G / p :=
        Nat.div_pos (Nat.le_of_dvd hlcm_pos hpdvd_lcm) hp.pos
      have hdiv_each : ∀ H ∈ S, Monoid.exponent H ∣ properNonAbelianExpLcm G / p := by
        intro H hHS
        have hH_dvd : Monoid.exponent H ∣ properNonAbelianExpLcm G := Finset.dvd_lcm hHS
        have hltH : (Monoid.exponent H).factorization p <
            (Monoid.exponent G).factorization p := by
          by_contra hge
          push Not at hge
          exact hnone H hHS
            ((hp.pow_dvd_iff_le_factorization Monoid.exponent_ne_zero_of_finite).mpr hge)
        rw [← Nat.factorization_le_iff_dvd Monoid.exponent_ne_zero_of_finite hdiv_pos.ne']
        intro q
        rw [Nat.factorization_div hpdvd_lcm, Finsupp.tsub_apply]
        by_cases hqp : q = p
        · subst hqp
          rw [hp.factorization_self, hfac_eq]
          omega
        · rw [hp.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp |> Ne.symm), Nat.sub_zero]
          exact (Nat.factorization_le_iff_dvd Monoid.exponent_ne_zero_of_finite hlcm_pos.ne').mpr
            hH_dvd q
      have hlcm_dvd : properNonAbelianExpLcm G ∣ properNonAbelianExpLcm G / p :=
        Finset.lcm_dvd hdiv_each
      have hlt_div : properNonAbelianExpLcm G / p < properNonAbelianExpLcm G :=
        Nat.div_lt_self hlcm_pos hp.one_lt
      exact absurd (Nat.le_of_dvd hdiv_pos hlcm_dvd) (not_le_of_gt hlt_div)
    obtain ⟨H, hHS, hHdvd⟩ := hexH
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hHS
    exact hno ⟨H, isPWitness_of_ordProj_dvd hHS.2 hHS.1 hHdvd⟩

/-- Sufficient criterion: if a prime `p` divides `|G|` and no subgroup is a $p$-witness, then `G`
is exponent-critical. -/
theorem isExponentCritical_of_no_pWitness {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hno : ∀ H : Subgroup G, ¬ IsPWitness G p H) :
    IsExponentCritical G :=
  isExponentCritical_iff_exists_prime_no_pWitness.mpr ⟨p, hp, hdvd, fun ⟨H, hH⟩ ↦ hno H hH⟩

/-- If `G` has no $p$-witness, every proper subgroup containing a Sylow $p$-subgroup is abelian. -/
theorem isMulCommutative_of_no_pWitness_of_sylow_le {p : ℕ} [Fact p.Prime]
    (hno : ¬ ∃ H : Subgroup G, IsPWitness G p H) {H : Subgroup G} (P : Sylow p G)
    (hH : H < ⊤) (hPH : (P : Subgroup G) ≤ H) :
    IsMulCommutative H := by
  by_contra hnc
  exact hno ⟨H, isPWitness_of_sylow_le P hnc hH hPH⟩

/-! ### 4. Abelian Maximal Subgroup, Herstein Solvability, and Dropping Non-Abelian -/

/-- In a non-cyclic finite group `G`, every element lies in a maximal subgroup. -/
theorem exists_isCoatom_mem_of_not_isCyclic (hnc : ¬ IsCyclic G) (g : G) :
    ∃ M : Subgroup G, IsCoatom M ∧ g ∈ M := by
  have hlt : Subgroup.zpowers g < ⊤ :=
    lt_of_le_of_ne le_top fun htop ↦ hnc ⟨g, fun x ↦ by
      have hx : x ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top x
      exact Subgroup.mem_zpowers_iff.mp hx⟩
  obtain ⟨M, hM, hle⟩ := exists_le_coatom_of_lt_top' hlt
  exact ⟨M, hM, hle (Subgroup.mem_zpowers g)⟩

/-- Every finite non-abelian exponent-critical group possesses an abelian maximal subgroup. -/
theorem exists_abelian_isCoatom_of_isExponentCritical (hnc : ¬ IsMulCommutative G)
    (hG : IsExponentCritical G) :
    ∃ M : Subgroup G, IsCoatom M ∧ IsMulCommutative M := by
  have hnotcyc : ¬ IsCyclic G := fun hcyc ↦ hnc inferInstance
  by_contra hno
  push Not at hno
  have hdvd : Monoid.exponent G ∣ properNonAbelianExpLcm G := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
    obtain ⟨M, hM, hgM⟩ := exists_isCoatom_mem_of_not_isCyclic hnotcyc g
    have hMnc : ¬ IsMulCommutative M := hno M hM
    have hMdvd : Monoid.exponent M ∣ properNonAbelianExpLcm G :=
      exponent_dvd_properNonAbelianExpLcm hM.lt_top hMnc
    have hord : orderOf g ∣ Monoid.exponent M := by
      have hcoe : orderOf (⟨g, hgM⟩ : M) = orderOf g := (Subgroup.orderOf_coe ⟨g, hgM⟩).symm
      exact hcoe ▸ Monoid.order_dvd_exponent (⟨g, hgM⟩ : M)
    exact orderOf_dvd_iff_pow_eq_one.mp (hord.trans hMdvd)
  exact (isExponentCritical_iff_not_dvd.mp hG) hdvd

/-- Every finite exponent-critical group is solvable (by Herstein's theorem in the non-abelian
case). -/
theorem isSolvable_of_isExponentCritical (hG : IsExponentCritical G) :
    Group.IsSolvable G := by
  by_cases hcomm : IsMulCommutative G
  · let _ : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
    infer_instance
  · obtain ⟨M, hM, _⟩ := exists_abelian_isCoatom_of_isExponentCritical hcomm hG
    exact PaperLib.Group.isSolvable_of_isCoatom_isMulCommutative hM

end ExponentCritical

/-- Least common multiple of the exponents of all proper subgroups of a finite group `G`. -/
noncomputable def properExpLcm (G : Type*) [Group G] [Finite G] : ℕ := by
  classical
  exact (Set.toFinite {H : Subgroup G | H < ⊤}).toFinset.lcm
    (fun H : Subgroup G ↦ Monoid.exponent H)

section ProperExpLcm

variable {G : Type*} [Group G] [Finite G]

/-- Divisibility characterization of `properExpLcm G`. -/
theorem properExpLcm_dvd_iff {k : ℕ} :
    properExpLcm G ∣ k ↔ ∀ H : Subgroup G, H < ⊤ → Monoid.exponent H ∣ k := by
  classical
  simp only [properExpLcm, Finset.lcm_dvd_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Dropping the non-abelian condition in Definition 1.1 characterizes exactly the nontrivial
cyclic groups of prime-power order. -/
theorem properExpLcm_ne_exponent_iff :
    properExpLcm G ≠ Monoid.exponent G ↔
      ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ IsCyclic G ∧ Nontrivial G := by
  have hdvd_exp : properExpLcm G ∣ Monoid.exponent G :=
    properExpLcm_dvd_iff.mpr fun H _ ↦ exponent_subgroup_dvd H
  have hexp_pos : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  constructor
  · intro hne
    have hcyc : IsCyclic G := by
      by_contra hnc
      have hdvd : Monoid.exponent G ∣ properExpLcm G := by
        refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
        obtain ⟨M, hM, hgM⟩ := exists_isCoatom_mem_of_not_isCyclic hnc g
        have hMdvd : Monoid.exponent M ∣ properExpLcm G :=
          properExpLcm_dvd_iff.mp dvd_rfl M hM.lt_top
        have hord : orderOf g ∣ Monoid.exponent M := by
          have hcoe : orderOf (⟨g, hgM⟩ : M) = orderOf g := (Subgroup.orderOf_coe ⟨g, hgM⟩).symm
          exact hcoe ▸ Monoid.order_dvd_exponent (⟨g, hgM⟩ : M)
        exact orderOf_dvd_iff_pow_eq_one.mp (hord.trans hMdvd)
      exact hne (Nat.dvd_antisymm hdvd_exp hdvd)
    have hnt : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hexp1 : Monoid.exponent G = 1 := Monoid.exp_eq_one_iff.mpr hsub
      have hlcm1 : properExpLcm G = 1 := Nat.dvd_one.mp (hexp1 ▸ hdvd_exp)
      exact hne (hlcm1.trans hexp1.symm)
    have hcard_gt1 : 1 < Nat.card G := Finite.one_lt_card
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard_gt1.ne'
    have hcard_pow : ∃ k : ℕ, Nat.card G = p ^ k := by
      by_contra hnotpow
      obtain ⟨q, hq, hqdvd, hqp⟩ : ∃ q, q.Prime ∧ q ∣ Nat.card G ∧ q ≠ p := by
        by_contra hnoq
        push Not at hnoq
        have hpf : (Nat.card G).primeFactors = {p} := by
          ext r
          simp only [Nat.mem_primeFactors, Finset.mem_singleton]
          exact ⟨fun ⟨hr, hrdvd, _⟩ ↦ hnoq r hr hrdvd,
            fun hr ↦ hr ▸ ⟨hp, hpdvd, Nat.card_pos.ne'⟩⟩
        refine hnotpow ⟨(Nat.card G).factorization p, ?_⟩
        have hprod := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := G)).ne'
        rw [hpf, Finset.prod_singleton] at hprod
        exact hprod
      have hexp_eq : Monoid.exponent G = Nat.card G := by
        obtain ⟨g, hg⟩ := hcyc
        have hord : orderOf g = Nat.card G := by
          rw [← Nat.card_zpowers]
          have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
          rw [htop, Subgroup.card_top]
        exact Nat.dvd_antisymm Group.exponent_dvd_nat_card (hord ▸ Monoid.order_dvd_exponent g)
      have hdiv_all : Monoid.exponent G ∣ properExpLcm G := by
        rw [hexp_eq]
        have hP_lt : ∀ (r : ℕ) [Fact r.Prime] (R : Sylow r G),
            (R : Subgroup G) < ⊤ → ordProj[r] (Nat.card G) ∣ properExpLcm G := by
          intro r _ R hRlt
          have hRdvd : Monoid.exponent (R : Subgroup G) ∣ properExpLcm G :=
            properExpLcm_dvd_iff.mp dvd_rfl (R : Subgroup G) hRlt
          have hRcyc : IsCyclic (R : Subgroup G) := inferInstance
          obtain ⟨y, hy⟩ := hRcyc
          have hRord : orderOf y = Nat.card R := by
            rw [← Nat.card_zpowers]
            have htop : Subgroup.zpowers y = ⊤ := eq_top_iff.mpr fun x _ ↦ hy x
            rw [htop, Subgroup.card_top]
          have hRcard : Nat.card R = ordProj[r] (Nat.card G) := R.card_eq_multiplicity
          rw [← hRcard, ← hRord]
          exact (Monoid.order_dvd_exponent y).trans hRdvd
        have hpos_lcm : 0 < properExpLcm G := Nat.pos_of_dvd_of_pos hdvd_exp hexp_pos
        rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' hpos_lcm.ne']
        intro r
        by_cases hr : r.Prime
        · have : Fact r.Prime := ⟨hr⟩
          obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r G))
          have hRlt : (R : Subgroup G) < ⊤ := by
            refine lt_of_le_of_ne le_top fun htop ↦ ?_
            have hRcard : Nat.card R = Nat.card G := by rw [htop, Subgroup.card_top]
            have hcard_pow_r := R.card_eq_multiplicity
            rw [hRcard] at hcard_pow_r
            by_cases hrp : r = p
            · subst hrp
              have : q ∣ r ^ (Nat.card G).factorization r := hcard_pow_r ▸ hqdvd
              exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this))
            · have : p ∣ r ^ (Nat.card G).factorization r := hcard_pow_r ▸ hpdvd
              exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow this)).symm
          exact (hr.pow_dvd_iff_le_factorization hpos_lcm.ne').mp (hP_lt r R hRlt)
        · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact hne (Nat.dvd_antisymm hdvd_exp hdiv_all)
    obtain ⟨k, hk⟩ := hcard_pow
    exact ⟨p, hp, IsPGroup.of_card hk, hcyc, hnt⟩
  · rintro ⟨p, hp, hP, hcyc, hnt⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := hcyc
    have hord_g : orderOf g = Nat.card G := by
      rw [← Nat.card_zpowers]
      have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
      rw [htop, Subgroup.card_top]
    have hexp_eq : Monoid.exponent G = Nat.card G :=
      Nat.dvd_antisymm Group.exponent_dvd_nat_card (hord_g ▸ Monoid.order_dvd_exponent g)
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    have hk_pos : 1 ≤ k := by
      have h1 : 1 < Nat.card G := Finite.one_lt_card
      rw [hk] at h1
      by_contra h0
      have hk0 : k = 0 := by omega
      simp [hk0] at h1
    have hlcm_dvd : properExpLcm G ∣ p ^ (k - 1) := by
      refine properExpLcm_dvd_iff.mpr fun H hH ↦ ?_
      have hH_p : IsPGroup p H := hP.to_subgroup H
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hH_p
      have hcard_lt : Nat.card H < Nat.card G := by
        have hdvd := Subgroup.card_subgroup_dvd_card H
        refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd) fun heq ↦ ?_
        exact hH.ne (Subgroup.eq_top_of_card_eq H heq)
      rw [hj, hk] at hcard_lt
      have hj_le : j ≤ k - 1 := by
        have hjlt : j < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hcard_lt
        omega
      exact Group.exponent_dvd_nat_card.trans (hj ▸ pow_dvd_pow p hj_le)
    intro heq
    rw [heq, hexp_eq, hk] at hlcm_dvd
    have hle : k ≤ k - 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hlcm_dvd
    omega

end ProperExpLcm

/-! ### 5. Type $\mathcal{A}$ and Type $\mathcal{B}$ Exponent-Critical $p$-Groups -/

/-- An exponent-critical finite group has *type $\mathcal{A}$* if it has a unique abelian
maximal subgroup. -/
def IsTypeA (G : Type*) [Group G] [Finite G] : Prop :=
  IsExponentCritical G ∧ ∃! M : Subgroup G, IsCoatom M ∧ IsMulCommutative M

/-- An exponent-critical finite group has *type $\mathcal{B}$* if it has at least two distinct
abelian maximal subgroups. -/
def IsTypeB (G : Type*) [Group G] [Finite G] : Prop :=
  IsExponentCritical G ∧
    ∃ M₁ M₂ : Subgroup G, IsCoatom M₁ ∧ IsMulCommutative M₁ ∧
      IsCoatom M₂ ∧ IsMulCommutative M₂ ∧ M₁ ≠ M₂

/-- Definitional expansion of `IsTypeA`. -/
theorem isTypeA_def (G : Type*) [Group G] [Finite G] :
    IsTypeA G = (IsExponentCritical G ∧ ∃! M : Subgroup G, IsCoatom M ∧ IsMulCommutative M) := by
  rfl

/-- Definitional expansion of `IsTypeB`. -/
theorem isTypeB_def (G : Type*) [Group G] [Finite G] :
    IsTypeB G =
      (IsExponentCritical G ∧
        ∃ M₁ M₂ : Subgroup G, IsCoatom M₁ ∧ IsMulCommutative M₁ ∧
          IsCoatom M₂ ∧ IsMulCommutative M₂ ∧ M₁ ≠ M₂) := by rfl

section TypeAB

variable {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']

/-- Unfolding equivalence for `IsTypeA`. -/
@[simp]
theorem isTypeA_iff :
    IsTypeA G ↔ IsExponentCritical G ∧ ∃! M : Subgroup G, IsCoatom M ∧ IsMulCommutative M := by
  rfl

/-- Unfolding equivalence for `IsTypeB`. -/
@[simp]
theorem isTypeB_iff :
    IsTypeB G ↔
      IsExponentCritical G ∧
        ∃ M₁ M₂ : Subgroup G, IsCoatom M₁ ∧ IsMulCommutative M₁ ∧
          IsCoatom M₂ ∧ IsMulCommutative M₂ ∧ M₁ ≠ M₂ := by rfl

/-- Every type-$\mathcal{A}$ group is exponent-critical. -/
theorem IsTypeA.isExponentCritical (h : IsTypeA G) : IsExponentCritical G := h.1

/-- Every type-$\mathcal{B}$ group is exponent-critical. -/
theorem IsTypeB.isExponentCritical (h : IsTypeB G) : IsExponentCritical G := h.1

/-- Type $\mathcal{A}$ and Type $\mathcal{B}$ are mutually exclusive. -/
theorem not_isTypeA_and_isTypeB : ¬ (IsTypeA G ∧ IsTypeB G) := by
  rintro ⟨⟨_, M, _, huniq⟩, ⟨_, M₁, M₂, h1c, h1a, h2c, h2a, hne⟩⟩
  exact hne ((huniq M₁ ⟨h1c, h1a⟩).trans (huniq M₂ ⟨h2c, h2a⟩).symm)

/-- Every non-abelian finite exponent-critical group has either type $\mathcal{A}$ or
type $\mathcal{B}$. -/
theorem isTypeA_or_isTypeB_of_isExponentCritical (hnc : ¬ IsMulCommutative G)
    (hG : IsExponentCritical G) :
    IsTypeA G ∨ IsTypeB G := by
  obtain ⟨M, hMc, hMa⟩ := exists_abelian_isCoatom_of_isExponentCritical hnc hG
  by_cases huniq : ∀ M' : Subgroup G, IsCoatom M' ∧ IsMulCommutative M' → M' = M
  · exact Or.inl ⟨hG, M, ⟨hMc, hMa⟩, huniq⟩
  · push Not at huniq
    obtain ⟨M', ⟨hM'c, hM'a⟩, hne⟩ := huniq
    exact Or.inr ⟨hG, M', M, hM'c, hM'a, hMc, hMa, hne⟩

/-- `IsTypeA` transfers along group isomorphisms. -/
theorem IsTypeA.of_mulEquiv (h : IsTypeA G) (e : G ≃* G') : IsTypeA G' := by
  obtain ⟨hG, M, ⟨hMc, hMa⟩, huniq⟩ := h
  let iso : Subgroup G ≃o Subgroup G' := subgroupOrderIsoOfMulEquiv e
  have hcomm : ∀ K : Subgroup G, IsMulCommutative K ↔ IsMulCommutative (iso K) := by
    intro K
    let eK : K ≃* iso K := Subgroup.equivMapOfInjective K e.toMonoidHom e.injective
    exact ⟨fun _ ↦ ⟨⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := eK.surjective x
        obtain ⟨b, rfl⟩ := eK.surjective y
        rw [← map_mul, ← map_mul, mul_comm']⟩⟩,
      fun _ ↦ ⟨⟨fun x y ↦ eK.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩⟩
  refine ⟨hG.of_mulEquiv e, iso M, ⟨(iso.isCoatom_iff M).mpr hMc, (hcomm M).mp hMa⟩,
    fun M' ⟨hM'c, hM'a⟩ ↦ ?_⟩
  have heq : iso.symm M' = M := by
    refine huniq (iso.symm M') ⟨?_, ?_⟩
    · exact (iso.isCoatom_iff (iso.symm M')).mp
        (by simpa only [OrderIso.apply_symm_apply] using hM'c)
    · refine (hcomm (iso.symm M')).mpr ?_
      rw [OrderIso.apply_symm_apply]
      exact hM'a
  have := congrArg iso heq
  simpa only [OrderIso.apply_symm_apply] using this

/-- `IsTypeA` is invariant under group isomorphism. -/
theorem isTypeA_congr (e : G ≃* G') : IsTypeA G ↔ IsTypeA G' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- `IsTypeB` transfers along group isomorphisms. -/
theorem IsTypeB.of_mulEquiv (h : IsTypeB G) (e : G ≃* G') : IsTypeB G' := by
  obtain ⟨hG, M₁, M₂, h1c, h1a, h2c, h2a, hne⟩ := h
  let iso : Subgroup G ≃o Subgroup G' := subgroupOrderIsoOfMulEquiv e
  have hcomm : ∀ K : Subgroup G, IsMulCommutative K → IsMulCommutative (iso K) := by
    intro K _
    let eK : K ≃* iso K := Subgroup.equivMapOfInjective K e.toMonoidHom e.injective
    exact ⟨⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := eK.surjective x
      obtain ⟨b, rfl⟩ := eK.surjective y
      rw [← map_mul, ← map_mul, mul_comm']⟩⟩
  exact ⟨hG.of_mulEquiv e, iso M₁, iso M₂,
    (iso.isCoatom_iff M₁).mpr h1c, hcomm M₁ h1a, (iso.isCoatom_iff M₂).mpr h2c, hcomm M₂ h2a,
    fun heq ↦ hne (iso.injective heq)⟩

/-- `IsTypeB` is invariant under group isomorphism. -/
theorem isTypeB_congr (e : G ≃* G') : IsTypeB G ↔ IsTypeB G' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- In a finite $p$-group `P`, there exists an element of order equal to `Monoid.exponent P`. -/
theorem exists_orderOf_eq_exponent_of_isPGroup {p : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) :
    ∃ a : P, orderOf a = Monoid.exponent P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hexp_dvd : Monoid.exponent P ∣ p ^ k := hk ▸ Group.exponent_dvd_nat_card
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hexp_dvd
  obtain ⟨a, ha⟩ := hp.exists_orderOf_eq_pow_factorization_exponent (G := P)
  refine ⟨a, ?_⟩
  rw [ha, hm, hp.factorization_pow, Finsupp.single_eq_same]

/-- A finite non-abelian $p$-group `P` is exponent-critical if and only if every maximal subgroup
containing an element of maximal order `Monoid.exponent P` is abelian. -/
theorem isExponentCritical_pGroup_iff_forall_isCoatom {p : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P) :
    IsExponentCritical P ↔
      ∀ M : Subgroup P, IsCoatom M → (∃ a ∈ M, orderOf a = Monoid.exponent P) →
        IsMulCommutative M := by
  have : Fact p.Prime := ⟨hp⟩
  have hordProj_P : ordProj[p] (Monoid.exponent P) = Monoid.exponent P := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ Group.exponent_dvd_nat_card)
    rw [hm, Nat.ordProj_self_pow hp]
  constructor
  · intro hcrit M hM ⟨a, haM, haord⟩
    by_contra hMnc
    have hMexp : Monoid.exponent M = Monoid.exponent P := by
      refine Nat.dvd_antisymm (exponent_subgroup_dvd M) ?_
      have hcoe : orderOf (⟨a, haM⟩ : M) = orderOf a := (Subgroup.orderOf_coe ⟨a, haM⟩).symm
      rw [← haord, ← hcoe]
      exact Monoid.order_dvd_exponent (⟨a, haM⟩ : M)
    have hW : IsPWitness P p M := isPWitness_of_exponent_eq hMnc hM.lt_top hMexp
    obtain ⟨q, hq, hqdvd, hno⟩ := isExponentCritical_iff_exists_prime_no_pWitness.mp hcrit
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hk ▸ hqdvd))
    exact hno ⟨M, hqp ▸ hW⟩
  · intro hall
    have hnt : Nontrivial P := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnc inferInstance
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    have hk_pos : 1 ≤ k := by
      have h1 : 1 < Nat.card P := Finite.one_lt_card
      rw [hk] at h1
      by_contra h0
      have hk0 : k = 0 := by omega
      simp [hk0] at h1
    have hpdvd : p ∣ Nat.card P := hk ▸ dvd_pow_self p (by omega)
    refine isExponentCritical_of_no_pWitness hp hpdvd fun H ⟨hHnc, hHlt, hHord⟩ ↦ ?_
    obtain ⟨M, hM, hHM⟩ := exists_le_coatom_of_lt_top' hHlt
    have hordProj_H : ordProj[p] (Monoid.exponent H) = Monoid.exponent H := by
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hP.to_subgroup H)
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hj ▸ Group.exponent_dvd_nat_card)
      rw [hm, Nat.ordProj_self_pow hp]
    have hHexp : Monoid.exponent H = Monoid.exponent P := by
      rw [← hordProj_H, ← hordProj_P, hHord]
    obtain ⟨a, haord⟩ := exists_orderOf_eq_exponent_of_isPGroup hp (hP.to_subgroup H)
    have haM : (a : P) ∈ M := hHM a.2
    have ha_ordP : orderOf (a : P) = Monoid.exponent P := by
      rw [Subgroup.orderOf_coe a, haord, hHexp]
    have hMcomm : IsMulCommutative M := hall M hM ⟨(a : P), haM, ha_ordP⟩
    exact hHnc ⟨⟨fun x y ↦ Subtype.ext (by
      have hcomm := congrArg (Subtype.val : M → P)
        (mul_comm' (⟨(x : P), hHM x.2⟩ : M) (⟨(y : P), hHM y.2⟩ : M))
      simpa only [Subgroup.coe_mul] using hcomm)⟩⟩

/-- In a finite exponent-critical $p$-group `P`, every proper subgroup containing an element of
order `Monoid.exponent P` is abelian. -/
theorem isMulCommutative_of_lt_top_of_mem_maxOrder {p : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hcrit : IsExponentCritical P) {H : Subgroup P} (hH : H < ⊤)
    {a : P} (haH : a ∈ H) (haord : orderOf a = Monoid.exponent P) :
    IsMulCommutative H := by
  by_cases hPcomm : IsMulCommutative P
  · exact inferInstance
  · obtain ⟨M, hM, hHM⟩ := exists_le_coatom_of_lt_top' hH
    have hMcomm : IsMulCommutative M :=
      (isExponentCritical_pGroup_iff_forall_isCoatom hp hP hPcomm).mp hcrit M hM
        ⟨a, hHM haH, haord⟩
    exact ⟨⟨fun x y ↦ Subtype.ext (by
      have hcomm := congrArg (Subtype.val : M → P)
        (mul_comm' (⟨(x : P), hHM x.2⟩ : M) (⟨(y : P), hHM y.2⟩ : M))
      simpa only [Subgroup.coe_mul] using hcomm)⟩⟩

end TypeAB

/-! ### 6. Introductory Concrete Examples ($D_{16}$ and $D_{24}$) -/

section IntroExamples

/-- The dihedral group `DihedralGroup 8` ($D_{16}$ of order $16$) has exponent $8$. -/
theorem exponent_dihedralGroup_eight : Monoid.exponent (DihedralGroup 8) = 8 := by
  rw [DihedralGroup.exponent]
  decide

/-- `DihedralGroup 8` ($D_{16}$ of order $16$) is exponent-critical: it has exponent $8$, while
every proper subgroup containing an element of order $8$ is contained in the cyclic rotation
subgroup of order $8$ and hence abelian. -/
theorem isExponentCritical_dihedralGroup_eight :
    IsExponentCritical (DihedralGroup 8) := by
  have hP : IsPGroup 2 (DihedralGroup 8) :=
    IsPGroup.of_card (n := 4) (by rw [Nat.card_eq_fintype_card, DihedralGroup.card]; rfl)
  have hnc : ¬ IsMulCommutative (DihedralGroup 8) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  rw [isExponentCritical_pGroup_iff_forall_isCoatom Nat.prime_two hP hnc]
  intro M hM ⟨a, haM, haord⟩
  rw [exponent_dihedralGroup_eight] at haord
  have hord8 : ∀ x : DihedralGroup 8, orderOf x = 8 →
      ∃ k : ZMod 8, x = DihedralGroup.r k ∧ k.val % 2 = 1 := by
    intro x hx
    cases x with
    | r k =>
      refine ⟨k, rfl, ?_⟩
      have hne : k.val % 2 ≠ 0 := by
        intro h0
        have hpow4 : ∀ j : ZMod 8, j.val % 2 = 0 → (DihedralGroup.r j) ^ 4 = 1 := by decide
        have hdvd4 : orderOf (DihedralGroup.r k) ∣ 4 :=
          orderOf_dvd_iff_pow_eq_one.mpr (hpow4 k h0)
        rw [hx] at hdvd4
        exact absurd hdvd4 (by decide)
      omega
    | sr k =>
      rw [DihedralGroup.orderOf_sr] at hx
      exact absurd hx (by decide)
  obtain ⟨k, rfl, hk⟩ := hord8 a haord
  have hr1 : DihedralGroup.r (1 : ZMod 8) ∈ M := by
    have hgen : ∀ j : ZMod 8, j.val % 2 = 1 →
        ∃ t : Fin 8, (DihedralGroup.r j) ^ t.1 = DihedralGroup.r 1 := by decide
    obtain ⟨t, ht⟩ := hgen k hk
    exact ht ▸ M.pow_mem haM t.1
  have hall_r : ∀ i : ZMod 8, DihedralGroup.r i ∈ M := by
    intro i
    have hi : (DihedralGroup.r (1 : ZMod 8)) ^ i.val = DihedralGroup.r i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    exact hi ▸ M.pow_mem hr1 i.val
  have hno_sr : ∀ i : ZMod 8, DihedralGroup.sr i ∉ M := by
    intro i hsr
    refine hM.lt_top.ne (eq_top_iff.mpr fun g _ ↦ ?_)
    cases g with
    | r j => exact hall_r j
    | sr j =>
      have hmul : DihedralGroup.r (i - j) * DihedralGroup.sr i = DihedralGroup.sr j := by
        rw [DihedralGroup.r_mul_sr]
        congr 1
        ring
      exact hmul ▸ M.mul_mem (hall_r (i - j)) hsr
  refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
  rcases hx : (x : DihedralGroup 8) with i | i
  · rcases hy : (y : DihedralGroup 8) with j | j
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, hx, hy, DihedralGroup.r_mul_r,
        DihedralGroup.r_mul_r, add_comm]
    · exact False.elim (hno_sr j (hy ▸ y.2))
  · exact False.elim (hno_sr i (hx ▸ x.2))

/-- The dihedral group `DihedralGroup 12` ($D_{24}$ of order $24$) has exponent $12$. -/
theorem exponent_dihedralGroup_twelve : Monoid.exponent (DihedralGroup 12) = 12 := by
  rw [DihedralGroup.exponent]
  decide

/-- `DihedralGroup 12` ($D_{24}$ of order $24$) is not exponent-critical: it has exponent $12$,
and contains proper non-abelian subgroups isomorphic to $D_{12}$ (exponent $6$) and $D_8$
(exponent $4$), whose exponents have lcm $12$. -/
theorem not_isExponentCritical_dihedralGroup_twelve :
    ¬ IsExponentCritical (DihedralGroup 12) := by
  rw [isExponentCritical_iff_not_dvd, not_not, exponent_dihedralGroup_twelve]
  let H₁ : Subgroup (DihedralGroup 12) :=
    Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 12))
  let H₂ : Subgroup (DihedralGroup 12) :=
    Subgroup.closure ({DihedralGroup.r 3, DihedralGroup.sr 0} : Set (DihedralGroup 12))
  have hH₁_lt : H₁ < ⊤ := by
    let cast₂ : ZMod 12 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)).toAddMonoidHom
    let f : DihedralGroup 12 →* Multiplicative (ZMod 2) :=
      { toFun := fun g ↦ match g with
          | DihedralGroup.r i => Multiplicative.ofAdd (cast₂ i)
          | DihedralGroup.sr i => Multiplicative.ofAdd (cast₂ i)
        map_one' := by
          change Multiplicative.ofAdd (cast₂ 0) = 1
          rw [map_zero, ofAdd_zero]
        map_mul' := by
          have hsub : ∀ a b : ZMod 2, b - a = a + b := by decide
          rintro (i | i) (j | j) <;>
            simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
              DihedralGroup.sr_mul_sr, map_add, map_sub, hsub, ofAdd_add] }
    have hle : H₁ ≤ f.ker := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, MonoidHom.mem_ker] <;> decide
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have h1 : f (DihedralGroup.r 1) = 1 := MonoidHom.mem_ker.mp (hle (htop ▸ Subgroup.mem_top _))
    revert h1
    decide
  have hH₁_nc : ¬ IsMulCommutative H₁ := fun h ↦ by
    have hr : DihedralGroup.r 2 ∈ H₁ := Subgroup.subset_closure (by simp)
    have hs : DihedralGroup.sr 0 ∈ H₁ := Subgroup.subset_closure (by simp)
    have hmul : (DihedralGroup.r 2 : DihedralGroup 12) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 2 :=
      congrArg Subtype.val (h.is_comm.comm (⟨DihedralGroup.r 2, hr⟩ : H₁) ⟨DihedralGroup.sr 0, hs⟩)
    revert hmul
    decide
  have hH₂_lt : H₂ < ⊤ := by
    let cast₃ : ZMod 12 →+ ZMod 3 := (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)).toAddMonoidHom
    let K : Subgroup (DihedralGroup 12) :=
      { carrier := {g | match g with
          | DihedralGroup.r i => cast₃ i = 0
          | DihedralGroup.sr i => cast₃ i = 0}
        mul_mem' := by
          rintro (i | i) (j | j) hi hj <;>
            simp only [Set.mem_ofPred_eq, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
              DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] at hi hj ⊢ <;>
            simp [map_add, map_sub, hi, hj]
        one_mem' := by
          change cast₃ 0 = 0
          exact map_zero _
        inv_mem' := by
          rintro (i | i) hi
          · change cast₃ (-i) = 0
            have hi' : cast₃ i = 0 := hi
            simp [map_neg, hi']
          · exact hi }
    have hle : H₂ ≤ K := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl) <;> change cast₃ _ = 0 <;> decide
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have h1 : cast₃ 1 = 0 := hle (htop ▸ Subgroup.mem_top (DihedralGroup.r 1))
    revert h1
    decide
  have hH₂_nc : ¬ IsMulCommutative H₂ := fun h ↦ by
    have hr : DihedralGroup.r 3 ∈ H₂ := Subgroup.subset_closure (by simp)
    have hs : DihedralGroup.sr 0 ∈ H₂ := Subgroup.subset_closure (by simp)
    have hmul : (DihedralGroup.r 3 : DihedralGroup 12) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 3 :=
      congrArg Subtype.val (h.is_comm.comm (⟨DihedralGroup.r 3, hr⟩ : H₂) ⟨DihedralGroup.sr 0, hs⟩)
    revert hmul
    decide
  have hdvd3 : 3 ∣ properNonAbelianExpLcm (DihedralGroup 12) := by
    have hr : DihedralGroup.r 2 ∈ H₁ := Subgroup.subset_closure (by simp)
    have hord : orderOf (DihedralGroup.r (2 : ZMod 12)) = 6 := by
      rw [DihedralGroup.orderOf_r]; decide
    have h6dvd : 6 ∣ Monoid.exponent H₁ := by
      rw [← hord, Subgroup.orderOf_coe (⟨DihedralGroup.r 2, hr⟩ : H₁)]
      exact Monoid.order_dvd_exponent (⟨DihedralGroup.r 2, hr⟩ : H₁)
    exact (by decide : 3 ∣ 6).trans
      (h6dvd.trans (exponent_dvd_properNonAbelianExpLcm hH₁_lt hH₁_nc))
  have hdvd4 : 4 ∣ properNonAbelianExpLcm (DihedralGroup 12) := by
    have hr : DihedralGroup.r 3 ∈ H₂ := Subgroup.subset_closure (by simp)
    have hord : orderOf (DihedralGroup.r (3 : ZMod 12)) = 4 := by
      rw [DihedralGroup.orderOf_r]; decide
    have h4dvd : 4 ∣ Monoid.exponent H₂ := by
      rw [← hord, Subgroup.orderOf_coe (⟨DihedralGroup.r 3, hr⟩ : H₂)]
      exact Monoid.order_dvd_exponent (⟨DihedralGroup.r 3, hr⟩ : H₂)
    exact h4dvd.trans (exponent_dvd_properNonAbelianExpLcm hH₂_lt hH₂_nc)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 4) hdvd3 hdvd4

end IntroExamples

end Papers.arxiv_2401_07834
