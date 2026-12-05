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

public import Mathlib.GroupTheory.Complement
public import Papers.arxiv_2401_07834.Defs
public import Papers.arxiv_2401_07834.PGroupsTypeB
public import Papers.arxiv_2401_07834.UniversalGroup

import PaperLib.GroupTheory.Finite.MinimalNonAbelian
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.Solvable.DerivedLength
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.Group
import Papers.arxiv_2401_07834.RightCommutator

/-!
# Exponent-Critical $p$-Groups of Type $\mathcal{A}$: Structure, Characterization, and Maximality

This module formalizes the structure of type-$\mathcal{A}$ exponent-critical $p$-groups, their
universal-quotient characterization, the repaired maximality corollary, and concrete examples
from Section 4 of Simon R. Blackburn, William Cocke, Andrew Misseldine, and Geetha Venkataraman,
*Exponent-Critical Groups* (`arXiv:2401.07834`).

## Main declarations

* `Papers.arxiv_2401_07834.two_le_of_isTypeA_exponent_eq_pow`,
  `Papers.arxiv_2401_07834.not_exists_isTypeA_exponent_prime`: every finite non-abelian
  type-$\mathcal{A}$ $p$-group has exponent $p^m$ with $m \ge 2$.
* `Papers.arxiv_2401_07834.isTypeA_maximal_abelian_normal_contains_maxOrder`,
  `Papers.arxiv_2401_07834.isTypeA_maximal_isComplement_cyclic_prod`,
  `Papers.arxiv_2401_07834.isTypeA_maximal_mulEquiv_cyclic_prod`,
  `Papers.arxiv_2401_07834.isTypeA_commutator_abelian_exponent_dvd`: Lemma 4.3 on the unique
  abelian maximal subgroup $A \cong Z_{p^m} \times S$ and derived subgroup $P'$.
* `Papers.arxiv_2401_07834.exists_mem_universalNormalSetN_mulEquiv_of_isTypeA`,
  `Papers.arxiv_2401_07834.isExponentCritical_quotient_of_mem_universalNormalSetN`,
  `Papers.arxiv_2401_07834.not_exists_isTypeA_two_exponent_four`,
  `Papers.arxiv_2401_07834.isTypeA_quotient_of_mem_universalNormalSetN`: Theorem E parts (i),
  (ii), and (iii).
* `Papers.arxiv_2401_07834.not_isTypeA_quotient_universalSubgroupD_two_two`: counterexample at
  $(p, m) = (2, 2)$ showing $U / D$ has order $8$ and type $\mathcal{B}$ rather than type
  $\mathcal{A}$.
* `Papers.arxiv_2401_07834.natCard_le_of_isTypeA`,
  `Papers.arxiv_2401_07834.exists_unique_largest_isTypeA`: repaired Corollary 4.7 under
  $2 \le m$ and ($p \ne 2 \lor 3 \le m$).
* `Papers.arxiv_2401_07834.isTypeA_dihedralGroup_eight`,
  `Papers.arxiv_2401_07834.isTypeA_universalQuotientD_three_two`: concrete type-$\mathcal{A}$
  witnesses ($D_{16}$ of order $16$ and $U(3, 2) / D(3, 2)$ of order $81$).

## Source correspondence

* `main.tex` (`arXiv:2401.07834`):
  * `\label{lem:Type_B_basic_facts}` (Lemma 4.3, lines 314–330):
    `isTypeA_maximal_abelian_normal_contains_maxOrder`,
    `isTypeA_maximal_isComplement_cyclic_prod`, `isTypeA_maximal_mulEquiv_cyclic_prod`,
    `isTypeA_commutator_abelian_exponent_dvd`.
  * `\label{prevthm:primetypeA}` (Theorem E, lines 123–130, proof lines 437–495):
    `exists_mem_universalNormalSetN_mulEquiv_of_isTypeA`,
    `isExponentCritical_quotient_of_mem_universalNormalSetN`,
    `not_exists_isTypeA_two_exponent_four`, `isTypeA_quotient_of_mem_universalNormalSetN`.
  * Corollary 4.7 (lines 496–501): `natCard_le_of_isTypeA`, `exists_unique_largest_isTypeA`,
    together with the counterexamples `not_isTypeA_quotient_universalSubgroupD_two_two` and
    `not_exists_isTypeA_exponent_prime`.

## Formalization Notes

* Corollary 4.7 (`main.tex`, lines 496–501) omits the side
  conditions $m \ge 2$ and ($p$ odd or $m \ge 3$) from Theorem E(iii): at $(p, m) = (2, 2)$,
  $D \in \mathcal{N}$ and $|U / D| = 8$, yet $U / D$ has type $\mathcal{B}$ rather than type
  $\mathcal{A}$ (`not_isTypeA_quotient_universalSubgroupD_two_two`), and no non-abelian
  type-$\mathcal{A}$ $p$-group exists at $m = 1$ (`not_exists_isTypeA_exponent_prime`) or
  $(p, m) = (2, 2)$ (`not_exists_isTypeA_two_exponent_four`). The repaired statement holds under
  $2 \le m$ and ($p \ne 2 \lor 3 \le m$) (`exists_unique_largest_isTypeA`).
-/

public section

namespace Papers.arxiv_2401_07834

open scoped IsMulCommutative commutatorElement

/-! ### 1. Lower Bound on Exponent and Lemma 4.3 -/

section TypeABasicFacts

private lemma isMulCommutative_of_le' {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    [IsMulCommutative K] : IsMulCommutative H :=
  ⟨⟨fun x y ↦ Subtype.ext (by
    have h := congrArg (Subtype.val : K → G) (mul_comm' (⟨x.1, hHK x.2⟩ : K) ⟨y.1, hHK y.2⟩)
    simpa only [Subgroup.coe_mul] using h)⟩⟩

private def mulZModCongr {a b : ℕ} (h : a = b) :
    Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) := by
  subst h
  exact MulEquiv.refl _

private lemma isCoatom_comap_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {M : Subgroup H} (hM : IsCoatom M) : IsCoatom (M.comap f) := by
  refine ⟨fun htop ↦ hM.1 (eq_top_iff.mpr fun y _ ↦ ?_), fun K hK ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ M.comap f := htop ▸ Subgroup.mem_top x
    exact hx
  · have hmap_lt : M < K.map f := by
      refine lt_of_le_of_ne (fun y hy ↦ ?_) fun heq ↦ hK.ne (le_antisymm hK.le fun x hx ↦ ?_)
      · obtain ⟨x, rfl⟩ := hf y
        exact ⟨x, hK.le hy, rfl⟩
      · have hfx : f x ∈ K.map f := ⟨x, hx, rfl⟩
        exact heq ▸ hfx
    have hmap_top : K.map f = ⊤ := hM.2 (K.map f) hmap_lt
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨k, hkK, hfk⟩ := (hmap_top ▸ Subgroup.mem_top (f x) : f x ∈ K.map f)
    have hker : k⁻¹ * x ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfk, inv_mul_cancel]
    have hker_le : f.ker ≤ K := fun z hz ↦
      hK.le (by simp [Subgroup.mem_comap, MonoidHom.mem_ker.mp hz])
    have hmul : k * (k⁻¹ * x) = x := by group
    exact hmul ▸ K.mul_mem hkK (hker_le hker)

private lemma pow_pred_eq_one_of_orderOf_ne {p m : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    (hexp : Monoid.exponent P = p ^ m) {x : P} (hne : orderOf x ≠ p ^ m) :
    x ^ (p ^ (m - 1)) = 1 := by
  have hdvd : orderOf x ∣ p ^ m := hexp ▸ Monoid.order_dvd_exponent x
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_lt : k < m := lt_of_le_of_ne hk_le fun hkm ↦ hne (hk.trans (hkm ▸ rfl))
  exact orderOf_dvd_iff_pow_eq_one.mp (hk ▸ pow_dvd_pow p (by omega))

/-- Every finite non-abelian type-$\mathcal{A}$ $p$-group of exponent $p^m$ satisfies
$2 \le m$. -/
theorem two_le_of_isTypeA_exponent_eq_pow {p m : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ m) (hA : IsTypeA P) : 2 ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  by_contra hlt
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm01 with rfl | rfl
  · rw [pow_zero] at hexp
    have hsub : Subsingleton P := Monoid.exp_eq_one_iff.mp hexp
    exact hnc inferInstance
  · rw [pow_one] at hexp
    have hmin : Group.IsMinimalNonAbelian P := by
      rw [Group.isMinimalNonAbelian_iff]
      refine ⟨hnc, fun H hH ↦ ?_⟩
      obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH.ne
      have hM_ne_bot : M ≠ ⊥ := by
        intro hbot
        have hidx : M.index = p := (hP.normal_and_index_eq_prime_of_isCoatom hM).2
        have hcard : Nat.card P = p := by
          have h := M.index_mul_card
          rw [hidx, hbot, Subgroup.card_bot, mul_one] at h
          exact h.symm
        have hcyc : IsCyclic P := isCyclic_of_prime_card hcard
        exact hnc inferInstance
      obtain ⟨x, hxM, hx1⟩ : ∃ x ∈ M, x ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hM_ne_bot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
      have hx_ord : orderOf x = Monoid.exponent P := by
        rw [hexp]
        rcases (Nat.dvd_prime hp).mp (hexp ▸ Monoid.order_dvd_exponent x) with h1 | hp_eq
        · exact absurd (orderOf_eq_one_iff.mp h1) hx1
        · exact hp_eq
      have hM_comm : IsMulCommutative M :=
        (isExponentCritical_pGroup_iff_forall_isCoatom hp hP hnc).mp hA.isExponentCritical
          M hM ⟨x, hxM, hx_ord⟩
      exact isMulCommutative_of_le' hHM
    exact not_isTypeA_and_isTypeB ⟨hA, isTypeB_of_isMinimalNonAbelian hp hP hmin⟩

/-- There is no finite non-abelian type-$\mathcal{A}$ $p$-group of prime exponent $p^1$. -/
theorem not_exists_isTypeA_exponent_prime {p : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ 1) : ¬ IsTypeA P := fun hA ↦ by
  have := two_le_of_isTypeA_exponent_eq_pow hp hP hnc hexp hA
  omega

/-- In a finite non-abelian type-$\mathcal{A}$ $p$-group $P$ of exponent $p^m$, any maximal
subgroup $A$ containing an element of order $p^m$ is abelian, normal, and contains all elements of
order $p^m$. -/
theorem isTypeA_maximal_abelian_normal_contains_maxOrder {p m : ℕ} (hp : p.Prime) {P : Type*}
    [Group P] [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ m) (hA_type : IsTypeA P) {A : Subgroup P} (hA : IsCoatom A)
    (hA_max : ∃ a ∈ A, orderOf a = p ^ m) :
    IsMulCommutative A ∧ A.Normal ∧ ∀ x : P, orderOf x = p ^ m → x ∈ A := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  have hA_norm : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA).1
  have hA_comm : IsMulCommutative A :=
    (isExponentCritical_pGroup_iff_forall_isCoatom hp hP hnc).mp hA_type.isExponentCritical
      A hA (by simpa only [hexp] using hA_max)
  obtain ⟨_, U, _, huniq⟩ := isTypeA_iff.mp hA_type
  have hAU : A = U := huniq A ⟨hA, hA_comm⟩
  refine ⟨hA_comm, hA_norm, fun x hx ↦ ?_⟩
  have hnotcyc : ¬ IsCyclic P := fun hcyc ↦ hnc inferInstance
  obtain ⟨M, hM, hxM⟩ := exists_isCoatom_mem_of_not_isCyclic hnotcyc x
  have hM_comm : IsMulCommutative M :=
    (isExponentCritical_pGroup_iff_forall_isCoatom hp hP hnc).mp hA_type.isExponentCritical
      M hM ⟨x, hxM, hx.trans hexp.symm⟩
  have hMA : M = A := (huniq M ⟨hM, hM_comm⟩).trans hAU.symm
  exact hMA ▸ hxM

private def subExpPredSubgroup {P : Type*} [Group P] (A : Subgroup P) [IsMulCommutative A]
    (p m : ℕ) : Subgroup P where
  carrier := {x : P | x ∈ A ∧ x ^ (p ^ (m - 1)) = 1}
  one_mem' := ⟨A.one_mem, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hxA, hxp⟩ ⟨hyA, hyp⟩
    refine ⟨A.mul_mem hxA hyA, ?_⟩
    have hcomm : Commute x y := congrArg Subtype.val (mul_comm' (⟨x, hxA⟩ : A) ⟨y, hyA⟩)
    rw [hcomm.mul_pow, hxp, hyp, mul_one]
  inv_mem' := by
    rintro x ⟨hxA, hxp⟩
    exact ⟨A.inv_mem hxA, by rw [inv_pow, hxp, inv_one]⟩

private lemma subExpPredSubgroup_normal {p m : ℕ} {P : Type*} [Group P] {A : Subgroup P}
    [hAnorm : A.Normal] [IsMulCommutative A] : (subExpPredSubgroup A p m).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  refine ⟨hAnorm.conj_mem x hx.1 g, ?_⟩
  rw [conj_pow, hx.2, mul_one, mul_inv_cancel]

private lemma natCard_quotient_subgroupOf_eq_map {G : Type*} [Group G]
    (A K : Subgroup G) [K.Normal] [(K.subgroupOf A).Normal] :
    Nat.card (A ⧸ K.subgroupOf A) = Nat.card (A.map (QuotientGroup.mk' K)) := by
  let f : A →* A.map (QuotientGroup.mk' K) :=
    ((QuotientGroup.mk' K).domRestrict A).codRestrict _ fun x ↦ ⟨x.1, x.2, rfl⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, x, hxA, rfl⟩
    exact ⟨⟨x, hxA⟩, rfl⟩
  have hf_ker : f.ker = K.subgroupOf A := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk' K) x.1 = 1 ↔ x.1 ∈ K
    exact QuotientGroup.eq_one_iff x.1
  have e1 := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
  have e2 := QuotientGroup.quotientMulEquivOfEq hf_ker
  rw [← Nat.card_congr e1.toEquiv, Nat.card_congr e2.toEquiv]

private lemma index_subExpPredSubgroup_eq_prime {p m : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ m) (hA_type : IsTypeA P) {A : Subgroup P} (hA : IsCoatom A)
    [IsMulCommutative A] [(subExpPredSubgroup A p m).Normal]
    (hA_max : ∃ a ∈ A, orderOf a = p ^ m) :
    Nat.card (A.map (QuotientGroup.mk' (subExpPredSubgroup A p m))) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  have hm : 2 ≤ m := two_le_of_isTypeA_exponent_eq_pow hp hP hnc hexp hA_type
  obtain ⟨hA_comm, _, hA_all⟩ :=
    isTypeA_maximal_abelian_normal_contains_maxOrder hp hP hnc hexp hA_type hA hA_max
  let K := subExpPredSubgroup A p m
  have hK_norm : K.Normal := inferInstance
  have hK_le_A : K ≤ A := fun _ hx ↦ hx.1
  let π := QuotientGroup.mk' K
  let Q := P ⧸ K
  let AK : Subgroup Q := A.map π
  have hQp : IsPGroup p Q := hP.to_quotient K
  have hAK_p : IsPGroup p AK := hQp.to_subgroup AK
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAK_p
  obtain ⟨a, haA, ha_ord⟩ := hA_max
  have ha_notK : a ∉ K := by
    intro haK
    have hdvd : p ^ m ∣ p ^ (m - 1) := ha_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr haK.2
    have hle : m ≤ m - 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hAK_ne_bot : AK ≠ ⊥ := by
    intro hbot
    have hmem : π a ∈ (⊥ : Subgroup Q) := hbot ▸ ⟨a, haA, rfl⟩
    rw [Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hmem
    exact ha_notK hmem
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', pow_zero] at hk
    have hsub : Subsingleton AK := (Nat.card_eq_one_iff_unique.mp hk).1
    exact hAK_ne_bot (eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : AK) 1)))
  have hk_eq : k = 1 := by
    by_contra hk_ne1
    have hk_ge2 : 2 ≤ k := by omega
    obtain ⟨b, hbA⟩ : ∃ b : P, b ∉ A := by
      by_contra hall
      push Not at hall
      exact hA.1 (eq_top_iff.mpr fun x _ ↦ hall x)
    have hb_ord_ne : orderOf b ≠ p ^ m := fun hord ↦ hbA (hA_all b hord)
    have hb_pow : b ^ (p ^ (m - 1)) = 1 := pow_pred_eq_one_of_orderOf_ne hp hexp hb_ord_ne
    have hbp_mem_A : b ^ p ∈ A := pow_prime_mem_of_isCoatom hP hA b
    have hbp_mem_K : b ^ p ∈ K :=
      ⟨hbp_mem_A, by rw [← pow_mul, mul_comm, pow_mul, hb_pow, one_pow]⟩
    have hqb_pow : (π b) ^ p = 1 := by
      rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hbp_mem_K
    have hcard_zb : Nat.card (Subgroup.zpowers (π b)) ≤ p := by
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hqb_pow)
    have hcard_AK_le_Q : Nat.card AK ≤ Nat.card Q :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card AK)
    have hzb_lt : Subgroup.zpowers (π b) < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ ?_
      have hcard_Q : Nat.card Q = Nat.card (Subgroup.zpowers (π b)) := by
        rw [htop, Subgroup.card_top]
      have hle : p ^ k ≤ p := by
        rw [← hk]
        exact hcard_AK_le_Q.trans (hcard_Q ▸ hcard_zb)
      have hlt' : p < p ^ k := by
        simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k)
      omega
    obtain ⟨MQ, hMQ, hzb_le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left hzb_lt.ne
    let M : Subgroup P := MQ.comap π
    have hM_coatom : IsCoatom M :=
      isCoatom_comap_of_surjective (QuotientGroup.mk'_surjective K) hMQ
    have hK_le_M : K ≤ M := fun x hx ↦ by
      change (x : P ⧸ K) ∈ MQ
      rw [(QuotientGroup.eq_one_iff x).mpr hx]
      exact MQ.one_mem
    have hbM : b ∈ M := hzb_le (Subgroup.mem_zpowers (π b))
    have hMA_ne : M ≠ A := fun heq ↦ hbA (heq ▸ hbM)
    have hM_norm : M.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hM_coatom).1
    have hM_idx : M.index = p := (hP.normal_and_index_eq_prime_of_isCoatom hM_coatom).2
    have hK_lt_inf : K < M ⊓ A := by
      refine lt_of_le_of_ne (le_inf hK_le_M hK_le_A) fun heq ↦ ?_
      let ψ : A →* P ⧸ M := (QuotientGroup.mk' M).domRestrict A
      have hψ_surj : Function.Surjective ψ := by
        have hcard_PM : Nat.card (P ⧸ M) = p := M.index_eq_card.symm.trans hM_idx
        have hrange_dvd : Nat.card ψ.range ∣ p :=
          hcard_PM ▸ Subgroup.card_subgroup_dvd_card ψ.range
        rcases (Nat.dvd_prime hp).mp hrange_dvd with h1 | hp_eq
        · exfalso
          have hsub : Subsingleton ψ.range := (Nat.card_eq_one_iff_unique.mp h1).1
          have hA_le_M : A ≤ M := fun x hxA ↦ by
            have h1' : (⟨ψ ⟨x, hxA⟩, ⟨⟨x, hxA⟩, rfl⟩⟩ : ψ.range) = 1 :=
              Subsingleton.elim _ _
            exact (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val h1')
          exact absurd (hA.2 M (lt_of_le_of_ne hA_le_M hMA_ne.symm)) hM_coatom.1
        · rw [← MonoidHom.range_eq_top]
          exact Subgroup.eq_top_of_card_eq ψ.range (hp_eq.trans hcard_PM.symm)
      have hψ_ker : ψ.ker = M.subgroupOf A := by
        ext x
        change (QuotientGroup.mk' M) x.1 = 1 ↔ x.1 ∈ M
        exact QuotientGroup.eq_one_iff x.1
      have hcard_ker : Nat.card ψ.ker = Nat.card (M ⊓ A : Subgroup P) := by
        have hmap : (M.subgroupOf A).map A.subtype = M ⊓ A := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype,
            Subgroup.mem_inf]
          exact ⟨fun ⟨y, hyM, hyx⟩ ↦ ⟨hyx ▸ hyM, hyx ▸ y.2⟩,
            fun ⟨hxM, hxA⟩ ↦ ⟨⟨x, hxA⟩, hxM, rfl⟩⟩
        rw [hψ_ker]
        exact (Nat.card_congr (Subgroup.equivMapOfInjective (M.subgroupOf A) A.subtype
          A.subtype_injective).toEquiv).trans (by rw [hmap])
      have hcardA_div : Nat.card A = p * Nat.card (M ⊓ A : Subgroup P) := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
        have eψ := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
        have hcard_PM : Nat.card (P ⧸ M) = p := M.index_eq_card.symm.trans hM_idx
        rw [Nat.card_congr eψ.toEquiv, hcard_PM, hcard_ker] at hlag
        exact hlag
      have hcard_AK_eq : Nat.card AK * Nat.card K = Nat.card A := by
        let KA : Subgroup A := K.subgroupOf A
        have hKA_norm : KA.Normal := ⟨fun n hn g ↦ hK_norm.conj_mem n.1 hn g.1⟩
        have hKA_card : Nat.card KA = Nat.card K := by
          have hmap : KA.map A.subtype = K := Subgroup.map_subgroupOf_eq_of_le hK_le_A
          exact (Nat.card_congr (Subgroup.equivMapOfInjective KA A.subtype
            A.subtype_injective).toEquiv).trans (by rw [hmap])
        have hq := natCard_quotient_subgroupOf_eq_map A K
        rw [← hq, ← hKA_card, ← Subgroup.card_eq_card_quotient_mul_card_subgroup KA]
      rw [← heq] at hcardA_div
      rw [hcardA_div, hk] at hcard_AK_eq
      have hK_pos : 0 < Nat.card K := Nat.card_pos
      have hpk_eq : p ^ k = p := Nat.mul_right_cancel hK_pos hcard_AK_eq
      have hlt' : p < p ^ k := by
        simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k)
      omega
    obtain ⟨x, hx_inf, hx_notK⟩ : ∃ x ∈ M ⊓ A, x ∉ K := by
      by_contra hall
      push Not at hall
      exact hK_lt_inf.ne (le_antisymm hK_lt_inf.le fun x hx ↦ hall x hx)
    have hx_ord : orderOf x = p ^ m := by
      by_contra hx_ne
      exact hx_notK ⟨hx_inf.2, pow_pred_eq_one_of_orderOf_ne hp hexp hx_ne⟩
    have hM_comm : IsMulCommutative M :=
      (isExponentCritical_pGroup_iff_forall_isCoatom hp hP hnc).mp hA_type.isExponentCritical
        M hM_coatom ⟨x, hx_inf.1, hx_ord.trans hexp.symm⟩
    obtain ⟨_, U, _, huniq⟩ := isTypeA_iff.mp hA_type
    exact hMA_ne ((huniq M ⟨hM_coatom, hM_comm⟩).trans (huniq A ⟨hA, hA_comm⟩).symm)
  rw [hk, hk_eq, pow_one]

/-- The unique abelian maximal subgroup $A$ of a finite non-abelian type-$\mathcal{A}$ $p$-group
of exponent $p^m$ decomposes as an internal direct product $A = C \cdot S$ (so
$A \cong Z_{p^m} \times S$) with $C \cong Z_{p^m}$ and $\exp(S) \mid p^{m-1}$. -/
theorem isTypeA_maximal_isComplement_cyclic_prod {p m : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ m) (hA_type : IsTypeA P) {A : Subgroup P} (hA : IsCoatom A)
    (hA_max : ∃ a ∈ A, orderOf a = p ^ m) :
    ∃ (C S : Subgroup A), C.IsComplement' S ∧
      Nonempty (C ≃* Multiplicative (ZMod (p ^ m))) ∧
      Monoid.exponent S ∣ p ^ (m - 1) ∧
      Nonempty (A ≃* Multiplicative (ZMod (p ^ m)) × S) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : 2 ≤ m := two_le_of_isTypeA_exponent_eq_pow hp hP hnc hexp hA_type
  obtain ⟨hA_comm, hA_norm, _⟩ :=
    isTypeA_maximal_abelian_normal_contains_maxOrder hp hP hnc hexp hA_type hA hA_max
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  have hexpA : Monoid.exponent A = p ^ m := by
    refine Nat.dvd_antisymm (hexp ▸ exponent_subgroup_dvd A) ?_
    obtain ⟨a, haA, ha_ord⟩ := hA_max
    rw [← ha_ord, Subgroup.orderOf_coe (⟨a, haA⟩ : A)]
    exact Monoid.order_dvd_exponent (⟨a, haA⟩ : A)
  have hAnt : Nontrivial A := by
    obtain ⟨a, haA, ha_ord⟩ := hA_max
    refine ⟨⟨a, haA⟩, 1, fun h1 ↦ ?_⟩
    have ha1 : a = 1 := congrArg Subtype.val h1
    rw [ha1, orderOf_one] at ha_ord
    have hgt1 : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
    omega
  set d := CommGroup.invariantFactors A
  have hd_ne : d ≠ [] := mt (CommGroup.invariantFactors_eq_nil_iff (G := A)).mp
    (not_subsingleton_iff_nontrivial.mpr hAnt)
  have hd_len_pos : 0 < d.length := List.length_pos_of_ne_nil hd_ne
  obtain ⟨hd_gt1, hd_chain⟩ := AddCommGroup.isInvariantFactorChain_iff.mp
    (CommGroup.isInvariantFactorChain_invariantFactors A)
  have hd_pair : d.Pairwise (· ∣ ·) := hd_chain.pairwise
  let last : Fin d.length := ⟨d.length - 1, Nat.sub_lt hd_len_pos Nat.one_pos⟩
  have hd_last : d[last] = p ^ m := by
    have h1 := CommGroup.getLast_invariantFactors_eq_exponent (G := A) hd_ne
    rw [List.getLast_eq_getElem] at h1
    exact h1.trans hexpA
  obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors A
  have hd_dvd_last : ∀ i : Fin d.length, d[i] ∣ p ^ m := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with hi | hi
    · have : i = last := Fin.ext hi
      rw [this, hd_last]
    · exact hd_last ▸ List.pairwise_iff_getElem.mp hd_pair i.val last.val i.isLt last.isLt hi
  have hK_norm : (subExpPredSubgroup A p m).Normal := subExpPredSubgroup_normal
  have hcard_AK : Nat.card (A.map (QuotientGroup.mk' (subExpPredSubgroup A p m))) = p :=
    index_subExpPredSubgroup_eq_prime hp hP hnc hexp hA_type hA hA_max
  have hd_ne_last : ∀ i : Fin d.length, i ≠ last → d[i] ∣ p ^ (m - 1) := by
    intro i hi_ne
    obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp (hd_dvd_last i)
    suffices k < m by exact hk ▸ pow_dvd_pow p (by omega)
    refine lt_of_le_of_ne hk_le fun hkm ↦ ?_
    have hdi : d[i] = p ^ m := hk.trans (hkm ▸ rfl)
    have hpdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    let castP : Multiplicative (ZMod (p ^ m)) →* Multiplicative (ZMod p) :=
      AddMonoidHom.toMultiplicative (ZMod.castHom hpdvd (ZMod p)).toAddMonoidHom
    let castDi : Multiplicative (ZMod d[i]) ≃* Multiplicative (ZMod (p ^ m)) :=
      mulZModCongr hdi
    let castLast : Multiplicative (ZMod d[last]) ≃* Multiplicative (ZMod (p ^ m)) :=
      mulZModCongr hd_last
    let g : A →* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
      (castP.comp (castDi.toMonoidHom.comp ((Pi.evalMonoidHom _ i).comp e.toMonoidHom))).prod
        (castP.comp (castLast.toMonoidHom.comp ((Pi.evalMonoidHom _ last).comp e.toMonoidHom)))
    have hg_surj : Function.Surjective g := by
      rintro ⟨u, v⟩
      let u0 : Multiplicative (ZMod (p ^ m)) :=
        Multiplicative.ofAdd ((Multiplicative.toAdd u).val : ZMod (p ^ m))
      let v0 : Multiplicative (ZMod (p ^ m)) :=
        Multiplicative.ofAdd ((Multiplicative.toAdd v).val : ZMod (p ^ m))
      let f : ∀ j : Fin d.length, Multiplicative (ZMod d[j]) := fun j ↦
        if hji : j = i then hji ▸ castDi.symm u0
        else if hjl : j = last then hjl ▸ castLast.symm v0
        else 1
      refine ⟨e.symm f, Prod.ext ?_ ?_⟩
      · have hfi : e (e.symm f) i = castDi.symm u0 := by simp [f]
        change castP (castDi (e (e.symm f) i)) = u
        rw [hfi, MulEquiv.apply_symm_apply]
        change Multiplicative.ofAdd (ZMod.castHom hpdvd (ZMod p)
          ((Multiplicative.toAdd u).val : ZMod (p ^ m))) = u
        rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · have hfl : e (e.symm f) last = castLast.symm v0 := by simp [f, hi_ne.symm]
        change castP (castLast (e (e.symm f) last)) = v
        rw [hfl, MulEquiv.apply_symm_apply]
        change Multiplicative.ofAdd (ZMod.castHom hpdvd (ZMod p)
          ((Multiplicative.toAdd v).val : ZMod (p ^ m))) = v
        rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hK_le_ker : (subExpPredSubgroup A p m).subgroupOf A ≤ g.ker := by
      intro x hx
      have hxpow : x ^ (p ^ (m - 1)) = 1 := Subtype.ext hx.2
      have hcoord : ∀ (z : Multiplicative (ZMod (p ^ m))),
          z ^ (p ^ (m - 1)) = 1 → castP z = 1 := by
        intro z hz
        have h1 : (p ^ (m - 1) : ℕ) • Multiplicative.toAdd z = 0 := by
          simpa using congrArg Multiplicative.toAdd hz
        have h2 : ((p ^ (m - 1) * (Multiplicative.toAdd z).val : ℕ) : ZMod (p ^ m)) = 0 := by
          simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h1
        have hdvd1 : p ^ m ∣ p ^ (m - 1) * (Multiplicative.toAdd z).val :=
          (ZMod.natCast_eq_zero_iff _ _).mp h2
        have hmul_eq : p ^ (m - 1) * p = p ^ m := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        have hdvd2 : p ^ (m - 1) * p ∣ p ^ (m - 1) * (Multiplicative.toAdd z).val :=
          (dvd_of_eq hmul_eq).trans hdvd1
        have hpdvd_val : p ∣ (Multiplicative.toAdd z).val :=
          (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (m - 1))).mp hdvd2
        change Multiplicative.ofAdd (ZMod.castHom hpdvd (ZMod p) (Multiplicative.toAdd z)) = 1
        have hcast : ZMod.castHom hpdvd (ZMod p) (Multiplicative.toAdd z) =
            ((Multiplicative.toAdd z).val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd z)]
          exact map_natCast _ _
        rw [hcast, (ZMod.natCast_eq_zero_iff _ _).mpr hpdvd_val, ofAdd_zero]
      rw [MonoidHom.mem_ker]
      refine Prod.ext (hcoord _ ?_) (hcoord _ ?_)
      · rw [← map_pow, hxpow, map_one]
      · rw [← map_pow, hxpow, map_one]
    let KA : Subgroup A := (subExpPredSubgroup A p m).subgroupOf A
    have hKA_norm : KA.Normal := ⟨fun n hn g ↦ hK_norm.conj_mem n.1 hn g.1⟩
    have hcard_QKA : Nat.card (A ⧸ KA) = p :=
      (natCard_quotient_subgroupOf_eq_map A (subExpPredSubgroup A p m)).trans hcard_AK
    let q : A ⧸ KA →* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
      QuotientGroup.lift KA g hK_le_ker
    have hq_surj : Function.Surjective q := fun y ↦ by
      obtain ⟨x, rfl⟩ := hg_surj y
      exact ⟨QuotientGroup.mk x, rfl⟩
    have hcard_le : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≤
        Nat.card (A ⧸ KA) := Nat.card_le_card_of_surjective q hq_surj
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcard_QKA] at hcard_le
    have hlt' : p < p * p := lt_mul_of_one_lt_right hp.pos hp.one_lt
    omega
  let C : Subgroup A :=
    { carrier := {x : A | ∀ i ≠ last, e x i = 1}
      one_mem' := fun _ _ ↦ by simp
      mul_mem' := fun hx hy i hi ↦ by rw [map_mul, Pi.mul_apply, hx i hi, hy i hi, mul_one]
      inv_mem' := fun hx i hi ↦ by rw [map_inv, Pi.inv_apply, hx i hi, inv_one] }
  let S : Subgroup A :=
    { carrier := {x : A | e x last = 1}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change e (x * y) last = 1
        rw [map_mul, Pi.mul_apply, hx, hy, mul_one]
      inv_mem' := fun {x} hx ↦ by
        change e x⁻¹ last = 1
        rw [map_inv, Pi.inv_apply, hx, inv_one] }
  let castLast : Multiplicative (ZMod d[last]) ≃* Multiplicative (ZMod (p ^ m)) :=
    mulZModCongr hd_last
  let eC : C ≃* Multiplicative (ZMod (p ^ m)) :=
    { toFun := fun c ↦ castLast (e c.1 last)
      invFun := fun z ↦
        ⟨e.symm (fun i ↦ if hi : i = last then hi ▸ castLast.symm z else 1), fun i hi ↦ by
          simp [hi]⟩
      left_inv := fun c ↦ Subtype.ext (e.injective (funext fun i ↦ by
        by_cases hi : i = last
        · subst hi; simp
        · simp [hi, c.2 i hi]))
      right_inv := fun z ↦ by simp
      map_mul' := fun c₁ c₂ ↦ by simp [map_mul] }
  let φ : C × S ≃* A :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      invFun := fun x ↦
        (⟨e.symm (fun i ↦ if i = last then e x i else 1), fun i hi ↦ by simp [hi]⟩,
         ⟨e.symm (fun i ↦ if i = last then 1 else e x i), by
           change e (e.symm _) last = 1
           simp⟩)
      left_inv := fun ⟨c, s⟩ ↦ Prod.ext
        (Subtype.ext (e.injective (funext fun i ↦ by
          have hs2 : e s.1 last = 1 := s.2
          by_cases hi : i = last
          · subst hi; simp [map_mul, hs2]
          · simp [hi, c.2 i hi])))
        (Subtype.ext (e.injective (funext fun i ↦ by
          have hs2 : e s.1 last = 1 := s.2
          by_cases hi : i = last
          · subst hi; simp [hs2]
          · simp [hi, map_mul, c.2 i hi])))
      right_inv := fun x ↦ e.injective (funext fun i ↦ by
        by_cases hi : i = last
        · subst hi; simp [map_mul]
        · simp [hi, map_mul])
      map_mul' := fun ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ ↦ by
        change (c₁.1 * c₂.1) * (s₁.1 * s₂.1) = (c₁.1 * s₁.1) * (c₂.1 * s₂.1)
        exact mul_mul_mul_comm c₁.1 c₂.1 s₁.1 s₂.1 }
  have hdisj : Disjoint C S :=
    disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxC, hxS⟩ ↦ Subgroup.mem_bot.mpr
      (e.injective (funext fun i ↦ by
        rw [map_one, Pi.one_apply]
        by_cases hi : i = last
        · subst hi; exact hxS
        · exact hxC i hi)))
  have hcomp : C.IsComplement' S :=
    Subgroup.isComplement'_iff_card_mul_and_disjoint.mpr
      ⟨by rw [← Nat.card_prod, Nat.card_congr φ.toEquiv], hdisj⟩
  have hS_exp : Monoid.exponent S ∣ p ^ (m - 1) := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun s ↦
      Subtype.ext (e.injective (funext fun i ↦ ?_))
    rw [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one, Pi.pow_apply, Pi.one_apply]
    by_cases hi : i = last
    · subst hi; rw [s.2, one_pow]
    · have hdvd_i : d[i] ∣ p ^ (m - 1) := hd_ne_last i hi
      have hcard_i : Nat.card (Multiplicative (ZMod d[i])) = d[i] := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hord_dvd : orderOf (e s.1 i) ∣ d[i] :=
        (orderOf_dvd_natCard (e s.1 i)).trans (dvd_of_eq hcard_i)
      exact orderOf_dvd_iff_pow_eq_one.mp (hord_dvd.trans hdvd_i)
  exact ⟨C, S, hcomp, ⟨eC⟩, hS_exp, ⟨φ.symm.trans (MulEquiv.prodCongr eC (MulEquiv.refl S))⟩⟩

/-- Direct-product form: $A \cong Z_{p^m} \times S$ for a subgroup $S \le A$ of exponent dividing
$p^{m-1}$. -/
theorem isTypeA_maximal_mulEquiv_cyclic_prod {p m : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ m) (hA_type : IsTypeA P) {A : Subgroup P} (hA : IsCoatom A)
    (hA_max : ∃ a ∈ A, orderOf a = p ^ m) :
    ∃ S : Subgroup A, Monoid.exponent S ∣ p ^ (m - 1) ∧
      Nonempty (A ≃* Multiplicative (ZMod (p ^ m)) × S) := by
  obtain ⟨_, S, _, _, hS_exp, hEquiv⟩ :=
    isTypeA_maximal_isComplement_cyclic_prod hp hP hnc hexp hA_type hA hA_max
  exact ⟨S, hS_exp, hEquiv⟩

/-- In a finite non-abelian type-$\mathcal{A}$ $p$-group $P$ of exponent $p^m$, the derived
subgroup $P'$ is abelian of exponent dividing $p^{m-1}$. -/
theorem isTypeA_commutator_abelian_exponent_dvd {p m : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ m) (hA_type : IsTypeA P) :
    IsMulCommutative (_root_.commutator P) ∧
      Monoid.exponent (_root_.commutator P) ∣ p ^ (m - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  obtain ⟨a, ha_ord⟩ := exists_orderOf_eq_exponent_of_isPGroup hp hP
  rw [hexp] at ha_ord
  have hnotcyc : ¬ IsCyclic P := fun hcyc ↦ hnc inferInstance
  obtain ⟨A, hA, haA⟩ := exists_isCoatom_mem_of_not_isCyclic hnotcyc a
  obtain ⟨hA_comm, hA_norm, _⟩ :=
    isTypeA_maximal_abelian_normal_contains_maxOrder hp hP hnc hexp hA_type hA ⟨a, haA, ha_ord⟩
  let K := subExpPredSubgroup A p m
  have hK_norm : K.Normal := subExpPredSubgroup_normal
  have hAK_card : Nat.card (A.map (QuotientGroup.mk' K)) = p :=
    index_subExpPredSubgroup_eq_prime hp hP hnc hexp hA_type hA ⟨a, haA, ha_ord⟩
  have hQ_card : Nat.card (P ⧸ K) = p ^ 2 := by
    let π := QuotientGroup.mk' K
    let AK := A.map π
    have hidxA : A.index = p := (hP.normal_and_index_eq_prime_of_isCoatom hA).2
    have hAK_idx : AK.index = p := by
      have hcomap : AK.comap π = A := by
        ext x
        simp only [AK, Subgroup.mem_comap, Subgroup.mem_map]
        constructor
        · rintro ⟨y, hyA, hyx⟩
          have hmem : y⁻¹ * x ∈ K := (QuotientGroup.eq_one_iff _).mp (by
            change π (y⁻¹ * x) = 1
            rw [map_mul, map_inv, hyx, inv_mul_cancel])
          have hmul : y * (y⁻¹ * x) = x := by group
          exact hmul ▸ A.mul_mem hyA hmem.1
        · intro hxA; exact ⟨x, hxA, rfl⟩
      rw [← Subgroup.index_comap_of_surjective AK (QuotientGroup.mk'_surjective K), hcomap, hidxA]
    have hlag := AK.index_mul_card
    rw [hAK_idx, hAK_card] at hlag
    rw [← hlag, sq]
  have hQ_comm : IsMulCommutative (P ⧸ K) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ_card
  have hP'_le_K : _root_.commutator P ≤ K := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' K) ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  have hP'_le_A : _root_.commutator P ≤ A := hP'_le_K.trans fun _ hx ↦ hx.1
  refine ⟨isMulCommutative_of_le' hP'_le_A, Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_⟩
  exact Subtype.ext (hP'_le_K x.2).2

end TypeABasicFacts

/-! ### 2. Universal-Quotient Characterization -/

section TheoremE

private lemma natCard_quotient_le_of_le {G : Type*} [Group G] [Finite G] {N₁ N₂ : Subgroup G}
    [N₁.Normal] [N₂.Normal] (hN : N₁ ≤ N₂) :
    Nat.card (G ⧸ N₂) ≤ Nat.card (G ⧸ N₁) := by
  let q : G ⧸ N₁ →* G ⧸ N₂ :=
    QuotientGroup.lift N₁ (QuotientGroup.mk' N₂) fun x hx ↦
      (QuotientGroup.eq_one_iff x).mpr (hN hx)
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₂ y
    exact ⟨QuotientGroup.mk g, rfl⟩
  exact Nat.card_le_card_of_surjective q hq_surj

/-- Every finite non-abelian type-$\mathcal{A}$ $p$-group $P$ of exponent $p^m$ satisfies
$2 \le m$ and is isomorphic to $U / N$ for some $N \in \mathcal{N}$. -/
theorem exists_mem_universalNormalSetN_mulEquiv_of_isTypeA {p m : ℕ} [hp : Fact p.Prime]
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P)
    (hexp : Monoid.exponent P = p ^ m) (hA : IsTypeA P) :
    2 ≤ m ∧ ∃ N : Subgroup (UniversalGroupU p m), N ∈ universalNormalSetN p m ∧
      ∃ (_ : N.Normal), Nonempty (P ≃* UniversalGroupU p m ⧸ N) := by
  have hm : 2 ≤ m := two_le_of_isTypeA_exponent_eq_pow hp.out hP hnc hexp hA
  refine ⟨hm, ?_⟩
  obtain ⟨⟨a, b, ha_ord, hgen⟩, _, _⟩ :=
    exists_twoGen_maxOrder_and_derivedLength_two hp.out hP hnc hA.isExponentCritical
  rw [hexp] at ha_ord
  have hnotcyc : ¬ IsCyclic P := fun hcyc ↦ hnc inferInstance
  obtain ⟨A, hA_coatom, haA⟩ := exists_isCoatom_mem_of_not_isCyclic hnotcyc a
  obtain ⟨hA_comm, hA_norm, hA_all⟩ :=
    isTypeA_maximal_abelian_normal_contains_maxOrder hp.out hP hnc hexp hA hA_coatom
      ⟨a, haA, ha_ord⟩
  obtain ⟨_, hP'_exp⟩ := isTypeA_commutator_abelian_exponent_dvd hp.out hP hnc hexp hA
  have hbA : b ∉ A := fun hb_in ↦ hA_coatom.1 (by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [haA, hb_in])
  have hb_pow : b ^ (p ^ (m - 1)) = 1 :=
    pow_pred_eq_one_of_orderOf_ne hp.out hexp fun hord ↦ hbA (hA_all b hord)
  have ha_pow : a ^ (p ^ m) = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have hcomm_iter : ∀ i j : ℕ, i < j → j < p →
      rightComm (iterRightComm a b i) (iterRightComm a b j) = 1 := fun i j _ _ ↦ by
    have hiA : iterRightComm a b i ∈ A := iterRightComm_mem_normal haA b i
    have hjA : iterRightComm a b j ∈ A := iterRightComm_mem_normal haA b j
    exact rightComm_eq_one_iff.mpr (congrArg Subtype.val (mul_comm' (⟨_, hiA⟩ : A) ⟨_, hjA⟩))
  have hiter_p : iterRightComm a b p =
      ((List.Ico 1 p).map (fun j ↦ iterRightComm a b j ^ (-(Nat.choose p j : ℤ)))).prod :=
    iterRightComm_prime_eq_list_prod_of_isCoatom hP hA_coatom b haA
  have hpow_iter : ∀ i : ℕ, 1 ≤ i → i < p → iterRightComm a b i ^ (p ^ (m - 1)) = 1 :=
    fun i hi _ ↦ by
      let ci : _root_.commutator P := ⟨iterRightComm a b i, iterRightComm_mem_commutator a b hi⟩
      have hci : ci ^ (p ^ (m - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp ((Monoid.order_dvd_exponent ci).trans hP'_exp)
      exact congrArg Subtype.val hci
  let φ : UniversalGroupU p m →* P :=
    universalGroupULift a b hcomm_iter hiter_p ha_pow hpow_iter hb_pow
  have hφ_a0 : φ (uGenA p m ⟨0, hp.out.pos⟩) = a :=
    universalGroupULift_uGenA_zero a b hcomm_iter hiter_p ha_pow hpow_iter hb_pow
  have hφ_b : φ (uGenB p m) = b :=
    universalGroupULift_uGenB hm a b hcomm_iter hiter_p ha_pow hpow_iter hb_pow
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨uGenA p m ⟨0, hp.out.pos⟩, hφ_a0⟩
    · exact ⟨uGenB p m, hφ_b⟩
  let N := φ.ker
  have hN_norm : N.Normal := MonoidHom.normal_ker φ
  refine ⟨N, ?_, hN_norm, ⟨(QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm⟩⟩
  rw [mem_universalNormalSetN_iff]
  refine ⟨hN_norm, ?_, ?_, ?_, ?_⟩
  · rw [universalSubgroupD_le_iff]
    change φ (uGenD p m) = 1
    rw [uGenD_def, map_mul, map_pow, map_pow, hφ_a0, universalGroupULift_uGenA]
    have hbaA : b * a ∉ A := fun hba ↦ hbA (by
      have heq : (b * a) * a⁻¹ = b := by group
      exact heq ▸ A.mul_mem hba (A.inv_mem haA))
    have hba_pow : (b * a) ^ (p ^ (m - 1)) = 1 :=
      pow_pred_eq_one_of_orderOf_ne hp.out hexp fun hord ↦ hbaA (hA_all (b * a) hord)
    have hbpA : b ^ p ∈ A := pow_prime_mem_of_isCoatom hP hA_coatom b
    let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
    let bpA : A := ⟨b ^ p, hbpA⟩
    let aA : A := ⟨a, haA⟩
    let κ := abelianMaximalCommHom hP hA_coatom b
    have hpow_p : (b * a) ^ p =
        ((bpA * aA ^ p * ∏ j ∈ Finset.Ico 1 p, (κ ^ j) aA ^ Nat.choose p (j + 1) : A) : P) := by
      have h := mul_pow_eq_of_isCoatom hP hA_coatom b aA p
      simpa only [bpA, aA, κ, Subgroup.coe_mul, Subgroup.coe_pow, mul_assoc] using h
    have hexp_lhs : (b * a) ^ (p ^ (m - 1)) = ((b * a) ^ p) ^ (p ^ (m - 2)) := by
      rw [← pow_mul, mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hbp_vanish : bpA ^ (p ^ (m - 2)) = 1 := Subtype.ext <| by
      change (b ^ p) ^ (p ^ (m - 2)) = 1
      rw [← pow_mul, show p * p ^ (m - 2) = p ^ (m - 1) by
        rw [mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega], hb_pow]
    have hprod_split : (∏ j ∈ Finset.Ico 1 p, (κ ^ j) aA ^ Nat.choose p (j + 1)) ^ (p ^ (m - 2)) =
        ((κ ^ (p - 1)) aA) ^ (p ^ (m - 2)) := by
      have hp1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
      have hIco : Finset.Ico 1 p = Finset.Ico 1 ((p - 1) + 1) := by
        rw [Nat.sub_add_cancel hp.out.one_le]
      rw [hIco, Finset.prod_Ico_succ_top hp1]
      have hmid : (∏ k ∈ Finset.Ico 1 (p - 1),
          (κ ^ k) aA ^ Nat.choose p (k + 1)) ^ (p ^ (m - 2)) = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun k hk ↦ Subtype.ext ?_
        obtain ⟨hk1, hklt⟩ := Finset.mem_Ico.mp hk
        obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp.out (by omega) (by omega : k + 1 < p)
        have hexp_k : p.choose (k + 1) * p ^ (m - 2) = p ^ (m - 1) * q := by
          calc p.choose (k + 1) * p ^ (m - 2) = (p ^ (m - 2) * p) * q := by rw [hq]; ring
            _ = p ^ (m - 1) * q := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
        rw [Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_one,
          coe_abelianMaximalCommHom_pow_apply, ← pow_mul, hexp_k, pow_mul,
          hpow_iter k hk1 (by omega), one_pow]
      rw [mul_pow, hmid, one_mul, show p.choose (p - 1 + 1) = 1 by
        rw [Nat.sub_add_cancel hp.out.one_le, Nat.choose_self], pow_one]
    have hcalc : (b * a) ^ (p ^ (m - 1)) =
        a ^ (p ^ (m - 1)) * iterRightComm a b (p - 1) ^ (p ^ (m - 2)) := by
      rw [hexp_lhs, hpow_p, ← Subgroup.coe_pow, mul_pow, mul_pow, hbp_vanish, one_mul,
        hprod_split, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_pow,
        ← pow_mul, show p * p ^ (m - 2) = p ^ (m - 1) by
          rw [mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega],
        coe_abelianMaximalCommHom_pow_apply]
    exact hcalc.symm.trans hba_pow
  · have hU : IsPGroup p (UniversalGroupU p m) := isPGroup_universalGroupU p m
    have : Group.FG P := Monoid.fg_of_finite
    have hrkP : Group.rank P = 2 := by
      have hge2 : 2 ≤ Group.rank P := by
        by_contra hlt
        have hle1 : Group.rank P ≤ 1 := by omega
        have : IsCyclic P := Group.isCyclic_iff_rank_le_one.mpr hle1
        exact hnc inferInstance
      have hle2 : Group.rank P ≤ 2 := by
        classical
        let S : Finset P := {a, b}
        have hS : Subgroup.closure (S : Set P) = ⊤ := by simpa [S] using hgen
        exact (Group.rank_le hS).trans (by simpa [S] using Finset.card_le_two (a := a) (b := b))
      omega
    have hcomap : (frattini P).comap φ = frattini (UniversalGroupU p m) ⊔ N :=
      hU.comap_frattini_eq_of_surjective hφ_surj
    have hidx1 : ((frattini P).comap φ).index = p ^ 2 := by
      rw [Subgroup.index_comap_of_surjective _ hφ_surj, hP.index_frattini_eq_pow_rank, hrkP]
    have hidx2 : (frattini (UniversalGroupU p m)).index = p ^ 2 := by
      rw [hU.index_frattini_eq_pow_rank, rank_universalGroupU hm]
    have hle : frattini (UniversalGroupU p m) ≤ (frattini P).comap φ := by
      rw [hcomap]; exact le_sup_left
    have hcard_eq : Nat.card (frattini (UniversalGroupU p m)) =
        Nat.card ((frattini P).comap φ) := by
      have h1 := (frattini (UniversalGroupU p m)).index_mul_card
      have h2 := ((frattini P).comap φ).index_mul_card
      rw [hidx2] at h1
      rw [hidx1] at h2
      exact Nat.mul_left_cancel (pow_pos hp.out.pos 2) (h1.trans h2.symm)
    have hΦ_eq : frattini (UniversalGroupU p m) = (frattini P).comap φ :=
      Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
    rw [hΦ_eq, hcomap]
    exact le_sup_right
  · rw [eq_bot_iff]
    rintro x ⟨hxN, hxa0⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxa0
    have hpow1 : a ^ k = 1 := by
      rw [← hφ_a0, ← map_zpow]
      exact hxN
    have hdvd : (orderOf (uGenA p m ⟨0, hp.out.pos⟩) : ℤ) ∣ k := by
      rw [orderOf_uGenA_zero p m, ← ha_ord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hpow1
    exact Subgroup.mem_bot.mpr (orderOf_dvd_iff_zpow_eq_one.mp hdvd)
  · intro hcomm_le
    refine hnc ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨u, rfl⟩ := hφ_surj x
    obtain ⟨v, rfl⟩ := hφ_surj y
    have h1 : φ ⁅u, v⁆ = 1 := hcomm_le (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top u) (Subgroup.mem_top v))
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1

/-- For every $2 \le m$ and $N \in \mathcal{N}$, the quotient $U / N$ is a non-abelian
exponent-critical $p$-group of exponent $p^m$. -/
theorem isExponentCritical_quotient_of_mem_universalNormalSetN {p m : ℕ} [hp : Fact p.Prime]
    (hm : 2 ≤ m) {N : Subgroup (UniversalGroupU p m)} [N.Normal]
    (hN : N ∈ universalNormalSetN p m) :
    ¬ IsMulCommutative (UniversalGroupU p m ⧸ N) ∧
      IsExponentCritical (UniversalGroupU p m ⧸ N) ∧
      IsPGroup p (UniversalGroupU p m ⧸ N) ∧
      Monoid.exponent (UniversalGroupU p m ⧸ N) = p ^ m := by
  obtain ⟨_, hDN, hNΦ, hNa0, hU'N⟩ := (mem_universalNormalSetN_iff (p := p) (m := m)).mp hN
  let U := UniversalGroupU p m
  let Q := U ⧸ N
  let πN := QuotientGroup.mk' N
  let πD := QuotientGroup.mk' (universalSubgroupD p m)
  let a0 := uGenA p m ⟨0, hp.out.pos⟩
  have hQp : IsPGroup p Q := (isPGroup_universalGroupU p m).to_quotient N
  have hQnc : ¬ IsMulCommutative Q := by
    intro hcomm
    refine hU'N ?_
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
    change πN ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  let q : U ⧸ universalSubgroupD p m →* Q :=
    QuotientGroup.lift (universalSubgroupD p m) πN fun x hx ↦
      (QuotientGroup.eq_one_iff x).mpr (hDN hx)
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨πD u, rfl⟩
  have hexpQ : Monoid.exponent Q = p ^ m := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun y ↦ ?_
      obtain ⟨z, rfl⟩ := hq_surj y
      rw [← map_pow, ← exponent_quotient_universalSubgroupD (p := p) hm,
        Monoid.pow_exponent_eq_one, map_one]
    · have hord_a0 : orderOf (πN a0) = p ^ m := by
        rw [← orderOf_uGenA_zero p m]
        refine orderOf_eq_orderOf_iff.mpr fun k ↦ ?_
        rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        refine ⟨fun hk ↦ Subgroup.mem_bot.mp
          (hNa0 ▸ ⟨hk, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k⟩),
          fun hk ↦ hk ▸ N.one_mem⟩
      rw [← hord_a0]
      exact Monoid.order_dvd_exponent (πN a0)
  have hcritQ : IsExponentCritical Q := by
    rw [isExponentCritical_pGroup_iff_forall_isCoatom hp.out hQp hQnc]
    intro HQ hHQ ⟨g, hgHQ, hg_ord⟩
    rw [hexpQ] at hg_ord
    let H : Subgroup U := HQ.comap πN
    have hH_coatom : IsCoatom H :=
      isCoatom_comap_of_surjective (QuotientGroup.mk'_surjective N) hHQ
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N g
    have hhH : h ∈ H := hgHQ
    have hord_hD : orderOf (πD h) = p ^ m := by
      refine Nat.dvd_antisymm ?_ ?_
      · rw [← exponent_quotient_universalSubgroupD (p := p) hm]
        exact Monoid.order_dvd_exponent (πD h)
      · rw [← hg_ord]
        exact orderOf_map_dvd q (πD h)
    have hhD_mem : πD h ∈ (universalMaximalM p m).map πD := by
      by_contra hnot
      have hdvd := orderOf_dvd_of_notMem_map_universalMaximalM hm hnot
      rw [hord_hD] at hdvd
      have hle : m ≤ m - 1 := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
      omega
    have hhM : h ∈ universalMaximalM p m := by
      obtain ⟨y, hyM, hyh⟩ := hhD_mem
      have hmemD : y⁻¹ * h ∈ universalSubgroupD p m :=
        (QuotientGroup.eq_one_iff _).mp (by
          change πD (y⁻¹ * h) = 1
          rw [map_mul, map_inv, hyh, inv_mul_cancel])
      have hmul : y * (y⁻¹ * h) = h := by group
      exact hmul ▸ (universalMaximalM p m).mul_mem hyM
        (universalSubgroupD_le_universalMaximalM hm hmemD)
    obtain ⟨r, hr_lt, x, hxΦ, hh_eq⟩ :=
      exists_pow_uGenA_zero_mul_mem_frattini_of_mem_universalMaximalM hm hhM
    have hr_pos : 0 < r := by
      refine Nat.pos_of_ne_zero fun hr0 ↦ ?_
      rw [hr0, pow_zero, one_mul] at hh_eq
      have hx_pow : x ^ (p ^ (m - 1)) = 1 := by
        have h1 := Monoid.pow_exponent_eq_one (⟨x, hxΦ⟩ : frattini U)
        rw [exponent_frattini_universalGroupU (p := p) (m := m) hm] at h1
        exact congrArg Subtype.val h1
      have hpi_pow : (πN h) ^ (p ^ (m - 1)) = 1 := by
        rw [hh_eq, ← map_pow, hx_pow, map_one]
      have hdvd : p ^ m ∣ p ^ (m - 1) := hg_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpi_pow
      have hle : m ≤ m - 1 := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
      omega
    have hΦH : frattini U ≤ H := frattini_le_coatom hH_coatom
    have ha0r_H : a0 ^ r ∈ H := by
      have heq : h * x⁻¹ = a0 ^ r := by dsimp only [a0]; rw [hh_eq]; group
      exact heq ▸ H.mul_mem hhH (H.inv_mem (hΦH hxΦ))
    have ha0_H : a0 ∈ H := by
      have hcop_rp : Nat.Coprime r p :=
        (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)).symm
      have hcop : Nat.Coprime r (p ^ m) := hcop_rp.pow_right m
      obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop
        (one_lt_pow₀ hp.out.one_lt (by omega))
      have hdiv : p ^ m * (r * k / p ^ m) + 1 = r * k := by
        have h := Nat.div_add_mod (r * k) (p ^ m)
        rwa [hk] at h
      have ha0_eq : a0 = (a0 ^ r) ^ k := by
        calc a0 = a0 ^ 1 := (pow_one a0).symm
          _ = (a0 ^ (p ^ m)) ^ (r * k / p ^ m) * a0 ^ 1 := by
              rw [uGenA_zero_pow_eq_one, one_pow, one_mul]
          _ = a0 ^ (p ^ m * (r * k / p ^ m) + 1) := by rw [← pow_mul, ← pow_add]
          _ = a0 ^ (r * k) := by rw [hdiv]
          _ = (a0 ^ r) ^ k := pow_mul a0 r k
      exact ha0_eq ▸ H.pow_mem ha0r_H k
    have hM_le_H : universalMaximalM p m ≤ H := by
      rw [← closure_insert_uGenA_zero_frattini hm, Subgroup.closure_le, Set.insert_subset_iff]
      exact ⟨ha0_H, hΦH⟩
    have hH_eq_M : H = universalMaximalM p m :=
      (eq_or_lt_of_le hM_le_H).resolve_right (fun hlt ↦
        hH_coatom.1 ((isCoatom_universalMaximalM hm).2 H hlt)) |>.symm
    have hHQ_eq : HQ = (universalMaximalM p m).map πN := by
      rw [← hH_eq_M]
      exact (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) HQ).symm
    rw [hHQ_eq]
    refine ⟨⟨fun y₁ y₂ ↦ Subtype.ext ?_⟩⟩
    obtain ⟨u₁, hu₁, heq₁⟩ := y₁.2
    obtain ⟨u₂, hu₂, heq₂⟩ := y₂.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← heq₁, ← heq₂, ← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (mul_comm' (⟨u₁, hu₁⟩ : universalMaximalM p m) ⟨u₂, hu₂⟩)
  exact ⟨hQnc, hcritQ, hQp, hexpQ⟩

/-- There are no finite non-abelian exponent-critical $2$-groups of exponent $2^2$ and type
$\mathcal{A}$. -/
theorem not_exists_isTypeA_two_exponent_four {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (hnc : ¬ IsMulCommutative P) (hexp : Monoid.exponent P = 2 ^ 2) :
    ¬ IsTypeA P := by
  intro hA
  obtain ⟨_, N, hN, hNnorm, ⟨e⟩⟩ :=
    exists_mem_universalNormalSetN_mulEquiv_of_isTypeA (p := 2) (m := 2) hP hnc hexp hA
  obtain ⟨_, hDN, _, _, _⟩ := (mem_universalNormalSetN_iff (p := 2) (m := 2)).mp hN
  have hcard_le : Nat.card P ≤ 8 := by
    rw [Nat.card_congr e.toEquiv]
    exact (natCard_quotient_le_of_le hDN).trans
      (by rw [natCard_quotient_universalSubgroupD (p := 2) (m := 2) le_rfl]; norm_num)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk012 with rfl | rfl | rfl
    · rw [pow_zero] at hk
      exact hnc (have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hk).1; inferInstance)
    · rw [pow_one] at hk
      exact hnc (have : IsCyclic P := isCyclic_of_prime_card hk; inferInstance)
    · exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hk)
  have hk_eq3 : k = 3 := by
    rw [hk] at hcard_le
    have hpow : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge3
    have hlt4 : ¬ 4 ≤ k := fun hk4 ↦ by
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
      omega
    omega
  rw [hk_eq3] at hk
  have hmin : Group.IsMinimalNonAbelian P :=
    Group.isMinimalNonAbelian_of_natCard_eq_prime_cube Nat.prime_two hk hnc
  exact not_isTypeA_and_isTypeB ⟨hA, isTypeB_of_isMinimalNonAbelian Nat.prime_two hP hmin⟩

/-- When $p$ is odd or $m \ge 3$ (with $2 \le m$), every quotient $U / N$ with $N \in \mathcal{N}$
has type $\mathcal{A}$. -/
theorem isTypeA_quotient_of_mem_universalNormalSetN {p m : ℕ} [hp : Fact p.Prime]
    (hm : 2 ≤ m) (hpm : p ≠ 2 ∨ 3 ≤ m) {N : Subgroup (UniversalGroupU p m)} [N.Normal]
    (hN : N ∈ universalNormalSetN p m) :
    IsTypeA (UniversalGroupU p m ⧸ N) := by
  obtain ⟨hQnc, hQcrit, hQp, _⟩ := isExponentCritical_quotient_of_mem_universalNormalSetN hm hN
  refine (isTypeA_or_isTypeB_of_isExponentCritical hQnc hQcrit).resolve_right fun hB ↦ ?_
  have hcomm_p : Nat.card (_root_.commutator (UniversalGroupU p m ⧸ N)) = p :=
    ((isTypeB_iff_twoGen_and_card_commutator_eq_prime hp.out hQp hQnc).mp hB).2
  have hinf_bot : N ⊓ _root_.commutator (UniversalGroupU p m) = ⊥ :=
    inf_commutator_eq_bot_of_mem_universalNormalSetN hm hN
  have hsub_bot : (N ⊓ _root_.commutator (UniversalGroupU p m)).subgroupOf
      (_root_.commutator (UniversalGroupU p m)) = ⊥ := by
    rw [hinf_bot]; exact Subgroup.bot_subgroupOf _
  let eComm := Subgroup.quotientSubgroupOfCommutatorEquivCommutatorQuotient N
  have hcomm_card : Nat.card (_root_.commutator (UniversalGroupU p m ⧸ N)) =
      p ^ ((m - 1) * (p - 1)) := by
    rw [← Nat.card_congr eComm.toEquiv, ← natCard_commutator_universalGroupU (p := p) hm]
    have eBot : (_root_.commutator (UniversalGroupU p m) ⧸
        (N ⊓ _root_.commutator (UniversalGroupU p m)).subgroupOf
          (_root_.commutator (UniversalGroupU p m))) ≃*
        _root_.commutator (UniversalGroupU p m) :=
      (QuotientGroup.quotientMulEquivOfEq hsub_bot).trans QuotientGroup.quotientBot
    exact Nat.card_congr eBot.toEquiv
  have hexp_ge2 : 2 ≤ (m - 1) * (p - 1) := by
    have hp2 : 2 ≤ p := hp.out.two_le
    rcases hpm with hpne2 | hm3
    · have hp3 : 3 ≤ p := by omega
      have h1 : 1 ≤ m - 1 := by omega
      have h2 : 2 ≤ p - 1 := by omega
      nlinarith
    · have h1 : 2 ≤ m - 1 := by omega
      have h2 : 1 ≤ p - 1 := by omega
      nlinarith
  have hgt : p < p ^ ((m - 1) * (p - 1)) := by
    have hlt1 : 1 < (m - 1) * (p - 1) := by omega
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.out.one_lt hlt1
  omega

end TheoremE

/-! ### 3. Maximality and Counterexample at $(p, m) = (2, 2)$ -/

section CorollaryAndErrata

/-- At $(p, m) = (2, 2)$, although $D \in \mathcal{N}$ and $|U / D| = 8 = 2^{(2 - 1)(2 + 1)}$, the
quotient $U(2, 2) / D(2, 2)$ has type $\mathcal{B}$ and not type $\mathcal{A}$. -/
theorem not_isTypeA_quotient_universalSubgroupD_two_two :
    universalSubgroupD 2 2 ∈ universalNormalSetN 2 2 ∧
      Nat.card (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2) = 8 ∧
      IsTypeB (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2) ∧
      ¬ IsTypeA (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2) := by
  have hD : universalSubgroupD 2 2 ∈ universalNormalSetN 2 2 :=
    universalSubgroupD_mem_universalNormalSetN (p := 2) (m := 2) le_rfl
  have hcard : Nat.card (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2) = 8 := by
    rw [natCard_quotient_universalSubgroupD (p := 2) (m := 2) le_rfl]
    norm_num
  obtain ⟨hnc, _, hQp, _⟩ :=
    isExponentCritical_quotient_of_mem_universalNormalSetN (p := 2) (m := 2) le_rfl hD
  have hmin : Group.IsMinimalNonAbelian (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2) :=
    Group.isMinimalNonAbelian_of_natCard_eq_prime_cube Nat.prime_two
      (by simpa using hcard) hnc
  have hB : IsTypeB (UniversalGroupU 2 2 ⧸ universalSubgroupD 2 2) :=
    isTypeB_of_isMinimalNonAbelian Nat.prime_two hQp hmin
  exact ⟨hD, hcard, hB, fun hA ↦ not_isTypeA_and_isTypeB ⟨hA, hB⟩⟩

/-- Every finite non-abelian type-$\mathcal{A}$ $p$-group of exponent $p^m$ has order at most
$p^{(m - 1)(p + 1)}$. -/
theorem natCard_le_of_isTypeA {p m : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P) (hexp : Monoid.exponent P = p ^ m)
    (hA : IsTypeA P) :
    Nat.card P ≤ p ^ ((m - 1) * (p + 1)) := by
  obtain ⟨hm, N, hN, hNnorm, ⟨e⟩⟩ :=
    exists_mem_universalNormalSetN_mulEquiv_of_isTypeA hP hnc hexp hA
  obtain ⟨_, hDN, _, _, _⟩ := (mem_universalNormalSetN_iff (p := p) (m := m)).mp hN
  rw [Nat.card_congr e.toEquiv, ← natCard_quotient_universalSubgroupD (p := p) hm]
  exact natCard_quotient_le_of_le hDN

/-- For $2 \le m$ and ($p \ne 2 \lor 3 \le m$), the quotient $Q = U / D$ is the unique largest
finite non-abelian exponent-critical $p$-group of exponent $p^m$ and type $\mathcal{A}$, and it
has cardinality $p^{(m - 1)(p + 1)}$. -/
theorem exists_unique_largest_isTypeA {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m)
    (hpm : p ≠ 2 ∨ 3 ≤ m) :
    let Q := UniversalGroupU p m ⧸ universalSubgroupD p m
    ¬ IsMulCommutative Q ∧ IsExponentCritical Q ∧ IsPGroup p Q ∧
      Monoid.exponent Q = p ^ m ∧ IsTypeA Q ∧
      Nat.card Q = p ^ ((m - 1) * (p + 1)) ∧
      ∀ {P : Type*} [Group P] [Finite P],
        IsPGroup p P → ¬ IsMulCommutative P → Monoid.exponent P = p ^ m → IsTypeA P →
          Nat.card P ≤ Nat.card Q ∧ (Nat.card P = Nat.card Q ↔ Nonempty (P ≃* Q)) := by
  intro Q
  have hD : universalSubgroupD p m ∈ universalNormalSetN p m :=
    universalSubgroupD_mem_universalNormalSetN hm
  obtain ⟨hQnc, hQcrit, hQp, hQexp⟩ :=
    isExponentCritical_quotient_of_mem_universalNormalSetN hm hD
  have hQA : IsTypeA Q := isTypeA_quotient_of_mem_universalNormalSetN hm hpm hD
  have hQcard : Nat.card Q = p ^ ((m - 1) * (p + 1)) :=
    natCard_quotient_universalSubgroupD hm
  refine ⟨hQnc, hQcrit, hQp, hQexp, hQA, hQcard, fun {P} _ _ hP hnc hexp hA ↦ ?_⟩
  refine ⟨hQcard.symm ▸ natCard_le_of_isTypeA hP hnc hexp hA, ?_⟩
  constructor
  · intro heq
    obtain ⟨_, N, hN, hNnorm, ⟨e⟩⟩ :=
      exists_mem_universalNormalSetN_mulEquiv_of_isTypeA hP hnc hexp hA
    obtain ⟨_, hDN, _, _, _⟩ := (mem_universalNormalSetN_iff (p := p) (m := m)).mp hN
    let q : Q →* UniversalGroupU p m ⧸ N :=
      QuotientGroup.lift (universalSubgroupD p m) (QuotientGroup.mk' N) fun x hx ↦
        (QuotientGroup.eq_one_iff x).mpr (hDN hx)
    have hq_surj : Function.Surjective q := fun y ↦ by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨QuotientGroup.mk u, rfl⟩
    have hcard_eq : Nat.card Q = Nat.card (UniversalGroupU p m ⧸ N) := by
      rw [← Nat.card_congr e.toEquiv, heq]
    have hq_bij : Function.Bijective q := hq_surj.bijective_of_nat_card_le hcard_eq.le
    exact ⟨e.trans (MulEquiv.ofBijective q hq_bij).symm⟩
  · rintro ⟨e⟩
    exact Nat.card_congr e.toEquiv

end CorollaryAndErrata

/-! ### 4. Concrete Type $\mathcal{A}$ Witnesses -/

section ConcreteWitnesses

/-- The dihedral group `DihedralGroup 8` ($D_{16}$, order $16$, exponent $8$) is an
exponent-critical $2$-group of type $\mathcal{A}$. -/
theorem isTypeA_dihedralGroup_eight : IsTypeA (DihedralGroup 8) := by
  have hP : IsPGroup 2 (DihedralGroup 8) :=
    IsPGroup.of_card (n := 4) (by rw [Nat.card_eq_fintype_card, DihedralGroup.card]; rfl)
  have hnc : ¬ IsMulCommutative (DihedralGroup 8) :=
    DihedralGroup.not_commutative (by decide) (by decide)
  refine (isTypeA_or_isTypeB_of_isExponentCritical hnc
    isExponentCritical_dihedralGroup_eight).resolve_right fun hB ↦ ?_
  have hcomm_card : Nat.card (_root_.commutator (DihedralGroup 8)) = 2 :=
    ((isTypeB_iff_twoGen_and_card_commutator_eq_prime Nat.prime_two hP hnc).mp hB).2
  have hr2_eq : ⁅DihedralGroup.r (1 : ZMod 8), DihedralGroup.sr (0 : ZMod 8)⁆ =
      DihedralGroup.r (2 : ZMod 8) := by
    rw [commutatorElement_def]
    decide
  have hr2_mem : DihedralGroup.r (2 : ZMod 8) ∈ _root_.commutator (DihedralGroup 8) :=
    hr2_eq ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hr2_ord : orderOf (DihedralGroup.r (2 : ZMod 8)) = 4 := by
    rw [DihedralGroup.orderOf_r]; decide
  have hdvd : 4 ∣ Nat.card (_root_.commutator (DihedralGroup 8)) := by
    rw [← hr2_ord, Subgroup.orderOf_coe (⟨DihedralGroup.r 2, hr2_mem⟩ :
      _root_.commutator (DihedralGroup 8))]
    exact orderOf_dvd_natCard _
  rw [hcomm_card] at hdvd
  exact absurd hdvd (by decide)

/-- The universal quotient $U(3, 2) / D(3, 2)$ (order $3^4 = 81$, exponent $3^2 = 9$) is an
exponent-critical $3$-group of type $\mathcal{A}$. -/
theorem isTypeA_universalQuotientD_three_two :
    IsTypeA (UniversalGroupU 3 2 ⧸ universalSubgroupD 3 2) :=
  isTypeA_quotient_of_mem_universalNormalSetN (p := 3) (m := 2) le_rfl (Or.inl (by decide))
    (universalSubgroupD_mem_universalNormalSetN le_rfl)

end ConcreteWitnesses

end Papers.arxiv_2401_07834
