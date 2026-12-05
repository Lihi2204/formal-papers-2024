module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Costanzo, Mark L. Lewis, Stefano
   Schmidt, Eyob Tsegaye, Gabe Udell, "Characterizing finite groups whose enhanced power graphs
   have universal vertices", arXiv:2402.06157, https://arxiv.org/abs/2402.06157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.PCriterion
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup
import TauCeti.GroupTheory.PGroup

/-!
# Generalized Quaternion Groups, Burnside–Roquette $p$-Groups, and Automorphism $2$-Groups

This module formalizes the structural theory of generalized quaternion groups, normal
$2$-complements, the Burnside–Roquette classification of finite $p$-groups with at most one
subgroup of order $p$, and the automorphism $2$-group property for generalized quaternion groups
of order at least $16$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06157.IsGeneralizedQuaternion`: predicate asserting that a group is
  isomorphic to `QuaternionGroup (2 ^ k)` for some $k \ge 1$ (order $2^{k+2} \ge 8$), with
  structural API (`isGeneralizedQuaternion_congr`, `IsGeneralizedQuaternion.finite`,
  `IsGeneralizedQuaternion.isPGroup_two`, `IsGeneralizedQuaternion.not_isCyclic`,
  `IsGeneralizedQuaternion.natCard_center_eq_two`,
  `IsGeneralizedQuaternion.subgroup_card_two_iff_eq_center`,
  `IsGeneralizedQuaternion.isCyclic_or_isGeneralizedQuaternion_subgroup`, etc.).
* `Papers.arxiv_2402_06157.IsNormalTwoComplement`: predicate for a normal $2$-complement
  $Q \trianglelefteq G$, with Sylow complement characterization
  (`isNormalTwoComplement_iff_of_sylow`), equality with $O_{2'}(G)$ (`eq_piCore`), and
  equivalence with $2$-nilpotency (`exists_isNormalTwoComplement_iff_isPNilpotent_two`).
* `Papers.arxiv_2402_06157.isCyclic_of_odd_of_subsingleton_subgroup_card_prime` and
  `Papers.arxiv_2402_06157.isCyclic_or_isGeneralizedQuaternion_of_subsingleton_subgroup_card_two`:
  the Burnside–Roquette classification of finite $p$-groups possessing at most one subgroup of
  order $p$ (cyclic when $p$ is odd; cyclic or generalized quaternion when $p = 2$).
* `Papers.arxiv_2402_06157.isPGroup_two_mulAut_of_isGeneralizedQuaternion` and
  `Papers.arxiv_2402_06157.isPGroup_two_mulAut_of_sixteen_le_natCard`: for a generalized
  quaternion group $Q$ of order $2^n \ge 16$, $\mathrm{Aut}(Q)$ is a $2$-group.

## Source correspondence

* `main.tex` (§2):
  * Lines 123–149 (`Lemma 2.2`): `isPGroup_two_mulAut_of_isGeneralizedQuaternion`,
    `isPGroup_two_mulAut_of_sixteen_le_natCard`.
  * Lines 167, 175, 179: `IsGeneralizedQuaternion`, `IsNormalTwoComplement`,
    `isCyclic_of_odd_of_subsingleton_subgroup_card_prime`,
    `isCyclic_or_isGeneralizedQuaternion_of_subsingleton_subgroup_card_two`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2402_06157

/-! ### 1. Generalized Quaternion Groups and Structural API -/

section GeneralizedQuaternion

/-- A group $Q$ is *generalized quaternion* (`IsGeneralizedQuaternion Q`) if $Q \simeq* Q_{2^k}$
for some integer $k \ge 1$ (so $|Q| = 2^{k+2} \ge 8$). -/
def IsGeneralizedQuaternion (Q : Type*) [Group Q] : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Q ≃* QuaternionGroup (2 ^ k))

/-- Definitional expansion of `IsGeneralizedQuaternion`. -/
theorem isGeneralizedQuaternion_def (Q : Type*) [Group Q] :
    IsGeneralizedQuaternion Q =
      (∃ k : ℕ, 1 ≤ k ∧ Nonempty (Q ≃* QuaternionGroup (2 ^ k))) := by
  rfl

/-- Logical characterization of `IsGeneralizedQuaternion`. -/
@[simp, grind =]
theorem isGeneralizedQuaternion_iff {Q : Type*} [Group Q] :
    IsGeneralizedQuaternion Q ↔ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Q ≃* QuaternionGroup (2 ^ k)) := by
  rw [isGeneralizedQuaternion_def]

/-- `IsGeneralizedQuaternion` is invariant under group isomorphism. -/
theorem isGeneralizedQuaternion_congr {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂] (e : Q₁ ≃* Q₂) :
    IsGeneralizedQuaternion Q₁ ↔ IsGeneralizedQuaternion Q₂ := by
  simp only [isGeneralizedQuaternion_iff]
  refine ⟨fun ⟨k, hk, ⟨e₁⟩⟩ ↦ ⟨k, hk, ⟨e.symm.trans e₁⟩⟩,
    fun ⟨k, hk, ⟨e₂⟩⟩ ↦ ⟨k, hk, ⟨e.trans e₂⟩⟩⟩

/-- For every $k \ge 1$, `QuaternionGroup (2 ^ k)` is generalized quaternion. -/
theorem isGeneralizedQuaternion_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    IsGeneralizedQuaternion (QuaternionGroup (2 ^ k)) :=
  ⟨k, hk, ⟨MulEquiv.refl _⟩⟩

/-- Every generalized quaternion group is finite. -/
theorem IsGeneralizedQuaternion.finite {Q : Type*} [Group Q] (hQ : IsGeneralizedQuaternion Q) :
    Finite Q := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  exact Finite.of_equiv _ e.symm.toEquiv

/-- Every generalized quaternion group is a $2$-group. -/
theorem IsGeneralizedQuaternion.isPGroup_two {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) : IsPGroup 2 Q := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  exact (IsPGroup.of_card (n := k + 2) (QuaternionGroup.nat_card_two_pow k)).of_equiv e.symm

/-- No generalized quaternion group is cyclic. -/
theorem IsGeneralizedQuaternion.not_isCyclic {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) : ¬ IsCyclic Q := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  intro hcyc
  have hq : IsCyclic (QuaternionGroup (2 ^ k)) := isCyclic_of_surjective e e.surjective
  rw [QuaternionGroup.isCyclic_iff] at hq
  have hle : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Every generalized quaternion group has cardinality $2^n$ for some $n \ge 3$. -/
theorem IsGeneralizedQuaternion.exists_natCard_eq_two_pow {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) : ∃ n : ℕ, 3 ≤ n ∧ Nat.card Q = 2 ^ n := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  refine ⟨k + 2, by omega, ?_⟩
  rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow]

/-- Every generalized quaternion group has cardinality at least $8$. -/
theorem IsGeneralizedQuaternion.eight_le_natCard {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) : 8 ≤ Nat.card Q := by
  obtain ⟨n, hn, hcard⟩ := hQ.exists_natCard_eq_two_pow
  rw [hcard]
  calc 8 = 2 ^ 3 := by decide
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn

/-- The center of a generalized quaternion group has cardinality $2$. -/
theorem IsGeneralizedQuaternion.natCard_center_eq_two {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) : Nat.card (Subgroup.center Q) = 2 := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
  exact QuaternionGroup.natCard_center h2

/-- In a generalized quaternion group $Q$, a subgroup $H \le Q$ has order $2$ if and only if
$H = Z(Q)$. -/
theorem IsGeneralizedQuaternion.subgroup_card_two_iff_eq_center {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) {H : Subgroup Q} :
    Nat.card H = 2 ↔ H = Subgroup.center Q := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  have hn : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hmap_card : Nat.card (H.map e.toMonoidHom) = Nat.card H :=
    Nat.card_congr (e.subgroupMap H).symm.toEquiv
  rw [← hmap_card, QuaternionGroup.natCard_subgroup_eq_two_iff hn,
    ← QuaternionGroup.center_eq_zpowers_a h2, ← Subgroup.map_center_eq e]
  exact ⟨fun h ↦ Subgroup.map_injective e.injective h, fun h ↦ h ▸ rfl⟩

/-- A generalized quaternion group possesses a unique subgroup of order $2$ (namely its center). -/
theorem IsGeneralizedQuaternion.existsUnique_subgroup_card_two {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) : ∃! H : Subgroup Q, Nat.card H = 2 :=
  ⟨Subgroup.center Q, hQ.natCard_center_eq_two,
    fun _ h ↦ hQ.subgroup_card_two_iff_eq_center.mp h⟩

/-- A generalized quaternion group of order $8$ is isomorphic to `QuaternionGroup 2`. -/
theorem IsGeneralizedQuaternion.mulEquiv_quaternionGroup_two_of_natCard_eq_eight {Q : Type*}
    [Group Q] (hQ : IsGeneralizedQuaternion Q) (h8 : Nat.card Q = 8) :
    Nonempty (Q ≃* QuaternionGroup 2) := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  have hcard : 2 ^ (k + 2) = 2 ^ 3 := by
    rw [← QuaternionGroup.nat_card_two_pow k, ← Nat.card_congr e.toEquiv, h8]
    decide
  have hk1 : k = 1 := by
    have hpow := Nat.pow_right_injective (by decide : 1 < 2) hcard
    omega
  subst hk1
  exact ⟨e⟩

/-- A generalized quaternion group of order $16$ is isomorphic to `QuaternionGroup 4`. -/
theorem IsGeneralizedQuaternion.mulEquiv_quaternionGroup_four_of_natCard_eq_sixteen {Q : Type*}
    [Group Q] (hQ : IsGeneralizedQuaternion Q) (h16 : Nat.card Q = 16) :
    Nonempty (Q ≃* QuaternionGroup 4) := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  have hcard : 2 ^ (k + 2) = 2 ^ 4 := by
    rw [← QuaternionGroup.nat_card_two_pow k, ← Nat.card_congr e.toEquiv, h16]
    decide
  have hk2 : k = 2 := by
    have hpow := Nat.pow_right_injective (by decide : 1 < 2) hcard
    omega
  subst hk2
  exact ⟨e⟩

/-- Every subgroup of a generalized quaternion group is either cyclic or generalized quaternion. -/
theorem IsGeneralizedQuaternion.isCyclic_or_isGeneralizedQuaternion_subgroup {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) (H : Subgroup Q) :
    IsCyclic H ∨ IsGeneralizedQuaternion H := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  have hpos : 0 < 2 ^ k := pow_pos (by decide) k
  let H' : Subgroup (QuaternionGroup (2 ^ k)) := H.map e.toMonoidHom
  let eH : H ≃* H' := e.subgroupMap H
  rcases QuaternionGroup.isCyclic_or_exists_dvd_mulEquiv_quaternionGroup hpos H' with
    hcyc | ⟨d, hd2, hd_dvd, ⟨ed⟩⟩
  · exact Or.inl (isCyclic_of_surjective _ eH.symm.surjective)
  · obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd
    have hj : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      subst hjz
      omega
    exact Or.inr (isGeneralizedQuaternion_iff.mpr ⟨j, hj, ⟨eH.trans ed⟩⟩)

end GeneralizedQuaternion

/-! ### 2. Normal $2$-Complements and $2$-Nilpotency -/

section NormalTwoComplement

/-- A subgroup $Q \le G$ is a *normal $2$-complement* (`IsNormalTwoComplement Q`) if $Q$ is
normal in $G$, $Q$ is a $2'$-group, and $Q$ complements every Sylow $2$-subgroup of $G$. -/
def IsNormalTwoComplement {G : Type*} [Group G] (Q : Subgroup G) : Prop :=
  Q.Normal ∧ IsPiGroup ({2}ᶜ : Set ℕ) Q ∧ ∀ P : Sylow 2 G, Subgroup.IsComplement' Q (P : Subgroup G)

/-- Definitional expansion of `IsNormalTwoComplement`. -/
theorem isNormalTwoComplement_def {G : Type*} [Group G] (Q : Subgroup G) :
    IsNormalTwoComplement Q =
      (Q.Normal ∧ IsPiGroup ({2}ᶜ : Set ℕ) Q ∧
        ∀ P : Sylow 2 G, Subgroup.IsComplement' Q (P : Subgroup G)) := by
  rfl

/-- Logical characterization of `IsNormalTwoComplement`. -/
@[simp, grind =]
theorem isNormalTwoComplement_iff {G : Type*} [Group G] {Q : Subgroup G} :
    IsNormalTwoComplement Q ↔
      Q.Normal ∧ IsPiGroup ({2}ᶜ : Set ℕ) Q ∧
        ∀ P : Sylow 2 G, Subgroup.IsComplement' Q (P : Subgroup G) := by
  rw [isNormalTwoComplement_def]

/-- In a finite group $G$, a normal subgroup $Q \trianglelefteq G$ is a normal $2$-complement
iff it complements one Sylow $2$-subgroup $P \in \mathrm{Syl}_2(G)$. -/
theorem isNormalTwoComplement_iff_of_sylow {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    {Q : Subgroup G} :
    IsNormalTwoComplement Q ↔ Q.Normal ∧ Subgroup.IsComplement' Q (P : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun h ↦ ⟨h.1, h.2.2 P⟩, fun ⟨hQnorm, hcomp⟩ ↦ ⟨hQnorm, ?_, fun S ↦ ?_⟩⟩
  · refine isPiGroup_iff_prime_dvd_card.mpr fun p _ hdvd hp2 ↦ ?_
    have hcardQ : Nat.card Q = (P : Subgroup G).index := hcomp.card_left
    rw [hcardQ] at hdvd
    exact P.not_dvd_index ((Set.mem_singleton_iff.mp hp2) ▸ hdvd)
  · have hQ_pi : IsPiGroup ({2}ᶜ : Set ℕ) Q := by
      refine isPiGroup_iff_prime_dvd_card.mpr fun p _ hdvd hp2 ↦ ?_
      have hcardQ : Nat.card Q = (P : Subgroup G).index := hcomp.card_left
      rw [hcardQ] at hdvd
      exact P.not_dvd_index ((Set.mem_singleton_iff.mp hp2) ▸ hdvd)
    have hcard : Nat.card Q * Nat.card (S : Subgroup G) = Nat.card G := by
      rw [S.card_eq_multiplicity, ← P.card_eq_multiplicity]
      exact hcomp.card_mul_card
    have hdisj : Disjoint Q (S : Subgroup G) :=
      IsPiGroup.disjoint_of_disjoint disjoint_compl_left hQ_pi
        (isPiGroup_singleton_iff_isPGroup.mpr S.isPGroup)
    exact Subgroup.isComplement'_of_card_mul_and_disjoint hcard hdisj

/-- In a finite group $G$, any normal $2$-complement equals $O_{2'}(G)$. -/
theorem IsNormalTwoComplement.eq_piCore {G : Type*} [Group G] [Finite G] {Q : Subgroup G}
    (hQ : IsNormalTwoComplement Q) : Q = Subgroup.piCore ({2}ᶜ : Set ℕ) G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  obtain ⟨hQnorm, hQpi, hcomp⟩ := isNormalTwoComplement_iff.mp hQ
  exact (@Group.eq_piCore_of_normal_of_isComplement'_sylow 2 G _ _ Nat.prime_two Q hQnorm hQpi
    P (hcomp P)).1

/-- A finite group $G$ possesses a normal $2$-complement if and only if $G$ is $2$-nilpotent. -/
theorem exists_isNormalTwoComplement_iff_isPNilpotent_two {G : Type*} [Group G] [Finite G] :
    (∃ Q : Subgroup G, IsNormalTwoComplement Q) ↔ Group.IsPNilpotent 2 G := by
  simp only [isNormalTwoComplement_iff]
  exact (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow Nat.prime_two).symm

end NormalTwoComplement

/-! ### 3. Burnside–Roquette Theorem on Finite $p$-Groups with At Most One Subgroup of Order $p$ -/

section BurnsideRoquette

private lemma isCyclic_of_isMulCommutative_card_eq_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, ∀ (A : Type*) [Group A] [IsMulCommutative A] [Finite A],
      Nat.card A = p ^ k →
      (∀ H₁ H₂ : Subgroup A, Nat.card H₁ = p → Nat.card H₂ = p → H₁ = H₂) →
      IsCyclic A := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A _ _ _ hcard huniq
    by_cases hk0 : k = 0
    · subst hk0
      rw [pow_zero] at hcard
      have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hcard).1
      infer_instance
    · by_cases hk1 : k = 1
      · subst hk1
        rw [pow_one] at hcard
        exact isCyclic_of_prime_card hcard
      · have hk2 : 2 ≤ k := by omega
        have h1lt : 1 < Nat.card A := by
          rw [hcard]
          exact Nat.one_lt_pow (by omega) hp.one_lt
        have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp h1lt
        obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' (G := A) p
          (hcard ▸ dvd_pow_self p hk0)
        have hz_mem : z ∈ (⊤ : Subgroup A).ohm p 1 :=
          Subgroup.mem_top_ohm_iff_pow_eq_one.mpr
            (by rw [pow_one, ← hz_ord, pow_orderOf_eq_one])
        have hΩ_eq : (⊤ : Subgroup A).ohm p 1 = Subgroup.zpowers z := by
          refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hz_mem)
          have hxp : x ^ p = 1 := by
            simpa only [pow_one] using Subgroup.mem_top_ohm_iff_pow_eq_one.mp hx
          by_cases hx1 : x = 1
          · exact hx1 ▸ one_mem _
          · have hx_ord : orderOf x = p := (orderOf_eq_prime_iff.mpr ⟨hxp, hx1⟩)
            have heq : Subgroup.zpowers x = Subgroup.zpowers z :=
              huniq _ _ (by rw [Nat.card_zpowers, hx_ord]) (by rw [Nat.card_zpowers, hz_ord])
            exact heq ▸ Subgroup.mem_zpowers x
        have hcard_Ω : Nat.card ↥((⊤ : Subgroup A).ohm p 1) = p := by
          rw [hΩ_eq, Nat.card_zpowers, hz_ord]
        have hmul := Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := A) p 1
        rw [hcard_Ω, hcard, show p ^ k = p * p ^ (k - 1) by
          rw [← pow_succ']; congr 1; omega] at hmul
        have hcard_U : Nat.card ↥((⊤ : Subgroup A).agemo p 1) = p ^ (k - 1) :=
          Nat.eq_of_mul_eq_mul_left hp.pos hmul
        let U := (⊤ : Subgroup A).agemo p 1
        have hU_uniq : ∀ K₁ K₂ : Subgroup U, Nat.card K₁ = p → Nat.card K₂ = p → K₁ = K₂ := by
          intro K₁ K₂ hK₁ hK₂
          apply Subgroup.map_injective U.subtype_injective
          refine huniq _ _ ?_ ?_
          · rwa [← Nat.card_congr (K₁.equivMapOfInjective U.subtype U.subtype_injective).toEquiv]
          · rwa [← Nat.card_congr (K₂.equivMapOfInjective U.subtype U.subtype_injective).toEquiv]
        have hU_cyc : IsCyclic U := ih (k - 1) (by omega) U hcard_U hU_uniq
        obtain ⟨y, hy_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := U)
        have hy_mem : (y : A) ∈ U := y.2
        rw [Subgroup.mem_top_agemo_iff_exists_pow, pow_one] at hy_mem
        obtain ⟨x, hx_pow⟩ := hy_mem
        have hA_pg : IsPGroup p A := IsPGroup.of_card hcard
        obtain ⟨r, hr⟩ := hA_pg.exists_orderOf_eq_pow x
        have hy_ord' : orderOf (y : A) = p ^ (k - 1) := by
          rw [Subgroup.orderOf_coe, hy_ord, hcard_U]
        have hr0 : r ≠ 0 := by
          intro hrz
          rw [hrz, pow_zero, orderOf_eq_one_iff] at hr
          have h1 : (y : A) = 1 := by rw [← hx_pow, hr, one_pow]
          rw [h1, orderOf_one] at hy_ord'
          have h1lt' : 1 < p ^ (k - 1) := Nat.one_lt_pow (by omega) hp.one_lt
          omega
        have hgcd : Nat.gcd (orderOf x) p = p :=
          Nat.gcd_eq_right (hr ▸ dvd_pow_self p hr0)
        have hx_ord_pow : orderOf (x ^ p) = p ^ (r - 1) := by
          rw [orderOf_pow, hgcd, hr, show p ^ r = p ^ (r - 1) * p by
            rw [← pow_succ]; congr 1; omega, Nat.mul_div_cancel _ hp.pos]
        rw [hx_pow, hy_ord'] at hx_ord_pow
        have hrk : r = k := by
          have hinj := Nat.pow_right_injective hp.one_lt hx_ord_pow
          omega
        exact isCyclic_of_orderOf_eq_card x (by rw [hr, hrk, hcard])

/-- Every finite commutative $p$-group possessing at most one subgroup of order $p$ is cyclic. -/
theorem isCyclic_of_isMulCommutative_of_subsingleton_subgroup_card_prime
    {A : Type*} [Group A] [IsMulCommutative A] [Finite A] {p : ℕ} (hp : p.Prime)
    (hA : IsPGroup p A)
    (huniq : ∀ H₁ H₂ : Subgroup A, Nat.card H₁ = p → Nat.card H₂ = p → H₁ = H₂) :
    IsCyclic A := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hcard⟩ := IsPGroup.iff_card.mp hA
  exact isCyclic_of_isMulCommutative_card_eq_prime_pow hp k A hcard huniq

private lemma dvd_choose_two_of_odd {p : ℕ} (hp : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp odd_one).two_dvd]
  exact dvd_mul_right p _

private lemma pow_pred_dvd_sub_one_of_pow_prime_eq_one {p m : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm : 2 ≤ m) {u : ℤ} (hu : (u : ZMod (p ^ m)) ^ p = 1) :
    ((p ^ (m - 1) : ℕ) : ℤ) ∣ u - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : ((p : ℕ) : ℤ) ∣ u - 1 := by
    have hp_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    have hmod := congrArg (ZMod.castHom hp_dvd (ZMod p)) hu
    rw [map_pow, map_intCast, map_one, ZMod.pow_card] at hmod
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hmod, sub_self]
  have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ m - 1 → ((p ^ r : ℕ) : ℤ) ∣ u - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hr1 with hr_eq | hr_lt
      · have hrz : r = 0 := by omega
        subst hrz
        simpa using hp1
      · obtain ⟨c, hc⟩ := ih (by omega) (by omega)
        have hu_eq : u = 1 + (p : ℤ) ^ r * c := by
          push_cast at hc
          linarith
        have hpm_dvd : ((p ^ (r + 2) : ℕ) : ℤ) ∣ u ^ p - 1 := by
          have hle : r + 2 ≤ m := by omega
          have hdvd1 : ((p ^ (r + 2) : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle)
          have hdvd2 : ((p ^ m : ℕ) : ℤ) ∣ u ^ p - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one,
              hu, sub_self]
          exact hdvd1.trans hdvd2
        have hexp : u ^ p - 1 =
            (p : ℤ) ^ (r + 1) * c +
              ∑ j ∈ Finset.Ico 2 (p + 1),
                (p.choose j : ℤ) * ((p : ℤ) ^ r * c) ^ j := by
          have hbin : u ^ p = ∑ j ∈ Finset.range (p + 1),
              ((p : ℤ) ^ r * c) ^ j * 1 ^ (p - j) * (p.choose j : ℤ) := by
            rw [hu_eq, add_comm, add_pow]
          have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
            ext j
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [hbin, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one,
            Nat.choose_one_right]
          have hcongr : ∑ j ∈ Finset.Ico 2 (p + 1),
              ((p : ℤ) ^ r * c) ^ j * (p.choose j : ℤ) =
              ∑ j ∈ Finset.Ico 2 (p + 1), (p.choose j : ℤ) * ((p : ℤ) ^ r * c) ^ j :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [hcongr]
          have hr1_eq : ((p : ℤ) ^ r * c) * (p : ℤ) = (p : ℤ) ^ (r + 1) * c := by
            rw [pow_succ]; ring
          linarith
        have hsum_dvd : ((p ^ (r + 2) : ℕ) : ℤ) ∣
            ∑ j ∈ Finset.Ico 2 (p + 1), (p.choose j : ℤ) * ((p : ℤ) ^ r * c) ^ j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [mul_pow, ← pow_mul]
          by_cases hj2 : j = 2
          · subst hj2
            obtain ⟨q, hq⟩ := dvd_choose_two_of_odd hodd
            rw [hq, Nat.cast_mul]
            have hr2 : r + 1 ≤ r * 2 := by omega
            have hd1 : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ (r * 2) := pow_dvd_pow (p : ℤ) hr2
            obtain ⟨d, hd⟩ := hd1
            refine ⟨(q : ℤ) * (d * c ^ 2), ?_⟩
            push_cast
            calc (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ (r * 2) * c ^ 2)
                = (p : ℤ) * (q : ℤ) * (((p : ℤ) ^ (r + 1) * d) * c ^ 2) := by rw [hd]
              _ = ((p : ℤ) ^ (r + 1) * (p : ℤ)) * ((q : ℤ) * (d * c ^ 2)) := by ring
              _ = (p : ℤ) ^ (r + 2) * ((q : ℤ) * (d * c ^ 2)) := by rw [← pow_succ]
          · have hj3 : r + 2 ≤ r * j := by
              have : 3 ≤ j := by omega
              nlinarith
            have hd1 : ((p ^ (r + 2) : ℕ) : ℤ) ∣ (p : ℤ) ^ (r * j) := by
              push_cast
              exact pow_dvd_pow (p : ℤ) hj3
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd1 _) _
        rw [hexp] at hpm_dvd
        have hterm_dvd : ((p ^ (r + 2) : ℕ) : ℤ) ∣ (p : ℤ) ^ (r + 1) * c :=
          (dvd_add_left hsum_dvd).mp hpm_dvd
        push_cast at hterm_dvd ⊢
        rw [pow_succ (p : ℤ) (r + 1)] at hterm_dvd
        have hp_ne : (p : ℤ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
        obtain ⟨k, hk⟩ := hterm_dvd
        have hc_eq : c = (p : ℤ) * k :=
          mul_left_cancel₀ hp_ne (by linear_combination hk)
        rw [hc, hc_eq, pow_succ (p : ℤ) r]
        push_cast
        exact ⟨k, by ring⟩
  exact hstep (m - 1) (by omega) le_rfl

private lemma pow_mul_eq_of_conj_eq_mul_comm {G : Type*} [Group G] {x b y : G}
    (hb : b * x * b⁻¹ = x * y) (hxy : Commute x y) (hby : Commute b y) (k : ℕ) :
    (x * b) ^ k = x ^ k * y ^ (k.choose 2) * b ^ k := by
  have hbx : b * x = x * y * b := mul_inv_eq_iff_eq_mul.mp hb
  have hbkx : ∀ j : ℕ, b ^ j * x = x * y ^ j * b ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc b ^ (j + 1) * x = b * (b ^ j * x) := by rw [pow_succ', mul_assoc]
        _ = b * (x * y ^ j * b ^ j) := by rw [ih]
        _ = (b * x) * y ^ j * b ^ j := by simp only [mul_assoc]
        _ = (x * y * b) * y ^ j * b ^ j := by rw [hbx]
        _ = x * y * (b * y ^ j) * b ^ j := by simp only [mul_assoc]
        _ = x * y * (y ^ j * b) * b ^ j := by rw [(hby.pow_right j).eq]
        _ = x * (y * y ^ j) * (b * b ^ j) := by simp only [mul_assoc]
        _ = x * y ^ (j + 1) * b ^ (j + 1) := by rw [← pow_succ', ← pow_succ']
  induction k with
  | zero => simp
  | succ k ih =>
    have hcy : Commute (y ^ (k.choose 2)) x := (hxy.symm.pow_left (k.choose 2))
    calc (x * b) ^ (k + 1) = (x * b) ^ k * (x * b) := pow_succ _ k
      _ = (x ^ k * y ^ (k.choose 2) * b ^ k) * (x * b) := by rw [ih]
      _ = x ^ k * y ^ (k.choose 2) * (b ^ k * x) * b := by simp only [mul_assoc]
      _ = x ^ k * y ^ (k.choose 2) * (x * y ^ k * b ^ k) * b := by rw [hbkx k]
      _ = x ^ k * (y ^ (k.choose 2) * x) * y ^ k * (b ^ k * b) := by simp only [mul_assoc]
      _ = x ^ k * (x * y ^ (k.choose 2)) * y ^ k * (b ^ k * b) := by rw [hcy.eq]
      _ = (x ^ k * x) * (y ^ (k.choose 2) * y ^ k) * (b ^ k * b) := by simp only [mul_assoc]
      _ = x ^ (k + 1) * y ^ ((k + 1).choose 2) * b ^ (k + 1) := by
        rw [← pow_succ, ← pow_succ, ← pow_add]
        congr 2
        rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]

private lemma zpowers_eq_zpowers_of_coprime {G : Type*} [Group G] {a : G} {m p : ℕ}
    (hp : p.Prime) (hord : orderOf a = p ^ m) {s : ℤ} (hndvd : ¬ ((p : ℤ) ∣ s)) :
    Subgroup.zpowers (a ^ s) = Subgroup.zpowers a := by
  have hcop_p : Nat.Coprime s.natAbs p :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ hndvd (Int.natCast_dvd.mpr h)).symm
  have hcop : s.gcd (p ^ m : ℕ) = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact (hcop_p.pow_right m).gcd_eq_one
  nth_rw 2 [← zpow_one a]
  rw [Subgroup.zpowers_eq_zpowers_iff', hord, hcop]
  simp

private lemma isCyclic_of_subgroup_eq_top {G : Type*} [Group G] {A : Subgroup G}
    [IsCyclic A] (hA : A = ⊤) : IsCyclic G :=
  isCyclic_of_surjective A.subtype (by rw [← MonoidHom.range_eq_top, Subgroup.range_subtype, hA])

/-- **Burnside–Roquette theorem (odd prime case)**: every finite $p$-group for an odd prime $p$
possessing at most one subgroup of order $p$ is cyclic. -/
theorem isCyclic_of_odd_of_subsingleton_subgroup_card_prime {P : Type*} [Group P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hP : IsPGroup p P)
    (huniq : ∀ H₁ H₂ : Subgroup P, Nat.card H₁ = p → Nat.card H₂ = p → H₁ = H₂) :
    IsCyclic P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hAnorm, hAcomm, hC⟩ := hP.exists_normal_isMulCommutative_centralizer_eq_self
  have hA_uniq : ∀ H₁ H₂ : Subgroup A, Nat.card H₁ = p → Nat.card H₂ = p → H₁ = H₂ := by
    intro H₁ H₂ hH₁ hH₂
    apply Subgroup.map_injective A.subtype_injective
    refine huniq _ _ ?_ ?_
    · rwa [← Nat.card_congr (H₁.equivMapOfInjective A.subtype A.subtype_injective).toEquiv]
    · rwa [← Nat.card_congr (H₂.equivMapOfInjective A.subtype A.subtype_injective).toEquiv]
  have hA_cyc : IsCyclic A :=
    isCyclic_of_isMulCommutative_of_subsingleton_subgroup_card_prime hp (hP.to_subgroup A) hA_uniq
  by_cases htop : A = ⊤
  · exact isCyclic_of_subgroup_eq_top htop
  · exfalso
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
    have hAne_bot : A ≠ ⊥ := by
      intro hbot
      have hctop : Subgroup.centralizer (A : Set P) = ⊤ := by rw [hbot]; simp
      rw [hC] at hctop
      exact htop hctop
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hmz : m = 0 := by omega
      subst hmz
      rw [pow_zero] at hm
      exact hAne_bot (Subgroup.card_eq_one.mp hm)
    have hQ_nt : Nontrivial (P ⧸ A) := QuotientGroup.nontrivial_iff.mpr htop
    have hQ_pg : IsPGroup p (P ⧸ A) := hP.to_quotient A
    have hp_dvd_Q : p ∣ Nat.card (P ⧸ A) :=
      hQ_pg.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm_eq : m = 1 := by omega
      subst hm_eq
      rw [pow_one] at hm
      have hdvd_aut := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hC
      rw [IsCyclic.card_mulAut A, hm, Nat.totient_prime hp] at hdvd_aut
      have hp_dvd : p ∣ p - 1 := hp_dvd_Q.trans hdvd_aut
      have h1 : p ∣ 1 := (Nat.dvd_sub_iff_right hp.one_lt.le dvd_rfl).mp hp_dvd
      exact hp.not_dvd_one h1
    obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ A) p hp_dvd_Q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    have hb_notA : b ∉ A := by
      intro hbA
      have hq1 : (QuotientGroup.mk b : P ⧸ A) = 1 := (QuotientGroup.eq_one_iff b).mpr hbA
      rw [hq1, orderOf_one] at hq_ord
      exact hp.ne_one hq_ord.symm
    have hbp_mem : b ^ p ∈ A := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
    obtain ⟨a₀, ha₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
    let a : P := a₀
    have ha_ord : orderOf a = p ^ m := by rw [Subgroup.orderOf_coe, ha₀_ord, hm]
    have hA_eq : A = Subgroup.zpowers a := by
      refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr a₀.2)
      have hztop : Subgroup.zpowers a₀ = ⊤ :=
        Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers a₀).trans ha₀_ord)
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hztop ▸ Subgroup.mem_top (⟨x, hx⟩ : A))
      exact Subgroup.mem_zpowers_iff.mpr ⟨z, congrArg Subtype.val hz⟩
    have hconj_mem : b * a * b⁻¹ ∈ A := hAnorm.conj_mem a a₀.2 b
    rw [hA_eq, Subgroup.mem_zpowers_iff] at hconj_mem
    obtain ⟨u, hu'⟩ := hconj_mem
    have hu : b * a * b⁻¹ = a ^ u := hu'.symm
    have hu_pow : a ^ (u ^ p) = a ^ (1 : ℤ) := by
      have hconj_bp : b ^ p * a * (b ^ p)⁻¹ = a := by
        have hcomm := Subgroup.mem_center_iff.mp
          (Subgroup.center_eq_top (G := A) ▸ Subgroup.mem_top (⟨b ^ p, hbp_mem⟩ : A)) a₀
        have hval : a * b ^ p = b ^ p * a := congrArg Subtype.val hcomm
        calc b ^ p * a * (b ^ p)⁻¹ = a * b ^ p * (b ^ p)⁻¹ := by rw [hval]
          _ = a := mul_inv_cancel_right a (b ^ p)
      have hiter : ∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ (u ^ j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          calc b ^ (j + 1) * a * (b ^ (j + 1))⁻¹
              = b * (b ^ j * a * (b ^ j)⁻¹) * b⁻¹ := by
                rw [pow_succ', mul_inv_rev]; group
            _ = b * (a ^ (u ^ j)) * b⁻¹ := by rw [ih]
            _ = (b * a * b⁻¹) ^ (u ^ j) := by
                simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj b) a (u ^ j)
            _ = a ^ (u ^ (j + 1)) := by
                rw [hu, ← zpow_mul, ← pow_succ']
      calc a ^ (u ^ p) = b ^ p * a * (b ^ p)⁻¹ := (hiter p).symm
        _ = a ^ (1 : ℤ) := by rw [hconj_bp, zpow_one]
    have hu_mod : (u : ZMod (p ^ m)) ^ p = 1 := by
      rw [zpow_eq_zpow_iff_modEq, ha_ord, ← ZMod.intCast_eq_intCast_iff] at hu_pow
      simpa only [Int.cast_pow, Int.cast_one] using hu_pow
    have hpm1_dvd : ((p ^ (m - 1) : ℕ) : ℤ) ∣ u - 1 :=
      pow_pred_dvd_sub_one_of_pow_prime_eq_one hp hodd hm2 hu_mod
    have hu_ne1 : a ^ u ≠ a := by
      intro heq
      have hba : b * a = a * b := mul_inv_eq_iff_eq_mul.mp (hu.trans heq)
      have hbC : b ∈ Subgroup.centralizer (A : Set P) := by
        intro y hy
        rw [hA_eq, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hy
        obtain ⟨z, rfl⟩ := hy
        exact (Commute.zpow_left hba.symm z).eq
      exact hb_notA (hC ▸ hbC)
    let c : P := a ^ (u - 1)
    have hc_ne1 : c ≠ 1 := by
      intro hc1
      apply hu_ne1
      dsimp only [c] at hc1
      rw [show u = 1 + (u - 1) by ring, zpow_add, zpow_one, hc1, mul_one]
    have hc_pow_p : c ^ p = 1 := by
      obtain ⟨d, hd⟩ := hpm1_dvd
      have hexp : (u - 1) * (p : ℤ) = ((p ^ m : ℕ) : ℤ) * d := by
        rw [hd, show p ^ m = p ^ (m - 1) * p by rw [← pow_succ]; congr 1; omega]
        push_cast; ring
      dsimp only [c]
      rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, zpow_natCast, ← ha_ord,
        pow_orderOf_eq_one, one_zpow]
    have hbc_comm : Commute b c := by
      have hconj_c : b * c * b⁻¹ = c := by
        have h : b * a ^ (u - 1) * b⁻¹ = (b * a * b⁻¹) ^ (u - 1) := by
          simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj b) a (u - 1)
        rw [hu, ← zpow_mul] at h
        have hpm_dvd : ((p ^ m : ℕ) : ℤ) ∣ (u - 1) - u * (u - 1) := by
          rw [show (u - 1) - u * (u - 1) = -((u - 1) ^ 2) by ring]
          apply dvd_neg.mpr
          obtain ⟨d, hd⟩ := hpm1_dvd
          rw [hd, mul_pow]
          push_cast
          rw [← pow_mul]
          have hm_le : m ≤ (m - 1) * 2 := by omega
          have hdvd : ((p ^ m : ℕ) : ℤ) ∣ (p : ℤ) ^ ((m - 1) * 2) := by
            push_cast
            exact pow_dvd_pow (p : ℤ) hm_le
          exact dvd_mul_of_dvd_left hdvd _
        have ha_eq : a ^ (u * (u - 1)) = a ^ (u - 1) := by
          rw [zpow_eq_zpow_iff_modEq, ha_ord]
          exact Int.modEq_iff_dvd.mpr hpm_dvd
        exact h.trans ha_eq
      exact mul_inv_eq_iff_eq_mul.mp hconj_c
    have hpow_formula : ∀ t : ℤ, (a ^ t * b) ^ p = a ^ (t * p) * b ^ p := by
      intro t
      have hconj_at : b * a ^ t * b⁻¹ = a ^ t * c ^ t := by
        have h : b * a ^ t * b⁻¹ = (b * a * b⁻¹) ^ t := by
          simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj b) a t
        rw [hu, ← zpow_mul] at h
        have hct : a ^ (u * t) = a ^ t * c ^ t := by
          dsimp only [c]
          rw [← zpow_mul, ← zpow_add]
          congr 1
          ring
        exact h.trans hct
      have hat_ct : Commute (a ^ t) (c ^ t) := by
        dsimp only [c]
        rw [← zpow_mul, mul_comm (u - 1) t]
        exact ((Commute.refl a).zpow_left t).zpow_right (t * (u - 1))
      have hb_ct : Commute b (c ^ t) := hbc_comm.zpow_right t
      rw [pow_mul_eq_of_conj_eq_mul_comm hconj_at hat_ct hb_ct p]
      have hct_pow : (c ^ t) ^ p.choose 2 = 1 := by
        obtain ⟨q, hq⟩ := dvd_choose_two_of_odd hodd
        rw [hq, pow_mul]
        have hcp : (c ^ t) ^ p = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm t (p : ℤ), zpow_mul, zpow_natCast, hc_pow_p,
            one_zpow]
        rw [hcp, one_pow]
      rw [hct_pow, mul_one, ← zpow_natCast, ← zpow_mul]
    rw [hA_eq, Subgroup.mem_zpowers_iff] at hbp_mem
    obtain ⟨s, hs⟩ := hbp_mem
    have hp_dvd_s : (p : ℤ) ∣ s := by
      by_contra hndvd
      have hsub : A ≤ Subgroup.zpowers b := by
        rw [hA_eq, ← zpowers_eq_zpowers_of_coprime hp ha_ord hndvd, hs]
        exact Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers b) p)
      have hbC : b ∈ Subgroup.centralizer (A : Set P) := by
        intro y hy
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hsub hy)
        exact (Commute.zpow_left rfl z).eq
      exact hb_notA (hC ▸ hbC)
    obtain ⟨t, ht⟩ := hp_dvd_s
    let b' : P := a ^ (-t) * b
    have hb'_notA : b' ∉ A := by
      intro hb'A
      exact hb_notA (by
        have hmem : a ^ t * b' ∈ A := A.mul_mem (zpow_mem a₀.2 t) hb'A
        simpa [b', ← mul_assoc, ← zpow_add] using hmem)
    have hb'_ne1 : b' ≠ 1 := fun h1 ↦ hb'_notA (h1 ▸ A.one_mem)
    have hb'_pow : b' ^ p = 1 := by
      dsimp only [b']
      rw [hpow_formula (-t), ← hs, ht, ← zpow_add]
      have hzero : -t * (p : ℤ) + (p : ℤ) * t = 0 := by ring
      rw [hzero, zpow_zero]
    have hb'_ord : orderOf b' = p := orderOf_eq_prime_iff.mpr ⟨hb'_pow, hb'_ne1⟩
    have hc_ord : orderOf c = p := orderOf_eq_prime_iff.mpr ⟨hc_pow_p, hc_ne1⟩
    have hsub_eq : Subgroup.zpowers b' = Subgroup.zpowers c :=
      huniq _ _ (by rw [Nat.card_zpowers, hb'_ord]) (by rw [Nat.card_zpowers, hc_ord])
    have hb'_in_c : b' ∈ Subgroup.zpowers c := hsub_eq ▸ Subgroup.mem_zpowers b'
    have hc_in_A : Subgroup.zpowers c ≤ A := Subgroup.zpowers_le.mpr (zpow_mem a₀.2 (u - 1))
    exact hb'_notA (hc_in_A hb'_in_c)

private lemma zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma mul_ofAdd_one_sq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide

private lemma eq_of_orderOf_eq_two_of_zpowers_eq {G : Type*} [Group G] {x y : G}
    (hx : orderOf x = 2) (hy : orderOf y = 2)
    (h : Subgroup.zpowers x = Subgroup.zpowers y) : x = y := by
  have hy_mem : y ∈ Subgroup.zpowers x := h ▸ Subgroup.mem_zpowers y
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
  have hmod : x ^ (k % 2) = y := by
    rwa [← zpow_mod_orderOf, hx] at hk
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0, zpow_zero] at hmod
    have hy1 : orderOf y = 1 := by rw [← hmod, orderOf_one]
    omega
  · rw [h1, zpow_one] at hmod
    exact hmod

private lemma not_subsingleton_card_two_of_exists_ne {G : Type*} [Group G]
    (huniq : ∀ H₁ H₂ : Subgroup G, Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂)
    {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) (hne : x ≠ y) : False :=
  hne (eq_of_orderOf_eq_two_of_zpowers_eq hx hy
    (huniq _ _ (by rw [Nat.card_zpowers, hx]) (by rw [Nat.card_zpowers, hy])))

private lemma not_uniq_two_prod_two_pow {m : ℕ} (hm : 1 ≤ m)
    (huniq : ∀ H₁ H₂ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m))),
      Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : 2 ^ (m - 1) < 2 ^ m :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  let x : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m)) :=
    (Multiplicative.ofAdd 1, 1)
  let y : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m)) :=
    (1, Multiplicative.ofAdd ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)))
  have hx1 : x ≠ 1 := fun h ↦ by
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.fst h
    rw [← ofAdd_zero] at h1
    exact zmod_two_one_ne_zero (Multiplicative.ofAdd.injective h1)
  have hy1 : y ≠ 1 := fun h ↦ by
    have h2 : Multiplicative.ofAdd ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 1 := congrArg Prod.snd h
    rw [← ofAdd_zero] at h2
    have hmod := (ZMod.natCast_eq_zero_iff (2 ^ (m - 1)) (2 ^ m)).mp
      (Multiplicative.ofAdd.injective h2)
    have hle := Nat.le_of_dvd (pow_pos (by decide) (m - 1)) hmod
    omega
  have hx2 : x ^ 2 = 1 := Prod.ext mul_ofAdd_one_sq (one_pow 2)
  have hy2 : y ^ 2 = 1 := by
    refine Prod.ext (one_pow 2) (Multiplicative.toAdd.injective ?_)
    change (2 : ℕ) • ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0
    rw [nsmul_eq_mul, ← Nat.cast_mul,
      show 2 * 2 ^ (m - 1) = 2 ^ m by rw [← pow_succ']; congr 1; omega, ZMod.natCast_self]
  exact not_subsingleton_card_two_of_exists_ne huniq
    (orderOf_eq_prime_iff.mpr ⟨hx2, hx1⟩) (orderOf_eq_prime_iff.mpr ⟨hy2, hy1⟩)
    (fun h ↦ by
      have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.fst h
      rw [← ofAdd_zero] at h1
      exact zmod_two_one_ne_zero (Multiplicative.ofAdd.injective h1))

private lemma not_uniq_two_dihedral {n : ℕ} (hn : 2 ≤ n)
    (huniq : ∀ H₁ H₂ : Subgroup (DihedralGroup n),
      Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂) : False := by
  have hne : DihedralGroup.sr (0 : ZMod n) ≠ DihedralGroup.sr (1 : ZMod n) := by
    intro h
    have h01 := congrArg ZMod.val (DihedralGroup.sr.inj h)
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] at h01
    omega
  exact not_subsingleton_card_two_of_exists_ne huniq
    (DihedralGroup.orderOf_sr 0) (DihedralGroup.orderOf_sr 1) hne

private lemma not_uniq_two_modular (k : ℕ)
    (huniq : ∀ H₁ H₂ : Subgroup (ModularMaximalCyclicGroup 2 k),
      Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : ModularMaximalCyclicGroup 2 k := SplitMetacyclicGroup.s _ _ _ _
  let y : ModularMaximalCyclicGroup 2 k :=
    SemidirectProduct.inl (Multiplicative.ofAdd ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))))
  have hx1 : x ≠ 1 := fun h ↦ by
    have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h
    rw [← ofAdd_zero] at hr
    exact zmod_two_one_ne_zero (Multiplicative.ofAdd.injective hr)
  have hx2 : x ^ 2 = 1 := by
    dsimp only [x]
    rw [SplitMetacyclicGroup.s_def, ← map_pow, mul_ofAdd_one_sq, map_one]
  have hy1 : y ≠ 1 := fun h ↦ by
    have hl := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
    have hmod := (ZMod.natCast_eq_zero_iff (2 ^ (k + 1)) (2 ^ (k + 2))).mp hl
    have hle := Nat.le_of_dvd (pow_pos (by decide) (k + 1)) hmod
    have hlt : 2 ^ (k + 1) < 2 ^ (k + 2) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    omega
  have hy2 : y ^ 2 = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
      ZMod.natCast_self, ofAdd_zero, map_one]
  exact not_subsingleton_card_two_of_exists_ne huniq
    (orderOf_eq_prime_iff.mpr ⟨hx2, hx1⟩) (orderOf_eq_prime_iff.mpr ⟨hy2, hy1⟩)
    (fun h ↦ by
      have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h
      rw [← ofAdd_zero] at hr
      exact zmod_two_one_ne_zero (Multiplicative.ofAdd.injective hr))

private lemma not_uniq_two_semidihedral (k : ℕ)
    (huniq : ∀ H₁ H₂ : Subgroup (SemidihedralGroup k),
      Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : SemidihedralGroup k := SplitMetacyclicGroup.s _ _ _ _
  let y : SemidihedralGroup k :=
    SemidirectProduct.inl (Multiplicative.ofAdd ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))))
  have hx1 : x ≠ 1 := fun h ↦ by
    have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h
    rw [← ofAdd_zero] at hr
    exact zmod_two_one_ne_zero (Multiplicative.ofAdd.injective hr)
  have hx2 : x ^ 2 = 1 := by
    dsimp only [x]
    rw [SplitMetacyclicGroup.s_def, ← map_pow, mul_ofAdd_one_sq, map_one]
  have hy1 : y ≠ 1 := fun h ↦ by
    have hl := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
    have hmod := (ZMod.natCast_eq_zero_iff (2 ^ (k + 2)) (2 ^ (k + 3))).mp hl
    have hle := Nat.le_of_dvd (pow_pos (by decide) (k + 2)) hmod
    have hlt : 2 ^ (k + 2) < 2 ^ (k + 3) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    omega
  have hy2 : y ^ 2 = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
      ZMod.natCast_self, ofAdd_zero, map_one]
  exact not_subsingleton_card_two_of_exists_ne huniq
    (orderOf_eq_prime_iff.mpr ⟨hx2, hx1⟩) (orderOf_eq_prime_iff.mpr ⟨hy2, hy1⟩)
    (fun h ↦ by
      have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h
      rw [← ofAdd_zero] at hr
      exact zmod_two_one_ne_zero (Multiplicative.ofAdd.injective hr))

private lemma uniq_two_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f)
    (huniq : ∀ H₁ H₂ : Subgroup H, Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂) :
    ∀ K₁ K₂ : Subgroup G, Nat.card K₁ = 2 → Nat.card K₂ = 2 → K₁ = K₂ := by
  intro K₁ K₂ hK₁ hK₂
  apply Subgroup.map_injective hf
  refine huniq _ _ ?_ ?_
  · rwa [← Nat.card_congr (K₁.equivMapOfInjective f hf).toEquiv]
  · rwa [← Nat.card_congr (K₂.equivMapOfInjective f hf).toEquiv]

private def invMulAut (G : Type*) [Group G] [IsMulCommutative G] : MulAut G where
  toFun g := g⁻¹
  invFun g := g⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' a b := by rw [mul_inv_rev, mul_comm']

private lemma quotient_order_two_sup_mulEquiv_quaternionGroup {P : Type*} [Group P]
    (huniq : ∀ H₁ H₂ : Subgroup P, Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂)
    {A : Subgroup P} [A.Normal] [IsCyclic A]
    (hC : Subgroup.centralizer (A : Set P) = A) {m : ℕ} (hm : Nat.card A = 2 ^ m)
    (hm2 : 2 ≤ m) {g : P} (hg_ord : orderOf (QuotientGroup.mk g : P ⧸ A) = 2) :
    Nonempty ((A ⊔ Subgroup.zpowers g : Subgroup P) ≃* QuaternionGroup (2 ^ (m - 1))) := by
  let B : Subgroup P := A ⊔ Subgroup.zpowers g
  let A₀ : Subgroup B := A.subgroupOf B
  have hAB : A ≤ B := le_sup_left
  have hA₀_cyc : IsCyclic A₀ :=
    isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hAB).symm.surjective
  have hA₀_card : Nat.card A₀ = 2 ^ m := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAB).toEquiv, hm]
  let φ : B →* P ⧸ A := (QuotientGroup.mk' A).comp B.subtype
  have hφ_ker : φ.ker = A₀ := by
    ext x
    exact QuotientGroup.eq_one_iff (x : P)
  have hφ_range : φ.range = Subgroup.zpowers (QuotientGroup.mk g : P ⧸ A) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype,
      show B = A ⊔ Subgroup.zpowers g from rfl, Subgroup.map_sup, MonoidHom.map_zpowers]
    have hAmap : A.map (QuotientGroup.mk' A) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    rw [hAmap, bot_sup_eq]
    rfl
  let eQ : B ⧸ A₀ ≃* Subgroup.zpowers (QuotientGroup.mk g : P ⧸ A) :=
    ((QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivRange φ)).trans (MulEquiv.subgroupCongr hφ_range)
  have hA₀_idx : A₀.index = 2 := by
    rw [Subgroup.index_eq_card, Nat.card_congr eQ.toEquiv, Nat.card_zpowers, hg_ord]
  have hB_card : Nat.card B = 2 ^ (m + 1) := by
    have hmul := A₀.card_mul_index
    rw [hA₀_card, hA₀_idx, ← pow_succ] at hmul
    exact hmul.symm
  have hg_notA : g ∉ A := by
    intro hgA
    have hq1 : (QuotientGroup.mk g : P ⧸ A) = 1 := (QuotientGroup.eq_one_iff g).mpr hgA
    rw [hq1, orderOf_one] at hg_ord
    omega
  have hB_nc : ¬ IsCyclic B := by
    intro hcyc
    have hcomm := hcyc.isMulCommutative
    have hgC : g ∈ Subgroup.centralizer (A : Set P) := by
      intro y hy
      let g' : B := ⟨g, (le_sup_right : Subgroup.zpowers g ≤ B) (Subgroup.mem_zpowers g)⟩
      let y' : B := ⟨y, (le_sup_left : A ≤ B) hy⟩
      exact congrArg Subtype.val (mul_comm' y' g')
    exact hg_notA (hC ▸ hgC)
  have hB_uniq : ∀ H₁ H₂ : Subgroup B, Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂ :=
    uniq_two_of_injective B.subtype B.subtype_injective huniq
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hB_card hB_nc hA₀_idx with
    h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exfalso
    obtain ⟨e⟩ := h
    exact not_uniq_two_prod_two_pow (by omega : 1 ≤ m + 1 - 1)
      (uniq_two_of_injective e.symm.toMonoidHom e.symm.injective hB_uniq)
  · exfalso
    obtain ⟨e⟩ := h
    exact not_uniq_two_modular (m + 1 - 3)
      (uniq_two_of_injective e.symm.toMonoidHom e.symm.injective hB_uniq)
  · exfalso
    obtain ⟨e⟩ := h
    have h2n : 2 ≤ 2 ^ (m + 1 - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (m + 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact not_uniq_two_dihedral h2n
      (uniq_two_of_injective e.symm.toMonoidHom e.symm.injective hB_uniq)
  · obtain ⟨e⟩ := h
    rw [show m + 1 - 2 = m - 1 by omega] at e
    exact ⟨e⟩
  · exfalso
    obtain ⟨e⟩ := h
    exact not_uniq_two_semidihedral (m + 1 - 4)
      (uniq_two_of_injective e.symm.toMonoidHom e.symm.injective hB_uniq)

/-- **Burnside–Roquette theorem ($p = 2$ case)**: every finite $2$-group possessing at most one
subgroup of order $2$ is either cyclic or generalized quaternion. -/
theorem isCyclic_or_isGeneralizedQuaternion_of_subsingleton_subgroup_card_two
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (huniq : ∀ H₁ H₂ : Subgroup P, Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂) :
    IsCyclic P ∨ IsGeneralizedQuaternion P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨A, hAnorm, hAcomm, hC⟩ := hP.exists_normal_isMulCommutative_centralizer_eq_self
  have hA_uniq : ∀ H₁ H₂ : Subgroup A, Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂ :=
    uniq_two_of_injective A.subtype A.subtype_injective huniq
  have hA_cyc : IsCyclic A :=
    isCyclic_of_isMulCommutative_of_subsingleton_subgroup_card_prime Nat.prime_two
      (hP.to_subgroup A) hA_uniq
  by_cases htop : A = ⊤
  · exact Or.inl (isCyclic_of_subgroup_eq_top htop)
  · right
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
    have hAne_bot : A ≠ ⊥ := by
      intro hbot
      have hctop : Subgroup.centralizer (A : Set P) = ⊤ := by rw [hbot]; simp
      rw [hC] at hctop
      exact htop hctop
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hmz : m = 0 := by omega
      subst hmz
      rw [pow_zero] at hm
      exact hAne_bot (Subgroup.card_eq_one.mp hm)
    have hQ_nt : Nontrivial (P ⧸ A) := QuotientGroup.nontrivial_iff.mpr htop
    have hQ_pg : IsPGroup 2 (P ⧸ A) := hP.to_quotient A
    have h2_dvd_Q : 2 ∣ Nat.card (P ⧸ A) :=
      hQ_pg.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm_eq : m = 1 := by omega
      subst hm_eq
      rw [pow_one] at hm
      have hdvd_aut := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hC
      rw [IsCyclic.card_mulAut A, hm, Nat.totient_two] at hdvd_aut
      have := Nat.eq_one_of_dvd_one (h2_dvd_Q.trans hdvd_aut)
      omega
    have hQ_card_two : Nat.card (P ⧸ A) = 2 := by
      rcases eq_or_lt_of_le hm2 with hm_eq | hm3
      · have hdvd_aut := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hC
        have htot : Nat.totient (2 ^ 2) = 2 := by decide
        rw [IsCyclic.card_mulAut A, hm, ← hm_eq, htot] at hdvd_aut
        exact Nat.dvd_antisymm hdvd_aut h2_dvd_Q
      · have hAut_comm : IsMulCommutative (MulAut A) := by
          refine ⟨⟨fun f g ↦ (IsCyclic.mulAutMulEquiv A).injective ?_⟩⟩
          rw [map_mul, mul_comm, map_mul]
        have hinj := Subgroup.quotientConjNormalHom_injective (A := A) hC
        have hQ_comm : IsMulCommutative (P ⧸ A) :=
          ⟨⟨fun x y ↦ hinj (by rw [map_mul, mul_comm', map_mul])⟩⟩
        have hconj_inv : ∀ q : P ⧸ A, orderOf q = 2 →
            Subgroup.quotientConjNormalHom A q = invMulAut A := by
          intro q hq_ord
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨e⟩ := quotient_order_two_sup_mulEquiv_quaternionGroup huniq hC hm hm2 hq_ord
          let B : Subgroup P := A ⊔ Subgroup.zpowers g
          let K : Subgroup (QuaternionGroup (2 ^ (m - 1))) :=
            (A.subgroupOf B).map e.toMonoidHom
          have hK_card : Nat.card K = 2 ^ m := by
            rw [Nat.card_congr ((A.subgroupOf B).equivMapOfInjective
                e.toMonoidHom e.injective).symm.toEquiv,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : A ≤ B)).toEquiv, hm]
          have hK_cyc : IsCyclic K :=
            isCyclic_of_surjective _
              ((Subgroup.subgroupOfEquivOfLe (le_sup_left : A ≤ B)).symm.trans
                ((A.subgroupOf B).equivMapOfInjective e.toMonoidHom e.injective)).surjective
          have hK_le : K ≤ TauCeti.quaternionRotations (2 ^ (m - 1)) := by
            by_contra hnot
            have hspec := QuaternionGroup.subgroup_closure_a_xa (pow_pos (by decide) (m - 1)) hnot
            set d := Nat.card ↥(K ⊓ TauCeti.quaternionRotations (2 ^ (m - 1))) / 2
            obtain ⟨_, hd_dvd, _, j, _, hK_eq⟩ := hspec
            have hK_iso : K ≃* QuaternionGroup d :=
              (MulEquiv.subgroupCongr hK_eq).trans
                (QuaternionGroup.dicyclicSubgroupMulEquiv (pow_pos (by decide) (m - 1)) hd_dvd j)
            have hd1 : d = 1 :=
              QuaternionGroup.isCyclic_iff.mp (isCyclic_of_surjective _ hK_iso.surjective)
            have hK4 : Nat.card K = 4 := by
              rw [Nat.card_congr hK_iso.toEquiv, QuaternionGroup.nat_card, hd1]
            have h8le : 8 ≤ 2 ^ m := by
              calc 8 = 2 ^ 3 := by decide
                _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
            rw [hK_card] at hK4
            omega
          have hK_eq : K = TauCeti.quaternionRotations (2 ^ (m - 1)) := by
            refine Subgroup.eq_of_le_of_card_ge hK_le ?_
            rw [QuaternionGroup.card_quaternionRotations, hK_card,
              show 2 * 2 ^ (m - 1) = 2 ^ m by rw [← pow_succ']; congr 1; omega]
          have hgB : g ∈ B := (le_sup_right : Subgroup.zpowers g ≤ B) (Subgroup.mem_zpowers g)
          have hg_notMem : e ⟨g, hgB⟩ ∉ TauCeti.quaternionRotations (2 ^ (m - 1)) := by
            rw [← hK_eq]
            rintro ⟨⟨x, hxB⟩, hxA, hxeq⟩
            have hgx : (⟨g, hgB⟩ : B) = ⟨x, hxB⟩ := e.injective hxeq.symm
            have hgx_val : g = x := congrArg Subtype.val hgx
            have hgA : g ∈ A := hgx_val ▸ hxA
            have hq1 : (QuotientGroup.mk g : P ⧸ A) = 1 := (QuotientGroup.eq_one_iff g).mpr hgA
            rw [hq1, orderOf_one] at hq_ord
            omega
          rw [Subgroup.quotientConjNormalHom_mk]
          ext x
          have hxB : x.1 ∈ B := (le_sup_left : A ≤ B) x.2
          have hx_rot : e ⟨x.1, hxB⟩ ∈ TauCeti.quaternionRotations (2 ^ (m - 1)) := by
            rw [← hK_eq]
            exact ⟨⟨x.1, hxB⟩, x.2, rfl⟩
          have hconj_e :=
            TauCeti.conj_eq_inv_of_notMem_quaternionRotations hg_notMem hx_rot
          have hconj_mem : g * x.1 * g⁻¹ ∈ A := hAnorm.conj_mem _ x.2 g
          have he_conj : e ⟨g * x.1 * g⁻¹, (le_sup_left : A ≤ B) hconj_mem⟩ =
              (e ⟨x.1, hxB⟩)⁻¹ := by
            have hmul : (⟨g * x.1 * g⁻¹, (le_sup_left : A ≤ B) hconj_mem⟩ : B) =
                ⟨g, hgB⟩ * ⟨x.1, hxB⟩ * (⟨g, hgB⟩)⁻¹ := rfl
            rw [hmul, map_mul, map_mul, map_inv]
            exact hconj_e
          have hval : (⟨g * x.1 * g⁻¹, (le_sup_left : A ≤ B) hconj_mem⟩ : B) =
              ⟨x.1⁻¹, (le_sup_left : A ≤ B) (A.inv_mem x.2)⟩ := by
            apply e.injective
            rw [he_conj]
            exact (map_inv e ⟨x.1, hxB⟩).symm
          exact congrArg (Subtype.val : B → P) hval
        have hQ_uniq : ∀ H₁ H₂ : Subgroup (P ⧸ A), Nat.card H₁ = 2 → Nat.card H₂ = 2 → H₁ = H₂ := by
          intro H₁ H₂ hH₁ hH₂
          obtain ⟨q₁, hq₁⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
            (isCyclic_of_prime_card (p := 2) hH₁)
          obtain ⟨q₂, hq₂⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
            (isCyclic_of_prime_card (p := 2) hH₂)
          have hord₁ : orderOf (q₁ : P ⧸ A) = 2 := by
            rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hq₁, Subgroup.card_top, hH₁]
          have hord₂ : orderOf (q₂ : P ⧸ A) = 2 := by
            rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hq₂, Subgroup.card_top, hH₂]
          have hq_eq : (q₁ : P ⧸ A) = q₂ :=
            hinj ((hconj_inv q₁ hord₁).trans (hconj_inv q₂ hord₂).symm)
          have hz_eq : Subgroup.zpowers (q₁ : P ⧸ A) = Subgroup.zpowers (q₂ : P ⧸ A) := by
            rw [hq_eq]
          have hm₁ : H₁ = Subgroup.zpowers (q₁ : P ⧸ A) := by
            simpa [Subgroup.map_top] using congrArg (Subgroup.map H₁.subtype) hq₁.symm
          have hm₂ : H₂ = Subgroup.zpowers (q₂ : P ⧸ A) := by
            simpa [Subgroup.map_top] using congrArg (Subgroup.map H₂.subtype) hq₂.symm
          rw [hm₁, hm₂, hz_eq]
        have hQ_cyc : IsCyclic (P ⧸ A) :=
          isCyclic_of_isMulCommutative_of_subsingleton_subgroup_card_prime Nat.prime_two hQ_pg
            hQ_uniq
        obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp hQ_pg
        have ht1 : 1 ≤ t := by
          by_contra ht0
          have htz : t = 0 := by omega
          subst htz
          rw [pow_zero] at ht
          omega
        by_contra hQ_ne2
        have ht2 : 2 ≤ t := by
          by_contra ht_lt
          have hteq : t = 1 := by omega
          subst hteq
          rw [pow_one] at ht
          exact hQ_ne2 ht
        obtain ⟨q_gen, hq_gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P ⧸ A)
        let r : P ⧸ A := q_gen ^ (2 ^ (t - 2))
        have hr_ord : orderOf r = 4 := by
          dsimp only [r]
          rw [orderOf_pow, hq_gen, ht, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
            Nat.pow_div (by omega) (by decide), show t - (t - 2) = 2 by omega]
        have hr2_ord : orderOf (r ^ 2) = 2 := by
          rw [orderOf_pow, hr_ord]
          decide
        have hφ_sq : (Subgroup.quotientConjNormalHom A r) ^ 2 = invMulAut A := by
          rw [← map_pow]
          exact hconj_inv (r ^ 2) hr2_ord
        obtain ⟨a₀, ha₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
        have ha₀_gen : ∀ x : A, x ∈ Subgroup.zpowers a₀ := by
          have hztop : Subgroup.zpowers a₀ = ⊤ :=
            Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers a₀).trans ha₀_ord)
          intro x
          exact hztop ▸ Subgroup.mem_top x
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
          (ha₀_gen (Subgroup.quotientConjNormalHom A r a₀))
        have ha₀_sq : a₀ ^ (k ^ 2) = a₀⁻¹ := by
          have h1 : Subgroup.quotientConjNormalHom A r (Subgroup.quotientConjNormalHom A r a₀) =
              a₀⁻¹ := by
            have hpt := DFunLike.congr_fun hφ_sq a₀
            change ((Subgroup.quotientConjNormalHom A r) ^ 2) a₀ = a₀⁻¹ at hpt
            exact hpt
          rw [← hk, map_zpow, ← hk, ← zpow_mul, ← sq] at h1
          exact h1
        rw [← zpow_neg_one, zpow_eq_zpow_iff_modEq, ha₀_ord, hm] at ha₀_sq
        have h4dvd : ((4 : ℕ) : ℤ) ∣ k ^ 2 + 1 := by
          have hdvd1 : ((4 : ℕ) : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hm2)
          have hdvd2 : ((2 ^ m : ℕ) : ℤ) ∣ k ^ 2 - (-1) := Int.ModEq.dvd ha₀_sq.symm
          simpa [sub_neg_eq_add] using hdvd1.trans hdvd2
        have hmod4 : (k : ZMod 4) ^ 2 + 1 = 0 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h4dvd
          simpa using h4dvd
        have hno : ∀ u : ZMod 4, u ^ 2 + 1 ≠ 0 := by decide
        exact hno (k : ZMod 4) hmod4
    obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ A) 2 (hQ_card_two ▸ dvd_rfl)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨e⟩ := quotient_order_two_sup_mulEquiv_quaternionGroup huniq hC hm hm2 hq_ord
    let B : Subgroup P := A ⊔ Subgroup.zpowers g
    have hg_notA : g ∉ A := by
      intro hgA
      have hq1 : (QuotientGroup.mk g : P ⧸ A) = 1 := (QuotientGroup.eq_one_iff g).mpr hgA
      rw [hq1, orderOf_one] at hq_ord
      omega
    have hB_top : B = ⊤ := by
      have hP_card : Nat.card P = 2 ^ (m + 1) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
        rw [hQ_card_two, hm, ← pow_succ'] at hmul
        exact hmul
      have hB_card : Nat.card B = 2 ^ (m + 1) := by
        rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow, show m - 1 + 2 = m + 1 by
          omega]
      exact Subgroup.eq_top_of_card_eq B (hB_card.trans hP_card.symm)
    have eP : P ≃* QuaternionGroup (2 ^ (m - 1)) :=
      (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hB_top.symm)).trans e
    exact isGeneralizedQuaternion_iff.mpr ⟨m - 1, by omega, ⟨eP⟩⟩

end BurnsideRoquette

/-! ### 4. Automorphism $2$-Groups of Generalized Quaternion Groups of Order $\ge 16$ -/

section MulAutTwoGroup

private def xaIndex {n : ℕ} : QuaternionGroup n → ZMod (2 * n)
  | QuaternionGroup.a _ => 0
  | QuaternionGroup.xa i => i

private lemma xaIndex_xa {n : ℕ} (i : ZMod (2 * n)) : xaIndex (QuaternionGroup.xa i) = i := rfl

private lemma eq_xa_xaIndex_of_notMem_rotations {n : ℕ} {g : QuaternionGroup n}
    (hg : g ∉ TauCeti.quaternionRotations n) : g = QuaternionGroup.xa (xaIndex g) := by
  rcases g with i | i
  · exact absurd (TauCeti.a_mem_quaternionRotations i) hg
  · rfl

private def restrictMulAut {G : Type*} [Group G] (M : Subgroup G) [M.Characteristic] :
    MulAut G →* MulAut M where
  toFun α :=
    { toFun := fun x ↦ ⟨α x.1, by
        have hmap := Subgroup.characteristic_iff_map_eq.mp ‹M.Characteristic› α
        have hx : α x.1 ∈ M.map α.toMonoidHom := Subgroup.mem_map_of_mem α.toMonoidHom x.2
        rwa [hmap] at hx⟩
      invFun := fun x ↦ ⟨α.symm x.1, by
        have hmap := Subgroup.characteristic_iff_map_eq.mp ‹M.Characteristic› α.symm
        have hx : α.symm x.1 ∈ M.map α.symm.toMonoidHom :=
          Subgroup.mem_map_of_mem α.symm.toMonoidHom x.2
        rwa [hmap] at hx⟩
      left_inv := fun x ↦ Subtype.ext (α.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (α.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul α x.1 y.1) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext rfl

private lemma isPGroup_two_mulAut_quaternionGroup_two_pow {k : ℕ} (hk : 2 ≤ k) :
    IsPGroup 2 (MulAut (QuaternionGroup (2 ^ k))) := by
  let Q := QuaternionGroup (2 ^ k)
  let M := TauCeti.quaternionRotations (2 ^ k)
  have hk_ne2 : 2 ^ k ≠ 2 := by
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hM_char : M.Characteristic :=
    QuaternionGroup.characteristic_quaternionRotations_of_ne_two hk_ne2
  let res : MulAut Q →* MulAut M := restrictMulAut M
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hM_pg : IsPGroup 2 M :=
    (IsPGroup.of_card (n := k + 2) (QuaternionGroup.nat_card_two_pow k)).to_subgroup M
  have hAutM_pg : IsPGroup 2 (MulAut M) := IsPGroup.isPGroup_two_mulAut_of_isCyclic hM_pg
  have hQ_pg : IsPGroup 2 (MulAut Q ⧸ res.ker) :=
    (hAutM_pg.to_subgroup res.range).of_equiv (QuotientGroup.quotientKerEquivRange res).symm
  have hfix_a : ∀ (α : res.ker) (i : ZMod (2 * 2 ^ k)),
      α.1 (QuaternionGroup.a i) = QuaternionGroup.a i := by
    intro α i
    have h1 : res α.1 = 1 := MonoidHom.mem_ker.mp α.2
    have hpt := congrArg Subtype.val
      (MulEquiv.ext_iff.mp h1 ⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩)
    exact hpt
  have hxa_notMem : ∀ (α : MulAut Q), α (QuaternionGroup.xa 0) ∉ M := by
    intro α hmem
    have hmap := Subgroup.characteristic_iff_map_eq.mp hM_char α.symm
    have h0 : QuaternionGroup.xa (0 : ZMod (2 * 2 ^ k)) ∈ M := by
      have hm : α.symm (α (QuaternionGroup.xa 0)) ∈ M := by
        rw [← hmap]
        exact Subgroup.mem_map_of_mem α.symm.toMonoidHom hmem
      rwa [α.symm_apply_apply] at hm
    exact TauCeti.xa_notMem_quaternionRotations 0 h0
  let c : res.ker → ZMod (2 * 2 ^ k) := fun α ↦ xaIndex (α.1 (QuaternionGroup.xa 0))
  have hc_spec : ∀ α : res.ker, α.1 (QuaternionGroup.xa 0) = QuaternionGroup.xa (c α) :=
    fun α ↦ eq_xa_xaIndex_of_notMem_rotations (hxa_notMem α.1)
  let ψ : res.ker →* Multiplicative (ZMod (2 * 2 ^ k)) :=
    { toFun := fun α ↦ Multiplicative.ofAdd (c α)
      map_one' := by
        change Multiplicative.ofAdd (xaIndex ((1 : MulAut Q) (QuaternionGroup.xa 0))) = 1
        simp [xaIndex]
      map_mul' := fun α β ↦ by
        rw [← ofAdd_add]
        congr 1
        have hmul : (α * β).1 (QuaternionGroup.xa 0) = QuaternionGroup.xa (c α + c β) := by
          change α.1 (β.1 (QuaternionGroup.xa 0)) = _
          rw [hc_spec β, show QuaternionGroup.xa (c β) =
            QuaternionGroup.xa 0 * QuaternionGroup.a (c β) by
            rw [QuaternionGroup.xa_mul_a, zero_add], map_mul, hc_spec α, hfix_a α,
            QuaternionGroup.xa_mul_a]
        have hidx := congrArg xaIndex hmul
        simpa [c, xaIndex_xa] using hidx }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro α hα
    have hc0 : c α = 0 := Multiplicative.ofAdd.injective hα
    apply Subtype.ext
    apply MulEquiv.toMonoidHom_injective
    apply QuaternionGroup.hom_ext
    · exact hfix_a α 1
    · change α.1 (QuaternionGroup.xa 0) = QuaternionGroup.xa 0
      rw [hc_spec α, hc0]
  have hZ_pg : IsPGroup 2 (Multiplicative (ZMod (2 * 2 ^ k))) := by
    refine IsPGroup.of_card (n := k + 1) ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_succ']
  have hker_pg : IsPGroup 2 res.ker := hZ_pg.of_injective ψ hψ_inj
  exact IsPGroup.of_subgroup_of_quotient hker_pg hQ_pg

/-- For every generalized quaternion group $Q$ of cardinality at least $16$, its automorphism group
$\mathrm{Aut}(Q)$ is a $2$-group. -/
theorem isPGroup_two_mulAut_of_sixteen_le_natCard {Q : Type*} [Group Q]
    (hQ : IsGeneralizedQuaternion Q) (h16 : 16 ≤ Nat.card Q) : IsPGroup 2 (MulAut Q) := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff.mp hQ
  have hcard : Nat.card Q = 2 ^ (k + 2) :=
    (Nat.card_congr e.toEquiv).trans (QuaternionGroup.nat_card_two_pow k)
  have hk2 : 2 ≤ k := by
    have hpow : 2 ^ 4 ≤ 2 ^ (k + 2) := by
      calc 2 ^ 4 = 16 := by decide
        _ ≤ Nat.card Q := h16
        _ = 2 ^ (k + 2) := hcard
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  exact (isPGroup_two_mulAut_quaternionGroup_two_pow hk2).of_equiv (MulAut.congr e).symm

/-- If $Q$ is a generalized quaternion group of order $2^n \ge 16$, then $\mathrm{Aut}(Q)$ is a
$2$-group. -/
theorem isPGroup_two_mulAut_of_isGeneralizedQuaternion {Q : Type*} [Group Q] {n : ℕ}
    (hQ : IsGeneralizedQuaternion Q) (hcard : Nat.card Q = 2 ^ n) (hn : 16 ≤ 2 ^ n) :
    IsPGroup 2 (MulAut Q) :=
  isPGroup_two_mulAut_of_sixteen_le_natCard hQ (hcard ▸ hn)

end MulAutTwoGroup

end Papers.arxiv_2402_06157

end
