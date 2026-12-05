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

public import Papers.arxiv_2402_06157.EnhancedPowerGraph
public import Papers.arxiv_2402_06157.GeneralizedQuaternion
public import Papers.arxiv_2402_06157.TildeGL2Three
public import Papers.arxiv_2402_06157.TildeGL2ThreeCore

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.GroupTheory.Perm.FinFour.Matching

/-!
# Solvable Groups with Nontrivial $K(G)$ and Uniqueness of $\widetilde{\mathrm{GL}}_2(3)$

This module formalizes under standard Lean axioms the solvable characterization of universal
vertices in enhanced power graphs (Theorem A and Lemma 2.3 of the source paper) and the
uniqueness of $\widetilde{\mathrm{GL}}_2(3)$ as a central extension of $S_4$ or order-$48$
isoclinic group with generalized quaternion Sylow $2$-subgroups:

- **Solvable generalized quaternion Sylow $2$-subgroup trichotomy**
  (`exists_isNormalTwoComplement_or_quotient_piCore_mulEquiv_sl2_or_tildeGL2Three`): if $G$ is
  finite and solvable with generalized quaternion Sylow $2$-subgroup $P$, then $G$ has a normal
  $2$-complement, $G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$, or
  $G / O_{2'}(G) \simeq_* \widetilde{\mathrm{GL}}_2(3)$.
- **Uniqueness of $\widetilde{\mathrm{GL}}_2(3)$**
  (`nonempty_mulEquiv_tildeGL2Three_of_card_48`,
  `nonempty_mulEquiv_tildeGL2Three_of_quotient_center_mulEquiv_perm_fin_four`,
  `nonempty_mulEquiv_tildeGL2Three_of_isIsoclinic`): any finite group of order $48$ (or central
  extension of $S_4$) with generalized quaternion Sylow $2$-subgroup is isomorphic to
  `TildeGL2Three` and isoclinic to $\mathrm{GL}(2, 3)$.
- **Main solvable characterization** (`dvd_card_K_iff_of_isSolvable`,
  `factorization_card_K_two_eq_one_of_case_two`, `ordProj_card_K_two_eq_two_of_case_two`,
  `quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K`,
  `one_lt_card_K_iff_exists_branch_of_isSolvable`): exact prime-divisor characterization of
  $p \mid |K(G)|$ for finite solvable groups $G$, the exact $2$-part $|K(G)|_2 = 2$ in case (2),
  and the $3 \mid |K(G)|$ collapse to $G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$.

## Main declarations

- `exists_isNormalTwoComplement_or_quotient_piCore_mulEquiv_sl2_or_tildeGL2Three`: trichotomy for
  finite solvable groups with generalized quaternion Sylow $2$-subgroups.
- `nonempty_mulEquiv_tildeGL2Three_of_card_48`,
  `nonempty_mulEquiv_tildeGL2Three_of_quotient_center_mulEquiv_perm_fin_four`,
  `nonempty_mulEquiv_tildeGL2Three_of_isIsoclinic`: uniqueness of $\widetilde{\mathrm{GL}}_2(3)$.
- `dvd_card_K_iff_of_isSolvable`, `factorization_card_K_two_eq_one_of_case_two`,
  `ordProj_card_K_two_eq_two_of_case_two`,
  `quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K`,
  `one_lt_card_K_iff_exists_branch_of_isSolvable`: Theorem A and refinements.

## Source correspondence

- `main.tex` (arXiv:2402.06157):
  - Section 2, line 116: `nonempty_mulEquiv_tildeGL2Three_of_isIsoclinic`.
  - Section 2, Lemma 2.3 (`\label{generalizedqua}`, lines 153–170):
    `exists_isNormalTwoComplement_or_quotient_piCore_mulEquiv_sl2_or_tildeGL2Three`,
    `nonempty_mulEquiv_tildeGL2Three_of_quotient_center_mulEquiv_perm_fin_four`.
  - Section 1, Theorem A (`\label{K(G) main}`, lines 58–69) and Section 2 (lines 174–181):
    `dvd_card_K_iff_of_isSolvable`, `factorization_card_K_two_eq_one_of_case_two`,
    `ordProj_card_K_two_eq_two_of_case_two`,
    `quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K`,
    `one_lt_card_K_iff_exists_branch_of_isSolvable`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2402_06157/SolvableWitnesses.lean`
regarding the `G / O_3(G)` vs. `G / O_{2'}(G)` slip in the proof of Theorem A (`main.tex:175`).
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_06157

/-! ### 1. Sylow Transport and Generalized Quaternion Trichotomy (Lemma 2.3) -/

private lemma sylow_two_all_isGeneralizedQuaternion {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hP : IsGeneralizedQuaternion P) :
    ∀ S : Sylow 2 G, IsGeneralizedQuaternion S := fun S ↦
  (isGeneralizedQuaternion_congr (Sylow.equiv P S)).mp hP

private lemma sylow_two_quotient_piCore_equiv {G : Type*} [Group G] [Finite G] (P : Sylow 2 G) :
    ∃ Pbar : Sylow 2 (G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G),
      Nonempty (P ≃* Pbar) ∧
      (Pbar : Subgroup (G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G)) =
        (P : Subgroup G).map (QuotientGroup.mk' (Subgroup.piCore ({2}ᶜ : Set ℕ) G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U := Subgroup.piCore ({2}ᶜ : Set ℕ) G
  let π := QuotientGroup.mk' U
  let PbarSub : Subgroup (G ⧸ U) := (P : Subgroup G).map π
  have hdisj : Disjoint U (P : Subgroup G) :=
    IsPiGroup.disjoint_of_disjoint disjoint_compl_left (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) G)
      (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup)
  have hinj : Function.Injective (π.comp (P : Subgroup G).subtype) := by
    intro a b hab
    have h1 : π ((a : G) * (b : G)⁻¹) = 1 := by
      rw [map_mul, map_inv]
      exact mul_inv_eq_one.mpr hab
    have hmemU : (a : G) * (b : G)⁻¹ ∈ U := (QuotientGroup.eq_one_iff _).mp h1
    have hmemP : (a : G) * (b : G)⁻¹ ∈ (P : Subgroup G) := P.mul_mem a.2 (P.inv_mem b.2)
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hdisj hmemU hmemP))
  have hrange : (π.comp (P : Subgroup G).subtype).range = PbarSub := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have eP : P ≃* PbarSub :=
    (MulEquiv.ofBijective (π.comp (P : Subgroup G).subtype).rangeRestrict
      ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab),
        (π.comp (P : Subgroup G).subtype).rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hrange)
  have hHall : PbarSub.IsHallPiSubgroup {2} :=
    (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).map_quotient U
  obtain ⟨Pbar, hPbar⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hHall
  exact ⟨Pbar, ⟨eP.trans (MulEquiv.subgroupCongr hPbar.symm)⟩, hPbar⟩

private lemma isPGroup_two_of_isPGroup_two_mulAut {G : Type*} [Group G]
    (hC : Subgroup.centralizer (Subgroup.pCore 2 G : Set G) ≤ Subgroup.pCore 2 G)
    (hAut : IsPGroup 2 (MulAut (Subgroup.pCore 2 G))) : IsPGroup 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := Subgroup.pCore 2 G
  let φ : G →* MulAut Q := MulAut.conjNormal
  have hker_le_C : φ.ker ≤ Subgroup.centralizer (Q : Set G) := by
    intro g hg q hq
    have hgf : ((φ g) ⟨q, hq⟩ : G) = q := by rw [MonoidHom.mem_ker.mp hg]; rfl
    exact eq_comm.mp (mul_inv_eq_iff_eq_mul.mp (MulAut.conjNormal_apply g ⟨q, hq⟩ ▸ hgf))
  have hker_two : IsPGroup 2 φ.ker := (Subgroup.isPGroup_pCore 2 G).to_le (hker_le_C.trans hC)
  have hquot_two : IsPGroup 2 (G ⧸ φ.ker) :=
    (hAut.to_subgroup φ.range).of_equiv (QuotientGroup.quotientKerEquivRange φ).symm
  exact isPiGroup_singleton_iff_isPGroup.mp <|
    IsPiGroup.of_subgroup_of_quotient (isPiGroup_singleton_iff_isPGroup.mpr hker_two)
      (isPiGroup_singleton_iff_isPGroup.mpr hquot_two)

private lemma pCore_two_eq_fittingSubgroup_of_piCore_eq_bot {G : Type*} [Group G] [Finite G]
    (hU : Subgroup.piCore ({2}ᶜ : Set ℕ) G = ⊥) :
    Subgroup.fittingSubgroup G = Subgroup.pCore 2 G := by
  rw [Subgroup.fittingSubgroup_eq_iSup_primes_pCore]
  refine le_antisymm (iSup_le fun p ↦ ?_)
    (le_iSup (fun q : Nat.Primes ↦ Subgroup.pCore q G) ⟨2, Nat.prime_two⟩)
  by_cases hp2 : (p : ℕ) = 2
  · rw [hp2]
  · have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    have hpi : IsPiGroup ({2}ᶜ : Set ℕ) (Subgroup.pCore p G) :=
      (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore p G)).mono
        (Set.singleton_subset_iff.mpr hp2)
    have hle : Subgroup.pCore p G ≤ Subgroup.piCore ({2}ᶜ : Set ℕ) G :=
      Subgroup.le_piCore_of_isPiGroup hpi
    rw [hU] at hle
    exact hle.trans bot_le

private lemma dichotomy_of_piCore_compl_two_eq_bot {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hU : Subgroup.piCore ({2}ᶜ : Set ℕ) G = ⊥)
    (hSyl : ∀ P : Sylow 2 G, IsGeneralizedQuaternion P) :
    IsPGroup 2 G ∨
      Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
      Nonempty (G ≃* TildeGL2Three) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := Subgroup.pCore 2 G
  have hF : Subgroup.fittingSubgroup G = Q := pCore_two_eq_fittingSubgroup_of_piCore_eq_bot hU
  have hC : Subgroup.centralizer (Q : Set G) ≤ Q := by
    rw [← hF]
    exact Subgroup.centralizer_fittingSubgroup_le_of_isSolvable
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hQ_le_P : Q ≤ (P : Subgroup G) := (Subgroup.isPGroup_pCore 2 G).le_sylow_of_normal P
  let eQ : Q ≃* ↥(Q.subgroupOf (P : Subgroup G)) := (Subgroup.subgroupOfEquivOfLe hQ_le_P).symm
  have hsub : IsCyclic ↥(Q.subgroupOf (P : Subgroup G)) ∨
      IsGeneralizedQuaternion ↥(Q.subgroupOf (P : Subgroup G)) :=
    (hSyl P).isCyclic_or_isGeneralizedQuaternion_subgroup (Q.subgroupOf (P : Subgroup G))
  rcases hsub with hcyc | hgq
  · have : IsCyclic Q := isCyclic_of_surjective _ eQ.symm.surjective
    exact Or.inl (isPGroup_two_of_isPGroup_two_mulAut hC
      (Subgroup.isPGroup_pCore 2 G).isPGroup_two_mulAut_of_isCyclic)
  · have hQ_gq : IsGeneralizedQuaternion Q := (isGeneralizedQuaternion_congr eQ).mpr hgq
    by_cases h16 : 16 ≤ Nat.card Q
    · exact Or.inl (isPGroup_two_of_isPGroup_two_mulAut hC
        (isPGroup_two_mulAut_of_sixteen_le_natCard hQ_gq h16))
    · obtain ⟨n, hn3, hn_card⟩ := hQ_gq.exists_natCard_eq_two_pow
      have hcard8 : Nat.card Q = 8 := by
        have hn_lt : n < 4 := by
          by_contra hn4
          have hpow : 16 ≤ 2 ^ n := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
          exact h16 (hn_card ▸ hpow)
        have hn_eq : n = 3 := by omega
        rw [hn_card, hn_eq]; decide
      obtain ⟨eQ8⟩ := hQ_gq.mulEquiv_quaternionGroup_two_of_natCard_eq_eight hcard8
      by_cases hQ_top : Q = ⊤
      · exact Or.inl (Subgroup.pCore_eq_top_iff.mp hQ_top)
      · exact Or.inr (nonempty_mulEquiv_sl2_three_or_tildeGL2Three_of_pCore_two_mulEquiv_q8
          ⟨eQ8⟩ hC hQ_top hSyl)

/-- **Solvable generalized quaternion Sylow $2$-subgroup trichotomy**: if $G$ is a finite solvable
group and a Sylow $2$-subgroup $P$ of $G$ is generalized quaternion, then either $G$ has a normal
$2$-complement, $G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$, or
$G / O_{2'}(G) \simeq_* \widetilde{\mathrm{GL}}_2(3)$. -/
theorem exists_isNormalTwoComplement_or_quotient_piCore_mulEquiv_sl2_or_tildeGL2Three
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (P : Sylow 2 G) (hP : IsGeneralizedQuaternion P) :
    (∃ Q : Subgroup G, IsNormalTwoComplement Q) ∨
      Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
      Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three) := by
  let U := Subgroup.piCore ({2}ᶜ : Set ℕ) G
  obtain ⟨Pbar, ⟨ePbar⟩, _⟩ := sylow_two_quotient_piCore_equiv P
  have hPbar_gq : IsGeneralizedQuaternion Pbar := (isGeneralizedQuaternion_congr ePbar).mp hP
  rcases dichotomy_of_piCore_compl_two_eq_bot
      (Subgroup.piCore_quotient_piCore_eq_bot ({2}ᶜ : Set ℕ) G)
      (sylow_two_all_isGeneralizedQuaternion Pbar hPbar_gq) with h2 | hSL | hTilde
  · left
    exact exists_isNormalTwoComplement_iff_isPNilpotent_two.mpr
      (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr h2)
  · exact Or.inr (Or.inl hSL)
  · exact Or.inr (Or.inr hTilde)

/-! ### 2. Uniqueness of $\widetilde{\mathrm{GL}}_2(3)$ -/

/-- Any finite group $G$ of order $48$ satisfying $O_2(G) \simeq_* Q_8$,
$C_G(O_2(G)) \le O_2(G)$, and having generalized quaternion Sylow $2$-subgroups is isomorphic to
`TildeGL2Three` (and hence isoclinic to $\mathrm{GL}(2, 3)$). -/
theorem nonempty_mulEquiv_tildeGL2Three_of_card_48
    {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 48)
    (hQ : Nonempty (Subgroup.pCore 2 G ≃* QuaternionGroup 2))
    (hC : Subgroup.centralizer (Subgroup.pCore 2 G : Set G) ≤ Subgroup.pCore 2 G)
    (hSyl : ∀ P : Sylow 2 G, IsGeneralizedQuaternion P) :
    Nonempty (G ≃* TildeGL2Three) := by
  have hne : Subgroup.pCore 2 G ≠ ⊤ := by
    intro htop
    obtain ⟨e⟩ := hQ
    have h8 : Nat.card (Subgroup.pCore 2 G) = 8 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
    have h48 : Nat.card (Subgroup.pCore 2 G) = 48 := by
      rw [htop, Subgroup.card_top, hcard]
    omega
  rcases nonempty_mulEquiv_sl2_three_or_tildeGL2Three_of_pCore_two_mulEquiv_q8 hQ hC hne hSyl with
    hSL | hT
  · exfalso
    obtain ⟨eSL⟩ := hSL
    have h24 : Nat.card G = 24 := (Nat.card_congr eSL.toEquiv).trans natCard_sl2_three
    omega
  · exact hT

private lemma orderOf_swap_fin_four (a b : Fin 4) (hab : a ≠ b) :
    orderOf (Equiv.swap a b) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ fun h1 ↦ hab ?_
  · ext x; simp [sq]
  · have h := Equiv.ext_iff.mp h1 a
    simpa [Equiv.swap_apply_left] using h.symm

private lemma perm_fin_four_no_normal_card_eight (N : Subgroup (Equiv.Perm (Fin 4))) [N.Normal] :
    Nat.card N ≠ 8 := by
  intro h8
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hN_two : IsPGroup 2 N := IsPGroup.of_card (n := 3) (by rw [h8]; decide)
  obtain ⟨P⟩ : Nonempty (Sylow 2 (Equiv.Perm (Fin 4))) := inferInstance
  have hNP : N ≤ (P : Subgroup (Equiv.Perm (Fin 4))) := hN_two.le_sylow_of_normal P
  have hcardP : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    have hfac : (Nat.factorial 4).factorization 2 = 3 := by
      rw [show Nat.factorial 4 = 2 ^ 3 * 3 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
      simp
    rw [hfac]; decide
  have hNP_eq : N = (P : Subgroup (Equiv.Perm (Fin 4))) :=
    Subgroup.eq_of_le_of_card_ge hNP (by rw [h8, hcardP])
  have hP_norm : (P : Subgroup (Equiv.Perm (Fin 4))).Normal := hNP_eq ▸ inferInstance
  have hmem_P : ∀ s : Equiv.Perm (Fin 4), s ^ 2 = 1 → s ∈ (P : Subgroup (Equiv.Perm (Fin 4))) := by
    intro s hs2
    have hz : IsPGroup 2 (Subgroup.zpowers s) := by
      by_cases hs1 : s = 1
      · rw [hs1, Subgroup.zpowers_one_eq_bot]; exact IsPGroup.of_bot
      · exact IsPGroup.of_card (n := 1) (by
          rw [Nat.card_zpowers, orderOf_eq_prime hs2 hs1, pow_one])
    obtain ⟨S, hS⟩ := hz.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 4)) P S
    have hgp : g • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.mem_normalizer_iff.mpr
      fun x ↦ ⟨fun hx ↦ hP_norm.conj_mem x hx g,
        fun hx ↦ by simpa [mul_assoc] using hP_norm.conj_mem _ hx g⁻¹⟩)
    rw [hgp] at hS
    exact hS (Subgroup.mem_zpowers s)
  have h01 : Equiv.swap (0 : Fin 4) 1 ∈ (P : Subgroup (Equiv.Perm (Fin 4))) :=
    hmem_P _ (by ext x; simp [sq])
  have h02 : Equiv.swap (0 : Fin 4) 2 ∈ (P : Subgroup (Equiv.Perm (Fin 4))) :=
    hmem_P _ (by ext x; simp [sq])
  have h3_mem : Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 ∈
      (P : Subgroup (Equiv.Perm (Fin 4))) := P.mul_mem h01 h02
  have h3_dvd : 3 ∣ Nat.card P := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord :
        orderOf (⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2, h3_mem⟩ : P) = 3 := by
      rw [Subgroup.orderOf_mk]
      refine orderOf_eq_prime ?_ ?_
      · ext x; fin_cases x <;> decide
      · intro h1; have h0 := Equiv.ext_iff.mp h1 0; revert h0; decide
    exact hord ▸ orderOf_dvd_natCard _
  rw [hcardP] at h3_dvd
  exact absurd h3_dvd (by decide)

private lemma perm_fin_four_centralizer_kleinFour_le :
    Subgroup.centralizer (TauCeti.symmetricGroupFourMatchingHom.ker : Set (Equiv.Perm (Fin 4))) ≤
      TauCeti.symmetricGroupFourMatchingHom.ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  refine Equiv.ext fun m ↦ TauCeti.symmetricGroupFourMatching_injective ?_
  rw [TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply, Equiv.Perm.one_apply]
  have hm : TauCeti.symmetricGroupFourMatching m ∈ TauCeti.symmetricGroupFourMatchingHom.ker :=
    TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr (Or.inr ⟨m, rfl⟩)
  rw [(hσ _ hm).symm, mul_inv_cancel_right]

private lemma perm_fin_four_not_isGeneralizedQuaternion_sylow
    (P : Sylow 2 (Equiv.Perm (Fin 4))) : ¬ IsGeneralizedQuaternion P := by
  intro hP
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hs1_sq : s1 ^ 2 = 1 := by ext x; fin_cases x <;> decide
  have hs2_sq : s2 ^ 2 = 1 := by ext x; fin_cases x <;> decide
  have hs12 : s1 * s2 = s2 * s1 := by ext x; fin_cases x <;> decide
  have hs12_sq : (s1 * s2) ^ 2 = 1 := by ext x; fin_cases x <;> decide
  let V : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {x | x = 1 ∨ x = s1 ∨ x = s2 ∨ x = s1 * s2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
        · exact Or.inl (one_mul 1)
        · exact Or.inr (Or.inl (one_mul s1))
        · exact Or.inr (Or.inr (Or.inl (one_mul s2)))
        · exact Or.inr (Or.inr (Or.inr (one_mul _)))
        · exact Or.inr (Or.inl (mul_one s1))
        · exact Or.inl (sq s1 ▸ hs1_sq)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, ← sq s1, hs1_sq, one_mul])))
        · exact Or.inr (Or.inr (Or.inl (mul_one s2)))
        · exact Or.inr (Or.inr (Or.inr hs12.symm))
        · exact Or.inl (sq s2 ▸ hs2_sq)
        · exact Or.inr (Or.inl (by rw [hs12, ← mul_assoc, ← sq s2, hs2_sq, one_mul]))
        · exact Or.inr (Or.inr (Or.inr (mul_one _)))
        · exact Or.inr (Or.inr (Or.inl (by rw [mul_assoc, ← hs12, ← mul_assoc, ← sq s1, hs1_sq,
            one_mul])))
        · exact Or.inr (Or.inl (by rw [mul_assoc, ← sq s2, hs2_sq, mul_one]))
        · exact Or.inl (sq (s1 * s2) ▸ hs12_sq)
      inv_mem' := by
        rintro a (rfl | rfl | rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right (sq s1 ▸ hs1_sq)))
        · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right (sq s2 ▸ hs2_sq))))
        · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right (sq (s1 * s2) ▸ hs12_sq)))) }
  have hV_two : IsPGroup 2 V := by
    rw [← isPiGroup_singleton_iff_isPGroup, isPiGroup_iff]
    intro g
    have hsq : g.1 ^ 2 = 1 := by
      rcases g.2 with h | h | h | h <;> rw [h]
      · exact one_pow 2
      · exact hs1_sq
      · exact hs2_sq
      · exact hs12_sq
    have hg_ord : orderOf (g : Equiv.Perm (Fin 4)) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    refine ⟨isOfFinOrder_of_finite g, fun p hp hdvd ↦ ?_⟩
    rw [← Subgroup.orderOf_coe g] at hdvd
    exact Set.mem_singleton_iff.mpr
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hdvd.trans hg_ord))
  obtain ⟨S, hVS⟩ := hV_two.exists_le_sylow
  have hS_gq : IsGeneralizedQuaternion S := sylow_two_all_isGeneralizedQuaternion P hP S
  let H₁ := (Subgroup.zpowers s1).subgroupOf (S : Subgroup (Equiv.Perm (Fin 4)))
  let H₂ := (Subgroup.zpowers s2).subgroupOf (S : Subgroup (Equiv.Perm (Fin 4)))
  have hs1S : s1 ∈ (S : Subgroup (Equiv.Perm (Fin 4))) := hVS (Or.inr (Or.inl rfl))
  have hs2S : s2 ∈ (S : Subgroup (Equiv.Perm (Fin 4))) := hVS (Or.inr (Or.inr (Or.inl rfl)))
  have hH₁_card : Nat.card H₁ = 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hs1S)).toEquiv,
      Nat.card_zpowers, orderOf_swap_fin_four 0 1 (by decide)]
  have hH₂_card : Nat.card H₂ = 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hs2S)).toEquiv,
      Nat.card_zpowers, orderOf_swap_fin_four 2 3 (by decide)]
  have hH_eq : H₁ = H₂ :=
    (hS_gq.subgroup_card_two_iff_eq_center.mp hH₁_card).trans
      (hS_gq.subgroup_card_two_iff_eq_center.mp hH₂_card).symm
  have hs1_in_H₂ : (⟨s1, hs1S⟩ : S) ∈ H₂ := hH_eq ▸ Subgroup.mem_zpowers _
  have hs1_in_z2 : s1 ∈ Subgroup.zpowers s2 := hs1_in_H₂
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hs1_in_z2
  have hs2_zsq : s2 ^ (2 : ℤ) = 1 := by simpa using hs2_sq
  have hs1_ne1 : s1 ≠ 1 := by
    intro h1; have h := Equiv.ext_iff.mp h1 0; revert h; decide
  have hs1_ne_s2 : s2 ≠ s1 := by
    intro h1; have h := Equiv.ext_iff.mp h1 0; revert h; decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, zpow_mul, hs2_zsq, one_zpow] at hk
    exact hs1_ne1 hk.symm
  · rw [zpow_add, zpow_one, zpow_mul, hs2_zsq, one_zpow, one_mul] at hk
    exact hs1_ne_s2 hk

/-- **Uniqueness of $\widetilde{\mathrm{GL}}_2(3)$ as a central extension of $S_4$**: any finite
group $G$ with $|Z(G)| \le 2$ whose central quotient $G / Z(G)$ is isomorphic to $S_4$
(`Equiv.Perm (Fin 4)`) and having generalized quaternion Sylow $2$-subgroups is isomorphic to
`TildeGL2Three` (and therefore isoclinic to $\mathrm{GL}(2, 3)$). -/
theorem nonempty_mulEquiv_tildeGL2Three_of_quotient_center_mulEquiv_perm_fin_four
    {G : Type*} [Group G] [Finite G]
    (hZ_card : Nat.card (Subgroup.center G) ≤ 2)
    (hZ : Nonempty ((G ⧸ Subgroup.center G) ≃* Equiv.Perm (Fin 4)))
    (hSyl : ∀ P : Sylow 2 G, IsGeneralizedQuaternion P) :
    Nonempty (G ≃* TildeGL2Three) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨eZ⟩ := hZ
  let π : G →* Equiv.Perm (Fin 4) := eZ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center G))
  have hπ_surj : Function.Surjective π := eZ.surjective.comp (QuotientGroup.mk'_surjective _)
  have hπ_ker : π.ker = Subgroup.center G := by
    ext g
    simp [π]
  have hS4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hG_quot_card : Nat.card (G ⧸ Subgroup.center G) = 24 :=
    (Nat.card_congr eZ.toEquiv).trans hS4_card
  have hZ_ne_one : Nat.card (Subgroup.center G) ≠ 1 := by
    intro h1
    have hZ_bot : Subgroup.center G = ⊥ := Subgroup.card_eq_one.mp h1
    have heG : G ≃* Equiv.Perm (Fin 4) :=
      (QuotientGroup.quotientBot (G := G)).symm.trans
        ((QuotientGroup.quotientMulEquivOfEq hZ_bot.symm).trans eZ)
    obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
    let P' := (P : Subgroup G).map heG.toMonoidHom
    have hP'_hall : P'.IsHallPiSubgroup {2} :=
      (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).map_mulEquiv heG
    obtain ⟨P0, hP0⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hP'_hall
    have eP : P ≃* P0 := (heG.subgroupMap (P : Subgroup G)).trans (MulEquiv.subgroupCongr hP0.symm)
    exact perm_fin_four_not_isGeneralizedQuaternion_sylow P0
      ((isGeneralizedQuaternion_congr eP).mp (hSyl P))
  have hZ_pos : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
  have hZ_eq2 : Nat.card (Subgroup.center G) = 2 := by omega
  have hG_card : Nat.card G = 48 := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [hG_quot_card, hZ_eq2] at hm
    exact hm
  let V4 := TauCeti.symmetricGroupFourMatchingHom.ker
  have hV4_norm : V4.Normal := inferInstance
  have hV4_idx : V4.index = 6 := by
    rw [V4.index_eq_card, Nat.card_congr TauCeti.symmetricGroupFourQuotientMatchingEquiv.toEquiv,
      Nat.card_perm, Nat.card_fin]; rfl
  let Q := V4.comap π
  have hQ_norm : Q.Normal := hV4_norm.comap π
  have hQ_idx : Q.index = 6 := by
    rw [Subgroup.index_comap_of_surjective V4 hπ_surj, hV4_idx]
  have hQ_card : Nat.card Q = 8 := by
    have hm := Q.card_mul_index; rw [hQ_idx, hG_card] at hm; omega
  have hQ_two : IsPGroup 2 Q := IsPGroup.of_card (n := 3) (by rw [hQ_card]; decide)
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hQ_le_P : Q ≤ (P : Subgroup G) := hQ_two.le_sylow_of_normal P
  let eQ_sub : Q ≃* ↥(Q.subgroupOf (P : Subgroup G)) := (Subgroup.subgroupOfEquivOfLe hQ_le_P).symm
  have hQ_not_cyc : ¬ IsCyclic Q := by
    intro hcyc
    have hV4_eq : V4 = Q.map π := (Subgroup.map_comap_eq_self_of_surjective hπ_surj V4).symm
    have hV4_cyc : IsCyclic V4 := by
      rw [hV4_eq]
      exact isCyclic_of_surjective (π.subgroupMap Q) (fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
    let m0 := TauCeti.symmetricGroupFourMatching 0
    let m1 := TauCeti.symmetricGroupFourMatching 1
    have h0 : m0 ∈ V4 := TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr (Or.inr ⟨0, rfl⟩)
    have h1 : m1 ∈ V4 := TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr (Or.inr ⟨1, rfl⟩)
    have hm0_sq : m0 ^ 2 = 1 := by
      dsimp only [m0]
      rw [TauCeti.symmetricGroupFourMatching_zero, sq]
      ext x; fin_cases x <;> decide
    have hm1_sq : m1 ^ 2 = 1 := by
      dsimp only [m1]
      rw [TauCeti.symmetricGroupFourMatching_one, sq]
      ext x; fin_cases x <;> decide
    have hm0_ne1 : m0 ≠ 1 := by
      intro h
      have hx := Equiv.ext_iff.mp h 0
      dsimp only [m0] at hx
      rw [TauCeti.symmetricGroupFourMatching_zero] at hx
      revert hx; decide
    have hm1_ne1 : m1 ≠ 1 := by
      intro h
      have hx := Equiv.ext_iff.mp h 0
      dsimp only [m1] at hx
      rw [TauCeti.symmetricGroupFourMatching_one] at hx
      revert hx; decide
    have hord0 : orderOf m0 = 2 := orderOf_eq_prime hm0_sq hm0_ne1
    have hord1 : orderOf m1 = 2 := orderOf_eq_prime hm1_sq hm1_ne1
    have hsub1 : (Subgroup.zpowers m0).subgroupOf V4 = (Subgroup.zpowers m1).subgroupOf V4 := by
      rw [IsCyclic.subgroup_eq_iff_card_eq,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr h0)).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr h1)).toEquiv,
        Nat.card_zpowers, Nat.card_zpowers, hord0, hord1]
    have hmem : m0 ∈ Subgroup.zpowers m1 := by
      have hmem' : (⟨m0, h0⟩ : V4) ∈ (Subgroup.zpowers m0).subgroupOf V4 := Subgroup.mem_zpowers _
      rw [hsub1] at hmem'
      exact hmem'
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hm1_zsq : m1 ^ (2 : ℤ) = 1 := by simpa using hm1_sq
    have hm0_ne_m1 : m1 ≠ m0 := fun h ↦ absurd (TauCeti.symmetricGroupFourMatching_injective h)
      (by decide)
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, zpow_mul, hm1_zsq, one_zpow] at hk
      exact hm0_ne1 hk.symm
    · rw [zpow_add, zpow_one, zpow_mul, hm1_zsq, one_zpow, one_mul] at hk
      exact hm0_ne_m1 hk
  have hQ_gq : IsGeneralizedQuaternion Q := by
    rcases (hSyl P).isCyclic_or_isGeneralizedQuaternion_subgroup (Q.subgroupOf (P : Subgroup G))
      with hcyc | hgq
    · exact absurd (isCyclic_of_surjective _ eQ_sub.symm.surjective) hQ_not_cyc
    · exact (isGeneralizedQuaternion_congr eQ_sub).mpr hgq
  obtain ⟨eQ8⟩ := hQ_gq.mulEquiv_quaternionGroup_two_of_natCard_eq_eight hQ_card
  have hQ_eq_core : Subgroup.pCore 2 G = Q := by
    refine le_antisymm ?_ (Subgroup.le_pCore_of_normal_of_isPGroup hQ_two)
    by_contra hnot
    let O := Subgroup.pCore 2 G
    have hQO : Q < O :=
      lt_of_le_of_ne (Subgroup.le_pCore_of_normal_of_isPGroup hQ_two) fun h ↦ hnot (h ▸ le_rfl)
    have hO_le_P : O ≤ (P : Subgroup G) := (Subgroup.isPGroup_pCore 2 G).le_sylow_of_normal P
    have hP_card : Nat.card P = 16 := by
      rw [P.card_eq_multiplicity, hG_card]
      have hfac : (48 : ℕ).factorization 2 = 4 := by
        rw [show (48 : ℕ) = 2 ^ 4 * 3 from rfl,
          Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by decide)]
        simp
      rw [hfac]; decide
    have hd1 : 8 ∣ Nat.card O := hQ_card ▸ Subgroup.card_dvd_of_le hQO.le
    have hd2 : Nat.card O ∣ 16 := hP_card ▸ Subgroup.card_dvd_of_le hO_le_P
    have h8lt : 8 < Nat.card O := by
      by_contra hle8
      have hle' : Nat.card O ≤ 8 := by omega
      have hcard_eq : Nat.card O = 8 := Nat.le_antisymm hle' (Nat.le_of_dvd Nat.card_pos hd1)
      have heq := Subgroup.eq_of_le_of_card_ge hQO.le (by rw [hQ_card, hcard_eq])
      exact hQO.ne heq
    have hO16 : Nat.card O = 16 := by
      have hle16 : Nat.card O ≤ 16 := Nat.le_of_dvd (by decide) hd2
      obtain ⟨m, hm⟩ := hd1
      have : m = 2 := by omega
      omega
    have hO_norm : (O.map π).Normal := Subgroup.Normal.map inferInstance π hπ_surj
    have hZ_le_Q : Subgroup.center G ≤ Q := by
      rw [← hπ_ker]
      exact MonoidHom.ker_le_comap π V4
    have hZ_le_O : Subgroup.center G ≤ O := hZ_le_Q.trans hQO.le
    have hmulO : Nat.card (O.map π) * Nat.card (π.domRestrict O).ker = Nat.card O := by
      have hm := (π.domRestrict O).ker.card_mul_index
      rw [Subgroup.index_eq_card, Nat.card_congr
        (QuotientGroup.quotientKerEquivRange (π.domRestrict O)).toEquiv] at hm
      have hr : (π.domRestrict O).range = O.map π := by
        ext x; simp [Subgroup.mem_map]
      rw [hr, mul_comm] at hm
      exact hm
    have hkerO : Nat.card (π.domRestrict O).ker = 2 := by
      have heq : Nat.card (π.domRestrict O).ker = Nat.card (Subgroup.center G) := by
        refine Nat.card_congr (Equiv.ofBijective
          (fun x ↦ ⟨x.1.1, by rw [← hπ_ker]; exact x.2⟩) ?_)
        constructor
        · intro a b hab
          exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : Subgroup.center G → G) hab))
        · rintro ⟨x, hx⟩
          have hxker : (⟨x, hZ_le_O hx⟩ : O) ∈ (π.domRestrict O).ker := by
            change π x = 1
            exact MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hx)
          exact ⟨⟨⟨x, hZ_le_O hx⟩, hxker⟩, rfl⟩
      rw [heq, hZ_eq2]
    rw [hkerO, hO16] at hmulO
    exact perm_fin_four_no_normal_card_eight (O.map π) (by omega)
  have hC : Subgroup.centralizer (Subgroup.pCore 2 G : Set G) ≤ Subgroup.pCore 2 G := by
    rw [hQ_eq_core]
    intro g hg
    change π g ∈ V4
    refine perm_fin_four_centralizer_kleinFour_le fun v hv ↦ ?_
    obtain ⟨q, rfl⟩ := hπ_surj v
    have hqQ : q ∈ Q := hv
    rw [← map_mul, ← map_mul, (hg q hqQ).symm]
  exact nonempty_mulEquiv_tildeGL2Three_of_card_48 hG_card ⟨hQ_eq_core ▸ eQ8⟩ hC hSyl

/-- **Isoclinism uniqueness of $\widetilde{\mathrm{GL}}_2(3)$**: any finite group $G$ of order
$48$ that is isoclinic to $\mathrm{GL}(2, 3)$ and has a generalized quaternion Sylow $2$-subgroup
is isomorphic to `TildeGL2Three`. -/
theorem nonempty_mulEquiv_tildeGL2Three_of_isIsoclinic
    {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 48)
    (hiso : IsIsoclinic G (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (P : Sylow 2 G) (hP : IsGeneralizedQuaternion P) :
    Nonempty (G ≃* TildeGL2Three) := by
  obtain ⟨φ, _, _⟩ := (isIsoclinic_iff _ _).mp hiso
  obtain ⟨eGL⟩ := gl2_three_quotient_center_mulEquiv_perm_fin_four
  let eZ : (G ⧸ Subgroup.center G) ≃* Equiv.Perm (Fin 4) := φ.trans eGL
  have hS4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hquot_card : Nat.card (G ⧸ Subgroup.center G) = 24 :=
    (Nat.card_congr eZ.toEquiv).trans hS4_card
  have hZ_card : Nat.card (Subgroup.center G) ≤ 2 := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [hquot_card, hcard] at hm
    omega
  exact nonempty_mulEquiv_tildeGL2Three_of_quotient_center_mulEquiv_perm_fin_four
    hZ_card ⟨eZ⟩ (sylow_two_all_isGeneralizedQuaternion P hP)

/-! ### 3. Characterization of $p \mid |K(G)|$ for Finite Solvable Groups (Theorem A) -/

private lemma map_center_le_center_of_equiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (P : Sylow 2 G)
    (e : (G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* H)
    (hSylH : ∀ S : Sylow 2 H,
      Nonempty (S ≃* QuaternionGroup 2) ∨ Nonempty (S ≃* QuaternionGroup 4))
    (hCenterH : ∀ S : Sylow 2 H,
      (Subgroup.center (S : Subgroup H)).map (S : Subgroup H).subtype = Subgroup.center H) :
    IsGeneralizedQuaternion P ∧
      ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype).map
          (QuotientGroup.mk' (Subgroup.piCore ({2}ᶜ : Set ℕ) G)) ≤
        Subgroup.center (G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U := Subgroup.piCore ({2}ᶜ : Set ℕ) G
  let π := QuotientGroup.mk' U
  obtain ⟨Pbar, ⟨ePbar⟩, hPbar_eq⟩ := sylow_two_quotient_piCore_equiv P
  let Ssub : Subgroup H := (Pbar : Subgroup (G ⧸ U)).map e.toMonoidHom
  have hHall : Ssub.IsHallPiSubgroup {2} :=
    (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨Pbar, rfl⟩).map_mulEquiv e
  obtain ⟨S, hS⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hHall
  have ePS : P ≃* S :=
    ePbar.trans ((e.subgroupMap (Pbar : Subgroup (G ⧸ U))).trans (MulEquiv.subgroupCongr hS.symm))
  have hPgq : IsGeneralizedQuaternion P := by
    rcases hSylH S with h2 | h4
    · obtain ⟨e2⟩ := h2
      exact (isGeneralizedQuaternion_congr (ePS.trans e2)).mpr
        (isGeneralizedQuaternion_quaternionGroup_two_pow (k := 1) (by decide))
    · obtain ⟨e4⟩ := h4
      exact (isGeneralizedQuaternion_congr (ePS.trans e4)).mpr
        (isGeneralizedQuaternion_quaternionGroup_two_pow (k := 2) (by decide))
  refine ⟨hPgq, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hz
  have ha_S : e (π (a : G)) ∈ (S : Subgroup H) := by
    rw [hS]
    refine Subgroup.mem_map.mpr ⟨π (a : G), ?_, rfl⟩
    rw [hPbar_eq]
    exact Subgroup.mem_map_of_mem π a.2
  have ha_center_S : (⟨e (π (a : G)), ha_S⟩ : (S : Subgroup H)) ∈
      Subgroup.center (S : Subgroup H) := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hy_Ssub : (y : H) ∈ Ssub := hS ▸ y.2
    obtain ⟨q, hq, hqy⟩ := Subgroup.mem_map.mp hy_Ssub
    rw [hPbar_eq] at hq
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hq
    apply Subtype.ext
    change (y : H) * e (π (a : G)) = e (π (a : G)) * (y : H)
    rw [← hqy]
    change e (π b) * e (π (a : G)) = e (π (a : G)) * e (π b)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have hcomm : b * (a : G) = (a : G) * b :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp ha ⟨b, hb⟩)
    rw [hcomm]
  have ha_center_H : e (π (a : G)) ∈ Subgroup.center H := by
    rw [← hCenterH S]
    exact Subgroup.mem_map.mpr ⟨⟨e (π (a : G)), ha_S⟩, ha_center_S, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro q
  apply e.injective
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp ha_center_H (e q)

private lemma sylow_two_quotient_center_and_gq_of_quotient_piCore {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G)
    (hQ : Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
      Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three)) :
    IsGeneralizedQuaternion P ∧
      ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype).map
          (QuotientGroup.mk' (Subgroup.piCore ({2}ᶜ : Set ℕ) G)) ≤
        Subgroup.center (G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) := by
  rcases hQ with hSL | hT
  · obtain ⟨eSL⟩ := hSL
    exact map_center_le_center_of_equiv P eSL
      (fun S ↦ Or.inl (sylow_two_sl2_three_mulEquiv S)) map_center_sylow_two_sl2_three
  · obtain ⟨eT⟩ := hT
    exact map_center_le_center_of_equiv P eT
      (fun S ↦ Or.inr (sylow_two_tildeGL2Three_mulEquiv S)) map_center_sylow_two_tildeGL2Three

private lemma dvd_card_K_of_unique_in_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G)
    (huniqP : ∀ A B : Subgroup P, Nat.card A = p → Nat.card B = p → A = B)
    (Z : Subgroup G) (hZcard : Nat.card Z = p) (hZcent : Z ≤ Subgroup.center G) :
    p ∣ Nat.card (K G) := by
  have : Fact p.Prime := ⟨hp⟩
  refine (exists_unique_central_subgroup_card_prime_iff_dvd_card_K hp).mp ⟨Z, hZcard, hZcent, ?_⟩
  intro X hXcard
  have hX_p : IsPGroup p X := IsPGroup.of_card (n := 1) (by rw [hXcard, pow_one])
  have hZ_p : IsPGroup p Z := IsPGroup.of_card (n := 1) (by rw [hZcard, pow_one])
  have hZ_norm : Z.Normal := Subgroup.normal_of_le_center hZcent
  obtain ⟨S, hXS⟩ := hX_p.exists_le_sylow
  have hZS : Z ≤ (S : Subgroup G) := hZ_p.le_sylow_of_normal S
  let eSP : S ≃* P := Sylow.equiv S P
  have huniqS : ∀ A B : Subgroup S, Nat.card A = p → Nat.card B = p → A = B := by
    intro A B hA hB
    have hmap := huniqP (A.map eSP.toMonoidHom) (B.map eSP.toMonoidHom)
      (by rwa [Subgroup.card_map_of_injective eSP.injective])
      (by rwa [Subgroup.card_map_of_injective eSP.injective])
    exact Subgroup.map_injective eSP.injective hmap
  have hXsub : Nat.card (X.subgroupOf (S : Subgroup G)) = p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXS).toEquiv, hXcard]
  have hZsub : Nat.card (Z.subgroupOf (S : Subgroup G)) = p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZS).toEquiv, hZcard]
  have hsub_eq := huniqS _ _ hXsub hZsub
  have hmap := congrArg (Subgroup.map (S : Subgroup G).subtype) hsub_eq
  rwa [Subgroup.map_subgroupOf_eq_of_le hXS, Subgroup.map_subgroupOf_eq_of_le hZS] at hmap

private lemma uniq_card_two_of_isGeneralizedQuaternion {P' : Type*} [Group P']
    (hP' : IsGeneralizedQuaternion P')
    (A B : Subgroup P') (hA : Nat.card A = 2) (hB : Nat.card B = 2) : A = B :=
  (hP'.subgroup_card_two_iff_eq_center.mp hA).trans
    (hP'.subgroup_card_two_iff_eq_center.mp hB).symm

private lemma center_of_normal_card_two {G : Type*} [Group G] [Finite G] (Z : Subgroup G)
    (hZN : Z.Normal) (hZcard : Nat.card Z = 2) : Z ≤ Subgroup.center G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases hz1 : z = 1
  · rw [hz1, mul_one, one_mul]
  · have hc : g * z * g⁻¹ ∈ Z := hZN.conj_mem z hz g
    have hne1 : g * z * g⁻¹ ≠ 1 := by
      intro h1
      exact hz1 (by simpa [mul_assoc] using congrArg (fun t ↦ g⁻¹ * t * g) h1)
    have hsq : z ^ 2 = 1 := by
      have hz_ord : orderOf (⟨z, hz⟩ : Z) ∣ 2 := hZcard ▸ orderOf_dvd_natCard _
      have hcoe : orderOf z ∣ 2 := by simpa [Subgroup.orderOf_coe] using hz_ord
      exact orderOf_dvd_iff_pow_eq_one.mp hcoe
    have hcard_eq : Nat.card (Subgroup.zpowers z) = 2 := by
      rw [Nat.card_zpowers, orderOf_eq_prime hsq hz1]
    have hZ_eq : Subgroup.zpowers z = Z :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz) (by rw [hcard_eq, hZcard])
    have hconj_in : g * z * g⁻¹ ∈ Subgroup.zpowers z := hZ_eq ▸ hc
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_in
    have hzsq : z ^ (2 : ℤ) = 1 := by simpa using hsq
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, zpow_mul, hzsq, one_zpow] at hk
      exact absurd hk.symm hne1
    · rw [zpow_add, zpow_one, zpow_mul, hzsq, one_zpow, one_mul] at hk
      exact mul_inv_eq_iff_eq_mul.mp hk.symm

private lemma isGeneralizedQuaternion_of_two_dvd_and_case_two {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G)
    (h2 : (IsGeneralizedQuaternion P ∧
        ∃ Q : Subgroup G, IsNormalTwoComplement Q ∧
          (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
            Subgroup.centralizer (Q : Set G)) ∨
      ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
          Subgroup.centralizer (Subgroup.piCore ({2}ᶜ : Set ℕ) G : Set G) ∧
        (Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
            Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
         Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three)))) :
    IsGeneralizedQuaternion P ∧ 2 ∣ Nat.card (K G) := by
  let Z := (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype
  rcases h2 with ⟨hPgq, Q, hQ, hZP⟩ | ⟨hZP, hQ⟩
  · refine ⟨hPgq, ?_⟩
    have hZcard : Nat.card Z = 2 := by
      rw [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective,
        hPgq.natCard_center_eq_two]
    have hZcent : Z ≤ Subgroup.center G := by
      intro z hz
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨⟨k, hkP⟩, hkZ, rfl⟩ := Subgroup.mem_map.mp hz
      obtain ⟨_, _, hcomp⟩ := isNormalTwoComplement_iff.mp hQ
      obtain ⟨⟨⟨q, hq⟩, ⟨x, hx⟩⟩, hqx⟩ := (hcomp P).2 g
      change (q : G) * (x : G) = g at hqx
      rw [← hqx]
      have hcomm_q : k * q = q * k :=
        (hZP (Subgroup.mem_map.mpr ⟨⟨k, hkP⟩, hkZ, rfl⟩) q hq).symm
      have hcomm_x : k * x = x * k := by
        have hc := Subgroup.mem_center_iff.mp hkZ ⟨x, hx⟩
        exact congrArg Subtype.val hc.symm
      calc q * x * k = q * (k * x) := by rw [mul_assoc, hcomm_x]
        _ = (q * k) * x := by rw [← mul_assoc]
        _ = (k * q) * x := by rw [hcomm_q]
        _ = k * (q * x) := by rw [mul_assoc]
    exact dvd_card_K_of_unique_in_sylow Nat.prime_two P
      (uniq_card_two_of_isGeneralizedQuaternion hPgq) Z hZcard hZcent
  · obtain ⟨hPgq, hZ_map_cent⟩ := sylow_two_quotient_center_and_gq_of_quotient_piCore P hQ
    refine ⟨hPgq, ?_⟩
    have hZcard : Nat.card Z = 2 := by
      rw [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective,
        hPgq.natCard_center_eq_two]
    let U := Subgroup.piCore ({2}ᶜ : Set ℕ) G
    let π := QuotientGroup.mk' U
    have hmap_norm : (Z.map π).Normal := Subgroup.normal_of_le_center hZ_map_cent
    let ZU := (Z.map π).comap π
    have hZU_norm : ZU.Normal := hmap_norm.comap π
    have hZ_norm : Z.Normal := by
      refine ⟨fun z hz g ↦ ?_⟩
      have hmem_ZU : g * z * g⁻¹ ∈ ZU := by
        apply hZU_norm.conj_mem
        change π z ∈ Z.map π
        exact Subgroup.mem_map_of_mem π hz
      have hgz_sq : (g * z * g⁻¹) ^ 2 = 1 := by
        have hz_sq : z ^ 2 = 1 := by
          have hz_ord : orderOf (⟨z, hz⟩ : Z) ∣ 2 := hZcard ▸ orderOf_dvd_natCard _
          have hcoe : orderOf z ∣ 2 := by simpa [Subgroup.orderOf_coe] using hz_ord
          exact orderOf_dvd_iff_pow_eq_one.mp hcoe
        rw [conj_pow, hz_sq, mul_one, mul_inv_cancel]
      have hπ_mem : π (g * z * g⁻¹) ∈ Z.map π := hmem_ZU
      obtain ⟨z', hz', hz'_eq⟩ := Subgroup.mem_map.mp hπ_mem
      have hquot : π (g * z * g⁻¹ * z'⁻¹) = 1 := by
        rw [map_mul, map_inv, hz'_eq, mul_inv_cancel]
      have hu_mem : g * z * g⁻¹ * z'⁻¹ ∈ U := (QuotientGroup.eq_one_iff _).mp hquot
      let u := g * z * g⁻¹ * z'⁻¹
      have hcomm_zu : Commute z' u :=
        (hZP hz' u hu_mem).symm
      have hprod : g * z * g⁻¹ = z' * u := by
        rw [hcomm_zu.eq]
        dsimp only [u]
        group
      have hz'_sq : z' ^ 2 = 1 := by
        have hz'_ord : orderOf (⟨z', hz'⟩ : Z) ∣ 2 := hZcard ▸ orderOf_dvd_natCard _
        have hcoe : orderOf z' ∣ 2 := by simpa [Subgroup.orderOf_coe] using hz'_ord
        exact orderOf_dvd_iff_pow_eq_one.mp hcoe
      have hu_sq : u ^ 2 = 1 := by
        have h1 : (z' * u) ^ 2 = 1 := hprod ▸ hgz_sq
        rw [hcomm_zu.mul_pow, hz'_sq, one_mul] at h1
        exact h1
      have hu_ord : orderOf u = 1 := by
        have hdvd2 : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu_sq
        have hU_pi : IsPiGroup ({2}ᶜ : Set ℕ) U := Subgroup.isPiGroup_piCore _ _
        have hndvd : ¬ 2 ∣ orderOf (⟨u, hu_mem⟩ : U) := fun h2 ↦
          hU_pi.mem_of_prime_dvd_orderOf (g := ⟨u, hu_mem⟩) Nat.prime_two h2 rfl
        rw [← Subgroup.orderOf_coe ⟨u, hu_mem⟩] at hndvd
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
        · exact h1
        · exact absurd (h2 ▸ dvd_rfl) hndvd
      have hu1 : u = 1 := orderOf_eq_one_iff.mp hu_ord
      rw [hprod, hu1, mul_one]
      exact hz'
    exact dvd_card_K_of_unique_in_sylow Nat.prime_two P
      (uniq_card_two_of_isGeneralizedQuaternion hPgq) Z hZcard
      (center_of_normal_card_two Z hZ_norm hZcard)

/-- **Theorem A (Solvable universal-vertex prime characterization)**: for any finite solvable group
$G$, prime $p$, and Sylow $p$-subgroup $P$ of $G$, $p \mid |K(G)|$ if and only if either:
1. $P$ is cyclic and $Z(G) \cap P \ne \{1\}$, or
2. $p = 2$ and either:
   (a) $P$ is generalized quaternion, $G$ has a normal $2$-complement $Q$, and
       $Z(P) \le C_G(Q)$, or
   (b) $Z(P) \le C_G(O_{2'}(G))$ and $G / O_{2'}(G)$ is isomorphic to either $\mathrm{SL}(2, 3)$
       or $\widetilde{\mathrm{GL}}_2(3)$. -/
theorem dvd_card_K_iff_of_isSolvable {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    p ∣ Nat.card (K G) ↔
      (IsCyclic P ∧ Subgroup.center G ⊓ (P : Subgroup G) ≠ ⊥) ∨
      (p = 2 ∧
        ((IsGeneralizedQuaternion P ∧
          ∃ Q : Subgroup G, IsNormalTwoComplement Q ∧
            (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
              Subgroup.centralizer (Q : Set G)) ∨
        ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
            Subgroup.centralizer (Subgroup.piCore ({2}ᶜ : Set ℕ) G : Set G) ∧
          (Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
              Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
           Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three))))) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hdvd
    obtain ⟨Z, hZcard, hZcent, hZuniq⟩ :=
      (exists_unique_central_subgroup_card_prime_iff_dvd_card_K hp).mpr hdvd
    have hZ_p : IsPGroup p Z := IsPGroup.of_card (n := 1) (by rw [hZcard, pow_one])
    have hZ_norm : Z.Normal := Subgroup.normal_of_le_center hZcent
    have hZ_le_P : Z ≤ (P : Subgroup G) := hZ_p.le_sylow_of_normal P
    have hZ_ne_bot : Z ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hZcard
      exact hp.ne_one hZcard.symm
    have hZP_ne_bot : Subgroup.center G ⊓ (P : Subgroup G) ≠ ⊥ := fun hbot ↦
      hZ_ne_bot (le_bot_iff.mp (hbot ▸ le_inf hZcent hZ_le_P))
    have huniq_P : ∀ H₁ H₂ : Subgroup P, Nat.card H₁ = p → Nat.card H₂ = p → H₁ = H₂ := by
      intro H₁ H₂ hH₁ hH₂
      have h1 : (H₁.map (P : Subgroup G).subtype) = Z :=
        hZuniq _ (by rwa [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective])
      have h2 : (H₂.map (P : Subgroup G).subtype) = Z :=
        hZuniq _ (by rwa [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective])
      exact Subgroup.map_injective (P : Subgroup G).subtype_injective (h1.trans h2.symm)
    rcases hp.eq_two_or_odd with rfl | hodd
    · rcases isCyclic_or_isGeneralizedQuaternion_of_subsingleton_subgroup_card_two
        P.isPGroup huniq_P with hcyc | hgq
      · exact Or.inl ⟨hcyc, hZP_ne_bot⟩
      · right
        refine ⟨rfl, ?_⟩
        let ZP := (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype
        have hZP_card : Nat.card ZP = 2 := by
          rw [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective,
            hgq.natCard_center_eq_two]
        have hZP_eq_Z : ZP = Z := hZuniq ZP hZP_card
        have hZP_cent : ∀ H : Subgroup G, ZP ≤ Subgroup.centralizer (H : Set G) := by
          intro H z hz x _
          exact Subgroup.mem_center_iff.mp (hZcent (hZP_eq_Z ▸ hz)) x
        rcases exists_isNormalTwoComplement_or_quotient_piCore_mulEquiv_sl2_or_tildeGL2Three P hgq
          with ⟨Q, hQ⟩ | hSL | hTilde
        · exact Or.inl ⟨hgq, Q, hQ, hZP_cent Q⟩
        · exact Or.inr ⟨hZP_cent _, Or.inl hSL⟩
        · exact Or.inr ⟨hZP_cent _, Or.inr hTilde⟩
    · have hcyc : IsCyclic P :=
        isCyclic_of_odd_of_subsingleton_subgroup_card_prime hp (Nat.odd_iff.mpr hodd) P.isPGroup
          huniq_P
      exact Or.inl ⟨hcyc, hZP_ne_bot⟩
  · rintro (⟨hcyc, hZP⟩ | ⟨rfl, h2⟩)
    · have hinf_p : IsPGroup p ↥(Subgroup.center G ⊓ (P : Subgroup G)) :=
        P.isPGroup.to_le inf_le_right
      have hcard_ne_one : Nat.card ↥(Subgroup.center G ⊓ (P : Subgroup G)) ≠ 1 := fun h1 ↦
        hZP (Subgroup.card_eq_one.mp h1)
      have hp_dvd : p ∣ Nat.card ↥(Subgroup.center G ⊓ (P : Subgroup G)) := by
        rcases hinf_p.exists_card_eq with ⟨k, hk⟩
        have hk0 : k ≠ 0 := fun h0 ↦ hcard_ne_one (by rw [hk, h0, pow_zero])
        rw [hk]
        exact dvd_pow_self p hk0
      obtain ⟨z, hz⟩ :=
        exists_prime_orderOf_dvd_card' (G := ↥(Subgroup.center G ⊓ (P : Subgroup G))) p hp_dvd
      let Z := Subgroup.zpowers (z : G)
      have hZcard : Nat.card Z = p := by
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
      have hZcent : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr z.2.1
      have huniqP : ∀ A B : Subgroup P, Nat.card A = p → Nat.card B = p → A = B := fun A B hA hB ↦
        IsCyclic.subgroup_eq_iff_card_eq.mpr (hA.trans hB.symm)
      exact dvd_card_K_of_unique_in_sylow hp P huniqP Z hZcard hZcent
    · exact (isGeneralizedQuaternion_of_two_dvd_and_case_two P h2).2

/-- In case (2) of Theorem A, the $2$-adic valuation of $|K(G)|$ is exactly $1$
(i.e. $|K(G)|_2 = 2$). -/
theorem factorization_card_K_two_eq_one_of_case_two {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G)
    (h2 : (IsGeneralizedQuaternion P ∧
        ∃ Q : Subgroup G, IsNormalTwoComplement Q ∧
          (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
            Subgroup.centralizer (Q : Set G)) ∨
      ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
          Subgroup.centralizer (Subgroup.piCore ({2}ᶜ : Set ℕ) G : Set G) ∧
        (Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
            Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
         Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three)))) :
    (Nat.card (K G)).factorization 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hPgq, h2_dvd⟩ := isGeneralizedQuaternion_of_two_dvd_and_case_two P h2
  have hnot4 : ¬ 4 ∣ Nat.card (K G) := by
    intro h4
    have hdvd4 : 2 ^ 2 ∣ Nat.card (K G) := by simpa using h4
    obtain ⟨U, hU_card, hUK⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two (K G) hdvd4
    have hU_p : IsPGroup 2 U := IsPGroup.of_card (n := 2) hU_card
    have hU_norm : U.Normal := Subgroup.normal_of_le_center (hUK.trans (K_le_center G))
    have hU_le_P : U ≤ (P : Subgroup G) := hU_p.le_sylow_of_normal P
    have hU_le_ZP : U.subgroupOf (P : Subgroup G) ≤ Subgroup.center P := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      apply Subtype.ext
      change (y : G) * (x : G) = (x : G) * (y : G)
      exact Subgroup.mem_center_iff.mp ((hUK.trans (K_le_center G)) hx) (y : G)
    have hcard_sub : Nat.card (U.subgroupOf (P : Subgroup G)) = 4 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hU_le_P).toEquiv, hU_card]; decide
    have hdvd_ZP : 4 ∣ Nat.card (Subgroup.center P) :=
      hcard_sub ▸ Subgroup.card_dvd_of_le hU_le_ZP
    rw [hPgq.natCard_center_eq_two] at hdvd_ZP
    exact absurd hdvd_ZP (by decide)
  have hne0 : Nat.card (K G) ≠ 0 := Nat.card_pos.ne'
  have h1_le : 1 ≤ (Nat.card (K G)).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne0 h2_dvd
  have hlt2 : (Nat.card (K G)).factorization 2 < 2 := by
    by_contra h2_le
    have hpow : 2 ^ 2 ∣ Nat.card (K G) :=
      (pow_dvd_pow 2 (by omega : 2 ≤ (Nat.card (K G)).factorization 2)).trans
        (Nat.ordProj_dvd (Nat.card (K G)) 2)
    exact hnot4 (by simpa using hpow)
  omega

/-- Equivalent $2$-part statement $|K(G)|_2 = 2$ in case (2) of Theorem A. -/
theorem ordProj_card_K_two_eq_two_of_case_two {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G)
    (h2 : (IsGeneralizedQuaternion P ∧
        ∃ Q : Subgroup G, IsNormalTwoComplement Q ∧
          (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
            Subgroup.centralizer (Q : Set G)) ∨
      ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
          Subgroup.centralizer (Subgroup.piCore ({2}ᶜ : Set ℕ) G : Set G) ∧
        (Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
            Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
         Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three)))) :
    2 ^ ((Nat.card (K G)).factorization 2) = 2 := by
  rw [factorization_card_K_two_eq_one_of_case_two P h2, pow_one]

/-- In case (2b) of Theorem A, if additionally $3 \mid |K(G)|$, then
$G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$ (eliminating $\widetilde{\mathrm{GL}}_2(3)$). -/
theorem quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K {G : Type*} [Group G] [Finite G]
    (h3 : 3 ∣ Nat.card (K G))
    (hQ : Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
      Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three)) :
    Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  rcases hQ with hSL | hT
  · exact hSL
  · exfalso
    obtain ⟨eT⟩ := hT
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨Z, hZcard, _, hZuniq⟩ :=
      (exists_unique_central_subgroup_card_prime_iff_dvd_card_K Nat.prime_three).mpr h3
    obtain ⟨P3⟩ : Nonempty (Sylow 3 G) := inferInstance
    have huniq3 : ∀ A B : Subgroup P3, Nat.card A = 3 → Nat.card B = 3 → A = B := by
      intro A B hA hB
      have h1 : (A.map (P3 : Subgroup G).subtype) = Z :=
        hZuniq _ (by rwa [Subgroup.card_map_of_injective (P3 : Subgroup G).subtype_injective])
      have h2 : (B.map (P3 : Subgroup G).subtype) = Z :=
        hZuniq _ (by rwa [Subgroup.card_map_of_injective (P3 : Subgroup G).subtype_injective])
      exact Subgroup.map_injective (P3 : Subgroup G).subtype_injective (h1.trans h2.symm)
    have hcyc3 : IsCyclic P3 :=
      isCyclic_of_odd_of_subsingleton_subgroup_card_prime Nat.prime_three (by decide) P3.isPGroup
        huniq3
    have h3nilp : Group.IsPNilpotent 3 G :=
      isPNilpotent_of_prime_dvd_card_K_of_isCyclic_sylow Nat.prime_three h3 P3 hcyc3
    have h3nilp_quot :
        Group.IsPNilpotent 3 (G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) :=
      h3nilp.quotient _
    have hHallQ := (Group.isPNilpotent_iff_isHallPiSubgroup_piCore Nat.prime_three).mp h3nilp_quot
    let M : Subgroup TildeGL2Three :=
      (Subgroup.piCore ({3}ᶜ : Set ℕ) (G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G)).map eT.toMonoidHom
    have hM_norm : M.Normal :=
      Subgroup.Normal.map inferInstance eT.toMonoidHom eT.surjective
    have hM_hall : M.IsHallPiSubgroup {3}ᶜ := hHallQ.map_mulEquiv eT
    have hM_le_O : M ≤ Subgroup.piCore ({3}ᶜ : Set ℕ) TildeGL2Three :=
      Subgroup.le_piCore_of_isPiGroup hM_hall.isPiGroup
    have hO_hall : (Subgroup.piCore ({3}ᶜ : Set ℕ) TildeGL2Three).IsHallPiSubgroup {3}ᶜ :=
      ⟨Subgroup.isPiGroup_piCore _ _,
        (Subgroup.piCore ({3}ᶜ : Set ℕ) TildeGL2Three).index_ne_zero_of_finite,
        fun q hq hq3 hdvd ↦
          hM_hall.not_dvd_index hq hq3 (hdvd.trans (Subgroup.index_dvd_of_le hM_le_O))⟩
    exact not_isPNilpotent_three_tildeGL2Three
      ((Group.isPNilpotent_iff_isHallPiSubgroup_piCore Nat.prime_three).mpr hO_hall)

/-- A finite solvable group $G$ has $|K(G)| > 1$ (equivalently, its enhanced power graph has a
universal vertex) if and only if some prime $p$ satisfies one of the branches of Theorem A. -/
theorem one_lt_card_K_iff_exists_branch_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] :
    1 < Nat.card (K G) ↔
      ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G),
        (IsCyclic P ∧ Subgroup.center G ⊓ (P : Subgroup G) ≠ ⊥) ∨
        (p = 2 ∧
          ((IsGeneralizedQuaternion P ∧
            ∃ Q : Subgroup G, IsNormalTwoComplement Q ∧
              (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
                Subgroup.centralizer (Q : Set G)) ∨
          ((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype ≤
              Subgroup.centralizer (Subgroup.piCore ({2}ᶜ : Set ℕ) G : Set G) ∧
            (Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃*
                Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
             Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* TildeGL2Three))))) := by
  constructor
  · intro h1
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1.ne'
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    exact ⟨p, hp, P, (dvd_card_K_iff_of_isSolvable hp P).mp hdvd⟩
  · rintro ⟨p, hp, P, hbr⟩
    have hdvd := (dvd_card_K_iff_of_isSolvable hp P).mpr hbr
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdvd)

end Papers.arxiv_2402_06157

end

