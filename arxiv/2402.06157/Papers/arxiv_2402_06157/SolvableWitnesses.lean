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

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2402_06157.EnhancedPowerGraph
public import Papers.arxiv_2402_06157.GeneralizedQuaternion
public import Papers.arxiv_2402_06157.SolvableCharacterization
public import Papers.arxiv_2402_06157.TildeGL2ThreeCore

import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Intended-Domain Witnesses and Non-Solvable Boundary for Theorem A

This module formalizes under standard Lean axioms concrete non-degenerate witnesses realizing
every branch of Theorem A (`dvd_card_K_iff_of_isSolvable`), together with the non-solvable
boundary witness $\mathrm{SL}(2, 5)$ and a counterexample clarifying the $G / O_3(G)$ proof slip
in `main.tex` (line 175).

## Main declarations

- `witness_branch_one_even`, `witness_branch_one_odd`: cyclic branch (1) witnesses on $C_4$ and
  $C_3$.
- `witness_branch_two_a_q16`, `witness_branch_two_a_and_odd_nonabelian`: branch (2a) witnesses on
  $Q_{16}$ and $C_3 \times Q_8$.
- `witness_branch_two_b_sl2_three`, `witness_branch_two_b_tildeGL2Three`,
  `q8SemidirectZ9Phi`, `Q8SemidirectZ9`, `natCard_q8SemidirectZ9`, `isSolvable_q8SemidirectZ9`,
  `witness_branch_two_b_q8SemidirectZ9`: branch (2b) witnesses on $\mathrm{SL}(2, 3)$,
  $\widetilde{\mathrm{GL}}_2(3)$, and $Q_8 \rtimes C_9$ (order $72$, with nontrivial $O_{2'}$ and
  $3 \mid |K(G)|$).
- `witness_non_solvable_sl2_five`: non-solvable boundary $\mathrm{SL}(2, 5)$ ($|\mathrm{SL}(2, 5)|
  = 120$, generalized quaternion Sylow $2$-subgroups, $2 \mid |K(\mathrm{SL}(2, 5))|$).
- `counterexample_pCore_three_quotient`: witness on $C_5 \times (Q_8 \rtimes C_9)$ showing that
  when $3 \mid |K(G)|$ in branch (2b), $G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$ holds whereas
  $G / O_3(G) \simeq_* \mathrm{SL}(2, 3)$ fails.

## Source correspondence

- `main.tex` (arXiv:2402.06157):
  - Section 1, Theorem A (`\label{K(G) main}`, lines 58–69): branch witnesses.
  - Section 2, line 116: `witness_non_solvable_sl2_five`.
  - Section 2, line 175: `counterexample_pCore_three_quotient`.

## Formalization Notes

See `README.md#formalization-notes` for `counterexample_pCore_three_quotient` documenting the
proof-text slip `$G / O_3(G) \cong \mathrm{SL}_2(3)$` vs. `$G / O_{2'}(G) \cong \mathrm{SL}_2(3)$`.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_06157

private lemma natCard_mult_zmod (n : ℕ) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma factorization_prime_pow_mul {p a r b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    (hnd : ¬ p ∣ b) (hm : a = p ^ r * b) : a.factorization p = r := by
  rw [hm, Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hb, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow hp, Nat.factorization_eq_zero_of_not_dvd hnd]
  simp

/-- Branch (1) even-prime witness: $C_4$ (`Multiplicative (ZMod 4)`) has $2 \mid |K(C_4)|$. -/
theorem witness_branch_one_even :
    2 ∣ Nat.card (K (Multiplicative (ZMod 4))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (Multiplicative (ZMod 4))) := inferInstance
  have hP_top : (P : Subgroup (Multiplicative (ZMod 4))) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [P.card_eq_multiplicity, natCard_mult_zmod,
      factorization_prime_pow_mul Nat.prime_two (by decide) (by decide) (show 4 = 2 ^ 2 * 1
        from rfl)]; decide)
  have hZ_top : Subgroup.center (Multiplicative (ZMod 4)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Subgroup.mem_center_iff.mpr fun y ↦ mul_comm y x
  have hZP : Subgroup.center (Multiplicative (ZMod 4)) ⊓ (P : Subgroup _) ≠ ⊥ := fun hbot ↦ by
    have h1 : (⊤ : Subgroup (Multiplicative (ZMod 4))) = ⊥ := by
      rwa [hZ_top, hP_top, inf_idem] at hbot
    have h4 : Nat.card (Multiplicative (ZMod 4)) = 1 := by
      rw [← Subgroup.card_top, h1, Subgroup.card_bot]
    rw [natCard_mult_zmod] at h4; omega
  exact (dvd_card_K_iff_of_isSolvable Nat.prime_two P).mpr (Or.inl ⟨inferInstance, hZP⟩)

/-- Branch (1) odd-prime witness: $C_3$ (`Multiplicative (ZMod 3)`) has $3 \mid |K(C_3)|$. -/
theorem witness_branch_one_odd :
    3 ∣ Nat.card (K (Multiplicative (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 (Multiplicative (ZMod 3))) := inferInstance
  have hP_top : (P : Subgroup (Multiplicative (ZMod 3))) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [P.card_eq_multiplicity, natCard_mult_zmod,
      factorization_prime_pow_mul Nat.prime_three (by decide) (by decide) (show 3 = 3 ^ 1 * 1
        from rfl)]; decide)
  have hZ_top : Subgroup.center (Multiplicative (ZMod 3)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Subgroup.mem_center_iff.mpr fun y ↦ mul_comm y x
  have hZP : Subgroup.center (Multiplicative (ZMod 3)) ⊓ (P : Subgroup _) ≠ ⊥ := fun hbot ↦ by
    have h1 : (⊤ : Subgroup (Multiplicative (ZMod 3))) = ⊥ := by
      rwa [hZ_top, hP_top, inf_idem] at hbot
    have h3 : Nat.card (Multiplicative (ZMod 3)) = 1 := by
      rw [← Subgroup.card_top, h1, Subgroup.card_bot]
    rw [natCard_mult_zmod] at h3; omega
  exact (dvd_card_K_iff_of_isSolvable Nat.prime_three P).mpr (Or.inl ⟨inferInstance, hZP⟩)

/-- Branch (2a) $2$-group witness: $Q_{16}$ (`QuaternionGroup 4`) satisfies case (2a) with
$2 \mid |K(Q_{16})|$ and $|K(Q_{16})|_2 = 2$. -/
theorem witness_branch_two_a_q16 :
    2 ∣ Nat.card (K (QuaternionGroup 4)) ∧
      2 ^ ((Nat.card (K (QuaternionGroup 4))).factorization 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (QuaternionGroup 4)) := inferInstance
  have hcard16 : Nat.card (QuaternionGroup 4) = 16 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hP_top : (P : Subgroup (QuaternionGroup 4)) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [P.card_eq_multiplicity, hcard16,
      factorization_prime_pow_mul Nat.prime_two (by decide) (by decide) (show 16 = 2 ^ 4 * 1
        from rfl)]; decide)
  have hPgq : IsGeneralizedQuaternion P :=
    (isGeneralizedQuaternion_congr ((MulEquiv.subgroupCongr hP_top).trans Subgroup.topEquiv)).mpr
      (isGeneralizedQuaternion_quaternionGroup_two_pow (k := 2) (by decide))
  have hbot : IsNormalTwoComplement (⊥ : Subgroup (QuaternionGroup 4)) := by
    rw [isNormalTwoComplement_iff]
    refine ⟨inferInstance, IsPiGroup.of_bot ({2}ᶜ : Set ℕ) (QuaternionGroup 4), fun S ↦ ?_⟩
    have hS_top : (S : Subgroup (QuaternionGroup 4)) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      rw [S.card_eq_multiplicity, hcard16,
        factorization_prime_pow_mul Nat.prime_two (by decide) (by decide) (show 16 = 2 ^ 4 * 1
          from rfl)]; decide)
    rw [hS_top]; exact Subgroup.isComplement'_bot_top
  have hZP : (Subgroup.center (P : Subgroup (QuaternionGroup 4))).map
      (P : Subgroup (QuaternionGroup 4)).subtype ≤
      Subgroup.centralizer ((⊥ : Subgroup (QuaternionGroup 4)) : Set (QuaternionGroup 4)) := by
    intro _ _ y hy; rw [SetLike.mem_coe, Subgroup.mem_bot] at hy; rw [hy, mul_one, one_mul]
  have hbr : IsGeneralizedQuaternion P ∧
      ∃ Q : Subgroup (QuaternionGroup 4), IsNormalTwoComplement Q ∧
        (Subgroup.center (P : Subgroup (QuaternionGroup 4))).map
          (P : Subgroup (QuaternionGroup 4)).subtype ≤
          Subgroup.centralizer (Q : Set (QuaternionGroup 4)) := ⟨hPgq, ⊥, hbot, hZP⟩
  exact ⟨(dvd_card_K_iff_of_isSolvable Nat.prime_two P).mpr (Or.inr ⟨rfl, Or.inl hbr⟩),
    ordProj_card_K_two_eq_two_of_case_two P (Or.inl hbr)⟩

/-- Non-abelian witness combining branch (1) at $p = 3$ and branch (2a) at $p = 2$ with a
nontrivial normal $2$-complement of order $3$: $G = C_3 \times Q_8$ has order $24$, is solvable,
and satisfies both $2 \mid |K(G)|$ and $3 \mid |K(G)|$. -/
theorem witness_branch_two_a_and_odd_nonabelian :
    let G := Multiplicative (ZMod 3) × QuaternionGroup 2
    Group.IsSolvable G ∧ 2 ∣ Nat.card (K G) ∧ 3 ∣ Nat.card (K G) ∧
      2 ^ ((Nat.card (K G)).factorization 2) = 2 := by
  intro G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQ8_solv : Group.IsSolvable (QuaternionGroup 2) :=
    have : Group.IsNilpotent (QuaternionGroup 2) :=
      (IsPGroup.of_card (p := 2) (n := 3)
        (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide)).isNilpotent
    inferInstance
  have hG_solv : Group.IsSolvable G := inferInstance
  have hG_card : Nat.card G = 24 := by
    rw [Nat.card_prod, natCard_mult_zmod, Nat.card_eq_fintype_card, QuaternionGroup.card]
  let Q : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod 3))).prod ⊥
  have hQ_norm : Q.Normal := inferInstance
  have hQ_card : Nat.card Q = 3 := by
    rw [Nat.card_congr (Equiv.ofBijective (fun x : Multiplicative (ZMod 3) ↦
        (⟨(x, 1), trivial, rfl⟩ : Q)) ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).1,
        fun ⟨⟨a, b⟩, _, hb⟩ ↦ ⟨a, Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp hb).symm)⟩⟩).symm,
      natCard_mult_zmod]
  obtain ⟨P2⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hQ_comp : IsNormalTwoComplement Q := by
    rw [isNormalTwoComplement_iff_of_sylow P2]
    refine ⟨hQ_norm, Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_⟩
    · rw [hQ_card, P2.card_eq_multiplicity, hG_card,
        factorization_prime_pow_mul Nat.prime_two (by decide) (by decide) (show 24 = 2 ^ 3 * 3
          from rfl)]; decide
    · have hQ_pi : IsPiGroup ({2}ᶜ : Set ℕ) Q := by
        rw [isPiGroup_iff_prime_dvd_card]
        intro q hq hdvd; rw [hQ_card] at hdvd
        rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hdvd]; decide
      exact IsPiGroup.disjoint_of_disjoint disjoint_compl_left hQ_pi
        (isPiGroup_singleton_iff_isPGroup.mpr P2.isPGroup)
  let S2 : Subgroup G := (⊥ : Subgroup (Multiplicative (ZMod 3))).prod ⊤
  have hS2_card : Nat.card S2 = 8 := by
    rw [Nat.card_congr (Equiv.ofBijective (fun x : QuaternionGroup 2 ↦
        (⟨(1, x), rfl, trivial⟩ : S2)) ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).2,
        fun ⟨⟨a, b⟩, ha, _⟩ ↦ ⟨b, Subtype.ext (Prod.ext (Subgroup.mem_bot.mp ha).symm rfl)⟩⟩).symm,
      Nat.card_eq_fintype_card, QuaternionGroup.card]
  let S2_syl : Sylow 2 G := Sylow.ofCard S2 (by
    rw [hS2_card, hG_card,
      factorization_prime_pow_mul Nat.prime_two (by decide) (by decide) (show 24 = 2 ^ 3 * 3
        from rfl)]; decide)
  have eS2_q8 : S2_syl ≃* QuaternionGroup 2 :=
    { toFun := fun x ↦ x.1.2, invFun := fun y ↦ ⟨(1, y), rfl, trivial⟩,
      left_inv := fun ⟨⟨a, b⟩, ha, _⟩ ↦ Subtype.ext (Prod.ext (Subgroup.mem_bot.mp ha).symm rfl),
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hP2_gq : IsGeneralizedQuaternion P2 :=
    (isGeneralizedQuaternion_congr ((Sylow.equiv P2 S2_syl).trans eS2_q8)).mpr
      (isGeneralizedQuaternion_quaternionGroup_two_pow (k := 1) (by decide))
  have hS2_norm : S2.Normal := inferInstance
  have hS2_p : IsPGroup 2 S2 := S2_syl.isPGroup
  have hS2_eq : S2 = (P2 : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge (hS2_p.le_sylow_of_normal P2)
      (by rw [hS2_card, P2.card_eq_multiplicity, hG_card,
        factorization_prime_pow_mul Nat.prime_two (by decide) (by decide) (show 24 = 2 ^ 3 * 3
          from rfl)]; decide)
  have hZP2_Q : (Subgroup.center (P2 : Subgroup G)).map (P2 : Subgroup G).subtype ≤
      Subgroup.centralizer (Q : Set G) := by
    intro z hz y hy
    obtain ⟨⟨⟨a, b⟩, hab⟩, _, rfl⟩ := Subgroup.mem_map.mp hz
    have ha1 : a = 1 := Subgroup.mem_bot.mp (hS2_eq ▸ hab).1
    have hb1 : y.2 = 1 := Subgroup.mem_bot.mp hy.2
    exact Prod.ext (by change y.1 * a = a * y.1; rw [ha1, mul_one, one_mul])
      (by change y.2 * b = b * y.2; rw [hb1, one_mul, mul_one])
  have hbr2 : IsGeneralizedQuaternion P2 ∧
      ∃ Q' : Subgroup G, IsNormalTwoComplement Q' ∧
        (Subgroup.center (P2 : Subgroup G)).map (P2 : Subgroup G).subtype ≤
          Subgroup.centralizer (Q' : Set G) := ⟨hP2_gq, Q, hQ_comp, hZP2_Q⟩
  obtain ⟨P3⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hP3_eq : (P3 : Subgroup G) = Q := by
    have hQ_3 : IsPGroup 3 Q := IsPGroup.of_card (n := 1) (by rw [hQ_card, pow_one])
    have hcardP3 : Nat.card P3 = 3 := by
      rw [P3.card_eq_multiplicity, hG_card,
        factorization_prime_pow_mul Nat.prime_three (by decide) (by decide) (show 24 = 3 ^ 1 * 8
          from rfl), pow_one]
    exact (Subgroup.eq_of_le_of_card_ge (hQ_3.le_sylow_of_normal P3)
      (by rw [hQ_card, hcardP3])).symm
  have hP3_cyc : IsCyclic P3 := isCyclic_of_prime_card (by rw [hP3_eq, hQ_card])
  have hQ_cent : Q ≤ Subgroup.center G := by
    rintro ⟨a, b⟩ ⟨_, hb⟩
    have hb1 : b = 1 := Subgroup.mem_bot.mp hb
    rw [hb1, Subgroup.mem_center_iff]
    rintro ⟨c, d⟩
    exact Prod.ext (mul_comm c a) (by change d * 1 = 1 * d; rw [mul_one, one_mul])
  have hZP3 : Subgroup.center G ⊓ (P3 : Subgroup G) ≠ ⊥ := by
    rw [hP3_eq, inf_of_le_right hQ_cent]
    intro hbot; rw [hbot, Subgroup.card_bot] at hQ_card; omega
  exact ⟨hG_solv,
    (dvd_card_K_iff_of_isSolvable Nat.prime_two P2).mpr (Or.inr ⟨rfl, Or.inl hbr2⟩),
    (dvd_card_K_iff_of_isSolvable Nat.prime_three P3).mpr (Or.inl ⟨hP3_cyc, hZP3⟩),
    ordProj_card_K_two_eq_two_of_case_two P2 (Or.inl hbr2)⟩

/-- Branch (2b) witness: $\mathrm{SL}(2, 3)$ has $2 \mid |K(\mathrm{SL}(2, 3))|$ and
$|K(\mathrm{SL}(2, 3))|_2 = 2$. -/
theorem witness_branch_two_b_sl2_three :
    2 ∣ Nat.card (K (SL(2, ZMod 3))) ∧
      2 ^ ((Nat.card (K (SL(2, ZMod 3)))).factorization 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (SL(2, ZMod 3))) := inferInstance
  have hZP : (Subgroup.center (P : Subgroup (SL(2, ZMod 3)))).map
      (P : Subgroup (SL(2, ZMod 3))).subtype ≤
      Subgroup.centralizer
        (Subgroup.piCore ({2}ᶜ : Set ℕ) (SL(2, ZMod 3)) : Set (SL(2, ZMod 3))) := by
    rw [piCore_two_compl_sl2_three]
    intro _ _ y hy; rw [SetLike.mem_coe, Subgroup.mem_bot] at hy; rw [hy, mul_one, one_mul]
  have he : Nonempty ((SL(2, ZMod 3) ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) (SL(2, ZMod 3))) ≃*
      SL(2, ZMod 3)) :=
    ⟨(QuotientGroup.quotientMulEquivOfEq piCore_two_compl_sl2_three).trans
      QuotientGroup.quotientBot⟩
  have hbr : (Subgroup.center (P : Subgroup (SL(2, ZMod 3)))).map
      (P : Subgroup (SL(2, ZMod 3))).subtype ≤
      Subgroup.centralizer
        (Subgroup.piCore ({2}ᶜ : Set ℕ) (SL(2, ZMod 3)) : Set (SL(2, ZMod 3))) ∧
      (Nonempty ((SL(2, ZMod 3) ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) (SL(2, ZMod 3))) ≃*
          SL(2, ZMod 3)) ∨
       Nonempty ((SL(2, ZMod 3) ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) (SL(2, ZMod 3))) ≃*
          TildeGL2Three)) := ⟨hZP, Or.inl he⟩
  let _ : Group.IsSolvable (SL(2, ZMod 3)) := isSolvable_sl2_three
  exact ⟨(dvd_card_K_iff_of_isSolvable Nat.prime_two P).mpr (Or.inr ⟨rfl, Or.inr hbr⟩),
    ordProj_card_K_two_eq_two_of_case_two P (Or.inr hbr)⟩

/-- Branch (2b) witness: $\widetilde{\mathrm{GL}}_2(3)$ has
$2 \mid |K(\widetilde{\mathrm{GL}}_2(3))|$, $|K(\widetilde{\mathrm{GL}}_2(3))|_2 = 2$, and
$3 \nmid |K(\widetilde{\mathrm{GL}}_2(3))|$. -/
theorem witness_branch_two_b_tildeGL2Three :
    2 ∣ Nat.card (K TildeGL2Three) ∧
      2 ^ ((Nat.card (K TildeGL2Three)).factorization 2) = 2 ∧
      ¬ 3 ∣ Nat.card (K TildeGL2Three) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 TildeGL2Three) := inferInstance
  have hZP : (Subgroup.center (P : Subgroup TildeGL2Three)).map
      (P : Subgroup TildeGL2Three).subtype ≤
      Subgroup.centralizer
        (Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three : Set TildeGL2Three) := by
    rw [piCore_two_compl_tildeGL2Three]
    intro _ _ y hy; rw [SetLike.mem_coe, Subgroup.mem_bot] at hy; rw [hy, mul_one, one_mul]
  have he : Nonempty ((TildeGL2Three ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three) ≃*
      TildeGL2Three) :=
    ⟨(QuotientGroup.quotientMulEquivOfEq piCore_two_compl_tildeGL2Three).trans
      QuotientGroup.quotientBot⟩
  have hbr : (Subgroup.center (P : Subgroup TildeGL2Three)).map
      (P : Subgroup TildeGL2Three).subtype ≤
      Subgroup.centralizer
        (Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three : Set TildeGL2Three) ∧
      (Nonempty ((TildeGL2Three ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three) ≃*
          SL(2, ZMod 3)) ∨
       Nonempty ((TildeGL2Three ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three) ≃*
          TildeGL2Three)) := ⟨hZP, Or.inr he⟩
  refine ⟨(dvd_card_K_iff_of_isSolvable Nat.prime_two P).mpr (Or.inr ⟨rfl, Or.inr hbr⟩),
    ordProj_card_K_two_eq_two_of_case_two P (Or.inr hbr), fun h3 ↦ ?_⟩
  obtain ⟨eSL⟩ := quotient_piCore_mulEquiv_sl2_three_of_three_dvd_card_K h3 (Or.inr he)
  obtain ⟨eT⟩ := he
  have h24 : Nat.card (TildeGL2Three ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three) = 24 :=
    (Nat.card_congr eSL.toEquiv).trans natCard_sl2_three
  have h48 : Nat.card (TildeGL2Three ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three) = 48 :=
    (Nat.card_congr eT.toEquiv).trans natCard_tildeGL2Three
  omega

private def slT0ConjAut : MulAut slQ0 where
  toFun q := ⟨slT0 * q.1 * slT0⁻¹, slQ0_normal.conj_mem q.1 q.2 slT0⟩
  invFun q := ⟨slT0⁻¹ * q.1 * slT0, by simpa using slQ0_normal.conj_mem q.1 q.2 slT0⁻¹⟩
  left_inv q := Subtype.ext (by simp [mul_assoc])
  right_inv q := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc])

private lemma slT0ConjAut_pow_apply (k : ℕ) (q : slQ0) :
    ((slT0ConjAut ^ k) q).1 = slT0 ^ k * q.1 * (slT0 ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply]
    change slT0 * ((slT0ConjAut ^ k) q).1 * slT0⁻¹ = _
    rw [ih, pow_succ', mul_inv_rev]; group

private lemma slT0ConjAut_pow_three : slT0ConjAut ^ 3 = 1 := by
  refine MulEquiv.ext fun q ↦ Subtype.ext ?_
  change ((slT0ConjAut ^ 3) q).1 = q.1
  rw [slT0ConjAut_pow_apply, slT0_pow_three, inv_one, one_mul, mul_one]

/-- Automorphism action of $C_9$ (`Multiplicative (ZMod 9)`) on `slQ0` ($\cong Q_8$) via
conjugation by `slT0` modulo $3$. -/
def q8SemidirectZ9Phi : Multiplicative (ZMod 9) →* MulAut slQ0 where
  toFun x := slT0ConjAut ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change slT0ConjAut ^ (x.toAdd + y.toAdd).val =
      slT0ConjAut ^ x.toAdd.val * slT0ConjAut ^ y.toAdd.val
    rw [← pow_add, ZMod.val_add]
    have h9 : slT0ConjAut ^ 9 = 1 := by
      rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, slT0ConjAut_pow_three, one_pow]
    conv_rhs => rw [← Nat.div_add_mod (x.toAdd.val + y.toAdd.val) 9, pow_add, pow_mul, h9,
      one_pow, one_mul]

/-- The order-$72$ semidirect product $Q_8 \rtimes C_9$, an intended-domain solvable witness for
branch (2b) with nontrivial $O_{2'}(G) \cong C_3$ and both $2 \mid |K(G)|$ and $3 \mid |K(G)|$. -/
abbrev Q8SemidirectZ9 : Type :=
  slQ0 ⋊[q8SemidirectZ9Phi] Multiplicative (ZMod 9)

/-- Exact order $|Q_8 \rtimes C_9| = 72$. -/
theorem natCard_q8SemidirectZ9 : Nat.card Q8SemidirectZ9 = 72 := by
  let e : Q8SemidirectZ9 ≃ slQ0 × Multiplicative (ZMod 9) :=
    { toFun := fun x ↦ (x.left, x.right), invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_slQ0, natCard_mult_zmod]

/-- `Q8SemidirectZ9` is solvable. -/
theorem isSolvable_q8SemidirectZ9 : Group.IsSolvable Q8SemidirectZ9 := by
  have hQ8_pg : IsPGroup 2 slQ0 := IsPGroup.of_card (n := 3) (by rw [natCard_slQ0]; decide)
  have hQ8_nilp : Group.IsNilpotent slQ0 := hQ8_pg.isNilpotent
  have hQ8_solv : Group.IsSolvable slQ0 := inferInstance
  let rHom := SemidirectProduct.rightHom (N := slQ0) (G := Multiplicative (ZMod 9))
    (φ := q8SemidirectZ9Phi)
  have hr_surj : Function.Surjective rHom := fun g ↦ ⟨⟨1, g⟩, rfl⟩
  let eKer : slQ0 ≃* rHom.ker :=
    MulEquiv.ofBijective (SemidirectProduct.inl.codRestrict rHom.ker fun _ ↦ rfl)
      ⟨fun _ _ h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        fun ⟨⟨a, b⟩, hb⟩ ↦
          ⟨a, Subtype.ext (SemidirectProduct.ext rfl (hb : b = 1).symm)⟩⟩
  have hN_solv : Group.IsSolvable rHom.ker :=
    Group.isSolvable_of_surjective (f := eKer.toMonoidHom) eKer.surjective
  have hQ_solv : Group.IsSolvable (Q8SemidirectZ9 ⧸ rHom.ker) :=
    Group.isSolvable_of_surjective
      (f := (QuotientGroup.quotientKerEquivOfSurjective rHom hr_surj).symm.toMonoidHom)
      (MulEquiv.surjective _)
  exact (Group.isSolvable_iff_subgroup_quotient _).mpr ⟨hN_solv, hQ_solv⟩

private def q8Z9ToSL : Q8SemidirectZ9 →* SL(2, ZMod 3) where
  toFun x := x.left.1 * slT0 ^ x.right.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change (x.left.1 * (q8SemidirectZ9Phi x.right y.left).1) *
        slT0 ^ (x.right.toAdd + y.right.toAdd).val =
      (x.left.1 * slT0 ^ x.right.toAdd.val) * (y.left.1 * slT0 ^ y.right.toAdd.val)
    have h9 : slT0 ^ 9 = 1 := by
      rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, slT0_pow_three, one_pow]
    have hpow : slT0 ^ (x.right.toAdd + y.right.toAdd).val =
        slT0 ^ (x.right.toAdd.val + y.right.toAdd.val) := by
      rw [ZMod.val_add]
      conv_rhs => rw [← Nat.div_add_mod (x.right.toAdd.val + y.right.toAdd.val) 9, pow_add,
        pow_mul, h9, one_pow, one_mul]
    rw [hpow, pow_add]
    change x.left.1 * ((slT0ConjAut ^ x.right.toAdd.val) y.left).1 *
        (slT0 ^ x.right.toAdd.val * slT0 ^ y.right.toAdd.val) = _
    rw [slT0ConjAut_pow_apply]; group

/-- `Q8SemidirectZ9` has nontrivial $2'$-core of order $3$, quotient isomorphic to
$\mathrm{SL}(2, 3)$, and both $2 \mid |K(G)|$, $3 \mid |K(G)|$, and $|K(G)|_2 = 2$. -/
theorem witness_branch_two_b_q8SemidirectZ9 :
    Group.IsSolvable Q8SemidirectZ9 ∧
      Nat.card (Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9) = 3 ∧
      Nonempty ((Q8SemidirectZ9 ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9) ≃*
        SL(2, ZMod 3)) ∧
      2 ∣ Nat.card (K Q8SemidirectZ9) ∧ 3 ∣ Nat.card (K Q8SemidirectZ9) ∧
      2 ^ ((Nat.card (K Q8SemidirectZ9)).factorization 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfin : Finite Q8SemidirectZ9 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_q8SemidirectZ9]; decide)
  let t3 : Q8SemidirectZ9 := ⟨1, Multiplicative.ofAdd (3 : ZMod 9)⟩
  have ht3_phi : q8SemidirectZ9Phi (Multiplicative.ofAdd (3 : ZMod 9)) = 1 := by
    change slT0ConjAut ^ (3 : ZMod 9).val = 1
    rw [show (3 : ZMod 9).val = 3 by decide, slT0ConjAut_pow_three]
  have ht3_cent : t3 ∈ Subgroup.center Q8SemidirectZ9 := by
    rw [Subgroup.mem_center_iff]
    intro ⟨a, b⟩
    ext
    · simp only [SemidirectProduct.mul_left, t3]
      rw [map_one, mul_one, one_mul, ht3_phi, MulAut.one_apply]
    · simp only [SemidirectProduct.mul_right, t3, mul_comm]
  have ht3_pow3 : t3 ^ 3 = 1 := by
    rw [pow_succ, pow_two]
    ext
    · simp [t3, ht3_phi]
    · change Multiplicative.ofAdd ((3 : ZMod 9) + 3 + 3) = 1
      rw [show (3 : ZMod 9) + 3 + 3 = 0 by decide, ofAdd_zero]
  have ht3_ne1 : t3 ≠ 1 := fun h ↦ by
    have h3 : (3 : ZMod 9) = 0 :=
      Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h)
    exact absurd h3 (by decide)
  have ht3_ord : orderOf t3 = 3 := orderOf_eq_prime ht3_pow3 ht3_ne1
  let Z3 := Subgroup.zpowers t3
  have hZ3_card : Nat.card Z3 = 3 := by rw [Nat.card_zpowers, ht3_ord]
  have hq8Z9_surj : Function.Surjective q8Z9ToSL := by
    rw [← MonoidHom.range_eq_top, ← top_le_iff, ← sl2_three_eq_slQ0_sup_zpowers_slT0]
    refine sup_le (fun q hq ↦ ⟨⟨⟨q, hq⟩, 1⟩, ?_⟩) (Subgroup.zpowers_le.mpr ⟨⟨1, Multiplicative.ofAdd
      (1 : ZMod 9)⟩, ?_⟩)
    · change q * slT0 ^ (1 : Multiplicative (ZMod 9)).toAdd.val = q; simp
    · change 1 * slT0 ^ (1 : ZMod 9).val = slT0
      rw [one_mul, show (1 : ZMod 9).val = 1 by decide, pow_one]
  have hZ3_le_ker : Z3 ≤ q8Z9ToSL.ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    change 1 * slT0 ^ (3 : ZMod 9).val = 1
    rw [one_mul, show (3 : ZMod 9).val = 3 by decide, slT0_pow_three]
  have hker_card : Nat.card q8Z9ToSL.ker = 3 := by
    have hm := q8Z9ToSL.ker.card_mul_index
    rw [Subgroup.index_eq_card, Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective q8Z9ToSL hq8Z9_surj).toEquiv,
      natCard_sl2_three, natCard_q8SemidirectZ9] at hm; omega
  have hker_eq : q8Z9ToSL.ker = Z3 :=
    (Subgroup.eq_of_le_of_card_ge hZ3_le_ker (by rw [hZ3_card, hker_card])).symm
  have : Z3.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr ht3_cent)
  have heSL : (Q8SemidirectZ9 ⧸ Z3) ≃* SL(2, ZMod 3) :=
    (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective q8Z9ToSL hq8Z9_surj)
  have hU_eq : Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9 = Z3 := by
    have hZ3_pi : IsPiGroup ({2}ᶜ : Set ℕ) Z3 := by
      rw [isPiGroup_iff_prime_dvd_card]
      intro p hp hdvd; rw [hZ3_card] at hdvd
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd]; decide
    refine le_antisymm ?_ (Subgroup.le_piCore_of_isPiGroup hZ3_pi)
    let U := Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9
    let M : Subgroup (SL(2, ZMod 3)) := (U.map (QuotientGroup.mk' Z3)).map heSL.toMonoidHom
    have hM_norm : M.Normal :=
      Subgroup.Normal.map (Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _))
        _ heSL.surjective
    have hM_pi : IsPiGroup ({2}ᶜ : Set ℕ) M :=
      ((Subgroup.isPiGroup_piCore _ _).map _).map heSL.toMonoidHom
    have hM_bot : M = ⊥ :=
      le_bot_iff.mp ((Subgroup.le_piCore_of_isPiGroup hM_pi).trans
        (by rw [piCore_two_compl_sl2_three]))
    intro x hx
    have hxM : heSL (QuotientGroup.mk' Z3 x) ∈ M :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hx)
    rw [hM_bot, Subgroup.mem_bot] at hxM
    exact (QuotientGroup.eq_one_iff _).mp (heSL.injective (hxM.trans (map_one _).symm))
  have he_piCore : Nonempty ((Q8SemidirectZ9 ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9) ≃*
      SL(2, ZMod 3)) :=
    ⟨(QuotientGroup.quotientMulEquivOfEq hU_eq).trans heSL⟩
  obtain ⟨P2⟩ : Nonempty (Sylow 2 Q8SemidirectZ9) := inferInstance
  have hZP2 : (Subgroup.center (P2 : Subgroup Q8SemidirectZ9)).map
      (P2 : Subgroup Q8SemidirectZ9).subtype ≤
      Subgroup.centralizer
        (Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9 : Set Q8SemidirectZ9) := by
    rw [hU_eq]; intro _ _ y hy
    exact (Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr ht3_cent hy) _).symm
  have hbr2 : (Subgroup.center (P2 : Subgroup Q8SemidirectZ9)).map
      (P2 : Subgroup Q8SemidirectZ9).subtype ≤
      Subgroup.centralizer
        (Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9 : Set Q8SemidirectZ9) ∧
      (Nonempty ((Q8SemidirectZ9 ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9) ≃*
          SL(2, ZMod 3)) ∨
       Nonempty ((Q8SemidirectZ9 ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9) ≃*
          TildeGL2Three)) := ⟨hZP2, Or.inl he_piCore⟩
  let P3sub : Subgroup Q8SemidirectZ9 :=
    (SemidirectProduct.inr (N := slQ0) (G := Multiplicative (ZMod 9))
      (φ := q8SemidirectZ9Phi)).range
  let e9 : Multiplicative (ZMod 9) ≃* P3sub :=
    MulEquiv.ofBijective (SemidirectProduct.inr.rangeRestrict)
      ⟨fun _ _ h ↦ SemidirectProduct.inr_injective (congrArg Subtype.val h),
        SemidirectProduct.inr.rangeRestrict_surjective⟩
  have hP3sub_card : Nat.card P3sub = 9 := by
    rw [← Nat.card_congr e9.toEquiv, natCard_mult_zmod]
  let P3 : Sylow 3 Q8SemidirectZ9 := Sylow.ofCard P3sub (by
    rw [hP3sub_card, natCard_q8SemidirectZ9,
      factorization_prime_pow_mul Nat.prime_three (by decide) (by decide) (show 72 = 3 ^ 2 * 8
        from rfl)]; decide)
  have hP3_cyc : IsCyclic P3 := isCyclic_of_surjective _ e9.surjective
  have ht3_P3 : t3 ∈ (P3 : Subgroup Q8SemidirectZ9) := ⟨Multiplicative.ofAdd 3, rfl⟩
  have hZP3 : Subgroup.center Q8SemidirectZ9 ⊓ (P3 : Subgroup Q8SemidirectZ9) ≠ ⊥ := fun hbot ↦
    ht3_ne1 (Subgroup.mem_bot.mp (hbot ▸ ⟨ht3_cent, ht3_P3⟩))
  let _ : Group.IsSolvable Q8SemidirectZ9 := isSolvable_q8SemidirectZ9
  exact ⟨isSolvable_q8SemidirectZ9, hU_eq ▸ hZ3_card, he_piCore,
    (dvd_card_K_iff_of_isSolvable Nat.prime_two P2).mpr (Or.inr ⟨rfl, Or.inr hbr2⟩),
    (dvd_card_K_iff_of_isSolvable Nat.prime_three P3).mpr (Or.inl ⟨hP3_cyc, hZP3⟩),
    ordProj_card_K_two_eq_two_of_case_two P2 (Or.inr hbr2)⟩

private def sl5X : SL(2, ZMod 5) :=
  ⟨!![0, (-1 : ZMod 5); 1, 0], by rw [Matrix.det_fin_two]; decide⟩

private def sl5Y : SL(2, ZMod 5) :=
  ⟨!![(2 : ZMod 5), 0; 0, 3], by rw [Matrix.det_fin_two]; decide⟩

private lemma isUnit_two_zmod_five : IsUnit (2 : ZMod 5) := by decide

private lemma sq_eq_one_zmod_five : ∀ x : ZMod 5, x ^ 2 = 1 → x = 1 ∨ x = -1 := by decide

/-- Non-solvable boundary witness ($\mathrm{SL}(2, 5)$): $|\mathrm{SL}(2, 5)| = 120$,
$\mathrm{SL}(2, 5)$ is not solvable, every Sylow $2$-subgroup of $\mathrm{SL}(2, 5)$ is
generalized quaternion ($Q_8$), and $2 \mid |K(\mathrm{SL}(2, 5))|$. -/
theorem witness_non_solvable_sl2_five :
    Nat.card (SL(2, ZMod 5)) = 120 ∧ ¬ Group.IsSolvable (SL(2, ZMod 5)) ∧
      (∀ P : Sylow 2 (SL(2, ZMod 5)), IsGeneralizedQuaternion P) ∧
      2 ∣ Nat.card (K (SL(2, ZMod 5))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcard120 : Nat.card (SL(2, ZMod 5)) = 120 := by
    rw [Matrix.SpecialLinearGroup.natCard_fin_two (ZMod 5), Nat.card_zmod]; decide
  have hnot_solv : ¬ Group.IsSolvable (SL(2, ZMod 5)) := fun hsolv ↦ by
    have hperf : _root_.commutator (SL(2, ZMod 5)) = ⊤ :=
      Matrix.SpecialLinearGroup.commutator_eq_top_of_five_le_card (k := ZMod 5) (by decide)
    have htop : ∀ n : ℕ, Subgroup.derivedSeries (SL(2, ZMod 5)) n = ⊤ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Subgroup.derivedSeries_succ, ih]; exact hperf
    obtain ⟨n, hn⟩ := (Group.isSolvable_def (SL(2, ZMod 5))).mp hsolv
    rw [htop n] at hn
    have h1 : Nat.card (SL(2, ZMod 5)) = 1 := by rw [← Subgroup.card_top, hn, Subgroup.card_bot]
    omega
  have hx4 : sl5X ^ (2 * 2) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hx2_ne : sl5X ^ 2 ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ M 0 0) h; revert h00; decide
  have hy_sq : sl5Y ^ 2 = sl5X ^ 2 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hy_conj : sl5Y * sl5X * sl5Y⁻¹ = sl5X⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hx_ord : orderOf sl5X = 4 := by
    have hdvd : orderOf sl5X ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
    have h1 : orderOf sl5X ≠ 1 := fun h ↦ hx2_ne (by rw [orderOf_eq_one_iff.mp h]; decide)
    have h2 : orderOf sl5X ≠ 2 := fun h ↦ hx2_ne (by
      have hp : sl5X ^ 2 = sl5X ^ orderOf sl5X := congrArg (sl5X ^ ·) h.symm
      rwa [pow_orderOf_eq_one] at hp)
    have hle : orderOf sl5X ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hord : orderOf sl5X <;> simp_all
  have hy_notMem : sl5Y ∉ Subgroup.zpowers sl5X := fun hmem ↦ by
    have hcomm : sl5Y * sl5X = sl5X * sl5Y :=
      (Subgroup.mem_zpowers_iff.mp hmem).elim fun k hk ↦ by
        rw [← hk]; exact (Commute.zpow_self sl5X k).eq
    have h01 := congrArg (fun M : SL(2, ZMod 5) ↦ M 0 1) hcomm; revert h01; decide
  let φ := QuaternionGroup.liftHom hx4 hy_sq hy_conj
  have hφ_inj : Function.Injective φ :=
    QuaternionGroup.liftHom_injective hx_ord hy_sq hy_conj hy_notMem
  let eRange : QuaternionGroup 2 ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have hcard_range : Nat.card φ.range = 8 := by
    rw [← Nat.card_congr eRange.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  let P0 : Sylow 2 (SL(2, ZMod 5)) := Sylow.ofCard φ.range (by
    rw [hcard_range, hcard120,
      factorization_prime_pow_mul Nat.prime_two (by decide) (by decide) (show 120 = 2 ^ 3 * 15
        from rfl)]; decide)
  have hSyl : ∀ P : Sylow 2 (SL(2, ZMod 5)), IsGeneralizedQuaternion P := fun P ↦
    (isGeneralizedQuaternion_congr (eRange.trans (Sylow.equiv P0 P))).mp
      (isGeneralizedQuaternion_quaternionGroup_two_pow (k := 1) (by decide))
  have h_inv_uniq : ∀ A : SL(2, ZMod 5), A ^ 2 = 1 → A = 1 ∨ A = -1 := by
    intro A hA2
    have hA_inv : A = A⁻¹ := eq_inv_of_mul_eq_one_left (sq A ▸ hA2)
    have h01 : A 0 1 = -A 0 1 := by
      simpa [Matrix.adjugate_fin_two] using congrArg (fun M : SL(2, ZMod 5) ↦ M 0 1) hA_inv
    have h10 : A 1 0 = -A 1 0 := by
      simpa [Matrix.adjugate_fin_two] using congrArg (fun M : SL(2, ZMod 5) ↦ M 1 0) hA_inv
    have h00 : A 0 0 = A 1 1 := by
      simpa [Matrix.adjugate_fin_two] using congrArg (fun M : SL(2, ZMod 5) ↦ M 0 0) hA_inv
    have hb0 : A 0 1 = 0 :=
      isUnit_two_zmod_five.mul_right_eq_zero.mp (by linear_combination h01)
    have hc0 : A 1 0 = 0 :=
      isUnit_two_zmod_five.mul_right_eq_zero.mp (by linear_combination h10)
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, ← h00, hb0, hc0, mul_zero, sub_zero, ← sq] at hdet
    rcases sq_eq_one_zmod_five _ hdet with h | h
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h, ← h00, hb0, hc0]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h, ← h00, hb0, hc0]
  have hneg1_ne1 : (-1 : SL(2, ZMod 5)) ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ M 0 0) h; revert h00; decide
  have hneg1_sq : (-1 : SL(2, ZMod 5)) ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hZ_card : Nat.card (Subgroup.zpowers (-1 : SL(2, ZMod 5))) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hneg1_sq hneg1_ne1]
  have hZ_cent : Subgroup.zpowers (-1 : SL(2, ZMod 5)) ≤ Subgroup.center (SL(2, ZMod 5)) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]; intro g; simp
  have h2_dvd_K : 2 ∣ Nat.card (K (SL(2, ZMod 5))) := by
    refine (exists_unique_central_subgroup_card_prime_iff_dvd_card_K Nat.prime_two).mp
      ⟨Subgroup.zpowers (-1), hZ_card, hZ_cent, fun X hXcard ↦ ?_⟩
    have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : X)
    have hx_ord : orderOf (⟨x, hx⟩ : X) = 2 := by
      have hdvd := orderOf_dvd_natCard (⟨x, hx⟩ : X); rw [hXcard] at hdvd
      exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left fun h1 ↦
        hx1 (orderOf_eq_one_iff.mp h1)
    have hx_sq : x ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_coe ⟨x, hx⟩, hx_ord])
    have hx_eq : x = -1 := (h_inv_uniq x hx_sq).resolve_left fun h ↦ hx1 (Subtype.ext h)
    exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hx_eq ▸ hx))
      (by rw [hZ_card, hXcard])).symm
  exact ⟨hcard120, hnot_solv, hSyl, h2_dvd_K⟩

private lemma prod_dvd_card_K_of_coprime {H : Type*} [Group H] [Finite H]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcop : p.Coprime q)
    (hp_dvd : p ∣ Nat.card (K H)) :
    p ∣ Nat.card (K (Multiplicative (ZMod q) × H)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨Z₀, hZ₀_card, hZ₀_cent, hZ₀_uniq⟩ :=
    (exists_unique_central_subgroup_card_prime_iff_dvd_card_K hp).mpr hp_dvd
  let Z : Subgroup (Multiplicative (ZMod q) × H) := (⊥ : Subgroup _).prod Z₀
  have hZ_card : Nat.card Z = p := by
    rw [Nat.card_congr (Equiv.ofBijective (fun x : Z₀ ↦ (⟨(1, x.1), rfl, x.2⟩ : Z))
      ⟨fun _ _ h ↦ Subtype.ext (Prod.ext_iff.mp (congrArg Subtype.val h)).2,
        fun ⟨⟨a, b⟩, ha, hb⟩ ↦ ⟨⟨b, hb⟩, Subtype.ext (Prod.ext (Subgroup.mem_bot.mp ha).symm
          rfl)⟩⟩).symm, hZ₀_card]
  have hZ_cent : Z ≤ Subgroup.center (Multiplicative (ZMod q) × H) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have ha1 : a = 1 := Subgroup.mem_bot.mp ha
    rw [ha1, Subgroup.mem_center_iff]
    rintro ⟨c, d⟩
    exact Prod.ext (by change c * 1 = 1 * c; rw [mul_one, one_mul])
      (Subgroup.mem_center_iff.mp (hZ₀_cent hb) d)
  refine (exists_unique_central_subgroup_card_prime_iff_dvd_card_K hp).mp
    ⟨Z, hZ_card, hZ_cent, fun X hX_card ↦ ?_⟩
  have hfst_one : ∀ x ∈ X, x.1 = (1 : Multiplicative (ZMod q)) := by
    rintro ⟨a, b⟩ hab
    have ha_p : a ^ p = 1 := by
      have hp_ord : (⟨(a, b), hab⟩ : X) ^ p = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [← hX_card]; exact orderOf_dvd_natCard _)
      exact (Prod.ext_iff.mp (congrArg Subtype.val hp_ord)).1
    have ha_q : a ^ q = 1 := by
      have hq_card : Nat.card (Multiplicative (ZMod q)) = q := natCard_mult_zmod q
      have hord : orderOf a ∣ q := Nat.dvd_trans (orderOf_dvd_natCard a) (by rw [hq_card])
      exact orderOf_dvd_iff_pow_eq_one.mp hord
    have ha_ord_p : orderOf a ∣ p := orderOf_dvd_of_pow_eq_one ha_p
    have ha_ord_q : orderOf a ∣ q := orderOf_dvd_of_pow_eq_one ha_q
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop ha_ord_p ha_ord_q)
  let X₂ := X.map (MonoidHom.snd (Multiplicative (ZMod q)) H)
  have hX₂_card : Nat.card X₂ = p := by
    have eX : X ≃ X₂ := Equiv.ofBijective
      (fun x ↦ ⟨x.1.2, Subgroup.mem_map_of_mem _ x.2⟩)
      ⟨fun ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ h ↦ Subtype.ext (Prod.ext
        ((hfst_one _ h₁).trans (hfst_one _ h₂).symm) (congrArg Subtype.val h)),
        fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    rw [← Nat.card_congr eX, hX_card]
  have hX₂_eq : X₂ = Z₀ := hZ₀_uniq X₂ hX₂_card
  refine Subgroup.eq_of_le_of_card_ge (fun ⟨a, b⟩ hab ↦ ?_)
    (by rw [hZ_card, hX_card])
  exact ⟨Subgroup.mem_bot.mpr (hfst_one (a, b) hab),
    hX₂_eq ▸ Subgroup.mem_map_of_mem _ hab⟩

/-- Counterexample clarifying the $G / O_3(G)$ proof slip in
`main.tex` (line 175): for $G = C_5 \times (Q_8 \rtimes C_9)$,
$G$ is finite and solvable, $2 \mid |K(G)|$, $3 \mid |K(G)|$, $G$ falls into branch (2b) with
$G / O_{2'}(G) \simeq_* \mathrm{SL}(2, 3)$, yet $G / O_3(G) \not\simeq_* \mathrm{SL}(2, 3)$ (since
$5 \mid |G / O_3(G)|$). -/
theorem counterexample_pCore_three_quotient :
    let G := Multiplicative (ZMod 5) × Q8SemidirectZ9
    Group.IsSolvable G ∧
      2 ∣ Nat.card (K G) ∧ 3 ∣ Nat.card (K G) ∧
      Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* SL(2, ZMod 3)) ∧
      ¬ Nonempty ((G ⧸ Subgroup.pCore 3 G) ≃* SL(2, ZMod 3)) := by
  intro G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hfin_q : Finite Q8SemidirectZ9 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_q8SemidirectZ9]; decide)
  have hG_solv : Group.IsSolvable G := by
    let _ : Group.IsSolvable Q8SemidirectZ9 := isSolvable_q8SemidirectZ9
    exact inferInstance
  have hG_card : Nat.card G = 360 := by
    rw [Nat.card_prod, natCard_mult_zmod, natCard_q8SemidirectZ9]
  obtain ⟨_, hU_card, ⟨e₀⟩, h2_q, h3_q, _⟩ := witness_branch_two_b_q8SemidirectZ9
  have h2_G : 2 ∣ Nat.card (K G) :=
    prod_dvd_card_K_of_coprime Nat.prime_two Nat.prime_five (by decide) h2_q
  have h3_G : 3 ∣ Nat.card (K G) :=
    prod_dvd_card_K_of_coprime Nat.prime_three Nat.prime_five (by decide) h3_q
  let U₀ := Subgroup.piCore ({2}ᶜ : Set ℕ) Q8SemidirectZ9
  let π : G →* SL(2, ZMod 3) :=
    (e₀.toMonoidHom.comp (QuotientGroup.mk' U₀)).comp
      (MonoidHom.snd (Multiplicative (ZMod 5)) Q8SemidirectZ9)
  have hπ_surj : Function.Surjective π :=
    e₀.surjective.comp ((QuotientGroup.mk'_surjective U₀).comp Prod.snd_surjective)
  have hker_eq : π.ker = (⊤ : Subgroup (Multiplicative (ZMod 5))).prod U₀ := by
    ext ⟨a, b⟩
    change e₀ (QuotientGroup.mk' U₀ b) = 1 ↔ True ∧ b ∈ U₀
    rw [true_and, (map_eq_one_iff e₀ e₀.injective), QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  have hker_card : Nat.card π.ker = 15 := by
    rw [hker_eq]
    let eKer : Multiplicative (ZMod 5) × U₀ ≃
        ↥((⊤ : Subgroup (Multiplicative (ZMod 5))).prod U₀) :=
      { toFun := fun p ↦ ⟨(p.1, p.2.1), trivial, p.2.2⟩
        invFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr eKer, Nat.card_prod, natCard_mult_zmod, hU_card]
  have hker_pi : IsPiGroup ({2}ᶜ : Set ℕ) π.ker := by
    rw [isPiGroup_iff_prime_dvd_card]
    intro p hp hdvd
    rw [hker_card] at hdvd
    have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    revert hp hdvd
    interval_cases p <;> decide
  have hpiCore_eq : Subgroup.piCore ({2}ᶜ : Set ℕ) G = π.ker := by
    refine le_antisymm ?_ (Subgroup.le_piCore_of_isPiGroup hker_pi)
    let M : Subgroup (SL(2, ZMod 3)) := (Subgroup.piCore ({2}ᶜ : Set ℕ) G).map π
    have hM_norm : M.Normal := Subgroup.Normal.map inferInstance π hπ_surj
    have hM_pi : IsPiGroup ({2}ᶜ : Set ℕ) M := (Subgroup.isPiGroup_piCore _ _).map π
    have hM_bot : M = ⊥ :=
      le_bot_iff.mp ((Subgroup.le_piCore_of_isPiGroup hM_pi).trans
        (by rw [piCore_two_compl_sl2_three]))
    intro x hx
    have hxM : π x ∈ M := Subgroup.mem_map_of_mem π hx
    rw [hM_bot, Subgroup.mem_bot] at hxM
    exact hxM
  have he_quot : Nonempty ((G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G) ≃* SL(2, ZMod 3)) :=
    ⟨(QuotientGroup.quotientMulEquivOfEq hpiCore_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj)⟩
  have hnot_O3 : ¬ Nonempty ((G ⧸ Subgroup.pCore 3 G) ≃* SL(2, ZMod 3)) := by
    rintro ⟨e3⟩
    have hq_card : Nat.card (G ⧸ Subgroup.pCore 3 G) = 24 :=
      (Nat.card_congr e3.toEquiv).trans natCard_sl2_three
    have hm := (Subgroup.pCore 3 G).card_mul_index
    rw [Subgroup.index_eq_card, hq_card, hG_card] at hm
    have hO3_card : Nat.card (Subgroup.pCore 3 G) = 15 := by omega
    have h5_dvd : 5 ∣ Nat.card (Subgroup.pCore 3 G) := by rw [hO3_card]; decide
    obtain ⟨k, hk⟩ := (Subgroup.isPGroup_pCore 3 G).exists_card_eq
    have h5_dvd_pow : 5 ∣ 3 ^ k := hk ▸ h5_dvd
    have h5_dvd_3 : 5 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5_dvd_pow
    exact absurd h5_dvd_3 (by decide)
  exact ⟨hG_solv, h2_G, h3_G, he_quot, hnot_O3⟩

end Papers.arxiv_2402_06157

end
