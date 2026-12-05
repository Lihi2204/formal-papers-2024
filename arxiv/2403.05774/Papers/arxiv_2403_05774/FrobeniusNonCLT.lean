module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On CLT and non-CLT
   groups", arXiv:2403.05774, https://arxiv.org/abs/2403.05774, DOI:
   https://doi.org/10.1007/s10231-024-01450-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.CLT
public import PaperLib.GroupTheory.Subgroup.AffineFrobenius
public import PaperLib.GroupTheory.Subgroup.FrobeniusSubgroup
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Solvable

/-!
# Frobenius Groups, Non-CLT Solvable Groups, and Prescribed Missing Subgroup Orders

This module formalizes the non-CLT separation witnesses, Frobenius subgroup preliminaries, and the
classification of prescribed missing subgroup orders from Section 1 and Section 2 of Marius
Tărnăuceanu, *On CLT and non-CLT groups* (`arXiv:2403.05774`). All results in this module are
proved unconditionally under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:

* `isCLT_alternatingGroup_fin_four_prod_zmod_two`,
  `not_isSupersolvable_alternatingGroup_fin_four_prod_zmod_two`:
  $A_4 \times C_2$ is a finite CLT group that is not supersolvable, witnessing the proper
  inclusion $\text{Supersolvable} \subsetneq \text{CLT}$.
* `natCard_sl_two_zmod_three`, `not_exists_subgroup_card_twelve_sl_two_zmod_three`,
  `not_isCLT_sl_two_zmod_three`:
  $\mathrm{SL}(2, \mathbb{F}_3)$ has order $24$, has no subgroup of order $12$, and is not CLT.
* `exists_subgroup_card_of_isPrimePow_of_dvd`:
  Sylow's theorem gives a subgroup of order $d$ whenever $d \mid |G|$ is a prime power.
* `frobenius_subgroup_trichotomy`, `frobenius_complement_card_dvd_sub_one`:
  subgroup trichotomy for Frobenius groups and divisibility $|H| \mid |N| - 1$ for Frobenius
  complements.
* `exists_finite_solvable_not_exists_subgroup_card`:
  for every integer $d \ge 2$ that is not a prime power and every universe `u`, there exists a
  finite solvable group $G : \text{Type } u$ such that $d \mid |G|$, $\pi(G) = \pi(d)$, and $G$
  has no subgroup of order $d$.
* `orderOf_three_zmod_four`,
  `not_exists_subgroup_card_sixty_affineGroup_galoisField_three_two_prod_zmod_five`:
  $\exp_4(3) = 2 \nmid 1$ and $\mathrm{AGL}(1, 9) \times C_5$ is a finite solvable group of order
  $360$ with prime factors $\{2, 3, 5\} = \pi(60)$ and no subgroup of order $60$.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Section 1 & Section 2; note
  `main.tex` has no `\label` anchors):
  * Section 1, lines 52--53 (proper inclusion $\text{Supersolvable} \subsetneq \text{CLT}$):
    `isCLT_alternatingGroup_fin_four_prod_zmod_two`,
    `not_isSupersolvable_alternatingGroup_fin_four_prod_zmod_two`.
  * Section 1, line 55 ($\mathrm{SL}(2, 3)$ has order $24$ and no subgroup of order $12$):
    `natCard_sl_two_zmod_three`, `not_exists_subgroup_card_twelve_sl_two_zmod_three`,
    `not_isCLT_sl_two_zmod_three`.
  * Section 1, line 58 (prime-power divisors always occur as subgroup orders):
    `exists_subgroup_card_of_isPrimePow_of_dvd`.
  * Section 2, Lemma 2.1 (lines 130--137) and Lemma 2.2 (lines 139--141):
    `frobenius_subgroup_trichotomy`, `frobenius_complement_card_dvd_sub_one`.
  * Section 1 & Section 2, Theorem 1.1 (lines 62--64, proof lines 145--168):
    `exists_finite_solvable_not_exists_subgroup_card`.
  * Section 2, Example 2.3 (lines 173--177):
    `orderOf_three_zmod_four`,
    `not_exists_subgroup_card_sixty_affineGroup_galoisField_three_two_prod_zmod_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

open Group Matrix Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups Pointwise

/-! ### 1. Proper Inclusion of Supersolvable Groups in CLT Groups -/

private lemma natCard_subgroup_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    Nat.card ↥(H₁.prod H₂) = Nat.card H₁ * Nat.card H₂ := by
  let e : ↥(H₁.prod H₂) ≃ H₁ × H₂ :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (Nat.card_prod H₁ H₂)

/-- The finite direct product $A_4 \times C_2$ of order $24$ is CLT. -/
theorem isCLT_alternatingGroup_fin_four_prod_zmod_two :
    Group.IsCLT (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) := by
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hcard2 : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have hcardG : Nat.card (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) = 24 := by
    rw [Nat.card_prod, hcardA4, hcard2]
  have hA1 : ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 1 := ⟨⊥, Subgroup.card_bot⟩
  have hA3 : ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact Sylow.exists_subgroup_card_pow_prime 3 (n := 1) (hcardA4 ▸ by decide)
  have hA4 : ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 4 :=
    ⟨alternatingGroup.kleinFour (Fin 4), alternatingGroup.kleinFour_card_of_card_eq_four (by simp)⟩
  have hA12 : ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 12 :=
    ⟨⊤, Subgroup.card_top.trans hcardA4⟩
  have hC1 : ∃ H : Subgroup (Multiplicative (ZMod 2)), Nat.card H = 1 := ⟨⊥, Subgroup.card_bot⟩
  have hC2 : ∃ H : Subgroup (Multiplicative (ZMod 2)), Nat.card H = 2 :=
    ⟨⊤, Subgroup.card_top.trans hcard2⟩
  refine isCLT_iff.mpr fun d hd ↦ ?_
  rw [hcardG] at hd
  have hd_mem : d ∈ (24 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have h24 : (24 : ℕ).divisors = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
  rw [h24] at hd_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
  have mk_prod : ∀ {a b c : ℕ}, a * b = c →
      (∃ H₁ : Subgroup (alternatingGroup (Fin 4)), Nat.card H₁ = a) →
      (∃ H₂ : Subgroup (Multiplicative (ZMod 2)), Nat.card H₂ = b) →
      ∃ H : Subgroup (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)),
        Nat.card H = c := by
    rintro a b c rfl ⟨H₁, rfl⟩ ⟨H₂, rfl⟩
    exact ⟨H₁.prod H₂, natCard_subgroup_prod H₁ H₂⟩
  rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk_prod rfl hA1 hC1
  · exact mk_prod rfl hA1 hC2
  · exact mk_prod rfl hA3 hC1
  · exact mk_prod rfl hA4 hC1
  · exact mk_prod rfl hA3 hC2
  · exact mk_prod rfl hA4 hC2
  · exact mk_prod rfl hA12 hC1
  · exact mk_prod rfl hA12 hC2

/-- The finite CLT group $A_4 \times C_2$ is not supersolvable, separating CLT groups from
supersolvable groups. -/
theorem not_isSupersolvable_alternatingGroup_fin_four_prod_zmod_two :
    ¬ Group.IsSupersolvable (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) := fun h ↦
  alternatingGroup.not_isSupersolvable_fin_four (isSupersolvable_prod_iff.mp h).1

/-! ### 2. Non-CLT Witness on SL(2, 3) and Prime-Power Subgroup Existence -/

/-- The special linear group $\mathrm{SL}(2, \mathbb{F}_3)$ has order $24$. -/
theorem natCard_sl_two_zmod_three :
    Nat.card SL(2, ZMod 3) = 24 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [natCard_fin_two (ZMod 3), Nat.card_zmod]
  norm_num

/-- $\mathrm{SL}(2, \mathbb{F}_3)$ has no subgroup of order $12$. -/
theorem not_exists_subgroup_card_twelve_sl_two_zmod_three :
    ¬ ∃ H : Subgroup SL(2, ZMod 3), Nat.card H = 12 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rintro ⟨H, hH⟩
  have hidx2 : H.index = 2 := by
    have hmul := H.card_mul_index
    rw [hH, natCard_sl_two_zmod_three] at hmul
    omega
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx2
  have hcardQ : Nat.card (SL(2, ZMod 3) ⧸ H) = 2 := H.index_eq_card.symm.trans hidx2
  let q := QuotientGroup.mk' H
  have htrans : ∀ (i j : Fin 2) (h : i ≠ j) (c : ZMod 3), transvection h c ∈ H := by
    intro i j h c
    let T := transvection h c
    have hc3 : c + c + c = 0 := by
      have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      calc
        c + c + c = (3 : ZMod 3) * c := by ring
        _ = 0 := by rw [h3, zero_mul]
    have hT3 : T ^ 3 = 1 := by
      calc
        T ^ 3 = T * T * T := by rw [pow_succ, pow_succ, pow_one]
        _ = transvection h (c + c) * T := by rw [← transvection_add h c c]
        _ = transvection h (c + c + c) := by rw [← transvection_add h (c + c) c]
        _ = 1 := by rw [hc3, transvection_coeff_zero]
    have hq3 : (q T) ^ 3 = 1 := by
      rw [← map_pow, hT3, map_one]
    have hq2 : (q T) ^ 2 = 1 := by
      have : Fintype (SL(2, ZMod 3) ⧸ H) := Fintype.ofFinite _
      calc
        (q T) ^ 2 = (q T) ^ Nat.card (SL(2, ZMod 3) ⧸ H) := by rw [hcardQ]
        _ = (q T) ^ Fintype.card (SL(2, ZMod 3) ⧸ H) := by rw [Nat.card_eq_fintype_card]
        _ = 1 := pow_card_eq_one
    have hq1 : q T = 1 := by
      calc
        q T = (q T) ^ 3 * ((q T) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hq3, hq2, inv_one, mul_one]
    exact (QuotientGroup.eq_one_iff T).mp hq1
  have htop : H = ⊤ := eq_top_iff.mpr fun A _ ↦
    Matrix.SL2.transvection_induction (fun X ↦ X ∈ H) htrans (fun _ _ hA hB ↦ H.mul_mem hA hB) A
  have h24 : Nat.card H = 24 := by
    rw [htop, Subgroup.card_top, natCard_sl_two_zmod_three]
  omega

/-- The group $\mathrm{SL}(2, \mathbb{F}_3)$ is not CLT. -/
theorem not_isCLT_sl_two_zmod_three : ¬ Group.IsCLT SL(2, ZMod 3) := fun hCLT ↦
  not_exists_subgroup_card_twelve_sl_two_zmod_three
    (hCLT.exists_subgroup_card (natCard_sl_two_zmod_three ▸ by decide))

/-- Every prime-power divisor of the order of a finite group is realized as the order of a
subgroup. -/
theorem exists_subgroup_card_of_isPrimePow_of_dvd {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hd : IsPrimePow d) (hdvd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff d).mp hd
  have : Fact p.Prime := ⟨hp⟩
  exact Sylow.exists_subgroup_card_pow_prime p hdvd

/-! ### 3. Frobenius Subgroup Preliminaries and Hall Elimination Helpers -/

/-- Any subgroup $K$ of a Frobenius group with Frobenius kernel $N$ either is contained in $N$,
has trivial intersection with $N$, or is itself a Frobenius group with Frobenius kernel
$N \cap K$. -/
theorem frobenius_subgroup_trichotomy {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    (hN : N.IsFrobeniusKernel) (K : Subgroup G) :
    K ≤ N ∨ Disjoint K N ∨ ((N.subgroupOf K).IsFrobeniusKernel ∧ Group.IsFrobeniusGroup K) :=
  hN.subgroup_trichotomy K

/-- In a Frobenius group with Frobenius kernel $N$ and complement $H$, the order of $H$ divides
$|N| - 1$. -/
theorem frobenius_complement_card_dvd_sub_one {G : Type*} [Group G] [Finite G] {N H : Subgroup G}
    (hN : N.IsFrobeniusKernel) (hNH : N.IsComplement' H) :
    Nat.card H ∣ Nat.card N - 1 :=
  hN.card_dvd_sub_one hNH

private lemma natCard_multiplicative_zmod (m : ℕ) :
    Nat.card (Multiplicative (ZMod m)) = m :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)

private lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma not_exists_subgroup_card_mul_of_isFrobeniusKernel
    {M : Type*} [Group M] [Finite M] {N : Subgroup M}
    (hN : N.IsFrobeniusKernel) {q₁ q₂ : ℕ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hcopN : Nat.Coprime (Nat.card N) q₂) (hndvd : ¬ q₂ ∣ q₁ - 1)
    (K : Subgroup M) (hK : Nat.card K = q₁ * q₂)
    (hcopQ : Nat.Coprime q₁ (Nat.card (K ⧸ N.subgroupOf K))) : False := by
  let a := Nat.card (N.subgroupOf K)
  let b := Nat.card (K ⧸ N.subgroupOf K)
  have hlag := (N.subgroupOf K).card_eq_card_quotient_mul_card_subgroup
  have hab : a * b = q₁ * q₂ := by
    rw [mul_comm, ← hlag, hK]
  have ha_dvd_N : a ∣ Nat.card N := by
    let φ : N.subgroupOf K →* N :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ (z : M)) hxy))
    have hcard_range : a = Nat.card φ.range :=
      Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv
    rw [hcard_range]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hcop_aq₂ : Nat.Coprime a q₂ := hcopN.coprime_dvd_left ha_dvd_N
  have ha_dvd_q₁ : a ∣ q₁ := hcop_aq₂.dvd_of_dvd_mul_right ⟨b, hab.symm⟩
  have hq₁_dvd_a : q₁ ∣ a := hcopQ.dvd_of_dvd_mul_right ⟨q₂, hab⟩
  have ha_eq : a = q₁ := Nat.dvd_antisymm ha_dvd_q₁ hq₁_dvd_a
  have hb_eq : b = q₂ := by
    have hmul : q₁ * b = q₁ * q₂ := by
      calc
        q₁ * b = a * b := by rw [ha_eq]
        _ = q₁ * q₂ := hab
    exact Nat.mul_left_cancel (by omega : 0 < q₁) hmul
  rcases frobenius_subgroup_trichotomy hN K with hle | hdisj | ⟨hNK, _⟩
  · have htop : N.subgroupOf K = ⊤ := Subgroup.subgroupOf_eq_top.mpr hle
    have hb1 : b = 1 := by
      change Nat.card (K ⧸ N.subgroupOf K) = 1
      rw [← (N.subgroupOf K).index_eq_card, htop, Subgroup.index_top]
    omega
  · have hbot : N.subgroupOf K = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hdisj x.2 hx))
    have ha1 : a = 1 := by
      change Nat.card (N.subgroupOf K) = 1
      rw [hbot, Subgroup.card_bot]
    omega
  · obtain ⟨H_K, hH_K, heq⟩ := Subgroup.isFrobeniusKernel_iff.mp hNK
    have hcomp : (N.subgroupOf K).IsComplement' H_K :=
      heq ▸ frobeniusKernel_isComplement' hH_K.isTISubgroup
    have hHK_mul : a * Nat.card H_K = a * b := by
      change Nat.card (N.subgroupOf K) * Nat.card H_K =
        Nat.card (N.subgroupOf K) * Nat.card (K ⧸ N.subgroupOf K)
      rw [hcomp.card_mul_card, mul_comm, ← hlag]
    have hHK_card : Nat.card H_K = q₂ := by
      have ha_pos : 0 < a := by rw [ha_eq]; omega
      exact (Nat.mul_left_cancel ha_pos hHK_mul).trans hb_eq
    have hdvd := frobenius_complement_card_dvd_sub_one hNK hcomp
    have ha_val : Nat.card (N.subgroupOf K) = q₁ := ha_eq
    rw [hHK_card, ha_val] at hdvd
    exact hndvd hdvd

private lemma exists_subgroup_card_of_prod_zmod_coprime
    {G₁ : Type*} [Group G₁] [Finite G₁] [Group.IsSolvable G₁]
    {d' m : ℕ} [NeZero m] (hcop : Nat.Coprime d' m) (hd' : d' ≠ 0)
    (H : Subgroup (G₁ × Multiplicative (ZMod m))) (hH : Nat.card H = d' * m) :
    ∃ K : Subgroup G₁, Nat.card K = d' := by
  classical
  have hm0 : m ≠ 0 := NeZero.ne m
  have : Group.IsSolvable (G₁ × Multiplicative (ZMod m)) :=
    isSolvable_prod_iff.mpr ⟨‹_›, inferInstance⟩
  let π : Set ℕ := {p : ℕ | p ∣ d'}
  obtain ⟨H₁, hH₁⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := H) π
  have hH₁_card : Nat.card H₁ = d' := by
    rw [hH₁.natCard_eq_prod, hH]
    have hsub : (d' * m).primeFactors.filter (· ∈ π) = d'.primeFactors := by
      ext q
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Set.mem_ofPred_eq, π]
      constructor
      · rintro ⟨⟨hq, _, _⟩, hqd'⟩
        exact ⟨hq, hqd', hd'⟩
      · rintro ⟨hq, hqd', _⟩
        exact ⟨⟨hq, hqd'.trans (dvd_mul_right d' m), mul_ne_zero hd' hm0⟩, hqd'⟩
    rw [hsub]
    refine (Finset.prod_congr rfl fun q hq ↦ ?_).trans
      (Nat.prod_primeFactors_pow_factorization hd').symm
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ d' := Nat.dvd_of_mem_primeFactors hq
    have hq_ndvd_m : ¬ q ∣ m := fun hqm ↦
      hq_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd hqm)
    rw [Nat.factorization_mul hd' hm0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_m, add_zero]
  let φ : H₁ →* G₁ := (MonoidHom.fst G₁ (Multiplicative (ZMod m))).comp (H.subtype.comp H₁.subtype)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : (x : G₁ × Multiplicative (ZMod m)).1 = 1 := hx
    have h2 : (x : G₁ × Multiplicative (ZMod m)).2 = 1 := by
      let y := (x : G₁ × Multiplicative (ZMod m)).2
      have hyd' : y ^ d' = 1 := by
        have hx_pow : x ^ d' = 1 := hH₁_card ▸ pow_natCard_eq_one x
        have hmap := congrArg
          ((MonoidHom.snd G₁ (Multiplicative (ZMod m))).comp (H.subtype.comp H₁.subtype)) hx_pow
        simpa [map_pow] using hmap
      have hym : y ^ m = 1 := by
        calc
          y ^ m = y ^ Nat.card (Multiplicative (ZMod m)) := by
            rw [natCard_multiplicative_zmod m]
          _ = 1 := pow_natCard_eq_one y
      have hord_dvd_d' : orderOf y ∣ d' := orderOf_dvd_of_pow_eq_one hyd'
      have hord_dvd_m : orderOf y ∣ m := orderOf_dvd_of_pow_eq_one hym
      have hord1 : orderOf y = 1 :=
        Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd_d' hord_dvd_m)
      exact orderOf_eq_one_iff.mp hord1
    exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
  refine ⟨φ.range, ?_⟩
  exact (Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv.symm).trans hH₁_card

/-! ### 4. Prescribed Missing Subgroup Orders for Non-Prime-Powers -/

private lemma isSolvable_affineGroup {F : Type*} [Field F] :
    Group.IsSolvable (AffineGroup F) := by
  refine isSolvable_of_ker_le_range
    (SemidirectProduct.inl : Multiplicative F →* AffineGroup F)
    (SemidirectProduct.rightHom : AffineGroup F →* Fˣ) ?_
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]

private lemma exists_finite_solvable_two_prime_pow_of_not_dvd
    {p₁ p₂ n₁ n₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hcop : Nat.Coprime p₁ (p₂ ^ n₂))
    (hndvd : ¬ orderOf (ZMod.unitOfCoprime p₁ hcop) ∣ n₁) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Group.IsSolvable G ∧ p₁ ^ n₁ * p₂ ^ n₂ ∣ Nat.card G ∧
        (Nat.card G).primeFactors = (p₁ ^ n₁ * p₂ ^ n₂).primeFactors ∧
        ¬ ∃ H : Subgroup G, Nat.card H = p₁ ^ n₁ * p₂ ^ n₂ := by
  have : Fact p₁.Prime := ⟨hp₁⟩
  let u := ZMod.unitOfCoprime p₁ hcop
  let a := orderOf u
  have ha_pos : 0 < a := orderOf_pos u
  have ha_ne_one : a ≠ 1 := fun h1 ↦ hndvd <| by
    rw [show orderOf u = 1 from h1]
    exact one_dvd n₁
  have ha_ge_two : 2 ≤ a := by omega
  let r := n₁ / a + 1
  have hn₁_lt : n₁ < r * a := by
    have hdiv := Nat.div_add_mod n₁ a
    have hmod := Nat.mod_lt n₁ ha_pos
    dsimp [r]
    nlinarith
  have hra_ge_two : 2 ≤ r * a := by
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    nlinarith
  have hra_ne_zero : r * a ≠ 0 := by omega
  let F := GaloisField p₁ (r * a)
  have hcardF : Nat.card F = p₁ ^ (r * a) := GaloisField.card p₁ (r * a) hra_ne_zero
  have hF_ge_three : 3 ≤ Nat.card F := by
    rw [hcardF]
    have h2 : 2 ^ 2 ≤ p₁ ^ (r * a) :=
      Nat.pow_le_pow_left hp₁.two_le _ |>.trans' (Nat.pow_le_pow_right (by decide) hra_ge_two)
    omega
  have hp₂n₂_gt_one : 1 < p₂ ^ n₂ :=
    one_lt_pow₀ hp₂.one_lt (by omega : n₂ ≠ 0)
  have : NeZero (p₂ ^ n₂) := ⟨by omega⟩
  have hu_pow_ra : u ^ (r * a) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_left a r)
  have hp₂n₂_dvd_sub : p₂ ^ n₂ ∣ p₁ ^ (r * a) - 1 := by
    have hcast : ((p₁ ^ (r * a) : ℕ) : ZMod (p₂ ^ n₂)) = 1 := by
      have hu_val := congrArg (Units.val : (ZMod (p₂ ^ n₂))ˣ → ZMod (p₂ ^ n₂)) hu_pow_ra
      simpa [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hu_val
    have hmod : p₁ ^ (r * a) ≡ 1 [MOD p₂ ^ n₂] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hcast
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp₁.pos)).mp hmod.symm
  have : IsCyclic Fˣ := inferInstance
  obtain ⟨K₂, hK₂⟩ := (IsCLT.of_isCyclic (G := Fˣ)).exists_subgroup_card
    (d := p₂ ^ n₂) (by rw [Nat.card_units, hcardF]; exact hp₂n₂_dvd_sub)
  let H₂ : Subgroup (AffineGroup F) :=
    K₂.map (SemidirectProduct.inr : Fˣ →* AffineGroup F)
  have hH₂_card : Nat.card H₂ = p₂ ^ n₂ :=
    (Nat.card_congr
      (K₂.equivMapOfInjective _ SemidirectProduct.inr_injective).toEquiv.symm).trans hK₂
  have hH₂_le : H₂ ≤ affineLinearSubgroup F := by
    rintro x ⟨y, _, rfl⟩
    rw [mem_affineLinearSubgroup_iff]
    simp
  let N := affineTranslationSubgroup F
  have hN_card : Nat.card N = p₁ ^ (r * a) := by
    rw [card_affineTranslationSubgroup, hcardF]
  have hdisj : Disjoint N H₂ :=
    (isComplement'_affineTranslationSubgroup_affineLinearSubgroup F).disjoint.mono_right hH₂_le
  let M : Subgroup (AffineGroup F) := N ⊔ H₂
  let q := QuotientGroup.mk' N
  have hN_map_bot : N.map q = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro y ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
  have hM_map : M.map q = H₂.map q := by
    change (N ⊔ H₂).map q = H₂.map q
    rw [Subgroup.map_sup, hN_map_bot, bot_sup_eq]
  have hq_H₂_inj : Function.Injective (q.domRestrict H₂) := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, hx⟩ hx1
    have hxN : x ∈ N := (QuotientGroup.eq_one_iff x).mp hx1
    exact Subtype.ext (Subgroup.disjoint_def.mp hdisj hxN hx)
  have hH₂_map_card : Nat.card (H₂.map q) = p₂ ^ n₂ := by
    have hrange : (q.domRestrict H₂).range = H₂.map q := by
      ext y
      simp [Subgroup.mem_map]
    rw [← hrange]
    exact (Nat.card_congr (MonoidHom.ofInjective hq_H₂_inj).toEquiv.symm).trans hH₂_card
  have hM_card : Nat.card M = p₁ ^ (r * a) * p₂ ^ n₂ := by
    let f := q.domRestrict M
    have hker : f.ker = N.subgroupOf M := by
      ext ⟨x, hx⟩
      simp [f, q]
    have hrange : f.range = M.map q := by
      ext y
      simp [f, Subgroup.mem_map]
    have hker_card : Nat.card f.ker = Nat.card N := by
      rw [hker]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
    have hrange_card : Nat.card f.range = p₂ ^ n₂ := by
      rw [hrange, hM_map, hH₂_map_card]
    rw [← Subgroup.card_ker_mul_card_range f, hker_card, hrange_card, hN_card]
  have hG_solv : Group.IsSolvable M := by
    have : Group.IsSolvable (AffineGroup F) := isSolvable_affineGroup
    infer_instance
  have hG_dvd : p₁ ^ n₁ * p₂ ^ n₂ ∣ Nat.card M := by
    rw [hM_card]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow p₁ hn₁_lt.le) _
  have hG_pf : (Nat.card M).primeFactors = (p₁ ^ n₁ * p₂ ^ n₂).primeFactors := by
    have hp₁_ne0 : p₁ ^ n₁ ≠ 0 := pow_ne_zero _ hp₁.ne_zero
    have hp₁ra_ne0 : p₁ ^ (r * a) ≠ 0 := pow_ne_zero _ hp₁.ne_zero
    have hp₂_ne0 : p₂ ^ n₂ ≠ 0 := pow_ne_zero _ hp₂.ne_zero
    rw [hM_card, Nat.primeFactors_mul hp₁ra_ne0 hp₂_ne0, Nat.primeFactors_mul hp₁_ne0 hp₂_ne0,
      Nat.primeFactors_prime_pow hra_ne_zero hp₁, Nat.primeFactors_prime_pow (by omega) hp₁,
      Nat.primeFactors_prime_pow (by omega) hp₂]
  refine ⟨↥M, inferInstance, inferInstance, hG_solv, hG_dvd, hG_pf, ?_⟩
  rintro ⟨K₀, hK₀⟩
  let K : Subgroup (AffineGroup F) := K₀.map M.subtype
  have hK_card : Nat.card K = p₁ ^ n₁ * p₂ ^ n₂ :=
    (Nat.card_congr
      (K₀.equivMapOfInjective _ M.subtype_injective).toEquiv.symm).trans hK₀
  have hK_le : K ≤ M := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hN_frob : N.IsFrobeniusKernel :=
    Subgroup.isFrobeniusKernel_affineTranslationSubgroup F hF_ge_three
  have hcop_Nq₂ : Nat.Coprime (Nat.card N) (p₂ ^ n₂) := by
    rw [hN_card]
    exact ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow (r * a) n₂
  have hndvd_sub : ¬ p₂ ^ n₂ ∣ p₁ ^ n₁ - 1 := fun hdvd ↦ by
    have hmod : p₁ ^ n₁ ≡ 1 [MOD p₂ ^ n₂] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp₁.pos)).mpr hdvd |>.symm
    have hcast : ((p₁ ^ n₁ : ℕ) : ZMod (p₂ ^ n₂)) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact hmod
    have hu_pow : u ^ n₁ = 1 := Units.ext <| by
      simpa [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hcast
    exact hndvd (orderOf_dvd_iff_pow_eq_one.mpr hu_pow)
  have hQ_dvd : Nat.card (K ⧸ N.subgroupOf K) ∣ p₂ ^ n₂ := by
    let g := q.domRestrict K
    have hg_ker : g.ker = N.subgroupOf K := by
      ext ⟨x, hx⟩
      simp [g, q]
    have hg_range : g.range = K.map q := by
      ext y
      simp [g, Subgroup.mem_map]
    have hcard_Q : Nat.card (K ⧸ N.subgroupOf K) = Nat.card (K.map q) := by
      rw [← hg_ker, ← hg_range]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv
    have hle_H₂ : K.map q ≤ H₂.map q := by
      rw [← hM_map]
      exact Subgroup.map_mono hK_le
    rw [hcard_Q, ← hH₂_map_card]
    exact Subgroup.card_dvd_of_le hle_H₂
  have hcop_Q : Nat.Coprime (p₁ ^ n₁) (Nat.card (K ⧸ N.subgroupOf K)) :=
    (((Nat.coprime_primes hp₁ hp₂).mpr hne).pow n₁ n₂).coprime_dvd_right hQ_dvd
  exact not_exists_subgroup_card_mul_of_isFrobeniusKernel hN_frob
    (one_lt_pow₀ hp₁.one_lt (by omega)) hp₂n₂_gt_one hcop_Nq₂ hndvd_sub K hK_card hcop_Q

private lemma exists_finite_solvable_type0 {d : ℕ} (hd : 2 ≤ d) (hpow : ¬ IsPrimePow d) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Group.IsSolvable G ∧ d ∣ Nat.card G ∧
        (Nat.card G).primeFactors = d.primeFactors ∧
        ¬ ∃ H : Subgroup G, Nat.card H = d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd_ne0 : d ≠ 0 := by omega
    have hfac := Nat.prod_primeFactors_pow_factorization hd_ne0
    have hpf_ne0 : d.primeFactors.card ≠ 0 := fun h0 ↦ by
      rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hfac
      omega
    have hpf_ne1 : d.primeFactors.card ≠ 1 := fun h1 ↦ hpow <| by
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; simp)
      have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors (by rw [hp_eq]; simp)
      have hpos : 0 < d.factorization p := hp.factorization_pos_of_dvd hd_ne0 hp_dvd
      rw [hp_eq, Finset.prod_singleton] at hfac
      exact (isPrimePow_nat_iff d).mpr ⟨p, d.factorization p, hp, hpos, hfac.symm⟩
    by_cases hpf2 : d.primeFactors.card = 2
    · obtain ⟨p₁, p₂, hp₁₂, hp_eq⟩ := Finset.card_eq_two.mp hpf2
      have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; simp)
      have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; simp)
      let n₁ := d.factorization p₁
      let n₂ := d.factorization p₂
      have hn₁ : 1 ≤ n₁ := hp₁.factorization_pos_of_dvd hd_ne0
        (Nat.dvd_of_mem_primeFactors (by rw [hp_eq]; simp))
      have hn₂ : 1 ≤ n₂ := hp₂.factorization_pos_of_dvd hd_ne0
        (Nat.dvd_of_mem_primeFactors (by rw [hp_eq]; simp))
      have hd_eq : d = p₁ ^ n₁ * p₂ ^ n₂ := by
        nth_rw 1 [hfac]
        rw [hp_eq, Finset.prod_pair hp₁₂]
      have hcop₁₂ : Nat.Coprime p₁ (p₂ ^ n₂) :=
        ((Nat.coprime_primes hp₁ hp₂).mpr hp₁₂).pow_right n₂
      have hcop₂₁ : Nat.Coprime p₂ (p₁ ^ n₁) :=
        ((Nat.coprime_primes hp₂ hp₁).mpr hp₁₂.symm).pow_right n₁
      let u₁ := ZMod.unitOfCoprime p₁ hcop₁₂
      let u₂ := ZMod.unitOfCoprime p₂ hcop₂₁
      by_cases hndvd₁ : ¬ orderOf u₁ ∣ n₁
      · simpa [← hd_eq] using
          exists_finite_solvable_two_prime_pow_of_not_dvd hp₁ hp₂ hp₁₂ hn₁ hn₂ hcop₁₂ hndvd₁
      · have hdvd₁ : orderOf u₁ ∣ n₁ := not_not.mp hndvd₁
        have hndvd₂ : ¬ orderOf u₂ ∣ n₂ := fun hdvd₂ ↦ by
          have hp₂n₂_dvd : p₂ ^ n₂ ∣ p₁ ^ n₁ - 1 := by
            have hpow₁ : u₁ ^ n₁ = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd₁
            have hcast : ((p₁ ^ n₁ : ℕ) : ZMod (p₂ ^ n₂)) = 1 := by
              have hval := congrArg (Units.val : (ZMod (p₂ ^ n₂))ˣ → ZMod (p₂ ^ n₂)) hpow₁
              simpa [u₁, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hval
            have hmod : p₁ ^ n₁ ≡ 1 [MOD p₂ ^ n₂] := by
              rw [← ZMod.natCast_eq_natCast_iff]
              simpa using hcast
            exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp₁.pos)).mp hmod.symm
          have hp₁n₁_dvd : p₁ ^ n₁ ∣ p₂ ^ n₂ - 1 := by
            have hpow₂ : u₂ ^ n₂ = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd₂
            have hcast : ((p₂ ^ n₂ : ℕ) : ZMod (p₁ ^ n₁)) = 1 := by
              have hval := congrArg (Units.val : (ZMod (p₁ ^ n₁))ˣ → ZMod (p₁ ^ n₁)) hpow₂
              simpa [u₂, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using hval
            have hmod : p₂ ^ n₂ ≡ 1 [MOD p₁ ^ n₁] := by
              rw [← ZMod.natCast_eq_natCast_iff]
              simpa using hcast
            exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp₂.pos)).mp hmod.symm
          have hpos₁ : 0 < p₁ ^ n₁ - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp₁.one_lt (by omega))
          have hpos₂ : 0 < p₂ ^ n₂ - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp₂.one_lt (by omega))
          have hle₁ : p₂ ^ n₂ ≤ p₁ ^ n₁ - 1 := Nat.le_of_dvd hpos₁ hp₂n₂_dvd
          have hle₂ : p₁ ^ n₁ ≤ p₂ ^ n₂ - 1 := Nat.le_of_dvd hpos₂ hp₁n₁_dvd
          omega
        have hd_eq' : d = p₂ ^ n₂ * p₁ ^ n₁ := by rw [hd_eq, mul_comm]
        simpa [← hd_eq'] using
          exists_finite_solvable_two_prime_pow_of_not_dvd hp₂ hp₁ hp₁₂.symm hn₂ hn₁ hcop₂₁ hndvd₂
    · have hpf_ge3 : 3 ≤ d.primeFactors.card := by omega
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < d.primeFactors.card)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
      let n := d.factorization p
      have hn_pos : 1 ≤ n := hp.factorization_pos_of_dvd hd_ne0 hp_dvd
      let d' := ordCompl[p] d
      have hd_mul : p ^ n * d' = d := Nat.ordProj_mul_ordCompl_eq_self d p
      have hcop : Nat.Coprime d' (p ^ n) := ((Nat.coprime_ordCompl hp hd_ne0).pow_left n).symm
      have hd'_ne0 : d' ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hd_mul
        omega
      have hpn_gt1 : 1 < p ^ n := one_lt_pow₀ hp.one_lt (by omega)
      have hd'_lt : d' < d := by
        calc
          d' = 1 * d' := (one_mul d').symm
          _ < p ^ n * d' := Nat.mul_lt_mul_of_pos_right hpn_gt1 (Nat.pos_of_ne_zero hd'_ne0)
          _ = d := hd_mul
      have hpf_d' : d'.primeFactors = d.primeFactors.erase p := by
        have hndvd_p : ¬ p ∣ d' := Nat.not_dvd_ordCompl hp hd_ne0
        have hp_not_mem : p ∉ d'.primeFactors := fun hm ↦ hndvd_p (Nat.dvd_of_mem_primeFactors hm)
        have hm_pf : d.primeFactors = insert p d'.primeFactors := by
          rw [← hd_mul, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hd'_ne0,
            Nat.primeFactors_prime_pow (by omega) hp, Finset.singleton_union]
        rw [hm_pf, Finset.erase_insert hp_not_mem]
      have hpf_card_d' : 2 ≤ d'.primeFactors.card := by
        rw [hpf_d', Finset.card_erase_of_mem hp_mem]
        omega
      have hd'_ge2 : 2 ≤ d' := by
        by_contra hlt
        have hd'_pos : 0 < d' := Nat.pos_of_ne_zero hd'_ne0
        have hd'1 : d' = 1 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hlt)) hd'_pos
        rw [hd'1, Nat.primeFactors_one, Finset.card_empty] at hpf_card_d'
        omega
      have hpow' : ¬ IsPrimePow d' := fun hpp ↦ by
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨q, k, hq, hk, hqk⟩ := hpp
        rw [← hqk, Nat.primeFactors_prime_pow hk.ne' hq, Finset.card_singleton] at hpf_card_d'
        omega
      obtain ⟨G₁, _, _, hG₁_solv, hd'_dvd, hpf₁, hno_sub₁⟩ := ih d' hd'_lt hd'_ge2 hpow'
      have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let G := G₁ × Multiplicative (ZMod (p ^ n))
      have hG_solv : Group.IsSolvable G := isSolvable_prod_iff.mpr ⟨hG₁_solv, inferInstance⟩
      have hG_card : Nat.card G = Nat.card G₁ * p ^ n := by
        rw [Nat.card_prod, natCard_multiplicative_zmod]
      have hd_dvd_G : d ∣ Nat.card G := by
        rw [hG_card, ← hd_mul, mul_comm (p ^ n) d']
        exact mul_dvd_mul_right hd'_dvd _
      have hG_pf : (Nat.card G).primeFactors = d.primeFactors := by
        rw [hG_card, Nat.primeFactors_mul Nat.card_pos.ne' (pow_ne_zero _ hp.ne_zero), hpf₁,
          Nat.primeFactors_prime_pow (by omega) hp, hpf_d', Finset.union_singleton,
          Finset.insert_erase hp_mem]
      refine ⟨G, inferInstance, inferInstance, hG_solv, hd_dvd_G, hG_pf, ?_⟩
      rintro ⟨H, hH⟩
      rw [← hd_mul, mul_comm (p ^ n) d'] at hH
      exact hno_sub₁ (exists_subgroup_card_of_prod_zmod_coprime hcop hd'_ne0 H hH)

/-- For every integer $d \ge 2$ that is not a prime power, there exists a finite solvable group $G$
such that $d \mid |G|$, $\pi(G) = \pi(d)$, and $G$ has no subgroup of order $d$. -/
theorem exists_finite_solvable_not_exists_subgroup_card.{u} {d : ℕ} (hd : 2 ≤ d)
    (hpow : ¬ IsPrimePow d) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G),
      Group.IsSolvable G ∧ d ∣ Nat.card G ∧
        (Nat.card G).primeFactors = d.primeFactors ∧
        ¬ ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨G₀, _, _, hsolv, hdvd, hpf, hno⟩ := exists_finite_solvable_type0 hd hpow
  let e : ULift.{u} G₀ ≃* G₀ := MulEquiv.ulift
  have hcard : Nat.card (ULift.{u} G₀) = Nat.card G₀ := Nat.card_congr Equiv.ulift
  refine ⟨ULift.{u} G₀, inferInstance, inferInstance, e.isSolvable_congr.mpr hsolv,
    hcard.symm ▸ hdvd, hcard.symm ▸ hpf, ?_⟩
  rintro ⟨H, hH⟩
  exact hno ⟨H.map e.toMonoidHom,
    (Nat.card_congr (H.equivMapOfInjective e.toMonoidHom e.injective).toEquiv.symm).trans hH⟩

/-! ### 5. Concrete Order-360 Witness AGL(1, 9) × C₅ -/

/-- The multiplicative order of $3$ modulo $4$ equals $2$, which does not divide $1$. -/
theorem orderOf_three_zmod_four :
    orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 4)) = 2 ∧ ¬ 2 ∣ 1 := by
  refine ⟨?_, by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

section GaloisFieldThreeTwo

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma primeFactors_two_three_five_pow {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : (2 ^ a * (3 ^ b * 5 ^ c)).primeFactors = {2, 3, 5} := by
  have hbc : 3 ^ b * 5 ^ c ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  rw [Nat.primeFactors_mul (pow_ne_zero _ (by decide)) hbc,
    Nat.primeFactors_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
    Nat.primeFactors_prime_pow ha Nat.prime_two,
    Nat.primeFactors_prime_pow hb Nat.prime_three,
    Nat.primeFactors_prime_pow hc (by decide : Nat.Prime 5)]
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

/-- $\mathrm{AGL}(1, 9) \times C_5$ is a finite solvable group of order $360$ divisible by $60$,
with prime factors $\{2, 3, 5\} = \pi(60)$, and no subgroup of order $60$. -/
theorem not_exists_subgroup_card_sixty_affineGroup_galoisField_three_two_prod_zmod_five :
    Group.IsSolvable (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5)) ∧
      Nat.card (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5)) = 360 ∧
      60 ∣ Nat.card (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5)) ∧
      (Nat.card (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5))).primeFactors =
        (60 : ℕ).primeFactors ∧
      ¬ ∃ H : Subgroup (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5)),
        Nat.card H = 60 := by
  have hSolv_aff : Group.IsSolvable (AffineGroup (GaloisField 3 2)) := isSolvable_affineGroup
  have hSolv : Group.IsSolvable (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5)) :=
    isSolvable_prod_iff.mpr ⟨hSolv_aff, inferInstance⟩
  have hcard5 : Nat.card (Multiplicative (ZMod 5)) = 5 := natCard_multiplicative_zmod 5
  have hcard_prod : Nat.card (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5)) = 360 := by
    rw [Nat.card_prod, Group.card_affineGroup_galoisField_three_two, hcard5]
  have hdvd : 60 ∣ Nat.card (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5)) := by
    rw [hcard_prod]
    decide
  have hpf : (Nat.card (AffineGroup (GaloisField 3 2) × Multiplicative (ZMod 5))).primeFactors =
      (60 : ℕ).primeFactors := by
    rw [hcard_prod, show (360 : ℕ) = 2 ^ 3 * (3 ^ 2 * 5 ^ 1) by norm_num,
      show (60 : ℕ) = 2 ^ 2 * (3 ^ 1 * 5 ^ 1) by norm_num,
      primeFactors_two_three_five_pow (by decide) (by decide) (by decide),
      primeFactors_two_three_five_pow (by decide) (by decide) (by decide)]
  refine ⟨hSolv, hcard_prod, hdvd, hpf, ?_⟩
  rintro ⟨H, hH⟩
  obtain ⟨K, hK⟩ := exists_subgroup_card_of_prod_zmod_coprime (by decide : Nat.Coprime 12 5)
    (by decide : 12 ≠ 0) H (by simpa using hH)
  let N := affineTranslationSubgroup (GaloisField 3 2)
  have hN_frob : N.IsFrobeniusKernel :=
    Subgroup.isFrobeniusKernel_affineTranslationSubgroup_galoisField_three_two
  have hN_card : Nat.card N = 9 := Subgroup.card_affineTranslationSubgroup_galoisField_three_two
  have hN_idx : N.index = 8 := by
    have hmul := N.card_mul_index
    rw [hN_card, Group.card_affineGroup_galoisField_three_two] at hmul
    omega
  have hQ_dvd : Nat.card (K ⧸ N.subgroupOf K) ∣ 8 := by
    let q := QuotientGroup.mk' N
    let g := q.domRestrict K
    have hg_ker : g.ker = N.subgroupOf K := by
      ext ⟨x, hx⟩
      simp [g, q]
    have hcard_Q : Nat.card (K ⧸ N.subgroupOf K) = Nat.card g.range := by
      rw [← hg_ker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv
    rw [hcard_Q, ← hN_idx, N.index_eq_card]
    exact Subgroup.card_subgroup_dvd_card g.range
  have hcop_Q : Nat.Coprime 3 (Nat.card (K ⧸ N.subgroupOf K)) :=
    (by decide : Nat.Coprime 3 8).coprime_dvd_right hQ_dvd
  exact not_exists_subgroup_card_mul_of_isFrobeniusKernel hN_frob
    (by decide : 1 < 3) (by decide : 1 < 4)
    (hN_card ▸ by decide : Nat.Coprime (Nat.card N) 4) (by decide : ¬ 4 ∣ 3 - 1)
    K (hK.trans (by decide : 12 = 3 * 4)) hcop_Q

end GaloisFieldThreeTwo

end Papers.arxiv_2403_05774
