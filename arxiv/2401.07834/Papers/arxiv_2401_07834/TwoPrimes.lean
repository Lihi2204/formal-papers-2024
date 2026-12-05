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

public import PaperLib.GroupTheory.Holomorph.Basic
public import PaperLib.GroupTheory.PGroup.CoprimeCritical
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2401_07834.TwoPrimesConverse

import Mathlib.GroupTheory.Transfer
import Papers.arxiv_2401_07834.TwoPrimesPartI

/-!
# Section 3 Classification: Theorem C and Concrete Family Witnesses

This module proves Theorem C of Simon R. Blackburn, William Cocke,
Andrew Misseldine, and Geetha Venkataraman, *Exponent-Critical Groups* (`arXiv:2401.07834`),
classifying all non-abelian finite exponent-critical groups whose order is divisible by exactly
two distinct primes into Families (i)–(iv), and exhibits concrete non-vacuity witnesses for all
four families. Part I ($P$ normal) is proved in `Papers.arxiv_2401_07834.TwoPrimesPartI`.

## Main declarations

* `Papers.arxiv_2401_07834.twoPrimes_classification_of_no_pWitness`: forward direction of
  Theorem C when `G` admits no $p$-witness (combining Part I from `TwoPrimesPartI` with Part II:
  non-normal Sylow $p$-subgroup via Burnside's normal $p$-complement theorem and Hall's theorem on
  minimal coprime automorphism actions).
* `Papers.arxiv_2401_07834.twoPrimes_iff_families`: full equivalence between absence of a
  $p$-witness and membership in Families (i)–(iv).
* `Papers.arxiv_2401_07834.twoPrimes_classification`,
  `Papers.arxiv_2401_07834.isExponentCritical_twoPrimes_iff`: full Theorem C allowing the
  primes $p$ and $q$ to be swapped.
* `Papers.arxiv_2401_07834.familyIIIWitnessAction`,
  `Papers.arxiv_2401_07834.isTwoPrimeFamilyI_witness`,
  `Papers.arxiv_2401_07834.isTwoPrimeFamilyII_witness`,
  `Papers.arxiv_2401_07834.isTwoPrimeFamilyIII_witness`,
  `Papers.arxiv_2401_07834.isTwoPrimeFamilyIV_witness`: concrete finite non-abelian witnesses
  for all four families.

## Source correspondence

* `main.tex` (`arXiv:2401.07834`):
  * Theorem C (`\label{prevthm:2primes}`, lines 77–85; proof lines 206–247):
    `twoPrimes_classification_of_no_pWitness`, `twoPrimes_iff_families`,
    `twoPrimes_classification`, `isExponentCritical_twoPrimes_iff`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open PaperLib
open scoped IsMulCommutative

/-! ### 1. Theorem C — Part II ($P$ Not Normal) and Main Theorem Statements -/

section PartIIAndMain

private lemma closure_maxOrder_eq_top_of_isPGroup_comm {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] [IsMulCommutative P] (hP : IsPGroup p P) :
    Subgroup.closure {x : P | orderOf x = Monoid.exponent P} = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ Group.exponent_dvd_nat_card)
  obtain ⟨a, ha_ord⟩ := exists_orderOf_eq_exponent_of_isPGroup hp hP
  let S : Subgroup P := Subgroup.closure {x : P | orderOf x = Monoid.exponent P}
  refine eq_top_iff.mpr fun b _ ↦ ?_
  by_cases hbm : orderOf b = Monoid.exponent P
  · exact Subgroup.subset_closure hbm
  · have hm_pos : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm
      exact hbm ((Nat.dvd_one.mp (hm ▸ Monoid.order_dvd_exponent b)).trans hm.symm)
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ Monoid.order_dvd_exponent b)
    have hr_lt : r ≤ m - 1 := by
      have hne : r ≠ m := fun h ↦ hbm (hr.trans (by rw [h, hm]))
      omega
    have hb_pow : b ^ (p ^ (m - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hr ▸ pow_dvd_pow p hr_lt)
    have hab_ord : orderOf (a * b) = Monoid.exponent P := by
      obtain ⟨s, hs_le, hs⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ Monoid.order_dvd_exponent (a * b))
      have hsm : s = m := by
        by_contra hne
        have hpow : (a * b) ^ (p ^ (m - 1)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hs ▸ pow_dvd_pow p (by omega))
        rw [mul_pow, hb_pow, mul_one] at hpow
        have hdvd : p ^ m ∣ p ^ (m - 1) := by
          rw [← hm, ← ha_ord]; exact orderOf_dvd_of_pow_eq_one hpow
        have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
        omega
      exact hs.trans (by rw [hsm, hm])
    have ha_mem : a ∈ S := Subgroup.subset_closure ha_ord
    have hab_mem : a * b ∈ S := Subgroup.subset_closure hab_ord
    simpa only [inv_mul_cancel_left] using S.mul_mem (S.inv_mem ha_mem) hab_mem

private lemma twoPrimes_partII_not_normal {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hpf : (Nat.card G).primeFactors = {p, q})
    (hno : ¬ ∃ H : Subgroup G, IsPWitness G p H)
    {P : Sylow p G} (hP_not_norm : ¬ (P : Subgroup G).Normal) (hP_comm : IsMulCommutative P) :
    IsTwoPrimeFamilyIV p q G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hN_lt : Subgroup.normalizer ((P : Subgroup G) : Set G) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hP_not_norm (Subgroup.normalizer_eq_top_iff.mp htop)
  have hN_ab : IsMulCommutative ↥(Subgroup.normalizer (P : Subgroup G)) :=
    isMulCommutative_of_no_pWitness_of_sylow_le hno P hN_lt Subgroup.le_normalizer
  have hN_le_C : Subgroup.normalizer (P : Subgroup G) ≤ Subgroup.centralizer (P : Set G) :=
    fun g hg ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦ congrArg Subtype.val
      (hN_ab.is_comm.comm ⟨x, Subgroup.le_normalizer hx⟩ ⟨g, hg⟩)
  -- Burnside's normal p-complement theorem.
  let Q₀ : Subgroup G := (MonoidHom.transferSylow P hN_le_C).ker
  have hQ₀_comp : Q₀.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hN_le_C
  obtain ⟨Q_any⟩ := (inferInstance : Nonempty (Sylow q G))
  obtain ⟨hPQ_card, hPQ_cop, _, _, _⟩ :=
    twoPrimes_sylow_card_mul_and_isComplement' hp hq hpq hpf P Q_any
  have hQ₀_card : Nat.card Q₀ = Nat.card Q_any := by
    have h1 := hQ₀_comp.card_mul_card
    rw [mul_comm] at hPQ_card
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans hPQ_card.symm)
  have hQ₀_p : IsPGroup q Q₀ := by
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp Q_any.isPGroup
    exact IsPGroup.of_card (n := b) (hQ₀_card.trans hb)
  have hQ₀_idx : ¬ q ∣ Q₀.index := by
    have hidx : Q₀.index = Nat.card P := hQ₀_comp.card_right.symm
    rw [hidx]
    exact hq.coprime_iff_not_dvd.mp (by
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
      rw [ha]
      exact (hq.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_right a)
  let Q : Sylow q G := hQ₀_p.toSylow hQ₀_idx
  have hQ_eq : (Q : Subgroup G) = Q₀ := IsPGroup.toSylow_coe hQ₀_p hQ₀_idx
  have hQ_norm : (Q : Subgroup G).Normal := hQ_eq ▸ MonoidHom.normal_ker _
  have hQP_comp : (Q : Subgroup G).IsComplement' (P : Subgroup G) := hQ_eq ▸ hQ₀_comp
  have hQP_disj : Disjoint (Q : Subgroup G) (P : Subgroup G) :=
    (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hQP_comp).2
  have hQP_top : (Q : Subgroup G) ⊔ (P : Subgroup G) = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hQP_comp.existsUnique g
    exact (show a * b = g from hab) ▸ Subgroup.mul_mem_sup ha hb
  -- P cannot centralize Q (else P would be normal).
  have hP_ncent : ¬ (P : Subgroup G) ≤ Subgroup.centralizer (Q : Set G) := by
    intro hle
    apply hP_not_norm
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hQP_comp.existsUnique g
    have hab' : a * b = g := hab
    have hcomm : a * (b * x * b⁻¹) = (b * x * b⁻¹) * a :=
      (Subgroup.mem_centralizer_iff.mp (hle (P.mul_mem (P.mul_mem hb hx) (P.inv_mem hb))) a ha)
    have hconj : g * x * g⁻¹ = b * x * b⁻¹ := by
      calc g * x * g⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by rw [← hab']; group
        _ = (b * x * b⁻¹) * a * a⁻¹ := by rw [hcomm]
        _ = b * x * b⁻¹ := mul_inv_cancel_right _ _
    rw [hconj]
    exact P.mul_mem (P.mul_mem hb hx) (P.inv_mem hb)
  -- P must be cyclic.
  have hP_cyc : IsCyclic P := by
    by_contra hP_ncyc
    have hmax_cent : ∀ x : P, orderOf x = Monoid.exponent P →
        (x : G) ∈ Subgroup.centralizer (Q : Set G) := by
      intro x hx_ord
      have hzx_lt : Subgroup.zpowers x < ⊤ := lt_of_le_of_ne le_top fun htop ↦
        hP_ncyc ⟨x, fun y ↦ Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top y)⟩
      let Z : Subgroup G := Subgroup.zpowers (x : G)
      have hZ_le_P : Z ≤ (P : Subgroup G) := Subgroup.zpowers_le.mpr x.2
      have hZ_card_lt : Nat.card Z < Nat.card P := by
        have h1 : Nat.card Z = Nat.card (Subgroup.zpowers x) := by
          rw [Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_coe]
        rw [h1]
        exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
          fun heq ↦ hzx_lt.ne (Subgroup.eq_top_of_card_eq _ heq)
      let H : Subgroup G := (Q : Subgroup G) ⊔ Z
      have hH_card : Nat.card H = Nat.card Q * Nat.card Z :=
        card_sup_eq_mul_of_norm_disjoint
          (fun _ _ ↦ (Subgroup.normalizer_eq_top_iff.mpr hQ_norm) ▸ Subgroup.mem_top _)
          (hQP_disj.mono_right hZ_le_P)
      have hH_lt : H < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
        have h1 : Nat.card H = Nat.card G := by rw [htop, Subgroup.card_top]
        rw [hH_card, ← hQP_comp.card_mul_card] at h1
        exact hZ_card_lt.ne (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1)
      have hH_ab : IsMulCommutative H := by
        by_contra hH_nc
        have hx_dvd : ordProj[p] (Monoid.exponent G) ∣ orderOf (x : G) := by
          rw [ordProj_exponent_eq_exponent_sylow hp P, Subgroup.orderOf_coe, hx_ord]
        exact hno ⟨H, isPWitness_of_exists_ordProj_dvd_orderOf hH_nc hH_lt
          ⟨(x : G), Subgroup.mem_sup_right (Subgroup.mem_zpowers _), hx_dvd⟩⟩
      exact Subgroup.mem_centralizer_iff.mpr fun a haQ ↦ congrArg Subtype.val
        (hH_ab.is_comm.comm ⟨a, Subgroup.mem_sup_left haQ⟩
          ⟨x.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩)
    apply hP_ncent
    intro g hgP
    have : IsMulCommutative ↥(P : Subgroup G) := hP_comm
    have hle : Subgroup.closure
        {x : ↥(P : Subgroup G) | orderOf x = Monoid.exponent ↥(P : Subgroup G)} ≤
        (Subgroup.centralizer (Q : Set G)).subgroupOf (P : Subgroup G) :=
      (Subgroup.closure_le _).mpr fun x hx ↦ hmax_cent x hx
    have htop_cl : Subgroup.closure
        {x : ↥(P : Subgroup G) | orderOf x = Monoid.exponent ↥(P : Subgroup G)} = ⊤ :=
      closure_maxOrder_eq_top_of_isPGroup_comm hp P.isPGroup
    rw [htop_cl] at hle
    exact hle (Subgroup.mem_top (⟨g, hgP⟩ : ↥(P : Subgroup G)))
  -- Apply Hall's theorem (CoprimeCritical) to the conjugation action of P on Q.
  have hcop_Pq : Nat.Coprime (Nat.card P) q := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
    rw [ha]
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow_left a
  have hproper : ∀ K : Subgroup Q, K < ⊤ →
      K.IsAutInvariant (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)) →
      K.IsAutCentralized (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)) := by
    intro K hK_lt hK_inv
    let K' : Subgroup G := K.map (Q : Subgroup G).subtype
    have hK'_le_Q : K' ≤ (Q : Subgroup G) := by rintro _ ⟨a, -, rfl⟩; exact a.2
    have hP_norm_K' : (P : Subgroup G) ≤ Subgroup.normalizer (K' : Set G) := fun b hbP ↦
      Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨by
        rintro ⟨a, haK, rfl⟩
        exact ⟨Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G) ⟨b, hbP⟩ a,
          hK_inv.apply_mem ⟨b, hbP⟩ haK,
          Subgroup.coe_conjNormalHom_apply (Q : Subgroup G) (P : Subgroup G) ⟨b, hbP⟩ a⟩, by
        rintro ⟨a, haK, hag⟩
        refine ⟨(Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G) ⟨b, hbP⟩).symm a,
          hK_inv.symm_apply_mem ⟨b, hbP⟩ haK, ?_⟩
        have h1 := congrArg Subtype.val
          ((Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G) ⟨b, hbP⟩).apply_symm_apply a)
        rw [Subgroup.coe_conjNormalHom_apply] at h1
        have ha_eq : (a : G) = b * g * b⁻¹ := hag
        rw [ha_eq] at h1
        exact mul_left_cancel (mul_right_cancel h1)⟩
    let H : Subgroup G := K' ⊔ (P : Subgroup G)
    have hH_lt : H < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hK_lt.ne <| by
      have h1 : Nat.card H = Nat.card K' * Nat.card (P : Subgroup G) :=
        card_sup_eq_mul_of_norm_disjoint hP_norm_K' (hQP_disj.mono_left hK'_le_Q)
      rw [htop, Subgroup.card_top, ← hQP_comp.card_mul_card] at h1
      have heq : Nat.card K' = Nat.card Q := Nat.eq_of_mul_eq_mul_right Nat.card_pos h1.symm
      have he1 : Nat.card K' = Nat.card K :=
        Nat.card_congr (Subgroup.equivMapOfInjective K (Q : Subgroup G).subtype
          (Q : Subgroup G).subtype_injective).symm.toEquiv
      exact Subgroup.eq_top_of_card_eq K (he1.symm.trans heq)
    have hH_ab : IsMulCommutative H :=
      isMulCommutative_of_no_pWitness_of_sylow_le hno P hH_lt le_sup_right
    exact Subgroup.isAutCentralized_iff.mpr fun b a haK ↦ Subtype.ext <| by
      rw [Subgroup.coe_conjNormalHom_apply]
      have hcomm : (b : G) * (a : G) = (a : G) * (b : G) := congrArg Subtype.val
        (hH_ab.is_comm.comm ⟨b.1, Subgroup.mem_sup_right b.2⟩
          ⟨a.1, Subgroup.mem_sup_left ⟨a, haK, rfl⟩⟩)
      rw [hcomm, mul_inv_cancel_right]
  obtain ⟨hQ_spec, _, hcomm_cent, hirr⟩ :=
    Q.isPGroup.isSpecialPGroup_and_irreducible_of_coprime_conjNormalHom_centralizes_proper
      hq hcop_Pq hP_ncent hproper
  exact isTwoPrimeFamilyIV_iff.mpr
    ⟨hnc, P, Q, hQ_norm, hP_not_norm, hQP_comp, hP_cyc, hQ_spec, hcomm_cent, hirr⟩

/-- **Theorem C (forward direction with fixed prime `p`)**: every
finite non-abelian group of order divisible by exactly two distinct primes `p` and `q` that has
no $p$-witness belongs to one of Families (i)–(iv). -/
theorem twoPrimes_classification_of_no_pWitness {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hpf : (Nat.card G).primeFactors = {p, q})
    (hno : ¬ ∃ H : Subgroup G, IsPWitness G p H) :
    IsTwoPrimeFamilyI p q G ∨ IsTwoPrimeFamilyII p q G ∨
      IsTwoPrimeFamilyIII p q G ∨ IsTwoPrimeFamilyIV p q G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  obtain ⟨hPQ_card, _, hcomp, hP_gt1, hQ_gt1⟩ :=
    twoPrimes_sylow_card_mul_and_isComplement' hp hq hpq hpf P Q
  have hP_lt : (P : Subgroup G) < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have hcardP : Nat.card P = Nat.card G := by rw [htop, Subgroup.card_top]
    rw [hcardP] at hPQ_card
    have h1 : Nat.card Q = 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G)) (hPQ_card.trans (mul_one _).symm)
    omega
  have hP_comm : IsMulCommutative P :=
    isMulCommutative_of_no_pWitness_of_sylow_le hno P hP_lt le_rfl
  by_cases hP_norm : (P : Subgroup G).Normal
  · by_cases hQ_norm : (Q : Subgroup G).Normal
    · exact Or.inl (twoPrimes_partI_normal_complement hp hnc hno hP_comm hcomp)
    · rcases twoPrimes_partI_nonnormal_complement hp hq hpq hnc hno hQ_norm hP_comm hcomp hP_gt1
        with hII | hIII
      · exact Or.inr (Or.inl hII)
      · exact Or.inr (Or.inr (Or.inl hIII))
  · exact Or.inr (Or.inr (Or.inr
      (twoPrimes_partII_not_normal hp hq hpq hnc hpf hno hP_norm hP_comm)))

/-- **Theorem C (iff form for fixed prime `p`)**: a finite non-abelian group whose order has
prime factors `{p, q}` (`p ≠ q`) has no $p$-witness iff it belongs to Families (i)–(iv). -/
theorem twoPrimes_iff_families {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hpf : (Nat.card G).primeFactors = {p, q}) :
    (¬ ∃ H : Subgroup G, IsPWitness G p H) ↔
      IsTwoPrimeFamilyI p q G ∨ IsTwoPrimeFamilyII p q G ∨
        IsTwoPrimeFamilyIII p q G ∨ IsTwoPrimeFamilyIV p q G := by
  refine ⟨twoPrimes_classification_of_no_pWitness hp hq hpq hnc hpf, fun hfam ⟨H, hW⟩ ↦ ?_⟩
  rcases hfam with hI | hII | hIII | hIV
  · exact no_pWitness_of_isTwoPrimeFamilyI hp hq hpq hI H hW
  · exact no_pWitness_of_isTwoPrimeFamilyII hp hq hpq hII H hW
  · exact no_pWitness_of_isTwoPrimeFamilyIII hp hq hpq hIII H hW
  · exact no_pWitness_of_isTwoPrimeFamilyIV hp hq hpq hIV H hW

/-- **Theorem C**: a non-abelian finite exponent-critical group whose
order is divisible by exactly two distinct primes `p` and `q` has either no $p$-witness and lies
in Families (i)–(iv) for `(p, q)`, or no $q$-witness and lies in Families (i)–(iv) for `(q, p)`. -/
theorem twoPrimes_classification {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hpf : (Nat.card G).primeFactors = {p, q})
    (hcrit : IsExponentCritical G) :
    ((¬ ∃ H : Subgroup G, IsPWitness G p H) ∧
      (IsTwoPrimeFamilyI p q G ∨ IsTwoPrimeFamilyII p q G ∨
        IsTwoPrimeFamilyIII p q G ∨ IsTwoPrimeFamilyIV p q G)) ∨
    ((¬ ∃ H : Subgroup G, IsPWitness G q H) ∧
      (IsTwoPrimeFamilyI q p G ∨ IsTwoPrimeFamilyII q p G ∨
        IsTwoPrimeFamilyIII q p G ∨ IsTwoPrimeFamilyIV q p G)) := by
  obtain ⟨r, hr, hrdvd, hno⟩ := isExponentCritical_iff_exists_prime_no_pWitness.mp hcrit
  have hrmem : r ∈ ({p, q} : Finset ℕ) :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨hr, hrdvd, Nat.card_pos.ne'⟩
  rcases Finset.mem_insert.mp hrmem with rfl | hqeq
  · exact Or.inl ⟨hno, twoPrimes_classification_of_no_pWitness hp hq hpq hnc hpf hno⟩
  · have hrq : r = q := Finset.mem_singleton.mp hqeq
    rw [hrq] at hno
    have hpf' : (Nat.card G).primeFactors = {q, p} := hpf.trans (Finset.pair_comm p q)
    exact Or.inr ⟨hno, twoPrimes_classification_of_no_pWitness hq hp hpq.symm hnc hpf' hno⟩

/-- Full equivalence form of **Theorem C**: a finite non-abelian group with
`(Nat.card G).primeFactors = {p, q}` (`p ≠ q`) is exponent-critical iff it belongs to Families
(i)–(iv) for `(p, q)` or `(q, p)`. -/
theorem isExponentCritical_twoPrimes_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hpf : (Nat.card G).primeFactors = {p, q}) :
    IsExponentCritical G ↔
      (IsTwoPrimeFamilyI p q G ∨ IsTwoPrimeFamilyII p q G ∨
        IsTwoPrimeFamilyIII p q G ∨ IsTwoPrimeFamilyIV p q G) ∨
      (IsTwoPrimeFamilyI q p G ∨ IsTwoPrimeFamilyII q p G ∨
        IsTwoPrimeFamilyIII q p G ∨ IsTwoPrimeFamilyIV q p G) := by
  constructor
  · intro hcrit
    rcases twoPrimes_classification hp hq hpq hnc hpf hcrit with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro ((h | h | h | h) | (h | h | h | h))
    · exact isExponentCritical_of_isTwoPrimeFamilyI hp hq hpq h
    · exact isExponentCritical_of_isTwoPrimeFamilyII hp hq hpq h
    · exact isExponentCritical_of_isTwoPrimeFamilyIII hp hq hpq h
    · exact isExponentCritical_of_isTwoPrimeFamilyIV hp hq hpq h
    · exact isExponentCritical_of_isTwoPrimeFamilyI hq hp hpq.symm h
    · exact isExponentCritical_of_isTwoPrimeFamilyII hq hp hpq.symm h
    · exact isExponentCritical_of_isTwoPrimeFamilyIII hq hp hpq.symm h
    · exact isExponentCritical_of_isTwoPrimeFamilyIV hq hp hpq.symm h

end PartIIAndMain

/-! ### 2. Concrete Intended-Domain Witnesses for All Four Families -/

section Witnesses

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

private lemma mulEquivRangeOfInjective_coe {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (a : A) :
    (mulEquivRangeOfInjective f hf a : B) = f a := rfl

private lemma kleinFourOrderThreeAction_one_ne :
    Group.kleinFourOrderThreeAction (Multiplicative.ofAdd (1 : ZMod 3))
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ≠
      Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) := by
  rw [Group.kleinFourOrderThreeAction_apply, toAdd_ofAdd, ZMod.val_one, pow_one,
    congrFun Group.kleinFourOrderThreeAut_def]
  decide

private lemma kleinFourOrderThreeAction_ne_one_of_ne_one {c : Multiplicative (ZMod 3)}
    (hc : c ≠ 1) : Group.kleinFourOrderThreeAction c ≠ 1 := by
  have hc_cases : ∀ x : Multiplicative (ZMod 3),
      x = 1 ∨ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 2 := by decide
  intro h1
  have h2 := DFunLike.congr_fun h1 (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  simp only [MulAut.one_apply] at h2
  rcases hc_cases c with rfl | rfl | rfl
  · exact hc rfl
  · exact kleinFourOrderThreeAction_one_ne h2
  · rw [Group.kleinFourOrderThreeAction_apply, toAdd_ofAdd,
      show (2 : ZMod 3).val = 2 from rfl, pow_two, MulAut.mul_apply,
      congrFun Group.kleinFourOrderThreeAut_def, congrFun Group.kleinFourOrderThreeAut_def] at h2
    revert h2; decide

private lemma semidirectProduct_sylow_setup {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {N H : Type*} [Group N] [Finite N] [Group H] [Finite H]
    (φ : H →* MulAut N) (hN : IsPGroup p N) (hH : IsPGroup q H) :
    ∃ (P : Sylow p (N ⋊[φ] H)) (Q : Sylow q (N ⋊[φ] H))
      (eN : N ≃* P) (eH : H ≃* Q) (_ : (P : Subgroup (N ⋊[φ] H)).Normal),
      (P : Subgroup (N ⋊[φ] H)) = (SemidirectProduct.inl : N →* N ⋊[φ] H).range ∧
      (Q : Subgroup (N ⋊[φ] H)) = (SemidirectProduct.inr : H →* N ⋊[φ] H).range ∧
      (P : Subgroup (N ⋊[φ] H)).IsComplement' (Q : Subgroup (N ⋊[φ] H)) ∧
      (∀ (h : H) (n : N),
        Subgroup.conjNormalHom (P : Subgroup (N ⋊[φ] H)) (Q : Subgroup (N ⋊[φ] H)) (eH h) (eN n) =
          eN (φ h n)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let P₀ : Subgroup (N ⋊[φ] H) := (SemidirectProduct.inl : N →* N ⋊[φ] H).range
  let Q₀ : Subgroup (N ⋊[φ] H) := (SemidirectProduct.inr : H →* N ⋊[φ] H).range
  have hP₀_norm : P₀.Normal := by
    rw [show P₀ = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    exact MonoidHom.normal_ker _
  let eN₀ : N ≃* P₀ :=
    mulEquivRangeOfInjective SemidirectProduct.inl SemidirectProduct.inl_injective
  let eH₀ : H ≃* Q₀ :=
    mulEquivRangeOfInjective SemidirectProduct.inr SemidirectProduct.inr_injective
  have hP₀_p : IsPGroup p P₀ := hN.of_equiv eN₀
  have hQ₀_q : IsPGroup q Q₀ := hH.of_equiv eH₀
  have hcardP₀ : Nat.card P₀ = Nat.card N := Nat.card_congr eN₀.symm.toEquiv
  have hcardQ₀ : Nat.card Q₀ = Nat.card H := Nat.card_congr eH₀.symm.toEquiv
  have hcomp₀ : P₀.IsComplement' Q₀ := by
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [hcardP₀, hcardQ₀, SemidirectProduct.card]
    · rw [Subgroup.disjoint_def]
      rintro g ⟨n, rfl⟩ ⟨h, hh⟩
      have h1 := congrArg SemidirectProduct.left hh
      simp only [SemidirectProduct.left_inr, SemidirectProduct.left_inl] at h1
      rw [← h1, map_one]
  have hP₀_idx : ¬ p ∣ P₀.index := by
    rw [← hcomp₀.card_right, show Nat.card (Q₀ : Set (N ⋊[φ] H)) = Nat.card Q₀ from rfl, hcardQ₀]
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hH
    rw [hb]
    exact hp.coprime_iff_not_dvd.mp
      ((hp.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow_right b)
  have hQ₀_idx : ¬ q ∣ Q₀.index := by
    rw [← hcomp₀.card_left, show Nat.card (P₀ : Set (N ⋊[φ] H)) = Nat.card P₀ from rfl, hcardP₀]
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN
    rw [ha]
    exact hq.coprime_iff_not_dvd.mp
      ((hq.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_right a)
  let P : Sylow p (N ⋊[φ] H) := hP₀_p.toSylow hP₀_idx
  let Q : Sylow q (N ⋊[φ] H) := hQ₀_q.toSylow hQ₀_idx
  have hP_eq : (P : Subgroup (N ⋊[φ] H)) = P₀ := IsPGroup.toSylow_coe hP₀_p hP₀_idx
  have hQ_eq : (Q : Subgroup (N ⋊[φ] H)) = Q₀ := IsPGroup.toSylow_coe hQ₀_q hQ₀_idx
  have hP_norm : (P : Subgroup (N ⋊[φ] H)).Normal := hP_eq ▸ hP₀_norm
  let eN : N ≃* P := eN₀.trans (MulEquiv.subgroupCongr hP_eq.symm)
  let eH : H ≃* Q := eH₀.trans (MulEquiv.subgroupCongr hQ_eq.symm)
  refine ⟨P, Q, eN, eH, hP_norm, hP_eq, hQ_eq, hP_eq ▸ hQ_eq ▸ hcomp₀, fun h n ↦ ?_⟩
  apply Subtype.ext
  rw [Subgroup.coe_conjNormalHom_apply]
  change (SemidirectProduct.inr h : N ⋊[φ] H) * SemidirectProduct.inl n *
      (SemidirectProduct.inr h)⁻¹ = SemidirectProduct.inl (φ h n)
  rw [← map_inv, SemidirectProduct.inl_aut]

/-- **Family (i) concrete witness**: `Multiplicative (ZMod 3) × DihedralGroup 4` (order $24$,
primes $3$ and $2$) lies in Family (i) and is exponent-critical. -/
theorem isTwoPrimeFamilyI_witness :
    IsTwoPrimeFamilyI 3 2 (Multiplicative (ZMod 3) × DihedralGroup 4) ∧
      IsExponentCritical (Multiplicative (ZMod 3) × DihedralGroup 4) := by
  have h3 : Nat.Prime 3 := by decide
  have h2 : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 3) := ⟨h3⟩
  have : Fact (Nat.Prime 2) := ⟨h2⟩
  let G := Multiplicative (ZMod 3) × DihedralGroup 4
  let P₀ : Subgroup G := (MonoidHom.inl (Multiplicative (ZMod 3)) (DihedralGroup 4)).range
  let Q₀ : Subgroup G := (MonoidHom.inr (Multiplicative (ZMod 3)) (DihedralGroup 4)).range
  let eP₀ : Multiplicative (ZMod 3) ≃* P₀ :=
    mulEquivRangeOfInjective (MonoidHom.inl (Multiplicative (ZMod 3)) (DihedralGroup 4))
      (fun _ _ h ↦ (Prod.mk.inj h).1)
  let eQ₀ : DihedralGroup 4 ≃* Q₀ :=
    mulEquivRangeOfInjective (MonoidHom.inr (Multiplicative (ZMod 3)) (DihedralGroup 4))
      (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hP₀_p : IsPGroup 3 P₀ := IsPGroup.of_card (n := 1) <| by
    rw [Nat.card_congr eP₀.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl
  have hQ₀_q : IsPGroup 2 Q₀ := IsPGroup.of_card (n := 3) <| by
    rw [Nat.card_congr eQ₀.symm.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]; rfl
  have hcomp₀ : P₀.IsComplement' Q₀ := Subgroup.isComplement'_of_card_mul_and_disjoint
    (by rw [Nat.card_congr eP₀.symm.toEquiv, Nat.card_congr eQ₀.symm.toEquiv, Nat.card_prod])
    (by
      rw [Subgroup.disjoint_def]
      rintro g ⟨a, ha⟩ ⟨b, hb⟩
      rw [← ha] at hb ⊢
      have h1 := (Prod.mk.inj hb).1
      rw [← h1]; rfl)
  have hP₀_idx : ¬ 3 ∣ P₀.index := by
    rw [← hcomp₀.card_right, show Nat.card (Q₀ : Set G) = Nat.card Q₀ from rfl,
      Nat.card_congr eQ₀.symm.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
    decide
  have hQ₀_idx : ¬ 2 ∣ Q₀.index := by
    rw [← hcomp₀.card_left, show Nat.card (P₀ : Set G) = Nat.card P₀ from rfl,
      Nat.card_congr eP₀.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  let P : Sylow 3 G := hP₀_p.toSylow hP₀_idx
  let Q : Sylow 2 G := hQ₀_q.toSylow hQ₀_idx
  have hP_eq : (P : Subgroup G) = P₀ := IsPGroup.toSylow_coe hP₀_p hP₀_idx
  have hQ_eq : (Q : Subgroup G) = Q₀ := IsPGroup.toSylow_coe hQ₀_q hQ₀_idx
  have hP_norm : (P : Subgroup G).Normal := hP_eq ▸ ⟨by
    rintro _ ⟨a, rfl⟩ ⟨x, y⟩
    exact ⟨x * a * x⁻¹, by dsimp only [G]; ext <;> simp⟩⟩
  have hQ_norm : (Q : Subgroup G).Normal := hQ_eq ▸ ⟨by
    rintro _ ⟨b, rfl⟩ ⟨x, y⟩
    exact ⟨y * b * y⁻¹, by dsimp only [G]; ext <;> simp⟩⟩
  let eP : Multiplicative (ZMod 3) ≃* P := eP₀.trans (MulEquiv.subgroupCongr hP_eq.symm)
  let eQ : DihedralGroup 4 ≃* Q := eQ₀.trans (MulEquiv.subgroupCongr hQ_eq.symm)
  have hP_cyc : IsCyclic P := ⟨eP (Multiplicative.ofAdd 1), fun x ↦ by
    obtain ⟨a, rfl⟩ := eP.surjective x
    refine ⟨(Multiplicative.toAdd a).val, ?_⟩
    dsimp only
    rw [← map_zpow, zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]⟩
  have hFam : IsTwoPrimeFamilyI 3 2 G := isTwoPrimeFamilyI_iff.mpr
    ⟨P, Q, hP_norm, hQ_norm, hP_eq ▸ hQ_eq ▸ hcomp₀, hP_cyc,
      DihedralGroup.isMinimalNonAbelian_four.of_mulEquiv eQ⟩
  exact ⟨hFam, isExponentCritical_of_isTwoPrimeFamilyI h3 h2 (by decide) hFam⟩

/-- **Family (ii) concrete witness**: the semidirect product
`Multiplicative (ZMod 2 × ZMod 2) ⋊[Group.kleinFourOrderThreeAction] Multiplicative (ZMod 3)`
(isomorphic to $A_4$, order $12$) lies in Family (ii) and is exponent-critical. -/
theorem isTwoPrimeFamilyII_witness :
    IsTwoPrimeFamilyII 2 3
      (Multiplicative (ZMod 2 × ZMod 2) ⋊[Group.kleinFourOrderThreeAction]
        Multiplicative (ZMod 3)) ∧
      IsExponentCritical
        (Multiplicative (ZMod 2 × ZMod 2) ⋊[Group.kleinFourOrderThreeAction]
          Multiplicative (ZMod 3)) := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := by decide
  let V₄ := Multiplicative (ZMod 2 × ZMod 2)
  let C₃ := Multiplicative (ZMod 3)
  let G := V₄ ⋊[Group.kleinFourOrderThreeAction] C₃
  have hV₄_p : IsPGroup 2 V₄ := IsPGroup.of_card (n := 2) <| by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; rfl
  have hC₃_q : IsPGroup 3 C₃ := IsPGroup.of_card (n := 1) <| by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl
  obtain ⟨P, Q, eN, eH, hP_norm, hP_eq, _, hcomp, hconj⟩ :=
    semidirectProduct_sylow_setup h2 h3 (by decide) Group.kleinFourOrderThreeAction hV₄_p hC₃_q
  have hnc : ¬ IsMulCommutative G := fun hcomm ↦ by
    have h1 := hcomm.is_comm.comm
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3)) : G)
      (SemidirectProduct.inl (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) : G)
    have h2' : (SemidirectProduct.inl (Group.kleinFourOrderThreeAction
        (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (1, 0))) : G) =
        SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) := by
      rw [SemidirectProduct.inl_aut, h1, map_inv, mul_inv_cancel_right]
    exact kleinFourOrderThreeAction_one_ne (SemidirectProduct.inl_injective h2')
  have hP_comm : IsMulCommutative P := ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := eN.surjective x; obtain ⟨b, rfl⟩ := eN.surjective y
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hQ_cyc : IsCyclic Q := ⟨eH (Multiplicative.ofAdd 1), fun x ↦ by
    obtain ⟨a, rfl⟩ := eH.surjective x
    refine ⟨(Multiplicative.toAdd a).val, ?_⟩
    dsimp only
    rw [← map_zpow, zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]⟩
  let eFin : V₄ ≃* (Fin 2 → Multiplicative (ZMod 2)) :=
    { toFun x := ![Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2]
      invFun f := Multiplicative.ofAdd ((f 0).toAdd, (f 1).toAdd)
      left_inv x := by simp
      right_inv f := by ext i; fin_cases i <;> simp
      map_mul' x y := by dsimp only [V₄] at x y ⊢; ext i; fin_cases i <;> simp [toAdd_mul] }
  have hC_eq_P : Subgroup.centralizer ((P : Subgroup G) : Set G) = (P : Subgroup G) := by
    refine le_antisymm ?_ (fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
      congrArg Subtype.val (hP_comm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩))
    intro g hg
    have hright : g.right = 1 := by
      by_contra hne
      have hact : Group.kleinFourOrderThreeAction g.right ≠ 1 :=
        kleinFourOrderThreeAction_ne_one_of_ne_one hne
      obtain ⟨v, hv⟩ : ∃ v : V₄, Group.kleinFourOrderThreeAction g.right v ≠ v := by
        by_contra hall; push Not at hall; exact hact (MulEquiv.ext hall)
      have hcomm_v : (SemidirectProduct.inl v : G) * g = g * SemidirectProduct.inl v :=
        Subgroup.mem_centralizer_iff.mp hg (SemidirectProduct.inl v) (hP_eq ▸ ⟨v, rfl⟩)
      have hleft := congrArg SemidirectProduct.left hcomm_v
      dsimp only [G] at hleft
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at hleft
      have hmul : v * g.left = g.left * Group.kleinFourOrderThreeAction g.right v := hleft
      rw [mul_comm v g.left] at hmul
      exact hv (mul_left_cancel hmul).symm
    have hg_eq : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hright
    exact hP_eq ▸ ⟨g.left, hg_eq.symm⟩
  have hidx_3 : (Subgroup.centralizer ((P : Subgroup G) : Set G)).index = 3 := by
    rw [hC_eq_P, ← hcomp.card_right, show Nat.card ((Q : Subgroup G) : Set G) = Nat.card Q from rfl,
      Nat.card_congr eH.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hag_bot : (⊤ : Subgroup P).agemo 2 1 = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp hx
    obtain ⟨v, rfl⟩ := eN.surjective y
    rw [pow_one, ← map_pow, Subgroup.mem_bot]
    have hv2 : ∀ w : V₄, w ^ 2 = 1 := by decide
    rw [hv2 v, map_one]
  let eQuot : V₄ ≃* (P ⧸ (⊤ : Subgroup P).agemo 2 1) :=
    eN.trans (QuotientGroup.quotientBot.symm.trans
      (QuotientGroup.quotientMulEquivOfEq hag_bot.symm))
  have hconj_bar : ∀ (c : C₃) (v : V₄),
      ((MulAut.mapQuotient ((⊤ : Subgroup P).agemo 2 1)).comp
        (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))) (eH c) (eQuot v) =
        eQuot (Group.kleinFourOrderThreeAction c v) := fun c v ↦ by
    change MulAut.mapQuotient ((⊤ : Subgroup P).agemo 2 1)
      (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G) (eH c))
      ((eN v : P) : P ⧸ (⊤ : Subgroup P).agemo 2 1) =
      ((eN (Group.kleinFourOrderThreeAction c v) : P) : P ⧸ (⊤ : Subgroup P).agemo 2 1)
    rw [MulAut.mapQuotient_mk, hconj]
  have hact_eq : ((MulAut.mapQuotient ((⊤ : Subgroup P).agemo 2 1)).comp
      (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))).comp eH.toMonoidHom =
      (MulAut.congr eQuot).toMonoidHom.comp Group.kleinFourOrderThreeAction :=
    MonoidHom.ext fun c ↦ MulEquiv.ext fun u ↦ by
      obtain ⟨v, rfl⟩ := eQuot.surjective u
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      exact hconj_bar c v
  have hbar_ne : (MulAut.mapQuotient ((⊤ : Subgroup P).agemo 2 1)).comp
      (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) ≠ 1 := fun h1 ↦
    Group.kleinFourOrderThreeAction_ne_one <| by
      have h2' : (MulAut.congr eQuot).toMonoidHom.comp Group.kleinFourOrderThreeAction = 1 := by
        rw [← hact_eq, h1, MonoidHom.one_comp]
      refine MonoidHom.ext fun c ↦ MulEquiv.ext fun v ↦ eQuot.injective ?_
      have h3' := DFunLike.congr_fun (DFunLike.congr_fun h2' c) (eQuot v)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MonoidHom.one_apply,
        MulAut.one_apply] using h3'
  have hirr_bar : Subgroup.IsIrreducibleAutAction
      ((MulAut.mapQuotient ((⊤ : Subgroup P).agemo 2 1)).comp
        (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))) := by
    have hirr_eH : Subgroup.IsIrreducibleAutAction
        (((MulAut.mapQuotient ((⊤ : Subgroup P).agemo 2 1)).comp
          (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))).comp eH.toMonoidHom) := by
      rw [hact_eq]
      exact Group.isIrreducibleAutAction_kleinFourOrderThreeAction.of_mulEquiv eQuot
    refine Subgroup.isIrreducibleAutAction_iff.mpr
      ⟨hirr_eH.nontrivial, fun K hK ↦ hirr_eH.eq_bot_or_eq_top ?_⟩
    exact Subgroup.isAutInvariant_iff_forall_mem.mpr fun c u hu ↦ hK.apply_mem (eH c) hu
  have hFam : IsTwoPrimeFamilyII 2 3 G := isTwoPrimeFamilyII_iff.mpr
    ⟨hnc, P, Q, hP_norm, hP_comm, hcomp, hQ_cyc, ⟨1, 2, by omega, by omega, ⟨eN.symm.trans eFin⟩⟩,
      hidx_3, hbar_ne, hirr_bar⟩
  exact ⟨hFam, isExponentCritical_of_isTwoPrimeFamilyII h2 h3 (by decide) hFam⟩

/-- Action of `Multiplicative (ZMod 3)` on
`Multiplicative (ZMod 4) × Multiplicative (ZMod 2 × ZMod 2)` acting trivially on `ZMod 4` and via
`Group.kleinFourOrderThreeAction` on `ZMod 2 × ZMod 2`. -/
def familyIIIWitnessAction :
    Multiplicative (ZMod 3) →*
      MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod 2 × ZMod 2)) where
  toFun c :=
    { toFun x := (x.1, Group.kleinFourOrderThreeAction c x.2)
      invFun x := (x.1, (Group.kleinFourOrderThreeAction c).symm x.2)
      left_inv x := Prod.ext rfl ((Group.kleinFourOrderThreeAction c).symm_apply_apply x.2)
      right_inv x := Prod.ext rfl ((Group.kleinFourOrderThreeAction c).apply_symm_apply x.2)
      map_mul' x y := Prod.ext rfl (map_mul (Group.kleinFourOrderThreeAction c) x.2 y.2) }
  map_one' := MulEquiv.ext fun x ↦ Prod.ext rfl (by simp)
  map_mul' a b := MulEquiv.ext fun x ↦ Prod.ext rfl (by simp)

/-- Definitional formula for `familyIIIWitnessAction`. -/
theorem familyIIIWitnessAction_def (c : Multiplicative (ZMod 3))
    (x : Multiplicative (ZMod 4) × Multiplicative (ZMod 2 × ZMod 2)) :
    familyIIIWitnessAction c x = (x.1, Group.kleinFourOrderThreeAction c x.2) := (rfl)

/-- Pointwise evaluation of `familyIIIWitnessAction`. -/
@[simp]
theorem familyIIIWitnessAction_apply (c : Multiplicative (ZMod 3))
    (x : Multiplicative (ZMod 4) × Multiplicative (ZMod 2 × ZMod 2)) :
    familyIIIWitnessAction c x = (x.1, Group.kleinFourOrderThreeAction c x.2) := (rfl)

/-- **Family (iii) concrete witness**: the order-$48$ semidirect product of
`Multiplicative (ZMod 4) × Multiplicative (ZMod 2 × ZMod 2)` by `Multiplicative (ZMod 3)` via
`familyIIIWitnessAction` lies in Family (iii) and is exponent-critical. -/
theorem isTwoPrimeFamilyIII_witness :
    IsTwoPrimeFamilyIII 2 3
      ((Multiplicative (ZMod 4) × Multiplicative (ZMod 2 × ZMod 2))
        ⋊[familyIIIWitnessAction] Multiplicative (ZMod 3)) ∧
      IsExponentCritical
        ((Multiplicative (ZMod 4) × Multiplicative (ZMod 2 × ZMod 2))
          ⋊[familyIIIWitnessAction] Multiplicative (ZMod 3)) := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := by decide
  let C₄ := Multiplicative (ZMod 4)
  let V₄ := Multiplicative (ZMod 2 × ZMod 2)
  let C₃ := Multiplicative (ZMod 3)
  let N := C₄ × V₄
  let G := N ⋊[familyIIIWitnessAction] C₃
  have hN_p : IsPGroup 2 N := IsPGroup.of_card (n := 4) <| by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; rfl
  have hC₃_q : IsPGroup 3 C₃ := IsPGroup.of_card (n := 1) <| by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl
  obtain ⟨P, Q, eN, eH, hP_norm, hP_eq, _, hcomp, hconj⟩ :=
    semidirectProduct_sylow_setup h2 h3 (by decide) familyIIIWitnessAction hN_p hC₃_q
  have hnc : ¬ IsMulCommutative G := fun hcomm ↦ by
    have h1 := hcomm.is_comm.comm
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3)) : G)
      (SemidirectProduct.inl ((1 : C₄), Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) : G)
    have h2' : (SemidirectProduct.inl (familyIIIWitnessAction (Multiplicative.ofAdd 1)
        ((1 : C₄), Multiplicative.ofAdd (1, 0))) : G) =
        SemidirectProduct.inl ((1 : C₄), Multiplicative.ofAdd (1, 0)) := by
      rw [SemidirectProduct.inl_aut, h1, map_inv, mul_inv_cancel_right]
    exact kleinFourOrderThreeAction_one_ne (Prod.mk.inj (SemidirectProduct.inl_injective h2')).2
  have hP_comm : IsMulCommutative P := ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := eN.surjective x; obtain ⟨b, rfl⟩ := eN.surjective y
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hQ_cyc : IsCyclic Q := ⟨eH (Multiplicative.ofAdd 1), fun x ↦ by
    obtain ⟨a, rfl⟩ := eH.surjective x
    refine ⟨(Multiplicative.toAdd a).val, ?_⟩
    dsimp only
    rw [← map_zpow, zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]⟩
  have hC_eq_P : Subgroup.centralizer ((P : Subgroup G) : Set G) = (P : Subgroup G) := by
    refine le_antisymm ?_ (fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
      congrArg Subtype.val (hP_comm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩))
    intro g hg
    have hright : g.right = 1 := by
      by_contra hne
      have hact : Group.kleinFourOrderThreeAction g.right ≠ 1 :=
        kleinFourOrderThreeAction_ne_one_of_ne_one hne
      obtain ⟨v, hv⟩ : ∃ v : V₄, Group.kleinFourOrderThreeAction g.right v ≠ v := by
        by_contra hall; push Not at hall; exact hact (MulEquiv.ext hall)
      have hcomm_v : (SemidirectProduct.inl ((1 : C₄), v) : G) * g =
          g * SemidirectProduct.inl ((1 : C₄), v) :=
        Subgroup.mem_centralizer_iff.mp hg _ (hP_eq ▸ ⟨((1 : C₄), v), rfl⟩)
      have hleft := congrArg (fun z : G ↦ z.left.2) hcomm_v
      dsimp only [G, N, C₄, V₄] at hleft
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, Prod.snd_mul] at hleft
      rw [mul_comm v g.left.2] at hleft
      exact hv (mul_left_cancel hleft).symm
    have hg_eq : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hright
    exact hP_eq ▸ ⟨g.left, hg_eq.symm⟩
  have hidx_3 : (Subgroup.centralizer ((P : Subgroup G) : Set G)).index = 3 := by
    rw [hC_eq_P, ← hcomp.card_right, show Nat.card ((Q : Subgroup G) : Set G) = Nat.card Q from rfl,
      Nat.card_congr eH.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let C : Subgroup P := (MonoidHom.inl C₄ V₄).range.map eN.toMonoidHom
  let A : Subgroup P := (MonoidHom.inr C₄ V₄).range.map eN.toMonoidHom
  let eC : C₄ ≃* C :=
    (mulEquivRangeOfInjective (MonoidHom.inl C₄ V₄) (fun _ _ h ↦ (Prod.mk.inj h).1)).trans
      (Subgroup.equivMapOfInjective _ eN.toMonoidHom eN.injective)
  let eA : V₄ ≃* A :=
    (mulEquivRangeOfInjective (MonoidHom.inr C₄ V₄) (fun _ _ h ↦ (Prod.mk.inj h).2)).trans
      (Subgroup.equivMapOfInjective _ eN.toMonoidHom eN.injective)
  have hCA_comp : C.IsComplement' A := Subgroup.isComplement'_of_card_mul_and_disjoint
    (by rw [Nat.card_congr eC.symm.toEquiv, Nat.card_congr eA.symm.toEquiv,
        Nat.card_congr eN.symm.toEquiv, Nat.card_prod])
    (by
      rw [Subgroup.disjoint_def]
      rintro x ⟨_, ⟨c, rfl⟩, hc⟩ ⟨_, ⟨v, rfl⟩, hv⟩
      have h1 : ((c, (1 : V₄)) : N) = ((1 : C₄), v) := eN.injective (hc.trans hv.symm)
      rw [← hc, (Prod.mk.inj h1).1]; exact map_one eN)
  have hC_cyc : IsCyclic C := ⟨eC (Multiplicative.ofAdd 1), fun x ↦ by
    obtain ⟨a, rfl⟩ := eC.surjective x
    refine ⟨(Multiplicative.toAdd a).val, ?_⟩
    dsimp only
    rw [← map_zpow, zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]⟩
  have hC_card : Nat.card C = 2 ^ 2 := by
    rw [Nat.card_congr eC.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl
  have hA_pow : ∀ a : A, a ^ 2 = 1 := fun a ↦ by
    obtain ⟨v, rfl⟩ := eA.surjective a
    rw [← map_pow]
    have hv2 : ∀ w : V₄, w ^ 2 = 1 := by decide
    rw [hv2 v, map_one]
  have hC_cent : C.IsAutCentralized (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) :=
    Subgroup.isAutCentralized_iff.mpr fun q₀ x hx ↦ by
      obtain ⟨h, rfl⟩ := eH.surjective q₀
      rcases hx with ⟨_, ⟨c, rfl⟩, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [hconj]
      simp only [MonoidHom.inl_apply, familyIIIWitnessAction_apply, map_one]
  have hA_inv : A.IsAutInvariant (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) :=
    Subgroup.isAutInvariant_iff_forall_mem.mpr fun q₀ x hx ↦ by
      obtain ⟨h, rfl⟩ := eH.surjective q₀
      rcases hx with ⟨_, ⟨v, rfl⟩, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [hconj]
      exact ⟨((1 : C₄), Group.kleinFourOrderThreeAction h v), ⟨_, rfl⟩, rfl⟩
  have hA_act_eq :
      (autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA_inv).comp
        eH.toMonoidHom = (MulAut.congr eA).toMonoidHom.comp Group.kleinFourOrderThreeAction :=
    MonoidHom.ext fun c ↦ MulEquiv.ext fun u ↦ by
      obtain ⟨v, rfl⟩ := eA.surjective u
      apply Subtype.ext
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply, coe_autRestrict_apply]
      change Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G) (eH c) (eN (1, v)) =
        eN (1, Group.kleinFourOrderThreeAction c v)
      rw [hconj]; rfl
  have hA_ne : autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA_inv ≠ 1 :=
    fun h1 ↦ Group.kleinFourOrderThreeAction_ne_one <| by
      have h2' : (MulAut.congr eA).toMonoidHom.comp Group.kleinFourOrderThreeAction = 1 := by
        rw [← hA_act_eq, h1, MonoidHom.one_comp]
      refine MonoidHom.ext fun c ↦ MulEquiv.ext fun v ↦ eA.injective ?_
      have h3' := DFunLike.congr_fun (DFunLike.congr_fun h2' c) (eA v)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MonoidHom.one_apply,
        MulAut.one_apply] using h3'
  have hA_irr : Subgroup.IsIrreducibleAutAction
      (autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA_inv) := by
    have hirr_eH : Subgroup.IsIrreducibleAutAction
        ((autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA_inv).comp
          eH.toMonoidHom) := by
      rw [hA_act_eq]
      exact Group.isIrreducibleAutAction_kleinFourOrderThreeAction.of_mulEquiv eA
    refine Subgroup.isIrreducibleAutAction_iff.mpr
      ⟨hirr_eH.nontrivial, fun K hK ↦ hirr_eH.eq_bot_or_eq_top ?_⟩
    exact Subgroup.isAutInvariant_iff_forall_mem.mpr fun c u hu ↦ hK.apply_mem (eH c) hu
  have hFam : IsTwoPrimeFamilyIII 2 3 G := isTwoPrimeFamilyIII_iff.mpr
    ⟨hnc, P, Q, hP_norm, hP_comm, hcomp, hQ_cyc, hidx_3, C, A, 2, by omega, hCA_comp,
      hC_cyc, hC_card, hA_pow, hC_cent, hA_inv, hA_ne, hA_irr⟩
  exact ⟨hFam, isExponentCritical_of_isTwoPrimeFamilyIII h2 h3 (by decide) hFam⟩

/-- **Family (iv) concrete witness**: the order-$24$ semidirect product
`QuaternionGroup 2 ⋊[Group.quaternionOrderThreeAction] Multiplicative (ZMod 3)` (isomorphic to
$\mathrm{SL}_2(\mathbb{F}_3)$) lies in Family (iv) and is exponent-critical. -/
theorem isTwoPrimeFamilyIV_witness :
    IsTwoPrimeFamilyIV 3 2
      (QuaternionGroup 2 ⋊[Group.quaternionOrderThreeAction] Multiplicative (ZMod 3)) ∧
      IsExponentCritical
        (QuaternionGroup 2 ⋊[Group.quaternionOrderThreeAction] Multiplicative (ZMod 3)) := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := by decide
  let Q₈ := QuaternionGroup 2
  let C₃ := Multiplicative (ZMod 3)
  let G := Q₈ ⋊[Group.quaternionOrderThreeAction] C₃
  have hQ₈_p : IsPGroup 2 Q₈ := IsPGroup.of_card (n := 3) <| by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  have hC₃_q : IsPGroup 3 C₃ := IsPGroup.of_card (n := 1) <| by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl
  obtain ⟨Q, P, eQ, eP, hQ_norm, _, hP_eq, hcomp, hconj⟩ :=
    semidirectProduct_sylow_setup h2 h3 (by decide) Group.quaternionOrderThreeAction hQ₈_p hC₃_q
  obtain ⟨hQ₈_nc, hQ₈_spec, hQ₈_frat_comm, _, hQ₈_irr_frat⟩ :=
    Group.isSpecialPGroup_and_irreducible_quaternionOrderThreeAction
  have hnc : ¬ IsMulCommutative G := fun hcomm ↦ hQ₈_nc
    ⟨⟨fun a b ↦ SemidirectProduct.inl_injective (by
      rw [map_mul, map_mul]; exact hcomm.is_comm.comm _ _)⟩⟩
  have hP_not_norm : ¬ (P : Subgroup G).Normal := fun hnorm ↦ by
    have hmem : (SemidirectProduct.inl (QuaternionGroup.a 1) : G) *
        SemidirectProduct.inr (Multiplicative.ofAdd 1) *
        (SemidirectProduct.inl (QuaternionGroup.a 1))⁻¹ ∈ (P : Subgroup G) :=
      hnorm.conj_mem _ (hP_eq ▸ ⟨Multiplicative.ofAdd 1, rfl⟩) _
    rcases hP_eq ▸ hmem with ⟨c, hc⟩
    have hleft := congrArg SemidirectProduct.left hc
    simp only [SemidirectProduct.left_inr, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.right_inr,
      SemidirectProduct.inv_left, inv_one, map_one, MulAut.one_apply, mul_one, one_mul] at hleft
    rw [Group.quaternionOrderThreeAction_apply, toAdd_ofAdd, ZMod.val_one, pow_one,
      show (QuaternionGroup.a 1 : Q₈)⁻¹ = .a 3 from by decide,
      congrFun Group.quaternionImaginaryCycleAut_def (.a 3)] at hleft
    revert hleft; decide
  have hP_cyc : IsCyclic P := ⟨eP (Multiplicative.ofAdd 1), fun x ↦ by
    obtain ⟨a, rfl⟩ := eP.surjective x
    refine ⟨(Multiplicative.toAdd a).val, ?_⟩
    dsimp only
    rw [← map_zpow, zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]⟩
  have hQ_spec : IsSpecialPGroup 2 Q := hQ₈_spec.of_mulEquiv eQ
  have hcomm_map : (_root_.commutator (QuaternionGroup 2)).map (eQ : QuaternionGroup 2 →* Q) =
      _root_.commutator Q := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ eQ.surjective]
  have hQ₈_comm_cent : (_root_.commutator Q₈).IsAutCentralized Group.quaternionOrderThreeAction :=
    Group.isAutCentralized_of_lt_top_quaternionOrderThreeAction
      (hQ₈_frat_comm ▸
        Subgroup.frattini_lt_top_of_aut_ne_one Group.quaternionOrderThreeAction_ne_one)
      (Subgroup.isAutInvariant_commutator _)
  have hcomm_cent : (_root_.commutator Q).IsAutCentralized
      (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)) :=
    Subgroup.isAutCentralized_iff.mpr fun p₀ z hz ↦ by
      obtain ⟨c, rfl⟩ := eP.surjective p₀
      rcases hcomm_map ▸ hz with ⟨w, hw, rfl⟩
      change Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G) (eP c) (eQ w) = eQ w
      rw [hconj, Subgroup.isAutCentralized_iff.mp hQ₈_comm_cent c w hw]
  let eQuot : (QuaternionGroup 2 ⧸ _root_.commutator (QuaternionGroup 2)) ≃*
      (Q ⧸ _root_.commutator Q) :=
    QuotientGroup.congr (_root_.commutator (QuaternionGroup 2)) (_root_.commutator Q) eQ hcomm_map
  have hact_eq : ((MulAut.mapQuotient (_root_.commutator Q)).comp
      (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G))).comp eP.toMonoidHom =
      (MulAut.congr eQuot).toMonoidHom.comp
        ((MulAut.mapQuotient (_root_.commutator (QuaternionGroup 2))).comp
          Group.quaternionOrderThreeAction) :=
    MonoidHom.ext fun c ↦ MulEquiv.ext fun u ↦ by
      obtain ⟨q, rfl⟩ := eQuot.surjective u
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply, eQuot]
      rw [QuotientGroup.congr_mk, MulAut.mapQuotient_mk, hconj, MulAut.mapQuotient_mk,
        QuotientGroup.congr_mk]
  have hQ₈_irr_comm : Subgroup.IsIrreducibleAutAction
      ((MulAut.mapQuotient (_root_.commutator Q₈)).comp Group.quaternionOrderThreeAction) :=
    hQ₈_irr_frat.mapQuotient_congr hQ₈_frat_comm
  have hirr : Subgroup.IsIrreducibleAutAction
      ((MulAut.mapQuotient (_root_.commutator Q)).comp
        (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G))) := by
    have hirr_eP : Subgroup.IsIrreducibleAutAction
        (((MulAut.mapQuotient (_root_.commutator Q)).comp
          (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G))).comp eP.toMonoidHom) := by
      rw [hact_eq]
      exact hQ₈_irr_comm.of_mulEquiv eQuot
    refine Subgroup.isIrreducibleAutAction_iff.mpr
      ⟨hirr_eP.nontrivial, fun K hK ↦ hirr_eP.eq_bot_or_eq_top ?_⟩
    exact Subgroup.isAutInvariant_iff_forall_mem.mpr fun c u hu ↦ hK.apply_mem (eP c) hu
  have hFam : IsTwoPrimeFamilyIV 3 2 G := isTwoPrimeFamilyIV_iff.mpr
    ⟨hnc, P, Q, hQ_norm, hP_not_norm, hcomp, hP_cyc, hQ_spec, hcomm_cent, hirr⟩
  exact ⟨hFam, isExponentCritical_of_isTwoPrimeFamilyIV h3 h2 (by decide) hFam⟩

end Witnesses

end Papers.arxiv_2401_07834
