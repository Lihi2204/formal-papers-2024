module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Almost abelian numbers", arXiv:2408.08427, https://arxiv.org/abs/2408.08427. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2408_08427.Defs

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.UpperPSeries
import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.Finite.SchmidtGroup.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Automorphism Non-Divisibility, Burnside Splitting, and Semidirect Uniqueness

This module establishes under standard Lean axioms the group-theoretic structural lemmas
underlying the sufficiency and characterization theorems in Iulia Cătălina Pleşca and Marius
Tărnăuceanu, "Almost abelian numbers" (`arXiv:2408.08427`):

1. Sufficiency of nilpotent factorizations, cube-freeness, and square-freeness for nilpotency,
   commutativity, cyclicity, and the structure of finite abelian groups of order $p^2 m$ with
   $m$ square-free and $\gcd(p, m) = 1$.
2. Burnside normal $p_1$-complement semidirect splitting at the smallest prime factor $p_1$ when
   $v_{p_1}(n) = 1$, together with coprime product and trivial-action semidirect splittings.
3. Prime non-divisibility criteria for $|\mathrm{Aut}(V \rtimes Q)|$, $|\mathrm{Aut}(C_m)|$,
   $|\mathrm{Aut}(C_{p^2})|$, and $|\mathrm{Aut}(C_p \times C_p)|$.
4. Uniqueness up to isomorphism of non-abelian semidirect products $C_p \rtimes C_q$ and, when
   $q \mid p + 1$ and $q \nmid p - 1$, of $(C_p \times C_p) \rtimes C_q$.

## Main declarations

- `Papers.arxiv_2408_08427.isNilpotent_of_hasNilpotentFactorization`,
  `isMulCommutative_of_isNilpotent_of_cubefree`,
  `isMulCommutative_of_cubefree_of_hasNilpotentFactorization`,
  `isCyclic_of_isMulCommutative_of_squarefree`,
  `nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree`: structural characterizations of nilpotent,
  abelian, cyclic, and one-square abelian finite groups.
- `Papers.arxiv_2408_08427.burnside_minFac_semidirect`,
  `semidirectProduct_coprime_prod_of_not_dvd_right`, `semidirectProduct_eq_prod_of_not_dvd`:
  Burnside normal complement splitting and coprime semidirect product decompositions.
- `Papers.arxiv_2408_08427.not_dvd_card_mulAut_semidirect`,
  `not_dvd_card_mulAut_zmod_of_squarefree`, `not_dvd_card_mulAut_zmod_prime_sq`,
  `natCard_mulAut_zmod_prod_prime`, `not_dvd_card_mulAut_zmod_prod_prime`: prime
  non-divisibility bounds for automorphism group orders.
- `Papers.arxiv_2408_08427.semidirectProductCongr`,
  `nonempty_mulEquiv_semidirect_prime_prime`, `nonempty_mulEquiv_semidirect_prime_sq_prime`:
  congruence of semidirect products and uniqueness of non-abelian $C_p \rtimes C_q$ and
  $(C_p)^2 \rtimes C_q$.

## Source correspondence

- `paper_Bull._Aust..tex` (`arXiv:2408.08427`):
  - Proposition (L96-107): `isNilpotent_of_hasNilpotentFactorization`,
    `isMulCommutative_of_isNilpotent_of_cubefree`,
    `isMulCommutative_of_cubefree_of_hasNilpotentFactorization`,
    `isCyclic_of_isMulCommutative_of_squarefree`.
  - Proof of `\label{theorem}`, `⇐` direction (L212-269): `burnside_minFac_semidirect`,
    `semidirectProduct_coprime_prod_of_not_dvd_right`, `semidirectProduct_eq_prod_of_not_dvd`,
    `not_dvd_card_mulAut_semidirect`, `not_dvd_card_mulAut_zmod_of_squarefree`,
    `not_dvd_card_mulAut_zmod_prime_sq`, `natCard_mulAut_zmod_prod_prime`,
    `not_dvd_card_mulAut_zmod_prod_prime`, `nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree`,
    `nonempty_mulEquiv_semidirect_prime_prime`, `nonempty_mulEquiv_semidirect_prime_sq_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08427

/-! ### 1. Sufficiency of nilpotent factorizations, cube-freeness, and square-freeness -/

private lemma finite_mulAut (M : Type*) [Group M] [Finite M] : Finite (MulAut M) :=
  Finite.of_injective (fun f : MulAut M ↦ (f : M → M)) DFunLike.coe_injective

private lemma mulCommutative_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [IsMulCommutative G₁] (e : G₁ ≃* G₂) : IsMulCommutative G₂ :=
  ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private noncomputable def zmodMulEquivOfCard {C : Type*} [Group C] (hcyc : IsCyclic C) {k : ℕ}
    (hk : Nat.card C = k) : Multiplicative (ZMod k) ≃* C := by
  subst hk; exact zmodCyclicMulEquiv hcyc

private lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {q : ℕ}
    (hq : q.Prime) (h : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact absurd h hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.mp h with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨i, hi, hqi⟩ := ih hqs; exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private lemma prime_dvd_card_of_isPGroup_ne_bot {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {P : Subgroup G} (hP : IsPGroup p P) (hne : P ≠ ⊥) : p ∣ Nat.card P := by
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hk0 : k ≠ 0 := fun h0 ↦ hne (Subgroup.card_eq_one.mp (by rw [hk, h0, pow_zero]))
  exact hk ▸ dvd_pow_self p hk0

/-- Every group whose finite order has nilpotent factorization is nilpotent. -/
theorem isNilpotent_of_hasNilpotentFactorization {G : Type*} [Group G]
    (h : HasNilpotentFactorization (Nat.card G)) : Group.IsNilpotent G := by
  obtain ⟨hnpos, hnodvd⟩ := hasNilpotentFactorization_iff_not_dvd.mp h
  have : Finite G := Nat.finite_of_card_ne_zero hnpos.ne'
  by_contra hnotnil
  obtain ⟨S, hS⟩ := PaperLib.Group.exists_isSchmidtGroup_subgroup_of_not_isNilpotent hnotnil
  obtain ⟨p, q, P, Q, hp, hq, hpq, hP_norm, hP_ne, _, hQ_ne, _, _, _, _, _, _, _⟩ :=
    hS.exists_sylow_structure
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcomm_PQ : ⁅(P : Subgroup S), (Q : Subgroup S)⁆ = (P : Subgroup S) :=
    (hS.sylow_structure_of_normal hpq P hP_ne Q hQ_ne).2.2.2.2.2.2.1
  let ψ : (Q : Subgroup S) →* MulAut (P : Subgroup S) :=
    (MulAut.conjNormal (H := (P : Subgroup S))).comp (Q : Subgroup S).subtype
  have hψ_ne_bot : ψ.range ≠ ⊥ := fun hbot ↦ hP_ne <| by
    rw [← hcomm_PQ, eq_bot_iff, Subgroup.commutator_le]
    intro x hx y hy
    have hmem : ψ ⟨y, hy⟩ = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨⟨y, hy⟩, rfl⟩)
    have hfix : (ψ ⟨y, hy⟩ ⟨x, hx⟩ : S) = x := by rw [hmem]; rfl
    change y * x * y⁻¹ = x at hfix
    rw [Subgroup.mem_bot, commutatorElement_def]
    calc x * y * x⁻¹ * y⁻¹ = x * (y * x * y⁻¹)⁻¹ := by group
      _ = 1 := by rw [hfix, mul_inv_cancel]
  have : Finite (MulAut (P : Subgroup S)) := finite_mulAut (P : Subgroup S)
  have hQrange : IsPGroup q ψ.range :=
    Q.isPGroup.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  obtain ⟨k, hk⟩ := hQrange.exists_card_eq
  have hnot_p_dvd : ¬ (p ∣ Nat.card ψ.range) := fun hdvd ↦
    hpq ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (hk ▸ hdvd))).symm
  have hinj := P.isPGroup.mapQuotient_frattini_domRestrict_injective_of_not_dvd_card hnot_p_dvd
  have hq_dvd_aut : q ∣ Nat.card (MulAut ((P : Subgroup S) ⧸ frattini ↥(P : Subgroup S))) :=
    dvd_trans (prime_dvd_card_of_isPGroup_ne_bot hQrange hψ_ne_bot)
      (Subgroup.card_dvd_of_injective _ hinj)
  rw [P.isPGroup.natCard_mulAut_quotient_frattini, Matrix.card_GL_field, ZMod.card p] at hq_dvd_aut
  set r := Group.rank (P : Subgroup S)
  obtain ⟨i, _, hq_dvd_term⟩ := prime_dvd_finset_prod hq hq_dvd_aut
  rw [(by rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le i.isLt.le] :
    p ^ r - p ^ (i : ℕ) = p ^ (i : ℕ) * (p ^ (r - (i : ℕ)) - 1))] at hq_dvd_term
  have hq_dvd_sub : q ∣ p ^ (r - (i : ℕ)) - 1 := (hq.dvd_mul.mp hq_dvd_term).resolve_left
    fun hd ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hd))
  have hpr_dvd_G : p ^ r ∣ Nat.card G := dvd_trans
    (P.isPGroup.index_frattini_eq_pow_rank ▸ Subgroup.index_dvd_card _)
    (dvd_trans (Subgroup.card_subgroup_dvd_card _) (Subgroup.card_subgroup_dvd_card _))
  have hp_mem : p ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, dvd_trans (dvd_pow_self p (by have := i.isLt; omega)) hpr_dvd_G, hnpos.ne'⟩
  have hq_dvd_G : q ∣ Nat.card G := dvd_trans
    (prime_dvd_card_of_isPGroup_ne_bot Q.isPGroup hQ_ne)
    (dvd_trans (Subgroup.card_subgroup_dvd_card _) (Subgroup.card_subgroup_dvd_card _))
  have hq_mem : q ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_G, hnpos.ne'⟩
  have hr_le : r ≤ (Nat.card G).factorization p :=
    (hp.pow_dvd_iff_le_factorization hnpos.ne').mp hpr_dvd_G
  exact hnodvd p hp_mem q hq_mem (r - (i : ℕ)) (by have := i.isLt; omega) (by omega) hq_dvd_sub

/-- Every nilpotent group of cube-free finite order is commutative. -/
theorem isMulCommutative_of_isNilpotent_of_cubefree {G : Type*} [Group G] [Group.IsNilpotent G]
    (hcf : (Nat.card G).Cubefree) : IsMulCommutative G := by
  obtain ⟨hnpos, hle2⟩ := cubefree_iff_pos_and_factorization_le_two.mp hcf
  have : Finite G := Nat.finite_of_card_ne_zero hnpos.ne'
  have hnorm : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal :=
    fun {p} hp P ↦ (Group.isPClosed_iff_forall_sylow_normal hp.1).mp
      ((Group.isNilpotent_iff_forall_isPClosed.mp ‹_›) p hp.1) P
  have hPcomm : ∀ (p : (Nat.card G).primeFactors) (P : Sylow (p : ℕ) G), IsMulCommutative P := by
    intro p P
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hcardP : Nat.card P = (p : ℕ) ^ (Nat.card G).factorization (p : ℕ) :=
      Sylow.card_eq_multiplicity P
    have hfac : (Nat.card G).factorization (p : ℕ) ≤ 2 := hle2 p p.2
    rcases (by omega : (Nat.card G).factorization (p : ℕ) = 0 ∨
        (Nat.card G).factorization (p : ℕ) = 1 ∨
        (Nat.card G).factorization (p : ℕ) = 2) with h0 | h1 | h2
    · rw [h0, pow_zero] at hcardP
      have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hcardP.le
      exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · rw [h1, pow_one] at hcardP
      have : IsCyclic P := isCyclic_of_prime_card hcardP; infer_instance
    · rw [h2] at hcardP; exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hcardP
  exact mulCommutative_of_mulEquiv (Sylow.directProductOfNormal hnorm)

/-- Every group whose finite order is cube-free and has nilpotent factorization is commutative. -/
theorem isMulCommutative_of_cubefree_of_hasNilpotentFactorization {G : Type*} [Group G]
    (hcf : (Nat.card G).Cubefree) (hnf : HasNilpotentFactorization (Nat.card G)) :
    IsMulCommutative G := by
  have : Group.IsNilpotent G := isNilpotent_of_hasNilpotentFactorization hnf
  exact isMulCommutative_of_isNilpotent_of_cubefree hcf

private lemma isCyclic_of_comm_squarefree_aux :
    ∀ m : ℕ, 0 < m → Squarefree m →
      ∀ {G : Type*} [Group G] [IsMulCommutative G], Nat.card G = m → IsCyclic G := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hsq G _ _ hcard
    have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hm.ne')
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
      exact ⟨⟨1, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
      have hfac1 : m.factorization p = 1 :=
        (squarefree_iff_forall_factorization_eq_one hm).mp hsq p hp_mem
      obtain ⟨N, _, _, hcomp_all⟩ :=
        (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp
          ((Group.isNilpotent_iff_forall_isPNilpotent.mp (CommGroup.isNilpotent (G := G))) p hp)
      let P : Sylow p G := Classical.arbitrary (Sylow p G)
      have hcomp : Subgroup.IsComplement' N (P : Subgroup G) := hcomp_all P
      have hcardP : Nat.card (P : Subgroup G) = p := by
        have hc := Sylow.card_eq_multiplicity P; rwa [hcard, hfac1, pow_one] at hc
      have hmul : Nat.card N * p = m := by
        have hc := hcomp.card_mul_card; rwa [hcardP, hcard] at hc
      have hcardN_pos : 0 < Nat.card N := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; omega
      have hcycN : IsCyclic N := ih (Nat.card N) (by nlinarith [hp.one_lt]) hcardN_pos
        (hsq.squarefree_of_dvd ⟨p, hmul.symm⟩) rfl
      have hcycP : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hcardP
      have hcopNP : (Nat.card N).Coprime (Nat.card (P : Subgroup G)) := by
        rw [hcardP, Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ ↦
          hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨k, by rw [← hmul, hk]; ring⟩))
      have hcyc_sup : IsCyclic ↥(N ⊔ (P : Subgroup G)) :=
        Subgroup.isCyclic_sup_of_commute_of_coprime (fun a _ b _ ↦ mul_comm' a b) hcopNP
      let eTop : ↥(N ⊔ (P : Subgroup G)) ≃* G :=
        (MulEquiv.subgroupCongr hcomp.sup_eq_top).trans Subgroup.topEquiv
      exact isCyclic_of_surjective eTop eTop.surjective

/-- Every commutative group of positive square-free order is cyclic. -/
theorem isCyclic_of_isMulCommutative_of_squarefree {G : Type*} [Group G] [IsMulCommutative G]
    (hn : 0 < Nat.card G) (hsq : Squarefree (Nat.card G)) : IsCyclic G :=
  isCyclic_of_comm_squarefree_aux (Nat.card G) hn hsq rfl

private noncomputable def commProdEquivOfIsComplement' {G : Type*} [Group G]
    [IsMulCommutative G] {H K : Subgroup G} (h : H.IsComplement' K) : ↥H × ↥K ≃* G := by
  have hnorm : H.Normal := ⟨fun n hn g ↦ by
    have : g * n * g⁻¹ = n := by rw [mul_comm' g n, mul_inv_cancel_right]
    rwa [this]⟩
  let φ : ↥K →* MulAut ↥H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  have hφ_triv : ∀ (k : K) (x : H), φ k x = x := fun k x ↦ Subtype.ext <| by
    change (k : G) * (x : G) * (k : G)⁻¹ = (x : G)
    rw [mul_comm' (k : G) (x : G), mul_inv_cancel_right]
  let e1 : ↥H × ↥K ≃* ↥H ⋊[φ] ↥K :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun s ↦ (s.left, s.right)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ by
        ext
        · simp [SemidirectProduct.mul_left, hφ_triv]
        · simp [SemidirectProduct.mul_right] }
  exact e1.trans (SemidirectProduct.mulEquivSubgroup h)

/-- Structure of a commutative group of order `p ^ 2 * m` with `p` prime, `m` positive and
square-free, and `Nat.Coprime p m`: either `G ≃* C_{p^2 m}` or `G ≃* (C_p × C_p) × C_m`. -/
theorem nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree {G : Type*} [Group G]
    [IsMulCommutative G] {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hsq : Squarefree m)
    (hcop : Nat.Coprime p m) (hcard : Nat.card G = p ^ 2 * m) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2 * m))) ∨
      Nonempty (G ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ×
        Multiplicative (ZMod m)) := by
  have hGpos : 0 < Nat.card G := hcard ▸ mul_pos (pow_pos hp.pos 2) hm
  have : Finite G := Nat.finite_of_card_ne_zero hGpos.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, _, _, hcomp_all⟩ :=
    (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp
      ((Group.isNilpotent_iff_forall_isPNilpotent.mp (CommGroup.isNilpotent (G := G))) p hp)
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  have hcomp : Subgroup.IsComplement' (P : Subgroup G) N := (hcomp_all P).symm
  have hfac_m : m.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop)
  have hcardP : Nat.card (P : Subgroup G) = p ^ 2 := by
    rw [Sylow.card_eq_multiplicity P, hcard,
      Nat.factorization_mul (pow_pos hp.pos 2).ne' hm.ne',
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      hfac_m, add_zero]
  have hcardN : Nat.card N = m := Nat.mul_left_cancel (pow_pos hp.pos 2)
    (by have hc := hcomp.card_mul_card; rwa [hcardP, hcard] at hc)
  have hcycN : IsCyclic N :=
    isCyclic_of_isMulCommutative_of_squarefree (hcardN ▸ hm) (hcardN ▸ hsq)
  let eN : ↥N ≃* Multiplicative (ZMod m) := (zmodMulEquivOfCard hcycN hcardN).symm
  let eG : G ≃* ↥(P : Subgroup G) × ↥N := (commProdEquivOfIsComplement' hcomp).symm
  by_cases hcycP : IsCyclic (P : Subgroup G)
  · left
    let eP : ↥(P : Subgroup G) ≃* Multiplicative (ZMod (p ^ 2)) :=
      (zmodMulEquivOfCard hcycP hcardP).symm
    let eCRT : Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod m) ≃*
        Multiplicative (ZMod (p ^ 2 * m)) :=
      (MulEquiv.prodMultiplicative (ZMod (p ^ 2)) (ZMod m)).symm.trans
        (AddEquiv.toMultiplicative (ZMod.chineseRemainder (hcop.pow_left 2)).toAddEquiv).symm
    exact ⟨eG.trans ((eP.prodCongr eN).trans eCRT)⟩
  · right
    have hrank_ge := Group.isCyclic_iff_rank_le_one (G := (P : Subgroup G)).not.mp hcycP
    have hrank_le : Group.rank (P : Subgroup G) ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (P.isPGroup.index_frattini_eq_pow_rank ▸ hcardP ▸ Subgroup.index_dvd_card _)
    have hrank : Group.rank (P : Subgroup G) = 2 := by omega
    have hfrat_bot : frattini ↥(P : Subgroup G) = ⊥ := Subgroup.card_eq_one.mp <| by
      have hmul := Subgroup.index_mul_card (frattini ↥(P : Subgroup G))
      rw [P.isPGroup.index_frattini_eq_pow_rank, hrank, hcardP] at hmul
      nlinarith [pow_pos hp.pos 2]
    obtain ⟨eQ⟩ := P.isPGroup.nonempty_quotient_frattini_mulEquiv
    rw [hrank] at eQ
    let eBot : ↥(P : Subgroup G) ≃* (↥(P : Subgroup G) ⧸ frattini ↥(P : Subgroup G)) :=
      QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hfrat_bot.symm)
    let eArrow : (Fin 2 → ZMod p) ≃+ ZMod p × ZMod p :=
      { toFun := fun f ↦ (f 0, f 1), invFun := fun xy i ↦ if i = 0 then xy.1 else xy.2
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun xy ↦ by ext <;> rfl, map_add' := fun _ _ ↦ rfl }
    let eFin2 : Multiplicative (Fin 2 → ZMod p) ≃*
        Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
      (AddEquiv.toMultiplicative eArrow).trans (MulEquiv.prodMultiplicative (ZMod p) (ZMod p))
    exact ⟨eG.trans (((eBot.trans (eQ.trans eFin2))).prodCongr eN)⟩

/-! ### 2. Burnside normal `minFac`-complement and coprime semidirect splittings -/

/-- Congruence of semidirect products `(N₁ ⋊[φ₁] Q₁) ≃* (N₂ ⋊[φ₂] Q₂)` from isomorphisms
`β : N₁ ≃* N₂` and `α : Q₁ ≃* Q₂` intertwining the actions `φ₁` and `φ₂`. -/
def semidirectProductCongr {N₁ N₂ Q₁ Q₂ : Type*} [Group N₁] [Group N₂] [Group Q₁] [Group Q₂]
    {φ₁ : Q₁ →* MulAut N₁} {φ₂ : Q₂ →* MulAut N₂} (β : N₁ ≃* N₂) (α : Q₁ ≃* Q₂)
    (hcomm : ∀ q : Q₁, ∀ n : N₁, β (φ₁ q n) = φ₂ (α q) (β n)) :
    (N₁ ⋊[φ₁] Q₁) ≃* (N₂ ⋊[φ₂] Q₂) where
  toFun x := ⟨β x.left, α x.right⟩
  invFun y := ⟨β.symm y.left, α.symm y.right⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' a b := by
    ext
    · simp [SemidirectProduct.mul_left, hcomm]
    · simp [SemidirectProduct.mul_right]

/-- Burnside normal complement splitting at `n.minFac` when `n.factorization n.minFac = 1`:
every group `G` of order `n ≥ 2` with `(n.minFac)^2 ∤ n` is a semidirect product
`H ⋊ Multiplicative (ZMod n.minFac)` for a normal subgroup `H` of order `n / n.minFac`. -/
theorem burnside_minFac_semidirect {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Nat.card G = n) (hfac : n.factorization n.minFac = 1) :
    ∃ (H : Subgroup G) (_ : H.Normal) (φ : Multiplicative (ZMod n.minFac) →* MulAut H),
      Nat.card H = n / n.minFac ∧ Nonempty ((H ⋊[φ] Multiplicative (ZMod n.minFac)) ≃* G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  set p₁ := n.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have : Fact p₁.Prime := ⟨hp₁⟩
  let Q : Sylow p₁ G := Classical.arbitrary (Sylow p₁ G)
  have hcardQ : Nat.card (Q : Subgroup G) = p₁ := by
    have hc := Sylow.card_eq_multiplicity Q; rwa [hcard, hfac, pow_one] at hc
  have hcycQ : IsCyclic (Q : Subgroup G) := isCyclic_of_prime_card hcardQ
  have hpnil : Group.IsPNilpotent p₁ G := Group.isPNilpotent_of_isCyclic_sylow_minFac hp₁
    (fun q hq hdvd ↦ Nat.minFac_le_of_dvd hq.two_le (hcard ▸ hdvd)) ⟨Q, hcycQ⟩
  obtain ⟨H, hH_norm, _, hcomp_all⟩ :=
    (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp₁).mp hpnil
  have hcomp : H.IsComplement' (Q : Subgroup G) := hcomp_all Q
  have hcardH : Nat.card H = n / p₁ :=
    (Nat.div_eq_of_eq_mul_left hp₁.pos
      (by have hmul := hcomp.card_mul_card; rwa [hcardQ, hcard, eq_comm] at hmul)).symm
  let eZ : Multiplicative (ZMod p₁) ≃* (Q : Subgroup G) := zmodMulEquivOfCard hcycQ hcardQ
  let φ₀ : (Q : Subgroup G) →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  refine ⟨H, hH_norm, φ₀.comp eZ.toMonoidHom, hcardH,
    ⟨(semidirectProductCongr (MulEquiv.refl H) eZ (fun _ _ ↦ rfl)).trans
      (SemidirectProduct.mulEquivSubgroup hcomp)⟩⟩

private lemma eq_one_of_orderOf_dvd_prime_of_not_dvd_card {M : Type*} [Group M]
    {p₁ : ℕ} (hp₁ : p₁.Prime) {x : M} (hord : orderOf x ∣ p₁) (hndvd : ¬ (p₁ ∣ Nat.card M)) :
    x = 1 :=
  (hp₁.eq_one_or_self_of_dvd _ hord).elim orderOf_eq_one_iff.mp
    fun hp ↦ absurd (hp ▸ orderOf_dvd_natCard x) hndvd

private lemma monoidHom_eq_one_of_prime_not_dvd {Q M : Type*} [Group Q] [Group M]
    {p₁ : ℕ} (hp₁ : p₁.Prime) (hQ : Nat.card Q = p₁) (hndvd : ¬ (p₁ ∣ Nat.card M))
    (ψ : Q →* M) : ψ = 1 := by
  ext q
  exact eq_one_of_orderOf_dvd_prime_of_not_dvd_card hp₁
    (dvd_trans (orderOf_map_dvd ψ q) (hQ ▸ orderOf_dvd_natCard q)) hndvd

/-- Coprime semidirect product splitting: if `Nat.Coprime |A| |B|`, `|Q| = p₁` is prime, and
`p₁ ∤ |MulAut B|`, then `(A × B) ⋊[φ] Q ≃* (A ⋊[φ₁] Q) × B` for some `φ₁ : Q →* MulAut A`. -/
theorem semidirectProduct_coprime_prod_of_not_dvd_right {A B Q : Type*} [Group A] [Group B]
    [Group Q] {p₁ : ℕ} (hp₁ : p₁.Prime) (hQ : Nat.card Q = p₁)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) (hndvdB : ¬ (p₁ ∣ Nat.card (MulAut B)))
    (φ : Q →* MulAut (A × B)) :
    ∃ φ₁ : Q →* MulAut A, Nonempty (((A × B) ⋊[φ] Q) ≃* (A ⋊[φ₁] Q) × B) := by
  let eAut := MulAut.prodMulEquivOfCoprime hcop
  let φ₁ : Q →* MulAut A := (MonoidHom.fst (MulAut A) (MulAut B)).comp (eAut.toMonoidHom.comp φ)
  let φ₂ : Q →* MulAut B := (MonoidHom.snd (MulAut A) (MulAut B)).comp (eAut.toMonoidHom.comp φ)
  have hφ₂ : φ₂ = 1 := monoidHom_eq_one_of_prime_not_dvd hp₁ hQ hndvdB φ₂
  have hact : ∀ (q : Q) (ab : A × B), φ q ab = (φ₁ q ab.1, ab.2) := fun q ab ↦ by
    have heq : φ q = eAut.symm (φ₁ q, φ₂ q) :=
      eAut.injective (by rw [MulEquiv.apply_symm_apply]; rfl)
    rw [heq, MulAut.prodMulEquivOfCoprime_symm_apply, hφ₂, MonoidHom.one_apply, MulAut.one_apply]
  exact ⟨φ₁, ⟨{
    toFun := fun x ↦ (⟨x.left.1, x.right⟩, x.left.2)
    invFun := fun y ↦ ⟨(y.1.left, y.2), y.1.right⟩
    left_inv := fun _ ↦ by ext <;> rfl
    right_inv := fun _ ↦ by ext <;> rfl
    map_mul' := fun _ _ ↦ by
      ext
      · simp [SemidirectProduct.mul_left, hact]
      · simp [SemidirectProduct.mul_right]
      · simp [SemidirectProduct.mul_left, hact] }⟩⟩

/-- When `|Q| = p₁` is prime and `p₁ ∤ |MulAut H|`, any semidirect product `H ⋊[φ] Q` is
isomorphic to the direct product `H × Q`. -/
theorem semidirectProduct_eq_prod_of_not_dvd {H Q : Type*} [Group H] [Group Q]
    {p₁ : ℕ} (hp₁ : p₁.Prime) (hQ : Nat.card Q = p₁) (hndvd : ¬ (p₁ ∣ Nat.card (MulAut H)))
    (φ : Q →* MulAut H) : Nonempty ((H ⋊[φ] Q) ≃* H × Q) := by
  have hφ : φ = 1 := monoidHom_eq_one_of_prime_not_dvd hp₁ hQ hndvd φ
  exact ⟨{
    toFun := fun x ↦ (x.left, x.right), invFun := fun y ↦ ⟨y.1, y.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ by
      ext
      · simp [SemidirectProduct.mul_left, hφ]
      · simp [SemidirectProduct.mul_right] }⟩

/-! ### 3. Automorphism non-divisibility lemmas -/

/-- If `Nat.Coprime |V| |Q|` and a prime `p₁` divides none of `|V|`, `|MulAut V|`, or
`|MulAut Q|`, then `p₁ ∤ |MulAut (V ⋊[φ] Q)|`. -/
theorem not_dvd_card_mulAut_semidirect {V Q : Type*} [Group V] [Group Q] [Finite V] [Finite Q]
    (φ : Q →* MulAut V) {p₁ : ℕ} (hp₁ : p₁.Prime) (hcop : Nat.Coprime (Nat.card V) (Nat.card Q))
    (hV : ¬ (p₁ ∣ Nat.card V)) (hAutV : ¬ (p₁ ∣ Nat.card (MulAut V)))
    (hAutQ : ¬ (p₁ ∣ Nat.card (MulAut Q))) :
    ¬ (p₁ ∣ Nat.card (MulAut (V ⋊[φ] Q))) := by
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Finite (V ⋊[φ] Q) := Finite.of_injective (fun g : V ⋊[φ] Q ↦ (g.left, g.right))
    (fun a b h ↦ SemidirectProduct.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  have := finite_mulAut (V ⋊[φ] Q); have := finite_mulAut V; have := finite_mulAut Q
  intro hdvd
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p₁ hdvd
  have hker : ∀ g : V ⋊[φ] Q, g.right = 1 ↔ g ^ Nat.card V = 1 := fun g ↦ ⟨fun hg ↦ by
    have hge : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hg
    rw [hge, ← map_pow, pow_card_eq_one', map_one], fun hpow ↦ by
    have hr : g.right ^ Nat.card V = 1 := by
      change SemidirectProduct.rightHom g ^ Nat.card V = 1; rw [← map_pow, hpow, map_one]
    have hgcd : orderOf g.right ∣ 1 :=
      hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr) (orderOf_dvd_natCard g.right)
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hgcd)⟩
  have hpres : ∀ (τ : MulAut (V ⋊[φ] Q)) (g : V ⋊[φ] Q), (τ g).right = 1 ↔ g.right = 1 :=
    fun τ g ↦ by rw [hker, ← map_pow, MulEquiv.map_eq_one_iff, ← hker]
  have hinl_τ : ∀ (τ : MulAut (V ⋊[φ] Q)) (v : V),
      τ (SemidirectProduct.inl v) = SemidirectProduct.inl (τ (SemidirectProduct.inl v)).left :=
    fun τ v ↦ SemidirectProduct.ext rfl ((hpres τ _).mpr rfl)
  let resVHom (τ : MulAut (V ⋊[φ] Q)) : V →* V :=
    { toFun := fun v ↦ (τ (SemidirectProduct.inl v)).left, map_one' := by simp
      map_mul' := fun a b ↦ by rw [map_mul, map_mul, hinl_τ τ a, hinl_τ τ b, ← map_mul]; simp }
  let resV : MulAut (V ⋊[φ] Q) →* MulAut V :=
    { toFun := fun τ ↦
        { toFun := resVHom τ, invFun := resVHom τ.symm
          left_inv := fun v ↦ by dsimp [resVHom]; rw [← hinl_τ τ v]; simp
          right_inv := fun v ↦ by dsimp [resVHom]; rw [← hinl_τ τ.symm v]; simp
          map_mul' := (resVHom τ).map_mul' }
      map_one' := by apply MulEquiv.ext; intro v; simp [resVHom]
      map_mul' := fun τ₁ τ₂ ↦ by
        apply MulEquiv.ext; intro v; dsimp [resVHom]; rw [← hinl_τ τ₂ v]; rfl }
  have hres_one : resV σ = 1 :=
    eq_one_of_orderOf_dvd_prime_of_not_dvd_card hp₁ (hσ ▸ orderOf_map_dvd resV σ) hAutV
  have hσ_inl : ∀ v : V, σ (SemidirectProduct.inl v) = SemidirectProduct.inl v := fun v ↦ by
    rw [hinl_τ σ v]; exact congr_arg SemidirectProduct.inl (by change resV σ v = v; simp [hres_one])
  have hright_eq : ∀ (τ : MulAut (V ⋊[φ] Q)) (g : V ⋊[φ] Q),
      (τ g).right = (τ (SemidirectProduct.inr g.right)).right := fun τ g ↦ by
    let k : V ⋊[φ] Q := g * (SemidirectProduct.inr g.right)⁻¹
    have hτk : (τ k).right = 1 := (hpres τ k).mpr (by simp [k])
    conv_lhs => rw [(by simp [k] : g = k * SemidirectProduct.inr g.right)]
    rw [map_mul, SemidirectProduct.mul_right, hτk, one_mul]
  let projQHom (τ : MulAut (V ⋊[φ] Q)) : Q →* Q :=
    SemidirectProduct.rightHom.comp (τ.toMonoidHom.comp SemidirectProduct.inr)
  let projQ : MulAut (V ⋊[φ] Q) →* MulAut Q :=
    { toFun := fun τ ↦
        { toFun := projQHom τ, invFun := projQHom τ.symm
          left_inv := fun q ↦ by
            dsimp [projQHom]; rw [← hright_eq τ.symm (τ (SemidirectProduct.inr q))]; simp
          right_inv := fun q ↦ by
            dsimp [projQHom]; rw [← hright_eq τ (τ.symm (SemidirectProduct.inr q))]; simp
          map_mul' := (projQHom τ).map_mul' }
      map_one' := by apply MulEquiv.ext; intro q; simp [projQHom]
      map_mul' := fun τ₁ τ₂ ↦ by
        apply MulEquiv.ext; intro q; dsimp [projQHom]
        exact hright_eq τ₁ (τ₂ (SemidirectProduct.inr q)) }
  have hproj_one : projQ σ = 1 :=
    eq_one_of_orderOf_dvd_prime_of_not_dvd_card hp₁ (hσ ▸ orderOf_map_dvd projQ σ) hAutQ
  have hσ_right : ∀ q : Q, (σ (SemidirectProduct.inr q)).right = q := fun q ↦ by
    change projQ σ q = q; rw [hproj_one]; rfl
  have hσ_inr : ∀ q : Q, σ (SemidirectProduct.inr q) = SemidirectProduct.inr q := fun q ↦ by
    let u : V ⋊[φ] Q := σ (SemidirectProduct.inr q) * (SemidirectProduct.inr q)⁻¹
    have h1 : u = SemidirectProduct.inl u.left :=
      SemidirectProduct.ext rfl (by simp [u, hσ_right q])
    have hu_eq : σ (SemidirectProduct.inr q) =
        SemidirectProduct.inl u.left * SemidirectProduct.inr q := by
      calc σ (SemidirectProduct.inr q) = u * SemidirectProduct.inr q := by simp [u]
        _ = SemidirectProduct.inl u.left * SemidirectProduct.inr q := by rw [← h1]
    have hpow : ∀ m : ℕ, (σ ^ m) (SemidirectProduct.inr q) =
        SemidirectProduct.inl (u.left ^ m) * SemidirectProduct.inr q := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, hσ_inl, hu_eq, ← mul_assoc,
          ← map_mul, ← pow_succ]
    have hp₁_pow : σ ^ p₁ = 1 := hσ ▸ pow_orderOf_eq_one σ
    have heq_p₁ := hpow p₁; rw [hp₁_pow, MulAut.one_apply] at heq_p₁
    have hinl_one : SemidirectProduct.inl (φ := φ) (u.left ^ p₁) = 1 :=
      mul_right_cancel (heq_p₁.symm.trans (one_mul _).symm)
    have hu_pow : u.left ^ p₁ = 1 := by
      have hleft := congr_arg SemidirectProduct.left hinl_one
      rwa [SemidirectProduct.left_inl] at hleft
    rw [hu_eq, eq_one_of_orderOf_dvd_prime_of_not_dvd_card hp₁
      (orderOf_dvd_of_pow_eq_one hu_pow) hV, map_one, one_mul]
  have hσ_eq_one : σ = 1 := MulEquiv.ext fun g ↦ by
    have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by ext <;> simp
    conv_lhs => rw [hg]
    rw [map_mul, hσ_inl, hσ_inr, ← hg, MulAut.one_apply]
  rw [hσ_eq_one, orderOf_one] at hσ; exact hp₁.ne_one hσ.symm

private lemma not_dvd_totient_of_squarefree :
    ∀ m : ℕ, 0 < m → Squarefree m →
      ∀ {p₁ : ℕ}, p₁.Prime → (∀ q ∈ m.primeFactors, ¬ (p₁ ∣ q - 1)) → ¬ (p₁ ∣ m.totient) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hsq p₁ hp₁ hall
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · rw [Nat.totient_one]; exact hp₁.not_dvd_one
    · set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd, by omega⟩
      set k := m / q
      have hmk : m = q * k := (Nat.mul_div_cancel' hq_dvd).symm
      have hk_pos : 0 < k := by
        by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0, mul_zero] at hmk; omega
      have hcop_qk : q.Coprime k := hq.coprime_iff_not_dvd.mpr fun ⟨r, hr⟩ ↦
        hq.ne_one (Nat.isUnit_iff.mp (hsq q ⟨r, by rw [hmk, hr, mul_assoc]⟩))
      rw [hmk, Nat.totient_mul hcop_qk, Nat.totient_prime hq]
      exact fun hdvd ↦ (hp₁.dvd_mul.mp hdvd).elim (hall q hq_mem) <|
        ih k (by nlinarith [hq.one_lt]) hk_pos (hsq.squarefree_of_dvd ⟨q, by rw [hmk, mul_comm]⟩)
          hp₁ (fun r hr ↦ hall r (Nat.primeFactors_mono ⟨q, by rw [hmk, mul_comm]⟩ hm.ne' hr))

/-- If `m > 0` is square-free and a prime `p₁` satisfies `p₁ ∤ q - 1` for every prime factor `q`
of `m`, then `p₁ ∤ |MulAut (Multiplicative (ZMod m))|`. -/
theorem not_dvd_card_mulAut_zmod_of_squarefree {m p₁ : ℕ} (hm : 0 < m) (hsq : Squarefree m)
    (hp₁ : p₁.Prime) (hall : ∀ q ∈ m.primeFactors, ¬ (p₁ ∣ q - 1)) :
    ¬ (p₁ ∣ Nat.card (MulAut (Multiplicative (ZMod m)))) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact not_dvd_totient_of_squarefree m hm hsq hp₁ hall

/-- If `p` and `p₁` are distinct primes with `p₁ ∤ p - 1`, then
`p₁ ∤ |MulAut (Multiplicative (ZMod (p ^ 2)))|`. -/
theorem not_dvd_card_mulAut_zmod_prime_sq {p p₁ : ℕ} (hp : p.Prime) (hp₁ : p₁.Prime)
    (hne : p₁ ≠ p) (hndvd : ¬ (p₁ ∣ p - 1)) :
    ¬ (p₁ ∣ Nat.card (MulAut (Multiplicative (ZMod (p ^ 2))))) := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    Nat.totient_prime_pow hp (by decide : 0 < 2), pow_one]
  exact fun hdvd ↦ (hp₁.dvd_mul.mp hdvd).elim
    (fun h1 ↦ hne ((hp.dvd_iff_eq hp₁.ne_one).mp h1).symm) hndvd

/-- The automorphism group of `C_p × C_p` (`p` prime) has order `(p ^ 2 - 1) * (p ^ 2 - p)`. -/
theorem natCard_mulAut_zmod_prod_prime {p : ℕ} [Fact p.Prime] :
    Nat.card (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p))) =
      (p ^ 2 - 1) * (p ^ 2 - p) := by
  have hp : p.Prime := Fact.out
  let V := Multiplicative (ZMod p) × Multiplicative (ZMod p)
  have hcardV : Nat.card V = p ^ 2 := by simp [V, sq]
  have hPV : IsPGroup p V := IsPGroup.of_card hcardV
  have hpow : ∀ g : V, g ^ p = 1 := fun g ↦ by
    rw [Prod.pow_def]
    exact Prod.ext (Multiplicative.toAdd.injective (by simp))
      (Multiplicative.toAdd.injective (by simp))
  have hbot : frattini V = ⊥ := hPV.frattini_eq_bot_iff.mpr ⟨inferInstance, hpow⟩
  have hrank : Group.rank V = 2 := by
    have hidx := hPV.index_frattini_eq_pow_rank
    rw [hbot, Subgroup.index_bot, hcardV] at hidx
    exact (Nat.pow_right_injective hp.one_lt hidx).symm
  let eBot : V ≃* (V ⧸ frattini V) :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)
  rw [Nat.card_congr (MulAut.congr eBot).toEquiv, hPV.natCard_mulAut_quotient_frattini,
    hrank, Matrix.card_GL_field, ZMod.card p, Fin.prod_univ_two]
  simp

/-- If `p` and `p₁` are distinct primes with `p₁ ∤ p - 1` and `p₁ ∤ p + 1`, then
`p₁ ∤ |MulAut (C_p × C_p)|`. -/
theorem not_dvd_card_mulAut_zmod_prod_prime {p p₁ : ℕ} (hp : p.Prime) (hp₁ : p₁.Prime)
    (hne : p₁ ≠ p) (hm1 : ¬ (p₁ ∣ p - 1)) (hp1 : ¬ (p₁ ∣ p + 1)) :
    ¬ (p₁ ∣ Nat.card (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p)))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [natCard_mulAut_zmod_prod_prime,
    (by zify [hp.one_le, Nat.one_le_pow 2 p hp.pos]; ring : p ^ 2 - 1 = (p - 1) * (p + 1)),
    (by rw [sq, ← Nat.mul_sub_one] : p ^ 2 - p = p * (p - 1))]
  exact fun hdvd ↦ (hp₁.dvd_mul.mp hdvd).elim
    (fun ha ↦ (hp₁.dvd_mul.mp ha).elim hm1 hp1)
    (fun hb ↦ (hp₁.dvd_mul.mp hb).elim (fun h ↦ hne ((hp.dvd_iff_eq hp₁.ne_one).mp h).symm) hm1)

/-! ### 4. Uniqueness of non-abelian `C_p ⋊ C_q` and `(C_p)^2 ⋊ C_q` -/

private lemma ne_one_of_not_isMulCommutative_semidirect {V Q : Type*} [Group V] [Group Q]
    [IsMulCommutative V] [IsMulCommutative Q] {φ : Q →* MulAut V}
    (hnc : ¬ IsMulCommutative (V ⋊[φ] Q)) : φ ≠ 1 := fun hφ ↦ hnc ⟨⟨fun _ _ ↦ by
  ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hφ, mul_comm']⟩⟩

private lemma transport_semidirect_action {V₁ V₀ Q₁ Q₀ : Type*} [Group V₁] [Group V₀]
    [Group Q₁] [Group Q₀] (eV : V₁ ≃* V₀) (eQ : Q₁ ≃* Q₀) (φ₁ : Q₁ →* MulAut V₁) :
    ∃ ψ₁ : Q₀ →* MulAut V₀, Nonempty ((V₁ ⋊[φ₁] Q₁) ≃* (V₀ ⋊[ψ₁] Q₀)) :=
  ⟨(MulAut.congr eV).toMonoidHom.comp (φ₁.comp eQ.symm.toMonoidHom),
    ⟨semidirectProductCongr eV eQ fun _ _ ↦ by simp [MulAut.congr_apply]⟩⟩

private lemma affineAction_injective (F : Type*) [Ring F] :
    Function.Injective (TauCeti.affineAction F) := fun u₁ u₂ h ↦ by
  have h1 : TauCeti.affineAction F u₁ (Multiplicative.ofAdd (1 : F)) =
      TauCeti.affineAction F u₂ (Multiplicative.ofAdd (1 : F)) := by rw [h]
  have h2 := congr_arg Multiplicative.toAdd h1
  rw [TauCeti.affineAction_apply_toAdd, TauCeti.affineAction_apply_toAdd,
    toAdd_ofAdd, mul_one, mul_one] at h2
  exact Units.ext h2

private lemma mulEquiv_semidirect_of_le_affineAction {F : Type*} [Field F] [Finite F]
    {q : ℕ} [Fact q.Prime]
    {ψ₁ ψ₂ : Multiplicative (ZMod q) →* MulAut (Multiplicative F)}
    (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1)
    (hle₁ : ψ₁.range ≤ (TauCeti.affineAction F).range)
    (hle₂ : ψ₂.range ≤ (TauCeti.affineAction F).range) :
    Nonempty ((Multiplicative F ⋊[ψ₁] Multiplicative (ZMod q)) ≃*
      (Multiplicative F ⋊[ψ₂] Multiplicative (ZMod q))) := by
  have hq : q.Prime := Fact.out
  let g₀ : Multiplicative (ZMod q) := Multiplicative.ofAdd 1
  have hx_eq : ∀ x : Multiplicative (ZMod q), x = g₀ ^ x.toAdd.val := fun x ↦
    Multiplicative.toAdd.injective (by simp [g₀])
  have hg₀_pow : g₀ ^ q = 1 := Multiplicative.toAdd.injective (by simp [g₀])
  have hψ₁_ne : ψ₁ g₀ ≠ 1 := fun h1 ↦ hψ₁ <| DFunLike.ext _ _ fun x ↦ by
    rw [hx_eq x, map_pow, h1, one_pow, MonoidHom.one_apply]
  have hψ₂_ne : ψ₂ g₀ ≠ 1 := fun h1 ↦ hψ₂ <| DFunLike.ext _ _ fun x ↦ by
    rw [hx_eq x, map_pow, h1, one_pow, MonoidHom.one_apply]
  obtain ⟨u₁, hu₁⟩ := hle₁ ⟨g₀, rfl⟩; obtain ⟨u₂, hu₂⟩ := hle₂ ⟨g₀, rfl⟩
  have hinj := affineAction_injective F
  have hu₁_ne : u₁ ≠ 1 := fun h ↦ hψ₁_ne (hu₁ ▸ h ▸ map_one _)
  have hu₂_ne : u₂ ≠ 1 := fun h ↦ hψ₂_ne (hu₂ ▸ h ▸ map_one _)
  have hu₁_pow : u₁ ^ q = 1 := hinj (by rw [map_pow, hu₁, ← map_pow, hg₀_pow, map_one, map_one])
  have hu₂_pow : u₂ ^ q = 1 := hinj (by rw [map_pow, hu₂, ← map_pow, hg₀_pow, map_one, map_one])
  have hord_u₂ : orderOf u₂ = q :=
    (hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu₂_pow)).resolve_left
      (orderOf_eq_one_iff.not.mpr hu₂_ne)
  let K : Subgroup Fˣ := (powMonoidHom q : Fˣ →* Fˣ).ker
  obtain ⟨γ, hγ⟩ := (Subgroup.isCyclic K).exists_generator
  have hcardK_le : Nat.card K ≤ q := (orderOf_eq_card_of_forall_mem_zpowers hγ).symm ▸
    Nat.le_of_dvd hq.pos (orderOf_dvd_of_pow_eq_one (Subtype.ext γ.2))
  have hzpow_eq : Subgroup.zpowers u₂ = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu₂_pow)
      ((Nat.card_zpowers u₂).trans hord_u₂ ▸ hcardK_le)
  have hu₁_mem : u₁ ∈ Subgroup.zpowers u₂ := by rw [hzpow_eq]; exact hu₁_pow
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hu₁_mem
  have hq_int : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  set m : ℕ := (z % (q : ℤ)).toNat
  have hm_int : (m : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hq_int.ne')
  have hm_lt : m < q := by exact_mod_cast hm_int ▸ Int.emod_lt_of_pos z hq_int
  have hu₂_m : u₂ ^ m = u₁ := by rw [← zpow_natCast, hm_int, ← hord_u₂, zpow_mod_orderOf]; exact hz
  have hm_ne_zero : (m : ZMod q) ≠ 0 := fun hm0 ↦ by
    have hval := congr_arg ZMod.val hm0
    rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_zero] at hval
    exact hu₁_ne (by rw [← hu₂_m, hval, pow_zero])
  let α : MulAut (Multiplicative (ZMod q)) :=
    TauCeti.affineAction (ZMod q) (Units.mk0 (m : ZMod q) hm_ne_zero)
  have hα_g₀ : α g₀ = g₀ ^ m := Multiplicative.toAdd.injective
    (by rw [TauCeti.affineAction_apply_toAdd]; simp [g₀])
  have hψ_g₀ : ψ₁ g₀ = ψ₂ (α g₀) := by rw [hα_g₀, map_pow, ← hu₁, ← hu₂, ← map_pow, hu₂_m]
  exact ⟨semidirectProductCongr (MulEquiv.refl (Multiplicative F)) α fun x v ↦ by
    have hx : ψ₁ x = ψ₂ (α x) := by rw [hx_eq x, map_pow, map_pow, map_pow, hψ_g₀]
    simp [hx]⟩

/-- Any two non-abelian semidirect products `V₁ ⋊ Q₁` and `V₂ ⋊ Q₂` with `|V₁| = |V₂| = p` and
`|Q₁| = |Q₂| = q` (`p, q` primes) are isomorphic. -/
theorem nonempty_mulEquiv_semidirect_prime_prime {V₁ V₂ Q₁ Q₂ : Type*}
    [Group V₁] [Group V₂] [Group Q₁] [Group Q₂] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hV₁ : Nat.card V₁ = p) (hV₂ : Nat.card V₂ = p)
    (hQ₁ : Nat.card Q₁ = q) (hQ₂ : Nat.card Q₂ = q)
    {φ₁ : Q₁ →* MulAut V₁} {φ₂ : Q₂ →* MulAut V₂}
    (hnc₁ : ¬ IsMulCommutative (V₁ ⋊[φ₁] Q₁))
    (hnc₂ : ¬ IsMulCommutative (V₂ ⋊[φ₂] Q₂)) :
    Nonempty ((V₁ ⋊[φ₁] Q₁) ≃* (V₂ ⋊[φ₂] Q₂)) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hcardZ_p : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hcardZ_q : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨ψ₁, ⟨e₁⟩⟩ := transport_semidirect_action
    (mulEquivOfPrimeCardEq hV₁ hcardZ_p) (mulEquivOfPrimeCardEq hQ₁ hcardZ_q) φ₁
  obtain ⟨ψ₂, ⟨e₂⟩⟩ := transport_semidirect_action
    (mulEquivOfPrimeCardEq hV₂ hcardZ_p) (mulEquivOfPrimeCardEq hQ₂ hcardZ_q) φ₂
  have hψ₁ : ψ₁ ≠ 1 := ne_one_of_not_isMulCommutative_semidirect
    (fun _ ↦ hnc₁ (mulCommutative_of_mulEquiv e₁.symm))
  have hψ₂ : ψ₂ ≠ 1 := ne_one_of_not_isMulCommutative_semidirect
    (fun _ ↦ hnc₂ (mulCommutative_of_mulEquiv e₂.symm))
  have hrange_top : (TauCeti.affineAction (ZMod p)).range = ⊤ := by
    have hcard_range : Nat.card (TauCeti.affineAction (ZMod p)).range = p - 1 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective (affineAction_injective (ZMod p))).toEquiv,
        Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
    have hcard_aut : Nat.card (MulAut (Multiplicative (ZMod p))) = p - 1 := by
      rw [IsCyclic.card_mulAut, hcardZ_p, Nat.totient_prime hp]
    exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard_aut, hcard_range])
  obtain ⟨e₀⟩ := mulEquiv_semidirect_of_le_affineAction hψ₁ hψ₂
    (hrange_top ▸ le_top) (hrange_top ▸ le_top)
  exact ⟨e₁.trans (e₀.trans e₂.symm)⟩

private lemma nonCyclic_comm_prime_sq_mulEquiv {V : Type*} [Group V] [IsMulCommutative V]
    {p : ℕ} (hp : p.Prime) (hV : Nat.card V = p ^ 2) (hncyc : ¬ IsCyclic V) :
    Nonempty (V ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  rcases nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree hp Nat.one_pos squarefree_one
      (Nat.coprime_one_right p) (by omega : Nat.card V = p ^ 2 * 1) with hC | hP
  · obtain ⟨eC⟩ := hC
    have : NeZero (p ^ 2 * 1) := ⟨(mul_pos (pow_pos hp.pos 2) Nat.one_pos).ne'⟩
    exact absurd (isCyclic_of_surjective eC.symm eC.symm.surjective) hncyc
  · obtain ⟨eP⟩ := hP
    exact ⟨eP.trans {
      toFun := fun x ↦ x.1, invFun := fun y ↦ (y, 1)
      left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }⟩

/-- Any two non-abelian semidirect products `V₁ ⋊ Q₁` and `V₂ ⋊ Q₂` with `V₁, V₂` non-cyclic
commutative of order `p ^ 2` and `|Q₁| = |Q₂| = q` (`p ≠ q` primes, `q ∣ p + 1`, `q ∤ p - 1`)
are isomorphic. -/
theorem nonempty_mulEquiv_semidirect_prime_sq_prime {V₁ V₂ Q₁ Q₂ : Type*}
    [Group V₁] [Group V₂] [Group Q₁] [Group Q₂] [IsMulCommutative V₁] [IsMulCommutative V₂]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p) (hdvd : q ∣ p + 1)
    (hndvd : ¬ (q ∣ p - 1)) (hV₁ : Nat.card V₁ = p ^ 2) (hV₂ : Nat.card V₂ = p ^ 2)
    (hncyc₁ : ¬ IsCyclic V₁) (hncyc₂ : ¬ IsCyclic V₂)
    (hQ₁ : Nat.card Q₁ = q) (hQ₂ : Nat.card Q₂ = q)
    {φ₁ : Q₁ →* MulAut V₁} {φ₂ : Q₂ →* MulAut V₂}
    (hnc₁ : ¬ IsMulCommutative (V₁ ⋊[φ₁] Q₁))
    (hnc₂ : ¬ IsMulCommutative (V₂ ⋊[φ₂] Q₂)) :
    Nonempty ((V₁ ⋊[φ₁] Q₁) ≃* (V₂ ⋊[φ₂] Q₂)) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  let F := GaloisField p 2
  let V₀ := Multiplicative F
  have hcardF : Nat.card F = p ^ 2 := GaloisField.card p 2 (by decide)
  have hcardV₀ : Nat.card V₀ = p ^ 2 := (Nat.card_congr Multiplicative.toAdd).trans hcardF
  have : Finite F := Nat.finite_of_card_ne_zero (hcardF ▸ (pow_pos hp.pos 2).ne')
  have : Finite V₀ := Nat.finite_of_card_ne_zero (hcardV₀ ▸ (pow_pos hp.pos 2).ne')
  have := finite_mulAut V₀
  have hncycV₀ : ¬ IsCyclic V₀ := fun hcyc ↦ by
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = p ^ 2 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcardV₀
    have hgp : g ^ p = 1 := Multiplicative.toAdd.injective <| by
      change p • g.toAdd = 0; rw [nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul]
    have hle : 2 ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (by simpa [hord] using orderOf_dvd_of_pow_eq_one hgp)
    omega
  obtain ⟨eW₁⟩ := nonCyclic_comm_prime_sq_mulEquiv hp hV₁ hncyc₁
  obtain ⟨eW₂⟩ := nonCyclic_comm_prime_sq_mulEquiv hp hV₂ hncyc₂
  obtain ⟨eW₀⟩ := nonCyclic_comm_prime_sq_mulEquiv hp hcardV₀ hncycV₀
  have hcardZ_q : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨ψ₁, ⟨e₁⟩⟩ := transport_semidirect_action
    (eW₁.trans eW₀.symm) (mulEquivOfPrimeCardEq hQ₁ hcardZ_q) φ₁
  obtain ⟨ψ₂, ⟨e₂⟩⟩ := transport_semidirect_action
    (eW₂.trans eW₀.symm) (mulEquivOfPrimeCardEq hQ₂ hcardZ_q) φ₂
  have hψ₁ : ψ₁ ≠ 1 := ne_one_of_not_isMulCommutative_semidirect
    (fun _ ↦ hnc₁ (mulCommutative_of_mulEquiv e₁.symm))
  have hψ₂ : ψ₂ ≠ 1 := ne_one_of_not_isMulCommutative_semidirect
    (fun _ ↦ hnc₂ (mulCommutative_of_mulEquiv e₂.symm))
  have hcardAut : Nat.card (MulAut V₀) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Nat.card_congr (MulAut.congr eW₀).toEquiv, natCard_mulAut_zmod_prod_prime]
  let C : Subgroup (MulAut V₀) := (TauCeti.affineAction F).range
  have hcardC : Nat.card C = p ^ 2 - 1 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (affineAction_injective F)).toEquiv,
      Nat.card_units, hcardF]
  have hq_dvd_C : q ∣ Nat.card C := by
    rw [hcardC, (by zify [hp.one_le, Nat.one_le_pow 2 p hp.pos]; ring :
      p ^ 2 - 1 = (p - 1) * (p + 1))]
    exact dvd_mul_of_dvd_right hdvd (p - 1)
  obtain ⟨c₀_elem, hc₀_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd_C
  have hcard_zpow : Nat.card (Subgroup.zpowers c₀_elem) = q :=
    (Nat.card_zpowers c₀_elem).trans hc₀_ord
  let ψ₀ : Multiplicative (ZMod q) →* MulAut V₀ :=
    C.subtype.comp ((Subgroup.zpowers c₀_elem).subtype.comp
      (zmodMulEquivOfCard (isCyclic_of_prime_card hcard_zpow) hcard_zpow).toMonoidHom)
  have hψ₀_ne : ψ₀ ≠ 1 := fun h1 ↦ by
    have hinj₀ : Function.Injective ψ₀ := C.subtype_injective.comp
      ((Subgroup.subtype_injective _).comp (MulEquiv.injective _))
    have : Subsingleton (Multiplicative (ZMod q)) := ⟨fun a b ↦ hinj₀ (by rw [h1]; rfl)⟩
    exact absurd (hcardZ_q ▸ Finite.card_le_one_iff_subsingleton.mpr this) (not_le.mpr hq.one_lt)
  have hψ₀_le : ψ₀.range ≤ C := by rintro _ ⟨_, rfl⟩; exact Subtype.prop _
  let S₀ : Sylow q C := Classical.arbitrary (Sylow q C)
  let S₀_map : Subgroup (MulAut V₀) := (S₀ : Subgroup C).map C.subtype
  have hnot_dvd_rem : ¬ (q ∣ p ^ 2 - p) := by
    rw [sq, ← Nat.mul_sub_one]
    exact fun hd ↦ (hq.dvd_mul.mp hd).elim
      (fun hqp ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm) hndvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp_lt_sq : p < p ^ 2 := by nlinarith
  have hfac_eq : (Nat.card (MulAut V₀)).factorization q = (Nat.card C).factorization q := by
    rw [hcardAut, hcardC, Nat.factorization_mul (Nat.sub_pos_of_lt (by omega)).ne'
      (Nat.sub_pos_of_lt hp_lt_sq).ne', Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd_rem, add_zero]
  have hcardS₀_map : Nat.card S₀_map = q ^ (Nat.card (MulAut V₀)).factorization q := by
    rw [Subgroup.card_map_of_injective C.subtype_injective, Sylow.card_eq_multiplicity S₀, hfac_eq]
  let S_ref : Sylow q (MulAut V₀) := Sylow.ofCard S₀_map hcardS₀_map
  have hconj : ∀ ψ : Multiplicative (ZMod q) →* MulAut V₀, ψ ≠ 1 →
      ∃ ψ' : Multiplicative (ZMod q) →* MulAut V₀,
        ψ' ≠ 1 ∧ ψ'.range ≤ C ∧
        Nonempty ((V₀ ⋊[ψ] Multiplicative (ZMod q)) ≃* (V₀ ⋊[ψ'] Multiplicative (ZMod q))) := by
    intro ψ hψ
    obtain ⟨S, hleS⟩ := ((IsPGroup.of_card (n := 1) (by rw [pow_one, hcardZ_q])).of_surjective
      ψ.rangeRestrict ψ.rangeRestrict_surjective).exists_le_sylow
    obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq (MulAut V₀) S S_ref
    let ψ' : Multiplicative (ZMod q) →* MulAut V₀ := (MulAut.conj γ).toMonoidHom.comp ψ
    have hψ'_ne : ψ' ≠ 1 := fun h1 ↦ hψ <| DFunLike.ext _ _ fun x ↦
      (MulAut.conj γ).map_eq_one_iff.mp (by change ψ' x = 1; rw [h1]; rfl)
    have hψ'_le : ψ'.range ≤ C := by
      rintro _ ⟨x, rfl⟩
      have hmem : MulAut.conj γ (ψ x) ∈ (γ • S : Sylow q (MulAut V₀)) := by
        rw [Sylow.smul_def]; exact ⟨ψ x, hleS ⟨x, rfl⟩, rfl⟩
      exact Subgroup.map_subtype_le _ (hγ ▸ hmem)
    refine ⟨ψ', hψ'_ne, hψ'_le, ⟨semidirectProductCongr γ (MulEquiv.refl _) fun x v ↦ ?_⟩⟩
    change γ (ψ x v) = (γ * ψ x * γ⁻¹) (γ v); simp [MulAut.mul_apply]
  obtain ⟨ψ₁', hψ₁', hle₁', ⟨c₁⟩⟩ := hconj ψ₁ hψ₁
  obtain ⟨ψ₂', hψ₂', hle₂', ⟨c₂⟩⟩ := hconj ψ₂ hψ₂
  obtain ⟨m₁⟩ := mulEquiv_semidirect_of_le_affineAction hψ₁' hψ₀_ne hle₁' hψ₀_le
  obtain ⟨m₂⟩ := mulEquiv_semidirect_of_le_affineAction hψ₂' hψ₀_ne hle₂' hψ₀_le
  exact ⟨e₁.trans (c₁.trans (m₁.trans (m₂.symm.trans (c₂.symm.trans e₂.symm))))⟩

end Papers.arxiv_2408_08427

end
