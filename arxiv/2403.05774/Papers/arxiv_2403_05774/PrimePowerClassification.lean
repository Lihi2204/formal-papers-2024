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

public import PaperLib.GroupTheory.Finite.Crown.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2403_05774.Defs
public import Papers.arxiv_2403_05774.PrimePowerBound
public import Papers.arxiv_2403_05774.SemidirectFamily

import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.PGroup.ElemAbelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

/-!
# Classification of Groups with Prime-Power Proper Subgroups

This module formalizes the classification of finite groups $G$ with $|\pi(G)| \ge 2$ whose
nontrivial proper subgroups all have prime-power order (the equality case of Intro Bullet 4) from
Section 1 of Marius Tărnăuceanu, *On CLT and non-CLT groups* (`arXiv:2403.05774`), proved
unconditionally under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:
* `semidirect_of_isMinimalNormal_isComplement'`: splitting and irreducibility extraction from a
  minimal normal $p$-subgroup complemented by a prime-order subgroup.
* `forall_proper_isPrimePow_of_semidirectProduct`: backward direction showing every irreducible
  semidirect product $C_p^n \rtimes_\varphi C_q$ ($p \neq q$) has only prime-power nontrivial
  proper subgroups.
* `forall_proper_isPrimePow_iff`: full classification of equality cases into cyclic $C_{pq}$ and
  irreducible $C_p^n \rtimes_\varphi C_q$ ($p \neq q$, $1 \le n$, $\varphi \neq 1$).
* `cltDegree_eq_sum_factorization_add_two_div_iff_classification`: classification restated directly
  for equality in the CLT-degree lower bound.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Section 1, lines 82--89; note
  `main.tex` has no `\label` anchors):
  * Classification of equality cases (`C_{pq}` and irreducible `C_p^n \rtimes C_q`):
    `semidirect_of_isMinimalNormal_isComplement'`,
    `forall_proper_isPrimePow_of_semidirectProduct`, `forall_proper_isPrimePow_iff`,
    `cltDegree_eq_sum_factorization_add_two_div_iff_classification`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

open Group PaperLib
open scoped IsMulCommutative Pointwise

section Helpers

private lemma isPrimePow_dvd_prime_pow {m p k : ℕ} (hp : p.Prime) (hm : m ∣ p ^ k)
    (hm1 : m ≠ 1) : IsPrimePow m :=
  (hp.isPrimePow.pow (by rintro rfl; rw [pow_zero, Nat.dvd_one] at hm; exact hm1 hm)).dvd hm hm1

private lemma not_isPrimePow_of_primes_dvd {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) : ¬ IsPrimePow m := by
  intro hpp
  obtain ⟨r, _, hr, _, hcard_r⟩ := (isPrimePow_nat_iff m).mp hpp
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (hcard_r ▸ hpm))
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow (hcard_r ▸ hqm))
  exact hne (hpr.trans hqr.symm)

private lemma isPGroup_of_isPrimePow_of_prime_dvd {H : Type*} [Group H] {p : ℕ}
    (hp : p.Prime) (hpp : IsPrimePow (Nat.card H)) (hdvd : p ∣ Nat.card H) : IsPGroup p H := by
  obtain ⟨q, k, hq, _, hcard⟩ := (isPrimePow_nat_iff (Nat.card H)).mp hpp
  rw [← hcard] at hdvd
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)
  subst hpq
  exact IsPGroup.of_card hcard.symm

private lemma one_le_of_isIrreducibleGModule {q p n : ℕ}
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hirr : let _ := distribMulActionOfMulAutHom φ
      IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) : 1 ≤ n := by
  let _ := distribMulActionOfMulAutHom φ
  have := (isIrreducibleGModule_iff.mp hirr).1
  by_contra hn0
  have hn_zero : n = 0 := by omega
  subst hn_zero
  exact false_of_nontrivial_of_subsingleton (Fin 0 → ZMod p)

private lemma eq_one_of_prime_pow_prime {p n : ℕ} (hp : p.Prime) (hpow : (p ^ n).Prime) :
    n = 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn0' : n = 0 := by omega
    subst hn0'
    rw [pow_zero] at hpow
    exact absurd hpow Nat.not_prime_one
  · rfl
  · exfalso
    have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
    rcases hpow.eq_one_or_self_of_dvd p hdvd with h1 | hself
    · exact hp.ne_one h1
    · exact (lt_self_pow₀ hp.one_lt hn2).ne hself

private lemma sylow_ne_top_of_two_le_primeFactors {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hpf : 2 ≤ (Nat.card G).primeFactors.card) (P : Sylow p G) :
    (P : Subgroup G) ≠ ⊤ := by
  intro htop
  have hG_p : IsPGroup p G := by
    have := P.isPGroup
    rw [htop] at this
    exact this.of_equiv Subgroup.topEquiv
  obtain ⟨k, hk⟩ := hG_p.exists_card_eq
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero] at hk
    rw [hk, Nat.primeFactors_one, Finset.card_empty] at hpf
    omega
  · rw [hk, Nat.primeFactors_pow p hk0, (Fact.out : p.Prime).primeFactors,
      Finset.card_singleton] at hpf
    omega

private lemma card_semidirectProduct_zmod {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p))) :
    Nat.card (Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)) = p ^ n * q := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma mem_normalizer_of_subgroupOf {G : Type*} [Group G] {D P : Subgroup G}
    (hDP : D ≤ P) {x : G} (hxP : x ∈ P)
    (hxN : (⟨x, hxP⟩ : P) ∈ Subgroup.normalizer ((D.subgroupOf P : Subgroup P) : Set P)) :
    x ∈ Subgroup.normalizer (D : Set G) := by
  refine Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hgP : g ∈ P := hDP hg
    exact (Subgroup.mem_normalizer_iff.mp hxN ⟨g, hgP⟩).mp hg
  · have hxinv_P : x⁻¹ ∈ P := P.inv_mem hxP
    have hconj_P : x * g * x⁻¹ ∈ P := hDP hg
    have hgP : g ∈ P := by
      have heq : x⁻¹ * (x * g * x⁻¹) * x = g := by group
      exact heq ▸ P.mul_mem (P.mul_mem hxinv_P hconj_P) hxP
    exact (Subgroup.mem_normalizer_iff.mp hxN ⟨g, hgP⟩).mpr hg

private lemma not_isSimpleGroup_of_forall_proper_isPrimePow {G : Type*} [Group G] [Finite G]
    (hpf : 2 ≤ (Nat.card G).primeFactors.card)
    (hprop : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H)) :
    ¬ IsSimpleGroup G := by
  classical
  intro hsimp
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hpf)
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hp_dvd
  have hP_ne_top : (P : Subgroup G) ≠ ⊤ := sylow_ne_top_of_two_le_primeFactors hpf P
  have hP_norm_eq : Subgroup.normalizer (P : Set G) = (P : Subgroup G) := by
    by_cases htop : Subgroup.normalizer (P : Set G) = ⊤
    · have : P.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      exact ((hsimp.eq_bot_or_eq_top_of_normal P).elim hP_ne_bot hP_ne_top).elim
    · have hnorm_ne_bot : Subgroup.normalizer (P : Set G) ≠ ⊥ :=
        ne_bot_of_le_ne_bot hP_ne_bot Subgroup.le_normalizer
      have hpp := hprop (Subgroup.normalizer (P : Set G)) hnorm_ne_bot htop
      have hdvd : p ∣ Nat.card (Subgroup.normalizer (P : Set G)) := by
        obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
        have hk0 : k ≠ 0 := fun h0 ↦ hP_ne_bot (Subgroup.card_eq_one.mp (by rw [hk, h0, pow_zero]))
        exact (dvd_pow_self p hk0).trans (hk ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer)
      have hNP_p : IsPGroup p (Subgroup.normalizer (P : Set G)) :=
        isPGroup_of_isPrimePow_of_prime_dvd hp hpp hdvd
      exact (P.maximal_isPGroup.eq_of_le hNP_p Subgroup.le_normalizer).symm
  have hsylow_disj : ∀ P₁ P₂ : Sylow p G, P₁ ≠ P₂ → (P₁ : Subgroup G) ⊓ P₂ = ⊥ := by
    by_contra hne_disj
    push Not at hne_disj
    let _ := Fintype.ofFinite (Subgroup G)
    let S : Finset (Subgroup G) := Finset.univ.filter fun D ↦
      D ≠ ⊥ ∧ ∃ P₁ P₂ : Sylow p G, P₁ ≠ P₂ ∧ D = (P₁ : Subgroup G) ⊓ P₂
    have hS_ne : S.Nonempty := by
      obtain ⟨P₁, P₂, hne, hinf⟩ := hne_disj
      exact ⟨(P₁ : Subgroup G) ⊓ P₂, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hinf, P₁, P₂, hne, rfl⟩⟩
    obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image S (fun D ↦ Nat.card D) hS_ne
    obtain ⟨hD_ne_bot, P₁, P₂, hne12, hD_eq⟩ := (Finset.mem_filter.mp hD_mem).2
    have hD_le_1 : D ≤ P₁ := hD_eq ▸ inf_le_left
    have hD_le_2 : D ≤ P₂ := hD_eq ▸ inf_le_right
    have hD_lt_1 : D < P₁ := lt_of_le_of_ne hD_le_1 fun heq ↦
      hne12 (Sylow.ext (P₁.maximal_isPGroup.eq_of_le P₂.isPGroup (heq ▸ hD_le_2)))
    have hD_lt_2 : D < P₂ := lt_of_le_of_ne hD_le_2 fun heq ↦
      hne12 (Sylow.ext (P₂.maximal_isPGroup.eq_of_le P₁.isPGroup (heq ▸ hD_le_1))).symm
    have hD_sub_1_lt_top : D.subgroupOf P₁ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hD_lt_1.ne (le_antisymm hD_le_1 fun x hx ↦
        (Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : P₁))))
    have hD_sub_2_lt_top : D.subgroupOf P₂ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hD_lt_2.ne (le_antisymm hD_le_2 fun x hx ↦
        (Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : P₂))))
    have : IsNilpotent P₁ := P₁.isPGroup.isNilpotent
    have : IsNilpotent P₂ := P₂.isPGroup.isNilpotent
    obtain ⟨⟨x₁, hx₁P⟩, hx₁N, hx₁D⟩ := IsConcreteLE.exists_of_lt
      ((normalizerCondition_of_isNilpotent (G := P₁)) _ hD_sub_1_lt_top)
    obtain ⟨⟨x₂, hx₂P⟩, hx₂N, hx₂D⟩ := IsConcreteLE.exists_of_lt
      ((normalizerCondition_of_isNilpotent (G := P₂)) _ hD_sub_2_lt_top)
    have hx₁_norm : x₁ ∈ Subgroup.normalizer (D : Set G) :=
      mem_normalizer_of_subgroupOf hD_le_1 hx₁P hx₁N
    have hx₂_norm : x₂ ∈ Subgroup.normalizer (D : Set G) :=
      mem_normalizer_of_subgroupOf hD_le_2 hx₂P hx₂N
    have hP₁_ne_top : (P₁ : Subgroup G) ≠ ⊤ := sylow_ne_top_of_two_le_primeFactors hpf P₁
    have hD_ne_top : D ≠ ⊤ := fun htop ↦ hP₁_ne_top (top_le_iff.mp (htop ▸ hD_le_1))
    have hND_ne_bot : Subgroup.normalizer (D : Set G) ≠ ⊥ :=
      ne_bot_of_le_ne_bot hD_ne_bot Subgroup.le_normalizer
    have hND_ne_top : Subgroup.normalizer (D : Set G) ≠ ⊤ := fun htop ↦ by
      have : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      exact (hsimp.eq_bot_or_eq_top_of_normal D).elim hD_ne_bot hD_ne_top
    have hND_pp := hprop (Subgroup.normalizer (D : Set G)) hND_ne_bot hND_ne_top
    have hD_p : IsPGroup p D := P₁.isPGroup.to_le hD_le_1
    have hdvd_D : p ∣ Nat.card D := by
      obtain ⟨k, hk⟩ := hD_p.exists_card_eq
      have hk0 : k ≠ 0 := fun h0 ↦ hD_ne_bot (Subgroup.card_eq_one.mp (by rw [hk, h0, pow_zero]))
      exact (dvd_pow_self p hk0).trans hk.symm.dvd
    have hND_p : IsPGroup p (Subgroup.normalizer (D : Set G)) :=
      isPGroup_of_isPrimePow_of_prime_dvd hp hND_pp
        (hdvd_D.trans (Subgroup.card_dvd_of_le Subgroup.le_normalizer))
    obtain ⟨P₃, hND_le_P₃⟩ := hND_p.exists_le_sylow
    have hD_lt_13 : D < (P₁ : Subgroup G) ⊓ P₃ := lt_of_le_of_ne
      (le_inf hD_le_1 (Subgroup.le_normalizer.trans hND_le_P₃)) fun heq ↦
      hx₁D (heq ▸ ⟨hx₁P, hND_le_P₃ hx₁_norm⟩)
    have hD_lt_23 : D < (P₂ : Subgroup G) ⊓ P₃ := lt_of_le_of_ne
      (le_inf hD_le_2 (Subgroup.le_normalizer.trans hND_le_P₃)) fun heq ↦
      hx₂D (heq ▸ ⟨hx₂P, hND_le_P₃ hx₂_norm⟩)
    have hP₁₃ : P₁ = P₃ := by
      by_contra hne
      have hmem : (P₁ : Subgroup G) ⊓ P₃ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ne_bot_of_gt hD_lt_13, P₁, P₃, hne, rfl⟩
      exact (hD_max _ hmem).not_gt (Subgroup.card_lt_of_lt hD_lt_13)
    have hP₂₃ : P₂ = P₃ := by
      by_contra hne
      have hmem : (P₂ : Subgroup G) ⊓ P₃ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ne_bot_of_gt hD_lt_23, P₂, P₃, hne, rfl⟩
      exact (hD_max _ hmem).not_gt (Subgroup.card_lt_of_lt hD_lt_23)
    exact hne12 (hP₁₃.trans hP₂₃.symm)
  have hTI : TauCeti.IsTISubgroup (P : Subgroup G) := by
    rw [TauCeti.isTISubgroup_iff]
    intro g y hg hy hgy
    have hg_inv : g⁻¹ ∉ Subgroup.normalizer (P : Set G) := by
      rw [hP_norm_eq, Subgroup.inv_mem_iff]
      exact hg
    have hP_ne : g⁻¹ • P ≠ P := fun heq ↦ hg_inv (Sylow.smul_eq_iff_mem_normalizer.mp heq)
    have hdisj : (P : Subgroup G) ⊓ ((g⁻¹ • P : Sylow p G) : Subgroup G) = ⊥ :=
      hsylow_disj P (g⁻¹ • P) hP_ne.symm
    have hy_conj : y ∈ ((g⁻¹ • P : Sylow p G) : Subgroup G) := by
      change y ∈ MulAut.conj g⁻¹ • (P : Subgroup G)
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [MulAut.conj_apply] using hgy
    exact Subgroup.mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨hy, hy_conj⟩)
  have hK_norm : (TauCeti.frobeniusKernelSubgroup hTI).Normal :=
    TauCeti.frobeniusKernelSubgroup_normal hTI
  exact (hsimp.eq_bot_or_eq_top_of_normal _).elim
    (TauCeti.frobeniusKernelSubgroup_ne_bot hTI hP_ne_top)
    (TauCeti.frobeniusKernelSubgroup_ne_top hTI hP_ne_bot)

private lemma card_sup_of_normal_of_disjoint {G : Type*} [Group G]
    {N Q : Subgroup G} [N.Normal] (hdisj : Disjoint N Q) :
    Nat.card ↥(N ⊔ Q) = Nat.card N * Nat.card Q := by
  let N' : Subgroup ↥(N ⊔ Q) := N.subgroupOf (N ⊔ Q)
  let Q' : Subgroup ↥(N ⊔ Q) := Q.subgroupOf (N ⊔ Q)
  have hN'_norm : N'.Normal := Subgroup.normal_subgroupOf
  have hdisj' : Disjoint N' Q' := Subgroup.disjoint_def.mpr fun {x} hxN hxQ ↦
    Subtype.ext (Subgroup.disjoint_def.mp hdisj hxN hxQ)
  have hsup' : N' ⊔ Q' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_mul : x ∈ (N : Set G) * (Q : Set G) := by rwa [← Subgroup.normal_mul]
    obtain ⟨n, hn, q, hq, rfl⟩ := Set.mem_mul.mp hx_mul
    exact Subgroup.mul_mem_sup (show (⟨n, Subgroup.mem_sup_left hn⟩ : ↥(N ⊔ Q)) ∈ N' from hn)
      (show (⟨q, Subgroup.mem_sup_right hq⟩ : ↥(N ⊔ Q)) ∈ Q' from hq)
  have hcomp : N'.IsComplement' Q' := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj'
    (by rw [← Subgroup.normal_mul, hsup', Subgroup.coe_top])
  have heN : N' ≃* N := Subgroup.subgroupOfEquivOfLe le_sup_left
  have heQ : Q' ≃* Q := Subgroup.subgroupOfEquivOfLe le_sup_right
  rw [← hcomp.card_mul_card, Nat.card_congr heN.toEquiv, Nat.card_congr heQ.toEquiv]

end Helpers

/-- Extracting an irreducible semidirect decomposition $G \simeq_* C_p^n \rtimes_\varphi C_q$
from a minimal normal $p$-subgroup $N$ of order $p^n$ ($n \ge 1$) complemented by a subgroup $Q$ of
prime order $q$. -/
theorem semidirect_of_isMinimalNormal_isComplement' {G : Type*} [Group G] [Finite G]
    {N Q : Subgroup G} {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 1 ≤ n)
    (hN_min : PaperLib.Subgroup.IsMinimalNormal N) (hNP : IsPGroup p N)
    (hN_card : Nat.card N = p ^ n)
    (hQ_card : Nat.card Q = q) (hcomp : N.IsComplement' Q) :
    ∃ φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)),
      (let _ := distribMulActionOfMulAutHom φ
       IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) ∧
      Nonempty (G ≃* Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)) := by
  have hN_norm : N.Normal := hN_min.normal
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hN_nt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN_min.ne_bot
  have hZ_ne_bot : (Subgroup.center N).map N.subtype ≠ ⊥ := by
    have hZ := (hNP.bot_lt_center).ne'
    intro hbot
    apply hZ
    rw [eq_bot_iff]
    intro x hx
    have hx' : (x : G) ∈ (Subgroup.center N).map N.subtype :=
      Subgroup.mem_map_of_mem N.subtype hx
    rw [hbot, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx')
  have hZ_eq : (Subgroup.center N).map N.subtype = N :=
    (hN_min.eq_bot_or_eq_self inferInstance (Subgroup.map_subtype_le _)).resolve_left hZ_ne_bot
  have hN_comm : IsMulCommutative N := Subgroup.center_eq_top_iff.mp (by
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx : (x : G) ∈ (Subgroup.center N).map N.subtype := by rw [hZ_eq]; exact x.2
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    exact (Subtype.ext hyx : y = x) ▸ hy)
  let P₁ : Subgroup N :=
    { carrier := {x : N | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {a b} ha hb ↦ by
        change a ^ p = 1 at ha
        change b ^ p = 1 at hb
        change (a * b) ^ p = 1
        rw [(Commute.all a b).mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} ha ↦ by
        change a ^ p = 1 at ha
        change a⁻¹ ^ p = 1
        rw [inv_pow, ha, inv_one] }
  have hP₁_char : P₁.Characteristic := Subgroup.characteristic_iff_comap_le.mpr fun ϕ x hx ↦ by
    change (ϕ x) ^ p = 1 at hx
    change x ^ p = 1
    exact ϕ.injective (by rw [map_pow, hx, map_one])
  have hP₁_ne_bot : P₁.map N.subtype ≠ ⊥ := by
    have hp_dvd_N : p ∣ Nat.card N := by rw [hN_card]; exact dvd_pow_self p (by omega)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hp_dvd_N
    have hxP : x ∈ P₁ := by change x ^ p = 1; rw [← hx, pow_orderOf_eq_one]
    intro hbot
    have hx1 : x = 1 :=
      Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem N.subtype hxP))
    rw [hx1, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hP₁_eq : P₁.map N.subtype = N :=
    (hN_min.eq_bot_or_eq_self inferInstance (Subgroup.map_subtype_le _)).resolve_left hP₁_ne_bot
  have hN_exp : ∀ x : G, x ∈ N → x ^ p = 1 := fun x hx ↦ by
    have hx' : x ∈ P₁.map N.subtype := by rw [hP₁_eq]; exact hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx'
    exact Subtype.ext_iff.mp hy
  have hN_elem : N.IsElemAbelian p := Subgroup.isElemAbelian_iff.mpr ⟨hN_comm, hN_exp⟩
  have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card hQ_card
  let eQ' : Q ≃* Multiplicative (ZMod q) := hQ_card ▸ (zmodCyclicMulEquiv hQ_cyc).symm
  let _ := hN_elem.commGroup
  let _ := hN_elem.moduleZMod
  have hfin_N : Module.finrank (ZMod p) (Additive N) = n := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive N)
    rw [Nat.card_zmod, Nat.card_congr Additive.toMul, hN_card] at hc
    exact (Nat.pow_right_injective hp.one_lt hc).symm
  have : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod p) (Additive N) hfin_N
  let eAdd : Additive N ≃+ (Fin n → ZMod p) := b.equivFun.toAddEquiv
  let eN : N ≃* Multiplicative (Fin n → ZMod p) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul x))
      invFun := fun y ↦ Additive.toMul (eAdd.symm (Multiplicative.toAdd y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x₁ x₂ ↦ by simp [ofAdd_add] }
  let ψ : Q →* MulAut N :=
    (N.normalizerMonoidHom).comp (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))
  let eS : G ≃* N ⋊[ψ] Q := (SemidirectProduct.mulEquivSubgroup hcomp).symm
  let eFin := SemidirectProduct.congr' (φ₁ := ψ) eN eQ'
  let φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)) :=
    MonoidHom.comp (MulAut.congr eN) (ψ.comp eQ'.symm.toMonoidHom)
  let eG : G ≃* Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q) := eS.trans eFin
  refine ⟨φ, ?_, ⟨eG⟩⟩
  let instAct := distribMulActionOfMulAutHom φ
  let _ := N.conjugationAction
  have hirr_G : IsIrreducibleGModule G (Additive N) := hN_min.isIrreducibleGModule
  have hirr_G_iff := isIrreducibleGModule_iff.mp hirr_G
  refine (@isIrreducibleGModule_iff _ _ _ _ instAct).mpr ⟨?_, fun W hW ↦ ?_⟩
  · exact Finite.one_lt_card_iff_nontrivial.mp (by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      exact one_lt_pow₀ hp.one_lt (by omega))
  · let W' : AddSubgroup (Additive N) := W.comap eAdd.toAddMonoidHom
    have hW'_inv : ∀ (g : G) (w : Additive N), w ∈ W' → g • w ∈ W' := by
      intro g w hw
      obtain ⟨⟨a, b⟩, hg⟩ := hcomp.surjective g
      have hsmul_g : g • w = (b : G) • w := by
        rw [← hg, mul_smul]
        apply Additive.toMul.injective
        rw [Additive.toMul_smul]
        exact Subgroup.conjugationAction_coe_smul a (Additive.toMul ((b : G) • w))
      change eAdd (g • w) ∈ W
      rw [hsmul_g]
      have hconj_eq : eN (Additive.toMul ((b : G) • w)) =
          φ (eQ' b) (Multiplicative.ofAdd (eAdd w)) := by
        have h1 : φ (eQ' b) (Multiplicative.ofAdd (eAdd w)) =
            eN (ψ b (eN.symm (Multiplicative.ofAdd (eAdd w)))) := by
          simp [φ, eQ'.symm_apply_apply]
        have h2 : eN.symm (Multiplicative.ofAdd (eAdd w)) = Additive.toMul w := by simp [eN]
        rw [h1, h2]
        congr 1
        apply Subtype.ext
        rw [Additive.toMul_smul, Subgroup.coe_conjugationAction_smul]
        rfl
      have heq_smul : eAdd ((b : G) • w) = (φ (eQ' b) (Multiplicative.ofAdd (eAdd w))).toAdd := by
        rw [← hconj_eq]; simp [eN]
      rw [heq_smul, ← distribMulActionOfMulAutHom_smul φ (eQ' b) (eAdd w)]
      exact hW (eQ' b) (eAdd w) hw
    rcases hirr_G_iff.2 W' hW'_inv with hbot | htop
    · left
      rw [eq_bot_iff]
      intro v hv
      have hv' : eAdd.symm v ∈ W' := by simpa [W'] using hv
      rw [hbot, AddSubgroup.mem_bot] at hv'
      rw [AddSubgroup.mem_bot, ← eAdd.apply_symm_apply v, hv', map_zero]
    · right
      rw [eq_top_iff]
      intro v _
      have hv' : eAdd.symm v ∈ W' := htop ▸ trivial
      simpa [W'] using hv'

/-- Backward direction of the classification: any semidirect product
$C_p^n \rtimes_\varphi C_q$ with distinct primes $p \neq q$ and irreducible action of $C_q$ on
$C_p^n$ has all nontrivial proper subgroups of prime-power order. -/
theorem forall_proper_isPrimePow_of_semidirectProduct {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hirr : let _ := distribMulActionOfMulAutHom φ
      IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) :
    ∀ H : Subgroup (Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)),
      H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H) := by
  let _ := distribMulActionOfMulAutHom φ
  let N_t := Multiplicative (Fin n → ZMod p)
  let Q_t := Multiplicative (ZMod q)
  let G := N_t ⋊[φ] Q_t
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Finite G := Finite.of_equiv (N_t × Q_t) SemidirectProduct.equivProd.symm
  have hcard_N : Nat.card N_t = p ^ n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hcard_Q : Nat.card Q_t = q := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard_G : Nat.card G = p ^ n * q := by rw [SemidirectProduct.card, hcard_N, hcard_Q]
  intro H hH_bot hH_top
  by_contra hnot_pp
  have h1_lt : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hH_bot
  have hH_dvd : Nat.card H ∣ p ^ n * q := hcard_G ▸ Subgroup.card_subgroup_dvd_card H
  have hp_dvd : p ∣ Nat.card H := by
    by_contra hp_ndvd
    have hcop : Nat.Coprime (Nat.card H) (p ^ n) :=
      (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm.pow_right n
    have hH_dvd_q : Nat.card H ∣ q := hcop.dvd_of_dvd_mul_left hH_dvd
    rcases (Nat.dvd_prime hq).mp hH_dvd_q with h1 | hq_eq
    · omega
    · exact hnot_pp (hq_eq.symm ▸ hq.isPrimePow)
  have hq_dvd : q ∣ Nat.card H := by
    by_contra hq_ndvd
    have hcop : Nat.Coprime (Nat.card H) q := (hq.coprime_iff_not_dvd.mpr hq_ndvd).symm
    have hH_dvd_p : Nat.card H ∣ p ^ n := hcop.dvd_of_dvd_mul_right hH_dvd
    exact hnot_pp (isPrimePow_dvd_prime_pow hp hH_dvd_p (by omega))
  let π := SemidirectProduct.rightHom (N := N_t) (G := Q_t) (φ := φ)
  let f : H →* Q_t := π.comp H.subtype
  have hker_dvd : Nat.card f.ker ∣ p ^ n := by
    have hker_le : f.ker.map H.subtype ≤ SemidirectProduct.inl.range := by
      rintro x ⟨⟨y, hyH⟩, hy_ker, rfl⟩
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      exact hy_ker
    have hcard_map : Nat.card (f.ker.map H.subtype) = Nat.card f.ker :=
      Nat.card_congr (f.ker.equivMapOfInjective H.subtype H.subtype_injective).symm.toEquiv
    have hcard_inl :
        Nat.card (SemidirectProduct.inl (N := N_t) (G := Q_t) (φ := φ)).range = p ^ n := by
      rw [← hcard_N]
      exact (Nat.card_congr (Equiv.ofBijective
        (SemidirectProduct.inl (N := N_t) (G := Q_t) (φ := φ)).rangeRestrict
        ⟨fun _ _ hab ↦ SemidirectProduct.inl_injective (congrArg Subtype.val hab),
          fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩)).symm
    rw [← hcard_map, ← hcard_inl]
    exact Subgroup.card_dvd_of_le hker_le
  have hrange_dvd : Nat.card f.range ∣ q :=
    (Subgroup.card_subgroup_dvd_card f.range).trans hcard_Q.dvd
  have hmul_H : Nat.card f.ker * Nat.card f.range = Nat.card H :=
    Subgroup.card_ker_mul_card_range f
  have hq_range : q ∣ Nat.card f.range := by
    rw [← hmul_H] at hq_dvd
    have hcop : Nat.Coprime q (Nat.card f.ker) :=
      ((Nat.coprime_primes hq hp).mpr hne.symm).pow_right n |>.coprime_dvd_right hker_dvd
    exact hcop.dvd_of_dvd_mul_left hq_dvd
  have hrange_top : f.range = ⊤ := Subgroup.eq_top_of_card_eq f.range
    ((Nat.dvd_antisymm hrange_dvd hq_range).trans hcard_Q.symm)
  have hp_ker : p ∣ Nat.card f.ker := by
    rw [← hmul_H] at hp_dvd
    have hcop : Nat.Coprime p (Nat.card f.range) :=
      ((Nat.coprime_primes hp hq).mpr hne).coprime_dvd_right hrange_dvd
    exact hcop.dvd_of_dvd_mul_right hp_dvd
  have hker_ne_bot : f.ker ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hp_ker
    exact hp.not_dvd_one hp_ker
  let W : AddSubgroup (Fin n → ZMod p) := (H.comap SemidirectProduct.inl).toAddSubgroup
  have hW_ne_bot : W ≠ ⊥ := by
    obtain ⟨⟨x, hxH⟩, hx_ker, hx1⟩ := f.ker.bot_or_exists_ne_one.resolve_left hker_ne_bot
    have hx_inl : x ∈ (SemidirectProduct.inl (N := N_t) (G := Q_t) (φ := φ)).range := by
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      exact hx_ker
    obtain ⟨u, rfl⟩ := hx_inl
    have hu1 : u ≠ 1 := fun h ↦ hx1 (Subtype.ext (by simp [h]))
    intro hbot
    have hu_mem : Multiplicative.toAdd u ∈ W := hxH
    rw [hbot, AddSubgroup.mem_bot] at hu_mem
    exact hu1 (by rw [← ofAdd_toAdd u, hu_mem, ofAdd_zero])
  have hW_inv : ∀ (y : Q_t) (w : Fin n → ZMod p), w ∈ W → y • w ∈ W := by
    intro y w hw
    have hy_mem : y ∈ f.range := hrange_top ▸ Subgroup.mem_top y
    obtain ⟨⟨h, hhH⟩, hy_eq⟩ := MonoidHom.mem_range.mp hy_mem
    have hy_right : h.right = y := hy_eq
    have hwH : SemidirectProduct.inl (Multiplicative.ofAdd w) ∈ H := hw
    have hconj : h * SemidirectProduct.inl (Multiplicative.ofAdd w) * h⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hhH hwH) (H.inv_mem hhH)
    let a := h.left
    have hfac : h = SemidirectProduct.inl a * SemidirectProduct.inr y := by
      rw [← hy_right, SemidirectProduct.inl_left_mul_inr_right]
    have h1 : h * SemidirectProduct.inl (Multiplicative.ofAdd w) * h⁻¹ =
        SemidirectProduct.inl a * (SemidirectProduct.inr y *
          SemidirectProduct.inl (Multiplicative.ofAdd w) * SemidirectProduct.inr y⁻¹) *
          (SemidirectProduct.inl a)⁻¹ := by
      rw [hfac, mul_inv_rev, map_inv]
      simp only [mul_assoc]
    have hcomm_inl : Commute a (φ y (Multiplicative.ofAdd w)) := mul_comm _ _
    have hconj_eq : h * SemidirectProduct.inl (Multiplicative.ofAdd w) * h⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd (y • w)) := by
      rw [h1, ← SemidirectProduct.inl_aut, ← map_inv, ← map_mul, ← map_mul, hcomm_inl.eq,
        mul_assoc, mul_inv_cancel, mul_one, distribMulActionOfMulAutHom_smul, ofAdd_toAdd]
    change SemidirectProduct.inl (Multiplicative.ofAdd (y • w)) ∈ H
    exact hconj_eq ▸ hconj
  have hW_top : W = ⊤ := ((isIrreducibleGModule_iff.mp hirr).2 W hW_inv).resolve_left hW_ne_bot
  have hinl_le : (SemidirectProduct.inl (N := N_t) (G := Q_t) (φ := φ)).range ≤ H := by
    rintro _ ⟨u, rfl⟩
    exact (hW_top ▸ trivial : Multiplicative.toAdd u ∈ W)
  have hinr_le : (SemidirectProduct.inr (N := N_t) (G := Q_t) (φ := φ)).range ≤ H := by
    rintro _ ⟨y, rfl⟩
    have hy_mem : y ∈ f.range := hrange_top ▸ Subgroup.mem_top y
    obtain ⟨⟨h, hhH⟩, hy_eq⟩ := MonoidHom.mem_range.mp hy_mem
    have hy_right : h.right = y := hy_eq
    let a := h.left
    have h1 : h = SemidirectProduct.inl a * SemidirectProduct.inr y := by
      rw [← hy_right, SemidirectProduct.inl_left_mul_inr_right]
    have hfac : SemidirectProduct.inr y = (SemidirectProduct.inl a)⁻¹ * h := by
      rw [h1, inv_mul_cancel_left]
    rw [hfac]
    exact H.mul_mem (H.inv_mem (hinl_le ⟨a, rfl⟩)) hhH
  apply hH_top
  rw [eq_top_iff]
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact H.mul_mem (hinl_le ⟨x.left, rfl⟩) (hinr_le ⟨x.right, rfl⟩)

/-- Classification of finite groups whose nontrivial proper subgroups all have prime-power order:
a finite group $G$ with at least two prime factors has every nontrivial proper subgroup of
prime-power order if and only if either $G$ is cyclic of order $p q$ for distinct primes
$p \neq q$, or $G \simeq_* C_p^n \rtimes_\varphi C_q$ for distinct primes $p \neq q$, $1 \le n$,
and a nontrivial homomorphism $\varphi : C_q \to^* \mathrm{Aut}(C_p^n)$ making $C_p^n$ an
irreducible $C_q$-module. -/
theorem forall_proper_isPrimePow_iff (G : Type*) [Group G] [Finite G] :
    (2 ≤ (Nat.card G).primeFactors.card ∧
      ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H)) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ IsCyclic G ∧ Nat.card G = p * q) ∨
    (∃ (p q n : ℕ), p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ n ∧
      ∃ φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)),
        φ ≠ 1 ∧
        (let _ := distribMulActionOfMulAutHom φ
         IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) ∧
        Nonempty (G ≃* Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q))) := by
  classical
  constructor
  · rintro ⟨hpf, hprop⟩
    have hnot_simp : ¬ IsSimpleGroup G := not_isSimpleGroup_of_forall_proper_isPrimePow hpf hprop
    have hnt_G : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial]
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hpf)
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact lt_of_lt_of_le hp'.one_lt (Nat.le_of_dvd Nat.card_pos (Nat.dvd_of_mem_primeFactors hp))
    have htop_ns_ne_bot : (⊤ : NormalSubgroup G) ≠ ⊥ := fun hbot ↦ by
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      have htop_eq : (⊤ : Subgroup G) = ⊥ := congrArg NormalSubgroup.toSubgroup hbot
      exact hx (Subgroup.mem_bot.mp (htop_eq ▸ Subgroup.mem_top x))
    obtain ⟨A, hA_atom, -⟩ :=
      (IsAtomic.eq_bot_or_exists_atom_le (⊤ : NormalSubgroup G)).resolve_left htop_ns_ne_bot
    let N : Subgroup G := A.toSubgroup
    have hN_min : PaperLib.Subgroup.IsMinimalNormal N := (NormalSubgroup.isAtom_iff A).mp hA_atom
    have hN_norm : N.Normal := hN_min.normal
    have hN_ne_bot : N ≠ ⊥ := hN_min.ne_bot
    have hN_ne_top : N ≠ ⊤ := fun htop ↦ hnot_simp ⟨fun K hK ↦ by
      have : K ≤ N := htop ▸ le_top
      exact hN_min.eq_bot_or_eq_self hK this |>.imp_right (·.trans htop)⟩
    have hN_pp : IsPrimePow (Nat.card N) := hprop N hN_ne_bot hN_ne_top
    obtain ⟨p, n, hp, hn_pos, hN_card_pow⟩ := (isPrimePow_nat_iff (Nat.card N)).mp hN_pp
    have : Fact p.Prime := ⟨hp⟩
    have hNP : IsPGroup p N := IsPGroup.of_card hN_card_pow.symm
    obtain ⟨q, hq_mem, hqp⟩ : ∃ q ∈ (Nat.card G).primeFactors, q ≠ p := by
      by_contra hno
      push Not at hno
      have hsub : (Nat.card G).primeFactors ⊆ {p} := fun r hr ↦ Finset.mem_singleton.mpr (hno r hr)
      have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton p)
      omega
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_mem
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨Q⟩ := Sylow.nonempty (p := q) (G := G)
    have hQ_ne_bot : (Q : Subgroup G) ≠ ⊥ := Q.ne_bot_of_dvd_card hq_dvd
    have hdisj : Disjoint N (Q : Subgroup G) :=
      IsPGroup.disjoint_of_ne p q hqp.symm N Q hNP Q.isPGroup
    have hsup_top : N ⊔ (Q : Subgroup G) = ⊤ := by
      by_contra hne_top
      have hsup_pp := hprop (N ⊔ Q) (ne_bot_of_le_ne_bot hN_ne_bot le_sup_left) hne_top
      have hcard_sup : Nat.card ↥(N ⊔ (Q : Subgroup G)) = Nat.card N * Nat.card Q :=
        card_sup_of_normal_of_disjoint hdisj
      have hp_dvd_sup : p ∣ Nat.card ↥(N ⊔ (Q : Subgroup G)) := by
        rw [hcard_sup, ← hN_card_pow]
        exact (dvd_pow_self p hn_pos.ne').trans (dvd_mul_right _ _)
      have hq_dvd_sup : q ∣ Nat.card ↥(N ⊔ (Q : Subgroup G)) := by
        rw [hcard_sup]
        obtain ⟨b, hb⟩ := Q.isPGroup.exists_card_eq
        have hb0 : b ≠ 0 := fun h0 ↦ hQ_ne_bot (Subgroup.card_eq_one.mp (by rw [hb, h0, pow_zero]))
        exact (dvd_pow_self q hb0).trans (hb ▸ dvd_mul_left _ _)
      exact not_isPrimePow_of_primes_dvd hp hq hqp.symm hp_dvd_sup hq_dvd_sup hsup_pp
    have hcomp : N.IsComplement' (Q : Subgroup G) :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj (by
        rw [← Subgroup.normal_mul, hsup_top, Subgroup.coe_top])
    have hQ_card : Nat.card Q = q := by
      obtain ⟨b, hb⟩ := Q.isPGroup.exists_card_eq
      have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 ↦
        hQ_ne_bot (Subgroup.card_eq_one.mp (by rw [hb, h0, pow_zero]))
      by_cases hb1 : b = 1
      · rw [hb, hb1, pow_one]
      · exfalso
        have hq_dvd_Q : q ^ 1 ∣ Nat.card Q := by
          rw [hb, pow_one]; exact dvd_pow_self q hb0.ne'
        obtain ⟨Q₀, hQ₀_card, hQ₀_le⟩ := Sylow.exists_subgroup_card_pow_prime_le hq Q.1 hq_dvd_Q
        rw [pow_one] at hQ₀_card
        have hdisj₀ : Disjoint N Q₀ := Disjoint.mono_right hQ₀_le hdisj
        have hcard_sup₀ : Nat.card ↥(N ⊔ Q₀) = Nat.card N * Nat.card Q₀ :=
          card_sup_of_normal_of_disjoint hdisj₀
        have hlt_G : Nat.card ↥(N ⊔ Q₀) < Nat.card G := by
          rw [hcard_sup₀, ← hcomp.card_mul_card, hQ₀_card, hb]
          exact Nat.mul_lt_mul_of_pos_left (lt_self_pow₀ hq.one_lt (by omega)) Nat.card_pos
        have hne_top₀ : N ⊔ Q₀ ≠ ⊤ := fun htop ↦ by
          rw [htop, Subgroup.card_top] at hlt_G; exact lt_irrefl _ hlt_G
        have hpp₀ := hprop (N ⊔ Q₀) (ne_bot_of_le_ne_bot hN_ne_bot le_sup_left) hne_top₀
        have hp_dvd₀ : p ∣ Nat.card ↥(N ⊔ Q₀) := by
          rw [hcard_sup₀, ← hN_card_pow]
          exact (dvd_pow_self p hn_pos.ne').trans (dvd_mul_right _ _)
        have hq_dvd₀ : q ∣ Nat.card ↥(N ⊔ Q₀) := by
          rw [hcard_sup₀, hQ₀_card]
          exact dvd_mul_left _ _
        exact not_isPrimePow_of_primes_dvd hp hq hqp.symm hp_dvd₀ hq_dvd₀ hpp₀
    obtain ⟨φ, hirr, ⟨eG⟩⟩ := semidirect_of_isMinimalNormal_isComplement' hp hq hn_pos
      hN_min hNP hN_card_pow.symm hQ_card hcomp
    by_cases hφ1 : φ = 1
    · left
      subst hφ1
      let _ := distribMulActionOfMulAutHom (1 : Multiplicative (ZMod q) →*
        MulAut (Multiplicative (Fin n → ZMod p)))
      have htriv : ∀ (g : Multiplicative (ZMod q)) (v : Fin n → ZMod p), g • v = v :=
        fun g v ↦ by simp [distribMulActionOfMulAutHom_smul]
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero q := ⟨hq.ne_zero⟩
      have hprime_V : Nat.Prime (Nat.card (Fin n → ZMod p)) :=
        (IsIrreducibleGModule.prime_natCard_and_gEnd_eq_of_trivial hirr htriv).1
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hprime_V
      have hn1 : n = 1 := eq_one_of_prime_pow_prime hp hprime_V
      subst hn1
      let eProd : G ≃* Multiplicative (Fin 1 → ZMod p) × Multiplicative (ZMod q) :=
        eG.trans SemidirectProduct.mulEquivProd
      have hcard_1 : Nat.card (Multiplicative (Fin 1 → ZMod p)) = p := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_one]
      have hcard_2 : Nat.card (Multiplicative (ZMod q)) = q := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hcyc1 : IsCyclic (Multiplicative (Fin 1 → ZMod p)) := isCyclic_of_prime_card hcard_1
      have hcyc2 : IsCyclic (Multiplicative (ZMod q)) := isCyclic_of_prime_card hcard_2
      have hcop : Nat.Coprime (Nat.card (Multiplicative (Fin 1 → ZMod p)))
          (Nat.card (Multiplicative (ZMod q))) := by
        rw [hcard_1, hcard_2]; exact (Nat.coprime_primes hp hq).mpr hqp.symm
      have hcyc_prod : IsCyclic (Multiplicative (Fin 1 → ZMod p) × Multiplicative (ZMod q)) :=
        isCyclic_prod_iff.mpr ⟨hcyc1, hcyc2, hcop⟩
      have hcyc_G : IsCyclic G := (MulEquiv.isCyclic eProd).mpr hcyc_prod
      have hcard_G : Nat.card G = p * q := by
        rw [Nat.card_congr eProd.toEquiv, Nat.card_prod, hcard_1, hcard_2]
      exact ⟨p, q, hp, hq, hqp.symm, hcyc_G, hcard_G⟩
    · exact Or.inr ⟨p, q, n, hp, hq, hqp.symm, hn_pos, φ, hφ1, hirr, ⟨eG⟩⟩
  · rintro (⟨p, q, hp, hq, hne, _, hcard⟩ | ⟨p, q, n, hp, hq, hne, _, φ, _, hirr, ⟨eG⟩⟩)
    · have hpf : 2 ≤ (Nat.card G).primeFactors.card := by
        rw [hcard, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne)]
        simp
      refine ⟨hpf, fun H hbot htop ↦ ?_⟩
      have h1 : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hbot
      have hlt : Nat.card H < p * q := by
        rw [← hcard, ← Subgroup.card_top (G := G)]
        exact Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr htop)
      have hdvd : Nat.card H ∣ p * q := hcard ▸ Subgroup.card_subgroup_dvd_card H
      rcases (Nat.dvd_mul.mp hdvd) with ⟨a, b, ha, hb, hab⟩
      rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
      · omega
      · rw [← hab, one_mul]; exact hq.isPrimePow
      · rw [← hab, mul_one]; exact hp.isPrimePow
      · omega
    · have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero q := ⟨hq.ne_zero⟩
      have hcard_S : Nat.card (Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q)) =
          p ^ n * q := card_semidirectProduct_zmod hp hq φ
      have hn_pos : 1 ≤ n := one_le_of_isIrreducibleGModule φ hirr
      have hpf : 2 ≤ (Nat.card G).primeFactors.card := by
        rw [Nat.card_congr eG.toEquiv, hcard_S,
          Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) hq.ne_zero,
          Nat.primeFactors_pow p (by omega), hp.primeFactors, hq.primeFactors,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne)]
        simp
      refine ⟨hpf, fun H hbot htop ↦ ?_⟩
      let H' := H.map eG.toMonoidHom
      have hcard_eq : Nat.card H = Nat.card H' :=
        Nat.card_congr (H.equivMapOfInjective eG.toMonoidHom eG.injective).toEquiv
      have hH'_bot : H' ≠ ⊥ := fun h ↦ by
        have h1 : Nat.card H' = 1 := by rw [h, Subgroup.card_bot]
        exact hbot (Subgroup.card_eq_one.mp (hcard_eq.trans h1))
      have hH'_top : H' ≠ ⊤ := fun h ↦ htop (by
        have hcard_G : Nat.card H = Nat.card G := by
          rw [Nat.card_congr eG.toEquiv]
          have := congrArg (fun K : Subgroup _ ↦ Nat.card K) h
          rw [Subgroup.card_top] at this
          rwa [Subgroup.card_map_of_injective eG.injective] at this
        exact Subgroup.eq_top_of_card_eq H hcard_G)
      rw [hcard_eq]
      exact forall_proper_isPrimePow_of_semidirectProduct hp hq hne φ hirr H' hH'_bot hH'_top

/-- Combined CLT-degree equality classification: when `|G|` has at least two distinct prime
factors, `cltDegree G` attains the lower bound `(∑ v_p(|G|) + 2) / ∏ (v_p(|G|) + 1)` if and
only if $G$ is cyclic of order $p q$ or isomorphic to an irreducible semidirect product
$C_p^n \rtimes_\varphi C_q$ with $p \neq q$ primes and $1 \le n$. -/
theorem cltDegree_eq_sum_factorization_add_two_div_iff_classification (G : Type*) [Group G]
    [Finite G] (hpf : 2 ≤ (Nat.card G).primeFactors.card) :
    cltDegree G =
        ((∑ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p : ℝ)) + 2) /
          (∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1 : ℝ)) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ IsCyclic G ∧ Nat.card G = p * q) ∨
      (∃ (p q n : ℕ), p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ n ∧
        ∃ φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (Fin n → ZMod p)),
          φ ≠ 1 ∧
          (let _ := distribMulActionOfMulAutHom φ
           IsIrreducibleGModule (Multiplicative (ZMod q)) (Fin n → ZMod p)) ∧
          Nonempty (G ≃* Multiplicative (Fin n → ZMod p) ⋊[φ] Multiplicative (ZMod q))) := by
  rw [cltDegree_eq_sum_factorization_add_two_div_iff G hpf,
    ← forall_proper_isPrimePow_iff G, and_iff_right hpf]

end Papers.arxiv_2403_05774
