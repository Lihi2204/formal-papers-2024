module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2411_19837.Graphs
public import TauCeti.GroupTheory.TrivialIntersection
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import PaperLib.GroupTheory.PGroup.ElemAbelian
import PaperLib.GroupTheory.Subgroup.TrivialIntersection
import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Nilpotent
import Papers.arxiv_2411_19837.Aschbacher
import Papers.arxiv_2411_19837.AschbacherAbelian
import Papers.arxiv_2411_19837.Frobenius
import Papers.arxiv_2411_19837.Preliminaries
import Papers.arxiv_2411_19837.Thompson

/-!
# Distance from a Minimal Normal Subgroup in the Normalising Graph

This module formalizes Section 4 of Farrell and Parker (2024) on the distance $d(x, N)$ from a
non-trivial element $x \in G^{\#}$ to a minimal normal subgroup $N$ in the normalising graph
$\Gamma(G)$ of a finite soluble group $G$, completely under standard Lean axioms.

## Main declarations

* `setEdist_minimalNormal_le_one_of_involution` and `odd_card_centralizer_and_orderOf_of_gt_three`:
  involution distance bound $d(t, N) \le 1$, and oddness of $|C_G(y)|$ and $o(x)$ when
  $d(x, N) > 3$.
* `setEdist_minimalNormal_le_one_of_isPGroup_elem` and `coprime_orderOf_prime_of_gt_three`:
  $p$-element distance bound $d(z, N) \le 1$, and $\gcd(o(x), p) = 1$ when $d(x, N) > 3$.
* `fittingSubgroup_eq_centralizer_and_inf_bot_of_gt_three`: $F(G) = C_G(N)$,
  $C_G(y) \cap F(G) = 1$, and $\gcd(o(y), |F(G)|) = 1$.
* `isFrobeniusComplement_centralizer_sup_minimalNormal_of_gt_three`: $C_G(y) N$ is a Frobenius
  group with odd-order complement $C_G(y)$ and kernel $N$.
* `isCyclic_sylow_of_gt_three`: the Sylow $r$-subgroups of $G$ are cyclic.
* `normal_zpowers_sup_fittingSubgroup_of_gt_three`: $\langle y \rangle F(G) \trianglelefteq G$.
* `setEdist_minimalNormal_le_three_or_frobenius`: every non-trivial element $x \in G^{\#}$ of a
  finite soluble group $G$ satisfies $d(x, N) \le 3$, or $G$ is a Frobenius group.

## Source correspondence

* `Normalising_and_Permuting_Graphs.tex`, Section 4:
  - Lemma `\label{lem:odd order}`: `setEdist_minimalNormal_le_one_of_involution`,
    `odd_card_centralizer_and_orderOf_of_gt_three`.
  - Lemma `\label{p element}`: `setEdist_minimalNormal_le_one_of_isPGroup_elem`,
    `coprime_orderOf_prime_of_gt_three`.
  - Lemma `\label{lem:Fit1}`: `fittingSubgroup_eq_centralizer_and_inf_bot_of_gt_three`.
  - Lemma `\label{lem:Frob1}`:
    `isFrobeniusComplement_centralizer_sup_minimalNormal_of_gt_three`.
  - Lemma `\label{cyclic sylows}`: `isCyclic_sylow_of_gt_three`.
  - Lemma `\label{yF normal}`: `normal_zpowers_sup_fittingSubgroup_of_gt_three`.
  - Theorem `\label{norm distance}`: `setEdist_minimalNormal_le_three_or_frobenius`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19837

open Subgroup
open scoped Pointwise

/-! ### 0. Shared Private Helpers -/

private theorem setEdist_le_two_of_step {G : Type*} [Group G] {N : Subgroup G}
    {x w : NonTrivialElem G} (hxw : (normalisingGraph G).edist x w ≤ 1)
    (hw : setEdist (normalisingGraph G) w (subgroupVerts N) ≤ 1) :
    setEdist (normalisingGraph G) x (subgroupVerts N) ≤ 2 :=
  (setEdist_le_edist_add_setEdist _ _ _ _).trans <|
    (add_le_add hxw hw).trans (by norm_num)

private theorem setEdist_le_three_of_two_steps {G : Type*} [Group G] {N : Subgroup G}
    {x y z : NonTrivialElem G} (hxy : (normalisingGraph G).edist x y ≤ 1)
    (hyz : (normalisingGraph G).edist y z ≤ 1)
    (hz : setEdist (normalisingGraph G) z (subgroupVerts N) ≤ 1) :
    setEdist (normalisingGraph G) x (subgroupVerts N) ≤ 3 :=
  (setEdist_le_edist_add_setEdist _ _ _ _).trans <|
    (add_le_add hxy (setEdist_le_two_of_step hyz hz)).trans (by norm_num)

private theorem setEdist_le_one_of_commute_mem {G : Type*} [Group G] {N : Subgroup G}
    {z : NonTrivialElem G} {n : G} (hn : n ∈ N) (hn1 : n ≠ 1) (hcomm : Commute z.1 n) :
    setEdist (normalisingGraph G) z (subgroupVerts N) ≤ 1 :=
  setEdist_le_of_mem (h := ⟨n, hn1⟩) hn (normalisingGraph_edist_le_one_of_commute hcomm)

private theorem minimalNormal_exists_prime_elemAbelian {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p N ∧ N.IsElemAbelian p := by
  obtain ⟨hcomm, p, hp, hNp, hexp⟩ := hN.exists_prime_isPGroup_exponent_of_isSolvable
  exact ⟨p, hp, hNp, Subgroup.isElemAbelian_iff.mpr ⟨hcomm, hexp⟩⟩

private theorem mem_centralizer_singleton_iff {G : Type*} [Group G] {y g : G} :
    g ∈ Subgroup.centralizer ({y} : Set G) ↔ Commute y g := by
  simp [Subgroup.mem_centralizer_iff, Commute, SemiconjBy]

private theorem isPGroup_of_orderOf_pow_prime {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {z : G} {k : ℕ} (hord : orderOf z = p ^ k) :
    IsPGroup p (Subgroup.zpowers z) := by
  have : Fact p.Prime := ⟨hp⟩
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, hord])

private theorem odd_iff_no_involution {G : Type*} [Group G] [Finite G] :
    Odd (Nat.card G) ↔ ∀ t : G, orderOf t ≠ 2 := by
  constructor
  · intro hodd t ht
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (ht ▸ orderOf_dvd_natCard t))
  · intro hno
    by_contra hnot
    have h2 : 2 ∣ Nat.card G := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at h2
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2
    exact hno t ht

private theorem isComplement'_of_sup_eq_top_of_inf_eq_bot {G : Type*} [Group G]
    {N H : Subgroup G} [N.Normal] (hsup : N ⊔ H = ⊤) (hinf : N ⊓ H = ⊥) :
    N.IsComplement' H := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf) ?_
  rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top]

private theorem isCyclic_sylow_of_exists {G : Type*} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    {R₀ : Sylow r G} (hR₀ : IsCyclic R₀) (R : Sylow r G) : IsCyclic R := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G R₀ R
  let e : R₀ ≃* (g • R₀ : Sylow r G) :=
    { toFun := fun a ↦ ⟨g * a.1 * g⁻¹, by
        change g * a.1 * g⁻¹ ∈ (R₀ : Subgroup G).map (MulAut.conj g).toMonoidHom
        exact Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom a.2⟩
      invFun := fun a ↦ ⟨g⁻¹ * a.1 * g, by
        have ha : a.1 ∈ (R₀ : Subgroup G).map (MulAut.conj g).toMonoidHom := a.2
        rcases Subgroup.mem_map.mp ha with ⟨b, hb, hbg⟩
        have hb' : g⁻¹ * a.1 * g = b := by
          rw [← hbg, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
        exact hb' ▸ hb⟩
      left_inv := fun a ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun a ↦ Subtype.ext (by dsimp only; group)
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
  exact isCyclic_of_surjective e e.surjective

private theorem zpowers_eq_of_prime_order_in_isCyclic {C : Type*} [Group C] [Finite C]
    [IsCyclic C] {r : ℕ} (hr : r.Prime) {a b : C} (ha : orderOf a = r) (hb : orderOf b = r) :
    Subgroup.zpowers a = Subgroup.zpowers b := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hord_g : orderOf g = Nat.card C := orderOf_eq_card_of_forall_mem_zpowers hg
  have hmem_m : ∀ u : C, orderOf u = r → u ∈ Subgroup.zpowers (g ^ (Nat.card C / r)) := by
    intro u hu
    obtain ⟨k, hk⟩ := hg u
    have hk' : g ^ k = u := hk
    have hpow : g ^ (k * r) = 1 := by
      rw [zpow_mul, hk', zpow_natCast, ← hu, pow_orderOf_eq_one]
    have hdvd : (Nat.card C : ℤ) ∣ k * r := by
      rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hpow
    have hr_dvd : r ∣ Nat.card C := hu ▸ orderOf_dvd_natCard u
    have hmul : (Nat.card C / r) * r = Nat.card C := Nat.div_mul_cancel hr_dvd
    have hdvd' : ((Nat.card C / r : ℕ) : ℤ) ∣ k := by
      rw [← hmul, Nat.cast_mul] at hdvd
      exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr hr.ne_zero) hdvd
    obtain ⟨t, ht⟩ := hdvd'
    refine Subgroup.mem_zpowers_iff.mpr ⟨t, ?_⟩
    rw [← hk', ht, ← zpow_natCast, ← zpow_mul]
  have hcard_eq : ∀ u : C, orderOf u = r →
      Subgroup.zpowers u = Subgroup.zpowers (g ^ (Nat.card C / r)) := by
    intro u hu
    have hle : Subgroup.zpowers u ≤ Subgroup.zpowers (g ^ (Nat.card C / r)) :=
      Subgroup.zpowers_le.mpr (hmem_m u hu)
    have hr_dvd : r ∣ Nat.card C := hu ▸ orderOf_dvd_natCard u
    have hpos : 0 < Nat.card C := Nat.card_pos
    have hord_m : orderOf (g ^ (Nat.card C / r)) = r := by
      rw [orderOf_pow g, hord_g, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hr_dvd),
        Nat.div_div_self hr_dvd hpos.ne']
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hu, hord_m])
  exact (hcard_eq a ha).trans (hcard_eq b hb).symm

/-! ### 1. Involution Distance Bound and Odd Order -/

/-- If $N$ is a minimal normal subgroup of a group $G$ and $t \in G^{\#}$ is an involution, then
$d(t, N) \le 1$ in the normalising graph $\Gamma(G)$. -/
theorem setEdist_minimalNormal_le_one_of_involution {G : Type*} [Group G]
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (t : NonTrivialElem G) (ht : orderOf t.1 = 2) :
    setEdist (normalisingGraph G) t (subgroupVerts N) ≤ 1 := by
  have : N.Normal := hN.normal
  by_cases htN : t.1 ∈ N
  · exact setEdist_le_of_mem (h := t) htN (by simp)
  · obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
    have hn_ne : n ≠ 1 := fun h ↦ hn1 (Subtype.ext h)
    by_cases hcomm : Commute t.1 n
    · exact setEdist_le_one_of_commute_mem hnN hn_ne hcomm
    · have ht_sq : t.1 * t.1 = 1 := by simpa [sq, ht] using pow_orderOf_eq_one t.1
      have ht_inv : t.1⁻¹ = t.1 := inv_eq_of_mul_eq_one_left ht_sq
      let d : G := t.1 * (n⁻¹ * t.1 * n)
      have hd_mem : d ∈ N := by
        have hrew : d = (t.1 * n⁻¹ * t.1⁻¹) * n := by dsimp only [d]; rw [ht_inv]; group
        rw [hrew]
        exact N.mul_mem (‹N.Normal›.conj_mem n⁻¹ (N.inv_mem hnN) t.1) hnN
      have hd_ne : d ≠ 1 := fun hd1 ↦ hcomm <| by
        have h1 : n⁻¹ * t.1 * n = t.1 := mul_left_cancel (hd1.trans ht_sq.symm)
        calc t.1 * n = n * (n⁻¹ * t.1 * n) := by group
          _ = n * t.1 := by rw [h1]
      have hconj_d : t.1 * d * t.1⁻¹ = d⁻¹ := by
        have htd : t.1 * d = n⁻¹ * t.1 * n := by
          dsimp only [d]; rw [← mul_assoc, ht_sq, one_mul]
        have hd_inv : d⁻¹ = (n⁻¹ * t.1 * n) * t.1 := inv_eq_of_mul_eq_one_left <| by
          dsimp only [d]
          calc (n⁻¹ * t.1 * n) * t.1 * (t.1 * (n⁻¹ * t.1 * n))
              = (n⁻¹ * t.1 * n) * (t.1 * t.1) * (n⁻¹ * t.1 * n) := by group
            _ = (n⁻¹ * t.1 * n) * (n⁻¹ * t.1 * n) := by rw [ht_sq, mul_one]
            _ = n⁻¹ * (t.1 * t.1) * n := by group
            _ = 1 := by rw [ht_sq, mul_one, inv_mul_cancel]
        rw [htd, ht_inv, hd_inv]
      have ht_norm : t.1 ∈ Subgroup.normalizer (Subgroup.zpowers d : Set G) := by
        rw [Subgroup.mem_normalizer_iff]
        intro g
        constructor
        · intro hg
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          have hpow : t.1 * d ^ k * t.1⁻¹ = d ^ (-k) := by
            calc t.1 * d ^ k * t.1⁻¹ = (t.1 * d * t.1⁻¹) ^ k := by simp
              _ = (d⁻¹) ^ k := by rw [hconj_d]
              _ = d ^ (-k) := by rw [inv_zpow, zpow_neg]
          rw [hpow]
          exact Subgroup.mem_zpowers_iff.mpr ⟨-k, rfl⟩
        · intro hg
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
          have hpow : g = d ^ (-k) := by
            calc g = t.1⁻¹ * (t.1 * g * t.1⁻¹) * t.1 := by group
              _ = t.1 * d ^ k * t.1⁻¹ := by rw [← hk, ht_inv]
              _ = (t.1 * d * t.1⁻¹) ^ k := by simp
              _ = (d⁻¹) ^ k := by rw [hconj_d]
              _ = d ^ (-k) := by rw [inv_zpow, zpow_neg]
          rw [hpow]
          exact Subgroup.mem_zpowers_iff.mpr ⟨-k, rfl⟩
      have hed : (normalisingGraph G).edist t ⟨d, hd_ne⟩ ≤ 1 := by
        rw [SimpleGraph.edist_comm]
        exact normalisingGraph_edist_le_one_of_mem_normalizer ht_norm
      exact setEdist_le_of_mem (h := ⟨d, hd_ne⟩) hd_mem hed

/-- If $d(x, N) > 3$ for a minimal normal subgroup $N$ of a finite group $G$, and
$y \in \langle x \rangle$, then $|C_G(y)|$ and $o(x)$ are odd. -/
theorem odd_card_centralizer_and_orderOf_of_gt_three {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    {x y : NonTrivialElem G}
    (hx : 3 < setEdist (normalisingGraph G) x (subgroupVerts N))
    (hy_mem : y.1 ∈ Subgroup.zpowers x.1) :
    Odd (Nat.card ↥(Subgroup.centralizer ({y.1} : Set G))) ∧ Odd (orderOf x.1) := by
  have hodd_C : Odd (Nat.card ↥(Subgroup.centralizer ({y.1} : Set G))) := by
    rw [odd_iff_no_involution]
    intro t ht
    have ht_ord : orderOf t.1 = 2 := (Subgroup.orderOf_coe t).trans ht
    have ht_ne : t.1 ≠ 1 := fun h1 ↦ by simp [h1] at ht_ord
    have hxy : (normalisingGraph G).edist x y ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
    have hyt : (normalisingGraph G).edist y ⟨t.1, ht_ne⟩ ≤ 1 :=
      normalisingGraph_edist_le_one_of_commute (mem_centralizer_singleton_iff.mp t.2)
    have htN : setEdist (normalisingGraph G) ⟨t.1, ht_ne⟩ (subgroupVerts N) ≤ 1 :=
      setEdist_minimalNormal_le_one_of_involution hN ⟨t.1, ht_ne⟩ ht_ord
    exact not_lt_of_ge (setEdist_le_three_of_two_steps hxy hyt htN) hx
  have hx_mem_C : x.1 ∈ Subgroup.centralizer ({y.1} : Set G) := by
    rw [mem_centralizer_singleton_iff]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
    rw [← hk]
    exact (Commute.refl x.1).zpow_left k
  have hx_dvd : orderOf x.1 ∣ Nat.card ↥(Subgroup.centralizer ({y.1} : Set G)) := by
    have := orderOf_dvd_natCard (⟨x.1, hx_mem_C⟩ : ↥(Subgroup.centralizer ({y.1} : Set G)))
    simpa [Subgroup.orderOf_coe] using this
  exact ⟨hodd_C, hodd_C.of_dvd_nat hx_dvd⟩

/-! ### 2. Distance Bound for $p$-Elements -/

/-- If $N$ is a minimal normal $p$-subgroup of a finite group $G$ and $z \in G^{\#}$ is a
$p$-element, then $d(z, N) \le 1$ in $\Gamma(G)$. -/
theorem setEdist_minimalNormal_le_one_of_isPGroup_elem {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N)
    (z : NonTrivialElem G) (hz : IsPGroup p (Subgroup.zpowers z.1)) :
    setEdist (normalisingGraph G) z (subgroupVerts N) ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : N.Normal := hN.normal
  obtain ⟨P, hP_le⟩ := hz.exists_le_sylow
  have hzP : z.1 ∈ (P : Subgroup G) := hP_le (Subgroup.mem_zpowers z.1)
  have hNP : N ≤ (P : Subgroup G) := hNp.le_sylow_of_normal P
  have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup.isNilpotent
  have hN_sub_ne : N.subgroupOf (P : Subgroup G) ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
    have h1 : (⟨n, hNP hnN⟩ : (P : Subgroup G)) = 1 := Subgroup.mem_bot.mp (hbot ▸ hnN)
    exact hn1 (Subtype.ext (congrArg Subtype.val h1 : n = 1))
  have hinf_ne : N.subgroupOf (P : Subgroup G) ⊓ Subgroup.center (P : Subgroup G) ≠ ⊥ :=
    Group.IsNilpotent.inf_center_ne_bot_of_normal hN_sub_ne
  obtain ⟨⟨⟨n, hnP⟩, hn_mem⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf_ne
  have hn_ne : n ≠ 1 := fun h1 ↦ hn1 (Subtype.ext (Subtype.ext h1))
  have hcomm_P : (⟨z.1, hzP⟩ : (P : Subgroup G)) * ⟨n, hnP⟩ = ⟨n, hnP⟩ * ⟨z.1, hzP⟩ :=
    Subgroup.mem_center_iff.mp hn_mem.2 ⟨z.1, hzP⟩
  exact setEdist_le_one_of_commute_mem hn_mem.1 hn_ne (congrArg Subtype.val hcomm_P)

/-- If $N$ is a minimal normal $p$-subgroup of a finite group $G$ and $d(x, N) > 3$, then
$o(x)$ is coprime to $p$. -/
theorem coprime_orderOf_prime_of_gt_three {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N) {x : NonTrivialElem G}
    (hx : 3 < setEdist (normalisingGraph G) x (subgroupVerts N)) :
    Nat.Coprime (orderOf x.1) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  let k : ℕ := orderOf x.1 / p
  have hord : orderOf (x.1 ^ k) = p := by
    rw [orderOf_pow x.1, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd),
      Nat.div_div_self hdvd (orderOf_pos x.1).ne']
  have hw_ne : x.1 ^ k ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hord, h1, orderOf_one])
  let w : NonTrivialElem G := ⟨x.1 ^ k, hw_ne⟩
  have hw_p : IsPGroup p (Subgroup.zpowers w.1) :=
    isPGroup_of_orderOf_pow_prime hp (k := 1) (by simpa using hord)
  have hxw : (normalisingGraph G).edist x w ≤ 1 :=
    normalisingGraph_edist_le_one_of_mem_zpowers (Subgroup.pow_mem _ (Subgroup.mem_zpowers x.1) k)
  have hwN : setEdist (normalisingGraph G) w (subgroupVerts N) ≤ 1 :=
    setEdist_minimalNormal_le_one_of_isPGroup_elem hN hp hNp w hw_p
  exact not_lt_of_ge ((setEdist_le_two_of_step hxw hwN).trans (by norm_num : (2 : ℕ∞) ≤ 3)) hx

/-! ### 3. Fitting Subgroup Identification (Lemma `\label{lem:Fit1}`) -/

/-- If $d(x, N) > 3$ and $y \in \langle x \rangle$ has prime order, then $F(G) = C_G(N)$,
$C_G(y) \cap F(G) = 1$, and $\gcd(o(y), |F(G)|) = 1$. -/
theorem fittingSubgroup_eq_centralizer_and_inf_bot_of_gt_three {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    {x y : NonTrivialElem G}
    (hx : 3 < setEdist (normalisingGraph G) x (subgroupVerts N))
    (hy_mem : y.1 ∈ Subgroup.zpowers x.1) (hy_ord : (orderOf y.1).Prime) :
    Subgroup.fittingSubgroup G = Subgroup.centralizer (N : Set G) ∧
      Subgroup.centralizer ({y.1} : Set G) ⊓ Subgroup.fittingSubgroup G = ⊥ ∧
      Nat.Coprime (orderOf y.1) (Nat.card (Subgroup.fittingSubgroup G)) := by
  have : N.Normal := hN.normal
  have hC_norm : (Subgroup.centralizer (N : Set G)).Normal := Subgroup.normal_centralizer
  have hinf_CN : Subgroup.centralizer ({y.1} : Set G) ⊓ Subgroup.centralizer (N : Set G) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    by_contra hz1
    obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
    have hxy : (normalisingGraph G).edist x y ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
    have hyz : (normalisingGraph G).edist y ⟨z, hz1⟩ ≤ 1 :=
      normalisingGraph_edist_le_one_of_commute (mem_centralizer_singleton_iff.mp hz.1)
    have hzn : Commute z n := (Subgroup.mem_centralizer_iff.mp hz.2 n hnN).symm
    have hzN : setEdist (normalisingGraph G) ⟨z, hz1⟩ (subgroupVerts N) ≤ 1 :=
      setEdist_le_one_of_commute_mem hnN (fun h1 ↦ hn1 (Subtype.ext h1)) hzn
    exact not_lt_of_ge (setEdist_le_three_of_two_steps hxy hyz hzN) hx
  have hy_norm_C : y.1 ∈ Subgroup.normalizer (Subgroup.centralizer (N : Set G) : Set G) :=
    Subgroup.normalizer_eq_top_iff.mpr hC_norm ▸ Subgroup.mem_top y.1
  obtain ⟨hCN_nilp, hcop_CN⟩ :=
    isNilpotent_subgroup_of_fixedPointFree_conj hy_norm_C hy_ord hinf_CN
  have hCN_le_F : Subgroup.centralizer (N : Set G) ≤ Subgroup.fittingSubgroup G :=
    Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent (N := Subgroup.centralizer (N : Set G))
  have hNF : N ≤ Subgroup.fittingSubgroup G := hN.le_fittingSubgroup_of_isSolvable
  let F := Subgroup.fittingSubgroup G
  have hN_sub_ne : N.subgroupOf F ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
    have h1 : (⟨n, hNF hnN⟩ : F) = 1 := Subgroup.mem_bot.mp (hbot ▸ hnN)
    exact hn1 (Subtype.ext (congrArg Subtype.val h1 : n = 1))
  have hinf_Z_ne : N.subgroupOf F ⊓ Subgroup.center F ≠ ⊥ :=
    Group.IsNilpotent.inf_center_ne_bot_of_normal hN_sub_ne
  let K : Subgroup G := (N.subgroupOf F ⊓ Subgroup.center F).map F.subtype
  have hK_le_N : K ≤ N := fun _ hg ↦ by
    rcases Subgroup.mem_map.mp hg with ⟨a, ha, rfl⟩; exact ha.1
  have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ hinf_Z_ne <|
    (Subgroup.eq_bot_iff_forall _).mpr fun a ha ↦
      Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem F.subtype ha))
  have hK_norm : K.Normal := ⟨fun _ hg u ↦ by
    rcases Subgroup.mem_map.mp hg with ⟨a, ha, rfl⟩
    have huF : u * a.1 * u⁻¹ ∈ F :=
      (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem a.1 a.2 u
    refine Subgroup.mem_map.mpr ⟨⟨u * a.1 * u⁻¹, huF⟩, ⟨‹N.Normal›.conj_mem a.1 ha.1 u, ?_⟩, rfl⟩
    change (⟨u * a.1 * u⁻¹, huF⟩ : F) ∈ Subgroup.center F
    rw [Subgroup.mem_center_iff]
    intro b
    apply Subtype.ext
    have hubF : u⁻¹ * b.1 * u ∈ F := by
      simpa using (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem b.1 b.2 u⁻¹
    have hcomm' : (u⁻¹ * b.1 * u) * a.1 = a.1 * (u⁻¹ * b.1 * u) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp ha.2 ⟨u⁻¹ * b.1 * u, hubF⟩)
    change b.1 * (u * a.1 * u⁻¹) = (u * a.1 * u⁻¹) * b.1
    calc b.1 * (u * a.1 * u⁻¹) = u * ((u⁻¹ * b.1 * u) * a.1) * u⁻¹ := by group
      _ = u * (a.1 * (u⁻¹ * b.1 * u)) * u⁻¹ := by rw [hcomm']
      _ = (u * a.1 * u⁻¹) * b.1 := by group⟩
  have hK_eq_N : K = N := (hN.eq_bot_or_eq_self hK_norm hK_le_N).resolve_left hK_ne_bot
  have hF_le_CN : F ≤ Subgroup.centralizer (N : Set G) := fun f hf ↦ by
    rw [Subgroup.mem_centralizer_iff]
    intro n hn
    rcases Subgroup.mem_map.mp (hK_eq_N ▸ hn) with ⟨a, ha, rfl⟩
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp ha.2 ⟨f, hf⟩)).symm
  have hF_eq : Subgroup.fittingSubgroup G = Subgroup.centralizer (N : Set G) :=
    le_antisymm hF_le_CN hCN_le_F
  exact ⟨hF_eq, hF_eq ▸ hinf_CN, hF_eq ▸ hcop_CN⟩

/-! ### 4. Frobenius Structure of $C_G(y) N$ (Lemma `\label{lem:Frob1}`) -/

/-- If $d(x, N) > 3$ and $y \in \langle x \rangle$ has prime order, then $M = C_G(y) \sqcup N$ is a
Frobenius group with odd-order Frobenius complement $C_G(y)$ and Frobenius kernel $N$. -/
theorem isFrobeniusComplement_centralizer_sup_minimalNormal_of_gt_three
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) {x y : NonTrivialElem G}
    (hx : 3 < setEdist (normalisingGraph G) x (subgroupVerts N))
    (hy_mem : y.1 ∈ Subgroup.zpowers x.1) (hy_ord : (orderOf y.1).Prime) :
    let M : Subgroup G := Subgroup.centralizer ({y.1} : Set G) ⊔ N
    TauCeti.IsFrobeniusComplement ((Subgroup.centralizer ({y.1} : Set G)).subgroupOf M) ∧
      Odd (Nat.card ↥(Subgroup.centralizer ({y.1} : Set G))) ∧
      ∀ hC : TauCeti.IsFrobeniusComplement
          ((Subgroup.centralizer ({y.1} : Set G)).subgroupOf M),
        TauCeti.frobeniusKernelSubgroup hC.isTISubgroup = N.subgroupOf M := by
  intro M
  have : N.Normal := hN.normal
  obtain ⟨_, hinf_F, _⟩ :=
    fittingSubgroup_eq_centralizer_and_inf_bot_of_gt_three hN hx hy_mem hy_ord
  have hodd_C : Odd (Nat.card ↥(Subgroup.centralizer ({y.1} : Set G))) :=
    (odd_card_centralizer_and_orderOf_of_gt_three hN hx hy_mem).1
  let C : Subgroup G := Subgroup.centralizer ({y.1} : Set G)
  have hCN_bot : C ⊓ N = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left C hN.le_fittingSubgroup_of_isSolvable).trans hinf_F.le)
  let N_M : Subgroup M := N.subgroupOf M
  let C_M : Subgroup M := C.subgroupOf M
  have hinf_M : N_M ⊓ C_M = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro m hm
    exact Subtype.ext (Subgroup.mem_bot.mp (hCN_bot ▸ ⟨hm.2, hm.1⟩))
  have hsup_M : N_M ⊔ C_M = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hm : m.1 ∈ (N : Set G) * (C : Set G) := by
      rw [← Subgroup.normal_mul, sup_comm]
      exact m.2
    rcases Set.mem_mul.mp hm with ⟨n, hn, c, hc, hnc⟩
    have hm_eq : m = (⟨n, Subgroup.mem_sup_right hn⟩ : M) * ⟨c, Subgroup.mem_sup_left hc⟩ :=
      Subtype.ext hnc.symm
    rw [hm_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hc)
  have hcomp_M : N_M.IsComplement' C_M :=
    isComplement'_of_sup_eq_top_of_inf_eq_bot hsup_M hinf_M
  have hC_ne_bot : C_M ≠ ⊥ := fun hbot ↦ by
    have hyC : y.1 ∈ C := mem_centralizer_singleton_iff.mpr (Commute.refl y.1)
    have h1 : (⟨y.1, Subgroup.mem_sup_left hyC⟩ : M) = 1 := Subgroup.mem_bot.mp (hbot ▸ hyC)
    exact y.2 (congrArg Subtype.val h1)
  have hC_ne_top : C_M ≠ ⊤ := fun htop ↦ by
    obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
    have hnC : (⟨n, Subgroup.mem_sup_right hnN⟩ : M) ∈ C_M := htop.symm ▸ Subgroup.mem_top _
    have h1 : (⟨n, Subgroup.mem_sup_right hnN⟩ : M) = 1 := Subgroup.mem_bot.mp (hinf_M ▸ ⟨hnN, hnC⟩)
    exact hn1 (Subtype.ext (congrArg Subtype.val h1 : n = 1))
  have hfpf : ∀ d : C_M, d ≠ 1 →
      MonoidHom.FixedPointFree (MulAut.conjNormal (d : M) : MulAut N_M) := by
    intro d hd n hn
    by_contra hn1
    have hd_ne : (d : G) ≠ 1 := fun h1 ↦ hd (Subtype.ext (Subtype.ext h1))
    have hn_ne : (n : G) ≠ 1 := fun h1 ↦ hn1 (Subtype.ext (Subtype.ext h1))
    have hcomm_dn : Commute (d : G) (n : G) :=
      mul_inv_eq_iff_eq_mul.mp (congrArg (fun a : N_M ↦ (a.1 : G)) hn)
    have hxy : (normalisingGraph G).edist x y ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
    have hyd : (normalisingGraph G).edist y ⟨(d : G), hd_ne⟩ ≤ 1 :=
      normalisingGraph_edist_le_one_of_commute (mem_centralizer_singleton_iff.mp d.2)
    have hdN : setEdist (normalisingGraph G) ⟨(d : G), hd_ne⟩ (subgroupVerts N) ≤ 1 :=
      setEdist_le_one_of_commute_mem n.2 hn_ne hcomm_dn
    exact not_lt_of_ge (setEdist_le_three_of_two_steps hxy hyd hdN) hx
  have hFrob : TauCeti.IsFrobeniusComplement C_M :=
    TauCeti.isFrobeniusComplement_of_isComplement'_of_fixedPointFree hcomp_M
      hC_ne_bot hC_ne_top hfpf
  exact ⟨hFrob, hodd_C, fun hC ↦
    TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' hC.isTISubgroup hcomp_M⟩

/-! ### 5. Cyclic Sylow $r$-Subgroups -/

/-- If $d(x, N) > 3$ and $y \in \langle x \rangle$ has prime order $r$, then every Sylow
$r$-subgroup of $G$ is cyclic. -/
theorem isCyclic_sylow_of_gt_three {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) {x y : NonTrivialElem G}
    (hx : 3 < setEdist (normalisingGraph G) x (subgroupVerts N))
    (hy_mem : y.1 ∈ Subgroup.zpowers x.1) {r : ℕ} [hr : Fact r.Prime]
    (hy_ord : orderOf y.1 = r) (R : Sylow r G) :
    IsCyclic R := by
  have hy_p : IsPGroup r (Subgroup.zpowers y.1) :=
    isPGroup_of_orderOf_pow_prime hr.out (k := 1) (by simpa using hy_ord)
  obtain ⟨R₀, hR₀_le⟩ := hy_p.exists_le_sylow
  refine isCyclic_sylow_of_exists (R₀ := R₀) ?_ R
  by_contra hnc
  obtain ⟨hFrob, hodd_C, _⟩ :=
    isFrobeniusComplement_centralizer_sup_minimalNormal_of_gt_three hN hx hy_mem
      (hy_ord ▸ hr.out)
  have hr_dvd_C : r ∣ Nat.card ↥(Subgroup.centralizer ({y.1} : Set G)) := by
    have hyC : y.1 ∈ Subgroup.centralizer ({y.1} : Set G) :=
      mem_centralizer_singleton_iff.mpr (Commute.refl y.1)
    have := orderOf_dvd_natCard (⟨y.1, hyC⟩ : ↥(Subgroup.centralizer ({y.1} : Set G)))
    simpa [Subgroup.orderOf_coe, hy_ord] using this
  have hr2 : r ≠ 2 := fun h2 ↦
    Nat.not_even_iff_odd.mpr hodd_C (even_iff_two_dvd.mpr (h2 ▸ hr_dvd_C))
  let yR : R₀ := ⟨y.1, hR₀_le (Subgroup.mem_zpowers y.1)⟩
  have hyR_ord : orderOf yR = r := (Subgroup.orderOf_coe yR).symm.trans hy_ord
  obtain ⟨z, _, hcomm, _, _, hE_card, hE_nc⟩ :=
    exists_elemAbelian_sq_containing_of_not_isCyclic hr.out hr2 R₀.isPGroup hnc hyR_ord
  let E : Subgroup R₀ := Subgroup.closure ({yR, z} : Set R₀)
  let M : Subgroup G := Subgroup.centralizer ({y.1} : Set G) ⊔ N
  let C_M : Subgroup M := (Subgroup.centralizer ({y.1} : Set G)).subgroupOf M
  have hE_le_C : E.map (R₀ : Subgroup G).subtype ≤ Subgroup.centralizer ({y.1} : Set G) := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro a ha
    rcases ha with rfl | rfl
    · exact mem_centralizer_singleton_iff.mpr (Commute.refl y.1)
    · exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hcomm)
  let f : E →* C_M :=
    { toFun := fun a ↦
        let haC : (a.1 : G) ∈ Subgroup.centralizer ({y.1} : Set G) :=
          hE_le_C (Subgroup.mem_map_of_mem (R₀ : Subgroup G).subtype a.2)
        ⟨⟨(a.1 : G), Subgroup.mem_sup_left haC⟩, haC⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hf_inj : Function.Injective f := fun _ _ hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun u : C_M ↦ (u.1 : G)) hab))
  have hrange_p : IsPGroup r f.range :=
    (IsPGroup.of_card hE_card : IsPGroup r E).of_surjective f.rangeRestrict
      f.rangeRestrict_surjective
  obtain ⟨S, hS_le⟩ := hrange_p.exists_le_sylow
  have : IsCyclic S := frobenius_sylow_of_odd_isCyclic hFrob hr2 S
  have : IsCyclic f.range :=
    isCyclic_of_injective (Subgroup.inclusion hS_le) (Subgroup.inclusion_injective hS_le)
  exact hE_nc (isCyclic_of_injective f.rangeRestrict (fun _ _ h ↦ hf_inj (congrArg Subtype.val h)))

/-! ### 6. Normality of $\langle y \rangle F(G)$ (Lemma `\label{yF normal}`) -/

private theorem pCore_quotient_fitting_eq_bot_of_minimalNormal_prime
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N)
    (hF_eq : Subgroup.fittingSubgroup G = Subgroup.centralizer (N : Set G)) :
    Subgroup.pCore p (G ⧸ Subgroup.fittingSubgroup G) = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : N.Normal := hN.normal
  let F := Subgroup.fittingSubgroup G
  let π : G →* G ⧸ F := QuotientGroup.mk' F
  let Qbar : Subgroup (G ⧸ F) := Subgroup.pCore p (G ⧸ F)
  let P : Subgroup G := Qbar.comap π
  have hP_norm : P.Normal := Subgroup.Normal.comap (Subgroup.instNormalPCore p) π
  have hFP : F ≤ P := fun f hf ↦ by
    change π f ∈ Qbar
    have h1 : π f = 1 := (QuotientGroup.eq_one_iff f).mpr hf
    rw [h1]
    exact Qbar.one_mem
  have hNP : N ≤ P := hN.le_fittingSubgroup_of_isSolvable.trans hFP
  obtain ⟨S_P⟩ : Nonempty (Sylow p P) := inferInstance
  have hN_sub_p : IsPGroup p (N.subgroupOf P) := by
    let ι : N.subgroupOf P →* N :=
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl }
    refine hNp.of_injective ι fun a b h ↦ ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun u : N ↦ (u : G)) h))
  have hN_sub_le_SP : N.subgroupOf P ≤ (S_P : Subgroup P) := hN_sub_p.le_sylow_of_normal S_P
  let K_G : Subgroup G := (S_P : Subgroup P).map P.subtype
  have hKG_le_P : K_G ≤ P := fun _ hg ↦ by
    rcases Subgroup.mem_map.mp hg with ⟨a, _, rfl⟩; exact a.2
  have hKG_map_eq : K_G.map π = Qbar := by
    apply le_antisymm
    · intro _ hq
      rcases Subgroup.mem_map.mp hq with ⟨g, hg, rfl⟩
      exact hKG_le_P hg
    · let ψ : P →* Qbar :=
        { toFun := fun a ↦ ⟨π a.1, a.2⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
      have hψ_surj : Function.Surjective ψ := fun q ↦ by
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective F q.1
        have hgP : g ∈ P := by change π g ∈ Qbar; rw [hg]; exact q.2
        exact ⟨⟨g, hgP⟩, Subtype.ext hg⟩
      have hmap_eq : ((S_P : Subgroup P).map ψ).map Qbar.subtype = K_G.map π := by
        ext q
        simp only [Subgroup.mem_map, K_G, ψ, MonoidHom.coe_mk, OneHom.coe_mk,
          Subgroup.coe_subtype]
        constructor
        · rintro ⟨⟨u, hu⟩, ⟨a, ha, haEq⟩, hq⟩
          have haq : π a.1 = q := (congrArg Subtype.val haEq).trans hq
          exact ⟨a.1, ⟨a, ha, rfl⟩, haq⟩
        · rintro ⟨g, ⟨a, ha, hga⟩, hgq⟩
          exact ⟨⟨π a.1, a.2⟩, ⟨a, ha, rfl⟩, by rw [← hgq, ← hga]⟩
      have hS_map_top : (S_P : Subgroup P).map ψ = ⊤ := by
        have hind_dvd : ((S_P : Subgroup P).map ψ).index ∣ (S_P : Subgroup P).index :=
          Subgroup.index_map_dvd (S_P : Subgroup P) hψ_surj
        have hnot_dvd : ¬ p ∣ (S_P : Subgroup P).index := S_P.not_dvd_index
        have hnot_dvd' : ¬ p ∣ ((S_P : Subgroup P).map ψ).index :=
          fun h ↦ hnot_dvd (h.trans hind_dvd)
        have hidx_dvd_Q : ((S_P : Subgroup P).map ψ).index ∣ Nat.card Qbar :=
          Subgroup.index_dvd_card _
        obtain ⟨m, hm⟩ := (Subgroup.isPGroup_pCore p (G ⧸ F)).exists_card_eq
        rw [hm] at hidx_dvd_Q
        have hcop : Nat.Coprime p (((S_P : Subgroup P).map ψ).index) :=
          hp.coprime_iff_not_dvd.mpr hnot_dvd'
        exact Subgroup.index_eq_one.mp
          (Nat.eq_one_of_dvd_coprimes (hcop.pow_left m) hidx_dvd_Q dvd_rfl)
      rw [← hmap_eq, hS_map_top]
      intro q hq
      exact Subgroup.mem_map.mpr ⟨⟨q, hq⟩, Subgroup.mem_top _, rfl⟩
  have hP_eq_sup : K_G ⊔ F = P := by
    apply le_antisymm (sup_le hKG_le_P hFP)
    intro g hg
    have hπg : π g ∈ K_G.map π := hKG_map_eq.symm ▸ hg
    rcases Subgroup.mem_map.mp hπg with ⟨k, hk, hkg⟩
    have hfk : k⁻¹ * g ∈ F := by
      have h1 : π (k⁻¹ * g) = 1 := by rw [map_mul, map_inv, hkg, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff (k⁻¹ * g)).mp h1
    have hg_eq : g = k * (k⁻¹ * g) := by group
    rw [hg_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hfk)
  have hCN_P_ne_bot : N ⊓ Subgroup.centralizer (P : Set G) ≠ ⊥ := by
    have : Group.IsNilpotent (S_P : Subgroup P) := S_P.isPGroup.isNilpotent
    let N_S : Subgroup S_P := (N.subgroupOf P).subgroupOf (S_P : Subgroup P)
    have hNS_ne : N_S ≠ ⊥ := fun hbot ↦ by
      obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
      have h1 : (⟨⟨n, hNP hnN⟩, hN_sub_le_SP hnN⟩ : S_P) = 1 := Subgroup.mem_bot.mp (hbot ▸ hnN)
      exact hn1 (Subtype.ext (congrArg (fun a : S_P ↦ (a.1 : G)) h1 : n = 1))
    have hinf_ne : N_S ⊓ Subgroup.center S_P ≠ ⊥ :=
      Group.IsNilpotent.inf_center_ne_bot_of_normal hNS_ne
    obtain ⟨⟨⟨⟨n, hnP⟩, hnS⟩, hn_mem⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf_ne
    have hn_ne : n ≠ 1 := fun h1 ↦ hn1 (Subtype.ext (Subtype.ext (Subtype.ext h1)))
    have hn_cent_P : n ∈ Subgroup.centralizer (P : Set G) := by
      rw [← hP_eq_sup, Subgroup.mem_centralizer_iff]
      intro g hg
      have hKG_le : K_G ≤ Subgroup.centralizer ({n} : Set G) := fun _ hk ↦ by
        rcases Subgroup.mem_map.mp hk with ⟨a, ha, rfl⟩
        rw [mem_centralizer_singleton_iff]
        exact (congrArg (fun u : S_P ↦ (u.1 : G))
          (Subgroup.mem_center_iff.mp hn_mem.2 ⟨a, ha⟩)).symm
      have hF_le : F ≤ Subgroup.centralizer ({n} : Set G) := fun f hf ↦
        mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp (hF_eq ▸ hf) n hn_mem.1)
      exact (mem_centralizer_singleton_iff.mp (sup_le hKG_le hF_le hg)).symm
    exact Subgroup.ne_bot_iff_exists_ne_one.mpr
      ⟨⟨n, hn_mem.1, hn_cent_P⟩, fun h ↦ hn_ne (congrArg Subtype.val h)⟩
  have hCP_norm : (Subgroup.centralizer (P : Set G)).Normal := Subgroup.normal_centralizer
  have hinf_eq_N : N ⊓ Subgroup.centralizer (P : Set G) = N :=
    (hN.eq_bot_or_eq_self inferInstance inf_le_left).resolve_left hCN_P_ne_bot
  have hP_le_F : P ≤ F := by
    change P ≤ Subgroup.fittingSubgroup G
    rw [hF_eq]
    intro g hg n hn
    exact (Subgroup.mem_centralizer_iff.mp (hinf_eq_N ▸ hn).2 g hg).symm
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F q
  exact (QuotientGroup.eq_one_iff g).mpr (hP_le_F hq)

private theorem isCyclic_sylow_quotient {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) [F.Normal] {r : ℕ} [Fact r.Prime]
    (hcyc : ∀ R : Sylow r G, IsCyclic R) (Rbar : Sylow r (G ⧸ F)) :
    IsCyclic Rbar := by
  obtain ⟨R⟩ : Nonempty (Sylow r G) := inferInstance
  let π : G →* G ⧸ F := QuotientGroup.mk' F
  let R' : Sylow r (G ⧸ F) := Sylow.mapSurjective (QuotientGroup.mk'_surjective F) R
  have hR'_cyc : IsCyclic R' := by
    let φ : R →* R' :=
      (π.comp (R : Subgroup G).subtype).codRestrict (R' : Subgroup (G ⧸ F)) fun a ↦ by
        change π a.1 ∈ (Sylow.mapSurjective (QuotientGroup.mk'_surjective F) R : Subgroup (G ⧸ F))
        rw [Sylow.coe_mapSurjective]
        exact Subgroup.mem_map_of_mem π a.2
    have hφ_surj : Function.Surjective φ := fun b ↦ by
      let bval : G ⧸ F := b.1
      have hb : bval ∈
          (Sylow.mapSurjective (QuotientGroup.mk'_surjective F) R : Subgroup (G ⧸ F)) := b.2
      rw [Sylow.coe_mapSurjective] at hb
      rcases Subgroup.mem_map.mp hb with ⟨a, ha, hEq⟩
      exact ⟨⟨a, ha⟩, Subtype.ext hEq⟩
    have : IsCyclic R := hcyc R
    exact isCyclic_of_surjective φ hφ_surj
  exact isCyclic_sylow_of_exists hR'_cyc Rbar

private theorem aschbacher_quotient_no_fixed_point {G : Type*} [Group G] [Finite G]
    {N F : Subgroup G} [N.Normal] [F.Normal] {p t r : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hr : r.Prime) (hpt : p ≠ t) (hpr : p ≠ r) (htr : t ≠ r)
    (hNelem : N.IsElemAbelian p) (hNF : N ≤ F)
    (hF_eq : F = Subgroup.centralizer (N : Set G))
    {y : G} (hinf_F : Subgroup.centralizer ({y} : Set G) ⊓ F = ⊥)
    (hybar_ord : orderOf (QuotientGroup.mk' F y) = r)
    {Q₁ : Subgroup (G ⧸ F)} (hQ₁_p : IsPGroup t Q₁)
    (hQ₁_inv : ∀ a ∈ Subgroup.zpowers (QuotientGroup.mk' F y), ∀ b ∈ Q₁, a * b * a⁻¹ ∈ Q₁)
    (hQ₁_nc : ¬ (Subgroup.zpowers (QuotientGroup.mk' F y) ≤
      Subgroup.centralizer (Q₁ : Set (G ⧸ F))))
    (hFerm : t = 2 ∧ Nat.IsFermatPrime r → IsMulCommutative Q₁) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact t.Prime := ⟨ht⟩
  let π : G →* G ⧸ F := QuotientGroup.mk' F
  let ybar : G ⧸ F := π y
  let X : Subgroup (G ⧸ F) := Subgroup.zpowers ybar
  have hX_card : Nat.card X = r := by rw [Nat.card_zpowers, hybar_ord]
  have hQX_inf : Q₁ ⊓ X = ⊥ := by
    obtain ⟨k, hk⟩ := hQ₁_p.exists_card_eq
    have hd1 : Nat.card ↥(Q₁ ⊓ X) ∣ t ^ k := hk ▸ Subgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card ↥(Q₁ ⊓ X) ∣ r := hX_card ▸ Subgroup.card_dvd_of_le inf_le_right
    have hcop : Nat.Coprime (t ^ k) r :=
      (ht.coprime_iff_not_dvd.mpr fun hd ↦
        htr ((hr.eq_one_or_self_of_dvd t hd).resolve_left ht.ne_one)).pow_left k
    exact Subgroup.eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes hcop hd1 hd2)
  let φ : X →* MulAut Q₁ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟨a.1 * b.1 * a.1⁻¹, hQ₁_inv a.1 a.2 b.1 b.2⟩
          invFun := fun b ↦ ⟨a.1⁻¹ * b.1 * a.1, by
            simpa using hQ₁_inv a.1⁻¹ (X.inv_mem a.2) b.1 b.2⟩
          left_inv := fun b ↦ Subtype.ext (by dsimp only; group)
          right_inv := fun b ↦ Subtype.ext (by dsimp only; group)
          map_mul' := fun b c ↦ Subtype.ext (by
            change a.1 * (b.1 * c.1) * a.1⁻¹ = (a.1 * b.1 * a.1⁻¹) * (a.1 * c.1 * a.1⁻¹)
            group) }
      map_one' := MulEquiv.ext fun b ↦ Subtype.ext (by simp)
      map_mul' := fun a b ↦ MulEquiv.ext fun c ↦ Subtype.ext (by simp [mul_assoc]) }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hr.eq_one_or_self_of_dvd _
        (hX_card ▸ Subgroup.card_subgroup_dvd_card φ.ker) with h1 | hEq
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have htop : φ.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (hEq.trans hX_card.symm)
      refine hQ₁_nc fun a ha q hq ↦ ?_
      have h1 : φ ⟨a, ha⟩ = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top _)
      have h2 : a * q * a⁻¹ = q := congrArg (fun f : MulAut Q₁ ↦ (f ⟨q, hq⟩ : G ⧸ F)) h1
      calc q * a = (a * q * a⁻¹) * a := by rw [h2]
        _ = a * q := by group
  let conjG : G →* MulAut N :=
    { toFun := fun g ↦ MulAut.conjNormal g
      map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ MulEquiv.ext fun _ ↦ Subtype.ext (by simp [mul_assoc]) }
  have hconjG_ker : conjG.ker = F := by
    ext g
    rw [hF_eq, MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg n hn
      have h1 : g * n * g⁻¹ = n := congrArg (fun f : MulAut N ↦ (f ⟨n, hn⟩ : G)) hg
      calc n * g = (g * n * g⁻¹) * g := by rw [h1]
        _ = g * n := by group
    · intro hg
      apply MulEquiv.ext; intro n; apply Subtype.ext
      change g * n.1 * g⁻¹ = n.1
      rw [← hg n.1 n.2]; group
  let conjBar : (G ⧸ F) →* MulAut N := QuotientGroup.lift F conjG hconjG_ker.ge
  have hconjBar_inj : Function.Injective conjBar := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F q
    exact (QuotientGroup.eq_one_iff g).mpr (hconjG_ker ▸ (hq : g ∈ conjG.ker))
  let ψ : Q₁ ⋊[φ] X →* G ⧸ F :=
    SemidirectProduct.lift Q₁.subtype X.subtype fun a ↦ MonoidHom.ext fun b ↦ by
      simp [φ, MulAut.conj_apply]
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hg_eq : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      ext <;> simp
    rw [hg_eq, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at hg
    have hxQ : g.right.1 ∈ Q₁ := by
      have h1 : g.right.1 = g.left.1⁻¹ := eq_inv_of_mul_eq_one_right hg
      rw [h1]; exact Q₁.inv_mem g.left.2
    have hx1 : g.right.1 = 1 := Subgroup.mem_bot.mp (hQX_inf ▸ ⟨hxQ, g.right.2⟩)
    have ha1 : g.left.1 = 1 := by simpa [hx1] using hg
    ext
    · exact ha1
    · exact hx1
  let _ : CommGroup N := hNelem.commGroup
  let _ : Module (ZMod p) (Additive N) := hNelem.moduleZMod
  let ρ : Representation (ZMod p) (Q₁ ⋊[φ] X) (Additive N) :=
    { toFun := fun g ↦ (conjBar (ψ g)).toMonoidHom.toZModLinearMap p
      map_one' := by ext n; simp [MonoidHom.toZModLinearMap_apply]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun n ↦ Additive.toMul.injective <| by
        simp [MonoidHom.toZModLinearMap_apply, map_mul] }
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply hψ_inj
    rw [map_one]
    apply hconjBar_inj
    rw [map_one]
    apply MulEquiv.ext; intro n
    have h1 := LinearMap.congr_fun hg (Additive.ofMul n)
    exact Additive.ofMul.injective (by simpa [ρ, MonoidHom.toZModLinearMap_apply] using h1)
  obtain ⟨v, hv0, hv_fix⟩ :=
    aschbacher_exists_nonzero_fixed ht hr hpt hpr htr hQ₁_p hX_card φ hφ_inj hFerm ρ hρ_inj
  let n : N := Additive.toMul v
  have hn1 : n.1 ≠ 1 := fun h1 ↦ hv0 (Additive.toMul.injective (Subtype.ext h1))
  have hfix := hv_fix ⟨ybar, Subgroup.mem_zpowers ybar⟩
  have hfix_val : y * n.1 * y⁻¹ = n.1 := by
    have h1 := congrArg (fun u : Additive N ↦ ((Additive.toMul u : N) : G)) hfix
    simpa [ρ, ψ, conjBar, conjG, ybar, π, n, MonoidHom.toZModLinearMap_apply] using h1
  exact hn1 (Subgroup.mem_bot.mp (hinf_F ▸
    ⟨mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hfix_val), hNF n.2⟩))

/-- If $d(x, N) > 3$ and $y \in \langle x \rangle$ has prime order $r$, then
$\langle y \rangle F(G) \trianglelefteq G$. -/
theorem normal_zpowers_sup_fittingSubgroup_of_gt_three {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    {x y : NonTrivialElem G}
    (hx : 3 < setEdist (normalisingGraph G) x (subgroupVerts N))
    (hy_mem : y.1 ∈ Subgroup.zpowers x.1) (hy_ord : (orderOf y.1).Prime) :
    (Subgroup.zpowers y.1 ⊔ Subgroup.fittingSubgroup G).Normal := by
  have : N.Normal := hN.normal
  obtain ⟨p, hp, hNp, hNelem⟩ := minimalNormal_exists_prime_elemAbelian hN
  set r := orderOf y.1 with hr_def
  have : Fact r.Prime := ⟨hy_ord⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hF_eq, hinf_F, _⟩ :=
    fittingSubgroup_eq_centralizer_and_inf_bot_of_gt_three hN hx hy_mem hy_ord
  have hodd_C : Odd (Nat.card ↥(Subgroup.centralizer ({y.1} : Set G))) :=
    (odd_card_centralizer_and_orderOf_of_gt_three hN hx hy_mem).1
  have hr_ne_p : r ≠ p := by
    have hcop_x := coprime_orderOf_prime_of_gt_three hN hp hNp hx
    have hr_dvd_x : r ∣ orderOf x.1 := by
      have := Subgroup.orderOf_dvd_natCard (Subgroup.zpowers x.1) hy_mem
      simpa [Nat.card_zpowers, hr_def] using this
    intro hEq
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop_x (hEq ▸ hr_dvd_x) dvd_rfl)
  let F := Subgroup.fittingSubgroup G
  let π : G →* G ⧸ F := QuotientGroup.mk' F
  let ybar : G ⧸ F := π y.1
  have hy_not_F : y.1 ∉ F := fun hyF ↦
    y.2 (Subgroup.mem_bot.mp (hinf_F ▸ ⟨mem_centralizer_singleton_iff.mpr (Commute.refl y.1), hyF⟩))
  have hybar_ne : ybar ≠ 1 := fun h1 ↦ hy_not_F ((QuotientGroup.eq_one_iff y.1).mp h1)
  have hybar_ord : orderOf ybar = r := by
    have hdvd : orderOf ybar ∣ r := hr_def ▸ orderOf_map_dvd π y.1
    exact (hy_ord.eq_one_or_self_of_dvd _ hdvd).resolve_left (mt orderOf_eq_one_iff.mp hybar_ne)
  have hOr_ne_bot : Subgroup.pCore r (G ⧸ F) ≠ ⊥ := by
    intro hOr_bot
    have hybar_not_fit : ybar ∉ Subgroup.fittingSubgroup (G ⧸ F) := by
      intro hyF
      have hzp_p : IsPGroup r
          (Subgroup.zpowers (⟨ybar, hyF⟩ : Subgroup.fittingSubgroup (G ⧸ F))) :=
        IsPGroup.of_card (by
          rw [Nat.card_zpowers, pow_one]
          exact (Subgroup.orderOf_coe (⟨ybar, hyF⟩ : Subgroup.fittingSubgroup (G ⧸ F))).symm.trans
            hybar_ord)
      obtain ⟨S, hS_le⟩ := hzp_p.exists_le_sylow
      have hS_char : (S : Subgroup (Subgroup.fittingSubgroup (G ⧸ F))).Characteristic :=
        Sylow.characteristic_of_normal S inferInstance
      let S_G : Subgroup (G ⧸ F) :=
        (S : Subgroup _).map (Subgroup.fittingSubgroup (G ⧸ F)).subtype
      have hSG_norm : S_G.Normal := ⟨fun _ hg u ↦ by
        rcases Subgroup.mem_map.mp hg with ⟨a, ha, rfl⟩
        let φ : MulAut (Subgroup.fittingSubgroup (G ⧸ F)) := MulAut.conjNormal u
        have hmem := Subgroup.mem_map_of_mem φ.toMonoidHom ha
        rw [Subgroup.characteristic_iff_map_eq.mp hS_char φ] at hmem
        exact Subgroup.mem_map.mpr ⟨φ a, hmem, rfl⟩⟩
      have hSG_le : S_G ≤ Subgroup.pCore r (G ⧸ F) :=
        Subgroup.le_pCore_of_normal_of_isPGroup (S.isPGroup.map _)
      have hybar_in_SG : ybar ∈ S_G :=
        Subgroup.mem_map.mpr ⟨⟨ybar, hyF⟩, hS_le (Subgroup.mem_zpowers _), rfl⟩
      exact hybar_ne (Subgroup.mem_bot.mp (hOr_bot ▸ hSG_le hybar_in_SG))
    have hnot_cent_fit :
        ybar ∉ Subgroup.centralizer (Subgroup.fittingSubgroup (G ⧸ F) : Set (G ⧸ F)) :=
      fun hcent ↦ hybar_not_fit (Subgroup.centralizer_fittingSubgroup_le_of_isSolvable hcent)
    have hex_t : ∃ t ∈ (Nat.card (G ⧸ F)).primeFactors,
        ¬ (Subgroup.zpowers ybar ≤
            Subgroup.centralizer (Subgroup.pCore t (G ⧸ F) : Set (G ⧸ F))) := by
      by_contra hall
      push Not at hall
      apply hnot_cent_fit
      rw [Subgroup.fittingSubgroup_eq_iSup_pCore, Subgroup.mem_centralizer_iff]
      intro h hh
      have hle : (⨆ t ∈ (Nat.card (G ⧸ F)).primeFactors, Subgroup.pCore t (G ⧸ F)) ≤
          Subgroup.centralizer ({ybar} : Set (G ⧸ F)) := by
        refine iSup₂_le fun t ht g hg ↦ ?_
        rw [mem_centralizer_singleton_iff]
        exact (Subgroup.mem_centralizer_iff.mp (hall t ht (Subgroup.mem_zpowers ybar)) g hg).symm
      exact (mem_centralizer_singleton_iff.mp (hle hh)).symm
    obtain ⟨t, ht_mem, hnot_cent_t⟩ := hex_t
    have ht : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
    have : Fact t.Prime := ⟨ht⟩
    have hbot_nc : ∀ q : ℕ, Subgroup.pCore q (G ⧸ F) = ⊥ →
        Subgroup.zpowers ybar ≤ Subgroup.centralizer (Subgroup.pCore q (G ⧸ F) : Set (G ⧸ F)) :=
      fun q hq _ _ g hg ↦ by
        have hg1 : g = 1 := Subgroup.mem_bot.mp (hq ▸ hg)
        simp [hg1]
    have ht_ne_r : t ≠ r := fun htr ↦ hnot_cent_t (hbot_nc t (htr ▸ hOr_bot))
    have ht_ne_p : t ≠ p := fun htp ↦ hnot_cent_t (hbot_nc t
      (htp ▸ pCore_quotient_fitting_eq_bot_of_minimalNormal_prime hN hp hNp hF_eq))
    let Q := Subgroup.pCore t (G ⧸ F)
    let X := Subgroup.zpowers ybar
    by_cases ht2 : t = 2
    · let Zbar : Subgroup (G ⧸ F) := (Subgroup.center Q).map Q.subtype
      have hZbar_le_Q : Zbar ≤ Q := fun _ hq ↦ by
        rcases Subgroup.mem_map.mp hq with ⟨a, _, rfl⟩; exact a.2
      have hZbar_comm : IsMulCommutative Zbar := ⟨⟨fun a b ↦ Subtype.ext <| by
        rcases Subgroup.mem_map.mp a.2 with ⟨u, hu, huEq⟩
        rcases Subgroup.mem_map.mp b.2 with ⟨v, _, hvEq⟩
        have hc : v.1 * u.1 = u.1 * v.1 := congrArg Subtype.val (Subgroup.mem_center_iff.mp hu v)
        change a.1 * b.1 = b.1 * a.1
        rw [← huEq, ← hvEq]
        exact hc.symm⟩⟩
      have hZbar_inv : ∀ a ∈ X, ∀ b ∈ Zbar, a * b * a⁻¹ ∈ Zbar := fun a _ _ hb ↦ by
        rcases Subgroup.mem_map.mp hb with ⟨u, hu, rfl⟩
        have hQ_norm : Q.Normal := Subgroup.instNormalPCore t
        have hau : a * u.1 * a⁻¹ ∈ Q := hQ_norm.conj_mem u.1 u.2 a
        refine Subgroup.mem_map.mpr ⟨⟨a * u.1 * a⁻¹, hau⟩, ?_, rfl⟩
        rw [Subgroup.mem_center_iff]
        intro v
        apply Subtype.ext
        have hav : a⁻¹ * v.1 * a ∈ Q := by simpa using hQ_norm.conj_mem v.1 v.2 a⁻¹
        have hc : (a⁻¹ * v.1 * a) * u.1 = u.1 * (a⁻¹ * v.1 * a) :=
          congrArg Subtype.val (Subgroup.mem_center_iff.mp hu ⟨a⁻¹ * v.1 * a, hav⟩)
        change v.1 * (a * u.1 * a⁻¹) = (a * u.1 * a⁻¹) * v.1
        calc v.1 * (a * u.1 * a⁻¹) = a * ((a⁻¹ * v.1 * a) * u.1) * a⁻¹ := by group
          _ = a * (u.1 * (a⁻¹ * v.1 * a)) * a⁻¹ := by rw [hc]
          _ = (a * u.1 * a⁻¹) * v.1 := by group
      have hZbar_p : IsPGroup t Zbar :=
        (Subgroup.isPGroup_pCore t (G ⧸ F)).of_injective (Subgroup.inclusion hZbar_le_Q)
          (Subgroup.inclusion_injective hZbar_le_Q)
      have hX_cent_Zbar : X ≤ Subgroup.centralizer (Zbar : Set (G ⧸ F)) := by
        by_contra hnc
        exact aschbacher_quotient_no_fixed_point hp ht hy_ord ht_ne_p.symm hr_ne_p.symm ht_ne_r
          hNelem hN.le_fittingSubgroup_of_isSolvable hF_eq hinf_F hybar_ord hZbar_p hZbar_inv hnc
          (fun _ ↦ hZbar_comm)
      have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ hnot_cent_t (hbot_nc t hbot)
      have : Group.IsNilpotent Q := (Subgroup.isPGroup_pCore t (G ⧸ F)).isNilpotent
      have : Nontrivial Q := by
        obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hQ_ne_bot
        exact ⟨⟨a, 1, ha⟩⟩
      have hZbar_ne_bot : Zbar ≠ ⊥ := fun hbot ↦ Group.IsNilpotent.center_ne_bot Q <|
        (Subgroup.eq_bot_iff_forall _).mpr fun a ha ↦
          Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem Q.subtype ha))
      let Z : Subgroup G := Zbar.comap π
      have hFZ : F ≤ Z := fun f hf ↦ by
        change π f ∈ Zbar
        have h1 : π f = 1 := (QuotientGroup.eq_one_iff f).mpr hf
        rw [h1]
        exact Zbar.one_mem
      have hfpf_F : ∀ f ∈ F, y.1 * f * y.1⁻¹ = f → f = 1 := fun f hf hconj ↦
        Subgroup.mem_bot.mp (hinf_F ▸ ⟨mem_centralizer_singleton_iff.mpr
          (mul_inv_eq_iff_eq_mul.mp hconj), hf⟩)
      have hcent_Z : ∀ z ∈ Z, z⁻¹ * (y.1 * z * y.1⁻¹) ∈ F := fun z hz ↦ by
        have hc : π z * ybar = ybar * π z :=
          Subgroup.mem_centralizer_iff.mp (hX_cent_Zbar (Subgroup.mem_zpowers ybar)) (π z) hz
        have h1 : π (z⁻¹ * (y.1 * z * y.1⁻¹)) = 1 := by
          rw [map_mul, map_inv, map_mul, map_mul, map_inv]
          change (π z)⁻¹ * (ybar * π z * ybar⁻¹) = 1
          rw [← hc]; group
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hdvd_lift := (fixedPointFree_conj_lifts_centralizer hFZ hfpf_F hcent_Z).2
      let θ : Z →* Zbar :=
        { toFun := fun z ↦ ⟨π z.1, z.2⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
      have hθ_surj : Function.Surjective θ := fun u ↦ by
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective F u.1
        have hgZ : g ∈ Z := by change π g ∈ Zbar; rw [hg]; exact u.2
        exact ⟨⟨g, hgZ⟩, Subtype.ext hg⟩
      have hθ_ker : θ.ker = F.subgroupOf Z := by
        ext a
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
          OneMemClass.coe_one, θ, MonoidHom.coe_mk, OneHom.coe_mk, π, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
      let eZ : (Z ⧸ F.subgroupOf Z) ≃* Zbar :=
        (QuotientGroup.quotientMulEquivOfEq hθ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective θ hθ_surj)
      obtain ⟨k, hk⟩ := (ht2 ▸ hZbar_p : IsPGroup 2 Zbar).exists_card_eq
      have hk_ne0 : k ≠ 0 := fun hk0 ↦
        hZbar_ne_bot (Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero]))
      have h2_dvd_Zbar : 2 ∣ Nat.card Zbar := hk ▸ dvd_pow_self 2 hk_ne0
      rw [← Nat.card_congr eZ.toEquiv] at h2_dvd_Zbar
      have h2_dvd_C : 2 ∣ Nat.card ↥(Subgroup.centralizer ({y.1} : Set G)) :=
        h2_dvd_Zbar.trans (hdvd_lift.trans (Subgroup.card_dvd_of_le inf_le_left))
      exact Nat.not_even_iff_odd.mpr hodd_C (even_iff_two_dvd.mpr h2_dvd_C)
    · have hQ_inv : ∀ a ∈ X, ∀ b ∈ Q, a * b * a⁻¹ ∈ Q := fun a _ b hb ↦
        (Subgroup.instNormalPCore t).conj_mem b hb a
      exact aschbacher_quotient_no_fixed_point hp ht hy_ord ht_ne_p.symm hr_ne_p.symm ht_ne_r
        hNelem hN.le_fittingSubgroup_of_isSolvable hF_eq hinf_F hybar_ord
        (Subgroup.isPGroup_pCore t (G ⧸ F)) hQ_inv hnot_cent_t (fun h ↦ (ht2 h.1).elim)
  have hQ_p : IsPGroup r (Subgroup.pCore r (G ⧸ F)) := Subgroup.isPGroup_pCore r (G ⧸ F)
  have hS_cyc : ∀ Rbar : Sylow r (G ⧸ F), IsCyclic Rbar :=
    isCyclic_sylow_quotient F (isCyclic_sylow_of_gt_three hN hx hy_mem hr_def.symm)
  have hybar_p : IsPGroup r (Subgroup.zpowers ybar) :=
    isPGroup_of_orderOf_pow_prime hy_ord (k := 1) (by simpa using hybar_ord)
  obtain ⟨Rbar, hRbar_le⟩ := hybar_p.exists_le_sylow
  have hOr_le_Rbar : Subgroup.pCore r (G ⧸ F) ≤ (Rbar : Subgroup (G ⧸ F)) :=
    hQ_p.le_sylow_of_normal Rbar
  have : IsCyclic Rbar := hS_cyc Rbar
  obtain ⟨w, hw_mem, hw_ord⟩ : ∃ w : G ⧸ F, w ∈ Subgroup.pCore r (G ⧸ F) ∧ orderOf w = r := by
    obtain ⟨k, hk⟩ := hQ_p.exists_card_eq
    have hk_ne0 : k ≠ 0 := fun hk0 ↦
      hOr_ne_bot (Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero]))
    have hr_dvd : r ∣ Nat.card ↥(Subgroup.pCore r (G ⧸ F)) := hk ▸ dvd_pow_self r hk_ne0
    let _ : Fintype ↥(Subgroup.pCore r (G ⧸ F)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hr_dvd
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card r hr_dvd
    exact ⟨w.1, w.2, (Subgroup.orderOf_coe w).trans hw⟩
  have hzp_eq_of_ord : ∀ u : G ⧸ F, u ∈ (Rbar : Subgroup (G ⧸ F)) → orderOf u = r →
      Subgroup.zpowers ybar = Subgroup.zpowers u := fun u hu hu_ord ↦ by
    have hyR : ybar ∈ (Rbar : Subgroup (G ⧸ F)) := hRbar_le (Subgroup.mem_zpowers ybar)
    have hAB := zpowers_eq_of_prime_order_in_isCyclic hy_ord
      (a := (⟨ybar, hyR⟩ : Rbar)) (b := (⟨u, hu⟩ : Rbar))
      ((Subgroup.orderOf_coe (⟨ybar, hyR⟩ : Rbar)).symm.trans hybar_ord)
      ((Subgroup.orderOf_coe (⟨u, hu⟩ : Rbar)).symm.trans hu_ord)
    ext g
    simp only [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hmem : (⟨ybar, hyR⟩ : Rbar) ^ k ∈ Subgroup.zpowers (⟨u, hu⟩ : Rbar) :=
        hAB ▸ Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      exact ⟨m, by simpa using congrArg Subtype.val hm⟩
    · rintro ⟨k, rfl⟩
      have hmem : (⟨u, hu⟩ : Rbar) ^ k ∈ Subgroup.zpowers (⟨ybar, hyR⟩ : Rbar) :=
        hAB.symm ▸ Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      exact ⟨m, by simpa using congrArg Subtype.val hm⟩
  have hOr_le : Subgroup.zpowers ybar ≤ Subgroup.pCore r (G ⧸ F) := by
    rw [hzp_eq_of_ord w (hOr_le_Rbar hw_mem) hw_ord]
    exact Subgroup.zpowers_le.mpr hw_mem
  have hzp_norm : (Subgroup.zpowers ybar).Normal := ⟨fun q hq u ↦ by
    have huq_Or : u * q * u⁻¹ ∈ Subgroup.pCore r (G ⧸ F) :=
      (Subgroup.instNormalPCore r).conj_mem q (hOr_le hq) u
    by_cases h1 : u * q * u⁻¹ = 1
    · rw [h1]; exact (Subgroup.zpowers ybar).one_mem
    · have hq_pow : q ^ r = 1 := by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hybar_ord,
          pow_orderOf_eq_one, one_zpow]
      have huq_pow : (u * q * u⁻¹) ^ r = 1 := by rw [conj_pow, hq_pow]; group
      have huq_ord : orderOf (u * q * u⁻¹) = r :=
        (hy_ord.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one huq_pow)).resolve_left
          (mt orderOf_eq_one_iff.mp h1)
      rw [hzp_eq_of_ord (u * q * u⁻¹) (hOr_le_Rbar huq_Or) huq_ord]
      exact Subgroup.mem_zpowers _⟩
  have hcomap_eq : Subgroup.zpowers y.1 ⊔ F = (Subgroup.zpowers ybar).comap π := by
    apply le_antisymm
    · refine sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers ybar)) fun f hf ↦ ?_
      change π f ∈ Subgroup.zpowers ybar
      have h1 : π f = 1 := (QuotientGroup.eq_one_iff f).mpr hf
      rw [h1]
      exact (Subgroup.zpowers ybar).one_mem
    · intro g hg
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hf : (y.1 ^ k)⁻¹ * g ∈ F := by
        have h1 : π ((y.1 ^ k)⁻¹ * g) = 1 := by
          rw [map_mul, map_inv, map_zpow]
          change (ybar ^ k)⁻¹ * π g = 1
          rw [hk, inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hg_eq : g = y.1 ^ k * ((y.1 ^ k)⁻¹ * g) := by group
      rw [hg_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩))
        (Subgroup.mem_sup_right hf)
  rw [hcomap_eq]
  exact Subgroup.Normal.comap hzp_norm π

/-! ### 7. Distance Bound from a Minimal Normal Subgroup -/

/-- If $G$ is a finite soluble group, $N$ is a minimal normal subgroup of $G$, and $x \in G^{\#}$,
then either $d(x, N) \le 3$ in the normalising graph $\Gamma(G)$ or $G$ is a Frobenius group. -/
theorem setEdist_minimalNormal_le_three_or_frobenius {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (x : NonTrivialElem G) :
    setEdist (normalisingGraph G) x (subgroupVerts N) ≤ 3 ∨
      ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C := by
  by_cases hle : setEdist (normalisingGraph G) x (subgroupVerts N) ≤ 3
  · exact Or.inl hle
  · right
    have hx : 3 < setEdist (normalisingGraph G) x (subgroupVerts N) := not_le.mp hle
    have : N.Normal := hN.normal
    obtain ⟨p, hp, hNp, hNelem⟩ := minimalNormal_exists_prime_elemAbelian hN
    obtain ⟨y, hy_ord, hy_mem⟩ := exists_prime_order_mem_zpowers x
    set r := orderOf y.1 with hr_def
    have : Fact r.Prime := ⟨hy_ord⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hF_eq, hinf_F, hcop_F⟩ :=
      fittingSubgroup_eq_centralizer_and_inf_bot_of_gt_three hN hx hy_mem hy_ord
    obtain ⟨hFrob_M, hodd_C, _⟩ :=
      isFrobeniusComplement_centralizer_sup_minimalNormal_of_gt_three hN hx hy_mem hy_ord
    have hSyl_cyc : ∀ R : Sylow r G, IsCyclic R :=
      isCyclic_sylow_of_gt_three hN hx hy_mem hr_def.symm
    have hyF_norm : (Subgroup.zpowers y.1 ⊔ Subgroup.fittingSubgroup G).Normal :=
      normal_zpowers_sup_fittingSubgroup_of_gt_three hN hx hy_mem hy_ord
    let F := Subgroup.fittingSubgroup G
    let H := Subgroup.normalizer (Subgroup.zpowers y.1 : Set G)
    have hzpF_bot : Subgroup.zpowers y.1 ⊓ F = ⊥ := by
      have hd1 : Nat.card ↥(Subgroup.zpowers y.1 ⊓ F) ∣ r := by
        have hcard : Nat.card (Subgroup.zpowers y.1) = r := by rw [Nat.card_zpowers, hr_def]
        exact hcard ▸ Subgroup.card_dvd_of_le inf_le_left
      exact Subgroup.eq_bot_of_card_eq _
        (Nat.eq_one_of_dvd_coprimes hcop_F hd1 (Subgroup.card_dvd_of_le inf_le_right))
    have hHF_bot : H ⊓ F = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro w hw
      have hconj_mem : w * y.1 * w⁻¹ ∈ Subgroup.zpowers y.1 :=
        (Subgroup.mem_normalizer_iff.mp hw.1 y.1).mp (Subgroup.mem_zpowers y.1)
      have hcomm_elt : y.1⁻¹ * (w * y.1 * w⁻¹) ∈ Subgroup.zpowers y.1 ⊓ F := by
        refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers y.1)) hconj_mem, ?_⟩
        have hrew : y.1⁻¹ * (w * y.1 * w⁻¹) = (y.1⁻¹ * w * y.1) * w⁻¹ := by group
        rw [hrew]
        exact F.mul_mem
          (by simpa using (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem w hw.2 y.1⁻¹)
          (F.inv_mem hw.2)
      have h1 : y.1⁻¹ * (w * y.1 * w⁻¹) = 1 := Subgroup.mem_bot.mp (hzpF_bot ▸ hcomm_elt)
      have h2 : w * y.1 * w⁻¹ = y.1 := by
        calc w * y.1 * w⁻¹ = y.1 * (y.1⁻¹ * (w * y.1 * w⁻¹)) := by group
          _ = y.1 := by rw [h1, mul_one]
      have hcomm : Commute y.1 w := (mul_inv_eq_iff_eq_mul.mp h2).symm
      exact Subgroup.mem_bot.mp (hinf_F ▸ ⟨mem_centralizer_singleton_iff.mpr hcomm, hw.2⟩)
    have hHF_sup : F ⊔ H = ⊤ := by
      let YF := Subgroup.zpowers y.1 ⊔ F
      have hzp_le_YF : Subgroup.zpowers y.1 ≤ YF := le_sup_left
      let Y_sub : Subgroup YF := (Subgroup.zpowers y.1).subgroupOf YF
      have hY_eq : Y_sub = Subgroup.zpowers (⟨y.1, hzp_le_YF (Subgroup.mem_zpowers y.1)⟩ : YF) := by
        ext a; simp only [Y_sub, Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩⟩
      have hY_card : Nat.card Y_sub = r := by
        rw [hY_eq, Nat.card_zpowers, ← Subgroup.orderOf_coe, hr_def]
      have hY_p : IsPGroup r Y_sub := IsPGroup.of_card (by rw [hY_card, pow_one])
      have hYF_card : Nat.card YF = r * Nat.card F := by
        have hsup_sub : F.subgroupOf YF ⊔ Y_sub = ⊤ := by
          rw [eq_top_iff]; intro a _
          have ha : a.1 ∈ (F : Set G) * (Subgroup.zpowers y.1 : Set G) := by
            rw [← Subgroup.normal_mul, sup_comm]; exact a.2
          rcases Set.mem_mul.mp ha with ⟨f, hf, z, hz, hfz⟩
          have ha_eq : a = (⟨f, Subgroup.mem_sup_right hf⟩ : YF) * ⟨z, Subgroup.mem_sup_left hz⟩ :=
            Subtype.ext hfz.symm
          rw [ha_eq]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hf) (Subgroup.mem_sup_right hz)
        have hinf_sub : F.subgroupOf YF ⊓ Y_sub = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]; intro a ha
          exact Subtype.ext (Subgroup.mem_bot.mp (hzpF_bot ▸ ⟨ha.2, ha.1⟩))
        have hcomp_YF : (F.subgroupOf YF).IsComplement' Y_sub :=
          isComplement'_of_sup_eq_top_of_inf_eq_bot hsup_sub hinf_sub
        have hF_card_eq : Nat.card ↥(F.subgroupOf YF) = Nat.card F :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : F ≤ YF)).toEquiv
        rw [← hcomp_YF.card_mul_card, hF_card_eq, hY_card, mul_comm]
      have hY_idx : Y_sub.index = Nat.card F := by
        have hlag := Subgroup.card_mul_index Y_sub
        rw [hY_card, hYF_card] at hlag
        exact Nat.eq_of_mul_eq_mul_left hy_ord.pos hlag
      let P : Sylow r YF :=
        hY_p.toSylow (by rw [hY_idx]; exact hy_ord.coprime_iff_not_dvd.mp hcop_F)
      have hfrat : Subgroup.normalizer ((P : Subgroup YF).map YF.subtype : Set G) ⊔ YF = ⊤ :=
        Sylow.normalizer_sup_eq_top P
      have hP_map : (P : Subgroup YF).map YF.subtype = Subgroup.zpowers y.1 := by
        change Y_sub.map YF.subtype = Subgroup.zpowers y.1
        rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hzp_le_YF]
      rw [hP_map] at hfrat
      calc F ⊔ H = H ⊔ F := sup_comm F H
        _ = H ⊔ (Subgroup.zpowers y.1 ⊔ F) := by
          rw [← sup_assoc, sup_eq_left.mpr (Subgroup.le_normalizer : Subgroup.zpowers y.1 ≤ H)]
        _ = ⊤ := hfrat
    have hcomp_G : F.IsComplement' H :=
      isComplement'_of_sup_eq_top_of_inf_eq_bot hHF_sup ((inf_comm F H).trans hHF_bot)
    have hH_ne_bot : H ≠ ⊥ := fun hbot ↦
      y.2 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.le_normalizer (Subgroup.mem_zpowers y.1)))
    have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
      obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
      exact hn1 (Subtype.ext (Subgroup.mem_bot.mp
        (hHF_bot ▸ ⟨htop.symm ▸ Subgroup.mem_top n, hN.le_fittingSubgroup_of_isSolvable hnN⟩)))
    have hfpf_H : ∀ h : H, h ≠ 1 →
        MonoidHom.FixedPointFree (MulAut.conjNormal (h : G) : MulAut F) := by
      intro h₀ hh₀_ne f₀ hf₀
      by_contra hf₀_ne
      have hf₀_val_ne : (f₀ : G) ≠ 1 := fun h1 ↦ hf₀_ne (Subtype.ext h1)
      have hh₀_val_ne : (h₀ : G) ≠ 1 := fun h1 ↦ hh₀_ne (Subtype.ext h1)
      have hcomm₀ : Commute (h₀ : G) (f₀ : G) :=
        mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hf₀)
      obtain ⟨h, hs_prime, hh_mem⟩ := exists_prime_order_mem_zpowers ⟨h₀.1, hh₀_val_ne⟩
      set s := orderOf h.1 with hs_def
      have : Fact s.Prime := ⟨hs_prime⟩
      have hh_H : h.1 ∈ H := (Subgroup.zpowers_le.mpr h₀.2) hh_mem
      have hcomm_hf : Commute h.1 f₀.1 := by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh_mem
        rw [← hk]; exact hcomm₀.zpow_left k
      by_cases hh_C : h.1 ∈ Subgroup.centralizer ({y.1} : Set G)
      · let M : Subgroup G := Subgroup.centralizer ({y.1} : Set G) ⊔ N
        let C_M : Subgroup M := (Subgroup.centralizer ({y.1} : Set G)).subgroupOf M
        have hodd_CM : Odd (Nat.card C_M) := by
          have hcard_eq : Nat.card C_M = Nat.card ↥(Subgroup.centralizer ({y.1} : Set G)) :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
          rwa [hcard_eq]
        let hCM : C_M := ⟨⟨h.1, Subgroup.mem_sup_left hh_C⟩, hh_C⟩
        have hhCM_ord : (orderOf hCM).Prime := by
          have h1 : orderOf hCM = orderOf h.1 := by
            calc orderOf hCM = orderOf (hCM : M) := (Subgroup.orderOf_coe hCM).symm
              _ = orderOf h.1 := (Subgroup.orderOf_coe (hCM : M)).symm
          rwa [h1]
        have hzp_norm_CM : (Subgroup.zpowers hCM).Normal :=
          normal_zpowers_of_prime_order_of_odd_frobeniusComplement hFrob_M hodd_CM hhCM_ord
        have hx_C : x.1 ∈ Subgroup.centralizer ({y.1} : Set G) := by
          rw [mem_centralizer_singleton_iff]
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
          rw [← hk]; exact (Commute.refl x.1).zpow_left k
        let xCM : C_M := ⟨⟨x.1, Subgroup.mem_sup_left hx_C⟩, hx_C⟩
        have hx_norm_h : x.1 ∈ Subgroup.normalizer (Subgroup.zpowers h.1 : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro g
          constructor
          · intro hg
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
            have hconj := hzp_norm_CM.conj_mem (hCM ^ k) (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩) xCM
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hconj
            refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
            simpa [hCM, xCM] using congrArg (fun a : C_M ↦ (a.1 : G)) hm
          · intro hg
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
            have hconj :=
              hzp_norm_CM.conj_mem (hCM ^ k) (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩) xCM⁻¹
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hconj
            have hm' : h.1 ^ m = x.1⁻¹ * h.1 ^ k * x.1 := by
              simpa [hCM, xCM] using congrArg (fun a : C_M ↦ (a.1 : G)) hm
            have hg_eq : g = h.1 ^ m := by
              calc g = x.1⁻¹ * (x.1 * g * x.1⁻¹) * x.1 := by group
                _ = x.1⁻¹ * h.1 ^ k * x.1 := by rw [← hk]
                _ = h.1 ^ m := hm'.symm
            exact Subgroup.mem_zpowers_iff.mpr ⟨m, hg_eq.symm⟩
        have hxh : (normalisingGraph G).edist x h ≤ 1 := by
          rw [SimpleGraph.edist_comm]
          exact normalisingGraph_edist_le_one_of_mem_normalizer hx_norm_h
        have hhf : (normalisingGraph G).edist h ⟨f₀.1, hf₀_val_ne⟩ ≤ 1 :=
          normalisingGraph_edist_le_one_of_commute hcomm_hf
        obtain ⟨⟨n, hnN⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN.ne_bot
        have hfn : Commute f₀.1 n := (Subgroup.mem_centralizer_iff.mp (hF_eq ▸ f₀.2) n hnN).symm
        have hfN : setEdist (normalisingGraph G) ⟨f₀.1, hf₀_val_ne⟩ (subgroupVerts N) ≤ 1 :=
          setEdist_le_one_of_commute_mem hnN (fun h1 ↦ hn1 (Subtype.ext h1)) hfn
        exact not_lt_of_ge (setEdist_le_three_of_two_steps hxh hhf hfN) hx
      · by_cases hsp : s = p
        · have hh_p : IsPGroup p (Subgroup.zpowers h.1) :=
            isPGroup_of_orderOf_pow_prime hp (k := 1) (by rw [pow_one, ← hs_def, hsp])
          have hxy : (normalisingGraph G).edist x y ≤ 1 :=
            normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
          have hyh : (normalisingGraph G).edist y h ≤ 1 :=
            normalisingGraph_edist_le_one_of_mem_normalizer hh_H
          have hhN : setEdist (normalisingGraph G) h (subgroupVerts N) ≤ 1 :=
            setEdist_minimalNormal_le_one_of_isPGroup_elem hN hp hNp h hh_p
          exact not_lt_of_ge (setEdist_le_three_of_two_steps hxy hyh hhN) hx
        · have hsr : s ≠ r := fun hEq ↦ by
            let Q := Subgroup.zpowers y.1
            have hconjQ : ∀ a : Q, h.1 * a.1 * h.1⁻¹ ∈ Q := fun a ↦
              (Subgroup.mem_normalizer_iff.mp hh_H a.1).mp a.2
            have hconjQ' : ∀ a : Q, h.1⁻¹ * a.1 * h.1 ∈ Q := fun a ↦ by
              simpa using (Subgroup.mem_normalizer_iff.mp (H.inv_mem hh_H) a.1).mp a.2
            let α : MulAut Q :=
              { toFun := fun a ↦ ⟨h.1 * a.1 * h.1⁻¹, hconjQ a⟩
                invFun := fun a ↦ ⟨h.1⁻¹ * a.1 * h.1, hconjQ' a⟩
                left_inv := fun a ↦ Subtype.ext (by dsimp only; group)
                right_inv := fun a ↦ Subtype.ext (by dsimp only; group)
                map_mul' := fun a b ↦ Subtype.ext (by
                  change h.1 * (a.1 * b.1) * h.1⁻¹ = (h.1 * a.1 * h.1⁻¹) * (h.1 * b.1 * h.1⁻¹)
                  group) }
            have hα_pow : ∀ k : ℕ, ∀ a : Q, ((α ^ k) a).1 = h.1 ^ k * a.1 * (h.1 ^ k)⁻¹ := by
              intro k; induction k with
              | zero => intro a; simp
              | succ k ih =>
                intro a
                rw [pow_succ', MulAut.mul_apply]
                change h.1 * ((α ^ k) a).1 * h.1⁻¹ = h.1 ^ (k + 1) * a.1 * (h.1 ^ (k + 1))⁻¹
                rw [ih a, pow_succ']; group
            have hα_r : α ^ r = 1 := MulEquiv.ext fun a ↦ Subtype.ext <| by
              rw [hα_pow, ← hEq, hs_def, pow_orderOf_eq_one]; simp
            have hord_dvd_r : orderOf α ∣ r := orderOf_dvd_of_pow_eq_one hα_r
            have hcard_Q : Nat.card Q = r := by rw [Nat.card_zpowers, hr_def]
            have hα_ne_one : α ≠ 1 := fun h1 ↦ hh_C <| mem_centralizer_singleton_iff.mpr <| by
              have hc : h.1 * y.1 * h.1⁻¹ = y.1 :=
                congrArg (fun f : MulAut Q ↦ (f ⟨y.1, Subgroup.mem_zpowers y.1⟩ : G)) h1
              exact (mul_inv_eq_iff_eq_mul.mp hc).symm
            have hord_α : orderOf α = r :=
              (hy_ord.eq_one_or_self_of_dvd _ hord_dvd_r).resolve_left
                (mt orderOf_eq_one_iff.mp hα_ne_one)
            have hfix_all : ∀ a : Q, α a = a := fun a ↦ by
              let orb : Set Q := MulAction.orbit (Subgroup.zpowers α) a
              have hcard_orb_dvd : Nat.card orb ∣ r := by
                have heq : Nat.card orb = (MulAction.stabilizer (Subgroup.zpowers α) a).index := by
                  rw [Subgroup.index_eq_card]
                  exact Nat.card_congr
                    (MulAction.orbitEquivQuotientStabilizer (Subgroup.zpowers α) a)
                have hidx_dvd : (MulAction.stabilizer (Subgroup.zpowers α) a).index ∣
                    Nat.card (Subgroup.zpowers α) := Subgroup.index_dvd_card _
                rw [Nat.card_zpowers, hord_α] at hidx_dvd
                exact heq ▸ hidx_dvd
              rcases hy_ord.eq_one_or_self_of_dvd _ hcard_orb_dvd with h1 | hEq_orb
              · have hsub : Subsingleton orb := (Nat.card_eq_one_iff_unique.mp h1).1
                have ha_mem : a ∈ orb := MulAction.mem_orbit_self a
                have hαa_mem : α a ∈ orb := ⟨⟨α, Subgroup.mem_zpowers α⟩, rfl⟩
                exact congrArg Subtype.val (hsub.elim ⟨α a, hαa_mem⟩ ⟨a, ha_mem⟩)
              · exfalso
                by_cases ha1 : a = 1
                · have hsub : orb ⊆ {1} := fun b hb ↦ by
                    rcases hb with ⟨⟨β, _⟩, rfl⟩
                    simp [ha1]
                  have hle : Nat.card orb ≤ 1 := by
                    calc Nat.card orb ≤ Nat.card ({1} : Set Q) :=
                          Nat.card_mono (Set.toFinite _) hsub
                      _ = 1 := by simp
                  have := hy_ord.two_le; omega
                · have hsub : orb ⊆ {b : Q | b ≠ 1} := fun b hb hb1 ↦ by
                    rcases hb with ⟨⟨β, _⟩, rfl⟩
                    exact ha1 ((map_eq_one_iff β β.injective).mp hb1)
                  have hle : Nat.card orb ≤ Nat.card ({b : Q | b ≠ 1} : Set Q) :=
                    Nat.card_mono (Set.toFinite _) hsub
                  have hlt : Nat.card ({b : Q | b ≠ 1} : Set Q) < Nat.card Q := by
                    have hne : (1 : Q) ∉ ({b : Q | b ≠ 1} : Set Q) := by simp
                    have hss : ({b : Q | b ≠ 1} : Set Q) ⊂ Set.univ :=
                      Set.ssubset_univ_iff.mpr fun h ↦ hne (h ▸ Set.mem_univ 1)
                    have hnc : ({b : Q | b ≠ 1} : Set Q).ncard < (Set.univ : Set Q).ncard :=
                      Set.ncard_lt_ncard hss (Set.toFinite _)
                    rwa [← Nat.card_coe_set_eq, Set.ncard_univ] at hnc
                  omega
            exact hα_ne_one (MulEquiv.ext hfix_all)
          have hr_ne_p : r ≠ p := by
            have hcop_x := coprime_orderOf_prime_of_gt_three hN hp hNp hx
            have hr_dvd_x : r ∣ orderOf x.1 := by
              have := Subgroup.orderOf_dvd_natCard (Subgroup.zpowers x.1) hy_mem
              simpa [Nat.card_zpowers, hr_def] using this
            intro hEq
            exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop_x (hEq ▸ hr_dvd_x) dvd_rfl)
          have hQ_p : IsPGroup r (Subgroup.zpowers y.1) :=
            isPGroup_of_orderOf_pow_prime hy_ord (k := 1) (by simpa using hr_def.symm)
          have hX_card : Nat.card (Subgroup.zpowers h.1) = s := by rw [Nat.card_zpowers, hs_def]
          have hX_norm :
              Subgroup.zpowers h.1 ≤ Subgroup.normalizer (Subgroup.zpowers y.1 : Set G) :=
            Subgroup.zpowers_le.mpr hh_H
          have hX_nc :
              ¬ (Subgroup.zpowers h.1 ≤ Subgroup.centralizer (Subgroup.zpowers y.1 : Set G)) :=
            fun hle ↦ hh_C (mem_centralizer_singleton_iff.mpr
              (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_zpowers h.1)) y.1
                (Subgroup.mem_zpowers y.1)))
          have hQX_faith : (Subgroup.zpowers y.1 ⊔ Subgroup.zpowers h.1) ⊓
              Subgroup.centralizer (N : Set G) = ⊥ := by
            rw [← hF_eq]
            have hle_H : Subgroup.zpowers y.1 ⊔ Subgroup.zpowers h.1 ≤ H :=
              sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hh_H)
            exact le_bot_iff.mp ((inf_le_inf_right F hle_H).trans hHF_bot.le)
          obtain ⟨n, hnN, hn_ne, hn_comm⟩ :=
            aschbacher_subgroup_exists_centralizer_ne_bot hp hy_ord hs_prime hr_ne_p.symm
              (Ne.symm hsp) (Ne.symm hsr) hNelem hQ_p hX_card hX_norm hX_nc hQX_faith
              (fun _ ↦ inferInstance)
          have hxy : (normalisingGraph G).edist x y ≤ 1 :=
            normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
          have hyh : (normalisingGraph G).edist y h ≤ 1 :=
            normalisingGraph_edist_le_one_of_mem_normalizer hh_H
          have hhN : setEdist (normalisingGraph G) h (subgroupVerts N) ≤ 1 :=
            setEdist_le_one_of_commute_mem hnN hn_ne (hn_comm h.1 (Subgroup.mem_zpowers h.1))
          exact not_lt_of_ge (setEdist_le_three_of_two_steps hxy hyh hhN) hx
    exact ⟨H, TauCeti.isFrobeniusComplement_of_isComplement'_of_fixedPointFree hcomp_G
      hH_ne_bot hH_ne_top hfpf_H⟩

end Papers.arxiv_2411_19837
