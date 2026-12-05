module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Dong Hou, Yan-Quan Feng, Dimitri
   Leemans, Hai-Peng Qu, "String C-groups of order $4p^m$", arXiv:2407.10388,
   https://arxiv.org/abs/2407.10388, DOI: https://doi.org/10.1080/00927872.2025.2459858.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10388.AbelianSylowTight

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Papers.arxiv_2407_10388.Section3
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Classification of Rank-Three String C-Groups of Order $4p^m$ with Abelian Sylow $p$-Subgroup

Formalization of Theorem 2 and Section 4 of Hou, Feng, Leemans, and Qu, *String C-groups of
order $4p^m$* (`arXiv:2407.10388`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Building on the canonical tight family (`TightFamily.lean`), presentation universal property
(`TightPresentation.lean`), and the abelian-Sylow eigenspace classification
(`AbelianSylowTight.lean`), this module proves:

1. **Tightness $\implies$ abelian Sylow** (`isMulCommutative_of_isTightStringCGroup`) directly
   from Section 3 and `isMulCommutative_of_zpowers_mul_aut`.
2. **Theorem 2 and uniqueness** (`maintheorem2`, `tightStringCGroup_iso_of_schlafliType`,
   `tightStringCGroup_unique`).
3. **Counterexamples** (`erratum_maintheorem2_literal_not_involution`,
   `erratum_maintheorem2_swapped_exp_not_stringCGroup`) witnessing the printed index swaps in
   lines 210–211 of `main.tex`.

## Main declarations

* `isMulCommutative_of_isTightStringCGroup`
* `maintheorem2`, `tightStringCGroup_iso_of_schlafliType`, `tightStringCGroup_unique`
* `erratum_maintheorem2_literal_not_involution`, `erratum_maintheorem2_swapped_exp_not_stringCGroup`

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{maintheorem2}` (lines 207–218): `maintheorem2`,
    `tightStringCGroup_iso_of_schlafliType`, `tightStringCGroup_unique`.
  * `\label{sec4}` (lines 387–455): `isMulCommutative_of_isTightStringCGroup`,
    `tightStringCGroup_unique`.

## Formalization Notes

* In `main.tex` (`\label{maintheorem2}`, lines 210–211), the
  displayed presentation for $B \times D$ ($x^{\rho_0} = x, x^{\rho_2} = x^{-1},
  y^{\rho_0} = y^{-1}, y^{\rho_2} = y^{-1}$) with $m = l_1 + l_2$ and $l_1 \le l_2$ prints
  $\rho_1 = x y \rho_0$ and $x^{p^{l_1}}, y^{p^{l_2}}$ instead of the consistent Section 4
  relations $\rho_1 = x y \rho_2$ and $x^{p^{l_2}} = y^{p^{l_1}} = 1$ (lines 435–447). Concrete
  counterexamples for $p = 3, l_1 = 1, l_2 = 2$ are proved in
  `erratum_maintheorem2_literal_not_involution` and
  `erratum_maintheorem2_swapped_exp_not_stringCGroup`.
-/

public section

namespace Papers.arxiv_2407_10388

open PaperLib

private lemma coprime_two_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) : p.Coprime 2 :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h2 ↦
    absurd ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left
      (Fact.out : p.Prime).ne_one ▸ hp) (by decide)

private lemma isMulCommutative_of_isTight_even_first {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (htight : Group.IsTightStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G)
    (hdvd0 : 2 * p ∣ Group.schlafliType ρ 0) : IsMulCommutative ↥(P : Subgroup G) := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hstr := hρ.isStringCGroup
  have hnorm : (P : Subgroup G).Normal :=
    sylow_normal_of_natCard_eq_four_mul_prime_pow hp hstr hcard P
  have hP_card : Nat.card ↥(P : Subgroup G) = p ^ m := sylow_natCard_eq
    (hcard.trans (mul_comm 4 (p ^ m))) ((coprime_two_of_odd_prime hp).pow_right 2) P
  have htight_eq := (Group.isTightStringCGroup_fin_three_iff.mp htight).2
  rw [hcard] at htight_eq
  have hprod_k : Group.schlafliType ρ 0 * Group.schlafliType ρ 1 = 2 * p ^ m := by linarith
  obtain ⟨t, ht⟩ := (by exact dvd_trans ⟨p, rfl⟩ hdvd0 : 2 ∣ Group.schlafliType ρ 0)
  have ht_mul : t * Group.schlafliType ρ 1 = p ^ m :=
    mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) (by rw [← mul_assoc, ← ht, hprod_k])
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Fact.out).mp ⟨Group.schlafliType ρ 1, ht_mul.symm⟩
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Fact.out).mp ⟨t, mul_comm t _ ▸ ht_mul.symm⟩
  have hk0_eq : Group.schlafliType ρ 0 = 2 * p ^ a := by rw [ht, ha]
  have hk1_eq : Group.schlafliType ρ 1 = p ^ b := hb
  have hab_m : a + b = m := Nat.pow_right_injective (Fact.out : p.Prime).two_le
    (show p ^ (a + b) = p ^ m by rw [pow_add, ← ha, ← hb, ht_mul])
  let x₀ : G := (ρ 0 * ρ 1) ^ 2
  let z₀ : G := ρ 1 * ρ 2
  have hx₀_ord : orderOf x₀ = p ^ a := by
    change orderOf ((ρ 0 * ρ 1) ^ 2) = p ^ a
    rw [orderOf_pow, ← Group.schlafliType_three_zero, hk0_eq, Nat.gcd_eq_right (dvd_mul_right 2 _),
      Nat.mul_div_cancel_left _ (by decide)]
  have hz₀_ord : orderOf z₀ = p ^ b := by
    change orderOf (ρ 1 * ρ 2) = p ^ b; rw [← Group.schlafliType_three_one, hk1_eq]
  have hxP : x₀ ∈ (P : Subgroup G) := mem_sylow_of_pow_prime_pow_eq_one hp hcard P (by
    obtain ⟨r, hr⟩ := Nat.pow_dvd_pow p (hab_m ▸ Nat.le_add_right a b)
    rw [hr, pow_mul, ← hx₀_ord, pow_orderOf_eq_one, one_pow])
  have hzP : z₀ ∈ (P : Subgroup G) := mem_sylow_of_pow_prime_pow_eq_one hp hcard P (by
    obtain ⟨r, hr⟩ := Nat.pow_dvd_pow p (hab_m ▸ Nat.le_add_left b a)
    rw [hr, pow_mul, ← hz₀_ord, pow_orderOf_eq_one, one_pow])
  let x : ↥(P : Subgroup G) := ⟨x₀, hxP⟩
  let z : ↥(P : Subgroup G) := ⟨z₀, hzP⟩
  have hdisj : Subgroup.zpowers x ⊓ Subgroup.zpowers z = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨w, hwP⟩ ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    have hwx_eq : w = x₀ ^ k₁ := (congrArg Subtype.val hk₁).symm.trans
      (Subgroup.coe_zpow (P : Subgroup G) x k₁)
    have hwz_eq : w = z₀ ^ k₂ := (congrArg Subtype.val hk₂).symm.trans
      (Subgroup.coe_zpow (P : Subgroup G) z k₂)
    have hwx' : w ∈ Subgroup.closure ({ρ 0, ρ 1} : Set G) := by
      rw [hwx_eq]; exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mul_mem _
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) 2) k₁
    have hwz' : w ∈ Subgroup.closure ({ρ 1, ρ 2} : Set G) := by
      rw [hwz_eq]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) k₂
    have hinf := ((Group.isStringCGroup_fin_three_iff hstr.isInvolutionTuple).mp hstr).2.2
    have hw1 : w ∈ Subgroup.closure ({ρ 1} : Set G) := by rw [← hinf]; exact ⟨hwx', hwz'⟩
    rw [← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff_of_orderOf_eq_two
      (hstr.orderOf_eq_two 1)] at hw1
    rcases hw1 with rfl | rfl
    · exact Subgroup.one_mem ⊥
    · have hcop := P.isPGroup.orderOf_coprime (coprime_two_of_odd_prime hp) ⟨ρ 1, hwP⟩
      rw [Subgroup.orderOf_mk, hstr.orderOf_eq_two 1] at hcop; exact absurd hcop (by decide)
  let f : ↥(Subgroup.zpowers x) × ↥(Subgroup.zpowers z) → ↥(P : Subgroup G) :=
    fun q ↦ q.1.1 * q.2.1
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ hfeq
    dsimp [f] at hfeq
    have heq : u₂⁻¹ * u₁ = v₂ * v₁⁻¹ := by
      calc u₂⁻¹ * u₁ = u₂⁻¹ * (u₁ * v₁) * v₁⁻¹ := by group
        _ = u₂⁻¹ * (u₂ * v₂) * v₁⁻¹ := by rw [hfeq]
        _ = v₂ * v₁⁻¹ := by group
    have hmem : u₂⁻¹ * u₁ ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers z :=
      ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₂) hu₁,
        heq ▸ Subgroup.mul_mem _ hv₂ (Subgroup.inv_mem _ hv₁)⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hu_eq : u₁ = u₂ := by simpa [mul_assoc] using congrArg (u₂ * ·) hmem
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext (mul_left_cancel (hu_eq ▸ hfeq)))
  have hf_surj : Function.Surjective f := by
    rw [← Set.range_eq_univ, Set.eq_univ_iff_forall]; intro g
    let _ := Fintype.ofFinite ↥(Subgroup.zpowers x)
    let _ := Fintype.ofFinite ↥(Subgroup.zpowers z)
    let _ := Fintype.ofFinite ↥(P : Subgroup G)
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_mk,
        Subgroup.orderOf_mk, hx₀_ord, hz₀_ord, hP_card, ← pow_add, hab_m]⟩
    exact hbij.2 g
  have hprod : ∀ g : ↥(P : Subgroup G), ∃ c d : ℤ, g = x ^ c * z ^ d := fun g ↦ by
    obtain ⟨⟨⟨u, c, rfl⟩, ⟨v, d, rfl⟩⟩, huv⟩ := hf_surj g; exact ⟨c, d, huv.symm⟩
  let σ : MulAut ↥(P : Subgroup G) := MulAut.conjNormal (ρ 2)
  have hr0_inv : (ρ 0)⁻¹ = ρ 0 := hstr.isInvolutionTuple.inv_eq_self 0
  have hr1_inv : (ρ 1)⁻¹ = ρ 1 := hstr.isInvolutionTuple.inv_eq_self 1
  have hr2_inv : (ρ 2)⁻¹ = ρ 2 := hstr.isInvolutionTuple.inv_eq_self 2
  have hσz : σ z = z⁻¹ := by
    apply Subtype.ext; rw [MulAut.conjNormal_apply]
    change ρ 2 * (ρ 1 * ρ 2) * (ρ 2)⁻¹ = (ρ 1 * ρ 2)⁻¹
    rw [hr2_inv, mul_inv_rev, hr1_inv, hr2_inv]
    calc ρ 2 * (ρ 1 * ρ 2) * ρ 2 = ρ 2 * ρ 1 * (ρ 2 * ρ 2) := by group
      _ = ρ 2 * ρ 1 := by rw [← sq, hstr.isInvolutionTuple.sq_eq_one 2, mul_one]
  have hσx : σ x = z⁻¹ * x⁻¹ * z := by
    apply Subtype.ext; rw [MulAut.conjNormal_apply]
    change ρ 2 * (ρ 0 * ρ 1) ^ 2 * (ρ 2)⁻¹ =
      (ρ 1 * ρ 2)⁻¹ * ((ρ 0 * ρ 1) ^ 2)⁻¹ * (ρ 1 * ρ 2)
    have hr1_sq : ρ 1 * ρ 1 = 1 := hstr.isInvolutionTuple.mul_self_eq_one 1
    have hinv12 : (ρ 1 * ρ 2)⁻¹ = ρ 2 * ρ 1 := by rw [mul_inv_rev, hr1_inv, hr2_inv]
    have hinv01 : ((ρ 0 * ρ 1) ^ 2)⁻¹ = ρ 1 * ρ 0 * ρ 1 * ρ 0 := by
      simp only [sq, mul_inv_rev, hr0_inv, hr1_inv, mul_assoc]
    rw [hr2_inv, hinv12, hinv01, sq]
    calc ρ 2 * (ρ 0 * ρ 1 * (ρ 0 * ρ 1)) * ρ 2
      _ = ρ 2 * ρ 0 * ρ 1 * ρ 0 * ρ 1 * ρ 2 := by group
      _ = ρ 2 * (ρ 1 * ρ 1) * ρ 0 * ρ 1 * ρ 0 * ρ 1 * ρ 2 := by rw [hr1_sq, mul_one]
      _ = (ρ 2 * ρ 1) * (ρ 1 * ρ 0 * ρ 1 * ρ 0) * (ρ 1 * ρ 2) := by group
  exact isMulCommutative_of_zpowers_mul_aut hp P.isPGroup hprod σ hσz hσx

/-- If a non-degenerate rank-$3$ string C-group $(G, \rho)$ of order $4p^m$ ($p$ odd prime) is
tight, then its Sylow $p$-subgroup $P$ is abelian. -/
theorem isMulCommutative_of_isTightStringCGroup {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (htight : Group.IsTightStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) :
    IsMulCommutative ↥(P : Subgroup G) := by
  have hsq := hρ.isStringCGroup.isInvolutionTuple.sq_eq_one
  rcases schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow hp hρ hcard with
    ⟨_, hd1⟩ | ⟨_, hd1⟩
  · exact isMulCommutative_of_isTight_even_first hp
      (Group.isNondegenerateStringCGroup_dualTuple.mpr hρ)
      (Group.isTightStringCGroup_dualTuple.mpr htight) hcard P
      (by rwa [Group.schlafliType_dualTuple_three_zero hsq])
  · rw [Group.schlafliType_dualTuple_three_one hsq] at hd1
    exact isMulCommutative_of_isTight_even_first hp hρ htight hcard P hd1

/-- **Theorem 2** (`\label{maintheorem2}` of Hou–Feng–Leemans–Qu): For an odd prime $p$,
$m \ge 2$, a non-degenerate rank-$3$ string C-group $(G, \{\rho_0, \rho_1, \rho_2\})$ of order
$4p^m$, and a Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$:

1. $P$ is abelian if and only if $(G, \rho)$ is tight;
2. When tight (equivalently, when $P$ is abelian), there exist $1 \le l_1 \le l_2$ with
   $l_1 + l_2 = m$ such that $(G, \rho)$ is isomorphic up to duality to `tightTuple p l₁ l₂` on
   `TightStringCGroup p l₁ l₂` $\simeq^* (C_{p^{l_1}} \times C_{p^{l_2}}) \rtimes (C_2 \times C_2)$,
   with $P = \langle x, y \rangle$ satisfying the Section 4 presentation ($x^{p^{l_2}} = 1$,
   $y^{p^{l_1}} = 1$, and either $\rho_1 = x y \rho_2$ in $B \times D$ or $\rho_1 = x y \rho_0$
   in $C \times D$).

Note: $2 \le m$ is forced automatically by the remaining hypotheses (as $1 \le l_1 \le l_2$ with
$l_1 + l_2 = m$, or via `two_le_of_natCard_eq_four_mul_prime_pow`), so `maintheorem2` holds
without a separate `2 ≤ m` assumption. -/
theorem maintheorem2 {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) :
    (IsMulCommutative ↥(P : Subgroup G) ↔ Group.IsTightStringCGroup ρ) ∧
    (Group.IsTightStringCGroup ρ →
      ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ l₁ ≤ l₂ ∧ l₁ + l₂ = m ∧
        Group.StringCGroupEquivUpToDuality ρ (tightTuple p l₁ l₂) ∧
        ∃ x y : G, x ∈ (P : Subgroup G) ∧ y ∈ (P : Subgroup G) ∧
          x ^ (p ^ l₂) = 1 ∧ y ^ (p ^ l₁) = 1 ∧ Commute x y ∧
          (P : Subgroup G) = Subgroup.closure {x, y} ∧
          ((rightConj x (ρ 0) = x ∧ rightConj x (ρ 2) = x⁻¹ ∧
            rightConj y (ρ 0) = y⁻¹ ∧ rightConj y (ρ 2) = y⁻¹ ∧
            ρ 1 = x * y * ρ 2) ∨
           (rightConj x (ρ 0) = x⁻¹ ∧ rightConj x (ρ 2) = x ∧
            rightConj y (ρ 0) = y⁻¹ ∧ rightConj y (ρ 2) = y⁻¹ ∧
            ρ 1 = x * y * ρ 0))) :=
  ⟨⟨fun hc ↦ (isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative hp hρ hcard P hc).1,
    fun ht ↦ isMulCommutative_of_isTightStringCGroup hp hρ ht hcard P⟩,
   fun ht ↦ (isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative hp hρ hcard P
     (isMulCommutative_of_isTightStringCGroup hp hρ ht hcard P)).2⟩

/-- **Ordered uniqueness**: any rank-$3$ string C-group $(G, \rho)$ of order $4p^m$ ($p$ odd
prime) and Schläfli type $\{2p^{l_1}, p^{l_2}\}$ with $1 \le l_1 \le l_2$ and $l_1 + l_2 = m$
is isomorphic (`Group.StringCGroupIso`) to `tightTuple p l₁ l₂`. -/
theorem tightStringCGroup_iso_of_schlafliType {G : Type*} [Group G] {p m l₁ l₂ : ℕ}
    [Fact p.Prime] (hp : Odd p) (hl₁ : 1 ≤ l₁) (hl₂ : l₁ ≤ l₂) (hm : l₁ + l₂ = m)
    {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (hk₀ : Group.schlafliType ρ 0 = 2 * p ^ l₁) (hk₁ : Group.schlafliType ρ 1 = p ^ l₂) :
    Group.StringCGroupIso ρ (tightTuple p l₁ l₂) := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hp3 : 3 ≤ p := (eq_or_lt_of_le (Fact.out : p.Prime).two_le).elim
    (fun h2 ↦ absurd (h2 ▸ hp) (by decide)) id
  have hnd : Group.IsNondegenerateStringCGroup ρ := by
    rw [Group.isNondegenerateStringCGroup_iff_three_le]
    refine ⟨hρ, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · rw [hk₀]; have : 3 ≤ p ^ l₁ := le_trans hp3 (Nat.le_self_pow (by omega) p); omega
    · rw [hk₁]; exact le_trans hp3 (Nat.le_self_pow (by omega) p)
  have htight : Group.IsTightStringCGroup ρ := by
    rw [Group.isTightStringCGroup_fin_three_iff]
    refine ⟨hρ, ?_⟩; rw [hk₀, hk₁, hcard, ← hm, pow_add]; ring
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨l₁', l₂', -, hl₂', -, heq, -⟩ := (maintheorem2 hp hnd hcard P).2 htight
  rw [Group.stringCGroupEquivUpToDuality_iff] at heq
  rcases heq with hiso | hiso_dual
  · have h0 : 2 * p ^ l₁ = 2 * p ^ l₁' := by
      rw [← hk₀, hiso.schlafliType_eq 0, schlafliType_tightTuple_zero hp]
    have h1 : p ^ l₂ = p ^ l₂' := by
      rw [← hk₁, hiso.schlafliType_eq 1, schlafliType_tightTuple_one hl₂']
    have hl1_pow : p ^ l₁ = p ^ l₁' := by omega
    have hl1_eq : l₁ = l₁' := Nat.pow_right_injective (Fact.out : p.Prime).two_le hl1_pow
    have hl2_eq : l₂ = l₂' := Nat.pow_right_injective (Fact.out : p.Prime).two_le h1
    rwa [hl1_eq, hl2_eq]
  · have heven : p ^ l₂ = 2 * p ^ l₁' := calc
      p ^ l₂ = Group.schlafliType ρ 1 := hk₁.symm
      _ = Group.schlafliType (Group.dualTuple ρ) 0 :=
          (Group.schlafliType_dualTuple_three_zero hρ.isInvolutionTuple.sq_eq_one).symm
      _ = Group.schlafliType (tightTuple p l₁' l₂') 0 := hiso_dual.schlafliType_eq 0
      _ = 2 * p ^ l₁' := schlafliType_tightTuple_zero hp
    have hodd : Odd (p ^ l₂) := hp.pow (n := l₂)
    rw [heven] at hodd; exact absurd hodd (by simp [Nat.not_odd_iff_even])

/-- **Uniqueness up to duality**: for $1 \le l_1 \le l_2$ with $l_1 + l_2 = m$, any rank-$3$
string C-group $(G, \rho)$ of order $4p^m$ ($p$ odd prime) with Schläfli type $\{2p^{l_1},
p^{l_2}\}$ (in either order) is equivalent up to duality to `tightTuple p l₁ l₂`. -/
theorem tightStringCGroup_unique {G : Type*} [Group G] {p m l₁ l₂ : ℕ} [Fact p.Prime]
    (hp : Odd p) (hl₁ : 1 ≤ l₁) (hl₂ : l₁ ≤ l₂) (hm : l₁ + l₂ = m)
    {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (htype : (Group.schlafliType ρ 0 = 2 * p ^ l₁ ∧ Group.schlafliType ρ 1 = p ^ l₂) ∨
      (Group.schlafliType ρ 0 = p ^ l₂ ∧ Group.schlafliType ρ 1 = 2 * p ^ l₁)) :
    Group.StringCGroupEquivUpToDuality ρ (tightTuple p l₁ l₂) := by
  rw [Group.stringCGroupEquivUpToDuality_iff]
  rcases htype with ⟨hk₀, hk₁⟩ | ⟨hk₀, hk₁⟩
  · exact Or.inl (tightStringCGroup_iso_of_schlafliType hp hl₁ hl₂ hm hρ hcard hk₀ hk₁)
  · have hsq := hρ.isInvolutionTuple.sq_eq_one
    exact Or.inr (tightStringCGroup_iso_of_schlafliType hp hl₁ hl₂ hm
      (Group.isStringCGroup_dualTuple.mpr hρ) hcard
      (by rw [Group.schlafliType_dualTuple_three_zero hsq, hk₁])
      (by rw [Group.schlafliType_dualTuple_three_one hsq, hk₀]))

/-- First counterexample to `\label{maintheorem2}` (lines 210–211 of
`main.tex`) at $p = 3, l_1 = 1, l_2 = 2$: in
`TightStringCGroup 3 2 1` of order $108 = 4 \cdot 3^3$ with $x^3 = 1$, $y^9 = 1$,
$x^{\rho_0} = x$, $x^{\rho_2} = x^{-1}$, $y^{\rho_0} = y^{-1}$, $y^{\rho_2} = y^{-1}$, the
literally printed middle generator $\rho_1^{\mathrm{lit}} = x y \rho_0$ is not an involution
and fails `Group.IsStringCGroup`. -/
theorem erratum_maintheorem2_literal_not_involution :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let x := tightX 3 2 1
    let y := tightY 3 2 1
    let r₀ := tightRho₀ 3 2 1
    let r₂ := tightRho₂ 3 2 1
    let r₁_lit := x * y * r₀
    Nat.card (TightStringCGroup 3 2 1) = 4 * 3 ^ 3 ∧
      x ^ 3 ^ 1 = 1 ∧ y ^ 3 ^ 2 = 1 ∧
      rightConj x r₀ = x ∧ rightConj x r₂ = x⁻¹ ∧
      rightConj y r₀ = y⁻¹ ∧ rightConj y r₂ = y⁻¹ ∧
      r₁_lit ^ 2 ≠ 1 ∧ ¬ Group.IsStringCGroup ![r₀, r₁_lit, r₂] := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsq_ne : (tightX 3 2 1 * tightY 3 2 1 * tightRho₀ 3 2 1) ^ 2 ≠ 1 := fun h1 ↦ by
    rw [mul_involution_sq (tightRho₀_sq 3 2 1), rightConj_tightX_tightRho₀,
      rightConj_tightY_tightRho₀] at h1
    have hx2 : tightX 3 2 1 ^ 2 = 1 := by
      calc tightX 3 2 1 ^ 2
        _ = tightX 3 2 1 * tightY 3 2 1 * (tightX 3 2 1 * (tightY 3 2 1)⁻¹) := by
            rw [sq]; calc tightX 3 2 1 * tightX 3 2 1
              _ = tightX 3 2 1 * (tightY 3 2 1 * (tightY 3 2 1)⁻¹) * tightX 3 2 1 := by simp
              _ = tightX 3 2 1 * tightY 3 2 1 * ((tightY 3 2 1)⁻¹ * tightX 3 2 1) := by group
              _ = tightX 3 2 1 * tightY 3 2 1 * (tightX 3 2 1 * (tightY 3 2 1)⁻¹) := by
                  rw [(commute_tightX_tightY 3 2 1).symm.inv_left.eq]
        _ = 1 := h1
    rw [tightX_pow_nat] at hx2
    have hmod := congrArg (fun g : TightStringCGroup 3 2 1 ↦ (Multiplicative.toAdd g.left).1) hx2
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd, SemidirectProduct.one_left, toAdd_one,
      Prod.fst_zero] at hmod
    exact absurd hmod (by decide)
  exact ⟨natCard_tightStringCGroup 3 2 1, tightX_pow 3 2 1, tightY_pow 3 2 1,
    rightConj_tightX_tightRho₀ 3 2 1, rightConj_tightX_tightRho₂ 3 2 1,
    rightConj_tightY_tightRho₀ 3 2 1, rightConj_tightY_tightRho₂ 3 2 1, hsq_ne,
    fun hC ↦ hsq_ne (hC.isInvolutionTuple.sq_eq_one 1)⟩

/-- Second counterexample to `\label{maintheorem2}` (lines 210–211): even after replacing
$\rho_0$ by $\rho_2$ in $\rho_1 = x y \rho_2$ while keeping $x^3 = 1, y^9 = 1$ ($l_1 = 1,
l_2 = 2$), the triple `tightTuple 3 2 1` has Schläfli type $\{18, 9\}$ and violates the
intersection property $\langle \rho_0, \rho_1 \rangle \cap \langle \rho_1, \rho_2 \rangle =
\langle \rho_1 \rangle$, hence fails `Group.IsStringCGroup`. -/
theorem erratum_maintheorem2_swapped_exp_not_stringCGroup :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Nat.card (TightStringCGroup 3 2 1) = 4 * 3 ^ 3 ∧
      tightX 3 2 1 ^ 3 ^ 1 = 1 ∧ tightY 3 2 1 ^ 3 ^ 2 = 1 ∧
      Group.schlafliType (tightTuple 3 2 1) 0 = 18 ∧
      Group.schlafliType (tightTuple 3 2 1) 1 = 9 ∧
      Subgroup.closure ({tightRho₀ 3 2 1, tightRho₁ 3 2 1} : Set (TightStringCGroup 3 2 1)) ⊓
        Subgroup.closure {tightRho₁ 3 2 1, tightRho₂ 3 2 1} ≠
        Subgroup.closure {tightRho₁ 3 2 1} ∧
      ¬ Group.IsStringCGroup (tightTuple 3 2 1) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 : Group.schlafliType (tightTuple 3 2 1) 0 = 18 := by
    simpa using schlafliType_tightTuple_zero (p := 3) (l₁ := 2) (l₂ := 1) (by decide)
  have h1 : Group.schlafliType (tightTuple 3 2 1) 1 = 9 := by
    rw [Group.schlafliType_three_one, tightTuple_one, tightTuple_two, tightRho₁_mul_tightRho₂]
    refine (orderOf_eq_iff (by decide)).mpr ⟨?_, fun m hmlt hm0 hm ↦ ?_⟩
    · rw [tightX_mul_tightY_pow]
      have h9a : ((9 : ℕ) : ZMod (3 ^ 1)) = 0 := by decide
      have h9b : ((9 : ℕ) : ZMod (3 ^ 2)) = 0 := by decide
      rw [h9a, h9b]; ext <;> simp
    · have hpow := tightX_mul_tightY_pow 3 2 1 m
      rw [hm] at hpow
      have h0 : (m : ZMod 9) = 0 := by
        simpa using congrArg (fun g : TightStringCGroup 3 2 1 ↦ (Multiplicative.toAdd g.left).2)
          hpow.symm
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hm0 h0) (not_le_of_gt hmlt)
  have hr1_ne : tightRho₁ 3 2 1 ≠ 1 := fun h1 ↦ by
    have hr := congrArg (fun g : TightStringCGroup 3 2 1 ↦ (Multiplicative.toAdd g.right).2) h1
    rw [tightRho₁_def, tightX_def, tightY_def, tightRho₂_def] at hr
    simp at hr
  have hinter : Subgroup.closure ({tightRho₀ 3 2 1, tightRho₁ 3 2 1} :
      Set (TightStringCGroup 3 2 1)) ⊓
      Subgroup.closure {tightRho₁ 3 2 1, tightRho₂ 3 2 1} ≠
      Subgroup.closure {tightRho₁ 3 2 1} := by
    intro heq
    have hy3_01 : tightY 3 2 1 ^ 3 ∈
        Subgroup.closure ({tightRho₀ 3 2 1, tightRho₁ 3 2 1} : Set (TightStringCGroup 3 2 1)) := by
      have hy3_eq : tightY 3 2 1 ^ 3 = (tightRho₀ 3 2 1 * tightRho₁ 3 2 1) ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, tightRho₀_mul_tightRho₁_sq, ← pow_mul,
          inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, show 3 + 2 * 3 = 3 ^ 2 by decide,
          tightY_pow 3 2 1]
      rw [hy3_eq]
      exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) 6
    have hy3_12 : tightY 3 2 1 ^ 3 ∈
        Subgroup.closure ({tightRho₁ 3 2 1, tightRho₂ 3 2 1} : Set (TightStringCGroup 3 2 1)) := by
      have hy3_eq : tightY 3 2 1 ^ 3 = (tightRho₁ 3 2 1 * tightRho₂ 3 2 1) ^ 3 := by
        have hx3 : tightX 3 2 1 ^ 3 = 1 := by simpa using tightX_pow 3 2 1
        rw [tightRho₁_mul_tightRho₂, (commute_tightX_tightY 3 2 1).mul_pow, hx3, one_mul]
      rw [hy3_eq]
      exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) 3
    have hy3_1 : tightY 3 2 1 ^ 3 ∈ Subgroup.closure ({tightRho₁ 3 2 1} :
        Set (TightStringCGroup 3 2 1)) := by rw [← heq]; exact ⟨hy3_01, hy3_12⟩
    rw [← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff_of_orderOf_eq_two
      (orderOf_eq_prime (tightRho₁_sq 3 2 1) hr1_ne)] at hy3_1
    rcases hy3_1 with h_one | h_r1
    · rw [tightY_pow_nat] at h_one
      have hmod := congrArg
        (fun g : TightStringCGroup 3 2 1 ↦ (Multiplicative.toAdd g.left).2) h_one
      simp only [SemidirectProduct.left_inl, toAdd_ofAdd, SemidirectProduct.one_left, toAdd_one,
        Prod.snd_zero] at hmod
      exact absurd hmod (by decide)
    · have hmod := congrArg
        (fun g : TightStringCGroup 3 2 1 ↦ (Multiplicative.toAdd g.right).2) h_r1
      rw [tightY_pow_nat, tightRho₁_def, tightX_def, tightY_def, tightRho₂_def] at hmod
      simp at hmod
  refine ⟨natCard_tightStringCGroup 3 2 1, tightX_pow 3 2 1, tightY_pow 3 2 1, h0, h1, hinter,
    fun hC ↦ hinter ?_⟩
  have h' := ((Group.isStringCGroup_fin_three_iff hC.isInvolutionTuple).mp hC).2.2
  simpa [tightTuple_zero, tightTuple_one, tightTuple_two] using h'

end Papers.arxiv_2407_10388
