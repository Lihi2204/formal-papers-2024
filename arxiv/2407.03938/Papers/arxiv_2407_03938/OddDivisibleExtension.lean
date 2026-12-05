module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Kada Williams, "Monochromatic
   Sumsets in Countable Colourings of Abelian Groups", arXiv:2407.03938,
   https://arxiv.org/abs/2407.03938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Torsion.DivisionSubgroup
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.NormNum

/-!
# Odd-Order Divisible Extensions Without Elements of Order 4

This module formalizes the odd-order divisibility extension of Section 2 of Leader and Williams
(`arXiv:2407.03938`, "Monochromatic Sumsets in Countable Colourings of Abelian Groups"). Starting
from any additive commutative group `G` having no elements of order 4 (`NoOrderFour G`), we
construct a group `OddDivisibleClosure G` containing `G` as a subgroup, having no elements of
order 4, and in which every element of odd finite order is divisible by every positive integer
inside the odd-order torsion subgroup.

## Main declarations

- `NoOrderFour`: predicate asserting `∀ g : G, addOrderOf g ≠ 4`, with equivalence to
  `∀ g : G, 4 • g = 0 → 2 • g = 0`.
- `oddTorsion`: the additive subgroup of elements of odd finite additive order.
- `OddPrimeStep`: single-step extension `(K × ℤ) ⧸ ⟨(x, p)⟩` adjoining a `p`-th root of an
  odd-order element `x` while preserving `NoOrderFour`.
- `OddDivisibleStep`: simultaneous odd-prime root extension over all odd-order elements and odd
  primes in `K`.
- `OddDivisibleClosure`: the `ℕ`-indexed directed limit of iterating `OddDivisibleStep`, embedding
  `G`, preserving `NoOrderFour`, and making `oddTorsion (OddDivisibleClosure G)` divisible
  (`AddCommGroup.IsDivisible`).

## Source correspondence

- `main.tex` (Section 2, first part of the proof of `\label{main}`):
  the extension `(G × ℤ) / ⟨(x, p)⟩` and its iteration to obtain `H ⊇ G` with no elements of
  order 4 in which every odd-order element is divisible.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03938

section NoOrderFour

/-- Predicate asserting that an additive group `G` contains no elements of additive order `4`. -/
def NoOrderFour (G : Type*) [AddGroup G] : Prop :=
  ∀ g : G, addOrderOf g ≠ 4

/-- Definitional unfolding of `NoOrderFour`. -/
lemma noOrderFour_def (G : Type*) [AddGroup G] :
    NoOrderFour G = (∀ g : G, addOrderOf g ≠ 4) := by rfl

/-- Characterization of `NoOrderFour G`. -/
@[simp]
lemma noOrderFour_iff (G : Type*) [AddGroup G] :
    NoOrderFour G ↔ ∀ g : G, addOrderOf g ≠ 4 := by rfl

/-- An additive group has no elements of order `4` if and only if `4 • g = 0` implies `2 • g = 0`
for all `g : G`. -/
theorem noOrderFour_iff_four_nsmul_eq_zero {G : Type*} [AddGroup G] :
    NoOrderFour G ↔ ∀ g : G, 4 • g = 0 → 2 • g = 0 := by
  refine ⟨fun h g h4 ↦ ?_, fun h g hord ↦ ?_⟩
  · have hpos : 0 < addOrderOf g := addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨4, by decide, h4⟩)
    have hdvd : addOrderOf g ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
    have hle : addOrderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne4 : addOrderOf g ≠ 4 := h g
    have hor : addOrderOf g = 1 ∨ addOrderOf g = 2 := by
      interval_cases hord : addOrderOf g <;> simp_all
    rcases hor with h1 | h2
    · have hg0 : g = 0 := by rw [← one_nsmul g, ← h1, addOrderOf_nsmul_eq_zero]
      simp [hg0]
    · rw [← h2, addOrderOf_nsmul_eq_zero]
  · have h4 : 4 • g = 0 := by rw [← hord, addOrderOf_nsmul_eq_zero]
    have h2 : 2 • g = 0 := h g h4
    have hdvd : addOrderOf g ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
    rw [hord] at hdvd
    omega

/-- `NoOrderFour` pulls back along injective additive group homomorphisms. -/
theorem NoOrderFour.of_injective {G H : Type*} [AddGroup G] [AddGroup H]
    (hH : NoOrderFour H) {f : G →+ H} (hf : Function.Injective f) : NoOrderFour G := by
  intro g hg
  exact hH (f g) (by rwa [addOrderOf_injective f hf g])

end NoOrderFour

section OddTorsion

/-- The additive subgroup of all elements of odd finite additive order in an additive commutative
group `G`. -/
def oddTorsion (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {g : G | IsOfFinAddOrder g ∧ Odd (addOrderOf g)}
  zero_mem' := ⟨IsOfFinAddOrder.zero, by simp⟩
  add_mem' := by
    rintro a b ⟨ha_fin, ha_odd⟩ ⟨hb_fin, hb_odd⟩
    refine ⟨ha_fin.add hb_fin, ?_⟩
    have hmul_a : (addOrderOf a * addOrderOf b) • a = 0 := by
      rw [mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hmul_b : (addOrderOf a * addOrderOf b) • b = 0 := by
      rw [mul_comm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hmul : (addOrderOf a * addOrderOf b) • (a + b) = 0 := by
      rw [smul_add, hmul_a, hmul_b, zero_add]
    have hdvd : addOrderOf (a + b) ∣ addOrderOf a * addOrderOf b :=
      addOrderOf_dvd_of_nsmul_eq_zero hmul
    exact (ha_odd.mul hb_odd).of_dvd_nat hdvd
  neg_mem' := by
    rintro a ⟨ha_fin, ha_odd⟩
    exact ⟨ha_fin.neg, by simpa [addOrderOf_neg] using ha_odd⟩

/-- Membership criterion for `oddTorsion G`. -/
@[simp]
lemma mem_oddTorsion_iff {G : Type*} [AddCommGroup G] {g : G} :
    g ∈ oddTorsion G ↔ IsOfFinAddOrder g ∧ Odd (addOrderOf g) := by rfl

/-- Any element of `oddTorsion G` annihilated by `2` is `0`. -/
lemma oddTorsion_two_nsmul_eq_zero {G : Type*} [AddCommGroup G] {g : G}
    (hg : g ∈ oddTorsion G) (h2 : 2 • g = 0) : g = 0 := by
  have hdvd : addOrderOf g ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hodd : Odd (addOrderOf g) := hg.2
  have h1 : addOrderOf g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact h
    · exfalso; exact absurd (h ▸ hodd) (by decide)
  rw [← one_nsmul g, ← h1, addOrderOf_nsmul_eq_zero]

/-- Every element of `oddTorsion G` has odd additive order inside `oddTorsion G`. -/
lemma addOrderOf_oddTorsion_odd {G : Type*} [AddCommGroup G] (g : oddTorsion G) :
    Odd (addOrderOf g) := by
  simpa [AddSubgroup.addOrderOf_coe] using g.2.2

/-- `oddTorsion G` is a torsion group. -/
lemma isAddTorsion_oddTorsion (G : Type*) [AddCommGroup G] :
    IsAddTorsion (oddTorsion G) := fun g ↦
  (AddSubgroup.subtype_injective (oddTorsion G)).isOfFinAddOrder_iff.mp g.2.1

end OddTorsion

section SingleStepExtension

/-- Single-step extension `(K × ℤ) ⧸ ⟨(x, p)⟩` adjoining a `p`-th root of `x` (`main.tex` lines
179–185). -/
abbrev OddPrimeStep (K : Type*) [AddCommGroup K] (x : K) (p : ℕ) : Type _ :=
  (K × ℤ) ⧸ AddSubgroup.zmultiples (x, (p : ℤ))

/-- Canonical homomorphism from `K` into `OddPrimeStep K x p`. -/
def oddPrimeStepEmbed (K : Type*) [AddCommGroup K] (x : K) (p : ℕ) :
    K →+ OddPrimeStep K x p :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (x, (p : ℤ)))).comp (AddMonoidHom.inl K ℤ)

/-- `oddPrimeStepEmbed K x p` is injective whenever `p ≠ 0`. -/
theorem oddPrimeStepEmbed_injective {K : Type*} [AddCommGroup K] (x : K) {p : ℕ} (hp : p ≠ 0) :
    Function.Injective (oddPrimeStepEmbed K x p) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  rw [oddPrimeStepEmbed, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hg
  obtain ⟨m, hm⟩ := hg
  have hm1 : m • x = g := congrArg Prod.fst hm
  have hm2 : m * (p : ℤ) = 0 := by simpa [zsmul_eq_mul] using congrArg Prod.snd hm
  have hm0 : m = 0 := (mul_eq_zero.mp hm2).resolve_right (Int.natCast_ne_zero.mpr hp)
  rw [← hm1, hm0, zero_zsmul]

/-- In `OddPrimeStep K x p`, the element `⟦(0, -1)⟧` satisfies `p • ⟦(0, -1)⟧ = ι x`. -/
theorem oddPrimeStep_p_smul_eq (K : Type*) [AddCommGroup K] (x : K) (p : ℕ) :
    p • (QuotientAddGroup.mk (0, (-1 : ℤ)) : OddPrimeStep K x p) = oddPrimeStepEmbed K x p x := by
  rw [oddPrimeStepEmbed, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
    QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_nsmul, eq_comm, ← sub_eq_zero,
    ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨1, ?_⟩
  ext <;> simp

/-- If `K` has no elements of order `4` and `p` is an odd prime, then `OddPrimeStep K x p` has no
elements of order `4`. -/
theorem NoOrderFour.oddPrimeStep {K : Type*} [AddCommGroup K] (hK : NoOrderFour K) (x : K)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : NoOrderFour (OddPrimeStep K x p) := by
  rw [noOrderFour_iff_four_nsmul_eq_zero] at hK ⊢
  intro z hz
  obtain ⟨⟨g, r⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hz
  obtain ⟨m, hm⟩ := hz
  have hm1 : m • x = 4 • g := congrArg Prod.fst hm
  have hm2 : m * (p : ℤ) = 4 * r := by
    simpa [nsmul_eq_mul, zsmul_eq_mul] using congrArg Prod.snd hm
  have hcop : IsCoprime (p : ℤ) 4 := by
    have hcop_nat : Nat.Coprime p 4 := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hp2 ?_
      have hd2 : p ∣ 2 := by
        have : p ∣ 2 ^ 2 := by simpa using hdvd
        exact hp.dvd_of_dvd_pow this
      exact ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hp.ne_one
    exact hcop_nat.isCoprime
  have hp_dvd_4r : (p : ℤ) ∣ 4 * r := ⟨m, by rw [← hm2, mul_comm]⟩
  have hp_dvd_r : (p : ℤ) ∣ r := hcop.dvd_of_dvd_mul_left hp_dvd_4r
  obtain ⟨q, rfl⟩ := hp_dvd_r
  have hm_eq : m = 4 * q := by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    apply mul_right_cancel₀ hp0
    calc
      m * (p : ℤ) = 4 * ((p : ℤ) * q) := hm2
      _ = (4 * q) * (p : ℤ) := by ring
  have h4gq : 4 • (g - q • x) = 0 := by
    rw [smul_sub, ← hm1, hm_eq, mul_zsmul, ← natCast_zsmul, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
      natCast_zsmul, sub_self]
  have h2gq : 2 • (g - q • x) = 0 := hK (g - q • x) h4gq
  have hcoset : (QuotientAddGroup.mk (g, (p : ℤ) * q) : OddPrimeStep K x p) =
      QuotientAddGroup.mk (g - q • x, (0 : ℤ)) := by
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨q, ?_⟩
    ext
    · simp [sub_sub_cancel]
    · simp [mul_comm]
  rw [hcoset, ← QuotientAddGroup.mk_nsmul, Prod.smul_mk, h2gq, smul_zero]
  rfl

end SingleStepExtension

section SimultaneousStep

/-- Pairs `(x, p)` where `x : K` has odd finite additive order and `p` is an odd prime. -/
abbrev OddPrimePair (K : Type*) [AddCommGroup K] : Type _ :=
  {xp : K × ℕ // IsOfFinAddOrder xp.1 ∧ Odd (addOrderOf xp.1) ∧ xp.2.Prime ∧ xp.2 ≠ 2}

/-- Coordinatewise scaling homomorphism `(xp ↦ p • c xp)` used to define the relation subgroup
for simultaneous odd-prime root adjunction. -/
@[expose] def scaleRel (K : Type*) [AddCommGroup K] :
    (OddPrimePair K →₀ ℤ) →+ (OddPrimePair K →₀ ℤ) where
  toFun c :=
    { support := c.support
      toFun := fun xp ↦ (xp.1.2 : ℤ) * c xp
      mem_support_toFun := fun xp ↦ by
        have hp : (xp.1.2 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr xp.2.2.2.1.ne_zero
        rw [Finsupp.mem_support_iff, ne_eq, ne_eq, mul_eq_zero, not_or]
        exact ⟨fun hc ↦ ⟨hp, hc⟩, fun h ↦ h.2⟩ }
  map_zero' := by ext; simp
  map_add' c₁ c₂ := by ext; simp [mul_add]

@[simp]
lemma scaleRel_apply {K : Type*} [AddCommGroup K] (c : OddPrimePair K →₀ ℤ)
    (xp : OddPrimePair K) : scaleRel K c xp = (xp.1.2 : ℤ) * c xp := by rfl

/-- Summation homomorphism `(c ↦ ∑ xp, c xp • x)` used to define the relation subgroup for
simultaneous odd-prime root adjunction. -/
@[expose] noncomputable def sumRel (K : Type*) [AddCommGroup K] :
    (OddPrimePair K →₀ ℤ) →+ K :=
  (Finsupp.linearCombination ℤ fun xp : OddPrimePair K ↦ xp.1.1).toAddMonoidHom

@[simp]
lemma sumRel_single {K : Type*} [AddCommGroup K] (xp : OddPrimePair K) (k : ℤ) :
    sumRel K (Finsupp.single xp k) = k • xp.1.1 := by
  simp [sumRel]

/-- The subgroup of `K × (OddPrimePair K →₀ ℤ)` generated by all pairs `(x, p • e_{(x,p)})`. -/
@[expose] noncomputable def relSubgroup (K : Type*) [AddCommGroup K] :
    AddSubgroup (K × (OddPrimePair K →₀ ℤ)) :=
  ((sumRel K).prod (scaleRel K)).range

/-- Simultaneous odd-prime root extension of `K` adjoining a `p`-th root for every odd-order
element `x` and every odd prime `p`. -/
abbrev OddDivisibleStep (K : Type*) [AddCommGroup K] : Type _ :=
  (K × (OddPrimePair K →₀ ℤ)) ⧸ relSubgroup K

/-- Canonical embedding of `K` into `OddDivisibleStep K`. -/
noncomputable def oddDivisibleStepEmbed (K : Type*) [AddCommGroup K] :
    K →+ OddDivisibleStep K :=
  (QuotientAddGroup.mk' (relSubgroup K)).comp (AddMonoidHom.inl K (OddPrimePair K →₀ ℤ))

/-- `oddDivisibleStepEmbed K` is injective. -/
theorem oddDivisibleStepEmbed_injective (K : Type*) [AddCommGroup K] :
    Function.Injective (oddDivisibleStepEmbed K) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  rw [oddDivisibleStepEmbed, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hg
  obtain ⟨c, hc⟩ := hg
  have hfst : sumRel K c = g := congrArg Prod.fst hc
  have hsnd : scaleRel K c = 0 := congrArg Prod.snd hc
  have hc0 : c = 0 := by
    ext xp
    have hxp := DFunLike.congr_fun hsnd xp
    rw [scaleRel_apply, Finsupp.zero_apply, mul_eq_zero] at hxp
    exact hxp.resolve_left (Int.natCast_ne_zero.mpr xp.2.2.2.1.ne_zero)
  rw [← hfst, hc0, map_zero]

/-- In `OddDivisibleStep K`, every element of `oddTorsion K` is divisible by every odd prime `p`. -/
theorem oddDivisibleStep_exists_prime_root {K : Type*} [AddCommGroup K] {x : K}
    (hx : x ∈ oddTorsion K) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ w : OddDivisibleStep K, p • w = oddDivisibleStepEmbed K x := by
  let xp : OddPrimePair K := ⟨(x, p), hx.1, hx.2, hp, hp2⟩
  refine ⟨QuotientAddGroup.mk (0, -Finsupp.single xp 1), ?_⟩
  rw [oddDivisibleStepEmbed, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
    QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_nsmul, eq_comm, ← sub_eq_zero,
    ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  refine ⟨Finsupp.single xp 1, Prod.ext ?_ (Finsupp.ext fun y ↦ ?_)⟩
  · simp [xp]
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_neg, sub_neg_eq_add, zero_add,
      AddMonoidHom.prod_apply, scaleRel_apply, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    by_cases hy : xp = y
    · subst hy; simp [xp]
    · simp [hy]

/-- If `K` has no elements of order `4`, then `OddDivisibleStep K` has no elements of order `4`. -/
theorem NoOrderFour.oddDivisibleStep {K : Type*} [AddCommGroup K] (hK : NoOrderFour K) :
    NoOrderFour (OddDivisibleStep K) := by
  rw [noOrderFour_iff_four_nsmul_eq_zero] at hK ⊢
  intro z hz
  obtain ⟨⟨g, f⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
  obtain ⟨c, hc⟩ := hz
  have hfst : sumRel K c = 4 • g := congrArg Prod.fst hc
  have hsnd : scaleRel K c = 4 • f := congrArg Prod.snd hc
  have hdvd : ∀ xp : OddPrimePair K, (xp.1.2 : ℤ) ∣ f xp := by
    intro xp
    have hcop_nat : Nat.Coprime xp.1.2 4 := by
      refine xp.2.2.2.1.coprime_iff_not_dvd.mpr fun hd ↦ xp.2.2.2.2 ?_
      have hd4 : xp.1.2 ∣ 2 ^ 2 := by simpa only [show 2 ^ 2 = 4 from rfl] using hd
      have hd2 : xp.1.2 ∣ 2 := xp.2.2.2.1.dvd_of_dvd_pow hd4
      exact ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left xp.2.2.2.1.ne_one
    have hcop : IsCoprime (xp.1.2 : ℤ) 4 := hcop_nat.isCoprime
    have hxp := DFunLike.congr_fun hsnd xp
    rw [scaleRel_apply, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hxp
    exact hcop.dvd_of_dvd_mul_left ⟨c xp, by rw [← hxp, mul_comm]⟩
  let q : OddPrimePair K →₀ ℤ :=
    { support := f.support
      toFun := fun xp ↦ f xp / (xp.1.2 : ℤ)
      mem_support_toFun := fun xp ↦ by
        simp only [Finsupp.mem_support_iff, ne_eq]
        constructor
        · intro hf0 hq0
          apply hf0
          rw [← Int.mul_ediv_cancel' (hdvd xp), hq0, mul_zero]
        · intro hq0 hf0
          apply hq0
          rw [hf0, Int.zero_ediv] }
  have hscale_q : scaleRel K q = f := by
    ext xp
    rw [scaleRel_apply]
    exact Int.mul_ediv_cancel' (hdvd xp)
  have hc_eq : c = 4 • q := by
    ext xp
    have hp0 : (xp.1.2 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr xp.2.2.2.1.ne_zero
    have hxp := DFunLike.congr_fun hsnd xp
    rw [scaleRel_apply, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      ← hscale_q, scaleRel_apply] at hxp
    have hmul : (xp.1.2 : ℤ) * c xp = (xp.1.2 : ℤ) * (4 * q xp) := by linarith
    simpa [nsmul_eq_mul] using mul_left_cancel₀ hp0 hmul
  have h4gq : 4 • (g - sumRel K q) = 0 := by
    have hsum_c : sumRel K c = 4 • sumRel K q := by rw [hc_eq, map_nsmul]
    rw [smul_sub, ← hfst, hsum_c, sub_self]
  have h2gq : 2 • (g - sumRel K q) = 0 := hK (g - sumRel K q) h4gq
  have hcoset : (QuotientAddGroup.mk (g, f) : OddDivisibleStep K) =
      QuotientAddGroup.mk (g - sumRel K q, (0 : OddPrimePair K →₀ ℤ)) := by
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    refine ⟨q, ?_⟩
    ext <;> simp [hscale_q]
  rw [hcoset, ← QuotientAddGroup.mk_nsmul, Prod.smul_mk, h2gq, smul_zero]
  rfl

end SimultaneousStep

section IteratedClosure

/-- Single successor step on bundled `(A, AddCommGroup A)` pairs for iterating
`OddDivisibleStep`. -/
@[expose] noncomputable def oddStepNext.{u} (P : Σ (A : Type u), AddCommGroup A) :
    Σ (A : Type u), AddCommGroup A :=
  let _ := P.2
  ⟨OddDivisibleStep P.1, QuotientAddGroup.Quotient.addCommGroup (relSubgroup P.1)⟩

/-- Bundled stage type and `AddCommGroup` structure along the `ℕ`-indexed odd-prime extension
chain starting from `G`. -/
@[expose] noncomputable def oddStepPair.{u} (G : Type u) [AddCommGroup G] :
    ℕ → Σ (A : Type u), AddCommGroup A
  | 0 => ⟨G, inferInstance⟩
  | n + 1 => oddStepNext (oddStepPair G n)

/-- The `n`-th stage in the iterated odd-prime root extension chain starting from `G`. -/
noncomputable abbrev OddStepChain.{u} (G : Type u) [AddCommGroup G] (n : ℕ) : Type u :=
  (oddStepPair G n).1

/-- Additive commutative group instance on `OddStepChain G n`. -/
noncomputable instance instAddCommGroupOddStepChain.{u} (G : Type u) [AddCommGroup G]
    (n : ℕ) : AddCommGroup (OddStepChain G n) :=
  (oddStepPair G n).2

/-- Transition homomorphism from stage `n` to stage `n + 1` in `OddStepChain G`. -/
@[expose] noncomputable def oddChainSuccMap.{u} (G : Type u) [AddCommGroup G] (n : ℕ) :
    OddStepChain G n →+ OddStepChain G (n + 1) :=
  let _ := instAddCommGroupOddStepChain G n
  oddDivisibleStepEmbed (OddStepChain G n)

private lemma oddChainSuccMap_injective.{u} (G : Type u) [AddCommGroup G] (n : ℕ) :
    Function.Injective (oddChainSuccMap G n) :=
  let _ := instAddCommGroupOddStepChain G n
  oddDivisibleStepEmbed_injective (OddStepChain G n)

/-- Transition homomorphisms along `OddStepChain G` for `m ≤ n`. -/
@[expose] noncomputable def oddChainTrans.{u} (G : Type u) [AddCommGroup G] :
    ∀ m n : ℕ, m ≤ n → OddStepChain G m →+ OddStepChain G n
  | m, 0, h => (Nat.le_zero.mp h) ▸ AddMonoidHom.id (OddStepChain G m)
  | m, n + 1, h =>
    if hm : m = n + 1 then
      hm ▸ AddMonoidHom.id (OddStepChain G m)
    else
      (oddChainSuccMap G n).comp (oddChainTrans G m n (Nat.le_of_lt_succ (lt_of_le_of_ne h hm)))

private lemma oddChainTrans_refl (G : Type*) [AddCommGroup G] (m : ℕ) (h : m ≤ m) :
    oddChainTrans G m m h = AddMonoidHom.id (OddStepChain G m) := by
  cases m with
  | zero => rfl
  | succ k => simp [oddChainTrans]

private lemma oddChainTrans_succ (G : Type*) [AddCommGroup G] (n : ℕ) :
    oddChainTrans G n (n + 1) (Nat.le_succ n) = oddChainSuccMap G n := by
  have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
  simp only [oddChainTrans]
  rw [dite_eq_right hne, oddChainTrans_refl, AddMonoidHom.comp_id]

private lemma oddChainTrans_trans (G : Type*) [AddCommGroup G] {m n k : ℕ}
    (hmn : m ≤ n) (hnk : n ≤ k) :
    (oddChainTrans G n k hnk).comp (oddChainTrans G m n hmn) =
      oddChainTrans G m k (hmn.trans hnk) := by
  induction k generalizing m n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp (hmn.trans hnk)
    obtain rfl : n = 0 := Nat.le_zero.mp hnk
    rfl
  | succ k ih =>
    by_cases hnk_eq : n = k + 1
    · subst hnk_eq
      rw [oddChainTrans_refl, AddMonoidHom.id_comp]
    · have hnk_le : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hnk hnk_eq)
      have hmk_ne : m ≠ k + 1 := Nat.ne_of_lt (lt_of_le_of_lt hmn (lt_of_le_of_ne hnk hnk_eq))
      simp only [oddChainTrans]
      rw [dite_eq_right hnk_eq, dite_eq_right hmk_ne, AddMonoidHom.comp_assoc, ih hmn hnk_le]

private lemma oddChainTrans_injective (G : Type*) [AddCommGroup G] (m n : ℕ) (h : m ≤ n) :
    Function.Injective (oddChainTrans G m n h) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    exact Function.injective_id
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm
      rw [oddChainTrans_refl]
      exact Function.injective_id
    · simp only [oddChainTrans]
      rw [dite_eq_right hm]
      exact (oddChainSuccMap_injective G n).comp (ih (Nat.le_of_lt_succ (lt_of_le_of_ne h hm)))

private lemma noOrderFour_oddStepChain (G : Type*) [AddCommGroup G] (hG : NoOrderFour G)
    (n : ℕ) : NoOrderFour (OddStepChain G n) := by
  induction n with
  | zero => exact hG
  | succ n ih =>
    let _ := instAddCommGroupOddStepChain G n
    exact NoOrderFour.oddDivisibleStep ih

private instance instDirectedSystemOddChain (G : Type*) [AddCommGroup G] :
    DirectedSystem (OddStepChain G) (fun m n h ↦ oddChainTrans G m n h) where
  map_self m _ := by rw [oddChainTrans_refl]; rfl
  map_map _ _ _ hmn hnk x := by
    change (oddChainTrans G _ _ hnk).comp (oddChainTrans G _ _ hmn) x =
      oddChainTrans G _ _ (hmn.trans hnk) x
    rw [oddChainTrans_trans]

/-- The `ℕ`-indexed directed limit of iterating `OddDivisibleStep` starting from `G`. -/
abbrev OddDivisibleClosure (G : Type*) [AddCommGroup G] : Type _ :=
  AddCommGroup.DirectLimit (OddStepChain G) (oddChainTrans G)

/-- Canonical inclusion of the `n`-th stage `OddStepChain G n` into `OddDivisibleClosure G`. -/
noncomputable def oddClosureOfStage (G : Type*) [AddCommGroup G] (n : ℕ) :
    OddStepChain G n →+ OddDivisibleClosure G :=
  AddCommGroup.DirectLimit.of (OddStepChain G) (oddChainTrans G) n

/-- Every stage inclusion `oddClosureOfStage G n` is injective. -/
theorem oddClosureOfStage_injective (G : Type*) [AddCommGroup G] (n : ℕ) :
    Function.Injective (oddClosureOfStage G n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨j, hij, hj⟩ := AddCommGroup.DirectLimit.of.zero_exact n x hx
  exact (oddChainTrans_injective G n j hij) (hj.trans (map_zero _).symm)

/-- Canonical embedding of `G` into `OddDivisibleClosure G`. -/
noncomputable def toOddDivisibleClosure (G : Type*) [AddCommGroup G] :
    G →+ OddDivisibleClosure G :=
  oddClosureOfStage G 0

/-- `toOddDivisibleClosure G` is injective. -/
theorem toOddDivisibleClosure_injective (G : Type*) [AddCommGroup G] :
    Function.Injective (toOddDivisibleClosure G) :=
  oddClosureOfStage_injective G 0

/-- If `G` has no elements of order `4`, then `OddDivisibleClosure G` has no elements of order
`4`. -/
theorem noOrderFour_oddDivisibleClosure {G : Type*} [AddCommGroup G] (hG : NoOrderFour G) :
    NoOrderFour (OddDivisibleClosure G) := by
  rw [noOrderFour_iff_four_nsmul_eq_zero]
  intro z hz
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih n y =>
    have hy4 : 4 • y = 0 := by
      apply oddClosureOfStage_injective G n
      rw [map_nsmul, map_zero]
      exact hz
    have hy2 : 2 • y = 0 :=
      (noOrderFour_iff_four_nsmul_eq_zero.mp (noOrderFour_oddStepChain G hG n)) y hy4
    change 2 • oddClosureOfStage G n y = 0
    rw [← map_nsmul, hy2, map_zero]

private lemma oddChainSucc_exists_prime_root {G : Type*} [AddCommGroup G] (n : ℕ)
    {y : OddStepChain G n} (hy : y ∈ oddTorsion (OddStepChain G n))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ w : OddStepChain G (n + 1), p • w = oddChainSuccMap G n y :=
  let _ := instAddCommGroupOddStepChain G n
  oddDivisibleStep_exists_prime_root hy hp hp2

private lemma oddTorsion_oddDivisibleClosure_prime_root {G : Type*} [AddCommGroup G]
    (x : oddTorsion (OddDivisibleClosure G)) {p : ℕ} (hp : p.Prime) :
    ∃ y : oddTorsion (OddDivisibleClosure G), p • y = x := by
  by_cases hp2 : p = 2
  · subst hp2
    have hx_odd : Odd (addOrderOf x.1) := x.2.2
    obtain ⟨k, hk⟩ := hx_odd
    refine ⟨(k + 1) • x, ?_⟩
    rw [← mul_nsmul]
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_nsmul]
    have hmul : (k + 1) * 2 = (2 * k + 1) + 1 := by omega
    rw [hmul, add_nsmul, one_nsmul, ← hk, addOrderOf_nsmul_eq_zero, zero_add]
  · obtain ⟨xval, hx_mem⟩ := x
    induction xval using AddCommGroup.DirectLimit.induction_on with
    | ih n y =>
      change oddClosureOfStage G n y ∈ oddTorsion (OddDivisibleClosure G) at hx_mem
      have hy_mem : y ∈ oddTorsion (OddStepChain G n) := by
        rw [mem_oddTorsion_iff]
        have hord : addOrderOf y = addOrderOf (oddClosureOfStage G n y) :=
          (addOrderOf_injective (oddClosureOfStage G n) (oddClosureOfStage_injective G n) y).symm
        exact ⟨(oddClosureOfStage_injective G n).isOfFinAddOrder_iff.mp
          (mem_oddTorsion_iff.mp hx_mem).1, hord ▸ (mem_oddTorsion_iff.mp hx_mem).2⟩
      obtain ⟨w, hw⟩ := oddChainSucc_exists_prime_root n hy_mem hp hp2
      have hw_stage : p • oddClosureOfStage G (n + 1) w = oddClosureOfStage G n y := by
        rw [← map_nsmul, hw]
        have hof := AddCommGroup.DirectLimit.of_f (G := OddStepChain G) (f := oddChainTrans G)
          (i := n) (j := n + 1) (Nat.le_succ n) y
        rw [oddChainTrans_succ] at hof
        exact hof
      have hw_odd : oddClosureOfStage G (n + 1) w ∈ oddTorsion (OddDivisibleClosure G) := by
        rw [mem_oddTorsion_iff]
        let m : ℕ := addOrderOf (oddClosureOfStage G n y)
        have hmpos : 0 < m := (mem_oddTorsion_iff.mp hx_mem).1.addOrderOf_pos
        have hm : m • oddClosureOfStage G n y = 0 := addOrderOf_nsmul_eq_zero _
        have hpk : (m * p) • oddClosureOfStage G (n + 1) w = 0 := by
          rw [mul_comm, mul_nsmul, hw_stage, hm]
        have hm_odd : Odd m := (mem_oddTorsion_iff.mp hx_mem).2
        have hp_odd : Odd p := hp.odd_of_ne_two hp2
        have hfin : IsOfFinAddOrder (oddClosureOfStage G (n + 1) w) :=
          isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * p, Nat.mul_pos hmpos hp.pos, hpk⟩
        have hdvd_ord : addOrderOf (oddClosureOfStage G (n + 1) w) ∣ m * p :=
          addOrderOf_dvd_of_nsmul_eq_zero hpk
        exact ⟨hfin, (hm_odd.mul hp_odd).of_dvd_nat hdvd_ord⟩
      refine ⟨⟨oddClosureOfStage G (n + 1) w, hw_odd⟩, Subtype.ext ?_⟩
      exact hw_stage

open PaperLib in
/-- Every element of `oddTorsion (OddDivisibleClosure G)` is divisible by every positive natural
number inside `oddTorsion (OddDivisibleClosure G)`. -/
instance instIsDivisibleOddTorsionClosure (G : Type*) [AddCommGroup G] :
    AddCommGroup.IsDivisible (oddTorsion (OddDivisibleClosure G)) where
  exists_nsmul_eq x n hn := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hn1 : n = 1
      · exact ⟨x, by rw [hn1, one_smul]⟩
      · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
        have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hn
        have hmlt : m < p * m := lt_mul_of_one_lt_left hmpos hp.one_lt
        obtain ⟨z, hz⟩ := oddTorsion_oddDivisibleClosure_prime_root x hp
        obtain ⟨y, hy⟩ := ih m hmlt z hmpos
        exact ⟨y, by rw [mul_comm, mul_nsmul, hy, hz]⟩

end IteratedClosure

end Papers.arxiv_2407_03938

end
