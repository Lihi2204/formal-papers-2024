module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03836.Basic
public import Papers.arxiv_2410_03836.StepanovBound

import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Pair Character Sum Bound via UFD Valuation Descent (Section 3)

This module proves the single-character-pair bound used in the proof of Theorem 3.2
(lines 205–216 of `main.tex`): for multiplicative characters
$\chi_1, \chi_2$ of $\mathbb{F}_q$, not both trivial, and nonzero polynomials
$P_1, P_2 \in \mathbb{F}_q[y]$ such that $P_1(y)/P_2(y) \ne c y^t G(y)^s$ for any divisor
$s \mid q - 1$ with $s > 1$, $c \in \mathbb{F}_q^\times$, $t \in \mathbb{N}$, and
$G \in \mathbb{F}_q(y)$,
$$
  \left\|\sum_{\substack{\beta \in \mathbb{F}_q \\ P_2(\beta) \ne 0}}
    \chi_1(\beta)\,\chi_2\!\left(\frac{P_1(\beta)}{P_2(\beta)}\right)\right\|
  \le (\deg P_1 + \deg P_2)\sqrt{q}.
$$

## Main declarations

- `Papers.«arxiv-2410.03836».exists_primitive_in_field`
- `Papers.«arxiv-2410.03836».card_primitive_eq_totient`
- `Papers.«arxiv-2410.03836».card_mulCharsOfOrder_eq_totient`
- `Papers.«arxiv-2410.03836».norm_sum_extMulChar_pair_le`
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section PairCharacterBound

/-- Every finite field admits a primitive element. -/
lemma exists_primitive_in_field {F : Type*} [Field F] [Fintype F] : ∃ α : F, IsPrimitive α := by
  classical
  set q1 := Fintype.card F - 1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = q1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  refine ⟨(g : F), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  change IsPrimitiveRoot g q1
  rw [← hg_ord]
  exact IsPrimitiveRoot.orderOf g

/-- The number of primitive elements in $\mathbb{F}_q$ is $\varphi(q - 1)$. -/
lemma card_primitive_eq_totient {F : Type*} [Field F] [Fintype F]
    {hdec : DecidablePred (IsPrimitive (F := F))} :
    (@Finset.filter F (IsPrimitive (F := F)) hdec Finset.univ).card =
      Nat.totient (Fintype.card F - 1) := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have : NeZero q1 := ⟨hq1_pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = q1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hcard_zmod : (Finset.univ : Finset (ZMod q1)ˣ).card = Nat.totient q1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient]
  rw [← hcard_zmod]
  symm
  refine Finset.card_bij (s := (Finset.univ : Finset (ZMod q1)ˣ))
    (fun u _ ↦ ((g ^ (u.val.val : ℕ) : Fˣ) : F)) ?_ ?_ ?_
  · intro (u : (ZMod q1)ˣ) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrimitive_iff]
    have hu_prim : IsPrimitiveRoot (g ^ (u.val.val : ℕ)) q1 := by
      have hg_prim : IsPrimitiveRoot g q1 := hg_ord ▸ IsPrimitiveRoot.orderOf g
      refine hg_prim.pow_of_coprime (u.val.val) ?_
      exact (ZMod.isUnit_iff_coprime u.val.val q1).mp
        (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    exact IsPrimitiveRoot.coe_units_iff.mpr hu_prim
  · intro u₁ _ u₂ _ heq
    have heq' : g ^ (u₁.val.val : ℕ) = g ^ (u₂.val.val : ℕ) := Units.val_inj.mp heq
    have hmod : u₁.val.val ≡ u₂.val.val [MOD q1] := by
      have h0 : u₁.val.val ≡ u₂.val.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp heq'
      rwa [hg_ord] at h0
    have hval1 : u₁.val.val < q1 := ZMod.val_lt u₁.val
    have hval2 : u₂.val.val < q1 := ZMod.val_lt u₂.val
    have hnat : u₁.val.val = u₂.val.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hval1, Nat.mod_eq_of_lt hval2] at hmod
      exact hmod
    exact Units.ext (ZMod.val_injective q1 hnat)
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrimitive_iff] at hα
    have hα_ne : α ≠ 0 :=
      IsPrimitiveRoot.ne_zero hα (by have := Fintype.one_lt_card (α := F); omega)
    let uα : Fˣ := Units.mk0 α hα_ne
    have huα_prim : IsPrimitiveRoot uα q1 := IsPrimitiveRoot.coe_units_iff.mp hα
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg uα)
    set a := (k % (q1 : ℤ)).toNat
    have ha_lt : a < q1 := by
      have := Int.emod_lt_of_pos k (Int.ofNat_lt.mpr hq1_pos)
      omega
    have ha_eq : g ^ a = uα := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)), ← hg_ord,
        zpow_mod_orderOf, hk]
    have hcop : Nat.Coprime a q1 := by
      have hg_prim : IsPrimitiveRoot g q1 := hg_ord ▸ IsPrimitiveRoot.orderOf g
      have hpow_prim : IsPrimitiveRoot (g ^ a) q1 := ha_eq ▸ huα_prim
      have hord_pow : orderOf (g ^ a) = q1 := hpow_prim.eq_orderOf.symm
      rw [orderOf_pow, hg_ord] at hord_pow
      exact Nat.coprime_iff_gcd_eq_one.mpr
        ((Nat.gcd_comm a q1).trans ((Nat.div_eq_self.mp hord_pow).resolve_left hq1_pos.ne'))
    have hunit_a : IsUnit ((a : ZMod q1)) := (ZMod.isUnit_iff_coprime a q1).mpr hcop
    refine ⟨hunit_a.unit, Finset.mem_univ _, ?_⟩
    have hval_a : (hunit_a.unit.val).val = a := by
      rw [IsUnit.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
    rw [hval_a, ha_eq]
    rfl

private lemma exists_mulChar_generator {F : Type*} [Field F] [Fintype F] :
    ∃ ψ₀ : MulChar F ℂ, orderOf ψ₀ = Fintype.card F - 1 ∧
      ∀ χ : MulChar F ℂ, ∃ n : ℕ, n < Fintype.card F - 1 ∧ χ = ψ₀ ^ n := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have : NeZero q1 := ⟨hq1_pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = q1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q1 : ℂ))
  have hζ : IsPrimitiveRoot ζ q1 := Complex.isPrimitiveRoot_exp q1 hq1_pos.ne'
  let uζ : ℂˣ := (hζ.isUnit hq1_pos.ne').unit
  have huζ_ord : orderOf uζ = q1 :=
    (IsPrimitiveRoot.coe_units_iff.mp (by rw [IsUnit.unit_spec]; exact hζ)).eq_orderOf.symm
  let hψ₀_hom : Fˣ →* ℂˣ :=
    { toFun := fun x ↦ uζ ^ ((Subgroup.mem_zpowers_iff.mp (hg x)).choose % (q1 : ℤ)).toNat
      map_one' := by
        have hk := (Subgroup.mem_zpowers_iff.mp (hg 1)).choose_spec
        set a := ((Subgroup.mem_zpowers_iff.mp (hg 1)).choose % (q1 : ℤ)).toNat
        have ha : g ^ a = 1 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hg_ord,
            zpow_mod_orderOf, hk]
        have hdvd : q1 ∣ a := by
          have hord_dvd := orderOf_dvd_of_pow_eq_one ha
          rwa [hg_ord] at hord_dvd
        rw [← huζ_ord] at hdvd
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      map_mul' := fun x y ↦ by
        set a := ((Subgroup.mem_zpowers_iff.mp (hg (x * y))).choose % (q1 : ℤ)).toNat
        set b := ((Subgroup.mem_zpowers_iff.mp (hg x)).choose % (q1 : ℤ)).toNat
        set c := ((Subgroup.mem_zpowers_iff.mp (hg y)).choose % (q1 : ℤ)).toNat
        have ha : g ^ a = x * y := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hg_ord,
            zpow_mod_orderOf, (Subgroup.mem_zpowers_iff.mp (hg (x * y))).choose_spec]
        have hb : g ^ b = x := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hg_ord,
            zpow_mod_orderOf, (Subgroup.mem_zpowers_iff.mp (hg x)).choose_spec]
        have hc : g ^ c = y := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hg_ord,
            zpow_mod_orderOf, (Subgroup.mem_zpowers_iff.mp (hg y)).choose_spec]
        have hga : g ^ a = g ^ (b + c) := by rw [pow_add, ha, hb, hc]
        have hmod : a ≡ b + c [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hga
        rw [← pow_add, ← pow_mod_orderOf uζ a, ← pow_mod_orderOf uζ (b + c), huζ_ord, ← hg_ord]
        exact congrArg (uζ ^ ·) hmod }
  let ψ₀ : MulChar F ℂ := MulChar.ofUnitHom hψ₀_hom
  have hψ₀_apply : ∀ x : Fˣ,
      ψ₀ x = ζ ^ ((Subgroup.mem_zpowers_iff.mp (hg x)).choose % (q1 : ℤ)).toNat := fun x ↦ by
    simp only [ψ₀, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    dsimp only [hψ₀_hom, uζ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hψ₀_inj : ∀ x : Fˣ, ψ₀ x = 1 ↔ x = 1 := fun x ↦ by
    rw [hψ₀_apply]
    set a := ((Subgroup.mem_zpowers_iff.mp (hg x)).choose % (q1 : ℤ)).toNat
    have ha : g ^ a = x := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hg_ord,
        zpow_mod_orderOf, (Subgroup.mem_zpowers_iff.mp (hg x)).choose_spec]
    rw [hζ.pow_eq_one_iff_dvd, ← hg_ord, ← ha, orderOf_dvd_iff_pow_eq_one]
  have hψ₀_ord : orderOf ψ₀ = q1 := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine orderOf_dvd_of_pow_eq_one (MulChar.ext fun x ↦ ?_)
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hψ₀_apply, ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow]
    · refine Nat.dvd_of_mod_eq_zero ?_
      by_contra hmod0
      have hpow1 : (ψ₀ ^ orderOf ψ₀) g = 1 := by rw [pow_orderOf_eq_one, MulChar.one_apply_coe]
      rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hψ₀_inj,
        ← orderOf_dvd_iff_pow_eq_one, hg_ord] at hpow1
      exact hmod0 (Nat.mod_eq_zero_of_dvd hpow1)
  refine ⟨ψ₀, hψ₀_ord, fun χ ↦ ?_⟩
  have hχg_pow : (χ (g : F)) ^ q1 = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hg_ord, pow_orderOf_eq_one, Units.val_one, map_one]
  obtain ⟨n, hn_lt, hn_eq⟩ := hζ.eq_pow_of_pow_eq_one hχg_pow
  have hψ₀g : ψ₀ (g : F) = ζ := by
    rw [hψ₀_apply]
    set a := ((Subgroup.mem_zpowers_iff.mp (hg g)).choose % (q1 : ℤ)).toNat
    have ha : g ^ a = g := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hg_ord,
        zpow_mod_orderOf, (Subgroup.mem_zpowers_iff.mp (hg g)).choose_spec]
    have hmod1 : a ≡ 1 [MOD q1] := by
      rw [← hg_ord]
      exact pow_eq_pow_iff_modEq.mp (ha.trans (pow_one g).symm)
    conv_rhs => rw [← pow_one ζ]
    rw [← pow_mod_orderOf ζ a, ← pow_mod_orderOf ζ 1, ← hζ.eq_orderOf]
    exact congrArg (ζ ^ ·) hmod1
  refine ⟨n, hn_lt, MulChar.ext fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  set a := (k % (q1 : ℤ)).toNat
  have ha : g ^ a = x := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)), ← hg_ord,
      zpow_mod_orderOf, hk]
  rw [← ha, Units.val_pow_eq_pow_val, map_pow χ (g : F) a, map_pow (ψ₀ ^ n) (g : F) a,
    MulChar.pow_apply_coe, hψ₀g, hn_eq]

/-- For $d \mid q - 1$, there are $\varphi(d)$ multiplicative characters of $\mathbb{F}_q$
of exact order $d$. -/
lemma card_mulCharsOfOrder_eq_totient {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : d ∣ Fintype.card F - 1) :
    (mulCharsOfOrder (F := F) d).card = Nat.totient d := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hq1_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ψ₀, hψ₀_ord, hψ₀_gen⟩ := exists_mulChar_generator (F := F)
  set m := q1 / d
  have hdm : d * m = q1 := Nat.mul_div_cancel' hd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq1_pos hd) hd_pos
  have hcard_zmod : (Finset.univ : Finset (ZMod d)ˣ).card = Nat.totient d := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient]
  rw [← hcard_zmod]
  symm
  refine Finset.card_bij (s := (Finset.univ : Finset (ZMod d)ˣ))
    (fun u _ ↦ ψ₀ ^ ((u.val.val : ℕ) * m)) ?_ ?_ ?_
  · intro (u : (ZMod d)ˣ) _
    simp only [mem_mulCharsOfOrder]
    rw [orderOf_pow, hψ₀_ord]
    change q1 / Nat.gcd q1 ((u.val.val : ℕ) * m) = d
    have hcop := (ZMod.isUnit_iff_coprime u.val.val d).mp
      (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have hcop' : Nat.Coprime d u.val.val := hcop.symm
    rw [← hdm, mul_comm d m, mul_comm (u.val.val : ℕ) m, Nat.gcd_mul_left, hcop'.gcd_eq_one,
      mul_one, Nat.mul_div_cancel_left d hm_pos]
  · intro u₁ _ u₂ _ heq
    have hmod0 : (u₁.val.val : ℕ) * m ≡ (u₂.val.val : ℕ) * m [MOD orderOf ψ₀] :=
      pow_eq_pow_iff_modEq.mp heq
    rw [hψ₀_ord] at hmod0
    change (u₁.val.val : ℕ) * m ≡ (u₂.val.val : ℕ) * m [MOD q1] at hmod0
    rw [← hdm, mul_comm d m, mul_comm (u₁.val.val : ℕ) m, mul_comm (u₂.val.val : ℕ) m] at hmod0
    have hmod_d : u₁.val.val ≡ u₂.val.val [MOD d] :=
      Nat.ModEq.mul_left_cancel' hm_pos.ne' hmod0
    have hnat : u₁.val.val = u₂.val.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt u₁.val),
        Nat.mod_eq_of_lt (ZMod.val_lt u₂.val)] at hmod_d
      exact hmod_d
    exact Units.ext (ZMod.val_injective d hnat)
  · intro χ hχ
    simp only [mem_mulCharsOfOrder] at hχ
    obtain ⟨n, hn_lt, rfl⟩ := hψ₀_gen χ
    have h1 : (ψ₀ ^ n) ^ d = 1 := by rw [← hχ, pow_orderOf_eq_one]
    rw [← pow_mul] at h1
    have hq1_dvd0 : orderOf ψ₀ ∣ n * d := orderOf_dvd_of_pow_eq_one h1
    rw [hψ₀_ord] at hq1_dvd0
    change q1 ∣ n * d at hq1_dvd0
    rw [← hdm, mul_comm d m] at hq1_dvd0
    have hm_dvd_n : m ∣ n := (Nat.mul_dvd_mul_iff_right hd_pos).mp hq1_dvd0
    obtain ⟨j, rfl⟩ := hm_dvd_n
    have hj_lt : j < d := by
      change m * j < q1 at hn_lt
      rw [← hdm, mul_comm d m] at hn_lt
      exact Nat.lt_of_mul_lt_mul_left hn_lt
    have hj_cop : Nat.Coprime j d := by
      rw [orderOf_pow, hψ₀_ord] at hχ
      change q1 / Nat.gcd q1 (m * j) = d at hχ
      rw [← hdm, mul_comm d m, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hm_pos] at hχ
      exact Nat.coprime_iff_gcd_eq_one.mpr
        ((Nat.gcd_comm j d).trans ((Nat.div_eq_self.mp hχ).resolve_left hd_pos.ne'))
    have hunit_j : IsUnit ((j : ZMod d)) := (ZMod.isUnit_iff_coprime j d).mpr hj_cop
    refine ⟨hunit_j.unit, Finset.mem_univ _, ?_⟩
    have hval_j : (hunit_j.unit.val).val = j := by
      rw [IsUnit.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt]
    rw [hval_j, mul_comm j m]

private lemma ratFunc_num_ne_zero {F : Type*} [Field F] {R : RatFunc F} (h : R ≠ 0) :
    R.num ≠ 0 := by
  intro h0
  apply h
  rw [← RatFunc.num_div_denom R, h0, map_zero, zero_div]

private lemma ratFunc_root_monomial_pow {F : Type*} [Field F]
    {R H : RatFunc F} (hR0 : R ≠ 0) {d₀ s' : ℕ} (hd₀ : 0 < d₀) (hs' : 1 < s')
    (c : Fˣ) (t : ℤ)
    (heq : R ^ d₀ = RatFunc.C (c : F) * RatFunc.X ^ t * H ^ (d₀ * s')) :
    ∃ (c₀ : Fˣ) (t₀ : ℕ) (H₀ : RatFunc F),
      R = RatFunc.C (c₀ : F) * RatFunc.X ^ t₀ * H₀ ^ s' := by
  classical
  have hH0 : H ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.mul_ne_zero hd₀.ne' (by omega)), mul_zero] at heq
    exact pow_ne_zero d₀ hR0 heq
  set tp : ℕ := t.toNat
  set tm : ℕ := (-t).toNat
  have ht_eq : (RatFunc.X : RatFunc F) ^ t =
      (RatFunc.X : RatFunc F) ^ tp / (RatFunc.X : RatFunc F) ^ tm := by
    by_cases ht_nonneg : 0 ≤ t
    · have htp : (tp : ℤ) = t := Int.toNat_of_nonneg ht_nonneg
      have htm : tm = 0 := Int.toNat_of_nonpos (by omega)
      rw [htm, pow_zero, div_one, ← zpow_natCast, htp]
    · have htp : tp = 0 := Int.toNat_of_nonpos (by omega)
      have htm : (tm : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      rw [htp, pow_zero, one_div, ← zpow_natCast, htm, zpow_neg, inv_inv]
  rw [ht_eq] at heq
  have hR_nd := (RatFunc.num_div_denom R).symm
  have hH_nd := (RatFunc.num_div_denom H).symm
  rw [hR_nd, hH_nd, div_pow, div_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow] at heq
  have hX_alg : (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) Polynomial.X := rfl
  rw [hX_alg, ← map_pow, ← map_pow, ← RatFunc.algebraMap_C] at heq
  have hden1 : algebraMap F[X] (RatFunc F) (R.denom ^ d₀) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ R.denom_ne_zero)
  have hden2 : algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  have hden3 : algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s')) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ H.denom_ne_zero)
  have hcross_rf : algebraMap F[X] (RatFunc F)
      (R.num ^ d₀ * Polynomial.X ^ tm * H.denom ^ (d₀ * s')) =
      algebraMap F[X] (RatFunc F)
        (Polynomial.C (c : F) * R.denom ^ d₀ * Polynomial.X ^ tp * H.num ^ (d₀ * s')) := by
    rw [div_eq_iff hden1] at heq
    have h1 : algebraMap F[X] (RatFunc F) (R.num ^ d₀) *
        (algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm) *
          algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) =
        (algebraMap F[X] (RatFunc F) (Polynomial.C (c : F)) *
          (algebraMap F[X] (RatFunc F) (Polynomial.X ^ tp) /
            algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm)) *
          (algebraMap F[X] (RatFunc F) (H.num ^ (d₀ * s')) /
            algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) *
          algebraMap F[X] (RatFunc F) (R.denom ^ d₀)) *
        (algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm) *
          algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) := by
      rw [← heq]
    simp only [map_mul]
    have hx_c : (algebraMap F[X] (RatFunc F) (Polynomial.X ^ tp) /
        algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm)) *
        algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm) =
        algebraMap F[X] (RatFunc F) (Polynomial.X ^ tp) := div_mul_cancel₀ _ hden2
    have hh_c : (algebraMap F[X] (RatFunc F) (H.num ^ (d₀ * s')) /
        algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) *
        algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s')) =
        algebraMap F[X] (RatFunc F) (H.num ^ (d₀ * s')) := div_mul_cancel₀ _ hden3
    calc algebraMap F[X] (RatFunc F) (R.num ^ d₀) *
          algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm) *
          algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))
        = algebraMap F[X] (RatFunc F) (R.num ^ d₀) *
            (algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm) *
              algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) := by ring
      _ = (algebraMap F[X] (RatFunc F) (Polynomial.C (c : F)) *
            (algebraMap F[X] (RatFunc F) (Polynomial.X ^ tp) /
              algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm)) *
            (algebraMap F[X] (RatFunc F) (H.num ^ (d₀ * s')) /
              algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) *
            algebraMap F[X] (RatFunc F) (R.denom ^ d₀)) *
          (algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm) *
            algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) := h1
      _ = algebraMap F[X] (RatFunc F) (Polynomial.C (c : F)) *
            algebraMap F[X] (RatFunc F) (R.denom ^ d₀) *
            ((algebraMap F[X] (RatFunc F) (Polynomial.X ^ tp) /
              algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm)) *
              algebraMap F[X] (RatFunc F) (Polynomial.X ^ tm)) *
            ((algebraMap F[X] (RatFunc F) (H.num ^ (d₀ * s')) /
              algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) *
              algebraMap F[X] (RatFunc F) (H.denom ^ (d₀ * s'))) := by ring
      _ = _ := by rw [hx_c, hh_c]
  have hcross : R.num ^ d₀ * Polynomial.X ^ tm * H.denom ^ (d₀ * s') =
      Polynomial.C (c : F) * R.denom ^ d₀ * Polynomial.X ^ tp * H.num ^ (d₀ * s') :=
    RatFunc.algebraMap_injective F hcross_rf
  have hRn0 : R.num ≠ 0 := ratFunc_num_ne_zero hR0
  have hHn0 : H.num ≠ 0 := ratFunc_num_ne_zero hH0
  have hnf := congrArg UniqueFactorizationMonoid.normalizedFactors hcross
  rw [UniqueFactorizationMonoid.normalizedFactors_mul
        (mul_ne_zero (pow_ne_zero _ hRn0) (pow_ne_zero _ Polynomial.X_ne_zero))
        (pow_ne_zero _ H.denom_ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_mul
        (pow_ne_zero _ hRn0) (pow_ne_zero _ Polynomial.X_ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_mul
        (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr c.ne_zero)
          (pow_ne_zero _ R.denom_ne_zero)) (pow_ne_zero _ Polynomial.X_ne_zero))
        (pow_ne_zero _ hHn0),
      UniqueFactorizationMonoid.normalizedFactors_mul
        (mul_ne_zero (Polynomial.C_ne_zero.mpr c.ne_zero) (pow_ne_zero _ R.denom_ne_zero))
        (pow_ne_zero _ Polynomial.X_ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_mul
        (Polynomial.C_ne_zero.mpr c.ne_zero) (pow_ne_zero _ R.denom_ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_of_isUnit
        (Polynomial.isUnit_C.mpr c.isUnit),
      zero_add,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible Polynomial.irreducible_X] at hnf
  set pX : F[X] := normalize Polynomial.X
  set a₁ := (UniqueFactorizationMonoid.normalizedFactors R.num).count pX
  set a₂ := (UniqueFactorizationMonoid.normalizedFactors R.denom).count pX
  set b₁ := (UniqueFactorizationMonoid.normalizedFactors H.num).count pX
  set b₂ := (UniqueFactorizationMonoid.normalizedFactors H.denom).count pX
  have hcnt_pX := congrArg (Multiset.count pX) hnf
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton,
    ↓reduceIte] at hcnt_pX
  set eX : ℤ := (a₁ : ℤ) - (a₂ : ℤ) - (s' : ℤ) * ((b₁ : ℤ) - (b₂ : ℤ))
  set t₀ : ℕ := (eX % (s' : ℤ)).toNat
  set qX : ℤ := eX / (s' : ℤ)
  have ht₀_lt : t₀ < s' := by
    have := Int.emod_lt_of_pos eX (by omega : (0 : ℤ) < s')
    omega
  have heX_decomp : eX = qX * (s' : ℤ) + (t₀ : ℤ) := by
    have hdiv := Int.ediv_mul_add_emod eX (s' : ℤ)
    have hmod_nonneg : 0 ≤ eX % (s' : ℤ) := Int.emod_nonneg eX (by omega)
    dsimp only [qX, t₀]
    omega
  set qp : ℕ := qX.toNat
  set qm : ℕ := (-qX).toNat
  have hqX_eq : (RatFunc.X : RatFunc F) ^ qX =
      (RatFunc.X : RatFunc F) ^ qp / (RatFunc.X : RatFunc F) ^ qm := by
    by_cases hq_nonneg : 0 ≤ qX
    · have hqp : (qp : ℤ) = qX := Int.toNat_of_nonneg hq_nonneg
      have hqm : qm = 0 := Int.toNat_of_nonpos (by omega)
      rw [hqm, pow_zero, div_one, ← zpow_natCast, hqp]
    · have hqp : qp = 0 := Int.toNat_of_nonpos (by omega)
      have hqm : (qm : ℤ) = -qX := Int.toNat_of_nonneg (by omega)
      rw [hqp, pow_zero, one_div, ← zpow_natCast, hqm, zpow_neg, inv_inv]
  let H₀ : RatFunc F := (RatFunc.X : RatFunc F) ^ qX * H
  have hnf_lhs_rhs :
      UniqueFactorizationMonoid.normalizedFactors
        (R.num * (Polynomial.X ^ qm * H.denom) ^ s') =
      UniqueFactorizationMonoid.normalizedFactors
        (R.denom * Polynomial.X ^ t₀ * (Polynomial.X ^ qp * H.num) ^ s') := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hRn0
          (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) H.denom_ne_zero)),
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_mul
          (pow_ne_zero _ Polynomial.X_ne_zero) H.denom_ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible Polynomial.irreducible_X,
        UniqueFactorizationMonoid.normalizedFactors_mul
          (mul_ne_zero R.denom_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero))
          (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hHn0)),
        UniqueFactorizationMonoid.normalizedFactors_mul
          R.denom_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_mul
          (pow_ne_zero _ Polynomial.X_ne_zero) hHn0,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible Polynomial.irreducible_X]
    ext q
    simp only [Multiset.count_add, Multiset.count_nsmul]
    by_cases hqpX : q = pX
    · subst hqpX
      have hself : Multiset.count pX ({pX} : Multiset F[X]) = 1 := by simp
      rw [hself]
      have hq_diff : (qp : ℤ) - (qm : ℤ) = qX := by
        by_cases hq_nonneg : 0 ≤ qX
        · have hqp : (qp : ℤ) = qX := Int.toNat_of_nonneg hq_nonneg
          have hqm : qm = 0 := Int.toNat_of_nonpos (by omega)
          omega
        · have hqp : qp = 0 := Int.toNat_of_nonpos (by omega)
          have hqm : (qm : ℤ) = -qX := Int.toNat_of_nonneg (by omega)
          omega
      have hgoal_int : (a₁ : ℤ) + (s' : ℤ) * ((qm : ℤ) * 1 + (b₂ : ℤ)) =
          (a₂ : ℤ) + (t₀ : ℤ) * 1 + (s' : ℤ) * ((qp : ℤ) * 1 + (b₁ : ℤ)) := by
        dsimp only [eX] at heX_decomp
        linear_combination heX_decomp - (s' : ℤ) * hq_diff
      exact_mod_cast hgoal_int
    · have hcnt_q := congrArg (Multiset.count q) hnf
      have hcnt_pX : Multiset.count q ({pX} : Multiset F[X]) = 0 := by
        rw [Multiset.count_singleton, ite_eq_right]
        exact fun h ↦ absurd h hqpX
      have hcnt_nX :
          Multiset.count q ({normalize (Polynomial.X : F[X])} : Multiset F[X]) = 0 := by
        rw [Multiset.count_singleton, ite_eq_right]
        exact fun h ↦ absurd h hqpX
      simp only [Multiset.count_add, Multiset.count_nsmul, hcnt_pX, hcnt_nX,
        mul_zero, add_zero, zero_add] at hcnt_q ⊢
      have hmul : d₀ * ((UniqueFactorizationMonoid.normalizedFactors R.num).count q +
          s' * (UniqueFactorizationMonoid.normalizedFactors H.denom).count q) =
          d₀ * ((UniqueFactorizationMonoid.normalizedFactors R.denom).count q +
          s' * (UniqueFactorizationMonoid.normalizedFactors H.num).count q) := by
        calc d₀ * ((UniqueFactorizationMonoid.normalizedFactors R.num).count q +
              s' * (UniqueFactorizationMonoid.normalizedFactors H.denom).count q)
            = d₀ * (UniqueFactorizationMonoid.normalizedFactors R.num).count q +
                d₀ * s' * (UniqueFactorizationMonoid.normalizedFactors H.denom).count q := by
              ring
          _ = d₀ * (UniqueFactorizationMonoid.normalizedFactors R.denom).count q +
                d₀ * s' * (UniqueFactorizationMonoid.normalizedFactors H.num).count q := hcnt_q
          _ = d₀ * ((UniqueFactorizationMonoid.normalizedFactors R.denom).count q +
              s' * (UniqueFactorizationMonoid.normalizedFactors H.num).count q) := by ring
      exact Nat.eq_of_mul_eq_mul_left hd₀ hmul
  obtain ⟨u_poly, hu_eq⟩ :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      (mul_ne_zero hRn0
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) H.denom_ne_zero)))
      (mul_ne_zero (mul_ne_zero R.denom_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hHn0)))).mpr
      hnf_lhs_rhs
  obtain ⟨c₀_val, _, hc₀_val⟩ := Polynomial.isUnit_iff.mp (Units.isUnit (u_poly⁻¹ : F[X]ˣ))
  have hc₀_ne : c₀_val ≠ 0 := fun h ↦ (u_poly⁻¹ : F[X]ˣ).ne_zero (by rw [← hc₀_val, h, map_zero])
  let c₀ : Fˣ := Units.mk0 c₀_val hc₀_ne
  refine ⟨c₀, t₀, H₀, ?_⟩
  have hpoly_eq : R.num * (Polynomial.X ^ qm * H.denom) ^ s' =
      Polynomial.C (c₀ : F) * R.denom * Polynomial.X ^ t₀ * (Polynomial.X ^ qp * H.num) ^ s' := by
    have hu_eq' : R.num * (Polynomial.X ^ qm * H.denom) ^ s' =
        (R.denom * Polynomial.X ^ t₀ * (Polynomial.X ^ qp * H.num) ^ s') *
          ((u_poly⁻¹ : F[X]ˣ) : F[X]) := by
      calc R.num * (Polynomial.X ^ qm * H.denom) ^ s'
          = (R.num * (Polynomial.X ^ qm * H.denom) ^ s' * (u_poly : F[X])) *
              ((u_poly⁻¹ : F[X]ˣ) : F[X]) := by
            rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = (R.denom * Polynomial.X ^ t₀ * (Polynomial.X ^ qp * H.num) ^ s') *
              ((u_poly⁻¹ : F[X]ˣ) : F[X]) := by
            rw [hu_eq]
    rw [hu_eq', ← hc₀_val]
    change (R.denom * Polynomial.X ^ t₀ * (Polynomial.X ^ qp * H.num) ^ s') *
        Polynomial.C c₀_val =
      Polynomial.C c₀_val * R.denom * Polynomial.X ^ t₀ * (Polynomial.X ^ qp * H.num) ^ s'
    ring
  have hrf_eq := congrArg (algebraMap F[X] (RatFunc F)) hpoly_eq
  simp only [map_mul, map_pow, RatFunc.algebraMap_C] at hrf_eq
  have hH₀_eq : H₀ = (algebraMap F[X] (RatFunc F) Polynomial.X ^ qp *
      algebraMap F[X] (RatFunc F) H.num) /
      (algebraMap F[X] (RatFunc F) Polynomial.X ^ qm *
        algebraMap F[X] (RatFunc F) H.denom) := by
    dsimp only [H₀]
    conv_lhs => rw [hqX_eq, hH_nd]
    change (algebraMap F[X] (RatFunc F) Polynomial.X ^ qp /
        algebraMap F[X] (RatFunc F) Polynomial.X ^ qm) *
        (algebraMap F[X] (RatFunc F) H.num / algebraMap F[X] (RatFunc F) H.denom) = _
    rw [div_mul_div_comm]
  conv_lhs => rw [hR_nd]
  rw [hH₀_eq, div_pow]
  have hd_R : algebraMap F[X] (RatFunc F) R.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero R.denom_ne_zero
  have hd_H₀ : algebraMap F[X] (RatFunc F) Polynomial.X ^ qm *
      algebraMap F[X] (RatFunc F) H.denom ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero))
      (RatFunc.algebraMap_ne_zero H.denom_ne_zero)
  rw [div_eq_iff hd_R]
  apply mul_right_cancel₀ (pow_ne_zero s' hd_H₀)
  have hcancel := div_mul_cancel₀
    ((algebraMap F[X] (RatFunc F) Polynomial.X ^ qp *
      algebraMap F[X] (RatFunc F) H.num) ^ s')
    (pow_ne_zero s' hd_H₀)
  change algebraMap F[X] (RatFunc F) R.num *
        (algebraMap F[X] (RatFunc F) Polynomial.X ^ qm *
          algebraMap F[X] (RatFunc F) H.denom) ^ s' =
      RatFunc.C (c₀ : F) * algebraMap F[X] (RatFunc F) Polynomial.X ^ t₀ *
        (((algebraMap F[X] (RatFunc F) Polynomial.X ^ qp *
          algebraMap F[X] (RatFunc F) H.num) ^ s') /
          ((algebraMap F[X] (RatFunc F) Polynomial.X ^ qm *
            algebraMap F[X] (RatFunc F) H.denom) ^ s')) *
        algebraMap F[X] (RatFunc F) R.denom *
        (algebraMap F[X] (RatFunc F) Polynomial.X ^ qm *
          algebraMap F[X] (RatFunc F) H.denom) ^ s'
  rw [hrf_eq]
  calc RatFunc.C (c₀ : F) * algebraMap F[X] (RatFunc F) R.denom *
        algebraMap F[X] (RatFunc F) Polynomial.X ^ t₀ *
        (algebraMap F[X] (RatFunc F) Polynomial.X ^ qp *
          algebraMap F[X] (RatFunc F) H.num) ^ s'
      = RatFunc.C (c₀ : F) * algebraMap F[X] (RatFunc F) Polynomial.X ^ t₀ *
          (((algebraMap F[X] (RatFunc F) Polynomial.X ^ qp *
            algebraMap F[X] (RatFunc F) H.num) ^ s') /
            ((algebraMap F[X] (RatFunc F) Polynomial.X ^ qm *
              algebraMap F[X] (RatFunc F) H.denom) ^ s') *
            (algebraMap F[X] (RatFunc F) Polynomial.X ^ qm *
              algebraMap F[X] (RatFunc F) H.denom) ^ s') *
          algebraMap F[X] (RatFunc F) R.denom := by
        rw [hcancel]; ring
    _ = _ := by ring

private lemma not_ratFunc_X_eq_C_mul_pow {F : Type*} [Field F] {s : ℕ} (hs : 1 < s)
    (c : Fˣ) (G : RatFunc F) :
    (RatFunc.X : RatFunc F) ≠ RatFunc.C (c : F) * G ^ s := by
  classical
  intro h
  have hG_nd := (RatFunc.num_div_denom G).symm
  rw [hG_nd, div_pow, ← map_pow, ← map_pow, ← RatFunc.algebraMap_C] at h
  have hX_alg : (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) Polynomial.X := rfl
  rw [hX_alg, mul_div_assoc', ← map_mul,
    eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero s G.denom_ne_zero)), ← map_mul] at h
  have hpoly : Polynomial.X * G.denom ^ s = Polynomial.C (c : F) * G.num ^ s :=
    RatFunc.algebraMap_injective F h
  have hGn0 : G.num ≠ 0 := by
    intro h0'
    apply Polynomial.X_ne_zero (R := F)
    have : Polynomial.X * G.denom ^ s = 0 := by rw [hpoly, h0', zero_pow (by omega), mul_zero]
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero s G.denom_ne_zero)
  have hnf := congrArg UniqueFactorizationMonoid.normalizedFactors hpoly
  rw [UniqueFactorizationMonoid.normalizedFactors_mul
        Polynomial.X_ne_zero (pow_ne_zero s G.denom_ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_mul
        (Polynomial.C_ne_zero.mpr c.ne_zero) (pow_ne_zero s hGn0),
      UniqueFactorizationMonoid.normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr c.isUnit),
      zero_add,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible Polynomial.irreducible_X] at hnf
  have hcnt := congrArg (Multiset.count (normalize (Polynomial.X : F[X]))) hnf
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, ↓reduceIte] at hcnt
  have hmul_le : s * (UniqueFactorizationMonoid.normalizedFactors G.denom).count
      (normalize (Polynomial.X : F[X])) <
      s * (UniqueFactorizationMonoid.normalizedFactors G.num).count
      (normalize (Polynomial.X : F[X])) := by omega
  have hlt := Nat.lt_of_mul_lt_mul_left hmul_le
  have hle : s * ((UniqueFactorizationMonoid.normalizedFactors G.denom).count
      (normalize (Polynomial.X : F[X])) + 1) ≤
      s * (UniqueFactorizationMonoid.normalizedFactors G.num).count
      (normalize (Polynomial.X : F[X])) := Nat.mul_le_mul_left s hlt
  rw [mul_add, mul_one] at hle
  omega

private lemma mulChar_pow_apply {F : Type*} [Field F] (ψ : MulChar F ℂ) {n : ℕ} (hn : 0 < n)
    (x : F) :
    (ψ ^ n) x = (ψ x) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ, pow_succ, MulChar.mul_apply, ih]

private lemma extMulChar_pow_generator_eval {F : Type*} [Field F] (ψ₀ : MulChar F ℂ)
    {n : ℕ} (hn_lt : n < orderOf ψ₀) (x : F) :
    extMulChar (ψ₀ ^ n) x = if n = 0 then 1 else ψ₀ (x ^ n) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [extMulChar_one]
  · simp only [hn0, ↓reduceIte]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_pow hn0, MulChar.map_zero, extMulChar_zero_of_ne_one]
      intro h1
      have hdvd : orderOf ψ₀ ∣ n := orderOf_dvd_iff_pow_eq_one.mpr h1
      exact Nat.not_dvd_of_pos_of_lt hn_pos hn_lt hdvd
    · rw [extMulChar_apply_of_ne_zero _ hx0, mulChar_pow_apply ψ₀ hn_pos, map_pow]

private lemma norm_extMulChar_le_one {F : Type*} [Field F] [Finite F]
    (χ : MulChar F ℂ) (x : F) :
    ‖extMulChar χ x‖ ≤ 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hχ : χ = 1
    · subst hχ; simp [extMulChar_one]
    · simp [extMulChar_zero_of_ne_one hχ]
  · rw [extMulChar_apply_of_ne_zero χ hx0]
    have hpow : (χ x) ^ (Fintype.card F - 1) = 1 := by
      rw [← map_pow]
      have hcard : x ^ (Fintype.card F - 1) = 1 := by
        have hu := pow_card_eq_one (x := Units.mk0 x hx0)
        rw [Fintype.card_units] at hu
        exact congrArg Units.val hu
      rw [hcard, map_one]
    have hq1_ne : Fintype.card F - 1 ≠ 0 :=
      (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
    exact le_of_eq (Complex.norm_eq_one_of_pow_eq_one hpow hq1_ne)

/-- Single-character-pair Weil/Stepanov bound: for multiplicative characters $\chi_1, \chi_2$ of
$\mathbb{F}_q$ not both trivial and nonzero polynomials $P_1, P_2 \in \mathbb{F}_q[y]$ whose
quotient $P_1(y)/P_2(y)$ is not of the form $c \, y^t \, G(y)^s$ for any divisor $s \mid q - 1$
with $s > 1$,
$$
  \left\|\sum_{\substack{\beta \in \mathbb{F}_q \\ P_2(\beta) \ne 0}}
    \chi_1(\beta)\,\chi_2\!\left(\frac{P_1(\beta)}{P_2(\beta)}\right)\right\|
  \le (\deg P_1 + \deg P_2)\sqrt{q}.
$$ -/
theorem norm_sum_extMulChar_pair_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P₁ P₂ : F[X]) (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hnonmon : ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
      ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
        algebraMap F[X] (RatFunc F) P₁ / algebraMap F[X] (RatFunc F) P₂ ≠
          RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s)
    (χ₁ χ₂ : MulChar F ℂ) (hne1 : ¬ (χ₁ = 1 ∧ χ₂ = 1)) :
    ‖∑ β : F with Polynomial.eval β P₂ ≠ 0,
        extMulChar χ₁ β * extMulChar χ₂ (Polynomial.eval β P₁ / Polynomial.eval β P₂)‖ ≤
      ((P₁.natDegree + P₂.natDegree : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  obtain ⟨ψ₀, hψ₀_ord, hψ₀_gen⟩ := exists_mulChar_generator (F := F)
  obtain ⟨n₁, hn₁_lt, rfl⟩ := hψ₀_gen χ₁
  obtain ⟨n₂, hn₂_lt, rfl⟩ := hψ₀_gen χ₂
  have hnot_both_zero : ¬ (n₁ = 0 ∧ n₂ = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hne1 ⟨pow_zero _, pow_zero _⟩
  by_cases hn₂0 : n₂ = 0
  · have hn₁0 : n₁ ≠ 0 := fun h ↦ hnot_both_zero ⟨h, hn₂0⟩
    have hχ₁_ne1 : ψ₀ ^ n₁ ≠ 1 := by
      intro h1
      have hq1_dvd : q1 ∣ n₁ := by
        have hord := orderOf_dvd_of_pow_eq_one h1
        rwa [hψ₀_ord] at hord
      exact hn₁0 (Nat.eq_zero_of_dvd_of_lt hq1_dvd hn₁_lt)
    have hsum_all : (∑ β : F, extMulChar (ψ₀ ^ n₁) β) = 0 := by
      have h0 : extMulChar (ψ₀ ^ n₁) (0 : F) = 0 := extMulChar_zero_of_ne_one hχ₁_ne1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), h0, zero_add]
      have hsum0 : (∑ β : F, (ψ₀ ^ n₁) β) = 0 := MulChar.sum_eq_zero_of_ne_one hχ₁_ne1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), MulChar.map_zero,
        zero_add] at hsum0
      rw [← hsum0]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      exact extMulChar_apply_of_ne_zero (ψ₀ ^ n₁) (Finset.ne_of_mem_erase hβ)
    set U := Finset.univ.filter fun β : F ↦ Polynomial.eval β P₂ ≠ 0
    set Z := Finset.univ.filter fun β : F ↦ Polynomial.eval β P₂ = 0
    have hsplit : (∑ β : F, extMulChar (ψ₀ ^ n₁) β) =
        (∑ β ∈ U, extMulChar (ψ₀ ^ n₁) β) + ∑ β ∈ Z, extMulChar (ψ₀ ^ n₁) β := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β : F ↦ Polynomial.eval β P₂ ≠ 0)]
      simp [U, Z]
    have hsum_U : (∑ β ∈ U, extMulChar (ψ₀ ^ n₁) β *
        extMulChar (ψ₀ ^ n₂) (Polynomial.eval β P₁ / Polynomial.eval β P₂)) =
        - ∑ β ∈ Z, extMulChar (ψ₀ ^ n₁) β := by
      have h1 : (∑ β ∈ U, extMulChar (ψ₀ ^ n₁) β *
          extMulChar (ψ₀ ^ n₂) (Polynomial.eval β P₁ / Polynomial.eval β P₂)) =
          ∑ β ∈ U, extMulChar (ψ₀ ^ n₁) β :=
        Finset.sum_congr rfl fun β _ ↦ by simp [hn₂0, extMulChar_one]
      rw [h1]
      linear_combination hsum_all - hsplit
    rw [hsum_U, norm_neg]
    have hZ_card : Z.card ≤ P₂.natDegree := by
      have hsub : Z.val ⊆ P₂.roots := by
        intro β hβ
        rw [Finset.mem_val, Finset.mem_filter] at hβ
        exact (Polynomial.mem_roots hP₂).mpr hβ.2
      exact (Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub)).trans
        (Polynomial.card_roots' P₂)
    calc ‖∑ β ∈ Z, extMulChar (ψ₀ ^ n₁) β‖
        ≤ ∑ β ∈ Z, ‖extMulChar (ψ₀ ^ n₁) β‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Z, (1 : ℝ) := Finset.sum_le_sum fun β _ ↦ norm_extMulChar_le_one _ _
      _ = (Z.card : ℝ) := by simp
      _ ≤ (P₂.natDegree : ℝ) := Nat.cast_le.mpr hZ_card
      _ ≤ ((P₁.natDegree + P₂.natDegree : ℕ) : ℝ) * 1 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) P₁.natDegree]
      _ ≤ ((P₁.natDegree + P₂.natDegree : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  · set g := Nat.gcd q1 (Nat.gcd n₁ n₂)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hq1_pos
    have hg_dvd_q1 : g ∣ q1 := Nat.gcd_dvd_left _ _
    have hg_dvd_n₁ : g ∣ n₁ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have hg_dvd_n₂ : g ∣ n₂ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    set s := q1 / g
    have hs_dvd : s ∣ q1 := Nat.div_dvd_of_dvd hg_dvd_q1
    have hs_gt1 : 1 < s := by
      by_contra hs_le1
      have hs_eq1 : s = 1 := by
        have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hq1_pos hg_dvd_q1) hg_pos
        omega
      have hg_eq_q1 : g = q1 := by
        have hmul : g * s = q1 := Nat.mul_div_cancel' hg_dvd_q1
        rw [hs_eq1, mul_one] at hmul
        exact hmul
      have hq1_dvd_n₂ : q1 ∣ n₂ := hg_eq_q1 ▸ hg_dvd_n₂
      exact hn₂0 (Nat.eq_zero_of_dvd_of_lt hq1_dvd_n₂ hn₂_lt)
    set m₁ := n₁ / g
    set m₂ := n₂ / g
    have hm₁_eq : g * m₁ = n₁ := Nat.mul_div_cancel' hg_dvd_n₁
    have hm₂_eq : g * m₂ = n₂ := Nat.mul_div_cancel' hg_dvd_n₂
    have hm₂_ne0 : m₂ ≠ 0 := fun h ↦ hn₂0 (by rw [← hm₂_eq, h, mul_zero])
    set χ' : MulChar F ℂ := ψ₀ ^ g
    have hχ'_ord : orderOf χ' = s := by
      rw [orderOf_pow, hψ₀_ord, Nat.gcd_eq_right hg_dvd_q1]
    set Q₁ : F[X] := Polynomial.X ^ m₁ * P₁ ^ m₂
    set Q₂ : F[X] := P₂ ^ m₂
    have hQ₂_ne : Q₂ ≠ 0 := pow_ne_zero m₂ hP₂
    have hterm_eq : ∀ β : F, Polynomial.eval β P₂ ≠ 0 →
        extMulChar (ψ₀ ^ n₁) β *
          extMulChar (ψ₀ ^ n₂) (Polynomial.eval β P₁ / Polynomial.eval β P₂) =
          χ' (Polynomial.eval β Q₁ / Polynomial.eval β Q₂) := by
      intro β _
      rw [extMulChar_pow_generator_eval ψ₀ (hψ₀_ord.symm ▸ hn₁_lt),
        extMulChar_pow_generator_eval ψ₀ (hψ₀_ord.symm ▸ hn₂_lt)]
      have hevalQ : Polynomial.eval β Q₁ / Polynomial.eval β Q₂ =
          β ^ m₁ * (Polynomial.eval β P₁ / Polynomial.eval β P₂) ^ m₂ := by
        simp only [Q₁, Q₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
        ring
      have hχ'_apply : χ' (β ^ m₁ * (Polynomial.eval β P₁ / Polynomial.eval β P₂) ^ m₂) =
          ψ₀ ((β ^ m₁ * (Polynomial.eval β P₁ / Polynomial.eval β P₂) ^ m₂) ^ g) := by
        dsimp only [χ']
        rw [mulChar_pow_apply ψ₀ hg_pos, map_pow]
      rw [hevalQ, hχ'_apply, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm m₁ g, hm₁_eq, mul_comm m₂ g, hm₂_eq]
      by_cases hn₁0 : n₁ = 0
      · simp [hn₁0, hn₂0]
      · simp [hn₁0, hn₂0, map_mul]
    have hfilt : (Finset.univ.filter fun β : F ↦ Polynomial.eval β P₂ ≠ 0) =
        Finset.univ.filter fun β : F ↦ Polynomial.eval β Q₂ ≠ 0 := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q₂, Polynomial.eval_pow, ne_eq]
      exact ⟨fun h hpow ↦ h ((pow_eq_zero_iff hm₂_ne0).mp hpow),
        fun hpow h ↦ hpow (by rw [h, zero_pow hm₂_ne0])⟩
    have hsum_eq : (∑ β : F with Polynomial.eval β P₂ ≠ 0,
        extMulChar (ψ₀ ^ n₁) β *
          extMulChar (ψ₀ ^ n₂) (Polynomial.eval β P₁ / Polynomial.eval β P₂)) =
        ∑ β : F with Polynomial.eval β Q₂ ≠ 0,
          χ' (Polynomial.eval β Q₁ / Polynomial.eval β Q₂) := by
      rw [← hfilt]
      exact Finset.sum_congr rfl fun β hβ ↦ hterm_eq β (Finset.mem_filter.mp hβ).2
    rw [hsum_eq]
    let S_fac :=
      (UniqueFactorizationMonoid.normalizedFactors (P₁ * P₂)).toFinset.image normalize
    let S : Finset F[X] := insert Polynomial.X S_fac
    have hS_mon : ∀ P ∈ S, P.Monic := by
      intro P hP
      simp only [S, S_fac, Finset.mem_insert, Finset.mem_image, Multiset.mem_toFinset] at hP
      rcases hP with rfl | ⟨q, hq, rfl⟩
      · exact Polynomial.monic_X
      · exact Polynomial.monic_normalize
          (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq)
    have hS_irr : ∀ P ∈ S, Irreducible P := by
      intro P hP
      simp only [S, S_fac, Finset.mem_insert, Finset.mem_image, Multiset.mem_toFinset] at hP
      rcases hP with rfl | ⟨q, hq, rfl⟩
      · exact Polynomial.irreducible_X
      · exact (normalize_associated q).symm.irreducible
          (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).irreducible
    have hS_fac : ∀ P : F[X], P.Monic → Irreducible P → P ∣ Q₁ * Q₂ → P ∈ S := by
      intro P hPm hPi hPdvd
      dsimp only [Q₁, Q₂] at hPdvd
      have hP_cases : P ∣ Polynomial.X ∨ P ∣ P₁ * P₂ := by
        rcases hPi.prime.dvd_mul.mp hPdvd with hL | hR
        · rcases hPi.prime.dvd_mul.mp hL with hX | hP1
          · exact Or.inl (hPi.prime.dvd_of_dvd_pow hX)
          · exact Or.inr ((hPi.prime.dvd_of_dvd_pow hP1).mul_right _)
        · exact Or.inr ((hPi.prime.dvd_of_dvd_pow hR).mul_left _)
      simp only [S, S_fac, Finset.mem_insert, Finset.mem_image, Multiset.mem_toFinset]
      rcases hP_cases with hPX | hPP12
      · left
        rcases Polynomial.irreducible_X.dvd_iff.mp hPX with hu | hassoc
        · exact absurd hu hPi.not_isUnit
        · exact Polynomial.eq_of_monic_of_associated hPm Polynomial.monic_X hassoc.symm
      · right
        obtain ⟨q, hq_mem, hq_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
            (mul_ne_zero hP₁ hP₂) hPi hPP12
        refine ⟨q, hq_mem, ?_⟩
        exact Polynomial.eq_of_monic_of_associated
          (Polynomial.monic_normalize
            (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq_mem))
          hPm ((normalize_associated q).trans hq_assoc.symm)
    have hR_not_pow : ∀ (c : Fˣ) (G : RatFunc F),
        algebraMap F[X] (RatFunc F) Q₁ / algebraMap F[X] (RatFunc F) Q₂ ≠
          RatFunc.C (c : F) * G ^ s := by
      intro c G hpow
      set R : RatFunc F := algebraMap F[X] (RatFunc F) P₁ / algebraMap F[X] (RatFunc F) P₂
      have hR_ne0 : R ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hP₁)
        (RatFunc.algebraMap_ne_zero hP₂)
      have hQ_eq : algebraMap F[X] (RatFunc F) Q₁ / algebraMap F[X] (RatFunc F) Q₂ =
          (RatFunc.X : RatFunc F) ^ m₁ * R ^ m₂ := by
        dsimp only [Q₁, Q₂, R]
        simp only [map_mul, map_pow, div_pow]
        have hX_alg : algebraMap F[X] (RatFunc F) Polynomial.X = (RatFunc.X : RatFunc F) := rfl
        rw [hX_alg]
        ring
      rw [hQ_eq] at hpow
      set d₀ : ℕ := Nat.gcd s m₂
      have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left _ (by omega)
      have hd₀_dvd_s : d₀ ∣ s := Nat.gcd_dvd_left _ _
      have hd₀_dvd_m₂ : d₀ ∣ m₂ := Nat.gcd_dvd_right _ _
      set s' : ℕ := s / d₀
      have hs'_mul : d₀ * s' = s := Nat.mul_div_cancel' hd₀_dvd_s
      have hs'_dvd_q1 : s' ∣ q1 := (Nat.div_dvd_of_dvd hd₀_dvd_s).trans hs_dvd
      have hs'_gt1 : 1 < s' := by
        by_contra hs'_le1
        have hs'_eq1 : s' = 1 := by
          have := Nat.div_pos (Nat.le_of_dvd (by omega) hd₀_dvd_s) hd₀_pos
          omega
        have hd₀_eq_s : d₀ = s := by
          have := hs'_mul
          rw [hs'_eq1, mul_one] at this
          exact this
        have hs_dvd_m₂ : s ∣ m₂ := hd₀_eq_s ▸ hd₀_dvd_m₂
        obtain ⟨k₂, hk₂⟩ := hs_dvd_m₂
        have hs_cop_m₁ : Nat.Coprime s m₁ := by
          have hg_cop : Nat.Coprime s (Nat.gcd m₁ m₂) := by
            have hmul_g : g * Nat.gcd s (Nat.gcd m₁ m₂) = g * 1 := by
              rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hg_dvd_q1,
                hm₁_eq, hm₂_eq, mul_one]
            exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg_pos hmul_g)
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
          have hps : p ∣ s := hpdvd.trans (Nat.gcd_dvd_left _ _)
          have hpm1 : p ∣ m₁ := hpdvd.trans (Nat.gcd_dvd_right _ _)
          have hpm2 : p ∣ m₂ := hps.trans (hd₀_eq_s ▸ hd₀_dvd_m₂)
          exact hp.not_dvd_one (hg_cop.gcd_eq_one ▸ Nat.dvd_gcd hps (Nat.dvd_gcd hpm1 hpm2))
        have hbez1 := Nat.gcd_eq_gcd_ab s m₁
        rw [hs_cop_m₁.gcd_eq_one, Nat.cast_one] at hbez1
        set u₁ := Nat.gcdA s m₁
        set v₁ := Nat.gcdB s m₁
        have hX_pow_s : (RatFunc.X : RatFunc F) ^ m₁ =
            RatFunc.C (c : F) * (G * R⁻¹ ^ k₂) ^ s := by
          have hR_pow_ne : R ^ m₂ ≠ 0 := pow_ne_zero _ hR_ne0
          apply mul_right_cancel₀ hR_pow_ne
          calc (RatFunc.X : RatFunc F) ^ m₁ * R ^ m₂
              = RatFunc.C (c : F) * G ^ s := hpow
            _ = RatFunc.C (c : F) * (G ^ s * (R⁻¹ ^ (s * k₂) * R ^ (s * k₂))) := by
                rw [← mul_pow, inv_mul_cancel₀ hR_ne0, one_pow, mul_one]
            _ = RatFunc.C (c : F) * (G * R⁻¹ ^ k₂) ^ s * R ^ m₂ := by
                rw [mul_pow, ← pow_mul, mul_comm k₂ s, ← hk₂]; ring
        have hzpow := congrArg (· ^ v₁) hX_pow_s
        have hX_eq_s : (RatFunc.X : RatFunc F) =
            RatFunc.C ((c ^ v₁ : Fˣ) : F) *
              ((RatFunc.X : RatFunc F) ^ u₁ * (G * R⁻¹ ^ k₂) ^ v₁) ^ s := by
          have hexp : (RatFunc.X : RatFunc F) ^ (1 : ℤ) =
              (RatFunc.X : RatFunc F) ^ ((s : ℤ) * u₁ + (m₁ : ℤ) * v₁) := by
            rw [← hbez1]
          have hc_pow1 : (RatFunc.C (c : F)) ^ v₁ = RatFunc.C ((c ^ v₁ : Fˣ) : F) := by
            change (algebraMap F (RatFunc F) (c : F)) ^ v₁ =
              algebraMap F (RatFunc F) ((c ^ v₁ : Fˣ) : F)
            rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
          calc (RatFunc.X : RatFunc F)
              = (RatFunc.X : RatFunc F) ^ (1 : ℤ) := (zpow_one _).symm
            _ = (RatFunc.X : RatFunc F) ^ ((s : ℤ) * u₁ + (m₁ : ℤ) * v₁) := hexp
            _ = ((RatFunc.X : RatFunc F) ^ u₁) ^ s * ((RatFunc.X : RatFunc F) ^ m₁) ^ v₁ := by
                rw [zpow_add₀ RatFunc.X_ne_zero, mul_comm (s : ℤ) u₁, zpow_mul, zpow_natCast,
                  zpow_mul, zpow_natCast]
            _ = ((RatFunc.X : RatFunc F) ^ u₁) ^ s *
                  ((RatFunc.C (c : F)) ^ v₁ * ((G * R⁻¹ ^ k₂) ^ v₁) ^ s) := by
                rw [hzpow, mul_zpow, ← zpow_natCast (G * R⁻¹ ^ k₂) s, ← zpow_mul,
                  mul_comm (s : ℤ) v₁, zpow_mul, zpow_natCast]
            _ = RatFunc.C ((c ^ v₁ : Fˣ) : F) *
                  ((RatFunc.X : RatFunc F) ^ u₁ * (G * R⁻¹ ^ k₂) ^ v₁) ^ s := by
                rw [mul_pow, hc_pow1]
                ring
        exact not_ratFunc_X_eq_C_mul_pow hs_gt1 (c ^ v₁) _ hX_eq_s
      set m₂' := m₂ / d₀
      have hm₂'_mul : d₀ * m₂' = m₂ := Nat.mul_div_cancel' hd₀_dvd_m₂
      have hcop_s' : Nat.Coprime s' m₂' := by
        have hmul_d₀ : d₀ * Nat.gcd s' m₂' = d₀ * 1 := by
          rw [← Nat.gcd_mul_left, hs'_mul, hm₂'_mul, mul_one]
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hd₀_pos hmul_d₀)
      have hbez2 := Nat.gcd_eq_gcd_ab s' m₂'
      rw [hcop_s'.gcd_eq_one, Nat.cast_one] at hbez2
      set u₂ := Nat.gcdA s' m₂'
      set v₂ := Nat.gcdB s' m₂'
      have hzpow2 := congrArg (· ^ v₂) hpow
      have hRv₂ : (R ^ m₂) ^ v₂ =
          RatFunc.C ((c ^ v₂ : Fˣ) : F) * (RatFunc.X : RatFunc F) ^ (-(m₁ : ℤ) * v₂) *
            (G ^ v₂) ^ (d₀ * s') := by
        rw [mul_zpow, mul_zpow] at hzpow2
        have hX_pow_ne : ((RatFunc.X : RatFunc F) ^ m₁) ^ v₂ ≠ 0 :=
          zpow_ne_zero _ (pow_ne_zero _ RatFunc.X_ne_zero)
        apply mul_left_cancel₀ hX_pow_ne
        have hxne : (RatFunc.X : RatFunc F) ^ ((m₁ : ℤ) * v₂) ≠ 0 :=
          zpow_ne_zero _ RatFunc.X_ne_zero
        calc ((RatFunc.X : RatFunc F) ^ m₁) ^ v₂ * (R ^ m₂) ^ v₂
            = (RatFunc.C (c : F)) ^ v₂ * (G ^ s) ^ v₂ := hzpow2
          _ = RatFunc.C ((c ^ v₂ : Fˣ) : F) * (G ^ v₂) ^ (d₀ * s') := by
              have hc_pow : (RatFunc.C (c : F)) ^ v₂ = RatFunc.C ((c ^ v₂ : Fˣ) : F) := by
                change (algebraMap F (RatFunc F) (c : F)) ^ v₂ =
                  algebraMap F (RatFunc F) ((c ^ v₂ : Fˣ) : F)
                rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
              rw [hc_pow, ← zpow_natCast G s, ← zpow_mul, mul_comm (s : ℤ) v₂, zpow_mul,
                zpow_natCast, hs'_mul]
          _ = ((RatFunc.X : RatFunc F) ^ m₁) ^ v₂ *
                (RatFunc.C ((c ^ v₂ : Fˣ) : F) * (RatFunc.X : RatFunc F) ^ (-(m₁ : ℤ) * v₂) *
                  (G ^ v₂) ^ (d₀ * s')) := by
              rw [← zpow_natCast (RatFunc.X : RatFunc F) m₁, ← zpow_mul, neg_mul, zpow_neg]
              calc RatFunc.C ((c ^ v₂ : Fˣ) : F) * (G ^ v₂) ^ (d₀ * s')
                  = ((RatFunc.X : RatFunc F) ^ ((m₁ : ℤ) * v₂) *
                      ((RatFunc.X : RatFunc F) ^ ((m₁ : ℤ) * v₂))⁻¹) *
                      (RatFunc.C ((c ^ v₂ : Fˣ) : F) * (G ^ v₂) ^ (d₀ * s')) := by
                    rw [mul_inv_cancel₀ hxne, one_mul]
                _ = _ := by ring
      have hR_d₀ : R ^ d₀ = RatFunc.C ((c ^ v₂ : Fˣ) : F) *
          (RatFunc.X : RatFunc F) ^ (-(m₁ : ℤ) * v₂) *
          (R ^ u₂ * G ^ v₂) ^ (d₀ * s') := by
        have hR_exp : R ^ (d₀ : ℤ) =
            R ^ ((d₀ : ℤ) * ((s' : ℤ) * u₂ + (m₂' : ℤ) * v₂)) := by
          rw [← hbez2, mul_one]
        have hmul_exp : (d₀ : ℤ) * ((s' : ℤ) * u₂ + (m₂' : ℤ) * v₂) =
            (m₂ : ℤ) * v₂ + ((d₀ * s' : ℕ) : ℤ) * u₂ := by
          have hd₀m₂ : (d₀ : ℤ) * (m₂' : ℤ) = (m₂ : ℤ) := by exact_mod_cast hm₂'_mul
          push_cast
          calc (d₀ : ℤ) * ((s' : ℤ) * u₂ + (m₂' : ℤ) * v₂)
              = ((d₀ : ℤ) * (m₂' : ℤ)) * v₂ + ((d₀ : ℤ) * (s' : ℤ)) * u₂ := by ring
            _ = (m₂ : ℤ) * v₂ + ((d₀ : ℤ) * (s' : ℤ)) * u₂ := by rw [hd₀m₂]
        calc R ^ d₀
            = R ^ (d₀ : ℤ) := (zpow_natCast R d₀).symm
          _ = R ^ ((d₀ : ℤ) * ((s' : ℤ) * u₂ + (m₂' : ℤ) * v₂)) := hR_exp
          _ = R ^ ((m₂ : ℤ) * v₂ + ((d₀ * s' : ℕ) : ℤ) * u₂) := by rw [hmul_exp]
          _ = (R ^ m₂) ^ v₂ * R ^ (((d₀ * s' : ℕ) : ℤ) * u₂) := by
              rw [zpow_add₀ hR_ne0, zpow_mul, zpow_natCast]
          _ = RatFunc.C ((c ^ v₂ : Fˣ) : F) * (RatFunc.X : RatFunc F) ^ (-(m₁ : ℤ) * v₂) *
                (G ^ v₂) ^ (d₀ * s') * R ^ (((d₀ * s' : ℕ) : ℤ) * u₂) := by
              rw [hRv₂]
          _ = RatFunc.C ((c ^ v₂ : Fˣ) : F) * (RatFunc.X : RatFunc F) ^ (-(m₁ : ℤ) * v₂) *
                (R ^ u₂ * G ^ v₂) ^ (d₀ * s') := by
              rw [mul_pow, ← zpow_natCast (R ^ u₂), ← zpow_mul,
                mul_comm u₂ ((d₀ * s' : ℕ) : ℤ)]
              ring
      obtain ⟨c₀, t₀, H₀, hR_form⟩ :=
        ratFunc_root_monomial_pow hR_ne0 hd₀_pos hs'_gt1 (c ^ v₂) (-(m₁ : ℤ) * v₂) hR_d₀
      exact hnonmon s' hs'_dvd_q1 hs'_gt1 c₀ t₀ H₀ hR_form
    have hdeg_S : ((∑ P ∈ S, (P.natDegree : ℝ)) - 1) ≤
        ((P₁.natDegree + P₂.natDegree : ℕ) : ℝ) := by
      have hsum_le :
          ∑ P ∈ S, P.natDegree ≤ (Polynomial.X : F[X]).natDegree + ∑ P ∈ S_fac, P.natDegree := by
        by_cases hX_mem : Polynomial.X ∈ S_fac
        · rw [show S = S_fac from Finset.insert_eq_of_mem hX_mem]; omega
        · rw [Finset.sum_insert hX_mem]
      have hfac_deg : ∑ P ∈ S_fac, P.natDegree ≤ (P₁ * P₂).natDegree := by
        have hprod_dvd : (∏ P ∈ S_fac, P) ∣ P₁ * P₂ := by
          refine Finset.prod_dvd_of_coprime ?_ ?_
          · intro P hP Q hQ hne
            have hPi := hS_irr P (Finset.mem_insert_of_mem hP)
            have hQi := hS_irr Q (Finset.mem_insert_of_mem hQ)
            refine hPi.prime.coprime_iff_not_dvd.mpr fun hdvd ↦ hne ?_
            exact Polynomial.eq_of_monic_of_associated
              (hS_mon P (Finset.mem_insert_of_mem hP))
              (hS_mon Q (Finset.mem_insert_of_mem hQ))
              (hPi.associated_of_dvd hQi hdvd)
          · intro P hP
            simp only [S_fac, Finset.mem_image, Multiset.mem_toFinset] at hP
            obtain ⟨q, hq, rfl⟩ := hP
            exact (normalize_associated q).dvd_iff_dvd_left.mpr
              (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
        rw [← Polynomial.natDegree_prod S_fac (fun P : F[X] ↦ P) (fun P hP ↦
          (hS_mon P (Finset.mem_insert_of_mem hP)).ne_zero)]
        exact Polynomial.natDegree_le_of_dvd hprod_dvd (mul_ne_zero hP₁ hP₂)
      have hX_deg : (Polynomial.X : F[X]).natDegree = 1 := Polynomial.natDegree_X
      have htot : ∑ P ∈ S, P.natDegree ≤ 1 + (P₁.natDegree + P₂.natDegree) := by
        have hmul_deg : (P₁ * P₂).natDegree ≤ P₁.natDegree + P₂.natDegree :=
          Polynomial.natDegree_mul_le
        omega
      have htot_r :
          (∑ P ∈ S, (P.natDegree : ℝ)) ≤ 1 + ((P₁.natDegree + P₂.natDegree : ℕ) : ℝ) := by
        exact_mod_cast htot
      linarith
    exact (norm_sum_mulChar_div_poly_le Q₁ Q₂ hQ₂_ne χ' hχ'_ord S hS_mon hS_irr hS_fac
      hR_not_pow).trans (mul_le_mul_of_nonneg_right hdeg_S (Real.sqrt_nonneg _))

end PairCharacterBound

end Papers.arxiv_2410_03836
