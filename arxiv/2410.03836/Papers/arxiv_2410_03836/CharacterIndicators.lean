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

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.MulChar.Duality

/-!
# Character-Sum Indicator Identities for $e$-Free and $(R, r)$-Free Elements

This module proves the exact indicator identities on $\mathbb{F}_q^*$ for the multiplicative
character sums $\rho_e(\alpha)$ (`eFreeCharFun`) and $\mathbb{I}_{R, r}(\alpha)$
(`rfFreeCharFun`) introduced in Section 2 of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`), together with their values at $0$ under the paper's zero-extension
convention (`extMulChar`).

## Main declarations

- `Papers.«arxiv-2410.03836».eFreeCharFun_eq_indicator`
- `Papers.«arxiv-2410.03836».rfFreeCharFun_eq_indicator`
- `Papers.«arxiv-2410.03836».eFreeCharFun_zero`
- `Papers.«arxiv-2410.03836».rfFreeCharFun_zero`
- `Papers.«arxiv-2410.03836».eFreeCharFun_nonneg`, `Papers.«arxiv-2410.03836».rfFreeCharFun_nonneg`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 2):
- Equation for $\rho_e(\alpha)$: `eFreeCharFun_eq_indicator`, `eFreeCharFun_zero`,
  `eFreeCharFun_nonneg`.
- Equation for $\mathbb{I}_{R, r}(\alpha)$: `rfFreeCharFun_eq_indicator`, `rfFreeCharFun_zero`,
  `rfFreeCharFun_nonneg`.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section CharacterIndicators

private noncomputable def charOrderSum {F : Type*} [Field F] [Fintype F] (s : ℕ) (u : Fˣ) : ℂ :=
  ∑ χ ∈ mulCharsOfOrder (F := F) s, χ u

private noncomputable def charSubgroup {F : Type*} [Field F] [Fintype F] (s : ℕ) :
    Finset (MulChar F ℂ) := by
  classical
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  exact Finset.univ.filter fun χ : MulChar F ℂ ↦ χ ^ s = 1

private lemma exists_pow_eq_iff_pow_div_eq_one {F : Type*} [Field F] [Fintype F]
    {s : ℕ} (hs : s ∣ Fintype.card F - 1) (u : Fˣ) :
    (∃ v : Fˣ, v ^ s = u) ↔ u ^ ((Fintype.card F - 1) / s) = 1 := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs hq1_pos
  have hsm : s * (q1 / s) = q1 := Nat.mul_div_cancel' hs
  constructor
  · rintro ⟨v, rfl⟩
    rw [← pow_mul, hsm]
    have hcard := pow_card_eq_one (x := v)
    rwa [Fintype.card_units] at hcard
  · intro hu_div
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hg_ord : orderOf g = q1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    set a := (k % (q1 : ℤ)).toNat
    have ha : g ^ a = u := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)), ← hg_ord,
        zpow_mod_orderOf, hk]
    have h1 : g ^ (a * (q1 / s)) = 1 := by rw [pow_mul, ha, hu_div]
    have hq1_dvd : q1 ∣ a * (q1 / s) := by
      have hord_dvd := orderOf_dvd_of_pow_eq_one h1
      rwa [hg_ord] at hord_dvd
    conv_lhs at hq1_dvd => rw [← hsm]
    have hsa : s ∣ a := (Nat.mul_dvd_mul_iff_right
      (Nat.div_pos (Nat.le_of_dvd hq1_pos hs) hs_pos)).mp hq1_dvd
    obtain ⟨c, hc⟩ := hsa
    refine ⟨g ^ c, ?_⟩
    rw [← pow_mul, mul_comm c s, ← hc, ha]

private lemma sum_charSubgroup_eq {F : Type*} [Field F] [Fintype F]
    {s : ℕ} (hs : s ∣ Fintype.card F - 1) (u : Fˣ) :
    ∑ χ ∈ charSubgroup (F := F) s, χ u =
      by classical exact if ∃ v : Fˣ, v ^ s = u then (s : ℂ) else 0 := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs hq1_pos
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
    · rw [← hg_ord]
      refine orderOf_dvd_of_pow_eq_one ?_
      have h1 : (ψ₀ ^ orderOf ψ₀) g = 1 := by
        rw [pow_orderOf_eq_one, MulChar.one_apply_coe]
      rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hψ₀_inj] at h1
      exact h1
  have hψ₀_gen : ∀ χ : MulChar F ℂ, χ ∈ Subgroup.zpowers ψ₀ := fun χ ↦ by
    have hχg_pow : (χ g) ^ q1 = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hg_ord, pow_orderOf_eq_one, Units.val_one,
        map_one]
    have : NeZero q1 := ⟨hq1_pos.ne'⟩
    obtain ⟨j, _, hj_eq⟩ := hζ.eq_pow_of_pow_eq_one hχg_pow
    refine Subgroup.mem_zpowers_iff.mpr ⟨(j : ℤ), MulChar.ext fun x ↦ ?_⟩
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    set b := (r % (q1 : ℤ)).toNat
    have hb : g ^ b = x := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r (by omega)), ← hg_ord,
        zpow_mod_orderOf, hr]
    rw [zpow_natCast, MulChar.pow_apply_coe, ← hb, Units.val_pow_eq_pow_val, map_pow, map_pow,
      hψ₀_apply]
    set a := ((Subgroup.mem_zpowers_iff.mp (hg g)).choose % (q1 : ℤ)).toNat
    have ha : g ^ a = g := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hg_ord,
        zpow_mod_orderOf, (Subgroup.mem_zpowers_iff.mp (hg g)).choose_spec]
    have ha_mod : a ≡ 1 [MOD orderOf g] := by
      have : g ^ a = g ^ 1 := by simpa using ha
      exact pow_eq_pow_iff_modEq.mp this
    have hζa : ζ ^ a = ζ := by
      rw [← pow_mod_orderOf ζ a, ← hζ.eq_orderOf, ← hg_ord, ha_mod, hg_ord, hζ.eq_orderOf,
        pow_mod_orderOf, pow_one]
    rw [hζa, ← hj_eq, ← pow_mul, mul_comm b j, pow_mul]
  set m := q1 / s
  have hsm : s * m = q1 := Nat.mul_div_cancel' hs
  set η : MulChar F ℂ := ψ₀ ^ m
  have hη_ord : orderOf η = s := by
    rw [orderOf_pow, hψ₀_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hs),
      Nat.div_div_self hs hq1_pos.ne']
  have hη_pow : η ^ s = 1 := hη_ord ▸ pow_orderOf_eq_one η
  have hbij : charSubgroup (F := F) s = (Finset.range s).image (fun j ↦ η ^ j) := by
    ext χ
    simp only [charSubgroup, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro hχs
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hψ₀_gen χ)
      set a := (k % (q1 : ℤ)).toNat
      have ha : ψ₀ ^ a = χ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)), ← hψ₀_ord,
          zpow_mod_orderOf, hk]
      have h1 : ψ₀ ^ (a * s) = 1 := by rw [pow_mul, ha, hχs]
      have hq1_dvd : q1 ∣ a * s := hψ₀_ord ▸ orderOf_dvd_of_pow_eq_one h1
      rw [← hsm, mul_comm s m] at hq1_dvd
      have hma : m ∣ a := (Nat.mul_dvd_mul_iff_right hs_pos).mp hq1_dvd
      obtain ⟨j, hj_eq⟩ := hma
      have hj_lt : j < s := by
        have ha_lt : a < q1 := by
          have := Int.emod_lt_of_pos k (Int.ofNat_lt.mpr hq1_pos)
          omega
        rw [hj_eq, ← hsm, mul_comm] at ha_lt
        exact Nat.lt_of_mul_lt_mul_right ha_lt
      exact ⟨j, hj_lt, by rw [← pow_mul, ← hj_eq, ha]⟩
    · rintro ⟨j, _, rfl⟩
      rw [← pow_mul, mul_comm j s, pow_mul, hη_pow, one_pow]
  have hinj : Set.InjOn (fun j : ℕ ↦ η ^ j) (Finset.range s) := fun i hi j hj hij ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only at hij
    by_contra hne
    have hlt_or : i < j ∨ j < i := Nat.lt_or_gt_of_ne hne
    rcases hlt_or with hlt | hlt
    · have h1 : η ^ (j - i) = 1 := by
        rw [← mul_right_inj (η ^ i), ← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hij]
      exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)) (by omega)
    · have h1 : η ^ (i - j) = 1 := by
        rw [← mul_right_inj (η ^ j), ← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hij.symm]
      exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)) (by omega)
  rw [hbij, Finset.sum_image hinj]
  have hgeom : (∑ j ∈ Finset.range s, (η ^ j) u) = ∑ j ∈ Finset.range s, (η u) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ MulChar.pow_apply_coe η j u
  rw [hgeom]
  have hiff_pow : η u = 1 ↔ ∃ v : Fˣ, v ^ s = u := by
    have hηu_eq : η u = ψ₀ (u ^ m) := by
      dsimp [η]
      rw [MulChar.pow_apply_coe, ← map_pow]
    rw [hηu_eq, ← Units.val_pow_eq_pow_val, hψ₀_inj]
    exact (exists_pow_eq_iff_pow_div_eq_one hs u).symm
  split_ifs with hex
  · have h1 : η u = 1 := hiff_pow.mpr hex
    simp [h1]
  · have hne1 : η u ≠ 1 := mt hiff_pow.mp hex
    have hmul0 : (∑ j ∈ Finset.range s, (η u) ^ j) * (η u - 1) = 0 := by
      rw [geom_sum_mul, ← MulChar.pow_apply_coe, hη_pow, MulChar.one_apply_coe, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hne1)

private lemma sum_divisors_charOrderSum {F : Type*} [Field F] [Fintype F]
    {s : ℕ} (hs_pos : 0 < s) (u : Fˣ) :
    ∑ d ∈ s.divisors, charOrderSum d u = ∑ χ ∈ charSubgroup (F := F) s, χ u := by
  classical
  have hpart : charSubgroup (F := F) s = s.divisors.biUnion (mulCharsOfOrder (F := F)) := by
    ext χ
    simp only [charSubgroup, mem_mulCharsOfOrder, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨orderOf χ, ⟨orderOf_dvd_of_pow_eq_one h, hs_pos.ne'⟩, rfl⟩,
      fun ⟨d, ⟨hd, _⟩, hord⟩ ↦ by
        rw [← hord] at hd
        obtain ⟨k, hk⟩ := hd
        rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]⟩
  have hdisj : (s.divisors : Set ℕ).PairwiseDisjoint (mulCharsOfOrder (F := F)) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro χ h1 h2
    simp only [mem_mulCharsOfOrder] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hpart, Finset.sum_biUnion hdisj]
  rfl

private lemma charOrderSum_mul_of_coprime {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (hcop : Nat.Coprime m n) (u : Fˣ) :
    charOrderSum (m * n) u = charOrderSum m u * charOrderSum n u := by
  classical
  unfold charOrderSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨χ₁, χ₂⟩ hp
    simp only [Finset.mem_product, mem_mulCharsOfOrder] at hp ⊢
    have hcop_ord : Nat.Coprime (orderOf χ₁) (orderOf χ₂) := by rwa [hp.1, hp.2]
    rw [(Commute.all χ₁ χ₂).orderOf_mul_eq_mul_orderOf_of_coprime hcop_ord, hp.1, hp.2]
  · intro ⟨χ₁, χ₂⟩ hp₁ ⟨ψ₁, ψ₂⟩ hp₂ heq
    simp only [Finset.mem_product, mem_mulCharsOfOrder] at hp₁ hp₂
    have hχ₂_n : χ₂ ^ n = 1 := hp₁.2 ▸ pow_orderOf_eq_one χ₂
    have hψ₂_n : ψ₂ ^ n = 1 := hp₂.2 ▸ pow_orderOf_eq_one ψ₂
    have hχ₁_m : χ₁ ^ m = 1 := hp₁.1 ▸ pow_orderOf_eq_one χ₁
    have hψ₁_m : ψ₁ ^ m = 1 := hp₂.1 ▸ pow_orderOf_eq_one ψ₁
    have h1 : (χ₁ * χ₂) ^ n = (ψ₁ * ψ₂) ^ n := congrArg (· ^ n) heq
    rw [mul_pow, mul_pow, hχ₂_n, mul_one, hψ₂_n, mul_one] at h1
    have h2 : (χ₁ * χ₂) ^ m = (ψ₁ * ψ₂) ^ m := congrArg (· ^ m) heq
    rw [mul_pow, mul_pow, hχ₁_m, one_mul, hψ₁_m, one_mul] at h2
    have hcop_n : Nat.Coprime (orderOf (χ₁ * ψ₁⁻¹)) n := by
      have hdvd : orderOf (χ₁ * ψ₁⁻¹) ∣ m :=
        orderOf_dvd_of_pow_eq_one (by rw [mul_pow, inv_pow, hχ₁_m, hψ₁_m, inv_one, mul_one])
      exact hcop.coprime_dvd_left hdvd
    have h_eq1 : χ₁ = ψ₁ := by
      have hpow_n : (χ₁ * ψ₁⁻¹) ^ n = 1 := by rw [mul_pow, inv_pow, h1, mul_inv_cancel]
      have hord1 : orderOf (χ₁ * ψ₁⁻¹) = 1 :=
        hcop_n.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hpow_n)
      exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord1)
    have hcop_m : Nat.Coprime (orderOf (χ₂ * ψ₂⁻¹)) m := by
      have hdvd : orderOf (χ₂ * ψ₂⁻¹) ∣ n :=
        orderOf_dvd_of_pow_eq_one (by rw [mul_pow, inv_pow, hχ₂_n, hψ₂_n, inv_one, mul_one])
      exact hcop.symm.coprime_dvd_left hdvd
    have h_eq2 : χ₂ = ψ₂ := by
      have hpow_m : (χ₂ * ψ₂⁻¹) ^ m = 1 := by rw [mul_pow, inv_pow, h2, mul_inv_cancel]
      have hord2 : orderOf (χ₂ * ψ₂⁻¹) = 1 :=
        hcop_m.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hpow_m)
      exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord2)
    exact Prod.ext h_eq1 h_eq2
  · intro χ hχ
    simp only [mem_mulCharsOfOrder] at hχ
    have hbez := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let a := Nat.gcdA m n
    let b := Nat.gcdB m n
    have hmn_pos : 0 < m * n := by rw [← hχ]; exact orderOf_pos χ
    let χ₁ : MulChar F ℂ := χ ^ ((b * (n : ℤ)) % ((m * n : ℕ) : ℤ)).toNat
    let χ₂ : MulChar F ℂ := χ ^ ((a * (m : ℤ)) % ((m * n : ℕ) : ℤ)).toNat
    have hprod : χ₁ * χ₂ = χ := by
      rw [← pow_add, ← zpow_natCast, Nat.cast_add,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hmn_pos.ne')),
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hmn_pos.ne'))]
      have hmod : ((b * (n : ℤ)) % ((m * n : ℕ) : ℤ) + (a * (m : ℤ)) % ((m * n : ℕ) : ℤ)) ≡
          1 [ZMOD ((m * n : ℕ) : ℤ)] := by
        calc _ ≡ b * (n : ℤ) + a * (m : ℤ) [ZMOD ((m * n : ℕ) : ℤ)] :=
              (Int.mod_modEq _ _).add (Int.mod_modEq _ _)
          _ = (m : ℤ) * a + (n : ℤ) * b := by ring
          _ = 1 := hbez.symm
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
      have hexp : (b * (n : ℤ)) % ((m * n : ℕ) : ℤ) + (a * (m : ℤ)) % ((m * n : ℕ) : ℤ) =
          1 + ((m * n : ℕ) : ℤ) * (-t) := by linear_combination -ht
      rw [hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, ← hχ, pow_orderOf_eq_one, one_zpow,
        mul_one]
    have hχ₁_m : χ₁ ^ m = 1 := by
      dsimp only [χ₁]
      have hmnz : ((m : ℤ) * (n : ℤ)) ≠ 0 := by
        exact_mod_cast hmn_pos.ne'
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hχ, ← Int.natCast_dvd_natCast, Nat.cast_mul,
        Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hmnz)]
      obtain ⟨k, hk⟩ := (Int.mod_modEq (b * (n : ℤ)) ((m * n : ℕ) : ℤ)).symm.dvd
      push_cast at hk
      exact ⟨b + k * (m : ℤ), by linear_combination (m : ℤ) * hk⟩
    have hχ₂_n : χ₂ ^ n = 1 := by
      dsimp only [χ₂]
      have hmnz : ((m : ℤ) * (n : ℤ)) ≠ 0 := by
        exact_mod_cast hmn_pos.ne'
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hχ, ← Int.natCast_dvd_natCast, Nat.cast_mul,
        Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hmnz)]
      obtain ⟨k, hk⟩ := (Int.mod_modEq (a * (m : ℤ)) ((m * n : ℕ) : ℤ)).symm.dvd
      push_cast at hk
      exact ⟨a + k * (n : ℤ), by linear_combination (n : ℤ) * hk⟩
    have hord₁ : orderOf χ₁ = m := by
      refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hχ₁_m) ?_
      have hdvd_prod : m * n ∣ orderOf χ₁ * n := by
        rw [← hχ]
        refine orderOf_dvd_of_pow_eq_one ?_
        rw [← hprod, mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
          mul_comm (orderOf χ₁) n, pow_mul, hχ₂_n, one_pow]
      exact hcop.dvd_of_dvd_mul_right ((dvd_mul_right m n).trans hdvd_prod)
    have hord₂ : orderOf χ₂ = n := by
      refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hχ₂_n) ?_
      have hdvd_prod : m * n ∣ m * orderOf χ₂ := by
        rw [← hχ]
        refine orderOf_dvd_of_pow_eq_one ?_
        rw [← hprod, mul_pow, pow_mul, hχ₁_m, one_pow, one_mul,
          mul_comm m (orderOf χ₂), pow_mul, pow_orderOf_eq_one, one_pow]
      exact hcop.symm.dvd_of_dvd_mul_left ((dvd_mul_left n m).trans hdvd_prod)
    exact ⟨(χ₁, χ₂), by simp [mem_mulCharsOfOrder, hord₁, hord₂], hprod⟩
  · intro ⟨χ₁, χ₂⟩ _
    exact MulChar.mul_apply χ₁ χ₂ u

private lemma charOrderSum_primePow {F : Type*} [Field F] [Fintype F] {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hpk : p ^ k ∣ Fintype.card F - 1) (u : Fˣ) :
    charOrderSum (p ^ k) u =
      (by classical exact if ∃ v : Fˣ, v ^ (p ^ k) = u then ((p ^ k : ℕ) : ℂ) else 0) -
        (by classical exact if ∃ v : Fˣ, v ^ (p ^ (k - 1)) = u then
          ((p ^ (k - 1) : ℕ) : ℂ) else 0) := by
  classical
  have h1 := sum_divisors_charOrderSum (pow_pos hp.pos k) u
  have h2 := sum_divisors_charOrderSum (pow_pos hp.pos (k - 1)) u
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ] at h1
  rw [Nat.sum_divisors_prime_pow hp, show k - 1 + 1 = k by omega] at h2
  rw [sum_charSubgroup_eq hpk] at h1
  rw [sum_charSubgroup_eq ((Nat.pow_dvd_pow p (Nat.sub_le k 1)).trans hpk)] at h2
  linear_combination h1 - h2

section MainIndicators

variable {F : Type*} [Field F] [Fintype F]

/-- At $\alpha = 0$, $\rho_e(0) = \theta(e)$ under the paper's zero-extension convention. -/
theorem eFreeCharFun_zero {e : ℕ} (he : 0 < e) :
    eFreeCharFun e (0 : F) = (totientRatio e : ℂ) := by
  classical
  rw [eFreeCharFun_def]
  have hsum : (∑ s ∈ e.divisors, ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) *
      ∑ χ ∈ mulCharsOfOrder s, extMulChar χ (0 : F)) = 1 := by
    rw [Finset.sum_eq_single 1]
    · rw [mulCharsOfOrder_one, Finset.sum_singleton, extMulChar_one]
      simp
    · intro s _ hs1
      have h0 : ∑ χ ∈ mulCharsOfOrder s, extMulChar χ (0 : F) = 0 := by
        refine Finset.sum_eq_zero fun χ hχ ↦ ?_
        have hord : orderOf χ = s := (mem_mulCharsOfOrder.mp hχ)
        have hne1 : χ ≠ 1 := fun h1 ↦ hs1 (by rw [← hord, h1, orderOf_one])
        exact extMulChar_zero_of_ne_one hne1
      rw [h0, mul_zero]
    · intro hnot
      exact absurd (Nat.one_mem_divisors.mpr he.ne') hnot
  rw [hsum, mul_one]

/-- At $\alpha = 0$, $\mathbb{I}_{R, r}(0) = \theta(R) / r$ under the paper's zero-extension
convention. -/
theorem rfFreeCharFun_zero {R r : ℕ} (hR : 0 < R) (hr : 0 < r) :
    rfFreeCharFun R r (0 : F) = (totientRatio R : ℂ) / (r : ℂ) := by
  classical
  rw [rfFreeCharFun_def]
  have hRr : 0 < R * r := Nat.mul_pos hR hr
  have hsum : (∑ d ∈ (R * r).divisors,
      ((ArithmeticFunction.moebius (partCoprime d r) : ℂ) /
        (Nat.totient (partCoprime d r) : ℂ)) *
        ∑ χ ∈ mulCharsOfOrder d, extMulChar χ (0 : F)) = 1 := by
    rw [Finset.sum_eq_single 1]
    · rw [mulCharsOfOrder_one, Finset.sum_singleton, extMulChar_one]
      simp [partCoprime_def]
    · intro d _ hd1
      have h0 : ∑ χ ∈ mulCharsOfOrder d, extMulChar χ (0 : F) = 0 := by
        refine Finset.sum_eq_zero fun χ hχ ↦ ?_
        have hord : orderOf χ = d := (mem_mulCharsOfOrder.mp hχ)
        have hne1 : χ ≠ 1 := fun h1 ↦ hd1 (by rw [← hord, h1, orderOf_one])
        exact extMulChar_zero_of_ne_one hne1
      rw [h0, mul_zero]
    · intro hnot
      exact absurd (Nat.one_mem_divisors.mpr hRr.ne') hnot
  rw [hsum, mul_one]

/-- On $\mathbb{F}_q^*$, $\rho_e(\alpha)$ is the exact $\{0, 1\}$-valued indicator of $e$-free
elements (for $e \mid q - 1$). -/
theorem eFreeCharFun_eq_indicator {e : ℕ} (he : e ∣ Fintype.card F - 1) {α : F} (hα : α ≠ 0) :
    eFreeCharFun e α = by classical exact if IsEFree e α then 1 else 0 := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hq1_pos
  set u := Units.mk0 α hα
  have hsum_clean :
      (∑ s ∈ e.divisors, ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) *
        ∑ χ ∈ mulCharsOfOrder s, extMulChar χ α) =
      ∑ s ∈ e.divisors, ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) *
        charOrderSum s u := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    unfold charOrderSum
    exact Finset.sum_congr rfl fun χ _ ↦ extMulChar_apply_of_ne_zero χ hα
  rw [eFreeCharFun_def, hsum_clean]
  let g : ℕ → ℂ := fun p ↦
    ((ArithmeticFunction.moebius p : ℂ) / (Nat.totient p : ℂ)) * charOrderSum p u
  have hpowerset :
      (∑ s ∈ e.divisors, ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) *
        charOrderSum s u) =
      ∏ p ∈ e.primeFactors, (1 + g p) := by
    have hfilt :
        (∑ s ∈ e.divisors, ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) *
          charOrderSum s u) =
        ∑ s ∈ e.divisors.filter Squarefree,
          ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) * charOrderSum s u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset Squarefree e.divisors) fun s hs hnot ↦ ?_
      have hnsq : ¬ Squarefree s := fun hsq ↦ hnot (Finset.mem_filter.mpr ⟨hs, hsq⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      simp
    rw [hfilt, Finset.prod_one_add]
    symm
    refine Finset.sum_bij (fun T _ ↦ ∏ p ∈ T, p) ?_ ?_ ?_ ?_
    · intro T hT
      have hT_sub := Finset.mem_powerset.mp hT
      have hsq : Squarefree (∏ p ∈ T, p) := by
        suffices hgen : ∀ S ⊆ e.primeFactors, Squarefree (∏ p ∈ S, p) from hgen T hT_sub
        intro S
        induction S using Finset.induction with
        | empty => intro _; simp
        | insert p S hpnot ih =>
          intro hS
          rw [Finset.prod_insert hpnot]
          have hp_p := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S))
          have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq ↦
            (Nat.coprime_primes hp_p (Nat.prime_of_mem_primeFactors
              (hS (Finset.mem_insert_of_mem hq)))).mpr (fun h ↦ hpnot (h ▸ hq))
          exact (Nat.squarefree_mul hcop).mpr ⟨hp_p.squarefree,
            ih (fun q hq ↦ hS (Finset.mem_insert_of_mem hq))⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Finset.prod_primes_dvd _
        (fun p hp ↦ (Nat.prime_of_mem_primeFactors (hT_sub hp)).prime)
        (fun p hp ↦ Nat.dvd_of_mem_primeFactors (hT_sub hp)), he_pos.ne'⟩, hsq⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := Finset.mem_powerset.mp hT₁
      have h2 := Finset.mem_powerset.mp hT₂
      have hmem_of_dvd : ∀ {p : ℕ} {S : Finset ℕ}, Nat.Prime p →
          (∀ q ∈ S, Nat.Prime q) → p ∣ ∏ q ∈ S, q → p ∈ S := by
        intro p S hp_p hS hdvd
        induction S using Finset.induction with
        | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp_p.not_dvd_one
        | insert q S _ ih =>
          rw [Finset.prod_insert ‹q ∉ S›] at hdvd
          rcases hp_p.dvd_mul.mp hdvd with hpq | hpS
          · rw [(Nat.prime_dvd_prime_iff_eq hp_p (hS q (Finset.mem_insert_self q S))).mp hpq]
            exact Finset.mem_insert_self q S
          · exact Finset.mem_insert_of_mem (ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)) hpS)
      ext p
      constructor
      · intro hp
        exact hmem_of_dvd (Nat.prime_of_mem_primeFactors (h1 hp))
          (fun q hq ↦ Nat.prime_of_mem_primeFactors (h2 hq))
          (heq ▸ Finset.dvd_prod_of_mem _ hp)
      · intro hp
        exact hmem_of_dvd (Nat.prime_of_mem_primeFactors (h2 hp))
          (fun q hq ↦ Nat.prime_of_mem_primeFactors (h1 hq))
          (heq.symm ▸ Finset.dvd_prod_of_mem _ hp)
    · intro s hs
      obtain ⟨hs_div, hsq⟩ := Finset.mem_filter.mp hs
      have hs_dvd := (Nat.mem_divisors.mp hs_div).1
      exact ⟨s.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hs_dvd he_pos.ne'),
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro T hT
      suffices hmul : ∀ S ⊆ e.primeFactors,
          ∏ i ∈ S, g i =
            ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℂ) /
              (Nat.totient (∏ p ∈ S, p) : ℂ)) * charOrderSum (∏ p ∈ S, p) u from
        hmul T (Finset.mem_powerset.mp hT)
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _
        simp [charOrderSum, mulCharsOfOrder_one]
      | insert p S hpnot ih =>
        intro hS
        have hp_prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S))
        have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq ↦ by
          have hq_prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_of_mem hq))
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h ↦ hpnot (h ▸ hq))
        rw [Finset.prod_insert hpnot, Finset.prod_insert hpnot,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          Nat.totient_mul hcop, charOrderSum_mul_of_coprime hcop,
          ih (fun q hq ↦ hS (Finset.mem_insert_of_mem hq))]
        push_cast
        dsimp only [g]
        ring
  rw [hpowerset]
  have hfactor : ∀ p ∈ e.primeFactors,
      (1 + g p) = if ∃ v : Fˣ, v ^ p = u then 0 else (p : ℂ) / ((p : ℂ) - 1) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ q1 := (Nat.dvd_of_mem_primeFactors hp).trans he
    dsimp only [g]
    rw [ArithmeticFunction.moebius_apply_prime hp_prime, Nat.totient_prime hp_prime,
      show p = p ^ 1 by ring, charOrderSum_primePow hp_prime one_pos (by simpa using hp_dvd) u]
    simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, exists_eq, ↓reduceIte]
    have hp1 : ((p : ℂ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hp_sub : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      exact_mod_cast Nat.cast_sub (R := ℝ) hp_prime.pos
    rw [hp_sub]
    split_ifs with hex
    · push_cast
      field_simp [hp1]
      ring
    · push_cast
      field_simp [hp1]
      ring
  rw [Finset.prod_congr rfl hfactor]
  have hfree_iff : IsEFree e α ↔ ∀ p ∈ e.primeFactors, ¬ ∃ v : Fˣ, v ^ p = u := by
    refine ⟨fun ⟨_, _, hf⟩ p hp ⟨v, hv⟩ ↦ hf (v : F) p (Nat.dvd_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hp).one_lt (by rw [← Units.val_pow_eq_pow_val, hv]; rfl),
      fun hall ↦ ⟨hα, he, fun β d hd hd1 hpow ↦ ?_⟩⟩
    obtain ⟨p, hp_prime, hpd⟩ := Nat.exists_prime_and_dvd hd1.ne'
    have hpe : p ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpd.trans hd, he_pos.ne'⟩
    have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hpow; exact hα hpow.symm
    obtain ⟨m, rfl⟩ := hpd
    refine hall p hpe ⟨(Units.mk0 β hβ0) ^ m, Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, u]
    rw [← pow_mul, mul_comm, hpow]
  by_cases hfree : IsEFree e α
  · simp only [hfree, ↓reduceIte]
    have hall := hfree_iff.mp hfree
    have hprod_eq : (∏ p ∈ e.primeFactors,
        if ∃ v : Fˣ, v ^ p = u then (0 : ℂ) else (p : ℂ) / ((p : ℂ) - 1)) =
        ∏ p ∈ e.primeFactors, ((p : ℂ) / ((p : ℂ) - 1)) :=
      Finset.prod_congr rfl fun p hp ↦ by simp only [hall p hp, ↓reduceIte]
    rw [hprod_eq]
    have htot_prod :
        (totientRatio e : ℂ) * ∏ p ∈ e.primeFactors, ((p : ℂ) / ((p : ℂ) - 1)) = 1 := by
      have hnat :
          (Nat.totient e : ℚ) * ∏ p ∈ e.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) = (e : ℚ) := by
        rw [Nat.totient_eq_mul_prod_factors, mul_assoc, ← Finset.prod_mul_distrib]
        have h1 :
            (∏ p ∈ e.primeFactors, ((1 - (p : ℚ)⁻¹) * ((p : ℚ) / ((p : ℚ) - 1)))) = 1 := by
          refine Finset.prod_eq_one fun p hp ↦ ?_
          have hp_p := Nat.prime_of_mem_primeFactors hp
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_p.ne_zero
          have hp1 : ((p : ℚ) - 1) ≠ 0 := by
            have : (2 : ℚ) ≤ p := by exact_mod_cast hp_p.two_le
            linarith
          field_simp [hp0, hp1]
        rw [h1, mul_one]
      have hcast := congrArg (Rat.cast (K := ℂ)) hnat
      push_cast at hcast
      rw [totientRatio_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div,
        hcast, div_self (Nat.cast_ne_zero.mpr he_pos.ne')]
    exact htot_prod
  · simp only [hfree, ↓reduceIte]
    have hex_p : ∃ p ∈ e.primeFactors, ∃ v : Fˣ, v ^ p = u := by
      by_contra hall
      push Not at hall
      exact hfree (hfree_iff.mpr fun p hp ⟨v, hv⟩ ↦ hall p hp v hv)
    obtain ⟨p₀, hp₀, hex₀⟩ := hex_p
    have hprod0 : (∏ p ∈ e.primeFactors,
        if ∃ v : Fˣ, v ^ p = u then (0 : ℂ) else (p : ℂ) / ((p : ℂ) - 1)) = 0 :=
      Finset.prod_eq_zero hp₀ (by simp only [hex₀, ↓reduceIte])
    rw [hprod0, mul_zero]

private lemma prod_primeFactors_pow_factorization' {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      set k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn.ne' hpn
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (pow_pos hp.pos k)
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn.ne').pow_left k
      have hm_lt : m < n := by
        rw [hnm]
        exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt hk_pos.ne')
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hnm, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p hk_pos.ne', hp.primeFactors, Finset.singleton_union]
      have hp_not_m : p ∉ m.primeFactors := by
        intro hpm
        have hpm_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
        have hpk_dvd_self : p ∣ p ^ k := dvd_pow_self p hk_pos.ne'
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk_dvd_self hpm_dvd)
      rw [hpf_eq, Finset.prod_insert hp_not_m]
      have hfac_m : ∀ q ∈ m.primeFactors, n.factorization q = m.factorization q := by
        intro q hq
        rw [hnm, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm_pos.ne']
        have hqp : q ≠ p := fun h ↦ hp_not_m (h ▸ hq)
        simp [hp.factorization_pow, hqp]
      rw [Finset.prod_congr rfl fun q hq ↦ by rw [hfac_m q hq], ih m hm_lt hm_pos, ← hnm]

/-- On $\mathbb{F}_q^*$, $\mathbb{I}_{R, r}(\alpha)$ is the exact $\{0, 1\}$-valued indicator of
$(R, r)$-free elements (for $r \mid q - 1$, $r > 0$, $R \mid (q - 1)/r$). -/
theorem rfFreeCharFun_eq_indicator {R r : ℕ} (hr_pos : 0 < r)
    (hr_dvd : r ∣ Fintype.card F - 1) (hR_dvd : R ∣ (Fintype.card F - 1) / r)
    {α : F} (hα : α ≠ 0) :
    rfFreeCharFun R r α = by classical exact if IsRFFree R r α then 1 else 0 := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hR_pos : 0 < R := Nat.pos_of_dvd_of_pos hR_dvd
    (Nat.div_pos (Nat.le_of_dvd hq1_pos hr_dvd) hr_pos)
  have hRr_dvd : R * r ∣ q1 := by
    have h1 := Nat.mul_dvd_mul_right hR_dvd r
    rwa [Nat.div_mul_cancel hr_dvd] at h1
  have hRr_pos : 0 < R * r := Nat.mul_pos hR_pos hr_pos
  set u := Units.mk0 α hα
  have hsum_clean :
      (∑ d ∈ (R * r).divisors,
        ((ArithmeticFunction.moebius (partCoprime d r) : ℂ) /
          (Nat.totient (partCoprime d r) : ℂ)) *
          ∑ χ ∈ mulCharsOfOrder d, extMulChar χ α) =
      ∑ d ∈ (R * r).divisors,
        ((ArithmeticFunction.moebius (partCoprime d r) : ℂ) /
          (Nat.totient (partCoprime d r) : ℂ)) * charOrderSum d u := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    unfold charOrderSum
    exact Finset.sum_congr rfl fun χ _ ↦ extMulChar_apply_of_ne_zero χ hα
  rw [rfFreeCharFun_def, hsum_clean]
  set P := (R * r).primeFactors
  let locTerm : ℕ → ℕ → ℂ := fun p c ↦
    ((ArithmeticFunction.moebius (partCoprime (p ^ c) r) : ℂ) /
      (Nat.totient (partCoprime (p ^ c) r) : ℂ)) * charOrderSum (p ^ c) u
  have hfactor_prod :
      (∑ d ∈ (R * r).divisors,
        ((ArithmeticFunction.moebius (partCoprime d r) : ℂ) /
          (Nat.totient (partCoprime d r) : ℂ)) * charOrderSum d u) =
      ∏ p ∈ P, ∑ c ∈ Finset.range ((R * r).factorization p + 1), locTerm p c := by
    have hprod_coe :
        (∏ p ∈ P, ∑ c ∈ Finset.range ((R * r).factorization p + 1), locTerm p c) =
        ∏ p : P, ∑ c : Finset.range ((R * r).factorization p.1 + 1), locTerm p.1 c.1 := by
      rw [← Finset.prod_coe_sort P
        (fun p ↦ ∑ c ∈ Finset.range ((R * r).factorization p + 1), locTerm p c)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_coe_sort (Finset.range ((R * r).factorization p.1 + 1)) (locTerm p.1)]
    rw [hprod_coe, Fintype.prod_sum]
    symm
    refine Finset.sum_bij
      (fun (f : ∀ p : P, Finset.range ((R * r).factorization p.1 + 1)) _ ↦
        ∏ p ∈ P.attach, p.1 ^ (f p).1) ?_ ?_ ?_ ?_
    · intro f _
      refine Nat.mem_divisors.mpr ⟨?_, hRr_pos.ne'⟩
      have hprod_Rr : ∏ p ∈ P.attach, p.1 ^ (R * r).factorization p.1 = R * r := by
        rw [Finset.prod_attach P (fun p ↦ p ^ (R * r).factorization p)]
        exact prod_primeFactors_pow_factorization' hRr_pos
      calc ∏ p ∈ P.attach, p.1 ^ (f p).1
          ∣ ∏ p ∈ P.attach, p.1 ^ (R * r).factorization p.1 :=
            Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦
              Nat.pow_dvd_pow p.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp (f p).2))
        _ = R * r := hprod_Rr
    · intro f₁ _ f₂ _ heq
      ext ⟨p, hp⟩
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hfac1 : (∏ q ∈ P.attach, q.1 ^ (f₁ q).1).factorization p = (f₁ ⟨p, hp⟩).1 := by
        rw [Nat.factorization_prod
              (fun q _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero),
          Finset.sum_apply']
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · rw [Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same]
        · intro q _ hq
          rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors q.2),
            Finsupp.single_eq_of_ne (fun h ↦ hq (Subtype.ext h.symm))]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      have hfac2 : (∏ q ∈ P.attach, q.1 ^ (f₂ q).1).factorization p = (f₂ ⟨p, hp⟩).1 := by
        rw [Nat.factorization_prod
              (fun q _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero),
          Finset.sum_apply']
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · rw [Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same]
        · intro q _ hq
          rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors q.2),
            Finsupp.single_eq_of_ne (fun h ↦ hq (Subtype.ext h.symm))]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      exact hfac1.symm.trans ((congrArg (fun n ↦ n.factorization p) heq).trans hfac2)
    · intro d hd
      have hd_dvd := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      refine ⟨fun p ↦ ⟨d.factorization p.1, Finset.mem_range.mpr
        (Nat.lt_succ_of_le
          ((Nat.factorization_le_iff_dvd hd_pos.ne' hRr_pos.ne').mpr hd_dvd p.1))⟩,
        Finset.mem_univ _, ?_⟩
      rw [Finset.prod_attach P (fun p ↦ p ^ d.factorization p)]
      have hsub : d.primeFactors ⊆ P := Nat.primeFactors_mono hd_dvd hRr_pos.ne'
      rw [← Finset.prod_subset hsub (fun p hpP hpnot ↦ by
        have hp_prime := Nat.prime_of_mem_primeFactors hpP
        have hndvd : ¬ p ∣ d := fun h ↦ hpnot (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd_pos.ne'⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero])]
      exact prod_primeFactors_pow_factorization' hd_pos
    · intro f _
      suffices hgen : ∀ (S : Finset P),
          ((ArithmeticFunction.moebius (partCoprime (∏ q ∈ S, q.1 ^ (f q).1) r) : ℂ) /
            (Nat.totient (partCoprime (∏ q ∈ S, q.1 ^ (f q).1) r) : ℂ)) *
            charOrderSum (∏ q ∈ S, q.1 ^ (f q).1) u =
          ∏ q ∈ S, locTerm q.1 (f q).1 from (hgen P.attach).symm
      intro S
      induction S using Finset.induction with
      | empty =>
        have hpart1 : partCoprime 1 r = 1 := by simp [partCoprime_def]
        simp [hpart1, charOrderSum, mulCharsOfOrder_one]
      | insert q S hqnot ih =>
        have hq_prime := Nat.prime_of_mem_primeFactors q.2
        have hcop : Nat.Coprime (q.1 ^ (f q).1) (∏ q' ∈ S, q'.1 ^ (f q').1) := by
          refine Nat.Coprime.prod_right fun q' hq' ↦ ?_
          have hq'_prime := Nat.prime_of_mem_primeFactors q'.2
          refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hq_prime hq'_prime).mpr fun h ↦ ?_)
          exact hqnot (Subtype.ext h ▸ hq')
        have hgcd_mul_r :
            (q.1 ^ (f q).1 * ∏ q' ∈ S, q'.1 ^ (f q').1).gcd r =
            (q.1 ^ (f q).1).gcd r * (∏ q' ∈ S, q'.1 ^ (f q').1).gcd r := by
          rw [Nat.gcd_comm, hcop.gcd_mul r, Nat.gcd_comm r, Nat.gcd_comm r]
        have hpart_mul :
            partCoprime (q.1 ^ (f q).1 * ∏ q' ∈ S, q'.1 ^ (f q').1) r =
            partCoprime (q.1 ^ (f q).1) r *
              partCoprime (∏ q' ∈ S, q'.1 ^ (f q').1) r := by
          rw [partCoprime_def, partCoprime_def, partCoprime_def, hgcd_mul_r]
          exact Nat.mul_div_mul_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hpart_cop :
            Nat.Coprime (partCoprime (q.1 ^ (f q).1) r)
              (partCoprime (∏ q' ∈ S, q'.1 ^ (f q').1) r) :=
          (hcop.coprime_dvd_left (partCoprime_dvd_left _ _)).coprime_dvd_right
            (partCoprime_dvd_left _ _)
        rw [Finset.prod_insert hqnot, Finset.prod_insert hqnot, hpart_mul,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpart_cop,
          Nat.totient_mul hpart_cop, charOrderSum_mul_of_coprime hcop, ← ih]
        push_cast
        dsimp only [locTerm]
        ring
  rw [hfactor_prod]
  have hlocal : ∀ p ∈ P,
      (∑ c ∈ Finset.range ((R * r).factorization p + 1), locTerm p c) =
      if (∃ v : Fˣ, v ^ (p ^ r.factorization p) = u) ∧
          (p ∣ R → ¬ ∃ v : Fˣ, v ^ (p ^ (r.factorization p + 1)) = u) then
        ((p ^ r.factorization p : ℕ) : ℂ) *
          (if p ∣ R then (p : ℂ) / ((p : ℂ) - 1) else 1)
      else 0 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    set a := (R * r).factorization p
    set b := r.factorization p
    have hba : b ≤ a := Nat.factorization_le_iff_dvd hr_pos.ne' hRr_pos.ne' |>.mpr
      (dvd_mul_left r R) p
    have hpa_q1 : p ^ a ∣ q1 := (Nat.ordProj_dvd (R * r) p).trans hRr_dvd
    have hloc_val : ∀ c ≤ a,
        locTerm p c =
          if c ≤ b then charOrderSum (p ^ c) u
          else if c = b + 1 then (-(1 : ℂ) / ((p : ℂ) - 1)) * charOrderSum (p ^ (b + 1)) u
          else 0 := by
      intro c _
      have hgcd_c : Nat.gcd (p ^ c) r = p ^ min c b := gcd_primePow_eq hp_prime hr_pos
      have hpart_c : partCoprime (p ^ c) r = p ^ (c - min c b) := by
        rw [partCoprime_def, hgcd_c, Nat.pow_div (min_le_left c b) hp_prime.pos]
      dsimp only [locTerm]
      rw [hpart_c]
      split_ifs with hcb heq
      · have hsub : c - min c b = 0 := by omega
        rw [hsub, pow_zero]; simp
      · have hsub : c - min c b = 1 := by omega
        rw [hsub, pow_one, ArithmeticFunction.moebius_apply_prime hp_prime,
          Nat.totient_prime hp_prime, heq, Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
        push_cast; ring
      · have hsub : 2 ≤ c - min c b := by omega
        have hnsq : ¬ Squarefree (p ^ (c - min c b)) := by
          rw [Nat.squarefree_pow_iff hp_prime.ne_one (by omega)]; omega
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    have hsum_b : ∑ c ∈ Finset.range (b + 1), locTerm p c =
        if ∃ v : Fˣ, v ^ (p ^ b) = u then ((p ^ b : ℕ) : ℂ) else 0 := by
      have h1 : ∑ c ∈ Finset.range (b + 1), locTerm p c =
          ∑ c ∈ Finset.range (b + 1), charOrderSum (p ^ c) u :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hcb : c ≤ b := by have := Finset.mem_range.mp hc; omega
          simp [hloc_val c (by omega), hcb]
      rw [h1, ← Nat.sum_divisors_prime_pow hp_prime (f := fun d ↦ charOrderSum d u),
        sum_divisors_charOrderSum (pow_pos hp_prime.pos b),
        sum_charSubgroup_eq ((Nat.pow_dvd_pow p hba).trans hpa_q1)]
    have hpR_iff : p ∣ R ↔ b < a := by
      have hfac_eq : a = R.factorization p + b := by
        rw [show a = (R * r).factorization p from rfl,
          Nat.factorization_mul hR_pos.ne' hr_pos.ne', Finsupp.add_apply]
      constructor
      · intro hpR
        have : 0 < R.factorization p := hp_prime.factorization_pos_of_dvd hR_pos.ne' hpR
        omega
      · intro hlt
        have : 0 < R.factorization p := by omega
        exact (hp_prime.dvd_iff_one_le_factorization hR_pos.ne').mpr this
    by_cases hpR : p ∣ R
    · have hba_lt : b < a := hpR_iff.mp hpR
      simp only [hpR, ↓reduceIte]
      have hsplit : Finset.range (a + 1) =
          Finset.range (b + 1) ∪ insert (b + 1) (Finset.Ioo (b + 1) (a + 1)) := by
        ext c; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]
        omega
      have hdisj :
          Disjoint (Finset.range (b + 1)) (insert (b + 1) (Finset.Ioo (b + 1) (a + 1))) := by
        rw [Finset.disjoint_left]; intro c h1 h2
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp), hsum_b]
      have hb1_term : locTerm p (b + 1) =
          (-(1 : ℂ) / ((p : ℂ) - 1)) * charOrderSum (p ^ (b + 1)) u := by
        simp [hloc_val (b + 1) (by omega)]
      have hrest0 : ∑ c ∈ Finset.Ioo (b + 1) (a + 1), locTerm p c = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hc' := Finset.mem_Ioo.mp hc
          have h1 : ¬ c ≤ b := by omega
          have h2 : ¬ c = b + 1 := by omega
          simp [hloc_val c (by omega), h1, h2]
      rw [hb1_term, hrest0, add_zero,
        charOrderSum_primePow hp_prime (Nat.succ_pos b)
          ((Nat.pow_dvd_pow p (by omega)).trans hpa_q1) u]
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      have hp1 : ((p : ℂ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      by_cases hex_b1 : ∃ v : Fˣ, v ^ (p ^ (b + 1)) = u
      · have hex_b : ∃ v : Fˣ, v ^ (p ^ b) = u := by
          obtain ⟨v, hv⟩ := hex_b1
          exact ⟨v ^ p, by rw [← pow_mul, ← pow_succ', hv]⟩
        simp only [hex_b, hex_b1, not_true_eq_false, imp_false, and_false, ↓reduceIte]
        push_cast
        field_simp [hp1]
        ring
      · simp only [hex_b1, not_false_eq_true, imp_true_iff, and_true, ↓reduceIte]
        by_cases hex_b : ∃ v : Fˣ, v ^ (p ^ b) = u
        · simp only [hex_b, ↓reduceIte]
          field_simp [hp1]
          ring
        · simp only [hex_b, ↓reduceIte]
          ring
    · have hab_eq : a = b := by
        have hnot := mt hpR_iff.mpr hpR
        omega
      simp only [hpR, IsEmpty.forall_iff, and_true, ↓reduceIte, hab_eq, hsum_b]
      by_cases hex_b : ∃ v : Fˣ, v ^ (p ^ b) = u
      · simp [hex_b]
      · simp [hex_b]
  rw [Finset.prod_congr rfl hlocal]
  have hpow_gcd_iff : ∀ (x : Fˣ) (a b : ℕ), x ^ a = 1 ∧ x ^ b = 1 ↔ x ^ Nat.gcd a b = 1 := by
    intro x a b
    refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun hg ↦ ⟨?_, ?_⟩⟩
    · exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha)
        (orderOf_dvd_of_pow_eq_one hb))
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a b; rw [hk, pow_mul, hg, one_pow]
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_right a b; rw [hk, pow_mul, hg, one_pow]
  have hrff_iff : IsRFFree R r α ↔
      ∀ p ∈ P, (∃ v : Fˣ, v ^ (p ^ r.factorization p) = u) ∧
        (p ∣ R → ¬ ∃ v : Fˣ, v ^ (p ^ (r.factorization p + 1)) = u) := by
    have hgamma_iff : (∃ γ : F, γ ≠ 0 ∧ γ ^ r = α) ↔
        ∀ p ∈ P, ∃ v : Fˣ, v ^ (p ^ r.factorization p) = u := by
      have h1 : (∃ γ : F, γ ≠ 0 ∧ γ ^ r = α) ↔ ∃ v : Fˣ, v ^ r = u :=
        ⟨fun ⟨γ, hγ0, hγp⟩ ↦ ⟨Units.mk0 γ hγ0, Units.ext hγp⟩,
         fun ⟨v, hv⟩ ↦ ⟨(v : F), v.ne_zero, congrArg Units.val hv⟩⟩
      rw [h1, exists_pow_eq_iff_pow_div_eq_one hr_dvd u]
      have h_each : ∀ p ∈ P,
          (∃ v : Fˣ, v ^ (p ^ r.factorization p) = u) ↔ u ^ (q1 / p ^ r.factorization p) = 1 :=
        fun p _ ↦ exists_pow_eq_iff_pow_div_eq_one ((Nat.ordProj_dvd r p).trans hr_dvd) u
      have h_all_iff : (∀ p ∈ P, ∃ v : Fˣ, v ^ (p ^ r.factorization p) = u) ↔
          ∀ p ∈ P, u ^ (q1 / p ^ r.factorization p) = 1 :=
        ⟨fun h p hp ↦ (h_each p hp).mp (h p hp), fun h p hp ↦ (h_each p hp).mpr (h p hp)⟩
      rw [h_all_iff]
      have hr_prod : ∏ p ∈ P, p ^ r.factorization p = r := by
        have hsub : r.primeFactors ⊆ P := Nat.primeFactors_mono (dvd_mul_left r R) hRr_pos.ne'
        rw [← Finset.prod_subset hsub (fun p hpP hpnot ↦ by
          have hp_prime := Nat.prime_of_mem_primeFactors hpP
          have hndvd : ¬ p ∣ r := fun h ↦ hpnot (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hr_pos.ne'⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero])]
        exact prod_primeFactors_pow_factorization' hr_pos
      rcases P.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
      · simp only [hemp, Finset.notMem_empty, IsEmpty.forall_iff]
        rw [hemp, Finset.prod_empty] at hr_prod
        subst hr_prod
        rw [Nat.div_one]
        refine iff_of_true ?_ (by simp)
        exact (Units.val_inj (a := u ^ q1) (b := 1)).mp (by
          rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0]
          exact FiniteField.pow_card_sub_one_eq_one α hα)
      · have hgcd_eq : P.gcd (fun p ↦ q1 / p ^ r.factorization p) = q1 / r := by
          apply Nat.dvd_antisymm
          · have hg_pos : 0 < P.gcd (fun p ↦ q1 / p ^ r.factorization p) := by
              have hdiv0 : P.gcd (fun p ↦ q1 / p ^ r.factorization p) ∣ q1 :=
                (Finset.gcd_dvd hp₀).trans
                  (Nat.div_dvd_of_dvd ((Nat.ordProj_dvd r p₀).trans hr_dvd))
              exact Nat.pos_of_dvd_of_pos hdiv0 hq1_pos
            have hdiv_mul : r * P.gcd (fun p ↦ q1 / p ^ r.factorization p) ∣ q1 := by
              refine (Nat.factorization_le_iff_dvd (mul_ne_zero hr_pos.ne' hg_pos.ne')
                hq1_pos.ne').mp fun p ↦ ?_
              rw [Nat.factorization_mul hr_pos.ne' hg_pos.ne', Finsupp.add_apply]
              by_cases hpP : p ∈ P
              · have hp_prime := Nat.prime_of_mem_primeFactors hpP
                have hgcd_p :
                    P.gcd (fun q ↦ q1 / q ^ r.factorization q) ∣ q1 / p ^ r.factorization p :=
                  Finset.gcd_dvd hpP
                have hdiv_pos : 0 < q1 / p ^ r.factorization p :=
                  Nat.div_pos (Nat.le_of_dvd hq1_pos ((Nat.ordProj_dvd r p).trans hr_dvd))
                    (pow_pos hp_prime.pos _)
                have hfac_le : (P.gcd (fun q ↦ q1 / q ^ r.factorization q)).factorization p ≤
                    (q1 / p ^ r.factorization p).factorization p :=
                  (Nat.factorization_le_iff_dvd hg_pos.ne' hdiv_pos.ne').mpr hgcd_p p
                have hq1_div : (q1 / p ^ r.factorization p).factorization p + r.factorization p =
                    q1.factorization p := by
                  have := Nat.factorization_mul hdiv_pos.ne'
                    (pow_ne_zero (r.factorization p) hp_prime.ne_zero)
                  rw [Nat.div_mul_cancel ((Nat.ordProj_dvd r p).trans hr_dvd),
                    Nat.Prime.factorization_pow hp_prime] at this
                  simpa using (congrArg (fun f : ℕ →₀ ℕ ↦ f p) this).symm
                omega
              · have hrb0 : r.factorization p = 0 := by
                  by_cases hp_prime : Nat.Prime p
                  · have hndvd : ¬ p ∣ r := fun h ↦ hpP
                      (Nat.primeFactors_mono (dvd_mul_left r R) hRr_pos.ne'
                        (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hr_pos.ne'⟩))
                    exact Nat.factorization_eq_zero_of_not_dvd hndvd
                  · exact Nat.factorization_eq_zero_of_not_prime r hp_prime
                rw [hrb0, zero_add]
                have hgcd_q1 : P.gcd (fun q ↦ q1 / q ^ r.factorization q) ∣ q1 :=
                  (Finset.gcd_dvd hp₀).trans
                    (Nat.div_dvd_of_dvd ((Nat.ordProj_dvd r p₀).trans hr_dvd))
                exact (Nat.factorization_le_iff_dvd hg_pos.ne' hq1_pos.ne').mpr hgcd_q1 p
            exact Nat.dvd_div_of_mul_dvd hdiv_mul
          · refine Finset.dvd_gcd fun p hp ↦ ?_
            obtain ⟨k, hk⟩ := Nat.ordProj_dvd r p
            refine ⟨k, ?_⟩
            apply mul_left_cancel₀ (pow_ne_zero (r.factorization p)
              (Nat.prime_of_mem_primeFactors hp).ne_zero)
            rw [Nat.mul_div_cancel' ((Nat.ordProj_dvd r p).trans hr_dvd),
              show p ^ r.factorization p * (q1 / r * k) =
                (p ^ r.factorization p * k) * (q1 / r) by ring,
              ← hk, Nat.mul_div_cancel' hr_dvd]
        suffices h_ind : ∀ (S : Finset ℕ), (∀ p ∈ S, p ∈ P) →
            (u ^ (S.gcd (fun p ↦ q1 / p ^ r.factorization p)) = 1 ↔
              ∀ p ∈ S, u ^ (q1 / p ^ r.factorization p) = 1) by
          rw [← hgcd_eq]; exact h_ind P (fun _ h ↦ h)
        intro S hS
        induction S using Finset.induction with
        | empty => simp
        | insert p S hpnot ih =>
          rw [Finset.gcd_insert]
          change u ^ Nat.gcd (q1 / p ^ r.factorization p)
              (S.gcd (fun q ↦ q1 / q ^ r.factorization q)) = 1 ↔ _
          rw [← hpow_gcd_iff, ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)),
            Finset.forall_mem_insert]
    constructor
    · intro hrff
      have h1 := hgamma_iff.mp hrff.2.2.2.1
      refine fun p hp ↦ ⟨h1 p hp, fun hpR hex ↦ ?_⟩
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      set b := r.factorization p
      have hpb1_dvd : p ^ (b + 1) ∣ q1 := by
        have hfac_Rr : (R * r).factorization p = R.factorization p + b := by
          rw [Nat.factorization_mul hR_pos.ne' hr_pos.ne', Finsupp.add_apply]
        have hfac_R : 1 ≤ R.factorization p :=
          (hp_prime.dvd_iff_one_le_factorization hR_pos.ne').mp hpR
        exact ((Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd (R * r) p)).trans hRr_dvd
      have hu_pb1 : u ^ (q1 / p ^ (b + 1)) = 1 :=
        (exists_pow_eq_iff_pow_div_eq_one hpb1_dvd u).mp hex
      have hu_r : u ^ (q1 / r) = 1 :=
        (exists_pow_eq_iff_pow_div_eq_one hr_dvd u).mp (by
          obtain ⟨γ, hγ0, hγp⟩ := hrff.2.2.2.1
          exact ⟨Units.mk0 γ hγ0, Units.ext hγp⟩)
      set r' := r / p ^ b
      have hr_eq : p ^ b * r' = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
      have hcop_pr' : Nat.Coprime p r' := Nat.coprime_ordCompl hp_prime hr_pos.ne'
      have hrp_dvd : r * p ∣ q1 :=
        (by rw [mul_comm R r]; exact Nat.mul_dvd_mul_left r hpR : r * p ∣ R * r).trans hRr_dvd
      have hu_rp : u ^ (q1 / (r * p)) = 1 := by
        have hmul_div : q1 / (r * p) * r' = q1 / p ^ (b + 1) := by
          apply mul_left_cancel₀ (pow_ne_zero (b + 1) hp_prime.ne_zero)
          have h1 : p ^ (b + 1) * (q1 / (r * p) * r') = (r * p) * (q1 / (r * p)) := by
            calc p ^ (b + 1) * (q1 / (r * p) * r')
                = (p ^ b * r') * p * (q1 / (r * p)) := by rw [pow_succ']; ring
              _ = r * p * (q1 / (r * p)) := by rw [hr_eq]
          rw [h1, Nat.mul_div_cancel' hrp_dvd, Nat.mul_div_cancel' hpb1_dvd]
        have hp_pow : (u ^ (q1 / (r * p))) ^ p = 1 := by
          rw [← pow_mul, show q1 / (r * p) * p = q1 / r from by
            apply mul_left_cancel₀ hr_pos.ne'
            have h1 : r * (q1 / (r * p) * p) = (r * p) * (q1 / (r * p)) := by ring
            rw [h1, Nat.mul_div_cancel' hrp_dvd, Nat.mul_div_cancel' hr_dvd]]
          exact hu_r
        have hr'_pow : (u ^ (q1 / (r * p))) ^ r' = 1 := by
          rw [← pow_mul, hmul_div]; exact hu_pb1
        have hgcd_one := (hpow_gcd_iff (u ^ (q1 / (r * p))) p r').mp ⟨hp_pow, hr'_pow⟩
        rwa [hcop_pr'.gcd_eq_one, pow_one] at hgcd_one
      obtain ⟨δ, hδ⟩ := (exists_pow_eq_iff_pow_div_eq_one hrp_dvd u).mpr hu_rp
      refine hrff.2.2.2.2 (δ : F) p δ.ne_zero hpR hp_prime.one_lt ?_
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, hδ, Units.val_mk0]
    · intro hall
      refine ⟨hr_pos, hr_dvd, hR_dvd, hgamma_iff.mpr (fun p hp ↦ (hall p hp).1),
        fun δ s hδ0 hs hs1 hpow ↦ ?_⟩
      obtain ⟨p, hp_prime, hps⟩ := Nat.exists_prime_and_dvd hs1.ne'
      have hpR : p ∣ R := hps.trans hs
      have hpP : p ∈ P :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hpR.trans (dvd_mul_right R r), hRr_pos.ne'⟩
      obtain ⟨m, rfl⟩ := hps
      have hex_rp : ∃ v : Fˣ, v ^ (r * p) = u := by
        refine ⟨(Units.mk0 δ hδ0) ^ m, Units.ext ?_⟩
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, u]
        rw [← pow_mul, show m * (r * p) = r * (p * m) by ring, pow_mul, hpow]
      have hrp_dvd : r * p ∣ q1 :=
        (by rw [mul_comm R r]; exact Nat.mul_dvd_mul_left r hpR : r * p ∣ R * r).trans hRr_dvd
      have hu_rp : u ^ (q1 / (r * p)) = 1 := (exists_pow_eq_iff_pow_div_eq_one hrp_dvd u).mp hex_rp
      set b := r.factorization p
      set r' := r / p ^ b
      have hr_eq : p ^ b * r' = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
      have hpb1_dvd : p ^ (b + 1) ∣ q1 := by
        have hfac_Rr : (R * r).factorization p = R.factorization p + b := by
          rw [Nat.factorization_mul hR_pos.ne' hr_pos.ne', Finsupp.add_apply]
        have hfac_R : 1 ≤ R.factorization p :=
          (hp_prime.dvd_iff_one_le_factorization hR_pos.ne').mp hpR
        exact ((Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd (R * r) p)).trans hRr_dvd
      have hmul_div : q1 / (r * p) * r' = q1 / p ^ (b + 1) := by
        apply mul_left_cancel₀ (pow_ne_zero (b + 1) hp_prime.ne_zero)
        have h1 : p ^ (b + 1) * (q1 / (r * p) * r') = (r * p) * (q1 / (r * p)) := by
          calc p ^ (b + 1) * (q1 / (r * p) * r')
              = (p ^ b * r') * p * (q1 / (r * p)) := by rw [pow_succ']; ring
            _ = r * p * (q1 / (r * p)) := by rw [hr_eq]
        rw [h1, Nat.mul_div_cancel' hrp_dvd, Nat.mul_div_cancel' hpb1_dvd]
      have hu_pb1 : u ^ (q1 / p ^ (b + 1)) = 1 := by
        rw [← hmul_div, pow_mul, hu_rp, one_pow]
      exact (hall p hpP).2 hpR ((exists_pow_eq_iff_pow_div_eq_one hpb1_dvd u).mpr hu_pb1)
  by_cases hrff : IsRFFree R r α
  · simp only [hrff, ↓reduceIte]
    have hall := hrff_iff.mp hrff
    have hprod_eq : (∏ p ∈ P,
        if (∃ v : Fˣ, v ^ (p ^ r.factorization p) = u) ∧
            (p ∣ R → ¬ ∃ v : Fˣ, v ^ (p ^ (r.factorization p + 1)) = u) then
          ((p ^ r.factorization p : ℕ) : ℂ) *
            (if p ∣ R then (p : ℂ) / ((p : ℂ) - 1) else 1)
        else 0) =
        ∏ p ∈ P, ((p ^ r.factorization p : ℕ) : ℂ) *
          (if p ∣ R then (p : ℂ) / ((p : ℂ) - 1) else 1) :=
      Finset.prod_congr rfl fun p hp ↦ by
        by_cases hcond : (∃ v, v ^ p ^ r.factorization p = u) ∧
            (p ∣ R → ¬∃ v, v ^ p ^ (r.factorization p + 1) = u)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        · exact absurd (hall p hp) hcond
    rw [hprod_eq]
    have hsplit_prod :
        (∏ p ∈ P, ((p ^ r.factorization p : ℕ) : ℂ) *
          (if p ∣ R then (p : ℂ) / ((p : ℂ) - 1) else 1)) =
        (∏ p ∈ P, ((p ^ r.factorization p : ℕ) : ℂ)) *
          (∏ p ∈ P, if p ∣ R then (p : ℂ) / ((p : ℂ) - 1) else 1) :=
      Finset.prod_mul_distrib
    rw [hsplit_prod]
    have hr_prod : (∏ p ∈ P, ((p ^ r.factorization p : ℕ) : ℂ)) = (r : ℂ) := by
      have hsub : r.primeFactors ⊆ P := Nat.primeFactors_mono (dvd_mul_left r R) hRr_pos.ne'
      have hnat : ∏ p ∈ P, p ^ r.factorization p = r := by
        rw [← Finset.prod_subset hsub (fun p hpP hpnot ↦ by
          have hp_prime := Nat.prime_of_mem_primeFactors hpP
          have hndvd : ¬ p ∣ r := fun h ↦ hpnot (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hr_pos.ne'⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero])]
        exact prod_primeFactors_pow_factorization' hr_pos
      exact_mod_cast hnat
    have hR_prod : (∏ p ∈ P, if p ∣ R then (p : ℂ) / ((p : ℂ) - 1) else 1) =
        ∏ p ∈ R.primeFactors, ((p : ℂ) / ((p : ℂ) - 1)) := by
      have hsub : R.primeFactors ⊆ P := Nat.primeFactors_mono (dvd_mul_right R r) hRr_pos.ne'
      rw [← Finset.prod_subset hsub (fun p hpP hpnot ↦ by
        have hp_prime := Nat.prime_of_mem_primeFactors hpP
        have hpR : ¬ p ∣ R := fun h ↦ hpnot (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hR_pos.ne'⟩)
        simp [hpR])]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp [Nat.dvd_of_mem_primeFactors hp]
    rw [hr_prod, hR_prod]
    have htot_R : (totientRatio R : ℂ) * ∏ p ∈ R.primeFactors, ((p : ℂ) / ((p : ℂ) - 1)) = 1 := by
      have hnat :
          (Nat.totient R : ℚ) * ∏ p ∈ R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) = (R : ℚ) := by
        rw [Nat.totient_eq_mul_prod_factors, mul_assoc, ← Finset.prod_mul_distrib]
        have h1 : (∏ p ∈ R.primeFactors, ((1 - (p : ℚ)⁻¹) * ((p : ℚ) / ((p : ℚ) - 1)))) = 1 := by
          refine Finset.prod_eq_one fun p hp ↦ ?_
          have hp_p := Nat.prime_of_mem_primeFactors hp
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_p.ne_zero
          have hp1 : ((p : ℚ) - 1) ≠ 0 := by
            have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp_p.two_le
            linarith
          field_simp [hp0, hp1]
        rw [h1, mul_one]
      have hcast := congrArg (Rat.cast (K := ℂ)) hnat
      push_cast at hcast
      rw [totientRatio_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div,
        hcast, div_self (Nat.cast_ne_zero.mpr hR_pos.ne')]
    have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    calc ((totientRatio R : ℂ) / (r : ℂ)) *
          ((r : ℂ) * ∏ p ∈ R.primeFactors, ((p : ℂ) / ((p : ℂ) - 1)))
        = ((totientRatio R : ℂ) * ∏ p ∈ R.primeFactors, ((p : ℂ) / ((p : ℂ) - 1))) *
            ((r : ℂ) / (r : ℂ)) := by ring
      _ = 1 * 1 := by rw [htot_R, div_self hr_ne]
      _ = 1 := mul_one 1
  · simp only [hrff, ↓reduceIte]
    have hex_p : ∃ p ∈ P, ¬ ((∃ v : Fˣ, v ^ (p ^ r.factorization p) = u) ∧
        (p ∣ R → ¬ ∃ v : Fˣ, v ^ (p ^ (r.factorization p + 1)) = u)) := by
      by_contra hall
      push Not at hall
      exact hrff (hrff_iff.mpr fun p hp ↦ ⟨(hall p hp).1, fun hpR ⟨v, hv⟩ ↦ (hall p hp).2 hpR v hv⟩)
    obtain ⟨p₀, hp₀, hnot₀⟩ := hex_p
    have hprod0 : (∏ p ∈ P,
        if (∃ v : Fˣ, v ^ (p ^ r.factorization p) = u) ∧
            (p ∣ R → ¬ ∃ v : Fˣ, v ^ (p ^ (r.factorization p + 1)) = u) then
          ((p ^ r.factorization p : ℕ) : ℂ) * (if p ∣ R then (p : ℂ) / ((p : ℂ) - 1) else 1)
        else 0) = 0 :=
      Finset.prod_eq_zero hp₀ (by simp only [hnot₀, ↓reduceIte])
    rw [hprod0, mul_zero]

end MainIndicators

end CharacterIndicators

end Papers.arxiv_2410_03836
