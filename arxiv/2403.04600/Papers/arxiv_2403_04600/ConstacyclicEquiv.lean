module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04600.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

/-!
# Equivalence of Constacyclic Codes with Shift Constants of Equal or Different Orders

Formalization of Sections 2–3 (monomial equivalence criteria for constacyclic code families) from
Dastbasteh, Padashnick, Crespo, Grassl, and Sharafi (`arXiv:2403.04600v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Equal-order equivalence** (Theorem 2.4):
   `monomiallyEquivalent_of_orderOf_eq` and `monomiallyEquivalent_of_orderOf_eq'`, via CRT lifting
   and monomial permutations.
2. **Different-order equivalence** (Theorem 3.1): `diagPowEquiv`,
   `constacyclicQuotientAlgEquiv`, `monomiallyEquivalent_pow_of_dvd_gcd'`, and
   `monomiallyEquivalent_pow_of_dvd_gcd`.
3. **Coprime-length specialization** (Corollary 3.2):
   `monomiallyEquivalent_of_orderOf_dvd`, plus concrete examples over $\mathbb{F}_5$ and
   $\mathbb{F}_7$.
4. **Derivation of Bierbrauer's theorem** (Theorem 2.5):
   `monomiallyEquivalent_one_of_coprime_orderOf`, `example_F5_Bierbrauer`, Corollary 3.6
   (`monomiallyEquivalent_pow_mul_one`), and `dvd_gcd_orderOf_pow_mul_remark`.

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Theorem 2.4 (`\label{Aydin1}`, lines 276–281), Theorem 2.5 (`\label{Bierbrauer}`,
  lines 287–292), Section 3 (`\label{S2}`, lines 296–465).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04600

open Polynomial TauCeti

/-! ### Auxiliary arithmetic and cyclic-group lemmas -/

private lemma cyclicShiftPerm_pow_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (((cyclicShiftPerm n) ^ k) j : ℕ) = ((j : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma exists_nat_pow_eq_of_zpowers_le {G : Type*} [Group G] [Finite G] {a b : G}
    (hmem : a ∈ Subgroup.zpowers b) : ∃ s : ℕ, b ^ s = a := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hb_zpos : (orderOf b : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (isOfFinOrder_of_finite b).orderOf_pos.ne'
  refine ⟨(z % (orderOf b : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hb_zpos)]
  calc
    b ^ (z % (orderOf b : ℤ))
        = (b ^ (orderOf b : ℤ)) ^ (z / (orderOf b : ℤ)) * b ^ (z % (orderOf b : ℤ)) := by
      rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
    _ = b ^ ((orderOf b : ℤ) * (z / (orderOf b : ℤ)) + z % (orderOf b : ℤ)) := by
      rw [zpow_add, zpow_mul]
    _ = a := by rw [Int.mul_ediv_add_emod, hz]

private lemma exists_nat_pow_eq_of_orderOf_dvd {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {a b : G} (hdvd : orderOf a ∣ orderOf b) : ∃ s : ℕ, b ^ s = a := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  obtain ⟨k₁, hk₁⟩ := hg a; obtain ⟨k₂, hk₂⟩ := hg b
  have hk₁' : g ^ k₁ = a := hk₁; have hk₂' : g ^ k₂ = b := hk₂
  have hg_pos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have hdvd_gcd : Nat.gcd (orderOf g) k₂ ∣ Nat.gcd (orderOf g) k₁ := by
    rw [← Nat.div_dvd_div_iff_left hg_pos (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _),
      ← orderOf_pow (n := k₁) g, ← orderOf_pow (n := k₂) g, hk₁', hk₂']
    exact hdvd
  have hle : Subgroup.zpowers (g ^ (k₁ : ℤ)) ≤ Subgroup.zpowers (g ^ (k₂ : ℤ)) := by
    rw [Subgroup.zpowers_le_zpowers_iff]
    simpa [Int.gcd_natCast_natCast, Nat.gcd_comm] using hdvd_gcd
  apply exists_nat_pow_eq_of_zpowers_le
  rw [← hk₁', ← hk₂', ← zpow_natCast, ← zpow_natCast]
  exact hle (Subgroup.mem_zpowers _)

private lemma exists_nat_pow_eq_and_coprime_of_orderOf_eq {G : Type*} [Group G] [IsCyclic G]
    [Finite G] {a b : G} (hord : orderOf a = orderOf b) :
    ∃ r : ℕ, b ^ r = a ∧ Nat.Coprime r (orderOf b) := by
  obtain ⟨r, hbr⟩ := exists_nat_pow_eq_of_orderOf_dvd (hord ▸ dvd_rfl : orderOf a ∣ orderOf b)
  have hb_pos : 0 < orderOf b := (isOfFinOrder_of_finite b).orderOf_pos
  have hgcd_one : Nat.gcd (orderOf b) r = 1 := by
    have hdiv : orderOf b / Nat.gcd (orderOf b) r = orderOf b := by
      rw [← orderOf_pow b, hbr, hord]
    have hmul : Nat.gcd (orderOf b) r * orderOf b = 1 * orderOf b := by
      conv_lhs => rhs; rw [← hdiv]
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), one_mul]
    exact Nat.eq_of_mul_eq_mul_right hb_pos hmul
  exact ⟨r, hbr, Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr hgcd_one)⟩

private lemma coprime_div_gcd {a b : ℕ} (ha : 0 < a) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set m := Nat.gcd a b
  have hm : 0 < m := Nat.gcd_pos_of_pos_left b ha
  have h1 : Nat.gcd (a / m) (b / m) * m ∣ a := by
    have hd := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left (a / m) (b / m)) m
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left a b)] at hd
  have h2 : Nat.gcd (a / m) (b / m) * m ∣ b := by
    have hd := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (a / m) (b / m)) m
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] at hd
  have hle : Nat.gcd (a / m) (b / m) * m ≤ 1 * m := by
    simpa using Nat.le_of_dvd hm (Nat.dvd_gcd h1 h2)
  exact le_antisymm (Nat.le_of_mul_le_mul_right hle hm)
    (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.gcd_le_left b ha) hm))

private lemma exists_lt_card_sub_one_pow_eq {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hgen : Subgroup.zpowers ξ = ⊤) (a : Fˣ) :
    ∃ i : ℕ, i ≤ Fintype.card F - 2 ∧ ξ ^ i = a := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hord_ξ : orderOf ξ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨r, hr⟩ := exists_nat_pow_eq_of_zpowers_le (hgen ▸ Subgroup.mem_top a)
  refine ⟨r % (Fintype.card F - 1), ?_, ?_⟩
  · have hlt := Nat.mod_lt r (by omega : 0 < Fintype.card F - 1); omega
  · rw [← hord_ξ, pow_mod_orderOf, hr]

/-! ### Theorem 2.4 (`Aydin1`): Equal-order monomial equivalence -/

section EqualOrder

/-- Sharp coprime-free form of Theorem 2.4: over any finite field `F`, if
`a, b : Fˣ` satisfy `orderOf a = orderOf b`, then the families of `a`-constacyclic and
`b`-constacyclic codes of length `n > 0` over `F` are monomially equivalent. -/
theorem monomiallyEquivalent_of_orderOf_eq' {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 0 < n) {a b : Fˣ} (hord : orderOf a = orderOf b) :
    AreConstacyclicFamiliesMonomiallyEquivalent n a b := by
  have hne : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r, hbr, hcop_rt⟩ := exists_nat_pow_eq_and_coprime_of_orderOf_eq hord
  set t : ℕ := orderOf b
  set P : ℕ := ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ∣ t), p
  have hcop_tP : Nat.Coprime t P := Nat.coprime_prod_right_iff.mpr fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp.1)).mpr hp.2).symm
  obtain ⟨r', hr'_t, hr'_P⟩ := Nat.chineseRemainder hcop_tP r 1
  have hbr' : b ^ r' = a := (pow_eq_pow_of_modEq hr'_t.symm (pow_orderOf_eq_one b)).symm.trans hbr
  have hcop_r't : Nat.Coprime r' t := by
    rw [Nat.coprime_iff_gcd_eq_one, hr'_t.gcd_eq]; exact hcop_rt.gcd_eq_one
  have hcop_r'n : Nat.Coprime r' n := Nat.coprime_of_dvd' fun p hp hpr hpn ↦ by
    by_cases hpt : p ∣ t
    · exact (hp.not_dvd_one (hcop_r't.gcd_eq_one ▸ Nat.dvd_gcd hpr hpt)).elim
    · exact (hr'_P.dvd_iff (Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hpt⟩))).mp hpr
  have hcop_shift : Nat.Coprime r' (orderOf (constacyclicShiftEquiv F n b)) := by
    rw [orderOf_constacyclicShiftEquiv]; exact hcop_r't.mul_right hcop_r'n
  set k_inv : ℕ := (r'⁻¹ : ZMod n).val
  have hinv_mul : (k_inv : ZMod n) * (r' : ZMod n) = 1 := ZMod.val_inv_mul hcop_r'n
  let e : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ ⟨(r' * (j : ℕ)) % n, Nat.mod_lt _ hn⟩
      invFun := fun i ↦ ⟨(k_inv * (i : ℕ)) % n, Nat.mod_lt _ hn⟩
      left_inv := fun j ↦ Fin.ext (by
        have hcast : ((k_inv * ((r' * (j : ℕ)) % n) : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) := by
          push_cast [ZMod.natCast_mod]; rw [← mul_assoc, hinv_mul, one_mul]
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j.2] at hval)
      right_inv := fun i ↦ Fin.ext (by
        have hcast : ((r' * ((k_inv * (i : ℕ)) % n) : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) := by
          push_cast [ZMod.natCast_mod]
          rw [← mul_assoc, mul_comm (r' : ZMod n), hinv_mul, one_mul]
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.2] at hval) }
  let u : Fin n → Fˣ := fun j ↦ b ^ ((r' * (j : ℕ)) / n)
  let Φ : (Fin n → F) ≃ₗ[F] (Fin n → F) := monomialEquiv u e
  have he_shift : ∀ j : Fin n, e (cyclicShiftPerm n j) = ((cyclicShiftPerm n) ^ r') (e j) := by
    intro j; refine Fin.ext ?_
    change (r' * (cyclicShiftPerm n j : ℕ)) % n = (((cyclicShiftPerm n) ^ r') (e j) : ℕ)
    rw [cyclicShiftPerm_pow_val, cyclicShiftPerm_apply_val]
    have hcast : ((r' * (((j : ℕ) + 1) % n) : ℕ) : ZMod n) =
        ((((r' * (j : ℕ)) % n + r' : ℕ) : ℕ) : ZMod n) := by push_cast [ZMod.natCast_mod]; ring
    have hval := congrArg ZMod.val hcast; rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hinter :
      ∀ v : Fin n → F,
        Φ (constacyclicShiftEquiv F n a v) = ((constacyclicShiftEquiv F n b) ^ r') (Φ v) := by
    intro v; ext i
    obtain ⟨j, rfl⟩ := ((cyclicShiftPerm n).trans e).surjective i
    change Φ (constacyclicShiftEquiv F n a v) (e (cyclicShiftPerm n j)) =
      ((constacyclicShiftEquiv F n b) ^ r') (Φ v) (e (cyclicShiftPerm n j))
    rw [monomialEquiv_apply, Equiv.symm_apply_apply]
    have ha1 := constacyclicShiftEquiv_pow_apply_shift (R := F) a 1 v j
    rw [pow_one, pow_one] at ha1
    rw [ha1, he_shift j, constacyclicShiftEquiv_pow_apply_shift (R := F) b r' (Φ v) (e j),
      monomialEquiv_apply, Equiv.symm_apply_apply]
    have hrexp : (r' * (j : ℕ)) / n + ((e j : ℕ) + r') / n = (r' * ((j : ℕ) + 1)) / n := by
      have hdiv := Nat.div_add_mod (r' * (j : ℕ)) n
      change (r' * (j : ℕ)) / n + ((r' * (j : ℕ)) % n + r') / n = (r' * ((j : ℕ) + 1)) / n
      have hmul : (r' * (j : ℕ)) % n + r' + (r' * (j : ℕ)) / n * n = r' * ((j : ℕ) + 1) := by
        linarith
      rw [← hmul, Nat.add_mul_div_right _ _ hn, add_comm]
    have hlexp : (r' * (((j : ℕ) + 1) % n)) / n + r' * (((j : ℕ) + 1) / n) =
        (r' * ((j : ℕ) + 1)) / n := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hj_lt | hj_eq
      · rw [Nat.mod_eq_of_lt hj_lt, Nat.div_eq_of_lt hj_lt, mul_zero, add_zero]
      · have hj_eq' : (j : ℕ) + 1 = n := hj_eq
        rw [hj_eq', Nat.mod_self, Nat.div_self hn, mul_zero, Nat.zero_div, zero_add, mul_one,
          Nat.mul_div_cancel _ hn]
    have hu_eq : (u (cyclicShiftPerm n j) : F) =
        ((b ^ ((r' * (((j : ℕ) + 1) % n)) / n) : Fˣ) : F) := by
      change ((b ^ ((r' * (cyclicShiftPerm n j : ℕ)) / n) : Fˣ) : F) = _
      rw [cyclicShiftPerm_apply_val j]
    calc
      (u (cyclicShiftPerm n j) : F) * (v j * ((a ^ (((j : ℕ) + 1) / n) : Fˣ) : F))
          = v j * ((b ^ ((r' * (((j : ℕ) + 1) % n)) / n + r' * (((j : ℕ) + 1) / n)) :
              Fˣ) : F) := by rw [hu_eq, ← hbr', ← pow_mul, pow_add, Units.val_mul]; ring
      _ = v j * ((b ^ ((r' * (j : ℕ)) / n + ((e j : ℕ) + r') / n) : Fˣ) : F) := by
        rw [hlexp, hrexp]
      _ = (u j : F) * v j * ((b ^ (((e j : ℕ) + r') / n) : Fˣ) : F) := by
        simp only [u, pow_add, Units.val_mul]; ring
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop_shift
  rw [areConstacyclicFamiliesMonomiallyEquivalent_def]
  refine ⟨Φ, monomialEquiv_mem_monomialGroup u e, fun C ↦ ?_⟩
  rw [isConstacyclicCode_iff, isConstacyclicCode_iff]
  constructor
  · intro hC
    have hpow : ∀ k : ℕ, ∀ w ∈ C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)),
        (((constacyclicShiftEquiv F n b) ^ r') ^ k) w ∈
          C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)) := fun k ↦ by
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw; rw [pow_succ', mul_apply_eq_comp]
        obtain ⟨v, hv, hvw⟩ := ih w hw; rw [← hvw]
        change (constacyclicShiftEquiv F n b ^ r') (Φ v) ∈
          C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F))
        rw [← hinter v]; exact ⟨constacyclicShiftEquiv F n a v, hC v hv, rfl⟩
    intro w hw; have hstep := hpow m w hw; rwa [hm] at hstep
  · intro hD
    have hpow : ∀ k : ℕ, ∀ w ∈ C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)),
        ((constacyclicShiftEquiv F n b) ^ k) w ∈
          C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)) := fun k ↦ by
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih => intro w hw; rw [pow_succ', mul_apply_eq_comp]; exact hD _ (ih w hw)
    intro v hv
    have hmem : Φ (constacyclicShiftEquiv F n a v) ∈
        C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)) := by
      rw [hinter v]; exact hpow r' (Φ v) ⟨v, hv, rfl⟩
    obtain ⟨v', hv', hv'_eq⟩ := hmem; exact (Φ.injective hv'_eq.symm) ▸ hv'

/-- Theorem 2.4: over a finite field `F`, if `0 < n`, `Nat.Coprime n q`, and
`orderOf a = orderOf b`, then the families of `a`-constacyclic and `b`-constacyclic codes of
length `n` over `F` are monomially equivalent. -/
theorem monomiallyEquivalent_of_orderOf_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (_hcop : Nat.Coprime n (Fintype.card F)) {a b : Fˣ}
    (hord : orderOf a = orderOf b) : AreConstacyclicFamiliesMonomiallyEquivalent n a b :=
  monomiallyEquivalent_of_orderOf_eq' hn hord

end EqualOrder
/-! ### Theorem 3.1 (`mainTheorem`): Different-order monomial equivalence -/
section DifferentOrder

/-- Diagonal scaling transformation `v j ↦ ξ ^ (i * j) * v j` on `Fin n → F`. -/
def diagPowEquiv {F : Type*} [CommRing F] (ξ : Fˣ) (i n : ℕ) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  monomialEquiv (fun j : Fin n ↦ ξ ^ (i * (j : ℕ))) (Equiv.refl (Fin n))

/-- Definitional unfolding of `diagPowEquiv`. -/
theorem diagPowEquiv_def {F : Type*} [CommRing F] (ξ : Fˣ) (i n : ℕ) :
    diagPowEquiv ξ i n =
      monomialEquiv (fun j : Fin n ↦ ξ ^ (i * (j : ℕ))) (Equiv.refl (Fin n)) := by rfl

/-- Coordinate evaluation of `diagPowEquiv`. -/
@[simp, grind =]
theorem diagPowEquiv_apply {F : Type*} [CommRing F] (ξ : Fˣ) (i n : ℕ) (v : Fin n → F)
    (j : Fin n) : diagPowEquiv ξ i n v j = ((ξ ^ (i * (j : ℕ)) : Fˣ) : F) * v j := by
  rw [diagPowEquiv_def, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply]

/-- `diagPowEquiv ξ i n` lies in `monomialGroup F (Fin n)`. -/
theorem diagPowEquiv_mem_monomialGroup {F : Type*} [CommRing F] (ξ : Fˣ) (i n : ℕ) :
    diagPowEquiv ξ i n ∈ monomialGroup F (Fin n) := by
  rw [diagPowEquiv_def]; exact monomialEquiv_mem_monomialGroup _ _

/-- Intertwining relation: `diagPowEquiv ξ i n` intertwines `constacyclicShift F n (ξ ^ i₁)` with
`((ξ ^ i : Fˣ) : F) • constacyclicShift F n (ξ ^ i₂)` whenever `ξ ^ i₁ = ξ ^ (i₂ + i * n)` and
`0 < n`. -/
theorem diagPowEquiv_constacyclicShift {F : Type*} [Field F] {ξ : Fˣ} {i₁ i₂ i n : ℕ}
    (hn : 0 < n) (hpow : ξ ^ i₁ = ξ ^ (i₂ + i * n)) (v : Fin n → F) :
    diagPowEquiv ξ i n (constacyclicShift F n (ξ ^ i₁) v) =
      ((ξ ^ i : Fˣ) : F) • constacyclicShift F n (ξ ^ i₂) (diagPowEquiv ξ i n v) := by
  have hne : NeZero n := ⟨hn.ne'⟩; ext j
  rw [diagPowEquiv_apply, Pi.smul_apply, smul_eq_mul, constacyclicShift_apply,
    constacyclicShift_apply]
  split_ifs with hj0
  · have hsymm : ((cyclicShiftPerm n).symm j : ℕ) = n - 1 := by
      rw [cyclicShiftPerm_symm_apply_val, hj0, zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]
    rw [hj0, mul_zero, pow_zero, Units.val_one, one_mul, diagPowEquiv_apply, hsymm]
    have hexp : i + i * (n - 1) + i₂ = i₂ + i * n := by
      have : i * n = i + i * (n - 1) := by
        conv_lhs => rw [show n = 1 + (n - 1) by omega, mul_add, mul_one]
      omega
    calc
      v ((cyclicShiftPerm n).symm j) * ((ξ ^ i₁ : Fˣ) : F)
          = v ((cyclicShiftPerm n).symm j) * ((ξ ^ (i₂ + i * n) : Fˣ) : F) := by rw [hpow]
      _ = ((ξ ^ i : Fˣ) : F) * (((ξ ^ (i * (n - 1)) : Fˣ) : F) *
            v ((cyclicShiftPerm n).symm j) * ((ξ ^ i₂ : Fˣ) : F)) := by
        rw [← hexp, pow_add, pow_add, Units.val_mul, Units.val_mul]; ring
  · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
    have hsymm : ((cyclicShiftPerm n).symm j : ℕ) = (j : ℕ) - 1 := by
      rw [cyclicShiftPerm_symm_apply_val,
        show (j : ℕ) + (n - 1) = ((j : ℕ) - 1) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [diagPowEquiv_apply, hsymm]
    have hexp : i + i * ((j : ℕ) - 1) = i * (j : ℕ) := by
      conv_rhs => rw [show (j : ℕ) = 1 + ((j : ℕ) - 1) by omega, mul_add, mul_one]
    rw [← hexp, pow_add, Units.val_mul, mul_assoc]

private noncomputable def constacyclicQuotientHom {F : Type*} [CommRing F] (u v : F) (n : ℕ)
    (c : F) (hc : u = (c ^ n) * v) :
    (F[X] ⧸ Ideal.span {X ^ n - C u}) →ₐ[F] (F[X] ⧸ Ideal.span {X ^ n - C v}) :=
  let I₂ : Ideal F[X] := Ideal.span {X ^ n - C v}
  let f : F[X] →ₐ[F] F[X] ⧸ I₂ := (Ideal.Quotient.mkₐ F I₂).comp (aeval (C c * X))
  have hf : ∀ a ∈ Ideal.span {X ^ n - C u}, f a = 0 := by
    intro a ha
    have hmem : a ∈ RingHom.ker f := by
      refine Ideal.span_le.mpr ?_ ha
      rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      change Ideal.Quotient.mk I₂ (aeval (C c * X) (X ^ n - C u)) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C]
      change Ideal.Quotient.mk I₂ ((C c * X) ^ n - C u) = 0
      rw [mul_pow, ← C_pow, Ideal.Quotient.eq_zero_iff_mem]
      have hmul : C (c ^ n) * X ^ n - C u = C (c ^ n) * (X ^ n - C v) := by
        rw [mul_sub, ← C_mul, hc]
      rw [hmul]; exact Ideal.mul_mem_left I₂ _ (Ideal.subset_span rfl)
    exact hmem
  Ideal.Quotient.liftₐ _ f hf

private lemma constacyclicQuotientHom_mk {F : Type*} [CommRing F] {u v : F} {n : ℕ}
    {c : F} (hc : u = (c ^ n) * v) (p : F[X]) :
    constacyclicQuotientHom u v n c hc (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (aeval (C c * X) p) :=
  Ideal.Quotient.liftₐ_apply _ _ _ (Ideal.Quotient.mk _ p)

private lemma constacyclicQuotientHom_comp {F : Type*} [CommRing F] {u v : F} {n : ℕ}
    {c₁ c₂ : F} (hc : c₁ * c₂ = 1) (h₁ : u = (c₁ ^ n) * v) (h₂ : v = (c₂ ^ n) * u) :
    (constacyclicQuotientHom v u n c₂ h₂).comp (constacyclicQuotientHom u v n c₁ h₁) =
      AlgHom.id F _ := by
  apply Ideal.Quotient.algHom_ext; apply Polynomial.algHom_ext
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
    Ideal.Quotient.mkₐ_eq_mk, constacyclicQuotientHom_mk, aeval_X, map_mul, aeval_C]
  rw [Polynomial.algebraMap_eq, ← map_mul, ← map_mul, ← mul_assoc, ← C_mul, hc, C_1, one_mul]

private lemma units_pow_mul_eq {F : Type*} [CommRing F] {ξ : Fˣ} {i₁ i₂ i n : ℕ}
    (hpow : ξ ^ i₁ = ξ ^ (i₂ + i * n)) :
    (ξ : F) ^ i₁ = ((ξ : F) ^ i) ^ n * (ξ : F) ^ i₂ := by
  have h := congrArg Units.val hpow
  simp only [Units.val_pow_eq_pow_val] at h
  rw [h, pow_add, ← pow_mul, mul_comm i n, mul_comm]

/-- Polynomial quotient algebra isomorphism
`F[X] ⧸ ⟨X ^ n - C ((ξ : F) ^ i₁)⟩ ≃ₐ[F] F[X] ⧸ ⟨X ^ n - C ((ξ : F) ^ i₂)⟩` sending
`X ↦ (ξ : F) ^ i * X` when `ξ ^ i₁ = ξ ^ (i₂ + i * n)`. -/
noncomputable def constacyclicQuotientAlgEquiv {F : Type*} [CommRing F] (ξ : Fˣ)
    {i₁ i₂ i n : ℕ} (hpow : ξ ^ i₁ = ξ ^ (i₂ + i * n)) :
    (F[X] ⧸ Ideal.span {X ^ n - C ((ξ : F) ^ i₁)}) ≃ₐ[F]
      (F[X] ⧸ Ideal.span {X ^ n - C ((ξ : F) ^ i₂)}) :=
  have hc₁ := units_pow_mul_eq hpow
  have hc₂ : (ξ : F) ^ i₂ = (((ξ⁻¹ : Fˣ) : F) ^ i) ^ n * (ξ : F) ^ i₁ := by
    rw [hc₁, ← mul_assoc, ← mul_pow, ← mul_pow, Units.inv_mul, one_pow, one_pow, one_mul]
  AlgEquiv.ofAlgHom (constacyclicQuotientHom ((ξ : F) ^ i₁) ((ξ : F) ^ i₂) n ((ξ : F) ^ i) hc₁)
    (constacyclicQuotientHom ((ξ : F) ^ i₂) ((ξ : F) ^ i₁) n (((ξ⁻¹ : Fˣ) : F) ^ i) hc₂)
    (constacyclicQuotientHom_comp (by rw [← mul_pow, Units.inv_mul, one_pow]) hc₂ hc₁)
    (constacyclicQuotientHom_comp (by rw [← mul_pow, Units.mul_inv, one_pow]) hc₁ hc₂)

/-- Evaluation of `constacyclicQuotientAlgEquiv` on quotient classes. -/
@[simp, grind =]
theorem constacyclicQuotientAlgEquiv_mk {F : Type*} [CommRing F] (ξ : Fˣ)
    {i₁ i₂ i n : ℕ} (hpow : ξ ^ i₁ = ξ ^ (i₂ + i * n)) (p : F[X]) :
    constacyclicQuotientAlgEquiv ξ hpow
        (Ideal.Quotient.mk (Ideal.span {X ^ n - C ((ξ : F) ^ i₁)}) p) =
      Ideal.Quotient.mk (Ideal.span {X ^ n - C ((ξ : F) ^ i₂)})
        (aeval (C ((ξ : F) ^ i) * X) p) :=
  constacyclicQuotientHom_mk (units_pow_mul_eq hpow) p

private lemma exists_exponent_of_dvd_gcd {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hgen : Subgroup.zpowers ξ = ⊤) {n i₁ i₂ s m : ℕ} (hn : 0 < n)
    (hi : i₁ = i₂ * s) (hm : Nat.gcd n (Fintype.card F - 1) = m)
    (hdvd : (m : ℤ) ∣ Int.gcd ((i₂ : ℤ) * ((s : ℤ) - 1)) ((Fintype.card F : ℤ) - 1)) :
    ∃ i : ℕ, ξ ^ i₁ = ξ ^ (i₂ + i * n) := by
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hm_pos : 0 < m := hm ▸ Nat.gcd_pos_of_pos_left (q - 1) hn
  have hm_dvd_n : m ∣ n := hm ▸ Nat.gcd_dvd_left n (q - 1)
  have hm_dvd_q1 : m ∣ q - 1 := hm ▸ Nat.gcd_dvd_right n (q - 1)
  have hq1_pos : 0 < q - 1 := by omega
  set β : ℕ := n / m; set θ : ℕ := (q - 1) / m
  have hβm : n = m * β := (Nat.mul_div_cancel' hm_dvd_n).symm
  have hθm : q - 1 = m * θ := (Nat.mul_div_cancel' hm_dvd_q1).symm
  have hcop_βθ : Nat.Coprime β θ := by
    have hcd := coprime_div_gcd (a := n) (b := q - 1) hn; rwa [hm] at hcd
  obtain ⟨γ, hγ⟩ := hdvd.trans (Int.gcd_dvd_left _ _)
  set β' : ℕ := (β⁻¹ : ZMod θ).val
  have hinv : ((β' * β : ℕ) : ZMod θ) = 1 := by push_cast; exact ZMod.val_inv_mul hcop_βθ
  obtain ⟨ℓ, hℓ⟩ : (θ : ℤ) ∣ (β' : ℤ) * (β : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [sub_eq_zero]; simpa [β'] using hinv
  have hββ' : (β' : ℤ) * (β : ℤ) = 1 + (θ : ℤ) * ℓ := eq_add_of_sub_eq' hℓ
  set i_int : ℤ := γ * (β' : ℤ) + (θ : ℤ)
  have hcong : (i₁ : ℤ) - ((i₂ : ℤ) + i_int * (n : ℤ)) = -((q : ℤ) - 1) * (γ * ℓ + (β : ℤ)) := by
    have hmθ_z : (m : ℤ) * (θ : ℤ) = (q : ℤ) - 1 := by
      rw [← Nat.cast_pred (by omega : 0 < q), hθm, Nat.cast_mul]
    rw [hi, Nat.cast_mul, show (n : ℤ) = (m : ℤ) * (β : ℤ) by rw [hβm, Nat.cast_mul]]
    change (i₂ : ℤ) * (s : ℤ) - ((i₂ : ℤ) + (γ * (β' : ℤ) + (θ : ℤ)) * ((m : ℤ) * (β : ℤ))) = _
    calc
      (i₂ : ℤ) * (s : ℤ) - ((i₂ : ℤ) + (γ * (β' : ℤ) + (θ : ℤ)) * ((m : ℤ) * (β : ℤ)))
          = (i₂ : ℤ) * ((s : ℤ) - 1) - ((m : ℤ) * γ) * ((β' : ℤ) * (β : ℤ)) -
              ((m : ℤ) * (θ : ℤ)) * (β : ℤ) := by ring
      _ = ((m : ℤ) * γ) - ((m : ℤ) * γ) * (1 + (θ : ℤ) * ℓ) -
            ((q : ℤ) - 1) * (β : ℤ) := by rw [hγ, hββ', hmθ_z]
      _ = -((m : ℤ) * (θ : ℤ)) * (γ * ℓ) - ((q : ℤ) - 1) * (β : ℤ) := by ring
      _ = -((q : ℤ) - 1) * (γ * ℓ + (β : ℤ)) := by rw [hmθ_z]; ring
  set i : ℕ := (i_int % ((q : ℤ) - 1)).toNat
  obtain ⟨k, hk⟩ : (q : ℤ) - 1 ∣ i_int - (i : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg i_int (by omega))]
    exact ⟨i_int / ((q : ℤ) - 1), by linarith [Int.mul_ediv_add_emod i_int ((q : ℤ) - 1)]⟩
  have hk' : i_int = (i : ℤ) + ((q : ℤ) - 1) * k := eq_add_of_sub_eq' hk
  have hdvd_exp : (q : ℤ) - 1 ∣ (i₁ : ℤ) - ((i₂ + i * n : ℕ) : ℤ) := by
    refine ⟨k * (n : ℤ) - (γ * ℓ + (β : ℤ)), ?_⟩; push_cast
    have hsub : (i₁ : ℤ) - ((i₂ : ℤ) + (i : ℤ) * (n : ℤ)) =
        (i₁ : ℤ) - ((i₂ : ℤ) + i_int * (n : ℤ)) + ((q : ℤ) - 1) * k * (n : ℤ) := by
      rw [hk']; ring
    rw [hsub, hcong]; ring
  have hord_ξ : orderOf ξ = q - 1 := by
    classical
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, Nat.card_eq_fintype_card, Fintype.card_units]
  have hmod : i₁ ≡ i₂ + i * n [MOD orderOf ξ] := by
    rw [hord_ξ, Nat.modEq_iff_dvd, ← Int.dvd_neg]
    push_cast [Int.ofNat_sub (by omega : 1 ≤ q)]; simpa [neg_sub] using hdvd_exp
  exact ⟨i, pow_eq_pow_of_modEq hmod (pow_orderOf_eq_one ξ)⟩

/-- Sharp coprime-free and bound-free form of Theorem 3.1: if
`Subgroup.zpowers ξ = ⊤`, `i₁ = i₂ * s`, `0 < n`, `Nat.gcd n (Fintype.card F - 1) = m`, and
`(m : ℤ) ∣ Int.gcd ((i₂ : ℤ) * ((s : ℤ) - 1)) ((Fintype.card F : ℤ) - 1)`, then the families of
`ξ ^ i₁`-constacyclic and `ξ ^ i₂`-constacyclic codes of length `n` over `F` are monomially
equivalent. -/
theorem monomiallyEquivalent_pow_of_dvd_gcd' {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hgen : Subgroup.zpowers ξ = ⊤) {i₁ i₂ s n m : ℕ} (hn : 0 < n) (hi : i₁ = i₂ * s)
    (hm : Nat.gcd n (Fintype.card F - 1) = m)
    (hdvd : (m : ℤ) ∣ Int.gcd ((i₂ : ℤ) * ((s : ℤ) - 1)) ((Fintype.card F : ℤ) - 1)) :
    AreConstacyclicFamiliesMonomiallyEquivalent n (ξ ^ i₁) (ξ ^ i₂) := by
  obtain ⟨i, hpow⟩ := exists_exponent_of_dvd_gcd hgen hn hi hm hdvd
  let Φ := diagPowEquiv ξ i n
  rw [areConstacyclicFamiliesMonomiallyEquivalent_def]
  refine ⟨Φ, diagPowEquiv_mem_monomialGroup ξ i n, fun C ↦ ?_⟩
  rw [isConstacyclicCode_iff, isConstacyclicCode_iff]
  constructor
  · intro hC w hw; obtain ⟨v, hv, rfl⟩ := hw
    have hinter := diagPowEquiv_constacyclicShift hn hpow v
    have hsmul : constacyclicShift F n (ξ ^ i₂) (Φ v) =
        Φ (((ξ⁻¹ ^ i : Fˣ) : F) • constacyclicShift F n (ξ ^ i₁) v) := by
      have h1 := congrArg (fun x : Fin n → F ↦ ((ξ⁻¹ ^ i : Fˣ) : F) • x) hinter
      rw [smul_smul, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one,
        one_smul, ← map_smul] at h1
      exact h1.symm
    exact ⟨_, C.smul_mem _ (hC v hv), hsmul.symm⟩
  · intro hD v hv
    have hmem : ((ξ ^ i : Fˣ) : F) • constacyclicShift F n (ξ ^ i₂) (Φ v) ∈
        C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)) :=
      Submodule.smul_mem _ _ (hD (Φ v) ⟨v, hv, rfl⟩)
    rw [← diagPowEquiv_constacyclicShift hn hpow v] at hmem
    obtain ⟨v', hv', hv'_eq⟩ := hmem; exact (Φ.injective hv'_eq.symm) ▸ hv'

/-- Theorem 3.1: let `ξ` generate `Fˣ` (`Subgroup.zpowers ξ = ⊤`), let
`i₁, i₂ ≤ Fintype.card F - 2` with `i₁ = i₂ * s`, let `0 < n` with
`Nat.Coprime n (Fintype.card F)` and `Nat.gcd n (Fintype.card F - 1) = m`. If
`(m : ℤ) ∣ Int.gcd ((i₂ : ℤ) * ((s : ℤ) - 1)) ((Fintype.card F : ℤ) - 1)`, then the families of
`ξ ^ i₁`-constacyclic and `ξ ^ i₂`-constacyclic codes of length `n` over `F` are monomially
equivalent. -/
theorem monomiallyEquivalent_pow_of_dvd_gcd {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hgen : Subgroup.zpowers ξ = ⊤) {i₁ i₂ s n m : ℕ}
    (_hi₁ : i₁ ≤ Fintype.card F - 2) (_hi₂ : i₂ ≤ Fintype.card F - 2)
    (hi : i₁ = i₂ * s) (hn : 0 < n) (_hcop : Nat.Coprime n (Fintype.card F))
    (hm : Nat.gcd n (Fintype.card F - 1) = m)
    (hdvd : (m : ℤ) ∣ Int.gcd ((i₂ : ℤ) * ((s : ℤ) - 1)) ((Fintype.card F : ℤ) - 1)) :
    AreConstacyclicFamiliesMonomiallyEquivalent n (ξ ^ i₁) (ξ ^ i₂) :=
  monomiallyEquivalent_pow_of_dvd_gcd' hgen hn hi hm hdvd

end DifferentOrder
/-! ### Corollary 3.2 (`GeneralizedAydingcd1`) and Examples over `F_5` and `F_7` -/
section GeneralizedAydin

/-- Corollary 3.2: over a finite field `F`, if
`orderOf a ∣ orderOf b` and `0 < n` satisfies `Nat.Coprime n (Fintype.card F)` and
`Nat.Coprime n (Fintype.card F - 1)`, then the families of `a`-constacyclic and `b`-constacyclic
codes of length `n` over `F` are monomially equivalent. -/
theorem monomiallyEquivalent_of_orderOf_dvd {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {a b : Fˣ} (hdvd : orderOf a ∣ orderOf b) (hn : 0 < n)
    (_hcop1 : Nat.Coprime n (Fintype.card F))
    (hcop2 : Nat.Coprime n (Fintype.card F - 1)) :
    AreConstacyclicFamiliesMonomiallyEquivalent n a b := by
  classical
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hgen : Subgroup.zpowers ξ = ⊤ := eq_top_iff.mpr fun x _ ↦ hξ x
  obtain ⟨i₂, -, hb_eq⟩ := exists_lt_card_sub_one_pow_eq hgen b
  obtain ⟨s, hs⟩ := exists_nat_pow_eq_of_orderOf_dvd hdvd
  rw [← show ξ ^ (i₂ * s) = a by rw [pow_mul, hb_eq, hs], ← hb_eq]
  exact monomiallyEquivalent_pow_of_dvd_gcd' hgen hn rfl hcop2.gcd_eq_one (one_dvd _)

/-- Primality instance for `5`, scoped to this file's concrete examples over `ZMod 5`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Primality instance for `7`, scoped to this file's concrete examples over `ZMod 7`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Unit `4` in `(ZMod 5)ˣ`. -/
def zmod5Four : (ZMod 5)ˣ := ⟨4, 4, by decide, by decide⟩
/-- Definitional unfolding of `zmod5Four`. -/
theorem zmod5Four_def : zmod5Four = ⟨4, 4, by decide, by decide⟩ := by rfl
/-- Unit `2` in `(ZMod 5)ˣ`. -/
def zmod5Two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
/-- Definitional unfolding of `zmod5Two`. -/
theorem zmod5Two_def : zmod5Two = ⟨2, 3, by decide, by decide⟩ := by rfl

/-- Example (lines 393–399): in `F_5`, `orderOf 2 = 4` and `orderOf 4 = 2`, so
`orderOf 4 ∣ orderOf 2`, and by Corollary 3.2 `4`-constacyclic and `2`-constacyclic codes of
length `n` over `ZMod 5` are monomially equivalent whenever `0 < n`, `Nat.Coprime n 5`, and
`Nat.Coprime n 4`. -/
theorem example_F5_four_two {n : ℕ} (hn : 0 < n) (hcop1 : Nat.Coprime n 5)
    (hcop2 : Nat.Coprime n 4) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) n zmod5Four zmod5Two := by
  have hord2 : orderOf zmod5Two = 4 := by
    rw [zmod5Two_def, orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hm0 ↦ ?_⟩; interval_cases m <;> decide
  have hord4 : orderOf zmod5Four = 2 := by
    rw [zmod5Four_def, orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hm0 ↦ ?_⟩; interval_cases m; decide
  exact monomiallyEquivalent_of_orderOf_dvd (by rw [hord4, hord2]; decide) hn
    (by simpa [ZMod.card] using hcop1) (by simpa [ZMod.card] using hcop2)

/-- Unit `6` in `(ZMod 7)ˣ`. -/
def zmod7Six : (ZMod 7)ˣ := ⟨6, 6, by decide, by decide⟩
/-- Definitional unfolding of `zmod7Six`. -/
theorem zmod7Six_def : zmod7Six = ⟨6, 6, by decide, by decide⟩ := by rfl
/-- Unit `5` in `(ZMod 7)ˣ`. -/
def zmod7Five : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
/-- Definitional unfolding of `zmod7Five`. -/
theorem zmod7Five_def : zmod7Five = ⟨5, 3, by decide, by decide⟩ := by rfl

/-- Example (lines 408–417): in `F_7`, `5` generates `(ZMod 7)ˣ` and `6 = 5 ^ 3`, so by
Theorem 3.1 `6`-constacyclic and `5`-constacyclic codes of length `n` over `ZMod 7` are
monomially equivalent when `0 < n`, `Nat.Coprime n 7`, and `Nat.gcd n 6 = 2` (a regime where
Corollary 3.2 does not apply since `Nat.gcd n 6 ≠ 1`). -/
theorem example_F7_six_five {n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n 7)
    (hgcd : Nat.gcd n 6 = 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Six zmod7Five := by
  have hgen : Subgroup.zpowers zmod7Five = ⊤ := by
    rw [zmod7Five_def, eq_top_iff]; intro x _
    fin_cases x <;> [exact ⟨0, by decide⟩; exact ⟨4, by decide⟩; exact ⟨5, by decide⟩;
      exact ⟨2, by decide⟩; exact ⟨1, by decide⟩; exact ⟨3, by decide⟩]
  have h6 : zmod7Six = zmod7Five ^ 3 := by rw [zmod7Six_def, zmod7Five_def]; decide
  rw [h6, ← pow_one zmod7Five]
  exact monomiallyEquivalent_pow_of_dvd_gcd hgen (i₁ := 3) (i₂ := 1) (s := 3) (m := 2)
    (by decide) (by decide) rfl hn (by simpa [ZMod.card] using hcop)
    (by simpa [ZMod.card] using hgcd) (by decide)

end GeneralizedAydin
/-! ### Theorem 2.5 (`Bierbrauer`), Example 3.5, Corollary 3.6, and L464 remark -/
section BierbrauerAndCorollaries

private lemma int_dvd_gcd_of_dvd {m a q : ℕ} (hq : 0 < q) (ha : m ∣ a) (hm : m ∣ q - 1) :
    (m : ℤ) ∣ (Int.gcd ((a : ℤ) * ((0 : ℤ) - 1)) ((q : ℤ) - 1) : ℤ) := by
  refine Int.natCast_dvd_natCast.mpr (Int.dvd_gcd ?_ ?_)
  · rw [show (a : ℤ) * ((0 : ℤ) - 1) = -(a : ℤ) by ring, dvd_neg]
    exact Int.natCast_dvd_natCast.mpr ha
  · rw [← Nat.cast_pred hq]; exact Int.natCast_dvd_natCast.mpr hm

private lemma zmod5Two_zpowers_eq_top : Subgroup.zpowers zmod5Two = ⊤ := by
  rw [zmod5Two_def, eq_top_iff]; intro x _
  fin_cases x <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩;
    exact ⟨3, by decide⟩; exact ⟨2, by decide⟩]

/-- Theorem 2.5, derived from Theorem 3.1: if
`0 < n`, `Nat.Coprime n (Fintype.card F)`, and `Nat.Coprime n (orderOf a)`, then the families of
`a`-constacyclic and cyclic (`1`-constacyclic) codes of length `n` over `F` are monomially
equivalent. -/
theorem monomiallyEquivalent_one_of_coprime_orderOf {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (hcopq : Nat.Coprime n (Fintype.card F)) {a : Fˣ}
    (hcopa : Nat.Coprime n (orderOf a)) :
    AreConstacyclicFamiliesMonomiallyEquivalent n a 1 := by
  classical
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hgen : Subgroup.zpowers ξ = ⊤ := eq_top_iff.mpr fun x _ ↦ hξ x
  have hord_ξ : orderOf ξ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨i, hi_le, ha_eq⟩ := exists_lt_card_sub_one_pow_eq hgen a
  have hcop_div : Nat.Coprime n ((Fintype.card F - 1) / Nat.gcd i (Fintype.card F - 1)) := by
    rwa [← Nat.gcd_comm (Fintype.card F - 1) i, ← hord_ξ, ← orderOf_pow, ha_eq]
  have hm_dvd_gcd : Nat.gcd n (Fintype.card F - 1) ∣ Nat.gcd i (Fintype.card F - 1) := by
    set g := Nat.gcd i (Fintype.card F - 1)
    have hm_dvd_prod : Nat.gcd n (Fintype.card F - 1) ∣ ((Fintype.card F - 1) / g) * g := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right i _)]; exact Nat.gcd_dvd_right n _
    exact (hcop_div.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left hm_dvd_prod
  have hm_z_dvd := int_dvd_gcd_of_dvd (Fintype.card_pos)
    (hm_dvd_gcd.trans (Nat.gcd_dvd_left i _)) (Nat.gcd_dvd_right n _)
  have hmain := monomiallyEquivalent_pow_of_dvd_gcd hgen (Nat.zero_le _) hi_le
    (mul_zero i).symm hn hcopq rfl hm_z_dvd
  rw [pow_zero, ha_eq] at hmain; exact hmain.symm
/-- Example 3.5: in `F_5`, for `n = 4 * k + 2` coprime to `5`, we have
`orderOf 4 = 2` and `Nat.gcd n (orderOf 4) = 2 ≠ 1` (so Theorem 2.5 does not apply), yet
Theorem 3.1 proves that `4`-constacyclic and cyclic codes of length `n` over `ZMod 5` are
monomially equivalent. -/
theorem example_F5_Bierbrauer {k : ℕ} (hcop : Nat.Coprime (4 * k + 2) 5) :
    Nat.gcd (4 * k + 2) (orderOf zmod5Four) = 2 ∧
      AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) (4 * k + 2) zmod5Four 1 := by
  have hord4 : orderOf zmod5Four = 2 := by
    rw [zmod5Four_def, orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hm0 ↦ ?_⟩; interval_cases m; decide
  have hgcd2 : Nat.gcd (4 * k + 2) (orderOf zmod5Four) = 2 := by
    rw [hord4, show 4 * k + 2 = 2 * (2 * k + 1) by ring, Nat.gcd_comm]; simp
  have h4 : zmod5Four = zmod5Two ^ 2 := by rw [zmod5Four_def, zmod5Two_def]; decide
  have hgcd_4 : Nat.gcd (4 * k + 2) (Fintype.card (ZMod 5) - 1) = 2 := by
    rw [ZMod.card, show (5 : ℕ) - 1 = 4 by rfl, show 4 * k + 2 = 2 * (2 * k + 1) by ring,
      show (4 : ℕ) = 2 * 2 by rfl, Nat.gcd_mul_left]
    rw [(by simp [Nat.coprime_two_right] : Nat.Coprime (2 * k + 1) 2).gcd_eq_one, mul_one]
  have hmain := monomiallyEquivalent_pow_of_dvd_gcd (F := ZMod 5) zmod5Two_zpowers_eq_top
    (i₁ := 0) (i₂ := 2) (s := 0) (n := 4 * k + 2) (m := 2)
    (by decide) (by decide) rfl (by omega)
    (by simpa [ZMod.card] using hcop) hgcd_4 (by decide)
  rw [pow_zero, ← h4] at hmain; exact ⟨hgcd2, hmain.symm⟩

/-- Corollary 3.6: if `0 < n`, `Nat.Coprime n (Fintype.card F)`,
`Nat.gcd n (Fintype.card F - 1) = m`, and `0 < r`, then the families of `ξ ^ (m * r)`-constacyclic
and cyclic (`1`-constacyclic) codes of length `n` over `F` are monomially equivalent. -/
theorem monomiallyEquivalent_pow_mul_one {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hgen : Subgroup.zpowers ξ = ⊤) {n m r : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime n (Fintype.card F)) (hm : Nat.gcd n (Fintype.card F - 1) = m)
    (_hr : 0 < r) :
    AreConstacyclicFamiliesMonomiallyEquivalent n (ξ ^ (m * r)) 1 := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hord_ξ : orderOf ξ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, Nat.card_eq_fintype_card, Fintype.card_units]
  set i₂ : ℕ := (m * r) % (Fintype.card F - 1)
  have hi₂_le : i₂ ≤ Fintype.card F - 2 := by
    have hlt := Nat.mod_lt (m * r) (by omega : 0 < Fintype.card F - 1); omega
  have hpow_eq : ξ ^ i₂ = ξ ^ (m * r) := by simpa [i₂, hord_ξ] using pow_mod_orderOf ξ (m * r)
  have hm_dvd_q1 : m ∣ Fintype.card F - 1 := hm ▸ Nat.gcd_dvd_right n (Fintype.card F - 1)
  have hm_dvd_i₂ : m ∣ i₂ := by
    have hsum : m ∣ i₂ + (Fintype.card F - 1) * (m * r / (Fintype.card F - 1)) := by
      rw [mul_comm (Fintype.card F - 1) _, Nat.mod_add_div']; exact dvd_mul_right m r
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hm_dvd_q1 _)).mp hsum
  have hmain := monomiallyEquivalent_pow_of_dvd_gcd hgen (Nat.zero_le _) hi₂_le
    (mul_zero i₂).symm hn hcop hm (int_dvd_gcd_of_dvd (Fintype.card_pos) hm_dvd_i₂ hm_dvd_q1)
  rw [pow_zero, hpow_eq] at hmain; exact hmain.symm

/-- Remark following Corollary 3.6 (line 464): when additionally `Nat.Coprime r m` and
`m ^ 2 ∣ Fintype.card F - 1` (with `Subgroup.zpowers ξ = ⊤` and
`Nat.gcd n (Fintype.card F - 1) = m`), `m` divides `Nat.gcd n (orderOf (ξ ^ (m * r)))`; in
particular, if `1 < m`, Theorem 2.5 cannot be applied to
`ξ ^ (m * r)`. -/
theorem dvd_gcd_orderOf_pow_mul_remark {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hgen : Subgroup.zpowers ξ = ⊤) {n m r : ℕ} (hn : 0 < n)
    (hm : Nat.gcd n (Fintype.card F - 1) = m) (hcop_rm : Nat.Coprime r m)
    (hm2 : m ^ 2 ∣ Fintype.card F - 1) :
    m ∣ Nat.gcd n (orderOf (ξ ^ (m * r))) ∧
      (1 < m → ¬ Nat.Coprime n (orderOf (ξ ^ (m * r)))) := by
  classical
  have hord_ξ : orderOf ξ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, Nat.card_eq_fintype_card, Fintype.card_units]
  have hm_pos : 0 < m := hm ▸ Nat.gcd_pos_of_pos_left (Fintype.card F - 1) hn
  have hm_dvd_ord : m ∣ orderOf (ξ ^ (m * r)) := by
    rw [orderOf_pow, hord_ξ]; obtain ⟨k, hk⟩ := hm2
    rw [hk, sq, mul_assoc, Nat.gcd_mul_left,
      Nat.mul_div_mul_left (m * k) (Nat.gcd (m * k) r) hm_pos]
    have hcop_gcd : Nat.Coprime m (Nat.gcd (m * k) r) :=
      hcop_rm.symm.of_dvd_right (Nat.gcd_dvd_right (m * k) r)
    have hm_dvd_mul : m ∣ Nat.gcd (m * k) r * ((m * k) / Nat.gcd (m * k) r) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (m * k) r)]; exact dvd_mul_right m k
    exact hcop_gcd.dvd_of_dvd_mul_left hm_dvd_mul
  have hm_dvd_gcd : m ∣ Nat.gcd n (orderOf (ξ ^ (m * r))) :=
    Nat.dvd_gcd (hm ▸ Nat.gcd_dvd_left n (Fintype.card F - 1)) hm_dvd_ord
  refine ⟨hm_dvd_gcd, fun hm1 hcop ↦ ?_⟩
  exact absurd (Nat.le_of_dvd Nat.one_pos (hcop.gcd_eq_one ▸ hm_dvd_gcd)) (not_le_of_gt hm1)

end BierbrauerAndCorollaries
end Papers.arxiv_2403_04600
