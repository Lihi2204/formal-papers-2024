module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Adrián Lizama-Pérez, "Introducing a
   Novel Quantum-Resistant Secret Key Establishment Method", arXiv:2403.00992 (v1),
   https://arxiv.org/abs/2403.00992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00992.ModularPrelims
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.FieldTheory.Finite.Basic

/-!
# Perfect Forward Secrecy Key Renewal and Factorization Bounds

This module formalizes the Perfect Forward Secrecy (PFS) key-renewal operation and key-recovery
multiplicity analysis over prime fields `ZMod p` from Luis Adrián Lizama-Pérez
(`arXiv:2403.00992v1`), together with counterexamples and sharp repairs for three mathematical
discrepancies in the source presentation.

## Main declarations

* `pfsRenewKey`, `pfsRenewKey_def`, `pfsRenewKey_ne_zero`, `pfsRenewKey_eq_modPow`,
  `pfsRenewKey_eq_iff`: key-renewal map `g ^ k₀.val * g ^ k₁.val` in `ZMod p`, non-vanishing for
  primitive roots, relation to `modPow`, and equivalence with `g ^ k₁.val = k_ab * (g ^ k₀.val)⁻¹`.
* `erratum_zero_not_unit_zmod`, `erratum_zero_not_unit_zmod7`: counterexamples showing `0` is not
  a unit in `ZMod p` for prime `p` (and concretely in `ZMod 7`).
* `erratum_pfs_zero_key_unachievable`: proof that `k_ab = 0` admits no key-renewal solution
  `pfsRenewKey g k₀ k₁ = 0` when `g` is a primitive root modulo a prime `p`.
* `erratum_pfs_strict_ico_card`, `erratum_pfs_strict_ico_ne`, `erratum_pfs_strict_ico_7`:
  cardinality `p - 2` of the half-open interval `Finset.Ico 1 (p - 1)` and concrete witness at
  `p = 7`.
* `existsUnique_pfs_second_key`, `existsUnique_pfs_second_key_eq`: unique existence of a canonical
  exponent `k₁` with `k₁.val < p - 1` realizing any nonzero renewed key `k_ab : ZMod p`.
* `card_pfs_unit_factorizations`: exact count `p - 1` of unit pairs `(u, v) : (ZMod p)ˣ × (ZMod p)ˣ`
  with product `k_ab ≠ 0`.
* `pfs_factorization_bij_Icc`: explicit injective enumeration of all `p - 1` key-renewal pairs
  for nonzero `k_ab` indexed by the closed interval `Finset.Icc 1 (p - 1)`.

## Source correspondence

Formalizes the Perfect Forward Secrecy key-renewal construction and security argument in
`SECRET.tex` (`arXiv:2403.00992v1`).

## Formalization notes

Three discrepancies in the Perfect Forward Secrecy discussion of `arXiv:2403.00992v1` are
documented and repaired:
1. The text states that every integer in the ring `ZMod p` is invertible; in fact `0` is not a
   unit in `ZMod p` (`erratum_zero_not_unit_zmod`), and invertibility holds instead for nonzero
   residues such as `g ^ k₀.val` when `g` is a primitive root modulo `p`.
2. The text states that for any pair `(g ^ k₀, k_ab)` in `ZMod p` there exists `g ^ k₁` solving
   the renewal congruence and that `p - 1` pairs exist; when `k_ab = 0`, no solution exists
   (`erratum_pfs_zero_key_unachievable`). Unique solvability and the `p - 1` factorization count
   hold under the sharp condition `k_ab ≠ 0` (`existsUnique_pfs_second_key`,
   `card_pfs_unit_factorizations`).
3. The text indexes the `p - 1` pairs by `1 ≤ i < p - 1`; for primes `p > 2`, the half-open
   interval `Finset.Ico 1 (p - 1)` has only `p - 2` elements (`erratum_pfs_strict_ico_ne`).
   Replacing the strict upper bound with the closed interval `Finset.Icc 1 (p - 1)` yields all
   `p - 1` distinct pairs (`pfs_factorization_bij_Icc`).
-/

@[expose] public section

namespace Papers.arxiv_2403_00992

section KeyRenewal

/-- Key-renewal operation `g ^ k₀.val * g ^ k₁.val` in `ZMod p` combining two prior secret
keys `k₀` and `k₁` with base `g`. -/
def pfsRenewKey {p : ℕ} (g : ZMod p) (k₀ k₁ : ZMod p) : ZMod p :=
  g ^ k₀.val * g ^ k₁.val

/-- Definitional unfolding of `pfsRenewKey`. -/
theorem pfsRenewKey_def {p : ℕ} (g : ZMod p) (k₀ k₁ : ZMod p) :
    pfsRenewKey g k₀ k₁ = g ^ k₀.val * g ^ k₁.val :=
  rfl

/-- When `p` is prime and `g` is a primitive root modulo `p`, every renewed key
`pfsRenewKey g k₀ k₁` is nonzero in `ZMod p`. -/
theorem pfsRenewKey_ne_zero {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (k₀ k₁ : ZMod p) :
    pfsRenewKey g k₀ k₁ ≠ 0 := by
  rw [pfsRenewKey_def]
  exact mul_ne_zero (pow_ne_zero _ (isPrimitiveRoot_ne_zero hg))
    (pow_ne_zero _ (isPrimitiveRoot_ne_zero hg))

/-- When `p` is prime and `g` is a primitive root modulo `p`, `pfsRenewKey g k₀ k₁` equals
`modPow g ((k₀.val + k₁.val : ℕ) : ZMod (p - 1))`. -/
theorem pfsRenewKey_eq_modPow {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (k₀ k₁ : ZMod p) :
    pfsRenewKey g k₀ k₁ = modPow g ((k₀.val + k₁.val : ℕ) : ZMod (p - 1)) := by
  rw [pfsRenewKey_def, modPow_natCast (isPrimitiveRoot_ne_zero hg), pow_add]

/-- For a prime `p` and primitive root `g` modulo `p`, the key-renewal equation
`pfsRenewKey g k₀ k₁ = k_ab` is equivalent to `g ^ k₁.val = k_ab * (g ^ k₀.val)⁻¹`. -/
theorem pfsRenewKey_eq_iff {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (k₀ k₁ k_ab : ZMod p) :
    pfsRenewKey g k₀ k₁ = k_ab ↔ g ^ k₁.val = k_ab * (g ^ k₀.val)⁻¹ := by
  have hgk0 : g ^ k₀.val ≠ 0 := pow_ne_zero _ (isPrimitiveRoot_ne_zero hg)
  rw [pfsRenewKey_def]
  constructor
  · intro h
    rw [← h, mul_comm (g ^ k₀.val), mul_assoc, mul_inv_cancel₀ hgk0, mul_one]
  · intro h
    rw [h, mul_left_comm, mul_inv_cancel₀ hgk0, mul_one]

end KeyRenewal

section ErrataCounterexamples

/-- For any prime `p`, `0` is not a unit in `ZMod p`, disproving the claim that every element
of the ring `ZMod p` is invertible. -/
theorem erratum_zero_not_unit_zmod (p : ℕ) [Fact p.Prime] : ¬ IsUnit (0 : ZMod p) :=
  not_isUnit_zero

/-- Concrete counterexample in `ZMod 7`: `0` is not invertible in `ZMod 7`. -/
theorem erratum_zero_not_unit_zmod7 : ¬ IsUnit (0 : ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact erratum_zero_not_unit_zmod 7

/-- For any prime `p` and primitive root `g` modulo `p`, `k_ab = 0` cannot be realized as
`pfsRenewKey g k₀ k₁`, disproving unqualified solvability for arbitrary `(g ^ k₀, k_ab)` in
`ZMod p`. -/
theorem erratum_pfs_zero_key_unachievable {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (k₀ k₁ : ZMod p) :
    pfsRenewKey g k₀ k₁ ≠ 0 :=
  pfsRenewKey_ne_zero hg k₀ k₁

/-- For any natural number `p`, the half-open natural interval `1 ≤ i < p - 1` has cardinality
`p - 2`. -/
theorem erratum_pfs_strict_ico_card (p : ℕ) :
    (Finset.Ico 1 (p - 1)).card = p - 2 := by
  rw [Nat.card_Ico, Nat.sub_sub]

/-- For any natural number `p > 2`, the half-open interval `1 ≤ i < p - 1` does not have
cardinality `p - 1`. -/
theorem erratum_pfs_strict_ico_ne {p : ℕ} (hp : 2 < p) :
    (Finset.Ico 1 (p - 1)).card ≠ p - 1 := by
  rw [erratum_pfs_strict_ico_card]
  omega

/-- Concrete witness at `p = 7`: the half-open interval `Finset.Ico 1 6` has cardinality `5`
rather than `6`. -/
theorem erratum_pfs_strict_ico_7 : (Finset.Ico 1 6).card = 5 := by
  decide

end ErrataCounterexamples

section SharpRepairs

/-- For a prime `p`, a primitive root `g` modulo `p`, any first key `k₀ : ZMod p`, and any
nonzero renewed key `k_ab : ZMod p`, there exists a unique canonical exponent `k₁ : ZMod p`
with `k₁.val < p - 1` satisfying `pfsRenewKey g k₀ k₁ = k_ab`. -/
theorem existsUnique_pfs_second_key {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (k₀ : ZMod p) {k_ab : ZMod p} (hk : k_ab ≠ 0) :
    ∃! k₁ : ZMod p, k₁.val < p - 1 ∧ pfsRenewKey g k₀ k₁ = k_ab := by
  have hgk0 : g ^ k₀.val ≠ 0 := pow_ne_zero _ (isPrimitiveRoot_ne_zero hg)
  have hy : k_ab * (g ^ k₀.val)⁻¹ ≠ 0 := mul_ne_zero hk (inv_ne_zero hgk0)
  obtain ⟨a, ha_eq, -⟩ := existsUnique_modPow_eq hg hy
  rw [modPow_def] at ha_eq
  have ha_lt_pred : a.val < p - 1 := by
    have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
    exact ZMod.val_lt a
  have ha_lt_p : a.val < p := lt_of_lt_of_le ha_lt_pred (Nat.sub_le p 1)
  refine ⟨(a.val : ZMod p), ⟨?_, ?_⟩, ?_⟩
  · rw [ZMod.val_natCast_of_lt ha_lt_p]
    exact ha_lt_pred
  · rw [pfsRenewKey_eq_iff hg, ZMod.val_natCast_of_lt ha_lt_p]
    exact ha_eq
  · rintro k₁' ⟨hk1'_lt, hk1'_eq⟩
    rw [pfsRenewKey_eq_iff hg] at hk1'_eq
    have hpow : g ^ k₁'.val = g ^ (a.val : ZMod p).val := by
      rw [ZMod.val_natCast_of_lt ha_lt_p, hk1'_eq, ha_eq]
    have hval_lt : (a.val : ZMod p).val < p - 1 := by
      rw [ZMod.val_natCast_of_lt ha_lt_p]
      exact ha_lt_pred
    exact ZMod.val_injective p (hg.pow_inj hk1'_lt hval_lt hpow)

/-- Strengthened form of `existsUnique_pfs_second_key` also recording the explicit formula
`g ^ k₁.val = k_ab * (g ^ k₀.val)⁻¹` for the second factor. -/
theorem existsUnique_pfs_second_key_eq {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (k₀ : ZMod p) {k_ab : ZMod p} (hk : k_ab ≠ 0) :
    ∃! k₁ : ZMod p, k₁.val < p - 1 ∧ pfsRenewKey g k₀ k₁ = k_ab ∧
      g ^ k₁.val = k_ab * (g ^ k₀.val)⁻¹ := by
  obtain ⟨k₁, ⟨hk1_lt, hk1_eq⟩, hk1_uniq⟩ := existsUnique_pfs_second_key hg k₀ hk
  refine ⟨k₁, ⟨hk1_lt, hk1_eq, (pfsRenewKey_eq_iff hg k₀ k₁ k_ab).1 hk1_eq⟩, ?_⟩
  rintro k₁' ⟨hk1'_lt, hk1'_eq, -⟩
  exact hk1_uniq k₁' ⟨hk1'_lt, hk1'_eq⟩

/-- For any prime `p` and nonzero `k_ab : ZMod p`, there are exactly `p - 1` ordered pairs
of units `(u, v) : (ZMod p)ˣ × (ZMod p)ˣ` satisfying `(u : ZMod p) * v = k_ab`. -/
theorem card_pfs_unit_factorizations {p : ℕ} [Fact p.Prime] {k_ab : ZMod p} (hk : k_ab ≠ 0) :
    Fintype.card {pair : (ZMod p)ˣ × (ZMod p)ˣ // (pair.1 : ZMod p) * pair.2 = k_ab} =
      p - 1 := by
  let u_ab : (ZMod p)ˣ := Units.mk0 k_ab hk
  have e :
      (ZMod p)ˣ ≃ {pair : (ZMod p)ˣ × (ZMod p)ˣ // (pair.1 : ZMod p) * pair.2 = k_ab} :=
    { toFun := fun u => ⟨(u, u⁻¹ * u_ab), by
        have h : ((u * (u⁻¹ * u_ab) : (ZMod p)ˣ) : ZMod p) = (u_ab : ZMod p) :=
          congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) (mul_inv_cancel_left u u_ab)
        rwa [Units.val_mul] at h⟩
      invFun := fun pair => pair.1.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨u, v⟩, huv⟩
        have huv_unit : u * v = u_ab := Units.ext huv
        refine Subtype.ext (Prod.ext rfl ?_)
        calc
          u⁻¹ * u_ab = u⁻¹ * (u * v) := congrArg (u⁻¹ * ·) huv_unit.symm
          _ = v := inv_mul_cancel_left u v }
  rw [← Fintype.card_congr e, ZMod.card_units]

/-- Explicit enumeration of all `p - 1` multiplicative factorizations of a nonzero key
`k_ab : ZMod p` indexed by `1 ≤ i ≤ p - 1` via `i ↦ (g ^ (i - 1), k_ab * (g ^ (i - 1))⁻¹)`. -/
theorem pfs_factorization_bij_Icc {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) {k_ab : ZMod p} (hk : k_ab ≠ 0) :
    (Finset.Icc 1 (p - 1)).card = p - 1 ∧
      Set.InjOn (fun i : ℕ => (g ^ (i - 1), k_ab * (g ^ (i - 1))⁻¹))
        (Finset.Icc 1 (p - 1)) ∧
      ∀ i ∈ Finset.Icc 1 (p - 1),
        (g ^ (i - 1)) * (k_ab * (g ^ (i - 1))⁻¹) = k_ab ∧
        (∃ k₀ k₁ : ZMod p,
          g ^ k₀.val = g ^ (i - 1) ∧ g ^ k₁.val = k_ab * (g ^ (i - 1))⁻¹) := by
  have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have hfst : g ^ (i - 1) = g ^ (j - 1) := congrArg Prod.fst hij
    have hsub : i - 1 = j - 1 := hg.pow_inj (by omega) (by omega) hfst
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hgi : g ^ (i - 1) ≠ 0 := pow_ne_zero _ (isPrimitiveRoot_ne_zero hg)
    refine ⟨by rw [mul_left_comm, mul_inv_cancel₀ hgi, mul_one], ?_⟩
    let k₀ : ZMod p := ((i - 1 : ℕ) : ZMod p)
    have hk₀ : g ^ k₀.val = g ^ (i - 1) := by
      rw [ZMod.val_natCast_of_lt (by omega)]
    obtain ⟨k₁, ⟨-, hk₁⟩, -⟩ := existsUnique_pfs_second_key hg k₀ hk
    rw [pfsRenewKey_eq_iff hg, hk₀] at hk₁
    exact ⟨k₀, k₁, hk₀, hk₁⟩

end SharpRepairs

end Papers.arxiv_2403_00992
