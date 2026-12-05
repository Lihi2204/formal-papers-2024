module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Emanuele Frontoni,
   Marco Arnesano, Kateryna Kuznetsova, "Efficient Zero-Knowledge Proofs for Set Membership in
   Blockchain-Based Sensor Networks: A Novel OR-Aggregation Approach", arXiv:2410.09169,
   https://arxiv.org/abs/2410.09169, DOI: https://doi.org/10.3390/jsan13060078. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09169.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (RSA Variant): OR-Aggregation Protocol and Refutation of Theorem 3 (`arXiv:2410.09169`)

Formalization of the RSA-based OR-aggregation protocol specified in Section 4.1–4.3
(`paper.md:241-305`) and formal refutation of Theorem 3
(RSA variant, `paper.md:308-315`).

Four independent mathematical obstructions break the RSA variant of Section 4.2–4.4:

1. **Non-cyclicity of `(ZMod (p * q))ˣ` (`theorem_rsa_units_not_cyclic_of_odd_primes`)**:
   Section 4.2–4.3 instructs Setup to "Choose a generator `g` of `ℤ_N*`" (`paper.md:253, 268`) for
   an RSA modulus `N = p * q`. However, for *every* pair of distinct odd primes `p ≠ q`,
   `(ZMod (p * q))ˣ` is never cyclic (every element has order dividing `lcm (p - 1) (q - 1) ≤
   φ(N) / 2 < φ(N)`), so no generator of `ℤ_N*` exists.
2. **Completeness fails (`theorem_3_rsa_completeness_false`,
   `theorem_3_rsa_completeness_false_pair`)**: even relaxing "generator" to any unit
   `g : (ZMod N)ˣ` with `g ≠ 1`, Setup computes `y = ∏ x ∈ S, g ^ x = g ^ (∑ x ∈ S, x)`,
   whereas an honest prover holding `x ∈ S` produces `g ^ t = a * (g ^ x) ^ c`. Thus
   verification `g ^ t = a * y ^ c` fails whenever `(g ^ x) ^ c ≠ y ^ c` (e.g. `S = {0, 1}` at
   `c = 1` for every `g ≠ 1`, or `S = {1, 2}` where both elements fail whenever `g ^ 2 ≠ 1`).
3. **Soundness and extraction fail (`theorem_3_rsa_nonmember_forgery`,
   `theorem_3_rsa_extractor_diff_not_unit`,
   `theorem_2_rsa_multiplicative_commitment_impossibility`)**: whenever `∑ s ∈ S, s ∉ S` (e.g.
   `S = {1, 2}`, sum `3 ∉ S`), the non-member `x* = ∑ s ∈ S, s` passes verification for every
   challenge `c` with probability 1; the paper's extraction formula `(t - t') * (c - c')⁻¹ mod
   φ(N)` (`paper.md:313`) has no modular inverse whenever `c - c'` is even (and `4 ∣ φ(p * q)`
   for all distinct odd primes `p, q`), while the RSA exponents `(e, d)` never even enter the
   protocol; and disjoint sets `{1, 2}` and `{3}` (or `{1, 4}` and `{2, 3}`) produce identical
   commitments `rsaSetup desc g S`.
4. **Special HVZK fails (`theorem_3_rsa_specialHVZK_false`)**: whenever some `x ∈ S` satisfies
   `g ^ x ≠ rsaSetup desc g S`, *no* simulator satisfies `SpecialHVZK` for `rsaOrAggProtocol`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `rsaSetup`: aggregated RSA public parameter `y = ∏ x ∈ S, g ^ x` in `(ZMod N)ˣ`.
- `rsaSetMembershipRel`: set-membership witness relation `x ∈ S ∧ y = rsaSetup desc g S`.
- `rsaOrAggProtocol`: exact Section 4.3 RSA protocol as a `SigmaProtocol`.

## Main results

- `theorem_rsa_units_not_cyclic_of_odd_primes`: `(ZMod (p * q))ˣ` is not cyclic for distinct odd
  primes `p, q`.
- `rsaOrAgg_honest_accepts_iff`: exact acceptance criterion `(g ^ x) ^ c.val = y ^ c.val`.
- `theorem_3_rsa_completeness_false`, `theorem_3_rsa_completeness_false_pair`: refutations of
  Theorem 3(1a).
- `theorem_3_rsa_nonmember_forgery`, `theorem_3_rsa_extractor_diff_not_unit`: refutations of
  Theorem 3(2a).
- `theorem_3_rsa_specialHVZK_false`: refutation of Theorem 3(3a) against every simulator.
- `theorem_2_rsa_multiplicative_commitment_impossibility`: collision impossibility for `rsaSetup`.
-/

public section

namespace Papers.arxiv_2410_09169

open Cslib.Crypto.Protocols
open Cslib.Probability

/-! ### Setup Obstruction: Non-Cyclicity of `(ZMod (p * q))ˣ` for Distinct Odd Primes -/

private theorem zmod_units_pow_lcm_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (u : (ZMod (p * q))ˣ) : u ^ Nat.lcm (p - 1) (q - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hp_dvd : p - 1 ∣ Nat.lcm (p - 1) (q - 1) := Nat.dvd_lcm_left _ _
  have hq_dvd : q - 1 ∣ Nat.lcm (p - 1) (q - 1) := Nat.dvd_lcm_right _ _
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply (ZMod.chineseRemainder hcop).injective
  rw [map_pow, map_one]
  ext
  · change ((ZMod.chineseRemainder hcop (u : ZMod (p * q))).1) ^ Nat.lcm (p - 1) (q - 1) = 1
    have hu_unit : IsUnit ((ZMod.chineseRemainder hcop (u : ZMod (p * q))).1) :=
      u.isUnit.map ((RingHom.fst (ZMod p) (ZMod q)).comp (ZMod.chineseRemainder hcop).toRingHom)
    obtain ⟨k, hk⟩ := hp_dvd
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hu_unit.ne_zero, one_pow]
  · change ((ZMod.chineseRemainder hcop (u : ZMod (p * q))).2) ^ Nat.lcm (p - 1) (q - 1) = 1
    have hu_unit : IsUnit ((ZMod.chineseRemainder hcop (u : ZMod (p * q))).2) :=
      u.isUnit.map ((RingHom.snd (ZMod p) (ZMod q)).comp (ZMod.chineseRemainder hcop).toRingHom)
    obtain ⟨k, hk⟩ := hq_dvd
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hu_unit.ne_zero, one_pow]

/-- **RSA Setup obstruction (`paper.md:253, 268`)**: for any two distinct odd primes `p` and `q`,
the unit group `(ZMod (p * q))ˣ` is *not* cyclic; hence no generator `g` of `ℤ_N*` exists. -/
theorem theorem_rsa_units_not_cyclic_of_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    ¬ IsCyclic (ZMod (p * q))ˣ := by
  intro hcyc
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord_card : orderOf g = Fintype.card (ZMod (p * q))ˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcard : Fintype.card (ZMod (p * q))ˣ = (p - 1) * (q - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_mul hcop, Nat.totient_prime hp,
      Nat.totient_prime hq]
  have hpow : g ^ Nat.lcm (p - 1) (q - 1) = 1 := zmod_units_pow_lcm_eq_one hp hq hpq g
  have hord_dvd : orderOf g ∣ Nat.lcm (p - 1) (q - 1) := orderOf_dvd_of_pow_eq_one hpow
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hlcm_pos : 0 < Nat.lcm (p - 1) (q - 1) := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hp_pos.ne'
    hq_pos.ne')
  have hord_le : orderOf g ≤ Nat.lcm (p - 1) (q - 1) := Nat.le_of_dvd hlcm_pos hord_dvd
  have hp_even : 2 ∣ p - 1 := by
    have hodd := hp.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hq_even : 2 ∣ q - 1 := by
    have hodd := hq.odd_of_ne_two hq2
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hgcd_even : 2 ∣ Nat.gcd (p - 1) (q - 1) := Nat.dvd_gcd hp_even hq_even
  have hgcd_pos : 0 < Nat.gcd (p - 1) (q - 1) := Nat.gcd_pos_of_pos_left _ hp_pos
  have hgcd_ge : 2 ≤ Nat.gcd (p - 1) (q - 1) := Nat.le_of_dvd hgcd_pos hgcd_even
  have hmul := Nat.gcd_mul_lcm (p - 1) (q - 1)
  have hlcm_lt : Nat.lcm (p - 1) (q - 1) < (p - 1) * (q - 1) := by nlinarith
  omega

/-! ### Exact Section 4.3 RSA OR-Aggregation Protocol -/

section RSADefinitions

/-- Euler's totient of an RSA modulus `N = p * q` equals `(p - 1) * (q - 1)`. -/
theorem rsaDesc_totient_eq_natTotient (desc : RSADesc) :
    desc.totient = Nat.totient desc.modulus := by
  have hcop : Nat.Coprime desc.p desc.q :=
    (Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]

/-- Euler's theorem in `(ZMod N)ˣ`: every unit `u` satisfies `u ^ φ(N) = 1`. -/
theorem rsaDesc_unit_pow_totient (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    u ^ desc.totient = 1 := by
  have hcard : Fintype.card (ZMod desc.modulus)ˣ = desc.totient := by
    rw [ZMod.card_units_eq_totient, rsaDesc_totient_eq_natTotient]
  rw [← hcard]
  exact pow_card_eq_one

private lemma rsaDesc_unit_pow_val_natCast (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) (k : ℕ) :
    u ^ ((k : ZMod desc.totient).val) = u ^ k := by
  have : NeZero desc.totient := ⟨(lt_trans Nat.zero_lt_one desc.totient_gt_one).ne'⟩
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div k desc.totient]
  rw [pow_add, pow_mul, rsaDesc_unit_pow_totient desc u, one_pow, mul_one]

/-- RSA OR-aggregation Setup (`paper.md:253, 265-270`): for RSA parameters `desc`, base unit
`g : (ZMod N)ˣ`, and finite set `S : Finset ℕ`, computes `y = ∏ x ∈ S, g ^ x` in `(ZMod N)ˣ`. -/
def rsaSetup (desc : RSADesc) (g : (ZMod desc.modulus)ˣ) (S : Finset ℕ) :
    (ZMod desc.modulus)ˣ :=
  ∏ x ∈ S, g ^ x

/-- The aggregated RSA commitment equals `g ^ (∑ x ∈ S, x)` in `(ZMod N)ˣ`. -/
theorem rsaSetup_eq_pow_sum (desc : RSADesc) (g : (ZMod desc.modulus)ˣ) (S : Finset ℕ) :
    rsaSetup desc g S = g ^ (∑ x ∈ S, x) := by
  rw [rsaSetup, Finset.prod_pow_eq_pow_sum]

/-- The set-membership witness relation for the Section 4.3 RSA protocol on a set `S`:
`x` is a valid witness for `y` iff `x ∈ S` and `y = rsaSetup desc g S`. -/
def rsaSetMembershipRel (desc : RSADesc) (g : (ZMod desc.modulus)ˣ) (S : Finset ℕ)
    (x : ℕ) (y : (ZMod desc.modulus)ˣ) : Prop :=
  x ∈ S ∧ y = rsaSetup desc g S

/-- Characterization of `rsaSetMembershipRel`. -/
theorem rsaSetMembershipRel_iff (desc : RSADesc) (g : (ZMod desc.modulus)ˣ) (S : Finset ℕ)
    (x : ℕ) (y : (ZMod desc.modulus)ˣ) :
    rsaSetMembershipRel desc g S x y ↔ x ∈ S ∧ y = rsaSetup desc g S :=
  Iff.rfl

/-- The Section 4.3 RSA-based OR-aggregation protocol (`paper.md:281-300`):
samples uniform `r ∈ (ZMod N)ˣ`, commits `a = g ^ r mod N`, receives challenge `c : ZMod φ(N)`,
responds `t = r + c * x mod φ(N)`, and verifies `g ^ t = a * y ^ c` in `(ZMod N)ˣ`. -/
noncomputable def rsaOrAggProtocol (desc : RSADesc) (g : (ZMod desc.modulus)ˣ) :
    SigmaProtocol ℕ (ZMod desc.modulus)ˣ (ZMod desc.modulus)ˣ
      (ZMod desc.totient) (ZMod desc.totient) where
  State := (ZMod desc.modulus)ˣ
  commit _ _ :=
    (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map fun r : (ZMod desc.modulus)ˣ ↦
      (g ^ r.val.val, r)
  respond x _ r c := (r.val.val : ZMod desc.totient) + c * (x : ZMod desc.totient)
  verify y a c t := decide (g ^ t.val = a * y ^ c.val)

/-- Acceptance characterization of `rsaOrAggProtocol` (`paper.md:300`): `g ^ t = a * y ^ c`. -/
theorem rsaOrAggProtocol_accepts_iff (desc : RSADesc) (g : (ZMod desc.modulus)ˣ)
    {y a : (ZMod desc.modulus)ˣ} {c t : ZMod desc.totient} :
    (rsaOrAggProtocol desc g).Accepts y a c t ↔ g ^ t.val = a * y ^ c.val := by
  simp only [SigmaProtocol.Accepts, rsaOrAggProtocol, decide_eq_true_eq]

/-- Honest transcript distribution of `rsaOrAggProtocol` (`paper.md:283-286`). -/
theorem rsaOrAggProtocol_transcript (desc : RSADesc) (g : (ZMod desc.modulus)ˣ)
    (x : ℕ) (y : (ZMod desc.modulus)ˣ) (c : ZMod desc.totient) :
    (rsaOrAggProtocol desc g).transcript x y c =
      (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map fun r : (ZMod desc.modulus)ˣ ↦
        (g ^ r.val.val, (r.val.val : ZMod desc.totient) + c * (x : ZMod desc.totient)) := by
  simp only [SigmaProtocol.transcript, rsaOrAggProtocol, PMF.map_comp]
  rfl

/-- Exact acceptance criterion for an honest Section 4.3 RSA prover (`paper.md:281-300`):
for any `x : ℕ`, `r : (ZMod N)ˣ`, and `c : ZMod φ(N)`, the honest transcript accepts for
`y = rsaSetup desc g S` iff `(g ^ x) ^ c.val = y ^ c.val`. -/
theorem rsaOrAgg_honest_accepts_iff (desc : RSADesc) (g : (ZMod desc.modulus)ˣ)
    (S : Finset ℕ) (x : ℕ) (r : (ZMod desc.modulus)ˣ) (c : ZMod desc.totient) :
    (rsaOrAggProtocol desc g).Accepts (rsaSetup desc g S)
        (g ^ r.val.val) c
        ((r.val.val : ZMod desc.totient) + c * (x : ZMod desc.totient)) ↔
      (g ^ x) ^ c.val = (rsaSetup desc g S) ^ c.val := by
  have : NeZero desc.totient := ⟨(lt_trans Nat.zero_lt_one desc.totient_gt_one).ne'⟩
  rw [rsaOrAggProtocol_accepts_iff]
  have hcast :
      ((r.val.val : ZMod desc.totient) + c * (x : ZMod desc.totient)) =
        ((r.val.val + c.val * x : ℕ) : ZMod desc.totient) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, rsaDesc_unit_pow_val_natCast desc g, pow_add, mul_comm c.val x, pow_mul]
  exact mul_right_inj (g ^ r.val.val)

/-! ### Refutations of Theorem 3 (RSA Variant, `paper.md:308-315`) -/

/-- **Refutation of Theorem 3(1a) (RSA Completeness)** (`paper.md:308, 312`):
whenever `S : Finset ℕ` contains an element `x ∈ S` with `g ^ x ≠ rsaSetup desc g S`, the
Section 4.3 RSA protocol is *not* complete for `rsaSetMembershipRel desc g S`. -/
theorem theorem_3_rsa_completeness_false (desc : RSADesc) (g : (ZMod desc.modulus)ˣ)
    {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (hne : g ^ x ≠ rsaSetup desc g S) :
    ¬ (rsaOrAggProtocol desc g).Complete (rsaSetMembershipRel desc g S) := by
  have : NeZero desc.totient := ⟨(lt_trans Nat.zero_lt_one desc.totient_gt_one).ne'⟩
  have : Fact (1 < desc.totient) := ⟨desc.totient_gt_one⟩
  intro hcomp
  have hmem : (g ^ (1 : (ZMod desc.modulus)ˣ).val.val,
      ((1 : (ZMod desc.modulus)ˣ).val.val : ZMod desc.totient) +
        (1 : ZMod desc.totient) * (x : ZMod desc.totient)) ∈
      ((rsaOrAggProtocol desc g).transcript x (rsaSetup desc g S) 1).support := by
    rw [rsaOrAggProtocol_transcript, PMF.mem_support_map_iff]
    exact ⟨1, by simp, rfl⟩
  have hacc := hcomp x (rsaSetup desc g S) ⟨hx, rfl⟩ 1 _ hmem
  rw [rsaOrAgg_honest_accepts_iff, ZMod.val_one, pow_one, pow_one] at hacc
  exact hne hacc

/-- **Refutation of Theorem 3(1a) on `S = {0, 1}` for every nontrivial unit `g ≠ 1`**:
for *every* RSA key `desc` and *every* nontrivial base unit `g ≠ 1`, completeness fails on
`S = {0, 1}`. -/
theorem theorem_3_rsa_completeness_false_pair (desc : RSADesc) {g : (ZMod desc.modulus)ˣ}
    (hg : g ≠ 1) :
    ¬ (rsaOrAggProtocol desc g).Complete (rsaSetMembershipRel desc g {0, 1}) := by
  refine theorem_3_rsa_completeness_false desc g (Finset.mem_insert_self 0 {1}) ?_
  rw [rsaSetup_eq_pow_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simpa using hg.symm

/-- **Refutation of Theorem 3(2a) (RSA Soundness — deterministic non-member forgery)**
(`paper.md:308, 313`): whenever `∑ s ∈ S, s ∉ S` (in particular for `S = {1, 2}` where `3 ∉ S`),
running the Section 4.3 RSA prover with `x* = ∑ s ∈ S, s ∉ S` produces accepting transcripts for
*every* challenge `c` with probability 1. -/
theorem theorem_3_rsa_nonmember_forgery (desc : RSADesc) (g : (ZMod desc.modulus)ˣ)
    {S : Finset ℕ} (hsum : (∑ s ∈ S, s) ∉ S) :
    let xStar : ℕ := ∑ s ∈ S, s
    xStar ∉ S ∧
      ∀ c : ZMod desc.totient,
        ∀ tz ∈ ((rsaOrAggProtocol desc g).transcript xStar (rsaSetup desc g S) c).support,
          (rsaOrAggProtocol desc g).Accepts (rsaSetup desc g S) tz.1 c tz.2 := by
  refine ⟨hsum, fun c tz htz ↦ ?_⟩
  rw [rsaOrAggProtocol_transcript, PMF.mem_support_map_iff] at htz
  obtain ⟨r, -, rfl⟩ := htz
  rw [rsaOrAgg_honest_accepts_iff, rsaSetup_eq_pow_sum]

/-- **Refutation of Theorem 3(2a) (non-invertibility of `c - c'` in `ZMod φ(N)`)**
(`paper.md:313`): for *every* RSA key `desc` with odd prime factors `p ≠ 2, q ≠ 2`, `4 ∣ φ(N)`,
so `c - c'` is *not* a unit in `ZMod φ(N)` whenever `2 ∣ (c - c').val` (for example `c = 2`,
`c' = 0` satisfy `c ≠ c'` yet `¬ IsUnit (c - c')`). Thus the paper's stated RSA extraction
formula `(t - t') * (c - c')⁻¹ mod φ(N)` fails to exist for distinct challenges of equal parity.
-/
theorem theorem_3_rsa_extractor_diff_not_unit (desc : RSADesc)
    (hp2 : desc.p ≠ 2) (hq2 : desc.q ≠ 2) :
    4 ∣ desc.totient ∧
      (2 : ZMod desc.totient) ≠ 0 ∧
      ¬ IsUnit ((2 : ZMod desc.totient) - 0) := by
  have hp_even : 2 ∣ desc.p - 1 := by
    obtain ⟨k, hk⟩ := desc.hp.odd_of_ne_two hp2
    exact ⟨k, by omega⟩
  have hq_even : 2 ∣ desc.q - 1 := by
    obtain ⟨k, hk⟩ := desc.hq.odd_of_ne_two hq2
    exact ⟨k, by omega⟩
  have h4 : 4 ∣ desc.totient := by
    obtain ⟨a, ha⟩ := hp_even
    obtain ⟨b, hb⟩ := hq_even
    refine ⟨a * b, ?_⟩
    change (desc.p - 1) * (desc.q - 1) = 4 * (a * b)
    rw [ha, hb]
    ring
  have htot_ge : 4 ≤ desc.totient := by
    have hpos : 0 < desc.totient := lt_trans Nat.zero_lt_one desc.totient_gt_one
    exact Nat.le_of_dvd hpos h4
  have h2ne0 : (2 : ZMod desc.totient) ≠ 0 := by
    intro h
    have hdvd : desc.totient ∣ 2 := (ZMod.natCast_eq_zero_iff 2 desc.totient).mp h
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  refine ⟨h4, h2ne0, ?_⟩
  rw [sub_zero]
  intro hunit
  have hcop : Nat.Coprime 2 desc.totient := by
    have : NeZero desc.totient := ⟨by omega⟩
    exact (ZMod.isUnit_iff_coprime 2 desc.totient).mp hunit
  have h2dvd : 2 ∣ desc.totient := dvd_trans (by decide : 2 ∣ 4) h4
  have h2dvd1 : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl h2dvd
  omega

/-- **Refutation of Theorem 3(3a) (RSA Special HVZK fails for EVERY simulator)**
(`paper.md:308, 314`): whenever `x ∈ S` satisfies `g ^ x ≠ rsaSetup desc g S`, *no* simulator
`sim` can satisfy `SpecialHVZK` for `rsaOrAggProtocol desc g` and `rsaSetMembershipRel desc g S`.
-/
theorem theorem_3_rsa_specialHVZK_false (desc : RSADesc) (g : (ZMod desc.modulus)ˣ)
    {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (hne : g ^ x ≠ rsaSetup desc g S)
    (sim : (ZMod desc.modulus)ˣ → ZMod desc.totient →
      PMF ((ZMod desc.modulus)ˣ × ZMod desc.totient)) :
    ¬ (rsaOrAggProtocol desc g).SpecialHVZK (rsaSetMembershipRel desc g S) sim := by
  intro hzk
  have hcomp : (rsaOrAggProtocol desc g).Complete (rsaSetMembershipRel desc g S) := by
    intro w y hwy c tz htz
    rw [← hzk.transcript_eq w y hwy c] at htz
    exact hzk.accepts y c tz htz
  exact theorem_3_rsa_completeness_false desc g hx hne hcomp

/-! ### Collision Impossibility for Multiplicative RSA Commitments -/

/-- **Multiplicative RSA commitment collision on disjoint nonempty sets**:
the disjoint sets `S₁ = {1, 2}` and `S₂ = {3}` (and equal-size disjoint sets `{1, 4}` and
`{2, 3}`) produce identical RSA aggregated commitments `rsaSetup desc g S₁ = rsaSetup desc g S₂`,
so *no* set membership proof system using `setup = rsaSetup desc g` can be simultaneously
complete and non-member sound. -/
theorem theorem_2_rsa_multiplicative_commitment_impossibility {Proof : Type*}
    (desc : RSADesc) (g : (ZMod desc.modulus)ˣ)
    (sys : SetMembershipProofSystem ℕ (ZMod desc.modulus)ˣ Proof)
    (hsetup_fn : sys.setup = rsaSetup desc g) :
    ¬ (sys.Complete ∧ ∀ S : Finset ℕ, S.Nonempty → sys.SoundAgainstProveOn S) := by
  rintro ⟨hcomp, hsound⟩
  let S₁ : Finset ℕ := {1, 2}
  let S₂ : Finset ℕ := {3}
  have hcol : sys.setup S₁ = sys.setup S₂ := by
    rw [hsetup_fn, rsaSetup_eq_pow_sum, rsaSetup_eq_pow_sum]
    simp only [S₁, S₂, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]
  have h3not : (3 : ℕ) ∉ S₁ := by decide
  exact sys.not_soundAgainstProveOn_of_setup_eq hcol (Finset.mem_singleton_self 3) h3not
    (hcomp.on S₂) (hsound S₁ (Finset.insert_nonempty 1 {2}))

end RSADefinitions

end Papers.arxiv_2410_09169
