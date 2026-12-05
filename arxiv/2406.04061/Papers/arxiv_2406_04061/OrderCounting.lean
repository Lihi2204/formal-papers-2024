module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Víctor Dieulefait, Jorge Urróz,
   "Computing $φ(N)$ for an RSA module with a single quantum query", arXiv:2406.04061,
   https://arxiv.org/abs/2406.04061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2406_04061.Factoring

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Size
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Order Counting, Divisor Enlargement, and `gcd`-Iteration Factoring

Formalization of Lemmas 3.1–3.3, Corollaries 3.4–3.5, Remark 3.6, and Theorem 3.7
(`main.tex` L227–349) of Dieulefait and Urróz,
*Computing $\varphi(N)$ for an RSA module with a single quantum query* (`arXiv:2406.04061`),
proved unconditionally under standard Lean axioms.

## Main definitions

- `orderCount`: `N(x) = #{a ∈ (ℤ/Nℤ)ˣ : ord_N(a) = x}` (Lemma 3.1 / 3.2).
- `orderCountArith`: `orderCount N` bundled as an `ArithmeticFunction ℕ`.
- `commonPart` / `coprimePart`: canonical factorization of `n` into primes dividing `g` and
  primes coprime to `g` (Corollary 3.5 / Remark 3.6).
- `divGcdStep` / `divGcdIter` / `divGcdSeq`: the sequence `D_1 = D`,
  `D_{j+1} = D_j / (D_j, N - 1)` of Corollary 3.5 (`cor:pq`).
- `phiFromDivGcd` / `factorFromDivGcd`: polynomial-time factoring algorithm of Theorem 3.7.

## Main results

- `orderCountArith_isMultiplicative`: Lemma 3.1 (`lem:ordmultgen`).
- `gcd_lcm_eq_gcd_sub_one`: Lemma 3.3 (`main.tex` L290–294).
- `orderCount_rsa_eq`: Lemma 3.2 (`lem:ord` / `eq:orderspq`, `main.tex` L261–289).
- `orderCount_le_mul_gcd`: upper bound `N(x) ≤ x * (x, N - 1)` (`main.tex` L381–391).
- `mul_gcd_sub_one_dvd_totient`: Corollary 3.4 (`cor:biggerd`, `main.tex` L295–313).
- `divGcdSeq_stabilizes` / `divGcdSeq_limit_eq`: Corollary 3.5 (`cor:pq`) and Remark 3.6.
- `phiFromDivGcd_eq`, `factorFromDivGcd_eq`, `computableInPolyTime_factorFromDivGcd`:
  Theorem 3.7 (`main.tex` L325–349).
-/

public section

namespace Papers.arxiv_2406_04061

open Turing.MultiTapeTM

/-! ### Lemma 3.1 (`lem:ordmultgen`): Multiplicativity of `N(x)` -/

/-- The group `(ZMod N)ˣ` is finite for every `N : ℕ` (for `N = 0`, `(ZMod 0)ˣ = ℤˣ`). -/
private theorem finite_zmod_units (N : ℕ) : Finite (ZMod N)ˣ := by
  cases N with
  | zero =>
    change Finite ℤˣ
    infer_instance
  | succ n =>
    infer_instance

/-- The order-counting function `N(x) = #{a ∈ (ℤ/Nℤ)ˣ : orderOf a = x}` (`main.tex` L235). -/
noncomputable def orderCount (N x : ℕ) : ℕ :=
  Nat.card {a : (ZMod N)ˣ // orderOf a = x}

/-- Helper: `Nat.card α = 0` for any empty type `α`. -/
private theorem natCard_eq_zero_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 := by
  have : Fintype α := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-- In a finite commutative group `G`, the count of elements of order `x` is multiplicative in `x`
(`main.tex` L238–259). -/
private theorem natCard_orderOf_mul_of_coprime {G : Type*} [CommGroup G] [Finite G]
    {x₁ x₂ : ℕ} (hcop : x₁.Coprime x₂) :
    Nat.card {w : G // orderOf w = x₁ * x₂} =
      Nat.card {a : G // orderOf a = x₁} * Nat.card {b : G // orderOf b = x₂} := by
  rcases Nat.eq_zero_or_pos x₁ with rfl | hx₁
  · have h1 : IsEmpty {w : G // orderOf w = 0 * x₂} :=
      ⟨fun w ↦ (orderOf_pos w.1).ne' (by simpa using w.2)⟩
    have h2 : IsEmpty {a : G // orderOf a = 0} :=
      ⟨fun a ↦ (orderOf_pos a.1).ne' a.2⟩
    rw [natCard_eq_zero_of_isEmpty h1, natCard_eq_zero_of_isEmpty h2, zero_mul]
  rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
  · have h1 : IsEmpty {w : G // orderOf w = x₁ * 0} :=
      ⟨fun w ↦ (orderOf_pos w.1).ne' (by simpa using w.2)⟩
    have h2 : IsEmpty {b : G // orderOf b = 0} :=
      ⟨fun b ↦ (orderOf_pos b.1).ne' b.2⟩
    rw [natCard_eq_zero_of_isEmpty h1, natCard_eq_zero_of_isEmpty h2, mul_zero]
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective
    (fun p : {a : G // orderOf a = x₁} × {b : G // orderOf b = x₂} ↦
      (⟨p.1.1 * p.2.1, by
        rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all _ _), p.1.2, p.2.2]
        simpa [p.1.2, p.2.2] using hcop⟩ : {w : G // orderOf w = x₁ * x₂}))
    ⟨?_, ?_⟩).symm
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    have hmul : a₁ * b₁ = a₂ * b₂ := congrArg Subtype.val heq
    set c := a₁ * a₂⁻¹
    have hc_eq : c = b₂ * b₁⁻¹ := by
      calc
        a₁ * a₂⁻¹ = (a₁ * b₁) * (a₂⁻¹ * b₁⁻¹) := by
          rw [mul_assoc, mul_left_comm b₁ a₂⁻¹, mul_inv_cancel, mul_one]
        _ = (a₂ * b₂) * (a₂⁻¹ * b₁⁻¹) := by rw [hmul]
        _ = b₂ * b₁⁻¹ := by
          rw [mul_assoc, mul_left_comm b₂ a₂⁻¹, ← mul_assoc a₂ a₂⁻¹, mul_inv_cancel, one_mul]
    have hc₁ : orderOf c ∣ x₁ := by
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [mul_pow, inv_pow, ← ha₁, pow_orderOf_eq_one, ha₁, ← ha₂, pow_orderOf_eq_one,
        inv_one, mul_one]
    have hc₂ : orderOf c ∣ x₂ := by
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [hc_eq, mul_pow, inv_pow, ← hb₂, pow_orderOf_eq_one, hb₂, ← hb₁, pow_orderOf_eq_one,
        inv_one, mul_one]
    have hcgcd : orderOf c ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hc₁ hc₂
    have hc_ord1 : orderOf c = 1 := Nat.eq_one_of_dvd_one hcgcd
    have hc1 : c = 1 := orderOf_eq_one_iff.mp hc_ord1
    have ha_eq : a₁ = a₂ := mul_inv_eq_one.mp hc1
    have hb_eq : b₁ = b₂ := (mul_inv_eq_one.mp (hc_eq.symm.trans hc1)).symm
    ext
    · exact ha_eq
    · exact hb_eq
  · rintro ⟨w, hw⟩
    have hbez : (1 : ℤ) = (x₁ : ℤ) * Nat.gcdA x₁ x₂ + (x₂ : ℤ) * Nat.gcdB x₁ x₂ := by
      have h := Nat.gcd_eq_gcd_ab x₁ x₂
      rw [hcop.gcd_eq_one] at h
      simpa using h
    set a : G := w ^ ((x₂ : ℤ) * Nat.gcdB x₁ x₂)
    set b : G := w ^ ((x₁ : ℤ) * Nat.gcdA x₁ x₂)
    have hab : a * b = w := by
      dsimp only [a, b]
      rw [← zpow_add, add_comm, ← hbez, zpow_one]
    have ha_dvd : orderOf a ∣ x₁ := by
      refine orderOf_dvd_of_pow_eq_one ?_
      dsimp only [a]
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : (x₂ : ℤ) * Nat.gcdB x₁ x₂ * (x₁ : ℤ) = ((x₁ * x₂ : ℕ) : ℤ) * Nat.gcdB x₁ x₂ := by
        push_cast; ring
      rw [hexp, zpow_mul, zpow_natCast, ← hw, pow_orderOf_eq_one, one_zpow]
    have hb_dvd : orderOf b ∣ x₂ := by
      refine orderOf_dvd_of_pow_eq_one ?_
      dsimp only [b]
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : (x₁ : ℤ) * Nat.gcdA x₁ x₂ * (x₂ : ℤ) = ((x₁ * x₂ : ℕ) : ℤ) * Nat.gcdA x₁ x₂ := by
        push_cast; ring
      rw [hexp, zpow_mul, zpow_natCast, ← hw, pow_orderOf_eq_one, one_zpow]
    have hcop_ab : (orderOf a).Coprime (orderOf b) :=
      hcop.coprime_dvd_left ha_dvd |>.coprime_dvd_right hb_dvd
    have hprod : orderOf a * orderOf b = x₁ * x₂ := by
      rw [← Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all a b) hcop_ab, hab, hw]
    have ha_le : orderOf a ≤ x₁ := Nat.le_of_dvd hx₁ ha_dvd
    have hb_le : orderOf b ≤ x₂ := Nat.le_of_dvd hx₂ hb_dvd
    have ha_eq : orderOf a = x₁ := by nlinarith
    have hb_eq : orderOf b = x₂ := by nlinarith
    exact ⟨(⟨a, ha_eq⟩, ⟨b, hb_eq⟩), Subtype.ext hab⟩

/-- `orderCount N 0 = 0` for every `N : ℕ`. -/
@[simp]
theorem orderCount_zero (N : ℕ) : orderCount N 0 = 0 := by
  have : Finite (ZMod N)ˣ := finite_zmod_units N
  exact natCard_eq_zero_of_isEmpty ⟨fun a ↦ (orderOf_pos a.1).ne' a.2⟩

/-- `orderCount N 1 = 1` for every `N : ℕ`. -/
@[simp]
theorem orderCount_one (N : ℕ) : orderCount N 1 = 1 := by
  unfold orderCount
  have : Unique {a : (ZMod N)ˣ // orderOf a = 1} :=
    { default := ⟨1, orderOf_one⟩
      uniq := fun ⟨a, ha⟩ ↦ Subtype.ext (orderOf_eq_one_iff.mp ha) }
  exact Nat.card_unique

/-- Finset cardinality characterization of `orderCount` for `[NeZero N]`. -/
theorem orderCount_eq_card_filter (N : ℕ) [NeZero N] (x : ℕ)
    [DecidablePred fun a : (ZMod N)ˣ ↦ orderOf a = x] :
    orderCount N x = (Finset.univ.filter fun a : (ZMod N)ˣ ↦ orderOf a = x).card := by
  unfold orderCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Multiplicativity of `orderCount N` on coprime integers (`main.tex` L235–259). -/
theorem orderCount_mul_of_coprime (N : ℕ) {x₁ x₂ : ℕ} (hcop : x₁.Coprime x₂) :
    orderCount N (x₁ * x₂) = orderCount N x₁ * orderCount N x₂ := by
  have : Finite (ZMod N)ˣ := finite_zmod_units N
  exact natCard_orderOf_mul_of_coprime hcop

/-- `orderCount N` packaged as a Mathlib `ArithmeticFunction ℕ`. -/
noncomputable def orderCountArith (N : ℕ) : ArithmeticFunction ℕ where
  toFun := orderCount N
  map_zero' := orderCount_zero N

/-- Pointwise evaluation of `orderCountArith`. -/
theorem orderCountArith_apply (N x : ℕ) : orderCountArith N x = orderCount N x := by
  unfold orderCountArith
  rfl

/-- **Lemma 3.1 (`lem:ordmultgen`, `main.tex` L235–259):**
For every `N : ℕ`, `N(x) = #{a ∈ (ℤ/Nℤ)ˣ : ord_N(a) = x}` is a multiplicative arithmetic
function. -/
theorem orderCountArith_isMultiplicative (N : ℕ) : (orderCountArith N).IsMultiplicative :=
  ⟨orderCount_one N, fun hcop ↦ orderCount_mul_of_coprime N hcop⟩

/-! ### Lemma 3.3 (`main.tex` L290–294) and Corollary 3.4 (`cor:biggerd`, `main.tex` L295–313) -/

/-- **Lemma 3.3 (`main.tex` L290–294):**
Let `N = p * q` be the product of two prime numbers `p, q` and let `D ∣ lcm (p - 1) (q - 1)`.
Then `gcd D (gcd (p - 1) (q - 1)) = gcd D (N - 1)`. -/
theorem gcd_lcm_eq_gcd_sub_one {p q D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1)) :
    Nat.gcd D (Nat.gcd (p - 1) (q - 1)) = Nat.gcd D (p * q - 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  have hN1_p : p * q - 1 = (p - 1) * q + (q - 1) := by
    have h1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hp.pos hq.pos).ne'
    zify [hp1, hq1, h1]
    ring
  have hN1_q : p * q - 1 = p * (q - 1) + (p - 1) := by
    have h1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hp.pos hq.pos).ne'
    zify [hp1, hq1, h1]
    ring
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    rw [hN1_p]
    have hg : Nat.gcd D (Nat.gcd (p - 1) (q - 1)) ∣ Nat.gcd (p - 1) (q - 1) :=
      Nat.gcd_dvd_right _ _
    exact dvd_add (dvd_mul_of_dvd_left (dvd_trans hg (Nat.gcd_dvd_left _ _)) q)
      (dvd_trans hg (Nat.gcd_dvd_right _ _))
  · have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
      Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
    have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hLne hD
    have h1ne : Nat.gcd D (p * q - 1) ≠ 0 :=
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hDne)).ne'
    have h2ne : Nat.gcd D (Nat.gcd (p - 1) (q - 1)) ≠ 0 :=
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hDne)).ne'
    rw [← Nat.factorization_le_iff_dvd h1ne h2ne]
    intro l
    by_cases hl : l.Prime
    · set k := (Nat.gcd D (p * q - 1)).factorization l
      have hlk_dvd_g : l ^ k ∣ Nat.gcd D (p * q - 1) := Nat.ordProj_dvd _ l
      have hlk_D : l ^ k ∣ D := dvd_trans hlk_dvd_g (Nat.gcd_dvd_left _ _)
      have hlk_N : l ^ k ∣ p * q - 1 := dvd_trans hlk_dvd_g (Nat.gcd_dvd_right _ _)
      have hlk_lcm : l ^ k ∣ Nat.lcm (p - 1) (q - 1) := dvd_trans hlk_D hD
      have hk_le_lcm : k ≤ (Nat.lcm (p - 1) (q - 1)).factorization l :=
        (hl.pow_dvd_iff_le_factorization hLne).mp hlk_lcm
      rw [Nat.factorization_lcm (Nat.sub_pos_of_lt hp.one_lt).ne'
        (Nat.sub_pos_of_lt hq.one_lt).ne', Finsupp.sup_apply] at hk_le_lcm
      have hlk_pq : l ^ k ∣ p - 1 ∧ l ^ k ∣ q - 1 := by
        rcases le_max_iff.mp hk_le_lcm with hkp | hkq
        · have hdp : l ^ k ∣ p - 1 :=
            (hl.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hp.one_lt).ne').mpr hkp
          have hdq : l ^ k ∣ q - 1 := by
            rw [hN1_p] at hlk_N
            exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdp q)).mp hlk_N
          exact ⟨hdp, hdq⟩
        · have hdq : l ^ k ∣ q - 1 :=
            (hl.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hq.one_lt).ne').mpr hkq
          have hdp : l ^ k ∣ p - 1 := by
            rw [hN1_q] at hlk_N
            exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdq p)).mp hlk_N
          exact ⟨hdp, hdq⟩
      have hlk_rhs : l ^ k ∣ Nat.gcd D (Nat.gcd (p - 1) (q - 1)) :=
        Nat.dvd_gcd hlk_D (Nat.dvd_gcd hlk_pq.1 hlk_pq.2)
      exact (hl.pow_dvd_iff_le_factorization h2ne).mp hlk_rhs
    · simp [Nat.factorization_eq_zero_of_not_prime _ hl]

/-- **Corollary 3.4 (`cor:biggerd`, `main.tex` L295–313):**
For distinct primes `p ≠ q` and `D ∣ lcm (p - 1) (q - 1)`, we have
`D * gcd D (p * q - 1) ∣ φ(p * q)`. -/
theorem mul_gcd_sub_one_dvd_totient {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1)) :
    D * Nat.gcd D (p * q - 1) ∣ (p * q).totient := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hphi : (p * q).totient = Nat.lcm (p - 1) (q - 1) * Nat.gcd (p - 1) (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq,
      mul_comm (Nat.lcm _ _), Nat.gcd_mul_lcm]
  rw [hphi, ← gcd_lcm_eq_gcd_sub_one hp hq hD]
  exact mul_dvd_mul hD (Nat.gcd_dvd_right D (Nat.gcd (p - 1) (q - 1)))

/-! ### Lemma 3.2 (`lem:ord`, `eq:orderspq`, `main.tex` L261–289) -/

/-- Exact double-sum formula for `orderCount (p * q) x` via CRT `(ℤ/pqℤ)ˣ ≃* (ℤ/pℤ)ˣ × (ℤ/qℤ)ˣ`. -/
private theorem orderCount_rsa_eq_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : ℕ) :
    orderCount (p * q) x =
      ∑ d₁ ∈ (p - 1).divisors, ∑ d₂ ∈ (q - 1).divisors,
        if Nat.lcm d₁ d₂ = x then d₁.totient * d₂.totient else 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p * q) := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  let e : (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have hcard_p : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hcard_q : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have heq_card : orderCount (p * q) x =
      Nat.card {uv : (ZMod p)ˣ × (ZMod q)ˣ // Nat.lcm (orderOf uv.1) (orderOf uv.2) = x} := by
    unfold orderCount
    refine Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨e a, by
          have h1 : orderOf (e a) = orderOf a := MulEquiv.orderOf_eq e a
          rw [Prod.orderOf] at h1
          exact h1.trans ha⟩
        invFun := fun ⟨uv, huv⟩ ↦ ⟨e.symm uv, by
          have h1 : orderOf (e.symm uv) = orderOf uv := MulEquiv.orderOf_eq e.symm uv
          rw [Prod.orderOf] at h1
          exact h1.trans huv⟩
        left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (e.symm_apply_apply a)
        right_inv := fun ⟨uv, _⟩ ↦ Subtype.ext (e.apply_symm_apply uv) }
  rw [heq_card]
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfiber :
      (Finset.univ.filter fun uv : (ZMod p)ˣ × (ZMod q)ˣ ↦
          Nat.lcm (orderOf uv.1) (orderOf uv.2) = x).card =
        ∑ d₁ ∈ (p - 1).divisors, ∑ d₂ ∈ (q - 1).divisors,
          (Finset.univ.filter fun uv : (ZMod p)ˣ × (ZMod q)ˣ ↦
            orderOf uv.1 = d₁ ∧ orderOf uv.2 = d₂ ∧ Nat.lcm d₁ d₂ = x).card := by
    rw [← Finset.sum_product']
    have hpart :
        (Finset.univ.filter fun uv : (ZMod p)ˣ × (ZMod q)ˣ ↦
            Nat.lcm (orderOf uv.1) (orderOf uv.2) = x) =
          ((p - 1).divisors ×ˢ (q - 1).divisors).biUnion fun d ↦
            Finset.univ.filter fun uv : (ZMod p)ˣ × (ZMod q)ˣ ↦
              orderOf uv.1 = d.1 ∧ orderOf uv.2 = d.2 ∧ Nat.lcm d.1 d.2 = x := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Nat.mem_divisors]
      constructor
      · intro h
        refine ⟨(orderOf u, orderOf v), ⟨⟨?_, (Nat.sub_pos_of_lt hp.one_lt).ne'⟩,
          ⟨?_, (Nat.sub_pos_of_lt hq.one_lt).ne'⟩⟩, rfl, rfl, h⟩
        · rw [← hcard_p]; exact orderOf_dvd_card
        · rw [← hcard_q]; exact orderOf_dvd_card
      · rintro ⟨⟨d₁, d₂⟩, _, rfl, rfl, h⟩
        exact h
    rw [hpart, Finset.card_biUnion]
    intro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hu hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    apply hne
    ext
    · exact hu.1.symm.trans hv.1
    · exact hu.2.1.symm.trans hv.2.1
  rw [hfiber]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  by_cases hlcm : Nat.lcm d₁ d₂ = x
  · simp only [hlcm, ↓reduceIte]
    have hprod_filt :
        (Finset.univ.filter fun uv : (ZMod p)ˣ × (ZMod q)ˣ ↦
            orderOf uv.1 = d₁ ∧ orderOf uv.2 = d₂ ∧ True) =
          (Finset.univ.filter fun u : (ZMod p)ˣ ↦ orderOf u = d₁) ×ˢ
            (Finset.univ.filter fun v : (ZMod q)ˣ ↦ orderOf v = d₂) := by
      ext ⟨u, v⟩
      simp
    simp only [and_true] at hprod_filt ⊢
    rw [show (Finset.univ.filter fun uv : (ZMod p)ˣ × (ZMod q)ˣ ↦
        orderOf uv.1 = d₁ ∧ orderOf uv.2 = d₂) =
        (Finset.univ.filter fun u : (ZMod p)ˣ ↦ orderOf u = d₁) ×ˢ
          (Finset.univ.filter fun v : (ZMod q)ˣ ↦ orderOf v = d₂) from hprod_filt,
      Finset.card_product]
    have hd₁' : d₁ ∣ Fintype.card (ZMod p)ˣ := by
      rw [hcard_p]; exact (Nat.mem_divisors.mp hd₁).1
    have hd₂' : d₂ ∣ Fintype.card (ZMod q)ˣ := by
      rw [hcard_q]; exact (Nat.mem_divisors.mp hd₂).1
    rw [IsCyclic.card_orderOf_eq_totient hd₁', IsCyclic.card_orderOf_eq_totient hd₂']
  · simp [hlcm]

/-- Sum of `φ(l ^ j)` for `j ∈ range (k + 1)` equals `l ^ k`. -/
private theorem sum_range_totient_prime_pow {l : ℕ} (hl : l.Prime) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (l ^ j).totient = l ^ k := by
  have h := Nat.sum_totient (l ^ k)
  rw [Nat.divisors_prime_pow hl k, Finset.sum_map] at h
  simpa using h

/-- Evaluation of `orderCount (p * q) (l ^ α)` on a prime power `l ^ α ∣ lcm (p - 1) (q - 1)`
(`main.tex` L267–281). -/
private theorem orderCount_rsa_prime_pow {p q l α : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hl : l.Prime) (hα : 1 ≤ α) (hdvd : l ^ α ∣ Nat.lcm (p - 1) (q - 1)) :
    (orderCount (p * q) (l ^ α) : ℝ) =
      if α ≤ min ((p - 1).factorization l) ((q - 1).factorization l) then
        ((l ^ α).totient : ℝ) * ((l ^ α : ℕ) : ℝ) * (1 + 1 / (l : ℝ))
      else
        ((l ^ α).totient : ℝ) * ((l ^ min ((p - 1).factorization l)
          ((q - 1).factorization l) : ℕ) : ℝ) := by
  set a := (p - 1).factorization l
  set b := (q - 1).factorization l
  set m := min a b
  have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hq1_ne : q - 1 ≠ 0 := (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 := Nat.lcm_ne_zero hp1_ne hq1_ne
  have hα_le_max : α ≤ max a b := by
    have h := (hl.pow_dvd_iff_le_factorization hLne).mp hdvd
    rwa [Nat.factorization_lcm hp1_ne hq1_ne, Finsupp.sup_apply] at h
  have hsum_pow :
      orderCount (p * q) (l ^ α) =
        ∑ i ∈ Finset.range (min α a + 1), ∑ j ∈ Finset.range (min α b + 1),
          if max i j = α then (l ^ i).totient * (l ^ j).totient else 0 := by
    rw [orderCount_rsa_eq_sum hp hq hpq]
    have hpow_inj : Function.Injective (fun k : ℕ ↦ l ^ k) := Nat.pow_right_injective hl.two_le
    have hsub_p : (Finset.range (min α a + 1)).map ⟨(l ^ ·), hpow_inj⟩ ⊆ (p - 1).divisors := by
      intro d hd
      rcases Finset.mem_map.mp hd with ⟨i, hi, rfl⟩
      have hi_le : i ≤ a :=
        le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (min_le_right _ _)
      exact Nat.mem_divisors.mpr ⟨(hl.pow_dvd_iff_le_factorization hp1_ne).mpr hi_le, hp1_ne⟩
    have hsub_q : (Finset.range (min α b + 1)).map ⟨(l ^ ·), hpow_inj⟩ ⊆ (q - 1).divisors := by
      intro d hd
      rcases Finset.mem_map.mp hd with ⟨j, hj, rfl⟩
      have hj_le : j ≤ b :=
        le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (min_le_right _ _)
      exact Nat.mem_divisors.mpr ⟨(hl.pow_dvd_iff_le_factorization hq1_ne).mpr hj_le, hq1_ne⟩
    have houter :
        (∑ d₁ ∈ (p - 1).divisors, ∑ d₂ ∈ (q - 1).divisors,
            if Nat.lcm d₁ d₂ = l ^ α then d₁.totient * d₂.totient else 0) =
          ∑ d₁ ∈ (Finset.range (min α a + 1)).map ⟨(l ^ ·), hpow_inj⟩,
            ∑ d₂ ∈ (q - 1).divisors,
              if Nat.lcm d₁ d₂ = l ^ α then d₁.totient * d₂.totient else 0 := by
      symm
      refine Finset.sum_subset hsub_p fun d₁ hd₁ hnot ↦ ?_
      refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
      have hne : Nat.lcm d₁ d₂ ≠ l ^ α := by
        intro hlcm
        apply hnot
        have hd₁_dvd_pow : d₁ ∣ l ^ α := hlcm ▸ Nat.dvd_lcm_left d₁ d₂
        rcases (Nat.dvd_prime_pow hl).mp hd₁_dvd_pow with ⟨i, hi_α, rfl⟩
        have hi_a : i ≤ a :=
          (hl.pow_dvd_iff_le_factorization hp1_ne).mp (Nat.mem_divisors.mp hd₁).1
        exact Finset.mem_map.mpr
          ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hi_α hi_a)), rfl⟩
      simp only [hne, ↓reduceIte]
    rw [houter, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk]
    have hinner :
        (∑ d₂ ∈ (q - 1).divisors,
            if Nat.lcm (l ^ i) d₂ = l ^ α then (l ^ i).totient * d₂.totient else 0) =
          ∑ d₂ ∈ (Finset.range (min α b + 1)).map ⟨(l ^ ·), hpow_inj⟩,
            if Nat.lcm (l ^ i) d₂ = l ^ α then (l ^ i).totient * d₂.totient else 0 := by
      symm
      refine Finset.sum_subset hsub_q fun d₂ hd₂ hnot ↦ ?_
      have hne : Nat.lcm (l ^ i) d₂ ≠ l ^ α := by
        intro hlcm
        apply hnot
        have hd₂_dvd_pow : d₂ ∣ l ^ α := hlcm ▸ Nat.dvd_lcm_right (l ^ i) d₂
        rcases (Nat.dvd_prime_pow hl).mp hd₂_dvd_pow with ⟨j, hj_α, rfl⟩
        have hj_b : j ≤ b :=
          (hl.pow_dvd_iff_le_factorization hq1_ne).mp (Nat.mem_divisors.mp hd₂).1
        exact Finset.mem_map.mpr
          ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hj_α hj_b)), rfl⟩
      simp only [hne, ↓reduceIte]
    rw [hinner, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlcm_pow : Nat.lcm (l ^ i) (l ^ j) = l ^ max i j := by
      rcases le_total i j with h | h
      · rw [max_eq_right h, Nat.lcm_eq_right (Nat.pow_dvd_pow l h)]
      · rw [max_eq_left h, Nat.lcm_eq_left (Nat.pow_dvd_pow l h)]
    simp only [Function.Embedding.coeFn_mk, hlcm_pow, hpow_inj.eq_iff]
  rw [hsum_pow]
  by_cases hcase : α ≤ m
  · simp only [hcase, ↓reduceIte]
    have hαa : α ≤ a := le_trans hcase (min_le_left _ _)
    have hαb : α ≤ b := le_trans hcase (min_le_right _ _)
    rw [min_eq_left hαa, min_eq_left hαb]
    have hsplit :
        (∑ i ∈ Finset.range (α + 1), ∑ j ∈ Finset.range (α + 1),
            if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) =
          (l ^ α).totient * (l ^ α + l ^ (α - 1)) := by
      rw [Finset.sum_range_succ]
      have htop :
          (∑ j ∈ Finset.range (α + 1),
              if max α j = α then (l ^ α).totient * (l ^ j).totient else 0) =
            (l ^ α).totient * l ^ α := by
        have h1 :
            (∑ j ∈ Finset.range (α + 1),
                if max α j = α then (l ^ α).totient * (l ^ j).totient else 0) =
              ∑ j ∈ Finset.range (α + 1), (l ^ α).totient * (l ^ j).totient := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hm : max α j = α := max_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          simp only [hm, ↓reduceIte]
        rw [h1, ← Finset.mul_sum, sum_range_totient_prime_pow hl α]
      have hbot :
          (∑ i ∈ Finset.range α, ∑ j ∈ Finset.range (α + 1),
              if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) =
            (l ^ α).totient * l ^ (α - 1) := by
        have h1 :
            (∑ i ∈ Finset.range α, ∑ j ∈ Finset.range (α + 1),
                if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) =
              ∑ i ∈ Finset.range α, (l ^ i).totient * (l ^ α).totient := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < α := Finset.mem_range.mp hi
          have hmax_r : max i α = α := max_eq_right hi_lt.le
          rw [Finset.sum_range_succ]
          simp only [hmax_r, ↓reduceIte]
          have hzero :
              (∑ j ∈ Finset.range α,
                  if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_lt : j < α := Finset.mem_range.mp hj
            have hne : max i j ≠ α := by omega
            simp only [hne, ↓reduceIte]
          rw [hzero, zero_add]
        rw [h1, ← Finset.sum_mul, mul_comm]
        have hrange : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
        conv_lhs => rw [hrange]
        rw [sum_range_totient_prime_pow hl (α - 1), ← hrange]
      rw [htop, hbot, ← mul_add, add_comm]
    rw [hsplit]
    have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hpow_eq : (l : ℝ) ^ α + (l : ℝ) ^ (α - 1) = (l : ℝ) ^ α * (1 + 1 / (l : ℝ)) := by
      have hαeq : l ^ α = l ^ (α - 1) * l := by
        conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ]
      rw [show (l : ℝ) ^ α = (l : ℝ) ^ (α - 1) * (l : ℝ) by exact_mod_cast hαeq]
      field_simp [hl_ne]
    push_cast
    rw [hpow_eq]
    ring
  · simp only [hcase, ↓reduceIte]
    have hm_lt : m < α := not_le.mp hcase
    have hcase_ab : (b < α ∧ α ≤ a) ∨ (a < α ∧ α ≤ b) := by
      rcases le_total a b with hab | hba
      · right
        have hmeq : m = a := min_eq_left hab
        have hmax : max a b = b := max_eq_right hab
        exact ⟨hmeq ▸ hm_lt, hmax ▸ hα_le_max⟩
      · left
        have hmeq : m = b := min_eq_right hba
        have hmax : max a b = a := max_eq_left hba
        exact ⟨hmeq ▸ hm_lt, hmax ▸ hα_le_max⟩
    have hnat_eq :
        (∑ i ∈ Finset.range (min α a + 1), ∑ j ∈ Finset.range (min α b + 1),
            if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) =
          (l ^ α).totient * l ^ m := by
      rcases hcase_ab with ⟨hb_lt, hαa⟩ | ⟨ha_lt, hαb⟩
      · have hm_eq : m = b := min_eq_right (le_trans hb_lt.le hαa)
        rw [hm_eq, min_eq_left hαa, min_eq_right hb_lt.le, Finset.sum_range_succ]
        have hzero :
            (∑ i ∈ Finset.range α, ∑ j ∈ Finset.range (b + 1),
                if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
          have hi_lt : i < α := Finset.mem_range.mp hi
          have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : max i j ≠ α := by omega
          simp only [hne, ↓reduceIte]
        rw [hzero, zero_add]
        have htop :
            (∑ j ∈ Finset.range (b + 1),
                if max α j = α then (l ^ α).totient * (l ^ j).totient else 0) =
              ∑ j ∈ Finset.range (b + 1), (l ^ α).totient * (l ^ j).totient := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hm : max α j = α := max_eq_left (le_trans hj_le hb_lt.le)
          simp only [hm, ↓reduceIte]
        rw [htop, ← Finset.mul_sum, sum_range_totient_prime_pow hl b]
      · have hm_eq : m = a := min_eq_left (le_trans ha_lt.le hαb)
        rw [hm_eq, min_eq_right ha_lt.le, min_eq_left hαb]
        have htop :
            (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (α + 1),
                if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) =
              ∑ i ∈ Finset.range (a + 1), (l ^ i).totient * (l ^ α).totient := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hm : max i α = α := max_eq_right (le_trans hi_le ha_lt.le)
          rw [Finset.sum_range_succ]
          simp only [hm, ↓reduceIte]
          have hzero :
              (∑ j ∈ Finset.range α,
                  if max i j = α then (l ^ i).totient * (l ^ j).totient else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_lt : j < α := Finset.mem_range.mp hj
            have hne : max i j ≠ α := by omega
            simp only [hne, ↓reduceIte]
          rw [hzero, zero_add]
        rw [htop, ← Finset.sum_mul, sum_range_totient_prime_pow hl a, mul_comm]
    rw [hnat_eq]
    push_cast
    rfl

/-- Helper: for coprime `x₁, x₂`, `gcd (x₁ * x₂) k = gcd x₁ k * gcd x₂ k`. -/
private theorem gcd_mul_of_coprime {x₁ x₂ : ℕ} (hcop : x₁.Coprime x₂) (k : ℕ) :
    Nat.gcd (x₁ * x₂) k = Nat.gcd x₁ k * Nat.gcd x₂ k := by
  have hcop_g : (Nat.gcd x₁ k).Coprime (Nat.gcd x₂ k) :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right (Nat.gcd_dvd_left _ _)
  refine Nat.dvd_antisymm ?_ ?_
  · set g := Nat.gcd (x₁ * x₂) k
    have hg_eq : Nat.gcd g x₁ * Nat.gcd g x₂ = g :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr (Nat.gcd_dvd_left _ _)
    rw [← hg_eq]
    have h1 : Nat.gcd g x₁ ∣ Nat.gcd x₁ k :=
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have h2 : Nat.gcd g x₂ ∣ Nat.gcd x₂ k :=
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    exact mul_dvd_mul h1 h2
  · exact hcop_g.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _))

/-- The squarefree divisor sum `S(N, x) = ∑_{d ∣ (x, N - 1), (d, x/(x, N - 1)) = 1} μ(d)^2 / d`
from Lemma 3.2 (`eq:orderspq`, `main.tex` L263) is multiplicative in `x`. -/
private theorem orderCountRhs_mul {N x₁ x₂ : ℕ} (hcop : x₁.Coprime x₂) :
    ((x₁ * x₂).totient : ℝ) * (Nat.gcd (x₁ * x₂) (N - 1) : ℝ) *
        (∑ d ∈ (Nat.gcd (x₁ * x₂) (N - 1)).divisors.filter
            (fun d ↦ Nat.Coprime d ((x₁ * x₂) / Nat.gcd (x₁ * x₂) (N - 1))),
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ))) =
      ((x₁.totient : ℝ) * (Nat.gcd x₁ (N - 1) : ℝ) *
        (∑ d ∈ (Nat.gcd x₁ (N - 1)).divisors.filter
            (fun d ↦ Nat.Coprime d (x₁ / Nat.gcd x₁ (N - 1))),
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)))) *
      ((x₂.totient : ℝ) * (Nat.gcd x₂ (N - 1) : ℝ) *
        (∑ d ∈ (Nat.gcd x₂ (N - 1)).divisors.filter
            (fun d ↦ Nat.Coprime d (x₂ / Nat.gcd x₂ (N - 1))),
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)))) := by
  set g₁ := Nat.gcd x₁ (N - 1)
  set g₂ := Nat.gcd x₂ (N - 1)
  have hgcd_mul : Nat.gcd (x₁ * x₂) (N - 1) = g₁ * g₂ := gcd_mul_of_coprime hcop (N - 1)
  have hg₁_dvd : g₁ ∣ x₁ := Nat.gcd_dvd_left x₁ (N - 1)
  have hg₂_dvd : g₂ ∣ x₂ := Nat.gcd_dvd_left x₂ (N - 1)
  have hcop_g : g₁.Coprime g₂ := hcop.coprime_dvd_left hg₁_dvd |>.coprime_dvd_right hg₂_dvd
  have hdiv_mul : (x₁ * x₂) / (g₁ * g₂) = (x₁ / g₁) * (x₂ / g₂) := by
    rcases Nat.eq_zero_or_pos x₁ with rfl | hx₁
    · simp [g₁]
    rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
    · simp [g₂]
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left _ hx₁
    have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left _ hx₂
    have hmul : g₁ * g₂ * ((x₁ / g₁) * (x₂ / g₂)) = x₁ * x₂ := by
      calc
        g₁ * g₂ * ((x₁ / g₁) * (x₂ / g₂)) = (g₁ * (x₁ / g₁)) * (g₂ * (x₂ / g₂)) := by ring
        _ = x₁ * x₂ := by rw [Nat.mul_div_cancel' hg₁_dvd, Nat.mul_div_cancel' hg₂_dvd]
    rw [← hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos hg₁_pos hg₂_pos)]
  have hsum_mul :
      (∑ d ∈ (g₁ * g₂).divisors.filter (fun d ↦ Nat.Coprime d ((x₁ / g₁) * (x₂ / g₂))),
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ))) =
        (∑ d₁ ∈ g₁.divisors.filter (fun d ↦ Nat.Coprime d (x₁ / g₁)),
            ((ArithmeticFunction.moebius d₁ : ℝ) ^ 2 / (d₁ : ℝ))) *
          (∑ d₂ ∈ g₂.divisors.filter (fun d ↦ Nat.Coprime d (x₂ / g₂)),
            ((ArithmeticFunction.moebius d₂ : ℝ) ^ 2 / (d₂ : ℝ))) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
    · rintro ⟨d₁, d₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨hd₁, hg₁ne⟩, hcd₁⟩, ⟨⟨hd₂, hg₂ne⟩, hcd₂⟩⟩
      refine ⟨⟨mul_dvd_mul hd₁ hd₂, mul_ne_zero hg₁ne hg₂ne⟩, ?_⟩
      have hd₁_x₂ : d₁.Coprime (x₂ / g₂) :=
        (hcop.coprime_dvd_left (dvd_trans hd₁ hg₁_dvd)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hg₂_dvd)
      have hd₂_x₁ : d₂.Coprime (x₁ / g₁) :=
        (hcop.symm.coprime_dvd_left (dvd_trans hd₂ hg₂_dvd)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hg₁_dvd)
      exact (hcd₁.mul_right hd₁_x₂).mul_left (hd₂_x₁.mul_right hcd₂)
    · rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at ha hb
      have ha₁ : a₁ ∣ g₁ := ha.1.1.1
      have ha₂ : a₂ ∣ g₂ := ha.2.1.1
      have hb₁ : b₁ ∣ g₁ := hb.1.1.1
      have hb₂ : b₂ ∣ g₂ := hb.2.1.1
      have h1 : a₁ ∣ b₁ :=
        (hcop_g.coprime_dvd_left ha₁ |>.coprime_dvd_right hb₂).dvd_of_dvd_mul_right
          ⟨a₂, hab.symm⟩
      have h1' : b₁ ∣ a₁ :=
        (hcop_g.coprime_dvd_left hb₁ |>.coprime_dvd_right ha₂).dvd_of_dvd_mul_right
          ⟨b₂, hab⟩
      have h2 : a₂ ∣ b₂ :=
        (hcop_g.symm.coprime_dvd_left ha₂ |>.coprime_dvd_right hb₁).dvd_of_dvd_mul_left
          ⟨a₁, by linarith⟩
      have h2' : b₂ ∣ a₂ :=
        (hcop_g.symm.coprime_dvd_left hb₂ |>.coprime_dvd_right ha₁).dvd_of_dvd_mul_left
          ⟨b₁, by linarith⟩
      ext
      · exact Nat.dvd_antisymm h1 h1'
      · exact Nat.dvd_antisymm h2 h2'
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, hgne⟩, hcd⟩
      have hg₁ne : g₁ ≠ 0 := left_ne_zero_of_mul hgne
      have hg₂ne : g₂ ≠ 0 := right_ne_zero_of_mul hgne
      set d₁ := Nat.gcd d g₁
      set d₂ := Nat.gcd d g₂
      have hd_eq : d₁ * d₂ = d :=
        (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop_g).mpr hd_dvd
      refine ⟨(d₁, d₂), ?_, hd_eq⟩
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨Nat.gcd_dvd_right _ _, hg₁ne⟩, ?_⟩, ⟨⟨Nat.gcd_dvd_right _ _, hg₂ne⟩, ?_⟩⟩
      · exact (hcd.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (dvd_mul_right _ _)
      · exact (hcd.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (dvd_mul_left _ _)
    · rintro ⟨d₁, d₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
      have hcop_d : d₁.Coprime d₂ :=
        hcop_g.coprime_dvd_left hp.1.1.1 |>.coprime_dvd_right hp.2.1.1
      have hmu : ArithmeticFunction.moebius (d₁ * d₂) =
          ArithmeticFunction.moebius d₁ * ArithmeticFunction.moebius d₂ :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d
      rw [hmu]
      push_cast
      ring
  rw [Nat.totient_mul hcop, hgcd_mul, hdiv_mul, hsum_mul]
  push_cast
  ring

/-- Helper: for a prime power `l ^ α ∣ lcm (p - 1) (q - 1)`,
`gcd (l ^ α) (p * q - 1) = l ^ min α (min v_l(p - 1) v_l(q - 1))`. -/
private theorem gcd_prime_pow_sub_one {p q l α : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hdvd : l ^ α ∣ Nat.lcm (p - 1) (q - 1)) :
    Nat.gcd (l ^ α) (p * q - 1) =
      l ^ min α (min ((p - 1).factorization l) ((q - 1).factorization l)) := by
  set m := min ((p - 1).factorization l) ((q - 1).factorization l)
  have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hq1_ne : q - 1 ≠ 0 := (Nat.sub_pos_of_lt hq.one_lt).ne'
  rw [← gcd_lcm_eq_gcd_sub_one hp hq hdvd]
  have hg_ne : Nat.gcd (p - 1) (q - 1) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)).ne'
  have hpow_ne : l ^ α ≠ 0 := pow_ne_zero α hl.ne_zero
  refine Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hpow_ne)).ne'
    (pow_ne_zero _ hl.ne_zero) fun r ↦ ?_
  rw [Nat.factorization_gcd hpow_ne hg_ne, Finsupp.inf_apply,
    Nat.factorization_gcd hp1_ne hq1_ne, Finsupp.inf_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    hl.factorization]
  by_cases hrl : r = l
  · subst hrl; simp [m]
  · rw [Finsupp.single_eq_of_ne hrl]
    simp

/-- Evaluation of the RHS of Lemma 3.2 on a prime power `l ^ α ∣ lcm (p - 1) (q - 1)`. -/
private theorem orderCountRhs_prime_pow {p q l α : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hα : 1 ≤ α) (hdvd : l ^ α ∣ Nat.lcm (p - 1) (q - 1)) :
    ((l ^ α).totient : ℝ) * (Nat.gcd (l ^ α) (p * q - 1) : ℝ) *
        (∑ d ∈ (Nat.gcd (l ^ α) (p * q - 1)).divisors.filter
            (fun d ↦ Nat.Coprime d (l ^ α / Nat.gcd (l ^ α) (p * q - 1))),
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ))) =
      if α ≤ min ((p - 1).factorization l) ((q - 1).factorization l) then
        ((l ^ α).totient : ℝ) * ((l ^ α : ℕ) : ℝ) * (1 + 1 / (l : ℝ))
      else
        ((l ^ α).totient : ℝ) * ((l ^ min ((p - 1).factorization l)
          ((q - 1).factorization l) : ℕ) : ℝ) := by
  set m := min ((p - 1).factorization l) ((q - 1).factorization l)
  rw [gcd_prime_pow_sub_one hp hq hl hdvd]
  by_cases hcase : α ≤ m
  · simp only [hcase, ↓reduceIte]
    rw [min_eq_left hcase, Nat.div_self (pow_pos hl.pos α)]
    have hfilt :
        ((l ^ α).divisors.filter fun d ↦ Nat.Coprime d 1) = (l ^ α).divisors := by
      ext d; simp
    rw [hfilt, Nat.divisors_prime_pow hl α, Finset.sum_map]
    have hsum :
        (∑ k ∈ Finset.range (α + 1),
            ((ArithmeticFunction.moebius (l ^ k) : ℝ) ^ 2 / ((l ^ k : ℕ) : ℝ))) =
          1 + 1 / (l : ℝ) := by
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (α + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        simp [ArithmeticFunction.moebius_apply_prime hl]
      · intro k _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hk2 : 2 ≤ k := by omega
        have hnot_sq : ¬ Squarefree (l ^ k) := by
          intro hsq
          have hl2 : l * l ∣ l ^ k := by
            rw [← sq]
            exact Nat.pow_dvd_pow l hk2
          exact hl.ne_one (Nat.isUnit_iff.mp (hsq l hl2))
        have hmu0 : ArithmeticFunction.moebius (l ^ k) = 0 := by
          have hsq := ArithmeticFunction.moebius_sq (n := l ^ k)
          simp only [hnot_sq, ↓reduceIte] at hsq
          exact sq_eq_zero_iff.mp hsq
        simp [hmu0]
    simp only [Function.Embedding.coeFn_mk]
    rw [hsum]
  · simp only [hcase, ↓reduceIte]
    have hm_lt : m < α := not_le.mp hcase
    rw [min_eq_right hm_lt.le]
    have hdiv : l ^ α / l ^ m = l ^ (α - m) := by
      have hpow : l ^ α = l ^ m * l ^ (α - m) := by
        rw [← pow_add, Nat.add_sub_of_le hm_lt.le]
      rw [hpow, Nat.mul_div_cancel_left _ (pow_pos hl.pos m)]
    rw [hdiv]
    have hfilt :
        ((l ^ m).divisors.filter fun d ↦ Nat.Coprime d (l ^ (α - m))) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hl, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k, _, rfl⟩, hcop⟩
        cases k with
        | zero => rfl
        | succ k' =>
          have hl_d : l ∣ l ^ (k' + 1) := dvd_pow_self l (Nat.succ_ne_zero k')
          have hl_r : l ∣ l ^ (α - m) := dvd_pow_self l (by omega)
          have hl_1 : l ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hl_d hl_r
          exact absurd (Nat.le_of_dvd (by decide) hl_1) (by have := hl.two_le; omega)
      · rintro rfl
        exact ⟨⟨0, Nat.zero_le m, rfl⟩, Nat.coprime_one_left _⟩
    rw [hfilt, Finset.sum_singleton]
    simp

/-- **Lemma 3.2 (`lem:ord`, `eq:orderspq`, `main.tex` L261–289):**
Let `N = p * q` be the product of two distinct primes `p ≠ q` and `x ∣ lcm (p - 1) (q - 1)`.
Then
`N(x) = φ(x) * gcd x (N - 1) * ∑_{d ∣ gcd x (N - 1), Coprime d (x / gcd x (N - 1))} μ(d)^2 / d`. -/
theorem orderCount_rsa_eq {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hx : x ∣ Nat.lcm (p - 1) (q - 1)) :
    (orderCount (p * q) x : ℝ) =
      (x.totient : ℝ) * (Nat.gcd x (p * q - 1) : ℝ) *
        ∑ d ∈ (Nat.gcd x (p * q - 1)).divisors.filter
          (fun d ↦ Nat.Coprime d (x / Nat.gcd x (p * q - 1))),
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) := by
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hxne : x ≠ 0 := ne_zero_of_dvd_ne_zero hLne hx
  set f : ℕ → ℝ := fun n ↦ (orderCount (p * q) n : ℝ)
  set g : ℕ → ℝ := fun n ↦
    (n.totient : ℝ) * (Nat.gcd n (p * q - 1) : ℝ) *
      ∑ d ∈ (Nat.gcd n (p * q - 1)).divisors.filter
        (fun d ↦ Nat.Coprime d (n / Nat.gcd n (p * q - 1))),
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ))
  have hf_mult : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b := fun a b hcop ↦ by
    dsimp only [f]
    rw [orderCount_mul_of_coprime (p * q) hcop]
    push_cast
    rfl
  have hf1 : f 1 = 1 := by dsimp only [f]; simp
  have hg_mult : ∀ a b : ℕ, a.Coprime b → g (a * b) = g a * g b := fun a b hcop ↦
    orderCountRhs_mul hcop
  have hg1 : g 1 = 1 := by dsimp only [g]; simp
  change f x = g x
  rw [Nat.multiplicative_factorization f hf_mult hf1 hxne,
    Nat.multiplicative_factorization g hg_mult hg1 hxne]
  refine Finsupp.prod_congr fun l hl_mem ↦ ?_
  have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl_mem
  have hα_pos : 1 ≤ x.factorization l :=
    Nat.Prime.factorization_pos_of_dvd hl_prime hxne (Nat.dvd_of_mem_primeFactors hl_mem)
  have hpow_dvd : l ^ x.factorization l ∣ Nat.lcm (p - 1) (q - 1) :=
    dvd_trans (Nat.ordProj_dvd x l) hx
  dsimp only [f, g]
  rw [orderCount_rsa_prime_pow hp hq hpq hl_prime hα_pos hpow_dvd,
    orderCountRhs_prime_pow hp hq hl_prime hα_pos hpow_dvd]

/-- **Upper bound from the proof of Theorem 3.9 (`main.tex` L381–391):**
For distinct primes `p ≠ q` and `x ∣ lcm (p - 1) (q - 1)`, we have
`orderCount (p * q) x ≤ x * gcd x (p * q - 1)`. -/
theorem orderCount_le_mul_gcd {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hx : x ∣ Nat.lcm (p - 1) (q - 1)) :
    orderCount (p * q) x ≤ x * Nat.gcd x (p * q - 1) := by
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hxne : x ≠ 0 := ne_zero_of_dvd_ne_zero hLne hx
  have h_real : (orderCount (p * q) x : ℝ) ≤ (x : ℝ) * (Nat.gcd x (p * q - 1) : ℝ) := by
    set f : ℕ → ℝ := fun n ↦ (orderCount (p * q) n : ℝ)
    set h : ℕ → ℝ := fun n ↦ (n : ℝ) * (Nat.gcd n (p * q - 1) : ℝ)
    have hf_mult : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b := fun a b hcop ↦ by
      dsimp only [f]; rw [orderCount_mul_of_coprime (p * q) hcop]; push_cast; rfl
    have hh_mult : ∀ a b : ℕ, a.Coprime b → h (a * b) = h a * h b := fun a b hcop ↦ by
      dsimp only [h]
      rw [gcd_mul_of_coprime hcop (p * q - 1)]
      push_cast
      ring
    change f x ≤ h x
    rw [Nat.multiplicative_factorization f hf_mult (by dsimp [f]; simp) hxne,
      Nat.multiplicative_factorization h hh_mult (by dsimp [h]; simp) hxne]
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_le_prod₀ (fun l _ ↦ by dsimp [f]; positivity) fun l hl_mem ↦ ?_
    have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl_mem
    have hα_pos : 1 ≤ x.factorization l :=
      Nat.Prime.factorization_pos_of_dvd hl_prime hxne (Nat.dvd_of_mem_primeFactors hl_mem)
    have hpow_dvd : l ^ x.factorization l ∣ Nat.lcm (p - 1) (q - 1) :=
      dvd_trans (Nat.ordProj_dvd x l) hx
    dsimp only [f, h]
    rw [orderCount_rsa_prime_pow hp hq hpq hl_prime hα_pos hpow_dvd,
      gcd_prime_pow_sub_one hp hq hl_prime hpow_dvd]
    set α := x.factorization l
    set m := min ((p - 1).factorization l) ((q - 1).factorization l)
    have htot_eq : ((l ^ α).totient : ℝ) = ((l ^ α : ℕ) : ℝ) * (1 - 1 / (l : ℝ)) := by
      rw [Nat.totient_prime_pow hl_prime hα_pos]
      have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast hl_prime.ne_zero
      have hαeq : (l : ℝ) ^ α = (l : ℝ) ^ (α - 1) * (l : ℝ) := by
        exact_mod_cast (show l ^ α = l ^ (α - 1) * l by
          conv_lhs => rw [← Nat.sub_add_cancel hα_pos, pow_succ])
      push_cast [hl_prime.one_le]
      rw [hαeq]
      field_simp [hl_ne]
    by_cases hle : α ≤ m
    · simp only [hle, ↓reduceIte]
      rw [min_eq_left hle, htot_eq]
      have hsq : (1 - 1 / (l : ℝ)) * (1 + 1 / (l : ℝ)) ≤ 1 := by
        have : (1 - 1 / (l : ℝ)) * (1 + 1 / (l : ℝ)) = 1 - (1 / (l : ℝ)) ^ 2 := by ring
        rw [this]
        have : 0 ≤ (1 / (l : ℝ)) ^ 2 := by positivity
        linarith
      have hprod_nonneg : 0 ≤ ((l ^ α : ℕ) : ℝ) * ((l ^ α : ℕ) : ℝ) := by positivity
      calc
        ((l ^ α : ℕ) : ℝ) * (1 - 1 / (l : ℝ)) * ((l ^ α : ℕ) : ℝ) * (1 + 1 / (l : ℝ))
            = ((l ^ α : ℕ) : ℝ) * ((l ^ α : ℕ) : ℝ) *
                ((1 - 1 / (l : ℝ)) * (1 + 1 / (l : ℝ))) := by ring
        _ ≤ ((l ^ α : ℕ) : ℝ) * ((l ^ α : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hsq hprod_nonneg
        _ = ((l ^ α : ℕ) : ℝ) * ((l ^ α : ℕ) : ℝ) := mul_one _
    · simp only [hle, ↓reduceIte]
      rw [min_eq_right (le_of_not_ge hle)]
      have htot_le : ((l ^ α).totient : ℝ) ≤ ((l ^ α : ℕ) : ℝ) := by
        exact_mod_cast Nat.totient_le (l ^ α)
      exact mul_le_mul_of_nonneg_right htot_le (by positivity)
  exact_mod_cast h_real

/-! ### Corollary 3.5 (`cor:pq`), Remark 3.6, and Theorem 3.7 (`main.tex` L314–349) -/

/-- The `g`-common part of `n`: product of prime powers `l ^ v_l(n)` over primes `l ∣ g`. -/
noncomputable def commonPart (n g : ℕ) : ℕ :=
  ∏ l ∈ n.primeFactors.filter (· ∣ g), l ^ (n.factorization l)

/-- The `g`-coprime part of `n`: product of prime powers `l ^ v_l(n)` over primes `l ∤ g`. -/
noncomputable def coprimePart (n g : ℕ) : ℕ :=
  ∏ l ∈ n.primeFactors.filter (fun l ↦ ¬ l ∣ g), l ^ (n.factorization l)

/-- `commonPart n g * coprimePart n g = n` for `n ≠ 0`. -/
theorem commonPart_mul_coprimePart {n : ℕ} (hn : n ≠ 0) (g : ℕ) :
    commonPart n g * coprimePart n g = n := by
  unfold commonPart coprimePart
  rw [Finset.prod_filter_mul_prod_filter_not, ← Nat.prod_primeFactors_pow_factorization hn]

/-- Prime factorization of `coprimePart n g`: zero on primes dividing `g`, unchanged otherwise. -/
private theorem factorization_coprimePart {n : ℕ} (hn : n ≠ 0) (g l : ℕ) :
    (coprimePart n g).factorization l = if l ∣ g then 0 else n.factorization l := by
  unfold coprimePart
  have hne : ∀ r ∈ n.primeFactors.filter (fun r ↦ ¬ r ∣ g), r ^ n.factorization r ≠ 0 := by
    intro r hr
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero
  rw [Nat.factorization_prod_apply hne]
  by_cases hlg : l ∣ g
  · simp only [hlg, ↓reduceIte]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hrng : ¬ r ∣ g := (Finset.mem_filter.mp hr).2
    have hrl : r ≠ l := fun h ↦ hrng (h ▸ hlg)
    rw [Nat.factorization_pow, Finsupp.smul_apply, hrp.factorization,
      Finsupp.single_eq_of_ne (Ne.symm hrl), smul_zero]
  · simp only [hlg, ↓reduceIte]
    by_cases hmem : l ∈ n.primeFactors
    · have hmem' : l ∈ n.primeFactors.filter (fun r ↦ ¬ r ∣ g) :=
        Finset.mem_filter.mpr ⟨hmem, hlg⟩
      rw [Finset.sum_eq_single l]
      · have hlp : l.Prime := Nat.prime_of_mem_primeFactors hmem
        simp [Nat.factorization_pow, hlp.factorization]
      · intro r hr hrl
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, hrp.factorization,
          Finsupp.single_eq_of_ne (Ne.symm hrl), smul_zero]
      · intro habs; exact absurd hmem' habs
    · have hzero : n.factorization l = 0 := by
        by_cases hlp : l.Prime
        · have hndvd : ¬ l ∣ n := fun hd ↦ hmem (Nat.mem_primeFactors.mpr ⟨hlp, hd, hn⟩)
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        · exact Nat.factorization_eq_zero_of_not_prime n hlp
      rw [hzero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have hrl : r ≠ l := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp hr).1)
      rw [Nat.factorization_pow, Finsupp.smul_apply, hrp.factorization,
        Finsupp.single_eq_of_ne (Ne.symm hrl), smul_zero]

/-- `coprimePart n g` is nonzero whenever `n ≠ 0`. -/
private theorem coprimePart_ne_zero {n : ℕ} (hn : n ≠ 0) (g : ℕ) : coprimePart n g ≠ 0 := by
  have h := commonPart_mul_coprimePart hn g
  exact right_ne_zero_of_mul (h.symm ▸ hn)

/-- `coprimePart n g` is coprime to `g` whenever `n ≠ 0` and `g ≠ 0`. -/
theorem coprimePart_coprime {n g : ℕ} (hn : n ≠ 0) (hg : g ≠ 0) :
    (coprimePart n g).Coprime g := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  rw [← Nat.factorization_le_iff_dvd
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (coprimePart_ne_zero hn g))).ne' one_ne_zero]
  intro l
  simp only [Nat.factorization_one, Finsupp.zero_apply, Nat.le_zero]
  by_cases hl : l.Prime
  · rw [Nat.factorization_gcd (coprimePart_ne_zero hn g) hg, Finsupp.inf_apply,
      factorization_coprimePart hn g l]
    by_cases hlg : l ∣ g
    · simp [hlg]
    · have hg0 : g.factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hlg
      simp [hlg, hg0]
  · exact Nat.factorization_eq_zero_of_not_prime _ hl

/-- Every prime divisor of `commonPart n g` divides `g`. -/
theorem prime_dvd_of_dvd_commonPart {n g l : ℕ} (hl : l.Prime) (hdvd : l ∣ commonPart n g) :
    l ∣ g := by
  unfold commonPart at hdvd
  suffices h : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ∣ g) →
      l ∣ ∏ r ∈ s, r ^ (n.factorization r) → l ∣ g by
    exact h _ (fun r hr ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1,
      (Finset.mem_filter.mp hr).2⟩) hdvd
  intro s hs hdiv
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdiv
    exact absurd (Nat.le_of_dvd (by decide) hdiv) (by have := hl.two_le; omega)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdiv
    rcases hl.dvd_mul.mp hdiv with h1 | h2
    · obtain ⟨hap, hag⟩ := hs a (Finset.mem_insert_self a s)
      have heq : l = a := (Nat.prime_dvd_prime_iff_eq hl hap).mp (hl.dvd_of_dvd_pow h1)
      exact heq ▸ hag
    · exact ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)) h2

/-- One iteration step `D ↦ D / gcd D (N - 1)` of Corollary 3.5 (`cor:pq`, `main.tex` L314). -/
@[expose]
def divGcdStep (N D : ℕ) : ℕ :=
  D / Nat.gcd D (N - 1)

/-- `k`-fold iteration of `divGcdStep N` starting at `D` (`0`-indexed). -/
@[expose]
def divGcdIter (N D k : ℕ) : ℕ :=
  (divGcdStep N)^[k] D

/-- The `1`-indexed sequence `D_1 = D`, `D_{j + 1} = D_j / (D_j, N - 1)` of Corollary 3.5
(`cor:pq`, `main.tex` L314–315). -/
@[expose]
def divGcdSeq (N D j : ℕ) : ℕ :=
  divGcdIter N D (j - 1)

/-- `divGcdSeq N D 1 = D`. -/
@[simp]
theorem divGcdSeq_one (N D : ℕ) : divGcdSeq N D 1 = D := by
  unfold divGcdSeq divGcdIter
  rfl

/-- Recurrence `D_{j + 1} = D_j / gcd D_j (N - 1)` for `1 ≤ j`. -/
theorem divGcdSeq_succ (N D : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    divGcdSeq N D (j + 1) = divGcdSeq N D j / Nat.gcd (divGcdSeq N D j) (N - 1) := by
  unfold divGcdSeq divGcdIter
  have hj' : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [hj', Function.iterate_succ_apply']
  rfl

/-- Step equation for `divGcdIter`:
`divGcdIter N D (k + 1) = divGcdIter N D k / gcd (divGcdIter N D k) (N - 1)`. -/
private theorem divGcdIter_succ (N D k : ℕ) :
    divGcdIter N D (k + 1) = divGcdIter N D k / Nat.gcd (divGcdIter N D k) (N - 1) := by
  unfold divGcdIter
  rw [Function.iterate_succ_apply']
  rfl

/-- Each `divGcdIter N D k` divides `D`. -/
private theorem divGcdIter_dvd (N D k : ℕ) : divGcdIter N D k ∣ D := by
  induction k with
  | zero => exact dvd_rfl
  | succ k ih =>
    rw [divGcdIter_succ]
    exact dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) ih

/-- Exact `l`-adic valuation evolution of `divGcdIter (p * q) D k` (`main.tex` L317–318). -/
private theorem factorization_divGcdIter {p q D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1)) (k l : ℕ) :
    (divGcdIter (p * q) D k).factorization l =
      D.factorization l - k * (Nat.gcd (p - 1) (q - 1)).factorization l := by
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  induction k with
  | zero => simp [divGcdIter]
  | succ k ih =>
    set Dk := divGcdIter (p * q) D k
    have hDk_dvd : Dk ∣ Nat.lcm (p - 1) (q - 1) := dvd_trans (divGcdIter_dvd (p * q) D k) hD
    have hDk_ne : Dk ≠ 0 := ne_zero_of_dvd_ne_zero hLne hDk_dvd
    have hg_ne : Nat.gcd (p - 1) (q - 1) ≠ 0 :=
      (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)).ne'
    rw [divGcdIter_succ, ← gcd_lcm_eq_gcd_sub_one hp hq hDk_dvd]
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hDk_ne hg_ne, Finsupp.inf_apply, ih]
    set a := D.factorization l
    set m := (Nat.gcd (p - 1) (q - 1)).factorization l
    have hmin : a - k * m - min (a - k * m) m = a - (k + 1) * m := by
      have : (k + 1) * m = k * m + m := by ring
      omega
    exact hmin

/-- Stabilization of `divGcdIter` at `k ≥ D.size`: `divGcdIter (p * q) D k = coprimePart D g`. -/
theorem divGcdIter_eq_coprimePart {p q D k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1)) (hk : D.size ≤ k) :
    divGcdIter (p * q) D k = coprimePart D (Nat.gcd (p - 1) (q - 1)) := by
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hLne hD
  have hIter_ne : divGcdIter (p * q) D k ≠ 0 := by
    clear hk
    induction k with
    | zero => exact hDne
    | succ k ih =>
      rw [divGcdIter_succ]
      have hg_le : Nat.gcd (divGcdIter (p * q) D k) (p * q - 1) ≤ divGcdIter (p * q) D k :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero ih) (Nat.gcd_dvd_left _ _)
      have hg_pos : 0 < Nat.gcd (divGcdIter (p * q) D k) (p * q - 1) :=
        Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ih)
      exact (Nat.div_pos hg_le hg_pos).ne'
  have hg_ne : Nat.gcd (p - 1) (q - 1) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)).ne'
  refine Nat.eq_of_factorization_eq hIter_ne (coprimePart_ne_zero hDne _) fun l ↦ ?_
  rw [factorization_divGcdIter hp hq hD k l, factorization_coprimePart hDne _ l]
  by_cases hl : l.Prime
  · by_cases hlg : l ∣ Nat.gcd (p - 1) (q - 1)
    · simp only [hlg, ↓reduceIte]
      have hm1 : 1 ≤ (Nat.gcd (p - 1) (q - 1)).factorization l :=
        Nat.Prime.factorization_pos_of_dvd hl hg_ne hlg
      have hpow_le : 2 ^ D.factorization l ≤ D := by
        calc
          2 ^ D.factorization l ≤ l ^ D.factorization l := Nat.pow_le_pow_left hl.two_le _
          _ ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero hDne) (Nat.ordProj_dvd D l)
      have hD_lt : D < 2 ^ D.size := Nat.lt_size_self D
      have hv_lt : D.factorization l < D.size := by
        by_contra hge
        push Not at hge
        have : 2 ^ D.size ≤ 2 ^ D.factorization l := Nat.pow_le_pow_right (by decide) hge
        omega
      have : D.factorization l ≤ k * (Nat.gcd (p - 1) (q - 1)).factorization l := by
        calc
          D.factorization l ≤ k := le_trans hv_lt.le hk
          _ = k * 1 := (mul_one k).symm
          _ ≤ k * (Nat.gcd (p - 1) (q - 1)).factorization l := Nat.mul_le_mul_left k hm1
      exact Nat.sub_eq_zero_of_le this
    · simp only [hlg, ↓reduceIte]
      rw [Nat.factorization_eq_zero_of_not_dvd hlg, mul_zero, Nat.sub_zero]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hl]

/-- **Corollary 3.5 (`cor:pq`, `main.tex` L314–319):**
Let `p - 1 = C_p * P` and `q - 1 = C_q * Q` where `P = coprimePart (p - 1) (gcd (p - 1) (q - 1))`
and `Q = coprimePart (q - 1) (gcd (p - 1) (q - 1))`. If `D ∣ lcm (p - 1) (q - 1)`, then the
sequence `D_1 = D`, `D_{j+1} = D_j / gcd D_j (N - 1)` stabilizes at `j₀ = D.size + 1` with
`D_j = D_{j₀}` for all `j ≥ j₀` and `D_{j₀} ∣ P * Q`. -/
theorem divGcdSeq_stabilizes {p q D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1)) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      (∀ j ≥ j₀, divGcdSeq (p * q) D j = divGcdSeq (p * q) D j₀) ∧
      divGcdSeq (p * q) D j₀ ∣
        coprimePart (p - 1) (Nat.gcd (p - 1) (q - 1)) *
          coprimePart (q - 1) (Nat.gcd (p - 1) (q - 1)) := by
  refine ⟨D.size + 1, Nat.succ_pos _, ?_, ?_⟩
  · intro j hj
    unfold divGcdSeq
    rw [divGcdIter_eq_coprimePart hp hq hD (by omega),
      divGcdIter_eq_coprimePart hp hq hD (by omega)]
  · unfold divGcdSeq
    rw [divGcdIter_eq_coprimePart hp hq hD (by omega)]
    have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
      Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
    have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hLne hD
    have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
    have hq1_ne : q - 1 ≠ 0 := (Nat.sub_pos_of_lt hq.one_lt).ne'
    set g := Nat.gcd (p - 1) (q - 1)
    rw [← Nat.factorization_le_iff_dvd (coprimePart_ne_zero hDne g)
      (mul_ne_zero (coprimePart_ne_zero hp1_ne g) (coprimePart_ne_zero hq1_ne g))]
    intro l
    rw [Nat.factorization_mul (coprimePart_ne_zero hp1_ne g) (coprimePart_ne_zero hq1_ne g),
      Finsupp.add_apply, factorization_coprimePart hDne g l,
      factorization_coprimePart hp1_ne g l, factorization_coprimePart hq1_ne g l]
    by_cases hlg : l ∣ g
    · simp [hlg]
    · simp only [hlg, ↓reduceIte]
      have hle := (Nat.factorization_le_iff_dvd hDne hLne).mpr hD l
      rw [Nat.factorization_lcm hp1_ne hq1_ne, Finsupp.sup_apply] at hle
      exact le_trans hle (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- **Remark 3.6 (`main.tex` L320–322):**
If `D = C_D * (P_D * Q_D)` where `P_D ∣ P`, `Q_D ∣ Q`, and every prime factor of `C_D` divides
`gcd (p - 1) (q - 1)`, then the stabilized value `D_{j₀}` equals `P_D * Q_D` and
`D / D_{j₀} = C_D`. -/
theorem divGcdSeq_limit_eq {p q D CD PD QD : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1))
    (hdecomp : D = CD * (PD * QD))
    (hCD : ∀ l : ℕ, l.Prime → l ∣ CD → l ∣ Nat.gcd (p - 1) (q - 1))
    (hPD : PD ∣ coprimePart (p - 1) (Nat.gcd (p - 1) (q - 1)))
    (hQD : QD ∣ coprimePart (q - 1) (Nat.gcd (p - 1) (q - 1))) :
    divGcdSeq (p * q) D (D.size + 1) = PD * QD ∧
      D / divGcdSeq (p * q) D (D.size + 1) = CD := by
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hLne hD
  have hCDne : CD ≠ 0 := left_ne_zero_of_mul (hdecomp ▸ hDne)
  have hPQne : PD * QD ≠ 0 := right_ne_zero_of_mul (hdecomp ▸ hDne)
  set g := Nat.gcd (p - 1) (q - 1)
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)).ne'
  have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hq1_ne : q - 1 ≠ 0 := (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hcop_PQ : (PD * QD).Coprime g := by
    have hP : PD.Coprime g := (coprimePart_coprime hp1_ne hg_ne).coprime_dvd_left hPD
    have hQ : QD.Coprime g := (coprimePart_coprime hq1_ne hg_ne).coprime_dvd_left hQD
    exact hP.mul_left hQ
  have hlim : divGcdSeq (p * q) D (D.size + 1) = PD * QD := by
    unfold divGcdSeq
    rw [divGcdIter_eq_coprimePart hp hq hD (by omega)]
    refine Nat.eq_of_factorization_eq (coprimePart_ne_zero hDne g) hPQne fun l ↦ ?_
    rw [factorization_coprimePart hDne g l, hdecomp, Nat.factorization_mul hCDne hPQne,
      Finsupp.add_apply]
    by_cases hl : l.Prime
    · by_cases hlg : l ∣ g
      · simp only [hlg, ↓reduceIte]
        have hnot : ¬ l ∣ PD * QD := fun hd ↦ by
          have hl1 : l ∣ 1 := hcop_PQ.gcd_eq_one ▸ Nat.dvd_gcd hd hlg
          exact absurd (Nat.le_of_dvd (by decide) hl1) (by have := hl.two_le; omega)
        exact (Nat.factorization_eq_zero_of_not_dvd hnot).symm
      · simp only [hlg, ↓reduceIte]
        have hnot : ¬ l ∣ CD := fun hd ↦ hlg (hCD l hl hd)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hl]
  refine ⟨hlim, ?_⟩
  rw [hlim, hdecomp, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hPQne)]

/-- Totient recovery algorithm for Theorem 3.7 (`main.tex` L325–349): compute the stabilized
`D_{j₀}`, set `C_D = D / D_{j₀}`, `F = gcd C_D (N - 1)`, and return
`⌊(N - 1) / (D * F)⌋ * (D * F)`. -/
@[expose]
def phiFromDivGcd (N D : ℕ) : ℕ :=
  let Dlim := divGcdIter N D D.size
  let CD := D / Dlim
  let F := Nat.gcd CD (N - 1)
  let DF := D * F
  ((N - 1) / DF) * DF

/-- Factoring algorithm for Theorem 3.7 (`main.tex` L325–349). -/
@[expose]
def factorFromDivGcd (N D : ℕ) : ℕ × ℕ :=
  recoverFactors N (phiFromDivGcd N D)

/-- **Theorem 3.7 (`main.tex` L325–349), totient recovery:**
If `p < q` are primes, `N = p * q`, `D ∣ lcm (p - 1) (q - 1)`, `D_{j₀}` is the stabilized value
from Corollary 3.5, `C_D = D / D_{j₀}`, `F = gcd C_D (N - 1)`, and
`((p - 1 + (q - 1) : ℕ) : ℝ) / (F : ℝ) ^ 2 < (D_{j₀} : ℝ)`, then `phiFromDivGcd N D = φ(N)`. -/
theorem phiFromDivGcd_eq {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1))
    (hbound :
      ((p - 1 + (q - 1) : ℕ) : ℝ) /
        (Nat.gcd (D / divGcdSeq (p * q) D (D.size + 1)) (p * q - 1) : ℝ) ^ 2 <
        (divGcdSeq (p * q) D (D.size + 1) : ℝ)) :
    phiFromDivGcd (p * q) D = (p * q).totient := by
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hLne hD
  set g := Nat.gcd (p - 1) (q - 1)
  set Dlim := divGcdIter (p * q) D D.size
  have hDlim_eq : Dlim = coprimePart D g := divGcdIter_eq_coprimePart hp hq hD le_rfl
  have hDlim_dvd : Dlim ∣ D := by
    rw [hDlim_eq]
    exact ⟨commonPart D g, by rw [mul_comm]; exact (commonPart_mul_coprimePart hDne g).symm⟩
  set CD := D / Dlim
  have hD_eq : CD * Dlim = D := Nat.div_mul_cancel hDlim_dvd
  have hCD_dvd : CD ∣ D := ⟨Dlim, hD_eq.symm⟩
  have hCD_ne : CD ≠ 0 := left_ne_zero_of_mul (hD_eq.symm ▸ hDne)
  set F := Nat.gcd CD (p * q - 1)
  have hF_pos : 0 < F := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hCD_ne)
  have hF_dvd_CD : F ∣ CD := Nat.gcd_dvd_left _ _
  have hF_le_CD : F ≤ CD := Nat.le_of_dvd (Nat.pos_of_ne_zero hCD_ne) hF_dvd_CD
  have hF_dvd_g : F ∣ g := by
    have h1 := gcd_lcm_eq_gcd_sub_one hp hq (dvd_trans hCD_dvd hD)
    dsimp only [F]
    rw [← h1]
    exact Nat.gcd_dvd_right CD g
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hphi_eq : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop_pq, Nat.totient_prime hp, Nat.totient_prime hq]
  have hDF_dvd : D * F ∣ (p * q).totient := by
    rw [hphi_eq, ← Nat.gcd_mul_lcm (p - 1) (q - 1), mul_comm (Nat.gcd _ _) (Nat.lcm _ _)]
    exact mul_dvd_mul hD hF_dvd_g
  obtain ⟨X, hX⟩ := hDF_dvd
  have hFsq_pos : (0 : ℝ) < (F : ℝ) ^ 2 := by positivity
  have hbound' : ((p - 1 + (q - 1) : ℕ) : ℝ) < (Dlim : ℝ) * (F : ℝ) ^ 2 := by
    have hb : ((p - 1 + (q - 1) : ℕ) : ℝ) / (F : ℝ) ^ 2 < (Dlim : ℝ) := by
      simpa [Dlim, CD, F, divGcdSeq] using hbound
    exact (div_lt_iff₀ hFsq_pos).mp hb
  have hbound_nat : p - 1 + (q - 1) < Dlim * F ^ 2 := by exact_mod_cast hbound'
  have hlt_DF : p - 1 + (q - 1) < D * F := by
    have hge : Dlim * F ^ 2 ≤ D * F := by
      calc
        Dlim * F ^ 2 = (F * Dlim) * F := by ring
        _ ≤ (CD * Dlim) * F := Nat.mul_le_mul_right F (Nat.mul_le_mul_right Dlim hF_le_CD)
        _ = D * F := by rw [hD_eq]
    omega
  have hNsub : p * q - 1 = (p - 1 + (q - 1)) + D * F * X := by
    rw [← hX, hphi_eq]
    have hp1 : 1 ≤ p := hp.one_le
    have hq1 : 1 ≤ q := hq.one_le
    have h1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hp.pos hq.pos).ne'
    zify [hp1, hq1, h1]
    ring
  have hDF_pos : 0 < D * F := Nat.mul_pos (Nat.pos_of_ne_zero hDne) hF_pos
  unfold phiFromDivGcd
  dsimp only
  change ((p * q - 1) / (D * F)) * (D * F) = (p * q).totient
  rw [hNsub, Nat.add_mul_div_left _ _ hDF_pos, Nat.div_eq_of_lt hlt_DF, zero_add, mul_comm, ← hX]

/-- **Theorem 3.7 (`main.tex` L325–349), factoring correctness:**
Under the hypotheses of Theorem 3.7, `factorFromDivGcd (p * q) D = (p, q)`. -/
theorem factorFromDivGcd_eq {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hD : D ∣ Nat.lcm (p - 1) (q - 1))
    (hbound :
      ((p - 1 + (q - 1) : ℕ) : ℝ) /
        (Nat.gcd (D / divGcdSeq (p * q) D (D.size + 1)) (p * q - 1) : ℝ) ^ 2 <
        (divGcdSeq (p * q) D (D.size + 1) : ℝ)) :
    factorFromDivGcd (p * q) D = (p, q) := by
  unfold factorFromDivGcd
  rw [phiFromDivGcd_eq hp hq hpq hD hbound, recoverFactors_eq hp hq hpq]

/-- **Theorem 3.7 (`main.tex` L325–349), polynomial-time complexity:**
`factorFromDivGcd` is computable in polynomial time on binary-encoded `(N, D)`. -/
theorem computableInPolyTime_factorFromDivGcd :
    ComputableInPolyTime (fun x : ℕ × ℕ ↦ factorFromDivGcd x.1 x.2)
      (encPair encNat encNat) (encPair encNat encNat) := by
  have hN : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.1) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.fst encNat encNat
  have hD : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.snd encNat encNat
  have hcount : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.2.size)
      (encPair encNat encNat) encUnary :=
    ComputableInPolyTime.binary_size.comp hD
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ divGcdStep p.1 p.2)
      (encPair encNat encNat) encNat := by
    unfold divGcdStep
    have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encNat encNat) encNat :=
      ComputableInPolyTime.fst encNat encNat
    have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encNat encNat) encNat :=
      ComputableInPolyTime.snd encNat encNat
    exact ComputableInPolyTime.binary_div' hp2
      (ComputableInPolyTime.binary_gcd' hp2
        (ComputableInPolyTime.binary_sub' hp1 (ComputableInPolyTime.const 1)))
  have hDlim : ComputableInPolyTime (fun x : ℕ × ℕ ↦ divGcdIter x.1 x.2 x.2.size)
      (encPair encNat encNat) encNat := by
    unfold divGcdIter
    refine ComputableInPolyTime.iterateWith_of_bounded_growth hN hcount hD hstep
      (growth := fun _ ↦ 0) (.const 0) fun x state ↦ ?_
    rw [add_zero]
    exact length_encNat_mono (Nat.div_le_self state _)
  have hCD : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.2 / divGcdIter x.1 x.2 x.2.size)
      (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_div' hD hDlim
  have hF : ComputableInPolyTime
      (fun x : ℕ × ℕ ↦ Nat.gcd (x.2 / divGcdIter x.1 x.2 x.2.size) (x.1 - 1))
      (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_gcd' hCD
      (ComputableInPolyTime.binary_sub' hN (ComputableInPolyTime.const 1))
  have hDF : ComputableInPolyTime
      (fun x : ℕ × ℕ ↦ x.2 * Nat.gcd (x.2 / divGcdIter x.1 x.2 x.2.size) (x.1 - 1))
      (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_mul' hD hF
  have hphi : ComputableInPolyTime (fun x : ℕ × ℕ ↦ phiFromDivGcd x.1 x.2)
      (encPair encNat encNat) encNat := by
    unfold phiFromDivGcd
    exact ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_div'
        (ComputableInPolyTime.binary_sub' hN (ComputableInPolyTime.const 1)) hDF) hDF
  exact computableInPolyTime_recoverFactors' hN hphi

/-! ### Non-Degenerate Intended-Domain Witness for Section 3 (Part 1) -/

/-- Joint non-vacuity witness for Corollary 3.5 (`cor:pq`) and Theorem 3.7 at `p = 11`, `q = 19`,
`p - 1 = 10 = 2 * 5`, `q - 1 = 18 = 2 * 9`, `D = 90 = lcm 10 18`, `D_{j₀} = 45`, `C_D = 2`,
`F = 2`, `(10 + 18) / 4 = 7 < 45`. -/
theorem divGcd_factoring_witness :
    ∃ p q D : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ D ∣ Nat.lcm (p - 1) (q - 1) ∧
      ((p - 1 + (q - 1) : ℕ) : ℝ) /
        (Nat.gcd (D / divGcdSeq (p * q) D (D.size + 1)) (p * q - 1) : ℝ) ^ 2 <
        (divGcdSeq (p * q) D (D.size + 1) : ℝ) ∧
      phiFromDivGcd (p * q) D = (p * q).totient ∧
      factorFromDivGcd (p * q) D = (p, q) := by
  have hp : Nat.Prime 11 := by decide
  have hq : Nat.Prime 19 := by decide
  have hD : 90 ∣ Nat.lcm (11 - 1) (19 - 1) := by decide
  have hDlim : divGcdSeq (11 * 19) 90 (Nat.size 90 + 1) = 45 := by decide
  have hF : Nat.gcd (90 / divGcdSeq (11 * 19) 90 (Nat.size 90 + 1)) (11 * 19 - 1) = 2 := by
    rw [hDlim]; decide
  have hbound :
      ((11 - 1 + (19 - 1) : ℕ) : ℝ) /
        (Nat.gcd (90 / divGcdSeq (11 * 19) 90 (Nat.size 90 + 1)) (11 * 19 - 1) : ℝ) ^ 2 <
        (divGcdSeq (11 * 19) 90 (Nat.size 90 + 1) : ℝ) := by
    rw [hF, hDlim]
    norm_num
  refine ⟨11, 19, 90, hp, hq, by decide, hD, hbound,
    phiFromDivGcd_eq hp hq (by decide) hD hbound,
    factorFromDivGcd_eq hp hq (by decide) hD hbound⟩

end Papers.arxiv_2406_04061
