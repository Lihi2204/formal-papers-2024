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

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2406_04061.Factoring
public import Papers.arxiv_2406_04061.OrderCounting

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Foundations.NumberTheory.CentralBinomPrimes
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_04061.DivisorBound

/-!
# Section 3 (Part 2) & Section 4: Random Order Oracle, Main Theorem, and Single-Query Algorithm

Formalization of Definition 3.8, Theorem 3.9 (`th:principal`, `main.tex` L353–393), and the
Section 4 algorithm (`sec:alg`, `main.tex` L395–408) of Dieulefait and Urróz,
*Computing $\varphi(N)$ for an RSA module with a single quantum query* (`arXiv:2406.04061`),
proved unconditionally under standard Lean axioms.

## Main definitions

- `oraclePairSet`: the pair set `C = {(a, d) : a ∈ (ℤ/Nℤ)ˣ, d ∣ [p - 1, q - 1], ord_N(a) = d}`
  (Definition 3.8, `main.tex` L353–354).
- `orderOracle`: the random oracle `O` selecting uniformly at random from `C` and returning `d`,
  modeled as a `PMF ℕ`.
- `computePhiFromOrder`: the four-step Section 4 algorithm (`main.tex` L398–405):
  `w := gcd x (N - 1)`, `D := x * w`, `X := (N + 1) / D`, output `X * D`.
- `factorFromOrder`: recovery of `(p, q)` from `N` and `computePhiFromOrder N x`.
- `principalConstant`: the explicit threshold `K(ε) = exp (3 / ε) / log 2` (`main.tex` L375).

## Main results

- `orderOracle_apply`: `P(x) = N(x) / φ(N)` (`main.tex` L358).
- `computePhiFromOrder_eq_of_large_count` / `computePhiFromOrder_eq_of_large_order`: deterministic
  correctness of the Section 4 algorithm whenever `N(x) ≥ 4 √N` or `x ≥ 4 √N`.
- `computableInPolyTime_computePhiFromOrder` / `computableInPolyTime_factorFromOrder`:
  polynomial-time Turing machine complexity of the Section 4 algorithm.
- `principal_theorem`: **Theorem 3.9 (`th:principal`, `main.tex` L355–393)** — polynomial-time
  computation of `φ(N)` and factorization of `N = p * q` with probability at least
  `1 - 1 / N^(1/2 - ε)` using a single call to `O`, for all `L > exp (3 / ε) / log 2`.
- `principal_theorem_nonvacuity`: unconditional non-degenerate intended-domain witness in the
  nontrivial regime `ε = 1 / 4` (`1 - 1 / N^(1/4) > 0`).
-/

public section

namespace Papers.arxiv_2406_04061

open Turing.MultiTapeTM

/-! ### Definition 3.8 (`main.tex` L353–354): The Random Order Oracle `O` -/

/-- Every unit `a ∈ (ℤ/(p*q)ℤ)ˣ` for distinct primes `p ≠ q` has multiplicative order dividing
`lcm (p - 1) (q - 1)`. -/
theorem orderOf_dvd_lcm_of_rsa {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a : (ZMod (p * q))ˣ) :
    orderOf a ∣ Nat.lcm (p - 1) (q - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  let e : (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have hord : orderOf a = Nat.lcm (orderOf (e a).1) (orderOf (e a).2) := by
    rw [← MulEquiv.orderOf_eq e a, Prod.orderOf]
  have h1 : orderOf (e a).1 ∣ p - 1 := by
    have := orderOf_dvd_card (x := (e a).1)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at this
  have h2 : orderOf (e a).2 ∣ q - 1 := by
    have := orderOf_dvd_card (x := (e a).2)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at this
  rw [hord]
  exact Nat.lcm_dvd (dvd_trans h1 (Nat.dvd_lcm_left _ _)) (dvd_trans h2 (Nat.dvd_lcm_right _ _))

/-- The finite set `C = {(a, d) : a ∈ (ℤ/Nℤ)ˣ, d ∣ [p - 1, q - 1], ord_N(a) = d}`
from Definition 3.8 (`main.tex` L353–354). -/
noncomputable def oraclePairSet (p q : ℕ) [NeZero (p * q)] :
    Finset ((ZMod (p * q))ˣ × ℕ) := by
  classical
  exact ((Finset.univ : Finset (ZMod (p * q))ˣ) ×ˢ (Nat.lcm (p - 1) (q - 1)).divisors).filter
    (fun ad ↦ orderOf ad.1 = ad.2)

/-- Membership characterization of `oraclePairSet`. -/
theorem mem_oraclePairSet {p q : ℕ} [NeZero (p * q)] (ad : (ZMod (p * q))ˣ × ℕ) :
    ad ∈ oraclePairSet p q ↔
      (ad.2 ∣ Nat.lcm (p - 1) (q - 1) ∧ Nat.lcm (p - 1) (q - 1) ≠ 0) ∧ orderOf ad.1 = ad.2 := by
  classical
  unfold oraclePairSet
  simp [Nat.mem_divisors]

/-- `oraclePairSet p q` is nonempty whenever `p` and `q` are primes (witnessed by `(1, 1)`). -/
theorem oraclePairSet_nonempty {p q : ℕ} (hp : p.Prime) (hq : q.Prime) [NeZero (p * q)] :
    (oraclePairSet p q).Nonempty := by
  refine ⟨(1, 1), (mem_oraclePairSet _).mpr ?_⟩
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  exact ⟨⟨one_dvd _, hLne⟩, orderOf_one⟩

/-- For distinct primes `p ≠ q`, `#C = φ(p * q)`. -/
theorem card_oraclePairSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    [NeZero (p * q)] :
    (oraclePairSet p q).card = (p * q).totient := by
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hbij : (oraclePairSet p q).card = (Finset.univ : Finset (ZMod (p * q))ˣ).card := by
    refine Finset.card_bij (fun ad _ ↦ ad.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ad₁ h₁ ad₂ h₂ heq
      have h1 := ((mem_oraclePairSet ad₁).mp h₁).2
      have h2 := ((mem_oraclePairSet ad₂).mp h₂).2
      exact Prod.ext heq (by rw [← h1, ← h2, heq])
    · intro a _
      exact ⟨(a, orderOf a),
        (mem_oraclePairSet _).mpr ⟨⟨orderOf_dvd_lcm_of_rsa hp hq hpq a, hLne⟩, rfl⟩, rfl⟩
  rw [hbij, Finset.card_univ, ZMod.card_units_eq_totient]

/-- **Definition 3.8 (`main.tex` L353–354):**
The random oracle `O` selecting a pair `(a, d)` uniformly at random from `C = oraclePairSet p q`
and returning `d`. -/
noncomputable def orderOracle (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : PMF ℕ :=
  have : NeZero (p * q) := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
  (Cslib.Probability.PMF.uniformOfFinset (oraclePairSet p q)
    (oraclePairSet_nonempty hp hq)).map Prod.snd

/-- The cardinality of the fiber `{ad ∈ C : ad.2 = x}` equals `orderCount (p * q) x`. -/
private theorem card_oraclePairSet_fiber {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    [NeZero (p * q)] (x : ℕ) :
    ((oraclePairSet p q).filter (fun ad ↦ ad.2 = x)).card = orderCount (p * q) x := by
  classical
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  rw [orderCount_eq_card_filter]
  refine Finset.card_bij (fun ad _ ↦ ad.1) ?_ ?_ ?_
  · intro ad had
    rcases Finset.mem_filter.mp had with ⟨hC, hx⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ((mem_oraclePairSet ad).mp hC).2.trans hx⟩
  · intro ad₁ h₁ ad₂ h₂ heq
    have hx₁ : ad₁.2 = x := (Finset.mem_filter.mp h₁).2
    have hx₂ : ad₂.2 = x := (Finset.mem_filter.mp h₂).2
    exact Prod.ext heq (hx₁.trans hx₂.symm)
  · intro a ha
    have hord : orderOf a = x := (Finset.mem_filter.mp ha).2
    refine ⟨(a, x), Finset.mem_filter.mpr ⟨(mem_oraclePairSet _).mpr ?_, rfl⟩, rfl⟩
    exact ⟨⟨hord ▸ orderOf_dvd_lcm_of_rsa hp hq hpq a, hLne⟩, hord⟩

/-- Exact probability formula `P(x) = N(x) / φ(N)` (`main.tex` L358). -/
theorem orderOracle_apply {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (x : ℕ) :
    (orderOracle p q hp hq x).toReal =
      (orderCount (p * q) x : ℝ) / ((p * q).totient : ℝ) := by
  have : NeZero (p * q) := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
  have hsingle : orderOracle p q hp hq x = (orderOracle p q hp hq).toOuterMeasure {x} :=
    (PMF.toOuterMeasure_apply_singleton _ x).symm
  rw [hsingle]
  unfold orderOracle
  rw [PMF.toOuterMeasure_map_apply]
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hfilt : (oraclePairSet p q).filter (fun ad ↦ ad ∈ Prod.snd ⁻¹' ({x} : Set ℕ)) =
      (oraclePairSet p q).filter (fun ad ↦ ad.2 = x) := by
    ext ad
    simp
  rw [hfilt, card_oraclePairSet_fiber hp hq hpq x, card_oraclePairSet hp hq hpq]

/-! ### Section 4 Algorithm (`sec:alg`, `main.tex` L395–408) -/

/-- **Section 4 Algorithm (`main.tex` L398–405):**
Given an RSA modulus `N` and an order `x`, compute:
1. `w := gcd x (N - 1)`
2. `D := x * w`
3. `X := (N + 1) / D`
4. Output `X * D = phiFromLargeDivisor N D`. -/
@[expose]
def computePhiFromOrder (N x : ℕ) : ℕ :=
  let w := Nat.gcd x (N - 1)
  let D := x * w
  phiFromLargeDivisor N D

/-- Full factoring algorithm from a single order query `x`: compute `φ(N)` via
`computePhiFromOrder` and recover `(p, q)` via `recoverFactors`. -/
@[expose]
def factorFromOrder (N x : ℕ) : ℕ × ℕ :=
  recoverFactors N (computePhiFromOrder N x)

/-- Polynomial-time computability of `computePhiFromOrder` (Section 4). -/
theorem computableInPolyTime_computePhiFromOrder :
    ComputableInPolyTime (fun z : ℕ × ℕ ↦ computePhiFromOrder z.1 z.2)
      (encPair encNat encNat) encNat := by
  have hN : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.1) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.fst encNat encNat
  have hx : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.snd encNat encNat
  have hw : ComputableInPolyTime (fun z : ℕ × ℕ ↦ Nat.gcd z.2 (z.1 - 1))
      (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_gcd' hx
      (ComputableInPolyTime.binary_sub' hN (ComputableInPolyTime.const 1))
  have hD : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.2 * Nat.gcd z.2 (z.1 - 1))
      (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_mul' hx hw
  exact computableInPolyTime_phiFromLargeDivisor' hN hD

/-- Polynomial-time computability of `factorFromOrder` (Section 4). -/
theorem computableInPolyTime_factorFromOrder :
    ComputableInPolyTime (fun z : ℕ × ℕ ↦ factorFromOrder z.1 z.2)
      (encPair encNat encNat) (encPair encNat encNat) :=
  computableInPolyTime_recoverFactors' (ComputableInPolyTime.fst encNat encNat)
    computableInPolyTime_computePhiFromOrder

/-- Helper: if `2^(L - 1) < p < q < 2^L`, then `2^(L + 1) ≤ 4 * √(p * q)`. -/
private theorem two_pow_succ_le_four_mul_sqrt {p q L : ℕ}
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hp1 : 1 ≤ L) :
    ((2 ^ (L + 1) : ℕ) : ℝ) ≤ 4 * Real.sqrt ((p * q : ℕ) : ℝ) := by
  have h1 : 2 ^ (L - 1) * 2 ^ (L - 1) < p * q :=
    Nat.mul_lt_mul'' hpL (lt_trans hpL hpq)
  have hsq : ((2 ^ (L - 1) : ℕ) : ℝ) ≤ Real.sqrt ((p * q : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((2 ^ (L - 1) : ℕ) : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact_mod_cast h1.le
  have hpow : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [hpow, Nat.cast_mul, show ((4 : ℕ) : ℝ) = 4 by norm_num]
  linarith

/-- Deterministic success criterion (Branch 1, `main.tex` L363): if `x ∣ [p - 1, q - 1]` and
`x ≥ 4 √N`, then the Section 4 algorithm computes `φ(N)` and factors `N`. -/
theorem computePhiFromOrder_eq_of_large_order {p q L x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L)
    (hx : x ∣ Nat.lcm (p - 1) (q - 1)) (hbig : 4 * Real.sqrt ((p * q : ℕ) : ℝ) ≤ (x : ℝ)) :
    computePhiFromOrder (p * q) x = (p * q).totient ∧
      factorFromOrder (p * q) x = (p, q) := by
  have hL1 : 1 ≤ L := by
    cases L with
    | zero => have := hp.two_le; simp at hqL; omega
    | succ _ => exact Nat.succ_pos _
  have hLne : Nat.lcm (p - 1) (q - 1) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hxpos : 0 < x := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hLne hx)
  set D := x * Nat.gcd x (p * q - 1)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hphi_eq : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hD_dvd : D ∣ (p - 1) * (q - 1) := by
    rw [← hphi_eq]
    exact mul_gcd_sub_one_dvd_totient hp hq hpq.ne hx
  obtain ⟨X, hX⟩ := hD_dvd
  have hD_ge_x : x ≤ D := Nat.le_mul_of_pos_right x (Nat.gcd_pos_of_pos_left _ hxpos)
  have h2pow_le : 2 ^ (L + 1) ≤ D := by
    have hR : ((2 ^ (L + 1) : ℕ) : ℝ) ≤ (D : ℝ) :=
      le_trans (two_pow_succ_le_four_mul_sqrt hpL hpq hL1)
        (le_trans hbig (by exact_mod_cast hD_ge_x))
    exact_mod_cast hR
  have hphi : computePhiFromOrder (p * q) x = (p * q).totient := by
    change phiFromLargeDivisor (p * q) D = (p * q).totient
    exact (totient_eq_of_large_divisor hp hq hpq hqL.le hX.symm h2pow_le).symm
  refine ⟨hphi, ?_⟩
  unfold factorFromOrder
  rw [hphi, recoverFactors_eq hp hq hpq]

/-- Deterministic success criterion (Branch 2, `main.tex` L379–392): if `x ∣ [p - 1, q - 1]` and
`N(x) ≥ 4 √N`, then `D = x * (x, N - 1) ≥ 4 √N > 2^(L + 1)`, so the Section 4 algorithm computes
`φ(N)` and factors `N`. -/
theorem computePhiFromOrder_eq_of_large_count {p q L x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L)
    (hx : x ∣ Nat.lcm (p - 1) (q - 1))
    (hbig : 4 * Real.sqrt ((p * q : ℕ) : ℝ) ≤ (orderCount (p * q) x : ℝ)) :
    computePhiFromOrder (p * q) x = (p * q).totient ∧
      factorFromOrder (p * q) x = (p, q) := by
  have hL1 : 1 ≤ L := by
    cases L with
    | zero => have := hp.two_le; simp at hqL; omega
    | succ _ => exact Nat.succ_pos _
  set D := x * Nat.gcd x (p * q - 1)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hphi_eq : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hD_dvd : D ∣ (p - 1) * (q - 1) := by
    rw [← hphi_eq]
    exact mul_gcd_sub_one_dvd_totient hp hq hpq.ne hx
  obtain ⟨X, hX⟩ := hD_dvd
  have hNx_le_D : orderCount (p * q) x ≤ D := orderCount_le_mul_gcd hp hq hpq.ne hx
  have h2pow_le : 2 ^ (L + 1) ≤ D := by
    have hR : ((2 ^ (L + 1) : ℕ) : ℝ) ≤ (D : ℝ) :=
      le_trans (two_pow_succ_le_four_mul_sqrt hpL hpq hL1)
        (le_trans hbig (by exact_mod_cast hNx_le_D))
    exact_mod_cast hR
  have hphi : computePhiFromOrder (p * q) x = (p * q).totient := by
    change phiFromLargeDivisor (p * q) D = (p * q).totient
    exact (totient_eq_of_large_divisor hp hq hpq hqL.le hX.symm h2pow_le).symm
  refine ⟨hphi, ?_⟩
  unfold factorFromOrder
  rw [hphi, recoverFactors_eq hp hq hpq]

/-! ### Theorem 3.9 (`th:principal`, `main.tex` L355–393) -/

/-- Explicit threshold constant `K(ε) = exp (3 / ε) / log 2` from the proof of Theorem 3.9
(`th:principal`, `main.tex` L375). -/
@[expose]
noncomputable def principalConstant (ε : ℝ) : ℝ :=
  Real.exp (3 / ε) / Real.log 2

/-- Lower bound `φ(N) > N / 4` for `L`-bit RSA moduli `N = p * q` (`main.tex` L364–367). -/
private theorem totient_gt_div_four {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L) :
    ((p * q : ℕ) : ℝ) / 4 < ((p * q).totient : ℝ) := by
  have hL3 : 3 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases L
    · simp at hqL; omega
    · simp at hqL; omega
    · simp at hpL hqL; omega
  have hp5 : 5 ≤ p := by
    have h4 : 4 ≤ 2 ^ (L - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hq7 : 7 ≤ q := by
    have h6 : q ≠ 6 := by intro h; rw [h] at hq; exact absurd hq (by decide)
    omega
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hphi_eq : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hnat : p * q < 4 * ((p - 1) * (q - 1)) := by
    have : 4 ≤ p - 1 := by omega
    have h2 : 6 ≤ q - 1 := by omega
    have h3 : p = (p - 1) + 1 := by omega
    have h4 : q = (q - 1) + 1 := by omega
    nlinarith
  rw [hphi_eq, div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have : ((p * q : ℕ) : ℝ) < 4 * (((p - 1) * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Theorem 3.9 (`th:principal`, `main.tex` L355–393):**
Let `ε > 0`, `K = exp (3 / ε) / log 2`, and `L > K` be a positive integer. For any `L`-bit primes
`2^(L - 1) < p < q < 2^L` and `N = p * q`, the Section 4 algorithm computes `φ(N)` and factors `N`
in polynomial time with probability at least `1 - 1 / N^(1/2 - ε)` using a single call to the
random order oracle `O`. -/
theorem principal_theorem {ε : ℝ} (hε : 0 < ε) {L p q : ℕ}
    (hL : principalConstant ε < (L : ℝ))
    (hp : p.Prime) (hq : q.Prime) (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L) :
    ComputableInPolyTime
        (fun z : ℕ × ℕ ↦ (computePhiFromOrder z.1 z.2, factorFromOrder z.1 z.2))
        (encPair encNat encNat) (encPair encNat (encPair encNat encNat)) ∧
      1 - 1 / ((p * q : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤
        ((orderOracle p q hp hq).toOuterMeasure
          {x | computePhiFromOrder (p * q) x = (p * q).totient ∧
            factorFromOrder (p * q) x = (p, q)}).toReal := by
  refine ⟨ComputableInPolyTime.pair computableInPolyTime_computePhiFromOrder
    computableInPolyTime_factorFromOrder, ?_⟩
  set N := p * q
  set S : Set ℕ := {x | computePhiFromOrder N x = N.totient ∧ factorFromOrder N x = (p, q)}
  have : NeZero N := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
  -- Case 1: `ε ≥ 1 / 2`, where `1 - 1 / N^(1/2 - ε) ≤ 0`.
  by_cases hε_half : 1 / 2 ≤ ε
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hp.pos hq.pos).ne'
      exact_mod_cast this
    have hpow_le : ((N : ℝ) ^ ((1 : ℝ) / 2 - ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2 - ε) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hge1 : 1 ≤ 1 / (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := (one_le_div hpow_pos).mpr hpow_le
    have hnonneg : 0 ≤ ((orderOracle p q hp hq).toOuterMeasure S).toReal :=
      ENNReal.toReal_nonneg
    linarith
  -- Case 2: `0 < ε < 1 / 2`.
  · push Not at hε_half
    -- Express the success probability via `1 - failCard / φ(N)`.
    have hprob_eq :
        ((orderOracle p q hp hq).toOuterMeasure S).toReal =
          1 - (((oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S)).card : ℝ) / (N.totient : ℝ) := by
      unfold orderOracle
      rw [PMF.toOuterMeasure_map_apply]
      classical
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
        card_oraclePairSet hp hq hpq.ne]
      have hpart :
          ((oraclePairSet p q).filter (fun ad ↦ ad ∈ Prod.snd ⁻¹' S)).card +
            ((oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S)).card =
          (oraclePairSet p q).card := by
        have h1 : (oraclePairSet p q).filter (fun ad ↦ ad ∈ Prod.snd ⁻¹' S) =
            (oraclePairSet p q).filter (fun ad ↦ ad.2 ∈ S) := by ext ad; simp
        rw [h1]
        exact Finset.card_filter_add_card_filter_not (s := oraclePairSet p q)
          (p := fun ad ↦ ad.2 ∈ S)
      rw [card_oraclePairSet hp hq hpq.ne] at hpart
      have hphi_pos : (0 : ℝ) < (N.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hp.pos hq.pos)
      have hpartR : (((oraclePairSet p q).filter (fun ad ↦ ad ∈ Prod.snd ⁻¹' S)).card : ℝ) +
          (((oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S)).card : ℝ) = ((p * q).totient : ℝ) := by
        exact_mod_cast hpart
      dsimp only [N] at hphi_pos ⊢
      field_simp [hphi_pos.ne']
      linarith
    rw [hprob_eq]
    suffices hfail :
        (((oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S)).card : ℝ) / (N.totient : ℝ) ≤
          1 / (N : ℝ) ^ ((1 : ℝ) / 2 - ε) by linarith
    -- Partition failing pairs by `x = ad.2 ∣ lcm (p - 1) (q - 1)`.
    set m := Nat.lcm (p - 1) (q - 1)
    have hm_pos : 1 ≤ m :=
      Nat.one_le_iff_ne_zero.mpr
        (Nat.lcm_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' (Nat.sub_pos_of_lt hq.one_lt).ne')
    classical
    have hfail_card :
        ((oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S)).card =
          ∑ x ∈ m.divisors.filter (fun x ↦ x ∉ S), orderCount N x := by
      have hbi :
          (oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S) =
            (m.divisors.filter (fun x ↦ x ∉ S)).biUnion
              (fun x ↦ (oraclePairSet p q).filter (fun ad ↦ ad.2 = x)) := by
        ext ⟨a, d⟩
        simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
        constructor
        · rintro ⟨hC, hnotS⟩
          have hd := ((mem_oraclePairSet (a, d)).mp hC).1
          exact ⟨d, ⟨hd, hnotS⟩, hC, rfl⟩
        · rintro ⟨x, ⟨_, hnotS⟩, hC, rfl⟩
          exact ⟨hC, hnotS⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ card_oraclePairSet_fiber hp hq hpq.ne x
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ad h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    -- Every failing order `x` has `orderCount N x < 4 * √N`.
    have hfail_sum_le :
        (((oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S)).card : ℝ) ≤
          (m.divisors.card : ℝ) * (4 * Real.sqrt (N : ℝ)) := by
      rw [hfail_card]
      push_cast
      calc
        ∑ x ∈ m.divisors.filter (fun x ↦ x ∉ S), (orderCount N x : ℝ)
            ≤ ∑ _x ∈ m.divisors.filter (fun x ↦ x ∉ S), (4 * Real.sqrt (N : ℝ)) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              rcases Finset.mem_filter.mp hx with ⟨hxdvd, hnotS⟩
              have hdvd : x ∣ m := (Nat.mem_divisors.mp hxdvd).1
              by_contra hlt
              push Not at hlt
              exact hnotS (computePhiFromOrder_eq_of_large_count hp hq hpL hpq hqL hdvd hlt.le)
        _ = ((m.divisors.filter (fun x ↦ x ∉ S)).card : ℝ) * (4 * Real.sqrt (N : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m.divisors.card : ℝ) * (4 * Real.sqrt (N : ℝ)) := by
              have hcard_le : ((m.divisors.filter (fun x ↦ x ∉ S)).card : ℝ) ≤
                  (m.divisors.card : ℝ) := by
                exact_mod_cast Finset.card_filter_le m.divisors _
              exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    -- Apply `φ(N) > N / 4` and the explicit divisor bound `16 * τ(m) < N ^ ε`.
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
    have hphi_gt : (N : ℝ) / 4 < (N.totient : ℝ) := totient_gt_div_four hp hq hpL hpq hqL
    have hN_gt_4pow : 4 ^ (L - 1) < N := by
      have h1 : 2 ^ (L - 1) * 2 ^ (L - 1) < p * q := Nat.mul_lt_mul'' hpL (lt_trans hpL hpq)
      have h4 : 4 ^ (L - 1) = 2 ^ (L - 1) * 2 ^ (L - 1) := by
        rw [← mul_pow]; norm_num
      omega
    have hm_le_N : m ≤ N := by
      have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
      have hdvd_phi : m ∣ N.totient := by
        rw [show N = p * q from rfl, Nat.totient_mul hcop, Nat.totient_prime hp,
          Nat.totient_prime hq, ← Nat.gcd_mul_lcm (p - 1) (q - 1)]
        exact dvd_mul_left _ _
      exact le_trans (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hp.pos hq.pos)) hdvd_phi)
        (Nat.totient_le N)
    have hdiv_bound : 16 * (m.divisors.card : ℝ) < (N : ℝ) ^ ε :=
      sixteen_mul_card_divisors_lt_rpow hε hε_half hL hN_gt_4pow hm_pos hm_le_N
    have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (N : ℝ)
    have hrpow_div : (N : ℝ) ^ ε / (N : ℝ) ^ ((1 : ℝ) / 2) =
        1 / (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
      rw [← Real.rpow_sub hN_pos]
      conv_rhs => rw [one_div, ← Real.rpow_neg hN_pos.le]
      congr 1
      ring
    calc
      (((oraclePairSet p q).filter (fun ad ↦ ad.2 ∉ S)).card : ℝ) / (N.totient : ℝ)
          ≤ ((m.divisors.card : ℝ) * (4 * Real.sqrt (N : ℝ))) / ((N : ℝ) / 4) := by
            exact div_le_div₀ (by positivity) hfail_sum_le (by positivity) hphi_gt.le
      _ = (16 * (m.divisors.card : ℝ)) / Real.sqrt (N : ℝ) := by
            have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
            have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
            field_simp [hsqN_ne]
            rw [hsqN]
            ring
      _ ≤ (N : ℝ) ^ ε / Real.sqrt (N : ℝ) := by
            exact div_le_div_of_nonneg_right hdiv_bound.le (by positivity)
      _ = 1 / (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
            rw [hsqrt_eq, hrpow_div]

/-! ### Unconditional Non-Degenerate Intended-Domain Witness for Theorem 3.9 -/

/-- Auxiliary exponential inequality: `9 * (2 * m + 2) ≤ 2 * 2 ^ m` for every `m ≥ 10`. -/
private theorem nine_mul_le_two_mul_pow {m : ℕ} (hm : 10 ≤ m) :
    9 * (2 * m + 2) ≤ 2 * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 18 ≤ 2 * 2 ^ k := by
      have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have : 2 * 2 ^ (k + 1) = 2 * 2 ^ k + 2 * 2 ^ k := by ring
    omega

/-- For every `L ≥ 21`, there exist two distinct `L`-bit primes `2^(L - 1) < p < q < 2^L`,
proved unconditionally from `CslibFrontier.Foundations.NumberTheory.CentralBinomPrimes`. -/
private theorem exists_two_primes_of_bitlength {L : ℕ} (hL : 21 ≤ L) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 ^ (L - 1) < p ∧ p < q ∧ q < 2 ^ L := by
  set k := L - 1
  have hk20 : 20 ≤ k := by omega
  set n := 2 ^ k
  have hn4 : 4 ≤ n := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hcb_lo : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn4
  have hcb_hi := Nat.centralBinom_le_pow_card_primes_Ioc n (by omega)
  set S := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hcard_ge2 : 2 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hle1 : S.card ≤ 1 := by omega
    have hpow_le : (2 * n) ^ S.card ≤ 2 * n := by
      calc (2 * n) ^ S.card ≤ (2 * n) ^ 1 := Nat.pow_le_pow_right (by omega) hle1
      _ = 2 * n := pow_one _
    have h1 : 4 ^ n < n * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) := by
      have hmul : n * n.centralBinom ≤
          n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ S.card) :=
        Nat.mul_le_mul_left n hcb_hi
      have hmul2 :
          n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ S.card) ≤
            n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n)) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ hpow_le)
      have hre : n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n)) =
          n * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) := by ring
      omega
    have h2n : 2 * n = 2 ^ (k + 1) := by dsimp [n]; ring
    have hsqrt_le : Nat.sqrt (2 * n) ≤ 2 ^ (k / 2 + 1) := by
      have hle_sq : 2 * n ≤ (2 ^ (k / 2 + 1)) ^ 2 := by
        rw [h2n, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc
        Nat.sqrt (2 * n) ≤ Nat.sqrt ((2 ^ (k / 2 + 1)) ^ 2) := Nat.sqrt_le_sqrt hle_sq
        _ = 2 ^ (k / 2 + 1) := Nat.sqrt_eq' _
    have hfac_le : n * (2 * n) ^ Nat.sqrt (2 * n) * (2 * n) ≤
        2 ^ ((k + 1) * (2 ^ (k / 2 + 1) + 2)) := by
      have hn_le : n ≤ 2 ^ (k + 1) := by
        dsimp [n]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hsqrt_le' : Nat.sqrt (2 ^ (k + 1)) ≤ 2 ^ (k / 2 + 1) := h2n ▸ hsqrt_le
      calc
        n * (2 * n) ^ Nat.sqrt (2 * n) * (2 * n)
            ≤ 2 ^ (k + 1) * (2 ^ (k + 1)) ^ (2 ^ (k / 2 + 1)) * 2 ^ (k + 1) := by
              rw [h2n]
              exact Nat.mul_le_mul_right _
                (Nat.mul_le_mul hn_le (Nat.pow_le_pow_right (by positivity) hsqrt_le'))
        _ = (2 ^ (k + 1)) ^ (2 ^ (k / 2 + 1) + 2) := by ring
        _ = 2 ^ ((k + 1) * (2 ^ (k / 2 + 1) + 2)) := by rw [← pow_mul]
    have hexp_le : (k + 1) * (2 ^ (k / 2 + 1) + 2) + 2 * (2 * n / 3) ≤ 2 * n := by
      have hnine := nine_mul_le_two_mul_pow (m := k / 2) (by omega)
      have hk_bound : k + 1 ≤ 2 * (k / 2) + 2 := by omega
      have hhalf_sq : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ n := by
        dsimp [n]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpart : 3 * ((k + 1) * (2 ^ (k / 2 + 1) + 2)) ≤ 2 * n := by
        have hstep1 : 2 ^ (k / 2 + 1) + 2 ≤ 3 * 2 ^ (k / 2) := by
          have : 2 ≤ 2 ^ (k / 2) := by
            calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ (k / 2 + 1) = 2 * 2 ^ (k / 2) := by ring
          omega
        calc
          3 * ((k + 1) * (2 ^ (k / 2 + 1) + 2))
              ≤ 3 * ((2 * (k / 2) + 2) * (3 * 2 ^ (k / 2))) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul hk_bound hstep1)
          _ = 9 * (2 * (k / 2) + 2) * 2 ^ (k / 2) := by ring
          _ ≤ (2 * 2 ^ (k / 2)) * 2 ^ (k / 2) := Nat.mul_le_mul_right _ hnine
          _ = 2 * (2 ^ (k / 2) * 2 ^ (k / 2)) := by ring
          _ ≤ 2 * n := Nat.mul_le_mul_left 2 hhalf_sq
      omega
    have h4_eq : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h4_third : 4 ^ (2 * n / 3) = 2 ^ (2 * (2 * n / 3)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hbound : n * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ≤ 4 ^ n := by
      calc
        n * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n)
            = (n * (2 * n) ^ Nat.sqrt (2 * n) * (2 * n)) * 4 ^ (2 * n / 3) := by ring
        _ ≤ 2 ^ ((k + 1) * (2 ^ (k / 2 + 1) + 2)) * 2 ^ (2 * (2 * n / 3)) := by
              rw [h4_third]; exact Nat.mul_le_mul_right _ hfac_le
        _ = 2 ^ ((k + 1) * (2 ^ (k / 2 + 1) + 2) + 2 * (2 * n / 3)) := by rw [← pow_add]
        _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) hexp_le
        _ = 4 ^ n := h4_eq.symm
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h2n_eq : 2 * n = 2 ^ L := by
    dsimp [n, k]
    cases L with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have hnot_prime_2L : ¬ (2 ^ L).Prime := by
    intro hpr
    have h2dvd : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
    rcases hpr.eq_one_or_self_of_dvd 2 h2dvd with h | h
    · omega
    · have : 4 ≤ 2 ^ L := by
        calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have ha_mem := Finset.mem_filter.mp ha
  have hb_mem := Finset.mem_filter.mp hb
  have ha_Ioc := Finset.mem_Ioc.mp ha_mem.1
  have hb_Ioc := Finset.mem_Ioc.mp hb_mem.1
  have ha_lt : a < 2 ^ L :=
    lt_of_le_of_ne (h2n_eq ▸ ha_Ioc.2) (fun h ↦ hnot_prime_2L (h ▸ ha_mem.2))
  have hb_lt : b < 2 ^ L :=
    lt_of_le_of_ne (h2n_eq ▸ hb_Ioc.2) (fun h ↦ hnot_prime_2L (h ▸ hb_mem.2))
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, ha_mem.2, hb_mem.2, ha_Ioc.1, h, hb_lt⟩
  · exact ⟨b, a, hb_mem.2, ha_mem.2, hb_Ioc.1, h, ha_lt⟩

/-- **Joint non-vacuity witness for Theorem 3.9 (`th:principal`) in the nontrivial regime
`ε = 1 / 4`:** there exist `L > principalConstant (1 / 4)` and `L`-bit primes `p < q`
satisfying all hypotheses of `principal_theorem`, with strictly positive success bound
`0 < 1 - 1 / (p * q)^(1/4)`. -/
theorem principal_theorem_nonvacuity :
    ∃ (L p q : ℕ) (hp : p.Prime) (hq : q.Prime),
      principalConstant (1 / 4 : ℝ) < (L : ℝ) ∧
        2 ^ (L - 1) < p ∧ p < q ∧ q < 2 ^ L ∧
        0 < 1 - 1 / ((p * q : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - (1 / 4 : ℝ)) ∧
        1 - 1 / ((p * q : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - (1 / 4 : ℝ)) ≤
          ((orderOracle p q hp hq).toOuterMeasure
            {x | computePhiFromOrder (p * q) x = (p * q).totient ∧
              factorFromOrder (p * q) x = (p, q)}).toReal := by
  set L := max 21 (Nat.floor (principalConstant (1 / 4 : ℝ)) + 1)
  have hL21 : 21 ≤ L := le_max_left _ _
  have hL_gt : principalConstant (1 / 4 : ℝ) < (L : ℝ) := by
    have h1 : principalConstant (1 / 4 : ℝ) < (Nat.floor (principalConstant (1 / 4 : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (Nat.floor (principalConstant (1 / 4 : ℝ)) + 1 : ℕ) ≤ L := le_max_right _ _
    have h2R : ((Nat.floor (principalConstant (1 / 4 : ℝ)) : ℝ) + 1) ≤ (L : ℝ) := by
      exact_mod_cast h2
    linarith
  obtain ⟨p, q, hp, hq, hpL, hpq, hqL⟩ := exists_two_primes_of_bitlength hL21
  have hN_gt1 : (1 : ℝ) < ((p * q : ℕ) : ℝ) := by
    have : 1 < p * q := by have := hp.two_le; have := hq.two_le; nlinarith
    exact_mod_cast this
  have hpow_gt1 : (1 : ℝ) < ((p * q : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - (1 / 4 : ℝ)) :=
    Real.one_lt_rpow hN_gt1 (by norm_num)
  have hpos_prob : 0 < 1 - 1 / ((p * q : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - (1 / 4 : ℝ)) := by
    have hlt1 : 1 / ((p * q : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - (1 / 4 : ℝ)) < 1 :=
      (div_lt_one (by linarith)).mpr hpow_gt1
    linarith
  exact ⟨L, p, q, hp, hq, hL_gt, hpL, hpq, hqL, hpos_prob,
    (principal_theorem (by norm_num : (0 : ℝ) < 1 / 4) hL_gt hp hq hpL hpq hqL).2⟩

end Papers.arxiv_2406_04061
