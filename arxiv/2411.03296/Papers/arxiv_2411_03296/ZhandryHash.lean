module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent.Polynomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2411_03296.BiNCQuantumEasiness

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k`-Wise Independent Hash Family, Zhandry's `2q`-Wise Lemma, and Disentangling Unitary

This module constructs the explicit `λ(n) = n^2`-wise independent polynomial hash family over
`GaloisField 2 d` (`main.tex:903-908`), proves Zhandry's `2q`-wise independence indistinguishability
lemma (`lem: zhandry`, `main.tex:936-941`) via `Cslib.Probability.IsKWiseIndependentHash`, and
builds the `6`-bit Householder disentangling unitary `vU0` used in Algorithm 3
(`alg:smp_protocol for TbNC`, `main.tex:943-996`) of *Quantum Communication Advantage in TFNP*
(`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.and6`, `Papers.arxiv_2411_03296.xorBits`,
  `Papers.arxiv_2411_03296.xorOracle`, `Papers.arxiv_2411_03296.and6Oracle`: 6-bit oracle
  expansion, pointwise XOR masking, and 6-bit conjunction simulating `p = 2^{-6}`.
* `Papers.arxiv_2411_03296.HashKey`, `Papers.arxiv_2411_03296.hashEval`: explicit
  `n^2`-wise independent polynomial hash family with key length `keyBits P = O(n^4)`.
* `Papers.arxiv_2411_03296.householderReflect`, `Papers.arxiv_2411_03296.vU0`: unitary
  Householder reflection mapping `|u_0⟩ = 63^{-1/2} ∑_{b ≠ 1^6} |b⟩` to `|0^6⟩`.

## Main results

* `Papers.arxiv_2411_03296.map_and6Oracle_uniform`: pushing uniform 6-bit oracles through
  `and6Oracle` yields `pBiasedOracle n Alpha (1 / 64)`.
* `Papers.arxiv_2411_03296.isKWiseIndependent_hashEval`: `hashEval P` is `P.n ^ 2`-wise
  independent.
* `Papers.arxiv_2411_03296.zhandry_2q_wise_expect_eq`: any unitary circuit applied to a `q`-query
  oracle state and measured on an `r`-query event has identical average success probability under a
  `(2 * q + r)`-wise independent hash family as under a truly uniform random oracle.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace

/-! ### 1. Six-bit oracle expansion, XOR masking, and `p = 2^{-6}` conjunction -/

section SixBitOracles

/-- Conjunction of 6 Boolean bits: returns `true` (`1`) iff all 6 bits are `true`. Under the
uniform distribution on `Fin 6 → Bool`, this equals `pBiasedBit (1 / 64)`. -/
@[expose] def and6 (b : Fin 6 → Bool) : Bool :=
  decide (∀ r : Fin 6, b r = true)

theorem and6_eq (b : Fin 6 → Bool) : and6 b = decide (∀ r : Fin 6, b r = true) := rfl

/-- Pointwise XOR on 6-bit strings `Fin 6 → Bool`. -/
@[expose] def xorBits (a b : Fin 6 → Bool) : Fin 6 → Bool :=
  fun r => xor (a r) (b r)

theorem xorBits_self (a : Fin 6 → Bool) : xorBits a a = fun _ => false := by
  funext r; simp [xorBits]

theorem xorBits_involutive (a b : Fin 6 → Bool) : xorBits a (xorBits a b) = b := by
  funext r; simp [xorBits]

theorem xorBits_comm (a b : Fin 6 → Bool) : xorBits a b = xorBits b a := by
  funext r; simp [xorBits, Bool.xor_comm]

theorem xorBits_right_involutive (a b : Fin 6 → Bool) : xorBits (xorBits a b) b = a := by
  rw [xorBits_comm, xorBits_comm a b, xorBits_involutive]

/-- Pointwise XOR by a fixed `a : Fin 6 → Bool` as an involution equivalence. -/
def xorBitsEquiv (a : Fin 6 → Bool) : (Fin 6 → Bool) ≃ (Fin 6 → Bool) where
  toFun := xorBits a
  invFun := xorBits a
  left_inv := xorBits_involutive a
  right_inv := xorBits_involutive a

/-- Coordinatewise XOR of two `n`-tuples of 6-bit oracles. -/
@[expose] def xorOracle {n : ℕ} {Alpha : Type*}
    (H h : Fin n → Alpha → (Fin 6 → Bool)) : Fin n → Alpha → (Fin 6 → Bool) :=
  fun i a => xorBits (H i a) (h i a)

theorem xorOracle_apply {n : ℕ} {Alpha : Type*}
    (H h : Fin n → Alpha → (Fin 6 → Bool)) (i : Fin n) (a : Alpha) :
    xorOracle H h i a = xorBits (H i a) (h i a) := rfl

/-- Apply `and6` to every entry of a 6-bit oracle tuple to obtain a 1-bit oracle tuple. -/
@[expose] def and6Oracle {n : ℕ} {Alpha : Type*}
    (G : Fin n → Alpha → (Fin 6 → Bool)) : Fin n → Alpha → Bool :=
  fun i a => and6 (G i a)

theorem and6Oracle_apply {n : ℕ} {Alpha : Type*}
    (G : Fin n → Alpha → (Fin 6 → Bool)) (i : Fin n) (a : Alpha) :
    and6Oracle G i a = and6 (G i a) := rfl

theorem xorOracle_right_involutive {n : ℕ} {Alpha : Type*}
    (H h : Fin n → Alpha → (Fin 6 → Bool)) :
    xorOracle (xorOracle H h) h = H := by
  funext i a
  exact xorBits_right_involutive (H i a) (h i a)

/-- Pushing a uniform 6-bit string through `and6` yields `pBiasedBit (1 / 64)`. -/
theorem map_and6_uniform :
    (PMF.uniformOfFintype (Fin 6 → Bool)).map and6 = pBiasedBit (1 / 64) (by norm_num) := by
  have htrue : ((PMF.uniformOfFintype (Fin 6 → Bool)).map and6) true =
      pBiasedBit (1 / 64) (by norm_num) true := by
    rw [Cslib.Probability.PMF.uniformOfFintype_map_apply]
    have hcard : Nat.card {b : Fin 6 → Bool // and6 b = true} = 1 := by
      have heq : {b : Fin 6 → Bool // and6 b = true} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨fun _ => true, by simp [and6]⟩
          left_inv := fun ⟨b, hb⟩ => by
            ext r
            have hall : ∀ i : Fin 6, b i = true := by simpa [and6] using hb
            exact (hall r).symm
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq, Nat.card_unique]
    rw [hcard]
    have hdom : Fintype.card (Fin 6 → Bool) = 64 := by simp
    rw [hdom]
    simp only [pBiasedBit_apply, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 64), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  ext b
  cases b with
  | true => exact htrue
  | false =>
    have h1 := PMF.tsum_coe ((PMF.uniformOfFintype (Fin 6 → Bool)).map and6)
    have h2 := PMF.tsum_coe (pBiasedBit (1 / 64) (by norm_num))
    rw [tsum_fintype, Fintype.sum_bool] at h1 h2
    rw [htrue] at h1
    have hne : pBiasedBit (1 / 64) (by norm_num) true ≠ ⊤ := PMF.apply_ne_top _ _
    exact (ENNReal.add_right_inj hne).mp (h1.trans h2.symm)

/-- Helper: `PMF.uniformOfFintype (ι → α)` equals `PMF.pi (fun _ => PMF.uniformOfFintype α)`. -/
theorem uniformOfFintype_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    PMF.uniformOfFintype (ι → α) = PMF.pi fun _ : ι => PMF.uniformOfFintype α := by
  ext f
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply,
    Fintype.card_fun, Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

/-- Coordinatewise `PMF.map` commutes with `PMF.pi`. -/
theorem map_comp_pi {ι α β : Type*} [Fintype ι] [Finite α] [Finite β]
    (p : ι → PMF α) (f : α → β) :
    (PMF.pi p).map (fun g i => f (g i)) = PMF.pi fun i => (p i).map f := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  ext h
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  have hprod : ∏ i : ι, ((p i).map f) (h i) =
      ∏ i : ι, ∑ a : α, if h i = f a then p i a else 0 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [PMF.map_apply, tsum_fintype]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hEq : h = fun i => f (g i)
  · simp only [hEq, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ i : ι, h i ≠ f (g i) := by
      by_contra hall
      push Not at hall
      exact hEq (funext hall)
    obtain ⟨i, hi⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Pushing a uniform 6-bit oracle tuple through `and6Oracle` yields
`pBiasedOracle n Alpha (1 / 64)`. -/
theorem map_and6Oracle_uniform {n : ℕ} {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] :
    (PMF.uniformOfFintype (Fin n → Alpha → (Fin 6 → Bool))).map and6Oracle =
      pBiasedOracle n Alpha (1 / 64) (by norm_num) := by
  rw [uniformOfFintype_pi]
  have hinner : (PMF.pi fun _ : Fin n => PMF.uniformOfFintype (Alpha → (Fin 6 → Bool))).map
      and6Oracle =
      PMF.pi fun _ : Fin n =>
        (PMF.uniformOfFintype (Alpha → (Fin 6 → Bool))).map (fun g a => and6 (g a)) := by
    have hcomp : (and6Oracle : (Fin n → Alpha → (Fin 6 → Bool)) → Fin n → Alpha → Bool) =
        fun G i => (fun g a => and6 (g a)) (G i) := rfl
    rw [hcomp]
    exact @map_comp_pi (Fin n) (Alpha → (Fin 6 → Bool)) (Alpha → Bool) _ _ _
      (fun _ => PMF.uniformOfFintype (Alpha → (Fin 6 → Bool))) (fun g a => and6 (g a))
  rw [hinner]
  rw [pBiasedOracle_eq_pi]
  simp_rw [pBiasedSingleOracle_eq_pi]
  congr 1
  funext _
  rw [uniformOfFintype_pi]
  exact (@map_comp_pi Alpha (Fin 6 → Bool) Bool _ _ _
    (fun _ => PMF.uniformOfFintype (Fin 6 → Bool)) and6).trans (by
      congr 1; funext _; exact map_and6_uniform)

/-- Shifting a uniform 6-bit oracle tuple by XOR with a fixed oracle `h` preserves uniformity. -/
theorem map_xorOracle_uniform {n : ℕ} {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    (h : Fin n → Alpha → (Fin 6 → Bool)) :
    (PMF.uniformOfFintype (Fin n → Alpha → (Fin 6 → Bool))).map (fun H => xorOracle H h) =
      PMF.uniformOfFintype (Fin n → Alpha → (Fin 6 → Bool)) := by
  let e : (Fin n → Alpha → (Fin 6 → Bool)) ≃ (Fin n → Alpha → (Fin 6 → Bool)) :=
    { toFun := fun H => xorOracle H h
      invFun := fun H => xorOracle H h
      left_inv := fun H => xorOracle_right_involutive H h
      right_inv := fun H => xorOracle_right_involutive H h }
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

end SixBitOracles

/-! ### 2. Explicit `λ(n) = n^2`-wise independent polynomial hash family (`main.tex:907`) -/

section PolynomialHashFamily

/-- Extension degree `d = 2 t m + t + 6` for `GaloisField 2 d`: large enough that `2^d ≥ n * |Σ|`
and `d ≥ 6`. -/
@[expose] def hashFieldDeg (P : CodeParams) : ℕ :=
  2 * P.t * P.m + P.t + 6

theorem hashFieldDeg_eq (P : CodeParams) : hashFieldDeg P = 2 * P.t * P.m + P.t + 6 := rfl

/-- Finite field `GF(2^d)` supporting the polynomial hash family. -/
abbrev HashField (P : CodeParams) : Type :=
  GaloisField 2 (hashFieldDeg P)

/-- `Fintype` instance on `HashField P = GaloisField 2 (hashFieldDeg P)`. -/
instance instFintypeHashField (P : CodeParams) : Fintype (HashField P) :=
  Fintype.ofFinite _

/-- `DecidableEq` instance on `HashField P`. -/
instance instDecidableEqHashField (P : CodeParams) : DecidableEq (HashField P) :=
  Classical.decEq _

/-- Independence parameter `λ(n) = n^2` (`main.tex:907`). -/
@[expose] def hashDegree (P : CodeParams) : ℕ :=
  P.n ^ 2

theorem hashDegree_eq (P : CodeParams) : hashDegree P = P.n ^ 2 := rfl

/-- Seed (key) space `𝒦 = (GF(2^d))^{n^2}` of the polynomial hash family. -/
abbrev HashKey (P : CodeParams) : Type :=
  Fin (hashDegree P) → HashField P

/-- Bit-length `r = n^2 * d` of a hash key (`|𝒦| = 2^r`, `r = poly(n)`). -/
@[expose] def keyBits (P : CodeParams) : ℕ :=
  hashDegree P * hashFieldDeg P

theorem keyBits_eq (P : CodeParams) : keyBits P = hashDegree P * hashFieldDeg P := rfl

theorem hashFieldDeg_pos (P : CodeParams) : 0 < hashFieldDeg P := by
  unfold hashFieldDeg; omega

theorem card_hashField (P : CodeParams) : Fintype.card (HashField P) = 2 ^ hashFieldDeg P := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (hashFieldDeg P) (hashFieldDeg_pos P).ne'

theorem card_hashKey (P : CodeParams) : Fintype.card (HashKey P) = 2 ^ keyBits P := by
  simp only [HashKey, keyBits, Fintype.card_fun, Fintype.card_fin, card_hashField, ← pow_mul,
    mul_comm]

theorem card_domain_le_card_hashField (P : CodeParams) :
    Fintype.card (Fin P.n × P.Alphabet) ≤ Fintype.card (HashField P) := by
  rw [card_hashField, Fintype.card_prod, Fintype.card_fin, P.card_alphabet]
  have hn_le : P.n ≤ 2 ^ P.t := by
    have h1 : 1 ≤ 2 ^ P.t := Nat.one_le_pow _ _ (by norm_num)
    rw [CodeParams.n_eq]; omega
  have hq : P.q ^ P.m = 2 ^ (2 * P.t * P.m) := by
    rw [CodeParams.q_eq]
    rw [← pow_mul]
  rw [hq]
  calc P.n * 2 ^ (2 * P.t * P.m)
      ≤ 2 ^ P.t * 2 ^ (2 * P.t * P.m) := Nat.mul_le_mul_right _ hn_le
    _ = 2 ^ (P.t + 2 * P.t * P.m) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ hashFieldDeg P := Nat.pow_le_pow_right (by norm_num) (by unfold hashFieldDeg; omega)

private def hashDomainEmb (P : CodeParams) : Fin P.n × P.Alphabet ↪ HashField P :=
  (Fintype.equivFin (Fin P.n × P.Alphabet)).toEmbedding.trans
    ((Fin.castLEEmb (card_domain_le_card_hashField P)).trans
      (Fintype.equivFin (HashField P)).symm.toEmbedding)

private def hashFieldCoordEquiv (P : CodeParams) :
    HashField P ≃ₗ[ZMod 2] (Fin (hashFieldDeg P) → ZMod 2) :=
  LinearEquiv.ofFinrankEq (HashField P) (Fin (hashFieldDeg P) → ZMod 2) (by
    rw [GaloisField.finrank 2 (hashFieldDeg_pos P).ne', Module.finrank_pi, Fintype.card_fin])

private def hashFieldProj6 (P : CodeParams) : HashField P →+ (Fin 6 → ZMod 2) where
  toFun x r := hashFieldCoordEquiv P x ⟨r.1, by unfold hashFieldDeg; omega⟩
  map_zero' := by funext r; simp
  map_add' x y := by funext r; simp

private theorem hashFieldProj6_surjective (P : CodeParams) :
    Function.Surjective (hashFieldProj6 P) := by
  intro w
  let v : Fin (hashFieldDeg P) → ZMod 2 :=
    fun i => if hi : i.1 < 6 then w ⟨i.1, hi⟩ else 0
  refine ⟨(hashFieldCoordEquiv P).symm v, ?_⟩
  funext r
  simp [hashFieldProj6, v, r.isLt]

private def zmod2ToBoolEquiv : (Fin 6 → ZMod 2) ≃ (Fin 6 → Bool) where
  toFun f r := decide (f r = 1)
  invFun b r := if b r then 1 else 0
  left_inv f := funext fun r => by
    have h01 : ∀ x : ZMod 2, (if decide (x = 1) = true then (1 : ZMod 2) else 0) = x := by decide
    exact h01 (f r)
  right_inv b := funext fun r => by
    have h01 : ∀ x : Bool, decide ((if x = true then (1 : ZMod 2) else 0) = 1) = x := by decide
    exact h01 (b r)

/-- Explicit `λ(n) = n^2`-wise independent hash function `h_k : Fin n → Σ → (Fin 6 → Bool)`. -/
def hashEval (P : CodeParams) (k : HashKey P) (j : Fin P.n) (a : P.Alphabet) : Fin 6 → Bool :=
  zmod2ToBoolEquiv (hashFieldProj6 P (polynomialHash k (hashDomainEmb P (j, a))))

/-- `hashEval P` is `P.n ^ 2`-wise independent on `Fin P.n × P.Alphabet → (Fin 6 → Bool)`. -/
theorem isKWiseIndependent_hashEval (P : CodeParams) :
    IsKWiseIndependentHash (hashDegree P)
      (fun k (p : Fin P.n × P.Alphabet) => hashEval P k p.1 p.2) := by
  classical
  have hpoly : IsKWiseIndependentHash (hashDegree P)
      (polynomialHash : HashKey P → HashField P → HashField P) :=
    isKWiseIndependentHash_polynomialHash (F := HashField P) (hashDegree P)
  exact ((hpoly.comp (hashDomainEmb P).injective).comp_surjective_addMonoidHom
    (hashFieldProj6 P) (hashFieldProj6_surjective P)).map_equiv zmod2ToBoolEquiv

theorem keyBits_le (P : CodeParams) : keyBits P ≤ 7 * P.n ^ 4 := by
  have ht_le : P.t ≤ P.n := by
    have hpow : P.t + 1 ≤ 2 ^ P.t := by
      induction P.t with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ']
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        omega
    rw [CodeParams.n_eq]; omega
  have hn3 : 3 ≤ P.n := by
    have : 4 ≤ 2 ^ P.t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) P.ht
    rw [CodeParams.n_eq]; omega
  have hm_le : P.m ≤ 3 * P.n := by
    rw [CodeParams.m_eq, CodeParams.n_eq] at *; omega
  have hdeg : hashFieldDeg P ≤ 7 * P.n ^ 2 := by
    unfold hashFieldDeg
    nlinarith
  unfold keyBits hashDegree
  nlinarith

end PolynomialHashFamily

/-! ### 3. Zhandry's `2q`-wise independence lemma (`lem: zhandry`, `main.tex:936-941`) -/

section ZhandryLemma

/-- Pointwise XOR with any fixed oracle `H₀` preserves `k`-wise independence. -/
theorem isKWiseIndependentHash_xorShift {ι X : Type*} [Fintype ι]
    {k : ℕ} {h : ι → X → (Fin 6 → Bool)} (hh : IsKWiseIndependentHash k h)
    (H₀ : X → (Fin 6 → Bool)) :
    IsKWiseIndependentHash k (fun i x => xorBits (H₀ x) (h i x)) where
  dens_filter_restrict_eq {T} hT y := by
    let y' : T → (Fin 6 → Bool) := fun x => xorBits (H₀ x.1) (y x)
    rw [← hh.dens_filter_restrict_eq hT y']
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Finset.restrict, y']
    constructor
    · intro hi x r
      have hx := hi x r
      simp only [xorBits] at hx ⊢
      rw [← hx]
      cases H₀ x.1 r <;> cases h i x.1 r <;> rfl
    · intro hi x r
      have hx := hi x r
      simp only [xorBits] at hx ⊢
      rw [hx]
      cases H₀ x.1 r <;> cases y x r <;> rfl

/-- Any function of the restriction of a `k`-wise independent family to at most `k` points has the
exact same expectation as under a truly uniformly random function. -/
theorem isKWiseIndependentHash_expect_eq_uniform {ι X Y 𝕜 : Type*}
    [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Semifield 𝕜] [CharZero 𝕜] {k : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash k h) {T : Finset X} (hT : #T ≤ k) (F : (T → Y) → 𝕜) :
    𝔼 i : ι, F (T.restrict (h i)) = 𝔼 g : X → Y, F (T.restrict g) := by
  rw [hh.expect_restrict hT F, ← (isKWiseIndependentHash_id (X := X) (Y := Y) k).expect_restrict
    hT F]
  rfl

/-- **Zhandry's `2q`-wise independence lemma (`lem: zhandry`, [Zhandry12], `main.tex:936-941`)**:
let `U : ℂ^{S₀} ≃ₗᵢ ℂ^Ω` be any fixed unitary (independent of the oracle), let `ψ g ∈ ℂ^{S₀}` be a
`q`-query oracle state (every basis amplitude `(ψ g).ofLp s` depends only on `g` restricted to a
set `Q s` of at most `q` inputs), and let `E g ⊆ Ω` be an `r`-query event (membership `z ∈ E g`
depends only on `g` restricted to a set `R z` of at most `r` inputs). Then for any
`(2 * q + r)`-wise independent hash family `h : ι → X → Y`,
`𝔼_{i ~ ι} measureProb (U (ψ (h i))) (E (h i)) = 𝔼_{g ~ uniform} measureProb (U (ψ g)) (E g)`. -/
theorem zhandry_2q_wise_expect_eq {ι X Y S₀ Ω : Type*}
    [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype S₀] [Fintype Ω] [DecidableEq Ω]
    {k q r : ℕ} (hkr : 2 * q + r ≤ k)
    {h : ι → X → Y} (hh : IsKWiseIndependentHash k h)
    (U : EuclideanSpace ℂ S₀ ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω)
    (ψ : (X → Y) → EuclideanSpace ℂ S₀)
    (Q : S₀ → Finset X) (hQ : ∀ s, #(Q s) ≤ q)
    (fψ : ∀ s : S₀, (Q s → Y) → ℂ)
    (hψ : ∀ (g : X → Y) (s : S₀), (ψ g).ofLp s = fψ s ((Q s).restrict g))
    (E : (X → Y) → Finset Ω)
    (R : Ω → Finset X) (hR : ∀ z, #(R z) ≤ r)
    (fE : ∀ z : Ω, (R z → Y) → Bool)
    (hE : ∀ (g : X → Y) (z : Ω), decide (z ∈ E g) = fE z ((R z).restrict g)) :
    (𝔼 i : ι, Cslib.Quantum.measureProb (U (ψ (h i))) (E (h i))) =
      𝔼 g : X → Y, Cslib.Quantum.measureProb (U (ψ g)) (E g) := by
  classical
  -- Express `U (ψ g)` in the computational basis `ket s`.
  have hU_apply : ∀ (g : X → Y) (z : Ω),
      (U (ψ g)).ofLp z = ∑ s : S₀, (ψ g).ofLp s * (U (ket s)).ofLp z := by
    intro g z
    have hdecomp : ψ g = ∑ s : S₀, (ψ g).ofLp s • ket s := (Cslib.Quantum.sum_smul_ket (ψ g)).symm
    conv_lhs => rw [hdecomp, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
  -- Expand `(measureProb (U (ψ g)) (E g) : ℂ)` as a triple sum over `(z, s₁, s₂)`.
  have hexpand : ∀ g : X → Y,
      ((Cslib.Quantum.measureProb (U (ψ g)) (E g) : ℝ) : ℂ) =
        ∑ z : Ω, ∑ s₁ : S₀, ∑ s₂ : S₀,
          ((U (ket s₁)).ofLp z * conj ((U (ket s₂)).ofLp z)) *
            ((if fE z ((R z).restrict g) then (1 : ℂ) else 0) *
              (fψ s₁ ((Q s₁).restrict g) * conj (fψ s₂ ((Q s₂).restrict g)))) := by
    intro g
    unfold Cslib.Quantum.measureProb
    have hfilt : (Finset.univ.filter fun z : Ω => z ∈ E g) = E g := by ext z; simp
    rw [Complex.ofReal_sum, ← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hdec : (if z ∈ E g then ((‖(U (ψ g)).ofLp z‖ ^ 2 : ℝ) : ℂ) else 0) =
        (if fE z ((R z).restrict g) then (1 : ℂ) else 0) *
          ((U (ψ g)).ofLp z * conj ((U (ψ g)).ofLp z)) := by
      rw [← hE g z, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      by_cases hz : z ∈ E g <;> simp [hz]
    rw [hdec, hU_apply g z, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [map_mul, hψ g s₁, hψ g s₂]
    ring
  -- Show equality in `ℂ` by applying `isKWiseIndependentHash_expect_eq_uniform` to each triple.
  have hC :
      (𝔼 i : ι, ((Cslib.Quantum.measureProb (U (ψ (h i))) (E (h i)) : ℝ) : ℂ)) =
        𝔼 g : X → Y, ((Cslib.Quantum.measureProb (U (ψ g)) (E g) : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [← Finset.mul_expect, ← Finset.mul_expect]
    congr 1
    let T : Finset X := R z ∪ Q s₁ ∪ Q s₂
    have hT : #T ≤ k := by
      have h1 : #(R z ∪ Q s₁ ∪ Q s₂) ≤ #(R z ∪ Q s₁) + #(Q s₂) := Finset.card_union_le _ _
      have h2 : #(R z ∪ Q s₁) ≤ #(R z) + #(Q s₁) := Finset.card_union_le _ _
      have hRz := hR z
      have hQ1 := hQ s₁
      have hQ2 := hQ s₂
      dsimp only [T]
      omega
    have hsubR : R z ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
    have hsub1 : Q s₁ ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
    have hsub2 : Q s₂ ⊆ T := Finset.subset_union_right
    let F : (T → Y) → ℂ := fun y =>
      (if fE z (fun x => y ⟨x.1, hsubR x.2⟩) then (1 : ℂ) else 0) *
        (fψ s₁ (fun x => y ⟨x.1, hsub1 x.2⟩) * conj (fψ s₂ (fun x => y ⟨x.1, hsub2 x.2⟩)))
    exact isKWiseIndependentHash_expect_eq_uniform hh hT F
  have hre := congrArg Complex.re hC
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re] at hre
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact hre

end ZhandryLemma

/-! ### 4. Householder disentangling unitary `vU0` on `Fin 6 → Bool` -/

section DisentanglingUnitary

/-- Householder reflection across the hyperplane orthogonal to a nonzero vector `w`:
`ψ ↦ ψ - (2 / ‖w‖^2) * ⟨w, ψ⟩ • w`. It is Hermitian, involutive, and unitary. -/
def householderReflect {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) (hw : w ≠ 0) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  let c : ℂ := ((2 : ℝ) / ‖w‖ ^ 2 : ℝ)
  let T : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α :=
    { toFun := fun ψ => ψ - (c * ⟪w, ψ⟫_ℂ) • w
      map_add' := fun ψ₁ ψ₂ => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun a ψ => by
        rw [inner_smul_right, RingHom.id_apply]
        simp only [smul_sub, smul_smul]
        congr 1
        congr 1
        ring }
  have hc_w : c * ⟪w, w⟫_ℂ = 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hnw : (‖w‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    change ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * ((‖w‖ : ℂ) ^ 2) = (2 : ℂ)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, div_mul_cancel₀ (2 : ℝ) hnw,
      Complex.ofReal_ofNat]
  have hinv : ∀ ψ, T (T ψ) = ψ := fun ψ => by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_right, inner_smul_right, mul_sub, mul_left_comm c _ ⟪w, w⟫_ℂ, hc_w]
    have hcoeff : c * ⟪w, ψ⟫_ℂ - c * ⟪w, ψ⟫_ℂ * 2 = -(c * ⟪w, ψ⟫_ℂ) := by ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hnorm : ∀ ψ, ‖T ψ‖ = ‖ψ‖ := fun ψ => by
    have hsq : ‖T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg _)),
        mul_pow, mul_pow, inner_smul_right]
      have hnw : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      have hre : (c * ⟪w, ψ⟫_ℂ * ⟪ψ, w⟫_ℂ).re = (2 / ‖w‖ ^ 2) * ‖⟪w, ψ⟫_ℂ‖ ^ 2 := by
        have hconj : ⟪ψ, w⟫_ℂ = conj ⟪w, ψ⟫_ℂ := (inner_conj_symm ψ w).symm
        rw [hconj, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        dsimp only [c]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [show RCLike.re (c * ⟪w, ψ⟫_ℂ * ⟪ψ, w⟫_ℂ) = (c * ⟪w, ψ⟫_ℂ * ⟪ψ, w⟫_ℂ).re from rfl, hre]
      field_simp
      ring
    nlinarith [norm_nonneg (T ψ), norm_nonneg ψ]
  LinearIsometryEquiv.ofBounds
    { toLinearMap := T
      invFun := T
      left_inv := hinv
      right_inv := hinv }
    (fun ψ => (hnorm ψ).le)
    (fun ψ => (hnorm ψ).le)

theorem householderReflect_apply {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) (hw : w ≠ 0)
    (ψ : EuclideanSpace ℂ α) :
    householderReflect w hw ψ = ψ - ((((2 : ℝ) / ‖w‖ ^ 2 : ℝ) : ℂ) * ⟪w, ψ⟫_ℂ) • w := by
  unfold householderReflect
  rfl

/-- Householder reflection sending unit vector `u` to unit vector `e` when `⟪e, u⟫_ℂ` is real
and `u ≠ e`. -/
theorem householderReflect_unit_to_unit {α : Type*} [Fintype α]
    {u e : EuclideanSpace ℂ α} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hne : u ≠ e) (hreal : (⟪e, u⟫_ℂ).im = 0) :
    householderReflect (u - e) (sub_ne_zero.mpr hne) e = u ∧
    householderReflect (u - e) (sub_ne_zero.mpr hne) u = e := by
  have hsym : ⟪u, e⟫_ℂ = ⟪e, u⟫_ℂ := by
    rw [← inner_conj_symm u e]
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, hreal, neg_zero])
  have hnorm_sq : ((‖u - e‖ ^ 2 : ℝ) : ℂ) = 2 * (1 - ⟪e, u⟫_ℂ) := by
    rw [norm_sub_sq (𝕜 := ℂ), hu, he, one_pow]
    have hre : ((RCLike.re (⟪u, e⟫_ℂ) : ℝ) : ℂ) = ⟪e, u⟫_ℂ := by
      rw [hsym]
      exact Complex.ext (by simp) (by simp [hreal])
    push_cast
    rw [hre]
    ring
  have h1sub : (1 : ℂ) - ⟪e, u⟫_ℂ ≠ 0 := by
    intro h0
    have hnw : ((‖u - e‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [hnorm_sq, h0, mul_zero]
    have hnw' : ‖u - e‖ ^ 2 = 0 := by exact_mod_cast hnw
    exact sub_ne_zero.mpr hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnw'))
  have hce : ((((2 : ℝ) / ‖u - e‖ ^ 2 : ℝ) : ℂ) * ⟪u - e, e⟫_ℂ) = -1 := by
    rw [inner_sub_left, hsym, inner_self_eq_norm_sq_to_K, he, Complex.ofReal_div,
      Complex.ofReal_ofNat, hnorm_sq]
    push_cast
    rw [one_pow]
    field_simp
    ring
  have hcu : ((((2 : ℝ) / ‖u - e‖ ^ 2 : ℝ) : ℂ) * ⟪u - e, u⟫_ℂ) = 1 := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu, Complex.ofReal_div,
      Complex.ofReal_ofNat, hnorm_sq]
    push_cast
    rw [one_pow]
    field_simp
  constructor
  · rw [householderReflect_apply, hce, neg_one_smul, sub_neg_eq_add]
    abel
  · rw [householderReflect_apply, hcu, one_smul]
    abel

/-- Target uniform superposition `|u_0⟩ = 63^{-1/2} ∑_{b ≠ 1^6} |b⟩` over all non-all-ones 6-bit
strings. -/
def u0Vec : EuclideanSpace ℂ (Fin 6 → Bool) :=
  WithLp.toLp 2 fun b => if b = fun _ => true then 0 else ((Real.sqrt 63)⁻¹ : ℂ)

/-- Standard basis state `|0^6⟩` on `Fin 6 → Bool`. -/
def e0Vec : EuclideanSpace ℂ (Fin 6 → Bool) :=
  ket (fun _ : Fin 6 => false)

theorem norm_u0Vec : ‖u0Vec‖ = 1 := by
  have hsq : ‖u0Vec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ b : Fin 6 → Bool, ‖u0Vec.ofLp b‖ ^ 2 =
        ∑ _b ∈ (Finset.univ.erase (fun _ : Fin 6 => true)), ((Real.sqrt 63)⁻¹) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin 6 => true))]
      have h0 : ‖u0Vec.ofLp (fun _ => true)‖ ^ 2 = 0 := by simp [u0Vec]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b ≠ fun _ => true := (Finset.mem_erase.mp hb).1
      simp [u0Vec, hne, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Fintype.card (Fin 6 → Bool) = 64 := by simp
    rw [hcard]
    norm_num [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg u0Vec]

theorem u0Vec_ne_e0Vec : u0Vec ≠ e0Vec := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 6 → Bool) => v.ofLp (fun _ => false)) h
  have hne : (fun _ : Fin 6 => false) ≠ (fun _ : Fin 6 => true) := by
    intro h0; exact Bool.false_ne_true (congrFun h0 0)
  simp only [u0Vec, e0Vec, WithLp.ofLp_toLp, hne, ↓reduceIte, Cslib.Quantum.ket_apply] at h1
  have hreal : (Real.sqrt 63)⁻¹ = 1 := by exact_mod_cast h1
  have hsq : (63 : ℝ) = 1 := by
    have hpos : (0 : ℝ) < Real.sqrt 63 := Real.sqrt_pos.mpr (by norm_num)
    have hrt : Real.sqrt 63 = 1 := by
      rw [inv_eq_one] at hreal; exact hreal
    have := congrArg (· ^ 2) hrt
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63), one_pow] at this
    exact this
  norm_num at hsq

theorem inner_e0Vec_u0Vec_im : (⟪e0Vec, u0Vec⟫_ℂ).im = 0 := by
  have hinner : ⟪e0Vec, u0Vec⟫_ℂ = u0Vec.ofLp (fun _ => false) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (fun _ : Fin 6 => false)]
    · simp [e0Vec, Cslib.Quantum.ket_apply]
    · intro b _ hb; simp [e0Vec, Cslib.Quantum.ket_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner]
  have hne : (fun _ : Fin 6 => false) ≠ (fun _ : Fin 6 => true) := by
    intro h0; exact Bool.false_ne_true (congrFun h0 0)
  simp [u0Vec, hne]

/-- Unitary `V_{u0}` on `Fin 6 → Bool` mapping `|u_0⟩` to `|0^6⟩` and `|0^6⟩` to `|u_0⟩`. -/
def vU0 : EuclideanSpace ℂ (Fin 6 → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 6 → Bool) :=
  householderReflect (u0Vec - e0Vec) (sub_ne_zero.mpr u0Vec_ne_e0Vec)

/-- Measuring `0^6` after applying `vU0` extracts the exact inner product `⟨u_0 | ψ⟩`. -/
theorem vU0_apply_zero (ψ : EuclideanSpace ℂ (Fin 6 → Bool)) :
    (vU0 ψ).ofLp (fun _ => false) = ⟪u0Vec, ψ⟫_ℂ := by
  have hhe : vU0 e0Vec = u0Vec :=
    (householderReflect_unit_to_unit norm_u0Vec (norm_ket _) u0Vec_ne_e0Vec
      inner_e0Vec_u0Vec_im).1
  have hself : ⟪e0Vec, vU0 ψ⟫_ℂ = ⟪vU0 e0Vec, ψ⟫_ℂ := by
    have hv : vU0 (vU0 ψ) = ψ := by
      have h1 : ∀ φ, householderReflect (u0Vec - e0Vec) (sub_ne_zero.mpr u0Vec_ne_e0Vec)
          (householderReflect (u0Vec - e0Vec) (sub_ne_zero.mpr u0Vec_ne_e0Vec) φ) = φ := by
        intro φ
        exact (householderReflect (u0Vec - e0Vec) (sub_ne_zero.mpr u0Vec_ne_e0Vec)).symm_apply_apply
          φ
      exact h1 ψ
    calc ⟪e0Vec, vU0 ψ⟫_ℂ = ⟪vU0 e0Vec, vU0 (vU0 ψ)⟫_ℂ := (vU0.inner_map_map _ _).symm
      _ = ⟪vU0 e0Vec, ψ⟫_ℂ := by rw [hv]
  have hket : (vU0 ψ).ofLp (fun _ => false) = ⟪e0Vec, vU0 ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (fun _ : Fin 6 => false)]
    · simp [e0Vec, Cslib.Quantum.ket_apply]
    · intro b _ hb; simp [e0Vec, Cslib.Quantum.ket_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hket, hself, hhe]

/-- Single-coordinate 1-query oracle state `|φ_j(G)⟩ = |Σ|^{-1/2} ∑_{a ∈ Σ} |a⟩ |G j a⟩`. -/
@[expose] def querySingleVec {Alpha : Type*} [Fintype Alpha]
    (g : Alpha → (Fin 6 → Bool)) : EuclideanSpace ℂ (Alpha × (Fin 6 → Bool)) :=
  WithLp.toLp 2 fun ab =>
    if g ab.1 = ab.2 then ((Real.sqrt (Fintype.card Alpha))⁻¹ : ℂ) else 0

theorem querySingleVec_ofLp {Alpha : Type*} [Fintype Alpha]
    (g : Alpha → (Fin 6 → Bool)) (ab : Alpha × (Fin 6 → Bool)) :
    (querySingleVec g).ofLp ab =
      if g ab.1 = ab.2 then ((Real.sqrt (Fintype.card Alpha))⁻¹ : ℂ) else 0 := rfl

theorem norm_querySingleVec {Alpha : Type*} [Fintype Alpha] [Nonempty Alpha]
    (g : Alpha → (Fin 6 → Bool)) : ‖querySingleVec g‖ = 1 := by
  have hsq : ‖querySingleVec g‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ a : Alpha,
        ∑ b : Fin 6 → Bool, ‖(querySingleVec g).ofLp (a, b)‖ ^ 2 =
          (Fintype.card Alpha : ℝ)⁻¹ := by
      intro a
      rw [Finset.sum_eq_single (g a)]
      · simp [querySingleVec, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      · intro b _ hb; simp [querySingleVec, hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (querySingleVec g)]

/-- Applying `I_Alpha ⊗ vU0` on `Alpha × (Fin 6 → Bool)` as a `LinearIsometryEquiv`. -/
def idTensorVU0 (Alpha : Type*) [Fintype Alpha] :
    EuclideanSpace ℂ (Alpha × (Fin 6 → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Alpha × (Fin 6 → Bool)) :=
  let toF : EuclideanSpace ℂ (Alpha × (Fin 6 → Bool)) →ₗ[ℂ]
      EuclideanSpace ℂ (Alpha × (Fin 6 → Bool)) :=
    { toFun := fun ψ => WithLp.toLp 2 fun ab =>
        (vU0 (WithLp.toLp 2 fun b => ψ.ofLp (ab.1, b))).ofLp ab.2
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨a, b⟩
        have hslice : (WithLp.toLp 2 fun b' => ψ₁.ofLp (a, b') + ψ₂.ofLp (a, b')) =
            (WithLp.toLp 2 fun b' => ψ₁.ofLp (a, b')) +
            (WithLp.toLp 2 fun b' => ψ₂.ofLp (a, b')) := by ext b'; rfl
        change (vU0 (WithLp.toLp 2 fun b' => ψ₁.ofLp (a, b') + ψ₂.ofLp (a, b'))).ofLp b = _
        rw [hslice, map_add]
        rfl
      map_smul' := fun c ψ => by
        ext ⟨a, b⟩
        have hslice : (WithLp.toLp 2 fun b' => c • ψ.ofLp (a, b')) =
            c • (WithLp.toLp 2 fun b' => ψ.ofLp (a, b')) := by ext b'; rfl
        change (vU0 (WithLp.toLp 2 fun b' => c • ψ.ofLp (a, b'))).ofLp b = _
        rw [hslice, map_smul]
        rfl }
  have hinv : ∀ ψ, toF (toF ψ) = ψ := fun ψ => by
    ext ⟨a, b⟩
    have hslice : (WithLp.toLp 2 fun b' => (toF ψ).ofLp (a, b')) =
        vU0 (WithLp.toLp 2 fun b' => ψ.ofLp (a, b')) := by ext b'; rfl
    change (vU0 (WithLp.toLp 2 fun b' => (toF ψ).ofLp (a, b'))).ofLp b = ψ.ofLp (a, b)
    rw [hslice]
    have hv : vU0 (vU0 (WithLp.toLp 2 fun b' => ψ.ofLp (a, b'))) =
        WithLp.toLp 2 fun b' => ψ.ofLp (a, b') :=
      vU0.symm_apply_apply _
    rw [hv]
  have hnorm : ∀ ψ, ‖toF ψ‖ = ‖ψ‖ := fun ψ => by
    have hsq : ‖toF ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∑ b : Fin 6 → Bool, ‖(toF ψ).ofLp (a, b)‖ ^ 2 =
          ‖vU0 (WithLp.toLp 2 fun b => ψ.ofLp (a, b))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (toF ψ), norm_nonneg ψ]
  LinearIsometryEquiv.ofBounds
    { toLinearMap := toF
      invFun := toF
      left_inv := hinv
      right_inv := hinv }
    (fun ψ => (hnorm ψ).le)
    (fun ψ => (hnorm ψ).le)

/-- Disentangling projection formula: after applying `idTensorVU0` to `querySingleVec g`, the
amplitude at `(a, 0^6)` equals `(√(63 * |Σ|))⁻¹` when `and6 (g a) = false` and `0` otherwise! -/
theorem idTensorVU0_querySingleVec_zero {Alpha : Type*} [Fintype Alpha]
    (g : Alpha → (Fin 6 → Bool)) (a : Alpha) :
    (idTensorVU0 Alpha (querySingleVec g)).ofLp (a, fun _ => false) =
      if and6 (g a) = false then
        ((Real.sqrt (63 * Fintype.card Alpha))⁻¹ : ℂ)
      else 0 := by
  change (vU0 (WithLp.toLp 2 fun b => (querySingleVec g).ofLp (a, b))).ofLp (fun _ => false) = _
  rw [vU0_apply_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single (g a)]
  · simp only [querySingleVec, WithLp.ofLp_toLp, ↓reduceIte, u0Vec, Pi.star_apply]
    by_cases hall : g a = fun _ => true
    · have hand : (and6 fun _ : Fin 6 => true) = true := by decide
      simp only [hall, ↓reduceIte, hand, Bool.true_eq_false, star_zero, mul_zero]
    · have hand : and6 (g a) = false := by
        simp only [and6, decide_eq_false_iff_not, not_forall]
        by_contra h
        push Not at h
        exact hall (funext h)
      simp only [hall, ↓reduceIte, hand, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, mul_comm (Real.sqrt _) (Real.sqrt 63),
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 63)]
  · intro b _ hb
    simp [querySingleVec, hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact probability of measuring `0^6` on a single disentangled copy of `querySingleVec g`:
`|T| / (63 * |Σ|)`, where `T = {a | and6 (g a) = false}`. -/
theorem prob_zero_idTensorVU0_querySingleVec {Alpha : Type*} [Fintype Alpha]
    (g : Alpha → (Fin 6 → Bool)) :
    ∑ a : Alpha, ‖(idTensorVU0 Alpha (querySingleVec g)).ofLp (a, fun _ => false)‖ ^ 2 =
      ((Finset.univ.filter fun a : Alpha => and6 (g a) = false).card : ℝ) /
        (63 * (Fintype.card Alpha : ℝ)) := by
  set T := Finset.univ.filter fun a : Alpha => and6 (g a) = false
  have hsum : ∑ a : Alpha, ‖(idTensorVU0 Alpha (querySingleVec g)).ofLp (a, fun _ => false)‖ ^ 2 =
      ∑ _a ∈ T, (63 * (Fintype.card Alpha : ℝ))⁻¹ := by
    symm; rw [Finset.sum_filter]; symm
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [idTensorVU0_querySingleVec_zero]
    split_ifs with ha
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]
    · simp
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Relation between the `0^6`-projected slice of `idTensorVU0 (querySingleVec g)` and the
normalized oracle amplitude `oracleSingleAmp (fun a => and6 (g a))`! -/
theorem idTensorVU0_querySingleVec_eq_oracleSingleAmp {F : Type*} [Fintype F]
    {m : ℕ} (g : (Fin m → F) → (Fin 6 → Bool)) (a : Fin m → F) :
    (idTensorVU0 (Fin m → F) (querySingleVec g)).ofLp (a, fun _ => false) =
      (Real.sqrt (((Finset.univ.filter fun x : Fin m → F => and6 (g x) = false).card : ℝ) /
        (63 * (Fintype.card (Fin m → F) : ℝ))) : ℂ) *
        oracleSingleAmp (fun x => and6 (g x)) a := by
  rw [idTensorVU0_querySingleVec_zero]
  rw [oracleSingleAmp_apply]
  set T := Finset.univ.filter fun x : Fin m → F => and6 (g x) = false
  split_ifs with ha
  · have hTpos : (0 : ℝ) < T.card := by
      have hmem : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, hmem⟩)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hTpos).ne', one_div]
  · simp

end DisentanglingUnitary

end Papers.arxiv_2411_03296

end
