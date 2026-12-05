module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi Zhang, Yingpu Deng, "An Explicit
   Construction of Orthogonal Basis in $p$-adic Fields", arXiv:2410.17982v1,
   https://arxiv.org/abs/2410.17982v1, DOI: https://doi.org/10.4208/cmr.2025-0025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2410_17982.Defs

/-!
# Cyclotomic Cosets, Constructive Primitive Elements, and Resultant Minimal Polynomials

This module formalizes the cyclotomic-coset, Sophie Germain primitive-root, constructive
primitive-element, ultrametric root-of-unity distance, and resultant minimal-polynomial results
from Section 5 of Chi Zhang and Yingpu Deng, *An Explicit Construction of Orthogonal Basis in
$p$-adic Fields* (`arXiv:2410.17982`):

* Definition 5.3 (`cyclotomicCoset`, `cyclotomicCosetLen`, `cyclotomicCosetOrbitSet`): cyclotomic
  cosets modulo `n` over `𝔽_p` when `gcd(n, p) = 1`.
* Lemma 5.4 (`lemma_5_4_minpoly`, `lemma_5_4_factorization`, `lemma_5_4` / `\label{le-3.2}`):
  `M^{(s)}(X) = ∏_{i ∈ C_s} (X - α^i)` is the minimal polynomial of `α^s` over `𝔽_p`, and
  `X^n - 1 = ∏_s M^{(s)}(X)` over cyclotomic coset representatives modulo `n`.
* Lemma 5.5 (`lemma_5_5`, `lemma_5_5_nat` / `\label{le-3.3}`): for prime `q = 2 q₀ + 1` with `q₀`
  a Sophie Germain prime and `p ≢ -1 (mod q)`, `p` is a primitive root modulo `q` iff `p` is not
  a quadratic residue modulo `q`.
* Lemma 5.6 (`lemma_5_6` / `\label{le-3.4}`): constructive primitive element theorem for
  `K = ℚ_[p](θ, π)` via `ζ = h θ + π`.
* Lemma 5.7 (`lemma_5_7` / `\label{le-3.5}`): in any ultrametric extension of `ℚ_[p]`, two
  distinct roots of unity of order prime to `p` have distance `1`.
* Lemma 5.8 (`lemma_5_8` / `\label{le-3.6}`): `ζ = θ + π` generates `K = ℚ_[p](θ, π)` when `θ` is
  a primitive `q`-th root of unity (`q ≠ p` prime) and `π` is a root of an Eisenstein polynomial.
* Section 5 resultant formula (`resultantShiftPoly`, `resultantShiftPoly_eq_minpoly_add`):
  `F(X) = Res_Y(G(Y), H(X - Y))` equals the minimal polynomial of `ζ = θ + π`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_17982

open scoped ValuativeRel IntermediateField NNReal
open Polynomial

/-! ### Definition 5.3 and Lemma 5.4: Cyclotomic Cosets and Factorization of `X^n - 1` -/

section CyclotomicCosets

/-- When `gcd(n, p) = 1` with `p` prime, `n` is positive (`n ≠ 0`). -/
theorem ne_zero_of_coprime_prime {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p) : n ≠ 0 := by
  rintro rfl
  exact (Fact.out : p.Prime).ne_one ((Nat.coprime_zero_left p).mp hcop)

/-- Existence of a positive period `m > 0` with `s * p ^ m = s` in `ZMod n` when `gcd(n, p) = 1`. -/
theorem exists_pos_mul_pow_eq_self (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) (s : ZMod n) :
    ∃ m : ℕ, 0 < m ∧ s * (p : ZMod n) ^ m = s := by
  have _ : NeZero n := ⟨ne_zero_of_coprime_prime hcop⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime p hcop.symm
  refine ⟨Fintype.card (ZMod n)ˣ, Fintype.card_pos, ?_⟩
  have hu : u ^ Fintype.card (ZMod n)ˣ = 1 := pow_card_eq_one
  have hp_pow : (p : ZMod n) ^ Fintype.card (ZMod n)ˣ = 1 := by
    have hcoe := congrArg (Units.val : (ZMod n)ˣ → ZMod n) hu
    rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] at hcoe
    exact hcoe
  rw [hp_pow, mul_one]

/-- Definition 5.3 (coset length `m_s`): the least positive integer `m_s` satisfying
`s * p ^ m_s ≡ s (mod n)`. -/
def cyclotomicCosetLen (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) (s : ZMod n) : ℕ := by
  classical
  exact Nat.find (exists_pos_mul_pow_eq_self p n hcop s)

theorem cyclotomicCosetLen_pos (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) (s : ZMod n) :
    0 < cyclotomicCosetLen p n hcop s := by
  classical
  exact (Nat.find_spec (exists_pos_mul_pow_eq_self p n hcop s)).1

theorem mul_pow_cyclotomicCosetLen (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) (s : ZMod n) :
    s * (p : ZMod n) ^ cyclotomicCosetLen p n hcop s = s := by
  classical
  exact (Nat.find_spec (exists_pos_mul_pow_eq_self p n hcop s)).2

theorem cyclotomicCosetLen_le_of_mul_pow_eq {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p)
    (s : ZMod n) {m : ℕ} (hm : 0 < m) (heq : s * (p : ZMod n) ^ m = s) :
    cyclotomicCosetLen p n hcop s ≤ m := by
  classical
  exact Nat.find_min' (exists_pos_mul_pow_eq_self p n hcop s) ⟨hm, heq⟩

/-- Definition 5.3 (cyclotomic coset): for prime `p` with `gcd(n, p) = 1` and `s` modulo `n`,
`C_s = {s, s p, s p^2, ..., s p^{m_s - 1}}` in `ZMod n`. -/
def cyclotomicCoset (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) (s : ZMod n) : Finset (ZMod n) :=
  (Finset.range (cyclotomicCosetLen p n hcop s)).image (fun k => s * (p : ZMod n) ^ k)

/-- Every element `s : ZMod n` belongs to its own cyclotomic coset `C_s`. -/
@[simp]
theorem mem_cyclotomicCoset_self (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) (s : ZMod n) :
    s ∈ cyclotomicCoset p n hcop s := by
  rw [cyclotomicCoset, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (cyclotomicCosetLen_pos p n hcop s), by simp⟩

/-- Membership in `cyclotomicCoset p n hcop s` is equivalent to lying in the `p`-power orbit of
`s` in `ZMod n`. -/
theorem mem_cyclotomicCoset_iff {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p) (s t : ZMod n) :
    t ∈ cyclotomicCoset p n hcop s ↔ ∃ k : ℕ, s * (p : ZMod n) ^ k = t := by
  rw [cyclotomicCoset, Finset.mem_image]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    set m := cyclotomicCosetLen p n hcop s
    have hm : 0 < m := cyclotomicCosetLen_pos p n hcop s
    refine ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k hm), ?_⟩
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    have hiter : ∀ q : ℕ, s * (p : ZMod n) ^ (m * q) = s := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, mul_pow_cyclotomicCosetLen p n hcop s]
    conv_rhs => rw [hdiv, pow_add, ← mul_assoc, hiter (k / m)]

/-- Cyclotomic cosets are closed under multiplication by `p` modulo `n`. -/
theorem mul_p_mem_cyclotomicCoset {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p)
    {s t : ZMod n} (ht : t ∈ cyclotomicCoset p n hcop s) :
    t * (p : ZMod n) ∈ cyclotomicCoset p n hcop s := by
  rw [mem_cyclotomicCoset_iff] at ht ⊢
  rcases ht with ⟨k, rfl⟩
  exact ⟨k + 1, by rw [pow_succ, ← mul_assoc]⟩

/-- The cardinality of `C_s` equals `m_s = cyclotomicCosetLen p n hcop s`. -/
theorem card_cyclotomicCoset (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) (s : ZMod n) :
    (cyclotomicCoset p n hcop s).card = cyclotomicCosetLen p n hcop s := by
  rw [cyclotomicCoset, Finset.card_image_of_injOn, Finset.card_range]
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime p hcop.symm
  have hu_coe : (u : ZMod n) = (p : ZMod n) := ZMod.coe_unitOfCoprime p hcop.symm
  have haux : ∀ {a b : ℕ}, a < b → b < cyclotomicCosetLen p n hcop s →
      s * (p : ZMod n) ^ a = s * (p : ZMod n) ^ b → False := by
    intro a b hlt hb hij
    have hsub : b = a + (b - a) := (Nat.add_sub_of_le hlt.le).symm
    have heq : s * (u : ZMod n) ^ a = s * ((u : ZMod n) ^ a * (u : ZMod n) ^ (b - a)) := by
      rw [← pow_add, ← hsub, hu_coe]
      exact hij
    have hcancel : s = s * (p : ZMod n) ^ (b - a) := by
      have hmul := congrArg (fun x : ZMod n => x * ((u ^ a)⁻¹ : (ZMod n)ˣ)) heq
      have h1 : s * (u : ZMod n) ^ a * ((u ^ a)⁻¹ : (ZMod n)ˣ) = s := by
        rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          mul_one]
      have h2 : s * ((u : ZMod n) ^ a * (u : ZMod n) ^ (b - a)) * ((u ^ a)⁻¹ : (ZMod n)ˣ) =
          s * (u : ZMod n) ^ (b - a) := by
        calc
          s * ((u : ZMod n) ^ a * (u : ZMod n) ^ (b - a)) * ((u ^ a)⁻¹ : (ZMod n)ˣ)
            = s * (u : ZMod n) ^ (b - a) * ((u : ZMod n) ^ a * ((u ^ a)⁻¹ : (ZMod n)ˣ)) := by ring
          _ = s * (u : ZMod n) ^ (b - a) := by
            have hua : (u : ZMod n) ^ a * ((u ^ a)⁻¹ : (ZMod n)ˣ) = 1 := by
              rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
            rw [hua, mul_one]
      rw [h1, h2, hu_coe] at hmul
      exact hmul
    have hle := cyclotomicCosetLen_le_of_mul_pow_eq hcop s (Nat.sub_pos_of_lt hlt) hcancel.symm
    omega
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  dsimp only at hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (haux hlt hj hij)
  · rfl
  · exact False.elim (haux hgt hi hij.symm)

/-- If `t ∈ C_s`, then `C_t = C_s` (cyclotomic cosets partition `ZMod n`). -/
theorem cyclotomicCoset_eq_of_mem {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p)
    {s t : ZMod n} (ht : t ∈ cyclotomicCoset p n hcop s) :
    cyclotomicCoset p n hcop t = cyclotomicCoset p n hcop s := by
  rcases (mem_cyclotomicCoset_iff hcop s t).mp ht with ⟨k, rfl⟩
  ext x
  rw [mem_cyclotomicCoset_iff, mem_cyclotomicCoset_iff]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨k + l, by rw [pow_add, ← mul_assoc]⟩
  · rintro ⟨l, rfl⟩
    set m := cyclotomicCosetLen p n hcop s
    have hm : 0 < m := cyclotomicCosetLen_pos p n hcop s
    refine ⟨m * (k + 1) - k + l, ?_⟩
    have hle : k ≤ m * (k + 1) := by nlinarith
    have hexp : k + (m * (k + 1) - k + l) = m * (k + 1) + l := by omega
    rw [mul_assoc, ← pow_add, hexp, pow_add, ← mul_assoc]
    have hiter : ∀ q : ℕ, s * (p : ZMod n) ^ (m * q) = s := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, mul_pow_cyclotomicCosetLen p n hcop s]
    rw [hiter (k + 1)]

/-- The finite set of all distinct cyclotomic cosets modulo `n` over `𝔽_p`. -/
def cyclotomicCosetOrbitSet (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) :
    Finset (Finset (ZMod n)) :=
  have _ : NeZero n := ⟨ne_zero_of_coprime_prime hcop⟩
  Finset.univ.image (cyclotomicCoset p n hcop)

/-- Distinct cyclotomic cosets in `cyclotomicCosetOrbitSet` are disjoint. -/
theorem pairwiseDisjoint_cyclotomicCosetOrbitSet (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p) :
    (cyclotomicCosetOrbitSet p n hcop : Set (Finset (ZMod n))).PairwiseDisjoint id := by
  have _ : NeZero n := ⟨ne_zero_of_coprime_prime hcop⟩
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe, cyclotomicCosetOrbitSet, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨s₁, _, rfl⟩
  rcases hC₂ with ⟨s₂, _, rfl⟩
  rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [← cyclotomicCoset_eq_of_mem hcop hx₁, ← cyclotomicCoset_eq_of_mem hcop hx₂]

/-- The polynomial `M^{(s)}(X) = ∏_{i ∈ C_s} (X - α^i)` from Lemma 5.4 (`\label{le-3.2}`). -/
def cyclotomicCosetPoly {E : Type*} [CommRing E] (p n : ℕ) [Fact p.Prime] (hcop : n.Coprime p)
    (α : E) (s : ZMod n) : E[X] :=
  ∏ i ∈ cyclotomicCoset p n hcop s, (X - C (α ^ i.val))

theorem cyclotomicCosetPoly_monic {E : Type*} [CommRing E] (p n : ℕ) [Fact p.Prime]
    (hcop : n.Coprime p) (α : E) (s : ZMod n) :
    (cyclotomicCosetPoly p n hcop α s).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α ^ i.val)

theorem cyclotomicCosetPoly_natDegree {E : Type*} [CommRing E] [Nontrivial E] (p n : ℕ)
    [Fact p.Prime] (hcop : n.Coprime p) (α : E) (s : ZMod n) :
    (cyclotomicCosetPoly p n hcop α s).natDegree = (cyclotomicCoset p n hcop s).card := by
  rw [cyclotomicCosetPoly, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  have h1 : ∀ i ∈ cyclotomicCoset p n hcop s, (X - C (α ^ i.val)).natDegree = 1 :=
    fun i _ => natDegree_X_sub_C (α ^ i.val)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Helper: if `α ^ n = 1` and `a : ZMod n`, then `α ^ (a * b).val = (α ^ a.val) ^ b.val` when
`n > 0`. -/
private theorem pow_zmod_mul_val {E : Type*} [Monoid E] {n : ℕ} {α : E}
    (hαn : α ^ n = 1) (a : ZMod n) (m : ℕ) :
    α ^ ((a * (m : ZMod n)).val) = (α ^ a.val) ^ m := by
  have hmod : (a * (m : ZMod n)).val = (a.val * m) % n := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  rw [hmod, ← pow_mul]
  have hdiv : a.val * m = n * (a.val * m / n) + (a.val * m) % n :=
    (Nat.div_add_mod (a.val * m) n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hαn, one_pow, one_mul]

/-- Lemma 5.4 (`\label{le-3.2}`, part 1): let `α` be a primitive `n`-th root of unity in an
extension field `E` of `𝔽_p = ZMod p` with `gcd(n, p) = 1`. Then for every `s : ZMod n` (in
particular for `s ∈ {0, 1, ..., p - 1}`), `M^{(s)}(X) = ∏_{i ∈ C_s} (X - α^i)` equals the
minimal polynomial of `α^s` over `𝔽_p`, which has degree `#C_s = m_s`. -/
theorem lemma_5_4_minpoly {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p)
    {E : Type*} [Field E] [Algebra (ZMod p) E] {α : E} (hα : IsPrimitiveRoot α n) (s : ZMod n) :
    cyclotomicCosetPoly p n hcop α s =
      (minpoly (ZMod p) (α ^ s.val)).map (algebraMap (ZMod p) E) ∧
      (minpoly (ZMod p) (α ^ s.val)).natDegree = (cyclotomicCoset p n hcop s).card := by
  have hn0 : n ≠ 0 := ne_zero_of_coprime_prime hcop
  have _ : NeZero n := ⟨hn0⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have _ : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  set β : E := α ^ s.val
  have hβ_int : IsIntegral (ZMod p) β := by
    refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn0, ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul,
      hα.pow_eq_one, one_pow, sub_self]
  set G : (ZMod p)[X] := minpoly (ZMod p) β
  set GE : E[X] := G.map (algebraMap (ZMod p) E)
  have hG_monic : G.Monic := minpoly.monic hβ_int
  have hGE_monic : GE.Monic := hG_monic.map _
  -- Step 1: every `i ∈ C_s` gives a root `α ^ i.val` of `GE`.
  have hfrob_root : ∀ {y : E}, aeval y G = 0 → aeval (y ^ p) G = 0 := by
    intro y hy
    have hp_eval : (aeval y G) ^ p = aeval (y ^ p) G := by
      rw [aeval_eq_sum_range, aeval_eq_sum_range, ← frobenius_def, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobenius_def, Algebra.smul_def, Algebra.smul_def, mul_pow, ← pow_mul, mul_comm j p,
        pow_mul, ← map_pow, ZMod.pow_card]
    rw [← hp_eval, hy, zero_pow (Fact.out : p.Prime).ne_zero]
  have hβ_pow : ∀ k : ℕ, aeval (β ^ (p ^ k)) G = 0 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_one]
      exact minpoly.aeval (ZMod p) β
    | succ k ih =>
      rw [pow_succ, pow_mul]
      exact hfrob_root ih
  have hroot_all : ∀ i ∈ cyclotomicCoset p n hcop s, GE.IsRoot (α ^ i.val) := by
    intro i hi
    rcases (mem_cyclotomicCoset_iff hcop s i).mp hi with ⟨k, rfl⟩
    have hpow_eq : α ^ (s * (p : ZMod n) ^ k).val = β ^ (p ^ k) := by
      have hcast : ((p : ZMod n) ^ k) = ((p ^ k : ℕ) : ZMod n) := by
        push_cast
        rfl
      rw [hcast]
      exact pow_zmod_mul_val hα.pow_eq_one s (p ^ k)
    rw [hpow_eq, IsRoot, eval_map, ← aeval_def]
    exact hβ_pow k
  -- Step 2: the factors `(X - C (α ^ i.val))` for `i ∈ C_s` are distinct, hence divide `GE`.
  have hinj_pow : Set.InjOn (fun i : ZMod n => α ^ i.val) (cyclotomicCoset p n hcop s) := by
    intro i _ j _ hij
    have hiv : i.val ∈ Finset.range n := Finset.mem_range.mpr (ZMod.val_lt i)
    have hjv : j.val ∈ Finset.range n := Finset.mem_range.mpr (ZMod.val_lt j)
    have heq_val : i.val = j.val := hα.injOn_pow hiv hjv hij
    exact (ZMod.val_injective n) heq_val
  have hdvd : cyclotomicCosetPoly p n hcop α s ∣ GE := by
    rw [cyclotomicCosetPoly]
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) (fun i hi => ?_)
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne (hinj_pow.ne hi hj hij)).isUnit
    · exact dvd_iff_isRoot.mpr (hroot_all i hi)
  -- Step 3: Frobenius fixes `β` after `m_s` steps, so `[𝔽_p(β) : 𝔽_p] = deg G ≤ m_s = #C_s`.
  set m := cyclotomicCosetLen p n hcop s
  have hm_pos : 0 < m := cyclotomicCosetLen_pos p n hcop s
  have hβ_fix : β ^ (p ^ m) = β := by
    have h1 := pow_zmod_mul_val hα.pow_eq_one s (p ^ m)
    have hcast : ((p ^ m : ℕ) : ZMod n) = (p : ZMod n) ^ m := by
      push_cast
      rfl
    rw [hcast, mul_pow_cyclotomicCosetLen p n hcop s] at h1
    exact h1.symm
  let L := IntermediateField.adjoin (ZMod p) ({β} : Set E)
  have _ : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hβ_int
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  let _ : Fintype L := Fintype.ofFinite L
  have hcard_zmod : Fintype.card (ZMod p) = p := ZMod.card p
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  have hφ_pow : φ ^ m = 1 := by
    refine IntermediateField.adjoin_algHom_ext (ZMod p) fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    apply Subtype.ext
    have hiter : ∀ k : ℕ, (((φ ^ k) ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩ : L) : E) =
        β ^ (p ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hmul_app : (φ ^ (k + 1)) ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩ =
            φ ((φ ^ k) ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩) := by
          rw [pow_succ']
          rfl
        rw [hmul_app, FiniteField.coe_frobeniusAlgHom, hcard_zmod]
        push_cast
        rw [ih, ← pow_mul, ← pow_succ]
    rw [hiter m, AlgHom.one_apply]
    exact hβ_fix
  have hdvd_m : Module.finrank (ZMod p) L ∣ m := by
    rw [← FiniteField.orderOf_frobeniusAlgHom (ZMod p) L]
    exact orderOf_dvd_of_pow_eq_one hφ_pow
  have hdeg_G_eq : G.natDegree = Module.finrank (ZMod p) L :=
    (IntermediateField.adjoin.finrank hβ_int).symm
  have hdeg_le : GE.natDegree ≤ (cyclotomicCosetPoly p n hcop α s).natDegree := by
    rw [hG_monic.natDegree_map, hdeg_G_eq, cyclotomicCosetPoly_natDegree,
      card_cyclotomicCoset p n hcop s]
    exact Nat.le_of_dvd hm_pos hdvd_m
  have heq_poly : cyclotomicCosetPoly p n hcop α s = GE :=
    (eq_of_monic_of_dvd_of_natDegree_le (cyclotomicCosetPoly_monic p n hcop α s) hGE_monic
      hdvd hdeg_le).symm
  refine ⟨heq_poly, ?_⟩
  dsimp only [GE] at heq_poly
  rw [← hG_monic.natDegree_map (algebraMap (ZMod p) E), ← heq_poly,
    cyclotomicCosetPoly_natDegree]

/-- Lemma 5.4 (`\label{le-3.2}`, part 2): over `E[X]` and over `(ZMod p)[X]`, `X ^ n - 1` factors
as the product of `M^{(s)}(X)` as `s` runs over cyclotomic coset representatives modulo `n`. -/
theorem lemma_5_4_factorization {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p)
    {E : Type*} [Field E] [Algebra (ZMod p) E] {α : E} (hα : IsPrimitiveRoot α n) :
    (X ^ n - 1 : E[X]) =
      ∏ S ∈ cyclotomicCosetOrbitSet p n hcop, ∏ i ∈ S, (X - C (α ^ i.val)) ∧
    ∀ rep : Finset (ZMod n) → ZMod n,
      (∀ S ∈ cyclotomicCosetOrbitSet p n hcop, rep S ∈ S) →
      (X ^ n - 1 : (ZMod p)[X]) =
        ∏ S ∈ cyclotomicCosetOrbitSet p n hcop, minpoly (ZMod p) (α ^ (rep S).val) := by
  have hn0 : n ≠ 0 := ne_zero_of_coprime_prime hcop
  have _ : NeZero n := ⟨hn0⟩
  have hbU : (cyclotomicCosetOrbitSet p n hcop).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    refine ⟨cyclotomicCoset p n hcop x, ?_, mem_cyclotomicCoset_self p n hcop x⟩
    rw [cyclotomicCosetOrbitSet, Finset.mem_image]
    exact ⟨x, Finset.mem_univ x, rfl⟩
  have hprod_cosets :
      (∏ S ∈ cyclotomicCosetOrbitSet p n hcop, ∏ i ∈ S, (X - C (α ^ i.val))) =
        ∏ i : ZMod n, (X - C (α ^ i.val)) := by
    change (∏ S ∈ cyclotomicCosetOrbitSet p n hcop, ∏ i ∈ id S, (X - C (α ^ i.val))) = _
    rw [← Finset.prod_biUnion (pairwiseDisjoint_cyclotomicCosetOrbitSet p n hcop), hbU]
  have hprod_zmod : (∏ i : ZMod n, (X - C (α ^ i.val))) = X ^ n - 1 := by
    have hbij : (∏ i : ZMod n, (X - C (α ^ i.val))) =
        ∏ k ∈ Finset.range n, (X - C (α ^ k)) := by
      refine Finset.prod_bij (fun (i : ZMod n) _ => i.val)
        (fun i _ => Finset.mem_range.mpr (ZMod.val_lt i))
        (fun i _ j _ h => ZMod.val_injective n h)
        (fun k hk =>
          ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hdvd : (∏ k ∈ Finset.range n, (X - C (α ^ k))) ∣ (X ^ n - 1 : E[X]) := by
      refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) (fun k _ => ?_)
      · exact isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero_of_ne (hα.injOn_pow.ne hi hj hij)).isUnit
      · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
          ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
    have hmonic1 : (∏ k ∈ Finset.range n, (X - C (α ^ k))).Monic :=
      monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
    have hmonic2 : (X ^ n - 1 : E[X]).Monic := monic_X_pow_sub_C 1 hn0
    have hdeg : (X ^ n - 1 : E[X]).natDegree ≤
        (∏ k ∈ Finset.range n, (X - C (α ^ k))).natDegree := by
      rw [← C_1, natDegree_X_pow_sub_C, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
      have h1 : ∀ k ∈ Finset.range n, (X - C (α ^ k)).natDegree = 1 :=
        fun k _ => natDegree_X_sub_C (α ^ k)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    exact (eq_of_monic_of_dvd_of_natDegree_le hmonic1 hmonic2 hdvd hdeg).symm
  have hpart1 : (X ^ n - 1 : E[X]) =
      ∏ S ∈ cyclotomicCosetOrbitSet p n hcop, ∏ i ∈ S, (X - C (α ^ i.val)) :=
    (hprod_cosets.trans hprod_zmod).symm
  refine ⟨hpart1, fun rep hrep => ?_⟩
  apply Polynomial.map_injective (algebraMap (ZMod p) E) (algebraMap (ZMod p) E).injective
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
    Polynomial.map_prod, hpart1]
  refine Finset.prod_congr rfl fun S hS => ?_
  have hmem_rep : rep S ∈ S := hrep S hS
  have hS_eq : cyclotomicCoset p n hcop (rep S) = S := by
    rw [cyclotomicCosetOrbitSet, Finset.mem_image] at hS
    rcases hS with ⟨s, _, rfl⟩
    exact cyclotomicCoset_eq_of_mem hcop hmem_rep
  have hmp := (lemma_5_4_minpoly hcop hα (rep S)).1
  rw [← hmp, cyclotomicCosetPoly, hS_eq]

/-- Lemma 5.4 (`\label{le-3.2}`): combined statement matching the paper's `s ∈ {0, ..., p - 1}`
specialization together with the factorization of `X ^ n - 1` over `𝔽_p`. -/
theorem lemma_5_4 {p n : ℕ} [Fact p.Prime] (hcop : n.Coprime p)
    {E : Type*} [Field E] [Algebra (ZMod p) E] {α : E} (hα : IsPrimitiveRoot α n)
    {s : ℕ} (_hs : s < p) :
    cyclotomicCosetPoly p n hcop α (s : ZMod n) =
      (minpoly (ZMod p) (α ^ (s : ZMod n).val)).map (algebraMap (ZMod p) E) ∧
    (X ^ n - 1 : E[X]) =
      ∏ S ∈ cyclotomicCosetOrbitSet p n hcop, ∏ i ∈ S, (X - C (α ^ i.val)) :=
  ⟨(lemma_5_4_minpoly hcop hα (s : ZMod n)).1, (lemma_5_4_factorization hcop hα).1⟩

end CyclotomicCosets

/-! ### Lemma 5.5: Sophie Germain Primes and Primitive Roots Modulo `q` -/

section SophieGermain

/-- Lemma 5.5 (`\label{le-3.3}`): let `q` be a prime such that `q₀ = (q - 1) / 2` is also prime
(so `q₀` is a Sophie Germain prime and `q = 2 * q₀ + 1`). Let `p : ℤ` satisfy `p ≢ -1 (mod q)`.
Then `p` is a primitive root modulo `q` (`IsPrimitiveRoot (p : ZMod q) (q - 1)`) if and only if
`p` is not a quadratic residue modulo `q` (`¬ IsSquare (p : ZMod q)`). -/
theorem lemma_5_5 {q q₀ : ℕ} (hq : q.Prime) (hq₀ : q₀.Prime) (hSG : q = 2 * q₀ + 1)
    (p : ℤ) (hp_ne : (p : ZMod q) ≠ -1) :
    IsPrimitiveRoot (p : ZMod q) (q - 1) ↔ ¬ IsSquare (p : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  set x : ZMod q := (p : ZMod q)
  have hq_ge : 5 ≤ q := by
    have := hq₀.two_le
    omega
  have hchar_ne_two : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hq_sub_one : q - 1 = 2 * q₀ := by omega
  have hcard_div : Fintype.card (ZMod q) / 2 = q₀ := by
    rw [ZMod.card q, hSG]
    omega
  by_cases hx0 : x = 0
  · rw [hx0]
    have hnot_prim : ¬ IsPrimitiveRoot (0 : ZMod q) (q - 1) := by
      intro hprim
      have h01 : (0 : ZMod q) ^ (q - 1) = 1 := hprim.pow_eq_one
      rw [zero_pow (by omega : q - 1 ≠ 0)] at h01
      exact zero_ne_one h01
    have hsq0 : IsSquare (0 : ZMod q) := ⟨0, by ring⟩
    simp [hnot_prim, hsq0]
  · rw [FiniteField.isSquare_iff hchar_ne_two hx0, hcard_div, hq_sub_one]
    constructor
    · intro hprim hpow1
      have hdvd : 2 * q₀ ∣ q₀ := hprim.dvd_of_pow_eq_one q₀ hpow1
      have hle : 2 * q₀ ≤ q₀ := Nat.le_of_dvd hq₀.pos hdvd
      have hpos : 0 < q₀ := hq₀.pos
      omega
    · intro hpow_ne_one
      rw [IsPrimitiveRoot.iff_orderOf]
      have hx_pow : x ^ (2 * q₀) = 1 := by
        rw [← hq_sub_one]
        exact ZMod.pow_card_sub_one_eq_one hx0
      have hdvd_tot : orderOf x ∣ 2 * q₀ := orderOf_dvd_of_pow_eq_one hx_pow
      set d := orderOf x
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_tot (Nat.mul_pos zero_lt_two hq₀.pos)
      have hx1 : x ≠ 1 := by
        intro h1
        apply hpow_ne_one
        rw [h1, one_pow]
      have hd_not_dvd_two : ¬ d ∣ 2 := by
        intro hd2
        have hx2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
        rcases sq_eq_one_iff.mp hx2 with h1 | hm1
        · exact hx1 h1
        · exact hp_ne hm1
      have hd_not_dvd_q0 : ¬ d ∣ q₀ := by
        intro hdq0
        exact hpow_ne_one (orderOf_dvd_iff_pow_eq_one.mp hdq0)
      by_cases hcop2 : d.Coprime 2
      · exfalso
        exact hd_not_dvd_q0 (hcop2.dvd_of_dvd_mul_left hdvd_tot)
      · have hdvd2 : 2 ∣ d := by
          have hg_dvd : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
          rcases (Nat.dvd_prime Nat.prime_two).mp hg_dvd with hg1 | hg2
          · exact absurd (Nat.coprime_iff_gcd_eq_one.mpr hg1) hcop2
          · rw [← hg2]
            exact Nat.gcd_dvd_left d 2
        rcases hdvd2 with ⟨k, hdk⟩
        rw [hdk] at hdvd_tot hd_not_dvd_two ⊢
        have hk_dvd : k ∣ q₀ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_tot
        rcases hq₀.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
        · exfalso
          exact hd_not_dvd_two (by simp)
        · rfl

/-- Natural-number specialization of Lemma 5.5 (`\label{le-3.3}`). -/
theorem lemma_5_5_nat {q q₀ : ℕ} (hq : q.Prime) (hq₀ : q₀.Prime) (hSG : q = 2 * q₀ + 1)
    (p : ℕ) (hp_ne : (p : ZMod q) ≠ -1) :
    IsPrimitiveRoot (p : ZMod q) (q - 1) ↔ ¬ IsSquare (p : ZMod q) := by
  simpa using lemma_5_5 hq hq₀ hSG (p : ℤ) (by simpa using hp_ne)

end SophieGermain

/-! ### Lemmas 5.6–5.8 and Resultant Formula: Constructive Primitive Elements -/

section ConstructivePrimitive

/-- Helper: if `P : L[X]` is nonzero and splits in `L`, and `ι : L →+* A` is an injective field
homomorphism, then every root of `P.map ι` in `A` is `ι r` for some `r ∈ P.roots`. -/
private theorem exists_mem_roots_of_splits_eval₂_eq_zero {L A : Type*} [Field L] [Field A]
    (ι : L →+* A) {P : L[X]} (hP0 : P ≠ 0) (hsplit : P.Splits) {y : A}
    (hy : (P.map ι).IsRoot y) :
    ∃ r ∈ P.roots, ι r = y := by
  have hprod := hsplit.eq_prod_roots
  have hy0 : eval y (P.map ι) = 0 := hy
  rw [hprod, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hy0
  have hlc : ι P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr (leadingCoeff_ne_zero.mpr hP0)
  have hprod0 : eval y ((Multiset.map (fun a : L => X - C a) P.roots).prod.map ι) = 0 :=
    (mul_eq_zero.mp hy0).resolve_left hlc
  rw [Polynomial.map_multiset_prod, Multiset.map_map, eval_multiset_prod,
    Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
  rcases hprod0 with ⟨p_fac, hp_fac, hzp⟩
  rw [Multiset.mem_map] at hp_fac
  rcases hp_fac with ⟨r, hr_mem, rfl⟩
  refine ⟨r, hr_mem, ?_⟩
  have heval : eval y ((X - C r).map ι) = 0 := hzp
  rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at heval
  exact heval.symm

/-- Lemma 5.6 (`\label{le-3.4}`): let `K = ℚ_[p](θ, π)` be a finite extension of `ℚ_[p]`, and let
`f, g ∈ ℚ_[p][X]` be the minimal polynomials of `θ, π` over `ℚ_[p]`. Suppose `f` and `g` split in
an extension field `L` of `ℚ_[p]`, and `h ∈ ℚ_[p]` satisfies
`h ≠ (π_u - π_v) / (θ_s - θ_t)` for all roots `θ_s ≠ θ_t` of `f` and `π_u, π_v` of `g` in `L`.
Then `ζ = h • θ + π` is a primitive element of `K` over `ℚ_[p]`, i.e., `ℚ_[p]⟮ζ⟯ = ⊤`. -/
theorem lemma_5_6 {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {θ π : K}
    (hK : IntermediateField.adjoin ℚ_[p] ({θ, π} : Set K) = ⊤)
    {L : Type*} [Field L] [Algebra ℚ_[p] L]
    (hf_splits : ((minpoly ℚ_[p] θ).map (algebraMap ℚ_[p] L)).Splits)
    (hg_splits : ((minpoly ℚ_[p] π).map (algebraMap ℚ_[p] L)).Splits)
    {h : ℚ_[p]}
    (hh : ∀ θ₁ ∈ ((minpoly ℚ_[p] θ).map (algebraMap ℚ_[p] L)).roots,
          ∀ θ₂ ∈ ((minpoly ℚ_[p] θ).map (algebraMap ℚ_[p] L)).roots,
          θ₁ ≠ θ₂ →
          ∀ π₁ ∈ ((minpoly ℚ_[p] π).map (algebraMap ℚ_[p] L)).roots,
          ∀ π₂ ∈ ((minpoly ℚ_[p] π).map (algebraMap ℚ_[p] L)).roots,
          algebraMap ℚ_[p] L h ≠ (π₁ - π₂) / (θ₁ - θ₂)) :
    ℚ_[p]⟮h • θ + π⟯ = ⊤ := by
  let A := AlgebraicClosure L
  let ιLA : L →+* A := algebraMap L A
  have _ : CharZero ℚ_[p] := inferInstance
  have _ : Algebra.IsSeparable ℚ_[p] K := inferInstance
  have _ : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  let φ : K →ₐ[ℚ_[p]] A := Classical.choice <|
    IntermediateField.nonempty_algHom_of_adjoin_splits
      (fun x _ => ⟨IsIntegral.of_finite ℚ_[p] x, IsAlgClosed.splits _⟩)
      (IntermediateField.adjoin_univ ℚ_[p] K)
  have hA_splits : ∀ x : K, ((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] A)).Splits :=
    fun _ => IsAlgClosed.splits _
  rw [Field.primitive_element_iff_algHom_eq_of_eval ℚ_[p] A hA_splits (h • θ + π) φ]
  intro ψ hφψ
  set f := minpoly ℚ_[p] θ
  set g := minpoly ℚ_[p] π
  set fL := f.map (algebraMap ℚ_[p] L)
  set gL := g.map (algebraMap ℚ_[p] L)
  have hfL0 : fL ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite ℚ_[p] θ))
  have hgL0 : gL ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite ℚ_[p] π))
  have hroot_θ : ∀ χ : K →ₐ[ℚ_[p]] A, (fL.map ιLA).IsRoot (χ θ) := by
    intro χ
    rw [IsRoot, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ_[p] L A, eval_map, ← aeval_def,
      aeval_algHom_apply, minpoly.aeval, map_zero]
  have hroot_π : ∀ χ : K →ₐ[ℚ_[p]] A, (gL.map ιLA).IsRoot (χ π) := by
    intro χ
    rw [IsRoot, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ_[p] L A, eval_map, ← aeval_def,
      aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨θ₁, hθ₁, hφθ⟩ := exists_mem_roots_of_splits_eval₂_eq_zero ιLA hfL0 hf_splits (hroot_θ φ)
  obtain ⟨θ₂, hθ₂, hψθ⟩ := exists_mem_roots_of_splits_eval₂_eq_zero ιLA hfL0 hf_splits (hroot_θ ψ)
  obtain ⟨π₁, hπ₁, hφπ⟩ := exists_mem_roots_of_splits_eval₂_eq_zero ιLA hgL0 hg_splits (hroot_π φ)
  obtain ⟨π₂, hπ₂, hψπ⟩ := exists_mem_roots_of_splits_eval₂_eq_zero ιLA hgL0 hg_splits (hroot_π ψ)
  have hrelA : ιLA (algebraMap ℚ_[p] L h * θ₁ + π₁) = ιLA (algebraMap ℚ_[p] L h * θ₂ + π₂) := by
    rw [map_add, map_mul, map_add, map_mul, hφθ, hφπ, hψθ, hψπ]
    have h1 : φ (h • θ + π) = ιLA (algebraMap ℚ_[p] L h) * φ θ + φ π := by
      rw [map_add, map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ_[p] L A]
    have h2 : ψ (h • θ + π) = ιLA (algebraMap ℚ_[p] L h) * ψ θ + ψ π := by
      rw [map_add, map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ_[p] L A]
    rw [← h1, ← h2, hφψ]
  have hrelL : algebraMap ℚ_[p] L h * θ₁ + π₁ = algebraMap ℚ_[p] L h * θ₂ + π₂ :=
    ιLA.injective hrelA
  have hθ_eq : θ₁ = θ₂ := by
    by_contra hne
    have hdiv : algebraMap ℚ_[p] L h = (π₂ - π₁) / (θ₁ - θ₂) := by
      rw [eq_div_iff (sub_ne_zero.mpr hne)]
      linear_combination hrelL
    exact hh θ₁ hθ₁ θ₂ hθ₂ hne π₂ hπ₂ π₁ hπ₁ hdiv
  have hπ_eq : π₁ = π₂ := by
    rw [hθ_eq] at hrelL
    exact add_left_cancel hrelL
  have hφψ_θ : φ θ = ψ θ := by rw [← hφθ, ← hψθ, hθ_eq]
  have hφψ_π : φ π = ψ π := by rw [← hφπ, ← hψπ, hπ_eq]
  let eqField : IntermediateField ℚ_[p] K :=
    { AlgHom.equalizer φ ψ with
      inv_mem' := by
        intro x hx
        change φ x⁻¹ = ψ x⁻¹
        have hx' : φ x = ψ x := hx
        rw [map_inv₀, map_inv₀, hx'] }
  have hle : (⊤ : IntermediateField ℚ_[p] K) ≤ eqField := by
    rw [← hK, IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | hx'
    · exact hφψ_θ
    · rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact hφψ_π
  exact AlgHom.ext fun x => hle trivial

/-- Lemma 5.7 (`\label{le-3.5}`, Robert [ref-4] p. 105): in any ultrametric normed field extension
`K` of `ℚ_[p]`, the distance between two distinct roots of unity of orders prime to `p` is `1`. -/
theorem lemma_5_7 {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {m₁ m₂ : ℕ} (hm₁ : m₁.Coprime p) (hm₂ : m₂.Coprime p)
    {ζ₁ ζ₂ : K} (hζ₁ : ζ₁ ^ m₁ = 1) (hζ₂ : ζ₂ ^ m₂ = 1) (hne : ζ₁ ≠ ζ₂) :
    dist ζ₁ ζ₂ = 1 := by
  rw [dist_eq_norm]
  set m := m₁ * m₂
  have hm_cop : m.Coprime p := hm₁.mul_left hm₂
  have hm_ne : m ≠ 0 := ne_zero_of_coprime_prime hm_cop
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hζ₁m : ζ₁ ^ m = 1 := by rw [pow_mul, hζ₁, one_pow]
  have hζ₂m : ζ₂ ^ m = 1 := by
    dsimp only [m]
    rw [mul_comm, pow_mul, hζ₂, one_pow]
  have hζ₂_ne : ζ₂ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm_ne] at hζ₂m
    exact zero_ne_one hζ₂m
  have hζ₂_norm : ‖ζ₂‖ = 1 := by
    have hpow : ‖ζ₂‖ ^ m = 1 := by rw [← norm_pow, hζ₂m, norm_one]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg ζ₂) hm_ne |>.mp hpow
  set ξ : K := ζ₁ * ζ₂⁻¹
  have hξm : ξ ^ m = 1 := by
    rw [mul_pow, inv_pow, hζ₁m, hζ₂m, inv_one, mul_one]
  have hξ_ne_one : ξ ≠ 1 := by
    intro h1
    exact hne ((mul_inv_eq_one₀ hζ₂_ne).mp h1)
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_mul, norm_inv, hζ₂_norm, inv_one, mul_one]
    have hpow : ‖ζ₁‖ ^ m = 1 := by rw [← norm_pow, hζ₁m, norm_one]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg ζ₁) hm_ne |>.mp hpow
  have hdiff_eq : ‖ζ₁ - ζ₂‖ = ‖ξ - 1‖ := by
    have hfac : ζ₁ - ζ₂ = (ξ - 1) * ζ₂ := by
      dsimp only [ξ]
      rw [sub_mul, inv_mul_cancel_right₀ hζ₂_ne, one_mul]
    rw [hfac, norm_mul, hζ₂_norm, mul_one]
  rw [hdiff_eq]
  have hle_one : ‖ξ - 1‖ ≤ 1 := by
    calc
      ‖ξ - 1‖ = ‖ξ + (-1)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖ξ‖ ‖(-1 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hξ_norm, norm_neg, norm_one, max_self]
  apply le_antisymm hle_one
  -- Geometric sum: `∑_{k < m} ξ^k = 0`, hence `∑_{k < m} (ξ^k - 1) = -m`.
  have hgeom : ∑ k ∈ Finset.range m, ξ ^ k = 0 := by
    have hmul : (ξ - 1) * ∑ k ∈ Finset.range m, ξ ^ k = 0 := by
      rw [mul_comm, geom_sum_mul, hξm, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hξ_ne_one)
  have hsum_sub : ∑ k ∈ Finset.range m, (ξ ^ k - 1) = -(m : K) := by
    rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_one, zero_sub]
  have hm_norm : ‖(-(m : K))‖ = 1 := by
    rw [norm_neg, ← map_natCast (algebraMap ℚ_[p] K) m, Algebra.algebraMap_eq_smul_one,
      norm_smul, norm_one, mul_one]
    have hndvd : ¬ p ∣ m := fun hdvd => by
      have h1 : p ∣ 1 := hm_cop ▸ Nat.dvd_gcd hdvd dvd_rfl
      exact (Fact.out : p.Prime).not_dvd_one h1
    have hle : ‖(m : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one m
    have hnot_lt : ¬ ‖(m : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_natCast_lt_one_iff]
      exact hndvd
    exact le_antisymm hle (le_of_not_gt hnot_lt)
  have hterm_le : ∀ k : ℕ, ‖ξ ^ k - 1‖ ≤ ‖ξ - 1‖ := by
    intro k
    rw [← geom_sum_mul ξ k, norm_mul, mul_comm]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    refine le_trans (norm_sum_le_sup_nnnorm (Finset.range k) (fun j => ξ ^ j)) ?_
    rw [← NNReal.coe_one, NNReal.coe_le_coe]
    refine Finset.sup_le fun j _ => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_pow, hξ_norm, one_pow]
  have hsum_le : ‖∑ k ∈ Finset.range m, (ξ ^ k - 1)‖ ≤ ‖ξ - 1‖ := by
    refine le_trans (norm_sum_le_sup_nnnorm (Finset.range m) (fun k => ξ ^ k - 1)) ?_
    rw [← coe_nnNorm (ξ - 1), NNReal.coe_le_coe]
    refine Finset.sup_le fun k _ => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact hterm_le k
  rwa [hsum_sub, hm_norm] at hsum_le

/-- Norm-form corollary of Lemma 5.7 (`\label{le-3.5}`). -/
theorem norm_sub_eq_one_of_rootsOfUnity_coprime {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {m₁ m₂ : ℕ}
    (hm₁ : m₁.Coprime p) (hm₂ : m₂.Coprime p) {ζ₁ ζ₂ : K}
    (hζ₁ : ζ₁ ^ m₁ = 1) (hζ₂ : ζ₂ ^ m₂ = 1) (hne : ζ₁ ≠ ζ₂) :
    ‖ζ₁ - ζ₂‖ = 1 := by
  rw [← dist_eq_norm]
  exact lemma_5_7 hm₁ hm₂ hζ₁ hζ₂ hne

/-- Any root of an Eisenstein polynomial over `𝒪[ℚ_[p]]` in a finite ultrametric extension of
`ℚ_[p]` has norm strictly less than `1`. -/
theorem norm_lt_one_of_aeval_eisenstein_eq_zero {p : ℕ} [Fact p.Prime] {L : Type*}
    [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    {G : 𝒪[ℚ_[p]][X]} (hG : G.IsEisensteinAt 𝓂[ℚ_[p]]) {r : L}
    (hr : aeval r G = 0) :
    ‖r‖ < 1 := by
  by_contra hnot
  push Not at hnot
  set e := G.natDegree
  have hlc_unit : IsUnit G.leadingCoeff := IsLocalRing.notMem_maximalIdeal.mp hG.leading
  have hlc_norm : ‖algebraMap 𝒪[ℚ_[p]] L G.leadingCoeff‖ = 1 := by
    rw [IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p] L, Algebra.algebraMap_eq_smul_one,
      norm_smul, norm_one, mul_one]
    exact (isUnit_integerRing_iff_norm_eq_one (p := p) G.leadingCoeff).mp hlc_unit
  by_cases he0 : e = 0
  · have hG_eq : G = C (G.coeff 0) := eq_C_of_natDegree_eq_zero he0
    have h0_lc : G.coeff 0 = G.leadingCoeff := by rw [leadingCoeff, ← he0]
    rw [hG_eq, aeval_C, h0_lc] at hr
    rw [hr, norm_zero] at hlc_norm
    exact zero_ne_one hlc_norm
  · have he_pos : 0 < e := Nat.pos_of_ne_zero he0
    have hexp : aeval r G =
        algebraMap 𝒪[ℚ_[p]] L G.leadingCoeff * r ^ e +
          ∑ k ∈ Finset.range e, algebraMap 𝒪[ℚ_[p]] L (G.coeff k) * r ^ k := by
      rw [aeval_eq_sum_range, Finset.sum_range_succ, add_comm, coeff_natDegree]
      congr 1
      · rw [Algebra.smul_def]
      · refine Finset.sum_congr rfl fun k _ => Algebra.smul_def _ _
    have hlead_norm : ‖algebraMap 𝒪[ℚ_[p]] L G.leadingCoeff * r ^ e‖ = ‖r‖ ^ e := by
      rw [norm_mul, hlc_norm, one_mul, norm_pow]
    have hlead_ge_one : 1 ≤ ‖r‖ ^ e := one_le_pow₀ hnot
    have htail_lt : ‖∑ k ∈ Finset.range e, algebraMap 𝒪[ℚ_[p]] L (G.coeff k) * r ^ k‖ <
        ‖r‖ ^ e := by
      have hcoef_lt : ∀ k ∈ Finset.range e,
          ‖algebraMap 𝒪[ℚ_[p]] L (G.coeff k) * r ^ k‖ ≤ ‖(p : ℚ_[p])‖ * ‖r‖ ^ (e - 1) := by
        intro k hk
        have hk_lt : k < e := Finset.mem_range.mp hk
        have hmem_m : G.coeff k ∈ 𝓂[ℚ_[p]] := hG.mem hk_lt
        have hlt1 : ‖(G.coeff k : ℚ_[p])‖ < 1 :=
          (mem_maximalIdeal_iff_norm_lt_one (p := p) (G.coeff k)).mp hmem_m
        have hle_p : ‖(G.coeff k : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ := by
          let a : ℤ_[p] := Padic.integerRingEquiv p (G.coeff k)
          have ha_eq : (a : ℚ_[p]) = (G.coeff k : ℚ_[p]) := by simp [a]
          rw [← ha_eq, ← PadicInt.norm_def] at hlt1 ⊢
          have hdvd : (p : ℤ_[p]) ∣ a := (PadicInt.norm_lt_one_iff_dvd a).mp hlt1
          rcases hdvd with ⟨b, hab⟩
          rw [hab, norm_mul, PadicInt.norm_p, Padic.norm_p]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one b)
        rw [norm_mul, IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p] L,
          Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one, norm_pow]
        have hpow_le : ‖r‖ ^ k ≤ ‖r‖ ^ (e - 1) :=
          pow_le_pow_right₀ hnot (Nat.le_sub_one_of_lt hk_lt)
        exact mul_le_mul hle_p hpow_le (pow_nonneg (norm_nonneg r) k) (norm_nonneg _)
      have hsup_le :
          ‖∑ k ∈ Finset.range e, algebraMap 𝒪[ℚ_[p]] L (G.coeff k) * r ^ k‖ ≤
            ‖(p : ℚ_[p])‖ * ‖r‖ ^ (e - 1) := by
        refine le_trans
          (norm_sum_le_sup_nnnorm (Finset.range e)
            (fun k => algebraMap 𝒪[ℚ_[p]] L (G.coeff k) * r ^ k)) ?_
        have hnonneg : 0 ≤ ‖(p : ℚ_[p])‖ * ‖r‖ ^ (e - 1) :=
          mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
        rw [← Real.coe_toNNReal _ hnonneg, NNReal.coe_le_coe]
        refine Finset.sup_le fun k hk => ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hnonneg]
        exact hcoef_lt k hk
      have hp_lt_one : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
      have hr_pos : 0 < ‖r‖ := lt_of_lt_of_le zero_lt_one hnot
      have hstrict : ‖(p : ℚ_[p])‖ * ‖r‖ ^ (e - 1) < 1 * ‖r‖ ^ e := by
        have h1 : ‖(p : ℚ_[p])‖ * ‖r‖ ^ (e - 1) < 1 * ‖r‖ ^ (e - 1) :=
          mul_lt_mul_of_pos_right hp_lt_one (pow_pos hr_pos _)
        have h2 : 1 * ‖r‖ ^ (e - 1) ≤ 1 * ‖r‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnot (Nat.sub_le e 1)) zero_le_one
        exact lt_of_lt_of_le h1 h2
      rw [one_mul] at hstrict
      exact lt_of_le_of_lt hsup_le hstrict
    have hsum_norm : ‖aeval r G‖ = ‖r‖ ^ e := by
      have hne_lead :
          ‖algebraMap 𝒪[ℚ_[p]] L G.leadingCoeff * r ^ e‖ ≠
            ‖∑ k ∈ Finset.range e, algebraMap 𝒪[ℚ_[p]] L (G.coeff k) * r ^ k‖ := by
        rw [hlead_norm]
        exact ne_of_gt htail_lt
      rw [hexp, norm_add_eq_max_of_norm_ne hne_lead, hlead_norm, max_eq_left htail_lt.le]
    rw [hr, norm_zero] at hsum_norm
    linarith

/-- Variant of `norm_lt_one_of_aeval_eisenstein_eq_zero` phrased via the mapped polynomial in
`ℚ_[p][X]`, avoiding any `IsScalarTower 𝒪[ℚ_[p]] ℚ_[p] L` synthesis requirement on callers. -/
theorem norm_lt_one_of_aeval_eisenstein_map_eq_zero {p : ℕ} [Fact p.Prime] {L : Type*}
    [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    {G : 𝒪[ℚ_[p]][X]} (hG : G.IsEisensteinAt 𝓂[ℚ_[p]]) {r : L}
    (hr : aeval r (G.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])) = 0) :
    ‖r‖ < 1 := by
  rw [aeval_map_algebraMap] at hr
  exact norm_lt_one_of_aeval_eisenstein_eq_zero hG hr

/-- Helper for Lemma 5.8 over an abstract finite extension `L/ℚ_[p]` in which `minpoly ℚ_[p] θ`
and `minpoly ℚ_[p] π` split. Keeping `L` abstract avoids unfolding `SplittingField` during
typeclass unification. -/
private theorem lemma_5_8_of_splits {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hqp : q ≠ p)
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {θ π : K} (hK : IntermediateField.adjoin ℚ_[p] ({θ, π} : Set K) = ⊤)
    (hθ : IsPrimitiveRoot θ q)
    {G : 𝒪[ℚ_[p]][X]} (hG : G.IsEisensteinAt 𝓂[ℚ_[p]]) (hπ : aeval π G = 0)
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (hf_splits : ((minpoly ℚ_[p] θ).map (algebraMap ℚ_[p] L)).Splits)
    (hg_splits : ((minpoly ℚ_[p] π).map (algebraMap ℚ_[p] L)).Splits) :
    ℚ_[p]⟮θ + π⟯ = ⊤ := by
  have _ : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  let _ : NormedField L := TauCeti.algebraicExtensionNormedField ℚ_[p] L
  have _ : IsUltrametricDist L := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  let _ : NormedAlgebra ℚ_[p] L :=
    ⟨fun a x => by
      rw [Algebra.smul_def, norm_mul, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
      have hnav : ((TauCeti.normalizedAbsoluteValue ℚ_[p] a : ℝ≥0) : ℝ) = ‖a‖ :=
        (congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm p a)).trans (coe_nnNorm a)
      refine le_of_eq ?_
      rw [← hnav]
      rfl⟩
  set f := minpoly ℚ_[p] θ
  set g := minpoly ℚ_[p] π
  have hcop_qp : q.Coprime p := (hq.coprime_iff_not_dvd).mpr fun hdvd =>
    hqp (((Fact.out : p.Prime).eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one)
  have hf_dvd_Xq : f ∣ X ^ q - 1 := by
    refine minpoly.dvd ℚ_[p] θ ?_
    rw [map_sub, map_pow, aeval_X, map_one, hθ.pow_eq_one, sub_self]
  have hg_dvd_G : g ∣ G.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) := by
    refine minpoly.dvd ℚ_[p] π ?_
    rwa [aeval_map_algebraMap]
  have hh : ∀ θ₁ ∈ (f.map (algebraMap ℚ_[p] L)).roots,
      ∀ θ₂ ∈ (f.map (algebraMap ℚ_[p] L)).roots,
      θ₁ ≠ θ₂ →
      ∀ π₁ ∈ (g.map (algebraMap ℚ_[p] L)).roots,
      ∀ π₂ ∈ (g.map (algebraMap ℚ_[p] L)).roots,
      algebraMap ℚ_[p] L 1 ≠ (π₁ - π₂) / (θ₁ - θ₂) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hne π₁ hπ₁ π₂ hπ₂ heq
    have hθ₁_pow : θ₁ ^ q = 1 := by
      have hr : (f.map (algebraMap ℚ_[p] L)).IsRoot θ₁ := (mem_roots_iff_aeval_eq_zero
        (Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite ℚ_[p] θ)))).mp hθ₁
      have hdvd' := Polynomial.map_dvd (algebraMap ℚ_[p] L) hf_dvd_Xq
      have hr' : ((X ^ q - 1 : ℚ_[p][X]).map (algebraMap ℚ_[p] L)).IsRoot θ₁ :=
        dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hdvd')
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
        eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hr'
      exact hr'
    have hθ₂_pow : θ₂ ^ q = 1 := by
      have hr : (f.map (algebraMap ℚ_[p] L)).IsRoot θ₂ := (mem_roots_iff_aeval_eq_zero
        (Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite ℚ_[p] θ)))).mp hθ₂
      have hdvd' := Polynomial.map_dvd (algebraMap ℚ_[p] L) hf_dvd_Xq
      have hr' : ((X ^ q - 1 : ℚ_[p][X]).map (algebraMap ℚ_[p] L)).IsRoot θ₂ :=
        dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hdvd')
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
        eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hr'
      exact hr'
    have hθ_dist : ‖θ₁ - θ₂‖ = 1 :=
      norm_sub_eq_one_of_rootsOfUnity_coprime hcop_qp hcop_qp hθ₁_pow hθ₂_pow hne
    have hπ_lt : ∀ r ∈ (g.map (algebraMap ℚ_[p] L)).roots, ‖r‖ < 1 := by
      intro r hr_mem
      have hr : (g.map (algebraMap ℚ_[p] L)).IsRoot r := (mem_roots_iff_aeval_eq_zero
        (Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite ℚ_[p] π)))).mp hr_mem
      have hdvd' := Polynomial.map_dvd (algebraMap ℚ_[p] L) hg_dvd_G
      have hr' := dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hdvd')
      have hr0 : eval r ((G.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])).map (algebraMap ℚ_[p] L)) = 0 := hr'
      rw [eval_map, ← aeval_def] at hr0
      exact norm_lt_one_of_aeval_eisenstein_map_eq_zero hG hr0
    have hπ₁_lt : ‖π₁‖ < 1 := hπ_lt π₁ hπ₁
    have hπ₂_lt : ‖π₂‖ < 1 := hπ_lt π₂ hπ₂
    have hπ_diff_lt : ‖π₁ - π₂‖ < 1 := by
      calc
        ‖π₁ - π₂‖ = ‖π₁ + (-π₂)‖ := by rw [sub_eq_add_neg]
        _ ≤ max ‖π₁‖ ‖-π₂‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := by
          rw [norm_neg]
          exact max_lt hπ₁_lt hπ₂_lt
    have hquot_lt : ‖(π₁ - π₂) / (θ₁ - θ₂)‖ < 1 := by
      rw [norm_div, hθ_dist, div_one]
      exact hπ_diff_lt
    rw [← heq, map_one, norm_one] at hquot_lt
    exact lt_irrefl 1 hquot_lt
  simpa only [one_smul] using lemma_5_6 hK hf_splits hg_splits hh

/-- Lemma 5.8 (`\label{le-3.6}`): let `q ≠ p` be a prime number, `θ` a primitive `q`-th root of
unity in a finite extension `K = ℚ_[p](θ, π)` whose minimal polynomial over `ℚ_[p]` has degree
`f = q - 1`, and `π` a root of an Eisenstein polynomial `G ∈ 𝒪[ℚ_[p]][X]`. Then `ζ = θ + π` is a
primitive element of `K` over `ℚ_[p]`, i.e., `ℚ_[p]⟮θ + π⟯ = ⊤`. -/
theorem lemma_5_8 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hqp : q ≠ p)
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {θ π : K} (hK : IntermediateField.adjoin ℚ_[p] ({θ, π} : Set K) = ⊤)
    (hθ : IsPrimitiveRoot θ q) (hdeg : (minpoly ℚ_[p] θ).natDegree = q - 1)
    {G : 𝒪[ℚ_[p]][X]} (hG : G.IsEisensteinAt 𝓂[ℚ_[p]]) (hπ : aeval π G = 0) :
    ℚ_[p]⟮θ + π⟯ = ⊤ := by
  have _hf_pos : 0 < (minpoly ℚ_[p] θ).natDegree := by
    rw [hdeg]
    exact Nat.sub_pos_of_lt hq.one_lt
  set f := minpoly ℚ_[p] θ
  set g := minpoly ℚ_[p] π
  have hfg_ne : f * g ≠ 0 := mul_ne_zero
    (minpoly.ne_zero (IsIntegral.of_finite ℚ_[p] θ))
    (minpoly.ne_zero (IsIntegral.of_finite ℚ_[p] π))
  have hsplit_fg : ((f * g).map (algebraMap ℚ_[p] (SplittingField (f * g)))).Splits :=
    SplittingField.splits (f * g)
  have hf_splits : (f.map (algebraMap ℚ_[p] (SplittingField (f * g)))).Splits :=
    hsplit_fg.of_dvd (Polynomial.map_ne_zero hfg_ne)
      (Polynomial.map_dvd _ (dvd_mul_right f g))
  have hg_splits : (g.map (algebraMap ℚ_[p] (SplittingField (f * g)))).Splits :=
    hsplit_fg.of_dvd (Polynomial.map_ne_zero hfg_ne)
      (Polynomial.map_dvd _ (dvd_mul_left g f))
  exact lemma_5_8_of_splits hq hqp hK hθ hG hπ hf_splits hg_splits

/-! ### Resultant Minimal Polynomial Formula (`F(X) = Res_Y(G(Y), H(X - Y))`) -/

/-- Section 5 resultant polynomial `F(X) = Res_Y(G(Y), H(X - Y))` in `R[X]`, where the outer
polynomial ring variable represents `Y` and `C X` represents `X`. -/
def resultantShiftPoly {R : Type*} [CommRing R] (G H : R[X]) : R[X] :=
  (G.map C).resultant ((H.map C).comp (C X - X))

/-- Degree in `Y` of `H(X - Y) ∈ R[X][Y]` for monic `H` over a nontrivial domain `R`. -/
theorem natDegree_comp_C_X_sub_X {R : Type*} [CommRing R] [IsDomain R] {H : R[X]}
    (hH : H.Monic) :
    ((H.map (C : R →+* R[X])).comp (C X - X)).natDegree = H.natDegree := by
  have hlin_deg : (C X - X : R[X][X]).natDegree = 1 := by
    rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_neg, natDegree_X]
    · rw [natDegree_C, natDegree_neg, natDegree_X]
      exact zero_lt_one
  rw [natDegree_comp, hH.natDegree_map, hlin_deg, mul_one]

/-- `resultantShiftPoly` commutes with injective field homomorphisms on monic inputs. -/
theorem map_resultantShiftPoly {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    {G H : F[X]} (hG : G.Monic) (hH : H.Monic) :
    (resultantShiftPoly G H).map ι = resultantShiftPoly (G.map ι) (H.map ι) := by
  dsimp only [resultantShiftPoly]
  set P : F[X][X] := (H.map C).comp (C X - X)
  have hmap_G : (G.map C).map (Polynomial.mapRingHom ι) = (G.map ι).map C := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext a
    simp
  have hmap_P : P.map (Polynomial.mapRingHom ι) = ((H.map ι).map C).comp (C X - X) := by
    dsimp only [P]
    rw [Polynomial.map_comp, Polynomial.map_sub, map_X, map_C]
    have hCX : Polynomial.mapRingHom ι X = X := by simp
    have hHmap : (H.map C).map (Polynomial.mapRingHom ι) = (H.map ι).map C := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext a
      simp
    rw [hCX, hHmap]
  have hdeg1 : ((G.map C).map (Polynomial.mapRingHom ι)).natDegree = (G.map C).natDegree := by
    rw [hmap_G, (hG.map ι).natDegree_map, hG.natDegree_map, hG.natDegree_map]
  have hdeg2 : (P.map (Polynomial.mapRingHom ι)).natDegree = P.natDegree := by
    rw [hmap_P, natDegree_comp_C_X_sub_X (hH.map ι), natDegree_comp_C_X_sub_X hH,
      hH.natDegree_map]
  have hres := Polynomial.resultant_map_of_natDegree_eq (Polynomial.mapRingHom ι) hdeg1 hdeg2
  rw [hmap_G, hmap_P] at hres
  exact hres.symm

/-- When `G = ∏_{r ∈ s} (X - r)` splits into linear factors over a field `L`,
`resultantShiftPoly G H = ∏_{r ∈ s} H(X - r)`. -/
theorem resultantShiftPoly_multiset_prod {L : Type*} [Field L] (s : Multiset L) (H : L[X]) :
    resultantShiftPoly (s.map (fun r => X - C r)).prod H =
      (s.map (fun r => H.comp (X - C r))).prod := by
  set P : L[X][X] := (H.map C).comp (C X - X)
  have hP_eval : ∀ r : L, P.eval (C r) = H.comp (X - C r) := by
    intro r
    dsimp only [P]
    rw [eval_comp, eval_sub, eval_C, eval_X, eval_map]
    rfl
  induction s using Multiset.induction_on with
  | empty =>
    simp [resultantShiftPoly]
  | @cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    dsimp only [resultantShiftPoly] at ih ⊢
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    have hm1 : (X - C (C r) : L[X][X]).Monic := monic_X_sub_C (C r)
    have hm2 : ((Multiset.map (fun a => X - C a) s).prod.map (C : L →+* L[X])).Monic :=
      (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).map C
    rw [hm1.natDegree_mul hm2, Polynomial.resultant_mul_left _ _ _ _ le_rfl,
      natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl, hP_eval r, ih]

/-- For monic `G, H` over a field `F`, `resultantShiftPoly G H` is monic of degree
`G.natDegree * H.natDegree`. -/
theorem resultantShiftPoly_monic_and_natDegree {F : Type*} [Field F] {G H : F[X]}
    (hG : G.Monic) (hH : H.Monic) :
    (resultantShiftPoly G H).Monic ∧
      (resultantShiftPoly G H).natDegree = G.natDegree * H.natDegree := by
  let L := SplittingField G
  let ι : F →+* L := algebraMap F L
  have hsplit : (G.map ι).Splits := SplittingField.splits G
  have hGL : G.map ι = ((G.map ι).roots.map (fun r => X - C r)).prod := by
    have hprod := hsplit.eq_prod_roots
    rw [(hG.map ι).leadingCoeff, C_1, one_mul] at hprod
    exact hprod
  have hcards : (G.map ι).roots.card = G.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, hG.natDegree_map]
  have hmap_eq : (resultantShiftPoly G H).map ι =
      ((G.map ι).roots.map (fun r => (H.map ι).comp (X - C r))).prod := by
    have hres := resultantShiftPoly_multiset_prod (G.map ι).roots (H.map ι)
    rw [← hGL] at hres
    rw [map_resultantShiftPoly ι hG hH, hres]
  have hfac_monic : ∀ p_fac ∈ (G.map ι).roots.map (fun r => (H.map ι).comp (X - C r)),
      p_fac.Monic := by
    intro p_fac hp
    rw [Multiset.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩
    exact (hH.map ι).comp (monic_X_sub_C r) (by simp)
  have hprod_monic : (((G.map ι).roots.map (fun r => (H.map ι).comp (X - C r))).prod).Monic :=
    monic_multiset_prod_of_monic _ _ fun r _ => (hH.map ι).comp (monic_X_sub_C r) (by simp)
  have hprod_deg :
      (((G.map ι).roots.map (fun r => (H.map ι).comp (X - C r))).prod).natDegree =
        G.natDegree * H.natDegree := by
    rw [natDegree_multiset_prod_of_monic _ hfac_monic, Multiset.map_map]
    have hconst : Multiset.map (natDegree ∘ fun r => (H.map ι).comp (X - C r)) (G.map ι).roots =
        Multiset.replicate (G.map ι).roots.card H.natDegree := by
      have hdeg_each : ∀ r : L, ((H.map ι).comp (X - C r)).natDegree = H.natDegree := by
        intro r
        rw [natDegree_comp, hH.natDegree_map, natDegree_X_sub_C, mul_one]
      rw [← Multiset.map_const]
      exact Multiset.map_congr rfl fun r _ => hdeg_each r
    rw [hconst, Multiset.sum_replicate, smul_eq_mul, hcards]
  have hmonic_F : (resultantShiftPoly G H).Monic := by
    have hlc : ι (resultantShiftPoly G H).leadingCoeff = 1 := by
      rw [← leadingCoeff_map_of_injective ι.injective, hmap_eq]
      exact hprod_monic.leadingCoeff
    exact ι.injective (by rw [hlc, map_one])
  have hdeg_F : (resultantShiftPoly G H).natDegree = G.natDegree * H.natDegree := by
    rw [← natDegree_map_eq_of_injective ι.injective, hmap_eq, hprod_deg]
  exact ⟨hmonic_F, hdeg_F⟩

/-- If `aeval π G = 0` and `aeval θ H = 0` for monic `G, H ∈ F[X]`, then `θ + π` is a root of
`F(X) = Res_Y(G(Y), H(X - Y))`. -/
theorem aeval_add_resultantShiftPoly_eq_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    {G H : F[X]} (hG : G.Monic) (hH : H.Monic) {θ π : K}
    (hπ : aeval π G = 0) (hθ : aeval θ H = 0) :
    aeval (θ + π) (resultantShiftPoly G H) = 0 := by
  let A := AlgebraicClosure K
  have hsplitG : (G.map (algebraMap F A)).Splits := IsAlgClosed.splits (G.map (algebraMap F A))
  have hGA_prod :
      G.map (algebraMap F A) = ((G.map (algebraMap F A)).roots.map (fun r => X - C r)).prod := by
    have hprod := hsplitG.eq_prod_roots
    rw [(hG.map (algebraMap F A)).leadingCoeff, C_1, one_mul] at hprod
    exact hprod
  have hπ_root : (G.map (algebraMap F A)).IsRoot (algebraMap K A π) := by
    rw [IsRoot, eval_map, ← aeval_def, aeval_algebraMap_apply A π G, hπ, map_zero]
  have hπ_mem : algebraMap K A π ∈ (G.map (algebraMap F A)).roots :=
    (mem_roots ((hG.map (algebraMap F A)).ne_zero)).mpr hπ_root
  have hmap_eq : (resultantShiftPoly G H).map (algebraMap F A) =
      ((G.map (algebraMap F A)).roots.map
        (fun r => (H.map (algebraMap F A)).comp (X - C r))).prod := by
    have hres := resultantShiftPoly_multiset_prod (G.map (algebraMap F A)).roots
      (H.map (algebraMap F A))
    rw [← hGA_prod] at hres
    rw [map_resultantShiftPoly (algebraMap F A) hG hH, hres]
  apply (algebraMap K A).injective
  rw [map_zero, ← aeval_algebraMap_apply A (θ + π), aeval_def, ← eval_map, hmap_eq,
    eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  refine ⟨(H.map (algebraMap F A)).comp (X - C (algebraMap K A π)), ?_, ?_⟩
  · rw [Multiset.mem_map]
    exact ⟨algebraMap K A π, hπ_mem, rfl⟩
  · rw [eval_comp, eval_sub, eval_X, eval_C, map_add, add_sub_cancel_right,
      eval_map, ← aeval_def, aeval_algebraMap_apply A θ H, hθ, map_zero]

/-- Section 5 resultant minimal-polynomial formula (p. 6, line 380 & Algorithm Step 4): when
`G, H ∈ F[X]` are monic with `aeval π G = 0` and `aeval θ H = 0`, `ζ = θ + π` generates `K/F`,
and `[K : F] = deg G * deg H`, the resultant `F(X) = Res_Y(G(Y), H(X - Y))` equals the minimal
polynomial `minpoly F (θ + π)`. -/
theorem resultantShiftPoly_eq_minpoly_add {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {G H : F[X]} (hG : G.Monic) (hH : H.Monic)
    {θ π : K} (hπ : aeval π G = 0) (hθ : aeval θ H = 0)
    (hgen : F⟮θ + π⟯ = ⊤) (hdim : Module.finrank F K = G.natDegree * H.natDegree) :
    resultantShiftPoly G H = minpoly F (θ + π) := by
  obtain ⟨hmonic, hdeg⟩ := resultantShiftPoly_monic_and_natDegree hG hH
  have hint : IsIntegral F (θ + π) := IsIntegral.of_finite F (θ + π)
  have hdvd : minpoly F (θ + π) ∣ resultantShiftPoly G H :=
    minpoly.dvd F (θ + π) (aeval_add_resultantShiftPoly_eq_zero hG hH hπ hθ)
  have hdeg_mp : (minpoly F (θ + π)).natDegree = G.natDegree * H.natDegree := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq F (θ + π)).mp hgen, hdim]
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd
    (by rw [hdeg, hdeg_mp])

end ConstructivePrimitive

end Papers.arxiv_2410_17982
