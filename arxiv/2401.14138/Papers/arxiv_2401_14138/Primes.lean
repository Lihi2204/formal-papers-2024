module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LucasPrimality

/-!
# Modular Exponentiation, Euler's Non-Square Criterion, and Certified Primes

This module provides a self-contained, kernel-checked computational toolkit for binary and base-16
modular exponentiation, modular inversion in `ZMod p`, Euler's non-square criterion, and
Lucas-Pratt primality certification under standard Lean axioms.

## Main declarations

- **Binary and base-16 modular arithmetic**:
  `Papers.«arxiv-2401.14138».modPow`, `Papers.«arxiv-2401.14138».modPow_zero`,
  `Papers.«arxiv-2401.14138».modPow_eq_pow_mod`, `Papers.«arxiv-2401.14138».modPow_lt`,
  `Papers.«arxiv-2401.14138».modPow_eq`, `Papers.«arxiv-2401.14138».modPow16Aux`,
  `Papers.«arxiv-2401.14138».modPow16`, `Papers.«arxiv-2401.14138».modPow16_eq_modPow`,
  `Papers.«arxiv-2401.14138».modPow16_eq`, `Papers.«arxiv-2401.14138».zmodInv`,
  `Papers.«arxiv-2401.14138».zmodInv_eq_inv`,
  `Papers.«arxiv-2401.14138».not_isSquare_zmod_of_modPow`,
  `Papers.«arxiv-2401.14138».not_isSquare_zmod_of_modPow16`.
- **Certified Lucas-Pratt primality**:
  `Papers.«arxiv-2401.14138».factorProd`, `Papers.«arxiv-2401.14138».checkLucasWitness`,
  `Papers.«arxiv-2401.14138».prime_of_modPow`, `Papers.«arxiv-2401.14138».prime_of_lucas`, and
  primality theorems `Papers.«arxiv-2401.14138».prime_*` for every prime used in
  `arXiv:2401.14138v1` and their Pratt certificate factors.

## Source correspondence

- Supports all prime certifications and quadratic non-residue checks in
  `main.tex`.
-/

public section

namespace Papers.arxiv_2401_14138

/-! ### Part 1: Binary Modular Exponentiation and Euler's Criterion -/

/-- Binary modular exponentiation computing `a ^ e % m` by recursively halving `e`. -/
@[expose] def modPow (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let half := modPow a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Base case of `modPow` at exponent `0`. -/
@[simp] theorem modPow_zero (a m : ℕ) : modPow a 0 m = 1 % m := by rw [modPow]; simp

/-- `modPow a e m` agrees with `(a ^ e) % m` for all natural numbers `a`, `e`, and `m`. -/
theorem modPow_eq_pow_mod (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rcases eq_or_ne e 0 with rfl | he
    · simp
    · rw [modPow]; simp only [he, ↓reduceDIte]
      rw [ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide))]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (e / 2 + e / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
      · simp only [h2, ↓reduceIte, hsq]; congr 2; omega
      · simp only [h2, Nat.one_ne_zero, ↓reduceIte, Nat.mod_mul_mod, hsq]
        rw [← pow_succ]; congr 2; omega

/-- For positive modulus `m`, `modPow a e m` is strictly less than `m`. -/
theorem modPow_lt (a e m : ℕ) (hm : 0 < m) : modPow a e m < m :=
  modPow_eq_pow_mod a e m ▸ Nat.mod_lt _ hm

/-- Casting `modPow a e m` to `ZMod m` equals `(a : ZMod m) ^ e`. -/
@[simp] theorem modPow_eq (a e m : ℕ) : (modPow a e m : ZMod m) = (a : ZMod m) ^ e := by
  rw [modPow_eq_pow_mod, ZMod.natCast_mod, Nat.cast_pow]

/-- Structural base-16 helper for kernel evaluation of modular powers with exponents `≤ 16`. -/
@[expose] def modPow16Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | _ + 1, _, 0, m => 1 % m
  | k + 1, a, e, m => ((modPow16Aux k a (e / 16) m) ^ 16 * a ^ (e % 16)) % m

/-- Fast structural modular exponentiation computing `modPow a e m` in base 16. -/
@[expose] def modPow16 (a e m : ℕ) : ℕ := modPow16Aux (Nat.log2 e + 1) a e m

private theorem modPow16Aux_eq_pow_mod (a m : ℕ) :
    ∀ k e : ℕ, e < 2 ^ k → modPow16Aux k a e m = a ^ e % m
  | 0, e, he => by
    obtain rfl : e = 0 := Nat.lt_one_iff.mp (by simpa using he); simp [modPow16Aux]
  | _ + 1, 0, _ => by simp [modPow16Aux]
  | k + 1, e + 1, he => by
    have hpow : 2 ^ (k + 1) ≤ 16 * 2 ^ k := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ (by decide)
    have hdiv : (e + 1) / 16 < 2 ^ k := Nat.div_lt_of_lt_mul (lt_of_lt_of_le he hpow)
    simp only [modPow16Aux]
    rw [modPow16Aux_eq_pow_mod a m k ((e + 1) / 16) hdiv, Nat.mul_mod, ← Nat.pow_mod,
      ← Nat.mul_mod, ← pow_mul, ← pow_add]
    congr 2; omega

/-- `modPow16` coincides with `modPow` for all `a`, `e`, and `m`. -/
theorem modPow16_eq_modPow (a e m : ℕ) : modPow16 a e m = modPow a e m := by
  rw [modPow16, modPow_eq_pow_mod]
  refine modPow16Aux_eq_pow_mod a m (Nat.log2 e + 1) e ?_
  rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) e

/-- Casting `modPow16 a e m` to `ZMod m` equals `(a : ZMod m) ^ e`. -/
@[simp] theorem modPow16_eq (a e m : ℕ) : (modPow16 a e m : ZMod m) = (a : ZMod m) ^ e := by
  rw [modPow16_eq_modPow, modPow_eq]

/-- Computable multiplicative inverse in `ZMod p` via Fermat's little theorem and `modPow16`. -/
@[expose] def zmodInv (p : ℕ) (x : ZMod p) : ZMod p :=
  match p with
  | 0 => x⁻¹
  | n + 1 => if x.val = 0 then 0 else ((modPow16 x.val (n - 1) (n + 1) : ℕ) : ZMod (n + 1))

/-- When `p` is prime, `zmodInv p x` agrees with `x⁻¹` in `ZMod p`. -/
@[simp] theorem zmodInv_eq_inv (p : ℕ) [Fact p.Prime] (x : ZMod p) : zmodInv p x = x⁻¹ := by
  rcases p with _ | n
  · exact absurd (Fact.out : Nat.Prime 0) Nat.not_prime_zero
  · have hn : 1 ≤ n := by have := (Fact.out : Nat.Prime (n + 1)).two_le; omega
    simp only [zmodInv]
    by_cases hx : x.val = 0
    · simp [show x = 0 from by rw [← ZMod.natCast_zmod_val x, hx, Nat.cast_zero]]
    · simp only [hx, ↓reduceIte, modPow16_eq, ZMod.natCast_zmod_val]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel hn]
      have hpow := ZMod.pow_card_sub_one_eq_one (a := x) fun h0 ↦ hx (by simp [h0])
      rwa [Nat.add_sub_cancel] at hpow

/-- Euler's non-square criterion via binary modular exponentiation: if `p > 2` is prime and
`modPow a (p / 2) p = p - 1`, then `(a : ZMod p)` is not a square. -/
theorem not_isSquare_zmod_of_modPow {p a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : modPow a (p / 2) p = p - 1) : ¬ IsSquare (a : ZMod p) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have ha_pow : (a : ZMod p) ^ (p / 2) = -1 := by
    rw [← modPow_eq, h, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hneg : (-1 : ZMod p) ≠ 0 := fun h0 ↦ by have h1 := neg_eq_zero.mp h0; simp at h1
  have ha_ne_zero : (a : ZMod p) ≠ 0 := fun ha0 ↦ by
    rw [ha0, zero_pow (Nat.div_pos hp.two_le (by decide)).ne'] at ha_pow
    exact hneg ha_pow.symm
  rw [@ZMod.euler_criterion p hfact (a : ZMod p) ha_ne_zero, ha_pow]
  intro h1
  have h2 : (2 : ZMod p) = 0 := by linear_combination -h1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

/-- Variant of `not_isSquare_zmod_of_modPow` using the fast base-16 evaluator `modPow16`. -/
theorem not_isSquare_zmod_of_modPow16 {p a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : modPow16 a (p / 2) p = p - 1) : ¬ IsSquare (a : ZMod p) :=
  not_isSquare_zmod_of_modPow hp hp2 (by rwa [← modPow16_eq_modPow])

/-! ### Part 2: Certified Primality via Lucas's Theorem -/

/-- Product `∏ (q, k) ∈ factors, q ^ k` used to represent prime factorizations of `p - 1`. -/
@[expose] def factorProd (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun qk ↦ qk.1 ^ qk.2).prod

/-- Computable Boolean certificate check for Lucas's primality test using `modPow16`. -/
@[expose] def checkLucasWitness (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) &&
  decide (factorProd factors = p - 1) &&
  decide (modPow16 a (p - 1) p = 1) &&
  factors.all fun qk ↦ decide (modPow16 a ((p - 1) / qk.1) p ≠ 1)

private theorem exists_mem_of_prime_dvd_factorProd {q : ℕ} (hq : q.Prime) :
    ∀ {l : List (ℕ × ℕ)}, q ∣ factorProd l → (∀ x ∈ l, x.1.Prime) → ∃ x ∈ l, x.1 = q
  | [], hdvd, _ => by
    simp only [factorProd, List.map_nil, List.prod_nil] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | (r, k) :: rest, hdvd, hprimes => by
    simp only [factorProd, List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hr | hrest
    · have hqr : q ∣ r := hq.dvd_of_dvd_pow hr
      rcases (Nat.dvd_prime (hprimes (r, k) (by simp))).mp hqr with h1 | rfl
      · exact absurd h1 hq.ne_one
      · exact ⟨(q, k), by simp, rfl⟩
    · obtain ⟨x, hx, hxq⟩ :=
        exists_mem_of_prime_dvd_factorProd hq hrest fun y hy ↦ hprimes y (by simp [hy])
      exact ⟨x, by simp [hx], hxq⟩

/-- Certified primality theorem via `lucas_primality` and `modPow`. -/
theorem prime_of_modPow (p a : ℕ) (factors : List (ℕ × ℕ)) (hp : 1 < p)
    (hfac : factorProd factors = p - 1) (hprimes : ∀ qk ∈ factors, qk.1.Prime)
    (ha : modPow a (p - 1) p = 1) (hd : ∀ qk ∈ factors, modPow a ((p - 1) / qk.1) p ≠ 1) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) (by rw [← modPow_eq, ha, Nat.cast_one]) fun q hq _ _ ↦ ?_
  obtain ⟨qk, hqk_mem, hqk_eq⟩ :=
    exists_mem_of_prime_dvd_factorProd hq (by rwa [hfac]) hprimes
  have hcast : ((modPow a ((p - 1) / q) p : ℕ) : ZMod p) = (1 : ZMod p) := by rwa [modPow_eq]
  have hval := congrArg ZMod.val hcast
  have h1 : (1 : ZMod p).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hp]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (modPow_lt a _ p (Nat.zero_lt_one.trans hp)), h1] at hval
  exact (hqk_eq ▸ hd qk hqk_mem) hval

/-- Certified primality theorem via `checkLucasWitness` (using `modPow16` internally). -/
theorem prime_of_lucas (p a : ℕ) (factors : List (ℕ × ℕ))
    (hcheck : checkLucasWitness p a factors = true)
    (hprimes : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
  simp only [checkLucasWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨hp, hfac⟩, ha⟩, hd⟩
  exact prime_of_modPow p a factors hp hfac hprimes
    (by rwa [← modPow16_eq_modPow]) fun qk hqk ↦ by rw [← modPow16_eq_modPow]; exact hd qk hqk

private lemma pl (p a : ℕ) (fs : List (ℕ × ℕ)) (h1 : checkLucasWitness p a fs = true)
    (h2 : ∀ qk ∈ fs, qk.1.Prime) : p.Prime := prime_of_lucas p a fs h1 h2
private lemma p2 : Nat.Prime 2 := Nat.prime_two
private lemma p3 : Nat.Prime 3 := Nat.prime_three
private lemma p5 : Nat.Prime 5 := Nat.prime_five
private lemma prime_7 : Nat.Prime 7 := by decide
/-- Primality of `11`. -/
theorem prime_11 : Nat.Prime 11 := pl 11 2 [(2, 1), (5, 1)] (by decide) (by simp [p2, p5])
/-- Primality of `13`. -/
theorem prime_13 : Nat.Prime 13 := pl 13 2 [(2, 2), (3, 1)] (by decide) (by simp [p2, p3])
/-- Primality of `17`. -/
theorem prime_17 : Nat.Prime 17 := pl 17 3 [(2, 4)] (by decide) (by simp [p2])
/-- Primality of `19`. -/
theorem prime_19 : Nat.Prime 19 := pl 19 2 [(2, 1), (3, 2)] (by decide) (by simp [p2, p3])
/-- Primality of `23`. -/
theorem prime_23 : Nat.Prime 23 := pl 23 5 [(2, 1), (11, 1)] (by decide) (by simp [p2, prime_11])
/-- Primality of `29`. -/
theorem prime_29 : Nat.Prime 29 := pl 29 2 [(2, 2), (7, 1)] (by decide) (by simp [p2, prime_7])
/-- Primality of `31`. -/
theorem prime_31 : Nat.Prime 31 :=
  pl 31 3 [(2, 1), (3, 1), (5, 1)] (by decide) (by simp [p2, p3, p5])
/-- Primality of `37`. -/
theorem prime_37 : Nat.Prime 37 := pl 37 2 [(2, 2), (3, 2)] (by decide) (by simp [p2, p3])
/-- Primality of `41`. -/
theorem prime_41 : Nat.Prime 41 := pl 41 6 [(2, 3), (5, 1)] (by decide) (by simp [p2, p5])
/-- Primality of `43`. -/
theorem prime_43 : Nat.Prime 43 :=
  pl 43 3 [(2, 1), (3, 1), (7, 1)] (by decide) (by simp [p2, p3, prime_7])
/-- Primality of `53`. -/
theorem prime_53 : Nat.Prime 53 :=
  pl 53 2 [(2, 2), (13, 1)] (by decide) (by simp [p2, prime_13])
/-- Primality of `59`. -/
theorem prime_59 : Nat.Prime 59 := pl 59 2 [(2, 1), (29, 1)] (by decide) (by simp [p2, prime_29])
/-- Primality of `61`. -/
theorem prime_61 : Nat.Prime 61 :=
  pl 61 2 [(2, 2), (3, 1), (5, 1)] (by decide) (by simp [p2, p3, p5])
/-- Primality of `67`. -/
theorem prime_67 : Nat.Prime 67 :=
  pl 67 2 [(2, 1), (3, 1), (11, 1)] (by decide) (by simp [p2, p3, prime_11])
/-- Primality of `71`. -/
theorem prime_71 : Nat.Prime 71 :=
  pl 71 7 [(2, 1), (5, 1), (7, 1)] (by decide) (by simp [p2, p5, prime_7])
/-- Primality of `79`. -/
theorem prime_79 : Nat.Prime 79 :=
  pl 79 3 [(2, 1), (3, 1), (13, 1)] (by decide) (by simp [p2, p3, prime_13])
/-- Primality of `83`. -/
theorem prime_83 : Nat.Prime 83 := pl 83 2 [(2, 1), (41, 1)] (by decide) (by simp [p2, prime_41])
private lemma p89 : Nat.Prime 89 :=
  pl 89 3 [(2, 3), (11, 1)] (by decide) (by simp [p2, prime_11])
/-- Primality of `101`. -/
theorem prime_101 : Nat.Prime 101 := pl 101 2 [(2, 2), (5, 2)] (by decide) (by simp [p2, p5])
private lemma p103 : Nat.Prime 103 :=
  pl 103 5 [(2, 1), (3, 1), (17, 1)] (by decide) (by simp [p2, p3, prime_17])
private lemma p107 : Nat.Prime 107 :=
  pl 107 2 [(2, 1), (53, 1)] (by decide) (by simp [p2, prime_53])
private lemma p113 : Nat.Prime 113 :=
  pl 113 3 [(2, 4), (7, 1)] (by decide) (by simp [p2, prime_7])
/-- Primality of `127`. -/
theorem prime_127 : Nat.Prime 127 :=
  pl 127 3 [(2, 1), (3, 2), (7, 1)] (by decide) (by simp [p2, p3, prime_7])
/-- Primality of `131`. -/
theorem prime_131 : Nat.Prime 131 :=
  pl 131 2 [(2, 1), (5, 1), (13, 1)] (by decide) (by simp [p2, p5, prime_13])
/-- Primality of `137`. -/
theorem prime_137 : Nat.Prime 137 := pl 137 3 [(2, 3), (17, 1)] (by decide) (by simp [p2, prime_17])
/-- Primality of `167`. -/
theorem prime_167 : Nat.Prime 167 :=
  pl 167 5 [(2, 1), (83, 1)] (by decide) (by simp [p2, prime_83])
/-- Primality of `191`. -/
theorem prime_191 : Nat.Prime 191 :=
  pl 191 19 [(2, 1), (5, 1), (19, 1)] (by decide) (by simp [p2, p5, prime_19])
/-- Primality of `211`. -/
theorem prime_211 : Nat.Prime 211 :=
  pl 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide) (by simp [p2, p3, p5, prime_7])
/-- Primality of `223`. -/
theorem prime_223 : Nat.Prime 223 :=
  pl 223 3 [(2, 1), (3, 1), (37, 1)] (by decide) (by simp [p2, p3, prime_37])
private lemma p227 : Nat.Prime 227 :=
  pl 227 2 [(2, 1), (113, 1)] (by decide) (by simp [p2, p113])
/-- Primality of `229`. -/
theorem prime_229 : Nat.Prime 229 :=
  pl 229 6 [(2, 2), (3, 1), (19, 1)] (by decide) (by simp [p2, p3, prime_19])
private lemma p239 : Nat.Prime 239 :=
  pl 239 7 [(2, 1), (7, 1), (17, 1)] (by decide) (by simp [p2, prime_7, prime_17])
/-- Primality of `263`. -/
theorem prime_263 : Nat.Prime 263 :=
  pl 263 5 [(2, 1), (131, 1)] (by decide) (by simp [p2, prime_131])
/-- Primality of `337`. -/
theorem prime_337 : Nat.Prime 337 :=
  pl 337 10 [(2, 4), (3, 1), (7, 1)] (by decide) (by simp [p2, p3, prime_7])
/-- Primality of `349`. -/
theorem prime_349 : Nat.Prime 349 :=
  pl 349 2 [(2, 2), (3, 1), (29, 1)] (by decide) (by simp [p2, p3, prime_29])
/-- Primality of `367`. -/
theorem prime_367 : Nat.Prime 367 :=
  pl 367 6 [(2, 1), (3, 1), (61, 1)] (by decide) (by simp [p2, p3, prime_61])
/-- Primality of `379`. -/
theorem prime_379 : Nat.Prime 379 :=
  pl 379 2 [(2, 1), (3, 3), (7, 1)] (by decide) (by simp [p2, p3, prime_7])
/-- Primality of `397`. -/
theorem prime_397 : Nat.Prime 397 :=
  pl 397 5 [(2, 2), (3, 2), (11, 1)] (by decide) (by simp [p2, p3, prime_11])
private lemma p491 : Nat.Prime 491 :=
  pl 491 2 [(2, 1), (5, 1), (7, 2)] (by decide) (by simp [p2, p5, prime_7])
/-- Primality of `509`. -/
theorem prime_509 : Nat.Prime 509 :=
  pl 509 2 [(2, 2), (127, 1)] (by decide) (by simp [p2, prime_127])
private lemma p683 : Nat.Prime 683 :=
  pl 683 5 [(2, 1), (11, 1), (31, 1)] (by decide) (by simp [p2, prime_11, prime_31])
/-- Primality of `709`. -/
theorem prime_709 : Nat.Prime 709 :=
  pl 709 2 [(2, 2), (3, 1), (59, 1)] (by decide) (by simp [p2, p3, prime_59])
/-- Primality of `829`. -/
theorem prime_829 : Nat.Prime 829 :=
  pl 829 2 [(2, 2), (3, 2), (23, 1)] (by decide) (by simp [p2, p3, prime_23])
private lemma p983 : Nat.Prime 983 :=
  pl 983 5 [(2, 1), (491, 1)] (by decide) (by simp [p2, p491])
private lemma p1013 : Nat.Prime 1013 :=
  pl 1013 3 [(2, 2), (11, 1), (23, 1)] (by decide) (by simp [p2, prime_11, prime_23])
private lemma p1031 : Nat.Prime 1031 :=
  pl 1031 14 [(2, 1), (5, 1), (103, 1)] (by decide) (by simp [p2, p5, p103])
/-- Primality of `1049`. -/
theorem prime_1049 : Nat.Prime 1049 :=
  pl 1049 3 [(2, 3), (131, 1)] (by decide) (by simp [p2, prime_131])
/-- Primality of `1231`. -/
theorem prime_1231 : Nat.Prime 1231 :=
  pl 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)] (by decide) (by simp [p2, p3, p5, prime_41])
private lemma p1367 : Nat.Prime 1367 :=
  pl 1367 5 [(2, 1), (683, 1)] (by decide) (by simp [p2, p683])
private lemma p1499 : Nat.Prime 1499 :=
  pl 1499 2 [(2, 1), (7, 1), (107, 1)] (by decide) (by simp [p2, prime_7, p107])
/-- Primality of `1531`. -/
theorem prime_1531 : Nat.Prime 1531 :=
  pl 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)] (by decide) (by simp [p2, p3, p5, prime_17])
/-- Primality of `1877`. -/
theorem prime_1877 : Nat.Prime 1877 :=
  pl 1877 2 [(2, 2), (7, 1), (67, 1)] (by decide) (by simp [p2, prime_7, prime_67])
private lemma p2063 : Nat.Prime 2063 :=
  pl 2063 5 [(2, 1), (1031, 1)] (by decide) (by simp [p2, p1031])
/-- Primality of `2383`. -/
theorem prime_2383 : Nat.Prime 2383 :=
  pl 2383 5 [(2, 1), (3, 1), (397, 1)] (by decide) (by simp [p2, p3, prime_397])
private lemma p2543 : Nat.Prime 2543 :=
  pl 2543 5 [(2, 1), (31, 1), (41, 1)] (by decide) (by simp [p2, prime_31, prime_41])
/-- Primality of `3001`. -/
theorem prime_3001 : Nat.Prime 3001 :=
  pl 3001 14 [(2, 3), (3, 1), (5, 3)] (by decide) (by simp [p2, p3, p5])
/-- Primality of `3169`. -/
theorem prime_3169 : Nat.Prime 3169 :=
  pl 3169 7 [(2, 5), (3, 2), (11, 1)] (by decide) (by simp [p2, p3, prime_11])
/-- Primality of `4019`. -/
theorem prime_4019 : Nat.Prime 4019 :=
  pl 4019 2 [(2, 1), (7, 2), (41, 1)] (by decide) (by simp [p2, prime_7, prime_41])
private lemma p4969 : Nat.Prime 4969 :=
  pl 4969 11 [(2, 3), (3, 3), (23, 1)] (by decide) (by simp [p2, p3, prime_23])
/-- Primality of `4999`. -/
theorem prime_4999 : Nat.Prime 4999 :=
  pl 4999 3 [(2, 1), (3, 1), (7, 2), (17, 1)] (by decide) (by simp [p2, p3, prime_7, prime_17])
private lemma p5087 : Nat.Prime 5087 :=
  pl 5087 5 [(2, 1), (2543, 1)] (by decide) (by simp [p2, p2543])
/-- Primality of `5503`. -/
theorem prime_5503 : Nat.Prime 5503 :=
  pl 5503 3 [(2, 1), (3, 1), (7, 1), (131, 1)] (by decide) (by simp [p2, p3, prime_7, prime_131])
/-- Primality of `7129`. -/
theorem prime_7129 : Nat.Prime 7129 :=
  pl 7129 7 [(2, 3), (3, 4), (11, 1)] (by decide) (by simp [p2, p3, prime_11])
/-- Primality of `9533`. -/
theorem prime_9533 : Nat.Prime 9533 :=
  pl 9533 2 [(2, 2), (2383, 1)] (by decide) (by simp [p2, prime_2383])
private lemma p10613 : Nat.Prime 10613 :=
  pl 10613 2 [(2, 2), (7, 1), (379, 1)] (by decide) (by simp [p2, prime_7, prime_379])
private lemma p12157 : Nat.Prime 12157 :=
  pl 12157 2 [(2, 2), (3, 1), (1013, 1)] (by decide) (by simp [p2, p3, p1013])
/-- Primality of `15017`. -/
theorem prime_15017 : Nat.Prime 15017 :=
  pl 15017 3 [(2, 3), (1877, 1)] (by decide) (by simp [p2, prime_1877])
private lemma p18787 : Nat.Prime 18787 :=
  pl 18787 2 [(2, 1), (3, 1), (31, 1), (101, 1)] (by decide) (by simp [p2, p3, prime_31, prime_101])
/-- Primality of `22013`. -/
theorem prime_22013 : Nat.Prime 22013 :=
  pl 22013 2 [(2, 2), (5503, 1)] (by decide) (by simp [p2, prime_5503])
/-- Primality of `51241`. -/
theorem prime_51241 : Nat.Prime 51241 := pl 51241 17 [(2, 3), (3, 1), (5, 1), (7, 1), (61, 1)]
  (by decide) (by simp [p2, p3, p5, prime_7, prime_61])
private lemma p53639 : Nat.Prime 53639 :=
  pl 53639 11 [(2, 1), (13, 1), (2063, 1)] (by decide) (by simp [p2, prime_13, p2063])
private lemma p107279 : Nat.Prime 107279 :=
  pl 107279 7 [(2, 1), (53639, 1)] (by decide) (by simp [p2, p53639])
private lemma p214559 : Nat.Prime 214559 :=
  pl 214559 7 [(2, 1), (107279, 1)] (by decide) (by simp [p2, p107279])
/-- Primality of `345601`. -/
theorem prime_345601 : Nat.Prime 345601 :=
  pl 345601 29 [(2, 9), (3, 3), (5, 2)] (by decide) (by simp [p2, p3, p5])
private lemma p445747 : Nat.Prime 445747 :=
  pl 445747 2 [(2, 1), (3, 1), (7, 1), (10613, 1)] (by decide) (by simp [p2, p3, prime_7, p10613])
/-- Primality of `3137311`. -/
theorem prime_3137311 : Nat.Prime 3137311 :=
  pl 3137311 6 [(2, 1), (3, 2), (5, 1), (11, 1), (3169, 1)] (by decide)
    (by simp [p2, p3, p5, prime_11, prime_3169])
private lemma p14428417 : Nat.Prime 14428417 :=
  pl 14428417 5 [(2, 8), (3, 1), (18787, 1)] (by decide) (by simp [p2, p3, p18787])
/-- Primality of `14515243`. -/
theorem prime_14515243 : Nat.Prime 14515243 :=
  pl 14515243 13 [(2, 1), (3, 1), (7, 1), (345601, 1)] (by decide)
    (by simp [p2, p3, prime_7, prime_345601])
private lemma p44484683 : Nat.Prime 44484683 :=
  pl 44484683 2 [(2, 1), (11, 3), (17, 1), (983, 1)] (by decide)
    (by simp [p2, prime_11, prime_17, p983])
/-- Primality of `335642497`. -/
theorem prime_335642497 : Nat.Prime 335642497 :=
  pl 335642497 5 [(2, 7), (3, 1), (7, 1), (23, 1), (61, 1), (89, 1)] (by decide)
    (by simp [p2, p3, prime_7, prime_23, prime_61, p89])
private lemma p802423381 : Nat.Prime 802423381 :=
  pl 802423381 10 [(2, 2), (3, 1), (5, 1), (11, 1), (239, 1), (5087, 1)] (by decide)
    (by simp [p2, p3, p5, prime_11, p239, p5087])
/-- Primality of `1236257387`. -/
theorem prime_1236257387 : Nat.Prime 1236257387 :=
  pl 1236257387 2 [(2, 1), (7, 1), (13, 1), (1367, 1), (4969, 1)] (by decide)
    (by simp [p2, prime_7, prime_13, p1367, p4969])
private lemma p1868356687 : Nat.Prime 1868356687 :=
  pl 1868356687 5 [(2, 1), (3, 1), (7, 1), (44484683, 1)] (by decide)
    (by simp [p2, p3, prime_7, p44484683])
/-- Primality of `4094440949`. -/
theorem prime_4094440949 : Nat.Prime 4094440949 :=
  pl 4094440949 2 [(2, 2), (13, 1), (19, 1), (829, 1), (4999, 1)] (by decide)
    (by simp [p2, prime_13, prime_19, prime_829, prime_4999])
/-- Primality of `11513876767`. -/
theorem prime_11513876767 : Nat.Prime 11513876767 :=
  pl 11513876767 7 [(2, 1), (3, 1), (7, 1), (19, 1), (14428417, 1)] (by decide)
    (by simp [p2, p3, prime_7, prime_19, p14428417])
/-- Primality of `57322173287`. -/
theorem prime_57322173287 : Nat.Prime 57322173287 :=
  pl 57322173287 5 [(2, 1), (7, 1), (4094440949, 1)] (by decide)
    (by simp [p2, prime_7, prime_4094440949])
/-- Primality of `214419169597`. -/
theorem prime_214419169597 : Nat.Prime 214419169597 :=
  pl 214419169597 2 [(2, 2), (3, 1), (1231, 1), (14515243, 1)] (by decide)
    (by simp [p2, p3, prime_1231, prime_14515243])
/-- Primality of `1381773062083`. -/
theorem prime_1381773062083 : Nat.Prime 1381773062083 :=
  pl 1381773062083 5 [(2, 1), (3, 1), (7, 1), (41, 1), (802423381, 1)] (by decide)
    (by simp [p2, p3, prime_7, prime_41, p802423381])
/-- Primality of `3484835094151`. -/
theorem prime_3484835094151 : Nat.Prime 3484835094151 :=
  pl 3484835094151 3 [(2, 1), (3, 3), (5, 2), (53, 1), (227, 1), (214559, 1)] (by decide)
    (by simp [p2, p3, p5, prime_53, p227, p214559])
/-- Primality of `4139383358723`. -/
theorem prime_4139383358723 : Nat.Prime 4139383358723 :=
  pl 4139383358723 2 [(2, 1), (19, 1), (223, 1), (9533, 1), (51241, 1)] (by decide)
    (by simp [p2, prime_19, prime_223, prime_9533, prime_51241])
/-- Primality of `8278766717447`. -/
theorem prime_8278766717447 : Nat.Prime 8278766717447 :=
  pl 8278766717447 5 [(2, 1), (4139383358723, 1)] (by decide) (by simp [p2, prime_4139383358723])
/-- Primality of `1170728665999621`. -/
theorem prime_1170728665999621 : Nat.Prime 1170728665999621 :=
  pl 1170728665999621 10 [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (214419169597, 1)] (by decide)
    (by simp [p2, p3, p5, prime_7, prime_13, prime_214419169597])
/-- Primality of `113564970051005791`. -/
theorem prime_113564970051005791 : Nat.Prime 113564970051005791 :=
  pl 113564970051005791 6 [(2, 1), (3, 2), (5, 1), (22013, 1), (57322173287, 1)] (by decide)
    (by simp [p2, p3, p5, prime_22013, prime_57322173287])
/-- Primality of `98481394090065580021`. -/
theorem prime_98481394090065580021 : Nat.Prime 98481394090065580021 :=
  pl 98481394090065580021 6 [(2, 2), (3, 4), (5, 1), (7, 1), (1049, 1), (8278766717447, 1)]
    (by decide) (by simp [p2, p3, p5, prime_7, prime_1049, prime_8278766717447])
private lemma p5527990386207426049459 : Nat.Prime 5527990386207426049459 :=
  pl 5527990386207426049459 10
    [(2, 1), (3, 1), (7, 1), (13, 1), (12157, 1), (445747, 1), (1868356687, 1)] (by decide)
    (by simp [p2, p3, prime_7, prime_13, p12157, p445747, p1868356687])
/-- Primality of `2204197718654031818404984907`. -/
theorem prime_2204197718654031818404984907 : Nat.Prime 2204197718654031818404984907 :=
  pl 2204197718654031818404984907 2
    [(2, 1), (7, 1), (19, 1), (1499, 1), (5527990386207426049459, 1)] (by decide)
    (by simp [p2, prime_7, prime_19, p1499, p5527990386207426049459])

private def mulPow16Mod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, r, m => (0 ^ 16 * a ^ r) % m | x + 1, a, r, m => ((x + 1) ^ 16 * a ^ r) % m
private def modPow16Fast : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m | _ + 1, _, 0, m => 1 % m
  | k + 1, a, e, m => mulPow16Mod (modPow16Fast k a (e / 16) m) a (e % 16) m
private theorem modPow16Fast_eq (a m : ℕ) :
    ∀ k e : ℕ, e < 16 ^ k → modPow16Fast k a e m = a ^ e % m
  | 0, e, he => by obtain rfl : e = 0 := Nat.lt_one_iff.mp (by simpa using he); rfl
  | _ + 1, 0, _ => rfl
  | k + 1, e + 1, he => by
    have hdiv : (e + 1) / 16 < 16 ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he)
    have hm : ∀ x, mulPow16Mod x a ((e + 1) % 16) m = (x ^ 16 * a ^ ((e + 1) % 16)) % m := by
      intro x; cases x <;> rfl
    simp only [modPow16Fast, hm]
    rw [modPow16Fast_eq a m k ((e + 1) / 16) hdiv, Nat.mul_mod, ← Nat.pow_mod,
      ← Nat.mul_mod, ← pow_mul, ← pow_add]; congr 2; omega
private def checkLucas70 (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (factorProd factors = p - 1) &&
  decide (modPow16Fast 70 a (p - 1) p = 1) &&
  factors.all fun qk ↦ decide (modPow16Fast 70 a ((p - 1) / qk.1) p ≠ 1)
private lemma pl70 (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : p < 16 ^ 70)
    (h1 : checkLucas70 p a fs = true) (h2 : ∀ qk ∈ fs, qk.1.Prime) : p.Prime := by
  simp only [checkLucas70, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  rcases h1 with ⟨⟨⟨hp1, hfac⟩, ha⟩, hd⟩
  have h1' : modPow a (p - 1) p = 1 := by
    rwa [modPow_eq_pow_mod, ← modPow16Fast_eq a p 70 (p - 1) (by omega)]
  refine prime_of_modPow p a fs hp1 hfac h2 h1' fun qk hqk ↦ ?_
  have hd' := hd qk hqk
  rwa [modPow_eq_pow_mod, ← modPow16Fast_eq a p 70 _
    (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
private def knownPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 59, 79, 83, 89,
  101, 239]
private theorem knownPrimes_prime : ∀ q ∈ knownPrimes, q.Prime := by
  simp [knownPrimes, p2, p3, p5, prime_7, prime_11, prime_13, prime_17, prime_19, prime_23,
    prime_29, prime_43, prime_59, prime_79, prime_83, p89, prime_101, p239]
private def prattHelpers : List (ℕ × ℕ × List (ℕ × ℕ)) := [(47, 5, [(2, 1), (23, 1)]),
  (179, 2, [(2, 1), (89, 1)]), (401, 3, [(2, 4), (5, 2)]), (449, 3, [(2, 6), (7, 1)]),
  (479, 13, [(2, 1), (239, 1)]), (499, 7, [(2, 1), (3, 1), (83, 1)]),
  (577, 5, [(2, 6), (3, 2)]), (659, 2, [(2, 1), (7, 1), (47, 1)]),
  (809, 3, [(2, 3), (101, 1)]), (827, 2, [(2, 1), (7, 1), (59, 1)]),
  (1277, 2, [(2, 2), (11, 1), (29, 1)]), (1597, 11, [(2, 2), (3, 1), (7, 1), (19, 1)]),
  (1619, 2, [(2, 1), (809, 1)]), (1997, 2, [(2, 2), (499, 1)]),
  (2003, 5, [(2, 1), (7, 1), (11, 1), (13, 1)]), (4007, 5, [(2, 1), (2003, 1)]),
  (5657, 3, [(2, 3), (7, 1), (101, 1)]), (8623, 3, [(2, 1), (3, 2), (479, 1)]),
  (261451, 7, [(2, 1), (3, 2), (5, 2), (7, 1), (83, 1)]),
  (1086611, 6, [(2, 1), (5, 1), (7, 1), (19, 2), (43, 1)]),
  (27783307, 2, [(2, 1), (3, 2), (179, 1), (8623, 1)]),
  (57028267, 2, [(2, 1), (3, 3), (827, 1), (1277, 1)]),
  (435577367, 5, [(2, 1), (7, 2), (17, 1), (261451, 1)]),
  (3991978691, 2, [(2, 1), (5, 1), (7, 1), (57028267, 1)]),
  (8592919789, 2, [(2, 2), (3, 1), (659, 1), (1086611, 1)]),
  (18140220793, 5, [(2, 3), (3, 2), (79, 1), (1597, 1), (1997, 1)]),
  (108841324759, 3, [(2, 1), (3, 1), (18140220793, 1)]),
  (24687690934061, 3, [(2, 2), (5, 1), (7, 1), (11, 1), (577, 1), (27783307, 1)]),
  (170939942045768033857, 5, [(2, 6), (3, 3), (4007, 1), (24687690934061, 1)]),
  (168259261874606299550054527, 3,
    [(2, 1), (3, 1), (29, 1), (5657, 1), (170939942045768033857, 1)]),
  (424703643566601063787519153, 5,
    [(2, 4), (3, 1), (7, 1), (449, 1), (1619, 1), (435577367, 1), (3991978691, 1)]),
  (629467841706699921422164888939922613900345149909, 2,
    [(2, 2), (8592919789, 1), (108841324759, 1), (168259261874606299550054527, 1)])]
private def checkPrattHelpers : Bool :=
  prattHelpers.all fun e ↦
    decide (e.1 < 16 ^ 70) && checkLucas70 e.1 e.2.1 e.2.2 &&
    e.2.2.all fun qk ↦ decide (qk.1 ∈ knownPrimes) ||
      prattHelpers.any fun e' ↦ decide (e'.1 = qk.1 ∧ e'.1 < e.1)
private theorem checkPrattHelpers_ok : checkPrattHelpers = true := by decide
private theorem prattHelpers_prime : ∀ e ∈ prattHelpers, e.1.Prime := by
  intro e he
  induction h : e.1 using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    have hall := List.all_eq_true.mp checkPrattHelpers_ok e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true,
      List.any_eq_true] at hall
    rcases hall with ⟨⟨hlt, hchk⟩, hfacs⟩
    rw [← h]
    refine pl70 e.1 e.2.1 e.2.2 hlt hchk fun qk hqk ↦ ?_
    rcases hfacs qk hqk with hmem | ⟨e', he', heq, hlt'⟩
    · exact knownPrimes_prime qk.1 hmem
    · rw [← heq]; exact ih e'.1 (h ▸ hlt') e' he' rfl
/-- Primality of
`90049891376102126355272132265856263101732032218747905873236753813403920291816681`. -/
theorem
    prime_90049891376102126355272132265856263101732032218747905873236753813403920291816681 :
    Nat.Prime
      90049891376102126355272132265856263101732032218747905873236753813403920291816681 :=
  pl70 90049891376102126355272132265856263101732032218747905873236753813403920291816681 33
    [(2, 3), (3, 1), (5, 1), (7, 1), (401, 1), (424703643566601063787519153, 1),
      (629467841706699921422164888939922613900345149909, 1)] (by decide) (by decide)
    fun qk hqk ↦ by
      have hmem : qk.1 ∈ knownPrimes ∨ ∃ e ∈ prattHelpers, e.1 = qk.1 := by
        revert qk hqk; decide
      rcases hmem with hk | ⟨e, he, heq⟩
      · exact knownPrimes_prime qk.1 hk
      · exact heq ▸ prattHelpers_prime e he

end Papers.arxiv_2401_14138
