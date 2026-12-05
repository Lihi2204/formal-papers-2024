module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma, Dhiren Kumar Basnet,
   "Construction of Permutation Polynomials over Finite Fields with the help of SCR
   polynomials", arXiv:2404.00927, https://arxiv.org/abs/2404.00927. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00927.SimpleForms

/-!
# Concrete Finite-Field Counterexamples to Unrepaired Statements

This module provides compiling Lean 4 counterexamples on genuine finite fields
(`F = ZMod p` or `AdjoinRoot`, `E = AdjoinRoot f` with `Module.finrank F E = 2`) for each
compiled-source discrepancy documented in `README.md#formalization-notes`:

1. `counterexample_lemma_3_8_and_thm_3_9`: over `F = ZMod 11`, `E = AdjoinRoot (X ^ 2 - 4 * X + 7)`,
   `a = AdjoinRoot.root _`, and `b = 1`, `b ^ 2 - 4 * Algebra.norm F a = 6` is a nonzero
   non-square in `ZMod 11`, yet `a * x ^ 2 + b * x + a ^ q` has the root `2 * a - 4 ∈ mu F E` and
   `a * x ^ 5 + b * x ^ 4 + a ^ q * x ^ 3` does not permute `E`.
2. `counterexample_thm_3_10_and_cor_4_1_4`: over `F = ZMod 5`, `E = AdjoinRoot (X ^ 2 + 2)`,
   `b ^ 2 - 4 * Algebra.norm F a` (resp. `a ^ 2 - b ^ 2`) is a nonzero non-square in `ZMod 5`, yet
   the corresponding trinomials do not permute `E`.
3. `counterexample_omitted_coprime_odd` and `counterexample_omitted_odd_finrank_even`: over
   `F = ZMod 7` (`Nat.gcd 3 (7 - 1) = 3 ≠ 1`) and `F = AdjoinRoot (X ^ 2 + X + 1)` over `ZMod 2`
   (`Module.finrank (ZMod 2) F = 2` even), the polynomials of Corollaries 4.1(2), 4.1(4), 4.1(5),
   4.1(6), 4.3(2), and 4.3(3) fail to permute `E` even when the discriminant or trace condition
   holds.
4. `counterexample_thm_3_17_deg_one` and `counterexample_thm_3_17_root_delta`: for `deg f = 1`
   (`f(X) = X - 1`) or `f(δ) = 0` (`f(X) = X ^ 2 + 2`, `δ = root`),
   `(x - δ) ^ m * f((x - δ^q)/(x - δ))` collapses in degree and is not a degree-`m` SCR
   polynomial.
5. `counterexample_cor_4_2`: over `F = ZMod 2`, `E = AdjoinRoot (X ^ 2 + X + 1)`, `-1 = 1 = 1 ^ 2`
   is a square in `mu F E` and the pentanomial vanishes at `0` and `1`.
6. `counterexample_cor_4_4`: over `F = ZMod 7`, `E = AdjoinRoot (X ^ 2 + 1)`, `-1` is a non-square
   in `mu F E` and `Nat.Coprime 5 (7 + 1)`, yet for `b = root ∈ mu F E \ F*` with
   `b ^ 2 - 4 * a ^ 8 = 5` (non-square in `ZMod 7`) or `b = 1 ∈ F*` with
   `b ^ 2 - 4 * Algebra.norm F a = 2` (square), the pentanomial does not permute `E`.
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial

local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

section QuadraticExtensionInfra

/-- Helper: a degree-`2` polynomial over a field with no roots in the base field is irreducible. -/
private theorem irreducible_of_natDegree_eq_two_of_no_root {K : Type*} [Field K] {f : K[X]}
    (hdeg : f.natDegree = 2) (hnoroot : ∀ x : K, f.eval x ≠ 0) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hp0 : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hf0)
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hf0)
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp1 : p.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff]
      refine ⟨p.coeff 0, isUnit_iff_ne_zero.mpr ?_, (eq_C_of_natDegree_eq_zero hp1).symm⟩
      rw [ne_eq, ← C_eq_zero, ← eq_C_of_natDegree_eq_zero hp1]
      exact hp0
    · by_cases hq1 : q.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff]
        refine ⟨q.coeff 0, isUnit_iff_ne_zero.mpr ?_, (eq_C_of_natDegree_eq_zero hq1).symm⟩
        rw [ne_eq, ← C_eq_zero, ← eq_C_of_natDegree_eq_zero hq1]
        exact hq0
      · exfalso
        have hp_deg : p.natDegree = 1 := by omega
        have hp_eq : p = C (p.coeff 1) * X + C (p.coeff 0) :=
          eq_X_add_C_of_natDegree_le_one (by omega)
        have hp1_ne : p.coeff 1 ≠ 0 := by
          have hlc : p.leadingCoeff = p.coeff 1 := by rw [leadingCoeff, hp_deg]
          intro h0
          rw [h0] at hlc
          exact hp0 (leadingCoeff_eq_zero.mp hlc)
        let r : K := -p.coeff 0 / p.coeff 1
        have hpr : p.eval r = 0 := by
          rw [hp_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hp1_ne]
          ring
        apply hnoroot r
        rw [hpq, eval_mul, hpr, zero_mul]

/-- Helper: `Module.finrank K (AdjoinRoot f) = 2` when `f.natDegree = 2`. -/
private theorem finrank_adjoinRoot_two {K : Type*} [Field K] {f : K[X]} (hdeg : f.natDegree = 2) :
    Module.finrank K (AdjoinRoot f) = 2 := by
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hdeg]

/-- Helper: `Finite (AdjoinRoot f)` when `Finite K` and `f.natDegree = 2`. -/
private theorem finite_adjoinRoot_two {K : Type*} [Field K] [Finite K] {f : K[X]}
    (hdeg : f.natDegree = 2) : Finite (AdjoinRoot f) := by
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  exact Finite.of_equiv _ (AdjoinRoot.powerBasis hf0).basis.equivFun.symm.toEquiv

/-- Helper: `AdjoinRoot.root f ∉ Set.range (algebraMap K (AdjoinRoot f))` when `f.natDegree = 2`. -/
private theorem root_not_mem_range_of_natDegree_two {K : Type*} [Field K] {f : K[X]}
    (hdeg : f.natDegree = 2) :
    AdjoinRoot.root f ∉ Set.range (algebraMap K (AdjoinRoot f)) := by
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  let pb := AdjoinRoot.powerBasis hf0
  have hdim : pb.dim = 2 := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis_dim, hdeg]
  have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by
    rw [pb.basis_eq_pow]
    simp [pb]
  have hb1 : pb.basis ⟨1, by omega⟩ = AdjoinRoot.root f := by
    rw [pb.basis_eq_pow]
    simp [pb]
  rintro ⟨c, hc⟩
  have h1 := congr_arg (fun x ↦ pb.basis.repr x ⟨1, by omega⟩) hc
  have hne : (⟨1, by omega⟩ : Fin pb.dim) ≠ ⟨0, by omega⟩ := by
    intro h
    have := congr_arg Fin.val h
    simp at this
  have hlhs :
      pb.basis.repr (algebraMap K (AdjoinRoot f) c) ⟨1, by omega⟩ = 0 := by
    have halg : algebraMap K (AdjoinRoot f) c = c • (1 : AdjoinRoot f) := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [halg, ← hb0, map_smul, Finsupp.smul_apply, pb.basis.repr_self,
      Finsupp.single_eq_of_ne hne, smul_zero]
  have hrhs : pb.basis.repr (AdjoinRoot.root f) ⟨1, by omega⟩ = 1 := by
    rw [← hb1, pb.basis.repr_self, Finsupp.single_eq_same]
  rw [hlhs, hrhs] at h1
  exact zero_ne_one h1

/-- Helper: over `ZMod p` with `[E : ZMod p] = 2`, `Algebra.norm (ZMod p) x` maps to
`x * x ^ p`. -/
private theorem algebraMap_norm_zmod_two {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Finite E] [Algebra (ZMod p) E] (hdeg : Module.finrank (ZMod p) E = 2) (x : E) :
    algebraMap (ZMod p) E (Algebra.norm (ZMod p) x) = x * x ^ p := by
  have : Fintype E := Fintype.ofFinite E
  have hnorm := FiniteField.algebraMap_norm_eq_pow_sum (ZMod p) E x
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.card_zmod] at hnorm
  simpa [pow_zero, pow_one, pow_add] using hnorm

/-- Helper: `(p : E) = 0` for any nontrivial algebra `E` over `ZMod p`. -/
private theorem cast_prime_eq_zero_zmod {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Ring E]
    [Algebra (ZMod p) E] [Nontrivial E] : (p : E) = 0 := by
  have hchar : CharP E p := charP_of_injective_algebraMap' (ZMod p) p
  exact @CharP.cast_eq_zero E _ p hchar

/-- Helper: `ringChar E = p` for any nontrivial algebra `E` over `ZMod p`. -/
private theorem ringChar_zmod_ext {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Ring E]
    [Algebra (ZMod p) E] [Nontrivial E] : ringChar E = p := by
  have hchar : CharP E p := charP_of_injective_algebraMap' (ZMod p) p
  exact @ringChar.eq E _ p hchar

/-- Helper: `(x + y) ^ p = x ^ p + y ^ p` in any nontrivial commutative algebra over `ZMod p`. -/
private theorem add_pow_prime_zmod {p : ℕ} [hp : Fact (Nat.Prime p)] {E : Type*} [CommRing E]
    [Algebra (ZMod p) E] [Nontrivial E] (x y : E) : (x + y) ^ p = x ^ p + y ^ p :=
  @add_pow_char E _ x y p hp (charP_of_injective_algebraMap' (ZMod p) p)

end QuadraticExtensionInfra

section Erratum1_DiscriminantSignFlip_3_8_3_9_4_1_2

/-- Erratum 1 (`\label{3.8}`, `\label{3.9}`, `\label{4.1}(2)`): over `F = ZMod 11` (where
`Nat.Coprime 3 (11 - 1)` holds) and `E = AdjoinRoot (X ^ 2 - 4 * X + 7)`, taking `a = root` and
`b = 1` satisfies every standing and local hypothesis (`a ∉ F`, `b ∈ F*`,
`(a ^ 11 + b + a) * (a ^ 11 - b + a) ≠ 0`), and `b ^ 2 - 4 * Algebra.norm F a = 6` is a nonzero
non-square in `F`. Contrary to Lemma 3.8, Theorem 3.9, and Corollary 4.1(2) (which require
`b ^ 2 - 4 * a ^ (q + 1)` to be a nonzero square), `a * x ^ 2 + b * x + a ^ 11` has the root
`2 * a - 4 ∈ mu F E` and `a * x ^ 23 + b * x ^ 13 + a ^ 11 * x ^ 3` does not permute `E`. -/
theorem counterexample_lemma_3_8_and_thm_3_9 :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 11) E)
      (a : E) (b : ZMod 11) (ζ : E),
      Module.finrank (ZMod 11) E = 2 ∧
      a ∉ Set.range (algebraMap (ZMod 11) E) ∧
      b ≠ 0 ∧
      (a ^ 11 + algebraMap (ZMod 11) E b + a) *
        (a ^ 11 - algebraMap (ZMod 11) E b + a) ≠ 0 ∧
      (b ^ 2 - 4 * Algebra.norm (ZMod 11) a ≠ 0 ∧
        ¬ IsSquare (b ^ 2 - 4 * Algebra.norm (ZMod 11) a)) ∧
      ζ ∈ mu (ZMod 11) E ∧
      (a * ζ ^ 2 + algebraMap (ZMod 11) E b * ζ + a ^ 11 = 0) ∧
      ¬ Function.Bijective
        (fun x : E ↦ a * x ^ 23 + algebraMap (ZMod 11) E b * x ^ 13 + a ^ 11 * x ^ 3) := by
  let f : (ZMod 11)[X] := X ^ 2 - C 4 * X + C 7
  have hfdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hnoroot : ∀ x : ZMod 11, x ^ 2 - 4 * x + 7 ≠ 0 := by decide
  have hfirr : Irreducible f := irreducible_of_natDegree_eq_two_of_no_root hfdeg (by
    intro x
    dsimp only [f]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    exact hnoroot x)
  have hfact : Fact (Irreducible f) := ⟨hfirr⟩
  have hfin : Finite (AdjoinRoot f) := finite_adjoinRoot_two hfdeg
  have hdeg : Module.finrank (ZMod 11) (AdjoinRoot f) = 2 := finrank_adjoinRoot_two hfdeg
  let a : AdjoinRoot f := AdjoinRoot.root f
  have ha : a ∉ Set.range (algebraMap (ZMod 11) (AdjoinRoot f)) :=
    root_not_mem_range_of_natDegree_two hfdeg
  have ha_sq : a ^ 2 = 4 * a - 7 := by
    have h0 : aeval a f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [f] at h0
    simp only [map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C] at h0
    have h4 : (algebraMap (ZMod 11) (AdjoinRoot f)) 4 = 4 := map_natCast _ 4
    have h7 : (algebraMap (ZMod 11) (AdjoinRoot f)) 7 = 7 := map_natCast _ 7
    rw [h4, h7] at h0
    linear_combination h0
  have ha_pow11 : a ^ 11 = 4 - a := by
    have h11 : (11 : AdjoinRoot f) = 0 := cast_prime_eq_zero_zmod (p := 11)
    have h4 : a ^ 4 = 8 * a + 3 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = (4 * a - 7) ^ 2 := by rw [ha_sq]
        _ = 16 * a ^ 2 - 56 * a + 49 := by ring
        _ = 16 * (4 * a - 7) - 56 * a + 49 := by rw [ha_sq]
        _ = 8 * a - 63 := by ring
        _ = 8 * a + 3 := by linear_combination -6 * h11
    have h8 : a ^ 8 = 7 * a + 1 := by
      calc a ^ 8 = (a ^ 4) ^ 2 := by ring
        _ = (8 * a + 3) ^ 2 := by rw [h4]
        _ = 64 * a ^ 2 + 48 * a + 9 := by ring
        _ = 64 * (4 * a - 7) + 48 * a + 9 := by rw [ha_sq]
        _ = 304 * a - 439 := by ring
        _ = 7 * a + 1 := by linear_combination 27 * a * h11 - 40 * h11
    calc a ^ 11 = a ^ 8 * (a ^ 2 * a) := by ring
      _ = (7 * a + 1) * ((4 * a - 7) * a) := by rw [h8, ha_sq]
      _ = 28 * a ^ 2 * a - 45 * a ^ 2 - 7 * a := by ring
      _ = 28 * (4 * a - 7) * a - 45 * (4 * a - 7) - 7 * a := by rw [ha_sq]
      _ = 112 * a ^ 2 - 383 * a + 315 := by ring
      _ = 112 * (4 * a - 7) - 383 * a + 315 := by rw [ha_sq]
      _ = 65 * a - 469 := by ring
      _ = 4 - a := by linear_combination 6 * a * h11 - 43 * h11
  have hnorm_a : Algebra.norm (ZMod 11) a = 7 := by
    apply (algebraMap (ZMod 11) (AdjoinRoot f)).injective
    rw [algebraMap_norm_zmod_two hdeg a, ha_pow11]
    have h7 : (algebraMap (ZMod 11) (AdjoinRoot f)) 7 = 7 := map_natCast _ 7
    rw [h7]
    calc a * (4 - a) = 4 * a - a ^ 2 := by ring
      _ = 4 * a - (4 * a - 7) := by rw [ha_sq]
      _ = 7 := by ring
  let ζ : AdjoinRoot f := 2 * a - 4
  have hζ_sq : ζ ^ 2 = -1 := by
    have h11 : (11 : AdjoinRoot f) = 0 := cast_prime_eq_zero_zmod (p := 11)
    dsimp only [ζ]
    calc (2 * a - 4) ^ 2 = 4 * a ^ 2 - 16 * a + 16 := by ring
      _ = 4 * (4 * a - 7) - 16 * a + 16 := by rw [ha_sq]
      _ = -12 := by ring
      _ = -1 := by linear_combination -h11
  have hζ_mu : ζ ∈ mu (ZMod 11) (AdjoinRoot f) := by
    rw [mem_mu_iff, qCard_def, ZMod.card]
    calc ζ ^ 12 = (ζ ^ 2) ^ 6 := by ring
      _ = (-1) ^ 6 := by rw [hζ_sq]
      _ = 1 := by norm_num
  have hC_root : a * ζ ^ 2 + algebraMap (ZMod 11) (AdjoinRoot f) 1 * ζ + a ^ 11 = 0 := by
    rw [hζ_sq, ha_pow11, map_one, one_mul]
    dsimp only [ζ]
    ring
  have hne_cond : (a ^ 11 + algebraMap (ZMod 11) (AdjoinRoot f) 1 + a) *
      (a ^ 11 - algebraMap (ZMod 11) (AdjoinRoot f) 1 + a) ≠ 0 := by
    rw [ha_pow11, map_one]
    have h15 : (4 - a + 1 + a) * (4 - a - 1 + a) = (15 : AdjoinRoot f) := by ring
    rw [h15]
    have h15_eq : (15 : AdjoinRoot f) = algebraMap (ZMod 11) (AdjoinRoot f) 15 :=
      (map_natCast _ 15).symm
    rw [h15_eq]
    exact fun h0 ↦ (by decide : (15 : ZMod 11) ≠ 0)
      ((algebraMap (ZMod 11) (AdjoinRoot f)).injective (by simpa using h0))
  have hdisc : (1 : ZMod 11) ^ 2 - 4 * Algebra.norm (ZMod 11) a = 6 := by
    rw [hnorm_a]
    decide
  have hnot_bij : ¬ Function.Bijective
      (fun x : AdjoinRoot f ↦
        a * x ^ 23 + algebraMap (ZMod 11) (AdjoinRoot f) 1 * x ^ 13 + a ^ 11 * x ^ 3) := by
    have hq : qCard (ZMod 11) = 11 := ZMod.card 11
    have hcor := cor_4_1_2 (ZMod 11) (AdjoinRoot f) hdeg
      (by rw [ZMod.ringChar_zmod_n]; decide) (m := 0) (by simp [hq]) ha
      (by decide : (1 : ZMod 11) ≠ 0) (by simpa [hq] using hne_cond)
    simp only [zero_add, zero_mul, hq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] at hcor
    rw [hcor, hdisc]
    rintro ⟨_, _, hsq⟩
    revert hsq
    decide
  exact ⟨AdjoinRoot f, AdjoinRoot.instField, hfin, inferInstance, a, 1, ζ, hdeg, ha, by decide,
    hne_cond, ⟨by rw [hdisc]; decide, by rw [hdisc]; decide⟩, hζ_mu, hC_root, hnot_bij⟩

end Erratum1_DiscriminantSignFlip_3_8_3_9_4_1_2

section Erratum2_DiscriminantSignFlip_3_10_4_1_4

/-- Erratum 2 (`\label{3.10}`, `\label{4.1}(4)`): over `F = ZMod 5` (where `Nat.Coprime 11 (5 - 1)`
and `Nat.Coprime 7 (5 - 1)` hold) and `E = AdjoinRoot (X ^ 2 + 2)`:
- For Theorem 3.10 (`a = root`, `b = 1`), `b ^ 2 - 4 * Algebra.norm F a = 3` is a nonzero
  non-square in `ZMod 5`, yet `x ^ 11 * (a ^ 5 * (x ^ 4) ^ 10 + 1 * (x ^ 4) ^ 5 + a)` does not
  permute `E`.
- For Corollary 4.1(4) (`a = 2`, `b = 1` in `F*`), `a ^ 2 - b ^ 2 = 3` is a nonzero non-square in
  `ZMod 5`, yet `2 * a * x ^ 7 + b * x ^ 27 + b * x ^ 11` does not permute `E`. -/
theorem counterexample_thm_3_10_and_cor_4_1_4 :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 5) E) (a : E),
      Module.finrank (ZMod 5) E = 2 ∧
      a ∉ Set.range (algebraMap (ZMod 5) E) ∧
      ((1 : ZMod 5) ^ 2 - 4 * Algebra.norm (ZMod 5) a ≠ 0 ∧
        ¬ IsSquare ((1 : ZMod 5) ^ 2 - 4 * Algebra.norm (ZMod 5) a)) ∧
      ¬ Function.Bijective
        (fun x : E ↦
          x ^ 11 * (a ^ 5 * (x ^ 4) ^ 10 + algebraMap (ZMod 5) E 1 * (x ^ 4) ^ 5 + a)) ∧
      ((2 : ZMod 5) ^ 2 - (1 : ZMod 5) ^ 2 ≠ 0 ∧
        ¬ IsSquare ((2 : ZMod 5) ^ 2 - (1 : ZMod 5) ^ 2)) ∧
      ¬ Function.Bijective
        (fun x : E ↦ 2 * algebraMap (ZMod 5) E 2 * x ^ 7 +
          algebraMap (ZMod 5) E 1 * x ^ 27 + algebraMap (ZMod 5) E 1 * x ^ 11) := by
  let f : (ZMod 5)[X] := X ^ 2 + C 2
  have hfdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hnoroot : ∀ x : ZMod 5, x ^ 2 + 2 ≠ 0 := by decide
  have hfirr : Irreducible f := irreducible_of_natDegree_eq_two_of_no_root hfdeg (by
    intro x
    dsimp only [f]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    exact hnoroot x)
  have hfact : Fact (Irreducible f) := ⟨hfirr⟩
  have hfin : Finite (AdjoinRoot f) := finite_adjoinRoot_two hfdeg
  have hdeg : Module.finrank (ZMod 5) (AdjoinRoot f) = 2 := finrank_adjoinRoot_two hfdeg
  let a : AdjoinRoot f := AdjoinRoot.root f
  have ha : a ∉ Set.range (algebraMap (ZMod 5) (AdjoinRoot f)) :=
    root_not_mem_range_of_natDegree_two hfdeg
  have ha_sq : a ^ 2 = -2 := by
    have h0 : aeval a f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [f] at h0
    simp only [map_add, map_pow, aeval_X, aeval_C] at h0
    have h2 : (algebraMap (ZMod 5) (AdjoinRoot f)) 2 = 2 := map_natCast _ 2
    rw [h2] at h0
    linear_combination h0
  have ha_pow5 : a ^ 5 = -a := by
    have h5 : (5 : AdjoinRoot f) = 0 := cast_prime_eq_zero_zmod (p := 5)
    calc a ^ 5 = (a ^ 2) ^ 2 * a := by ring
      _ = (-2) ^ 2 * a := by rw [ha_sq]
      _ = 4 * a := by ring
      _ = -a := by linear_combination a * h5
  have hnorm_a : Algebra.norm (ZMod 5) a = 2 := by
    apply (algebraMap (ZMod 5) (AdjoinRoot f)).injective
    rw [algebraMap_norm_zmod_two hdeg a, ha_pow5]
    have h2 : (algebraMap (ZMod 5) (AdjoinRoot f)) 2 = 2 := map_natCast _ 2
    rw [h2]
    calc a * (-a) = -a ^ 2 := by ring
      _ = -(-2) := by rw [ha_sq]
      _ = 2 := by ring
  have hq : qCard (ZMod 5) = 5 := ZMod.card 5
  have hne1 : (a ^ qCard (ZMod 5) + algebraMap (ZMod 5) (AdjoinRoot f) 1 + a) *
      (a ^ qCard (ZMod 5) - algebraMap (ZMod 5) (AdjoinRoot f) 1 + a) ≠ 0 := by
    rw [hq, ha_pow5, map_one]
    intro h0
    have h10 : (1 : AdjoinRoot f) = 0 := by linear_combination -h0
    exact one_ne_zero h10
  have hnot_bij1 : ¬ Function.Bijective
      (fun x : AdjoinRoot f ↦
        x ^ 11 * (a ^ 5 * (x ^ 4) ^ 10 +
          algebraMap (ZMod 5) (AdjoinRoot f) 1 * (x ^ 4) ^ 5 + a)) := by
    have hthm :=
      permutes_mul_frob_quad_odd_iff (ZMod 5) (AdjoinRoot f) hdeg
        (by rw [ZMod.ringChar_zmod_n]; decide) (r := 1) (s := 11) (by omega) (B := 1)
        (by simpa [hq] using isAdmissibleB_monomial (ZMod 5) (AdjoinRoot f) (m := 0) (by simp))
        (by simp only [hq]; exact Nat.ModEq.refl 11) ha
        (by decide : (1 : ZMod 5) ≠ 0) hne1
    simp only [eval_one, mul_one, hq, Nat.reduceSub, Nat.reduceMul] at hthm
    rw [hthm, hnorm_a]
    rintro ⟨_, _, hsq⟩
    revert hsq
    decide
  have hnot_bij2 : ¬ Function.Bijective
      (fun x : AdjoinRoot f ↦ 2 * algebraMap (ZMod 5) (AdjoinRoot f) 2 * x ^ 7 +
        algebraMap (ZMod 5) (AdjoinRoot f) 1 * x ^ 27 +
        algebraMap (ZMod 5) (AdjoinRoot f) 1 * x ^ 11) := by
    have hcor := cor_4_1_4 (ZMod 5) (AdjoinRoot f) hdeg
      (by rw [ZMod.ringChar_zmod_n]; decide) (m := 0) (by simp [hq])
      (a := 2) (b := 1) (by decide) (by decide)
    simp only [zero_mul, zero_add, hq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] at hcor
    rw [hcor]
    rintro ⟨_, _, hsq⟩
    revert hsq
    decide
  have hdisc1 : (1 : ZMod 5) ^ 2 - 4 * Algebra.norm (ZMod 5) a = 3 := by
    rw [hnorm_a]
    decide
  exact ⟨AdjoinRoot f, AdjoinRoot.instField, hfin, inferInstance, a, hdeg, ha,
    ⟨by rw [hdisc1]; decide, by rw [hdisc1]; decide⟩, hnot_bij1,
    ⟨by decide, by decide⟩, hnot_bij2⟩

end Erratum2_DiscriminantSignFlip_3_10_4_1_4

section Erratum3_OmittedCoprimality_4_1_4_3

/-- Erratum 3a (`\label{4.1}(2),(4),(5)`, `\label{4.3}(3)`): over `F = ZMod 7`,
`Nat.gcd 3 (7 - 1) = 3 ≠ 1`, so even when the discriminant condition is satisfied (`a = 2 + root`,
`b = 1` gives `b ^ 2 - 4 * Algebra.norm F a = 2 = 3 ^ 2` for Corollary 4.1(2)), the trinomial
`a * x ^ 15 + x ^ 9 + a ^ 7 * x ^ 3` does not permute `E = AdjoinRoot (X ^ 2 + 1)`. -/
theorem counterexample_omitted_coprime_odd :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 7) E) (a : E),
      Module.finrank (ZMod 7) E = 2 ∧
      a ∉ Set.range (algebraMap (ZMod 7) E) ∧
      ((1 : ZMod 7) ^ 2 - 4 * Algebra.norm (ZMod 7) a ≠ 0 ∧
        IsSquare ((1 : ZMod 7) ^ 2 - 4 * Algebra.norm (ZMod 7) a)) ∧
      ¬ Function.Bijective
        (fun x : E ↦ a * x ^ 15 + algebraMap (ZMod 7) E 1 * x ^ 9 + a ^ 7 * x ^ 3) := by
  let f : (ZMod 7)[X] := X ^ 2 + 1
  have hfdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hnoroot : ∀ x : ZMod 7, x ^ 2 + 1 ≠ 0 := by decide
  have hfirr : Irreducible f := irreducible_of_natDegree_eq_two_of_no_root hfdeg (by
    intro x
    dsimp only [f]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    exact hnoroot x)
  have hfact : Fact (Irreducible f) := ⟨hfirr⟩
  have hfin : Finite (AdjoinRoot f) := finite_adjoinRoot_two hfdeg
  have hdeg : Module.finrank (ZMod 7) (AdjoinRoot f) = 2 := finrank_adjoinRoot_two hfdeg
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hα : α ∉ Set.range (algebraMap (ZMod 7) (AdjoinRoot f)) :=
    root_not_mem_range_of_natDegree_two hfdeg
  have hα_sq : α ^ 2 = -1 := by
    have h0 : aeval α f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [f] at h0
    simp only [map_add, map_pow, aeval_X, map_one] at h0
    linear_combination h0
  let a : AdjoinRoot f := 2 + α
  have ha : a ∉ Set.range (algebraMap (ZMod 7) (AdjoinRoot f)) := by
    rintro ⟨c, hc⟩
    apply hα
    refine ⟨c - 2, ?_⟩
    simp only [map_sub, map_ofNat, hc]
    dsimp only [a]
    ring
  have hα_pow7 : α ^ 7 = -α := by
    calc α ^ 7 = (α ^ 2) ^ 3 * α := by ring
      _ = (-1) ^ 3 * α := by rw [hα_sq]
      _ = -α := by ring
  have ha_pow7 : a ^ 7 = 2 - α := by
    have hfro := add_pow_prime_zmod (p := 7) (2 : AdjoinRoot f) α
    dsimp only [a]
    rw [hfro, hα_pow7]
    have h2_7 : (2 : AdjoinRoot f) ^ 7 = 2 := by
      have h7 : (7 : AdjoinRoot f) = 0 := cast_prime_eq_zero_zmod (p := 7)
      linear_combination 18 * h7
    rw [h2_7]
    ring
  have hnorm_a : Algebra.norm (ZMod 7) a = 5 := by
    apply (algebraMap (ZMod 7) (AdjoinRoot f)).injective
    rw [algebraMap_norm_zmod_two hdeg a, ha_pow7]
    have h5 : (algebraMap (ZMod 7) (AdjoinRoot f)) 5 = 5 := map_natCast _ 5
    rw [h5]
    dsimp only [a]
    calc (2 + α) * (2 - α) = 4 - α ^ 2 := by ring
      _ = 4 - (-1) := by rw [hα_sq]
      _ = 5 := by ring
  have hq : qCard (ZMod 7) = 7 := ZMod.card 7
  have hne1 : (a ^ qCard (ZMod 7) + algebraMap (ZMod 7) (AdjoinRoot f) 1 + a) *
      (a ^ qCard (ZMod 7) - algebraMap (ZMod 7) (AdjoinRoot f) 1 + a) ≠ 0 := by
    rw [hq, ha_pow7, map_one]
    dsimp only [a]
    have hid : (2 - α + 1 + (2 + α)) * (2 - α - 1 + (2 + α)) = (15 : AdjoinRoot f) := by ring
    rw [hid]
    have h15_eq : (15 : AdjoinRoot f) = algebraMap (ZMod 7) (AdjoinRoot f) 15 :=
      (map_natCast _ 15).symm
    rw [h15_eq]
    exact fun h0 ↦ (by decide : (15 : ZMod 7) ≠ 0)
      ((algebraMap (ZMod 7) (AdjoinRoot f)).injective (by simpa using h0))
  have hnot_bij : ¬ Function.Bijective
      (fun x : AdjoinRoot f ↦
        a * x ^ 15 + algebraMap (ZMod 7) (AdjoinRoot f) 1 * x ^ 9 + a ^ 7 * x ^ 3) := by
    have hcor := cor_4_1_2 (ZMod 7) (AdjoinRoot f) hdeg
      (by rw [ZMod.ringChar_zmod_n]; decide) (m := 0) (by simp [hq]) ha
      (by decide : (1 : ZMod 7) ≠ 0) hne1
    simp only [zero_add, zero_mul, hq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] at hcor
    rw [hcor]
    rintro ⟨hcop, _⟩
    revert hcop
    decide
  have hdisc : (1 : ZMod 7) ^ 2 - 4 * Algebra.norm (ZMod 7) a = 2 := by
    rw [hnorm_a]
    decide
  exact ⟨AdjoinRoot f, AdjoinRoot.instField, hfin, inferInstance, a, hdeg, ha,
    ⟨by rw [hdisc]; decide, by rw [hdisc]; exact ⟨3, by decide⟩⟩, hnot_bij⟩

/-- Erratum 3b (`\label{4.1}(6)`, `\label{4.3}(2)`): in even characteristic `q = 2 ^ k` with
even `k = 2` (`F = AdjoinRoot (X ^ 2 + X + 1)` over `ZMod 2`, `E = AdjoinRoot (Y ^ 2 + Y + ω)`),
`Nat.gcd (4 + 2) (4 - 1) = 3 ≠ 1`, so even when `Algebra.trace (ZMod 2) F (b ^ 2 / tr(a) ^ 2) ≠ 1`
holds (`b = 1`, `tr(a) = 1`), the trinomials of Corollary 4.1(6) and Corollary 4.3(2) do not
permute `E`. -/
theorem counterexample_omitted_odd_finrank_even :
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
      (_ : Field E) (_ : Finite E) (_ : Algebra F E) (a : E),
      ringChar F = 2 ∧
      Module.finrank (ZMod 2) F = 2 ∧
      Module.finrank F E = 2 ∧
      a ∉ Set.range (algebraMap F E) ∧
      Algebra.trace (ZMod 2) F ((1 : F) ^ 2 / (Algebra.trace F E a) ^ 2) ≠ 1 ∧
      ¬ Function.Bijective
        (fun x : E ↦ (a ^ 4 + a) * x ^ 6 + algebraMap F E 1 * x ^ 18 +
          algebraMap F E 1 * x ^ 9) := by
  let f₀ : (ZMod 2)[X] := X ^ 2 + X + 1
  have hf₀deg : f₀.natDegree = 2 := by
    dsimp only [f₀]
    compute_degree!
  have hnoroot₀ : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
  have hf₀irr : Irreducible f₀ := irreducible_of_natDegree_eq_two_of_no_root hf₀deg (by
    intro x
    dsimp only [f₀]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    exact hnoroot₀ x)
  have hfact₀ : Fact (Irreducible f₀) := ⟨hf₀irr⟩
  have hfinF : Finite (AdjoinRoot f₀) := finite_adjoinRoot_two hf₀deg
  have hfinF_inst : Fintype (AdjoinRoot f₀) := Fintype.ofFinite (AdjoinRoot f₀)
  have hdegF : Module.finrank (ZMod 2) (AdjoinRoot f₀) = 2 := finrank_adjoinRoot_two hf₀deg
  have hcharF : ringChar (AdjoinRoot f₀) = 2 := ringChar_zmod_ext (p := 2)
  have h2F : (2 : AdjoinRoot f₀) = 0 := cast_prime_eq_zero_zmod (p := 2)
  let ω : AdjoinRoot f₀ := AdjoinRoot.root f₀
  have hω_sq : ω ^ 2 = ω + 1 := by
    have h0 : aeval ω f₀ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [f₀] at h0
    simp only [map_add, map_pow, aeval_X, map_one] at h0
    linear_combination h0 - (ω + 1) * h2F
  let f₁ : (AdjoinRoot f₀)[X] := X ^ 2 + X + C ω
  have hf₁deg : f₁.natDegree = 2 := by
    dsimp only [f₁]
    compute_degree!
  have hf₁irr : Irreducible f₁ := irreducible_of_natDegree_eq_two_of_no_root hf₁deg (by
    intro y
    dsimp only [f₁]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    have hy4 : y ^ 4 = y := by
      have hcard : @Fintype.card (AdjoinRoot f₀) hfinF_inst = 4 := by
        rw [@Module.card_eq_pow_finrank (ZMod 2) (AdjoinRoot f₀) _ _ _ _ hfinF_inst,
          ZMod.card, hdegF]
        norm_num
      simpa [hcard] using @FiniteField.pow_card (AdjoinRoot f₀) _ hfinF_inst y
    intro h0
    have hsq : (y ^ 2 + y) ^ 2 = ω ^ 2 := by
      have : y ^ 2 + y = ω := by linear_combination h0 - ω * h2F
      rw [this]
    have hfro := add_pow_prime_zmod (p := 2) (y ^ 2) y
    have hlin : y ^ 4 + y ^ 2 = ω + 1 := by
      have hy4_sq : (y ^ 2) ^ 2 = y ^ 4 := by ring
      rw [← hy4_sq, ← hfro, hsq, hω_sq]
    rw [hy4] at hlin
    have h10 : (1 : AdjoinRoot f₀) = 0 := by
      linear_combination -hlin - h0 + (y ^ 2 + y) * h2F
    exact one_ne_zero h10)
  have hfact₁ : Fact (Irreducible f₁) := ⟨hf₁irr⟩
  have hfinE : Finite (AdjoinRoot f₁) := finite_adjoinRoot_two hf₁deg
  have hdegE : Module.finrank (AdjoinRoot f₀) (AdjoinRoot f₁) = 2 :=
    finrank_adjoinRoot_two hf₁deg
  let a : AdjoinRoot f₁ := AdjoinRoot.root f₁
  have ha : a ∉ Set.range (algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁)) :=
    root_not_mem_range_of_natDegree_two hf₁deg
  have hq : @qCard (AdjoinRoot f₀) hfinF_inst = 4 := by
    rw [qCard_def, @Module.card_eq_pow_finrank (ZMod 2) (AdjoinRoot f₀) _ _ _ _ hfinF_inst,
      ZMod.card, hdegF]
    norm_num
  have h2E : (2 : AdjoinRoot f₁) = 0 := by
    have h2 : (2 : AdjoinRoot f₁) = algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) 2 :=
      (map_natCast _ 2).symm
    rw [h2, h2F, map_zero]
  have ha_sq : a ^ 2 = a + algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω := by
    have h0 : aeval a f₁ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [f₁] at h0
    simp only [map_add, map_pow, aeval_X, aeval_C] at h0
    linear_combination h0 - (a + algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω) * h2E
  have htr_a : Algebra.trace (AdjoinRoot f₀) (AdjoinRoot f₁) a = 1 := by
    apply (algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁)).injective
    have htr := FiniteField.algebraMap_trace_eq_sum_pow (AdjoinRoot f₀) (AdjoinRoot f₁) a
    have hcardF : Nat.card (AdjoinRoot f₀) = 4 := by
      rw [Nat.card_eq_fintype_card,
        @Module.card_eq_pow_finrank (ZMod 2) (AdjoinRoot f₀) _ _ _ _ hfinF_inst,
        ZMod.card, hdegF]
      norm_num
    rw [hdegE, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hcardF] at htr
    simp only [pow_zero, pow_one, map_one] at htr ⊢
    rw [htr]
    have ha4 : a ^ 4 = a + 1 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = (a + algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω) ^ 2 := by rw [ha_sq]
        _ = a ^ 2 + 2 * a * algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω +
              (algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω) ^ 2 := by ring
        _ = (a + algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω) +
              2 * a * algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω +
              algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) (ω ^ 2) := by rw [ha_sq, map_pow]
        _ = (a + algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω) +
              2 * a * algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω +
              (algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω + 1) := by
            rw [hω_sq, map_add, map_one]
        _ = a + 1 + (a * algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω +
              algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) ω) * 2 := by ring
        _ = a + 1 := by rw [h2E, mul_zero, add_zero]
    rw [ha4]
    linear_combination a * h2E
  have htr_one : Algebra.trace (ZMod 2) (AdjoinRoot f₀) 1 = 0 := by
    apply (algebraMap (ZMod 2) (AdjoinRoot f₀)).injective
    have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (AdjoinRoot f₀) 1
    rw [hdegF, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.card_zmod] at htr
    simp only [one_pow, map_zero] at htr ⊢
    rw [htr]
    linear_combination h2F
  have htr_cond :
      Algebra.trace (ZMod 2) (AdjoinRoot f₀)
        ((1 : AdjoinRoot f₀) ^ 2 / (Algebra.trace (AdjoinRoot f₀) (AdjoinRoot f₁) a) ^ 2) ≠ 1 := by
    rw [htr_a, one_pow, div_one, htr_one]
    decide
  have hnot_bij : ¬ Function.Bijective
      (fun x : AdjoinRoot f₁ ↦
        (a ^ 4 + a) * x ^ 6 + algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) 1 * x ^ 18 +
          algebraMap (AdjoinRoot f₀) (AdjoinRoot f₁) 1 * x ^ 9) := by
    have hcor := cor_4_1_6 (AdjoinRoot f₀) (AdjoinRoot f₁) hdegE hcharF
      (m := 0) (by simp [hq]) ha (one_ne_zero : (1 : AdjoinRoot f₀) ≠ 0)
    simp only [zero_mul, zero_add, hq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] at hcor
    rw [hcor, hdegF]
    rintro ⟨hodd, _⟩
    revert hodd
    decide
  exact ⟨AdjoinRoot f₀, AdjoinRoot f₁, AdjoinRoot.instField, hfinF_inst, inferInstance,
    AdjoinRoot.instField, hfinE, inferInstance, a, hcharF, hdegF, hdegE, ha, htr_cond, hnot_bij⟩

end Erratum3_OmittedCoprimality_4_1_4_3

section Erratum4_OmittedHypotheses_3_17

/-- Erratum 4a (`\label{3.17}`, omitted `2 ≤ f.natDegree`): over `F = ZMod 5` and
`E = AdjoinRoot (X ^ 2 + 2)`, for the degree-`1` irreducible polynomial `f = X - 1` and
`δ = root ∉ F` (with `B = 1, r = 1, s = 1`, so `Nat.Coprime 1 (5 - 1)` holds),
`mobiusIrredSCR F E (X - 1) 1 δ` has the root `(δ ^ 5 - 1) / (δ - 1) ∈ mu (ZMod 5) E`, so
`x * (mobiusIrredSCR F E (X - 1) 1 δ).eval (x ^ 4)` fails to permute `E`. -/
theorem counterexample_thm_3_17_deg_one :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 5) E) (δ : E),
      Module.finrank (ZMod 5) E = 2 ∧
      Irreducible (X - 1 : (ZMod 5)[X]) ∧
      (X - 1 : (ZMod 5)[X]).natDegree = 1 ∧
      δ ∉ Set.range (algebraMap (ZMod 5) E) ∧
      ¬ Function.Bijective
        (fun x : E ↦ x * (mobiusIrredSCR (ZMod 5) E (X - 1 : (ZMod 5)[X]) 1 δ).eval (x ^ 4)) := by
  let g : (ZMod 5)[X] := X ^ 2 + C 2
  have hgdeg : g.natDegree = 2 := by
    dsimp only [g]
    compute_degree!
  have hnoroot : ∀ x : ZMod 5, x ^ 2 + 2 ≠ 0 := by decide
  have hgirr : Irreducible g := irreducible_of_natDegree_eq_two_of_no_root hgdeg (by
    intro x
    dsimp only [g]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    exact hnoroot x)
  have hfact : Fact (Irreducible g) := ⟨hgirr⟩
  have hfin : Finite (AdjoinRoot g) := finite_adjoinRoot_two hgdeg
  have hdeg : Module.finrank (ZMod 5) (AdjoinRoot g) = 2 := finrank_adjoinRoot_two hgdeg
  let δ : AdjoinRoot g := AdjoinRoot.root g
  have hδ : δ ∉ Set.range (algebraMap (ZMod 5) (AdjoinRoot g)) :=
    root_not_mem_range_of_natDegree_two hgdeg
  have hdeg1 : (X - 1 : (ZMod 5)[X]).natDegree = 1 := natDegree_X_sub_C 1
  have hirr1 : Irreducible (X - 1 : (ZMod 5)[X]) := irreducible_X_sub_C 1
  have hδ1 : δ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hδ ⟨1, by simpa using h.symm⟩
  let ζ : AdjoinRoot g := (frobq (ZMod 5) (AdjoinRoot g) δ - 1) / (δ - 1)
  have hζ_mu : ζ ∈ mu (ZMod 5) (AdjoinRoot g) := by
    rw [mem_mu_iff, pow_succ', ← frobq_apply]
    have hfq1 : frobq (ZMod 5) (AdjoinRoot g) δ - 1 ≠ 0 := by
      have heq : frobq (ZMod 5) (AdjoinRoot g) (δ - 1) =
          frobq (ZMod 5) (AdjoinRoot g) δ - 1 := by rw [map_sub, map_one]
      rw [← heq]
      exact (map_ne_zero_iff (frobq (ZMod 5) (AdjoinRoot g))
        (frobq (ZMod 5) (AdjoinRoot g)).injective).mpr hδ1
    dsimp only [ζ]
    simp only [map_div₀, map_sub, map_one, frobq_frobq (ZMod 5) (AdjoinRoot g) hdeg δ]
    field_simp [hδ1, hfq1]
  have hroot : (mobiusIrredSCR (ZMod 5) (AdjoinRoot g) (X - 1 : (ZMod 5)[X]) 1 δ).eval ζ = 0 := by
    rw [mobiusIrredSCR_def, hdeg1, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp only [zero_add, tsub_zero, tsub_self, pow_one, pow_zero, mul_one, one_mul,
      coeff_sub, coeff_X_zero, coeff_X_one, coeff_one,
      ite_eq_right (one_ne_zero : (1 : ℕ) ≠ 0), ↓reduceIte, sub_zero, zero_sub,
      map_neg, map_one, eval_add, eval_mul, eval_neg, eval_one, eval_sub, eval_X, eval_C]
    dsimp only [ζ]
    field_simp [hδ1]
    ring
  have hq : qCard (ZMod 5) = 5 := ZMod.card 5
  obtain ⟨x₀, hx₀0, hx₀4⟩ := surjOn_pow_sub_one_mu (ZMod 5) (AdjoinRoot g) hdeg hζ_mu
  rw [hq] at hx₀4
  have hnot_bij : ¬ Function.Bijective
      (fun x : AdjoinRoot g ↦
        x * (mobiusIrredSCR (ZMod 5) (AdjoinRoot g) (X - 1 : (ZMod 5)[X]) 1 δ).eval (x ^ 4)) := by
    intro hbij
    have hfx₀ :
        x₀ * (mobiusIrredSCR (ZMod 5) (AdjoinRoot g) (X - 1 : (ZMod 5)[X]) 1 δ).eval (x₀ ^ 4) =
          0 := by
      dsimp only at hx₀4
      rw [hx₀4, hroot, mul_zero]
    have hf0 :
        (0 : AdjoinRoot g) *
          (mobiusIrredSCR (ZMod 5) (AdjoinRoot g) (X - 1 : (ZMod 5)[X]) 1 δ).eval
            ((0 : AdjoinRoot g) ^ 4) = 0 := by simp
    exact hx₀0 (hbij.injective (hfx₀.trans hf0.symm))
  exact ⟨AdjoinRoot g, AdjoinRoot.instField, hfin, inferInstance, δ, hdeg, hirr1, hdeg1, hδ,
    hnot_bij⟩

/-- Erratum 4b (`\label{3.17}`, omitted `f.eval₂ (algebraMap F E) δ ≠ 0`): over `F = ZMod 5` and
`E = AdjoinRoot (X ^ 2 + 2)`, for the degree-`2` irreducible polynomial `f = X ^ 2 + C 2` and its
root `δ = AdjoinRoot.root f ∉ F`, `f.eval₂ (algebraMap F E) δ = 0`, so the leading coefficient
vanishes and `(mobiusIrredSCR F E f 1 δ).natDegree < 2`. -/
theorem counterexample_thm_3_17_root_delta :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 5) E) (δ : E),
      Module.finrank (ZMod 5) E = 2 ∧
      Irreducible (X ^ 2 + C 2 : (ZMod 5)[X]) ∧
      (X ^ 2 + C 2 : (ZMod 5)[X]).natDegree = 2 ∧
      δ ∉ Set.range (algebraMap (ZMod 5) E) ∧
      (mobiusIrredSCR (ZMod 5) E (X ^ 2 + C 2 : (ZMod 5)[X]) 1 δ).natDegree ≠ 2 := by
  let f : (ZMod 5)[X] := X ^ 2 + C 2
  have hfdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hnoroot : ∀ x : ZMod 5, x ^ 2 + 2 ≠ 0 := by decide
  have hfirr : Irreducible f := irreducible_of_natDegree_eq_two_of_no_root hfdeg (by
    intro x
    dsimp only [f]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    exact hnoroot x)
  have hfact : Fact (Irreducible f) := ⟨hfirr⟩
  have hfin : Finite (AdjoinRoot f) := finite_adjoinRoot_two hfdeg
  have hdeg : Module.finrank (ZMod 5) (AdjoinRoot f) = 2 := finrank_adjoinRoot_two hfdeg
  let δ : AdjoinRoot f := AdjoinRoot.root f
  have hδ : δ ∉ Set.range (algebraMap (ZMod 5) (AdjoinRoot f)) :=
    root_not_mem_range_of_natDegree_two hfdeg
  have hδ_sq : δ ^ 2 = -2 := by
    have h0 : aeval δ f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [f] at h0
    simp only [map_add, map_pow, aeval_X, aeval_C] at h0
    have h2 : (algebraMap (ZMod 5) (AdjoinRoot f)) 2 = 2 := map_natCast _ 2
    rw [h2] at h0
    linear_combination h0
  have hm_eq : mobiusIrredSCR (ZMod 5) (AdjoinRoot f) f 1 δ =
      C (-4 - 2 * δ * frobq (ZMod 5) (AdjoinRoot f) δ) * X +
        C (2 + (frobq (ZMod 5) (AdjoinRoot f) δ) ^ 2) := by
    rw [mobiusIrredSCR_def, hfdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have hc0 : f.coeff 0 = 2 := by dsimp only [f]; simp
    have hc1 : f.coeff 1 = 0 := by dsimp only [f]; simp
    have hc2 : f.coeff 2 = 1 := by dsimp only [f]; simp
    have h2 : (algebraMap (ZMod 5) (AdjoinRoot f)) 2 = 2 := map_natCast _ 2
    simp only [zero_add, Nat.reduceSubDiff, tsub_zero, tsub_self, hc0, hc1, hc2,
      pow_zero, pow_one, mul_one, one_mul, map_zero, zero_mul, add_zero, map_one, h2]
    have h2δ : (2 : AdjoinRoot f) + δ ^ 2 = 0 := by linear_combination hδ_sq
    calc C (2 : AdjoinRoot f) * (X - 1) ^ 2 +
          (C δ * X - C (frobq (ZMod 5) (AdjoinRoot f) δ)) ^ 2 =
        C (2 + δ ^ 2) * X ^ 2 +
          C (-4 - 2 * δ * frobq (ZMod 5) (AdjoinRoot f) δ) * X +
          C (2 + (frobq (ZMod 5) (AdjoinRoot f) δ) ^ 2) := by
            simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
            ring
      _ = C (-4 - 2 * δ * frobq (ZMod 5) (AdjoinRoot f) δ) * X +
            C (2 + (frobq (ZMod 5) (AdjoinRoot f) δ) ^ 2) := by
            rw [h2δ, map_zero, zero_mul, zero_add]
  have hC_deg : (mobiusIrredSCR (ZMod 5) (AdjoinRoot f) f 1 δ).natDegree ≤ 1 := by
    rw [hm_eq]
    compute_degree!
  exact ⟨AdjoinRoot f, AdjoinRoot.instField, hfin, inferInstance, δ, hdeg, hfirr, hfdeg, hδ,
    Nat.ne_of_lt (Nat.lt_succ_of_le hC_deg)⟩

end Erratum4_OmittedHypotheses_3_17

section Erratum5_EvenCharPentanomial_4_2

/-- Erratum 5 (`\label{4.2}`): in even characteristic (`F = ZMod 2`,
`E = AdjoinRoot (X ^ 2 + X + 1)`), `-1 = 1 = 1 ^ 2` with `1 ∈ mu F E` is always a square in
`mu F E`, and the pentanomial maps both `0 ↦ 0` and `1 ↦ 0` and hence never permutes `E`. -/
theorem counterexample_cor_4_2 :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 2) E) (a : E),
      Module.finrank (ZMod 2) E = 2 ∧
      a ∉ Set.range (algebraMap (ZMod 2) E) ∧
      (∃ u ∈ mu (ZMod 2) E, u ^ 2 = -1) ∧
      ¬ Function.Bijective
        (fun x : E ↦ a ^ 2 * x ^ 5 + algebraMap (ZMod 2) E 1 * x ^ 6 +
          (a + a ^ 2) * x ^ 7 + a * x ^ 9 + algebraMap (ZMod 2) E 1 * x ^ 8) := by
  let f : (ZMod 2)[X] := X ^ 2 + X + 1
  have hfdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hnoroot : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
  have hfirr : Irreducible f := irreducible_of_natDegree_eq_two_of_no_root hfdeg (by
    intro x
    dsimp only [f]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    exact hnoroot x)
  have hfact : Fact (Irreducible f) := ⟨hfirr⟩
  have hfin : Finite (AdjoinRoot f) := finite_adjoinRoot_two hfdeg
  have hdeg : Module.finrank (ZMod 2) (AdjoinRoot f) = 2 := finrank_adjoinRoot_two hfdeg
  let a : AdjoinRoot f := AdjoinRoot.root f
  have ha : a ∉ Set.range (algebraMap (ZMod 2) (AdjoinRoot f)) :=
    root_not_mem_range_of_natDegree_two hfdeg
  have hq : qCard (ZMod 2) = 2 := ZMod.card 2
  have hchar2 : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hnot_bij := cor_4_2_not_bijective (ZMod 2) (AdjoinRoot f) hchar2 a (1 : ZMod 2)
  simp only [hq] at hnot_bij
  exact ⟨AdjoinRoot f, AdjoinRoot.instField, hfin, inferInstance, a, hdeg, ha,
    cor_4_2_neg_one_is_square_mu (ZMod 2) (AdjoinRoot f) hchar2, hnot_bij⟩

end Erratum5_EvenCharPentanomial_4_2

section Erratum6_OddCharPentanomial_4_4

/-- Erratum 6 (`\label{4.4}`): over `F = ZMod 13` and `E = AdjoinRoot (X ^ 2 - C 2)`, `-1` is a
non-square in `mu (ZMod 13) E` and `Nat.Coprime 5 (13 + 1)` holds, yet:
1. Taking `b = -3 - 2 * root ∈ mu (ZMod 13) E \ F*` and `a = 3 + root ∉ F` satisfies
   `b ^ 2 - 4 * a ^ 14 = 2 - root` (not a square), yet the pentanomial maps `1` and `3` to the
   same value (since every exponent is divisible by `3` and `3 ^ 3 = 1` in `ZMod 13`);
2. Even with `b = 1 ∈ F*` and `a = 3 + root ∉ F`, where `b ^ 2 - 4 * Algebra.norm (ZMod 13) a = 12`
   is a nonzero square (`5 ^ 2 = 12`) in `ZMod 13`, `Nat.gcd 3 (13 - 1) = 3 ≠ 1` prevents the
   pentanomial from permuting `E`. -/
theorem counterexample_cor_4_4 :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 13) E) (a₁ a₂ b₁ : E),
      Module.finrank (ZMod 13) E = 2 ∧
      (∀ u ∈ mu (ZMod 13) E, u ^ 2 ≠ -1) ∧
      Nat.Coprime 5 (qCard (ZMod 13) + 1) ∧
      a₁ ∉ Set.range (algebraMap (ZMod 13) E) ∧
      b₁ ∈ mu (ZMod 13) E ∧
      b₁ ∉ Set.range (algebraMap (ZMod 13) E) ∧
      ¬ IsSquare (b₁ ^ 2 - 4 * a₁ ^ 14) ∧
      ¬ Function.Bijective
        (fun x : E ↦ a₁ * x ^ 183 + (a₁ ^ 13 + a₁) * x ^ 159 + b₁ * x ^ 147 +
          a₁ ^ 13 * x ^ 135 + b₁ * x ^ 3) ∧
      a₂ ∉ Set.range (algebraMap (ZMod 13) E) ∧
      ((1 : ZMod 13) ^ 2 - 4 * Algebra.norm (ZMod 13) a₂ ≠ 0 ∧
        IsSquare ((1 : ZMod 13) ^ 2 - 4 * Algebra.norm (ZMod 13) a₂)) ∧
      ¬ Function.Bijective
        (fun x : E ↦ a₂ * x ^ 183 + (a₂ ^ 13 + a₂) * x ^ 159 +
          algebraMap (ZMod 13) E 1 * x ^ 147 + a₂ ^ 13 * x ^ 135 +
          algebraMap (ZMod 13) E 1 * x ^ 3) := by
  let f : (ZMod 13)[X] := X ^ 2 - C 2
  have hfdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hnoroot : ∀ x : ZMod 13, x ^ 2 - 2 ≠ 0 := by decide
  have hfirr : Irreducible f := irreducible_of_natDegree_eq_two_of_no_root hfdeg (by
    intro x
    dsimp only [f]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    exact hnoroot x)
  have hfact : Fact (Irreducible f) := ⟨hfirr⟩
  have hfin : Finite (AdjoinRoot f) := finite_adjoinRoot_two hfdeg
  have hdeg : Module.finrank (ZMod 13) (AdjoinRoot f) = 2 := finrank_adjoinRoot_two hfdeg
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hα : α ∉ Set.range (algebraMap (ZMod 13) (AdjoinRoot f)) :=
    root_not_mem_range_of_natDegree_two hfdeg
  have hα_sq : α ^ 2 = 2 := by
    have h0 : aeval α f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [f] at h0
    simp only [map_sub, map_pow, aeval_X, aeval_C] at h0
    have h2 : (algebraMap (ZMod 13) (AdjoinRoot f)) 2 = 2 := map_natCast _ 2
    rw [h2] at h0
    linear_combination h0
  have hq : qCard (ZMod 13) = 13 := ZMod.card 13
  have h13 : (13 : AdjoinRoot f) = 0 := cast_prime_eq_zero_zmod (p := 13)
  have hneg1 : ∀ u ∈ mu (ZMod 13) (AdjoinRoot f), u ^ 2 ≠ -1 := by
    intro u hu hu2
    rw [mem_mu_iff, hq] at hu
    have h14 : u ^ 14 = (u ^ 2) ^ 7 := by ring
    rw [h14, hu2] at hu
    have hm1 : (-1 : AdjoinRoot f) ^ 7 = -1 := by norm_num
    rw [hm1] at hu
    have h20 : (2 : AdjoinRoot f) = 0 := by linear_combination -hu
    have h10 : (1 : AdjoinRoot f) = 0 := by linear_combination h13 - 6 * h20
    exact one_ne_zero h10
  have hα_pow13 : α ^ 13 = -α := by
    calc α ^ 13 = (α ^ 2) ^ 6 * α := by ring
      _ = 2 ^ 6 * α := by rw [hα_sq]
      _ = 64 * α := by ring
      _ = -α := by linear_combination 5 * α * h13
  let b₁ : AdjoinRoot f := -3 - 2 * α
  have hb₁_not : b₁ ∉ Set.range (algebraMap (ZMod 13) (AdjoinRoot f)) := by
    rintro ⟨c, hc⟩
    apply hα
    refine ⟨(-c - 3) / 2, ?_⟩
    have h2ne : (2 : ZMod 13) ≠ 0 := by decide
    have h2neE : (2 : AdjoinRoot f) ≠ 0 := fun h0 ↦
      h2ne ((algebraMap (ZMod 13) (AdjoinRoot f)).injective
        (by simpa [map_ofNat] using h0))
    simp only [map_div₀, map_sub, map_neg, map_ofNat, hc]
    dsimp only [b₁]
    field_simp [h2neE]
    ring
  have hb₁_mu : b₁ ∈ mu (ZMod 13) (AdjoinRoot f) := by
    rw [mem_mu_iff, hq]
    have hb₁_pow13 : b₁ ^ 13 = -3 + 2 * α := by
      have hfro := add_pow_prime_zmod (p := 13) (-3 : AdjoinRoot f) (-2 * α)
      have heq : (-3 : AdjoinRoot f) + (-2 * α) = b₁ := by dsimp only [b₁]; ring
      rw [← heq, hfro]
      have hm3 : (-3 : AdjoinRoot f) ^ 13 = -3 := by linear_combination -122640 * h13
      have hm2 : (-2 : AdjoinRoot f) ^ 13 = -2 := by linear_combination -630 * h13
      calc (-3 : AdjoinRoot f) ^ 13 + (-2 * α) ^ 13 =
          (-3 : AdjoinRoot f) ^ 13 + (-2 : AdjoinRoot f) ^ 13 * α ^ 13 := by ring
        _ = -3 + (-2) * (-α) := by rw [hm3, hm2, hα_pow13]
        _ = -3 + 2 * α := by ring
    calc b₁ ^ 14 = b₁ ^ 13 * b₁ := by ring
      _ = (-3 + 2 * α) * (-3 - 2 * α) := by rw [hb₁_pow13]
      _ = 9 - 4 * α ^ 2 := by ring
      _ = 9 - 4 * 2 := by rw [hα_sq]
      _ = 1 := by ring
  let a₁ : AdjoinRoot f := 3 + α
  have ha₁ : a₁ ∉ Set.range (algebraMap (ZMod 13) (AdjoinRoot f)) := by
    rintro ⟨c, hc⟩
    apply hα
    refine ⟨c - 3, ?_⟩
    simp only [map_sub, map_ofNat, hc]
    dsimp only [a₁]
    ring
  have ha₁_pow13 : a₁ ^ 13 = 3 - α := by
    have hfro := add_pow_prime_zmod (p := 13) (3 : AdjoinRoot f) α
    dsimp only [a₁]
    rw [hfro, hα_pow13]
    have h3_13 : (3 : AdjoinRoot f) ^ 13 = 3 := by linear_combination 122640 * h13
    rw [h3_13]
    ring
  have ha₁_pow14 : a₁ ^ 14 = 7 := by
    calc a₁ ^ 14 = a₁ ^ 13 * a₁ := by ring
      _ = (3 - α) * (3 + α) := by rw [ha₁_pow13]
      _ = 9 - α ^ 2 := by ring
      _ = 7 := by rw [hα_sq]; ring
  have hdisc1_not_sq : ¬ IsSquare (b₁ ^ 2 - 4 * a₁ ^ 14) := by
    rintro ⟨z, hz⟩
    have hval : b₁ ^ 2 - 4 * a₁ ^ 14 = 2 - α := by
      dsimp only [b₁]
      calc (-3 - 2 * α) ^ 2 - 4 * a₁ ^ 14 =
          9 + 12 * α + 4 * α ^ 2 - 4 * 7 := by rw [ha₁_pow14]; ring
        _ = 9 + 12 * α + 4 * 2 - 28 := by rw [hα_sq]; ring
        _ = -11 + 12 * α := by ring
        _ = 2 - α := by linear_combination (-1 + α) * h13
    have hnorm_val : Algebra.norm (ZMod 13) (2 - α) = 2 := by
      apply (algebraMap (ZMod 13) (AdjoinRoot f)).injective
      rw [algebraMap_norm_zmod_two hdeg (2 - α)]
      have hpow13 : (2 - α) ^ 13 = 2 + α := by
        have hfro := add_pow_prime_zmod (p := 13) (2 : AdjoinRoot f) (-α)
        have heq : (2 : AdjoinRoot f) + (-α) = 2 - α := (sub_eq_add_neg 2 α).symm
        rw [← heq, hfro]
        have h2_13 : (2 : AdjoinRoot f) ^ 13 = 2 := by linear_combination 630 * h13
        calc (2 : AdjoinRoot f) ^ 13 + (-α) ^ 13 =
            (2 : AdjoinRoot f) ^ 13 + (-1 : AdjoinRoot f) ^ 13 * α ^ 13 := by ring
          _ = 2 + (-1) * (-α) := by rw [h2_13, hα_pow13]; norm_num
          _ = 2 + α := by ring
      have h2_map : (algebraMap (ZMod 13) (AdjoinRoot f)) 2 = 2 := map_natCast _ 2
      rw [hpow13, h2_map]
      calc (2 - α) * (2 + α) = 4 - α ^ 2 := by ring
        _ = 4 - 2 := by rw [hα_sq]
        _ = 2 := by ring
    have hnorm_sq : IsSquare (2 : ZMod 13) := by
      refine ⟨Algebra.norm (ZMod 13) z, ?_⟩
      rw [← hnorm_val, ← hval, hz, map_mul]
    revert hnorm_sq
    decide
  have hnot_bij1 : ¬ Function.Bijective
      (fun x : AdjoinRoot f ↦ a₁ * x ^ 183 + (a₁ ^ 13 + a₁) * x ^ 159 + b₁ * x ^ 147 +
        a₁ ^ 13 * x ^ 135 + b₁ * x ^ 3) := by
    intro hbij
    have h3_3 : (3 : AdjoinRoot f) ^ 3 = 1 := by linear_combination 2 * h13
    have h3_135 : (3 : AdjoinRoot f) ^ 135 = 1 := by
      calc (3 : AdjoinRoot f) ^ 135 = ((3 : AdjoinRoot f) ^ 3) ^ 45 := by ring
        _ = 1 := by rw [h3_3, one_pow]
    have h3_147 : (3 : AdjoinRoot f) ^ 147 = 1 := by
      calc (3 : AdjoinRoot f) ^ 147 = ((3 : AdjoinRoot f) ^ 3) ^ 49 := by ring
        _ = 1 := by rw [h3_3, one_pow]
    have h3_159 : (3 : AdjoinRoot f) ^ 159 = 1 := by
      calc (3 : AdjoinRoot f) ^ 159 = ((3 : AdjoinRoot f) ^ 3) ^ 53 := by ring
        _ = 1 := by rw [h3_3, one_pow]
    have h3_183 : (3 : AdjoinRoot f) ^ 183 = 1 := by
      calc (3 : AdjoinRoot f) ^ 183 = ((3 : AdjoinRoot f) ^ 3) ^ 61 := by ring
        _ = 1 := by rw [h3_3, one_pow]
    have heq13 : a₁ * (3 : AdjoinRoot f) ^ 183 + (a₁ ^ 13 + a₁) * (3 : AdjoinRoot f) ^ 159 +
        b₁ * (3 : AdjoinRoot f) ^ 147 + a₁ ^ 13 * (3 : AdjoinRoot f) ^ 135 +
        b₁ * (3 : AdjoinRoot f) ^ 3 =
        a₁ * (1 : AdjoinRoot f) ^ 183 + (a₁ ^ 13 + a₁) * (1 : AdjoinRoot f) ^ 159 +
        b₁ * (1 : AdjoinRoot f) ^ 147 + a₁ ^ 13 * (1 : AdjoinRoot f) ^ 135 +
        b₁ * (1 : AdjoinRoot f) ^ 3 := by
      rw [h3_3, h3_135, h3_147, h3_159, h3_183, one_pow, one_pow, one_pow, one_pow, one_pow]
    have h31 : (3 : AdjoinRoot f) = 1 := hbij.injective heq13
    have h10 : (1 : AdjoinRoot f) = 0 := by linear_combination h13 - 6 * h31
    exact one_ne_zero h10
  have hnorm_a₁ : Algebra.norm (ZMod 13) a₁ = 7 := by
    apply (algebraMap (ZMod 13) (AdjoinRoot f)).injective
    rw [algebraMap_norm_zmod_two hdeg a₁]
    have h7_map : (algebraMap (ZMod 13) (AdjoinRoot f)) 7 = 7 := map_natCast _ 7
    rw [h7_map]
    calc a₁ * a₁ ^ 13 = a₁ ^ 14 := by ring
      _ = 7 := ha₁_pow14
  have hne2 : (a₁ ^ qCard (ZMod 13) + algebraMap (ZMod 13) (AdjoinRoot f) 1 + a₁) *
      (a₁ ^ qCard (ZMod 13) - algebraMap (ZMod 13) (AdjoinRoot f) 1 + a₁) ≠ 0 := by
    rw [hq, ha₁_pow13, map_one]
    dsimp only [a₁]
    have hid : (3 - α + 1 + (3 + α)) * (3 - α - 1 + (3 + α)) = (35 : AdjoinRoot f) := by ring
    rw [hid]
    have h35_eq : (35 : AdjoinRoot f) = algebraMap (ZMod 13) (AdjoinRoot f) 35 :=
      (map_natCast _ 35).symm
    rw [h35_eq]
    exact fun h0 ↦ (by decide : (35 : ZMod 13) ≠ 0)
      ((algebraMap (ZMod 13) (AdjoinRoot f)).injective (by simpa using h0))
  have hnot_bij2 : ¬ Function.Bijective
      (fun x : AdjoinRoot f ↦ a₁ * x ^ 183 + (a₁ ^ 13 + a₁) * x ^ 159 +
        algebraMap (ZMod 13) (AdjoinRoot f) 1 * x ^ 147 + a₁ ^ 13 * x ^ 135 +
        algebraMap (ZMod 13) (AdjoinRoot f) 1 * x ^ 3) := by
    have hcor := cor_4_4 (ZMod 13) (AdjoinRoot f) hdeg
      (by rw [ZMod.ringChar_zmod_n]; decide) hneg1 (by rw [hq]; decide) ha₁
      (by decide : (1 : ZMod 13) ≠ 0) hne2
    simp only [hq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow] at hcor
    rw [hcor]
    rintro ⟨hcop, _⟩
    revert hcop
    decide
  have hdisc2 : (1 : ZMod 13) ^ 2 - 4 * Algebra.norm (ZMod 13) a₁ = 12 := by
    rw [hnorm_a₁]
    decide
  exact ⟨AdjoinRoot f, AdjoinRoot.instField, hfin, inferInstance, a₁, a₁, b₁, hdeg, hneg1,
    by rw [hq]; decide, ha₁, hb₁_mu, hb₁_not, hdisc1_not_sq, hnot_bij1, ha₁,
    ⟨by rw [hdisc2]; decide, by rw [hdisc2]; exact ⟨5, by decide⟩⟩, hnot_bij2⟩

end Erratum6_OddCharPentanomial_4_4

end Papers.arxiv_2404_00927
