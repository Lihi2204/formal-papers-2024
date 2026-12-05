module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohei Oshida, "Ghost-OSD Method on
   Numerical Max-Plus Algebra", arXiv:2407.10682, https://arxiv.org/abs/2407.10682. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2407_10682.Defs
public import Papers.arxiv_2407_10682.ErrataCounterexamples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FinCases

/-!
# Jet Black Theorem, Perfection Index, and Oshida Cellular Automaton Rule

This module formalizes Section 4 of Yohei Oshida's *"Ghost-OSD Method on Numerical Max-Plus
Algebra"* (`arXiv:2407.10682`) under standard Lean axioms:

1. **Perfection Index of Honest Matrices (`theorem_perfectHonest`)**:
   Proves that every honest matrix `A` of order `2 * m + 1` (`m ≥ 2`) is `2 * m`-perfect: all
   entries of `A ^ (2 * m)` are finite (`≠ 0`), whereas `(A ^ (2 * m - 1)) 0 3 = 0` (and every
   intermediate power `1 < q < 2 * m` has at least one `0` entry).
2. **Cyclic Quotient Algebra and Oshida's Jet Black Theorem (`CyclicPolyRing`,
   `theorem_ojbt_1997_commute`, `theorem_ojbt_1997_iterate`)**:
   Models the quotient algebra `F_{2m+1} = 𝔽₂[X] / (X^{2m+1} - 1)` (`CyclicPolyRing m`), proves
   the polynomial support map `jetBlackPolyMap m` intertwines right tropical multiplication
   `rowMulMat · A` with the well-defined cyclic step operator `jetBlackStepPoly m`, verifies the
   explicit cyclic-arc step identity `jetBlackStepPoly_cyclicArcPoly`, and shows that `m` steps
   from `e ⊗ A^{m-1}` yield the full `2 * m + 1`-term polynomial and `(A ^ (2 * m)) 0 ·`.
3. **One-Dimensional Cyclic Cellular Automaton `H_{245}` (`oshidaRuleCA`,
   `theorem_oshidaRule_cyclic`, `not_initialValueProblem_oshidaRule`)**:
   Formalizes the cyclic endpoint-shortening and endpoint-lengthening maps `caShorten` (`S`) and
   `caLengthen` (`L`), proves `H_{245} = L ∘ S` agrees with `jetBlackStepPoly` on all states
   without isolated `1`s (hence matches `2 * m - 1` tropical steps from `firstRowVec A`), and
   disproves the initial-value uniqueness conjecture by exhibiting `u ≠ firstRowVec A` with
   identical `2 * m - 1`-step cellular-automaton evolution.

## Main declarations

* `pow_two_mul_ne_zero`, `pow_two_mul_sub_one_entry_eq_zero`, `exists_pow_entry_eq_zero_of_lt`,
  `theorem_perfectHonest`
* `CyclicPolyRing`, `xMonomial`, `xMonomial_period`, `polyCoeff`, `polyCoeff_injective`
* `firstRowVec`, `rowShift`, `jetBlackSet`, `maxPlusExist`, `jetBlackPolyMap`,
  `jetBlackStepPoly`, `cyclicArcPoly`, `jetBlackStepPoly_cyclicArcPoly`, `rowMulMat`
* `theorem_ojbt_1997_commute`, `theorem_ojbt_1997_iterate`
* `CAState`, `jetBlackCAEmbed`, `jetBlackCAEquiv`, `caShorten`, `caLengthen`, `oshidaRuleCA`,
  `HasNoIsolatedOnes`, `theorem_oshidaRule_cyclic`, `not_initialValueProblem_oshidaRule`

## Source correspondence

* Section 4, Theorem `\label{PerfectHonest}` (`eq. Per_Per`, `eq. Per_22`):
  `pow_two_mul_ne_zero`, `pow_two_mul_sub_one_entry_eq_zero`, `theorem_perfectHonest`.
* Section 4, `F_{2m+1}`, `E(A)`, `h`, `g_i`, and Theorem `\label{OJBT_1997}`:
  `CyclicPolyRing`, `jetBlackSet`, `jetBlackPolyMap`, `jetBlackStepPoly`, `cyclicArcPoly`,
  `jetBlackStepPoly_cyclicArcPoly`, `theorem_ojbt_1997_commute`, `theorem_ojbt_1997_iterate`.
* Section 4, `CA(t)`, `S`, `L`, `h'`, `H_{245}` (`Oshida-Rule Before`), and Conjecture 1:
  `CAState`, `caShorten`, `caLengthen`, `jetBlackCAEmbed`, `oshidaRuleCA`,
  `theorem_oshidaRule_cyclic`, `not_initialValueProblem_oshidaRule`.

## Formalization Notes

* **Quotient algebra period**: The source defines `F_{2m+1}` via `x^{2m+i} := x^i` for
  `i = 2, ..., 2m+1` (which imposes period `2m` rather than `2m+1`), whereas its own proofs use
  `x^{2m+1+i} = x^i` (period `2m+1`). `CyclicPolyRing m` models the intended quotient
  `𝔽₂[X] / (X^{2m+1} - 1)` of period `2m+1`.
* **Step operator and cellular automaton wrap-around**: The source defines `g_i` only syntactically
  on contiguous intervals `x^{m₁} + ... + x^{m₂}` with `m₁ > m₂` (which becomes ill-defined on
  the full sum `∑_{i=1}^{2m+1} x^i` and omits cyclic wrap-around), and defines `S` and `L` via
  non-cyclic `max` and `min` indices. `jetBlackStepPoly`, `caShorten`, and `caLengthen` implement
  the well-defined cyclic operators on `CyclicPolyRing m` and `CAState m`, and
  `jetBlackStepPoly_cyclicArcPoly` recovers the source's exact interval formula on every proper
  cyclic arc `(m₁ - m₂).val < 2 * m`.
-/

@[expose] public section

open Finset TauCeti

namespace Papers.arxiv_2407_10682

/-! ### Helper lemmas for `MaxPlus` and `Fin (2 * m + 1)` -/

private theorem maxPlus_add_eq_zero_iff {a b : MaxPlus} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← MaxTropical.untrop_inj_iff, MaxTropical.untrop_add, MaxTropical.untrop_zero,
    _root_.max_eq_bot, ← MaxTropical.untrop_zero, MaxTropical.untrop_inj_iff,
    MaxTropical.untrop_inj_iff]

private theorem maxPlus_add_ne_zero_iff {a b : MaxPlus} : a + b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [ne_eq, maxPlus_add_eq_zero_iff, not_and_or]

private theorem mod_eq_neg_val {m : ℕ} (i : Fin (2 * m + 1)) :
    (2 * m + 1 - i.val) % (2 * m + 1) = (-i : Fin (2 * m + 1)).val := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp
  · have hlt : 2 * m + 1 - i.val < 2 * m + 1 := by omega
    have hi' : i ≠ 0 := fun h ↦ hi (congrArg Fin.val h)
    rw [Nat.mod_eq_of_lt hlt, Fin.val_neg]
    split_ifs with h
    · exact absurd h hi'
    · rfl

/-! ### Perfection index of honest matrices -/

/-- For `2 ≤ m` and any honest matrix `A` of order `2 * m + 1`, every entry of `A ^ (2 * m)` is
finite (`≠ 0`). -/
theorem pow_two_mul_ne_zero {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    ∀ i j : Fin (2 * m + 1), (A ^ (2 * m)) i j ≠ 0 := by
  intro i j
  rw [pow_entry_ne_zero_iff_exists_count hm hA (2 * m) i j]
  set d := (i - j).val
  have hd : d < 2 * m + 1 := (i - j).isLt
  have hij : i = j + ⟨d, hd⟩ := by
    have hsub : ⟨d, hd⟩ = i - j := Fin.ext rfl
    rw [hsub, add_sub_cancel]
  by_cases hd_eq : d = 2 * m
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [hij]
    congr 1
    ext
    simp [hd_eq]
  · refine ⟨d + 1, by omega, ?_⟩
    rw [hij]
    congr 1
    ext
    have hmod : (2 * m + (d + 1)) % (2 * m + 1) = d := by
      have hsum : 2 * m + (d + 1) = (2 * m + 1) + d := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact hmod.symm

/-- For `2 ≤ m` and any honest matrix `A` of order `2 * m + 1`, the `(0, 3)` entry of
`A ^ (2 * m - 1)` equals `0` (`-∞`). -/
theorem pow_two_mul_sub_one_entry_eq_zero {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    (A ^ (2 * m - 1)) 0 ⟨3, by omega⟩ = 0 := by
  by_contra hne
  change (A ^ (2 * m - 1)) 0 ⟨3, by omega⟩ ≠ 0 at hne
  rw [pow_entry_ne_zero_iff_exists_count hm hA (2 * m - 1) 0 ⟨3, by omega⟩] at hne
  obtain ⟨c, hc, h0⟩ := hne
  have hval := congrArg Fin.val h0
  simp only [Fin.val_zero, Fin.val_add] at hval
  have hmod : (3 + ((2 * m - 1 + c) % (2 * m + 1))) % (2 * m + 1) =
      (3 + (2 * m - 1 + c)) % (2 * m + 1) := by
    simp [Nat.add_mod]
  rw [hmod] at hval
  have hsum : 3 + (2 * m - 1 + c) = (2 * m + 1) + (c + 1) := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- For `2 ≤ m`, any honest matrix `A` of order `2 * m + 1`, and any `1 < q < 2 * m`, there exists
an entry of `A ^ q` equal to `0` (`-∞`). -/
theorem exists_pow_entry_eq_zero_of_lt {m q : ℕ} (hm : 2 ≤ m) (hq1 : 1 < q) (hq2 : q < 2 * m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    ∃ i j : Fin (2 * m + 1), (A ^ q) i j = 0 := by
  refine ⟨⟨q - 1, by omega⟩, 0, ?_⟩
  by_contra hne
  change (A ^ q) ⟨q - 1, by omega⟩ 0 ≠ 0 at hne
  rw [pow_entry_ne_zero_iff_exists_count hm hA q ⟨q - 1, by omega⟩ 0] at hne
  obtain ⟨c, hc, hij⟩ := hne
  have hval := congrArg Fin.val hij
  simp only [Fin.zero_add] at hval
  have hlt1 : q - 1 < q + c := by omega
  have hlt2 : q + c < (2 * m + 1) + (q - 1) := by omega
  have hdvd : (2 * m + 1) ∣ (q + c - (q - 1)) := by
    have hmod_eq : (q + c) % (2 * m + 1) = (q - 1) % (2 * m + 1) := by
      rw [← hval, Nat.mod_eq_of_lt (by omega)]
    exact (Nat.modEq_iff_dvd' (by omega)).mp hmod_eq.symm
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

/-- Every honest matrix `A` of order `2 * m + 1` (`m ≥ 2`) is `2 * m`-perfect. -/
theorem theorem_perfectHonest {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    IsPerfect A (2 * m) := by
  rw [isPerfect_def]
  refine ⟨by omega, pow_two_mul_ne_zero hm hA, fun q hq1 hq2 hall ↦ ?_⟩
  obtain ⟨i, j, hij⟩ := exists_pow_entry_eq_zero_of_lt hm hq1 hq2 hA
  exact hall i j hij

/-! ### Cyclic quotient polynomial algebra `F_{2m+1}` -/

/-- Defining modulus polynomial `X ^ (2 * m + 1) - 1` over `ZMod 2`. -/
noncomputable def modulusPoly (m : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.X ^ (2 * m + 1) - 1

private theorem modulusPoly_monic (m : ℕ) : (modulusPoly m).Monic :=
  Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero (2 * m))

private theorem modulusPoly_natDegree (m : ℕ) : (modulusPoly m).natDegree = 2 * m + 1 := by
  rw [modulusPoly, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]

private theorem modulusPoly_degree (m : ℕ) : (modulusPoly m).degree = (2 * m + 1 : ℕ) :=
  (Polynomial.degree_eq_natDegree (modulusPoly_monic m).ne_zero).trans
    (congrArg Nat.cast (modulusPoly_natDegree m))

/-- Canonical monomial `x ^ k` in `CyclicPolyRing m`. -/
noncomputable def xMonomial (m k : ℕ) : CyclicPolyRing m :=
  Ideal.Quotient.mk _ (Polynomial.X ^ k)

@[simp]
theorem xMonomial_zero (m : ℕ) : xMonomial m 0 = 1 := by
  simp [xMonomial]

theorem xMonomial_add (m a b : ℕ) :
    xMonomial m (a + b) = xMonomial m a * xMonomial m b := by
  simp [xMonomial, pow_add]

@[simp]
theorem xMonomial_two_mul_add_one (m : ℕ) : xMonomial m (2 * m + 1) = 1 := by
  have hmem : (Polynomial.X ^ (2 * m + 1) - 1 : Polynomial (ZMod 2)) ∈
      Ideal.span {Polynomial.X ^ (2 * m + 1) - 1} :=
    Ideal.subset_span rfl
  have hsub : xMonomial m (2 * m + 1) - 1 = 0 := by
    rw [xMonomial, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  exact sub_eq_zero.mp hsub

/-- Periodicity of monomials in `CyclicPolyRing m`: `x ^ (2 * m + 1 + i) = x ^ i`. -/
@[simp, grind =]
theorem xMonomial_period (m i : ℕ) :
    xMonomial m (2 * m + 1 + i) = xMonomial m i := by
  rw [xMonomial_add, xMonomial_two_mul_add_one, one_mul]

theorem xMonomial_mod (m k : ℕ) :
    xMonomial m k = xMonomial m (k % (2 * m + 1)) := by
  conv_lhs => rw [← Nat.div_add_mod k (2 * m + 1)]
  rw [xMonomial_add]
  have hmul : xMonomial m ((2 * m + 1) * (k / (2 * m + 1))) = 1 := by
    rw [xMonomial, pow_mul]
    change xMonomial m (2 * m + 1) ^ (k / (2 * m + 1)) = 1
    rw [xMonomial_two_mul_add_one, one_pow]
  rw [hmul, one_mul]

/-- Canonical representative remainder map `CyclicPolyRing m →+ Polynomial (ZMod 2)` modulo
`X ^ (2 * m + 1) - 1`. -/
noncomputable def polyRem (m : ℕ) : CyclicPolyRing m →+ Polynomial (ZMod 2) :=
  QuotientAddGroup.lift _
    { toFun := fun p ↦ p %ₘ modulusPoly m
      map_zero' := Polynomial.zero_modByMonic _
      map_add' := fun p q ↦ Polynomial.add_modByMonic p q }
    (fun p hp ↦ by
      change p ∈ (Ideal.span {Polynomial.X ^ (2 * m + 1) - 1} : Ideal (Polynomial (ZMod 2))) at hp
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (modulusPoly_monic m)).mpr
        (Ideal.mem_span_singleton.mp hp))

private theorem polyRem_mk (m : ℕ) (p : Polynomial (ZMod 2)) :
    polyRem m (Ideal.Quotient.mk _ p) = p %ₘ modulusPoly m :=
  rfl

/-- Canonical extraction of the `Fin (2 * m + 1)`-indexed coefficients of an element of
`CyclicPolyRing m`. -/
noncomputable def polyCoeff (m : ℕ) (p : CyclicPolyRing m) (r : Fin (2 * m + 1)) : ZMod 2 :=
  (polyRem m p).coeff r.val

@[simp]
theorem polyCoeff_zero (m : ℕ) (r : Fin (2 * m + 1)) : polyCoeff m 0 r = 0 := by
  rw [polyCoeff, map_zero, Polynomial.coeff_zero]

@[simp]
theorem polyCoeff_add (m : ℕ) (p q : CyclicPolyRing m) (r : Fin (2 * m + 1)) :
    polyCoeff m (p + q) r = polyCoeff m p r + polyCoeff m q r := by
  rw [polyCoeff, map_add, Polynomial.coeff_add]
  rfl

theorem polyCoeff_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → CyclicPolyRing m)
    (r : Fin (2 * m + 1)) :
    polyCoeff m (∑ i ∈ s, f i) r = ∑ i ∈ s, polyCoeff m (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (congrArg Fin.succ (Subsingleton.elim y 0))

private theorem polyCoeff_zmod_mul (m : ℕ) (c : ZMod 2) (p : CyclicPolyRing m)
    (r : Fin (2 * m + 1)) :
    polyCoeff m ((c.val : CyclicPolyRing m) * p) r = c * polyCoeff m p r := by
  rcases zmod_two_cases c with rfl | rfl
  · simp
  · rw [ZMod.val_one, Nat.cast_one, one_mul, one_mul]

@[simp, grind =]
theorem polyCoeff_xMonomial (m k : ℕ) (r : Fin (2 * m + 1)) :
    polyCoeff m (xMonomial m k) r = if r.val = k % (2 * m + 1) then 1 else 0 := by
  rw [xMonomial_mod m k, xMonomial, polyCoeff, polyRem_mk]
  have hdeg : (Polynomial.X ^ (k % (2 * m + 1)) : Polynomial (ZMod 2)).degree <
      (modulusPoly m).degree := by
    rw [modulusPoly_degree]
    exact (Polynomial.degree_X_pow_le _).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  rw [(Polynomial.modByMonic_eq_self_iff (modulusPoly_monic m)).mpr hdeg,
    Polynomial.coeff_X_pow, eq_comm]

theorem polyCoeff_xMonomial_fin (m : ℕ) (s r : Fin (2 * m + 1)) :
    polyCoeff m (xMonomial m s.val) r = if r = s then 1 else 0 := by
  simp only [polyCoeff_xMonomial, Nat.mod_eq_of_lt s.isLt, ← Fin.ext_iff]

/-- Every element of `CyclicPolyRing m` expands uniquely as a linear combination of `x ^ r` for
`r : Fin (2 * m + 1)`. -/
theorem eq_sum_polyCoeff (m : ℕ) (p : CyclicPolyRing m) :
    p = ∑ r : Fin (2 * m + 1),
      ((polyCoeff m p r).val : CyclicPolyRing m) * xMonomial m r.val := by
  induction p using Quotient.inductionOn' with
  | h q =>
    change Ideal.Quotient.mk _ q = _
    have hrem : Ideal.Quotient.mk
        (Ideal.span {Polynomial.X ^ (2 * m + 1) - 1} : Ideal (Polynomial (ZMod 2))) q =
        Ideal.Quotient.mk _ (q %ₘ modulusPoly m) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨q /ₘ modulusPoly m, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div q (modulusPoly m)
      calc
        q - q %ₘ modulusPoly m =
            (q %ₘ modulusPoly m + modulusPoly m * (q /ₘ modulusPoly m)) - q %ₘ modulusPoly m := by
          nth_rw 1 [← hdiv]
        _ = (Polynomial.X ^ (2 * m + 1) - 1) * (q /ₘ modulusPoly m) := by
          rw [add_sub_cancel_left, modulusPoly]
    rw [hrem]
    by_cases h0 : q %ₘ modulusPoly m = 0
    · have hq0 : Ideal.Quotient.mk
          (Ideal.span {Polynomial.X ^ (2 * m + 1) - 1} : Ideal (Polynomial (ZMod 2))) q = 0 := by
        rw [hrem, h0, map_zero]
      rw [h0, map_zero]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      change ((polyCoeff m (Ideal.Quotient.mk _ q) r).val : CyclicPolyRing m) *
        xMonomial m r.val = 0
      rw [hq0, polyCoeff_zero, ZMod.val_zero, Nat.cast_zero, zero_mul]
    · have hdeg : (q %ₘ modulusPoly m).degree < ((2 * m + 1 : ℕ) : WithBot ℕ) := by
        rw [← modulusPoly_degree]
        exact Polynomial.degree_modByMonic_lt q (modulusPoly_monic m)
      rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hdeg
      have hpoly : q %ₘ modulusPoly m =
          ∑ r : Fin (2 * m + 1),
            Polynomial.C ((q %ₘ modulusPoly m).coeff r.val) * Polynomial.X ^ r.val := by
        conv_lhs =>
          rw [Polynomial.as_sum_range' (q %ₘ modulusPoly m) (2 * m + 1) hdeg,
            ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
      conv_lhs => rw [hpoly]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul]
      congr 1
      have hc : Polynomial.C ((q %ₘ modulusPoly m).coeff r.val) =
          (((q %ₘ modulusPoly m).coeff r.val).val : Polynomial (ZMod 2)) := by
        rw [← map_natCast Polynomial.C, ZMod.natCast_zmod_val]
      rw [hc]
      exact map_natCast (Ideal.Quotient.mk _) _

/-- Coefficient extraction `polyCoeff m` is injective on `CyclicPolyRing m`. -/
theorem polyCoeff_injective (m : ℕ) : Function.Injective (polyCoeff m) := by
  intro p q hpq
  rw [eq_sum_polyCoeff m p, eq_sum_polyCoeff m q, hpq]

/-! ### Oshida's Jet Black Theorem -/

/-- First row vector `e` of a square matrix `A` of order `2 * m + 1` over `MaxPlus`. -/
def firstRowVec {m : ℕ} (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) :
    Fin (2 * m + 1) → MaxPlus :=
  fun j ↦ A 0 j

@[simp, grind =]
theorem firstRowVec_apply {m : ℕ} (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    (j : Fin (2 * m + 1)) :
    firstRowVec A j = A 0 j :=
  rfl

/-- Cyclic shift `f_r(u)` of a vector `u : Fin (2 * m + 1) → MaxPlus` by `r`. -/
def rowShift {m : ℕ} (r : Fin (2 * m + 1)) (u : Fin (2 * m + 1) → MaxPlus) :
    Fin (2 * m + 1) → MaxPlus :=
  fun j ↦ u (j - r)

@[simp, grind =]
theorem rowShift_apply {m : ℕ} (r : Fin (2 * m + 1)) (u : Fin (2 * m + 1) → MaxPlus)
    (j : Fin (2 * m + 1)) :
    rowShift r u j = u (j - r) :=
  rfl

/-- Cyclic shift orbit `E(A)` of the first row vector of `A`. -/
def jetBlackSet {m : ℕ} (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) :
    Set (Fin (2 * m + 1) → MaxPlus) :=
  Set.range fun r ↦ rowShift r (firstRowVec A)

/-- Binary existence indicator `Exist(x)` in `ZMod 2` (`0` at `-∞`, `1` for finite entries). -/
noncomputable def maxPlusExist (x : MaxPlus) : ZMod 2 :=
  by
    classical
    exact if x = 0 then 0 else 1

@[simp]
theorem maxPlusExist_zero : maxPlusExist 0 = 0 := by
  simp [maxPlusExist]

theorem maxPlusExist_of_ne_zero {x : MaxPlus} (hx : x ≠ 0) : maxPlusExist x = 1 := by
  simp [maxPlusExist, hx]

/-- Map `h` sending a `MaxPlus` vector `u` to `∑ i, Exist(u_i) x^{2 * m + 1 - i}` in
`CyclicPolyRing m`. -/
noncomputable def jetBlackPolyMap (m : ℕ) (u : Fin (2 * m + 1) → MaxPlus) :
    CyclicPolyRing m :=
  ∑ i : Fin (2 * m + 1),
    ((maxPlusExist (u i)).val : CyclicPolyRing m) * xMonomial m (2 * m + 1 - i.val)

@[simp, grind =]
theorem polyCoeff_jetBlackPolyMap (m : ℕ) (u : Fin (2 * m + 1) → MaxPlus)
    (r : Fin (2 * m + 1)) :
    polyCoeff m (jetBlackPolyMap m u) r = maxPlusExist (u (-r)) := by
  rw [jetBlackPolyMap, polyCoeff_sum]
  simp only [polyCoeff_zmod_mul, polyCoeff_xMonomial, mod_eq_neg_val]
  have hiff : ∀ i : Fin (2 * m + 1),
      (r.val = (-i : Fin (2 * m + 1)).val) ↔ (i = -r) := by
    intro i
    rw [← Fin.ext_iff, eq_comm, neg_eq_iff_eq_neg, eq_comm]
  simp_rw [hiff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (-r) (fun i ↦ maxPlusExist (u i))]
  simp

/-- Well-defined cyclic polynomial step operator `g_i` on `CyclicPolyRing m`, mapping a polynomial
with coefficients `c_r` to the polynomial whose `x ^ r`-coefficient is
`c_{r-1} + c_{r-2} + c_{r-1} * c_{r-2}` in `ZMod 2`. -/
noncomputable def jetBlackStepPoly (m : ℕ) (p : CyclicPolyRing m) : CyclicPolyRing m :=
  let c := polyCoeff m p
  ∑ r : Fin (2 * m + 1),
    (((c (r - 1) + c (r - 2) + c (r - 1) * c (r - 2) : ZMod 2).val : ℕ) :
      CyclicPolyRing m) * xMonomial m r.val

@[simp, grind =]
theorem polyCoeff_jetBlackStepPoly (m : ℕ) (p : CyclicPolyRing m) (r : Fin (2 * m + 1)) :
    polyCoeff m (jetBlackStepPoly m p) r =
      polyCoeff m p (r - 1) + polyCoeff m p (r - 2) +
        polyCoeff m p (r - 1) * polyCoeff m p (r - 2) := by
  rw [jetBlackStepPoly, polyCoeff_sum]
  simp only [polyCoeff_zmod_mul, polyCoeff_xMonomial_fin, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ r]
  simp

/-- Cyclic arc polynomial `x^{m₂} + x^{m₂ + 1} + ⋯ + x^{m₁}` in `CyclicPolyRing m`. -/
noncomputable def cyclicArcPoly (m : ℕ) (m₂ m₁ : Fin (2 * m + 1)) : CyclicPolyRing m :=
  ∑ t ∈ Finset.range ((m₁ - m₂).val + 1), xMonomial m (m₂.val + t)

theorem polyCoeff_cyclicArcPoly (m : ℕ) (m₂ m₁ r : Fin (2 * m + 1)) :
    polyCoeff m (cyclicArcPoly m m₂ m₁) r =
      if (r - m₂).val ≤ (m₁ - m₂).val then 1 else 0 := by
  rw [cyclicArcPoly, polyCoeff_sum]
  simp only [polyCoeff_xMonomial]
  have hcongr :
      (∑ t ∈ Finset.range ((m₁ - m₂).val + 1),
        if r.val = (m₂.val + t) % (2 * m + 1) then (1 : ZMod 2) else 0) =
      ∑ t ∈ Finset.range ((m₁ - m₂).val + 1),
        if t = (r - m₂).val then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : t < 2 * m + 1 :=
      Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) (m₁ - m₂).isLt
    have hmod : (m₂.val + t) % (2 * m + 1) = (m₂ + ⟨t, ht_lt⟩).val := by
      simp [Fin.val_add]
    have hiff : (r.val = (m₂ + ⟨t, ht_lt⟩).val) ↔ (t = (r - m₂).val) := by
      rw [← Fin.ext_iff]
      constructor <;> intro h
      · have hsub : r - m₂ = ⟨t, ht_lt⟩ := sub_eq_of_eq_add' h
        exact (congrArg Fin.val hsub).symm
      · have hsub : ⟨t, ht_lt⟩ = r - m₂ := Fin.ext h
        rw [hsub, add_sub_cancel]
    simp only [hmod, hiff]
  rw [hcongr, Finset.sum_ite_eq' (Finset.range ((m₁ - m₂).val + 1)) (r - m₂).val]
  simp [Finset.mem_range]

private theorem fin_val_one_eq {n : ℕ} [NeZero n] (hn : 1 < n) :
    ((1 : Fin n) : ℕ) = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt hn

private theorem fin_val_two_eq {n : ℕ} [NeZero n] (hn : 2 < n) :
    ((2 : Fin n) : ℕ) = 2 := by
  change 2 % n = 2
  exact Nat.mod_eq_of_lt hn

private theorem fin_one_add_one {n : ℕ} [NeZero n] : (1 + 1 : Fin n) = 2 := by
  ext
  change (1 % n + 1 % n) % n = 2 % n
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

private theorem fin_two_add_one {n : ℕ} [NeZero n] : (2 + 1 : Fin n) = 3 := by
  ext
  change (2 % n + 1 % n) % n = 3 % n
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

private theorem fin_sub_one_sub_one {n : ℕ} [NeZero n] (x : Fin n) :
    (x - 1) - 1 = x - 2 := by
  rw [sub_sub, fin_one_add_one]

private theorem fin_sub_two_sub_one {n : ℕ} [NeZero n] (x : Fin n) :
    (x - 2) - 1 = x - 3 := by
  rw [sub_sub, fin_two_add_one]

private theorem fin_add_one_sub_two {n : ℕ} [NeZero n] (x : Fin n) :
    (x + 1) - 2 = x - 1 := by
  rw [← fin_one_add_one, sub_add_eq_sub_sub, add_sub_cancel_right]

private theorem fin_sub_two_add_one {n : ℕ} [NeZero n] (x : Fin n) :
    (x - 2) + 1 = x - 1 := by
  rw [← fin_one_add_one, sub_add_eq_sub_sub, sub_add_cancel]

private theorem fin_neg_sub_one {n : ℕ} [NeZero n] (x : Fin n) :
    -(x - 1) = -x + 1 := by
  rw [neg_sub, sub_eq_add_neg, add_comm]

private theorem fin_neg_sub_two {n : ℕ} [NeZero n] (x : Fin n) :
    -(x - 2) = -x + 2 := by
  rw [neg_sub, sub_eq_add_neg, add_comm]

private theorem fin_neg_two_add_two {n : ℕ} [NeZero n] :
    -(1 + 1 : Fin n) + 2 = 0 := by
  rw [fin_one_add_one, neg_add_cancel]

private theorem fin_eq_zero_of_neg_add_one {n : ℕ} [NeZero n] {s : Fin n}
    (h : (0 : Fin n) = -(s + 1) + 1) : s = 0 := by
  have hs1 : s + 1 = 1 := by
    calc
      s + 1 = -(-(s + 1)) := (neg_neg (s + 1)).symm
      _ = -(-(s + 1) + 1 - 1) := congrArg (-·) (add_sub_cancel_right (-(s + 1)) 1).symm
      _ = -(0 - 1) := by rw [← h]
      _ = 1 := by rw [zero_sub, neg_neg]
  calc
    s = (s + 1) - 1 := (add_sub_cancel_right s 1).symm
    _ = 1 - 1 := congrArg (· - 1) hs1
    _ = 0 := sub_self 1

private theorem fin_eq_one_of_neg_add_two {n : ℕ} [NeZero n] {s : Fin n}
    (h : (0 : Fin n) = -(s + 1) + 2) : s = 1 := by
  have hs2 : s + 1 = 2 := by
    calc
      s + 1 = -(-(s + 1)) := (neg_neg (s + 1)).symm
      _ = -(-(s + 1) + 2 - 2) := congrArg (-·) (add_sub_cancel_right (-(s + 1)) 2).symm
      _ = -(0 - 2) := by rw [← h]
      _ = 2 := by rw [zero_sub, neg_neg]
  calc
    s = (s + 1) - 1 := (add_sub_cancel_right s 1).symm
    _ = (1 + 1) - 1 := congrArg (· - 1) (hs2.trans fin_one_add_one.symm)
    _ = 1 := add_sub_cancel_right 1 1

/-- On every proper cyclic arc (`(m₁ - m₂).val < 2 * m`), `jetBlackStepPoly m` satisfies the
cyclic interval-shift identity `g_i(x^{m₂} + ⋯ + x^{m₁}) = (x^{m₁+2} + x^{m₁+1}) +
(x^{m₂} + ⋯ + x^{m₁}) + x^{m₂}`. -/
theorem jetBlackStepPoly_cyclicArcPoly (m : ℕ) (m₂ m₁ : Fin (2 * m + 1))
    (harc : (m₁ - m₂).val < 2 * m) :
    jetBlackStepPoly m (cyclicArcPoly m m₂ m₁) =
      (xMonomial m (m₁.val + 2) + xMonomial m (m₁.val + 1)) +
        cyclicArcPoly m m₂ m₁ + xMonomial m m₂.val := by
  apply polyCoeff_injective m
  ext r
  simp only [polyCoeff_add, polyCoeff_jetBlackStepPoly, polyCoeff_cyclicArcPoly,
    polyCoeff_xMonomial]
  set L := (m₁ - m₂).val
  set k := (r - m₂).val
  have hk_lt : k < 2 * m + 1 := (r - m₂).isLt
  have hm_pos : 1 ≤ m := by omega
  have h1_val : ((1 : Fin (2 * m + 1)) : ℕ) = 1 := fin_val_one_eq (by omega)
  have h2_val : ((2 : Fin (2 * m + 1)) : ℕ) = 2 := fin_val_two_eq (by omega)
  have hr0 : (r.val = m₂.val % (2 * m + 1)) ↔ k = 0 := by
    rw [Nat.mod_eq_of_lt m₂.isLt, ← Fin.ext_iff, ← sub_eq_zero, Fin.ext_iff, Fin.val_zero]
  have hr1 : (r.val = (m₁.val + 1) % (2 * m + 1)) ↔ k = L + 1 := by
    have h1 : ((m₁ - m₂) + 1 : Fin (2 * m + 1)).val = L + 1 := by
      rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
    have h2 : ((m₁.val + 1) % (2 * m + 1)) = (m₁ + 1).val := by
      rw [Fin.val_add, h1_val]
    rw [h2, ← Fin.ext_iff, ← h1, Fin.ext_iff]
    constructor <;> intro h
    · have hr_eq : r = m₁ + 1 := Fin.ext h
      have hsub : r - m₂ = (m₁ - m₂) + 1 := by
        rw [hr_eq, add_sub_right_comm]
      exact congrArg Fin.val hsub
    · have hsub : r - m₂ = (m₁ - m₂) + 1 := Fin.ext h
      have hr_eq : r = m₁ + 1 := by
        calc
          r = (r - m₂) + m₂ := (sub_add_cancel r m₂).symm
          _ = ((m₁ - m₂) + 1) + m₂ := by rw [hsub]
          _ = ((m₁ - m₂) + m₂) + 1 := add_right_comm (m₁ - m₂) 1 m₂
          _ = m₁ + 1 := by rw [sub_add_cancel]
      exact congrArg Fin.val hr_eq
  have hr2 : (r.val = (m₁.val + 2) % (2 * m + 1)) ↔ k = (L + 2) % (2 * m + 1) := by
    have h1 : ((m₁ - m₂) + 2 : Fin (2 * m + 1)).val = (L + 2) % (2 * m + 1) := by
      rw [Fin.val_add, h2_val]
    have h2 : ((m₁.val + 2) % (2 * m + 1)) = (m₁ + 2).val := by
      rw [Fin.val_add, h2_val]
    rw [h2, ← Fin.ext_iff, ← h1, Fin.ext_iff]
    constructor <;> intro h
    · have hr_eq : r = m₁ + 2 := Fin.ext h
      have hsub : r - m₂ = (m₁ - m₂) + 2 := by
        rw [hr_eq, add_sub_right_comm]
      exact congrArg Fin.val hsub
    · have hsub : r - m₂ = (m₁ - m₂) + 2 := Fin.ext h
      have hr_eq : r = m₁ + 2 := by
        calc
          r = (r - m₂) + m₂ := (sub_add_cancel r m₂).symm
          _ = ((m₁ - m₂) + 2) + m₂ := by rw [hsub]
          _ = ((m₁ - m₂) + m₂) + 2 := add_right_comm (m₁ - m₂) 2 m₂
          _ = m₁ + 2 := by rw [sub_add_cancel]
      exact congrArg Fin.val hr_eq
  have hsub1 : (r - 1 - m₂).val ≤ L ↔ (1 ≤ k ∧ k ≤ L + 1) := by
    rw [sub_right_comm r 1 m₂]
    by_cases hk0 : k = 0
    · have hrm : r - m₂ = 0 := Fin.ext hk0
      rw [hrm, zero_sub]
      have hlast : ((-1 : Fin (2 * m + 1)) : ℕ) = 2 * m := by
        have hne0 : (1 : Fin (2 * m + 1)) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          rw [h1_val, Fin.val_zero] at hv
          omega
        rw [Fin.val_neg]
        split_ifs with h
        · exact absurd h hne0
        · rw [h1_val]
          omega
      rw [hlast]
      omega
    · have hval : ((r - m₂) - 1 : Fin (2 * m + 1)).val = k - 1 := by
        rw [Fin.val_sub, h1_val]
        have hlt : k - 1 < 2 * m + 1 := by omega
        have hsum : (2 * m + 1 - 1 + k) = (2 * m + 1) + (k - 1) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      rw [hval]
      omega
  have hsub2_0 : k = 0 → ((r - m₂) - 2 : Fin (2 * m + 1)).val = 2 * m - 1 := by
    intro hk0
    have hrm : r - m₂ = 0 := Fin.ext hk0
    have hne0 : (2 : Fin (2 * m + 1)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [h2_val, Fin.val_zero] at hv
      omega
    rw [hrm, zero_sub, Fin.val_neg]
    split_ifs with h
    · exact absurd h hne0
    · rw [h2_val]
      omega
  have hsub2_1 : k = 1 → ((r - m₂) - 2 : Fin (2 * m + 1)).val = 2 * m := by
    intro hk1
    have hrm : r - m₂ = 1 := Fin.ext (hk1.trans h1_val.symm)
    rw [hrm, Fin.val_sub, h2_val, h1_val]
    have hsum : 2 * m + 1 - 2 + 1 = 2 * m := by omega
    rw [hsum, Nat.mod_eq_of_lt (by omega)]
  have hsub2_ge : 2 ≤ k → ((r - m₂) - 2 : Fin (2 * m + 1)).val = k - 2 := by
    intro hk2
    rw [Fin.val_sub, h2_val]
    have hsum : 2 * m + 1 - 2 + k = (2 * m + 1) + (k - 2) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp only [hr0, hr1, hr2, hsub1]
  rw [sub_right_comm r 2 m₂]
  by_cases hL : L < 2 * m - 1
  · have hmod2 : (L + 2) % (2 * m + 1) = L + 2 := Nat.mod_eq_of_lt (by omega)
    have hsub2 : ((r - m₂) - 2 : Fin (2 * m + 1)).val ≤ L ↔ (2 ≤ k ∧ k ≤ L + 2) := by
      by_cases hk0 : k = 0
      · rw [hsub2_0 hk0]
        omega
      · by_cases hk1 : k = 1
        · rw [hsub2_1 hk1]
          omega
        · rw [hsub2_ge (by omega)]
          omega
    simp only [hmod2, hsub2]
    split_ifs <;> first | decide | omega
  · have hL_eq : L = 2 * m - 1 := by omega
    have hmod2 : (L + 2) % (2 * m + 1) = 0 := by
      have hsum : L + 2 = 2 * m + 1 := by omega
      rw [hsum, Nat.mod_self]
    have hsub2 : ((r - m₂) - 2 : Fin (2 * m + 1)).val ≤ L ↔
        (k = 0 ∨ (2 ≤ k ∧ k ≤ 2 * m)) := by
      by_cases hk0 : k = 0
      · rw [hsub2_0 hk0]
        omega
      · by_cases hk1 : k = 1
        · rw [hsub2_1 hk1]
          omega
        · rw [hsub2_ge (by omega)]
          omega
    simp only [hmod2, hsub2]
    split_ifs <;> first | decide | omega

/-- Tropical row-vector right-multiplication `u ⊗ A` over `MaxPlus`. -/
noncomputable def rowMulMat {m : ℕ} (u : Fin (2 * m + 1) → MaxPlus)
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) :
    Fin (2 * m + 1) → MaxPlus :=
  fun j ↦ ∑ l : Fin (2 * m + 1), u l * A l j

@[simp, grind =]
theorem rowMulMat_apply {m : ℕ} (u : Fin (2 * m + 1) → MaxPlus)
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) (j : Fin (2 * m + 1)) :
    rowMulMat u A j = ∑ l : Fin (2 * m + 1), u l * A l j :=
  rfl

private theorem rowMulMat_ne_zero_iff {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (u : Fin (2 * m + 1) → MaxPlus) (j : Fin (2 * m + 1)) :
    rowMulMat u A j ≠ 0 ↔ u (j + 1) ≠ 0 ∨ u (j + 2) ≠ 0 := by
  rw [rowMulMat_apply]
  have hne : j + 1 ≠ j + 2 := fin_add_one_ne_add_two hm j
  have hsum : (∑ l : Fin (2 * m + 1), u l * A l j) =
      u (j + 1) * A (j + 1) j + u (j + 2) * A (j + 2) j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j + 1))]
    have hmem2 : j + 2 ∈ Finset.univ.erase (j + 1) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2, ← add_assoc]
    have hrest : ∑ l ∈ (Finset.univ.erase (j + 1)).erase (j + 2), u l * A l j = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      rw [((isHonestMatrix_def A).mp hA).2.2 l j hl.2.1 hl.1, mul_zero]
    rw [hrest, add_zero]
  rw [hsum, maxPlus_add_ne_zero_iff]
  obtain ⟨r₁, _, hr₁⟩ := ((isHonestMatrix_def A).mp hA).1 j
  obtain ⟨r₂, _, hr₂⟩ := ((isHonestMatrix_def A).mp hA).2.1 j
  have hA1 : A (j + 1) j ≠ 0 := hr₁ ▸ maxPlusOfReal_ne_zero r₁
  have hA2 : A (j + 2) j ≠ 0 := hr₂ ▸ maxPlusOfReal_ne_zero r₂
  simp [hA1, hA2]

/-- Oshida's Jet Black semiconjugacy: for `2 ≤ m` and any honest matrix `A`, `jetBlackPolyMap m`
intertwines tropical right multiplication `rowMulMat · A` with `jetBlackStepPoly m` on all
vectors `u`. -/
theorem theorem_ojbt_1997_commute {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (u : Fin (2 * m + 1) → MaxPlus) :
    jetBlackPolyMap m (rowMulMat u A) = jetBlackStepPoly m (jetBlackPolyMap m u) := by
  apply polyCoeff_injective m
  ext r
  rw [polyCoeff_jetBlackPolyMap, polyCoeff_jetBlackStepPoly,
    polyCoeff_jetBlackPolyMap, polyCoeff_jetBlackPolyMap,
    fin_neg_sub_one r, fin_neg_sub_two r]
  by_cases hu1 : u (-r + 1) = 0 <;> by_cases hu2 : u (-r + 2) = 0
  · have hmul : rowMulMat u A (-r) = 0 := by
      by_contra hne
      change rowMulMat u A (-r) ≠ 0 at hne
      rcases (rowMulMat_ne_zero_iff hm hA u (-r)).mp hne with h | h
      · exact h hu1
      · exact h hu2
    rw [hmul, hu1, hu2, maxPlusExist_zero]
    decide
  · have hmul : rowMulMat u A (-r) ≠ 0 :=
      (rowMulMat_ne_zero_iff hm hA u (-r)).mpr (Or.inr hu2)
    rw [maxPlusExist_of_ne_zero hmul, hu1, maxPlusExist_zero, maxPlusExist_of_ne_zero hu2]
    decide
  · have hmul : rowMulMat u A (-r) ≠ 0 :=
      (rowMulMat_ne_zero_iff hm hA u (-r)).mpr (Or.inl hu1)
    rw [maxPlusExist_of_ne_zero hmul, maxPlusExist_of_ne_zero hu1, hu2, maxPlusExist_zero]
    decide
  · have hmul : rowMulMat u A (-r) ≠ 0 :=
      (rowMulMat_ne_zero_iff hm hA u (-r)).mpr (Or.inl hu1)
    rw [maxPlusExist_of_ne_zero hmul, maxPlusExist_of_ne_zero hu1, maxPlusExist_of_ne_zero hu2]
    decide

/-- Iterating tropical row-vector right multiplication `k` times from `firstRowVec A` yields the
first row of `A ^ (k + 1)`. -/
theorem rowMulMat_iterate_firstRowVec {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) (k : ℕ) :
    (fun u ↦ rowMulMat u A)^[k] (firstRowVec A) = fun j ↦ (A ^ (k + 1)) 0 j := by
  induction k with
  | zero =>
    ext j
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext j
    rw [rowMulMat_apply, ← Matrix.mul_apply, ← pow_succ]

/-- Iterated semiconjugacy between `rowMulMat · A` and `jetBlackStepPoly m`. -/
theorem jetBlackPolyMap_iterate_rowMulMat {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (k : ℕ) (u : Fin (2 * m + 1) → MaxPlus) :
    jetBlackPolyMap m ((fun v ↦ rowMulMat v A)^[k] u) =
      (jetBlackStepPoly m)^[k] (jetBlackPolyMap m u) :=
  (Function.Semiconj.iterate_right (theorem_ojbt_1997_commute hm hA) k) u

/-- Oshida's Jet Black iteration theorem: starting from `e = firstRowVec A`, `m` steps of
`rowMulMat · A` from `(· ⊗ A)^[m - 1] e` commute with `(jetBlackStepPoly m)^[m]`, reach the full
`2 * m + 1`-term polynomial `∑ i ∈ Finset.Icc 1 (2 * m + 1), xMonomial m i`, and produce the
first row of `A ^ (2 * m)`. -/
theorem theorem_ojbt_1997_iterate {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    let e := firstRowVec A
    jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[m] ((fun u ↦ rowMulMat u A)^[m - 1] e)) =
      (jetBlackStepPoly m)^[m] (jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[m - 1] e)) ∧
    jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[m] ((fun u ↦ rowMulMat u A)^[m - 1] e)) =
      ∑ i ∈ Finset.Icc 1 (2 * m + 1), xMonomial m i ∧
    (jetBlackStepPoly m)^[m] (jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[m - 1] e)) =
      ∑ i ∈ Finset.Icc 1 (2 * m + 1), xMonomial m i ∧
    (fun u ↦ rowMulMat u A)^[2 * m - 1] e = fun j ↦ (A ^ (2 * m)) 0 j := by
  intro e
  have hcomm :
      jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[m] ((fun u ↦ rowMulMat u A)^[m - 1] e)) =
        (jetBlackStepPoly m)^[m] (jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[m - 1] e)) :=
    jetBlackPolyMap_iterate_rowMulMat hm hA m ((fun u ↦ rowMulMat u A)^[m - 1] e)
  have hpow : (fun u ↦ rowMulMat u A)^[2 * m - 1] e = fun j ↦ (A ^ (2 * m)) 0 j := by
    have hadd : (2 * m - 1) + 1 = 2 * m := by omega
    rw [rowMulMat_iterate_firstRowVec A (2 * m - 1), hadd]
  have hiter_eq :
      (fun u ↦ rowMulMat u A)^[m] ((fun u ↦ rowMulMat u A)^[m - 1] e) =
        (fun u ↦ rowMulMat u A)^[2 * m - 1] e := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  have hfull :
      jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[m] ((fun u ↦ rowMulMat u A)^[m - 1] e)) =
        ∑ i ∈ Finset.Icc 1 (2 * m + 1), xMonomial m i := by
    rw [hiter_eq, hpow, jetBlackPolyMap]
    have hones : ∀ j : Fin (2 * m + 1),
        ((maxPlusExist ((A ^ (2 * m)) 0 j)).val : CyclicPolyRing m) *
          xMonomial m (2 * m + 1 - j.val) = xMonomial m (2 * m + 1 - j.val) := by
      intro j
      rw [maxPlusExist_of_ne_zero (pow_two_mul_ne_zero hm hA 0 j), ZMod.val_one,
        Nat.cast_one, one_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hones j]
    refine Finset.sum_bij (fun j _ ↦ 2 * m + 1 - j.val)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun b hb ↦ ⟨⟨2 * m + 1 - b, by rw [Finset.mem_Icc] at hb; omega⟩,
        Finset.mem_univ _, by dsimp; rw [Finset.mem_Icc] at hb; omega⟩)
      (fun _ _ ↦ rfl)
  exact ⟨hcomm, hfull, hcomm.symm.trans hfull, hpow⟩

/-! ### One-dimensional cyclic cellular automaton `H_{245}` -/

/-- State space `CA(t)` of the cyclic cellular automaton of length `2 * m + 1` over `ZMod 2`. -/
abbrev CAState (m : ℕ) : Type :=
  Fin (2 * m + 1) → ZMod 2

/-- Embed a cyclic polynomial `p` in `CyclicPolyRing m` into `CAState m` via the coefficients of
`x ^ 1, x ^ 2, …, x ^ (2 * m + 1)` (with `x ^ (2 * m + 1) = x ^ 0`). -/
noncomputable def jetBlackCAEmbed (m : ℕ) (p : CyclicPolyRing m) : CAState m :=
  fun j ↦ polyCoeff m p (j + 1)

@[simp, grind =]
theorem jetBlackCAEmbed_apply (m : ℕ) (p : CyclicPolyRing m) (j : Fin (2 * m + 1)) :
    jetBlackCAEmbed m p j = polyCoeff m p (j + 1) :=
  rfl

theorem jetBlackCAEmbed_apply_natCast (m : ℕ) (p : CyclicPolyRing m) (j : Fin (2 * m + 1)) :
    jetBlackCAEmbed m p j =
      polyCoeff m p ⟨(j.val + 1) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  apply congrArg (polyCoeff m p)
  ext
  simp [Fin.val_add]

/-- Canonical bijection between `CyclicPolyRing m` and `CAState m`. -/
noncomputable def jetBlackCAEquiv (m : ℕ) : CyclicPolyRing m ≃ CAState m where
  toFun := jetBlackCAEmbed m
  invFun Λ := ∑ j : Fin (2 * m + 1), ((Λ j).val : CyclicPolyRing m) * xMonomial m (j.val + 1)
  left_inv p := by
    apply polyCoeff_injective m
    ext r
    rw [polyCoeff_sum]
    simp only [polyCoeff_zmod_mul, polyCoeff_xMonomial]
    have hcongr :
        (∑ j : Fin (2 * m + 1),
          jetBlackCAEmbed m p j * (if r.val = (j.val + 1) % (2 * m + 1) then 1 else 0)) =
        ∑ j : Fin (2 * m + 1),
          jetBlackCAEmbed m p j * (if j = r - 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmod : (j.val + 1) % (2 * m + 1) = (j + 1).val := by simp [Fin.val_add]
      have hiff : (r.val = (j + 1).val) ↔ (j = r - 1) := by
        rw [← Fin.ext_iff, eq_sub_iff_add_eq, eq_comm]
      simp only [hmod, hiff]
    rw [hcongr]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (r - 1) (jetBlackCAEmbed m p)]
    simp
  right_inv Λ := by
    ext k
    rw [jetBlackCAEmbed_apply, polyCoeff_sum]
    simp only [polyCoeff_zmod_mul, polyCoeff_xMonomial]
    have hcongr :
        (∑ j : Fin (2 * m + 1),
          Λ j * (if (k + 1).val = (j.val + 1) % (2 * m + 1) then 1 else 0)) =
        ∑ j : Fin (2 * m + 1),
          Λ j * (if j = k then 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmod : (j.val + 1) % (2 * m + 1) = (j + 1).val := by simp [Fin.val_add]
      have hiff : ((k + 1).val = (j + 1).val) ↔ (j = k) := by
        rw [← Fin.ext_iff, add_right_cancel_iff, eq_comm]
      simp only [hmod, hiff]
    rw [hcongr]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k Λ]
    simp

theorem jetBlackCAEmbed_bijective (m : ℕ) : Function.Bijective (jetBlackCAEmbed m) :=
  (jetBlackCAEquiv m).bijective

/-- Cyclic bottom-endpoint shortening map `S` on `CAState m`, flipping each cell `j` where
`Λ j = 1` and `Λ (j - 1) = 0`. -/
def caShorten (m : ℕ) (Λ : CAState m) : CAState m :=
  fun j ↦ Λ j * Λ (j - 1)

@[simp, grind =]
theorem caShorten_apply (m : ℕ) (Λ : CAState m) (j : Fin (2 * m + 1)) :
    caShorten m Λ j = Λ j * Λ (j - 1) :=
  rfl

theorem caShorten_eq_ite (m : ℕ) (Λ : CAState m) (j : Fin (2 * m + 1)) :
    caShorten m Λ j = if Λ j = 1 ∧ Λ (j - 1) = 0 then Λ j + 1 else Λ j := by
  rw [caShorten_apply]
  generalize ha : Λ j = a
  generalize hb : Λ (j - 1) = b
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl <;>
    decide

/-- Cyclic top-endpoint lengthening map `L` on `CAState m`, flipping `j + 1` and `j + 2`
whenever `Λ j = 1` and `Λ (j + 1) = 0`. -/
def caLengthen (m : ℕ) (Λ : CAState m) : CAState m :=
  fun j ↦ Λ j + Λ (j - 1) * (1 + Λ j) + Λ (j - 2) * (1 + Λ (j - 1))

@[simp, grind =]
theorem caLengthen_apply (m : ℕ) (Λ : CAState m) (j : Fin (2 * m + 1)) :
    caLengthen m Λ j = Λ j + Λ (j - 1) * (1 + Λ j) + Λ (j - 2) * (1 + Λ (j - 1)) :=
  rfl

theorem caLengthen_eq_ite (m : ℕ) (Λ : CAState m) (j : Fin (2 * m + 1)) :
    caLengthen m Λ j =
      if (Λ (j - 1) = 1 ∧ Λ j = 0) ∨ (Λ (j - 2) = 1 ∧ Λ (j - 1) = 0) then Λ j + 1 else Λ j := by
  rw [caLengthen_apply]
  generalize ha : Λ j = a
  generalize hb : Λ (j - 1) = b
  generalize hc : Λ (j - 2) = c
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;>
    decide

/-- Oshida cellular automaton rule `H_{245} = L ∘ S` on `CAState m`. -/
def oshidaRuleCA (m : ℕ) : CAState m → CAState m :=
  caLengthen m ∘ caShorten m

@[simp, grind =]
theorem oshidaRuleCA_apply (m : ℕ) (Λ : CAState m) :
    oshidaRuleCA m Λ = caLengthen m (caShorten m Λ) :=
  rfl

/-- A cyclic binary state `Λ : CAState m` has no isolated `1`s when every cell equal to `1` has
at least one neighbor equal to `1`. -/
def HasNoIsolatedOnes {m : ℕ} (Λ : CAState m) : Prop :=
  ∀ j : Fin (2 * m + 1), Λ j = 1 → Λ (j - 1) = 1 ∨ Λ (j + 1) = 1

theorem oshidaRuleCA_eq_jetBlackStepPoly {m : ℕ} (p : CyclicPolyRing m)
    (hp : HasNoIsolatedOnes (jetBlackCAEmbed m p)) :
    oshidaRuleCA m (jetBlackCAEmbed m p) = jetBlackCAEmbed m (jetBlackStepPoly m p) := by
  ext j
  set Λ := jetBlackCAEmbed m p
  have hno1 : Λ (j - 1) = 1 → Λ (j - 2) = 1 ∨ Λ j = 1 := by
    have h := hp (j - 1)
    rwa [fin_sub_one_sub_one j, sub_add_cancel] at h
  have hno2 : Λ (j - 2) = 1 → Λ (j - 3) = 1 ∨ Λ (j - 1) = 1 := by
    have h := hp (j - 2)
    rwa [fin_sub_two_sub_one j, fin_sub_two_add_one j] at h
  have hlhs : oshidaRuleCA m Λ j =
      Λ j * Λ (j - 1) + Λ (j - 1) * Λ (j - 2) * (1 + Λ j * Λ (j - 1)) +
        Λ (j - 2) * Λ (j - 3) * (1 + Λ (j - 1) * Λ (j - 2)) := by
    simp only [oshidaRuleCA_apply, caLengthen_apply, caShorten_apply,
      fin_sub_one_sub_one j, fin_sub_two_sub_one j]
  have hrhs : jetBlackCAEmbed m (jetBlackStepPoly m p) j =
      Λ (j - 1) + Λ (j - 2) + Λ (j - 1) * Λ (j - 2) := by
    rw [jetBlackCAEmbed_apply, polyCoeff_jetBlackStepPoly,
      add_sub_cancel_right, fin_add_one_sub_two j]
    dsimp [Λ]
    rw [sub_add_cancel, fin_sub_two_add_one j]
  rw [hlhs, hrhs]
  generalize ha : Λ (j - 3) = a
  generalize hb : Λ (j - 2) = b
  generalize hc : Λ (j - 1) = c
  generalize hd : Λ j = d
  rw [hb, hc, hd] at hno1
  rw [ha, hb, hc] at hno2
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;>
    rcases zmod_two_cases d with rfl | rfl <;>
    first | decide | exact absurd hno1 (by decide) | exact absurd hno2 (by decide)

theorem hasNoIsolatedOnes_jetBlackStepPoly {m : ℕ} (p : CyclicPolyRing m) :
    HasNoIsolatedOnes (jetBlackCAEmbed m (jetBlackStepPoly m p)) := by
  intro j hj
  rw [jetBlackCAEmbed_apply, polyCoeff_jetBlackStepPoly,
    add_sub_cancel_right, fin_add_one_sub_two j] at hj
  by_cases hcj : polyCoeff m p j = 1
  · right
    rw [jetBlackCAEmbed_apply, polyCoeff_jetBlackStepPoly, add_sub_cancel_right (j + 1) 1,
      add_assoc j 1 1, fin_one_add_one, add_sub_cancel_right j 2, hcj]
    generalize hx : polyCoeff m p (j + 1) = x
    rcases zmod_two_cases x with rfl | rfl <;> decide
  · have hcjm1 : polyCoeff m p (j - 1) = 1 := by
      generalize hx : polyCoeff m p j = x
      generalize hy : polyCoeff m p (j - 1) = y
      rw [hx] at hcj
      rw [hx, hy] at hj
      rcases zmod_two_cases x with rfl | rfl <;>
        rcases zmod_two_cases y with rfl | rfl <;>
        first | rfl | exact absurd hj (by decide) | exact absurd rfl hcj
    left
    rw [jetBlackCAEmbed_apply, polyCoeff_jetBlackStepPoly, sub_add_cancel j 1, hcjm1]
    generalize hy : polyCoeff m p (j - 2) = y
    rcases zmod_two_cases y with rfl | rfl <;> decide

theorem oshidaRuleCA_iterate_eq {m : ℕ} (p : CyclicPolyRing m)
    (hp : HasNoIsolatedOnes (jetBlackCAEmbed m p)) (k : ℕ) :
    (oshidaRuleCA m)^[k] (jetBlackCAEmbed m p) =
      jetBlackCAEmbed m ((jetBlackStepPoly m)^[k] p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, oshidaRuleCA_eq_jetBlackStepPoly p hp,
      ih (jetBlackStepPoly m p) (hasNoIsolatedOnes_jetBlackStepPoly p),
      ← Function.iterate_succ_apply]

private theorem hasNoIsolatedOnes_firstRowVec {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    HasNoIsolatedOnes (jetBlackCAEmbed m (jetBlackPolyMap m (firstRowVec A))) := by
  have hval : ∀ s : Fin (2 * m + 1),
      jetBlackCAEmbed m (jetBlackPolyMap m (firstRowVec A)) s =
        if s = 0 ∨ s = 1 then 1 else 0 := by
    intro s
    rw [jetBlackCAEmbed_apply, polyCoeff_jetBlackPolyMap, firstRowVec_apply]
    have h01 : (0 : Fin (2 * m + 1)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_zero, fin_val_one_eq (by omega)] at hv
      omega
    by_cases hs0 : s = 0
    · subst hs0
      have hidx : (0 : Fin (2 * m + 1)) = -(0 + 1) + 1 := by simp
      obtain ⟨r, _, hr⟩ := ((isHonestMatrix_def A).mp hA).1 (-(0 + 1))
      rw [← hidx] at hr
      rw [hr, maxPlusExist_of_ne_zero (maxPlusOfReal_ne_zero r)]
      simp
    · by_cases hs1 : s = 1
      · subst hs1
        have hidx : (0 : Fin (2 * m + 1)) = -(1 + 1) + 2 :=
          (fin_neg_two_add_two (n := 2 * m + 1)).symm
        obtain ⟨r, _, hr⟩ := ((isHonestMatrix_def A).mp hA).2.1 (-(1 + 1))
        rw [← hidx] at hr
        rw [hr, maxPlusExist_of_ne_zero (maxPlusOfReal_ne_zero r)]
        simp
      · have hn1 : (0 : Fin (2 * m + 1)) ≠ -(s + 1) + 1 :=
          fun h ↦ hs0 (fin_eq_zero_of_neg_add_one h)
        have hn2 : (0 : Fin (2 * m + 1)) ≠ -(s + 1) + 2 :=
          fun h ↦ hs1 (fin_eq_one_of_neg_add_two h)
        rw [((isHonestMatrix_def A).mp hA).2.2 0 (-(s + 1)) hn1 hn2, maxPlusExist_zero]
        simp [hs0, hs1]
  intro j hj
  rw [hval j] at hj
  have hj01 : j = 0 ∨ j = 1 := by
    by_contra hno
    simp [hno] at hj
  rcases hj01 with rfl | rfl
  · right
    rw [hval (0 + 1)]
    simp
  · left
    rw [hval (1 - 1)]
    simp

/-- Cyclic Oshida-rule theorem: for `2 ≤ m` and any honest matrix `A`, evolving `h'(h(e))` under
`2 * m - 1` steps of `oshidaRuleCA m` agrees with `h' ∘ h` applied to `(· ⊗ A)^[2 * m - 1] e`,
and both equal the all-ones state `fun _ ↦ 1`. -/
theorem theorem_oshidaRule_cyclic {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    let e := firstRowVec A
    jetBlackCAEmbed m (jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[2 * m - 1] e)) =
      (oshidaRuleCA m)^[2 * m - 1] (jetBlackCAEmbed m (jetBlackPolyMap m e)) ∧
    jetBlackCAEmbed m (jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[2 * m - 1] e)) =
      (fun _ ↦ 1) ∧
    (oshidaRuleCA m)^[2 * m - 1] (jetBlackCAEmbed m (jetBlackPolyMap m e)) =
      (fun _ ↦ 1) := by
  intro e
  have h1 :
      jetBlackCAEmbed m (jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[2 * m - 1] e)) =
        (oshidaRuleCA m)^[2 * m - 1] (jetBlackCAEmbed m (jetBlackPolyMap m e)) := by
    rw [jetBlackPolyMap_iterate_rowMulMat hm hA (2 * m - 1) e,
      oshidaRuleCA_iterate_eq _ (hasNoIsolatedOnes_firstRowVec hm hA) (2 * m - 1)]
  have h2 :
      jetBlackCAEmbed m (jetBlackPolyMap m ((fun u ↦ rowMulMat u A)^[2 * m - 1] e)) =
        (fun _ ↦ 1) := by
    ext j
    have hpow : (fun u ↦ rowMulMat u A)^[2 * m - 1] e = fun s ↦ (A ^ (2 * m)) 0 s := by
      have hadd : (2 * m - 1) + 1 = 2 * m := by omega
      rw [rowMulMat_iterate_firstRowVec A (2 * m - 1), hadd]
    rw [hpow, jetBlackCAEmbed_apply, polyCoeff_jetBlackPolyMap]
    exact maxPlusExist_of_ne_zero (pow_two_mul_ne_zero hm hA 0 (-(j + 1)))
  exact ⟨h1, h2, h1.symm.trans h2⟩

/-- Disproof of the Oshida-Rule initial-value uniqueness conjecture: for every `2 ≤ m` and every
honest matrix `A`, there exists `u ≠ firstRowVec A` whose `2 * m - 1`-step tropical evolution
matches `2 * m - 1` steps of `oshidaRuleCA m` applied to `h'(h(u))`. -/
theorem not_initialValueProblem_oshidaRule {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    ∃ u : Fin (2 * m + 1) → MaxPlus, u ≠ firstRowVec A ∧
      jetBlackCAEmbed m (jetBlackPolyMap m ((fun v ↦ rowMulMat v A)^[2 * m - 1] u)) =
        (oshidaRuleCA m)^[2 * m - 1] (jetBlackCAEmbed m (jetBlackPolyMap m u)) := by
  let u : Fin (2 * m + 1) → MaxPlus := fun j ↦ firstRowVec A j * maxPlusOfReal 1
  refine ⟨u, ?_, ?_⟩
  · intro heq
    let j₀ : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
    have hj0_add : j₀ + 1 = 0 := by
      ext
      change (2 * m + ((1 : Fin (2 * m + 1)) : ℕ)) % (2 * m + 1) = 0
      rw [fin_val_one_eq (by omega), Nat.mod_self]
    obtain ⟨r, _, hr⟩ := ((isHonestMatrix_def A).mp hA).1 j₀
    rw [hj0_add] at hr
    have hu0 : firstRowVec A j₀ * maxPlusOfReal 1 = firstRowVec A j₀ := congrFun heq j₀
    rw [firstRowVec_apply, hr, ← maxPlusOfReal_add, maxPlusOfReal_inj] at hu0
    linarith
  · have hpoly : jetBlackPolyMap m u = jetBlackPolyMap m (firstRowVec A) := by
      apply polyCoeff_injective m
      ext r
      rw [polyCoeff_jetBlackPolyMap, polyCoeff_jetBlackPolyMap]
      change maxPlusExist (firstRowVec A (-r) * maxPlusOfReal 1) =
        maxPlusExist (firstRowVec A (-r))
      by_cases h0 : firstRowVec A (-r) = 0
      · rw [h0, zero_mul]
      · have hne : firstRowVec A (-r) * maxPlusOfReal 1 ≠ 0 :=
          mul_ne_zero h0 (maxPlusOfReal_ne_zero 1)
        rw [maxPlusExist_of_ne_zero hne, maxPlusExist_of_ne_zero h0]
    rw [jetBlackPolyMap_iterate_rowMulMat hm hA (2 * m - 1) u, hpoly,
      oshidaRuleCA_iterate_eq _ (hasNoIsolatedOnes_firstRowVec hm hA) (2 * m - 1)]

/-! ### Concrete intended-domain non-vacuity checks (`m = 2` and `m = 3`) -/

/-- Concrete `5 × 5` (`m = 2`) honest matrix witness with `+1`-step weight `1` and `-1` on the
second cyclic subdiagonal. -/
noncomputable def exampleHonest2 : Matrix (Fin 5) (Fin 5) MaxPlus :=
  honestMatrixOfWeights 2 (fun _ ↦ 1) (fun _ ↦ -1)

/-- The concrete `5 × 5` matrix `exampleHonest2` is an honest matrix. -/
theorem isHonestMatrix_exampleHonest2 : IsHonestMatrix (m := 2) exampleHonest2 :=
  isHonestMatrix_ofWeights (by omega) (fun _ ↦ zero_lt_one) (fun _ ↦ neg_one_lt_zero)

/-- Non-vacuity check for `m = 2`: `exampleHonest2` is `4`-perfect, satisfies the Jet Black
iteration identity and cyclic Oshida-rule correspondence, and witnesses the failure of initial-value
uniqueness. -/
theorem nonvacuity_m_eq_two :
    IsPerfect exampleHonest2 4 ∧
    jetBlackPolyMap 2
        ((fun u ↦ rowMulMat (m := 2) u exampleHonest2)^[3]
          (firstRowVec (m := 2) exampleHonest2)) =
      ∑ i ∈ Finset.Icc 1 5, xMonomial 2 i ∧
    (oshidaRuleCA 2)^[3]
        (jetBlackCAEmbed 2 (jetBlackPolyMap 2 (firstRowVec (m := 2) exampleHonest2))) =
      (fun _ ↦ 1) ∧
    ∃ u : Fin 5 → MaxPlus, u ≠ firstRowVec (m := 2) exampleHonest2 ∧
      jetBlackCAEmbed 2
          (jetBlackPolyMap 2 ((fun v ↦ rowMulMat (m := 2) v exampleHonest2)^[3] u)) =
        (oshidaRuleCA 2)^[3] (jetBlackCAEmbed 2 (jetBlackPolyMap 2 u)) := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  have hA := isHonestMatrix_exampleHonest2
  refine ⟨theorem_perfectHonest h2 hA, ?_, ?_, not_initialValueProblem_oshidaRule h2 hA⟩
  · have hit := (theorem_ojbt_1997_iterate h2 hA).2.1
    simpa [← Function.iterate_add_apply] using hit
  · exact (theorem_oshidaRule_cyclic h2 hA).2.2

/-- Concrete `7 × 7` (`m = 3`) honest matrix witness with non-constant positive and negative
weights. -/
noncomputable def exampleHonest3 : Matrix (Fin 7) (Fin 7) MaxPlus :=
  honestMatrixOfWeights 3 (fun j ↦ (j.val : ℝ) + 1) (fun j ↦ -((j.val : ℝ) + 1))

/-- The concrete `7 × 7` matrix `exampleHonest3` is an honest matrix. -/
theorem isHonestMatrix_exampleHonest3 : IsHonestMatrix (m := 3) exampleHonest3 :=
  isHonestMatrix_ofWeights (by omega)
    (fun j ↦ by positivity)
    (fun j ↦ neg_lt_zero.mpr (by positivity))

/-- Non-vacuity check for `m = 3`: `exampleHonest3` is `6`-perfect, satisfies the Jet Black
iteration identity and cyclic Oshida-rule correspondence, and witnesses the failure of initial-value
uniqueness. -/
theorem nonvacuity_m_eq_three :
    IsPerfect exampleHonest3 6 ∧
    jetBlackPolyMap 3
        ((fun u ↦ rowMulMat (m := 3) u exampleHonest3)^[5]
          (firstRowVec (m := 3) exampleHonest3)) =
      ∑ i ∈ Finset.Icc 1 7, xMonomial 3 i ∧
    (oshidaRuleCA 3)^[5]
        (jetBlackCAEmbed 3 (jetBlackPolyMap 3 (firstRowVec (m := 3) exampleHonest3))) =
      (fun _ ↦ 1) ∧
    ∃ u : Fin 7 → MaxPlus, u ≠ firstRowVec (m := 3) exampleHonest3 ∧
      jetBlackCAEmbed 3
          (jetBlackPolyMap 3 ((fun v ↦ rowMulMat (m := 3) v exampleHonest3)^[5] u)) =
        (oshidaRuleCA 3)^[5] (jetBlackCAEmbed 3 (jetBlackPolyMap 3 u)) := by
  have h3 : (2 : ℕ) ≤ 3 := by omega
  have hA := isHonestMatrix_exampleHonest3
  refine ⟨theorem_perfectHonest h3 hA, ?_, ?_, not_initialValueProblem_oshidaRule h3 hA⟩
  · have hit := (theorem_ojbt_1997_iterate h3 hA).2.1
    simpa [← Function.iterate_add_apply] using hit
  · exact (theorem_oshidaRule_cyclic h3 hA).2.2

end Papers.arxiv_2407_10682
