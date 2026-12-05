module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2404_09175.Defs

import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# $\beta$-Expansions of Formal Laurent Series

Core $\beta$-expansion constructions, degree bounds, $T$-adic convergence and uniqueness, and
counterexamples for Section 4 (`\label{beta expansions}`) of Chunlin Wang,
*Expansions in completions of global function fields* (`arXiv:2404.09175v1`). Automaticity
characterizations (`\label{beta expansions}`, Theorem 4.1) and Answers to Questions 1–3 are proved
in `Papers.«arxiv-2404.09175».BetaAutomaticity`.

## Main declarations

* `Papers.«arxiv-2404.09175».evalZToLaurent`,
  `Papers.«arxiv-2404.09175».LaurentSeries.integerPartPoly`,
  `Papers.«arxiv-2404.09175».LaurentSeries.integerPart`,
  `Papers.«arxiv-2404.09175».LaurentSeries.fractPart`,
  `Papers.«arxiv-2404.09175».LaurentSeries.integerPart_add_fractPart`, and
  `Papers.«arxiv-2404.09175».PowerSeries.coeff_zero_fractPart`: polynomial evaluation `z ↦ T⁻¹` and
  integer/fractional part decomposition on `Fq((1/z))`.
* `Papers.«arxiv-2404.09175».PowerSeries.betaMap`,
  `Papers.«arxiv-2404.09175».PowerSeries.coeff_zero_betaMap`, and
  `Papers.«arxiv-2404.09175».PowerSeries.betaDigitPoly`: the $\beta$-transformation `T(x) = {β x}`
  and $\beta$-expansion digit polynomials `a_{n+1} = [β T^n(x)]`.
* `Papers.«arxiv-2404.09175».PowerSeries.natDegree_betaDigitPoly_le`,
  `Papers.«arxiv-2404.09175».PowerSeries.natDegree_betaDigitPoly_lt_of_coeff_zero`,
  `Papers.«arxiv-2404.09175».PowerSeries.natDegree_betaDigitPoly_succ_lt`,
  `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_partialSum_sub`, and
  `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_eq_of_isExpansion`: degree bounds, finite-sum
  remainder identity, and $T$-adic convergence/uniqueness of $\beta$-expansions.
* `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_off_by_one_counterexample` and
  `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_proof_scaling_counterexample`:
  genuine-carrier counterexamples witnessing the index shift and proof-scaling discrepancies in
  Section 4.

## Source correspondence

* `arXiv:2404.09175v1`, Section 4 (`main.tex:387-396`, `417-421`): integer/fractional part
  decomposition, $\beta$-transformation $T$, $\beta$-expansion digits $d_\beta(x)$, degree bounds,
  and $T$-adic expansion identity.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc
open TauCeti

namespace Papers.arxiv_2404_09175

section Helpers

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma order_inv_laurent {Fq : Type*} [Field Fq] {β : LaurentSeries Fq} (hβ : β ≠ 0) :
    β⁻¹.order = -β.order := by
  have h1 : (β * β⁻¹).order = β.order + β⁻¹.order :=
    HahnSeries.order_mul hβ (inv_ne_zero hβ)
  rw [mul_inv_cancel₀ hβ, HahnSeries.order_one] at h1
  omega

end Helpers

section IntegerAndFractionalPart

/-- Evaluation of polynomials in `z` into formal Laurent series `Fq((1/z))`, sending
`Polynomial.X` (`z`) to `T⁻¹ = HahnSeries.single (-1) 1`. -/
noncomputable def evalZToLaurent {Fq : Type*} [Field Fq] : Fq[X] →+* LaurentSeries Fq :=
  Polynomial.eval₂RingHom (algebraMap Fq (LaurentSeries Fq)) (HahnSeries.single (-1) (1 : Fq))

/-- Definitional unfolding of `evalZToLaurent`. -/
theorem evalZToLaurent_def {Fq : Type*} [Field Fq] :
    evalZToLaurent (Fq := Fq) =
      Polynomial.eval₂RingHom (algebraMap Fq (LaurentSeries Fq))
        (HahnSeries.single (-1) (1 : Fq)) := by
  rfl

@[simp] theorem evalZToLaurent_C {Fq : Type*} [Field Fq] (c : Fq) :
    evalZToLaurent (Polynomial.C c) = HahnSeries.single 0 c := by
  simp [evalZToLaurent, HahnSeries.algebraMap_apply', HahnSeries.C_apply]

@[simp] theorem evalZToLaurent_X {Fq : Type*} [Field Fq] :
    evalZToLaurent (Polynomial.X : Fq[X]) = HahnSeries.single (-1) (1 : Fq) := by
  simp [evalZToLaurent]

@[simp] theorem evalZToLaurent_monomial {Fq : Type*} [Field Fq] (k : ℕ) (c : Fq) :
    evalZToLaurent (Polynomial.monomial k c) = HahnSeries.single (-(k : ℤ)) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalZToLaurent_C, evalZToLaurent_X]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, HahnSeries.single_mul_single, mul_one]
    congr 2; push_cast; omega

/-- Coefficients of `evalZToLaurent p` in `Fq((1/z))`. -/
theorem coeff_evalZToLaurent {Fq : Type*} [Field Fq] (p : Fq[X]) (n : ℤ) :
    (evalZToLaurent p).coeff n = if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial k c =>
    rw [evalZToLaurent_monomial, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases hn : n ≤ 0
    · rw [ite_eq_left hn]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) :=
        ⟨(-n).toNat, by rw [Int.toNat_of_nonneg (neg_nonneg.mpr hn), neg_neg]⟩
      simp only [Int.neg_neg, Int.toNat_natCast]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [Ne.symm hkm]
    · rw [ite_eq_right (by omega), ite_eq_right hn]

/-- `evalZToLaurent : Fq[X] →+* LaurentSeries Fq` is injective. -/
theorem evalZToLaurent_injective {Fq : Type*} [Field Fq] :
    Function.Injective (evalZToLaurent (Fq := Fq)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  have hc := congrArg (fun s : LaurentSeries Fq ↦ s.coeff (-(k : ℤ))) hp
  rw [coeff_evalZToLaurent, HahnSeries.coeff_zero] at hc
  simpa using hc

/-- Every polynomial in `z = T⁻¹` is a rational formal Laurent series. -/
theorem isRational_evalZToLaurent {Fq : Type*} [Field Fq] (p : Fq[X]) :
    LaurentSeries.IsRational (evalZToLaurent p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k c => rw [evalZToLaurent_monomial]; exact LaurentSeries.isRational_single _ _

namespace LaurentSeries

/-- The polynomial integer part `[x] ∈ Fq[z]` of a formal Laurent series `x ∈ Fq((1/z))`, whose
`k`-th coefficient is the coefficient of `z^k = T^{-k}` in `x`. -/
noncomputable def integerPartPoly {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) : Fq[X] :=
  ∑ k ∈ Finset.range ((-x.order).toNat + 1), Polynomial.monomial k (x.coeff (-(k : ℤ)))

/-- Definitional unfolding of `LaurentSeries.integerPartPoly`. -/
theorem integerPartPoly_def {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) :
    integerPartPoly x =
      ∑ k ∈ Finset.range ((-x.order).toNat + 1), Polynomial.monomial k (x.coeff (-(k : ℤ))) := by
  rfl

/-- For every `k : ℕ`, the `k`-th coefficient of `integerPartPoly x` is `x.coeff (-k)`. -/
@[simp] theorem coeff_integerPartPoly {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) (k : ℕ) :
    (integerPartPoly x).coeff k = x.coeff (-(k : ℤ)) := by
  dsimp only [integerPartPoly]
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < (-x.order).toNat + 1
  · rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right hbk)
      (fun hm ↦ (hm (Finset.mem_range.mpr hk)).elim), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (by have := Finset.mem_range.mp hb; omega)]
    symm
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- The polynomial degree of `integerPartPoly x` is at most `(-x.order).toNat`. -/
theorem natDegree_integerPartPoly_le {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) :
    (integerPartPoly x).natDegree ≤ (-x.order).toNat := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_integerPartPoly]
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- A formal Laurent series of strictly positive `T`-adic order has zero polynomial integer
part. -/
theorem integerPartPoly_eq_zero_of_pos_order {Fq : Type*} [Field Fq] {x : LaurentSeries Fq}
    (hx : 0 < x.order) : integerPartPoly x = 0 := by
  ext k
  rw [coeff_integerPartPoly, Polynomial.coeff_zero]
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- If `x ≠ 0` has nonpositive `T`-adic order,
`(integerPartPoly x).natDegree = (-x.order).toNat`. -/
theorem natDegree_integerPartPoly_eq {Fq : Type*} [Field Fq] {x : LaurentSeries Fq}
    (hx : x ≠ 0) (hord : x.order ≤ 0) :
    (integerPartPoly x).natDegree = (-x.order).toNat := by
  refine le_antisymm (natDegree_integerPartPoly_le x) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_integerPartPoly, show -(((-x.order).toNat : ℕ) : ℤ) = x.order by omega]
  exact HahnSeries.coeff_order_eq_zero.not.mpr hx

/-- The integer part `[x]` of `x ∈ Fq((1/z))` viewed in `LaurentSeries Fq`. -/
noncomputable def integerPart {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) : LaurentSeries Fq :=
  evalZToLaurent (integerPartPoly x)

/-- Definitional unfolding of `LaurentSeries.integerPart`. -/
theorem integerPart_def {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) :
    integerPart x = evalZToLaurent (integerPartPoly x) := by
  rfl

/-- The `n`-th coefficient of `integerPart x` is `x.coeff n` for `n ≤ 0` and `0` for `n > 0`. -/
@[simp] theorem coeff_integerPart {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) (n : ℤ) :
    (integerPart x).coeff n = if n ≤ 0 then x.coeff n else 0 := by
  dsimp only [integerPart]
  rw [coeff_evalZToLaurent]
  split_ifs with hn
  · rw [coeff_integerPartPoly]
    congr 1; omega
  · rfl

/-- The fractional part `{x} ∈ Fq[[1/z]]` of `x ∈ Fq((1/z))`, with zero constant term. -/
noncomputable def fractPart {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) :
    _root_.PowerSeries Fq :=
  _root_.PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else x.coeff (n : ℤ)

/-- Definitional unfolding of `LaurentSeries.fractPart`. -/
theorem fractPart_def {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) :
    fractPart x = _root_.PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else x.coeff (n : ℤ) := by
  rfl

private lemma coeff_coe_powerSeries_of_neg {Fq : Type*} [Field Fq]
    (f : _root_.PowerSeries Fq) {k : ℤ} (hk : k < 0) :
    (f : LaurentSeries Fq).coeff k = 0 := by
  rcases k with n | n
  · exact absurd (Int.natCast_nonneg n) (not_le.mpr hk)
  · rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range (by rintro ⟨m, hm⟩; exact absurd hm (by simp))

/-- Decomposition `x = [x] + {x}` into integer and fractional parts. -/
theorem integerPart_add_fractPart {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) :
    integerPart x + (fractPart x : LaurentSeries Fq) = x := by
  ext n
  rw [HahnSeries.coeff_add, coeff_integerPart]
  split_ifs with hn
  · rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [coeff_coe_powerSeries_of_neg _ hlt, add_zero]
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, PowerSeries.coeff_coe]; simp [fractPart]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hk0 : k ≠ 0 := by omega
    rw [PowerSeries.coeff_coe]; simp [fractPart, hk0]

end LaurentSeries

end IntegerAndFractionalPart

section BetaTransformation

namespace PowerSeries

/-- The constant term of `LaurentSeries.fractPart x` is always `0`. -/
@[simp] theorem coeff_zero_fractPart {Fq : Type*} [Field Fq] (x : LaurentSeries Fq) :
    _root_.PowerSeries.coeff 0 (LaurentSeries.fractPart x) = 0 := by
  simp [LaurentSeries.fractPart]

/-- The $\beta$-transformation `T(x) = β x - [β x] = {β x}` on `Fq[[1/z]]`. -/
noncomputable def betaMap {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) : _root_.PowerSeries Fq :=
  LaurentSeries.fractPart (β * (x : LaurentSeries Fq))

/-- Definitional unfolding of `PowerSeries.betaMap`. -/
theorem betaMap_def {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) :
    betaMap β x = LaurentSeries.fractPart (β * (x : LaurentSeries Fq)) := by
  rfl

/-- The constant term of `betaMap β x` is always `0`. -/
@[simp] theorem coeff_zero_betaMap {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) :
    _root_.PowerSeries.coeff 0 (betaMap β x) = 0 := by
  exact coeff_zero_fractPart _

/-- The `n`-th (`0`-indexed, corresponding to `a_{n+1}` in 1-based indexing) $\beta$-expansion
digit polynomial `[β T^n(x)] ∈ Fq[z]`. -/
noncomputable def betaDigitPoly {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) (n : ℕ) : Fq[X] :=
  LaurentSeries.integerPartPoly (β * ((betaMap β)^[n] x : LaurentSeries Fq))

/-- Definitional unfolding of `PowerSeries.betaDigitPoly`. -/
theorem betaDigitPoly_def {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) (n : ℕ) :
    betaDigitPoly β x n =
      LaurentSeries.integerPartPoly (β * ((betaMap β)^[n] x : LaurentSeries Fq)) := by
  rfl

/-- Initial (`n = 0`) $\beta$-expansion digit polynomial `a_1 = [β x]`. -/
theorem betaDigitPoly_zero {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) :
    betaDigitPoly β x 0 = LaurentSeries.integerPartPoly (β * (x : LaurentSeries Fq)) := by
  rfl

/-- Shift identity `d_β(x)_{n + 1} = d_β(T(x))_n` for $\beta$-expansion digit polynomials. -/
theorem betaDigitPoly_succ {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) (n : ℕ) :
    betaDigitPoly β x (n + 1) = betaDigitPoly β (betaMap β x) n := by
  simp [betaDigitPoly, Function.iterate_succ_apply]

/-- Counterexample showing why `a_n = [β T^{n-1} x]` (`betaDigitPoly β x (n - 1)`) is required:
for `Fq = ZMod 2`, `β = z`, and `x = 1/z`, `T(x) = 0` so `[β T^n x] = 0` for all `n ≥ 1`, whereas
`betaDigitPoly β x 0 = 1` and `evalZToLaurent (betaDigitPoly β x 0) * β⁻¹ = x`. -/
theorem betaExpansion_off_by_one_counterexample :
    let β : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
    let x : _root_.PowerSeries (ZMod 2) := _root_.PowerSeries.X
    β ≠ 0 ∧ β.order < 0 ∧ betaMap β x = 0 ∧
      (∀ n ≥ 1, LaurentSeries.integerPartPoly
        (β * ((betaMap β)^[n] x : LaurentSeries (ZMod 2))) = 0) ∧
      betaDigitPoly β x 0 = 1 ∧ (∀ n ≥ 1, betaDigitPoly β x n = 0) ∧
      evalZToLaurent (betaDigitPoly β x 0) * β⁻¹ = (x : LaurentSeries (ZMod 2)) := by
  dsimp only
  have hβ_ne : (HahnSeries.single (-1) (1 : ZMod 2) : LaurentSeries (ZMod 2)) ≠ 0 := by simp
  have hβ_ord : (HahnSeries.single (-1) (1 : ZMod 2) : LaurentSeries (ZMod 2)).order < 0 := by
    rw [HahnSeries.order_single one_ne_zero]; omega
  have hmul : (HahnSeries.single (-1) (1 : ZMod 2) : LaurentSeries (ZMod 2)) *
      ((_root_.PowerSeries.X : _root_.PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) = 1 := by
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one]
  have hT1 : betaMap (HahnSeries.single (-1) (1 : ZMod 2)) _root_.PowerSeries.X = 0 := by
    ext n
    rw [betaMap, LaurentSeries.fractPart, hmul, map_zero, _root_.PowerSeries.coeff_mk]
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n),
        show (1 : LaurentSeries (ZMod 2)) = HahnSeries.single 0 1 from
          HahnSeries.single_zero_one.symm, HahnSeries.coeff_single, ite_eq_right (by omega)]
  have hTn : ∀ n ≥ 1,
      (betaMap (HahnSeries.single (-1) (1 : ZMod 2)))^[n] _root_.PowerSeries.X = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    induction m with
    | zero => simpa using hT1
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_add_left 1 m)]
      ext k; simp [betaMap, LaurentSeries.fractPart]
  have ha0 : betaDigitPoly (HahnSeries.single (-1) (1 : ZMod 2)) _root_.PowerSeries.X 0 = 1 := by
    rw [betaDigitPoly, Function.iterate_zero_apply, hmul]
    ext k
    rw [LaurentSeries.coeff_integerPartPoly, show (1 : LaurentSeries (ZMod 2)) =
      HahnSeries.single 0 1 from HahnSeries.single_zero_one.symm, HahnSeries.coeff_single,
      Polynomial.coeff_one]
    cases k with
    | zero => simp
    | succ n => simp; omega
  have han : ∀ n ≥ 1,
      betaDigitPoly (HahnSeries.single (-1) (1 : ZMod 2)) _root_.PowerSeries.X n = 0 := by
    intro n hn
    rw [betaDigitPoly, hTn n hn]
    ext k; simp [LaurentSeries.coeff_integerPartPoly]
  have hsum : evalZToLaurent
      (betaDigitPoly (HahnSeries.single (-1) (1 : ZMod 2)) _root_.PowerSeries.X 0) *
      (HahnSeries.single (-1) (1 : ZMod 2))⁻¹ =
      ((_root_.PowerSeries.X : _root_.PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) := by
    rw [ha0, map_one, one_mul, HahnSeries.ofPowerSeries_X]
    apply mul_left_cancel₀ hβ_ne
    rw [mul_inv_cancel₀ hβ_ne, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one]
  exact ⟨hβ_ne, hβ_ord, hT1, han, ha0, han, hsum⟩

/-- Over `ZMod 2`, for `β = z = HahnSeries.single (-1) 1` of positive degree
`d = (-β.order).toNat = 1` and residue set `Γ = {HahnSeries.single 0 c | c : ZMod 2}`:
(1) at `x = 1`, `betaDigitPoly β 1 0 = Polynomial.X` has degree `d` rather than `< d`; and
(2) at `x = 1/z`, `betaDigitPoly β x 0 = 1` has degree `< d`, yet multiplying by
`1 / z^d = HahnSeries.single 1 1` lands outside `Γ`, whereas multiplying by
`1 / z^{d - 1} = HahnSeries.single 0 1` lands in `Γ`. -/
theorem betaExpansion_proof_scaling_counterexample :
    let β : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
    let Γ : Set (LaurentSeries (ZMod 2)) := {HahnSeries.single 0 c | c : ZMod 2}
    let x : _root_.PowerSeries (ZMod 2) := _root_.PowerSeries.X
    β ≠ 0 ∧ (-β.order).toNat = 1 ∧
      betaDigitPoly β 1 0 = Polynomial.X ∧
      ¬ (betaDigitPoly β 1 0).natDegree < (-β.order).toNat ∧
      (betaDigitPoly β x 0).natDegree < (-β.order).toNat ∧
      evalZToLaurent (betaDigitPoly β x 0) * HahnSeries.single 1 1 ∉ Γ ∧
      evalZToLaurent (betaDigitPoly β x 0) * HahnSeries.single 0 1 ∈ Γ := by
  dsimp only
  let β : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
  have hβ_ne : β ≠ 0 := by simp [β]
  have hβ_ord : β.order = -1 := HahnSeries.order_single one_ne_zero
  have hd : (-β.order).toNat = 1 := by rw [hβ_ord]; rfl
  have ha1_one : betaDigitPoly β 1 0 = Polynomial.X := by
    rw [betaDigitPoly_zero, _root_.PowerSeries.coe_one, mul_one]
    ext k
    rw [LaurentSeries.coeff_integerPartPoly, Polynomial.coeff_X]
    dsimp only [β]
    rw [HahnSeries.coeff_single]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k => simp; omega
  have hdeg_one : ¬ (betaDigitPoly β 1 0).natDegree < (-β.order).toNat := by
    rw [ha1_one, Polynomial.natDegree_X, hd]; omega
  have ha0_x : betaDigitPoly β _root_.PowerSeries.X 0 = 1 :=
    betaExpansion_off_by_one_counterexample.2.2.2.2.1
  have hdeg_x : (betaDigitPoly β _root_.PowerSeries.X 0).natDegree < (-β.order).toNat := by
    rw [ha0_x, Polynomial.natDegree_one, hd]; omega
  have hnot_mem : evalZToLaurent (betaDigitPoly β _root_.PowerSeries.X 0) *
      HahnSeries.single 1 1 ∉ ({HahnSeries.single 0 c | c : ZMod 2} :
        Set (LaurentSeries (ZMod 2))) := by
    rw [ha0_x, map_one, one_mul]
    rintro ⟨c, hc⟩
    have hc1 := congrArg (fun s : LaurentSeries (ZMod 2) ↦ s.coeff 1) hc
    simp at hc1
  have hmem : evalZToLaurent (betaDigitPoly β _root_.PowerSeries.X 0) *
      HahnSeries.single 0 1 ∈ ({HahnSeries.single 0 c | c : ZMod 2} :
        Set (LaurentSeries (ZMod 2))) := by
    rw [ha0_x, map_one, one_mul]
    exact ⟨1, rfl⟩
  exact ⟨hβ_ne, hd, ha1_one, hdeg_one, hdeg_x, hnot_mem, hmem⟩

private lemma order_coe_powerSeries_nonneg {Fq : Type*} [Field Fq]
    (y : _root_.PowerSeries Fq) (hy : (y : LaurentSeries Fq) ≠ 0) :
    0 ≤ (y : LaurentSeries Fq).order := by
  by_contra! hlt
  exact HahnSeries.coeff_order_eq_zero.not.mpr hy
    (LaurentSeries.coeff_coe_powerSeries_of_neg y hlt)

private lemma one_le_order_coe_powerSeries_of_coeff_zero {Fq : Type*} [Field Fq]
    {y : _root_.PowerSeries Fq} (hy0 : _root_.PowerSeries.coeff 0 y = 0)
    (hy : (y : LaurentSeries Fq) ≠ 0) :
    1 ≤ (y : LaurentSeries Fq).order := by
  have h0 : 0 ≤ (y : LaurentSeries Fq).order := order_coe_powerSeries_nonneg y hy
  by_contra! hlt
  have hord0 : (y : LaurentSeries Fq).order = 0 := by omega
  have hc := HahnSeries.coeff_order_eq_zero.not.mpr hy
  rw [hord0, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, PowerSeries.coeff_coe] at hc
  simp [hy0] at hc

/-- Every $\beta$-expansion digit polynomial has degree at most `deg β = (-β.order).toNat`. -/
theorem natDegree_betaDigitPoly_le {Fq : Type*} [Field Fq] (β : LaurentSeries Fq)
    (x : _root_.PowerSeries Fq) (n : ℕ) :
    (betaDigitPoly β x n).natDegree ≤ (-β.order).toNat := by
  dsimp only [betaDigitPoly]
  set y := ((betaMap β)^[n] x : LaurentSeries Fq)
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [LaurentSeries.integerPartPoly]
  rcases eq_or_ne y 0 with hy0 | hy
  · simp [hy0, LaurentSeries.integerPartPoly]
  refine (LaurentSeries.natDegree_integerPartPoly_le (β * y)).trans ?_
  rw [HahnSeries.order_mul hβ hy]
  have hy_ord : 0 ≤ y.order := order_coe_powerSeries_nonneg _ hy
  omega

/-- If `x` has zero constant term, then every $\beta$-expansion digit polynomial of `x` has
degree strictly less than `deg β`. -/
theorem natDegree_betaDigitPoly_lt_of_coeff_zero {Fq : Type*} [Field Fq]
    {β : LaurentSeries Fq} (hβ_ord : β.order < 0)
    {x : _root_.PowerSeries Fq} (hx0 : _root_.PowerSeries.coeff 0 x = 0) (n : ℕ) :
    (betaDigitPoly β x n).natDegree < (-β.order).toNat := by
  have hβ_ne : β ≠ 0 := fun h ↦ by simp [h] at hβ_ord
  have hy_c0 : _root_.PowerSeries.coeff 0 ((betaMap β)^[n] x) = 0 := by
    cases n with
    | zero => simpa using hx0
    | succ n => rw [Function.iterate_succ_apply']; exact coeff_zero_betaMap _ _
  dsimp only [betaDigitPoly]
  set y := ((betaMap β)^[n] x : LaurentSeries Fq)
  rcases eq_or_ne y 0 with hy0 | hy
  · simp [hy0, LaurentSeries.integerPartPoly]; omega
  have hy_ord : 1 ≤ y.order := one_le_order_coe_powerSeries_of_coeff_zero hy_c0 hy
  by_cases hpos : 0 < (β * y).order
  · rw [LaurentSeries.integerPartPoly_eq_zero_of_pos_order hpos, Polynomial.natDegree_zero]; omega
  · refine lt_of_le_of_lt (LaurentSeries.natDegree_integerPartPoly_le (β * y)) ?_
    rw [HahnSeries.order_mul hβ_ne hy] at hpos ⊢; omega

/-- For every `x : PowerSeries Fq` and `n : ℕ`, the `(n + 1)`-st digit polynomial
`betaDigitPoly β x (n + 1)` has degree strictly less than `deg β`. -/
theorem natDegree_betaDigitPoly_succ_lt {Fq : Type*} [Field Fq]
    {β : LaurentSeries Fq} (hβ_ord : β.order < 0) (x : _root_.PowerSeries Fq) (n : ℕ) :
    (betaDigitPoly β x (n + 1)).natDegree < (-β.order).toNat := by
  rw [betaDigitPoly_succ]
  exact natDegree_betaDigitPoly_lt_of_coeff_zero hβ_ord (coeff_zero_betaMap β x) n

/-- Exact finite-sum remainder identity for the $\beta$-expansion of `x : PowerSeries Fq`. -/
theorem betaExpansion_partialSum_sub {Fq : Type*} [Field Fq] {β : LaurentSeries Fq}
    (hβ : β ≠ 0) (x : _root_.PowerSeries Fq) (N : ℕ) :
    (x : LaurentSeries Fq) -
        ∑ n ∈ Finset.range N, evalZToLaurent (betaDigitPoly β x n) * β⁻¹ ^ (n + 1) =
      ((betaMap β)^[N] x : LaurentSeries Fq) * β⁻¹ ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, Function.iterate_succ_apply']
    have hsplit : LaurentSeries.integerPart (β * ((betaMap β)^[N] x : LaurentSeries Fq)) +
        ((betaMap β ((betaMap β)^[N] x) : _root_.PowerSeries Fq) : LaurentSeries Fq) =
          β * ((betaMap β)^[N] x : LaurentSeries Fq) :=
      LaurentSeries.integerPart_add_fractPart _
    have hmul := congrArg (· * β⁻¹ ^ (N + 1)) hsplit
    have hrhs : β * ((betaMap β)^[N] x : LaurentSeries Fq) * β⁻¹ ^ (N + 1) =
        ((betaMap β)^[N] x : LaurentSeries Fq) * β⁻¹ ^ N := by
      rw [pow_succ', ← mul_assoc, mul_comm β, mul_assoc ((betaMap β)^[N] x : LaurentSeries Fq),
        mul_inv_cancel₀ hβ, mul_one]
    rw [add_mul, hrhs] at hmul
    change evalZToLaurent (betaDigitPoly β x N) * β⁻¹ ^ (N + 1) +
      ((betaMap β ((betaMap β)^[N] x) : _root_.PowerSeries Fq) : LaurentSeries Fq) *
        β⁻¹ ^ (N + 1) = ((betaMap β)^[N] x : LaurentSeries Fq) * β⁻¹ ^ N at hmul
    rw [← hmul, add_sub_cancel_left]

/-- Uniqueness / $T$-adic convergence of the $\beta$-expansion of `x : PowerSeries Fq`. -/
theorem betaExpansion_eq_of_isExpansion {Fq : Type*} [Field Fq] {β : LaurentSeries Fq}
    (hβ_ne : β ≠ 0) (hβ_ord : β.order < 0) (x : _root_.PowerSeries Fq)
    {y : LaurentSeries Fq}
    (hy : ∀ N : ℕ, ∀ k < (N : ℤ) * (-β.order),
      (y - ∑ n ∈ Finset.range N,
        evalZToLaurent (betaDigitPoly β x n) * β⁻¹ ^ (n + 1)).coeff k = 0) :
    y = (x : LaurentSeries Fq) := by
  ext k
  let N : ℕ := k.toNat + 1
  have hk_lt : k < (N : ℤ) * (-β.order) := by
    have h1 : (1 : ℤ) ≤ -β.order := by omega
    have hN : k < (N : ℤ) := by dsimp [N]; omega
    nlinarith [show (0 : ℤ) ≤ (N : ℤ) from Nat.cast_nonneg N]
  have hyN := hy N k hk_lt
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hyN
  have hxN : ((x : LaurentSeries Fq) -
      ∑ n ∈ Finset.range N,
        evalZToLaurent (betaDigitPoly β x n) * β⁻¹ ^ (n + 1)).coeff k = 0 := by
    rw [betaExpansion_partialSum_sub hβ_ne x N]
    rcases eq_or_ne ((betaMap β)^[N] x : LaurentSeries Fq) 0 with h0 | hy0
    · simp [h0]
    · refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      rw [HahnSeries.order_mul hy0 (pow_ne_zero N (inv_ne_zero hβ_ne)), HahnSeries.order_pow,
        nsmul_eq_mul, order_inv_laurent hβ_ne]
      have hy_ord : 0 ≤ ((betaMap β)^[N] x : LaurentSeries Fq).order :=
        order_coe_powerSeries_nonneg _ hy0
      nlinarith
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hxN
  exact hyN.trans hxN.symm

end PowerSeries

end BetaTransformation

end Papers.arxiv_2404_09175
