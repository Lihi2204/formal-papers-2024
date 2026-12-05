module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Polynomials, Coefficient Bounds, and the Threshold Problem

Formalization of Section 4.1 (`def:mlptp`, `lem:lemboundcoef`, `lem:bits_precision`),
Lemma 6 (`lem:recursion`), and Appendix A of Buhrman–Le Gall–Weggemans (`arXiv:2411.00946`).

## Main definitions

* `Papers.arxiv_2411_00946.multilinearEval`: evaluation of a degree-`d` multilinear polynomial
  on `{0, 1}^N`.
* `Papers.arxiv_2411_00946.supNorm`: uniform norm `‖P‖_∞ = sup_y |P(y)|` on `{0, 1}^N`.
* `Papers.arxiv_2411_00946.monomialCount`: number `∑_{j ≤ d} C(N, j)` of monomials of degree at
  most `d` in `N` variables.
* `Papers.arxiv_2411_00946.MLPTPInstance`, `Papers.arxiv_2411_00946.MLPTP`: the multi-linear
  polynomial threshold decision problem (`def:mlptp`).

## Main results

* `Papers.arxiv_2411_00946.recursion_closed_form`: closed-form solution of the linear recurrence
  `f(l) = x + ∑_{i < l} a_i f(i)` (`lem:recursion`, repaired to nonempty subsets of `{0, …, l - 1}`,
  with literal-formula counterexamples `recursion_literal_empty_counterexample` and
  `recursion_literal_oneBased_counterexample`).
* `Papers.arxiv_2411_00946.abs_coeff_le_two_pow_mul_supNorm` and
  `Papers.arxiv_2411_00946.abs_coeff_le_paper_bound`: coefficient bounds via Möbius inversion
  (`lem:lemboundcoef`).
* `Papers.arxiv_2411_00946.bits_precision_unsigned_grid` and
  `Papers.arxiv_2411_00946.bits_precision_signed_grid`: exact finite-grid representation bounds
  for `k`-bit fixed-point coefficients (`lem:bits_precision`, repaired using `monomialCount N d`,
  with literal-formula counterexample `bits_precision_literal_counterexample`).
* `Papers.arxiv_2411_00946.mlptp_mem_NP`: `MLPTP ∈ NP`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Linear Recursion Lemma (`lem:recursion`, `main.tex:658-667`, `appendix.tex:7-33`) -/

/-- Counterexample showing that including the empty subset `S = ∅` inside
`(1 + ∑_{S ⊆ {0, …, l - 1}} ∏_{i ∈ S} a_i) * x` fails at `l = 0, x = 1` (giving `2 ≠ 1`). -/
theorem recursion_literal_empty_counterexample :
    ∃ (a : ℕ → ℝ) (x : ℝ) (f : ℕ → ℝ),
      f 0 = x ∧ (∀ l, f (l + 1) = x + ∑ i ∈ range (l + 1), a i * f i) ∧
        f 0 ≠ (1 + ∑ S ∈ (range 0).powerset, ∏ i ∈ S, a i) * x := by
  refine ⟨fun _ => 0, 1, fun _ => 1, rfl, fun l => by simp, ?_⟩
  norm_num

/-- Counterexample showing that using 1-based `[l - 1] = {1, …, l - 1}` (even restricted to
nonempty subsets) misses `a 0` at `l = 1`. -/
theorem recursion_literal_oneBased_counterexample :
    ∃ (a : ℕ → ℝ) (x : ℝ) (f : ℕ → ℝ),
      f 0 = x ∧ (∀ l, f (l + 1) = x + ∑ i ∈ range (l + 1), a i * f i) ∧
        f 1 ≠ (1 + ∑ S ∈ (Icc 1 0).powerset.filter (·.Nonempty), ∏ i ∈ S, a i) * x := by
  refine ⟨fun _ => 1, 1, fun l => 2 ^ l, by norm_num, fun l => ?_, ?_⟩
  · have hgeom : ∀ k, (1 : ℝ) + ∑ i ∈ range k, (2 : ℝ) ^ i = 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ← add_assoc, ih]; ring
    simpa only [one_mul] using (hgeom (l + 1)).symm
  · have hfilt : (Icc 1 0).powerset.filter (fun S : Finset ℕ => S.Nonempty) = ∅ := by decide
    rw [hfilt, sum_empty]
    norm_num

/-- Product expansion of `∏_{i < l} (1 + a_i)` as `1` plus the sum over nonempty subsets of
`{0, …, l - 1}`. -/
theorem prod_one_add_eq_one_add_sum_nonempty (a : ℕ → ℝ) (l : ℕ) :
    ∏ i ∈ range l, (1 + a i) =
      1 + ∑ S ∈ (range l).powerset.filter (·.Nonempty), ∏ i ∈ S, a i := by
  rw [Finset.prod_one_add]
  have hsplit := sum_filter_add_sum_filter_not (range l).powerset (fun S : Finset ℕ => S.Nonempty)
    (fun S => ∏ i ∈ S, a i)
  have hempty : (range l).powerset.filter (fun S => ¬ S.Nonempty) = {∅} := by
    ext S
    simp only [mem_filter, mem_powerset, Finset.not_nonempty_iff_eq_empty, mem_singleton]
    exact ⟨And.right, fun h => ⟨h ▸ empty_subset _, h⟩⟩
  rw [hempty, sum_singleton, prod_empty] at hsplit
  linarith

/-- Closed-form product solution of the linear recurrence `f 0 = x`,
`f (l + 1) = x + ∑_{i ≤ l} a_i f(i)`. -/
theorem recursion_prod_form {a f : ℕ → ℝ} {x : ℝ} (h0 : f 0 = x)
    (hstep : ∀ l, f (l + 1) = x + ∑ i ∈ range (l + 1), a i * f i) (l : ℕ) :
    f l = (∏ i ∈ range l, (1 + a i)) * x := by
  induction l with
  | zero => simp [h0]
  | succ l ih =>
    have hprev : x + ∑ i ∈ range l, a i * f i = f l := by
      cases l with
      | zero => simp [h0]
      | succ k => exact (hstep k).symm
    rw [hstep l, sum_range_succ, ← add_assoc, hprev, prod_range_succ, ih]
    ring

/-- **Repaired Lemma 6 (`lem:recursion`, `main.tex:658-667`, `appendix.tex:7-33`)**:
for `f 0 = x` and `f (l + 1) = x + ∑_{i = 0}^{l} a_i f(i)`, `f(l)` equals `x` times `1` plus the
sum of `∏_{i ∈ S} a_i` over all nonempty subsets `S ⊆ {0, …, l - 1}`. -/
theorem recursion_closed_form {a f : ℕ → ℝ} {x : ℝ} (h0 : f 0 = x)
    (hstep : ∀ l, f (l + 1) = x + ∑ i ∈ range (l + 1), a i * f i) (l : ℕ) :
    f l = (1 + ∑ S ∈ (range l).powerset.filter (·.Nonempty), ∏ i ∈ S, a i) * x := by
  rw [← prod_one_add_eq_one_add_sum_nonempty, recursion_prod_form h0 hstep]

/-- Monotone upper-bound form of the linear recurrence when `a i ≥ 0`. -/
theorem recursion_le_bound {a B : ℕ → ℝ} {x : ℝ} (ha : ∀ i, 0 ≤ a i) (h0 : B 0 ≤ x)
    (hstep : ∀ l, B (l + 1) ≤ x + ∑ i ∈ range (l + 1), a i * B i) (l : ℕ) :
    B l ≤ (∏ i ∈ range l, (1 + a i)) * x := by
  let f : ℕ → ℝ := fun k => (∏ i ∈ range k, (1 + a i)) * x
  have hf0 : f 0 = x := by simp [f]
  have hfstep : ∀ k, f (k + 1) = x + ∑ i ∈ range (k + 1), a i * f i := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, f, prod_range_one, sum_range_one, range_zero, prod_empty, one_mul]
      ring
    | succ k ihk =>
      rw [sum_range_succ, ← add_assoc, ← ihk]
      simp only [f, prod_range_succ]
      ring
  suffices h : ∀ k, B k ≤ f k from h l
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa [hf0] using h0
    | succ m =>
      calc B (m + 1) ≤ x + ∑ i ∈ range (m + 1), a i * B i := hstep m
        _ ≤ x + ∑ i ∈ range (m + 1), a i * f i := by
          gcongr with i hi
          · exact ha i
          · exact ih i (mem_range.mp hi)
        _ = f (m + 1) := (hfstep m).symm

/-! ### Multilinear Polynomials and Coefficient Bounds (`lem:lemboundcoef`) -/

/-- The number `∑_{j = 0}^{d} C(N, j)` of subsets of `[N]` of cardinality at most `d`. -/
def monomialCount (N d : ℕ) : ℕ :=
  ∑ j ∈ range (d + 1), N.choose j

/-- The number of subsets of `Fin N` of size at most `d` equals `monomialCount N d`. -/
theorem card_filter_card_le_eq_monomialCount (N d : ℕ) :
    #{S : Finset (Fin N) | #S ≤ d} = monomialCount N d := by
  classical
  rw [monomialCount, card_eq_sum_card_fiberwise (t := range (d + 1)) fun S hS =>
    mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 (mem_coe.1 hS)).2))]
  refine sum_congr rfl fun j hj => ?_
  have hchoose : N.choose j = (powersetCard j (univ : Finset (Fin N))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hchoose]
  have heq : (univ.filter fun S : Finset (Fin N) => #S ≤ d).filter (fun S => #S = j) =
      powersetCard j (univ : Finset (Fin N)) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨And.right, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hj), h⟩⟩
  exact congrArg Finset.card heq

/-- Every `monomialCount N d` is positive (`∅` always has cardinality `0 ≤ d`). -/
theorem monomialCount_pos (N d : ℕ) : 0 < monomialCount N d := by
  rw [← card_filter_card_le_eq_monomialCount]
  exact card_filter_card_le_pos d

/-- Upper bound `monomialCount N d ≤ (N + 1) ^ d`. -/
theorem monomialCount_le_add_one_pow (N d : ℕ) : monomialCount N d ≤ (N + 1) ^ d := by
  rw [← card_filter_card_le_eq_monomialCount]
  simpa using card_filter_card_le_le_pow (ι := Fin N) d

/-- Upper bound `monomialCount N d ≤ (d + 1) * (max 1 N) ^ d`. -/
theorem monomialCount_le_mul_pow (N d : ℕ) : monomialCount N d ≤ (d + 1) * (max 1 N) ^ d := by
  unfold monomialCount
  calc ∑ j ∈ range (d + 1), N.choose j
      ≤ ∑ _j ∈ range (d + 1), (max 1 N) ^ d := by
        refine sum_le_sum fun j hj => ?_
        have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
        have hch : N.choose j ≤ N ^ j := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow N j)
        calc N.choose j ≤ N ^ j := hch
          _ ≤ (max 1 N) ^ j := Nat.pow_le_pow_left (le_max_right 1 N) j
          _ ≤ (max 1 N) ^ d := Nat.pow_le_pow_right (le_max_left 1 N) hjd
    _ = (d + 1) * (max 1 N) ^ d := by simp

/-- Evaluation of a real multilinear polynomial of degree at most `d` in `N` binary variables
with coefficients `β : Finset (Fin N) → ℝ`:
`P(y) = ∑_{S ⊆ Fin N, |S| ≤ d} β_S ∏_{i ∈ S} y_i`. -/
@[expose] def multilinearEval {N : ℕ} (d : ℕ) (β : Finset (Fin N) → ℝ) (y : Fin N → Bool) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
    β S * monomial ℝ S y

/-- Sum expansion of `multilinearEval` over monomials of degree at most `d`. -/
theorem multilinearEval_eq_sum {N : ℕ} (d : ℕ) (β : Finset (Fin N) → ℝ) (y : Fin N → Bool) :
    multilinearEval d β y =
      ∑ S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
        β S * monomial ℝ S y := rfl

/-- `multilinearEval d β` belongs to `Cslib.BitString.lowDegree ℝ (Fin N) d`. -/
theorem multilinearEval_mem_lowDegree {N : ℕ} (d : ℕ) (β : Finset (Fin N) → ℝ) :
    multilinearEval d β ∈ lowDegree ℝ (Fin N) d := by
  have h : multilinearEval d β =
      ∑ S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
        β S • monomial ℝ S := by
    funext y
    simp [multilinearEval, Finset.sum_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun S hS =>
    Submodule.smul_mem _ (β S) (monomial_mem_lowDegree (mem_filter.mp hS).2)

/-- Uniform norm `‖P‖_∞ = sup_{y ∈ {0, 1}^N} |P(y)|` of a real function on `{0, 1}^N`. -/
def supNorm {N : ℕ} (P : (Fin N → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y => |P y|)

/-- Pointwise bound `|P y| ≤ supNorm P`. -/
theorem abs_le_supNorm {N : ℕ} (P : (Fin N → Bool) → ℝ) (y : Fin N → Bool) :
    |P y| ≤ supNorm P :=
  Finset.le_sup' (fun z => |P z|) (mem_univ y)

/-- Nonnegativity of `supNorm`. -/
theorem supNorm_nonneg {N : ℕ} (P : (Fin N → Bool) → ℝ) : 0 ≤ supNorm P :=
  (abs_nonneg _).trans (abs_le_supNorm P fun _ => false)

/-- Characterization of `supNorm P ≤ B`. -/
theorem supNorm_le_iff {N : ℕ} {P : (Fin N → Bool) → ℝ} {B : ℝ} :
    supNorm P ≤ B ↔ ∀ y : Fin N → Bool, |P y| ≤ B := by
  simp [supNorm]

/-- Every coefficient `β S` (for `#S ≤ d`) is recovered from indicator evaluations of
`multilinearEval d β` by the subset Möbius transform `Cslib.BitString.subsetMobius`. -/
theorem coeff_eq_subsetMobius {N : ℕ} {d : ℕ} (β : Finset (Fin N) → ℝ)
    {S : Finset (Fin N)} (hS : #S ≤ d) :
    β S = subsetMobius (fun T => multilinearEval d β (fun i => decide (i ∈ T))) S := by
  classical
  have hfn : (fun T : Finset (Fin N) => multilinearEval d β (fun i => decide (i ∈ T))) =
      fun T => ∑ U ∈ (univ : Finset (Finset (Fin N))).filter (fun U => #U ≤ d),
        β U * monomial ℝ U (fun i => decide (i ∈ T)) := rfl
  rw [hfn, subsetMobius_sum]
  simp_rw [subsetMobius_const_mul, subsetMobius_monomial]
  rw [sum_eq_single S]
  · simp
  · intro U _ hUS
    simp [hUS]
  · intro hnot
    exact absurd (mem_filter.mpr ⟨mem_univ S, hS⟩) hnot

/-- Evaluation of `multilinearEval d β` at the indicator `y^S` equals `∑_{S' ⊆ S} β S'`. -/
theorem multilinearEval_indicator {N : ℕ} {d : ℕ} (β : Finset (Fin N) → ℝ)
    {S : Finset (Fin N)} (hS : #S ≤ d) :
    multilinearEval d β (fun i => decide (i ∈ S)) = ∑ T ∈ S.powerset, β T := by
  classical
  unfold multilinearEval
  have hmon (U : Finset (Fin N)) :
      monomial ℝ U (fun i => decide (i ∈ S)) = if U ⊆ S then 1 else 0 := by
    simp [monomial_apply, Finset.subset_iff]
  simp_rw [hmon, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext U
  simp only [mem_filter, mem_univ, true_and, mem_powerset]
  exact ⟨And.right, fun hUS => ⟨(card_le_card hUS).trans hS, hUS⟩⟩

/-- Any function `f ∈ lowDegree ℝ (Fin N) d` equals `multilinearEval d` of its subset Möbius
coefficients. -/
theorem eq_multilinearEval_subsetMobius {N d : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin N) d) (y : Fin N → Bool) :
    f y = multilinearEval d (subsetMobius fun T => f (fun i => decide (i ∈ T))) y := by
  classical
  have hexp := congrFun (eq_sum_subsetMobius_smul_monomial f) y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
  rw [hexp, multilinearEval,
    ← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin N) => #S ≤ d)]
  have hzero : ∑ S ∈ univ.filter (fun S : Finset (Fin N) => ¬ #S ≤ d),
      subsetMobius (fun T => f (fun i => decide (i ∈ T))) S * monomial ℝ S y = 0 := by
    refine sum_eq_zero fun S hS => ?_
    have hgt : d < #S := not_le.mp (mem_filter.mp hS).2
    rw [subsetMobius_eq_zero_of_mem_lowDegree hf hgt, zero_mul]
  rw [hzero, add_zero]

/-- **Sharp Möbius coefficient bound**: for any degree-`d` multilinear polynomial `P` on `{0, 1}^N`
and any `#S ≤ d`, `|β_S| ≤ 2 ^ |S| * ‖P‖_∞ ≤ 2 ^ d * ‖P‖_∞`. -/
theorem abs_coeff_le_two_pow_card_mul_supNorm {N d : ℕ} (β : Finset (Fin N) → ℝ)
    {S : Finset (Fin N)} (hS : #S ≤ d) :
    |β S| ≤ (2 : ℝ) ^ #S * supNorm (multilinearEval d β) := by
  rw [coeff_eq_subsetMobius β hS, subsetMobius]
  calc |∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) • multilinearEval d β (fun i => decide (i ∈ T))|
      ≤ ∑ T ∈ S.powerset,
          |(-1 : ℤ) ^ (#S - #T) • multilinearEval d β (fun i => decide (i ∈ T))| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ T ∈ S.powerset, |multilinearEval d β (fun i => decide (i ∈ T))| := by
        refine sum_congr rfl fun T _ => ?_
        rw [zsmul_eq_mul, abs_mul]
        have h1 : |(((-1 : ℤ) ^ (#S - #T) : ℤ) : ℝ)| = 1 := by
          push_cast
          rw [abs_pow, abs_neg, abs_one, one_pow]
        rw [h1, one_mul]
    _ ≤ ∑ _T ∈ S.powerset, supNorm (multilinearEval d β) :=
        sum_le_sum fun T _ => abs_le_supNorm _ _
    _ = (2 : ℝ) ^ #S * supNorm (multilinearEval d β) := by
        rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Degree-uniform sharp Möbius coefficient bound: `|β_S| ≤ 2 ^ d * ‖P‖_∞`. -/
theorem abs_coeff_le_two_pow_mul_supNorm {N d : ℕ} (β : Finset (Fin N) → ℝ)
    {S : Finset (Fin N)} (hS : #S ≤ d) :
    |β S| ≤ (2 : ℝ) ^ d * supNorm (multilinearEval d β) := by
  refine (abs_coeff_le_two_pow_card_mul_supNorm β hS).trans ?_
  gcongr
  · exact supNorm_nonneg _
  · exact one_le_two

/-- **Lemma 3 (`lem:lemboundcoef`, `main.tex:491-497`, `appendix.tex:35-90`)**:
for every multilinear polynomial `P : {0, 1}^N → ℝ` of degree `d` and every subset `S` with
`|S| ≤ d`, `|β_S| ≤ (1 + (1 + 2^d)^(d - 1)) * ‖P‖_∞`. -/
theorem abs_coeff_le_paper_bound {N d : ℕ} (β : Finset (Fin N) → ℝ)
    {S : Finset (Fin N)} (hS : #S ≤ d) :
    |β S| ≤ (1 + (1 + (2 : ℝ) ^ d) ^ (d - 1)) * supNorm (multilinearEval d β) := by
  refine (abs_coeff_le_two_pow_mul_supNorm β hS).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (supNorm_nonneg _)
  cases d with
  | zero => norm_num
  | succ k =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by positivity
      have hge1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (m + 2) := by linarith
      have hpow : 1 + (2 : ℝ) ^ (m + 2) ≤ (1 + (2 : ℝ) ^ (m + 2)) ^ (m + 1) := by
        simpa using pow_le_pow_right₀ hge1 (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel]
      linarith

/-! ### Bit-Precision Bound (`lem:bits_precision`, `main.tex:501-507`) -/

/-- Counterexample showing that `lem:bits_precision` (`main.tex:501-507`) cannot bound the number
of values of a degree-`d` multilinear polynomial with `k`-bit coefficients by `C(N, d) * 2 ^ k`:
for `N = 2, d = 2, k = 1`, `P(y₀, y₁) = y₀ + y₁ + y₀ y₁` has degree `2` and coefficients in
`{0, 1}` (1 bit), yet takes `3 > 2 = C(2, 2) * 2 ^ 1` distinct values `{0, 1, 3}`. -/
theorem bits_precision_literal_counterexample :
    ∃ β : Finset (Fin 2) → ℝ,
      (∀ S, β S = 0 ∨ β S = 1) ∧
      β Finset.univ ≠ 0 ∧
      Nat.choose 2 2 * 2 ^ 1 <
        (Finset.univ.image (multilinearEval 2 β)).card := by
  let β : Finset (Fin 2) → ℝ := fun S => if S.Nonempty then 1 else 0
  refine ⟨β, fun S => by dsimp [β]; split_ifs <;> simp, by simp [β], ?_⟩
  have hsub : ({0, 1, 3} : Finset ℝ) ⊆ Finset.univ.image (multilinearEval 2 β) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · refine mem_image.mpr ⟨fun _ => false, mem_univ _, ?_⟩
      rw [show (fun _ : Fin 2 => false) = fun i => decide (i ∈ (∅ : Finset (Fin 2))) by
        funext i; simp]
      rw [multilinearEval_indicator β (by simp)]
      simp [β]
    · refine mem_image.mpr ⟨fun i => decide (i ∈ ({0} : Finset (Fin 2))), mem_univ _, ?_⟩
      rw [multilinearEval_indicator β (by simp)]
      have hcard1 : (({0} : Finset (Fin 2)).powerset.filter (·.Nonempty)).card = 1 := by decide
      simp [β, hcard1]
    · refine mem_image.mpr ⟨fun i => decide (i ∈ (univ : Finset (Fin 2))), mem_univ _, ?_⟩
      rw [multilinearEval_indicator β (by simp)]
      have hcard3 : (univ.filter fun S : Finset (Fin 2) => S.Nonempty).card = 3 := by decide
      simp [β, hcard3]
  have hcard : ({0, 1, 3} : Finset ℝ).card = 3 := by norm_num
  have hle := card_le_card hsub
  rw [hcard] at hle
  norm_num at hle ⊢
  omega

/-- **Repaired Lemma 4 (`lem:bits_precision`, `main.tex:501-507`, unsigned fixed-point grid)**:
if every coefficient `β_S` (`|S| ≤ d`) takes a value `m_S * h` with `m_S ∈ {0, …, 2^k - 1}` on a
common step size `h`, then every evaluation `P(y)` lies in an evenly spaced finite grid of size at
most `monomialCount N d * (2 ^ k - 1) + 1 ≤ monomialCount N d * 2 ^ k`, requiring at most
`Nat.clog 2 (monomialCount N d) + k` bits. -/
theorem bits_precision_unsigned_grid {N d k : ℕ} {h : ℝ} {β : Finset (Fin N) → ℝ}
    {m : Finset (Fin N) → ℕ} (hβ : ∀ S, #S ≤ d → β S = (m S : ℝ) * h)
    (hm : ∀ S, #S ≤ d → m S < 2 ^ k) :
    ∃ D : Finset ℝ,
      D.card ≤ monomialCount N d * 2 ^ k ∧
      Nat.clog 2 D.card ≤ Nat.clog 2 (monomialCount N d) + k ∧
      ∀ y : Fin N → Bool, multilinearEval d β y ∈ D := by
  classical
  let M := monomialCount N d
  let B := M * (2 ^ k - 1) + 1
  let D : Finset ℝ := (range B).image fun (r : ℕ) => (r : ℝ) * h
  have hcard_le : D.card ≤ M * 2 ^ k := by
    have h1 : D.card ≤ B := card_image_le.trans (by simp)
    have hMpos : 1 ≤ M := monomialCount_pos N d
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hB : B ≤ M * 2 ^ k := by
      dsimp only [B]
      have : M * (2 ^ k - 1) + M = M * 2 ^ k := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h2k]
      omega
    exact h1.trans hB
  refine ⟨D, hcard_le, ?_, ?_⟩
  · calc Nat.clog 2 D.card ≤ Nat.clog 2 (M * 2 ^ k) := Nat.clog_mono_right 2 hcard_le
      _ ≤ Nat.clog 2 (2 ^ Nat.clog 2 M * 2 ^ k) :=
          Nat.clog_mono_right 2 (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) M))
      _ = Nat.clog 2 (2 ^ (Nat.clog 2 M + k)) := by rw [pow_add]
      _ = Nat.clog 2 M + k := Nat.clog_pow 2 _ (by norm_num)
  · intro y
    let r : ℕ := ∑ S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
      if ∀ i ∈ S, y i = true then m S else 0
    have hr_lt : r < B := by
      have hr_le : r ≤ M * (2 ^ k - 1) := by
        calc r ≤ ∑ _S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
              (2 ^ k - 1) := by
              refine sum_le_sum fun S hS => ?_
              split_ifs
              · exact Nat.le_sub_one_of_lt (hm S (mem_filter.mp hS).2)
              · exact Nat.zero_le _
          _ = M * (2 ^ k - 1) := by
              rw [sum_const, card_filter_card_le_eq_monomialCount, smul_eq_mul]
      omega
    refine mem_image.mpr ⟨r, mem_range.mpr hr_lt, ?_⟩
    simp only [r, multilinearEval, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [hβ S (mem_filter.mp hS).2, monomial_apply]
    split_ifs <;> simp

/-- **Signed fixed-point grid precision bound**: if every `β_S = m_S * h` with `m_S : ℤ` and
`|m_S| < 2 ^ k`, then every `P(y)` lies in an evenly spaced finite grid of size at most
`2 * monomialCount N d * 2 ^ k`, representable in `Nat.clog 2 (monomialCount N d) + k + 1` bits. -/
theorem bits_precision_signed_grid {N d k : ℕ} {h : ℝ} {β : Finset (Fin N) → ℝ}
    {m : Finset (Fin N) → ℤ} (hβ : ∀ S, #S ≤ d → β S = (m S : ℝ) * h)
    (hm : ∀ S, #S ≤ d → |m S| < 2 ^ k) :
    ∃ D : Finset ℝ,
      D.card ≤ 2 * monomialCount N d * 2 ^ k ∧
      Nat.clog 2 D.card ≤ Nat.clog 2 (monomialCount N d) + k + 1 ∧
      ∀ y : Fin N → Bool, multilinearEval d β y ∈ D := by
  classical
  let M := monomialCount N d
  let L : ℕ := M * (2 ^ k - 1)
  let D : Finset ℝ :=
    (range (2 * L + 1)).image fun (r : ℕ) => (((r : ℤ) - (L : ℤ) : ℤ) : ℝ) * h
  have hMpos : 1 ≤ M := monomialCount_pos N d
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hcard_le : D.card ≤ 2 * M * 2 ^ k := by
    have h1 : D.card ≤ 2 * L + 1 := card_image_le.trans (by simp)
    have hL : L + M = M * 2 ^ k := by
      dsimp only [L]
      rw [← Nat.mul_add_one, Nat.sub_add_cancel h2k]
    have h2L : 2 * L + 2 * M = 2 * M * 2 ^ k := by
      calc 2 * L + 2 * M = 2 * (L + M) := by ring
        _ = 2 * (M * 2 ^ k) := by rw [hL]
        _ = 2 * M * 2 ^ k := by ring
    omega
  refine ⟨D, hcard_le, ?_, ?_⟩
  · calc Nat.clog 2 D.card ≤ Nat.clog 2 (2 * M * 2 ^ k) := Nat.clog_mono_right 2 hcard_le
      _ ≤ Nat.clog 2 (2 * 2 ^ Nat.clog 2 M * 2 ^ k) :=
          Nat.clog_mono_right 2 (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num) M)))
      _ = Nat.clog 2 (2 ^ (Nat.clog 2 M + k + 1)) := by ring_nf
      _ = Nat.clog 2 M + k + 1 := Nat.clog_pow 2 _ (by norm_num)
  · intro y
    let z : ℤ := ∑ S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
      if ∀ i ∈ S, y i = true then m S else 0
    have hcast : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
      rw [Nat.cast_sub h2k]; push_cast; rfl
    have hz_abs : |z| ≤ (L : ℤ) := by
      calc |z| ≤ ∑ S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
            |if ∀ i ∈ S, y i = true then m S else 0| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => #S ≤ d),
              ((2 ^ k - 1 : ℕ) : ℤ) := by
            refine sum_le_sum fun S hS => ?_
            split_ifs
            · have := hm S (mem_filter.mp hS).2
              omega
            · exact Int.natCast_nonneg _
        _ = (L : ℤ) := by
            rw [sum_const, card_filter_card_le_eq_monomialCount, nsmul_eq_mul]
            simp only [L, M, Nat.cast_mul]
    have hz_bounds := abs_le.mp hz_abs
    let r : ℕ := (z + (L : ℤ)).toNat
    have hr_lt : r < 2 * L + 1 := by omega
    have hr_eq : (r : ℤ) - (L : ℤ) = z := by omega
    refine mem_image.mpr ⟨r, mem_range.mpr hr_lt, ?_⟩
    rw [hr_eq]
    simp only [z, multilinearEval, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [hβ S (mem_filter.mp hS).2, monomial_apply]
    split_ifs <;> simp

/-! ### Multi-linear Polynomial Threshold Problem (`def:mlptp`, `main.tex:484-486`) -/

/-- A classical description of an instance of the **Multi-linear Polynomial Threshold Problem**
(`def:mlptp`, `main.tex:484-486`):
- `numVars` is `N` (encoded in unary so witnesses `y ∈ {0, 1}^N` have polynomial length),
- `gridDenom` is `T ≥ 1` (encoded in binary, specifying the evenly spaced grid
  `G_T = {0, 1/T, …, 1} ⊂ [0, 1]` with `log₂ |G_T| = O(log T) ≤ poly(input length)`),
- `terms` lists `(S, c_S)` representing the multilinear polynomial
  `P(y) = ∑_{(S, c_S) ∈ terms} (c_S / T) ∏_{i ∈ S} y_i`,
- `thresholdNum` is `a_num` (encoded in binary), specifying `a = a_num / T ∈ G_T`. -/
@[ext]
structure MLPTPInstance where
  /-- Number of binary variables `N`. -/
  numVars : ℕ
  /-- Common grid denominator `T` (`G_T = {0, 1/T, …, 1}`). -/
  gridDenom : ℕ
  /-- List of monomial-coefficient pairs `(S, c_S)` scaled by `gridDenom`. -/
  terms : List (List ℕ × ℤ)
  /-- Numerator `a_num` of the threshold `a = a_num / T`. -/
  thresholdNum : ℕ

/-- Polynomial-time binary/unary encoding of `MLPTPInstance`: `numVars` in unary, `gridDenom` and
`thresholdNum` in binary, and `terms` as a list of `(binary index list, binary signed integer)`. -/
enc_structure encMLPTP : MLPTPInstance where
  numVars : encUnary,
  gridDenom : encNat,
  terms : (encList (encPair (encList encNat) encIntBin)),
  thresholdNum : encNat

/-- Scaled integer evaluation `T · P(y)` of an `MLPTPInstance` on a bitstring `y`. -/
@[expose] def MLPTPInstance.evalNum (inst : MLPTPInstance) (y : List Bool) : ℤ :=
  (inst.terms.map fun t => if t.1.all (fun i => y.getD i false) then t.2 else 0).sum

/-- Expansion of `MLPTPInstance.evalNum` as the sum over active monomial terms. -/
theorem MLPTPInstance.evalNum_eq_sum (inst : MLPTPInstance) (y : List Bool) :
    inst.evalNum y =
      (inst.terms.map fun t => if t.1.all (fun i => y.getD i false) then t.2 else 0).sum := rfl

/-- Exact real-valued evaluation `P(y) = (evalNum inst y : ℝ) / gridDenom` of an
`MLPTPInstance`. -/
@[expose] noncomputable def MLPTPInstance.evalReal (inst : MLPTPInstance) (y : List Bool) : ℝ :=
  (inst.evalNum y : ℝ) / (inst.gridDenom : ℝ)

/-- Expansion of `MLPTPInstance.evalReal` as `(evalNum inst y : ℝ) / gridDenom`. -/
theorem MLPTPInstance.evalReal_eq_div (inst : MLPTPInstance) (y : List Bool) :
    inst.evalReal y = (inst.evalNum y : ℝ) / (inst.gridDenom : ℝ) := rfl

/-- Exact threshold comparison: for `0 < inst.gridDenom`, `a ≤ P(y)` iff
`(thresholdNum : ℤ) ≤ evalNum inst y`. -/
theorem MLPTPInstance.threshold_le_evalReal_iff (inst : MLPTPInstance) (hT : 0 < inst.gridDenom)
    (y : List Bool) :
    (inst.thresholdNum : ℝ) / (inst.gridDenom : ℝ) ≤ inst.evalReal y ↔
      (inst.thresholdNum : ℤ) ≤ inst.evalNum y := by
  have hT' : (0 : ℝ) < inst.gridDenom := Nat.cast_pos.mpr hT
  rw [MLPTPInstance.evalReal, div_le_div_iff_of_pos_right hT']
  exact_mod_cast Iff.rfl

/-- The **Multi-linear Polynomial Threshold Problem** (`def:mlptp`, `main.tex:484-486`):
the decision problem of all `MLPTPInstance`s with `0 < gridDenom` for which there exists
`y ∈ {0, 1}^{numVars}` satisfying `P(y) ≥ a`. -/
def MLPTP : Set MLPTPInstance :=
  {inst | 0 < inst.gridDenom ∧
    ∃ y : List Bool, y.length = inst.numVars ∧ (inst.thresholdNum : ℤ) ≤ inst.evalNum y}

/-- Membership in `MLPTP` restated using the real-valued polynomial `evalReal`. -/
theorem mem_MLPTP_iff {inst : MLPTPInstance} :
    inst ∈ MLPTP ↔ 0 < inst.gridDenom ∧
      ∃ y : List Bool, y.length = inst.numVars ∧
        (inst.thresholdNum : ℝ) / (inst.gridDenom : ℝ) ≤ inst.evalReal y := by
  refine and_congr_right fun hT => exists_congr fun y => and_congr_right fun _ => ?_
  exact (inst.threshold_le_evalReal_iff hT y).symm

/-- `numVars` is bounded by the encoded length of an `MLPTPInstance`. -/
theorem MLPTPInstance.numVars_le_encLength (inst : MLPTPInstance) :
    inst.numVars ≤ (encMLPTP inst).length := by
  simpa [encUnary_apply] using encMLPTP_numVars_length_le inst

/-- Deterministic polynomial-time verifier for `MLPTP`: checks `0 < gridDenom`, extracts the first
`numVars` witness bits, evaluates `evalNum`, and compares with `thresholdNum`. -/
def mlptpVerifier (p : MLPTPInstance × List Bool) : Bool :=
  decide (0 < p.1.gridDenom) &&
    decide ((p.1.thresholdNum : ℤ) ≤ p.1.evalNum (p.2.take p.1.numVars))

/-- Polynomial-time computability of `mlptpVerifier`. -/
theorem computableInPolyTime_mlptpVerifier :
    ComputableInPolyTime mlptpVerifier (encPair encMLPTP encBits) encBool := by
  have hNumVars : ComputableInPolyTime (fun p : MLPTPInstance × List Bool => p.1.numVars)
      (encPair encMLPTP encBits) encUnary :=
    encMLPTP_numVars_polyTime (ComputableInPolyTime.fst _ _)
  have hDenom : ComputableInPolyTime (fun p : MLPTPInstance × List Bool => p.1.gridDenom)
      (encPair encMLPTP encBits) encNat :=
    encMLPTP_gridDenom_polyTime (ComputableInPolyTime.fst _ _)
  have hTerms : ComputableInPolyTime (fun p : MLPTPInstance × List Bool => p.1.terms)
      (encPair encMLPTP encBits) (encList (encPair (encList encNat) encIntBin)) :=
    encMLPTP_terms_polyTime (ComputableInPolyTime.fst _ _)
  have hThresh : ComputableInPolyTime (fun p : MLPTPInstance × List Bool => p.1.thresholdNum)
      (encPair encMLPTP encBits) encNat :=
    encMLPTP_thresholdNum_polyTime (ComputableInPolyTime.fst _ _)
  have hTake : ComputableInPolyTime
      (fun p : MLPTPInstance × List Bool => p.2.take p.1.numVars)
      (encPair encMLPTP encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (.snd _ _) hNumVars
  have hTermVal : ComputableInPolyTime
      (fun q : List Bool × (List ℕ × ℤ) =>
        if q.2.1.all (fun i => q.1.getD i false) then q.2.2 else (0 : ℤ))
      (encPair encBits (encPair (encList encNat) encIntBin)) encIntBin := by
    have hBit : ComputableInPolyTime
        (fun r : (List Bool × (List ℕ × ℤ)) × ℕ => r.1.1.getD r.2 false)
        (encPair (encPair encBits (encPair (encList encNat) encIntBin)) encNat) encBool := by
      have hCap : ComputableInPolyTime
          (fun r : (List Bool × (List ℕ × ℤ)) × ℕ => min r.1.1.length r.2)
          (encPair (encPair encBits (encPair (encList encNat) encIntBin)) encNat) encUnary := by
        fun_prop
      have hGet := ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)) hCap false
      refine hGet.of_enc_eq fun r => congrArg encBool ?_
      by_cases h : r.2 < r.1.1.length
      · simp [Nat.min_eq_right h.le]
      · simp only [Nat.min_eq_left (not_lt.mp h), Function.comp_apply]
        rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ (not_lt.mp h)]
    have hAll : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × ℤ) => q.2.1.all (fun i => q.1.getD i false))
        (encPair encBits (encPair (encList encNat) encIntBin)) encBool :=
      ComputableInPolyTime.allWithInput
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _)) hBit
    exact ComputableInPolyTime.ite hAll
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _)) (.const 0)
  have hMapped : ComputableInPolyTime
      (fun p : MLPTPInstance × List Bool =>
        p.1.terms.map fun t => if t.1.all (fun i => (p.2.take p.1.numVars).getD i false)
          then t.2 else (0 : ℤ))
      (encPair encMLPTP encBits) (encList encIntBin) :=
    ComputableInPolyTime.mapWith hTermVal hTake hTerms
  have hEval : ComputableInPolyTime
      (fun p : MLPTPInstance × List Bool => p.1.evalNum (p.2.take p.1.numVars))
      (encPair encMLPTP encBits) encIntBin :=
    ComputableInPolyTime.intBin_sum.comp hMapped
  have hPos : ComputableInPolyTime
      (fun p : MLPTPInstance × List Bool => decide (0 < p.1.gridDenom))
      (encPair encMLPTP encBits) encBool :=
    ComputableInPolyTime.binary_lt' (.const 0) hDenom
  have hLe : ComputableInPolyTime
      (fun p : MLPTPInstance × List Bool =>
        decide ((p.1.thresholdNum : ℤ) ≤ p.1.evalNum (p.2.take p.1.numVars)))
      (encPair encMLPTP encBits) encBool :=
    ComputableInPolyTime.intBin_le'
      (ComputableInPolyTime.intBin_natCast.comp hThresh) hEval
  exact ComputableInPolyTime.bool_and.comp (hPos.prod hLe)

/-- **`MLPTP ∈ NP`** (`main.tex:487`): the multi-linear polynomial threshold problem is a valid
decision problem in `NP`. -/
theorem mlptp_mem_NP : MLPTP ∈ NP encMLPTP := by
  refine ⟨Polynomial.X, mlptpVerifier, computableInPolyTime_mlptpVerifier, fun inst => ?_⟩
  simp only [MLPTP, Set.mem_ofPred_eq, mlptpVerifier, Bool.and_eq_true, decide_eq_true_eq,
    Polynomial.eval_X]
  constructor
  · rintro ⟨hT, y, hy, hval⟩
    let pad := (encMLPTP inst).length - inst.numVars
    refine ⟨y ++ List.replicate pad false, ?_, hT, ?_⟩
    · have hle := inst.numVars_le_encLength
      simp [hy, pad]
      omega
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      exact hval
  · rintro ⟨w, hw, hT, hval⟩
    refine ⟨hT, w.take inst.numVars, ?_, hval⟩
    rw [List.length_take, hw, min_eq_left inst.numVars_le_encLength]

end Papers.arxiv_2411_00946
