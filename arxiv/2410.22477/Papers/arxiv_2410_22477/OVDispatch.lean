module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.OVAnalysis
public import Papers.arxiv_2410_22477.PolyMethodDriver
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Density Concentration and Three-Branch OV Word-RAM Dispatch

This module provides the `p`-agnostic empirical density estimation and Word-RAM branching
dispatch used in Case 2 (`c > 1.95`) of Theorem 1.3 (`OVWordRAM.lean`):

1. `ovBitCount` and `ovBitCount_concentrates`: exact Chebyshev concentration of the empirical
   bit-density `sX / (n * d)` around `p` with error probability at most `n ^ (-0.2)` uniformly for
   all `p ∈ [0, 1]` and all `n, d ≥ 1`.
2. `sumXBitsProg`: realized `O(n * d)`-time subroutine computing `sX = ovBitCount X`.
3. `ovEasyYesProg`: realized `O(n^1.8 * (d + 1))`-time subroutine brute-forcing the
   `m × m` prefix where `m = min n (2 ^ (9 * ⌊log₂ n⌋ / 10 + 2)) ≥ min n ⌈n^0.9⌉`.
4. `ovPolyDispatchProgram_spec`: a single uniform, width-blind, rand-free `Program .standard R`
   that computes `sX` and branches via rational thresholds `(num1 / den1, num2 / den2)` among
   `ovEasyYesProg`, trivial `none` (`0`), and `polyMethodCode_spec false`.

## Main definitions

* `ovBitCount`: total number of `true` entries in `X : Fin n → Fin d → Bool`.
* `sumXBitsProg`, `ovEasyYesProg`: realized Word-RAM subroutines.

## Main results

* `ovBitCount_concentrates`: `Pr[|ovBitCount X / (n * d) - p| ≥ n ^ (-0.4)] ≤ n ^ (-0.2)`.
* `sumXBitsProg_realizes`, `sumXBitsProg_spec`.
* `ovEasyYesProg_realizes`, `ovEasyYesProg_spec`.
* `ovPolyDispatchProgram_spec`: complete Case-2 uniform branching Word-RAM program.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Probability
open scoped BigOperators

/-! ### 1. Exact Second-Moment Concentration of `ovBitCount X` -/

/-- Total number of `1`-bits across all `n` vectors of `X : Fin n → Fin d → Bool`. -/
def ovBitCount {n d : ℕ} (X : Fin n → Fin d → Bool) : ℕ :=
  ∑ i : Fin n, ∑ k : Fin d, if X i k then 1 else 0

/-- Trivial upper bound `ovBitCount X ≤ n * d`. -/
theorem ovBitCount_le {n d : ℕ} (X : Fin n → Fin d → Bool) : ovBitCount X ≤ n * d := by
  calc ovBitCount X ≤ ∑ _i : Fin n, ∑ _k : Fin d, 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        cases X i k <;> decide
    _ = n * d := by simp

private theorem iid_expect_coord_eq' {α : Type*} [Fintype α] {m : ℕ}
    (μ : PMF α) (i : Fin m) (f : α → ℝ) :
    ∑ v : Fin m → α, ((PMF.iid μ m) v).toReal * f (v i) = ∑ x : α, (μ x).toReal * f x := by
  classical
  let e : (Fin m → α) ≃ (α × ({k : Fin m // k ≠ i} → α)) :=
    { toFun := fun v => (v i, fun k => v k.1)
      invFun := fun ⟨x, rest⟩ k => if h : k = i then x else rest ⟨k, h⟩
      left_inv := fun v => by ext k; by_cases h : k = i <;> simp [h]
      right_inv := fun ⟨x, rest⟩ => by
        refine Prod.ext (by simp) ?_; ext ⟨k, hk⟩; simp [hk] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hrest : ∑ rest : {k : Fin m // k ≠ i} → α,
      ∏ k : {k : Fin m // k ≠ i}, (μ (rest k)).toReal = 1 := by
    rw [← Fintype.prod_sum (f := fun (_ : {k : Fin m // k ≠ i}) (v : α) => (μ v).toReal)]
    exact Finset.prod_eq_one fun _ _ => PMF.sum_toReal _
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpmf : ∀ rest : {k : Fin m // k ≠ i} → α,
      ((PMF.iid μ m) (e.symm (x, rest))).toReal * f (e.symm (x, rest) i) =
        ((μ x).toReal * f x) * ∏ k : {k : Fin m // k ≠ i}, (μ (rest k)).toReal := by
    intro rest
    have hi_eq : e.symm (x, rest) i = x := by simp [e]
    rw [hi_eq, PMF.iid_apply, ENNReal.toReal_prod]
    have hsp : (Finset.univ : Finset (Fin m)) =
        insert i (Finset.univ.filter fun k : Fin m => k ≠ i) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    rw [hsp, Finset.prod_insert (by simp), hi_eq]
    have hsub : ∏ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ i),
          (μ (e.symm (x, rest) k)).toReal =
        ∏ k : {k : Fin m // k ≠ i}, (μ (rest k)).toReal := by
      rw [Finset.prod_subtype (p := fun k : Fin m => k ≠ i)
        (Finset.univ.filter fun k : Fin m => k ≠ i) (fun _ => by simp)]
      exact Finset.prod_congr rfl fun ⟨k, hk⟩ _ => by simp [e, hk]
    rw [hsub]; ring
  simp_rw [hpmf, ← Finset.mul_sum, hrest, mul_one]

private theorem iid_expect_pair_ne {α : Type*} [Fintype α] {m : ℕ}
    (μ : PMF α) {i j : Fin m} (hij : i ≠ j) (f g : α → ℝ) :
    ∑ v : Fin m → α, ((PMF.iid μ m) v).toReal * (f (v i) * g (v j)) =
      (∑ x : α, (μ x).toReal * f x) * (∑ y : α, (μ y).toReal * g y) := by
  classical
  let e : (Fin m → α) ≃ (α × α × ({k : Fin m // k ≠ i ∧ k ≠ j} → α)) :=
    { toFun := fun v => (v i, v j, fun k => v k.1)
      invFun := fun ⟨x, y, rest⟩ k =>
        if h1 : k = i then x else if h2 : k = j then y else rest ⟨k, h1, h2⟩
      left_inv := fun v => by
        ext k; dsimp only; by_cases h1 : k = i
        · simp [h1]
        · by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij]
      right_inv := fun ⟨x, y, rest⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [Ne.symm hij]) ?_)
        ext ⟨k, h1, h2⟩; simp [h1, h2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hrest : ∑ rest : {k : Fin m // k ≠ i ∧ k ≠ j} → α,
      ∏ k : {k : Fin m // k ≠ i ∧ k ≠ j}, (μ (rest k)).toReal = 1 := by
    rw [← Fintype.prod_sum
      (f := fun (_ : {k : Fin m // k ≠ i ∧ k ≠ j}) (v : α) => (μ v).toReal)]
    exact Finset.prod_eq_one fun _ _ => PMF.sum_toReal _
  have hinner : ∀ x y : α,
      ∑ rest : {k : Fin m // k ≠ i ∧ k ≠ j} → α,
        ((PMF.iid μ m) (e.symm (x, y, rest))).toReal *
          (f (e.symm (x, y, rest) i) * g (e.symm (x, y, rest) j)) =
        ((μ x).toReal * f x) * ((μ y).toReal * g y) := by
    intro x y
    have hterm : ∀ rest : {k : Fin m // k ≠ i ∧ k ≠ j} → α,
        ((PMF.iid μ m) (e.symm (x, y, rest))).toReal *
          (f (e.symm (x, y, rest) i) * g (e.symm (x, y, rest) j)) =
        (((μ x).toReal * f x) * ((μ y).toReal * g y)) *
          ∏ k : {k : Fin m // k ≠ i ∧ k ≠ j}, (μ (rest k)).toReal := by
      intro rest
      have h1 : e.symm (x, y, rest) i = x := by simp [e]
      have h2 : e.symm (x, y, rest) j = y := by simp [e, Ne.symm hij]
      rw [h1, h2, PMF.iid_apply, ENNReal.toReal_prod]
      have hsp : (Finset.univ : Finset (Fin m)) =
          insert i (insert j (Finset.univ.filter fun k : Fin m => k ≠ i ∧ k ≠ j)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        tauto
      rw [hsp, Finset.prod_insert (by simp [hij]), Finset.prod_insert (by simp), h1, h2]
      have hsub : ∏ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ i ∧ k ≠ j),
            (μ (e.symm (x, y, rest) k)).toReal =
          ∏ k : {k : Fin m // k ≠ i ∧ k ≠ j}, (μ (rest k)).toReal := by
        rw [Finset.prod_subtype (p := fun k : Fin m => k ≠ i ∧ k ≠ j)
          (Finset.univ.filter fun k : Fin m => k ≠ i ∧ k ≠ j) (fun _ => by simp)]
        exact Finset.prod_congr rfl fun ⟨k, hk1, hk2⟩ _ => by simp [e, hk1, hk2]
      rw [hsub]; ring
    simp_rw [hterm, ← Finset.mul_sum, hrest, mul_one]
  simp_rw [Fintype.sum_prod_type, hinner, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem iid_sum_sq_expectation {α : Type*} [Fintype α]
    (μ : PMF α) (m : ℕ) (g : α → ℝ) (hzero : ∑ x : α, (μ x).toReal * g x = 0) :
    ∑ v : Fin m → α, ((PMF.iid μ m) v).toReal * (∑ i : Fin m, g (v i)) ^ 2 =
      (m : ℝ) * ∑ x : α, (μ x).toReal * (g x) ^ 2 := by
  have hsq : ∀ v : Fin m → α,
      ((PMF.iid μ m) v).toReal * (∑ i : Fin m, g (v i)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ((PMF.iid μ m) v).toReal * (g (v i) * g (v j)) := fun v => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin m,
      ∑ v : Fin m → α, ∑ j : Fin m, ((PMF.iid μ m) v).toReal * (g (v i) * g (v j)) =
        ∑ x : α, (μ x).toReal * (g x) ^ 2 := by
    intro i
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin m,
        ∑ v : Fin m → α, ((PMF.iid μ m) v).toReal * (g (v i) * g (v j)) =
          if j = i then ∑ x : α, (μ x).toReal * (g x) ^ 2 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]
        simp_rw [← sq]
        exact iid_expect_coord_eq' μ j (fun x => (g x) ^ 2)
      · simp only [hji, ↓reduceIte]
        rw [iid_expect_pair_ne μ (Ne.symm hji) g g, hzero, zero_mul]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact Chebyshev concentration of the empirical density `ovBitCount X / (n * d)` around `p`,
uniform over all `p ∈ [0, 1]` and all `n, d ≥ 1`. -/
theorem ovBitCount_concentrates {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((ovDistribution n d p hp0 hp1).toOuterMeasure
      {ω | (n : ℝ) ^ (-(0.4 : ℝ)) ≤
        |(ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ) - p|}).toReal ≤
      (n : ℝ) ^ (-(0.2 : ℝ)) := by
  classical
  have hmap : (ovDistribution n d p hp0 hp1).map Prod.fst =
      PMF.iid (bernoulliVecPMF d p hp0 hp1) n := by
    rw [ovDistribution_eq_pair, PMF.map_bind]
    simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind, PMF.bind_const,
      PMF.bind_pure]
  have hproj :
      (ovDistribution n d p hp0 hp1).toOuterMeasure
          {ω | (n : ℝ) ^ (-(0.4 : ℝ)) ≤
            |(ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ) - p|} =
        (PMF.iid (bernoulliVecPMF d p hp0 hp1) n).toOuterMeasure
          {X | (n : ℝ) ^ (-(0.4 : ℝ)) ≤
            |(ovBitCount X : ℝ) / ((n * d : ℕ) : ℝ) - p|} := by
    conv_rhs => rw [← hmap]
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [hproj]
  -- Mean zero & variance `p(1 - p)` on a single `Bernoulli(p)` bit
  let gBit : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
  have hgBit_zero : ∑ b : Bool, (bernoulliBitPMF p hp0 hp1 b).toReal * gBit b = 0 := by
    simp only [Fintype.sum_bool, bernoulliBitPMF_true_toReal, bernoulliBitPMF_false_toReal,
      gBit, ↓reduceIte, Bool.false_eq_true]; ring
  have hgBit_sq : ∑ b : Bool, (bernoulliBitPMF p hp0 hp1 b).toReal * (gBit b) ^ 2 =
    p * (1 - p) := by
    simp only [Fintype.sum_bool, bernoulliBitPMF_true_toReal, bernoulliBitPMF_false_toReal,
      gBit, ↓reduceIte, Bool.false_eq_true]; ring
  -- Mean zero & variance `d * p * (1 - p)` on one vector `v : Fin d → Bool`
  let gVec : (Fin d → Bool) → ℝ := fun v => ∑ k : Fin d, gBit (v k)
  have hgVec_zero : ∑ v : Fin d → Bool, (bernoulliVecPMF d p hp0 hp1 v).toReal * gVec v = 0 := by
    rw [bernoulliVecPMF_eq_iid]
    simp_rw [gVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => (iid_expect_coord_eq' _ k gBit).trans hgBit_zero
  have hgVec_sq : ∑ v : Fin d → Bool, (bernoulliVecPMF d p hp0 hp1 v).toReal * (gVec v) ^ 2 =
      (d : ℝ) * (p * (1 - p)) := by
    rw [bernoulliVecPMF_eq_iid, iid_sum_sq_expectation _ d gBit hgBit_zero, hgBit_sq]
  -- Variance `n * d * p * (1 - p) ≤ n * d / 4` on `X : Fin n → Fin d → Bool`
  have hvar : ∑ X : Fin n → Fin d → Bool,
      ((PMF.iid (bernoulliVecPMF d p hp0 hp1) n) X).toReal *
        ((ovBitCount X : ℝ) - p * ((n * d : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ) * (d : ℝ) / 4 := by
    have hdiff : ∀ X : Fin n → Fin d → Bool,
        (ovBitCount X : ℝ) - p * ((n * d : ℕ) : ℝ) = ∑ i : Fin n, gVec (X i) := fun X => by
      simp only [ovBitCount, gVec, gBit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]; ring
    simp_rw [hdiff]
    rw [iid_sum_sq_expectation _ n gVec hgVec_zero, hgVec_sq]
    have hp_quarter : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
    have hnd_nn : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
    nlinarith only [hp_quarter, hnd_nn]
  -- Markov on `Z²`
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnd_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hd
  set T : ℝ := ((n * d : ℕ) : ℝ) * (n : ℝ) ^ (-(0.4 : ℝ))
  have hT_pos : 0 < T := by positivity
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hpt : ∀ X : Fin n → Fin d → Bool,
      T ^ 2 * (((PMF.iid (bernoulliVecPMF d p hp0 hp1) n) X).toReal *
        if X ∈ {X | (n : ℝ) ^ (-(0.4 : ℝ)) ≤
          |(ovBitCount X : ℝ) / ((n * d : ℕ) : ℝ) - p|} then (1 : ℝ) else 0) ≤
      ((PMF.iid (bernoulliVecPMF d p hp0 hp1) n) X).toReal *
        ((ovBitCount X : ℝ) - p * ((n * d : ℕ) : ℝ)) ^ 2 := by
    intro X
    by_cases hE : (n : ℝ) ^ (-(0.4 : ℝ)) ≤ |(ovBitCount X : ℝ) / ((n * d : ℕ) : ℝ) - p|
    · simp only [Set.mem_ofPred_eq, ite_eq_left hE, mul_one]
      have habs : T ≤ |(ovBitCount X : ℝ) - p * ((n * d : ℕ) : ℝ)| := by
        have h1 : ((ovBitCount X : ℝ) / ((n * d : ℕ) : ℝ) - p) * ((n * d : ℕ) : ℝ) =
            (ovBitCount X : ℝ) - p * ((n * d : ℕ) : ℝ) := by field_simp
        rw [← h1, abs_mul, abs_of_pos hnd_pos]
        dsimp only [T]; nlinarith only [hE, hnd_pos]
      have hsq : T ^ 2 ≤ ((ovBitCount X : ℝ) - p * ((n * d : ℕ) : ℝ)) ^ 2 := by
        rw [← sq_abs ((ovBitCount X : ℝ) - p * ((n * d : ℕ) : ℝ))]
        exact pow_le_pow_left₀ hT_pos.le habs 2
      have hμ_nn : 0 ≤ ((PMF.iid (bernoulliVecPMF d p hp0 hp1) n) X).toReal :=
        ENNReal.toReal_nonneg
      nlinarith only [hsq, hμ_nn]
    · simp only [Set.mem_ofPred_eq, ite_eq_right hE, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum : T ^ 2 * ∑ X : Fin n → Fin d → Bool,
      ((PMF.iid (bernoulliVecPMF d p hp0 hp1) n) X).toReal *
        (if X ∈ {X | (n : ℝ) ^ (-(0.4 : ℝ)) ≤
          |(ovBitCount X : ℝ) / ((n * d : ℕ) : ℝ) - p|} then (1 : ℝ) else 0) ≤
      (n : ℝ) * (d : ℝ) / 4 := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun X _ => hpt X).trans hvar
  have hT2_mul : T ^ 2 * (n : ℝ) ^ (-(0.2 : ℝ)) = (n : ℝ) * (d : ℝ) ^ 2 := by
    dsimp only [T]
    rw [Nat.cast_mul, mul_pow, mul_pow, mul_assoc]
    have hrpow : ((n : ℝ) ^ (-(0.4 : ℝ))) ^ 2 * (n : ℝ) ^ (-(0.2 : ℝ)) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(0.4 : ℝ))) 2, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
      norm_num
      exact Real.rpow_neg_one (n : ℝ)
    rw [hrpow]
    field_simp
  have hnd_le : (n : ℝ) * (d : ℝ) / 4 ≤ T ^ 2 * (n : ℝ) ^ (-(0.2 : ℝ)) := by
    rw [hT2_mul]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_ge1]
    nlinarith only [hd_le, hn_pos, hd_pos]
  nlinarith only [hsum, hnd_le, sq_pos_of_pos hT_pos]

/-! ### 2. Realized `sumXBitsProg` (`O(n * d)` steps) -/

/-- Inner step summing one coordinate `mem[base + k]` into `acc`. -/
def sumXRowStep (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let base := Prod.fst x
  let k := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  let bit ← Memory.read (base + k)
  pure (k + 1, acc + bit)

/-- Safety predicate for `sumXRowStep`. -/
abbrev SumXRowSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let base := Prod.fst x
  let k := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  Fits w (base + k) ∧ Fits w (k + 1) ∧ Fits w (acc + s.mem (base + k))

theorem sumXRowStep_realizes :
    Realizes .exact sumXRowStep (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) SumXRowSafe (fun _ _ => 0) := by
  unfold sumXRowStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2

/-- Outer step summing all `d` bits of vector `X i` at `3 + i * d`. -/
def sumXOuterStep (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let d := Prod.fst x
  let i := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  let res ← iterate sumXRowStep (3 + i * d) d (0, acc)
  pure (i + 1, Prod.snd res)

/-- Safety predicate for `sumXOuterStep`. -/
abbrev SumXOuterSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let d := Prod.fst x
  let i := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  Fits w 3 ∧ Fits w (3 + i * d) ∧ Fits w (i + 1) ∧
  iterationSafe sumXRowStep SumXRowSafe w (3 + i * d) d (0, acc) s

theorem sumXOuterStep_realizes :
    Realizes .exact sumXOuterStep (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) SumXOuterSafe (fun x _ => Prod.fst x) := by
  unfold sumXOuterStep
  realize [sumXRowStep_realizes]
  all_goals first
    | exact h.2.2.1
    | exact iterationSafe_imp h.2.2.2 (fun _ => rfl) (fun _ _ hs => ⟨h.2.1, hs⟩)

/-- Computes `ovBitCount X` from `vecPairInput X Y` in `O(n * d)` steps without mutating memory. -/
def sumXBitsProg (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := Prod.fst x
  let d := Prod.snd x
  let res ← iterate sumXOuterStep d n (0, 0)
  pure (Prod.snd res)

/-- Safety predicate for `sumXBitsProg`. -/
abbrev SumXBitsSafe (w : ℕ) (x : ℕ × ℕ) (s : Memory.State) : Prop :=
  iterationSafe sumXOuterStep SumXOuterSafe w (Prod.snd x) (Prod.fst x) (0, 0) s

theorem sumXBitsProg_realizes :
    Realizes .exact sumXBitsProg (appendWords wordWords wordWords) wordWords
      SumXBitsSafe (fun x _ => Prod.fst x * (Prod.snd x + 1)) := by
  unfold sumXBitsProg
  realize [sumXOuterStep_realizes]
  all_goals first
    | exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
    | (simp only [iterationWork_const]; omega)

/-- Exact specification of `sumXBitsProg` on `vecPairInput X Y`. -/
theorem sumXBitsProg_spec {w n d : ℕ} (X : Fin n → Fin d → Bool) (s₀ : Memory.State)
    (hfr : 3 + n * d ≤ s₀.frontier)
    (hX : ∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0)
    (hfit : Fits w (3 + n * d + n + d + 16)) :
    SumXBitsSafe w (n, d) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (sumXBitsProg (n, d))) ∧
    memoryCost (sumXBitsProg (n, d)) s₀ ≤ n * d ∧
    (Memory.spec 0).clientState s₀ (sumXBitsProg (n, d)) = s₀ ∧
    (Memory.spec 0).clientResult s₀ (sumXBitsProg (n, d)) = ovBitCount X := by
  let rowSum : Fin n → ℕ := fun i => ∑ k : Fin d, if X i k then 1 else 0
  have hrow_le : ∀ i : Fin n, rowSum i ≤ d := fun i => by
    calc rowSum i ≤ ∑ _k : Fin d, 1 := Finset.sum_le_sum fun k _ => by cases X i k <;> decide
      _ = d := by simp
  let InvOut : ℕ → (ℕ × ℕ) → Memory.State → Prop := fun iDone cur st =>
    st = s₀ ∧ cur.1 = iDone ∧
    cur.2 = ∑ i ∈ Finset.range iDone, if hi : i < n then rowSum ⟨i, hi⟩ else 0
  have hitOut := iterate_spec_full (w := w) sumXOuterStep SumXOuterSafe
    (fun x _ => Prod.fst x) d d d n InvOut
    (fun i hi cur st hinv => by
      obtain ⟨hst, h1, h2⟩ := hinv
      subst st
      rcases cur with ⟨i', acc₀⟩
      dsimp only at h1 h2; subst i'
      have hi_nd : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
      rw [Nat.add_one_mul] at hi_nd
      have hacc_le : acc₀ ≤ i * d := by
        rw [h2]
        calc ∑ j ∈ Finset.range i, (if hj : j < n then rowSum ⟨j, hj⟩ else 0)
            ≤ ∑ _j ∈ Finset.range i, d := Finset.sum_le_sum fun j _ => by
              split_ifs with hj
              · exact hrow_le ⟨j, hj⟩
              · exact Nat.zero_le d
          _ = i * d := by simp
      let InvIn : ℕ → (ℕ × ℕ) → Memory.State → Prop := fun kDone cur1 st1 =>
        st1 = s₀ ∧ cur1.1 = kDone ∧
        cur1.2 = acc₀ +
          ∑ k ∈ Finset.range kDone, if hk : k < d then (if X ⟨i, hi⟩ ⟨k, hk⟩ then 1 else 0) else 0
      have hitIn := iterate_spec_full (w := w) sumXRowStep SumXRowSafe (fun _ _ => 0)
        (3 + i * d) 1 0 d InvIn
        (fun k hk cur1 st1 hinv1 => by
          obtain ⟨hst1, hk1, hk2⟩ := hinv1
          subst st1
          rcases cur1 with ⟨k', acc1⟩
          dsimp only at hk1 hk2; subst k'
          have hbit : s₀.mem (3 + i * d + k) = if X ⟨i, hi⟩ ⟨k, hk⟩ then 1 else 0 :=
            hX ⟨i, hi⟩ ⟨k, hk⟩
          have hacc1_le : acc1 ≤ acc₀ + k := by
            rw [hk2]
            have hle : ∑ j ∈ Finset.range k,
                (if hj : j < d then (if X ⟨i, hi⟩ ⟨j, hj⟩ then 1 else 0) else 0) ≤ k := by
              calc _ ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => by
                    by_cases hj : j < d
                    · simp only [hj, ↓reduceDIte]; cases X ⟨i, hi⟩ ⟨j, hj⟩ <;> decide
                    · simp only [hj, ↓reduceDIte]; decide
                _ = k := by simp
            omega
          have hstep : sumXRowStep (3 + i * d, (k, acc1)) =
              (Memory.read (3 + i * d + k) >>= fun bit => pure (k + 1, acc1 + bit)) := rfl
          refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
              by dsimp only; rw [hbit]
                 cases X ⟨i, hi⟩ ⟨k, hk⟩ <;>
                   simp only [↓reduceIte, Bool.false_eq_true] <;> exact hfit.of_le (by omega)⟩,
            ?_, ?_, le_rfl, ?_⟩
          · rw [hstep]; exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
          · rw [hstep, memoryCost_bind', memoryCost_read, memoryCost_pure]
          · rw [hstep, StateTransitionSpec.clientState_bind, clientState_read,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_bind,
              clientResult_read, StateTransitionSpec.clientResult_pure, hbit]
            refine ⟨rfl, rfl, ?_⟩
            dsimp only; rw [hk2, Finset.sum_range_succ, Nat.add_assoc]; simp [hk])
        (0, acc₀) s₀ ⟨rfl, rfl, by simp⟩
      have hstep : sumXOuterStep (d, (i, acc₀)) =
          (iterate sumXRowStep (3 + i * d) d (0, acc₀) >>= fun res => pure (i + 1, res.2)) := rfl
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
          hfit.of_le (by dsimp only; omega), hitIn.1⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep]; exact validHistory_bind_step hitIn.2.1 (validHistory_pure w _ _)
      · rw [hstep, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        simpa only [Nat.mul_one] using hitIn.2.2.1
      · rw [hstep, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        refine ⟨hitIn.2.2.2.2.1, rfl, ?_⟩
        dsimp only; rw [hitIn.2.2.2.2.2.2, h2, Finset.sum_range_succ, dite_eq_left hi]
        congr 1
        dsimp only [rowSum]
        rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : k < d then (if X ⟨i, hi⟩ ⟨k,
          hk⟩ then 1 else 0) else 0)]
        exact Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceDIte])
    (0, 0) s₀ ⟨rfl, rfl, by simp⟩
  have hprog : sumXBitsProg (n, d) =
      (iterate sumXOuterStep d n (0, 0) >>= fun res => pure res.2) := rfl
  refine ⟨hitOut.1, ?_, ?_, ?_, ?_⟩
  · rw [hprog]; exact validHistory_bind_step hitOut.2.1 (validHistory_pure w _ _)
  · rw [hprog, memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hitOut.2.2.1
  · rw [hprog, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hitOut.2.2.2.2.1
  · rw [hprog, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
      hitOut.2.2.2.2.2.2]
    dsimp only [ovBitCount]
    rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < n then rowSum ⟨i, hi⟩ else 0)]
    exact Finset.sum_congr rfl fun i _ => by simp only [i.isLt, ↓reduceDIte, rowSum]

/-! ### 3. Realized `ovEasyYesProg` (`O(n^1.8 * (d + 1))` steps) -/

/-- Checks all pairs in `[0, m) × [0, m)` where `m = min n (2 ^ (9 * ⌊log₂ n⌋ / 10 + 2))`. -/
def ovEasyYesProg (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := Prod.fst x
  let d := Prod.snd x
  let L ← log2Prog n
  let expM := (9 * L) / 10 + 2
  let p2 ← powProg (2, expM)
  let m := if p2 < n then p2 else n
  let bestPtr ← Memory.alloc 4
  let _ ← bruteRectProg false ⟨n, d, 0, m, 0, m, bestPtr⟩
  let found ← Memory.read bestPtr
  if found = 0 then
    pure 0
  else
    let bi ← Memory.read (bestPtr + 2)
    let bj ← Memory.read (bestPtr + 3)
    pure (1 + bi * n + bj)

/-- Safety predicate for `ovEasyYesProg`. -/
abbrev OVEasyYesSafe (w : ℕ) (x : ℕ × ℕ) (s : Memory.State) : Prop :=
  let n := Prod.fst x
  let d := Prod.snd x
  let L := (Memory.spec 0).clientResult s (log2Prog n)
  let s1 := (Memory.spec 0).clientState s (log2Prog n)
  let expM := (9 * L) / 10 + 2
  let p2 := (Memory.spec 0).clientResult s1 (powProg (2, expM))
  let s2 := (Memory.spec 0).clientState s1 (powProg (2, expM))
  let m := if p2 < n then p2 else n
  let bestPtr := s2.frontier
  let s3 := (Memory.spec 0).clientState s2 (Memory.alloc 4)
  let s4 := (Memory.spec 0).clientState s3 (bruteRectProg false ⟨n, d, 0, m, 0, m, bestPtr⟩)
  let found := s4.mem bestPtr
  let bi := s4.mem (bestPtr + 2)
  let bj := s4.mem (bestPtr + 3)
  Fits w 10 ∧ Fits w (9 * L) ∧ Fits w expM ∧ Fits w 4 ∧
  Log2Safe w n s ∧ PowSafe w (2, expM) s1 ∧
  BruteRectSafe false w ⟨n, d, 0, m, 0, m, bestPtr⟩ s3 ∧
  (found ≠ 0 → Fits w (bestPtr + 3) ∧ Fits w (1 + bi * n + bj))

/-- Work function for `ovEasyYesProg`. -/
def ovEasyYesWork (x : ℕ × ℕ) (s : Memory.State) : ℕ :=
  let n := Prod.fst x
  let d := Prod.snd x
  let L := (Memory.spec 0).clientResult s (log2Prog n)
  let s1 := (Memory.spec 0).clientState s (log2Prog n)
  let expM := (9 * L) / 10 + 2
  let p2 := (Memory.spec 0).clientResult s1 (powProg (2, expM))
  let m := if p2 < n then p2 else n
  n + expM + m * (m * (d + 1) + 1)

theorem ovEasyYesProg_realizes :
    Realizes .exact ovEasyYesProg (appendWords wordWords wordWords) wordWords
      OVEasyYesSafe ovEasyYesWork := by
  unfold ovEasyYesProg
  realize [log2Prog_realizes, powProg_realizes, bruteRectProg_realizes false]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.1
    | exact h.1.of_le (by decide)
    | exact (h.2.2.2.2.2.2.2 (by assumption)).1
    | exact (h.2.2.2.2.2.2.2 (by assumption)).1.of_le (by omega)
    | exact (h.2.2.2.2.2.2.2 (by assumption)).2
    | (dsimp only [ovEasyYesWork]; omega)
    | omega

/-- Exact specification of `ovEasyYesProg` on `vecPairInput X Y`. -/
theorem ovEasyYesProg_spec {w n d : ℕ} (X Y : Fin n → Fin d → Bool) (s₀ : Memory.State)
    (hfr : s₀.frontier = 3 + 2 * (n * d))
    (hX : ∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0)
    (hY : ∀ (j : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0)
    (hfit : Fits w (4 * (n * d) + 2 ^ ((9 * Nat.log 2 n) / 10 + 2) +
      n * n + 10 * Nat.log 2 n + 4 * n + 4 * d + 64)) :
    let m := min n (2 ^ ((9 * Nat.log 2 n) / 10 + 2))
    OVEasyYesSafe w (n, d) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (ovEasyYesProg (n, d))) ∧
    memoryCost (ovEasyYesProg (n, d)) s₀ ≤ m * (m * (2 * d + 4)) + 8 ∧
    ovEasyYesWork (n, d) s₀ ≤ n + (9 * Nat.log 2 n) / 10 + 2 + m * (m * (d + 1) + 1) ∧
    ((∃ i j : Fin n, i.val < m ∧ j.val < m ∧ bitInnerProd (X i) (Y j) = 0) →
      ovAccepts (X, Y) (decodeOVOutput n ((Memory.spec 0).clientResult s₀ (ovEasyYesProg (n,
        d))))) := by
  dsimp only
  set L := Nat.log 2 n
  set expM := (9 * L) / 10 + 2
  set p2 := 2 ^ expM
  set m := min n p2
  have hm_if : (if p2 < n then p2 else n) = m := by
    simp only [m, Nat.min_def]; split_ifs <;> omega
  have hlog := log2Prog_spec (w := w) n s₀ (hfit.of_le (by omega))
  have hpow := powProg_spec (w := w) 2 expM s₀
    (hfit.of_le (by rw [show (max 1 2 : ℕ) = 2 from rfl]; omega))
  set bestPtr := s₀.frontier
  have hbp_eq : bestPtr = 3 + 2 * (n * d) := hfr
  let s3 : Memory.State := ⟨clear s₀.mem bestPtr 4, bestPtr + 4⟩
  have hcs_alloc : (Memory.spec 0).clientState s₀ (Memory.alloc 4) = s3 := rfl
  have hcr_alloc : (Memory.spec 0).clientResult s₀ (Memory.alloc 4) = bestPtr := rfl
  have hbest0 : BestInv false X Y bestPtr (fun _ _ => False) s3.mem := by
    rw [BestInv_false_iff]
    have hc0 : s3.mem bestPtr = 0 := clear_of_owns (by simp [Block.Owns])
    exact ⟨Or.inl hc0, fun h => absurd hc0 (by omega), fun _ _ hf _ => hf.elim⟩
  have hbr := bruteRectProg_spec false (w := w) (iStart := 0) (iLen := m) (jStart := 0) (jLen := m)
    (bestPtr := bestPtr) X Y (fun _ _ => False) s3 (by dsimp only [m]; omega)
      (by dsimp only [m]; omega)
    (by omega) le_rfl
    (fun a k => by
      have ha : (a.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d a.isLt
      rw [Nat.add_one_mul] at ha
      change clear s₀.mem bestPtr 4 (3 + a.val * d + k.val) = _
      rw [clear_of_not_owns (by simp [Block.Owns]; omega)]; exact hX a k)
    (fun b k => by
      have hb : (b.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d b.isLt
      rw [Nat.add_one_mul] at hb
      change clear s₀.mem bestPtr 4 (3 + n * d + b.val * d + k.val) = _
      rw [clear_of_not_owns (by simp [Block.Owns]; omega)]; exact hY b k)
    hbest0 (hfit.of_le (by omega))
  let s4 := (Memory.spec 0).clientState s3 (bruteRectProg false ⟨n, d, 0, m, 0, m, bestPtr⟩)
  have hbest4 : BestInv false X Y bestPtr (fun a b => a.val < m ∧ b.val < m) s4.mem :=
    BestInv_mono (fun a b hab => Or.inr ⟨Nat.zero_le _, by simpa using hab.1,
      Nat.zero_le _, by simpa using hab.2⟩) hbr.2.2.2.2.2
  have hs4_fr : s4.frontier = bestPtr + 4 := hbr.2.2.2.1
  have hprog : ovEasyYesProg (n, d) =
      (log2Prog n >>= fun L' =>
        powProg (2, (9 * L') / 10 + 2) >>= fun p2' =>
        Memory.alloc 4 >>= fun bp =>
        bruteRectProg false ⟨n, d, 0, if p2' < n then p2' else n, 0, if p2' < n then p2' else n,
          bp⟩ >>= fun _ =>
        Memory.read bp >>= fun found =>
        if found = 0 then pure 0
        else Memory.read (bp + 2) >>= fun bi =>
          Memory.read (bp + 3) >>= fun bj => pure (1 + bi * n + bj)) := rfl
  have hfound_fit : s4.mem bestPtr ≠ 0 →
      Fits w (bestPtr + 3) ∧ Fits w (1 + s4.mem (bestPtr + 2) * n + s4.mem (bestPtr + 3)) := by
    intro hf
    rw [BestInv_false_iff] at hbest4
    have hf1 : s4.mem bestPtr = 1 := by
      rcases hbest4.1 with h0 | h1
      · exact absurd h0 hf
      · exact h1
    obtain ⟨bi, bj, hbi, hbj, _⟩ := hbest4.2.1 hf1
    rw [hbi, hbj]
    have hm_le : bi.val * n ≤ n * n := Nat.mul_le_mul_right n bi.isLt.le
    exact ⟨hfit.of_le (by omega), hfit.of_le (by have := bj.isLt; omega)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [OVEasyYesSafe]
    rw [hlog.2.2.2.1, hlog.2.2.2.2, hpow.2.2.2.1, hpow.2.2.2.2, hm_if, hcs_alloc]
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hlog.1, hpow.1, hbr.1, hfound_fit⟩
  · rw [hprog]
    refine validHistory_bind_step hlog.2.1 ?_
    rw [clientState_width, clientResult_width, hlog.2.2.2.1, hlog.2.2.2.2]
    refine validHistory_bind_step hpow.2.1 ?_
    rw [clientState_width, clientResult_width, hpow.2.2.2.1, hpow.2.2.2.2, hm_if]
    refine validHistory_bind_step (validHistory_alloc (hfit.of_le (by omega))) ?_
    rw [clientState_width, clientResult_width, hcs_alloc, hcr_alloc]
    refine validHistory_bind_step hbr.2.1 ?_
    rw [clientState_width]
    refine validHistory_read_bind (by rw [hs4_fr]; omega) ?_
    split_ifs with hf
    · exact validHistory_pure w _ _
    · refine validHistory_read_bind (by rw [hs4_fr]; omega)
        (validHistory_read_bind (by rw [hs4_fr]; omega) (validHistory_pure w _ _))
  · rw [hprog, memoryCost_bind', hlog.2.2.1, clientState_width 0, hlog.2.2.2.1, hlog.2.2.2.2,
      memoryCost_bind', hpow.2.2.1, clientState_width 0, hpow.2.2.2.1, hpow.2.2.2.2, hm_if,
      memoryCost_bind', memoryCost_alloc, clientState_width 0, hcs_alloc, hcr_alloc,
      memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_read,
      clientState_read, clientResult_read]
    have hmc_br := hbr.2.2.1
    split_ifs
    · rw [memoryCost_pure]; omega
    · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, memoryCost_pure]; omega
  · dsimp only [ovEasyYesWork]
    rw [hlog.2.2.2.1, hlog.2.2.2.2, hpow.2.2.2.2, hm_if]
    exact le_rfl
  · intro ⟨i, j, hi, hj, horth⟩
    rw [hprog, StateTransitionSpec.clientResult_bind, hlog.2.2.2.1, hlog.2.2.2.2,
      StateTransitionSpec.clientResult_bind, hpow.2.2.2.1, hpow.2.2.2.2, hm_if,
      StateTransitionSpec.clientResult_bind, hcs_alloc, hcr_alloc,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      clientState_read, clientResult_read]
    rw [BestInv_false_iff] at hbest4
    have hf1 : s4.mem bestPtr = 1 := hbest4.2.2 i j ⟨hi, hj⟩ horth
    have hf_ne : s4.mem bestPtr ≠ 0 := by omega
    rw [ite_eq_right hf_ne, StateTransitionSpec.clientResult_bind, clientState_read,
      clientResult_read, StateTransitionSpec.clientResult_bind, clientState_read,
      clientResult_read, StateTransitionSpec.clientResult_pure]
    obtain ⟨bi, bj, hbi, hbj, hbi_orth⟩ := hbest4.2.1 hf1
    rw [hbi, hbj, decodeOVOutput_pair, ovAccepts_some]
    exact hbi_orth

/-! ### 4. Uniform Three-Branch Case-2 Word-RAM Dispatch (`ovPolyDispatchProgram_spec`) -/

/-- **Case-2 Three-Branch OV Word-RAM Program**: for any fixed positive parameters
`(K_q, K_s, K_b, num1, den1, num2, den2)`, constructs ONE `p`-agnostic, uniform, width-blind,
rand-free `Program .standard R` that reads `(n, d)`, computes `sX = ovBitCount X`, and dispatches:
- if `sX² * den1 ≤ num1 * (n * d)²`: runs `ovEasyYesProg (n, d)`;
- else if `num2 * (n * d)² ≤ sX² * den2`: outputs `0` (`none`);
- else: runs `polyMethodCode_spec false K_q K_s K_b 0 1` with `(n, d, sX)`. -/
theorem ovPolyDispatchProgram_spec (K_q K_s K_b num1 den1 num2 den2 : ℕ) :
    ∃ R C : ℕ, ∃ prog : Program .standard R, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (W n d : ℕ) (X Y : Fin n → Fin d → Bool),
        0 < K_q → 0 < K_s → 0 < K_b →
        let sX := ovBitCount X
        let ep := expectedPolyParams K_q K_s K_b 0 1 false n d sX
        let st := expectedLoopState K_q K_s K_b 0 1 false n d sX (3 + 2 * (n * d))
        let B := 2 * ep.aNat * ep.q + ep.bNat + 1
        let m := min n (2 ^ ((9 * Nat.log 2 n) / 10 + 2))
        st.M_tot ^ 10 ≤ st.N → 10 ^ 50 ≤ st.N →
        Fits W (2 * (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) +
          16 * (st.s + 1) * B ^ (st.q + 1) + 10 * Nat.clog 4 st.M_tot + 4 * st.d4 +
          2 * sX * sX + 2 * sX + 2 * (n * n * d) + 4 * (n * n) + 2 * (0 * d) + 0 + 1 +
          4 * n + 4 * d + 4 * st.N + 4 * st.q + K_q + K_s + K_b + 64) →
        Fits W (4 * (n * d) + 2 ^ ((9 * Nat.log 2 n) / 10 + 2) +
          n * n + 10 * Nat.log 2 n + 4 * n + 4 * d + 64) →
        Fits W ((n * d) * (n * d) * (num1 + den1 + num2 + den2 + 4) +
          num1 + den1 + num2 + den2 + 64) →
        ∃ out t,
          Executes W prog (State.init (vecPairInput X Y)) out t ∧
          t ≤ C * (polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param +
            m * m * (d + 1) + n * d + n + 1) ∧
          (sX * sX * den1 ≤ (n * d) * (n * d) * num1 →
            (∃ i j : Fin n, i.val < m ∧ j.val < m ∧ bitInnerProd (X i) (Y j) = 0) →
            ovAccepts (X, Y) (decodeOVOutput n out)) ∧
          (num1 * ((n * d) * (n * d)) < sX * sX * den1 →
            (n * d) * (n * d) * num2 ≤ sX * sX * den2 →
            (∀ i j : Fin n, bitInnerProd (X i) (Y j) ≠ 0) →
            ovAccepts (X, Y) (decodeOVOutput n out)) ∧
          (num1 * ((n * d) * (n * d)) < sX * sX * den1 →
            sX * sX * den2 < (n * d) * (n * d) * num2 →
            ovTotalHits st.s (ovEstShift n d sX) st.q X Y ≤ ep.budget →
            ovAccepts (X, Y) (decodeOVOutput n out)) := by
  obtain ⟨nSum, CSum, emitSum, hSum⟩ := sumXBitsProg_realizes
  obtain ⟨nEasy, CEasy, emitEasy, hEasy⟩ := ovEasyYesProg_realizes
  obtain ⟨rPoly, CPoly, pN, pD, pSX, pRet, polyCode, hp_nd, hp_ns, hp_ds, hnw_poly, hpoly⟩ :=
    polyMethodCode_spec false K_q K_s K_b 0 1
  -- Disjoint register layout: 12 control registers + 3 isolated subroutine banks
  let rCtrl : ℕ := 12
  let rSum : ℕ := 1 + 2 + (1 + nSum + 1)
  let rEasy : ℕ := 1 + 2 + (1 + nEasy + 1)
  let R : ℕ := rCtrl + rSum + rEasy + rPoly
  let nReg : Fin R := ⟨0, by omega⟩
  let dReg : Fin R := ⟨1, by omega⟩
  let sXReg : Fin R := ⟨2, by omega⟩
  let frReg : Fin R := ⟨3, by omega⟩
  let ndSqReg : Fin R := ⟨4, by omega⟩
  let sXSqReg : Fin R := ⟨5, by omega⟩
  let lhsReg : Fin R := ⟨6, by omega⟩
  let rhsReg : Fin R := ⟨7, by omega⟩
  let tmpReg : Fin R := ⟨8, by omega⟩
  let oneReg : Fin R := ⟨9, by omega⟩
  let retReg : Fin R := ⟨10, by omega⟩
  let zeroReg : Fin R := ⟨11, by omega⟩
  let offSum : ℕ := rCtrl
  let offEasy : ℕ := offSum + rSum
  let offPoly : ℕ := offEasy + rEasy
  let sumBank : Fin rSum → Fin R := fun i => ⟨offSum + i.val, by omega⟩
  let easyBank : Fin rEasy → Fin R := fun i => ⟨offEasy + i.val, by omega⟩
  let polyBank : Fin rPoly → Fin R := fun i => ⟨offPoly + i.val, by omega⟩
  let sumFr : Fin rSum := ⟨0, by omega⟩
  let sumSrc : Fin 2 → Fin rSum := fun i => ⟨1 + i.val, by omega⟩
  let sumTmp : Fin (1 + nSum + 1) → Fin rSum := fun j => ⟨1 + (1 + 1) + j.val, by omega⟩
  let sumOut : Fin rSum := sumTmp (Fin.castAdd (nSum + 1) (0 : Fin 1))
  let sumCode : Code .standard rSum := (emitSum sumFr sumSrc sumTmp).mapSimulates .exactStandard
  let easyFr : Fin rEasy := ⟨0, by omega⟩
  let easySrc : Fin 2 → Fin rEasy := fun i => ⟨1 + i.val, by omega⟩
  let easyTmp : Fin (1 + nEasy + 1) → Fin rEasy := fun j => ⟨1 + (1 + 1) + j.val, by omega⟩
  let easyOut : Fin rEasy := easyTmp (Fin.castAdd (nEasy + 1) (0 : Fin 1))
  let easyCode : Code .standard rEasy :=
    (emitEasy easyFr easySrc easyTmp).mapSimulates .exactStandard
  -- Assemble the 3-branch code
  let setupCode : Code .standard R :=
    .seq (.op (.const zeroReg 0)) <|
    .seq (.op (.const oneReg 1)) <|
    .seq (.op (.load frReg zeroReg)) <|
    .seq (.op (.bin .add frReg frReg oneReg)) <|
    .seq (.op (.load nReg oneReg)) <|
    .seq (.op (.const tmpReg 2)) <|
    .seq (.op (.load dReg tmpReg)) <|
    .seq (.op (.copy (sumBank sumFr) frReg)) <|
    .seq (.op (.copy (sumBank (sumSrc 0)) nReg)) <|
    .seq (.op (.copy (sumBank (sumSrc 1)) dReg)) <|
    .seq (sumCode.rename sumBank) <|
    .seq (.op (.copy sXReg (sumBank sumOut))) <|
    .seq (.op (.bin .mul tmpReg nReg dReg)) <|
    .seq (.op (.bin .mul ndSqReg tmpReg tmpReg)) <|
    .seq (.op (.bin .mul sXSqReg sXReg sXReg)) <|
    .seq (.op (.const tmpReg den1)) <|
    .seq (.op (.bin .mul lhsReg sXSqReg tmpReg)) <|
    .seq (.op (.const tmpReg num1)) <|
    .seq (.op (.bin .mul rhsReg ndSqReg tmpReg))
         (.op (.bin .add rhsReg rhsReg oneReg))
  let easyBranch : Code .standard R :=
    .seq (.op (.copy (easyBank easyFr) frReg)) <|
    .seq (.op (.copy (easyBank (easySrc 0)) nReg)) <|
    .seq (.op (.copy (easyBank (easySrc 1)) dReg)) <|
    .seq (easyCode.rename easyBank)
         (.op (.copy retReg (easyBank easyOut)))
  let polyBranch : Code .standard R :=
    .seq (.op (.copy (polyBank pN) nReg)) <|
    .seq (.op (.copy (polyBank pD) dReg)) <|
    .seq (.op (.copy (polyBank pSX) sXReg)) <|
    .seq (polyCode.rename polyBank)
         (.op (.copy retReg (polyBank pRet)))
  let elseBranch : Code .standard R :=
    .seq (.op (.const tmpReg num2)) <|
    .seq (.op (.bin .mul lhsReg ndSqReg tmpReg)) <|
    .seq (.op (.const tmpReg den2)) <|
    .seq (.op (.bin .mul rhsReg sXSqReg tmpReg)) <|
    .seq (.op (.bin .add rhsReg rhsReg oneReg))
         (.branch (.lt lhsReg rhsReg) (.op (.const retReg 0)) polyBranch)
  let fullCode : Code .standard R :=
    .seq setupCode (.branch (.lt lhsReg rhsReg) easyBranch elseBranch)
  let prog : Program .standard R := stripRand (fullCode.program retReg)
  -- Injectivity & width-blindness
  have hsum_inj : sumBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [sumBank] at this; omega)
  have heasy_inj : easyBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [easyBank] at this; omega)
  have hpoly_inj : polyBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [polyBank] at this; omega)
  have hnw_sum : ¬sumCode.ReadsWidth := fun hr =>
    (hSum sumFr sumSrc sumTmp
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [sumTmp] at this; omega))
      (fun i j h => by have := congrArg Fin.val h; simp [sumSrc, sumTmp] at this; omega)
      (fun j h => by have := congrArg Fin.val h; simp [sumTmp, sumFr] at this)
      (fun i h => by have := congrArg Fin.val h; simp [sumSrc, sumFr] at this)).1
      (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_easy : ¬easyCode.ReadsWidth := fun hr =>
    (hEasy easyFr easySrc easyTmp
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [easyTmp] at this; omega))
      (fun i j h => by have := congrArg Fin.val h; simp [easySrc, easyTmp] at this; omega)
      (fun j h => by have := congrArg Fin.val h; simp [easyTmp, easyFr] at this)
      (fun i h => by have := congrArg Fin.val h; simp [easySrc, easyFr] at this)).1
      (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_full : ¬fullCode.ReadsWidth := by
    simp [fullCode, setupCode, easyBranch, polyBranch, elseBranch, Code.ReadsWidth,
      Op.ReadsWidth, Op.bin, Code.readsWidth_rename, hnw_sum, hnw_easy, hnw_poly]
  let C_tot : ℕ := 16 * CSum + 16 * CEasy + CPoly + 100
  refine ⟨R, C_tot, prog,
    not_readsWidth_stripRand (Code.not_readsWidth_program hnw_full _), isRandFree_stripRand _, ?_⟩
  intro W n d X Y hKq hKs hKb sX ep st B m hM10 hN50 hfit hfit_easy hfit_cmp
  have hn_ge1 : 1 ≤ n := by
    have : st.N ≤ n := by rw [expectedLoopState_N_eq]; exact Nat.div_le_self _ _
    omega
  have hsX_le : sX ≤ n * d := ovBitCount_le X
  have hsXSq_le : sX * sX ≤ (n * d) * (n * d) := Nat.mul_le_mul hsX_le hsX_le
  have hnd_le_sq : n * d ≤ (n * d) * (n * d) := Nat.le_mul_self (n * d)
  have hnd_le_nnd : n * d ≤ n * n * d := by
    calc n * d = 1 * (n * d) := (Nat.one_mul _).symm
      _ ≤ n * (n * d) := Nat.mul_le_mul_right _ hn_ge1
      _ = n * n * d := (Nat.mul_assoc _ _ _).symm
  have hfit_prod : ∀ k ≤ num1 + den1 + num2 + den2 + 4,
      Fits W ((n * d) * (n * d) * k + 1) := fun k hk =>
    hfit_cmp.of_le (by
      have h1 : (n * d) * (n * d) * k ≤ (n * d) * (n * d) * (num1 + den1 + num2 + den2 + 4) :=
        Nat.mul_le_mul_left _ hk
      omega)
  have hin : InputFits W (vecPairInput X Y) :=
    vecPairInput_inputFits X Y (hfit.of_le (by omega))
  have hx0_bd : (Data.init (vecPairInput X Y) : Data R).Bounded W := Data.Bounded.init hin
  have hvpm := vecPairInput_mem X Y
  let x0 : Data R := Data.init (vecPairInput X Y)
  have hx0_m0 : x0.mem 0 = 2 + 2 * (n * d) := by
    change (Data.init (r := 0) (vecPairInput X Y)).mem 0 = _
    rw [Data.init_mem_zero, vecPairInput_length]
  -- Execute `setupCode`
  have h01 : ExecWithin (B := .standard) W (.op (.const zeroReg 0)) x0 (x0.set zeroReg 0) 1 :=
    ExecWithin.const (fits_zero W)
  let x1 := x0.set zeroReg 0
  have h02 : ExecWithin (B := .standard) W (.op (.const oneReg 1)) x1 (x1.set oneReg 1) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let x2 := x1.set oneReg 1
  have h03 : ExecWithin (B := .standard) W (.op (.load frReg zeroReg))
      x2 (x2.set frReg (2 + 2 * (n * d))) 1 := by
    have hr : x2.regs zeroReg = 0 := by simp [x2, x1, Data.set, zeroReg, oneReg]
    have hm : x2.mem 0 = 2 + 2 * (n * d) := hx0_m0
    rw [← hm, ← hr]; exact ExecWithin.load
  let x3 := x2.set frReg (2 + 2 * (n * d))
  have h04 : ExecWithin (B := .standard) W (.op (.bin .add frReg frReg oneReg))
      x3 (x3.set frReg (3 + 2 * (n * d))) 1 := by
    have ha : x3.regs frReg = 2 + 2 * (n * d) := by simp [x3, Data.set]
    have hb : x3.regs oneReg = 1 := by simp [x3, x2, Data.set, frReg, oneReg]
    have hbin := ExecWithin.bin (w := W) (f := .add) (d := frReg) (i := frReg) (j := oneReg)
      (x := x3) (by simp only [BinOp.eval, ha, hb]; exact hfit.of_le (by omega))
    simpa only [BinOp.eval, ha, hb, show 2 + 2 * (n * d) + 1 = 3 + 2 * (n * d) by omega] using hbin
  let x4 := x3.set frReg (3 + 2 * (n * d))
  have h05 : ExecWithin (B := .standard) W (.op (.load nReg oneReg)) x4 (x4.set nReg n) 1 := by
    have hr : x4.regs oneReg = 1 := by simp [x4, x3, x2, Data.set, frReg, oneReg]
    have hm : x4.mem 1 = n := hvpm.2.1
    rw [← hm, ← hr]; exact ExecWithin.load
  let x5 := x4.set nReg n
  have h06 : ExecWithin (B := .standard) W (.op (.const tmpReg 2)) x5 (x5.set tmpReg 2) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let x6 := x5.set tmpReg 2
  have h07 : ExecWithin (B := .standard) W (.op (.load dReg tmpReg)) x6 (x6.set dReg d) 1 := by
    have hr : x6.regs tmpReg = 2 := by simp [x6, Data.set]
    have hm : x6.mem 2 = d := hvpm.2.2.1
    rw [← hm, ← hr]; exact ExecWithin.load
  let x7 := x6.set dReg d
  have h08 : ExecWithin (B := .standard) W (.op (.copy (sumBank sumFr) frReg))
      x7 (x7.set (sumBank sumFr) (3 + 2 * (n * d))) 1 := by
    have hr : x7.regs frReg = 3 + 2 * (n * d) := by
      simp [x7, x6, x5, x4, Data.set, frReg, nReg, tmpReg, dReg]
    rw [← hr]; exact ExecWithin.copy
  let x8 := x7.set (sumBank sumFr) (3 + 2 * (n * d))
  have h09 : ExecWithin (B := .standard) W (.op (.copy (sumBank (sumSrc 0)) nReg))
      x8 (x8.set (sumBank (sumSrc 0)) n) 1 := by
    have hne : nReg ≠ sumBank sumFr := fun h => by
      have := congrArg Fin.val h; simp [nReg, sumBank, offSum, rCtrl] at this
    have hr : x8.regs nReg = n := by
      simp only [x8, Data.set, Function.update_of_ne hne]
      simp [x7, x6, x5, Data.set, nReg, tmpReg, dReg]
    rw [← hr]; exact ExecWithin.copy
  let x9 := x8.set (sumBank (sumSrc 0)) n
  have h10 : ExecWithin (B := .standard) W (.op (.copy (sumBank (sumSrc 1)) dReg))
      x9 (x9.set (sumBank (sumSrc 1)) d) 1 := by
    have hne1 : dReg ≠ sumBank (sumSrc 0) := fun h => by
      have := congrArg Fin.val h; simp [dReg, sumBank, offSum, rCtrl] at this; omega
    have hne2 : dReg ≠ sumBank sumFr := fun h => by
      have := congrArg Fin.val h; simp [dReg, sumBank, offSum, rCtrl] at this; omega
    have hr : x9.regs dReg = d := by
      simp only [x9, x8, Data.set, Function.update_of_ne hne1, Function.update_of_ne hne2]
      simp [x7, Data.set]
    rw [← hr]; exact ExecWithin.copy
  let x10 := x9.set (sumBank (sumSrc 1)) d
  have hx10_exec := h01.seq (h02.seq (h03.seq (h04.seq (h05.seq
    (h06.seq (h07.seq (h08.seq (h09.seq h10))))))))
  have hx10_bd : x10.Bounded W := hx10_exec.bounded hx0_bd
  have hx10_fr : x10.regs (sumBank sumFr) = 3 + 2 * (n * d) := by
    have hne1 : sumBank sumFr ≠ sumBank (sumSrc 1) := fun h => by
      have := congrArg Fin.val (hsum_inj h); simp [sumFr, sumSrc] at this
    have hne2 : sumBank sumFr ≠ sumBank (sumSrc 0) := fun h => by
      have := congrArg Fin.val (hsum_inj h); simp [sumFr, sumSrc] at this
    simp [x10, x9, x8, Data.set, hne1, hne2]
  have hx10_src : ∀ i : Fin 2, x10.regs (sumBank (sumSrc i)) =
      appendWords wordWords wordWords (n, d) i := fun i => by
    fin_cases i
    · have hne : sumBank (sumSrc 0) ≠ sumBank (sumSrc 1) := fun h => by
        have := congrArg Fin.val (hsum_inj h); simp [sumSrc] at this
      have hreg : x10.regs (sumBank (sumSrc 0)) = n := by simp [x10, x9, Data.set, hne]
      exact hreg.trans rfl
    · have hreg : x10.regs (sumBank (sumSrc 1)) = d := by simp [x10, Data.set]
      exact hreg.trans rfl
  let s₀ : Memory.State := ⟨x0.mem, 3 + 2 * (n * d)⟩
  have hsum_sp := sumXBitsProg_spec (w := W) X s₀ (by dsimp only [s₀]; omega) hvpm.2.2.2.1
    (hfit.of_le (by omega))
  obtain ⟨x11, hx11_exec, _, hx11_st, hx11_out, hx11_other⟩ :=
    exec_realized_bank (W := W) (p := sumXBitsProg) (input := appendWords wordWords wordWords)
      (output := wordWords) (safe := SumXBitsSafe) (work := fun x _ => x.1 * (x.2 + 1))
      emitSum (fun fr src tmp => hSum fr src tmp) sumBank hsum_inj (n, d) x10 hx10_bd
      (3 + 2 * (n * d)) hx10_fr hx10_src hsum_sp.1 hsum_sp.2.1
  have hx11_mem : x11.mem = x0.mem := by
    have hst := congrArg Memory.State.mem hx11_st
    change x11.mem = ((Memory.spec 0).clientState s₀ (sumXBitsProg (n, d))).mem at hst
    rw [hsum_sp.2.2.2.1] at hst; exact hst
  have hx11_low : ∀ r : Fin R, r.val < rCtrl → x11.regs r = x7.regs r := fun r hr => by
    have hne : ∀ j, sumBank j ≠ r := fun j h => by
      have := congrArg Fin.val h; simp [sumBank, offSum] at this; omega
    rw [hx11_other r hne]
    simp [x10, x9, x8, Data.set, (hne _).symm]
  have hx11_out0 : x11.regs (sumBank sumOut) = sX := by
    have hout := hx11_out 0
    change x11.regs (sumBank sumOut) =
      (Memory.spec 0).clientResult s₀ (sumXBitsProg (n, d)) at hout
    rw [hsum_sp.2.2.2.2] at hout; exact hout
  -- Compute `(n*d)^2`, `sX^2`, `lhs = sX^2 * den1`, `rhs = (n*d)^2 * num1 + 1`
  have h12 : ExecWithin (B := .standard) W (.op (.copy sXReg (sumBank sumOut)))
      x11 (x11.set sXReg sX) 1 := by rw [← hx11_out0]; exact ExecWithin.copy
  let x12 := x11.set sXReg sX
  have h13 : ExecWithin (B := .standard) W (.op (.bin .mul tmpReg nReg dReg))
      x12 (x12.set tmpReg (n * d)) 1 := by
    have hn' : x12.regs nReg = n := by
      have hne : nReg ≠ sXReg := fun h => by
        have := congrArg Fin.val h; simp [nReg, sXReg] at this
      simp only [x12, Data.set, Function.update_of_ne hne]
      rw [hx11_low nReg (by simp [nReg, rCtrl])]; simp [x7, x6, x5, Data.set, nReg, tmpReg, dReg]
    have hd' : x12.regs dReg = d := by
      have hne : dReg ≠ sXReg := fun h => by
        have := congrArg Fin.val h; simp [dReg, sXReg] at this
      simp only [x12, Data.set, Function.update_of_ne hne]
      rw [hx11_low dReg (by simp [dReg, rCtrl])]; simp [x7, Data.set]
    have hbin := ExecWithin.bin (w := W) (f := .mul) (d := tmpReg) (i := nReg) (j := dReg)
      (x := x12) (by simp only [BinOp.eval, hn', hd']; exact hfit.of_le (by omega))
    simpa only [BinOp.eval, hn', hd'] using hbin
  let x13 := x12.set tmpReg (n * d)
  have h14 : ExecWithin (B := .standard) W (.op (.bin .mul ndSqReg tmpReg tmpReg))
      x13 (x13.set ndSqReg ((n * d) * (n * d))) 1 := by
    have ht' : x13.regs tmpReg = n * d := by simp [x13, Data.set]
    have hbin := ExecWithin.bin (w := W) (f := .mul) (d := ndSqReg) (i := tmpReg) (j := tmpReg)
      (x := x13) (by simp only [BinOp.eval, ht']; exact (hfit_prod 1 (by omega)).of_le (by omega))
    simpa only [BinOp.eval, ht'] using hbin
  let x14 := x13.set ndSqReg ((n * d) * (n * d))
  have h15 : ExecWithin (B := .standard) W (.op (.bin .mul sXSqReg sXReg sXReg))
      x14 (x14.set sXSqReg (sX * sX)) 1 := by
    have hs' : x14.regs sXReg = sX := by
      simp [x14, x13, x12, Data.set, sXReg, ndSqReg, tmpReg]
    have hbin := ExecWithin.bin (w := W) (f := .mul) (d := sXSqReg) (i := sXReg) (j := sXReg)
      (x := x14) (by simp only [BinOp.eval, hs']; exact (hfit_prod 1 (by omega)).of_le (by omega))
    simpa only [BinOp.eval, hs'] using hbin
  let x15 := x14.set sXSqReg (sX * sX)
  have h16 : ExecWithin (B := .standard) W (.op (.const tmpReg den1))
      x15 (x15.set tmpReg den1) 1 := ExecWithin.const (hfit_cmp.of_le (by omega))
  let x16 := x15.set tmpReg den1
  have h17 : ExecWithin (B := .standard) W (.op (.bin .mul lhsReg sXSqReg tmpReg))
      x16 (x16.set lhsReg (sX * sX * den1)) 1 := by
    have ha : x16.regs sXSqReg = sX * sX := by simp [x16, x15, Data.set, sXSqReg, tmpReg]
    have hb : x16.regs tmpReg = den1 := by simp [x16, Data.set]
    have hle : sX * sX * den1 ≤ (n * d) * (n * d) * den1 := Nat.mul_le_mul_right den1 hsXSq_le
    have hbin := ExecWithin.bin (w := W) (f := .mul) (d := lhsReg) (i := sXSqReg) (j := tmpReg)
      (x := x16) (by
        simp only [BinOp.eval, ha, hb]
        exact (hfit_prod den1 (by omega)).of_le (by omega))
    simpa only [BinOp.eval, ha, hb] using hbin
  let x17 := x16.set lhsReg (sX * sX * den1)
  have h18 : ExecWithin (B := .standard) W (.op (.const tmpReg num1))
      x17 (x17.set tmpReg num1) 1 := ExecWithin.const (hfit_cmp.of_le (by omega))
  let x18 := x17.set tmpReg num1
  have h19 : ExecWithin (B := .standard) W (.op (.bin .mul rhsReg ndSqReg tmpReg))
      x18 (x18.set rhsReg ((n * d) * (n * d) * num1)) 1 := by
    have ha : x18.regs ndSqReg = (n * d) * (n * d) := by
      simp [x18, x17, x16, x15, x14, Data.set, ndSqReg, tmpReg, lhsReg, sXSqReg]
    have hb : x18.regs tmpReg = num1 := by simp [x18, Data.set]
    have hbin := ExecWithin.bin (w := W) (f := .mul) (d := rhsReg) (i := ndSqReg) (j := tmpReg)
      (x := x18) (by
        simp only [BinOp.eval, ha, hb]
        exact (hfit_prod num1 (by omega)).of_le (by omega))
    simpa only [BinOp.eval, ha, hb] using hbin
  let x19 := x18.set rhsReg ((n * d) * (n * d) * num1)
  have h20 : ExecWithin (B := .standard) W (.op (.bin .add rhsReg rhsReg oneReg))
      x19 (x19.set rhsReg ((n * d) * (n * d) * num1 + 1)) 1 := by
    have ha : x19.regs rhsReg = (n * d) * (n * d) * num1 := by simp [x19, Data.set]
    have hb : x19.regs oneReg = 1 := by
      have h1 : x19.regs oneReg = x11.regs oneReg := by
        simp [x19, x18, x17, x16, x15, x14, x13, x12, Data.set, oneReg, rhsReg, tmpReg, lhsReg,
          sXSqReg, ndSqReg, sXReg]
      rw [h1, hx11_low oneReg (by simp [oneReg, rCtrl])]
      simp [x7, x6, x5, x4, x3, x2, Data.set, oneReg, dReg, tmpReg, nReg, frReg]
    have hbin := ExecWithin.bin (w := W) (f := .add) (d := rhsReg) (i := rhsReg) (j := oneReg)
      (x := x19) (by simp only [BinOp.eval, ha, hb]; exact hfit_prod num1 (by omega))
    simpa only [BinOp.eval, ha, hb] using hbin
  let x20 := x19.set rhsReg ((n * d) * (n * d) * num1 + 1)
  have hx11_time : CSum * (memoryCost (sumXBitsProg (n, d)) s₀ + n * (d + 1) + 1) ≤
      CSum * (2 * (n * d) + n + 1) :=
    Nat.mul_le_mul_left CSum (by
      have := hsum_sp.2.2.1
      have : n * (d + 1) = n * d + n := by ring
      omega)
  have hsetup_tail :=
    h12.seq (h13.seq (h14.seq (h15.seq (h16.seq (h17.seq (h18.seq (h19.seq h20)))))))
  have hsetup_exec : ExecWithin W setupCode x0 x20 (19 + CSum * (2 * (n * d) + n + 1)) :=
    (h01.seq (h02.seq (h03.seq (h04.seq (h05.seq (h06.seq (h07.seq (h08.seq (h09.seq (h10.seq
      ((hx11_exec.mono hx11_time).seq hsetup_tail))))))))))).mono (by omega)
  have hx20_bd : x20.Bounded W := hsetup_exec.bounded hx0_bd
  have hx20_mem : x20.mem = x0.mem := hx11_mem
  have hx20_fr : x20.regs frReg = 3 + 2 * (n * d) := by
    have h1 : x20.regs frReg = x11.regs frReg := by
      simp [x20, x19, x18, x17, x16, x15, x14, x13, x12, Data.set, frReg, rhsReg, tmpReg, lhsReg,
        sXSqReg, ndSqReg, sXReg]
    rw [h1, hx11_low frReg (by simp [frReg, rCtrl])]
    simp [x7, x6, x5, x4, Data.set, frReg, dReg, tmpReg, nReg]
  have hx20_n : x20.regs nReg = n := by
    have h1 : x20.regs nReg = x11.regs nReg := by
      simp [x20, x19, x18, x17, x16, x15, x14, x13, x12, Data.set, nReg, rhsReg, tmpReg, lhsReg,
        sXSqReg, ndSqReg, sXReg]
    rw [h1, hx11_low nReg (by simp [nReg, rCtrl])]
    simp [x7, x6, x5, Data.set, nReg, dReg, tmpReg]
  have hx20_d : x20.regs dReg = d := by
    have h1 : x20.regs dReg = x11.regs dReg := by
      simp [x20, x19, x18, x17, x16, x15, x14, x13, x12, Data.set, dReg, rhsReg, tmpReg, lhsReg,
        sXSqReg, ndSqReg, sXReg]
    rw [h1, hx11_low dReg (by simp [dReg, rCtrl])]; simp [x7, Data.set]
  have hx20_sX : x20.regs sXReg = sX := by
    simp [x20, x19, x18, x17, x16, x15, x14, x13, x12, Data.set, sXReg, rhsReg, tmpReg, lhsReg,
      sXSqReg, ndSqReg]
  have hx20_ndSq : x20.regs ndSqReg = (n * d) * (n * d) := by
    simp [x20, x19, x18, x17, x16, x15, x14, Data.set, ndSqReg, rhsReg, tmpReg, lhsReg, sXSqReg]
  have hx20_sXSq : x20.regs sXSqReg = sX * sX := by
    simp [x20, x19, x18, x17, x16, x15, Data.set, sXSqReg, rhsReg, tmpReg, lhsReg]
  have hx20_one : x20.regs oneReg = 1 := by
    have h1 : x20.regs oneReg = x11.regs oneReg := by
      simp [x20, x19, x18, x17, x16, x15, x14, x13, x12, Data.set, oneReg, rhsReg, tmpReg, lhsReg,
        sXSqReg, ndSqReg, sXReg]
    rw [h1, hx11_low oneReg (by simp [oneReg, rCtrl])]
    simp [x7, x6, x5, x4, x3, x2, Data.set, oneReg, dReg, tmpReg, nReg, frReg]
  have hx20_lhs : x20.regs lhsReg = sX * sX * den1 := by
    simp [x20, x19, x18, x17, Data.set, lhsReg, rhsReg, tmpReg]
  have hx20_rhs : x20.regs rhsReg = (n * d) * (n * d) * num1 + 1 := by
    simp [x20, Data.set]
  let T_all : ℕ := polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param +
    m * m * (d + 1) + n * d + n + 1
  -- Dispatch on the two threshold inequalities
  have hbranch : ∃ y : Data R,
      ExecWithin W (.branch (.lt lhsReg rhsReg) easyBranch elseBranch) x20 y
        ((16 * CEasy + CPoly + 40) * T_all) ∧
      (sX * sX * den1 ≤ (n * d) * (n * d) * num1 →
        (∃ i j : Fin n, i.val < m ∧ j.val < m ∧ bitInnerProd (X i) (Y j) = 0) →
        ovAccepts (X, Y) (decodeOVOutput n (y.regs retReg))) ∧
      (num1 * ((n * d) * (n * d)) < sX * sX * den1 →
        (n * d) * (n * d) * num2 ≤ sX * sX * den2 →
        (∀ i j : Fin n, bitInnerProd (X i) (Y j) ≠ 0) →
        ovAccepts (X, Y) (decodeOVOutput n (y.regs retReg))) ∧
      (num1 * ((n * d) * (n * d)) < sX * sX * den1 →
        sX * sX * den2 < (n * d) * (n * d) * num2 →
        ovTotalHits st.s (ovEstShift n d sX) st.q X Y ≤ ep.budget →
        ovAccepts (X, Y) (decodeOVOutput n (y.regs retReg))) := by
    by_cases hcond1 : sX * sX * den1 ≤ (n * d) * (n * d) * num1
    · -- Branch 1: `ovEasyYesProg`
      have hholds1 : (Cond.lt lhsReg rhsReg).Holds x20 := by
        simp [Cond.Holds, hx20_lhs, hx20_rhs]; omega
      have he1 : ExecWithin (B := .standard) W (.op (.copy (easyBank easyFr) frReg))
          x20 (x20.set (easyBank easyFr) (3 + 2 * (n * d))) 1 := by
        rw [← hx20_fr]; exact ExecWithin.copy
      let e1 := x20.set (easyBank easyFr) (3 + 2 * (n * d))
      have he2 : ExecWithin (B := .standard) W (.op (.copy (easyBank (easySrc 0)) nReg))
          e1 (e1.set (easyBank (easySrc 0)) n) 1 := by
        have hne : nReg ≠ easyBank easyFr := fun h => by
          have := congrArg Fin.val h; simp [nReg, easyBank, offEasy, offSum, rCtrl] at this
        have hr : e1.regs nReg = n := by simp [e1, Data.set, hne, hx20_n]
        rw [← hr]; exact ExecWithin.copy
      let e2 := e1.set (easyBank (easySrc 0)) n
      have he3 : ExecWithin (B := .standard) W (.op (.copy (easyBank (easySrc 1)) dReg))
          e2 (e2.set (easyBank (easySrc 1)) d) 1 := by
        have hne1 : dReg ≠ easyBank (easySrc 0) := fun h => by
          have := congrArg Fin.val h; simp [dReg, easyBank, offEasy, offSum, rCtrl] at this; omega
        have hne2 : dReg ≠ easyBank easyFr := fun h => by
          have := congrArg Fin.val h; simp [dReg, easyBank, offEasy, offSum, rCtrl] at this; omega
        have hr : e2.regs dReg = d := by simp [e2, e1, Data.set, hne1, hne2, hx20_d]
        rw [← hr]; exact ExecWithin.copy
      let e3 := e2.set (easyBank (easySrc 1)) d
      have he3_bd : e3.Bounded W := (he1.seq (he2.seq he3)).bounded hx20_bd
      have he3_mem : e3.mem = x0.mem := hx20_mem
      have he3_fr : e3.regs (easyBank easyFr) = 3 + 2 * (n * d) := by
        have hne1 : easyBank easyFr ≠ easyBank (easySrc 1) := fun h => by
          have := congrArg Fin.val (heasy_inj h); simp [easyFr, easySrc] at this
        have hne2 : easyBank easyFr ≠ easyBank (easySrc 0) := fun h => by
          have := congrArg Fin.val (heasy_inj h); simp [easyFr, easySrc] at this
        simp [e3, e2, e1, Data.set, hne1, hne2]
      have he3_src : ∀ i : Fin 2, e3.regs (easyBank (easySrc i)) =
          appendWords wordWords wordWords (n, d) i := fun i => by
        fin_cases i
        · have hne : easyBank (easySrc 0) ≠ easyBank (easySrc 1) := fun h => by
            have := congrArg Fin.val (heasy_inj h); simp [easySrc] at this
          have hreg : e3.regs (easyBank (easySrc 0)) = n := by simp [e3, e2, Data.set, hne]
          exact hreg.trans rfl
        · have hreg : e3.regs (easyBank (easySrc 1)) = d := by simp [e3, Data.set]
          exact hreg.trans rfl
      have heasy_sp := ovEasyYesProg_spec (w := W) X Y s₀ rfl hvpm.2.2.2.1 hvpm.2.2.2.2
        hfit_easy
      obtain ⟨e4, he4_exec, _, _, he4_out, _⟩ :=
        exec_realized_bank (W := W) (p := ovEasyYesProg) (input := appendWords wordWords wordWords)
          (output := wordWords) (safe := OVEasyYesSafe) (work := ovEasyYesWork)
          emitEasy (fun fr src tmp => hEasy fr src tmp) easyBank heasy_inj (n, d) e3 he3_bd
          (3 + 2 * (n * d)) he3_fr he3_src (he3_mem.symm ▸ heasy_sp.1) (he3_mem.symm ▸ heasy_sp.2.1)
      rw [he3_mem] at he4_exec he4_out
      have he5 : ExecWithin (B := .standard) W (.op (.copy retReg (easyBank easyOut)))
          e4 (e4.set retReg ((Memory.spec 0).clientResult s₀ (ovEasyYesProg (n, d)))) 1 := by
        have hr : e4.regs (easyBank easyOut) =
            (Memory.spec 0).clientResult s₀ (ovEasyYesProg (n, d)) := he4_out 0
        rw [← hr]; exact ExecWithin.copy
      let y := e4.set retReg ((Memory.spec 0).clientResult s₀ (ovEasyYesProg (n, d)))
      have heasy_time :
          1 + (1 + (1 + (CEasy * (memoryCost (ovEasyYesProg (n, d)) s₀ +
            ovEasyYesWork (n, d) s₀ + 1) + 1))) + 2 ≤ (16 * CEasy + CPoly + 40) * T_all := by
        have hmc : memoryCost (ovEasyYesProg (n, d)) s₀ ≤ m * (m * (2 * d + 4)) + 8 :=
          heasy_sp.2.2.1
        have hwk : ovEasyYesWork (n, d) s₀ ≤
            n + (9 * Nat.log 2 n) / 10 + 2 + m * (m * (d + 1) + 1) := heasy_sp.2.2.2.1
        have hlog_le : (9 * Nat.log 2 n) / 10 ≤ n := by
          have := Nat.log_le_self 2 n; omega
        have hm1 : m * (m * (2 * d + 4)) ≤ 4 * (m * m * (d + 1)) := by
          have : m * (m * (2 * d + 4)) = 2 * (m * m * (d + 2)) := by ring
          have : 4 * (m * m * (d + 1)) = 4 * (m * m * d) + 4 * (m * m) := by ring
          have : 2 * (m * m * (d + 2)) = 2 * (m * m * d) + 4 * (m * m) := by ring
          omega
        have hm2 : m * (m * (d + 1) + 1) ≤ 2 * (m * m * (d + 1)) := by
          have : m * (m * (d + 1) + 1) = m * m * (d + 1) + m := by ring
          have hml : m ≤ m * m * (d + 1) := by
            calc m = m * 1 := (Nat.mul_one m).symm
              _ ≤ m * (m * (d + 1)) := by
                  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
                  · simp [hm0]
                  · exact Nat.mul_le_mul_left m (Nat.mul_pos hmpos (Nat.succ_pos d))
              _ = m * m * (d + 1) := (Nat.mul_assoc _ _ _).symm
          omega
        have hsum_e : memoryCost (ovEasyYesProg (n, d)) s₀ + ovEasyYesWork (n, d) s₀ + 1 ≤
            16 * T_all := by
          dsimp only [T_all]; omega
        have hmul_e : CEasy * (memoryCost (ovEasyYesProg (n, d)) s₀ +
            ovEasyYesWork (n, d) s₀ + 1) ≤ 16 * CEasy * T_all := by
          calc _ ≤ CEasy * (16 * T_all) := Nat.mul_le_mul_left CEasy hsum_e
            _ = 16 * CEasy * T_all := by ring
        have h1 : 1 ≤ T_all := by dsimp only [T_all]; omega
        have hmul_all : (16 * CEasy + CPoly + 40) * T_all =
            16 * CEasy * T_all + CPoly * T_all + 40 * T_all := by ring
        omega
      refine ⟨y, (ExecWithin.branch_pos hholds1 (he1.seq (he2.seq (he3.seq
        (he4_exec.seq he5))))).mono (by dsimp only [s₀] at heasy_time; omega), ?_, ?_, ?_⟩
      · intro _ hex; simp only [y, Data.set, Function.update_self]; exact heasy_sp.2.2.2.2 hex
      · intro hgt; exfalso; have : num1 * ((n * d) * (n * d)) = (n * d) * (n * d) * num1 :=
          Nat.mul_comm _ _; omega
      · intro hgt; exfalso; have : num1 * ((n * d) * (n * d)) = (n * d) * (n * d) * num1 :=
          Nat.mul_comm _ _; omega
    · -- Branches 2 & 3: `elseBranch`
      have hnholds1 : ¬(Cond.lt lhsReg rhsReg).Holds x20 := by
        simp [Cond.Holds, hx20_lhs, hx20_rhs]; omega
      have hb1 : ExecWithin (B := .standard) W (.op (.const tmpReg num2))
          x20 (x20.set tmpReg num2) 1 := ExecWithin.const (hfit_cmp.of_le (by omega))
      let b1 := x20.set tmpReg num2
      have hb2 : ExecWithin (B := .standard) W (.op (.bin .mul lhsReg ndSqReg tmpReg))
          b1 (b1.set lhsReg ((n * d) * (n * d) * num2)) 1 := by
        have ha : b1.regs ndSqReg = (n * d) * (n * d) := by
          simp [b1, Data.set, ndSqReg, tmpReg, hx20_ndSq]
        have hb : b1.regs tmpReg = num2 := by simp [b1, Data.set]
        have hbin := ExecWithin.bin (w := W) (f := .mul) (d := lhsReg) (i := ndSqReg) (j := tmpReg)
          (x := b1) (by
            simp only [BinOp.eval, ha, hb]
            exact (hfit_prod num2 (by omega)).of_le (by omega))
        simpa only [BinOp.eval, ha, hb] using hbin
      let b2 := b1.set lhsReg ((n * d) * (n * d) * num2)
      have hb3 : ExecWithin (B := .standard) W (.op (.const tmpReg den2))
          b2 (b2.set tmpReg den2) 1 := ExecWithin.const (hfit_cmp.of_le (by omega))
      let b3 := b2.set tmpReg den2
      have hb4 : ExecWithin (B := .standard) W (.op (.bin .mul rhsReg sXSqReg tmpReg))
          b3 (b3.set rhsReg (sX * sX * den2)) 1 := by
        have ha : b3.regs sXSqReg = sX * sX := by
          simp [b3, b2, b1, Data.set, sXSqReg, tmpReg, lhsReg, hx20_sXSq]
        have hb : b3.regs tmpReg = den2 := by simp [b3, Data.set]
        have hle : sX * sX * den2 ≤ (n * d) * (n * d) * den2 := Nat.mul_le_mul_right den2 hsXSq_le
        have hbin := ExecWithin.bin (w := W) (f := .mul) (d := rhsReg) (i := sXSqReg) (j := tmpReg)
          (x := b3) (by
            simp only [BinOp.eval, ha, hb]
            exact (hfit_prod den2 (by omega)).of_le (by omega))
        simpa only [BinOp.eval, ha, hb] using hbin
      let b4 := b3.set rhsReg (sX * sX * den2)
      have hb5 : ExecWithin (B := .standard) W (.op (.bin .add rhsReg rhsReg oneReg))
          b4 (b4.set rhsReg (sX * sX * den2 + 1)) 1 := by
        have ha : b4.regs rhsReg = sX * sX * den2 := by simp [b4, Data.set]
        have hb : b4.regs oneReg = 1 := by
          simp [b4, b3, b2, b1, Data.set, oneReg, rhsReg, tmpReg, lhsReg, hx20_one]
        have hle : sX * sX * den2 ≤ (n * d) * (n * d) * den2 := Nat.mul_le_mul_right den2 hsXSq_le
        have hbin := ExecWithin.bin (w := W) (f := .add) (d := rhsReg) (i := rhsReg) (j := oneReg)
          (x := b4) (by
            simp only [BinOp.eval, ha, hb]
            exact (hfit_prod den2 (by omega)).of_le (by omega))
        simpa only [BinOp.eval, ha, hb] using hbin
      let b5 := b4.set rhsReg (sX * sX * den2 + 1)
      have hb5_bd : b5.Bounded W := (hb1.seq (hb2.seq (hb3.seq (hb4.seq hb5)))).bounded hx20_bd
      have hb5_mem : b5.mem = x0.mem := hx20_mem
      have hb5_lhs : b5.regs lhsReg = (n * d) * (n * d) * num2 := by
        simp [b5, b4, b3, b2, Data.set, lhsReg, rhsReg, tmpReg]
      have hb5_rhs : b5.regs rhsReg = sX * sX * den2 + 1 := by simp [b5, Data.set]
      by_cases hcond2 : (n * d) * (n * d) * num2 ≤ sX * sX * den2
      · -- Branch 2: output `0` (`none`)
        have hholds2 : (Cond.lt lhsReg rhsReg).Holds b5 := by
          simp [Cond.Holds, hb5_lhs, hb5_rhs]; omega
        have hzero : ExecWithin (B := .standard) W (.op (.const retReg 0))
            b5 (b5.set retReg 0) 1 := ExecWithin.const (fits_zero W)
        let y := b5.set retReg 0
        have hT2 : 1 + (1 + (1 + (1 + (1 + (1 + 1))))) + 2 ≤ (16 * CEasy + CPoly + 40) * T_all := by
          have h1 : 1 ≤ T_all := by dsimp only [T_all]; omega
          have h2 : 40 * T_all ≤ (16 * CEasy + CPoly + 40) * T_all :=
            Nat.mul_le_mul_right T_all (by omega)
          omega
        refine ⟨y, (ExecWithin.branch_neg hnholds1 (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq
          (ExecWithin.branch_pos hholds2 hzero))))))).mono hT2, ?_, ?_, ?_⟩
        · intro hle; exact absurd hle hcond1
        · intro _ _ hno
          simp only [y, Data.set, Function.update_self, decodeOVOutput_zero, ovAccepts_none]
          exact hno
        · intro _ hlt; omega
      · -- Branch 3: `polyMethodCode_spec false`
        have hnholds2 : ¬(Cond.lt lhsReg rhsReg).Holds b5 := by
          simp [Cond.Holds, hb5_lhs, hb5_rhs]; omega
        have hb5_n : b5.regs nReg = n := by
          have h1 : b5.regs nReg = x20.regs nReg := by
            simp [b5, b4, b3, b2, b1, Data.set, nReg, rhsReg, tmpReg, lhsReg]
          exact h1.trans hx20_n
        have hb5_d : b5.regs dReg = d := by
          simp [b5, b4, b3, b2, b1, Data.set, dReg, rhsReg, tmpReg, lhsReg, hx20_d]
        have hb5_sX : b5.regs sXReg = sX := by
          simp [b5, b4, b3, b2, b1, Data.set, sXReg, rhsReg, tmpReg, lhsReg, hx20_sX]
        have hp1 : ExecWithin (B := .standard) W (.op (.copy (polyBank pN) nReg))
            b5 (b5.set (polyBank pN) n) 1 := by rw [← hb5_n]; exact ExecWithin.copy
        let p1 := b5.set (polyBank pN) n
        have hp2 : ExecWithin (B := .standard) W (.op (.copy (polyBank pD) dReg))
            p1 (p1.set (polyBank pD) d) 1 := by
          have hne : dReg ≠ polyBank pN := fun h => by
            have := congrArg Fin.val h
            simp [dReg, polyBank, offPoly, offEasy, offSum, rCtrl] at this; omega
          have hr : p1.regs dReg = d := by simp [p1, Data.set, hne, hb5_d]
          rw [← hr]; exact ExecWithin.copy
        let p2 := p1.set (polyBank pD) d
        have hp3 : ExecWithin (B := .standard) W (.op (.copy (polyBank pSX) sXReg))
            p2 (p2.set (polyBank pSX) sX) 1 := by
          have hne1 : sXReg ≠ polyBank pD := fun h => by
            have := congrArg Fin.val h
            simp [sXReg, polyBank, offPoly, offEasy, offSum, rCtrl] at this; omega
          have hne2 : sXReg ≠ polyBank pN := fun h => by
            have := congrArg Fin.val h
            simp [sXReg, polyBank, offPoly, offEasy, offSum, rCtrl] at this; omega
          have hr : p2.regs sXReg = sX := by simp [p2, p1, Data.set, hne1, hne2, hb5_sX]
          rw [← hr]; exact ExecWithin.copy
        let p3 := p2.set (polyBank pSX) sX
        have hp3_bd : p3.Bounded W := (hp1.seq (hp2.seq hp3)).bounded hb5_bd
        have hp3_comap_bd : (p3.comap polyBank).Bounded W :=
          ⟨fun i => hp3_bd.1 (polyBank i), hp3_bd.2⟩
        have hp3_n : (p3.comap polyBank).regs pN = n := by
          simp [Data.comap, p3, p2, p1, Data.set, hpoly_inj.ne hp_nd, hpoly_inj.ne hp_ns]
        have hp3_d : (p3.comap polyBank).regs pD = d := by
          simp [Data.comap, p3, p2, Data.set, hpoly_inj.ne hp_ds]
        have hp3_sX : (p3.comap polyBank).regs pSX = sX := by
          simp [Data.comap, p3, Data.set]
        have hp3_mem : ∀ a < 3 + 2 * (n * d),
            (p3.comap polyBank).mem a = (Memory.State.init (vecPairInput X Y)).mem a :=
          fun _ _ => by change p3.mem _ = _; rw [show p3.mem = x0.mem from hb5_mem]; rfl
        obtain ⟨p4, hp4_exec, _, hp4_ov, _⟩ :=
          hpoly W n d sX X Y (p3.comap polyBank) hKq hKs hKb (by decide) hp3_comap_bd
            hp3_n hp3_d hp3_sX hp3_mem hM10 hN50 hfit
        obtain ⟨p4', hp4'_exec, hp4'_comap, _⟩ :=
          ExecWithin.rename_post hpoly_inj
            (⟨p4, hp4_exec, rfl⟩ :
              ∃ y', ExecWithin W polyCode (p3.comap polyBank) y'
                (CPoly * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param) ∧
                y' = p4)
        have hp4'_ret : p4'.regs (polyBank pRet) = p4.regs pRet := by
          have := congrArg (fun d => d.regs pRet) hp4'_comap; exact this
        have hp5 : ExecWithin (B := .standard) W (.op (.copy retReg (polyBank pRet)))
            p4' (p4'.set retReg (p4.regs pRet)) 1 := by rw [← hp4'_ret]; exact ExecWithin.copy
        let y := p4'.set retReg (p4.regs pRet)
        have hT3 : 1 + (1 + (1 + (1 + (1 + ((1 + (1 + (1 +
            (CPoly * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param + 1)))) +
            2))))) + 2 ≤ (16 * CEasy + CPoly + 40) * T_all := by
          have hPT_le : polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param ≤
              T_all := by dsimp only [T_all]; omega
          have h1 : 1 ≤ T_all := by dsimp only [T_all]; omega
          have hmul1 :
              CPoly * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param ≤
              CPoly * T_all := Nat.mul_le_mul_left CPoly hPT_le
          have hmul2 : (16 * CEasy + CPoly + 40) * T_all =
              16 * CEasy * T_all + CPoly * T_all + 40 * T_all := by ring
          omega
        have hpoly_seq :=
          hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq
            (ExecWithin.branch_neg (pos := .op (.const retReg 0)) hnholds2
              (hp1.seq (hp2.seq (hp3.seq (hp4'_exec.seq hp5)))))))))
        refine ⟨y, (ExecWithin.branch_neg hnholds1 hpoly_seq).mono hT3,
          ?_, ?_, ?_⟩
        · intro hle; exact absurd hle hcond1
        · intro _ hle2; exact absurd hle2 hcond2
        · intro _ _ hbud
          simp only [y, Data.set, Function.update_self]
          exact hp4_ov rfl hbud
  obtain ⟨y, hy_exec, hy_b1, hy_b2, hy_b3⟩ := hbranch
  have hfull := hsetup_exec.seq hy_exec
  obtain ⟨steps, hsteps, hrun⟩ := hfull
  have hrun_prog : Runs W prog (State.init (vecPairInput X Y)) ⟨fullCode.size, y⟩ steps := by
    have hr := hrun.runs (pc := 0) (p := fullCode.program retReg)
      (Program.Contains.self _).append_left
    simpa only [Nat.zero_add, State.init] using runs_stripRand hr
  have hhalt : step W prog ⟨fullCode.size, y⟩ = .halt (y.regs retReg) :=
    step_stripRand_of_halt (step_halt (by simp [Code.program]))
  refine ⟨y.regs retReg, steps + 1, ⟨⟨fullCode.size, y⟩, steps, hrun_prog, hhalt, rfl⟩,
    ?_, hy_b1, hy_b2, hy_b3⟩
  have h1 : 1 ≤ T_all := by dsimp only [T_all]; omega
  have hsum_s : 2 * (n * d) + n + 1 ≤ 16 * T_all := by dsimp only [T_all]; omega
  have hmul_s : CSum * (2 * (n * d) + n + 1) ≤ 16 * CSum * T_all := by
    calc _ ≤ CSum * (16 * T_all) := Nat.mul_le_mul_left CSum hsum_s
      _ = 16 * CSum * T_all := by ring
  have hmul_all : C_tot * T_all =
      16 * CSum * T_all + (16 * CEasy + CPoly + 40) * T_all + 60 * T_all := by
    dsimp only [C_tot]; ring
  change steps + 1 ≤ C_tot * T_all
  omega

end Papers.arxiv_2410_22477
