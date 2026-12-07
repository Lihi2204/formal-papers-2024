module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error reduction, LP duality, and multilinear robustness

This module proves the core preliminary tools of Section 2 of `arXiv:2407.08385` under standard
Lean axioms:

* Error reduction for approximating polynomials (Lemma 2.4 / `lem:error-reduction-adeg`) via the
  Bernstein majority polynomial `B_{2k+1}(t)`, together with a counterexample at `ε = 1/2`.
* Linear-programming dual characterizations of approximate degree (Lemma 2.5 / `lem:adeg-dual`)
  and sign degree via `Matrix.not_exists_mulVec_le_iff`, plus a counterexample at `d = 0`.
* Folklore multilinear robustness (Theorem 2.9 / `folklorerobust`): unit-cube `(δ/n, δ)`-robustness
  of every multilinear extension of a Boolean function, an explicit `AND_2` counterexample to the
  unrestricted `(δ/n, δ)` statement, and an unrestricted `(δ/(7n), δ)` repair for `δ ≤ 1`.

## Main definitions

* `Papers.arxiv_2407_08385.bernsteinMaj`: the degree-`(2k+1)` Bernstein majority polynomial.

## Main results

* `Papers.arxiv_2407_08385.approxDegree_error_reduction`: error reduction for `0 < ε₁ < 1/2`.
* `Papers.arxiv_2407_08385.approxDegree_ge_iff_dual`: LP duality for approximate degree.
* `Papers.arxiv_2407_08385.signDegree_ge_iff_dual`: LP duality for sign degree.
* `Papers.arxiv_2407_08385.multilinearExt_isRobustApproxOnUnitCube`: unit-cube `(δ/n, δ)`
  robustness for every multilinear Boolean polynomial.
* `Papers.arxiv_2407_08385.and2_not_isRobustApprox_half`: counterexample to unrestricted
  `(δ/n, δ)`-robustness.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Polynomial Matrix Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Bernstein majority polynomial and error reduction (Lemma 2.4) -/

/-- The univariate Bernstein majority polynomial
`B_{2k+1}(t) = ∑_{j=k+1}^{2k+1} C(2k+1, j) t^j (1 - t)^{2k+1 - j}`. -/
noncomputable def bernsteinMaj (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Icc (k + 1) (2 * k + 1),
    C (((2 * k + 1).choose j : ℕ) : ℝ) * X ^ j * (1 - X) ^ (2 * k + 1 - j)

theorem natDegree_bernsteinMaj_le (k : ℕ) : (bernsteinMaj k).natDegree ≤ 2 * k + 1 := by
  refine (natDegree_sum_le _ _).trans
    ((Finset.fold_max_le (2 * k + 1)).2 ⟨Nat.zero_le _, fun j hj => ?_⟩)
  have hjk : j ≤ 2 * k + 1 := (mem_Icc.1 hj).2
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le 1 X).trans (max_le ?_ ?_) <;> simp
  have h2 : ((1 - X : ℝ[X]) ^ (2 * k + 1 - j)).natDegree ≤ 2 * k + 1 - j :=
    (natDegree_pow_le).trans (by nlinarith)
  have h3 : (C (((2 * k + 1).choose j : ℕ) : ℝ) * X ^ j).natDegree ≤ j :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le j)
  exact (natDegree_mul_le.trans (Nat.add_le_add h3 h2)).trans (by omega)

theorem eval_bernsteinMaj (k : ℕ) (t : ℝ) :
    (bernsteinMaj k).eval t =
      ∑ j ∈ Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * k + 1 - j) := by
  simp [bernsteinMaj, eval_finsetSum]

theorem eval_bernsteinMaj_nonneg (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (bernsteinMaj k).eval t := by
  rw [eval_bernsteinMaj]
  refine sum_nonneg fun j _ => ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  positivity

/-- Symmetry of the Bernstein majority polynomial: `B_{2k+1}(1 - t) = 1 - B_{2k+1}(t)`. -/
theorem eval_bernsteinMaj_one_sub (k : ℕ) (t : ℝ) :
    (bernsteinMaj k).eval (1 - t) = 1 - (bernsteinMaj k).eval t := by
  have hbinom : ∑ j ∈ range (2 * k + 2),
      ((2 * k + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * k + 1 - j) = 1 := by
    have h := add_pow t (1 - t) (2 * k + 1)
    rw [add_sub_cancel, one_pow] at h
    calc ∑ j ∈ range (2 * k + 2),
          ((2 * k + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * k + 1 - j)
        = ∑ m ∈ range (2 * k + 1 + 1),
          t ^ m * (1 - t) ^ (2 * k + 1 - m) * ((2 * k + 1).choose m : ℝ) :=
          sum_congr rfl fun j _ => by ring
      _ = 1 := h.symm
  have hsplit : range (2 * k + 2) = range (k + 1) ∪ Icc (k + 1) (2 * k + 1) := by
    ext j
    simp only [mem_range, mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) (2 * k + 1)) := by
    rw [disjoint_left]
    intro j hj1 hj2
    rw [mem_range] at hj1
    rw [mem_Icc] at hj2
    omega
  rw [hsplit, sum_union hdisj] at hbinom
  have hflip : (bernsteinMaj k).eval (1 - t) =
      ∑ j ∈ range (k + 1),
        ((2 * k + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * k + 1 - j) := by
    rw [eval_bernsteinMaj]
    refine sum_nbij (fun j => 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Icc] at hj
      rw [mem_range]
      omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro i hi
      simp only [mem_coe, mem_range] at hi
      exact ⟨2 * k + 1 - i, mem_coe.2 (mem_Icc.2 ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro j hj
      rw [mem_Icc] at hj
      have hsub : 2 * k + 1 - (2 * k + 1 - j) = j := by omega
      have hchoose : (2 * k + 1).choose (2 * k + 1 - j) = (2 * k + 1).choose j :=
        Nat.choose_symm hj.2
      rw [hchoose, hsub, sub_sub_cancel]
      ring
  rw [hflip, eval_bernsteinMaj]
  linarith

/-- Sum of the upper half of odd binomial coefficients equals `4 ^ k`. -/
private theorem sum_Icc_choose_odd (k : ℕ) :
    ∑ j ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : ℝ) = 4 ^ k := by
  have htotal : ∑ j ∈ range (2 * k + 2), ((2 * k + 1).choose j : ℝ) = 2 ^ (2 * k + 1) := by
    exact_mod_cast Nat.sum_range_choose (2 * k + 1)
  have hsplit : range (2 * k + 2) = range (k + 1) ∪ Icc (k + 1) (2 * k + 1) := by
    ext j
    simp only [mem_range, mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) (2 * k + 1)) := by
    rw [disjoint_left]
    intro j hj1 hj2
    rw [mem_range] at hj1
    rw [mem_Icc] at hj2
    omega
  have heq : ∑ j ∈ range (k + 1), ((2 * k + 1).choose j : ℝ) =
      ∑ j ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : ℝ) := by
    refine sum_nbij (fun j => 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro a ha b hb hab
      simp only [mem_coe, mem_range] at ha hb
      dsimp only at hab
      omega
    · intro i hi
      simp only [mem_coe, mem_Icc] at hi
      exact ⟨2 * k + 1 - i, mem_coe.2 (mem_range.2 (by omega)), by dsimp only; omega⟩
    · intro j hj
      rw [mem_range] at hj
      exact congrArg Nat.cast (Nat.choose_symm (by omega)).symm
  rw [hsplit, sum_union hdisj, heq] at htotal
  have hpow : (2 : ℝ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  linarith

private theorem pow_mul_one_sub_le {k m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 - t) (hm : m ≤ k) :
    t ^ (k + 1 + m) * (1 - t) ^ (k - m) ≤ t ^ (k + 1) * (1 - t) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have h1t : 0 ≤ 1 - t := ht0.trans ht
    have hkm : k - m = (k - (m + 1)) + 1 := by omega
    calc t ^ (k + 1 + (m + 1)) * (1 - t) ^ (k - (m + 1))
        = t ^ (k + 1 + m) * t * (1 - t) ^ (k - (m + 1)) := by rw [← Nat.add_assoc, pow_succ]
      _ ≤ t ^ (k + 1 + m) * (1 - t) * (1 - t) ^ (k - (m + 1)) := by
          gcongr
      _ = t ^ (k + 1 + m) * (1 - t) ^ (k - m) := by
          rw [hkm, pow_succ]; ring
      _ ≤ t ^ (k + 1) * (1 - t) ^ k := ih hm'

/-- Exponential tail bound for the Bernstein majority polynomial on `[0, 1/2]`:
`B_{2k+1}(t) ≤ (1/2) * (1 - (1 - 2t)^2)^k`. -/
theorem eval_bernsteinMaj_le (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    (bernsteinMaj k).eval t ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * t) ^ 2) ^ k := by
  rw [eval_bernsteinMaj]
  have ht' : t ≤ 1 - t := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hterm (j : ℕ) (hj : j ∈ Icc (k + 1) (2 * k + 1)) :
      t ^ j * (1 - t) ^ (2 * k + 1 - j) ≤
        (1 / 2 : ℝ) * ((1 - (1 - 2 * t) ^ 2) / 4) ^ k := by
    have hj1 := (mem_Icc.1 hj).1
    have hj2 := (mem_Icc.1 hj).2
    set m := j - (k + 1)
    have hjm : j = k + 1 + m := by omega
    have hrem : 2 * k + 1 - j = k - m := by omega
    have hm : m ≤ k := by omega
    rw [hrem, hjm]
    calc t ^ (k + 1 + m) * (1 - t) ^ (k - m)
        ≤ t ^ (k + 1) * (1 - t) ^ k := pow_mul_one_sub_le ht0 ht' hm
      _ = t * (t * (1 - t)) ^ k := by rw [pow_succ, mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) * (t * (1 - t)) ^ k := by gcongr
      _ = (1 / 2 : ℝ) * ((1 - (1 - 2 * t) ^ 2) / 4) ^ k := by
          congr 2; ring
  calc ∑ j ∈ Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * k + 1 - j)
      = ∑ j ∈ Icc (k + 1) (2 * k + 1),
          ((2 * k + 1).choose j : ℝ) * (t ^ j * (1 - t) ^ (2 * k + 1 - j)) := by
        refine sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ Icc (k + 1) (2 * k + 1),
          ((2 * k + 1).choose j : ℝ) * ((1 / 2 : ℝ) * ((1 - (1 - 2 * t) ^ 2) / 4) ^ k) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : ℝ)) *
          ((1 / 2 : ℝ) * ((1 - (1 - 2 * t) ^ 2) / 4) ^ k) := (sum_mul ..).symm
    _ = (4 : ℝ) ^ k * ((1 / 2 : ℝ) * ((1 - (1 - 2 * t) ^ 2) / 4) ^ k) := by
        rw [sum_Icc_choose_odd]
    _ = (1 / 2 : ℝ) * (1 - (1 - 2 * t) ^ 2) ^ k := by
        rw [div_pow]
        have h4 : ((4 : ℝ) ^ k) ≠ 0 := by positivity
        field_simp

/-- Composing a univariate real polynomial `q` with a low-degree function `p` on the Boolean cube
multiplies the degree by at most `q.natDegree`. -/
theorem eval_comp_mem_lowDegree {n D : ℕ} (q : ℝ[X]) {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) :
    (fun x => q.eval (p x)) ∈ lowDegree ℝ (Fin n) (q.natDegree * D) := by
  have h : (fun x => q.eval (p x)) =
      ∑ j ∈ range (q.natDegree + 1), q.coeff j • p ^ j := by
    funext x
    simp [eval_eq_sum_range]
  rw [h]
  refine sum_mem_lowDegree _ fun j hj => Submodule.smul_mem _ _ ?_
  have hjle : j ≤ q.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hj)
  exact lowDegree_mono (Nat.mul_le_mul_right D hjle) (pow_mem_lowDegree hp j)

/-- Explicit error reduction: if `0 ≤ ε₁ < 1/2` and `k` is large enough that
`(1/2) * (1 - ((1 - 2ε₁)/(1 + 2ε₁))^2)^k ≤ ε₂`, then
`adeg_{ε₂}(f) ≤ (2k + 1) * adeg_{ε₁}(f)`. -/
theorem approxDegree_le_mul_of_bernstein {n : ℕ} {ε₁ ε₂ : ℝ≥0} (hε₁ : (ε₁ : ℝ) < 1 / 2)
    {k : ℕ} (hk : (1 / 2 : ℝ) * (1 - ((1 - 2 * (ε₁ : ℝ)) / (1 + 2 * (ε₁ : ℝ))) ^ 2) ^ k ≤ ε₂)
    (f : BooleanFunction n) :
    approxDegree ε₂ f ≤ (2 * k + 1) * approxDegree ε₁ f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε₁) (f := f)
  set α : ℝ := 1 + 2 * (ε₁ : ℝ)
  have hα : 0 < α := by positivity
  set q : BitString n → ℝ := fun x => (p x + (ε₁ : ℝ)) / α
  have hq_mem : q ∈ lowDegree ℝ (Fin n) (approxDegree ε₁ f) := by
    have hq_eq : q = α⁻¹ • (p + fun _ => (ε₁ : ℝ)) := by
      funext x
      simp only [q, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hq_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hp (const_mem_lowDegree _ _))
  have hB_mem : (fun x => (bernsteinMaj k).eval (q x)) ∈
      lowDegree ℝ (Fin n) ((2 * k + 1) * approxDegree ε₁ f) :=
    lowDegree_mono (Nat.mul_le_mul_right _ (natDegree_bernsteinMaj_le k))
      (eval_comp_mem_lowDegree (bernsteinMaj k) hq_mem)
  refine approxDegree_le_of_mem_lowDegree hB_mem fun x => ?_
  have hx := abs_le.1 (hpf x)
  set γ : ℝ := (1 - 2 * (ε₁ : ℝ)) / α
  have hγ0 : 0 < γ := div_pos (by linarith) hα
  have hγ1 : γ ≤ 1 := (div_le_one hα).2 (by linarith [ε₁.coe_nonneg])
  cases hfx : f x
  · -- `f x = false`: `q x ∈ [0, (1 - γ) / 2]`
    rw [hfx] at hx
    rw [bitVal_false, sub_zero] at hx ⊢
    have hq0 : 0 ≤ q x := div_nonneg (by linarith [hx.1]) hα.le
    have hq_hi : q x ≤ (1 - γ) / 2 := by
      rw [le_div_iff₀ two_pos]
      have : 2 * q x ≤ 1 - γ := by
        simp only [q, γ]
        rw [show 1 - (1 - 2 * (ε₁ : ℝ)) / α = 4 * (ε₁ : ℝ) / α by field_simp [hα.ne']; ring]
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hα]
        linarith [hx.2]
      linarith
    have hq_half : q x ≤ 1 / 2 := by linarith
    have hgap : γ ≤ 1 - 2 * q x := by linarith
    have hbase : 1 - (1 - 2 * q x) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
    have hbase0 : 0 ≤ 1 - (1 - 2 * q x) ^ 2 := by nlinarith
    rw [abs_of_nonneg (eval_bernsteinMaj_nonneg k hq0 (by linarith))]
    calc (bernsteinMaj k).eval (q x)
        ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * q x) ^ 2) ^ k := eval_bernsteinMaj_le k hq0 hq_half
      _ ≤ (1 / 2 : ℝ) * (1 - γ ^ 2) ^ k := by gcongr
      _ ≤ ε₂ := hk
  · -- `f x = true`: `1 - q x ∈ [0, (1 - γ) / 2]`
    rw [hfx] at hx
    rw [bitVal_true] at hx ⊢
    set t := 1 - q x
    have ht0 : 0 ≤ t := by
      simp only [t, q]
      rw [sub_nonneg, div_le_one hα]
      linarith [hx.2]
    have ht_hi : t ≤ (1 - γ) / 2 := by
      simp only [t, q, γ]
      rw [show 1 - (p x + (ε₁ : ℝ)) / α = (1 + (ε₁ : ℝ) - p x) / α by
        field_simp [hα.ne']; ring]
      rw [show (1 - (1 - 2 * (ε₁ : ℝ)) / α) / 2 = 2 * (ε₁ : ℝ) / α by
        field_simp [hα.ne']; ring]
      rw [div_le_div_iff_of_pos_right hα]
      linarith [hx.1]
    have ht_half : t ≤ 1 / 2 := by linarith
    have hgap : γ ≤ 1 - 2 * t := by linarith
    have hbase : 1 - (1 - 2 * t) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
    have hbase0 : 0 ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith
    have hsym : (bernsteinMaj k).eval (q x) - 1 = -(bernsteinMaj k).eval t := by
      have := eval_bernsteinMaj_one_sub k t
      simp only [t, sub_sub_cancel] at this
      linarith
    rw [hsym, abs_neg, abs_of_nonneg (eval_bernsteinMaj_nonneg k ht0 (by linarith))]
    calc (bernsteinMaj k).eval t
        ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * t) ^ 2) ^ k := eval_bernsteinMaj_le k ht0 ht_half
      _ ≤ (1 / 2 : ℝ) * (1 - γ ^ 2) ^ k := by gcongr
      _ ≤ ε₂ := hk

/-- Existence of a logarithmic degree multiplier for error reduction from any `0 ≤ ε₁ < 1/2` to any
`0 < ε₂`: there exists `C > 0` depending only on `ε₁` such that for all `0 < ε₂ ≤ 1/2` and all `f`,
`adeg_{ε₂}(f) ≤ (C * (⌈log(1 / ε₂)⌉₊ + 1)) * adeg_{ε₁}(f)`. -/
theorem approxDegree_error_reduction_log {ε₁ : ℝ≥0} (hε₁ : (ε₁ : ℝ) < 1 / 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (f : BooleanFunction n) {ε₂ : ℝ≥0},
      0 < (ε₂ : ℝ) →
      approxDegree ε₂ f ≤ (C * (Nat.ceil (Real.log (1 / (ε₂ : ℝ))) + 1)) * approxDegree ε₁ f := by
  set γ : ℝ := (1 - 2 * (ε₁ : ℝ)) / (1 + 2 * (ε₁ : ℝ))
  have hα : 0 < 1 + 2 * (ε₁ : ℝ) := by positivity
  have hγ0 : 0 < γ := div_pos (by linarith) hα
  have hγ1 : γ ≤ 1 := (div_le_one hα).2 (by linarith [ε₁.coe_nonneg])
  set ρ : ℝ := 1 - γ ^ 2
  have hρ0 : 0 ≤ ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  -- Choose `m ≥ 1` such that `ρ ^ m ≤ Real.exp (-1)`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < m ∧ ρ ^ m ≤ Real.exp (-1) := by
    have htend : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hev := (tendsto_order.1 htend).2 (Real.exp (-1)) (Real.exp_pos _)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    exact ⟨max M 1, by positivity, (hM (max M 1) (le_max_left _ _)).le⟩
  refine ⟨2 * m + 1, by omega, fun {n} f {ε₂} hε₂ => ?_⟩
  set L : ℕ := Nat.ceil (Real.log (1 / (ε₂ : ℝ)))
  set k : ℕ := m * (L + 1)
  have hk_bound : (1 / 2 : ℝ) * ρ ^ k ≤ ε₂ := by
    have hL : Real.log (1 / (ε₂ : ℝ)) ≤ (L : ℝ) := Nat.le_ceil _
    have hpow : ρ ^ k ≤ Real.exp (-(L + 1 : ℝ)) := by
      calc ρ ^ k = (ρ ^ m) ^ (L + 1) := by rw [pow_mul]
        _ ≤ (Real.exp (-1)) ^ (L + 1) := pow_le_pow_left₀ (pow_nonneg hρ0 m) hm.2 _
        _ = Real.exp (-(L + 1 : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1; push_cast; ring
    have hexp : Real.exp (-(L + 1 : ℝ)) ≤ ε₂ := by
      have h1 : Real.exp (-Real.log (1 / (ε₂ : ℝ))) = (ε₂ : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.2 hε₂), one_div, inv_inv]
      rw [← h1]
      exact Real.exp_le_exp.2 (by linarith)
    linarith [pow_nonneg hρ0 k, ε₂.coe_nonneg]
  have h1 := approxDegree_le_mul_of_bernstein hε₁ hk_bound f
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  dsimp only [k]
  nlinarith [hm.1]

/-- Lemma 2.4 (`lem:error-reduction-adeg`): For any constant `0 < ε < 1/2`,
`adeg_ε(f) = Θ_ε(adeg_{1/3}(f))`. -/
theorem lemma_2_4_error_reduction {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1 / 2) :
    ∃ (c₁ c₂ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ {n : ℕ} (f : BooleanFunction n),
      approxDegree ε f ≤ c₁ * approxDegree (1 / 3) f ∧
      approxDegree (1 / 3) f ≤ c₂ * approxDegree ε f := by
  obtain ⟨C₁, hC₁, h1⟩ := approxDegree_error_reduction_log (ε₁ := 1 / 3) (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := approxDegree_error_reduction_log (ε₁ := ε) hε1
  refine ⟨C₁ * (Nat.ceil (Real.log (1 / (ε : ℝ))) + 1),
    C₂ * (Nat.ceil (Real.log (1 / ((1 / 3 : ℝ≥0) : ℝ))) + 1),
    by positivity, by positivity, fun f => ⟨h1 f hε0, h2 f (by norm_num)⟩⟩

/-- Counterexample showing `ε < 1/2` is necessary in Lemma 2.4 (`lem:error-reduction-adeg`):
at `ε = 1/2`, `adeg_{1/2}(OR_n) = 0` for every `n`, while `n ≤ 6 * adeg_{1/3}(OR_n)^2`. -/
theorem lemma_2_4_counterexample_at_half :
    ∀ C : ℕ, ∃ n : ℕ, ∃ f : BooleanFunction n,
      C * approxDegree (1 / 2) f < approxDegree (1 / 3) f := by
  intro C
  refine ⟨6, threshold 6 1, ?_⟩
  rw [approxDegree_eq_zero_of_le (by norm_num), mul_zero]
  have h := card_le_six_mul_approxDegree_threshold_one_right_sq (n := 6)
  by_contra hle
  push Not at hle
  rw [Nat.le_zero.1 hle] at h
  omega

/-! ### LP duality for approximate degree (Lemma 2.5) and sign degree -/

/-- LP duality for `ε`-approximation of an arbitrary real-valued function `f : {0,1}^n → ℝ` by
polynomials of degree at most `D`: no degree-`D` polynomial `ε`-approximates `f` iff there exists
a dual witness `ψ` with `‖ψ‖₁ = 1`, `⟨ψ, f⟩ > ε`, and `ψ ⊥ lowDegree D`. -/
theorem not_exists_lowDegree_approx_iff {n D : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (¬∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x, |p x - f x| ≤ ε) ↔
      ∃ ψ : BitString n → ℝ,
        (∑ x, |ψ x| = 1) ∧
        (ε < ∑ x, ψ x * f x) ∧
        (∀ p ∈ lowDegree ℝ (Fin n) D, ∑ x, ψ x * p x = 0) := by
  classical
  constructor
  · intro hno
    let κ := {S : Finset (Fin n) // #S ≤ D}
    let A : Matrix (BitString n ⊕ BitString n) κ ℝ := fun r S =>
      match r with
      | Sum.inl x => monomial ℝ S.1 x
      | Sum.inr x => -monomial ℝ S.1 x
    let b : BitString n ⊕ BitString n → ℝ := fun r =>
      match r with
      | Sum.inl x => f x + ε
      | Sum.inr x => -f x + ε
    have hinfeas : ¬∃ c : κ → ℝ, A *ᵥ c ≤ b := by
      rintro ⟨c, hc⟩
      let p : BitString n → ℝ := fun x => ∑ S : κ, c S * monomial ℝ S.1 x
      have hp : p ∈ lowDegree ℝ (Fin n) D := by
        have : p = ∑ S : κ, c S • monomial ℝ S.1 := by
          funext x; simp [p]
        rw [this]
        exact Submodule.sum_mem _ fun S _ =>
          Submodule.smul_mem _ _ (monomial_mem_lowDegree S.2)
      refine hno ⟨p, hp, fun x => abs_le.2 ⟨?_, ?_⟩⟩
      · have h2 := hc (Sum.inr x)
        simp only [mulVec, dotProduct, A, b, neg_mul, sum_neg_distrib] at h2
        have hp_eq : p x = ∑ S : κ, monomial ℝ S.1 x * c S :=
          sum_congr rfl fun S _ => mul_comm _ _
        linarith
      · have h1 := hc (Sum.inl x)
        simp only [mulVec, dotProduct, A, b] at h1
        have hp_eq : p x = ∑ S : κ, monomial ℝ S.1 x * c S :=
          sum_congr rfl fun S _ => mul_comm _ _
        linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hinfeas
    let ψ₀ : BitString n → ℝ := fun x => y (Sum.inr x) - y (Sum.inl x)
    have horth_mon : ∀ S : Finset (Fin n), #S ≤ D → ∑ x, ψ₀ x * monomial ℝ S x = 0 := by
      intro S hS
      have h := congr_fun hyA ⟨S, hS⟩
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, A, Pi.zero_apply, mul_neg,
        sum_neg_distrib] at h
      calc ∑ x, ψ₀ x * monomial ℝ S x
          = ∑ x, (y (Sum.inr x) * monomial ℝ S x - y (Sum.inl x) * monomial ℝ S x) :=
            sum_congr rfl fun x _ => sub_mul _ _ _
        _ = (∑ x, y (Sum.inr x) * monomial ℝ S x) - ∑ x, y (Sum.inl x) * monomial ℝ S x := by
            rw [sum_sub_distrib]
        _ = 0 := by linarith
    have horth : ∀ p ∈ lowDegree ℝ (Fin n) D, ∑ x, ψ₀ x * p x = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨S, hS, rfl⟩ := h
        exact horth_mon S hS
      | zero => simp
      | add p₁ p₂ _ _ ih₁ ih₂ =>
        simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
      | smul a p _ ih =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
    have hcorr₀ : ε * ∑ x, |ψ₀ x| < ∑ x, ψ₀ x * f x := by
      simp only [dotProduct, Fintype.sum_sum_type, b] at hyb
      have h1 : ε * ∑ x, (y (Sum.inl x) + y (Sum.inr x)) < ∑ x, ψ₀ x * f x := by
        have hrew : ∑ x, y (Sum.inl x) * (f x + ε) + ∑ x, y (Sum.inr x) * (-f x + ε) =
            ε * ∑ x, (y (Sum.inl x) + y (Sum.inr x)) - ∑ x, ψ₀ x * f x := by
          rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => by dsimp only [ψ₀]; ring
        linarith
      have habs : ∑ x, |ψ₀ x| ≤ ∑ x, (y (Sum.inl x) + y (Sum.inr x)) := by
        refine sum_le_sum fun x _ => ?_
        have h1' : 0 ≤ y (Sum.inl x) := hy0 (Sum.inl x)
        have h2' : 0 ≤ y (Sum.inr x) := hy0 (Sum.inr x)
        rw [abs_le]
        constructor <;> dsimp only [ψ₀] <;> linarith
      exact (mul_le_mul_of_nonneg_left habs hε).trans_lt h1
    set N : ℝ := ∑ x, |ψ₀ x|
    have hN_pos : 0 < N := by
      have hN_nonneg : 0 ≤ N := sum_nonneg fun _ _ => abs_nonneg _
      rcases hN_nonneg.eq_or_lt with h0 | hpos
      · exfalso
        have hzero : ∀ x, ψ₀ x = 0 := fun x =>
          abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0.symm x
            (mem_univ x))
        have hcorr0 : ε * 0 < 0 := by
          simpa only [N, hzero, abs_zero, zero_mul, sum_const_zero] using hcorr₀
        linarith
      · exact hpos
    refine ⟨fun x => N⁻¹ * ψ₀ x, ?_, ?_, fun p hp => ?_⟩
    · simp only [abs_mul, abs_inv, abs_of_pos hN_pos, ← mul_sum]
      exact inv_mul_cancel₀ hN_pos.ne'
    · simp only [mul_assoc, ← mul_sum]
      rw [← mul_lt_mul_iff_right₀ hN_pos, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      linarith
    · simp only [mul_assoc, ← mul_sum, horth p hp, mul_zero]
  · rintro ⟨ψ, hnorm, hcorr, horth⟩ ⟨p, hp, hpf⟩
    have hle : ∑ x, ψ x * f x ≤ ε := by
      calc ∑ x, ψ x * f x = ∑ x, ψ x * (f x - p x) := by
            have := horth p hp
            rw [show (∑ x, ψ x * (f x - p x)) = (∑ x, ψ x * f x) - ∑ x, ψ x * p x by
              simp [mul_sub, sum_sub_distrib], this, sub_zero]
        _ ≤ ∑ x, |ψ x * (f x - p x)| := sum_le_sum fun x _ => le_abs_self _
        _ = ∑ x, |ψ x| * |p x - f x| := sum_congr rfl fun x _ => by rw [abs_mul, abs_sub_comm]
        _ ≤ ∑ x, |ψ x| * ε := sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpf x) (abs_nonneg _)
        _ = (∑ x, |ψ x|) * ε := (sum_mul ..).symm
        _ = ε := by rw [hnorm, one_mul]
    linarith

/-- Lemma 2.5 (`lem:adeg-dual`): For `d ≥ 1` and `ε ≥ 0`, `adeg_ε(f) ≥ d` iff there exists a dual
polynomial `ψ : {0,1}^n → ℝ` with `‖ψ‖₁ = 1`, `⟨ψ, f⟩ > ε`, and `ψ ⊥ lowDegree (d - 1)`. -/
theorem approxDegree_ge_iff_dual {n d : ℕ} (hd : 1 ≤ d) (ε : ℝ≥0) (f : BooleanFunction n) :
    d ≤ approxDegree ε f ↔
      ∃ ψ : BitString n → ℝ,
        (∑ x, |ψ x| = 1) ∧
        ((ε : ℝ) < ∑ x, ψ x * bitVal ℝ (f x)) ∧
        (∀ p ∈ lowDegree ℝ (Fin n) (d - 1), ∑ x, ψ x * p x = 0) := by
  have hiff : d ≤ approxDegree ε f ↔
      ¬∃ p ∈ lowDegree ℝ (Fin n) (d - 1), ∀ x, |p x - bitVal ℝ (f x)| ≤ ε := by
    constructor
    · rintro hle ⟨p, hp, hpf⟩
      have := approxDegree_le_of_mem_lowDegree hp hpf
      omega
    · intro hno
      by_contra hlt
      push Not at hlt
      obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
      exact hno ⟨p, lowDegree_mono (by omega) hp, hpf⟩
  rw [hiff]
  exact not_exists_lowDegree_approx_iff (fun x => bitVal ℝ (f x)) ε.coe_nonneg

/-- Counterexample showing `d ≥ 1` is required in Lemma 2.5 (`lem:adeg-dual`): for `d = 0` and
`f ≡ 0`, `adeg_{1/3}(f) ≥ 0` holds, yet no `ψ` satisfies `∑ ψ(x) f(x) > 1/3`. -/
theorem lemma_2_5_counterexample_at_zero :
    0 ≤ approxDegree (1 / 3) (fun _ : BitString 1 => false) ∧
    ¬∃ ψ : BitString 1 → ℝ, (1 / 3 : ℝ) < ∑ x, ψ x * bitVal ℝ false := by
  refine ⟨Nat.zero_le _, ?_⟩
  rintro ⟨ψ, h⟩
  simp at h
  linarith

/-- LP duality for sign degree: for `d ≥ 1`, `deg_±(f) ≥ d` iff there exists `φ : {0,1}^n → ℝ`
with `‖φ‖₁ = 1`, `∑ φ(x) * signVal (f x) = 1` (equivalently `φ(x) * signVal (f x) ≥ 0`), and
`φ ⊥ lowDegree (d - 1)`. -/
theorem signDegree_ge_iff_dual {n d : ℕ} (hd : 1 ≤ d) (f : BooleanFunction n) :
    d ≤ signDegree f ↔
      ∃ φ : BitString n → ℝ,
        (∑ x, |φ x| = 1) ∧
        (∀ x, 0 ≤ φ x * signVal (f x)) ∧
        (∀ p ∈ lowDegree ℝ (Fin n) (d - 1), ∑ x, φ x * p x = 0) := by
  classical
  set D := d - 1
  have hiff : d ≤ signDegree f ↔
      ¬∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x, 0 < signVal (f x) * p x := by
    constructor
    · rintro hle ⟨p, hp, hpf⟩
      have := signDegree_le_of_mem_lowDegree hp hpf
      omega
    · intro hno
      by_contra hlt
      push Not at hlt
      obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_signDegree f
      exact hno ⟨p, lowDegree_mono (by omega) hp, hpf⟩
  rw [hiff]
  constructor
  · intro hno
    let κ := {S : Finset (Fin n) // #S ≤ D}
    let A : Matrix (BitString n) κ ℝ := fun x S => -signVal (f x) * monomial ℝ S.1 x
    let b : BitString n → ℝ := fun _ => -1
    have hinfeas : ¬∃ c : κ → ℝ, A *ᵥ c ≤ b := by
      rintro ⟨c, hc⟩
      let p : BitString n → ℝ := fun x => ∑ S : κ, c S * monomial ℝ S.1 x
      have hp : p ∈ lowDegree ℝ (Fin n) D := by
        have : p = ∑ S : κ, c S • monomial ℝ S.1 := by funext x; simp [p]
        rw [this]
        exact Submodule.sum_mem _ fun S _ =>
          Submodule.smul_mem _ _ (monomial_mem_lowDegree S.2)
      refine hno ⟨p, hp, fun x => ?_⟩
      have hx := hc x
      simp only [mulVec, dotProduct, A, b, neg_mul, sum_neg_distrib] at hx
      have hmul : ∑ S : κ, signVal (f x) * monomial ℝ S.1 x * c S = signVal (f x) * p x := by
        simp only [p, mul_sum]
        exact sum_congr rfl fun S _ => by ring
      rw [hmul] at hx
      linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hinfeas
    have hysum : 0 < ∑ x, y x := by
      simp only [dotProduct, b, mul_neg, mul_one, sum_neg_distrib] at hyb
      linarith
    set N : ℝ := ∑ x, y x
    let φ : BitString n → ℝ := fun x => N⁻¹ * (y x * signVal (f x))
    have hsign_abs (b : Bool) : |(signVal b : ℝ)| = 1 := by cases b <;> norm_num
    have hsign_sq (b : Bool) : (signVal b : ℝ) * signVal b = 1 := by cases b <;> norm_num
    refine ⟨φ, ?_, fun x => ?_, fun p hp => ?_⟩
    · have : ∀ x, |φ x| = N⁻¹ * y x := fun x => by
        simp only [φ, abs_mul, abs_inv, abs_of_pos hysum, abs_of_nonneg (hy0 x), hsign_abs,
          mul_one]
      simp only [this, ← mul_sum]
      exact inv_mul_cancel₀ hysum.ne'
    · simp only [φ, mul_assoc, hsign_sq, mul_one]
      exact mul_nonneg (inv_nonneg.2 hysum.le) (hy0 x)
    · have horth_mon : ∀ S : Finset (Fin n), #S ≤ D → ∑ x, φ x * monomial ℝ S x = 0 := by
        intro S hS
        have h := congr_fun hyA ⟨S, hS⟩
        simp only [vecMul, dotProduct, A, Pi.zero_apply, neg_mul, mul_neg, sum_neg_distrib] at h
        have hsum : ∑ x, y x * signVal (f x) * monomial ℝ S x = 0 := by
          have : ∑ x, y x * (signVal (f x) * monomial ℝ S x) = 0 := by linarith
          simpa only [mul_assoc] using this
        calc ∑ x, φ x * monomial ℝ S x
            = N⁻¹ * ∑ x, y x * signVal (f x) * monomial ℝ S x := by
              rw [mul_sum]
              exact sum_congr rfl fun x _ => by dsimp only [φ]; ring
          _ = 0 := by rw [hsum, mul_zero]
      induction hp using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨S, hS, rfl⟩ := h
        exact horth_mon S hS
      | zero => simp
      | add p₁ p₂ _ _ ih₁ ih₂ =>
        simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
      | smul a p _ ih =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
  · rintro ⟨φ, hnorm, hsign, horth⟩ ⟨p, hp, hpf⟩
    have hpos : 0 < ∑ x, φ x * p x := by
      have hterm_nonneg : ∀ x, 0 ≤ φ x * p x := fun x => by
        have h1 : 0 ≤ φ x * signVal (f x) := hsign x
        have h2 : 0 < signVal (f x) * p x := hpf x
        have hsq : (signVal (f x) : ℝ) * signVal (f x) = 1 := by cases f x <;> norm_num
        have : φ x * p x = (φ x * signVal (f x)) * (signVal (f x) * p x) := by
          calc φ x * p x = φ x * (signVal (f x) * signVal (f x)) * p x := by rw [hsq, mul_one]
            _ = _ := by ring
        rw [this]
        exact mul_nonneg h1 h2.le
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hnorm
      have hstrict : 0 < φ x₀ * p x₀ := by
        have h1 : 0 < φ x₀ * signVal (f x₀) := by
          rcases (hsign x₀).eq_or_lt with heq | hlt
          · exfalso
            have hsne : (signVal (f x₀) : ℝ) ≠ 0 := by cases f x₀ <;> norm_num
            exact hx₀ ((mul_eq_zero.1 heq.symm).resolve_right hsne)
          · exact hlt
        have h2 : 0 < signVal (f x₀) * p x₀ := hpf x₀
        have hsq : (signVal (f x₀) : ℝ) * signVal (f x₀) = 1 := by cases f x₀ <;> norm_num
        have : φ x₀ * p x₀ = (φ x₀ * signVal (f x₀)) * (signVal (f x₀) * p x₀) := by
          calc φ x₀ * p x₀ = φ x₀ * (signVal (f x₀) * signVal (f x₀)) * p x₀ := by
                rw [hsq, mul_one]
            _ = _ := by ring
        rw [this]
        exact mul_pos h1 h2
      exact sum_pos' (fun x _ => hterm_nonneg x) ⟨x₀, mem_univ x₀, hstrict⟩
    linarith [horth p hp]

/-! ### Folklore multilinear robustness (Theorem 2.9) and counterexample -/

/-- The Bernoulli product weights `w_y(z) = ∏ i, if z i then y i else 1 - y i` sum to `1`. -/
theorem sum_bernoulliWeight {n : ℕ} (y : Fin n → ℝ) :
    ∑ z : BitString n, (∏ i : Fin n, if z i then y i else 1 - y i) = 1 := by
  have h := Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then y i else 1 - y i)
  rw [← h]
  refine prod_eq_one fun i _ => ?_
  simp

/-- Elementary product bound: if `a i ∈ [0, 1]` for all `i ∈ s`, then
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hprod : 0 ≤ ∏ j ∈ s, (1 - a j) :=
      prod_nonneg fun j hj => sub_nonneg.2 (ha1 j (mem_insert_of_mem hj))
    have hai0 : 0 ≤ a i := ha0 i (mem_insert_self i s)
    have hai1 : a i ≤ 1 := ha1 i (mem_insert_self i s)
    have hs := ih (fun j hj => ha0 j (mem_insert_of_mem hj))
      (fun j hj => ha1 j (mem_insert_of_mem hj))
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j hj => ha0 j (mem_insert_of_mem hj)
    calc 1 - (a i + ∑ j ∈ s, a j)
        ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by nlinarith
      _ ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) := mul_le_mul_of_nonneg_left hs (sub_nonneg.2 hai1)

/-- Theorem 2.9 (`folklorerobust`, repaired on `[0,1]^n`): The multilinear extension of any Boolean
function `f : {0,1}^n → {0,1}` (`n ≥ 1`) is `(δ/n, δ)`-robust on the unit cube `[0,1]^n`. -/
theorem multilinearExt_isRobustApproxOnUnitCube {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (f : BooleanFunction n) :
    IsRobustApproxOnUnitCube (δ / n) δ f (multilinearExt fun x => bitVal ℝ (f x)) := by
  intro x y hy hxy
  rw [eval_multilinearExt]
  set w : BitString n → ℝ := fun z => ∏ i : Fin n, if z i then y i else 1 - y i
  have hw_nonneg : ∀ z, 0 ≤ w z := fun z => prod_nonneg fun i _ => by
    cases z i
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hy i).2]
    · simp only [↓reduceIte]; exact (hy i).1
  have hw_sum : ∑ z, w z = 1 := sum_bernoulliWeight y
  have hdiff : bitVal ℝ (f x) - ∑ z, bitVal ℝ (f z) * w z =
      ∑ z ∈ univ.erase x, (bitVal ℝ (f x) - bitVal ℝ (f z)) * w z := by
    have h1 : bitVal ℝ (f x) = ∑ z, bitVal ℝ (f x) * w z := by
      rw [← mul_sum, hw_sum, mul_one]
    calc bitVal ℝ (f x) - ∑ z, bitVal ℝ (f z) * w z
        = (∑ z, bitVal ℝ (f x) * w z) - ∑ z, bitVal ℝ (f z) * w z :=
          congrArg (· - ∑ z, bitVal ℝ (f z) * w z) h1
      _ = ∑ z, (bitVal ℝ (f x) * w z - bitVal ℝ (f z) * w z) := (sum_sub_distrib ..).symm
      _ = (bitVal ℝ (f x) * w x - bitVal ℝ (f x) * w x) +
            ∑ z ∈ univ.erase x, (bitVal ℝ (f x) * w z - bitVal ℝ (f z) * w z) :=
          (add_sum_erase _ _ (mem_univ x)).symm
      _ = ∑ z ∈ univ.erase x, (bitVal ℝ (f x) - bitVal ℝ (f z)) * w z := by
          rw [sub_self, zero_add]
          exact sum_congr rfl fun z _ => (sub_mul _ _ _).symm
  have hwx : 1 - δ ≤ w x := by
    have hterm : ∀ i : Fin n, (if x i then y i else 1 - y i) = 1 - |y i - bitVal ℝ (x i)| := by
      intro i
      cases hxi : x i
      · simp only [Bool.false_eq_true, ↓reduceIte, bitVal_false, sub_zero, abs_of_nonneg (hy i).1]
      · simp only [↓reduceIte, bitVal_true]
        rw [abs_of_nonpos (sub_nonpos.2 (hy i).2)]
        ring
    have hwx_eq : w x = ∏ i : Fin n, (1 - |y i - bitVal ℝ (x i)|) :=
      prod_congr rfl fun i _ => hterm i
    rw [hwx_eq]
    have ha1 : ∀ i ∈ (univ : Finset (Fin n)), |y i - bitVal ℝ (x i)| ≤ 1 := fun i _ => by
      cases hxi : x i <;> simp only [bitVal_false, bitVal_true, sub_zero] <;>
        rw [abs_le] <;> constructor <;> linarith [(hy i).1, (hy i).2]
    have hprod := one_sub_sum_le_prod_one_sub univ (fun i _ => abs_nonneg _) ha1
    have hsum : ∑ i : Fin n, |y i - bitVal ℝ (x i)| ≤ δ := by
      calc ∑ i : Fin n, |y i - bitVal ℝ (x i)|
          ≤ ∑ _i : Fin n, (δ / n) := sum_le_sum fun i _ => hxy i
        _ = (n : ℝ) * (δ / n) := by simp
        _ = δ := mul_div_cancel₀ δ (Nat.cast_ne_zero.2 (by omega))
    linarith
  have hcompl : ∑ z ∈ univ.erase x, w z = 1 - w x := by
    have := add_sum_erase univ w (mem_univ x)
    linarith
  rw [show (∑ z, bitVal ℝ (f z) * w z) = ∑ z, bitVal ℝ (f z) * w z from rfl, hdiff]
  calc |∑ z ∈ univ.erase x, (bitVal ℝ (f x) - bitVal ℝ (f z)) * w z|
      ≤ ∑ z ∈ univ.erase x, |(bitVal ℝ (f x) - bitVal ℝ (f z)) * w z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ univ.erase x, w z := by
        refine sum_le_sum fun z _ => ?_
        rw [abs_mul, abs_of_nonneg (hw_nonneg z)]
        have hbd : |bitVal ℝ (f x) - bitVal ℝ (f z)| ≤ 1 := by
          cases f x <;> cases f z <;> norm_num
        nlinarith [hw_nonneg z]
    _ = 1 - w x := hcompl
    _ ≤ δ := by linarith

/-- Counterexample to the literal unrestricted statement of Theorem 2.9 (`folklorerobust`):
for `AND_2` (`n = 2`) and every `δ > 0`, evaluating the multilinear extension `x₁ x₂` at
`(1 + δ/2, 1 + δ/2)` yields error `δ + δ²/4 > δ`. -/
theorem and2_not_isRobustApprox_half {δ : ℝ} (hδ : 0 < δ) :
    ¬IsRobustApprox (δ / 2) δ and2 (multilinearExt fun x => bitVal ℝ (and2 x)) := by
  intro hrob
  have h := hrob (fun _ => true) (fun _ => δ / 2) (fun _ => by rw [abs_of_pos (by positivity)])
  have hand : and2 (fun _ => true) = true := by simp [and2_apply]
  have heval : MvPolynomial.eval (fun i : Fin 2 => bitVal ℝ true + δ / 2)
      (multilinearExt fun x => bitVal ℝ (and2 x)) = (1 + δ / 2) ^ 2 := by
    rw [eval_multilinearExt, Finset.sum_eq_single (fun _ : Fin 2 => true)]
    · simp only [hand, bitVal_true, one_mul, ↓reduceIte, Fin.prod_univ_two]
      ring
    · intro x _ hx
      have hfalse : and2 x = false := by
        rw [and2_apply]
        by_contra hne
        have h0 : x 0 = true := by cases h0' : x 0 <;> simp_all
        have h1 : x 1 = true := by cases h1' : x 1 <;> simp_all
        exact hx (funext fun i => by fin_cases i <;> assumption)
      simp [hfalse]
    · simp
  rw [hand, heval, bitVal_true] at h
  have : |1 - (1 + δ / 2) ^ 2| = δ + δ ^ 2 / 4 := by
    rw [show 1 - (1 + δ / 2) ^ 2 = -(δ + δ ^ 2 / 4) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [this] at h
  nlinarith

/-- Telescoping bound for multilinear products with general (possibly outside `[0,1]`)
perturbations: if `|a i| ≤ 1` and `|b i - a i| ≤ r` for `0 ≤ r`, then
`|∏ b i - ∏ a i| ≤ (1 + r)^#s - 1`. -/
private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i - a i| ≤ r) :
    |∏ i ∈ s, b i - ∏ i ∈ s, a i| ≤ (1 + r) ^ #s - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ]
    have hai : |a i| ≤ 1 := ha i (mem_insert_self i s)
    have hbi_diff : |b i - a i| ≤ r := hb i (mem_insert_self i s)
    have hbi : |b i| ≤ 1 + r := by
      calc |b i| = |(b i - a i) + a i| := by ring_nf
        _ ≤ |b i - a i| + |a i| := abs_add_le _ _
        _ ≤ r + 1 := add_le_add hbi_diff hai
        _ = 1 + r := add_comm _ _
    have hpa : |∏ j ∈ s, a j| ≤ 1 := by
      rw [abs_prod]
      calc ∏ j ∈ s, |a j| ≤ ∏ _j ∈ s, (1 : ℝ) := by
            gcongr with j hj
            exact ha j (mem_insert_of_mem hj)
        _ = 1 := by simp
    have hs := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hb j (mem_insert_of_mem hj))
    have hrew : b i * ∏ j ∈ s, b j - a i * ∏ j ∈ s, a j =
        b i * (∏ j ∈ s, b j - ∏ j ∈ s, a j) + (b i - a i) * ∏ j ∈ s, a j := by ring
    rw [hrew]
    calc |b i * (∏ j ∈ s, b j - ∏ j ∈ s, a j) + (b i - a i) * ∏ j ∈ s, a j|
        ≤ |b i * (∏ j ∈ s, b j - ∏ j ∈ s, a j)| + |(b i - a i) * ∏ j ∈ s, a j| := abs_add_le _ _
      _ = |b i| * |∏ j ∈ s, b j - ∏ j ∈ s, a j| + |b i - a i| * |∏ j ∈ s, a j| := by
          rw [abs_mul, abs_mul]
      _ ≤ (1 + r) * ((1 + r) ^ #s - 1) + r * 1 := by
          have h1 : (1 + r) ^ #s - 1 ≥ 0 := sub_nonneg.2 (one_le_pow₀ (by linarith))
          exact add_le_add (mul_le_mul hbi hs (abs_nonneg _) (by linarith))
            (mul_le_mul hbi_diff hpa (abs_nonneg _) hr)
      _ = (1 + r) ^ #s * (1 + r) - 1 := by ring

/-- Elementary exponential bound: `(1 + x / n)^n ≤ 1 + 2 * x` for `0 ≤ x ≤ 1/2` and `n ≥ 1`. -/
private theorem one_add_div_pow_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 + x / n) ^ n ≤ 1 + 2 * x := by
  have h1 : 1 + x / n ≤ Real.exp (x / n) := by
    have := Real.add_one_le_exp (x / n)
    linarith
  have h2 : (1 + x / n) ^ n ≤ Real.exp x := by
    calc (1 + x / n) ^ n ≤ (Real.exp (x / n)) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp (n * (x / n)) := (Real.exp_nat_mul (x / n) n).symm
      _ = Real.exp x := by rw [mul_div_cancel₀ x (Nat.cast_ne_zero.2 (by omega))]
  have h3 : Real.exp x ≤ 1 + 2 * x := by
    have := Real.exp_bound (x := x) (n := 1) (by rw [abs_of_nonneg hx0]; linarith) (by decide)
    -- Use `Real.add_one_le_exp (-x)` trick: `exp x = 1 / exp (-x) ≤ 1 / (1 - x) ≤ 1 + 2x`!
    have hneg : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x)
      linarith
    have h1x : 0 < 1 - x := by linarith
    have hexp_inv : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg]
      exact inv_anti₀ h1x hneg
    calc Real.exp x ≤ (1 - x)⁻¹ := hexp_inv
      _ ≤ 1 + 2 * x := by
          rw [inv_le_iff_one_le_mul₀' h1x]
          nlinarith
  exact h2.trans h3

/-- Theorem 2.9 (`folklorerobust`, unrestricted repair): For `n ≥ 1` and `0 < δ ≤ 1`, the
multilinear extension of any Boolean function `f : {0,1}^n → {0,1}` is `(δ / (7 n), δ)`-robust
without restricting `x + Δ` to `[0, 1]^n`. -/
theorem multilinearExt_isRobustApprox_unrestricted {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (f : BooleanFunction n) :
    IsRobustApprox (δ / (7 * n)) δ f (multilinearExt fun x => bitVal ℝ (f x)) := by
  intro x Δ hΔ
  rw [eval_multilinearExt]
  set y : Fin n → ℝ := fun i => bitVal ℝ (x i) + Δ i
  set w : BitString n → ℝ := fun z => ∏ i : Fin n, if z i then y i else 1 - y i
  have hw_sum : ∑ z, w z = 1 := sum_bernoulliWeight y
  have hdiff : bitVal ℝ (f x) - ∑ z, bitVal ℝ (f z) * w z =
      ∑ z ∈ univ.erase x, (bitVal ℝ (f x) - bitVal ℝ (f z)) * w z := by
    have h1 : bitVal ℝ (f x) = ∑ z, bitVal ℝ (f x) * w z := by
      rw [← mul_sum, hw_sum, mul_one]
    calc bitVal ℝ (f x) - ∑ z, bitVal ℝ (f z) * w z
        = (∑ z, bitVal ℝ (f x) * w z) - ∑ z, bitVal ℝ (f z) * w z :=
          congrArg (· - ∑ z, bitVal ℝ (f z) * w z) h1
      _ = ∑ z, (bitVal ℝ (f x) * w z - bitVal ℝ (f z) * w z) := (sum_sub_distrib ..).symm
      _ = (bitVal ℝ (f x) * w x - bitVal ℝ (f x) * w x) +
            ∑ z ∈ univ.erase x, (bitVal ℝ (f x) * w z - bitVal ℝ (f z) * w z) :=
          (add_sum_erase _ _ (mem_univ x)).symm
      _ = ∑ z ∈ univ.erase x, (bitVal ℝ (f x) - bitVal ℝ (f z)) * w z := by
          rw [sub_self, zero_add]
          exact sum_congr rfl fun z _ => (sub_mul _ _ _).symm
  set r : ℝ := δ / (7 * n)
  have hr0 : 0 ≤ r := by positivity
  have habs_sum : ∑ z, |w z| = ∏ i : Fin n, (|y i| + |1 - y i|) := by
    have h : ∑ z : BitString n, |w z| =
        ∑ z : BitString n, ∏ i : Fin n, if z i then |y i| else |1 - y i| := by
      refine sum_congr rfl fun z _ => ?_
      rw [abs_prod]
      exact prod_congr rfl fun i _ => by cases z i <;> simp
    rw [h, ← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then |y i| else |1 - y i|)]
    exact prod_congr rfl fun i _ => by simp
  have hfac (i : Fin n) : |y i| + |1 - y i| ≤ 1 + 2 * r := by
    cases hxi : x i
    · have hyi : y i = Δ i := by simp [y, hxi]
      rw [hyi]
      have h1 : |Δ i| ≤ r := hΔ i
      have h2 : |1 - Δ i| ≤ 1 + r := by
        calc |1 - Δ i| = |1 + (-Δ i)| := by ring_nf
          _ ≤ |1| + |-Δ i| := abs_add_le _ _
          _ = 1 + |Δ i| := by simp
          _ ≤ 1 + r := by linarith
      linarith
    · have hyi : y i = 1 + Δ i := by simp [y, hxi]
      rw [hyi]
      have h1 : |1 + Δ i| ≤ 1 + r := by
        calc |1 + Δ i| ≤ |1| + |Δ i| := abs_add_le _ _
          _ = 1 + |Δ i| := by simp
          _ ≤ 1 + r := by linarith [hΔ i]
      have h2 : |1 - (1 + Δ i)| ≤ r := by simpa using hΔ i
      linarith
  have hsum_abs_le : ∑ z, |w z| ≤ (1 + 2 * r) ^ n := by
    rw [habs_sum]
    set B : ℝ := 1 + 2 * r
    calc ∏ i : Fin n, (|y i| + |1 - y i|)
        ≤ ∏ _i : Fin n, B := by
          gcongr with i _
          exact hfac i
      _ = B ^ n := by simp
  have hwx_close : |w x - 1| ≤ (1 + r) ^ n - 1 := by
    have h1 : (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
    rw [h1]
    have h := abs_prod_sub_prod_le (univ : Finset (Fin n)) (a := fun _ => (1 : ℝ))
      (b := fun i => if x i then y i else 1 - y i) hr0 (fun _ _ => by norm_num) fun i _ => by
        cases hxi : x i
        · simpa [y, hxi] using hΔ i
        · simpa [y, hxi] using hΔ i
    simpa [w] using h
  have hwx_ge : 2 - (1 + r) ^ n ≤ |w x| := by
    have := (abs_le.1 hwx_close).1
    exact (by linarith : 2 - (1 + r) ^ n ≤ w x).trans (le_abs_self _)
  have hcompl_abs : ∑ z ∈ univ.erase x, |w z| ≤ (1 + 2 * r) ^ n + (1 + r) ^ n - 2 := by
    have hsplit := add_sum_erase univ (fun z => |w z|) (mem_univ x)
    linarith
  have hpow2 : (1 + 2 * r) ^ n ≤ 1 + 4 * δ / 7 := by
    have heq : 2 * r = (2 * δ / 7) / n := by dsimp only [r]; ring
    rw [heq]
    have := one_add_div_pow_le hn (x := 2 * δ / 7) (by linarith) (by linarith)
    linarith
  have hpow1 : (1 + r) ^ n ≤ 1 + 2 * δ / 7 := by
    have heq : r = (δ / 7) / n := by dsimp only [r]; ring
    rw [heq]
    have := one_add_div_pow_le hn (x := δ / 7) (by linarith) (by linarith)
    linarith
  rw [hdiff]
  calc |∑ z ∈ univ.erase x, (bitVal ℝ (f x) - bitVal ℝ (f z)) * w z|
      ≤ ∑ z ∈ univ.erase x, |(bitVal ℝ (f x) - bitVal ℝ (f z)) * w z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ univ.erase x, |w z| := by
        refine sum_le_sum fun z _ => ?_
        rw [abs_mul]
        have hbd : |bitVal ℝ (f x) - bitVal ℝ (f z)| ≤ 1 := by
          cases f x <;> cases f z <;> norm_num
        nlinarith [abs_nonneg (w z)]
    _ ≤ (1 + 2 * r) ^ n + (1 + r) ^ n - 2 := hcompl_abs
    _ ≤ 6 * δ / 7 := by linarith
    _ < δ := by linarith

/-! ### Unconditional dual witness and `Ω(2^d)` lower bound for `(AND_2 ∘ OR_2)^d` -/

/-- Exact rational dual witness on 4 bits for `andOr2`: weight `1/8` on the four inputs with
`(1, 1)` block weights (`1010, 1001, 0110, 0101`) and `-1/4` on `1100` and `0011`. -/
private def dualAndOr2Q (x : BitString 4) : ℚ :=
  let w1 := (x 0).toNat + (x 1).toNat
  let w2 := (x 2).toNat + (x 3).toNat
  if w1 = 1 ∧ w2 = 1 then 1 / 8
  else if (w1 = 2 ∧ w2 = 0) ∨ (w1 = 0 ∧ w2 = 2) then -(1 / 4)
  else 0

private theorem sum_bitString4 {α : Type*} [AddCommMonoid α] (F : BitString 4 → α) :
    ∑ x : BitString 4, F x =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, F ![b0, b1, b2, b3] := by
  let e : BitString 4 ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun x => (x 0, x 1, x 2, x 3)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨b0, b1, b2, b3⟩ => rfl }
  rw [Fintype.sum_equiv e F (fun p => F ![p.1, p.2.1, p.2.2.1, p.2.2.2])
    (fun x => congrArg F (e.left_inv x).symm)]
  simp only [Fintype.sum_prod_type]

private theorem dualAndOr2Q_norm : ∑ x : BitString 4, |dualAndOr2Q x| = 1 := by
  rw [sum_bitString4]
  simp only [Fintype.sum_bool, dualAndOr2Q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

private theorem dualAndOr2Q_sum_zero : ∑ x : BitString 4, dualAndOr2Q x = 0 := by
  rw [sum_bitString4]
  simp only [Fintype.sum_bool, dualAndOr2Q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

private theorem dualAndOr2Q_sum_coord (i : Fin 4) :
    ∑ x : BitString 4, dualAndOr2Q x * (if x i then (1 : ℚ) else 0) = 0 := by
  rw [sum_bitString4]
  fin_cases i <;>
  · simp only [Fintype.sum_bool, dualAndOr2Q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num

private theorem dualAndOr2Q_pos {x : BitString 4} (hx : 0 < dualAndOr2Q x) :
    ((x 0 || x 1) && (x 2 || x 3)) = true := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp_all [dualAndOr2Q] <;> norm_num at hx

private theorem dualAndOr2Q_neg {x : BitString 4} (hx : dualAndOr2Q x < 0) :
    ((x 0 || x 1) && (x 2 || x 3)) = false := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp_all [dualAndOr2Q] <;> norm_num at hx

private theorem dualAndOr2_spec :
    ∃ ψ : BitString 4 → ℝ,
      (∑ x, |ψ x| = 1) ∧
      (∀ p ∈ lowDegree ℝ (Fin 4) 1, ∑ x, ψ x * p x = 0) ∧
      (∀ x, 0 < ψ x → andOr2 x = true) ∧
      (∀ x, ψ x < 0 → andOr2 x = false) := by
  refine ⟨fun x => (dualAndOr2Q x : ℝ), ?_, ?_, ?_, ?_⟩
  · have h : ∑ x : BitString 4, |(dualAndOr2Q x : ℝ)| =
        ((∑ x : BitString 4, |dualAndOr2Q x| : ℚ) : ℝ) := by
      push_cast; rfl
    rw [h, dualAndOr2Q_norm, Rat.cast_one]
  · intro p hp
    induction hp using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.1 hS
      rcases Finset.subset_singleton_iff.1 hi with rfl | rfl
      · simp only [monomial_empty, Pi.one_apply, mul_one]
        have hsum : ∑ x : BitString 4, (dualAndOr2Q x : ℝ) =
            ((∑ x : BitString 4, dualAndOr2Q x : ℚ) : ℝ) := by push_cast; rfl
        rw [hsum, dualAndOr2Q_sum_zero, Rat.cast_zero]
      · simp only [monomial_singleton]
        have hsum : ∑ x : BitString 4, (dualAndOr2Q x : ℝ) * bitVal ℝ (x i) =
            ((∑ x : BitString 4, dualAndOr2Q x * (if x i then (1 : ℚ) else 0) : ℚ) : ℝ) := by
          push_cast
          refine sum_congr rfl fun x _ => ?_
          cases x i <;> simp
        rw [hsum, dualAndOr2Q_sum_coord i, Rat.cast_zero]
    | zero => simp
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
    | smul a p _ ih =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
  · intro x hx
    dsimp only at hx
    rw [andOr2_apply]
    exact dualAndOr2Q_pos (by exact_mod_cast hx)
  · intro x hx
    dsimp only at hx
    rw [andOr2_apply]
    exact dualAndOr2Q_neg (by exact_mod_cast hx)

/-- Composing the degree-2 zero-error dual witness of `andOr2` with any degree-`D` zero-error
dual witness of `g` produces a degree-`2 * D` zero-error dual witness of `boolComp andOr2 g`. -/
private theorem dual_compose_andOr2 {m D : ℕ} (hD : 1 ≤ D) {g : BooleanFunction m}
    {ψg : BitString m → ℝ}
    (hnorm : ∑ y, |ψg y| = 1)
    (horth : ∀ p ∈ lowDegree ℝ (Fin m) (D - 1), ∑ y, ψg y * p y = 0)
    (hpos : ∀ y, 0 < ψg y → g y = true)
    (hneg : ∀ y, ψg y < 0 → g y = false) :
    ∃ Φ : BitString (4 * m) → ℝ,
      (∑ y, |Φ y| = 1) ∧
      (∀ p ∈ lowDegree ℝ (Fin (4 * m)) (2 * D - 1), ∑ y, Φ y * p y = 0) ∧
      (∀ y, 0 < Φ y → boolComp andOr2 g y = true) ∧
      (∀ y, Φ y < 0 → boolComp andOr2 g y = false) := by
  classical
  obtain ⟨ψf, hf_norm, hf_orth, hf_pos, hf_neg⟩ := dualAndOr2_spec
  let sgn : BitString m → Bool := fun y => decide (0 < ψg y)
  let wPos : BitString m → ℝ := fun y => if 0 < ψg y then ψg y else 0
  let wNeg : BitString m → ℝ := fun y => if ψg y < 0 then -ψg y else 0
  have hw_add (y : BitString m) : wPos y + wNeg y = |ψg y| := by
    rcases lt_trichotomy (ψg y) 0 with h | h | h
    · simp [wPos, wNeg, h, not_lt.2 h.le, abs_of_neg h]
    · simp [wPos, wNeg, h]
    · simp [wPos, wNeg, h, not_lt.2 h.le, abs_of_pos h]
  have hw_sub (y : BitString m) : wPos y - wNeg y = ψg y := by
    rcases lt_trichotomy (ψg y) 0 with h | h | h
    · simp [wPos, wNeg, h, not_lt.2 h.le]
    · simp [wPos, wNeg, h]
    · simp [wPos, wNeg, h, not_lt.2 h.le]
  have hsum_ψg : ∑ y, ψg y = 0 := by
    simpa using horth (fun _ => 1) (one_mem_lowDegree (D - 1))
  have hsum_wPos : ∑ y, wPos y = 1 / 2 := by
    have h1 : (∑ y, wPos y) + ∑ y, wNeg y = 1 := by
      rw [← sum_add_distrib]
      simpa only [hw_add] using hnorm
    have h2 : (∑ y, wPos y) - ∑ y, wNeg y = 0 := by
      rw [← sum_sub_distrib]
      simpa only [hw_sub] using hsum_ψg
    linarith
  have hsum_wNeg : ∑ y, wNeg y = 1 / 2 := by
    have h1 : (∑ y, wPos y) + ∑ y, wNeg y = 1 := by
      rw [← sum_add_distrib]
      simpa only [hw_add] using hnorm
    linarith
  have hind (y : BitString m) (b : Bool) :
      (if sgn y = b then |ψg y| else 0) = (if b then wPos y else wNeg y) := by
    dsimp only [sgn, wPos, wNeg]
    rcases lt_trichotomy (ψg y) 0 with h | h | h
    · cases b <;> simp [h, not_lt.2 h.le, abs_of_neg h]
    · cases b <;> simp [h]
    · cases b <;> simp [h, not_lt.2 h.le, abs_of_pos h]
  let Φ : BitString (4 * m) → ℝ := fun y =>
    (2 : ℝ) ^ 4 * ψf (fun i => sgn (splitBlock y i)) * ∏ i : Fin 4, |ψg (splitBlock y i)|
  have hΦ_eq (ys : Fin 4 → BitString m) :
      Φ (joinBlock ys) = (2 : ℝ) ^ 4 * ∑ z : BitString 4, ψf z *
        ∏ i : Fin 4, if z i then wPos (ys i) else wNeg (ys i) := by
    dsimp only [Φ]
    simp only [splitBlock_joinBlock]
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_eq_single (fun i => sgn (ys i))]
    · congr 1
      refine prod_congr rfl fun i _ => ?_
      have hi := hind (ys i) (sgn (ys i))
      simp only [↓reduceIte] at hi
      exact hi
    · intro z _ hzne
      have hex : ∃ i : Fin 4, z i ≠ sgn (ys i) := by
        by_contra hall
        push Not at hall
        exact hzne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (if z i₀ then wPos (ys i₀) else wNeg (ys i₀)) = 0 := by
        rw [← hind (ys i₀) (z i₀)]
        simp [hi₀.symm]
      have hprod0 : ∏ i : Fin 4, (if z i then wPos (ys i) else wNeg (ys i)) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) h0
      rw [hprod0, mul_zero]
    · intro hmem; exact absurd (mem_univ _) hmem
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · have hΦ_abs (ys : Fin 4 → BitString m) :
        |Φ (joinBlock ys)| = (2 : ℝ) ^ 4 * ∑ z : BitString 4, |ψf z| *
          ∏ i : Fin 4, if z i then wPos (ys i) else wNeg (ys i) := by
      dsimp only [Φ]
      simp only [splitBlock_joinBlock, abs_mul, abs_prod, abs_abs]
      have h2pow : |(2 : ℝ) ^ 4| = (2 : ℝ) ^ 4 := by norm_num
      rw [h2pow, mul_assoc]
      congr 1
      rw [Finset.sum_eq_single (fun i => sgn (ys i))]
      · congr 1
        refine prod_congr rfl fun i _ => ?_
        have hi := hind (ys i) (sgn (ys i))
        simp only [↓reduceIte] at hi
        exact hi
      · intro z _ hzne
        have hex : ∃ i : Fin 4, z i ≠ sgn (ys i) := by
          by_contra hall; push Not at hall; exact hzne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have h0 : (if z i₀ then wPos (ys i₀) else wNeg (ys i₀)) = 0 := by
          rw [← hind (ys i₀) (z i₀)]; simp [hi₀.symm]
        rw [Finset.prod_eq_zero (mem_univ i₀) h0, mul_zero]
      · intro hmem; exact absurd (mem_univ _) hmem
    rw [← (bitStringMulEquiv 4 m).symm.sum_comp (fun y => |Φ y|)]
    simp_rw [bitStringMulEquiv_symm_apply, hΦ_abs, ← mul_sum]
    rw [sum_comm]
    have hfactor (z : BitString 4) :
        ∑ ys : Fin 4 → BitString m, |ψf z| *
          ∏ i : Fin 4, (if z i then wPos (ys i) else wNeg (ys i)) =
          |ψf z| * ((1 / 2 : ℝ) ^ 4) := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (i : Fin 4) (y : BitString m) =>
        if z i then wPos y else wNeg y)]
      congr 1
      have hfac (i : Fin 4) :
          (∑ y : BitString m, if z i then wPos y else wNeg y) = 1 / 2 := by
        cases z i <;> simp [hsum_wPos, hsum_wNeg]
      simp_rw [hfac, prod_const, card_univ, Fintype.card_fin]
    simp_rw [hfactor, ← sum_mul, hf_norm]
    norm_num
  · intro p hp
    induction hp using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      change #S ≤ 2 * D - 1 at hS
      let sub (i : Fin 4) : Finset (Fin m) :=
        univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S
      have hcard_sum : ∑ i : Fin 4, #(sub i) = #S := by
        have h1 : #S = #{p : Fin 4 × Fin m | finProdFinEquiv p ∈ S} := by
          refine card_bij (fun k _ => finProdFinEquiv.symm k) (fun k hk => ?_)
            (fun _ _ _ _ h12 => finProdFinEquiv.symm.injective h12) (fun p hp => ?_)
          · simp only [mem_filter, mem_univ, true_and, finProdFinEquiv.apply_symm_apply]; exact hk
          · exact ⟨finProdFinEquiv p, (mem_filter.1 hp).2, finProdFinEquiv.symm_apply_apply p⟩
        rw [h1]
        simp only [card_filter, Fintype.sum_prod_type, sub]
      have hmon_factor (ys : Fin 4 → BitString m) :
          BitString.monomial ℝ S (joinBlock ys) =
            ∏ i : Fin 4, BitString.monomial ℝ (sub i) (ys i) := by
        unfold BitString.monomial
        have hprodS : ∏ k ∈ S, bitVal ℝ (joinBlock ys k) =
            ∏ p ∈ univ.filter (fun p : Fin 4 × Fin m => finProdFinEquiv p ∈ S),
              bitVal ℝ (ys p.1 p.2) := by
          refine prod_bij (fun k _ => finProdFinEquiv.symm k) (fun k hk => ?_)
            (fun _ _ _ _ h12 => finProdFinEquiv.symm.injective h12) (fun p hp => ?_)
            (fun k _ => by simp [joinBlock_apply])
          · simp only [mem_filter, mem_univ, true_and, finProdFinEquiv.apply_symm_apply]; exact hk
          · exact ⟨finProdFinEquiv p, (mem_filter.1 hp).2, finProdFinEquiv.symm_apply_apply p⟩
        rw [hprodS, prod_filter, Fintype.prod_prod_type]
        refine prod_congr rfl fun i _ => ?_
        rw [prod_filter]
      -- At most one block `i₀` can have `#(sub i₀) ≥ D`.
      have hex_i0 : ∃ i₀ : Fin 4, ∀ i : Fin 4, i ≠ i₀ → #(sub i) ≤ D - 1 := by
        by_cases hbig : ∃ i₀ : Fin 4, D ≤ #(sub i₀)
        · obtain ⟨i₀, hi₀⟩ := hbig
          refine ⟨i₀, fun i hne => ?_⟩
          have hle2 : #(sub i) + #(sub i₀) ≤ #S := by
            have hsub : ({i, i₀} : Finset (Fin 4)) ⊆ univ := subset_univ _
            have hsum_pair : ∑ j ∈ ({i, i₀} : Finset (Fin 4)), #(sub j) =
                #(sub i) + #(sub i₀) := sum_pair hne
            rw [← hcard_sum, ← hsum_pair]
            exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          omega
        · push Not at hbig
          exact ⟨0, fun i _ => by have := hbig i; omega⟩
      obtain ⟨i₀, hi₀⟩ := hex_i0
      have hinactive (i : Fin 4) (hi : i ≠ i₀) :
          ∑ y : BitString m, wPos y * BitString.monomial ℝ (sub i) y =
            ∑ y : BitString m, wNeg y * BitString.monomial ℝ (sub i) y := by
        have horth_i := horth (BitString.monomial ℝ (sub i)) (monomial_mem_lowDegree (hi₀ i hi))
        have hsub : ∑ y : BitString m, wPos y * BitString.monomial ℝ (sub i) y -
            ∑ y : BitString m, wNeg y * BitString.monomial ℝ (sub i) y =
            ∑ y : BitString m, ψg y * BitString.monomial ℝ (sub i) y := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun y _ => by rw [← sub_mul, hw_sub]
        linarith
      rw [← (bitStringMulEquiv 4 m).symm.sum_comp (fun y => Φ y * BitString.monomial ℝ S y)]
      simp_rw [bitStringMulEquiv_symm_apply, hΦ_eq, hmon_factor, mul_assoc, ← mul_sum, sum_mul,
        mul_assoc]
      rw [sum_comm]
      have hterm (z : BitString 4) :
          ∑ ys : Fin 4 → BitString m,
            ψf z * ((∏ i : Fin 4, if z i then wPos (ys i) else wNeg (ys i)) *
              ∏ i : Fin 4, BitString.monomial ℝ (sub i) (ys i)) =
            ψf z * ((∏ i ∈ univ.erase i₀,
                ∑ y : BitString m, wPos y * BitString.monomial ℝ (sub i) y) *
              (∑ y : BitString m,
                (if z i₀ then wPos y else wNeg y) * BitString.monomial ℝ (sub i₀) y)) := by
        rw [← mul_sum]
        congr 1
        simp_rw [← prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (i : Fin 4) (y : BitString m) =>
          (if z i then wPos y else wNeg y) * BitString.monomial ℝ (sub i) y)]
        rw [← mul_prod_erase univ _ (mem_univ i₀), mul_comm]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := (mem_erase.1 hi).1
        cases z i
        · simp [hinactive i hne]
        · simp
      simp_rw [hterm]
      set C0 : ℝ := ∏ i ∈ univ.erase i₀, ∑ y : BitString m, wPos y * BitString.monomial ℝ (sub i) y
      set aPos : ℝ := ∑ y : BitString m, wPos y * BitString.monomial ℝ (sub i₀) y
      set aNeg : ℝ := ∑ y : BitString m, wNeg y * BitString.monomial ℝ (sub i₀) y
      let q : BitString 4 → ℝ := fun z => C0 * (if z i₀ then aPos else aNeg)
      have hq_mem : q ∈ lowDegree ℝ (Fin 4) 1 := by
        have hq_eq : q = fun z => (C0 * aNeg) + (C0 * (aPos - aNeg)) * bitVal ℝ (z i₀) := by
          funext z; cases hzi : z i₀ <;> simp [q, hzi]; ring
        rw [hq_eq]
        exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
          (Submodule.smul_mem _ _ (bitVal_mem_lowDegree i₀))
      have hsum_q : ∑ z : BitString 4, ψf z * (C0 * (if z i₀ then aPos else aNeg)) = 0 :=
        hf_orth q hq_mem
      have hsplit_i0 (z : BitString 4) :
          ∑ y : BitString m,
            (if z i₀ then wPos y else wNeg y) * BitString.monomial ℝ (sub i₀) y =
            if z i₀ then aPos else aNeg := by
        cases z i₀ <;> rfl
      simp_rw [hsplit_i0]
      rw [hsum_q, mul_zero]
    | zero => simp
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
    | smul a p _ ih =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
  · intro y hy
    have hnz : Φ y ≠ 0 := hy.ne'
    have hblk_nz : ∀ i : Fin 4, ψg (splitBlock y i) ≠ 0 := fun i hi => by
      apply hnz
      dsimp only [Φ]
      rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
    have hprod_pos : 0 < (2 : ℝ) ^ 4 * ∏ i : Fin 4, |ψg (splitBlock y i)| :=
      mul_pos (by positivity) (Finset.prod_pos fun i _ => abs_pos.2 (hblk_nz i))
    have hzf : 0 < ψf (fun i => sgn (splitBlock y i)) := by
      have hmul : Φ y = ((2 : ℝ) ^ 4 * ∏ i : Fin 4, |ψg (splitBlock y i)|) *
          ψf (fun i => sgn (splitBlock y i)) := by dsimp only [Φ]; ring
      rw [hmul] at hy
      exact (mul_pos_iff_of_pos_left hprod_pos).1 hy
    have hg_eq (i : Fin 4) : g (splitBlock y i) = sgn (splitBlock y i) := by
      rcases lt_trichotomy (ψg (splitBlock y i)) 0 with h | h | h
      · have hs : sgn (splitBlock y i) = false := decide_eq_false (not_lt.2 h.le)
        rw [hs, hneg _ h]
      · exact absurd h (hblk_nz i)
      · have hs : sgn (splitBlock y i) = true := decide_eq_true h
        rw [hs, hpos _ h]
    change andOr2 (fun i => g (splitBlock y i)) = true
    simp_rw [hg_eq]
    exact hf_pos _ hzf
  · intro y hy
    have hnz : Φ y ≠ 0 := hy.ne
    have hblk_nz : ∀ i : Fin 4, ψg (splitBlock y i) ≠ 0 := fun i hi => by
      apply hnz
      dsimp only [Φ]
      rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
    have hprod_pos : 0 < (2 : ℝ) ^ 4 * ∏ i : Fin 4, |ψg (splitBlock y i)| :=
      mul_pos (by positivity) (Finset.prod_pos fun i _ => abs_pos.2 (hblk_nz i))
    have hzf : ψf (fun i => sgn (splitBlock y i)) < 0 := by
      have hmul : Φ y = ((2 : ℝ) ^ 4 * ∏ i : Fin 4, |ψg (splitBlock y i)|) *
          ψf (fun i => sgn (splitBlock y i)) := by dsimp only [Φ]; ring
      rw [hmul] at hy
      rcases mul_neg_iff.1 hy with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact hb
      · linarith
    have hg_eq (i : Fin 4) : g (splitBlock y i) = sgn (splitBlock y i) := by
      rcases lt_trichotomy (ψg (splitBlock y i)) 0 with h | h | h
      · have hs : sgn (splitBlock y i) = false := decide_eq_false (not_lt.2 h.le)
        rw [hs, hneg _ h]
      · exact absurd h (hblk_nz i)
      · have hs : sgn (splitBlock y i) = true := decide_eq_true h
        rw [hs, hpos _ h]
    change andOr2 (fun i => g (splitBlock y i)) = false
    simp_rw [hg_eq]
    exact hf_neg _ hzf

/-- Outer-associative variant of `recBool andOr2 d` for inductive dual-witness composition. -/
private def recAndOr2Outer : (d : ℕ) → BooleanFunction (4 ^ d)
  | 0 => fun x => x ⟨0, Nat.one_pos⟩
  | d + 1 => fun x =>
      boolComp andOr2 (recAndOr2Outer d) (fun idx => x ((finCongr (pow_succ' 4 d)).symm idx))

private theorem isProjection_recAndOr2Outer_recBool (d : ℕ) :
    IsProjection (recAndOr2Outer d) (recBool andOr2 d) := by
  induction d with
  | zero => exact IsProjection.refl _
  | succ d ih =>
    have h1 : IsProjection (recAndOr2Outer (d + 1)) (boolComp andOr2 (recAndOr2Outer d)) :=
      IsProjection.of_equiv (finCongr (pow_succ' 4 d)).symm fun _ => rfl
    have h2 : IsProjection (boolComp andOr2 (recAndOr2Outer d))
        (boolComp andOr2 (recBool andOr2 d)) :=
      IsProjection.boolComp_right andOr2 ih
    have hsurj : (∃ x₀ : BitString (4 ^ d), recBool andOr2 d x₀ = false) ∧
        (∃ x₁ : BitString (4 ^ d), recBool andOr2 d x₁ = true) :=
      exists_recBool_eq ⟨fun _ => false, by rw [andOr2_apply]; decide⟩
        ⟨fun _ => true, by rw [andOr2_apply]; decide⟩ d
    have h3 : IsProjection (boolComp andOr2 (recBool andOr2 d))
        (boolComp (recBool andOr2 1) (recBool andOr2 d)) :=
      IsProjection.boolComp_left _ (isProjection_recBool_one_right andOr2) hsurj.1 hsurj.2
    have h4 : IsProjection (boolComp (recBool andOr2 1) (recBool andOr2 d))
        (recBool andOr2 (d + 1)) := by
      rw [Nat.add_comm d 1]
      exact isProjection_comp_to_recBool_add andOr2 1 d
    exact h1.trans (h2.trans (h3.trans h4))

/-- Every `(AND_2 ∘ OR_2)^d` admits a zero-error dual witness of pure high degree `2^d`, giving
`2^d ≤ adeg_ε((AND_2 ∘ OR_2)^d)` unconditionally for every `0 ≤ ε < 1/2`. -/
theorem recBool_andOr2_approxDegree_ge (d : ℕ) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    2 ^ d ≤ approxDegree ε (recBool andOr2 d) := by
  have hex_outer : ∀ k : ℕ, ∃ ψ : BitString (4 ^ k) → ℝ,
      (∑ x, |ψ x| = 1) ∧
      (∀ p ∈ lowDegree ℝ (Fin (4 ^ k)) (2 ^ k - 1), ∑ x, ψ x * p x = 0) ∧
      (∀ x, 0 < ψ x → recAndOr2Outer k x = true) ∧
      (∀ x, ψ x < 0 → recAndOr2Outer k x = false) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun x => if x ⟨0, Nat.one_pos⟩ then 1 / 2 else -(1 / 2), ?_, ?_, ?_, ?_⟩
      · have hsum : ∑ x : BitString (4 ^ 0),
            |(if x ⟨0, Nat.one_pos⟩ then (1 / 2 : ℝ) else -(1 / 2))| =
            ∑ _x : BitString 1, (1 / 2 : ℝ) := by
          refine sum_congr rfl fun x _ => ?_
          cases x ⟨0, Nat.one_pos⟩ <;> norm_num
        rw [hsum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        norm_num
      · intro p hp
        induction hp using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨S, hS, rfl⟩ := h
          have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hS)
          subst hS0
          simp only [monomial_empty, Pi.one_apply, mul_one]
          let e1 : BitString (4 ^ 0) ≃ Bool :=
            { toFun := fun x => x ⟨0, Nat.one_pos⟩, invFun := fun b _ => b,
              left_inv := fun x => by funext i; fin_cases i; rfl,
              right_inv := fun _ => rfl }
          rw [Fintype.sum_equiv e1
            (fun x : BitString (4 ^ 0) =>
              if x ⟨0, Nat.one_pos⟩ then (1 / 2 : ℝ) else -(1 / 2))
            (fun b => if b then (1 / 2 : ℝ) else -(1 / 2)) (fun _ => rfl)]
          simp
        | zero => simp
        | add p₁ p₂ _ _ ih₁ ih₂ =>
          simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
        | smul a p _ ih =>
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
      · intro x hx
        dsimp only [recAndOr2Outer]
        cases h0 : x ⟨0, Nat.one_pos⟩ <;> simp_all; norm_num at hx
      · intro x hx
        dsimp only [recAndOr2Outer]
        cases h0 : x ⟨0, Nat.one_pos⟩ <;> simp_all; norm_num at hx
    | succ k ih =>
      obtain ⟨ψk, hnorm, horth, hpos, hneg⟩ := ih
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      obtain ⟨Φ, hΦ_norm, hΦ_orth, hΦ_pos, hΦ_neg⟩ :=
        dual_compose_andOr2 h2k hnorm horth hpos hneg
      let e : BitString (4 ^ (k + 1)) ≃ BitString (4 * 4 ^ k) :=
        { toFun := fun x idx => x ((finCongr (pow_succ' 4 k)).symm idx)
          invFun := fun y idx => y (finCongr (pow_succ' 4 k) idx)
          left_inv := fun x => by funext idx; simp
          right_inv := fun y => by funext idx; simp }
      refine ⟨fun x => Φ (e x), ?_, ?_, ?_, ?_⟩
      · rw [Fintype.sum_equiv e _ (fun y => |Φ y|) (fun _ => rfl), hΦ_norm]
      · intro p hp
        have hp' : (fun y => p (e.symm y)) ∈
            lowDegree ℝ (Fin (4 * 4 ^ k)) (2 * 2 ^ k - 1) := by
          rw [pow_succ' 2 k] at hp
          exact comp_mem_lowDegree (φ := e.symm)
            (fun i => bitVal_mem_lowDegree (finCongr (pow_succ' 4 k) i)) hp
        rw [Fintype.sum_equiv e _ (fun y => Φ y * p (e.symm y)) (fun x => by simp)]
        exact hΦ_orth _ hp'
      · intro x hx
        exact hΦ_pos (e x) hx
      · intro x hx
        exact hΦ_neg (e x) hx
  obtain ⟨ψ, hnorm, horth, hpos, hneg⟩ := hex_outer d
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hsum0 : ∑ x, ψ x = 0 := by
    simpa using horth (fun _ => 1) (one_mem_lowDegree (2 ^ d - 1))
  have hcorr : (ε : ℝ) < ∑ x, ψ x * bitVal ℝ (recAndOr2Outer d x) := by
    have hsplit : ∑ x : BitString (4 ^ d), ψ x * bitVal ℝ (recAndOr2Outer d x) =
        ∑ x : BitString (4 ^ d), (if 0 < ψ x then ψ x else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rcases lt_trichotomy (ψ x) 0 with h | h | h
      · rw [hneg x h, bitVal_false, mul_zero]; simp [not_lt.2 h.le]
      · simp [h]
      · rw [hpos x h, bitVal_true, mul_one]; simp [h]
    have hhalf : ∑ x : BitString (4 ^ d), (if 0 < ψ x then ψ x else 0) = 1 / 2 := by
      have h_abs (x : BitString (4 ^ d)) :
          (if 0 < ψ x then ψ x else 0) + (if ψ x < 0 then -ψ x else 0) = |ψ x| := by
        rcases lt_trichotomy (ψ x) 0 with h | h | h <;>
          simp [h, not_lt.2 h.le, abs_of_neg, abs_of_pos]
      have h_sub (x : BitString (4 ^ d)) :
          (if 0 < ψ x then ψ x else 0) - (if ψ x < 0 then -ψ x else 0) = ψ x := by
        rcases lt_trichotomy (ψ x) 0 with h | h | h <;> simp [h, not_lt.2 h.le]
      have hsum_add :
          (∑ x, if 0 < ψ x then ψ x else 0) + (∑ x, if ψ x < 0 then -ψ x else 0) = 1 := by
        rw [← sum_add_distrib]; simpa only [h_abs] using hnorm
      have hsum_sub :
          (∑ x, if 0 < ψ x then ψ x else 0) - (∑ x, if ψ x < 0 then -ψ x else 0) = 0 := by
        rw [← sum_sub_distrib]; simpa only [h_sub] using hsum0
      linarith
    rw [hsplit, hhalf]
    exact hε
  have hdeg_outer : 2 ^ d ≤ approxDegree ε (recAndOr2Outer d) :=
    (approxDegree_ge_iff_dual h1 ε (recAndOr2Outer d)).2 ⟨ψ, hnorm, hcorr, horth⟩
  exact hdeg_outer.trans ((isProjection_recAndOr2Outer_recBool d).approxDegree_le ε)

end Papers.arxiv_2407_08385
