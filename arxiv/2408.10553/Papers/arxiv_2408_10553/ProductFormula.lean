module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10553.StarCTQW
public import Papers.arxiv_2408_10553.SuzukiSeries

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Suzuki–Trotter Product Formula (`arXiv:2408.10553`, Lemma 1)

Formalization of Lemma 1 (`\label{theorem:pf}`, citing Berry–Ahokas–Cleve–Sanders 2007,
Theorem 1) in Zhaoyang Chen, Guanzhong Li, and Lvzhou Li, *Implementation of Continuous-Time
Quantum Walk on Sparse Graph* (`arXiv:2408.10553`, Section 2), proved unconditionally under
standard Lean axioms, together with the `2 × 2` counterexample showing necessity of the summand
norm bound `∀ j, ‖H_j‖ ≤ ‖H‖`.
-/

public section

namespace Papers.arxiv_2408_10553

open Matrix Complex Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### Suzuki's `2k`-th order recursive product formula `S_{2k}` -/

section SuzukiConstruction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Suzuki's fractal weight `p_k = (4 - 4^(1 / (2k - 1)))⁻¹` for order `2k` (`k ≥ 2`). -/
noncomputable def suzukiWeight (k : ℕ) : ℝ :=
  (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1 : ℝ)))⁻¹

private lemma four_rpow_lt_eight_fifths {k : ℕ} (hk : 2 ≤ k) :
    (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1 : ℝ)) < 8 / 5 := by
  have h3 : (3 : ℝ) ≤ (2 * k - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hle : (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1 : ℝ)) ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hlt : (4 : ℝ) ^ ((1 : ℝ) / 3) < 8 / 5 := by
    have hpow : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (8 / 5 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hge
    push Not at hge
    have : (8 / 5 : ℝ) ^ (3 : ℕ) ≤ ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  exact lt_of_le_of_lt hle hlt

private lemma one_lt_four_rpow {k : ℕ} (hk : 2 ≤ k) :
    1 < (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1 : ℝ)) := by
  have hexp : (0 : ℝ) < (1 : ℝ) / (2 * k - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden : (0 : ℝ) < 2 * k - 1 := by linarith
    positivity
  exact Real.one_lt_rpow (by norm_num) hexp

private lemma suzukiWeight_pos {k : ℕ} (hk : 2 ≤ k) : 0 < suzukiWeight k := by
  have h := four_rpow_lt_eight_fifths hk
  unfold suzukiWeight
  exact inv_pos.mpr (by linarith)

private lemma suzukiWeight_gt_quarter {k : ℕ} (hk : 2 ≤ k) : 1 / 4 < suzukiWeight k := by
  have h1 := one_lt_four_rpow hk
  have h2 := four_rpow_lt_eight_fifths hk
  unfold suzukiWeight
  rw [one_div]
  exact inv_strictAnti₀ (by linarith) (by linarith)

private lemma suzukiWeight_lt_five_twelfths {k : ℕ} (hk : 2 ≤ k) : suzukiWeight k < 5 / 12 := by
  have h2 := four_rpow_lt_eight_fifths hk
  unfold suzukiWeight
  have hden : (12 / 5 : ℝ) < 4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1 : ℝ)) := by linarith
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 12 / 5) hden
  norm_num at hinv
  simpa [one_div] using hinv

private lemma suzukiWeight_l1_le_three {k : ℕ} (hk : 2 ≤ k) :
    4 * |suzukiWeight k| + |1 - 4 * suzukiWeight k| ≤ 3 := by
  have hpos := suzukiWeight_pos hk
  have hq := suzukiWeight_gt_quarter hk
  have h5 := suzukiWeight_lt_five_twelfths hk
  rw [abs_of_pos hpos, abs_of_neg (by linarith)]
  linarith

private lemma suzukiWeight_odd_cancel {k : ℕ} (hk : 2 ≤ k) :
    4 * (suzukiWeight k) ^ (2 * k - 1) + (1 - 4 * suzukiWeight k) ^ (2 * k - 1) = 0 := by
  set p := suzukiWeight k
  set a := (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1 : ℝ))
  have hden_ne : 4 - a ≠ 0 := by have := four_rpow_lt_eight_fifths hk; linarith
  have hp_def : p = (4 - a)⁻¹ := rfl
  have hq : 1 - 4 * p = -a * p := by
    rw [hp_def]; field_simp [hden_ne]; ring
  have hodd : Odd (2 * k - 1) := by
    refine ⟨k - 1, by omega⟩
  have ha_pow : a ^ (2 * k - 1) = 4 := by
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = (2 * k - 1 : ℝ) := by
      have : 1 ≤ 2 * k := by omega
      rw [Nat.cast_sub this]; push_cast; rfl
    have hne : (2 * k - 1 : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc a ^ (2 * k - 1) = (4 : ℝ) ^ (((1 : ℝ) / (2 * k - 1 : ℝ)) * ((2 * k - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (4 : ℝ) ^ (1 : ℝ) := by rw [hcast, one_div_mul_cancel hne]
      _ = 4 := Real.rpow_one 4
  rw [hq, neg_mul, hodd.neg_pow, mul_pow, ha_pow]
  ring

/-- Recursive factor list for Suzuki's `2k`-th order symmetric product formula (`k ≥ 1`). -/
noncomputable def suzukiFactors (m : ℕ) : ℕ → List (Fin m × ℝ)
  | 0 => []
  | 1 => ((List.finRange m).map fun j ↦ (j, (1 / 2 : ℝ))) ++
      ((List.finRange m).reverse.map fun j ↦ (j, (1 / 2 : ℝ)))
  | k + 2 =>
      let p := suzukiWeight (k + 2)
      let q := 1 - 4 * p
      let L := suzukiFactors m (k + 1)
      scaleFactors p L ++ scaleFactors p L ++ scaleFactors q L ++
        scaleFactors p L ++ scaleFactors p L

theorem suzukiFactors_length (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (suzukiFactors m k).length = 2 * m * 5 ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    simp [suzukiFactors, two_mul]
  | succ r ih =>
    rw [show 1 + (r + 1) = r + 2 by omega]
    simp only [suzukiFactors, List.length_append, scaleFactors_length]
    have hprev : (suzukiFactors m (r + 1)).length = 2 * m * 5 ^ r := by
      simpa [add_comm] using ih
    rw [hprev]
    have hexp : r + 2 - 1 = r + 1 := by omega
    rw [hexp, pow_succ]
    ring

private lemma suzukiFactors_palindrome (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (suzukiFactors m k).reverse = suzukiFactors m k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    simp [suzukiFactors, List.reverse_append, List.map_reverse]
  | succ r ih =>
    rw [show 1 + (r + 1) = r + 2 by omega]
    have hprev : (suzukiFactors m (r + 1)).reverse = suzukiFactors m (r + 1) := by
      simpa [add_comm] using ih
    simp only [suzukiFactors, List.reverse_append, scaleFactors_reverse, hprev, List.append_assoc]

private lemma suzukiFactors_weightSum (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    weightSum (suzukiFactors m k) ≤ (3 : ℝ) ^ (k - 1) * (m : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    simp only [suzukiFactors, weightSum_append, weightSum_map_const, List.length_finRange,
      List.length_reverse, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    ring_nf
    exact le_rfl
  | succ r ih =>
    rw [show 1 + (r + 1) = r + 2 by omega]
    have hprev : weightSum (suzukiFactors m (r + 1)) ≤ (3 : ℝ) ^ r * (m : ℝ) := by
      simpa [add_comm] using ih
    simp only [suzukiFactors, weightSum_append, weightSum_scaleFactors]
    have hfac : |suzukiWeight (r + 2)| * weightSum (suzukiFactors m (r + 1)) +
        |suzukiWeight (r + 2)| * weightSum (suzukiFactors m (r + 1)) +
        |1 - 4 * suzukiWeight (r + 2)| * weightSum (suzukiFactors m (r + 1)) +
        |suzukiWeight (r + 2)| * weightSum (suzukiFactors m (r + 1)) +
        |suzukiWeight (r + 2)| * weightSum (suzukiFactors m (r + 1)) =
        (4 * |suzukiWeight (r + 2)| + |1 - 4 * suzukiWeight (r + 2)|) *
          weightSum (suzukiFactors m (r + 1)) := by ring
    rw [hfac]
    have hl1 := suzukiWeight_l1_le_three (k := r + 2) (by omega)
    have hexp : r + 2 - 1 = r + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]
    exact mul_le_mul hl1 hprev (weightSum_nonneg _) (by positivity)

/-- Auxiliary lemma for scaling-concatenation Taylor matching: if `L` matches `exp(z S)` through
degree `d` (`prodCoeff H L j = (j!⁻¹) • S^j` for `j ≤ d`), then
`scaleFactors a L ++ scaleFactors b L`
has explicit error at degree `d + 1` equal to `(a^(d+1) +
  b^(d+1)) • (prodCoeff H L (d+1) - (d+1)!⁻¹ • S^(d+1))`. -/
private lemma prodCoeff_two_scale_match {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (S : Matrix ι ι ℂ)
    (L : List (Fin m × ℝ)) (d : ℕ)
    (hmatch : ∀ j ≤ d, prodCoeff H L j = ((j.factorial : ℂ)⁻¹) • S ^ j)
    (a b : ℝ) :
    (∀ j ≤ d, prodCoeff H (scaleFactors a L ++ scaleFactors b L) j =
      (((a + b : ℝ) : ℂ) ^ j * (j.factorial : ℂ)⁻¹) • S ^ j) ∧
    prodCoeff H (scaleFactors a L ++ scaleFactors b L) (d + 1) =
      (((a + b : ℝ) : ℂ) ^ (d + 1) * ((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1) +
        ((a : ℂ) ^ (d + 1) + (b : ℂ) ^ (d + 1)) •
          (prodCoeff H L (d + 1) - (((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1)) := by
  have hbinom_mat : ∀ n : ℕ,
      ∑ p ∈ Finset.antidiagonal n,
        (((a : ℂ) ^ p.1 • (((p.1.factorial : ℂ)⁻¹) • S ^ p.1)) *
          ((b : ℂ) ^ p.2 • (((p.2.factorial : ℂ)⁻¹) • S ^ p.2))) =
      (((a + b : ℝ) : ℂ) ^ n * (n.factorial : ℂ)⁻¹) • S ^ n := by
    intro n
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsc : ∑ p ∈ Finset.antidiagonal n,
        (a : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * ((b : ℂ) ^ p.2 * (p.2.factorial : ℂ)⁻¹) =
        ((a + b : ℝ) : ℂ) ^ n * (n.factorial : ℂ)⁻¹ := by
      rw [Complex.ofReal_add, add_pow, Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ (a : ℂ) ^ x * (x.factorial : ℂ)⁻¹ * ((b : ℂ) ^ y * (y.factorial : ℂ)⁻¹))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : (n.choose j : ℂ) =
          (n.factorial : ℂ) / ((j.factorial : ℂ) * ((n - j).factorial : ℂ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hj_le
        have hcast : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
            (n.factorial : ℂ) := by exact_mod_cast hnat
        have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnj_ne : ((n - j).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hj_ne, hnj_ne]
        linear_combination hcast
      rw [hchoose]
      have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnj_ne : ((n - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac_ne, hj_ne, hnj_ne]
    rw [← hsc, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [smul_smul, smul_smul, smul_mul_smul_comm, ← pow_add, hadd]
  constructor
  · intro j hj
    rw [prodCoeff_append, ← hbinom_mat j]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rw [prodCoeff_scaleFactors, prodCoeff_scaleFactors, hmatch p.1 (by omega),
      hmatch p.2 (by omega)]
  · rw [prodCoeff_append]
    have hmem0 : (0, d + 1) ∈ Finset.antidiagonal (d + 1) :=
      Finset.mem_antidiagonal.mpr (zero_add _)
    have hmem1 : (d + 1, 0) ∈ (Finset.antidiagonal (d + 1)).erase (0, d + 1) :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; omega,
        Finset.mem_antidiagonal.mpr (add_zero _)⟩
    set E := prodCoeff H L (d + 1) - (((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1)
    have hsub : ∑ p ∈ Finset.antidiagonal (d + 1),
        (prodCoeff H (scaleFactors a L) p.1 * prodCoeff H (scaleFactors b L) p.2 -
          ((a : ℂ) ^ p.1 • (((p.1.factorial : ℂ)⁻¹) • S ^ p.1)) *
            ((b : ℂ) ^ p.2 • (((p.2.factorial : ℂ)⁻¹) • S ^ p.2))) =
        ((a : ℂ) ^ (d + 1) + (b : ℂ) ^ (d + 1)) • E := by
      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
      have hinter : ∑ p ∈ ((Finset.antidiagonal (d + 1)).erase (0, d + 1)).erase (d + 1, 0),
          (prodCoeff H (scaleFactors a L) p.1 * prodCoeff H (scaleFactors b L) p.2 -
            ((a : ℂ) ^ p.1 • (((p.1.factorial : ℂ)⁻¹) • S ^ p.1)) *
              ((b : ℂ) ^ p.2 • (((p.2.factorial : ℂ)⁻¹) • S ^ p.2))) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne1 : p ≠ (d + 1, 0) := (Finset.mem_erase.mp hp).1
        have hp' := (Finset.mem_erase.mp hp).2
        have hne0 : p ≠ (0, d + 1) := (Finset.mem_erase.mp hp').1
        have hadd : p.1 + p.2 = d + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp').2
        have hp1 : p.1 ≤ d := by
          by_contra hgt; exact hne1 (Prod.ext (by omega) (by omega))
        have hp2 : p.2 ≤ d := by
          by_contra hgt; exact hne0 (Prod.ext (by omega) (by omega))
        rw [prodCoeff_scaleFactors, prodCoeff_scaleFactors, hmatch p.1 hp1, hmatch p.2 hp2,
          sub_self]
      rw [hinter, add_zero]
      simp only [prodCoeff_scaleFactors, prodCoeff_zero, pow_zero, one_smul, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_mul, mul_one, add_smul, smul_sub, E]
      abel
    rw [Finset.sum_sub_distrib, hbinom_mat (d + 1)] at hsub
    exact eq_add_of_sub_eq' hsub

/-- Generalization to concatenating two lists `L₁, L₂` that already match `exp(α z S)` and
`exp(β z S)` through degree `d` with explicit `(d+1)`-th errors `c₁ • E` and `c₂ • E`. -/
private lemma prodCoeff_concat_error {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (S E : Matrix ι ι ℂ)
    (L₁ L₂ : List (Fin m × ℝ)) (d : ℕ) (α β c₁ c₂ : ℂ)
    (h1 : ∀ j ≤ d, prodCoeff H L₁ j = (α ^ j * (j.factorial : ℂ)⁻¹) • S ^ j)
    (h2 : ∀ j ≤ d, prodCoeff H L₂ j = (β ^ j * (j.factorial : ℂ)⁻¹) • S ^ j)
    (he1 : prodCoeff H L₁ (d + 1) =
      (α ^ (d + 1) * ((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1) + c₁ • E)
    (he2 : prodCoeff H L₂ (d + 1) =
      (β ^ (d + 1) * ((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1) + c₂ • E) :
    (∀ j ≤ d, prodCoeff H (L₁ ++ L₂) j = ((α + β) ^ j * (j.factorial : ℂ)⁻¹) • S ^ j) ∧
    prodCoeff H (L₁ ++ L₂) (d + 1) =
      ((α + β) ^ (d + 1) * ((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1) + (c₁ + c₂) • E := by
  have hbinom_mat : ∀ n : ℕ,
      ∑ p ∈ Finset.antidiagonal n,
        ((α ^ p.1 * (p.1.factorial : ℂ)⁻¹) • S ^ p.1) *
          ((β ^ p.2 * (p.2.factorial : ℂ)⁻¹) • S ^ p.2) =
      ((α + β) ^ n * (n.factorial : ℂ)⁻¹) • S ^ n := by
    intro n
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsc : ∑ p ∈ Finset.antidiagonal n,
        (α ^ p.1 * (p.1.factorial : ℂ)⁻¹) * (β ^ p.2 * (p.2.factorial : ℂ)⁻¹) =
        (α + β) ^ n * (n.factorial : ℂ)⁻¹ := by
      rw [add_pow, Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (α ^ x * (x.factorial : ℂ)⁻¹) * (β ^ y * (y.factorial : ℂ)⁻¹))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : (n.choose j : ℂ) =
          (n.factorial : ℂ) / ((j.factorial : ℂ) * ((n - j).factorial : ℂ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hj_le
        have hcast : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
            (n.factorial : ℂ) := by exact_mod_cast hnat
        have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnj_ne : ((n - j).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hj_ne, hnj_ne]
        linear_combination hcast
      rw [hchoose]
      have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnj_ne : ((n - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac_ne, hj_ne, hnj_ne]
    rw [← hsc, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [smul_mul_smul_comm, ← pow_add, hadd]
  constructor
  · intro j hj
    rw [prodCoeff_append, ← hbinom_mat j]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rw [h1 p.1 (by omega), h2 p.2 (by omega)]
  · rw [prodCoeff_append]
    have hmem0 : (0, d + 1) ∈ Finset.antidiagonal (d + 1) :=
      Finset.mem_antidiagonal.mpr (zero_add _)
    have hmem1 : (d + 1, 0) ∈ (Finset.antidiagonal (d + 1)).erase (0, d + 1) :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; omega,
        Finset.mem_antidiagonal.mpr (add_zero _)⟩
    have hsub : ∑ p ∈ Finset.antidiagonal (d + 1),
        (prodCoeff H L₁ p.1 * prodCoeff H L₂ p.2 -
          ((α ^ p.1 * (p.1.factorial : ℂ)⁻¹) • S ^ p.1) *
            ((β ^ p.2 * (p.2.factorial : ℂ)⁻¹) • S ^ p.2)) = (c₁ + c₂) • E := by
      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
      have hinter : ∑ p ∈ ((Finset.antidiagonal (d + 1)).erase (0, d + 1)).erase (d + 1, 0),
          (prodCoeff H L₁ p.1 * prodCoeff H L₂ p.2 -
            ((α ^ p.1 * (p.1.factorial : ℂ)⁻¹) • S ^ p.1) *
              ((β ^ p.2 * (p.2.factorial : ℂ)⁻¹) • S ^ p.2)) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne1 : p ≠ (d + 1, 0) := (Finset.mem_erase.mp hp).1
        have hp' := (Finset.mem_erase.mp hp).2
        have hne0 : p ≠ (0, d + 1) := (Finset.mem_erase.mp hp').1
        have hadd : p.1 + p.2 = d + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp').2
        have hp1 : p.1 ≤ d := by
          by_contra hgt; exact hne1 (Prod.ext (by omega) (by omega))
        have hp2 : p.2 ≤ d := by
          by_contra hgt; exact hne0 (Prod.ext (by omega) (by omega))
        rw [h1 p.1 hp1, h2 p.2 hp2, sub_self]
      rw [hinter, add_zero]
      simp only [prodCoeff_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
        one_smul, one_mul, he1, he2, add_smul]
      abel
    rw [Finset.sum_sub_distrib, hbinom_mat (d + 1)] at hsub
    exact eq_add_of_sub_eq' hsub

/-- **Order `2k` Taylor matching of Suzuki's product formula `S_{2k}`:**
For every `k ≥ 1` and every `n ≤ 2 * k`,
`prodCoeff H (suzukiFactors m k) n = (n!⁻¹) • (∑ j, H j)^n`. -/
private lemma prodCoeff_suzukiFactors_match {m : ℕ} (H : Fin m → Matrix ι ι ℂ) :
    ∀ k : ℕ, 1 ≤ k → ∀ n ≤ 2 * k,
      prodCoeff H (suzukiFactors m k) n = ((n.factorial : ℂ)⁻¹) • (∑ j : Fin m, H j) ^ n := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    -- Base case `k = 1` (`S_2`): matches `n = 0, 1`, and parity bump gives `n = 2`!
    set S := ∑ j : Fin m, H j
    have h0 : prodCoeff H (suzukiFactors m 1) 0 = ((0 : ℕ).factorial : ℂ)⁻¹ • S ^ 0 := by
      simp [prodCoeff_zero]
    have h1 : prodCoeff H (suzukiFactors m 1) 1 = ((1 : ℕ).factorial : ℂ)⁻¹ • S ^ 1 := by
      rw [prodCoeff_one]
      simp only [suzukiFactors, List.map_append, List.sum_append, List.map_map,
        List.map_reverse, List.sum_reverse, Nat.factorial_one, Nat.cast_one,
        inv_one, one_smul, pow_one]
      have hhalf : ((List.finRange m).map fun j ↦ ((1 / 2 : ℝ) : ℂ) • H j).sum =
          ((1 / 2 : ℝ) : ℂ) • S := by
        rw [← Fin.sum_univ_def, Finset.smul_sum]
      have hcomp : ((fun p : Fin m × ℝ ↦ (p.2 : ℂ) • H p.1) ∘ fun j ↦ (j, (1 / 2 : ℝ))) =
          (fun j ↦ ((1 / 2 : ℝ) : ℂ) • H j) := rfl
      rw [hcomp, hhalf, ← add_smul]
      norm_num
    have h2 : prodCoeff H (suzukiFactors m 1) 2 = ((2 : ℕ).factorial : ℂ)⁻¹ • S ^ 2 := by
      refine prodCoeff_even_bump H S (suzukiFactors_palindrome m (by omega)) (k := 1) (by omega) ?_
      intro j hj
      match j with
      | 0 => exact h0
      | 1 => exact h1
    intro n hn
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  | succ r ih =>
    set S := ∑ j : Fin m, H j
    have hprev : ∀ n ≤ 2 * (r + 1),
        prodCoeff H (suzukiFactors m (r + 1)) n = ((n.factorial : ℂ)⁻¹) • S ^ n := by
      simpa [add_comm] using ih
    let L := suzukiFactors m (r + 1)
    let p := suzukiWeight (r + 2)
    let q := 1 - 4 * p
    let d := 2 * (r + 1)
    let E := prodCoeff H L (d + 1) - (((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1)
    have hscale : ∀ (a : ℝ),
        (∀ j ≤ d, prodCoeff H (scaleFactors a L) j =
          ((a : ℂ) ^ j * (j.factorial : ℂ)⁻¹) • S ^ j) ∧
        prodCoeff H (scaleFactors a L) (d + 1) =
          ((a : ℂ) ^ (d + 1) * ((d + 1).factorial : ℂ)⁻¹) • S ^ (d + 1) +
            ((a : ℂ) ^ (d + 1)) • E := by
      intro a
      constructor
      · intro j hj
        rw [prodCoeff_scaleFactors, hprev j hj, smul_smul]
      · rw [prodCoeff_scaleFactors]
        simp only [E, smul_sub, smul_smul]
        abel
    -- Chain 4 concatenations for `scaleFactors p L ++ scaleFactors p L ++ scaleFactors q L ++
    -- scaleFactors p L ++ scaleFactors p L`!
    obtain ⟨hp1, hp2⟩ := hscale p
    obtain ⟨hq1, hq2⟩ := hscale q
    obtain ⟨h12, h12e⟩ := prodCoeff_concat_error H S E (scaleFactors p L) (scaleFactors p L) d
      (p : ℂ) (p : ℂ) ((p : ℂ) ^ (d + 1)) ((p : ℂ) ^ (d + 1)) hp1 hp1 hp2 hp2
    obtain ⟨h123, h123e⟩ := prodCoeff_concat_error H S E
      (scaleFactors p L ++ scaleFactors p L) (scaleFactors q L) d
      ((p : ℂ) + (p : ℂ)) (q : ℂ) ((p : ℂ) ^ (d + 1) + (p : ℂ) ^ (d + 1)) ((q : ℂ) ^ (d + 1))
      h12 hq1 h12e hq2
    obtain ⟨h1234, h1234e⟩ := prodCoeff_concat_error H S E
      (scaleFactors p L ++ scaleFactors p L ++ scaleFactors q L) (scaleFactors p L) d
      (((p : ℂ) + (p : ℂ)) + (q : ℂ)) (p : ℂ)
      (((p : ℂ) ^ (d + 1) + (p : ℂ) ^ (d + 1)) + (q : ℂ) ^ (d + 1)) ((p : ℂ) ^ (d + 1))
      h123 hp1 h123e hp2
    obtain ⟨h5, h5e⟩ := prodCoeff_concat_error H S E
      (scaleFactors p L ++ scaleFactors p L ++ scaleFactors q L ++ scaleFactors p L)
      (scaleFactors p L) d
      ((((p : ℂ) + (p : ℂ)) + (q : ℂ)) + (p : ℂ)) (p : ℂ)
      ((((p : ℂ) ^ (d + 1) + (p : ℂ) ^ (d + 1)) + (q : ℂ) ^ (d + 1)) + (p : ℂ) ^ (d + 1))
      ((p : ℂ) ^ (d + 1)) h1234 hp1 h1234e hp2
    have hsum1 : ((((p : ℂ) + (p : ℂ)) + (q : ℂ)) + (p : ℂ)) + (p : ℂ) = 1 := by
      simp only [q]; push_cast; ring
    have hodd0 : ((((p : ℂ) ^ (d + 1) + (p : ℂ) ^ (d + 1)) + (q : ℂ) ^ (d + 1)) +
        (p : ℂ) ^ (d + 1)) + (p : ℂ) ^ (d + 1) = 0 := by
      have hreal : 4 * p ^ (d + 1) + q ^ (d + 1) = 0 := by
        have hd : d + 1 = 2 * (r + 2) - 1 := by omega
        rw [hd]
        exact suzukiWeight_odd_cancel (k := r + 2) (by omega)
      have hcast : ((4 * p ^ (d + 1) + q ^ (d + 1) : ℝ) : ℂ) = 0 := by
        rw [hreal, Complex.ofReal_zero]
      push_cast at hcast
      linear_combination hcast
    have hlt_all : ∀ j < 2 * (r + 2),
        prodCoeff H (suzukiFactors m (r + 2)) j = ((j.factorial : ℂ)⁻¹) • S ^ j := by
      intro j hj
      change prodCoeff H (scaleFactors p L ++ scaleFactors p L ++ scaleFactors q L ++
          scaleFactors p L ++ scaleFactors p L) j = _
      by_cases hjd : j ≤ d
      · rw [h5 j hjd, hsum1, one_pow, one_mul]
      · have hjeq : j = d + 1 := by omega
        subst hjeq
        rw [h5e, hsum1, hodd0, one_pow, one_mul, zero_smul, add_zero]
    have heven := prodCoeff_even_bump H S
      (suzukiFactors_palindrome m (k := r + 2) (by omega)) (k := r + 2) (by omega) hlt_all
    intro n hn
    rw [show 1 + (r + 1) = r + 2 by omega]
    by_cases hlt : n < 2 * (r + 2)
    · exact hlt_all n hlt
    · have hneq : n = 2 * (r + 2) := by omega
      subst hneq
      exact heven

/-- Single-segment Suzuki–Trotter remainder bound for `S_{2k}(-i τ)`. -/
private lemma suzuki_single_step_error {m : ℕ} (H : Fin m → Matrix ι ι ℂ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hH : ∀ j, spectralOpNorm (H j) ≤ Λ) {k : ℕ} (hk : 1 ≤ k) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    let W : ℝ := (3 : ℝ) ^ (k - 1) * (m : ℝ) * Λ
    spectralOpNorm (evalExpProductScaled H (suzukiFactors m k) (-Complex.I * (τ : ℂ)) -
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • ∑ j : Fin m, H j)) ≤
      2 * ((W * τ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * Real.exp (W * τ) := by
  intro W
  set L := suzukiFactors m k
  set S := ∑ j : Fin m, H j
  set z : ℂ := -Complex.I * (τ : ℂ)
  have hz_norm : ‖z‖ = τ := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hτ]
  have hW_ge : weightSum L * Λ ≤ W :=
    mul_le_mul_of_nonneg_right (suzukiFactors_weightSum m hk) hΛ
  have hS_le_W : spectralOpNorm S ≤ W := by
    have hS_le : spectralOpNorm S ≤ (m : ℝ) * Λ := by
      calc spectralOpNorm S ≤ ∑ j : Fin m, spectralOpNorm (H j) := by
              rw [spectralOpNorm_eq_toEuclideanCLM]
              simp only [S, map_sum]
              refine (norm_sum_le _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun j _ ↦ (spectralOpNorm_eq_toEuclideanCLM (H j)).symm
        _ ≤ ∑ _ : Fin m, Λ := Finset.sum_le_sum fun j _ ↦ hH j
        _ = (m : ℝ) * Λ := by simp
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    calc spectralOpNorm S ≤ (m : ℝ) * Λ := hS_le
      _ = 1 * ((m : ℝ) * Λ) := (one_mul _).symm
      _ ≤ (3 : ℝ) ^ (k - 1) * ((m : ℝ) * Λ) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = W := by ring
  have hW0 : 0 ≤ W := by positivity
  -- Expand both `evalExpProductScaled` and `exp (z • S)` as `tsum`, subtract, cancel `n ≤ 2k`!
  have h1 := evalExpProductScaled_eq_tsum H L z
  have h2 : NormedSpace.exp (z • S) = ∑' n : ℕ, (z ^ n) • (((n.factorial : ℂ)⁻¹) • S ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    refine tsum_congr fun n ↦ ?_
    rw [smul_pow, smul_comm (z ^ n), ← smul_assoc]
  have hs1_norm : Summable (fun n : ℕ ↦ ‖(z ^ n) • prodCoeff H L n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial (W * τ))
    rw [← spectralOpNorm_eq_l2Norm, spectralOpNorm_smul, norm_pow, hz_norm, mul_pow,
      mul_comm (W ^ n), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((spectralOpNorm_prodCoeff_le hΛ hH L n).trans ?_)
      (by positivity)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (weightSum_nonneg L) hΛ) hW_ge n) (by positivity)
  have hs2_norm : Summable (fun n : ℕ ↦ ‖(z ^ n) • (((n.factorial : ℂ)⁻¹) • S ^ n)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial (W * τ))
    rw [← spectralOpNorm_eq_l2Norm, spectralOpNorm_smul, spectralOpNorm_smul, norm_pow, hz_norm,
      norm_inv, Complex.norm_natCast]
    have hSpow : spectralOpNorm (S ^ n) ≤ W ^ n := by
      induction n with
      | zero => simpa using spectralOpNorm_one_le (ι := ι)
      | succ n ihn =>
        rw [pow_succ, pow_succ]
        exact (spectralOpNorm_mul_le _ _).trans
          (mul_le_mul ihn hS_le_W (spectralOpNorm_nonneg _) (by positivity))
    rw [mul_pow, div_eq_mul_inv]
    calc τ ^ n * ((n.factorial : ℝ)⁻¹ * spectralOpNorm (S ^ n))
        = spectralOpNorm (S ^ n) * τ ^ n * (n.factorial : ℝ)⁻¹ := by ring
      _ ≤ W ^ n * τ ^ n * (n.factorial : ℝ)⁻¹ := by gcongr
  have hsub_tsum : evalExpProductScaled H L z - NormedSpace.exp (z • S) =
      ∑' n : ℕ, (z ^ n) • (prodCoeff H L n - ((n.factorial : ℂ)⁻¹) • S ^ n) := by
    rw [h1, h2, ← hs1_norm.of_norm.tsum_sub hs2_norm.of_norm]
    congr 1; ext n; rw [smul_sub]
  have hsdiff_norm : Summable (fun n : ℕ ↦
      ‖(z ^ n) • (prodCoeff H L n - ((n.factorial : ℂ)⁻¹) • S ^ n)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs1_norm.add hs2_norm)
    rw [smul_sub]
    exact norm_sub_le _ _
  have hsplit := hsdiff_norm.of_norm.sum_add_tsum_nat_add (2 * k + 1)
  have hhead : ∑ n ∈ Finset.range (2 * k + 1),
      (z ^ n) • (prodCoeff H L n - ((n.factorial : ℂ)⁻¹) • S ^ n) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : n ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [prodCoeff_suzukiFactors_match H k hk n hn_le, sub_self, smul_zero]
  rw [hhead, zero_add] at hsplit
  rw [hsub_tsum, ← hsplit]
  have htail_norm : Summable (fun j : ℕ ↦
      ‖(z ^ (j + (2 * k + 1))) •
        (prodCoeff H L (j + (2 * k + 1)) - (((j + (2 * k + 1)).factorial : ℂ)⁻¹) •
          S ^ (j + (2 * k + 1)))‖) :=
    hsdiff_norm.comp_injective (add_left_injective (2 * k + 1))
  have hdom : Summable (fun j : ℕ ↦
      (2 * ((W * τ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) *
        ((W * τ) ^ j / (j.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (W * τ)).mul_left _
  calc spectralOpNorm (∑' j : ℕ, (z ^ (j + (2 * k + 1))) •
          (prodCoeff H L (j + (2 * k + 1)) - (((j + (2 * k + 1)).factorial : ℂ)⁻¹) •
            S ^ (j + (2 * k + 1))))
      ≤ ∑' j : ℕ, ‖(z ^ (j + (2 * k + 1))) •
          (prodCoeff H L (j + (2 * k + 1)) - (((j + (2 * k + 1)).factorial : ℂ)⁻¹) •
            S ^ (j + (2 * k + 1)))‖ := by
          rw [spectralOpNorm_eq_l2Norm]
          exact norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' j : ℕ, (2 * ((W * τ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) *
          ((W * τ) ^ j / (j.factorial : ℝ)) := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) htail_norm hdom
        set p := j + (2 * k + 1)
        have hSpow : spectralOpNorm (S ^ p) ≤ W ^ p := by
          clear htail_norm hdom hsplit hsdiff_norm hsub_tsum hs1_norm hs2_norm
          induction p with
          | zero => simpa using spectralOpNorm_one_le (ι := ι)
          | succ p ihp =>
            rw [pow_succ, pow_succ]
            exact (spectralOpNorm_mul_le _ _).trans
              (mul_le_mul ihp hS_le_W (spectralOpNorm_nonneg _) (by positivity))
        have hterm1 : spectralOpNorm ((z ^ p) • prodCoeff H L p) ≤
            (W * τ) ^ p / (p.factorial : ℝ) := by
          rw [spectralOpNorm_smul, norm_pow, hz_norm, mul_pow, mul_comm (W ^ p), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left
            ((spectralOpNorm_prodCoeff_le hΛ hH L p).trans ?_) (by positivity)
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (weightSum_nonneg L) hΛ) hW_ge p) (by positivity)
        have hterm2 : spectralOpNorm ((z ^ p) • (((p.factorial : ℂ)⁻¹) • S ^ p)) ≤
            (W * τ) ^ p / (p.factorial : ℝ) := by
          rw [spectralOpNorm_smul, spectralOpNorm_smul, norm_pow, hz_norm, norm_inv,
            Complex.norm_natCast, mul_pow, div_eq_mul_inv]
          calc τ ^ p * ((p.factorial : ℝ)⁻¹ * spectralOpNorm (S ^ p))
              = spectralOpNorm (S ^ p) * τ ^ p * (p.factorial : ℝ)⁻¹ := by ring
            _ ≤ W ^ p * τ ^ p * (p.factorial : ℝ)⁻¹ := by gcongr
        have htri : ‖(z ^ p) • (prodCoeff H L p - ((p.factorial : ℂ)⁻¹) • S ^ p)‖ ≤
            2 * ((W * τ) ^ p / (p.factorial : ℝ)) := by
          rw [smul_sub, ← spectralOpNorm_eq_l2Norm]
          have hsub := norm_sub_le ((z ^ p) • prodCoeff H L p)
            ((z ^ p) • (((p.factorial : ℂ)⁻¹) • S ^ p))
          simp only [← spectralOpNorm_eq_l2Norm] at hsub
          linarith
        refine htri.trans ?_
        -- `j! * (2k+1)! ≤ (j + (2k+1))!` since `((j + (2k+1)).choose j) ≥ 1`!
        have hfac_mul : (j.factorial : ℝ) * ((2 * k + 1).factorial : ℝ) ≤ (p.factorial : ℝ) := by
          have hnat : j.factorial * (2 * k + 1).factorial ≤ (j + (2 * k + 1)).factorial := by
            have hc := Nat.choose_mul_factorial_mul_factorial (n := j + (2 * k + 1)) (k :=
              j) (by omega)
            rw [Nat.add_sub_cancel_left] at hc
            have hpos : 1 ≤ (j + (2 * k + 1)).choose j :=
              Nat.choose_pos (by omega)
            calc j.factorial * (2 * k + 1).factorial
                = 1 * j.factorial * (2 * k + 1).factorial := by ring
              _ ≤ (j + (2 * k + 1)).choose j * j.factorial * (2 * k + 1).factorial := by
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
              _ = (j + (2 * k + 1)).factorial := hc
          exact_mod_cast hnat
        have hpow : (W * τ) ^ p = (W * τ) ^ (2 * k + 1) * (W * τ) ^ j := by
          simp only [p, pow_add, mul_comm]
        rw [hpow]
        have hpos1 : 0 < (j.factorial : ℝ) * ((2 * k + 1).factorial : ℝ) := by positivity
        have hdiv : (W * τ) ^ (2 * k + 1) * (W * τ) ^ j / (p.factorial : ℝ) ≤
            (W * τ) ^ (2 * k + 1) * (W * τ) ^ j / ((j.factorial : ℝ) * ((2 * k +
              1).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hpos1 hfac_mul
        have heq : 2 * ((W * τ) ^ (2 * k + 1) * (W * τ) ^ j /
              ((j.factorial : ℝ) * ((2 * k + 1).factorial : ℝ))) =
            2 * ((W * τ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
              ((W * τ) ^ j / (j.factorial : ℝ)) := by ring
        linarith
    _ = 2 * ((W * τ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * Real.exp (W * τ) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- **Lemma 1 (Product Formula Bound, `arXiv:2408.10553`, Section 2; Berry–Ahokas–Cleve–Sanders
2007, Theorem 1 — with the standard summand norm bound `∀ j, ‖H j‖ ≤ ‖H‖`).**
Given Hermitian summands `H : Fin m → Matrix ι ι ℂ` with `H_sum = ∑ j, H j` and
`∀ j, ‖H j‖ ≤ ‖H_sum‖`, any positive integer `k ≥ 1`, `0 < ε ≤ 1`, and
`1 ≤ 2 m 5^(k-1) ‖H_sum‖ t`, there exists a sequence `L` of elementary exponentials
`e^{-i H_j t'}` such that:
1. `(L.length : ℝ) ≤ 2 m^2 5^(2k) ‖H_sum‖ t (m ‖H_sum‖ t / ε)^(1/(2k))`, and
2. `‖evalExpProduct H L - exp (-i t H_sum)‖ < ε` (in spectral norm). -/
theorem product_formula_bound {m k : ℕ} (hk : 1 ≤ k) (H : Fin m → Matrix ι ι ℂ)
    (hHerm : ∀ j, (H j).IsHermitian)
    (hbound : ∀ j, spectralOpNorm (H j) ≤ spectralOpNorm (∑ i, H i))
    {t ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hcond : 1 ≤ 2 * (m : ℝ) * (5 : ℝ) ^ (k - 1) * spectralOpNorm (∑ i, H i) * t) :
    ∃ L : List (Fin m × ℝ),
      (L.length : ℝ) ≤
        2 * (m : ℝ) ^ 2 * (5 : ℝ) ^ (2 * k) * spectralOpNorm (∑ i, H i) * t *
          ((m : ℝ) * spectralOpNorm (∑ i, H i) * t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) ∧
      spectralOpNorm (evalExpProduct H L -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • ∑ i, H i)) < ε := by
  set S := ∑ i, H i
  set Λ := spectralOpNorm S
  have hΛ_nonneg : 0 ≤ Λ := spectralOpNorm_nonneg S
  -- From `1 ≤ 2 m 5^(k-1) Λ t`, deduce `m ≥ 1`, `Λ > 0`, `t > 0`!
  have hmt_pos : 0 < (m : ℝ) * Λ * t := by
    have h5pos : (0 : ℝ) < 2 * (5 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have hm_pos : 0 < (m : ℝ) := by
    by_contra hle; push Not at hle
    have hm0 : (m : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg m)
    rw [hm0, zero_mul, zero_mul] at hmt_pos; exact lt_irrefl 0 hmt_pos
  have hΛ_pos : 0 < Λ := by
    by_contra hle; push Not at hle
    have h0 : Λ = 0 := le_antisymm hle hΛ_nonneg
    rw [h0, mul_zero, zero_mul] at hmt_pos; exact lt_irrefl 0 hmt_pos
  have ht_pos : 0 < t := by
    by_contra hle; push Not at hle
    have : (m : ℝ) * Λ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  set X : ℝ := (m : ℝ) * Λ * t
  have hX_pos : 0 < X := hmt_pos
  have hX_cond : 1 ≤ 2 * (5 : ℝ) ^ (k - 1) * X := by
    simpa [X, mul_assoc, mul_left_comm, mul_comm] using hcond
  set R : ℝ := (5 : ℝ) ^ (k + 1) * X * (X / ε) ^ ((1 : ℝ) / (2 * k : ℝ))
  -- Lower bound `R > 3` so `r := ⌊R⌋₊` satisfies `r ≥ 3` and `r ≥ (2/3) R`!
  have hXε_lb : (2 * (5 : ℝ) ^ (k - 1))⁻¹ ≤ X / ε := by
    have h1 : (2 * (5 : ℝ) ^ (k - 1))⁻¹ ≤ X := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    exact h1.trans (le_div_iff₀ hε_pos |>.mpr (by nlinarith))
  have hrpow_lb : (10 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (X / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) := by
    have h2k_ge : (2 : ℝ) ≤ (2 * k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hbase_le : (10 : ℝ)⁻¹ ≤ (2 * (5 : ℝ) ^ (k - 1))⁻¹ ^ ((1 : ℝ) / (k : ℝ)) := by
      -- Better: `(2 * 5^(k-1))^(1/(2k)) ≤ √10` since `2 * 5^(k-1) ≤ 10^k`!
      have h1 : (2 : ℝ) * (5 : ℝ) ^ (k - 1) ≤ (10 : ℝ) ^ k := by
        have h10 : (10 : ℝ) ^ k = (2 : ℝ) ^ k * (5 : ℝ) ^ k := by
          rw [← mul_pow]; norm_num
        rw [h10]
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ k := le_self_pow₀ (by norm_num) (by omega)
        have h5le : (5 : ℝ) ^ (k - 1) ≤ (5 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul h2le h5le (by positivity) (by positivity)
      have h2 : ((2 : ℝ) * (5 : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ)) ≤ 10 := by
        calc ((2 : ℝ) * (5 : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ))
            ≤ ((10 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
          _ = 10 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      rw [Real.inv_rpow (by positivity)]
      exact inv_anti₀ (by positivity) h2
    have hstep1 : ((2 * (5 : ℝ) ^ (k - 1))⁻¹) ^ ((1 : ℝ) / (2 * k : ℝ)) ≤
        (X / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hXε_lb (by positivity)
    refine le_trans ?_ hstep1
    have hsplit : (1 : ℝ) / (2 * k : ℝ) = ((1 : ℝ) / (k : ℝ)) * (1 / 2 : ℝ) := by ring
    rw [hsplit, Real.rpow_mul (by positivity)]
    calc (10 : ℝ) ^ (-(1 / 2 : ℝ)) = ((10 : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
            rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      _ ≤ (((2 * (5 : ℝ) ^ (k - 1))⁻¹) ^ ((1 : ℝ) / (k : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
  have h10_half : (1 / 4 : ℝ) ≤ (10 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq : ((1 / 4 : ℝ)) ^ (2 : ℕ) ≤ ((10 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hlt; push Not at hlt
    have : ((10 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) < (1 / 4 : ℝ) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have h5X : (25 / 2 : ℝ) ≤ (5 : ℝ) ^ (k + 1) * X := by
    have h5eq : (5 : ℝ) ^ (k + 1) = 25 * (5 : ℝ) ^ (k - 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [h5eq]; linarith
  have hR_ge : (3 : ℝ) < R := by
    have h1 : (25 / 2 : ℝ) * (1 / 4 : ℝ) ≤ R :=
      mul_le_mul h5X (h10_half.trans hrpow_lb) (by norm_num) (by positivity)
    linarith
  let r : ℕ := Nat.floor R
  have hr_le : (r : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hr_gt : R - 1 < (r : ℝ) := Nat.sub_one_lt_floor R
  have hr_ge3 : 3 ≤ r := by
    have : (3 : ℝ) ≤ (r : ℝ) := by
      have h3 : (3 : ℕ) ≤ Nat.floor R := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast h3
    exact_mod_cast this
  have hr_pos : 0 < (r : ℝ) := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge3
    linarith
  have hr_frac : (2 / 3 : ℝ) * R ≤ (r : ℝ) := by linarith
  -- Build the `r`-segment Suzuki–Trotter factor list `L`!
  let seg : List (Fin m × ℝ) := scaleFactors (t / (r : ℝ)) (suzukiFactors m k)
  let L : List (Fin m × ℝ) := (List.replicate r seg).flatten
  refine ⟨L, ?_, ?_⟩
  · -- Gate / exponential count bound:
    have hlen : L.length = r * (2 * m * 5 ^ (k - 1)) := by
      simp only [L, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
        seg, scaleFactors_length, suzukiFactors_length m hk]
    rw [hlen]
    push_cast
    calc (r : ℝ) * (2 * (m : ℝ) * (5 : ℝ) ^ (k - 1))
        ≤ R * (2 * (m : ℝ) * (5 : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = 2 * (m : ℝ) ^ 2 * (5 : ℝ) ^ (2 * k) * Λ * t * (X / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) := by
          have h5pow : (5 : ℝ) ^ (k + 1) * (5 : ℝ) ^ (k - 1) = (5 : ℝ) ^ (2 * k) := by
            rw [← pow_add]; congr 1; omega
          simp only [R, X]
          calc (5 : ℝ) ^ (k + 1) * ((m : ℝ) * Λ * t) *
                ((m : ℝ) * Λ * t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) *
                (2 * (m : ℝ) * (5 : ℝ) ^ (k - 1))
              = 2 * (m : ℝ) ^ 2 * ((5 : ℝ) ^ (k + 1) * (5 : ℝ) ^ (k - 1)) * Λ * t *
                  ((m : ℝ) * Λ * t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) := by ring
            _ = _ := by rw [h5pow]
  · -- Spectral-norm error bound `< ε`:
    have heval_L : evalExpProduct H L =
        (evalExpProductScaled H (suzukiFactors m k)
          (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ))) ^ r := by
      have hflat : ∀ n : ℕ, evalExpProductScaled H ((List.replicate n seg).flatten) (-Complex.I) =
          (evalExpProductScaled H seg (-Complex.I)) ^ n := by
        intro n
        induction n with
        | zero => simp [evalExpProductScaled_nil]
        | succ n ihn =>
          simp only [List.replicate_succ, List.flatten_cons, evalExpProductScaled_append, ihn,
            pow_succ']
      rw [evalExpProduct_eq_scaled, hflat r, evalExpProductScaled_scaleFactors]
    have hexp_pow : NormedSpace.exp ((-Complex.I * (t : ℂ)) • S) =
        (NormedSpace.exp ((-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) • S)) ^ r := by
      have hcomm : ∀ n : ℕ, (NormedSpace.exp ((-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) • S)) ^ n =
          NormedSpace.exp (((n : ℂ) * (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ))) • S) := by
        intro n
        induction n with
        | zero => simp [NormedSpace.exp_zero]
        | succ n ihn =>
          rw [pow_succ, ihn,
            ← Matrix.exp_add_of_commute _ _ (((Commute.refl S).smul_left _).smul_right _),
            ← add_smul]
          congr 2; push_cast; ring
      rw [hcomm r]
      congr 1
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hr_ne]
    rw [heval_L, hexp_pow]
    have hU_unit : evalExpProductScaled H (suzukiFactors m k)
        (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) ∈ Matrix.unitaryGroup ι ℂ :=
      evalExpProductScaled_mem_unitaryGroup hHerm (suzukiFactors m k) (t / (r : ℝ))
    have hV_unit : NormedSpace.exp ((-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) • S) ∈
        Matrix.unitaryGroup ι ℂ := by
      have hS_herm : S.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (hHerm j).eq
      exact exp_neg_I_smul_mem_unitaryGroup hS_herm (t / (r : ℝ))
    have hstep := suzuki_single_step_error H hΛ_nonneg hbound hk (τ := t / (r : ℝ)) (by positivity)
    set W : ℝ := (3 : ℝ) ^ (k - 1) * (m : ℝ) * Λ
    have htele : spectralOpNorm
        ((evalExpProductScaled H (suzukiFactors m k) (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ))) ^ r -
          (NormedSpace.exp ((-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) • S)) ^ r) ≤
        (r : ℝ) * (2 * ((W * (t / (r : ℝ))) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          Real.exp (W * (t / (r : ℝ)))) :=
      (spectralOpNorm_pow_sub_pow_le hU_unit hV_unit r).trans
        (mul_le_mul_of_nonneg_left hstep (by positivity))
    refine htele.trans_lt ?_
    -- Bound `x := W * t / r ≤ 1/2`, so `Real.exp x ≤ 2`!
    have hWt : W * (t / (r : ℝ)) = (3 : ℝ) ^ (k - 1) * X / (r : ℝ) := by
      simp only [W, X]; ring
    have hx_le : W * (t / (r : ℝ)) ≤ 1 / 2 := by
      rw [hWt, div_le_iff₀ hr_pos]
      have h3_le : (3 : ℝ) ^ (k - 1) ≤ (5 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (k - 1)
      have hR_lb : (5 : ℝ) ^ (k + 1) * X * (1 / 4 : ℝ) ≤ R :=
        mul_le_mul_of_nonneg_left (h10_half.trans hrpow_lb) (by positivity)
      have h5eq : (5 : ℝ) ^ (k + 1) = 25 * (5 : ℝ) ^ (k - 1) := by
        have : k + 1 = (k - 1) + 2 := by omega
        rw [this, pow_add]; ring
      rw [h5eq] at hR_lb
      have h1 : (3 : ℝ) ^ (k - 1) * X ≤ (5 : ℝ) ^ (k - 1) * X :=
        mul_le_mul_of_nonneg_right h3_le hX_pos.le
      nlinarith
    have hexp_le2 : Real.exp (W * (t / (r : ℝ))) ≤ 2 := by
      calc Real.exp (W * (t / (r : ℝ))) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hx_le
        _ ≤ 2 := by
            have h1 := Real.exp_bound (x := 1 / 2) (n := 2) (by norm_num) (by norm_num)
            have h2 := abs_sub_le_iff.mp h1 |>.1
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
              Nat.factorial] at h2
            norm_num at h2
            linarith
    -- Simplify `r * (2 * ((3^(k-1) X / r)^(2k+1) / (2k+1)!) * exp(x))`!
    have hfac_ge6 : (6 : ℝ) ≤ ((2 * k + 1).factorial : ℝ) := by
      have : 3 ≤ 2 * k + 1 := by omega
      have hnat : 6 ≤ (2 * k + 1).factorial := by
        calc 6 = Nat.factorial 3 := rfl
          _ ≤ (2 * k + 1).factorial := Nat.factorial_le this
      exact_mod_cast hnat
    have hcancel : (r : ℝ) * ((W * (t / (r : ℝ))) ^ (2 * k + 1)) =
        ((3 : ℝ) ^ (k - 1) * X) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) := by
      rw [hWt, div_pow, pow_succ (r : ℝ) (2 * k)]
      field_simp [hr_pos.ne']
    have hr_pow : ((2 / 3 : ℝ) * R) ^ (2 * k) ≤ (r : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hr_frac (2 * k)
    have hR_pow : R ^ (2 * k) =
        ((5 : ℝ) ^ (k + 1)) ^ (2 * k) * X ^ (2 * k + 1) / ε := by
      have hrpow_cancel : ((X / ε) ^ ((1 : ℝ) / (2 * k : ℝ))) ^ (2 * k) = X / ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hne : (2 * k : ℝ) ≠ 0 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hcast : ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) := by push_cast; rfl
        rw [hcast, one_div_mul_cancel hne, Real.rpow_one]
      simp only [R, mul_pow, hrpow_cancel]
      rw [pow_succ]
      ring
    have hnum_den : ((3 : ℝ) ^ (k - 1) * X) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) ≤
        ε * (((3 : ℝ) ^ (k - 1)) ^ (2 * k + 1) / ((2 / 3 : ℝ) ^ (2 * k) * ((5 : ℝ) ^ (k +
          1)) ^ (2 * k))) := by
      calc ((3 : ℝ) ^ (k - 1) * X) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k)
          ≤ ((3 : ℝ) ^ (k - 1) * X) ^ (2 * k + 1) / (((2 / 3 : ℝ) * R) ^ (2 * k)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hr_pow
        _ = ε * (((3 : ℝ) ^ (k - 1)) ^ (2 * k + 1) /
              ((2 / 3 : ℝ) ^ (2 * k) * ((5 : ℝ) ^ (k + 1)) ^ (2 * k))) := by
            rw [mul_pow (2 / 3 : ℝ) R, hR_pow, mul_pow ((3 : ℝ) ^ (k - 1)) X]
            field_simp [hX_pos.ne', hε_pos.ne']
    -- Show the pure numerical factor `((3^(k-1))^(2k+1)) / ((2/3)^(2k) * (5^(k+1))^(2k)) ≤ 1`!
    have hnum_le_den : ((3 : ℝ) ^ (k - 1)) ^ (2 * k + 1) ≤
        (2 / 3 : ℝ) ^ (2 * k) * ((5 : ℝ) ^ (k + 1)) ^ (2 * k) := by
      -- Notice `(2/3)^(2k) * 5^(2k(k+1)) = (10/3)^(2k) * 5^(2k^2) ≥ 3^(2k) * 3^(2k^2) = 3^(2k^2 +
      -- 2k)`
      -- while `3^((k-1)(2k+1)) = 3^(2k^2 - k - 1) ≤ 3^(2k^2 + 2k)`!
      have h1 : (3 : ℝ) ^ ((k - 1) * (2 * k + 1)) ≤ (3 : ℝ) ^ (2 * k * k + 2 * k) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hk1 : k - 1 ≤ k := Nat.sub_le k 1
        calc (k - 1) * (2 * k + 1) ≤ k * (2 * k + 1) := Nat.mul_le_mul_right _ hk1
          _ ≤ 2 * k * k + 2 * k := by nlinarith
      have h2 : (3 : ℝ) ^ (2 * k * k) ≤ (5 : ℝ) ^ (2 * k * k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h3 : (3 : ℝ) ^ (2 * k) ≤ (10 / 3 : ℝ) ^ (2 * k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc ((3 : ℝ) ^ (k - 1)) ^ (2 * k + 1)
          = (3 : ℝ) ^ ((k - 1) * (2 * k + 1)) := (pow_mul _ _ _).symm
        _ ≤ (3 : ℝ) ^ (2 * k * k + 2 * k) := h1
        _ = (3 : ℝ) ^ (2 * k) * (3 : ℝ) ^ (2 * k * k) := by rw [pow_add, mul_comm]
        _ ≤ (10 / 3 : ℝ) ^ (2 * k) * (5 : ℝ) ^ (2 * k * k) :=
            mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = (2 / 3 : ℝ) ^ (2 * k) * ((5 : ℝ) ^ (k + 1)) ^ (2 * k) := by
            have h10 : (10 / 3 : ℝ) = (2 / 3 : ℝ) * 5 := by norm_num
            rw [h10, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
            congr 2; ring
    have hratio_le1 : ((3 : ℝ) ^ (k - 1)) ^ (2 * k + 1) /
        ((2 / 3 : ℝ) ^ (2 * k) * ((5 : ℝ) ^ (k + 1)) ^ (2 * k)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hnum_le_den
    calc (r : ℝ) * (2 * ((W * (t / (r : ℝ))) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            Real.exp (W * (t / (r : ℝ))))
        = (2 / ((2 * k + 1).factorial : ℝ)) * Real.exp (W * (t / (r : ℝ))) *
            ((r : ℝ) * (W * (t / (r : ℝ))) ^ (2 * k + 1)) := by ring
      _ ≤ (2 / 6) * 2 * (ε * 1) := by
          rw [hcancel]
          have hcoeff : 2 / ((2 * k + 1).factorial : ℝ) * Real.exp (W * (t / (r : ℝ))) ≤
              2 / 6 * 2 :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hfac_ge6)
              hexp_le2 (Real.exp_nonneg _) (by norm_num)
          have hmain : ((3 : ℝ) ^ (k - 1) * X) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) ≤ ε * 1 :=
            hnum_den.trans (mul_le_mul_of_nonneg_left hratio_le1 hε_pos.le)
          exact mul_le_mul hcoeff hmain (by positivity) (by norm_num)
      _ < ε := by linarith

end SuzukiConstruction

/-! ### Formalization Note Counterexample: Unguarded Lemma 1 without `‖H_j‖ ≤ ‖H‖` -/

section Lemma1Counterexample

/-- Helper: Euler's formula for an involution `A` (`A^2 = 1`):
`exp (-i θ A) = (cos θ) • 1 - (i sin θ) • A`. -/
private lemma exp_neg_I_of_sq_eq_one {A : Matrix Bool Bool ℂ} (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • A := by
  have hclm : Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A)) =
      Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        ((Real.cos θ : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * (Real.sin θ : ℂ)) • A) := by
    ext v b
    -- Decompose `v = (1/2)(v + A v) + (1/2)(v - A v)` into `+1` and `-1` eigenvectors of `A`!
    let Av := Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) A v
    have hAAv : Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) A Av = v := by
      change (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) A *
          Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) A) v = v
      rw [← map_mul, hA, map_one]; rfl
    let vPlus : EuclideanSpace ℂ Bool := ((1 / 2 : ℂ)) • (v + Av)
    let vMinus : EuclideanSpace ℂ Bool := ((1 / 2 : ℂ)) • (v - Av)
    have hv_eq : v = vPlus + vMinus := by
      simp only [vPlus, vMinus]; module
    have hvPlus_eig : Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        ((-Complex.I * (θ : ℂ)) • A) vPlus = (-Complex.I * (θ : ℂ)) • vPlus := by
      simp only [map_smul, smul_apply, vPlus, map_add, hAAv]
      change (1 / 2 : ℂ) • ((-Complex.I * (θ : ℂ)) • Av + (-Complex.I * (θ : ℂ)) • v) = _
      rw [← smul_add, add_comm Av v, smul_comm]
    have hvMinus_eig : Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        ((-Complex.I * (θ : ℂ)) • A) vMinus = (Complex.I * (θ : ℂ)) • vMinus := by
      simp only [map_smul, smul_apply, vMinus, map_sub, hAAv]
      change (1 / 2 : ℂ) • ((-Complex.I * (θ : ℂ)) • Av - (-Complex.I * (θ : ℂ)) • v) = _
      rw [← smul_sub]
      have h1 : Av - v = -(v - Av) := by abel
      rw [h1, smul_neg, ← neg_smul, smul_comm]
      congr 1; ring
    have hlhs : Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A)) v =
        Complex.exp (-Complex.I * (θ : ℂ)) • vPlus +
          Complex.exp (Complex.I * (θ : ℂ)) • vMinus := by
      conv_lhs => rw [hv_eq]
      rw [map_add, exp_toEuclideanCLM_of_eigenvector hvPlus_eig,
        exp_toEuclideanCLM_of_eigenvector hvMinus_eig]
    have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have heq : Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A)) v =
        Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
          ((Real.cos θ : ℂ) • (1 : Matrix Bool Bool ℂ) -
            (Complex.I * (Real.sin θ : ℂ)) • A) v := by
      rw [hlhs, hexp_neg, hexp_pos]
      simp only [vPlus, vMinus, map_sub, map_smul, map_one, sub_apply,
        smul_apply, one_apply_eq_self, Av]
      module
    exact congrArg (fun ξ : EuclideanSpace ℂ Bool ↦ ξ.ofLp b) heq
  exact Matrix.toEuclideanCLM.injective hclm

/-- **Counterexample for `README.md` `## Formalization Notes` (Lemma 1, `main.tex:102-108`):**
Without a norm bound on the individual summands `H_j` (such as `∀ j, ‖H_j‖ ≤ ‖H‖` from Berry et al.
2007 Theorem 1), the literal statement of Lemma 1 is false: taking `m = 2`, `H₀ = 2000 σ_z`,
`H₁ = -2000 σ_z + σ_x` (so `H = H₀ + H₁ = σ_x` has `‖H‖ = 1`), `k = 1`, `t = 1`, `ε = 1/2`,
the standing hypotheses `ε ≤ 1 ≤ 2 m 5^(k-1) ‖H‖ t` hold and Lemma 1 claims an upper bound of
`400` exponentials, yet **every** product of `≤ 400` exponentials `∏ e^{-i s_r H_{j_r}}` (with
arbitrary real `s_r` and arbitrary index sequence `j_r`) has spectral-norm distance `> 1/2`
from `e^{-i H}`. -/
theorem product_formula_counterexample_without_term_bound :
    let σx : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = !b then 1 else 0
    let σz : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then (-1 : ℂ) else 1
    let H : Fin 2 → Matrix Bool Bool ℂ := ![((2000 : ℝ) : ℂ) • σz, ((-2000 : ℝ) : ℂ) • σz + σx]
    let Hsum : Matrix Bool Bool ℂ := ∑ j : Fin 2, H j
    let k : ℕ := 1
    let t : ℝ := 1
    let ε : ℝ := 1 / 2
    (∀ j, (H j).IsHermitian) ∧
    Hsum = σx ∧
    spectralOpNorm Hsum = 1 ∧
    0 < k ∧ 0 < ε ∧ ε ≤ 1 ∧
    1 ≤ 2 * (2 : ℝ) * (5 : ℝ) ^ (k - 1) * spectralOpNorm Hsum * t ∧
    2 * (2 : ℝ) ^ 2 * (5 : ℝ) ^ (2 * k) * spectralOpNorm Hsum * t *
      ((2 : ℝ) * spectralOpNorm Hsum * t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) = 400 ∧
    ∀ L : List (Fin 2 × ℝ), (L.length : ℝ) ≤ 400 →
      ε < spectralOpNorm (evalExpProduct H L -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hsum)) := by
  intro σx σz H Hsum k t ε
  have hσx_herm : σx.IsHermitian := by
    ext a b; cases a <;> cases b <;> simp [σx, Matrix.conjTranspose_apply]
  have hσz_herm : σz.IsHermitian := by
    ext a b; cases a <;> cases b <;> simp [σz, Matrix.conjTranspose_apply]
  have hHerm : ∀ j : Fin 2, (H j).IsHermitian := by
    intro j; fin_cases j
    · change (((2000 : ℝ) : ℂ) • σz).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hσz_herm.eq]
      simp
    · change (((-2000 : ℝ) : ℂ) • σz + σx).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        hσz_herm.eq, hσx_herm.eq]
      simp
  have hHsum_eq : Hsum = σx := by
    simp only [Hsum, Fin.sum_univ_two, H, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext a b; simp
  have hσx_sq : σx * σx = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
    cases a <;> cases b <;> simp [σx]
  have hσx_unit : σx ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change σx * σxᴴ = 1
    rw [hσx_herm.eq, hσx_sq]
  have hHsum_norm : spectralOpNorm Hsum = 1 := by
    rw [hHsum_eq]
    exact spectralOpNorm_unitary hσx_unit
  have h400 : 2 * (2 : ℝ) ^ 2 * (5 : ℝ) ^ (2 * k) * spectralOpNorm Hsum * t *
      ((2 : ℝ) * spectralOpNorm Hsum * t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) = 400 := by
    rw [hHsum_norm]
    simp only [k, t, ε]
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    norm_num at h4 ⊢
  refine ⟨hHerm, hHsum_eq, hHsum_norm, by norm_num, by norm_num, by norm_num,
    by rw [hHsum_norm]; norm_num, h400, fun L hL ↦ ?_⟩
  -- Key step: any product `U = evalExpProduct H L` satisfies `‖U true false‖ ≤ L.length / 2000`!
  set ω : ℝ := Real.sqrt (2000 ^ 2 + 1)
  have hω_gt : 2000 < ω := by
    have : Real.sqrt (2000 ^ 2) < Real.sqrt (2000 ^ 2 + 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2000)] using this
  have hω_sq : ω ^ 2 = 2000 ^ 2 + 1 := Real.sq_sqrt (by norm_num)
  have hH1_sq : (((ω⁻¹ : ℝ) : ℂ) • H 1) * (((ω⁻¹ : ℝ) : ℂ) • H 1) = 1 := by
    have hH1_sq_raw : H 1 * H 1 = ((2000 ^ 2 + 1 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_bool]
      cases a <;> cases b <;> simp [H, σz, σx] <;> norm_num
    rw [smul_mul_smul_comm, hH1_sq_raw, smul_smul]
    have hcoeff : ((ω⁻¹ : ℝ) : ℂ) * ((ω⁻¹ : ℝ) : ℂ) * ((2000 ^ 2 + 1 : ℝ) : ℂ) = 1 := by
      have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hsqc : (ω : ℂ) * (ω : ℂ) = ((2000 ^ 2 + 1 : ℝ) : ℂ) := by
        rw [← sq, ← Complex.ofReal_pow, hω_sq]
      rw [← hsqc]; push_cast; field_simp [hω_ne]
    rw [hcoeff, one_smul]
  -- Track `‖(evalExpProduct H L *ᵥ ket false) true‖ ≤ L.length / 2000` by induction on `L`!
  have hstep_bound : ∀ (p : Fin 2 × ℝ) (v : EuclideanSpace ℂ Bool), ‖v‖ ≤ 1 →
      ‖(Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (p.2 : ℂ)) • H p.1)) v).ofLp true‖ ≤
        ‖v.ofLp true‖ + 1 / 2000 := by
    intro ⟨j, s⟩ v hv
    fin_cases j
    · -- `H 0 = 2000 σz` is diagonal, so `exp (-i s H 0)` preserves `‖v true‖`!
      change ‖(Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H 0)) v).ofLp true‖ ≤ _
      have hdiag : (-Complex.I * (s : ℂ)) • H 0 =
          Matrix.diagonal (fun b : Bool ↦ (-Complex.I * (s : ℂ)) * ((2000 : ℝ) : ℂ) *
            if b then (-1 : ℂ) else 1) := by
        ext a b; cases a <;> cases b <;> simp [H, σz]
      rw [hdiag, Matrix.exp_diagonal, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, norm_mul]
      have hexp_norm : ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) * ((2000 : ℝ) : ℂ) * (-1 : ℂ))‖ =
        1 := by
        rw [← Complex.exp_eq_exp_ℂ,
          show (-Complex.I * (s : ℂ)) * ((2000 : ℝ) : ℂ) * (-1 : ℂ) =
            ((s * 2000 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (s * 2000)
      simp only [Pi.exp_def, ↓reduceIte, hexp_norm, one_mul]
      linarith
    · -- `H 1 = -2000 σz + σx` satisfies `exp (-i s H 1) = cos(ω s) 1 - i sin(ω s) / ω * H 1`!
      change ‖(Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H 1)) v).ofLp true‖ ≤ _
      have hscale : (-Complex.I * (s : ℂ)) • H 1 =
          (-Complex.I * ((ω * s : ℝ) : ℂ)) • (((ω⁻¹ : ℝ) : ℂ) • H 1) := by
        rw [smul_smul]
        congr 1
        have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        push_cast; field_simp [hω_ne]
      rw [hscale, exp_neg_I_of_sq_eq_one hH1_sq (ω * s), Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, Fintype.sum_bool]
      have htf : (((Real.cos (ω * s) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * (Real.sin (ω * s) : ℂ)) • (((ω⁻¹ : ℝ) : ℂ) • H 1)) true false) =
          -(Complex.I * ((Real.sin (ω * s) / ω : ℝ) : ℂ)) := by
        simp [H, σz, σx, div_eq_mul_inv]; ring
      have htt : (((Real.cos (ω * s) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * (Real.sin (ω * s) : ℂ)) • (((ω⁻¹ : ℝ) : ℂ) • H 1)) true true) =
          (Real.cos (ω * s) : ℂ) - Complex.I * ((2000 * Real.sin (ω * s) / ω : ℝ) : ℂ) := by
        simp [H, σz, σx, div_eq_mul_inv]; ring
      rw [htf, htt]
      have h1 : ‖-(Complex.I * ((Real.sin (ω * s) / ω : ℝ) : ℂ))‖ ≤ 1 / 2000 := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (by linarith : 0 < ω)]
        calc |Real.sin (ω * s)| / ω ≤ 1 / ω :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by linarith)
          _ ≤ 1 / 2000 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hω_gt.le
      have h2 : ‖(Real.cos (ω * s) : ℂ) - Complex.I * ((2000 * Real.sin (ω * s) / ω : ℝ) : ℂ)‖ ≤
        1 := by
        refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
          one_mul, zero_sub, neg_mul, mul_neg, neg_neg]
        have hratio : (2000 / ω) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity), hω_sq]; norm_num
        have hsin2 : (2000 * Real.sin (ω * s) / ω) ^ 2 ≤ Real.sin (ω * s) ^ 2 := by
          rw [show 2000 * Real.sin (ω * s) / ω = (2000 / ω) * Real.sin (ω * s) by ring, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) hratio
        nlinarith [Real.cos_sq_add_sin_sq (ω * s)]
      have hv0 : ‖v.ofLp false‖ ≤ 1 := (PiLp.norm_apply_le v false).trans hv
      calc ‖((Real.cos (ω * s) : ℂ) - Complex.I * ((2000 * Real.sin (ω * s) / ω : ℝ) : ℂ)) *
              v.ofLp true + -(Complex.I * ((Real.sin (ω * s) / ω : ℝ) : ℂ)) * v.ofLp false‖
          ≤ ‖((Real.cos (ω * s) : ℂ) - Complex.I * ((2000 * Real.sin (ω * s) / ω : ℝ) : ℂ)) *
              v.ofLp true‖ +
            ‖-(Complex.I * ((Real.sin (ω * s) / ω : ℝ) : ℂ)) * v.ofLp false‖ := norm_add_le _ _
        _ = ‖(Real.cos (ω * s) : ℂ) - Complex.I * ((2000 * Real.sin (ω * s) / ω : ℝ) : ℂ)‖ *
              ‖v.ofLp true‖ +
            ‖-(Complex.I * ((Real.sin (ω * s) / ω : ℝ) : ℂ))‖ * ‖v.ofLp false‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖v.ofLp true‖ + (1 / 2000) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
              (mul_le_mul h1 hv0 (norm_nonneg _) (by norm_num))
        _ = ‖v.ofLp true‖ + 1 / 2000 := by ring
  have hprod_bound : ∀ K : List (Fin 2 × ℝ),
      ‖(Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (evalExpProduct H K) (ket false)).ofLp true‖ ≤
        (K.length : ℝ) / 2000 := by
    intro K
    induction K with
    | nil =>
      simp [evalExpProduct_nil, ket_apply]
    | cons p K ih =>
      simp only [evalExpProduct_cons, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hK_unit : evalExpProduct H K ∈ Matrix.unitaryGroup Bool ℂ :=
        evalExpProduct_mem_unitaryGroup hHerm K
      have hnorm : ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 :=
        ℂ) (evalExpProduct H K) (ket false)‖ ≤ 1 := by
        calc ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (evalExpProduct H K) (ket false)‖
            ≤ spectralOpNorm (evalExpProduct H K) * ‖ket (false : Bool)‖ :=
              norm_toEuclideanCLM_le _ _
          _ ≤ 1 * 1 := by
              rw [norm_ket]
              exact mul_le_mul_of_nonneg_right (spectralOpNorm_unitary_le_one hK_unit) zero_le_one
          _ = 1 := one_mul 1
      have hstep := hstep_bound p (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (evalExpProduct H K)
        (ket false)) hnorm
      change ‖(Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (p.2 : ℂ)) • H p.1))
        (Matrix.toEuclideanCLM (n := Bool) (𝕜 :=
          ℂ) (evalExpProduct H K) (ket false))).ofLp true‖ ≤ _
      linarith
  have hU_entry : ‖evalExpProduct H L true false‖ ≤ 1 / 5 := by
    have h1 := hprod_bound L
    have h2 : (Matrix.toEuclideanCLM (n := Bool) (𝕜 :=
      ℂ) (evalExpProduct H L) (ket false)).ofLp true =
        evalExpProduct H L true false := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      simp [ket_apply]
    rw [h2] at h1
    linarith
  have hsin1 : (4 / 5 : ℝ) < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (x := 1) zero_lt_one
    norm_num at h
    linarith
  have htarget_entry : ‖(NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hsum)) true false‖ =
    Real.sin 1 := by
    rw [hHsum_eq, exp_neg_I_of_sq_eq_one hσx_sq t]
    simp only [t, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Bool.true_eq_false,
      ↓reduceIte, σx, Matrix.of_apply, Bool.not_false, smul_eq_mul, mul_one]
    rw [mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact Real.norm_of_nonneg (by linarith)
  have hentry_le := norm_entry_le_spectralOpNorm
    (evalExpProduct H L - NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hsum)) true false
  have hdiff_ge : Real.sin 1 - 1 / 5 ≤
      ‖(evalExpProduct H L - NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hsum)) true false‖ := by
    rw [Matrix.sub_apply]
    have hrev := norm_sub_norm_le (NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hsum) true false)
      (evalExpProduct H L true false)
    rw [norm_sub_rev, htarget_entry] at hrev
    linarith
  simp only [ε]
  linarith

end Lemma1Counterexample

end Papers.arxiv_2408_10553
