/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v1),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16163.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Theorem 1 of `arXiv:2412.16163v1`

Formalizes two counterexamples to Theorem 1 (`\label{theorom_PT_Algorithm}`,
`bare_jrnl_Final_Revised_SGN.tex`, L728–853):
1. `not_convexOn_exp_rpow_mul_rpow` and `counterexample_jensen_step`: for `0 < p < 1/2`,
   `u ↦ exp(u^p) u^{1-p}` is not convex on `[0, ∞)` and the Jensen step (eqs. 822–823) fails
   strictly on the unweighted path graph on `N ≥ 3` vertices.
2. `star4Matrix` (`star4Matrix_def`, `isUndirectedConnectedWeight_star4Matrix`,
   `algebraicConnectivity_star4Matrix`) and `counterexample_theorem_PT_Algorithm`: on `S_4`
   (`\lambda_2 = 1`) with `f_i(z) = ‖z - b_i‖^2 / 2`, `η = 1/100`, `p = 999/2000`, `T_m = 1`,
   `c = 1/4`, there is a global `C^1` solution of Algorithm 1 (`s_i ≡ 0`) with `x_1(t) ≠ x^*`
   on `[0, 101/100]`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_16163

/-! ### 1. Non-Convexity of `u ↦ exp(u^p) u^(1-p)` and Failure of the Jensen Step -/

private lemma jensen_scalar_lt {p c : ℝ} (hp0 : 0 < p) (hc : 1 < c) :
    ∃ s > (0 : ℝ), (1 / c) * (Real.exp (s ^ p) * s ^ (1 - p)) <
      Real.exp ((s / c) ^ p) * (s / c) ^ (1 - p) := by
  have hc0 : 0 < c := zero_lt_one.trans hc; have hlog : 0 < Real.log c := Real.log_pos hc
  let u : ℝ := p * Real.log c / 2; have hu : 0 < u := by positivity
  let s : ℝ := u ^ (1 / p); have hs : 0 < s := Real.rpow_pos_of_pos hu _
  have hexp_lt : Real.exp (s ^ p) < c ^ p := by
    rw [show s ^ p = u by dsimp only [s]; rw [← Real.rpow_mul hu.le, one_div_mul_cancel hp0.ne',
      Real.rpow_one], Real.rpow_def_of_pos hc0]
    exact Real.exp_lt_exp.mpr (by dsimp only [u]; linarith [mul_pos hp0 hlog])
  have hpow : (1 / c) * c ^ p = (1 / c) ^ (1 - p) := by
    rw [one_div, Real.inv_rpow hc0.le, Real.rpow_sub hc0, Real.rpow_one, inv_div, div_eq_inv_mul]
  refine ⟨s, hs, lt_of_lt_of_le ?_ <| le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _)
    (Real.one_le_exp (Real.rpow_nonneg (by positivity) _))⟩
  rw [show s / c = (1 / c) * s by ring, Real.mul_rpow (by positivity) hs.le, ← hpow, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_lt (by positivity))
    (Real.rpow_pos_of_pos hs _)

/-- For every `0 < p < 1/2`, `u ↦ Real.exp (u ^ p) * u ^ (1 - p)` is not convex on `[0, ∞)`,
contradicting the convexity claim in `bare_jrnl_Final_Revised_SGN.tex` (L820). -/
theorem not_convexOn_exp_rpow_mul_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ Real.exp (u ^ p) * u ^ (1 - p)) := by
  intro hconv; obtain ⟨s, hs, hlt⟩ := jensen_scalar_lt hp0 one_lt_two
  have hineq := hconv.2 (le_rfl : (0 : ℝ) ≤ 0) hs.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add,
    Real.zero_rpow (by linarith : (1 - p : ℝ) ≠ 0)] at hineq
  rw [show (1 / 2 : ℝ) * s = s / 2 by ring] at hineq; linarith

private def pathMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
private lemma isUndirectedConnectedWeight_pathMatrix {N : ℕ} (hN : 1 ≤ N) :
    IsUndirectedConnectedWeight (pathMatrix N) := by
  rw [isUndirectedConnectedWeight_iff]
  have hsymm : (pathMatrix N).IsSymm := by ext i j; simp [pathMatrix, or_comm]
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ v : Fin N, (pathMatrix N).supportSimpleGraph.Reachable ⟨0, by omega⟩ v := by
    intro ⟨k, hk⟩; induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      exact (ih (by omega)).trans <| SimpleGraph.Adj.reachable <|
        (hsymm.supportSimpleGraph_adj ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr
          ⟨by intro h; injection h with h; omega, by simp [pathMatrix]⟩
  exact ⟨fun i ↦ by simp [pathMatrix], fun i j ↦ by dsimp [pathMatrix]; split_ifs <;> norm_num,
    hsymm, SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- For every `N ≥ 3` and `0 < p < 1/2`, the Jensen inequality claimed in
`bare_jrnl_Final_Revised_SGN.tex` (eqs. 822–823) fails strictly on the unweighted path graph on
`Fin N` for a single-vertex perturbation of sufficiently small amplitude. -/
theorem counterexample_jensen_step {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) :
    ∃ (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 1)),
      IsUndirectedConnectedWeight A ∧
      (1 / ((N * (N - 1) : ℕ) : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          Real.exp ((A i j * ‖x i - x j‖ ^ 2) ^ p) * (A i j * ‖x i - x j‖ ^ 2) ^ (1 - p) <
        Real.exp (((∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖ ^ 2) /
          ((N * (N - 1) : ℕ) : ℝ)) ^ p) *
          ((∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖ ^ 2) /
            ((N * (N - 1) : ℕ) : ℝ)) ^ (1 - p) := by
  let M : ℝ := ((N * (N - 1) : ℕ) : ℝ)
  have hM6 : (6 : ℝ) ≤ M := by
    have : 2 ≤ N - 1 := by omega
    dsimp only [M]; exact_mod_cast (show 6 ≤ N * (N - 1) by nlinarith)
  obtain ⟨s, hs, hlt⟩ := jensen_scalar_lt hp0 (by linarith : (1 : ℝ) < M / 2)
  let eδ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Real.sqrt s)
  let x : Fin N → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i.val = 0 then eδ else 0
  have heδ_sq : ‖eδ‖ ^ 2 = s := by
    rw [EuclideanSpace.norm_sq_eq]; simp [eδ, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
  let v₀ : Fin N := ⟨0, by omega⟩; let v₁ : Fin N := ⟨1, by omega⟩
  have hv01 : v₀ ≠ v₁ := by intro h; injection h with h; omega
  have hterm (i j : Fin N) : pathMatrix N i j * ‖x i - x j‖ ^ 2 =
      if (i = v₀ ∧ j = v₁) ∨ (i = v₁ ∧ j = v₀) then s else 0 := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathMatrix, x, v₀, v₁, norm_neg, heδ_sq]
    · by_cases hi0 : i.val = 0
      · have hj1 : j.val ≠ 1 := fun hj ↦ h (Or.inl ⟨Fin.ext hi0, Fin.ext hj⟩)
        simp [pathMatrix, hi0, hj1.symm]
      · by_cases hj0 : j.val = 0
        · have hi1 : i.val ≠ 1 := fun hi ↦ h (Or.inr ⟨Fin.ext hi, Fin.ext hj0⟩)
          simp [pathMatrix, hj0, hi1.symm]
        · simp [x, hi0, hj0]
  have hsum (F : ℝ → ℝ) (hF0 : F 0 = 0) :
      (∑ i : Fin N, ∑ j : Fin N, F (pathMatrix N i j * ‖x i - x j‖ ^ 2)) = 2 * F s := by
    have hpair (a b : Fin N) :
        (∑ i : Fin N, ∑ j : Fin N, if i = a ∧ j = b then F s else 0) = F s := by
      rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h]) (by simp)]; simp
    simp_rw [show ∀ i j : Fin N, F (pathMatrix N i j * ‖x i - x j‖ ^ 2) =
      (if i = v₀ ∧ j = v₁ then F s else 0) + (if i = v₁ ∧ j = v₀ then F s else 0) from
      fun i j ↦ by rw [hterm i j]; split_ifs <;> simp_all [hv01.symm],
      Finset.sum_add_distrib, hpair, two_mul]
  refine ⟨pathMatrix N, x, isUndirectedConnectedWeight_pathMatrix (by omega), ?_⟩
  rw [hsum (fun r ↦ r) rfl, hsum (fun r ↦ Real.exp (r ^ p) * r ^ (1 - p))
    (by simp [Real.zero_rpow (by linarith : (1 - p : ℝ) ≠ 0)])]
  change (1 / M) * (2 * (Real.exp (s ^ p) * s ^ (1 - p))) <
    Real.exp ((2 * s / M) ^ p) * (2 * s / M) ^ (1 - p)
  simpa only [show (1 / M) * (2 * (Real.exp (s ^ p) * s ^ (1 - p))) =
      (1 / (M / 2)) * (Real.exp (s ^ p) * s ^ (1 - p)) by ring,
    show 2 * s / M = s / (M / 2) by ring] using hlt

/-! ### 2. Four-Node Star Graph `star4Matrix` and Quadratic Costs -/

/-- Weighted adjacency matrix of the unweighted 4-node star `S_4` centered at vertex `0` with
leaves `1, 2, 3`. -/
def star4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 1 else 0

/-- Defining formula for `star4Matrix`. -/
theorem star4Matrix_def : star4Matrix = Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 1 else 0 := by rfl

/-- `star4Matrix` satisfies Assumption 1 (`IsUndirectedConnectedWeight`). -/
theorem isUndirectedConnectedWeight_star4Matrix : IsUndirectedConnectedWeight star4Matrix := by
  rw [isUndirectedConnectedWeight_iff]
  have hsymm : star4Matrix.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [star4Matrix]
  have h0 (w : Fin 4) : star4Matrix.supportSimpleGraph.Reachable 0 w := by
    fin_cases w; · exact SimpleGraph.Reachable.refl 0
    all_goals exact SimpleGraph.Adj.reachable <|
      (hsymm.supportSimpleGraph_adj _ _).mpr ⟨by decide, by simp [star4Matrix]⟩
  exact ⟨fun i ↦ by fin_cases i <;> simp [star4Matrix],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [star4Matrix],
    hsymm, SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The variational algebraic connectivity `\lambda_2` of `star4Matrix` equals `1`. -/
theorem algebraicConnectivity_star4Matrix : star4Matrix.algebraicConnectivity = 1 := by
  rw [Matrix.algebraicConnectivity_def]
  have hdir (u : Fin 4 → ℝ) :
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, star4Matrix i j * (u i - u j) ^ 2 =
        (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 := by
    simp only [Fin.sum_univ_four, star4Matrix, Matrix.of_apply]; norm_num; ring
  let S : Set ℝ := {r : ℝ | ∃ u : Fin 4 → ℝ, (∑ x : Fin 4, u x ^ 2) = 1 ∧ (∑ x : Fin 4, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : Fin 4, ∑ y : Fin 4, star4Matrix x y * (u x - u y) ^ 2}
  have hmem1 : (1 : ℝ) ∈ S := ⟨![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0],
    by simp [Fin.sum_univ_four, inv_pow]; norm_num, by simp [Fin.sum_univ_four],
    by rw [hdir]; simp [inv_pow]; norm_num⟩
  have hge1 : ∀ r ∈ S, (1 : ℝ) ≤ r := by
    rintro r ⟨u, hu1, hu0, rfl⟩; rw [hdir u]; simp only [Fin.sum_univ_four] at hu1 hu0
    rw [show (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 =
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) + 4 * u 0 ^ 2 -
        2 * u 0 * (u 0 + u 1 + u 2 + u 3) by ring, hu1, hu0, mul_zero, sub_zero]
    linarith [sq_nonneg (u 0)]
  exact le_antisymm (csInf_le ⟨1, hge1⟩ hmem1) (le_csInf ⟨1, hmem1⟩ hge1)

private lemma isStronglyConvexSmoothCost_half_norm_sub_sq (b : EuclideanSpace ℝ (Fin 1)) :
    IsStronglyConvexSmoothCost (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - b‖ ^ 2 / 2)
      (fun z ↦ z - b) 1 1 := by
  rw [isStronglyConvexSmoothCost_iff]; refine ⟨zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - b‖ ^ 2 / 2) = fun z ↦ ⟪z - b, z - b⟫ / 2 by
      ext z; rw [real_inner_self_eq_norm_sq]]
    exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).div_const 2
  · refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩; simp only [smul_eq_mul]
    rw [show a • x + c • y - b = a • (x - b) + c • (y - b) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul],
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      show ‖x - y‖ ^ 2 = ‖x - b‖ ^ 2 - 2 * ⟪x - b, y - b⟫ + ‖y - b‖ ^ 2 by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_sq_real (x - b) (y - b),
      show a ^ 2 = a - a * c by nlinarith, show c ^ 2 = c - a * c by nlinarith]; linarith
  · rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ by simp⟩
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt
        (z - b)).comp z ((hasFDerivAt_id z).sub_const b)

/-! ### 3. Global `C^1` Solution of the Reduced 2D System on `[0, ∞)` -/

private abbrev pStar : ℝ := 999 / 2000
private abbrev qStar : ℝ := 1 / 999
private def c₀ : ℝ := ((3 : ℝ) ^ 999)⁻¹
private def phiD (d : ℝ) : ℝ := Real.exp (d ^ (2 * pStar)) * d ^ (1 - 2 * pStar)
private def phiClamp (d : ℝ) : ℝ := if d ≤ 0 then 0 else phiD (min d 25)
private def dField (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2000 / 999 : ℝ) * (phiClamp p.2 - phiClamp p.1),
    (1000 / 999 : ℝ) * (phiClamp p.1 - 3 * phiClamp p.2))
private def ratioR (u₁ u₂ : ℝ) : ℝ := Real.exp (u₁ - u₂) * (u₁ / u₂) ^ qStar
private lemma c0_pos : 0 < c₀ := by rw [c₀]; positivity
private lemma c0_lt_one : c₀ < 1 := by
  rw [c₀]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by norm_num))
private lemma phiD_zero : phiD 0 = 0 := by
  rw [phiD, Real.zero_rpow (by norm_num : (1 - 2 * pStar : ℝ) ≠ 0), mul_zero]
private lemma continuous_phiD : Continuous phiD :=
  (Real.continuous_exp.comp (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).mul
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
private lemma phiClamp_nonneg (d : ℝ) : 0 ≤ phiClamp d := by
  rw [phiClamp]; split_ifs with h; · exact le_rfl
  · have : 0 < min d 25 := lt_min (not_le.mp h) (by norm_num); rw [phiD]; positivity
private lemma phiClamp_le (d : ℝ) : phiClamp d ≤ phiD 25 := by
  rw [phiClamp]; split_ifs with h; · rw [phiD]; positivity
  · have hpos : 0 < min d 25 := lt_min (not_le.mp h) (by norm_num); rw [phiD, phiD]
    exact mul_le_mul (Real.exp_le_exp.mpr (Real.rpow_le_rpow hpos.le (min_le_right _ _)
      (by norm_num))) (Real.rpow_le_rpow hpos.le (min_le_right _ _) (by norm_num))
      (by positivity) (Real.exp_pos _).le
private lemma phiClamp_eq_phiD {d : ℝ} (h0 : 0 ≤ d) (h25 : d ≤ 25) : phiClamp d = phiD d :=
  (eq_or_lt_of_le h0).elim (fun h ↦ by subst h; simp [phiClamp, phiD_zero])
    fun h ↦ by rw [phiClamp, ite_eq_right (not_le.mpr h), min_eq_left h25]
private lemma continuous_dField : Continuous dField := by
  have hcl : Continuous phiClamp := Continuous.if_le continuous_const
    (continuous_phiD.comp (continuous_id.min continuous_const)) continuous_id continuous_const
    fun d hd ↦ by rw [hd, min_eq_left (by norm_num), phiD_zero]
  exact (continuous_const.mul ((hcl.comp continuous_snd).sub (hcl.comp continuous_fst))).prodMk
    (continuous_const.mul ((hcl.comp continuous_fst).sub
      (continuous_const.mul (hcl.comp continuous_snd))))
private lemma exp_half_bounds :
    (164 / 100 : ℝ) < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 165 / 100 := by
  have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  constructor <;> nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
private lemma pow_lt_exp_nat {n : ℕ} {a : ℝ} (hn : n ≠ 0) (ha : 0 ≤ a) (ha' : a < Real.exp 1) :
    a ^ n < Real.exp n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]; exact pow_lt_pow_left₀ ha' ha hn
private lemma pow51_lt : (51 : ℝ) ^ qStar < 1005 / 1000 := by
  have h51 : (51 : ℝ) < Real.exp (4 : ℕ) := (by norm_num : (51 : ℝ) < (2.71 : ℝ) ^ 4).trans <|
    pow_lt_exp_nat (by norm_num) (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have h1 : (51 : ℝ) ^ qStar < Real.exp (4 / 999) :=
    (Real.rpow_lt_rpow (by norm_num) h51 (by norm_num)).trans_eq (by rw [← Real.exp_mul]; norm_num)
  have hle := Real.add_one_le_exp (-(4 / 999 : ℝ)); rw [Real.exp_neg] at hle
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < -(4 / 999) + 1) hle
  rw [inv_inv] at hinv; linarith
private lemma exp_neg_ten_lt : Real.exp (-10) < 1 / 1000 := by
  rw [Real.exp_neg, one_div]; refine inv_strictAnti₀ (by norm_num) ?_
  simpa using (by norm_num : (1000 : ℝ) < (2 : ℝ) ^ 10).trans <|
    pow_lt_exp_nat (by norm_num) (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
private lemma exp_neg_51_lt : Real.exp (-(51 / 100 : ℝ)) < 601 / 1000 := by
  rw [Real.exp_neg, show (601 / 1000 : ℝ) = (1000 / 601 : ℝ)⁻¹ by norm_num]
  refine inv_strictAnti₀ (by norm_num) (lt_of_lt_of_le ?_
    (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 51 / 100) 5))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
private lemma antitoneOn_of_hasDerivAt_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, ∃ d, HasDerivAt f d t ∧ d ≤ 0) : AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun t ht ↦ ((hd t (by rwa [interior_Icc] at ht)).choose_spec.1.differentiableAt)
      |>.differentiableWithinAt)
    (fun t ht ↦ by obtain ⟨d, hdt, hle⟩ := hd t (by rwa [interior_Icc] at ht); rwa [hdt.deriv])
private lemma nonneg_of_deriv_nonneg_of_neg {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0))
    (h0 : 0 < f 0) (hd : ∀ s > (0 : ℝ), f s < 0 → ∃ d, HasDerivAt f d s ∧ 0 ≤ d) :
    ∀ t ≥ (0 : ℝ), 0 ≤ f t := by
  intro t ht; by_contra hlt; have hneg : f t < 0 := not_le.mp hlt
  let S : Set ℝ := Set.Icc 0 t ∩ f ⁻¹' Set.Ici 0; have hS_bdd : BddAbove S := ⟨t, fun _ h ↦ h.1.2⟩
  have hS_cl : IsClosed S :=
    (hc.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₀ := sSup S; have ht0_mem : t₀ ∈ S := hS_cl.csSup_mem ⟨0, ⟨le_rfl, ht⟩, h0.le⟩ hS_bdd
  have h0t : 0 ≤ f t₀ := ht0_mem.2
  have ht0_lt : t₀ < t := lt_of_le_of_ne ht0_mem.1.2 fun h ↦ not_le_of_gt hneg (h ▸ h0t)
  have hle := (antitoneOn_of_hasDerivAt_nonpos
    (hc.mono fun s (hs : s ∈ Set.Icc t₀ t) ↦ ht0_mem.1.1.trans hs.1).neg fun s hs ↦ by
      have hfn : f s < 0 := not_le.mp fun hnn ↦ not_le_of_gt hs.1
        (le_csSup hS_bdd ⟨⟨ht0_mem.1.1.trans hs.1.le, hs.2.le⟩, hnn⟩)
      obtain ⟨d, hds, hdn⟩ := hd s (ht0_mem.1.1.trans_lt hs.1) hfn
      exact ⟨-d, hds.neg, by linarith⟩) ⟨le_rfl, ht0_lt.le⟩ ⟨ht0_lt.le, le_rfl⟩ ht0_lt.le
  simp only [Pi.neg_apply] at hle; linarith

private lemma exists_global_dSol :
    ∃ d₁ d₂ : ℝ → ℝ,
      d₁ 0 = (53 / 5 : ℝ) ^ (1000 / 999 : ℝ) ∧ d₂ 0 = (10 : ℝ) ^ (1000 / 999 : ℝ) ∧
      ContinuousOn d₁ (Set.Ici 0) ∧ ContinuousOn d₂ (Set.Ici 0) ∧
      (∀ τ ≥ (0 : ℝ), 0 ≤ d₁ τ ∧ 0 ≤ d₂ τ) ∧
      ∀ τ > (0 : ℝ),
        HasDerivAt d₁ ((2000 / 999 : ℝ) * (phiD (d₂ τ) - phiD (d₁ τ))) τ ∧
        HasDerivAt d₂ ((1000 / 999 : ℝ) * (phiD (d₁ τ) - 3 * phiD (d₂ τ))) τ := by
  obtain ⟨γ, hγ0, hγ_cont, hγ_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := fun (_ : ℝ) (p : ℝ × ℝ) ↦ {dField p}) (t₀ := 0)
    (fun _ _ _ ↦ singleton_nonempty _) (fun _ _ _ ↦ convex_singleton _)
    (fun T _ ↦ by
      rw [show {p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) |
          p.1.1 ∈ Set.Icc 0 T ∧ p.2 ∈ ({dField p.1.2} : Set _)} =
        ((fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) ↦ p.1.1) ⁻¹' Set.Icc 0 T) ∩
          {p | p.2 = dField p.1.2} by ext p; simp]
      exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
        (isClosed_eq continuous_snd (continuous_dField.comp (continuous_snd.comp continuous_fst))))
    (fun T _ ↦ ⟨5 * phiD 25, by dsimp [phiD]; positivity, 0, le_rfl, fun _ _ p v hv ↦ by
      rw [mem_singleton_iff] at hv; subst hv
      have := phiClamp_nonneg p.1; have := phiClamp_nonneg p.2
      have := phiClamp_le p.1; have := phiClamp_le p.2; rw [Prod.norm_def, zero_mul, add_zero]
      refine max_le ?_ ?_ <;>
        (rw [Real.norm_eq_abs, abs_le]; dsimp [dField]; constructor <;> linarith)⟩)
    ((53 / 5 : ℝ) ^ (1000 / 999 : ℝ), (10 : ℝ) ^ (1000 / 999 : ℝ))
  have hγ_deriv (τ : ℝ) (hτ : 0 < τ) : HasDerivAt γ (dField (γ τ)) τ := by
    obtain ⟨v, _, hrep, hae⟩ := hγ_sol (τ + 1) (by linarith)
    have hfg : ContinuousOn (fun s ↦ dField (γ s)) (Set.Icc 0 (τ + 1)) :=
      continuous_dField.comp_continuousOn (hγ_cont.mono Set.Icc_subset_Ici_self)
    have hnhds : Set.Icc 0 (τ + 1) ∈ 𝓝 τ := Icc_mem_nhds hτ (by linarith)
    refine (show HasDerivAt (fun t ↦ γ 0 + ∫ s in (0 : ℝ)..t, dField (γ s)) (dField (γ τ)) τ by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        ((hfg.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hτ.le)
        ⟨Set.Icc 0 (τ + 1), hnhds, hfg.aestronglyMeasurable measurableSet_Icc⟩
        (hfg.continuousAt hnhds)).const_add (γ 0)).congr_of_eventuallyEq
      (Filter.mem_of_superset hnhds fun t ht ↦ ?_)
    change γ t = _; rw [hrep t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsm
    rw [uIoc_of_le ht.1] at hsm; exact mem_singleton_iff.mp (hs ⟨hsm.1.le, hsm.2.trans ht.2⟩)
  let d₁ : ℝ → ℝ := fun τ ↦ (γ τ).1; let d₂ : ℝ → ℝ := fun τ ↦ (γ τ).2
  have hc1 : ContinuousOn d₁ (Set.Ici 0) := continuous_fst.comp_continuousOn hγ_cont
  have hc2 : ContinuousOn d₂ (Set.Ici 0) := continuous_snd.comp_continuousOn hγ_cont
  have hd1 (τ : ℝ) (hτ : 0 < τ) :
      HasDerivAt d₁ ((2000 / 999 : ℝ) * (phiClamp (d₂ τ) - phiClamp (d₁ τ))) τ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ hτ)
  have hd2 (τ : ℝ) (hτ : 0 < τ) :
      HasDerivAt d₂ ((1000 / 999 : ℝ) * (phiClamp (d₁ τ) - 3 * phiClamp (d₂ τ))) τ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ hτ)
  have hd1_0 : d₁ 0 = (53 / 5 : ℝ) ^ (1000 / 999 : ℝ) := congrArg Prod.fst hγ0
  have hd2_0 : d₂ 0 = (10 : ℝ) ^ (1000 / 999 : ℝ) := congrArg Prod.snd hγ0
  have hnn1 : ∀ τ ≥ (0 : ℝ), 0 ≤ d₁ τ := nonneg_of_deriv_nonneg_of_neg hc1
    (by rw [hd1_0]; positivity) fun s hs hneg ↦ ⟨_, hd1 s hs, by
      rw [show phiClamp (d₁ s) = 0 by rw [phiClamp, ite_eq_left hneg.le], sub_zero]
      linarith [phiClamp_nonneg (d₂ s)]⟩
  have hnn2 : ∀ τ ≥ (0 : ℝ), 0 ≤ d₂ τ := nonneg_of_deriv_nonneg_of_neg hc2
    (by rw [hd2_0]; positivity) fun s hs hneg ↦ ⟨_, hd2 s hs, by
      rw [show phiClamp (d₂ s) = 0 by rw [phiClamp, ite_eq_left hneg.le], mul_zero, sub_zero]
      linarith [phiClamp_nonneg (d₁ s)]⟩
  have hsum_le (τ : ℝ) (hτ : 0 ≤ τ) : d₁ τ + d₂ τ ≤ 25 := by
    have hle := (antitoneOn_of_hasDerivAt_nonpos ((hc1.add hc2).mono Set.Icc_subset_Ici_self)
      fun s hs ↦ ⟨_, (hd1 s hs.1).add (hd2 s hs.1),
        by linarith [phiClamp_nonneg (d₁ s), phiClamp_nonneg (d₂ s)]⟩) ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
    simp only [Pi.add_apply] at hle
    have h01 : d₁ 0 < 11 := by
      rw [hd1_0, show (1000 / 999 : ℝ) = 1 + qStar by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one]
      have := (Real.rpow_le_rpow (by norm_num) (by norm_num : (53 / 5 : ℝ) ≤ 51)
        (by norm_num)).trans_lt pow51_lt; nlinarith
    have h02 : d₂ 0 ≤ d₁ 0 := by
      rw [hd1_0, hd2_0]; exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    linarith
  refine ⟨d₁, d₂, hd1_0, hd2_0, hc1, hc2, fun τ hτ ↦ ⟨hnn1 τ hτ, hnn2 τ hτ⟩, fun τ hτ ↦ ?_⟩
  have h1d := hd1 τ hτ; have h2d := hd2 τ hτ
  rw [phiClamp_eq_phiD (hnn1 τ hτ.le) (by linarith [hsum_le τ hτ.le, hnn2 τ hτ.le]),
    phiClamp_eq_phiD (hnn2 τ hτ.le) (by linarith [hsum_le τ hτ.le, hnn1 τ hτ.le])] at h1d h2d
  exact ⟨h1d, h2d⟩

/-! ### 4. Lower Bound on the Settling Time (`0 < d₁ τ` on `[0, 101 / 99]`) -/

private lemma forall_of_closed_barrier {P : ℝ → Prop} {T : ℝ}
    (h0 : P 0) (hlim : ∀ t₀ ∈ Set.Ioc 0 T, (∀ τ ∈ Set.Ico 0 t₀, P τ) → P t₀)
    (hext : ∀ t₀ ∈ Set.Icc 0 T, (∀ τ ∈ Set.Icc 0 t₀, P τ) → ∀ᶠ τ in 𝓝[≥] t₀, P τ) :
    ∀ τ ∈ Set.Icc 0 T, P τ := by
  let B : Set ℝ := {τ ∈ Set.Icc 0 T | ¬ P τ}
  by_contra hnot; push Not at hnot; obtain ⟨τ₀, hτ₀, hP₀⟩ := hnot
  have hB_ne : B.Nonempty := ⟨τ₀, hτ₀, hP₀⟩; have hB_bdd : BddBelow B := ⟨0, fun _ h ↦ h.1.1⟩
  let t₀ : ℝ := sInf B; have ht0_ge : 0 ≤ t₀ := le_csInf hB_ne fun _ h ↦ h.1.1
  have ht0_le : t₀ ≤ T := (csInf_le hB_bdd ⟨hτ₀, hP₀⟩).trans hτ₀.2
  have hlt : ∀ τ ∈ Set.Ico 0 t₀, P τ := fun τ hτ ↦ by
    by_contra hn; exact not_le_of_gt hτ.2 (csInf_le hB_bdd ⟨⟨hτ.1, hτ.2.le.trans ht0_le⟩, hn⟩)
  have ht0_P : P t₀ := (eq_or_lt_of_le ht0_ge).elim (fun h ↦ h ▸ h0) fun h ↦ hlim t₀ ⟨h, ht0_le⟩ hlt
  obtain ⟨ε, hε, hIco⟩ := Metric.mem_nhdsWithin_iff.mp <| hext t₀ ⟨ht0_ge, ht0_le⟩ fun τ hτ ↦
    (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ ht0_P) fun h ↦ hlt τ ⟨hτ.1, h⟩
  obtain ⟨τ, hτB, hτlt⟩ := exists_lt_of_csInf_lt hB_ne (lt_add_of_pos_right t₀ hε)
  have hτge : t₀ ≤ τ := csInf_le hB_bdd hτB
  exact hτB.2 (hIco ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτge)]; linarith, hτge⟩)
private lemma eventually_ge_of_hasDerivAt_pos {f : ℝ → ℝ} {t₀ d : ℝ}
    (hf : HasDerivAt f d t₀) (hd : 0 < d) : ∀ᶠ t in 𝓝[≥] t₀, f t₀ ≤ f t := by
  have hpos : ∀ᶠ t in 𝓝[>] t₀, 0 < slope f t₀ t :=
    ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)).eventually (Ioi_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hpos ⊢; filter_upwards [hpos] with t ht hge
  refine (eq_or_lt_of_le hge).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ ?_
  have hsp := ht hlt; rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hsp
  linarith
private lemma exp_neg_sub_linear_bound {u : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn u (Set.Icc a b))
    (hd : ∀ τ ∈ Set.Ioo a b, ∃ u', HasDerivAt u u' τ ∧ -(Real.exp (-u τ) * u') ≤ K) :
    Real.exp (-u b) - Real.exp (-u a) ≤ K * (b - a) := by
  have hanti : AntitoneOn (fun τ ↦ Real.exp (-u τ) - K * τ) (Set.Icc a b) :=
    antitoneOn_of_hasDerivAt_nonpos
      ((Real.continuous_exp.comp_continuousOn hc.neg).sub (continuousOn_const.mul continuousOn_id))
      fun τ hτ ↦ by
        obtain ⟨u', hu', hle⟩ := hd τ hτ
        exact ⟨_, hu'.neg.exp.sub ((hasDerivAt_id τ).const_mul K),
          by rw [mul_neg]; simp only [Pi.neg_apply]; linarith⟩
  linarith [hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]
private lemma ratioR_init_lt_three : ratioR (53 / 5) 10 < 3 := by
  rw [ratioR, show (53 / 5 : ℝ) - 10 = 3 / 5 by norm_num,
    show (53 / 5 : ℝ) / 10 = 53 / 50 by norm_num]
  have hpow : (53 / 50 : ℝ) ^ qStar ≤ 53 / 50 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 53 / 50) (by norm_num : qStar ≤ 1)
  nlinarith [Real.exp_pos (3 / 5),
    (Real.exp_lt_exp.mpr (by norm_num : (3 / 5 : ℝ) < 1)).trans Real.exp_one_lt_d9]
private lemma ratioR_ge_one {u₁ u₂ : ℝ} (h2 : 0 < u₂) (hle : u₂ ≤ u₁) : 1 ≤ ratioR u₁ u₂ := by
  rw [ratioR]; nlinarith [Real.one_le_exp (sub_nonneg.mpr hle),
    Real.one_le_rpow ((one_le_div h2).mpr hle) (by norm_num : (0 : ℝ) ≤ qStar)]
private lemma c0_mul_le_of_ratioR_le_three {u₁ u₂ : ℝ} (h2 : 0 < u₂) (hle : u₂ ≤ u₁)
    (hR : ratioR u₁ u₂ ≤ 3) : c₀ * u₁ ≤ u₂ := by
  have hq : (u₁ / u₂) ^ qStar ≤ 3 := by
    rw [ratioR] at hR; nlinarith [Real.one_le_exp (sub_nonneg.mpr hle)]
  have hdiv : u₁ / u₂ ≤ (3 : ℝ) ^ 999 := by
    have h999 := pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg (h2.le.trans hle) h2.le) _) hq 999
    rwa [← Real.rpow_natCast ((u₁ / u₂) ^ qStar) 999, ← Real.rpow_mul
      (div_nonneg (h2.le.trans hle) h2.le), show qStar * (999 : ℕ) = 1 by norm_num,
      Real.rpow_one] at h999
  rw [div_le_iff₀ h2] at hdiv; have h3pos : (0 : ℝ) < (3 : ℝ) ^ 999 := by positivity
  calc c₀ * u₁ ≤ c₀ * ((3 : ℝ) ^ 999 * u₂) := mul_le_mul_of_nonneg_left hdiv c0_pos.le
    _ = u₂ := by rw [c₀]; field_simp [h3pos.ne']

private lemma hasDerivAt_u_of_d {d₁ d₂ : ℝ → ℝ} {τ : ℝ}
    (hd1 : HasDerivAt d₁ ((2000 / 999 : ℝ) * (phiD (d₂ τ) - phiD (d₁ τ))) τ)
    (hd2 : HasDerivAt d₂ ((1000 / 999 : ℝ) * (phiD (d₁ τ) - 3 * phiD (d₂ τ))) τ)
    (h1 : 0 < d₁ τ) (h2 : 0 < d₂ τ) :
    let u₁ : ℝ → ℝ := fun s ↦ (d₁ s) ^ (2 * pStar)
    let u₂ : ℝ → ℝ := fun s ↦ (d₂ s) ^ (2 * pStar)
    HasDerivAt u₁ (2 * Real.exp (u₁ τ) * ((ratioR (u₁ τ) (u₂ τ))⁻¹ - 1)) τ ∧
    HasDerivAt u₂ (Real.exp (u₂ τ) * (ratioR (u₁ τ) (u₂ τ) - 3)) τ := by
  intro u₁ u₂
  have hq : (u₁ τ / u₂ τ) ^ qStar = (d₁ τ) ^ (1 - 2 * pStar) * (d₂ τ) ^ (2 * pStar - 1) := by
    dsimp [u₁, u₂]; rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg h1.le _)
      (inv_nonneg.mpr (Real.rpow_nonneg h2.le _)), Real.inv_rpow (Real.rpow_nonneg h2.le _),
      ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le, ← Real.rpow_neg h2.le]
    congr 1 <;> congr 1 <;> norm_num
  have hq_inv : ((u₁ τ / u₂ τ) ^ qStar)⁻¹ =
      (d₂ τ) ^ (1 - 2 * pStar) * (d₁ τ) ^ (2 * pStar - 1) := by
    rw [hq, mul_inv, ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le, mul_comm]
    congr 1 <;> congr 1 <;> norm_num
  have hcan {x : ℝ} (hx : 0 < x) : x ^ (2 * pStar - 1) * x ^ (1 - 2 * pStar) = 1 := by
    rw [← Real.rpow_add hx, show (2 * pStar - 1) + (1 - 2 * pStar) = 0 by norm_num, Real.rpow_zero]
  refine ⟨(hd1.rpow_const (p := 2 * pStar) (Or.inl h1.ne')).congr_deriv ?_,
    (hd2.rpow_const (p := 2 * pStar) (Or.inl h2.ne')).congr_deriv ?_⟩
  · simp only [phiD, ratioR, u₁, u₂, mul_inv, ← Real.exp_neg, hq_inv]
    rw [← show Real.exp (d₁ τ ^ (2 * pStar)) * Real.exp (-(d₁ τ ^ (2 * pStar) - d₂ τ ^ (2 * pStar)))
        = Real.exp (d₂ τ ^ (2 * pStar)) by rw [← Real.exp_add]; congr 1; ring]
    linear_combination -2 * Real.exp (d₁ τ ^ (2 * pStar)) * hcan h1
  · simp only [phiD, ratioR, u₁, u₂, hq]
    rw [← show Real.exp (d₂ τ ^ (2 * pStar)) * Real.exp (d₁ τ ^ (2 * pStar) - d₂ τ ^ (2 * pStar))
        = Real.exp (d₁ τ ^ (2 * pStar)) by rw [← Real.exp_add]; congr 1; ring]
    linear_combination -3 * Real.exp (d₂ τ ^ (2 * pStar)) * hcan h2

private lemma d1_pos_on_Icc {d₁ d₂ : ℝ → ℝ}
    (hd1_0 : d₁ 0 = (53 / 5 : ℝ) ^ (1000 / 999 : ℝ)) (hd2_0 : d₂ 0 = (10 : ℝ) ^ (1000 / 999 : ℝ))
    (hc1 : ContinuousOn d₁ (Set.Ici 0)) (hc2 : ContinuousOn d₂ (Set.Ici 0))
    (hnn : ∀ τ ≥ (0 : ℝ), 0 ≤ d₁ τ ∧ 0 ≤ d₂ τ)
    (hder : ∀ τ > (0 : ℝ),
      HasDerivAt d₁ ((2000 / 999 : ℝ) * (phiD (d₂ τ) - phiD (d₁ τ))) τ ∧
      HasDerivAt d₂ ((1000 / 999 : ℝ) * (phiD (d₁ τ) - 3 * phiD (d₂ τ))) τ) :
    ∀ τ ∈ Set.Icc (0 : ℝ) (101 / 99 : ℝ), 0 < d₁ τ := by
  let u₁ : ℝ → ℝ := fun τ ↦ (d₁ τ) ^ (2 * pStar); let u₂ : ℝ → ℝ := fun τ ↦ (d₂ τ) ^ (2 * pStar)
  have hu1_c : ContinuousOn u₁ (Set.Ici 0) := hc1.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hu2_c : ContinuousOn u₂ (Set.Ici 0) := hc2.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hu1_0 : u₁ 0 = 53 / 5 := by dsimp [u₁]; rw [hd1_0, ← Real.rpow_mul (by norm_num)]; norm_num
  have hu2_0 : u₂ 0 = 10 := by dsimp [u₂]; rw [hd2_0, ← Real.rpow_mul (by norm_num)]; norm_num
  have hd2_pos {t : ℝ} (ht : 0 ≤ t) (hu : 0 < u₂ t) : 0 < d₂ t :=
    lt_of_le_of_ne (hnn t ht).2 fun h0 ↦ by
      dsimp only [u₂] at hu
      rw [← h0, Real.zero_rpow (by norm_num : (2 * pStar : ℝ) ≠ 0)] at hu; exact lt_irrefl 0 hu
  have hR_cwa {s : Set ℝ} {t₀ : ℝ} (h1 : ContinuousWithinAt u₁ s t₀)
      (h2 : ContinuousWithinAt u₂ s t₀) (h2p : u₂ t₀ ≠ 0) :
      ContinuousWithinAt (fun τ ↦ ratioR (u₁ τ) (u₂ τ)) s t₀ :=
    (Real.continuous_exp.continuousAt.comp_continuousWithinAt (h1.sub h2)).mul
      ((h1.div h2 h2p).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ qStar)))
  have hleft {f : ℝ → ℝ} {t₀ : ℝ} (hf : ContinuousOn f (Set.Ici 0)) (ht : 0 < t₀) :
      ContinuousWithinAt f (Set.Iio t₀) t₀ := (hf.continuousAt (Ici_mem_nhds ht)).continuousWithinAt
  have hlim_le {f g : ℝ → ℝ} {t₀ : ℝ} (hf : ContinuousOn f (Set.Ici 0))
      (hg : ContinuousOn g (Set.Ici 0)) (ht : 0 < t₀)
      (hfg : ∀ τ ∈ Set.Ico 0 t₀, f τ ≤ g τ) : f t₀ ≤ g t₀ := by
    have : (𝓝[<] t₀).NeBot := nhdsWithin_Iio_neBot (by simp)
    exact le_of_tendsto_of_tendsto (hleft hf ht) (hleft hg ht)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ht) fun τ hτ ↦ hfg τ ⟨hτ.1.le, hτ.2⟩)
  by_contra hnot; push Not at hnot; obtain ⟨τ₀, hτ0_mem, hτ0_le⟩ := hnot
  let Z : Set ℝ := Set.Icc 0 (101 / 99 : ℝ) ∩ d₁ ⁻¹' {0}; let T₀ : ℝ := sInf Z
  have hZ_cl : IsClosed Z :=
    (hc1.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hT0_mem : T₀ ∈ Z := hZ_cl.csInf_mem
    ⟨τ₀, hτ0_mem, le_antisymm hτ0_le (hnn τ₀ hτ0_mem.1).1⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have hT0_pos : 0 < T₀ := (eq_or_lt_of_le hT0_mem.1.1).elim (fun h0 ↦ by
    have : 0 < d₁ 0 := by rw [hd1_0]; positivity
    linarith [show d₁ 0 = 0 from h0 ▸ hT0_mem.2]) id
  have hd1_pos_lt : ∀ τ ∈ Set.Ico 0 T₀, 0 < d₁ τ := fun τ hτ ↦
    lt_of_le_of_ne (hnn τ hτ.1).1 fun h0 ↦ not_le_of_gt hτ.2
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hτ.1, hτ.2.le.trans hT0_mem.1.2⟩, h0.symm⟩)
  have hdu_at {t : ℝ} (ht : 0 < t) (ht' : t < T₀) (hd2p : 0 < d₂ t) :
      HasDerivAt u₁ (2 * Real.exp (u₁ t) * ((ratioR (u₁ t) (u₂ t))⁻¹ - 1)) t ∧
      HasDerivAt u₂ (Real.exp (u₂ t) * (ratioR (u₁ t) (u₂ t) - 3)) t :=
    hasDerivAt_u_of_d (hder t ht).1 (hder t ht).2 (hd1_pos_lt t ⟨ht.le, ht'⟩) hd2p
  have hinv_lt : ∀ τ ∈ Set.Ico 0 T₀, 0 < d₂ τ ∧ u₂ τ ≤ u₁ τ ∧ ratioR (u₁ τ) (u₂ τ) ≤ 3 := by
    intro τ₀ hτ₀
    obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hτ₀.1⟩
      (hu1_c.mono Set.Icc_subset_Ici_self)
    let a : ℝ := u₁ tm
    have ha : 0 < a := Real.rpow_pos_of_pos (hd1_pos_lt tm ⟨htm.1, htm.2.trans_lt hτ₀.2⟩) _
    have ha10 : c₀ / 2 * a < 10 := by
      have : a ≤ 53 / 5 := hu1_0 ▸ hmin ⟨le_rfl, hτ₀.1⟩
      nlinarith [c0_lt_one, c0_pos]
    let P : ℝ → Prop := fun τ ↦ c₀ / 2 * a ≤ u₂ τ ∧ u₂ τ ≤ u₁ τ ∧ ratioR (u₁ τ) (u₂ τ) ≤ 3
    have hP_all : ∀ τ ∈ Set.Icc 0 τ₀, P τ := forall_of_closed_barrier
      (by simp only [P, hu1_0, hu2_0]; exact ⟨ha10.le, by norm_num, ratioR_init_lt_three.le⟩)
      (fun t₀ ht₀ hlt ↦ by
        have : (𝓝[<] t₀).NeBot := nhdsWithin_Iio_neBot (by simp)
        have hu2_ge := hlim_le continuousOn_const hu2_c ht₀.1 fun τ hτ ↦ (hlt τ hτ).1
        have hu2_pos : 0 < u₂ t₀ := lt_of_lt_of_le (by have := c0_pos; positivity) hu2_ge
        exact ⟨hu2_ge, hlim_le hu2_c hu1_c ht₀.1 fun τ hτ ↦ (hlt τ hτ).2.1,
          le_of_tendsto (hR_cwa (hleft hu1_c ht₀.1) (hleft hu2_c ht₀.1) hu2_pos.ne')
            (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀.1) fun τ hτ ↦ (hlt τ ⟨hτ.1.le, hτ.2⟩).2.2)⟩)
      (fun t₀ ht₀ hle ↦ by
        have hp := hle t₀ ⟨ht₀.1, le_rfl⟩
        have hc1_r := (hu1_c t₀ ht₀.1).mono (Set.Ici_subset_Ici.mpr ht₀.1)
        have hc2_r := (hu2_c t₀ ht₀.1).mono (Set.Ici_subset_Ici.mpr ht₀.1)
        have hu2_pos : 0 < u₂ t₀ := lt_of_lt_of_le (by have := c0_pos; positivity) hp.1
        have hu2_gt : c₀ / 2 * a < u₂ t₀ := by
          have := c0_mul_le_of_ratioR_le_three hu2_pos hp.2.1 hp.2.2
          have := mul_le_mul_of_nonneg_left (hmin ht₀) c0_pos.le; linarith [mul_pos c0_pos ha]
        have hev2 : ∀ᶠ τ in 𝓝[≥] t₀, u₂ τ ≤ u₁ τ := by
          rcases eq_or_lt_of_le hp.2.1 with heq | hlt
          · have ht0_pos : 0 < t₀ := (eq_or_lt_of_le ht₀.1).elim
              (fun h0 ↦ by rw [← h0, hu1_0, hu2_0] at heq; norm_num at heq) id
            obtain ⟨hdu1, hdu2⟩ := hdu_at ht0_pos (ht₀.2.trans_lt hτ₀.2) (hd2_pos ht₀.1 hu2_pos)
            have hR1 : ratioR (u₁ t₀) (u₂ t₀) = 1 := by
              rw [ratioR, heq, sub_self, Real.exp_zero, div_self (heq ▸ hu2_pos).ne',
                Real.one_rpow, mul_one]
            exact (eventually_ge_of_hasDerivAt_pos (hdu1.sub hdu2)
              (by rw [hR1, inv_one]; linarith [Real.exp_pos (u₂ t₀)])).mono fun _ h ↦ by
                simp only [Pi.sub_apply] at h; linarith
          · exact ((hc1_r.sub hc2_r).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono
              fun _ h ↦ by simp only [Pi.sub_apply] at h; linarith
        have hev3 : ∀ᶠ τ in 𝓝[≥] t₀, ratioR (u₁ τ) (u₂ τ) ≤ 3 := by
          rcases eq_or_lt_of_le hp.2.2 with heq | hlt
          · have ht0_pos : 0 < t₀ := (eq_or_lt_of_le ht₀.1).elim (fun h0 ↦ by
              rw [← h0, hu1_0, hu2_0] at heq; linarith [ratioR_init_lt_three]) id
            have hd1p := hd1_pos_lt t₀ ⟨ht₀.1, ht₀.2.trans_lt hτ₀.2⟩
            obtain ⟨hdu1, hdu2⟩ := hdu_at ht0_pos (ht₀.2.trans_lt hτ₀.2) (hd2_pos ht₀.1 hu2_pos)
            have hu1p : 0 < u₁ t₀ := Real.rpow_pos_of_pos hd1p _
            have hdu1' := hdu1.congr_deriv (by rw [heq]; ring : _ = -(4 / 3 : ℝ) * Real.exp (u₁ t₀))
            have hdu2' := hdu2.congr_deriv (by rw [heq]; ring : _ = (0 : ℝ))
            have hdE : Real.exp (u₁ t₀ - u₂ t₀) * (-(4 / 3) * Real.exp (u₁ t₀) - 0) < 0 :=
              mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [Real.exp_pos (u₁ t₀)])
            have hdQ : (-(4 / 3) * Real.exp (u₁ t₀) * u₂ t₀ - u₁ t₀ * 0) / u₂ t₀ ^ 2 * qStar *
                (u₁ t₀ / u₂ t₀) ^ (qStar - 1) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
                (by nlinarith [Real.exp_pos (u₁ t₀)]) (sq_pos_of_pos hu2_pos)) (by norm_num))
                (Real.rpow_pos_of_pos (div_pos hu1p hu2_pos) _)
            exact (eventually_ge_of_hasDerivAt_pos (((hdu1'.sub hdu2').exp).mul
              ((hdu1'.div hdu2' hu2_pos.ne').rpow_const (p := qStar)
                (Or.inl (div_pos hu1p hu2_pos).ne'))).neg (by
              simp only [Pi.sub_apply, Pi.div_apply]; nlinarith [Real.exp_pos (u₁ t₀ - u₂ t₀),
                Real.rpow_pos_of_pos (div_pos hu1p hu2_pos) qStar])).mono fun _ h ↦ by
              simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply] at h
              rw [ratioR] at heq ⊢; linarith
          · exact ((hR_cwa hc1_r hc2_r hu2_pos.ne').eventually (Iio_mem_nhds hlt)).mono
              fun _ h ↦ h.le
        filter_upwards [(hc2_r.eventually (Ioi_mem_nhds hu2_gt)).mono fun _ h ↦ h.le, hev2, hev3]
          with τ h1 h2 h3; exact ⟨h1, h2, h3⟩)
    have hP := hP_all τ₀ ⟨hτ₀.1, le_rfl⟩
    exact ⟨hd2_pos hτ₀.1 (lt_of_lt_of_le (by have := c0_pos; positivity) hP.1), hP.2.1, hP.2.2⟩
  have hu1_T0 : u₁ T₀ = 0 := by
    dsimp [u₁]; rw [hT0_mem.2, Real.zero_rpow (by norm_num : (2 * pStar : ℝ) ≠ 0)]
  have hu2_T0 : u₂ T₀ = 0 := le_antisymm
    ((hlim_le hu2_c hu1_c hT0_pos fun τ hτ ↦ (hinv_lt τ hτ).2.1).trans_eq hu1_T0)
    (Real.rpow_nonneg (hnn T₀ hT0_pos.le).2 _)
  let S₁ : Set ℝ := Set.Icc 0 T₀ ∩ u₂ ⁻¹' Set.Iic (1 / 100 : ℝ); let τ₁ : ℝ := sInf S₁
  have hS1_cl : IsClosed S₁ :=
    (hu2_c.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hτ1_mem : τ₁ ∈ S₁ := hS1_cl.csInf_mem
    ⟨T₀, ⟨hT0_pos.le, le_rfl⟩, by simp only [mem_preimage, mem_Iic, hu2_T0]; norm_num⟩
    ⟨0, fun _ h ↦ h.1.1⟩
  have hτ1_pos : 0 < τ₁ := (eq_or_lt_of_le hτ1_mem.1.1).elim
    (fun h0 ↦ by have : u₂ 0 ≤ 1 / 100 := h0 ▸ hτ1_mem.2; linarith [hu2_0]) id
  have hu2_gt : ∀ τ ∈ Set.Ico 0 τ₁, (1 / 100 : ℝ) < u₂ τ := fun τ hτ ↦ not_le.mp fun hle ↦
    not_le_of_gt hτ.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hτ.1, hτ.2.le.trans hτ1_mem.1.2⟩, hle⟩)
  have hu2_ge : ∀ τ ∈ Set.Icc 0 τ₁, (1 / 100 : ℝ) ≤ u₂ τ := fun τ hτ ↦
    (eq_or_lt_of_le hτ.2).elim (fun heq ↦ heq ▸ hlim_le continuousOn_const hu2_c hτ1_pos
      fun s hs ↦ (hu2_gt s hs).le) fun hlt ↦ (hu2_gt τ ⟨hτ.1, hlt⟩).le
  have hu2_eq : u₂ τ₁ = 1 / 100 := le_antisymm hτ1_mem.2 (hu2_ge τ₁ ⟨hτ1_pos.le, le_rfl⟩)
  have hτ1_lt : τ₁ < T₀ := lt_of_le_of_ne hτ1_mem.1.2 fun h ↦ by
    rw [h, hu2_T0] at hu2_eq; norm_num at hu2_eq
  have hshift : ∀ τ ∈ Set.Icc 0 τ₁, (1 / 2 : ℝ) ≤ u₁ τ - u₂ τ := forall_of_closed_barrier
    (by rw [hu1_0, hu2_0]; norm_num)
    (fun s₀ hs₀ hlt ↦ hlim_le (g := fun τ ↦ u₁ τ - u₂ τ) continuousOn_const (hu1_c.sub hu2_c)
      hs₀.1 hlt)
    (fun s₀ hs₀ hle ↦ by
      have hc_r := ((hu1_c.sub hu2_c) s₀ hs₀.1).mono (Set.Ici_subset_Ici.mpr hs₀.1)
      rcases eq_or_lt_of_le (hle s₀ ⟨hs₀.1, le_rfl⟩) with heq | hlt
      · have hs0_pos : 0 < s₀ := (eq_or_lt_of_le hs₀.1).elim
          (fun h0 ↦ by rw [← h0, hu1_0, hu2_0] at heq; norm_num at heq) id
        obtain ⟨hdu1, hdu2⟩ := hdu_at hs0_pos (hs₀.2.trans_lt hτ1_lt)
          (hinv_lt s₀ ⟨hs₀.1, hs₀.2.trans_lt hτ1_lt⟩).1
        have hu2_pos : 0 < u₂ s₀ := by linarith [hu2_ge s₀ hs₀]
        let α : ℝ := (u₁ s₀ / u₂ s₀) ^ qStar
        have hα1 : 1 ≤ α := Real.one_le_rpow ((one_le_div hu2_pos).mpr (by linarith)) (by norm_num)
        have hαu : α < 1005 / 1000 := (Real.rpow_le_rpow (div_nonneg (by linarith) hu2_pos.le)
          ((div_le_iff₀ hu2_pos).mpr (by linarith [hu2_ge s₀ hs₀])) (by norm_num)).trans_lt pow51_lt
        have hd_pos : 0 < 2 * Real.exp (u₁ s₀) * ((ratioR (u₁ s₀) (u₂ s₀))⁻¹ - 1) -
            Real.exp (u₂ s₀) * (ratioR (u₁ s₀) (u₂ s₀) - 3) := by
          rw [show ratioR (u₁ s₀) (u₂ s₀) = Real.exp (1 / 2) * α by rw [ratioR, ← heq],
            show Real.exp (u₁ s₀) = Real.exp (u₂ s₀) * Real.exp (1 / 2) by
              rw [← Real.exp_add]; congr 1; linarith,
            show 2 * (Real.exp (u₂ s₀) * Real.exp (1 / 2)) * ((Real.exp (1 / 2) * α)⁻¹ - 1) -
              Real.exp (u₂ s₀) * (Real.exp (1 / 2) * α - 3) =
              Real.exp (u₂ s₀) * (3 + 2 / α - Real.exp (1 / 2) * (2 + α)) by
                field_simp [(Real.exp_pos (1 / 2)).ne', (show α ≠ 0 by linarith)]; ring]
          have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by linarith) hαu
          exact mul_pos (Real.exp_pos _) (by nlinarith [exp_half_bounds.2, Real.exp_pos (1 / 2)])
        exact (eventually_ge_of_hasDerivAt_pos (hdu1.sub hdu2) hd_pos).mono fun _ h ↦ by
          simp only [Pi.sub_apply] at h; linarith
      · exact (hc_r.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le)
  have hexp_inv (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hτ1_lb : (989 / 1360 : ℝ) < τ₁ := by
    have hbd := exp_neg_sub_linear_bound (K := 136 / 100) hτ1_pos.le
      (hu2_c.mono Set.Icc_subset_Ici_self) fun τ hτ ↦ by
        have hτT : τ < T₀ := hτ.2.trans hτ1_lt
        refine ⟨_, (hdu_at hτ.1 hτT (hinv_lt τ ⟨hτ.1.le, hτT⟩).1).2, ?_⟩
        have hsh := hshift τ ⟨hτ.1.le, hτ.2.le⟩
        have hu2p : 0 < u₂ τ := by linarith [hu2_ge τ ⟨hτ.1.le, hτ.2.le⟩]
        have hR_ge : (164 / 100 : ℝ) < ratioR (u₁ τ) (u₂ τ) :=
          (exp_half_bounds.1.trans_le (Real.exp_le_exp.mpr hsh)).trans_le <|
            le_mul_of_one_le_right (Real.exp_pos _).le <|
              Real.one_le_rpow ((one_le_div hu2p).mpr (by linarith)) (by norm_num)
        rw [← mul_assoc, hexp_inv, one_mul]; linarith
    rw [hu2_0, hu2_eq] at hbd; linarith [Real.add_one_le_exp (-(1 / 100 : ℝ)), exp_neg_ten_lt]
  have hT0_lb : (1197 / 4000 : ℝ) < T₀ - τ₁ := by
    have hbd := exp_neg_sub_linear_bound (K := 4 / 3) hτ1_lt.le
      (hu1_c.mono fun s (hs : s ∈ Set.Icc τ₁ T₀) ↦ hτ1_pos.le.trans hs.1) fun τ hτ ↦ by
        have hτ0 : 0 < τ := hτ1_pos.trans hτ.1; have hi := hinv_lt τ ⟨hτ0.le, hτ.2⟩
        refine ⟨_, (hdu_at hτ0 hτ.2 hi.1).1, ?_⟩
        have hinv3 : (1 / 3 : ℝ) ≤ (ratioR (u₁ τ) (u₂ τ))⁻¹ := by
          rw [one_div]; exact inv_anti₀
            (lt_of_lt_of_le zero_lt_one (ratioR_ge_one (Real.rpow_pos_of_pos hi.1 _) hi.2.1)) hi.2.2
        rw [show Real.exp (-u₁ τ) * (2 * Real.exp (u₁ τ) * ((ratioR (u₁ τ) (u₂ τ))⁻¹ - 1)) =
            2 * (Real.exp (-u₁ τ) * Real.exp (u₁ τ)) * ((ratioR (u₁ τ) (u₂ τ))⁻¹ - 1) by ring,
          hexp_inv, mul_one]; linarith
    have hexp2 : Real.exp (-u₁ τ₁) < 601 / 1000 := (Real.exp_le_exp.mpr (neg_le_neg
      (by linarith [hshift τ₁ ⟨hτ1_pos.le, le_rfl⟩, hu2_eq]))).trans_lt exp_neg_51_lt
    rw [hu1_T0, neg_zero, Real.exp_zero] at hbd; linarith
  linarith [hT0_mem.1.2]

/-! ### 5. Assembly of Global Algorithm 1 Solution and Full Counterexample to Theorem 1 -/

private def e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private lemma norm_e1 : ‖e1‖ = 1 := by
  have : ‖e1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1]
  nlinarith [norm_nonneg e1]
private lemma e1_ne_zero : e1 ≠ 0 := by intro h; have := norm_e1; simp [h] at this
private lemma sigVec_smul_e1 (α r : ℝ) : sigVec α (r • e1) = ODE.signedRpow α r • e1 := by
  ext k; fin_cases k; simp [sigVec_apply, e1]
private def starScalar (d₁ d₂ : ℝ → ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => (-d₁ ((100 / 99 : ℝ) * t) + 2 * d₂ ((100 / 99 : ℝ) * t)) / 4
  | ⟨1, _⟩ => (3 * d₁ ((100 / 99 : ℝ) * t) + 2 * d₂ ((100 / 99 : ℝ) * t)) / 4
  | ⟨2, _⟩ => (-d₁ ((100 / 99 : ℝ) * t) - 2 * d₂ ((100 / 99 : ℝ) * t)) / 4
  | ⟨3, _⟩ => (-d₁ ((100 / 99 : ℝ) * t) - 2 * d₂ ((100 / 99 : ℝ) * t)) / 4

private lemma alg1Coupling_starScalar {d₁ d₂ : ℝ → ℝ} {t : ℝ}
    (h1 : 0 ≤ d₁ ((100 / 99 : ℝ) * t)) (h2 : 0 ≤ d₂ ((100 / 99 : ℝ) * t)) (i : Fin 4) :
    alg1Coupling star4Matrix pStar (fun j ↦ starScalar d₁ d₂ j t • e1) i =
      (match i with
      | ⟨0, _⟩ => -phiD (d₁ ((100 / 99 : ℝ) * t)) + 2 * phiD (d₂ ((100 / 99 : ℝ) * t))
      | ⟨1, _⟩ => phiD (d₁ ((100 / 99 : ℝ) * t))
      | ⟨2, _⟩ => -phiD (d₂ ((100 / 99 : ℝ) * t))
      | ⟨3, _⟩ => -phiD (d₂ ((100 / 99 : ℝ) * t))) • e1 := by
  set τ : ℝ := (100 / 99 : ℝ) * t
  have hterm0 (v : EuclideanSpace ℝ (Fin 1)) : (Real.exp ((0 * ‖v‖ ^ 2) ^ pStar) *
      (0 : ℝ) ^ (1 - pStar)) • sigVec (1 - 2 * pStar) v = 0 := by
    rw [Real.zero_rpow (by norm_num : (1 - pStar : ℝ) ≠ 0), mul_zero, zero_smul]
  have hterm1 (r : ℝ) (hr : 0 ≤ r) : (Real.exp ((1 * ‖r • e1‖ ^ 2) ^ pStar) *
      (1 : ℝ) ^ (1 - pStar)) • sigVec (1 - 2 * pStar) (r • e1) = phiD r • e1 := by
    rw [one_mul, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs, Real.one_rpow, mul_one,
      sigVec_smul_e1, smul_smul, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr,
      show ((2 : ℕ) : ℝ) * pStar = 2 * pStar by norm_num, phiD]
    rcases eq_or_lt_of_le hr with rfl | hpos
    · simp [ODE.signedRpow_zero_right, Real.zero_rpow (by norm_num : (1 - 2 * pStar : ℝ) ≠ 0)]
    · rw [ODE.signedRpow_of_pos hpos]
  have hterm1_neg (r : ℝ) (hr : 0 ≤ r) : (Real.exp ((1 * ‖(-r) • e1‖ ^ 2) ^ pStar) *
      (1 : ℝ) ^ (1 - pStar)) • sigVec (1 - 2 * pStar) ((-r) • e1) = (-phiD r) • e1 := by
    rw [neg_smul, norm_neg, sigVec_neg, smul_neg, hterm1 r hr, neg_smul]
  have hsub (a b : Fin 4) : starScalar d₁ d₂ a t • e1 - starScalar d₁ d₂ b t • e1 =
      (starScalar d₁ d₂ a t - starScalar d₁ d₂ b t) • e1 := (sub_smul _ _ _).symm
  rw [alg1Coupling_def, Fin.sum_univ_four]
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, star4Matrix, Matrix.of_apply,
    Fin.isValue, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false,
    false_and, or_self, or_false, false_or, ite_true, ite_false, hterm0, zero_add, add_zero, hsub]
  · rw [show starScalar d₁ d₂ 0 t - starScalar d₁ d₂ 1 t = -d₁ τ by simp [starScalar, τ]; ring,
      show starScalar d₁ d₂ 0 t - starScalar d₁ d₂ 2 t = d₂ τ by simp [starScalar, τ]; ring,
      show starScalar d₁ d₂ 0 t - starScalar d₁ d₂ 3 t = d₂ τ by simp [starScalar, τ]; ring,
      hterm1_neg _ h1, hterm1 _ h2, ← add_smul, ← add_smul]; congr 1; ring
  · rw [show starScalar d₁ d₂ 1 t - starScalar d₁ d₂ 0 t = d₁ τ by simp [starScalar, τ]; ring,
      hterm1 _ h1]
  all_goals rw [show starScalar d₁ d₂ _ t - starScalar d₁ d₂ 0 t = -d₂ τ by
    simp [starScalar, τ]; ring, hterm1_neg _ h2]

/-- Full counterexample to Theorem 1 (`\label{theorom_PT_Algorithm}`,
`bare_jrnl_Final_Revised_SGN.tex`, L728–731): on `star4Matrix` (`\lambda_2 = 1`) with quadratic
costs `f_i(z) = ‖z - b_i‖^2 / 2` (`\psi_i = \Psi_i = 1`), `η = 1/100`, `p = 999/2000`, `T_m = 1`,
`c = 1/4`, there is a global `C^1` solution of Algorithm 1 (`s_i ≡ 0`) with `x_1(t) ≠ x^*` on
`[0, 101/100]`. -/
theorem counterexample_theorem_PT_Algorithm :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ)
      (f : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ψ Ψ : Fin 4 → ℝ) (η p Tm c : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (x s : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 1)),
      IsUndirectedConnectedWeight A ∧ A.algebraicConnectivity = 1 ∧
      (∀ i : Fin 4, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i)) ∧
      IsGlobalOptTimeInvariant f xStar ∧
      0 < η ∧ η < 1 ∧ 0 < p ∧ p < 1 / 2 ∧ 0 < Tm ∧
      maxParam Ψ / (4 * A.algebraicConnectivity) ≤ c ∧ IsAlg1Sol A g η p Tm c x s ∧
      x 1 Tm ≠ xStar ∧ (∀ t ∈ Set.Icc (0 : ℝ) (101 / 100 : ℝ), x 1 t ≠ xStar) ∧
      ¬ AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm := by
  obtain ⟨d₁, d₂, hd1_0, hd2_0, hc1, hc2, hnn, hder⟩ := exists_global_dSol
  have hd1_pos := d1_pos_on_Icc hd1_0 hd2_0 hc1 hc2 hnn hder
  let x : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i t ↦ starScalar d₁ d₂ i t • e1
  let b : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦ x i 0
  let f : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i z ↦ ‖z - b i‖ ^ 2 / 2
  let g : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i z ↦ z - b i
  let s : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hsum_b : ∑ i : Fin 4, b i = 0 := by
    simp only [Fin.sum_univ_four, b, x, ← add_smul]
    rw [show starScalar d₁ d₂ 0 0 + starScalar d₁ d₂ 1 0 + starScalar d₁ d₂ 2 0 +
      starScalar d₁ d₂ 3 0 = 0 by simp [starScalar]; ring, zero_smul]
  have hopt : IsGlobalOptTimeInvariant f 0 := by
    rw [isGlobalOptTimeInvariant_iff]; intro z
    have hdiff : ∑ i : Fin 4, f i z - ∑ i : Fin 4, f i 0 = 2 * ‖z‖ ^ 2 - ⟪z, ∑ i : Fin 4, b i⟫ := by
      rw [inner_sum, ← Finset.sum_sub_distrib]
      simp_rw [show ∀ i : Fin 4, f i z - f i 0 = ‖z‖ ^ 2 / 2 - ⟪z, b i⟫ from
        fun i ↦ by simp only [f, norm_sub_sq_real, norm_zero, inner_zero_left]; ring,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num; ring
    rw [hsum_b, inner_zero_right, sub_zero] at hdiff; linarith [sq_nonneg ‖z‖]
  have hmax : maxParam (fun _ : Fin 4 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (maxParam_le fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin 4 ↦ (1 : ℝ)) 0)
  have hlin_maps : MapsTo (fun t : ℝ ↦ (100 / 99 : ℝ) * t) (Set.Ici 0) (Set.Ici 0) :=
    fun t ht ↦ mul_nonneg (by norm_num) ht
  have hd1_t : ContinuousOn (fun t ↦ d₁ ((100 / 99 : ℝ) * t)) (Set.Ici 0) :=
    hc1.comp (continuous_const.mul continuous_id).continuousOn hlin_maps
  have hd2_t : ContinuousOn (fun t ↦ d₂ ((100 / 99 : ℝ) * t)) (Set.Ici 0) :=
    hc2.comp (continuous_const.mul continuous_id).continuousOn hlin_maps
  have hcont_s (i : Fin 4) : ContinuousOn (starScalar d₁ d₂ i) (Set.Ici 0) := by
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · exact (hd1_t.neg.add (continuousOn_const.mul hd2_t)).div_const 4
    · exact ((continuousOn_const.mul hd1_t).add (continuousOn_const.mul hd2_t)).div_const 4
    all_goals exact (hd1_t.neg.sub (continuousOn_const.mul hd2_t)).div_const 4
  have hcont_x (i : Fin 4) : ContinuousOn (x i) (Set.Ici 0) :=
    (hcont_s i).smul continuousOn_const
  have hderiv_x (i : Fin 4) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (x i) (-((2 * (1 / 4 : ℝ) / (pStar * (1 - 1 / 100) * 1)) •
        alg1Coupling star4Matrix pStar (fun j ↦ x j t) i)) t := by
    have hτ : 0 < (100 / 99 : ℝ) * t := by positivity
    obtain ⟨h1d, h2d⟩ := hder ((100 / 99 : ℝ) * t) hτ
    have hlin : HasDerivAt (fun r : ℝ ↦ (100 / 99 : ℝ) * r) (100 / 99 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (100 / 99 : ℝ)
    have h1 : HasDerivAt (fun r ↦ d₁ ((100 / 99 : ℝ) * r)) _ t := h1d.comp t hlin
    have h2 : HasDerivAt (fun r ↦ d₂ ((100 / 99 : ℝ) * r)) _ t := h2d.comp t hlin
    rw [alg1Coupling_starScalar (hnn _ hτ.le).1 (hnn _ hτ.le).2 i, smul_smul, ← neg_smul]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, x, starScalar]
    · exact (((h1.neg.add (h2.const_mul 2)).div_const 4).smul_const e1).congr_deriv
        (by congr 1; norm_num [pStar]; ring)
    · exact ((((h1.const_mul 3).add (h2.const_mul 2)).div_const 4).smul_const e1).congr_deriv
        (by congr 1; norm_num [pStar]; ring)
    all_goals
      exact (((h1.neg.sub (h2.const_mul 2)).div_const 4).smul_const e1).congr_deriv
        (by congr 1; norm_num [pStar]; ring)
  have hsol : IsAlg1Sol star4Matrix g (1 / 100) pStar 1 (1 / 4) x s := by
    rw [isAlg1Sol_def]
    refine ⟨hcont_x, fun _ ↦ continuousOn_const, fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · have hp1 : ContinuousOn (fun τ ↦ phiD (d₁ ((100 / 99 : ℝ) * τ))) (Set.Icc 0 t) :=
        continuous_phiD.comp_continuousOn (hd1_t.mono Set.Icc_subset_Ici_self)
      have hp2 : ContinuousOn (fun τ ↦ phiD (d₂ ((100 / 99 : ℝ) * τ))) (Set.Icc 0 t) :=
        continuous_phiD.comp_continuousOn (hd2_t.mono Set.Icc_subset_Ici_self)
      have hcont_c : ContinuousOn (fun τ ↦ (2 * (1 / 4 : ℝ) / (pStar * (1 - 1 / 100) * 1)) •
          alg1Coupling star4Matrix pStar (fun j ↦ x j τ) i) (Set.Icc 0 t) := by
        refine (ContinuousOn.congr ?_ fun τ (hτ : τ ∈ Set.Icc 0 t) ↦ alg1Coupling_starScalar
          (hnn _ (mul_nonneg (by norm_num) hτ.1)).1
          (hnn _ (mul_nonneg (by norm_num) hτ.1)).2 i).const_smul
            (2 * (1 / 4 : ℝ) / (pStar * (1 - 1 / 100) * 1))
        fin_cases i
        · exact (hp1.neg.add (continuousOn_const.mul hp2)).smul continuousOn_const
        · exact hp1.smul continuousOn_const
        all_goals exact hp2.neg.smul continuousOn_const
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        ((hcont_x i).mono Set.Icc_subset_Ici_self) (fun τ hτ ↦ hderiv_x i τ hτ.1)
        (by rw [← uIcc_of_le ht] at hcont_c; exact hcont_c.neg.intervalIntegrable)
      rw [intervalIntegral.integral_neg] at hint; dsimp only [s, g, b]; symm
      rw [← hint, neg_add_cancel]
    · refine ⟨_, hderiv_x i t ht, ?_⟩
      rw [show fderiv ℝ (g i) (x i t) = ContinuousLinearMap.id ℝ _ from
        ((hasFDerivAt_id (x i t)).sub_const (b i)).fderiv,
        ContinuousLinearMap.id_apply, algSlidingTerm_zero, zero_add]
  have hne_on : ∀ t ∈ Set.Icc (0 : ℝ) (101 / 100 : ℝ), x 1 t ≠ 0 := fun t ht h0 ↦ by
    have hτ : (100 / 99 : ℝ) * t ∈ Set.Icc (0 : ℝ) (101 / 99 : ℝ) :=
      ⟨mul_nonneg (by norm_num) ht.1, by linarith [ht.2]⟩
    have := hd1_pos ((100 / 99 : ℝ) * t) hτ; have := (hnn ((100 / 99 : ℝ) * t) hτ.1).2
    have : 0 < starScalar d₁ d₂ 1 t := by dsimp [starScalar]; linarith
    linarith [(smul_eq_zero.mp h0).resolve_right e1_ne_zero]
  refine ⟨star4Matrix, f, g, fun _ ↦ 1, fun _ ↦ 1, 1 / 100, pStar, 1, 1 / 4, 0, x, s,
    isUndirectedConnectedWeight_star4Matrix, algebraicConnectivity_star4Matrix,
    fun i ↦ isStronglyConvexSmoothCost_half_norm_sub_sq (b i), hopt,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hmax, algebraicConnectivity_star4Matrix]; norm_num,
    hsol, hne_on 1 ⟨by norm_num, by norm_num⟩, hne_on, fun hopt_ach ↦ ?_⟩
  rw [achievesPredefinedTimeOpt_iff] at hopt_ach
  have h0 := (hopt_ach 1).2 (101 / 100) (by norm_num); rw [sub_zero, norm_eq_zero] at h0
  exact hne_on (101 / 100) ⟨by norm_num, le_rfl⟩ h0

end Papers.arxiv_2412_16163
end
