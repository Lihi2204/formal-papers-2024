

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Collocation method for a
   functional equation arising in behavioral sciences", arXiv:2411.01862,
   https://arxiv.org/abs/2411.01862, DOI: https://doi.org/10.1016/j.cam.2024.116343. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2411_01862.Collocation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Supremum-Norm Convergence, Barrier Bounds, and Counterexample for `P₁` Collocation

Formalizes Part 2 of the convergence analysis for the piecewise-linear collocation method on the
uniform grid `x_i = i / n` (`0 ≤ i ≤ n`, `h = 1 / n`), including positivity and supremum-norm
nonexpansiveness, the quadratic barrier `ψ(x) = x(1 - x)`, sharp `C^2` interpolation estimates, a
verified `C^∞[0, 1]` counterexample refuting the unguarded `O(h^2)` supremum-norm claim, and the
sharp repaired convergence estimates.

## Main declarations

* `Papers.arxiv_2411_01862.p1Interp01_mono`, `Papers.arxiv_2411_01862.opT_mono`,
  `Papers.arxiv_2411_01862.projOpT_mono`, `Papers.arxiv_2411_01862.projOpT_pow_mono`,
  `Papers.arxiv_2411_01862.norm_opT_continuousMap_le`,
  `Papers.arxiv_2411_01862.norm_p1Interp01_continuousMap_le`,
  `Papers.arxiv_2411_01862.abs_projOpT_pow_apply_le`: pointwise positivity and supremum-norm
  nonexpansiveness on `H_0^1[0, 1]`.
* `Papers.arxiv_2411_01862.barrierPsi`, `Papers.arxiv_2411_01862.barrierRate`,
  `Papers.arxiv_2411_01862.barrierRate_nonneg`, `Papers.arxiv_2411_01862.barrierRate_lt_one`,
  `Papers.arxiv_2411_01862.opT_barrierPsi_le`,
  `Papers.arxiv_2411_01862.sub_p1Interp01_barrierPsi_eq_cell`,
  `Papers.arxiv_2411_01862.p1Interp01_barrierPsi_le`,
  `Papers.arxiv_2411_01862.projOpT_pow_barrierPsi_le`: quadratic barrier `ψ(x) = x(1 - x)` and
  decay rate `‖φ‖ (‖φ₁‖ + ‖φ₂‖)`.
* `Papers.arxiv_2411_01862.norm_sub_p1Interp01_continuousMap_le_sq`,
  `Papers.arxiv_2411_01862.abs_sub_p1Interp01_le_mul_barrierPsi`,
  `Papers.arxiv_2411_01862.abs_sub_p1Interp01_le_sq_mul_barrierPsi_of_bound`,
  `Papers.arxiv_2411_01862.abs_iteratedDeriv_two_le_of_contDiffOn_three`: sharp `C^2` and `C^3`
  supremum-norm and barrier-weighted interpolation estimates.
* `Papers.arxiv_2411_01862.supErrCounterCoeffs`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_supErrCounterCoeffs_ge`,
  `Papers.arxiv_2411_01862.not_exists_sq_sup_bound_collocSol`: `C^∞[0, 1]` counterexample with
  `‖u - u_h‖_∞ ≥ ((M - 1) / 9) * 3^{-2M}` at `n = 3^M`, refuting `‖u - u_h‖_∞ ≤ C h^2` for
  general `u ∈ C^2[0, 1]`.
* `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_of_barrierRate_zero`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_log`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_of_bound`,
  `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_of_contDiffOn_three`:
  sharp repaired supremum-norm convergence bounds (`O(h^2 log(1/h))` for general `C^2[0, 1]`, and
  `O(h^2)` when `barrierRate c = 0`, `|u''(x)| ≤ M₂ x(1 - x)`, or `u ∈ C^3[0, 1]` with
  `u''(0) = u''(1) = 0`).

## Source correspondence

`collocation_clean2.tex`, Section 3: Theorem 2 (Part 2, lines 348–352 and lines 371–375).
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2411_01862

/-! ### Positivity, supremum nonexpansiveness, and the quadratic barrier `ψ(x) = x(1 - x)` -/

/-- Pointwise order preservation of the piecewise-linear interpolation projection `p1Interp01`. -/
theorem p1Interp01_mono (n : ℕ) (hn : 0 < n) {u v : H01Icc} (huv : ∀ x, u x ≤ v x)
    (x : Icc01) : p1Interp01 n hn u x ≤ p1Interp01 n hn v x := by
  rw [p1Interp01_apply, p1Interp01_apply, FiniteElement.p1InterpCLM_apply_eval,
    FiniteElement.p1InterpCLM_apply_eval]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [H01Icc.toContinuousMap_apply, H01Icc.toContinuousMap_apply, ← p1Node01_def]
  exact mul_le_mul_of_nonneg_right (huv _) (FiniteElement.p1HatFun_nonneg 0 1 zero_lt_one n hn i x)

/-- Pointwise order preservation of the nonlocal convex-combination operator `opT`. -/
theorem opT_mono (c : AdmissibleCoeffs) {u v : H01Icc} (huv : ∀ x, u x ≤ v x) (x : Icc01) :
    opT c u x ≤ opT c v x := by
  rw [opT_apply, opT_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (huv _) (c.phi_nonneg x))
    (mul_le_mul_of_nonneg_left (huv _) (sub_nonneg.mpr (c.phi_le_one x)))

/-- Pointwise order preservation of the projected collocation operator `projOpT`. -/
theorem projOpT_mono (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) {u v : H01Icc}
    (huv : ∀ x, u x ≤ v x) (x : Icc01) : projOpT c n hn u x ≤ projOpT c n hn v x := by
  rw [projOpT_apply, projOpT_apply]; exact p1Interp01_mono n hn (opT_mono c huv) x

/-- Pointwise order preservation for all powers `(projOpT c n hn) ^ j` on `H_0^1[0, 1]`. -/
theorem projOpT_pow_mono (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (j : ℕ) {u v : H01Icc}
    (huv : ∀ x, u x ≤ v x) (x : Icc01) :
    ((projOpT c n hn) ^ j) u x ≤ ((projOpT c n hn) ^ j) v x := by
  induction j generalizing x with
  | zero => rw [pow_zero]; exact huv x
  | succ j ih =>
    rw [pow_succ']
    change projOpT c n hn (((projOpT c n hn) ^ j) u) x ≤
      projOpT c n hn (((projOpT c n hn) ^ j) v) x
    exact projOpT_mono c n hn ih x

private lemma abs_projOpT_pow_apply_le_of_abs_le (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n)
    (j : ℕ) {u w : H01Icc} (huw : ∀ y, |u y| ≤ w y) (x : Icc01) :
    |((projOpT c n hn) ^ j) u x| ≤ ((projOpT c n hn) ^ j) w x := by
  have hl := projOpT_pow_mono c n hn j (u := -w) (v := u)
    (fun y ↦ by rw [H01Icc.neg_apply]; exact (abs_le.mp (huw y)).1) x
  have hu := projOpT_pow_mono c n hn j (u := u) (v := w) (fun y ↦ (abs_le.mp (huw y)).2) x
  rw [map_neg, H01Icc.neg_apply] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- Supremum-norm nonexpansiveness `‖(opT c v).toContinuousMap‖ ≤ ‖v.toContinuousMap‖`. -/
theorem norm_opT_continuousMap_le (c : AdmissibleCoeffs) (v : H01Icc) :
    ‖(opT c v).toContinuousMap‖ ≤ ‖v.toContinuousMap‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  rw [H01Icc.toContinuousMap_apply, opT_apply, Real.norm_eq_abs]
  have hb : ∀ z : Icc01, |v z| ≤ ‖v.toContinuousMap‖ := fun z ↦ by
    simpa only [H01Icc.toContinuousMap_apply, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm v.toContinuousMap z
  have h1 : |c.phi x * v (c.phi1Val x) + (1 - c.phi x) * v (c.phi2Val x)| ≤
      c.phi x * |v (c.phi1Val x)| + (1 - c.phi x) * |v (c.phi2Val x)| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul,
      abs_of_nonneg (c.phi_nonneg x), abs_of_nonneg (sub_nonneg.mpr (c.phi_le_one x))])
  exact h1.trans ((add_le_add (mul_le_mul_of_nonneg_left (hb _) (c.phi_nonneg x))
    (mul_le_mul_of_nonneg_left (hb _) (sub_nonneg.mpr (c.phi_le_one x)))).trans_eq (by ring))

/-- Supremum-norm nonexpansiveness `‖(p1Interp01 n hn v).toContinuousMap‖ ≤ ‖v.toContinuousMap‖`. -/
theorem norm_p1Interp01_continuousMap_le (n : ℕ) (hn : 0 < n) (v : H01Icc) :
    ‖(p1Interp01 n hn v).toContinuousMap‖ ≤ ‖v.toContinuousMap‖ := by
  rw [p1Interp01_toContinuousMap]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
    (by rw [FiniteElement.norm_p1InterpCLM_eq_one, one_mul])

/-- Pointwise supremum-norm bound `|((projOpT c n hn) ^ j) v x| ≤ ‖v.toContinuousMap‖` for
all iterates `j : ℕ`. -/
theorem abs_projOpT_pow_apply_le (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (j : ℕ)
    (v : H01Icc) (x : Icc01) : |((projOpT c n hn) ^ j) v x| ≤ ‖v.toContinuousMap‖ := by
  have hnorm : ∀ k, ‖(((projOpT c n hn) ^ k) v).toContinuousMap‖ ≤ ‖v.toContinuousMap‖ := by
    intro k; induction k with
    | zero => rw [pow_zero]; exact le_rfl
    | succ k ih =>
      rw [pow_succ']
      change ‖(projOpT c n hn (((projOpT c n hn) ^ k) v)).toContinuousMap‖ ≤ _
      rw [projOpT_apply]
      exact ((norm_p1Interp01_continuousMap_le n hn _).trans (norm_opT_continuousMap_le c _)).trans
        ih
  rw [← Real.norm_eq_abs, ← H01Icc.toContinuousMap_apply]
  exact (ContinuousMap.norm_coe_le_norm _ x).trans (hnorm j)

/-- The quadratic Dirichlet barrier function `ψ(x) = x(1 - x)` in `H_0^1[0, 1]`. -/
def barrierPsi : H01Icc :=
  let f : Icc01 → ℝ := fun x ↦ (x : ℝ) * (1 - (x : ℝ))
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show f x - f y = (1 - (x : ℝ) - (y : ℝ)) * ((x : ℝ) - (y : ℝ)) by dsimp only [f]; ring,
      abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [x.2.2, y.2.2], by linarith [x.2.1, y.2.1]⟩)
  { toH1 := ⟨⟨f, hlip.continuous⟩, ⟨1, hlip⟩⟩
    map_pt0 := by simp [f, coe_pt0]
    map_pt1 := by simp [f, coe_pt1] }

@[simp]
theorem barrierPsi_apply (x : Icc01) : barrierPsi x = (x : ℝ) * (1 - (x : ℝ)) := rfl

/-- Nonnegativity of `barrierPsi` on `[0, 1]`. -/
theorem barrierPsi_nonneg (x : Icc01) : 0 ≤ barrierPsi x :=
  mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)

/-- Uniform upper bound `barrierPsi x ≤ 1 / 4` on `[0, 1]`. -/
theorem barrierPsi_le_quarter (x : Icc01) : barrierPsi x ≤ 1 / 4 := by
  rw [barrierPsi_apply]; nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]

/-- Contraction rate `‖φ‖ (‖φ₁‖ + ‖φ₂‖)` of `opT` and `projOpT` with respect to `barrierPsi`. -/
noncomputable def barrierRate (c : AdmissibleCoeffs) : ℝ :=
  lipNorm c.phi * (lipNorm c.phi1 + lipNorm c.phi2)

/-- Definitional formula for `barrierRate`. -/
theorem barrierRate_def (c : AdmissibleCoeffs) :
    barrierRate c = lipNorm c.phi * (lipNorm c.phi1 + lipNorm c.phi2) := rfl

/-- Nonnegativity of `barrierRate`. -/
theorem barrierRate_nonneg (c : AdmissibleCoeffs) : 0 ≤ barrierRate c :=
  mul_nonneg (lipNorm_nonneg c.phi) (add_nonneg (lipNorm_nonneg c.phi1) (lipNorm_nonneg c.phi2))

/-- Under `contractConst c < 1`, the barrier decay factor satisfies `barrierRate c < 1`. -/
theorem barrierRate_lt_one (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    barrierRate c < 1 := by
  have hsum := add_nonneg (lipNorm_nonneg c.phi1) (lipNorm_nonneg c.phi2)
  exact (by rw [barrierRate_def, contractConst_def]; linarith :
    barrierRate c ≤ contractConst c).trans_lt hc

private lemma apply_le_lipNorm_mul {f : H1Icc} (hf0 : f pt0 = 0) (hf_nn : ∀ x, 0 ≤ f x)
    (x : Icc01) : f x ≤ lipNorm f * (x : ℝ) := by
  have hd := abs_sub_le_lipNorm_mul_dist f.lip x pt0
  change |f x - f pt0| ≤ lipNorm f * dist x pt0 at hd
  rwa [hf0, sub_zero, abs_of_nonneg (hf_nn x), Subtype.dist_eq, Real.dist_eq, coe_pt0, sub_zero,
    abs_of_nonneg x.2.1] at hd

private lemma one_sub_apply_le_lipNorm_mul {f : H1Icc} (hf1 : f pt1 = 1) (hf_le1 : ∀ x, f x ≤ 1)
    (x : Icc01) : 1 - f x ≤ lipNorm f * (1 - (x : ℝ)) := by
  have hd := abs_sub_le_lipNorm_mul_dist f.lip pt1 x
  change |f pt1 - f x| ≤ lipNorm f * dist pt1 x at hd
  rwa [hf1, abs_of_nonneg (sub_nonneg.mpr (hf_le1 x)), Subtype.dist_eq, Real.dist_eq, coe_pt1,
    abs_of_nonneg (sub_nonneg.mpr x.2.2)] at hd

/-- Pointwise barrier bound `opT c barrierPsi x ≤ barrierRate c * barrierPsi x` on `[0, 1]`. -/
theorem opT_barrierPsi_le (c : AdmissibleCoeffs) (x : Icc01) :
    opT c barrierPsi x ≤ barrierRate c * barrierPsi x := by
  have hphi := apply_le_lipNorm_mul c.phi_zero c.phi_nonneg x
  have h1phi := one_sub_apply_le_lipNorm_mul c.phi_one c.phi_le_one x
  have h1phi1 := one_sub_apply_le_lipNorm_mul c.phi1_one c.phi1_le_one x
  have hphi2 := apply_le_lipNorm_mul c.phi2_zero c.phi2_nonneg x
  have hterm1 : c.phi x * barrierPsi (c.phi1Val x) ≤
      lipNorm c.phi * lipNorm c.phi1 * barrierPsi x := by
    rw [barrierPsi_apply, AdmissibleCoeffs.coe_phi1Val, barrierPsi_apply]
    have h1 := (mul_le_mul (c.phi1_le_one x) h1phi1 (sub_nonneg.mpr (c.phi1_le_one x))
      zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul hphi h1 (mul_nonneg (c.phi1_nonneg x) (sub_nonneg.mpr (c.phi1_le_one x)))
      (mul_nonneg (lipNorm_nonneg c.phi) x.2.1)).trans_eq (by ring)
  have hterm2 : (1 - c.phi x) * barrierPsi (c.phi2Val x) ≤
      lipNorm c.phi * lipNorm c.phi2 * barrierPsi x := by
    rw [barrierPsi_apply, AdmissibleCoeffs.coe_phi2Val, barrierPsi_apply]
    have h1 := (mul_le_mul hphi2 (sub_le_self 1 (c.phi2_nonneg x))
      (sub_nonneg.mpr (c.phi2_le_one x)) (mul_nonneg (lipNorm_nonneg c.phi2) x.2.1)).trans_eq
      (mul_one _)
    exact (mul_le_mul h1phi h1 (mul_nonneg (c.phi2_nonneg x) (sub_nonneg.mpr (c.phi2_le_one x)))
      (mul_nonneg (lipNorm_nonneg c.phi) (sub_nonneg.mpr x.2.2))).trans_eq (by ring)
  rw [opT_apply, barrierRate_def]; linarith

/-- Exact algebraic cell identity for the interpolation error of `barrierPsi`:
`barrierPsi x - p1Interp01 n hn barrierPsi x = (x - x_k) * (x_{k+1} - x)` on `[x_k, x_{k+1}]`. -/
theorem sub_p1Interp01_barrierPsi_eq_cell (n : ℕ) (hn : 0 < n) (k : Fin n) {x : Icc01}
    (hx1 : (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ)) :
    barrierPsi x - p1Interp01 n hn barrierPsi x =
      ((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * ((p1Node01 n hn k.succ : ℝ) - (x : ℝ)) := by
  rw [p1Interp01_eq_cell_formula n hn barrierPsi k hx1 hx2]; simp only [barrierPsi_apply]
  have hstep := p1Node01_succ_sub_castSucc n hn k
  rw [show (p1Node01 n hn k.succ : ℝ) = (p1Node01 n hn k.castSucc : ℝ) + 1 / n by linarith]
  field_simp [(Nat.cast_ne_zero.mpr hn.ne')]; ring

/-- Global barrier sub-invariance `p1Interp01 n hn barrierPsi x ≤ barrierPsi x` for all
`n ≥ 1` and `x ∈ [0, 1]`. -/
theorem p1Interp01_barrierPsi_le (n : ℕ) (hn : 0 < n) (x : Icc01) :
    p1Interp01 n hn barrierPsi x ≤ barrierPsi x := by
  obtain ⟨k, hx1, hx2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x
  rw [← p1Node01_def] at hx1 hx2
  linarith [sub_p1Interp01_barrierPsi_eq_cell n hn k hx1 hx2,
    mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2)]

/-- Geometric barrier decay `((projOpT c n hn) ^ j) barrierPsi x ≤ (barrierRate c) ^ j *
barrierPsi x` for all `j : ℕ` and `x ∈ [0, 1]`. -/
theorem projOpT_pow_barrierPsi_le (c : AdmissibleCoeffs) (n : ℕ) (hn : 0 < n) (j : ℕ)
    (x : Icc01) : ((projOpT c n hn) ^ j) barrierPsi x ≤ (barrierRate c) ^ j * barrierPsi x := by
  have hstep : ∀ y, projOpT c n hn barrierPsi y ≤ barrierRate c * barrierPsi y := fun y ↦ by
    rw [projOpT_apply]
    have hm := p1Interp01_mono n hn (u := opT c barrierPsi) (v := barrierRate c • barrierPsi)
      (fun z ↦ by simpa only [H01Icc.smul_apply] using opT_barrierPsi_le c z) y
    rw [map_smul, H01Icc.smul_apply] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (p1Interp01_barrierPsi_le n hn y)
      (barrierRate_nonneg c))
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change projOpT c n hn (((projOpT c n hn) ^ j) barrierPsi) x ≤ _
    have hm := projOpT_mono c n hn (u := ((projOpT c n hn) ^ j) barrierPsi)
      (v := (barrierRate c ^ j) • barrierPsi)
      (fun z ↦ by simpa only [H01Icc.smul_apply] using ih z) x
    rw [map_smul, H01Icc.smul_apply] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (hstep x)
      (pow_nonneg (barrierRate_nonneg c) j)).trans_eq (by rw [pow_succ]; ring))

/-! ### Sharp `C^2` and `C^3` interpolation estimates -/

/-- Quadratic supremum-norm interpolation error bound for `C^2[0, 1]` functions:
`‖(v - p1Interp01 n hn v).toContinuousMap‖ ≤ M / (8 * n ^ 2)`. -/
theorem norm_sub_p1Interp01_continuousMap_le_sq (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 2 (extendIcc v) (Set.Icc 0 1)) {M : ℝ}
    (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc v) x| ≤ M) :
    ‖(v - p1Interp01 n hn v).toContinuousMap‖ ≤ M / (8 * (n : ℝ) ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  let vMap : C(Icc01, ℝ) := ⟨fun x : Icc01 ↦ extendIcc v x.1,
    hv.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  have hvMap : vMap = v.toContinuousMap := ContinuousMap.ext fun x ↦ extendIcc_coe v x
  have hbase := FiniteElement.norm_sub_p1InterpCLM_le_sq_of_contDiffOn 0 1 zero_lt_one n hn hv hM
    hbdd
  have hsub : (v - p1Interp01 n hn v).toContinuousMap =
      vMap - FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn vMap := by
    rw [hvMap]; ext x; simp [H01Icc.toContinuousMap_apply, p1Interp01_apply]
  rw [hsub]; exact hbase.trans_eq (by ring)

private lemma exists_sub_p1Interp01_eq_iteratedDeriv_two (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 2 (extendIcc v) (Set.Icc 0 1)) (k : Fin n) {x : Icc01}
    (hx1 : (p1Node01 n hn k.castSucc : ℝ) < (x : ℝ))
    (hx2 : (x : ℝ) < (p1Node01 n hn k.succ : ℝ)) :
    ∃ η ∈ Set.Ioo (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ),
      v x - p1Interp01 n hn v x = -(iteratedDeriv 2 (extendIcc v) η / 2) *
        (((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
          ((p1Node01 n hn k.succ : ℝ) - (x : ℝ))) := by
  set c : ℝ := (p1Node01 n hn k.castSucc : ℝ); set d : ℝ := (p1Node01 n hn k.succ : ℝ)
  have hstep : d - c = 1 / n := p1Node01_succ_sub_castSucc n hn k
  have hdc : 0 < d - c := sub_pos.mpr (hx1.trans hx2)
  have hsub_ioo : Set.Ioo c d ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨(p1Node01 n hn k.castSucc).2.1.trans_lt ht.1, ht.2.trans_le (p1Node01 n hn k.succ).2.2⟩
  have hvd : DifferentiableOn ℝ (extendIcc v) (Set.Ioo c d) :=
    ((hv.mono Set.Ioo_subset_Icc_self).differentiableOn (by norm_num)).mono hsub_ioo
  have hvd2 : DifferentiableOn ℝ (deriv (extendIcc v)) (Set.Ioo c d) :=
    (((hv.mono Set.Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
      isOpen_Ioo.uniqueDiffOn).congr fun t ht ↦ by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo ht, iteratedDeriv_one]).mono hsub_ioo
  set f : ℝ → ℝ := extendIcc v
  set L : ℝ → ℝ := fun t ↦ AffineMap.lineMap (f c) (f d) ((t - c) / (d - c))
  set w : ℝ → ℝ := fun t ↦ (t - c) * (d - t)
  have hwx_pos : 0 < w (x : ℝ) := mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hx2)
  set K : ℝ := (f (x : ℝ) - L (x : ℝ)) / w (x : ℝ)
  set g : ℝ → ℝ := fun t ↦ (f t - L t) - K * w t
  have hL_diff : ∀ t : ℝ, HasDerivAt L ((f d - f c) / (d - c)) t := fun t ↦ by
    rw [show L = fun s ↦ f c + ((f d - f c) / (d - c)) * (s - c) by
      ext s; simp only [L, AffineMap.lineMap_apply_module, smul_eq_mul]; field_simp [hdc.ne']; ring]
    simpa using (((hasDerivAt_id' t).sub_const c).const_mul ((f d - f c) / (d - c))).const_add (f c)
  have hw_diff : ∀ t : ℝ, HasDerivAt w (c + d - 2 * t) t := fun t ↦
    (((hasDerivAt_id' t).sub_const c).fun_mul
      (by simpa using (hasDerivAt_const t d).fun_sub (hasDerivAt_id' t))).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Set.Icc c d) :=
    ((hv.continuousOn.mono (Set.Icc_subset_Icc (p1Node01 n hn k.castSucc).2.1
      (p1Node01 n hn k.succ).2.2)).sub (Continuous.continuousOn (by
      simp only [L, AffineMap.lineMap_apply_module, smul_eq_mul]; fun_prop))).sub
      (continuousOn_const.mul (by simp only [w]; fun_prop))
  set g' : ℝ → ℝ := fun t ↦ deriv f t - (f d - f c) / (d - c) - K * (c + d - 2 * t)
  have hg_deriv : ∀ t ∈ Set.Ioo c d, HasDerivAt g (g' t) t := fun t ht ↦
    (((hvd.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt).fun_sub (hL_diff t)).fun_sub
      ((hw_diff t).const_mul K)
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_zero hx1
    (hg_cont.mono (Set.Icc_subset_Icc_right hx2.le))
    (by simp [g, L, w, K, div_mul_cancel₀ _ hwx_pos.ne'])
    (fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans hx2⟩)
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_zero hx2
    (hg_cont.mono (Set.Icc_subset_Icc_left hx1.le))
    (by simp [g, L, w, K, div_self hdc.ne', div_mul_cancel₀ _ hwx_pos.ne'])
    (fun t ht ↦ hg_deriv t ⟨hx1.trans ht.1, ht.2⟩)
  have hsub_ξ : Set.Icc ξ₁ ξ₂ ⊆ Set.Ioo c d := fun t ht ↦ ⟨hξ₁.1.trans_le ht.1, ht.2.trans_lt hξ₂.2⟩
  have hg'_deriv : ∀ t ∈ Set.Ioo ξ₁ ξ₂, HasDerivAt g' (deriv (deriv f) t + 2 * K) t :=
    fun t ht ↦ by
      have haff0 : HasDerivAt (fun s : ℝ ↦ c + d - 2 * s) (-2) t := by
        simpa using (hasDerivAt_const t (c + d)).fun_sub ((hasDerivAt_id' t).const_mul 2)
      exact (((hvd2.differentiableAt (Ioo_mem_nhds (hsub_ξ ⟨ht.1.le, ht.2.le⟩).1
        (hsub_ξ ⟨ht.1.le, ht.2.le⟩).2)).hasDerivAt.sub_const
        ((f d - f c) / (d - c))).fun_sub (haff0.const_mul K)).congr_deriv (by ring)
  have hg'_cont : ContinuousOn g' (Set.Icc ξ₁ ξ₂) := fun t ht ↦ by
    rw [show g' = fun s ↦ deriv f s - ((f d - f c) / (d - c) + K * (c + d - 2 * s)) by
      ext s; simp only [g']; ring]
    exact ((hvd2.differentiableAt (Ioo_mem_nhds (hsub_ξ ht).1 (hsub_ξ ht).2)).continuousAt.sub
      (by fun_prop : ContinuousAt _ t)).continuousWithinAt
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1) hg'_cont
    (hξ₁_eq.trans hξ₂_eq.symm) hg'_deriv
  have hK_eq : K = -(iteratedDeriv 2 f η / 2) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; linarith
  have he_eq : v x - p1Interp01 n hn v x = f (x : ℝ) - L (x : ℝ) := by
    rw [p1Interp01_eq_lineMap n hn v k hx1.le hx2.le]; dsimp only [L, f, c, d]
    rw [show ((x : ℝ) - _) / (_ - _) = ((x : ℝ) - _) * n by rw [hstep, div_div_eq_mul_div, div_one],
      extendIcc_coe, extendIcc_coe, extendIcc_coe]
  refine ⟨η, hsub_ξ ⟨hη.1.le, hη.2.le⟩, ?_⟩
  rw [he_eq, show f (x : ℝ) - L (x : ℝ) = K * w (x : ℝ) from (div_mul_cancel₀ _ hwx_pos.ne').symm,
    hK_eq]

private lemma abs_sub_p1Interp01_le_of_cell_bound (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 2 (extendIcc v) (Set.Icc 0 1)) (B : Icc01 → ℝ) (hB_nn : ∀ x, 0 ≤ B x)
    (hcell : ∀ (k : Fin n) {x : Icc01},
      (p1Node01 n hn k.castSucc : ℝ) < (x : ℝ) → (x : ℝ) < (p1Node01 n hn k.succ : ℝ) →
      ∀ {η : ℝ}, η ∈ Set.Ioo (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ) →
      |iteratedDeriv 2 (extendIcc v) η| / 2 *
        (((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * ((p1Node01 n hn k.succ : ℝ) - (x : ℝ))) ≤
        B x) (x : Icc01) : |(v - p1Interp01 n hn v) x| ≤ B x := by
  obtain ⟨k, hx1, hx2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x
  rw [← p1Node01_def] at hx1 hx2
  by_cases hxc : (x : ℝ) = (p1Node01 n hn k.castSucc : ℝ)
  · rw [show x = p1Node01 n hn k.castSucc from Subtype.ext hxc, H01Icc.sub_apply,
      p1Interp01_apply_node, sub_self, abs_zero]; exact hB_nn _
  by_cases hxd : (x : ℝ) = (p1Node01 n hn k.succ : ℝ)
  · rw [show x = p1Node01 n hn k.succ from Subtype.ext hxd, H01Icc.sub_apply,
      p1Interp01_apply_node, sub_self, abs_zero]; exact hB_nn _
  obtain ⟨η, hη, hη_eq⟩ := exists_sub_p1Interp01_eq_iteratedDeriv_two n hn v hv k
    (lt_of_le_of_ne hx1 (Ne.symm hxc)) (lt_of_le_of_ne hx2 hxd)
  rw [H01Icc.sub_apply, hη_eq, abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2))]
  exact hcell k (lt_of_le_of_ne hx1 (Ne.symm hxc)) (lt_of_le_of_ne hx2 hxd) hη

/-- Barrier-weighted linear `O(1 / n)` interpolation error bound for `C^2[0, 1]` functions:
`|(v - p1Interp01 n hn v) x| ≤ (M / n) * barrierPsi x`. -/
theorem abs_sub_p1Interp01_le_mul_barrierPsi (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 2 (extendIcc v) (Set.Icc 0 1)) {M : ℝ}
    (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc v) x| ≤ M) (x : Icc01) :
    |(v - p1Interp01 n hn v) x| ≤ (M / (n : ℝ)) * barrierPsi x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine abs_sub_p1Interp01_le_of_cell_bound n hn v hv (fun y ↦ (M / (n : ℝ)) * barrierPsi y)
    (fun y ↦ mul_nonneg (div_nonneg hM hn_pos.le) (barrierPsi_nonneg y))
    (fun k {y} hy1 hy2 {η} hη ↦ ?_) x
  have hη_ioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(p1Node01 n hn k.castSucc).2.1.trans_lt hη.1, hη.2.trans_le (p1Node01 n hn k.succ).2.2⟩
  have hstep := p1Node01_succ_sub_castSucc n hn k
  have hprod_nn := mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr hy2.le)
  have hgeom : (1 / 2 : ℝ) * (((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
      ((p1Node01 n hn k.succ : ℝ) - (y : ℝ))) ≤ (1 / (n : ℝ)) * barrierPsi y := by
    rw [barrierPsi_apply]
    rcases le_total (y : ℝ) (1 / 2) with hhalf | hhalf
    · have h3 := mul_le_mul_of_nonneg_left (mul_le_mul
        (sub_le_self _ (p1Node01 n hn k.castSucc).2.1)
        (show (p1Node01 n hn k.succ : ℝ) - (y : ℝ) ≤ 1 / n by linarith)
        (sub_nonneg.mpr hy2.le) y.2.1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h4 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (y : ℝ) by linarith)
        (mul_nonneg (one_div_nonneg.mpr hn_pos.le) y.2.1)
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (mul_le_mul
        (show (y : ℝ) - (p1Node01 n hn k.castSucc : ℝ) ≤ 1 / n by linarith)
        (sub_le_sub_right (p1Node01 n hn k.succ).2.2 (y : ℝ)) (sub_nonneg.mpr hy2.le)
        (one_div_nonneg.mpr hn_pos.le)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf
        (one_div_nonneg.mpr hn_pos.le)) (sub_nonneg.mpr y.2.2)
      linarith
  have hm := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbdd η hη_ioo) two_pos.le)
    hprod_nn).trans_eq (by ring : M / 2 * (((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
      ((p1Node01 n hn k.succ : ℝ) - (y : ℝ))) = M * ((1 / 2 : ℝ) * (((y : ℝ) -
      (p1Node01 n hn k.castSucc : ℝ)) * ((p1Node01 n hn k.succ : ℝ) - (y : ℝ)))))
  exact hm.trans ((mul_le_mul_of_nonneg_left hgeom hM).trans_eq (by ring))

/-- Barrier-weighted quadratic `O(1 / n ^ 2)` interpolation error bound for `C^2[0, 1]` when
`|v''(x)| ≤ M₂ x(1 - x)` on `(0, 1)`:
`|(v - p1Interp01 n hn v) x| ≤ (M₂ / n ^ 2) * barrierPsi x`. -/
theorem abs_sub_p1Interp01_le_sq_mul_barrierPsi_of_bound (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 2 (extendIcc v) (Set.Icc 0 1)) {M₂ : ℝ}
    (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc v) x| ≤ M₂ * (x * (1 - x)))
    (x : Icc01) : |(v - p1Interp01 n hn v) x| ≤ (M₂ / (n : ℝ) ^ 2) * barrierPsi x := by
  have hM₂ : 0 ≤ M₂ := by linarith [(abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine abs_sub_p1Interp01_le_of_cell_bound n hn v hv (fun y ↦ (M₂ / (n : ℝ) ^ 2) * barrierPsi y)
    (fun y ↦ mul_nonneg (div_nonneg hM₂ (sq_nonneg _)) (barrierPsi_nonneg y))
    (fun k {y} hy1 hy2 {η} hη ↦ ?_) x
  have hη_ioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(p1Node01 n hn k.castSucc).2.1.trans_lt hη.1, hη.2.trans_le (p1Node01 n hn k.succ).2.2⟩
  have hstep := p1Node01_succ_sub_castSucc n hn k
  have hprod_nn := mul_nonneg (sub_nonneg.mpr hy1.le) (sub_nonneg.mpr hy2.le)
  have hcell_bound : (η * (1 - η)) / 2 * (((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
      ((p1Node01 n hn k.succ : ℝ) - (y : ℝ))) ≤ (1 / (n : ℝ) ^ 2) * barrierPsi y := by
    rw [barrierPsi_apply]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
    · have hk0 : k.val = 0 := by omega
      have hxk0 : (p1Node01 n hn k.castSucc : ℝ) = 0 := by
        rw [coe_p1Node01, Fin.val_castSucc, hk0, Nat.cast_zero, zero_div]
      have hxk1 : (p1Node01 n hn k.succ : ℝ) = 1 := by
        rw [coe_p1Node01, Fin.val_succ, hk0, ← hn1]; norm_num
      rw [hxk0, hxk1, sub_zero, ← hn1, Nat.cast_one, one_pow, div_one, one_mul]
      nlinarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (show η * (1 - η) ≤ 1 / 4 by nlinarith [sq_nonneg (η - 1 / 2)]) two_pos.le)
        (mul_nonneg y.2.1 (sub_nonneg.mpr y.2.2))]
    · have h1n : (1 : ℝ) / n ≤ 1 / 2 := by
        rw [one_div_le_one_div hn_pos two_pos]; exact_mod_cast (hn2 : 2 ≤ n)
      by_cases hk0 : k.val = 0
      · have hxk0 : (p1Node01 n hn k.castSucc : ℝ) = 0 := by
          rw [coe_p1Node01, Fin.val_castSucc, hk0, Nat.cast_zero, zero_div]
        have hxk1 : (p1Node01 n hn k.succ : ℝ) = 1 / n := by linarith
        have hη_le : η * (1 - η) ≤ 1 / n := (mul_le_mul (by linarith [hη.2, hxk1])
          (by linarith [hη_ioo.1]) (sub_nonneg.mpr hη_ioo.2.le) (by positivity)).trans_eq
          (mul_one _)
        have hprod_le : ((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
            ((p1Node01 n hn k.succ : ℝ) - (y : ℝ)) ≤ (y : ℝ) * (1 / n) := by
          rw [hxk0, sub_zero]; exact mul_le_mul_of_nonneg_left (by linarith [hy1, hxk0]) y.2.1
        have hm := (mul_le_mul (div_le_div_of_nonneg_right hη_le two_pos.le) hprod_le hprod_nn
          (by positivity)).trans_eq (by ring : 1 / (n : ℝ) / 2 * ((y : ℝ) * (1 / n)) =
            (1 / (n : ℝ) ^ 2) * (y : ℝ) * (1 / 2))
        have h4 := mul_le_mul_of_nonneg_left
          (show (1 / 2 : ℝ) ≤ 1 - (y : ℝ) by linarith [hy2, hxk1])
          (mul_nonneg (one_div_nonneg.mpr (sq_nonneg (n : ℝ))) y.2.1)
        linarith
      · by_cases hkn : k.val + 1 = n
        · have hxk1 : (p1Node01 n hn k.succ : ℝ) = 1 := by
            rw [coe_p1Node01, Fin.val_succ, hkn, div_self hn_pos.ne']
          have hxk0 : (p1Node01 n hn k.castSucc : ℝ) = 1 - 1 / n := by linarith
          have hη_le : η * (1 - η) ≤ 1 / n := (mul_le_mul hη_ioo.2.le
            (by linarith [hη.1, hxk0]) (sub_nonneg.mpr hη_ioo.2.le) zero_le_one).trans_eq
            (one_mul _)
          have hprod_le : ((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
              ((p1Node01 n hn k.succ : ℝ) - (y : ℝ)) ≤ (1 / n) * (1 - (y : ℝ)) := by
            rw [hxk1]; exact mul_le_mul_of_nonneg_right (by linarith [hy2, hxk1])
              (sub_nonneg.mpr y.2.2)
          have hm := (mul_le_mul (div_le_div_of_nonneg_right hη_le two_pos.le) hprod_le hprod_nn
            (by positivity)).trans_eq (by ring : 1 / (n : ℝ) / 2 * (1 / n * (1 - (y : ℝ))) =
              (1 / (n : ℝ) ^ 2) * (1 / 2) * (1 - (y : ℝ)))
          have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (show (1 / 2 : ℝ) ≤ (y : ℝ) by linarith [hy1, hxk0])
            (one_div_nonneg.mpr (sq_nonneg (n : ℝ)))) (sub_nonneg.mpr y.2.2)
          linarith
        · have hk1R : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
          have hk2R : ((k : ℕ) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : (k : ℕ) + 2 ≤ n)
          have hxk0_eq : (p1Node01 n hn k.castSucc : ℝ) = ((k : ℕ) : ℝ) / n := by
            rw [coe_p1Node01, Fin.val_castSucc]
          have hxk1_eq : (p1Node01 n hn k.succ : ℝ) = (((k : ℕ) : ℝ) + 1) / n := by
            rw [coe_p1Node01, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          have hη_left : η ≤ 2 * (y : ℝ) := by
            have hxk1_le : (p1Node01 n hn k.succ : ℝ) ≤ 2 * (p1Node01 n hn k.castSucc : ℝ) := by
              rw [hxk1_eq, hxk0_eq]
              exact (div_le_div_of_nonneg_right (by linarith : ((k : ℕ) : ℝ) + 1 ≤ 2 * k)
                hn_pos.le).trans_eq (by ring)
            linarith [hη.2, hy1]
          have hη_right : 1 - η ≤ 2 * (1 - (y : ℝ)) := by
            have h1xk0_le : 1 - (p1Node01 n hn k.castSucc : ℝ) ≤
                2 * (1 - (p1Node01 n hn k.succ : ℝ)) := by
              rw [hxk0_eq, hxk1_eq, show 1 - ((k : ℕ) : ℝ) / n = ((n : ℝ) - k) / n by
                field_simp [hn_pos.ne'], show 1 - (((k : ℕ) : ℝ) + 1) / n =
                ((n : ℝ) - (k + 1)) / n by field_simp [hn_pos.ne']]
              exact (div_le_div_of_nonneg_right (by linarith : (n : ℝ) - k ≤ 2 * (n - (k + 1)))
                hn_pos.le).trans_eq (by ring)
            linarith [hη.1, hy2]
          have hη_prod : η * (1 - η) ≤ 4 * ((y : ℝ) * (1 - (y : ℝ))) :=
            (mul_le_mul hη_left hη_right (sub_nonneg.mpr hη_ioo.2.le)
              (mul_nonneg zero_le_two y.2.1)).trans_eq (by ring)
          have hcell_sq : ((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
              ((p1Node01 n hn k.succ : ℝ) - (y : ℝ)) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
            have h4 : 4 * (1 / (4 * (n : ℝ) ^ 2)) = (1 / (n : ℝ)) ^ 2 := by ring
            nlinarith [sq_nonneg (((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) -
              ((p1Node01 n hn k.succ : ℝ) - (y : ℝ))), hstep, h4]
          have hhalf := (mul_le_mul (div_le_div_of_nonneg_right hη_prod two_pos.le) hcell_sq
            hprod_nn (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg y.2.1
              (sub_nonneg.mpr y.2.2))) two_pos.le)).trans_eq (by ring :
              4 * ((y : ℝ) * (1 - (y : ℝ))) / 2 * (1 / (4 * (n : ℝ) ^ 2)) =
              (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 2) * ((y : ℝ) * (1 - (y : ℝ))))
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)
            (mul_nonneg y.2.1 (sub_nonneg.mpr y.2.2))]
  have hm := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbdd η hη_ioo) two_pos.le)
    hprod_nn).trans_eq (by ring : M₂ * (η * (1 - η)) / 2 * (((y : ℝ) -
      (p1Node01 n hn k.castSucc : ℝ)) * ((p1Node01 n hn k.succ : ℝ) - (y : ℝ))) =
    M₂ * ((η * (1 - η)) / 2 * (((y : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) *
      ((p1Node01 n hn k.succ : ℝ) - (y : ℝ)))))
  exact hm.trans ((mul_le_mul_of_nonneg_left hcell_bound hM₂).trans_eq (by ring))

private lemma exists_hasDerivAt_eq_slope_of_continuousOn {φ φ' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t) :
    ∃ c ∈ Set.Ioo a b, φ' c = (φ b - φ a) / (b - a) := by
  let m : ℝ := (φ b - φ a) / (b - a)
  have hψ_eq : (fun t ↦ φ t - m * (t - a)) a = (fun t ↦ φ t - m * (t - a)) b := by
    simp only [sub_self, mul_zero, sub_zero, m]; rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_zero hab
    (hφ_cont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))) hψ_eq
    (fun t ht ↦ (hφ_deriv t ht).fun_sub
      ((((hasDerivAt_id' t).sub_const a).const_mul m).congr_deriv (mul_one m)))
  exact ⟨c, hc, sub_eq_zero.mp hc_eq⟩

/-- For `v ∈ C^3[0, 1]` satisfying `v''(0) = v''(1) = 0` and `|v'''| ≤ M₃` on `(0, 1)`, the
second derivative satisfies `|v''(x)| ≤ 2 * M₃ * (x * (1 - x))` on `(0, 1)`. -/
theorem abs_iteratedDeriv_two_le_of_contDiffOn_three (v : H01Icc)
    (hv : ContDiffOn ℝ 3 (extendIcc v) (Set.Icc 0 1))
    (h0 : iteratedDerivWithin 2 (extendIcc v) (Set.Icc 0 1) 0 = 0)
    (h1 : iteratedDerivWithin 2 (extendIcc v) (Set.Icc 0 1) 1 = 0) {M₃ : ℝ}
    (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 3 (extendIcc v) x| ≤ M₃) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc v) x| ≤ 2 * M₃ * (x * (1 - x)) := by
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  let g := iteratedDerivWithin 2 (extendIcc v) (Set.Icc 0 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    hv.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  have hweq : ∀ {k : ℕ}, k ≤ 3 → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDerivWithin k (extendIcc v) (Set.Icc 0 1) t = iteratedDeriv k (extendIcc v) t :=
    fun {k} hk t ht ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (((hv t (Set.Ioo_subset_Icc_self ht)).of_le (by exact_mod_cast hk)).contDiffAt
        (Icc_mem_nhds ht.1 ht.2)) (Set.Ioo_subset_Icc_self ht)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (iteratedDeriv 3 (extendIcc v) t) t :=
    fun t ht ↦ by
      have hda := hv.hasDerivAt_iteratedDerivWithin (k := 2) (by norm_num) (Icc_mem_nhds ht.1 ht.2)
      rwa [hweq (by norm_num) t ht] at hda
  intro x hx; rw [← hweq (by norm_num) x hx]
  have hleft : |g x| ≤ M₃ * x := by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope_of_continuousOn hx.1
      (hg_cont.mono (Set.Icc_subset_Icc_right hx.2.le))
      (fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans hx.2⟩)
    rw [show g x = iteratedDeriv 3 (extendIcc v) ξ * x by
      rw [hξ_eq, show g 0 = 0 from h0, sub_zero, sub_zero, div_mul_cancel₀ _ hx.1.ne'],
      abs_mul, abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_right (hbdd ξ ⟨hξ.1, hξ.2.trans hx.2⟩) hx.1.le
  have hright : |g x| ≤ M₃ * (1 - x) := by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope_of_continuousOn hx.2
      (hg_cont.mono (Set.Icc_subset_Icc_left hx.1.le))
      (fun t ht ↦ hg_deriv t ⟨hx.1.trans ht.1, ht.2⟩)
    have hgx_eq : g x = -(iteratedDeriv 3 (extendIcc v) ξ * (1 - x)) := by
      rw [show g 1 = 0 from h1, zero_sub] at hξ_eq
      linarith [show iteratedDeriv 3 (extendIcc v) ξ * (1 - x) = -g x by
        rw [hξ_eq, div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne']]
    rw [hgx_eq, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hx.2)]
    exact mul_le_mul_of_nonneg_right (hbdd ξ ⟨hx.1.trans hξ.1, hξ.2⟩) (sub_pos.mpr hx.2).le
  rcases le_total x (1 / 2) with hle | hge
  · exact hleft.trans (by nlinarith [mul_nonneg (mul_nonneg zero_le_two hM₃) hx.1.le])
  · exact hright.trans
      (by nlinarith [mul_nonneg (mul_nonneg zero_le_two hM₃) (sub_pos.mpr hx.2).le])

/-! ### Counterexample refuting `‖u - u_h‖_∞ ≤ C h^2` for general `u ∈ C^2[0, 1]` -/

/-- Admissible counterexample coefficients with `φ(x) = x`, `φ₁(x) = 2 / 3 + x / 3`,
`φ₂(x) = x / 10`, and `f = ψ - T ψ`, whose exact solution is `ψ(x) = x(1 - x) ∈ C^∞[0, 1]`. -/
noncomputable def supErrCounterCoeffs : AdmissibleCoeffs :=
  let mkAff (a b : ℝ) : H1Icc :=
    ⟨⟨fun x ↦ a * (x : ℝ) + b, by fun_prop⟩,
      ⟨‖a‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
        change |(a * (x : ℝ) + b) - (a * (y : ℝ) + b)| ≤ |a| * |(x : ℝ) - (y : ℝ)|
        rw [show (a * (x : ℝ) + b) - (a * (y : ℝ) + b) = a * ((x : ℝ) - (y : ℝ)) by ring, abs_mul]⟩⟩
  let p0 : H1Icc := mkAff 1 0
  let p1 : H1Icc := mkAff (1 / 3) (2 / 3)
  let p2 : H1Icc := mkAff (1 / 10) 0
  let c0 : AdmissibleCoeffs :=
    { phi := p0, phi1 := p1, phi2 := p2, f := 0
      phi_zero := by simp [p0, mkAff, coe_pt0], phi_one := by simp [p0, mkAff, coe_pt1]
      phi_nonneg := fun x ↦ by dsimp [p0, mkAff]; linarith [x.2.1]
      phi_le_one := fun x ↦ by dsimp [p0, mkAff]; linarith [x.2.2]
      phi1_one := by simp [p1, mkAff, coe_pt1]; norm_num
      phi1_nonneg := fun x ↦ by dsimp [p1, mkAff]; linarith [x.2.1]
      phi1_le_one := fun x ↦ by dsimp [p1, mkAff]; linarith [x.2.2]
      phi2_zero := by simp [p2, mkAff, coe_pt0]
      phi2_nonneg := fun x ↦ by dsimp [p2, mkAff]; linarith [x.2.1]
      phi2_le_one := fun x ↦ by dsimp [p2, mkAff]; linarith [x.2.2] }
  { phi := p0, phi1 := p1, phi2 := p2, f := barrierPsi - opT c0 barrierPsi
    phi_zero := c0.phi_zero, phi_one := c0.phi_one, phi_nonneg := c0.phi_nonneg,
    phi_le_one := c0.phi_le_one, phi1_one := c0.phi1_one, phi1_nonneg := c0.phi1_nonneg,
    phi1_le_one := c0.phi1_le_one, phi2_zero := c0.phi2_zero, phi2_nonneg := c0.phi2_nonneg,
    phi2_le_one := c0.phi2_le_one }

private lemma supErrCounterCoeffs_phi (x : Icc01) : supErrCounterCoeffs.phi x = (x : ℝ) := by
  change (1 : ℝ) * (x : ℝ) + 0 = (x : ℝ); ring

private lemma supErrCounterCoeffs_phi1 (x : Icc01) :
    supErrCounterCoeffs.phi1 x = 1 / 3 * (x : ℝ) + 2 / 3 := rfl

private lemma supErrCounterCoeffs_phi2 (x : Icc01) :
    supErrCounterCoeffs.phi2 x = 1 / 10 * (x : ℝ) := by
  change (1 / 10 : ℝ) * (x : ℝ) + 0 = 1 / 10 * (x : ℝ); ring

private lemma lipNorm_eq_of_affine (v : H1Icc) {a b : ℝ}
    (hv : ∀ x : Icc01, v x = a * (x : ℝ) + b) (ha : 0 ≤ a) : lipNorm v = a := by
  apply le_antisymm
  · refine lipNorm_le_of_abs_sub_le ha fun x y ↦ ?_
    have hvx : v.toContinuousMap x = a * (x : ℝ) + b := hv x
    have hvy : v.toContinuousMap y = a * (y : ℝ) + b := hv y
    rw [hvx, hvy, Subtype.dist_eq, Real.dist_eq, show (a * (x : ℝ) + b) - (a * (y : ℝ) + b) =
      a * ((x : ℝ) - (y : ℝ)) by ring, abs_mul, abs_of_nonneg ha]
  · have hd := abs_sub_le_lipNorm_mul_dist v.lip pt1 pt0
    change |v pt1 - v pt0| ≤ lipNorm v * dist pt1 pt0 at hd
    rw [hv pt1, hv pt0, Subtype.dist_eq, Real.dist_eq, coe_pt1, coe_pt0] at hd
    simp only [mul_one, mul_zero, zero_add, add_sub_cancel_right, sub_zero, abs_one] at hd
    rwa [abs_of_nonneg ha] at hd

/-- Exact contraction constant `contractConst supErrCounterCoeffs = 13 / 15`. -/
theorem contractConst_supErrCounterCoeffs :
    contractConst supErrCounterCoeffs = 13 / 15 := by
  rw [contractConst_def,
    lipNorm_eq_of_affine supErrCounterCoeffs.phi
      (fun x ↦ by rw [supErrCounterCoeffs_phi, one_mul, add_zero]) zero_le_one,
    lipNorm_eq_of_affine supErrCounterCoeffs.phi1 supErrCounterCoeffs_phi1 (by norm_num),
    lipNorm_eq_of_affine supErrCounterCoeffs.phi2
      (fun x ↦ by rw [supErrCounterCoeffs_phi2, add_zero]) (by norm_num)]
  norm_num

/-- Strict contraction verification `contractConst supErrCounterCoeffs < 1`. -/
theorem contractConst_supErrCounterCoeffs_lt_one :
    contractConst supErrCounterCoeffs < 1 := by
  rw [contractConst_supErrCounterCoeffs]; norm_num

/-- Exact solution identity `exactSol supErrCounterCoeffs _ = barrierPsi`. -/
theorem exactSol_supErrCounterCoeffs :
    exactSol supErrCounterCoeffs contractConst_supErrCounterCoeffs_lt_one = barrierPsi := by
  refine (exactSol_unique supErrCounterCoeffs contractConst_supErrCounterCoeffs_lt_one ?_).symm
  refine H01Icc.ext fun x ↦ ?_
  have hf : supErrCounterCoeffs.f x = barrierPsi x - opT supErrCounterCoeffs barrierPsi x := rfl
  rw [H01Icc.add_apply, hf]; ring

/-- Smoothness `ContDiffOn ℝ ⊤ (extendIcc barrierPsi) (Set.Icc 0 1)` for `barrierPsi`. -/
theorem contDiffOn_extendIcc_barrierPsi :
    ContDiffOn ℝ ⊤ (extendIcc barrierPsi) (Set.Icc 0 1) :=
  (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn.congr fun t ht ↦ by
    rw [extendIcc_of_mem _ ht, barrierPsi_apply]; rfl

private def counterIdxA (k : ℕ) : ℕ := (3 ^ k - 1) / 2
private def counterIdxB (k : ℕ) : ℕ := (3 ^ k + 1) / 2

private lemma counterIdx_props (k : ℕ) :
    2 * counterIdxA k + 1 = 3 ^ k ∧ counterIdxB k = counterIdxA k + 1 := by
  obtain ⟨m, hm⟩ := (by decide : Odd 3).pow (n := k)
  have ha : counterIdxA k = m := by dsimp only [counterIdxA]; omega
  have hb : counterIdxB k = m + 1 := by dsimp only [counterIdxB]; omega
  exact ⟨by omega, by omega⟩

private lemma three_mul_counterIdx_step (k : ℕ) :
    3 * counterIdxA k + 1 = counterIdxA (k + 1) ∧ 3 * counterIdxB k = counterIdxB (k + 1) + 1 := by
  have ⟨h1, hb0⟩ := counterIdx_props k; have ⟨h2, hb1⟩ := counterIdx_props (k + 1)
  have h3 := pow_succ' 3 k; exact ⟨by omega, by omega⟩

private lemma counterIdxB_le_three_pow (k : ℕ) : counterIdxB k ≤ 3 ^ k := by
  have ⟨ha, hb⟩ := counterIdx_props k; have h3 := Nat.one_le_pow k 3 (by norm_num); omega

private lemma counterIdxB_lt_three_pow {M k : ℕ} (hk : k ≤ M - 1) (hM : 2 ≤ M) :
    counterIdxB k < 3 ^ M :=
  (counterIdxB_le_three_pow k).trans_lt ((Nat.pow_le_pow_right (by norm_num) hk).trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))

private lemma one_sub_sum_le_prod_one_sub (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) :
    ∀ k : ℕ, 1 - ∑ t ∈ Finset.range k, p t ≤ ∏ t ∈ Finset.range k, (1 - p t) := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp k).2), (hp k).1,
      Finset.sum_nonneg fun t (_ : t ∈ Finset.range k) ↦ (hp t).1]

private lemma half_le_prod_counter (M k j : ℕ) (hk : k < M) :
    (1 / 2 : ℝ) ≤ ∏ t ∈ Finset.range j, (1 - (1 / 3 : ℝ) ^ (M - k + t)) := by
  have hprod := one_sub_sum_le_prod_one_sub (fun t ↦ (1 / 3 : ℝ) ^ (M - k + t))
    (fun t ↦ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩) j
  have hsum_le : ∑ t ∈ Finset.range j, (1 / 3 : ℝ) ^ (M - k + t) ≤ 1 / 2 := by
    calc ∑ t ∈ Finset.range j, (1 / 3 : ℝ) ^ (M - k + t)
        ≤ ∑ t ∈ Finset.range j, (1 / 3 : ℝ) ^ (1 + t) :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 - (1 / 3 : ℝ) ^ j) / 2 := by
          have hsum1 : ∑ t ∈ Finset.range j, (1 / 3 : ℝ) ^ (1 + t) =
              (1 / 3 : ℝ) * ∑ t ∈ Finset.range j, (1 / 3 : ℝ) ^ t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_add, pow_one]
          rw [hsum1, geom_sum_eq (by norm_num)]; ring
      _ ≤ 1 / 2 := by linarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ j by positivity]
  linarith

private noncomputable def evalH01CLM (x : Icc01) : H01Icc →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v x
      map_add' := fun u v ↦ H01Icc.add_apply u v x
      map_smul' := fun a v ↦ H01Icc.smul_apply a v x }
    1 (fun v ↦ by rw [one_mul, Real.norm_eq_abs]; exact H01Icc.abs_apply_le_norm v x)

private lemma hasSum_exactSol_sub_collocSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) (x : Icc01) :
    HasSum (fun j : ℕ ↦ ((projOpT c n hn) ^ j) (exactSol c hc - p1Interp01 n hn (exactSol c hc)) x)
      ((exactSol c hc - collocSol c hc n hn) x) := by
  let e₀ := exactSol c hc - p1Interp01 n hn (exactSol c hc)
  have hsum_vec := ((summable_geometric_of_norm_lt_one (opNorm_projOpT_lt_one c hc n hn)).hasSum.map
    (ContinuousLinearMap.apply ℝ H01Icc e₀) (ContinuousLinearMap.continuous _)).summable
  have hhas := hsum_vec.hasSum.map (evalH01CLM x) (evalH01CLM x).continuous
  have hts : (∑' j : ℕ, ((projOpT c n hn) ^ j) e₀) = exactSol c hc - collocSol c hc n hn :=
    (exactSol_sub_collocSol_eq_tsum c hc n hn).symm
  simpa only [Function.comp_def, show ∀ v, evalH01CLM x v = v x from fun _ ↦ rfl,
    ContinuousLinearMap.apply_apply, hts] using hhas

private lemma abs_exactSol_sub_collocSol_le_tsum (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) {b : ℕ → ℝ} (hb_sum : Summable b) (x : Icc01)
    (hb : ∀ j : ℕ,
      |((projOpT c n hn) ^ j) (exactSol c hc - p1Interp01 n hn (exactSol c hc)) x| ≤ b j) :
    |(exactSol c hc - collocSol c hc n hn) x| ≤ ∑' j : ℕ, b j := by
  have hnorm : Summable (fun j : ℕ ↦
      ‖((projOpT c n hn) ^ j) (exactSol c hc - p1Interp01 n hn (exactSol c hc)) x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by simpa only [Real.norm_eq_abs] using hb j) hb_sum
  rw [← (hasSum_exactSol_sub_collocSol c hc n hn x).tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun j ↦ by simpa only [Real.norm_eq_abs] using hb j) hb_sum)

private lemma abs_projOpT_pow_sub_barrier_le (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (n : ℕ) (hn : 0 < n) (j : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ y : Icc01, |(exactSol c hc - p1Interp01 n hn (exactSol c hc)) y| ≤ C * barrierPsi y)
    (x : Icc01) :
    |((projOpT c n hn) ^ j) (exactSol c hc - p1Interp01 n hn (exactSol c hc)) x| ≤
      C * (barrierRate c) ^ j * (1 / 4 : ℝ) := by
  calc |((projOpT c n hn) ^ j) (exactSol c hc - p1Interp01 n hn (exactSol c hc)) x|
      ≤ ((projOpT c n hn) ^ j) (C • barrierPsi) x :=
        abs_projOpT_pow_apply_le_of_abs_le c n hn j
          (fun y ↦ by simpa only [H01Icc.smul_apply] using he y) x
    _ = C * ((projOpT c n hn) ^ j) barrierPsi x := by rw [map_smul, H01Icc.smul_apply]
    _ ≤ C * ((barrierRate c) ^ j * (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left ((projOpT_pow_barrierPsi_le c n hn j x).trans
          (mul_le_mul_of_nonneg_left (barrierPsi_le_quarter x)
            (pow_nonneg (barrierRate_nonneg c) j))) hC
    _ = C * (barrierRate c) ^ j * (1 / 4 : ℝ) := by ring

private lemma counter_cell_bounds {M k : ℕ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    let n : ℕ := 3 ^ M; let hn : 0 < n := pow_pos (by norm_num) M
    let r : Fin n := ⟨n - counterIdxB (k - 1), by
      have hpos : 1 ≤ counterIdxB (k - 1) := by rw [(counterIdx_props (k - 1)).2]; omega
      have hlt := counterIdxB_lt_three_pow (by omega : k - 1 ≤ M - 1) hM; omega⟩
    let ptA : Icc01 := p1Node01 n hn ⟨n - counterIdxA k, by
      have hlt := counterIdxB_lt_three_pow hkM hM; rw [(counterIdx_props k).2] at hlt; omega⟩
    let ptB : Icc01 := p1Node01 n hn ⟨n - counterIdxB k, by
      have hlt := counterIdxB_lt_three_pow hkM hM; omega⟩
    (p1Node01 n hn r.castSucc : ℝ) ≤ (supErrCounterCoeffs.phi1Val ptA : ℝ) ∧
    (supErrCounterCoeffs.phi1Val ptA : ℝ) ≤ (p1Node01 n hn r.succ : ℝ) ∧
    (p1Node01 n hn r.castSucc : ℝ) ≤ (supErrCounterCoeffs.phi1Val ptB : ℝ) ∧
    (supErrCounterCoeffs.phi1Val ptB : ℝ) ≤ (p1Node01 n hn r.succ : ℝ) ∧
    ((supErrCounterCoeffs.phi1Val ptA : ℝ) - (p1Node01 n hn r.castSucc : ℝ)) = 2 / (3 * (n : ℝ)) ∧
    ((p1Node01 n hn r.succ : ℝ) - (supErrCounterCoeffs.phi1Val ptA : ℝ)) = 1 / (3 * (n : ℝ)) ∧
    ((supErrCounterCoeffs.phi1Val ptB : ℝ) - (p1Node01 n hn r.castSucc : ℝ)) = 1 / (3 * (n : ℝ)) ∧
    ((p1Node01 n hn r.succ : ℝ) - (supErrCounterCoeffs.phi1Val ptB : ℝ)) = 2 / (3 * (n : ℝ)) ∧
    r.castSucc.val = n - counterIdxB (k - 1) ∧ r.succ.val = n - counterIdxA (k - 1) := by
  intro n hn r ptA ptB
  have hlt_k := counterIdxB_lt_three_pow hkM hM
  have hlt_km1 := counterIdxB_lt_three_pow (by omega : k - 1 ≤ M - 1) hM
  have hba_k := (counterIdx_props k).2; have hba_km1 := (counterIdx_props (k - 1)).2
  obtain ⟨h3a, h3b⟩ := three_mul_counterIdx_step (k - 1)
  rw [show k - 1 + 1 = k by omega] at h3a h3b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrc : (p1Node01 n hn r.castSucc : ℝ) = ((n : ℝ) - counterIdxB (k - 1)) / n := by
    rw [coe_p1Node01, Fin.val_castSucc, Nat.cast_sub (by omega)]
  have hrs : (p1Node01 n hn r.succ : ℝ) = ((n : ℝ) - counterIdxA (k - 1)) / n := by
    rw [coe_p1Node01, Fin.val_succ, show r.val + 1 = n - counterIdxA (k - 1) by dsimp [r]; omega,
      Nat.cast_sub (by omega)]
  have hphiA : (supErrCounterCoeffs.phi1Val ptA : ℝ) =
      1 / 3 * (((n : ℝ) - counterIdxA k) / n) + 2 / 3 := by
    rw [AdmissibleCoeffs.coe_phi1Val, supErrCounterCoeffs_phi1, coe_p1Node01,
      Nat.cast_sub (by omega)]
  have hphiB : (supErrCounterCoeffs.phi1Val ptB : ℝ) =
      1 / 3 * (((n : ℝ) - counterIdxB k) / n) + 2 / 3 := by
    rw [AdmissibleCoeffs.coe_phi1Val, supErrCounterCoeffs_phi1, coe_p1Node01,
      Nat.cast_sub (by omega)]
  have h3aR : 3 * (counterIdxA (k - 1) : ℝ) + 1 = (counterIdxA k : ℝ) := by exact_mod_cast h3a
  have h3bR : 3 * (counterIdxB (k - 1) : ℝ) = (counterIdxB k : ℝ) + 1 := by exact_mod_cast h3b
  have hba_kR : (counterIdxB k : ℝ) = (counterIdxA k : ℝ) + 1 := by exact_mod_cast hba_k
  have d1 : (supErrCounterCoeffs.phi1Val ptA : ℝ) - (p1Node01 n hn r.castSucc : ℝ) =
      2 / (3 * (n : ℝ)) := by rw [hphiA, hrc]; field_simp [hn_pos.ne']; linarith
  have d2 : (p1Node01 n hn r.succ : ℝ) - (supErrCounterCoeffs.phi1Val ptA : ℝ) =
      1 / (3 * (n : ℝ)) := by rw [hrs, hphiA]; field_simp [hn_pos.ne']; linarith
  have d3 : (supErrCounterCoeffs.phi1Val ptB : ℝ) - (p1Node01 n hn r.castSucc : ℝ) =
      1 / (3 * (n : ℝ)) := by rw [hphiB, hrc]; field_simp [hn_pos.ne']; linarith
  have d4 : (p1Node01 n hn r.succ : ℝ) - (supErrCounterCoeffs.phi1Val ptB : ℝ) =
      2 / (3 * (n : ℝ)) := by rw [hrs, hphiB]; field_simp [hn_pos.ne']; linarith
  have h1n : 0 ≤ 1 / (3 * (n : ℝ)) := by positivity
  have h2n : 0 ≤ 2 / (3 * (n : ℝ)) := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith, d1, d2, d3, d4, rfl,
    by simp [r]; omega⟩

private lemma counter_iter_lower_bound {M : ℕ} (hM : 2 ≤ M) :
    let n : ℕ := 3 ^ M; let hn : 0 < n := pow_pos (by norm_num) M
    let e₀ : H01Icc := barrierPsi - p1Interp01 n hn barrierPsi
    ∀ (j k : ℕ) (_ : 1 ≤ j) (_ : j ≤ k) (hkM : k ≤ M - 1),
      (∏ t ∈ Finset.range j, (1 - (1 / 3 : ℝ) ^ (M - k + t))) *
          ((2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2) ≤
        ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ (p1Node01 n hn ⟨n - counterIdxA k, by
          have hlt := counterIdxB_lt_three_pow hkM hM; rw [(counterIdx_props k).2] at hlt; omega⟩) ∧
      (∏ t ∈ Finset.range j, (1 - (1 / 3 : ℝ) ^ (M - k + t))) *
          ((2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2) ≤
        ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ (p1Node01 n hn ⟨n - counterIdxB k, by
          have hlt := counterIdxB_lt_three_pow hkM hM; omega⟩) := by
  intro n hn e₀ j
  have hpow_nn : ∀ m y, 0 ≤ ((projOpT supErrCounterCoeffs n hn) ^ m) e₀ y := fun m y ↦ by
    simpa only [map_zero, H01Icc.zero_apply] using projOpT_pow_mono supErrCounterCoeffs n hn m
      (u := 0) (v := e₀) (fun z ↦ by rw [H01Icc.zero_apply, H01Icc.sub_apply, sub_nonneg]
                                     exact p1Interp01_barrierPsi_le n hn z) y
  have hstep_node : ∀ m (i : Fin (n + 1)),
      (p1Node01 n hn i : ℝ) * ((projOpT supErrCounterCoeffs n hn) ^ m) e₀
          (supErrCounterCoeffs.phi1Val (p1Node01 n hn i)) ≤
        ((projOpT supErrCounterCoeffs n hn) ^ (m + 1)) e₀ (p1Node01 n hn i) := fun m i ↦ by
    rw [show ((projOpT supErrCounterCoeffs n hn) ^ (m + 1)) e₀ =
        projOpT supErrCounterCoeffs n hn (((projOpT supErrCounterCoeffs n hn) ^ m) e₀) by
      rw [pow_succ']; rfl, projOpT_apply, p1Interp01_apply_node, opT_apply, supErrCounterCoeffs_phi]
    have h1phi := sub_nonneg.mpr (supErrCounterCoeffs.phi_le_one (p1Node01 n hn i))
    rw [supErrCounterCoeffs_phi] at h1phi
    linarith [mul_nonneg h1phi (hpow_nn m (supErrCounterCoeffs.phi2Val (p1Node01 n hn i)))]
  have hnode_ge : ∀ k ≤ M - 1, ∀ m ≤ counterIdxB k, ∀ hm_lt : n - m < n + 1,
      (1 - (1 / 3 : ℝ) ^ (M - k)) ≤ (p1Node01 n hn ⟨n - m, hm_lt⟩ : ℝ) := by
    intro k hkM m hm_le _
    have hlt := counterIdxB_lt_three_pow hkM hM; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [coe_p1Node01, Nat.cast_sub (by omega)]
    have h1 : (m : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hm_le.trans (counterIdxB_le_three_pow k)
    have hpow : (3 : ℝ) ^ k / (n : ℝ) = (1 / 3 : ℝ) ^ (M - k) := by
      have hn_eq : (n : ℝ) = (3 : ℝ) ^ (M - k) * (3 : ℝ) ^ k := by
        dsimp only [n]
        exact_mod_cast (by rw [← pow_add, show M - k + k = M by omega] :
          3 ^ M = 3 ^ (M - k) * 3 ^ k)
      rw [hn_eq, one_div_pow]; field_simp [pow_ne_zero k (by norm_num : (3 : ℝ) ≠ 0),
        pow_ne_zero (M - k) (by norm_num : (3 : ℝ) ≠ 0)]
    rw [show ((n : ℝ) - (m : ℝ)) / n = 1 - (m : ℝ) / n by field_simp [hn_pos.ne'], ← hpow]
    linarith [div_le_div_of_nonneg_right h1 hn_pos.le]
  induction j with
  | zero => intro _ h1; omega
  | succ j ih =>
    intro k hj_le hjk hkM
    obtain ⟨hxA1, hxA2, hxB1, hxB2, dA1, dA2, dB1, dB2, hrc, hrs⟩ :=
      counter_cell_bounds hM (by omega) hkM
    have hlt_k := counterIdxB_lt_three_pow hkM hM
    have hlt_km1 := counterIdxB_lt_three_pow (by omega : k - 1 ≤ M - 1) hM
    have h1bkm1 : 1 ≤ counterIdxB (k - 1) := by rw [(counterIdx_props (k - 1)).2]; omega
    set r : Fin n := ⟨n - counterIdxB (k - 1), by omega⟩
    have hrc_fin : r.castSucc = ⟨n - counterIdxB (k - 1), by omega⟩ := Fin.ext hrc
    have hrs_fin : r.succ = ⟨n - counterIdxA (k - 1), by
      rw [(counterIdx_props (k - 1)).2] at hlt_km1; omega⟩ := Fin.ext hrs
    have hptA_ge := hnode_ge k hkM (counterIdxA k) (by rw [(counterIdx_props k).2]; omega)
      (by omega)
    have hptB_ge := hnode_ge k hkM (counterIdxB k) le_rfl (by omega)
    rcases eq_or_lt_of_le hj_le with hj1 | hj_gt
    · have hj0 : j = 0 := by omega
      subst hj0
      have heA : e₀ (supErrCounterCoeffs.phi1Val (p1Node01 n hn ⟨n - counterIdxA k, by omega⟩)) =
          (2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2 := by
        change (barrierPsi - p1Interp01 n hn barrierPsi) _ = _
        rw [H01Icc.sub_apply, sub_p1Interp01_barrierPsi_eq_cell n hn r hxA1 hxA2, dA1, dA2]; ring
      have heB : e₀ (supErrCounterCoeffs.phi1Val (p1Node01 n hn ⟨n - counterIdxB k, by omega⟩)) =
          (2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2 := by
        change (barrierPsi - p1Interp01 n hn barrierPsi) _ = _
        rw [H01Icc.sub_apply, sub_p1Interp01_barrierPsi_eq_cell n hn r hxB1 hxB2, dB1, dB2]; ring
      simp only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, add_zero]
      exact ⟨(mul_le_mul_of_nonneg_right hptA_ge
          (by positivity : 0 ≤ (2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2)).trans
          (by rw [← heA]; exact hstep_node 0 _),
        (mul_le_mul_of_nonneg_right hptB_ge
          (by positivity : 0 ≤ (2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2)).trans
          (by rw [← heB]; exact hstep_node 0 _)⟩
    · have ih_km1 := ih (k - 1) (by omega) (by omega) (by omega)
      set L : ℝ := (∏ t ∈ Finset.range j, (1 - (1 / 3 : ℝ) ^ (M - (k - 1) + t))) *
        ((2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2)
      have hL_nn : 0 ≤ L := mul_nonneg (Finset.prod_nonneg fun t _ ↦ by
        linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (n := M - (k - 1) + t)])
        (by positivity)
      have hL_eq : (1 - (1 / 3 : ℝ) ^ (M - k)) * L =
          (∏ t ∈ Finset.range (j + 1), (1 - (1 / 3 : ℝ) ^ (M - k + t))) *
            ((2 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2) := by
        rw [Finset.prod_range_succ']
        have hprod_eq : (∏ t ∈ Finset.range j, (1 - (1 / 3 : ℝ) ^ (M - (k - 1) + t))) =
            ∏ t ∈ Finset.range j, (1 - (1 / 3 : ℝ) ^ (M - k + (t + 1))) :=
          Finset.prod_congr rfl fun t _ ↦ by rw [show M - (k - 1) + t = M - k + (t + 1) by omega]
        dsimp only [L]; rw [hprod_eq, add_zero]; ring
      have hpw_eq : p1Interp01 n hn (((projOpT supErrCounterCoeffs n hn) ^ j) e₀) =
          ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [show ((projOpT supErrCounterCoeffs n hn) ^ (m + 1)) e₀ = p1Interp01 n hn
            (opT supErrCounterCoeffs ((projOpT supErrCounterCoeffs n hn ^ m) e₀)) by
          rw [pow_succ']; rfl, p1Interp01_p1Interp01]
      have hcomb_ge : ∀ {z : Icc01} {c1 c2 : ℝ},
          (p1Node01 n hn r.castSucc : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (p1Node01 n hn r.succ : ℝ) →
          (z : ℝ) - (p1Node01 n hn r.castSucc : ℝ) = c1 / (3 * (n : ℝ)) →
          (p1Node01 n hn r.succ : ℝ) - (z : ℝ) = c2 / (3 * (n : ℝ)) →
          c1 + c2 = 3 → 0 ≤ c1 → 0 ≤ c2 → L ≤ ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ z := by
        intro z c1 c2 hz1 hz2 hc1 hc2 hc_sum hc1_nn hc2_nn
        rw [← hpw_eq, p1Interp01_eq_cell_formula n hn _ r hz1 hz2, hc1, hc2, hrc_fin, hrs_fin]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        set wA := ((projOpT supErrCounterCoeffs n hn) ^ j) e₀
          (p1Node01 n hn ⟨n - counterIdxA (k - 1), by
            rw [(counterIdx_props (k - 1)).2] at hlt_km1; omega⟩)
        set wB := ((projOpT supErrCounterCoeffs n hn) ^ j) e₀
          (p1Node01 n hn ⟨n - counterIdxB (k - 1), by omega⟩)
        rw [show (n : ℝ) * (c1 / (3 * (n : ℝ)) * wA + c2 / (3 * (n : ℝ)) * wB) =
          (c1 / 3) * wA + (c2 / 3) * wB by field_simp [hn0]]
        calc L = (c1 / 3) * L + (c2 / 3) * L := by
              rw [show (c1 / 3) * L + (c2 / 3) * L = ((c1 + c2) / 3) * L by ring, hc_sum]; norm_num
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ih_km1.1 (by positivity))
              (mul_le_mul_of_nonneg_left ih_km1.2 (by positivity))
      exact ⟨(by rw [← hL_eq]; exact (mul_le_mul hptA_ge
          (hcomb_ge hxA1 hxA2 dA1 dA2 (by norm_num) (by norm_num) (by norm_num)) hL_nn
          (p1Node01 n hn _).2.1).trans (hstep_node j ⟨n - counterIdxA k, by omega⟩)),
        (by rw [← hL_eq]; exact (mul_le_mul hptB_ge
          (hcomb_ge hxB1 hxB2 dB1 dB2 (by norm_num) (by norm_num) (by norm_num)) hL_nn
          (p1Node01 n hn _).2.1).trans (hstep_node j ⟨n - counterIdxB k, by omega⟩))⟩

/-- Logarithmic supremum-norm lower bound on `supErrCounterCoeffs` for `n = 3 ^ M` (`M ≥ 2`):
`((M - 1 : ℝ) / 9) * (1 / ((3 ^ M : ℕ) : ℝ)) ^ 2 ≤ ‖u - u_h‖_∞`. -/
theorem norm_exactSol_sub_collocSol_supErrCounterCoeffs_ge (M : ℕ) (hM : 2 ≤ M) :
    ((M - 1 : ℝ) / 9) * (1 / ((3 ^ M : ℕ) : ℝ)) ^ 2 ≤
      ‖(exactSol supErrCounterCoeffs contractConst_supErrCounterCoeffs_lt_one -
          collocSol supErrCounterCoeffs contractConst_supErrCounterCoeffs_lt_one
            (3 ^ M) (pow_pos (by norm_num) M)).toContinuousMap‖ := by
  let n : ℕ := 3 ^ M; have hn : 0 < n := pow_pos (by norm_num) M
  have hc := contractConst_supErrCounterCoeffs_lt_one
  have hk_lt := counterIdxB_lt_three_pow le_rfl hM
  have ha_le_b : counterIdxA (M - 1) ≤ counterIdxB (M - 1) := by
    rw [(counterIdx_props (M - 1)).2]; omega
  let x₀ : Icc01 := p1Node01 n hn ⟨n - counterIdxA (M - 1), by omega⟩
  let e₀ := exactSol supErrCounterCoeffs hc - p1Interp01 n hn (exactSol supErrCounterCoeffs hc)
  have he₀_eq : e₀ = barrierPsi - p1Interp01 n hn barrierPsi := by
    simp only [e₀, exactSol_supErrCounterCoeffs]
  have hpow_nn : ∀ j : ℕ, 0 ≤ ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ x₀ := fun j ↦ by
    simpa only [map_zero, H01Icc.zero_apply] using projOpT_pow_mono supErrCounterCoeffs n hn j
      (u := 0) (v := e₀) (fun z ↦ by
        rw [H01Icc.zero_apply, he₀_eq, H01Icc.sub_apply, sub_nonneg]
        exact p1Interp01_barrierPsi_le n hn z) x₀
  have hhas := hasSum_exactSol_sub_collocSol supErrCounterCoeffs hc n hn x₀
  have hterm_ge : ∀ j ∈ Finset.Icc 1 (M - 1),
      (1 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2 ≤ ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ x₀ := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have hlow := (counter_iter_lower_bound hM j (M - 1) hj.1 hj.2 le_rfl).1
    rw [← he₀_eq] at hlow
    exact (by ring : (1 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2 =
      (1 / 2) * ((2 / 9) * (1 / (n : ℝ)) ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_right (half_le_prod_counter M (M - 1) j (by omega))
        (by positivity)).trans hlow)
  have hfin_ge : ((M - 1 : ℝ) / 9) * (1 / (n : ℝ)) ^ 2 ≤
      ∑ j ∈ Finset.Icc 1 (M - 1), ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ x₀ := by
    have hcard : (Finset.Icc 1 (M - 1)).card = M - 1 := by simp [Nat.card_Icc]
    exact (by rw [hcard, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring :
      ((M - 1 : ℝ) / 9) * (1 / (n : ℝ)) ^ 2 =
        ((Finset.Icc 1 (M - 1)).card : ℝ) * ((1 / 9 : ℝ) * (1 / (n : ℝ)) ^ 2)).trans_le
      (by simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_ge)
  exact hfin_ge.trans (calc
    ∑ j ∈ Finset.Icc 1 (M - 1), ((projOpT supErrCounterCoeffs n hn) ^ j) e₀ x₀
        ≤ (exactSol supErrCounterCoeffs hc - collocSol supErrCounterCoeffs hc n hn) x₀ := by
          rw [← hhas.tsum_eq]; exact hhas.summable.sum_le_tsum _ fun j _ ↦ hpow_nn j
    _ ≤ |(exactSol supErrCounterCoeffs hc - collocSol supErrCounterCoeffs hc n hn) x₀| :=
        le_abs_self _
    _ ≤ ‖(exactSol supErrCounterCoeffs hc -
          collocSol supErrCounterCoeffs hc n hn).toContinuousMap‖ := by
        rw [← Real.norm_eq_abs, ← H01Icc.toContinuousMap_apply]
        exact ContinuousMap.norm_coe_le_norm _ x₀)

/-- Disproof of the unguarded `O(h^2)` supremum-norm convergence claim for general `u ∈ C^2[0, 1]`:
on `supErrCounterCoeffs` (whose exact solution is `barrierPsi ∈ C^∞[0, 1]`), no constant `C`
satisfies `‖u - u_h‖_∞ ≤ C / n^2` for all `n ≥ 1`. -/
theorem not_exists_sq_sup_bound_collocSol :
    ¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : n ≥ 1),
      ‖(exactSol supErrCounterCoeffs contractConst_supErrCounterCoeffs_lt_one -
          collocSol supErrCounterCoeffs
            contractConst_supErrCounterCoeffs_lt_one n hn).toContinuousMap‖
        ≤ C * (1 / (n : ℝ)) ^ 2 := by
  rintro ⟨C, hC⟩; obtain ⟨K, hK⟩ := exists_nat_gt (9 * C + 1); let M : ℕ := max K 2
  have hKM : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left K 2
  have hstep := (norm_exactSol_sub_collocSol_supErrCounterCoeffs_ge M (le_max_right K 2)).trans
    (hC (3 ^ M) (Nat.one_le_pow M 3 (by norm_num)))
  linarith [le_of_mul_le_mul_right hstep (by positivity : 0 < (1 / ((3 ^ M : ℕ) : ℝ)) ^ 2)]

/-! ### Sharp repaired supremum-norm convergence theorems -/

/-- Exact `O(n^{-2})` supremum-norm convergence when `barrierRate c = 0`:
`‖(exactSol c hc - collocSol c hc n hn).toContinuousMap‖ ≤ M / (8 * n^2)`. -/
theorem norm_exactSol_sub_collocSol_continuousMap_le_sq_of_barrierRate_zero
    (c : AdmissibleCoeffs) (hc : contractConst c < 1) (hbr : barrierRate c = 0)
    (n : ℕ) (hn : 0 < n) (hreg : ContDiffOn ℝ 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1))
    {M : ℝ} (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc (exactSol c hc)) x| ≤ M) :
    ‖(exactSol c hc - collocSol c hc n hn).toContinuousMap‖ ≤ M / (8 * (n : ℝ) ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [H01Icc.toContinuousMap_apply, Real.norm_eq_abs]
  let b : ℕ → ℝ := fun j ↦ if j = 0 then M / (8 * (n : ℝ) ^ 2) else 0
  have hb_has : HasSum b (M / (8 * (n : ℝ) ^ 2)) := hasSum_ite_eq 0 (M / (8 * (n : ℝ) ^ 2))
  refine (abs_exactSol_sub_collocSol_le_tsum c hc n hn hb_has.summable x fun j ↦ ?_).trans_eq
    hb_has.tsum_eq
  rcases j with _ | j
  · dsimp only [b]; rw [ite_eq_left rfl, pow_zero]
    change |(exactSol c hc - p1Interp01 n hn (exactSol c hc)) x| ≤ _
    rw [← Real.norm_eq_abs, ← H01Icc.toContinuousMap_apply]
    exact (ContinuousMap.norm_coe_le_norm _ x).trans
      (norm_sub_p1Interp01_continuousMap_le_sq n hn (exactSol c hc) hreg hbdd)
  · dsimp only [b]; rw [ite_eq_right (Nat.succ_ne_zero j)]
    have hpow := abs_projOpT_pow_sub_barrier_le c hc n hn (j + 1)
      (div_nonneg hM (Nat.cast_nonneg n))
      (fun y ↦ abs_sub_p1Interp01_le_mul_barrierPsi n hn (exactSol c hc) hreg hbdd y) x
    rwa [hbr, zero_pow (Nat.succ_ne_zero j), mul_zero, zero_mul] at hpow

/-- Sharp `O(n^{-2} log n)` supremum-norm convergence bound for general `u ∈ C^2[0, 1]` when
`0 < barrierRate c`:
`‖(u - u_h).toContinuousMap‖ ≤ (M / n^2) * (1 / 8 + 1 / (4 * (1 - r)) + log n / (-8 * log r))`. -/
theorem norm_exactSol_sub_collocSol_continuousMap_le_sq_log
    (c : AdmissibleCoeffs) (hc : contractConst c < 1) (hbr : 0 < barrierRate c)
    (n : ℕ) (hn : 0 < n) (hreg : ContDiffOn ℝ 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1))
    {M : ℝ} (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc (exactSol c hc)) x| ≤ M) :
    ‖(exactSol c hc - collocSol c hc n hn).toContinuousMap‖ ≤
      (M / (n : ℝ) ^ 2) * (1 / 8 + 1 / (4 * (1 - barrierRate c)) +
        Real.log (n : ℝ) / (-8 * Real.log (barrierRate c))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  set r : ℝ := barrierRate c; have hr_lt : r < 1 := barrierRate_lt_one c hc
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hbr hr_lt).ne
  have hneg_logr_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hbr hr_lt)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (add_nonneg (by positivity)
    (div_nonneg hlogn_nn (by linarith))))).mpr fun x ↦ ?_
  rw [H01Icc.toContinuousMap_apply, Real.norm_eq_abs]
  let K : ℕ := ⌊Real.log (n : ℝ) / (-Real.log r)⌋₊
  have hK_le : (K : ℝ) ≤ Real.log (n : ℝ) / (-Real.log r) :=
    Nat.floor_le (div_nonneg hlogn_nn hneg_logr_pos.le)
  have hrK1_le : r ^ (K + 1) ≤ 1 / (n : ℝ) := by
    have hlog_lt : Real.log (n : ℝ) < ((K + 1 : ℕ) : ℝ) * (-Real.log r) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hneg_logr_pos).mp (Nat.lt_floor_add_one _)
    calc r ^ (K + 1) = Real.exp (((K + 1 : ℕ) : ℝ) * Real.log r) := by
            rw [Real.exp_nat_mul, Real.exp_log hbr]
      _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  let e₀ := exactSol c hc - p1Interp01 n hn (exactSol c hc)
  let b : ℕ → ℝ := fun j ↦ if j ≤ K then M / (8 * (n : ℝ) ^ 2) else (M / (4 * (n : ℝ))) * r ^ j
  have hb_sum : Summable b := (summable_nat_add_iff (K + 1)).mp <| by
    rw [show (fun m : ℕ ↦ b (m + (K + 1))) = fun m ↦ (M / (4 * (n : ℝ))) * r ^ (m + (K + 1)) from
      funext fun m ↦ by dsimp only [b]; exact ite_eq_right (by omega)]
    exact (summable_nat_add_iff (K + 1)).mpr
      ((summable_geometric_of_lt_one hbr.le hr_lt).mul_left _)
  have htsum_bound := abs_exactSol_sub_collocSol_le_tsum c hc n hn hb_sum x fun j ↦ by
    dsimp only [b]; by_cases hj : j ≤ K
    · rw [ite_eq_left hj]
      exact (abs_projOpT_pow_apply_le c n hn j e₀ x).trans
        (norm_sub_p1Interp01_continuousMap_le_sq n hn (exactSol c hc) hreg hbdd)
    · rw [ite_eq_right hj]
      exact (abs_projOpT_pow_sub_barrier_le c hc n hn j (div_nonneg hM hn_pos.le)
        (fun y ↦ abs_sub_p1Interp01_le_mul_barrierPsi n hn (exactSol c hc) hreg hbdd y) x).trans_eq
        (by ring)
  have hhead_eq : ∑ j ∈ Finset.range (K + 1), b j = ((K : ℝ) + 1) * (M / (8 * (n : ℝ) ^ 2)) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ M / (8 * (n : ℝ) ^ 2)) fun j hj ↦ by
        dsimp only [b]; exact ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have htail_eq : ∑' m : ℕ, b (m + (K + 1)) = (M / (4 * (n : ℝ))) * r ^ (K + 1) * (1 - r)⁻¹ := by
    rw [show (fun m : ℕ ↦ b (m + (K + 1))) = fun m ↦ ((M / (4 * (n : ℝ))) * r ^ (K + 1)) * r ^ m
      from funext fun m ↦ by
        dsimp only [b]; rw [ite_eq_right (by omega), add_comm m (K + 1), pow_add]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one hbr.le hr_lt]
  have hhead_le : ((K : ℝ) + 1) * (M / (8 * (n : ℝ) ^ 2)) ≤
      (M / (n : ℝ) ^ 2) * (1 / 8 + Real.log (n : ℝ) / (-8 * Real.log r)) :=
    (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) + 1 ≤ Real.log (n : ℝ) / (-Real.log r) + 1)
      (by positivity)).trans_eq (by field_simp [hn_pos.ne', hlogr_ne]; ring)
  have htail_le : (M / (4 * (n : ℝ))) * r ^ (K + 1) * (1 - r)⁻¹ ≤
      (M / (n : ℝ) ^ 2) * (1 / (4 * (1 - r))) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrK1_le (by positivity))
      (inv_nonneg.mpr h1r_pos.le)).trans_eq (by field_simp [hn_pos.ne', h1r_pos.ne'])
  calc |(exactSol c hc - collocSol c hc n hn) x| ≤ ∑' j : ℕ, b j := htsum_bound
    _ = ∑ j ∈ Finset.range (K + 1), b j + ∑' m : ℕ, b (m + (K + 1)) :=
        (hb_sum.sum_add_tsum_nat_add (K + 1)).symm
    _ ≤ (M / (n : ℝ) ^ 2) * (1 / 8 + 1 / (4 * (1 - r)) + Real.log (n : ℝ) / (-8 * Real.log r)) :=
        by rw [hhead_eq, htail_eq]; linarith

/-- Pure `O(n^{-2})` supremum-norm convergence bound when `|u''(x)| ≤ M₂ x(1 - x)` on `(0, 1)`:
`‖(u - u_h).toContinuousMap‖ ≤ (M₂ / (4 * (1 - barrierRate c))) * (1 / n)^2`. -/
theorem norm_exactSol_sub_collocSol_continuousMap_le_sq_of_bound
    (c : AdmissibleCoeffs) (hc : contractConst c < 1) (n : ℕ) (hn : 0 < n)
    (hreg : ContDiffOn ℝ 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1)) {M₂ : ℝ}
    (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |iteratedDeriv 2 (extendIcc (exactSol c hc)) x| ≤ M₂ * (x * (1 - x))) :
    ‖(exactSol c hc - collocSol c hc n hn).toContinuousMap‖ ≤
      (M₂ / (4 * (1 - barrierRate c))) * (1 / (n : ℝ)) ^ 2 := by
  have hM₂ : 0 ≤ M₂ := by linarith [(abs_nonneg _).trans (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩)]
  have hbr0 := barrierRate_nonneg c; have hbr1 := barrierRate_lt_one c hc
  have h1br : 0 < 1 - barrierRate c := sub_pos.mpr hbr1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [H01Icc.toContinuousMap_apply, Real.norm_eq_abs]
  have hb_sum : Summable (fun j : ℕ ↦ ((M₂ / (n : ℝ) ^ 2) / 4) * (barrierRate c) ^ j) :=
    (summable_geometric_of_lt_one hbr0 hbr1).mul_left _
  refine (abs_exactSol_sub_collocSol_le_tsum c hc n hn hb_sum x fun j ↦ ?_).trans_eq ?_
  · exact (abs_projOpT_pow_sub_barrier_le c hc n hn j (by positivity) (fun y ↦
      abs_sub_p1Interp01_le_sq_mul_barrierPsi_of_bound n hn (exactSol c hc) hreg hbdd y) x).trans_eq
      (by ring)
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hbr0 hbr1]; field_simp [hn_pos.ne', h1br.ne']

/-- Pure `O(n^{-2})` supremum-norm convergence bound for `u ∈ C^3[0, 1]` satisfying `u''(0) = 0`,
`u''(1) = 0`, and `|u'''| ≤ M₃` on `(0, 1)`:
`‖(u - u_h).toContinuousMap‖ ≤ (M₃ / (2 * (1 - barrierRate c))) * (1 / n)^2`. -/
theorem norm_exactSol_sub_collocSol_continuousMap_le_sq_of_contDiffOn_three
    (c : AdmissibleCoeffs) (hc : contractConst c < 1) (n : ℕ) (hn : 0 < n)
    (hreg : ContDiffOn ℝ 3 (extendIcc (exactSol c hc)) (Set.Icc 0 1))
    (h0 : iteratedDerivWithin 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1) 0 = 0)
    (h1 : iteratedDerivWithin 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1) 1 = 0) {M₃ : ℝ}
    (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 3 (extendIcc (exactSol c hc)) x| ≤ M₃) :
    ‖(exactSol c hc - collocSol c hc n hn).toContinuousMap‖ ≤
      (M₃ / (2 * (1 - barrierRate c))) * (1 / (n : ℝ)) ^ 2 := by
  have h2 := abs_iteratedDeriv_two_le_of_contDiffOn_three (exactSol c hc) hreg h0 h1 hbdd
  have h1br : (1 - barrierRate c) ≠ 0 := (sub_pos.mpr (barrierRate_lt_one c hc)).ne'
  refine (norm_exactSol_sub_collocSol_continuousMap_le_sq_of_bound c hc n hn
    (hreg.of_le (by norm_num)) h2).trans_eq ?_
  field_simp [h1br]; ring

end Papers.arxiv_2411_01862
