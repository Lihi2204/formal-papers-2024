module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_03338.Defs
public import Papers.arxiv_2407_03338.LagrangeMass

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic BFD Scheme and Discontinuous Galerkin Equivalence (`arXiv:2407.03338v1`)

Periodic two-point block finite difference (BFD) Taylor consistency, smooth weak heat identity,
Baumann–Oden and penalized nodal $P_1$ discontinuous Galerkin (DG) equivalence and 8-parameter
uniqueness, interface operator $\Theta_{j-1/2}$, Sylvester congruence diagonalization, and global
periodic energy stability for *Error Inhibiting Methods for Finite Elements* (`arXiv:2407.03338v1`).

## Main declarations
* **Section 2.1**: `bfdNodeStencil`, `bfdPeriodicProj`, `bfdPeriodicMatrix_mulVec_periodic`,
  `bfdNodeStencil_pow_eq_iteratedDeriv`, `bfdNodeStencil_pow_five`, `bfdNodeStencil_pow_six`,
  `iteratedDeriv_two_sub_bfdNodeStencil_leading_isBigO`,
  `iteratedDeriv_two_sub_bfdNodeStencil_isBigO`.
* **Section 2.2 (DG equivalence)**: `smooth_heat_cell_weak_identity`, `dgLinearFlux`,
  `dgPenalizedSpatialForm`, `dgPenalizedSpatialForm_smooth_jumps_vanish`,
  `dgBaumannOden_weakForm_iff`, `dgPenalized_bfd_coeff_unique`, `dgPenalized_weakForm_bfd_iff`.
* **Section 2.2 (Sylvester stability)**: `thetaPeriodic`, `thetaPeriodicMatrix`,
  `thetaPeriodic_bfd_eq_quadForm`, `thetaPeriodicTruncMatrix`, `thetaPeriodicDiagMatrix`,
  `thetaPeriodicCongrMatrix`, `thetaPeriodicCongr_eq`, `neg_thetaPeriodicTruncMatrix_posDef`,
  `dotProduct_thetaPeriodicMatrix_mulVec_nonpos`,
  `dotProduct_bfdPeriodicMass_bfdPeriodicMatrix_eq_sum_theta`,
  `isMatrixSemibounded_bfdPeriodicMatrix`, `isSemiboundedOp_bfdPeriodicMatrix`.

## Source correspondence & errata
* `16_05_2024.tex` (`arXiv:2407.03338v1`): §2.1 (lines 640–673) and
  §2.2 (lines 689–1060). Source discrepancies: None.
-/

public section
noncomputable section
open Filter Set Matrix
open scoped Topology

namespace Papers.arxiv_2407_03338

/-! ### 1. Periodic Two-Point BFD Stencil & Third-Order Taylor Consistency -/

/-- Pointwise 6-point BFD stencil operator on `w : ℝ → ℝ` at `x` (`s = 0` left, `s = 1` right). -/
def bfdNodeStencil (h c : ℝ) (s : Fin 2) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if s = 0 then (1 / (3 * h ^ 2)) * ((-w (x - h) + 16 * w (x - h / 2) - 30 * w x +
    16 * w (x + h / 2) - w (x + h)) + c * (w (x - h) - 5 * w (x - h / 2) + 10 * w x -
      10 * w (x + h / 2) + 5 * w (x + h) - w (x + 3 * h / 2)))
  else (1 / (3 * h ^ 2)) * ((-w (x - h) + 16 * w (x - h / 2) - 30 * w x + 16 * w (x + h / 2) -
    w (x + h)) + c * (-w (x - 3 * h / 2) + 5 * w (x - h) - 10 * w (x - h / 2) + 10 * w x -
      5 * w (x + h / 2) + w (x + h)))

/-- Nodal sampling projection of `w : ℝ → ℝ` onto the `2N`-point periodic BFD grid. -/
def bfdPeriodicProj (N : ℕ) (h : ℝ) (w : ℝ → ℝ) : ZMod N × Fin 2 → ℝ :=
  fun p ↦ w (bfdBlockNode h p.1.val p.2)
@[simp, grind =] theorem bfdPeriodicProj_apply (N : ℕ) (h : ℝ) (w : ℝ → ℝ) (p : ZMod N × Fin 2) :
    bfdPeriodicProj N h w p = w (bfdBlockNode h p.1.val p.2) := by rfl

private lemma periodic_bfdBlockNode_pred {N : ℕ} [NeZero N] {w : ℝ → ℝ}
    (hw : Function.Periodic w (2 * Real.pi)) (j : ZMod N) (r : Fin 2) :
    w (bfdBlockNode (bfdStep N) (j - 1).val r) =
      w (bfdBlockNode (bfdStep N) j.val r - bfdStep N) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := by rw [← ZMod.natCast_zmod_val j, hj, Nat.cast_zero]
    subst hj0; have hneg1 : (-1 : ZMod N) = ((N - 1 : ℕ) : ZMod N) :=
      (eq_neg_of_add_eq_zero_left (by
        rw [Nat.cast_sub hN_pos, ZMod.natCast_self, Nat.cast_one, sub_add_cancel])).symm
    have hval : (-1 : ZMod N).val = N - 1 := by
      rw [hneg1, ZMod.val_natCast_of_lt (Nat.sub_lt hN_pos Nat.one_pos)]
    have hshift : bfdBlockNode (bfdStep N) (0 - 1 : ZMod N).val r =
        (bfdBlockNode (bfdStep N) (0 : ZMod N).val r - bfdStep N) + 2 * Real.pi := by
      rw [zero_sub, hval, ZMod.val_zero]; simp only [bfdBlockNode_def, bfdCellCenter_def,
        Nat.cast_sub hN_pos, Nat.cast_one, Nat.cast_zero]; linarith [bfdStep_mul_natCast N]
    rw [hshift, hw]
  · have hj_pos : 1 ≤ j.val := Nat.pos_of_ne_zero hj
    have hcast : ((j.val - 1 : ℕ) : ZMod N) = j - 1 := by
      rw [Nat.cast_sub hj_pos, ZMod.natCast_zmod_val, Nat.cast_one]
    congr 1; rw [← hcast, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt j))]
    simp only [bfdBlockNode_def, bfdCellCenter_def, Nat.cast_sub hj_pos, Nat.cast_one]; ring

private lemma periodic_bfdBlockNode_succ {N : ℕ} [NeZero N] {w : ℝ → ℝ}
    (hw : Function.Periodic w (2 * Real.pi)) (j : ZMod N) (r : Fin 2) :
    w (bfdBlockNode (bfdStep N) (j + 1).val r) =
      w (bfdBlockNode (bfdStep N) j.val r + bfdStep N) := by
  by_cases hj : j.val + 1 < N
  · have hcast : ((j.val + 1 : ℕ) : ZMod N) = j + 1 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    congr 1; rw [← hcast, ZMod.val_natCast_of_lt hj, bfdBlockNode_def, bfdBlockNode_def,
      bfdCellCenter_succ]; ring
  · have hj_eq : j.val + 1 = N := Nat.le_antisymm (Nat.succ_le_of_lt (ZMod.val_lt j)) (not_lt.mp hj)
    have hj1 : j + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val j, ← Nat.cast_one, ← Nat.cast_add, hj_eq, ZMod.natCast_self]
    have hmul' : bfdStep N * (j.val : ℝ) + bfdStep N = 2 * Real.pi := by
      have hjr : (j.val : ℝ) + 1 = N := by exact_mod_cast hj_eq
      rw [show bfdStep N * (j.val : ℝ) + bfdStep N = bfdStep N * ((j.val : ℝ) + 1) by ring,
        hjr, bfdStep_mul_natCast]
    have hshift : bfdBlockNode (bfdStep N) j.val r + bfdStep N =
        bfdBlockNode (bfdStep N) 0 r + 2 * Real.pi := by
      simp only [bfdBlockNode_def, bfdCellCenter_def, Nat.cast_zero]; linarith [hmul']
    rw [hj1, ZMod.val_zero, hshift, hw]

/-- On `2π`-periodic `w`, `bfdPeriodicMatrix` on `bfdPeriodicProj` equals `bfdNodeStencil`. -/
theorem bfdPeriodicMatrix_mulVec_periodic {N : ℕ} [NeZero N] {w : ℝ → ℝ}
    (hw : Function.Periodic w (2 * Real.pi)) (c : ℝ) (j : ZMod N) (s : Fin 2) :
    (bfdPeriodicMatrix N (bfdStep N) c *ᵥ bfdPeriodicProj N (bfdStep N) w) (j, s) =
      bfdNodeStencil (bfdStep N) c s w (bfdBlockNode (bfdStep N) j.val s) := by
  rw [bfdPeriodicMatrix_mulVec]; fin_cases s
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      bfdPeriodicProj_apply, periodic_bfdBlockNode_pred hw, periodic_bfdBlockNode_succ hw,
      bfdBlockA_zero_zero, bfdBlockA_zero_one, bfdBlockB_zero_zero, bfdBlockB_zero_one,
      bfdBlockC_zero_zero, bfdBlockC_zero_one, bfdNodeStencil, ↓reduceIte, bfdBlockNode_zero,
      bfdBlockNode_one]; set h := bfdStep N
    rw [show bfdCellCenter h j.val + h / 4 - h = bfdCellCenter h j.val - h / 4 - h / 2 by ring,
      show bfdCellCenter h j.val + h / 4 + h = bfdCellCenter h j.val - h / 4 + 3 * h / 2 by ring,
      show bfdCellCenter h j.val + h / 4 = bfdCellCenter h j.val - h / 4 + h / 2 by ring]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      bfdPeriodicProj_apply, periodic_bfdBlockNode_pred hw, periodic_bfdBlockNode_succ hw,
      bfdBlockA_one_zero, bfdBlockA_one_one, bfdBlockB_one_zero, bfdBlockB_one_one,
      bfdBlockC_one_zero, bfdBlockC_one_one, bfdNodeStencil, one_ne_zero, ↓reduceIte,
      bfdBlockNode_zero, bfdBlockNode_one]; set h := bfdStep N
    rw [show bfdCellCenter h j.val - h / 4 - h = bfdCellCenter h j.val + h / 4 - 3 * h / 2 by ring,
      show bfdCellCenter h j.val - h / 4 + h = bfdCellCenter h j.val + h / 4 + h / 2 by ring,
      show bfdCellCenter h j.val - h / 4 = bfdCellCenter h j.val + h / 4 - h / 2 by ring]; ring

/-- Polynomial exactness of `bfdNodeStencil` on all monomials `x ↦ x ^ d` of degree `d ≤ 4`. -/
theorem bfdNodeStencil_pow_eq_iteratedDeriv {d : ℕ} (hd : d ≤ 4) {h : ℝ} (hh : h ≠ 0) (c : ℝ)
    (s : Fin 2) (x : ℝ) :
    bfdNodeStencil h c s (fun t : ℝ ↦ t ^ d) x = iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) x := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
    fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, bfdNodeStencil, ↓reduceIte,
      one_ne_zero, iteratedDeriv_pow, Nat.descFactorial] <;> field_simp [hh] <;> ring

/-- Evaluation of `bfdNodeStencil` on `x ↦ x ^ 5`, exhibiting `(-1)^s (c / 96) w^{(5)} h^3`. -/
theorem bfdNodeStencil_pow_five {h : ℝ} (hh : h ≠ 0) (c : ℝ) (s : Fin 2) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 5) x - bfdNodeStencil h c s (fun t : ℝ ↦ t ^ 5) x =
      (-1 : ℝ) ^ s.val * (c / 96) * iteratedDeriv 5 (fun t : ℝ ↦ t ^ 5) x * h ^ 3 := by
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, bfdNodeStencil, ↓reduceIte,
    one_ne_zero, iteratedDeriv_pow, Nat.descFactorial] <;> field_simp [hh] <;> ring
/-- Evaluation of `bfdNodeStencil` on `x ↦ x ^ 6`, exhibiting `-(1/1440 + c/384) w^{(6)} h^4`. -/
theorem bfdNodeStencil_pow_six {h : ℝ} (hh : h ≠ 0) (c : ℝ) (s : Fin 2) (x : ℝ) :
    bfdNodeStencil h c s (fun t : ℝ ↦ t ^ 6) x - iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) x +
        (-1 : ℝ) ^ s.val * (c / 96) * iteratedDeriv 5 (fun t : ℝ ↦ t ^ 6) x * h ^ 3 =
      -(1 / 1440 + c / 384) * iteratedDeriv 6 (fun t : ℝ ↦ t ^ 6) x * h ^ 4 := by
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, bfdNodeStencil, ↓reduceIte,
    one_ne_zero, iteratedDeriv_pow, Nat.descFactorial] <;> field_simp [hh] <;> ring
private lemma eval_shift_taylor5_isBigO {w : ℝ → ℝ} (hw : ContDiff ℝ 6 w) (x κ : ℝ) :
    (fun h : ℝ ↦ w (x + κ * h) - ∑ r ∈ Finset.range 6,
      ((r.factorial : ℝ)⁻¹ * iteratedDeriv r w x) * (κ * h) ^ r) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
  have htay_O : (fun y : ℝ ↦ w y - taylorWithinEval w 5 univ x y) =O[𝓝 x] fun y ↦ (y - x) ^ 6 := by
    refine ((taylor_isLittleO_univ (x₀ := x) (n := 6) (hw : ContDiff ℝ ((5 : ℕ) + 1) w)).isBigO.add
      ((Asymptotics.isBigO_refl _ _).const_mul_left
        (((6 : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv 6 w x))).congr_left fun y ↦ ?_
    rw [show (6 : ℕ) = 5 + 1 from rfl, taylorWithinEval_succ, iteratedDerivWithin_univ,
      smul_eq_mul]; ring
  have htend : Tendsto (fun h : ℝ ↦ x + κ * h) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun h : ℝ ↦ x + κ * h).tendsto' 0 x (by ring)
  have hpow : (fun h : ℝ ↦ (x + κ * h - x) ^ 6) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
    rw [show (fun h : ℝ ↦ (x + κ * h - x) ^ 6) = fun h ↦ κ ^ 6 * h ^ 6 by
      ext; rw [add_sub_cancel_left, mul_pow]]; exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun h ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]; congr 1; exact Finset.sum_congr rfl
    fun r _ ↦ by rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring
/-- Leading error `w''(x) - bfdNodeStencil h c s w x - (-1)^s (c/96) w^{(5)} h^3 = O(h^4)`. -/
theorem iteratedDeriv_two_sub_bfdNodeStencil_leading_isBigO {w : ℝ → ℝ} (hw : ContDiff ℝ 6 w)
    (c : ℝ) (s : Fin 2) (x : ℝ) :
    (fun h : ℝ ↦ iteratedDeriv 2 w x - bfdNodeStencil h c s w x -
      (-1 : ℝ) ^ s.val * (c / 96) * iteratedDeriv 5 w x * h ^ 3) =O[𝓝[≠] 0] fun h ↦ h ^ 4 := by
  let T : ℝ → ℝ → ℝ := fun κ h ↦
    ∑ r ∈ Finset.range 6, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r w x) * (κ * h) ^ r
  let R : ℝ → ℝ → ℝ := fun κ h ↦ w (x + κ * h) - T κ h
  have hR : ∀ κ : ℝ, R κ =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := eval_shift_taylor5_isBigO hw x
  have hexpand : ∀ κ h : ℝ, T κ h = iteratedDeriv 0 w x + iteratedDeriv 1 w x * (κ * h) +
      (1 / 2) * iteratedDeriv 2 w x * (κ * h) ^ 2 + (1 / 6) * iteratedDeriv 3 w x * (κ * h) ^ 3 +
      (1 / 24) * iteratedDeriv 4 w x * (κ * h) ^ 4 +
      (1 / 120) * iteratedDeriv 5 w x * (κ * h) ^ 5 := fun κ h ↦ by
    simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; ring
  have hw_eq : ∀ κ h : ℝ, w (x + κ * h) = T κ h + R κ h := fun κ h ↦ (add_sub_cancel _ _).symm
  have h6 : ∀ a0 a1 a2 a3 a4 a5 k0 k1 k2 k3 k4 k5 : ℝ, (fun h : ℝ ↦
      -((a0 * R k0 h + a1 * R k1 h + a2 * R k2 h + a3 * R k3 h + a4 * R k4 h + a5 * R k5 h) / 3))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := fun a0 a1 a2 a3 a4 a5 k0 k1 k2 k3 k4 k5 ↦
    (((((((hR k0).const_mul_left a0).add ((hR k1).const_mul_left a1)).add
      ((hR k2).const_mul_left a2)).add ((hR k3).const_mul_left a3)).add
      ((hR k4).const_mul_left a4)).add ((hR k5).const_mul_left a5)).const_mul_left (-1 / 3)
      |>.congr_left fun _ ↦ by ring
  fin_cases s
  · refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ (h ^ 2)⁻¹) (𝓝[≠] 0)).mul
      ((h6 (-1 + c) (16 - 5 * c) (-30 + 10 * c) (16 - 10 * c) (-1 + 5 * c) (-c)
        (-1) (-1 / 2) 0 (1 / 2) 1 (3 / 2)).mono nhdsWithin_le_nhds)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [Fin.zero_eta, Fin.isValue, bfdNodeStencil, ↓reduceIte]
      rw [show x - h = x + (-1) * h by ring, show x - h / 2 = x + (-1 / 2) * h by ring,
        show x + h / 2 = x + (1 / 2) * h by ring, show x + 3 * h / 2 = x + (3 / 2) * h by ring,
        show w (x + h) = T 1 h + R 1 h by simpa using hw_eq 1 h, hw_eq (-1) h, hw_eq (-1 / 2) h,
        hw_eq (1 / 2) h, hw_eq (3 / 2) h, show w x = T 0 h + R 0 h by simpa using hw_eq 0 h]
      simp only [hexpand]; field_simp [hh]; ring
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]
  · refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ (h ^ 2)⁻¹) (𝓝[≠] 0)).mul
      ((h6 (-c) (-1 + 5 * c) (16 - 10 * c) (-30 + 10 * c) (16 - 5 * c) (-1 + c)
        (-3 / 2) (-1) (-1 / 2) 0 (1 / 2) 1).mono nhdsWithin_le_nhds)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [Fin.mk_one, Fin.isValue, bfdNodeStencil, one_ne_zero, ↓reduceIte]
      rw [show x - 3 * h / 2 = x + (-3 / 2) * h by ring, show x - h = x + (-1) * h by ring,
        show x - h / 2 = x + (-1 / 2) * h by ring, show x + h / 2 = x + (1 / 2) * h by ring,
        show w (x + h) = T 1 h + R 1 h by simpa using hw_eq 1 h, hw_eq (-3 / 2) h, hw_eq (-1) h,
        hw_eq (-1 / 2) h, hw_eq (1 / 2) h, show w x = T 0 h + R 0 h by simpa using hw_eq 0 h]
      simp only [hexpand]; field_simp [hh]; ring
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]
/-- Third-order Taylor consistency `w''(x) - bfdNodeStencil h c s w x = O(h^3)` for `C^6` `w`. -/
theorem iteratedDeriv_two_sub_bfdNodeStencil_isBigO {w : ℝ → ℝ} (hw : ContDiff ℝ 6 w) (c : ℝ)
    (s : Fin 2) (x : ℝ) :
    (fun h : ℝ ↦ iteratedDeriv 2 w x - bfdNodeStencil h c s w x) =O[𝓝[≠] 0] fun h ↦ h ^ 3 := by
  have hlead := iteratedDeriv_two_sub_bfdNodeStencil_leading_isBigO hw c s x
  have h4_le_3 : (fun h : ℝ ↦ h ^ 4) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, one_mul, abs_pow] at hh ⊢
    rw [show |h| ^ 4 = |h| * |h| ^ 3 by ring]; exact mul_le_of_le_one_left (by positivity) hh.le
  exact ((hlead.trans h4_le_3).add ((Asymptotics.isBigO_refl _ _).const_mul_left _)).congr_left
    fun _ ↦ sub_add_cancel _ _

/-! ### 2. Smooth Weak Form, Baumann–Oden DG, Penalized `P_1` DG Equivalence & Uniqueness -/

/-- Cell integration-by-parts weak identity for smooth solutions of `u_t = u_{xx}` on `I_j`. -/
theorem smooth_heat_cell_weak_identity {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {x_j h t : ℝ}
    (hu : ContDiff ℝ 2 (fun ξ ↦ u ξ t)) (hv : ContDiff ℝ 1 v)
    (hpde : ∀ x ∈ uIcc (x_j - h / 2) (x_j + h / 2),
      deriv (fun τ ↦ u x τ) t = iteratedDeriv 2 (fun ξ ↦ u ξ t) x) :
    (∫ x in (x_j - h / 2)..(x_j + h / 2), deriv (fun τ ↦ u x τ) t * v x) +
      (∫ x in (x_j - h / 2)..(x_j + h / 2), deriv (fun ξ ↦ u ξ t) x * deriv v x) -
      deriv (fun ξ ↦ u ξ t) (x_j + h / 2) * v (x_j + h / 2) +
      deriv (fun ξ ↦ u ξ t) (x_j - h / 2) * v (x_j - h / 2) = 0 := by
  let w : ℝ → ℝ := fun ξ ↦ u ξ t
  have hw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp (hu : ContDiff ℝ (1 + 1) w)).2.2
  obtain ⟨hdw', hcw''⟩ := contDiff_one_iff_deriv.mp hw1
  obtain ⟨hdv, hcv'⟩ := contDiff_one_iff_deriv.mp hv
  have hcongr : (∫ x in (x_j - h / 2)..(x_j + h / 2), deriv (fun τ ↦ u x τ) t * v x) =
      ∫ x in (x_j - h / 2)..(x_j + h / 2), deriv (deriv w) x * v x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [hpde x hx, iteratedDeriv_succ, iteratedDeriv_one]
  have hint1 : IntervalIntegrable (fun x ↦ deriv (deriv w) x * v x)
      MeasureTheory.volume (x_j - h / 2) (x_j + h / 2) :=
    (hcw''.mul hv.continuous).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x ↦ deriv w x * deriv v x)
      MeasureTheory.volume (x_j - h / 2) (x_j + h / 2) :=
    (hw1.continuous.mul hcv').intervalIntegrable _ _
  have hftc : (∫ x in (x_j - h / 2)..(x_j + h / 2),
      (deriv (deriv w) x * v x + deriv w x * deriv v x)) =
      deriv w (x_j + h / 2) * v (x_j + h / 2) - deriv w (x_j - h / 2) * v (x_j - h / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hdw' x).hasDerivAt.mul (hdv x).hasDerivAt) (hint1.add hint2)
  rw [hcongr, ← intervalIntegral.integral_add hint1 hint2, hftc]; ring
/-- Weighted two-sided derivative numerical flux `γ u_x^- + (1 - γ) u_x^+`. -/
def dgLinearFlux (γ d_minus d_plus : ℝ) : ℝ := γ * d_minus + (1 - γ) * d_plus
@[simp, grind =] theorem dgLinearFlux_self (γ d : ℝ) : dgLinearFlux γ d d = d := by
  simp only [dgLinearFlux]; ring

/-- General penalized `P_1` DG spatial weak form on cell `I_j = [x_j - h / 2, x_j + h / 2]`. -/
def dgPenalizedSpatialForm (x_j h α β C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ : ℝ)
    (u_prev u_curr u_next v_loc : Fin 2 → ℝ) : ℝ :=
  let xL := x_j - h / 2; let xR := x_j + h / 2
  let fP := dgCellInterp (x_j - h) h u_prev; let fC := dgCellInterp x_j h u_curr
  let fN := dgCellInterp (x_j + h) h u_next; let fV := dgCellInterp x_j h v_loc;
  -(∫ x in xL..xR, deriv fC x * deriv fV x) +
    dgLinearFlux α (deriv fC xR) (deriv fN xR) * fV xR -
    dgLinearFlux β (deriv fP xL) (deriv fC xL) * fV xL +
    ((C₁ / h) * (fN xR - fC xR) + C₂ * (deriv fN xR - deriv fC xR)) * fV xR -
    ((D₁ / h) * (fC xL - fP xL) + D₂ * (deriv fC xL - deriv fP xL)) * fV xL +
    (E₁ * (fN xR - fC xR) + h * E₂ * (deriv fN xR - deriv fC xR)) * deriv fV xR -
    (F₁ * (fC xL - fP xL) + h * F₂ * (deriv fC xL - deriv fP xL)) * deriv fV xL

/-- Smooth-jump cancellation when traces and derivatives match across `x_j ∓ h / 2`. -/
theorem dgPenalizedSpatialForm_smooth_jumps_vanish (x_j h α β C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ : ℝ)
    {u_prev u_curr u_next : Fin 2 → ℝ} (v_loc : Fin 2 → ℝ)
    (hu_l : dgCellInterp (x_j - h) h u_prev (x_j - h / 2) = dgCellInterp x_j h u_curr (x_j - h / 2))
    (hux_l : deriv (dgCellInterp (x_j - h) h u_prev) (x_j - h / 2) =
      deriv (dgCellInterp x_j h u_curr) (x_j - h / 2))
    (hu_r : dgCellInterp (x_j + h) h u_next (x_j + h / 2) = dgCellInterp x_j h u_curr (x_j + h / 2))
    (hux_r : deriv (dgCellInterp (x_j + h) h u_next) (x_j + h / 2) =
      deriv (dgCellInterp x_j h u_curr) (x_j + h / 2)) :
    dgPenalizedSpatialForm x_j h α β C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ u_prev u_curr u_next v_loc =
      -(∫ x in (x_j - h / 2)..(x_j + h / 2),
          deriv (dgCellInterp x_j h u_curr) x * deriv (dgCellInterp x_j h v_loc) x) +
        deriv (dgCellInterp x_j h u_curr) (x_j + h / 2) * dgCellInterp x_j h v_loc (x_j + h / 2) -
        deriv (dgCellInterp x_j h u_curr) (x_j - h / 2) *
          dgCellInterp x_j h v_loc (x_j - h / 2) := by
  simp only [dgPenalizedSpatialForm, hu_l, hux_l, hu_r, hux_r, sub_self, mul_zero, add_zero,
    zero_mul, sub_zero, dgLinearFlux_self]

/-- Classical Baumann–Oden DG left `2 × 2` stencil block `(1 / (4 h^2)) * [[7, -1], [1, -7]]`. -/
def dgBaumannOdenBlockA (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (4 * h ^ 2)) • Matrix.of ![![7, -1], ![1, -7]]
/-- Classical Baumann–Oden DG diagonal `2 × 2` block `(1 / (2 h^2)) * [[-12, 12], [12, -12]]`. -/
def dgBaumannOdenBlockB (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * h ^ 2)) • Matrix.of ![![-12, 12], ![12, -12]]
/-- Classical Baumann–Oden DG right `2 × 2` stencil block `(1 / (4 h^2)) * [[-7, 1], [-1, 7]]`. -/
def dgBaumannOdenBlockC (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (4 * h ^ 2)) • Matrix.of ![![-7, 1], ![-1, 7]]
/-- Classical Baumann–Oden DG spatial weak form (`α = β = 1 / 2`, `E₁ = 1 / 2`, `F₁ = -1 / 2`). -/
def dgBaumannOdenSpatialForm (x_j h : ℝ) (u_prev u_curr u_next v_loc : Fin 2 → ℝ) : ℝ :=
  dgPenalizedSpatialForm x_j h (1 / 2) (1 / 2) 0 0 0 0 (1 / 2) 0 (-1 / 2) 0
    u_prev u_curr u_next v_loc
private lemma dotProduct_bfdCellMass_symm (h : ℝ) (ut v_loc : Fin 2 → ℝ) :
    ut ⬝ᵥ (bfdCellMass h *ᵥ v_loc) = v_loc ⬝ᵥ (bfdCellMass h *ᵥ ut) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, bfdCellMass_transpose, dotProduct_comm]

/-- Equivalence of the classical Baumann–Oden `P_1` DG weak form with its nodal block system. -/
theorem dgBaumannOden_weakForm_iff {h : ℝ} (hh : h ≠ 0) (x_j : ℝ)
    (ut_curr u_prev u_curr u_next : Fin 2 → ℝ) :
    (∀ v_loc : Fin 2 → ℝ, (∫ x in (x_j - h / 2)..(x_j + h / 2),
        dgCellInterp x_j h ut_curr x * dgCellInterp x_j h v_loc x) =
      dgBaumannOdenSpatialForm x_j h u_prev u_curr u_next v_loc) ↔
      ut_curr = dgBaumannOdenBlockA h *ᵥ u_prev + dgBaumannOdenBlockB h *ᵥ u_curr +
        dgBaumannOdenBlockC h *ᵥ u_next := by
  let w : Fin 2 → ℝ := bfdCellMass h *ᵥ (dgBaumannOdenBlockA h *ᵥ u_prev +
    dgBaumannOdenBlockB h *ᵥ u_curr + dgBaumannOdenBlockC h *ᵥ u_next)
  have hrhs : ∀ v_loc : Fin 2 → ℝ,
      dgBaumannOdenSpatialForm x_j h u_prev u_curr u_next v_loc = v_loc ⬝ᵥ w := fun v_loc ↦ by
    simp only [dgBaumannOdenSpatialForm, dgPenalizedSpatialForm, dgCellInterp_left hh,
      dgCellInterp_right hh, dgCellInterp_shifted_left hh, dgCellInterp_shifted_right hh,
      deriv_dgCellInterp, intervalIntegral.integral_const, dgLinearFlux, w, dotProduct, mulVec,
      Fin.sum_univ_two, Fin.isValue, Pi.add_apply, bfdCellMass_zero_zero, bfdCellMass_zero_one,
      bfdCellMass_one_zero, bfdCellMass_one_one, dgBaumannOdenBlockA, dgBaumannOdenBlockB,
      dgBaumannOdenBlockC, Matrix.smul_apply, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one, smul_eq_mul]; field_simp [hh]; ring
  simp_rw [intervalIntegral_dgCellInterp_mul, dotProduct_bfdCellMass_symm h ut_curr, hrhs]
  rw [forall_dotProduct_bfdCellMass_eq_iff hh, mulVec_mulVec, bfdCellMassInv_mul_bfdCellMass hh,
    one_mulVec]

/-- Penalty parameter `C₁ = 7 / 3` matching the two-point BFD scheme. -/
def bfdDgCoeffC1 : ℝ := 7 / 3
/-- Penalty parameter `C₂ = α - 1 / 2` matching the two-point BFD scheme. -/
def bfdDgCoeffC2 (α : ℝ) : ℝ := α - 1 / 2
/-- Penalty parameter `D₁ = 7 / 3` matching the two-point BFD scheme. -/
def bfdDgCoeffD1 : ℝ := 7 / 3
/-- Penalty parameter `D₂ = β - 1 / 2` matching the two-point BFD scheme. -/
def bfdDgCoeffD2 (β : ℝ) : ℝ := β - 1 / 2
/-- Penalty parameter `E₁ = -(8 c + 5) / 18` matching the two-point BFD scheme. -/
def bfdDgCoeffE1 (c : ℝ) : ℝ := -(8 * c + 5) / 18
/-- Penalty parameter `E₂ = -(c + 1) / 18` matching the two-point BFD scheme. -/
def bfdDgCoeffE2 (c : ℝ) : ℝ := -(c + 1) / 18
/-- Penalty parameter `F₁ = (8 c + 5) / 18` matching the two-point BFD scheme. -/
def bfdDgCoeffF1 (c : ℝ) : ℝ := (8 * c + 5) / 18
/-- Penalty parameter `F₂ = -(c + 1) / 18` matching the two-point BFD scheme. -/
def bfdDgCoeffF2 (c : ℝ) : ℝ := -(c + 1) / 18
private lemma dgPenalizedSpatialForm_bfd_eq_dotProduct {h : ℝ} (hh : h ≠ 0)
    (x_j α β c : ℝ) (u_prev u_curr u_next v_loc : Fin 2 → ℝ) :
    dgPenalizedSpatialForm x_j h α β bfdDgCoeffC1 (bfdDgCoeffC2 α) bfdDgCoeffD1 (bfdDgCoeffD2 β)
        (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c) (bfdDgCoeffF2 c)
        u_prev u_curr u_next v_loc = v_loc ⬝ᵥ (bfdCellMass h *ᵥ
        (bfdBlockA h c *ᵥ u_prev + bfdBlockB h c *ᵥ u_curr + bfdBlockC h c *ᵥ u_next)) := by
  simp only [dgPenalizedSpatialForm, dgCellInterp_left hh, dgCellInterp_right hh,
    dgCellInterp_shifted_left hh, dgCellInterp_shifted_right hh, deriv_dgCellInterp,
    intervalIntegral.integral_const, smul_eq_mul, dgLinearFlux, bfdDgCoeffC1, bfdDgCoeffC2,
    bfdDgCoeffD1, bfdDgCoeffD2, bfdDgCoeffE1, bfdDgCoeffE2, bfdDgCoeffF1, bfdDgCoeffF2,
    dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, Pi.add_apply, bfdCellMass_zero_zero,
    bfdCellMass_zero_one, bfdCellMass_one_zero, bfdCellMass_one_one, bfdBlockA_zero_zero,
    bfdBlockA_zero_one, bfdBlockA_one_zero, bfdBlockA_one_one, bfdBlockB_zero_zero,
    bfdBlockB_zero_one, bfdBlockB_one_zero, bfdBlockB_one_one, bfdBlockC_zero_zero,
    bfdBlockC_zero_one, bfdBlockC_one_zero, bfdBlockC_one_one]; field_simp [hh]; ring

/-- Existence and uniqueness of `(C₁, C₂, D₁, D₂, E₁, E₂, F₁, F₂)` matching the BFD stencil. -/
theorem dgPenalized_bfd_coeff_unique {h : ℝ} (hh : h ≠ 0) (x_j α β c C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ : ℝ) :
    (∀ u_prev u_curr u_next v_loc : Fin 2 → ℝ, (∫ x in (x_j - h / 2)..(x_j + h / 2),
        dgCellInterp x_j h
          (bfdBlockA h c *ᵥ u_prev + bfdBlockB h c *ᵥ u_curr + bfdBlockC h c *ᵥ u_next) x *
          dgCellInterp x_j h v_loc x) =
      dgPenalizedSpatialForm x_j h α β C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ u_prev u_curr u_next v_loc) ↔
      (C₁, C₂, D₁, D₂, E₁, E₂, F₁, F₂) = (bfdDgCoeffC1, bfdDgCoeffC2 α, bfdDgCoeffD1,
        bfdDgCoeffD2 β, bfdDgCoeffE1 c, bfdDgCoeffE2 c, bfdDgCoeffF1 c, bfdDgCoeffF2 c) := by
  constructor
  · intro hall
    have eval_eq : ∀ a0 a1 d0 d1 v0 v1 : ℝ,
        ((C₁ - bfdDgCoeffC1) * (3 * d0 - d1) / 2 + (C₂ - bfdDgCoeffC2 α) * 2 * (d1 - d0)) *
          (3 * v1 - v0) / 2 +
        ((D₁ - bfdDgCoeffD1) * (3 * a1 - a0) / 2 + (D₂ - bfdDgCoeffD2 β) * 2 * (a1 - a0)) *
          (3 * v0 - v1) / 2 +
        ((E₁ - bfdDgCoeffE1 c) * (3 * d0 - d1) / 2 + (E₂ - bfdDgCoeffE2 c) * 2 * (d1 - d0)) *
          2 * (v1 - v0) +
        ((F₁ - bfdDgCoeffF1 c) * (3 * a1 - a0) / 2 + (F₂ - bfdDgCoeffF2 c) * 2 * (a1 - a0)) *
          2 * (v1 - v0) = 0 := fun a0 a1 d0 d1 v0 v1 ↦ by
      trans h * (dgPenalizedSpatialForm x_j h α β C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂
          ![a0, a1] ![0, 0] ![d0, d1] ![v0, v1] -
        dgPenalizedSpatialForm x_j h α β bfdDgCoeffC1 (bfdDgCoeffC2 α) bfdDgCoeffD1
          (bfdDgCoeffD2 β) (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c) (bfdDgCoeffF2 c)
          ![a0, a1] ![0, 0] ![d0, d1] ![v0, v1])
      · simp only [dgPenalizedSpatialForm, dgCellInterp_left hh, dgCellInterp_right hh,
          dgCellInterp_shifted_left hh, dgCellInterp_shifted_right hh, deriv_dgCellInterp,
          intervalIntegral.integral_const, smul_eq_mul, dgLinearFlux,
          cons_val_zero, cons_val_one, cons_val_fin_one]; field_simp [hh]; ring
      · rw [← hall, intervalIntegral_dgCellInterp_mul, dotProduct_bfdCellMass_symm,
          dgPenalizedSpatialForm_bfd_eq_dotProduct hh, sub_self, mul_zero]
    have hC1 := eval_eq 0 0 1 1 1 1; have hC2 := eval_eq 0 0 1 3 1 1
    have hE1 := eval_eq 0 0 1 1 3 1; have hE2 := eval_eq 0 0 1 3 3 1
    have hD1 := eval_eq 1 1 0 0 1 1; have hD2 := eval_eq 3 1 0 0 1 1
    have hF1 := eval_eq 1 1 0 0 1 3; have hF2 := eval_eq 3 1 0 0 1 3
    simp only [Prod.mk.injEq]; exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · rintro htuple u_prev u_curr u_next v_loc; simp only [Prod.mk.injEq] at htuple
    rcases htuple with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [intervalIntegral_dgCellInterp_mul, dotProduct_bfdCellMass_symm,
      dgPenalizedSpatialForm_bfd_eq_dotProduct hh]

/-- Equivalence of the penalized `P_1` DG weak form with the periodic two-point BFD scheme. -/
theorem dgPenalized_weakForm_bfd_iff {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (α β c : ℝ) (ut : Fin 2 → ℝ) (u : ZMod N × Fin 2 → ℝ) (j : ZMod N) :
    (∀ v_loc : Fin 2 → ℝ, (∫ x in (bfdCellCenter h j.val - h / 2)..(bfdCellCenter h j.val + h / 2),
        dgCellInterp (bfdCellCenter h j.val) h ut x *
          dgCellInterp (bfdCellCenter h j.val) h v_loc x) =
      dgPenalizedSpatialForm (bfdCellCenter h j.val) h α β bfdDgCoeffC1 (bfdDgCoeffC2 α)
        bfdDgCoeffD1 (bfdDgCoeffD2 β) (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c)
        (bfdDgCoeffF2 c) (fun r ↦ u (j - 1, r)) (fun r ↦ u (j, r)) (fun r ↦ u (j + 1, r)) v_loc) ↔
      ut = fun s ↦ (bfdPeriodicMatrix N h c *ᵥ u) (j, s) := by
  have hq : (fun s ↦ (bfdPeriodicMatrix N h c *ᵥ u) (j, s)) =
      bfdBlockA h c *ᵥ (fun r ↦ u (j - 1, r)) + bfdBlockB h c *ᵥ (fun r ↦ u (j, r)) +
        bfdBlockC h c *ᵥ (fun r ↦ u (j + 1, r)) := funext (bfdPeriodicMatrix_mulVec h c u j)
  simp_rw [intervalIntegral_dgCellInterp_mul, dotProduct_bfdCellMass_symm h ut,
    dgPenalizedSpatialForm_bfd_eq_dotProduct hh, ← hq]
  rw [forall_dotProduct_bfdCellMass_eq_iff hh, mulVec_mulVec, bfdCellMassInv_mul_bfdCellMass hh,
    one_mulVec]

/-! ### 3. Interface Operator `Θ_{j-1/2}`, Sylvester Congruence & Periodic Stability -/

/-- Interface energy quadratic functional `Θ_{j - 1/2}` at `x_{j - 1/2} = x_j - h / 2`. -/
def thetaPeriodic (x_j h α β C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  let xL := x_j - h / 2
  let fP := dgCellInterp (x_j - h) h ![x 0, x 1]; let fC := dgCellInterp x_j h ![x 2, x 3];
  dgLinearFlux α (deriv fP xL) (deriv fC xL) * fP xL -
    dgLinearFlux β (deriv fP xL) (deriv fC xL) * fC xL +
    ((C₁ / h) * (fC xL - fP xL) + C₂ * (deriv fC xL - deriv fP xL)) * fP xL -
    ((D₁ / h) * (fC xL - fP xL) + D₂ * (deriv fC xL - deriv fP xL)) * fC xL +
    (E₁ * (fC xL - fP xL) + h * E₂ * (deriv fC xL - deriv fP xL)) * deriv fP xL -
    (F₁ * (fC xL - fP xL) + h * F₂ * (deriv fC xL - deriv fP xL)) * deriv fC xL -
    (1 / 2) * (∫ ξ in (x_j - 3 * h / 2)..xL, (deriv fP ξ) ^ 2) -
    (1 / 2) * (∫ ξ in xL..(x_j + h / 2), (deriv fC ξ) ^ 2)

/-- Symmetric `4 × 4` quadratic-form matrix `M` associated with `thetaPeriodic`. -/
def thetaPeriodicMatrix (h c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (12 * h)) • Matrix.of ![![8 * c - 19, (71 - 40 * c) / 3, 8 * c - 5, (1 - 8 * c) / 3],
    ![(71 - 40 * c) / 3, (56 * c - 169) / 3, (113 - 40 * c) / 3, 8 * c - 5],
    ![8 * c - 5, (113 - 40 * c) / 3, (56 * c - 169) / 3, (71 - 40 * c) / 3],
    ![(1 - 8 * c) / 3, 8 * c - 5, (71 - 40 * c) / 3, 8 * c - 19]]
@[simp, grind =] theorem thetaPeriodicMatrix_transpose (h c : ℝ) :
    (thetaPeriodicMatrix h c).transpose = thetaPeriodicMatrix h c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thetaPeriodicMatrix]

/-- Under BFD penalties, `thetaPeriodic` is independent of `x_j, α, β` and equals `xᵀ M x`. -/
theorem thetaPeriodic_bfd_eq_quadForm {h : ℝ} (hh : h ≠ 0) (x_j α β c : ℝ) (x : Fin 4 → ℝ) :
    thetaPeriodic x_j h α β bfdDgCoeffC1 (bfdDgCoeffC2 α) bfdDgCoeffD1 (bfdDgCoeffD2 β)
        (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c) (bfdDgCoeffF2 c) x =
      x ⬝ᵥ (thetaPeriodicMatrix h c *ᵥ x) := by
  simp only [thetaPeriodic, dgCellInterp_left hh, dgCellInterp_shifted_right hh,
    deriv_dgCellInterp, intervalIntegral.integral_const, dgLinearFlux, bfdDgCoeffC1,
    bfdDgCoeffC2, bfdDgCoeffD1, bfdDgCoeffD2, bfdDgCoeffE1, bfdDgCoeffE2, bfdDgCoeffF1,
    bfdDgCoeffF2, dotProduct, mulVec, Fin.sum_univ_four, Fin.isValue, thetaPeriodicMatrix,
    Matrix.smul_apply, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
    head_cons, tail_cons, cons_val_fin_one, smul_eq_mul]; field_simp [hh]; ring

/-- Nullspace property of `thetaPeriodicMatrix`: constant vectors lie in the kernel (`M 1 = 0`). -/
@[simp, grind =] theorem thetaPeriodicMatrix_mulVec_one (h c : ℝ) :
    thetaPeriodicMatrix h c *ᵥ 1 = 0 := by
  ext i; rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
    rfl | rfl | rfl | rfl <;> simp only [Fin.isValue, mulVec, dotProduct, Fin.sum_univ_four,
      Pi.one_apply, Pi.zero_apply, thetaPeriodicMatrix, Matrix.smul_apply, Matrix.of_apply,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, head_cons, tail_cons,
      smul_eq_mul] <;> ring
/-- Linear dependency of the fourth row and column of `thetaPeriodicMatrix` on the first three. -/
theorem thetaPeriodicMatrix_row_col_three (h c : ℝ) (j : Fin 4) :
    thetaPeriodicMatrix h c 3 j =
      -(thetaPeriodicMatrix h c 0 j + thetaPeriodicMatrix h c 1 j + thetaPeriodicMatrix h c 2 j) ∧
    thetaPeriodicMatrix h c j 3 = -(thetaPeriodicMatrix h c j 0 +
      thetaPeriodicMatrix h c j 1 + thetaPeriodicMatrix h c j 2) := by
  rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, thetaPeriodicMatrix, Matrix.smul_apply, Matrix.of_apply, cons_val_zero,
      cons_val_one, cons_val_two, cons_val_three, head_cons, tail_cons, smul_eq_mul] <;>
    constructor <;> ring
/-- Singularity of `thetaPeriodicMatrix`: `det (thetaPeriodicMatrix h c) = 0`. -/
@[simp, grind =] theorem thetaPeriodicMatrix_det (h c : ℝ) : (thetaPeriodicMatrix h c).det = 0 := by
  by_contra hdet; have h10 : thetaPeriodicMatrix h c *ᵥ 1 = thetaPeriodicMatrix h c *ᵥ 0 := by simp
  exact one_ne_zero (congr_fun (mulVec_injective_of_det_ne_zero hdet h10) 0)

/-- Truncated `3 × 3` top-left principal submatrix `M'` of `thetaPeriodicMatrix`. -/
def thetaPeriodicTruncMatrix (h c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (12 * h)) • Matrix.of ![![8 * c - 19, (71 - 40 * c) / 3, 8 * c - 5],
    ![(71 - 40 * c) / 3, (56 * c - 169) / 3, (113 - 40 * c) / 3],
    ![8 * c - 5, (113 - 40 * c) / 3, (56 * c - 169) / 3]]
@[simp, grind =] theorem thetaPeriodicTruncMatrix_transpose (h c : ℝ) :
    (thetaPeriodicTruncMatrix h c).transpose = thetaPeriodicTruncMatrix h c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thetaPeriodicTruncMatrix]
/-- Diagonal `3 × 3` Sylvester-congruent matrix `D` associated with `thetaPeriodicTruncMatrix`. -/
def thetaPeriodicDiagMatrix (h c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (12 * h)) • Matrix.of ![![8 * c - 19, 0, 0],
    ![0, -(16 / 9) * (8 * c - 19) * (2 * c * (8 * c + 49) - 287), 0],
    ![0, 0, (16384 / 243) * (19 - 8 * c) ^ 4 * (2 * c - 7) *
      (2 * c * (2 * c + 7) - 35) * (2 * c * (8 * c + 49) - 287)]]
/-- Explicit polynomial lower-triangular `3 × 3` congruence matrix `S` (`S * M' * Sᵀ = D`). -/
def thetaPeriodicCongrMatrix (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a00 := 8 * c - 19; let a01 := (71 - 40 * c) / 3; let a02 := 8 * c - 5
  let b11 := -(16 / 9) * (8 * c - 19) * (2 * c * (8 * c + 49) - 287)
  let b12 := (896 / 3) * (8 * c - 19) * (c - 2)
  Matrix.of ![![1, 0, 0], ![-a01, a00, 0], ![b12 * a01 - b11 * a02, -b12 * a00, b11 * a00]]
/-- Exact Sylvester congruence identity `S * M' * Sᵀ = D` for all `h, c : ℝ`. -/
theorem thetaPeriodicCongr_eq (h c : ℝ) :
    thetaPeriodicCongrMatrix c * thetaPeriodicTruncMatrix h c *
      (thetaPeriodicCongrMatrix c).transpose = thetaPeriodicDiagMatrix h c := by
  ext i j; rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [Fin.isValue, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three,
      thetaPeriodicCongrMatrix, thetaPeriodicTruncMatrix, thetaPeriodicDiagMatrix,
      Matrix.smul_apply, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons, smul_eq_mul] <;> ring

private lemma theta_poly_factors_neg {c : ℝ} (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    8 * c - 19 < 0 ∧ 2 * c * (8 * c + 49) - 287 < 0 ∧
      2 * c - 7 < 0 ∧ 2 * c * (2 * c + 7) - 35 < 0 := by
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  exact ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩
private lemma thetaPeriodicCongrMatrix_det_neg {c : ℝ} (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    (thetaPeriodicCongrMatrix c).det < 0 := by
  have hdet : (thetaPeriodicCongrMatrix c).det =
      -(16 / 9) * (8 * c - 19) ^ 3 * (2 * c * (8 * c + 49) - 287) := by
    rw [det_fin_three]; simp only [thetaPeriodicCongrMatrix, Matrix.of_apply, cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons]; ring
  obtain ⟨hf1, hf2, -, -⟩ := theta_poly_factors_neg hc_lo hc_hi
  have hcube : (8 * c - 19) ^ 3 < 0 := by nlinarith [sq_pos_of_neg hf1]
  rw [hdet]; nlinarith
/-- Invertibility (`IsUnit` determinant) of `thetaPeriodicCongrMatrix c` for all `c ∈ [-1, 1]`. -/
theorem isUnit_det_thetaPeriodicCongrMatrix {c : ℝ} (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    IsUnit (thetaPeriodicCongrMatrix c).det :=
  isUnit_iff_ne_zero.mpr (thetaPeriodicCongrMatrix_det_neg hc_lo hc_hi).ne
/-- Negativity of each diagonal entry of `thetaPeriodicDiagMatrix h c` (`0 < h`, `c ∈ [-1, 1]`). -/
theorem thetaPeriodicDiagMatrix_diag_neg {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1)
    (i : Fin 3) : thetaPeriodicDiagMatrix h c i i < 0 := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := theta_poly_factors_neg hc_lo hc_hi
  have hscale : 0 < 1 / (12 * h) := by positivity
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [Fin.isValue, thetaPeriodicDiagMatrix, Matrix.smul_apply, Matrix.of_apply,
      cons_val_zero, smul_eq_mul]; exact mul_neg_of_pos_of_neg hscale hf1
  · simp only [Fin.isValue, thetaPeriodicDiagMatrix, Matrix.smul_apply, Matrix.of_apply,
      cons_val_one, cons_val_zero, smul_eq_mul]; exact mul_neg_of_pos_of_neg hscale (by nlinarith)
  · simp only [Fin.isValue, thetaPeriodicDiagMatrix, Matrix.smul_apply, Matrix.of_apply,
      cons_val_two, head_cons, tail_cons, smul_eq_mul]
    have hp4 : 0 < (16384 / 243) * (19 - 8 * c) ^ 4 := by
      have : 0 < 19 - 8 * c := by linarith
      positivity
    have hp234 : (2 * c - 7) * (2 * c * (2 * c + 7) - 35) * (2 * c * (8 * c + 49) - 287) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hf3 hf4) hf2
    rw [show (16384 / 243) * (19 - 8 * c) ^ 4 * (2 * c - 7) *
        (2 * c * (2 * c + 7) - 35) * (2 * c * (8 * c + 49) - 287) =
      ((16384 / 243) * (19 - 8 * c) ^ 4) *
        ((2 * c - 7) * (2 * c * (2 * c + 7) - 35) * (2 * c * (8 * c + 49) - 287)) by ring]
    exact mul_neg_of_pos_of_neg hscale (mul_neg_of_pos_of_neg hp4 hp234)
private lemma neg_thetaPeriodicDiagMatrix_posDef {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c)
    (hc_hi : c ≤ 1) : (-thetaPeriodicDiagMatrix h c).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [thetaPeriodicDiagMatrix]) fun y hy ↦ ?_
  have hquad : star y ⬝ᵥ ((-thetaPeriodicDiagMatrix h c) *ᵥ y) =
      ∑ i : Fin 3, (-thetaPeriodicDiagMatrix h c i i) * (y i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Fin.isValue, Matrix.neg_apply,
      thetaPeriodicDiagMatrix, Matrix.smul_apply, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, smul_eq_mul]; ring
  obtain ⟨i₀, hyi⟩ : ∃ i : Fin 3, y i ≠ 0 := by by_contra! hall; exact hy (funext hall)
  rw [hquad]; exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (neg_pos.mpr (thetaPeriodicDiagMatrix_diag_neg hh hc_lo hc_hi i)).le
      (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos
      (neg_pos.mpr (thetaPeriodicDiagMatrix_diag_neg hh hc_lo hc_hi i₀)) (sq_pos_of_ne_zero hyi)⟩
/-- Sylvester-inertia strict negative definiteness `(-thetaPeriodicTruncMatrix h c).PosDef`. -/
theorem neg_thetaPeriodicTruncMatrix_posDef {h c : ℝ} (hh : 0 < h)
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) : (-thetaPeriodicTruncMatrix h c).PosDef := by
  set S := thetaPeriodicCongrMatrix c
  have hSS : S⁻¹ * S = 1 := nonsing_inv_mul S (isUnit_det_thetaPeriodicCongrMatrix hc_lo hc_hi)
  have hSST : S.transpose * (S⁻¹).transpose = 1 := by rw [← transpose_mul, hSS, transpose_one]
  have hcongr : -thetaPeriodicTruncMatrix h c = S⁻¹ * (-thetaPeriodicDiagMatrix h c) * (S⁻¹)ᴴ := by
    calc
      -thetaPeriodicTruncMatrix h c =
          (S⁻¹ * S) * (-thetaPeriodicTruncMatrix h c) * (S.transpose * (S⁻¹).transpose) := by
        rw [hSS, hSST, one_mul, mul_one]
      _ = S⁻¹ * (-(S * thetaPeriodicTruncMatrix h c * S.transpose)) * (S⁻¹)ᴴ := by
        simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_assoc]
      _ = S⁻¹ * (-thetaPeriodicDiagMatrix h c) * (S⁻¹)ᴴ := by rw [thetaPeriodicCongr_eq]
  rw [hcongr]
  refine (neg_thetaPeriodicDiagMatrix_posDef hh hc_lo hc_hi).mul_mul_conjTranspose_same
    fun u v huv ↦ ?_
  simpa only [vecMul_vecMul, hSS, vecMul_one] using congr_arg (· ᵥ* S) huv
private lemma dotProduct_thetaPeriodicMatrix_eq_trunc (h c : ℝ) (x : Fin 4 → ℝ) :
    x ⬝ᵥ (thetaPeriodicMatrix h c *ᵥ x) = ![x 0 - x 3, x 1 - x 3, x 2 - x 3] ⬝ᵥ
      (thetaPeriodicTruncMatrix h c *ᵥ ![x 0 - x 3, x 1 - x 3, x 2 - x 3]) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue,
    thetaPeriodicMatrix, thetaPeriodicTruncMatrix, Matrix.smul_apply, Matrix.of_apply,
    cons_val_zero, cons_val_one, cons_val_two, cons_val_three, head_cons, tail_cons,
    smul_eq_mul]; ring
/-- Negative semidefiniteness of `thetaPeriodicMatrix h c` for `0 < h` and `c ∈ [-1, 1]`. -/
theorem dotProduct_thetaPeriodicMatrix_mulVec_nonpos {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c)
    (hc_hi : c ≤ 1) (x : Fin 4 → ℝ) : x ⬝ᵥ (thetaPeriodicMatrix h c *ᵥ x) ≤ 0 := by
  rw [dotProduct_thetaPeriodicMatrix_eq_trunc]
  have hnn :=
    (neg_thetaPeriodicTruncMatrix_posDef hh hc_lo hc_hi).posSemidef.dotProduct_mulVec_nonneg
      ![x 0 - x 3, x 1 - x 3, x 2 - x 3]
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at hnn; linarith

/-- Global periodic DG energy identity: the `bfdPeriodicMass`-weighted quadratic form of
`bfdPeriodicMatrix` equals the sum over all `N` interfaces of `thetaPeriodic`. -/
theorem dotProduct_bfdPeriodicMass_bfdPeriodicMatrix_eq_sum_theta {N : ℕ} [NeZero N]
    {h : ℝ} (hh : h ≠ 0) (α β c : ℝ) (u : ZMod N × Fin 2 → ℝ) :
    u ⬝ᵥ (bfdPeriodicMass N h *ᵥ (bfdPeriodicMatrix N h c *ᵥ u)) =
      ∑ j : ZMod N, thetaPeriodic (bfdCellCenter h j.val) h α β bfdDgCoeffC1 (bfdDgCoeffC2 α)
        bfdDgCoeffD1 (bfdDgCoeffD2 β) (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c)
        (bfdDgCoeffF2 c) ![u (j - 1, 0), u (j - 1, 1), u (j, 0), u (j, 1)] := by
  rw [bfdPeriodicMass_dotProduct_mulVec]
  have hcell : ∀ j : ZMod N,
      (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (fun s ↦ (bfdPeriodicMatrix N h c *ᵥ u) (j, s))) =
        (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockA h c *ᵥ (fun r ↦ u (j - 1, r)))) +
        (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockB h c *ᵥ (fun r ↦ u (j, r)))) +
        (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockC h c *ᵥ (fun r ↦ u (j + 1, r)))) :=
    fun j ↦ by rw [funext (bfdPeriodicMatrix_mulVec h c u j), mulVec_add, mulVec_add,
      dotProduct_add, dotProduct_add]
  simp_rw [hcell, Finset.sum_add_distrib, thetaPeriodic_bfd_eq_quadForm hh]
  let qPrev : (Fin 2 → ℝ) → ℝ := fun a ↦ (1 / (12 * h)) * ((8 * c - 19) * (a 0) ^ 2 +
    (2 * (71 - 40 * c) / 3) * a 0 * a 1 + ((56 * c - 169) / 3) * (a 1) ^ 2)
  let qCurr : (Fin 2 → ℝ) → ℝ := fun b ↦ (1 / (12 * h)) * (((56 * c - 169) / 3) * (b 0) ^ 2 +
    (2 * (71 - 40 * c) / 3) * b 0 * b 1 + (8 * c - 19) * (b 1) ^ 2)
  let qMix : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun a b ↦
    a ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockC h c *ᵥ b)) + b ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockA h c *ᵥ a))
  have htheta_split : ∀ j : ZMod N, ![u (j - 1, 0), u (j - 1, 1), u (j, 0), u (j, 1)] ⬝ᵥ
        (thetaPeriodicMatrix h c *ᵥ ![u (j - 1, 0), u (j - 1, 1), u (j, 0), u (j, 1)]) =
      qPrev (fun r ↦ u (j - 1, r)) + qMix (fun r ↦ u (j - 1, r)) (fun r ↦ u (j, r)) +
        qCurr (fun r ↦ u (j, r)) := fun j ↦ by
    simp only [qPrev, qCurr, qMix, dotProduct, mulVec, Fin.sum_univ_four, Fin.sum_univ_two,
      Fin.isValue, thetaPeriodicMatrix, bfdCellMass_zero_zero, bfdCellMass_zero_one,
      bfdCellMass_one_zero, bfdCellMass_one_one, bfdBlockA_zero_zero, bfdBlockA_zero_one,
      bfdBlockA_one_zero, bfdBlockA_one_one, bfdBlockC_zero_zero, bfdBlockC_zero_one,
      bfdBlockC_one_zero, bfdBlockC_one_one, Matrix.smul_apply, Matrix.of_apply, cons_val_zero,
      cons_val_one, cons_val_two, cons_val_three, head_cons, tail_cons, smul_eq_mul]
    field_simp [hh]; ring
  simp_rw [htheta_split, Finset.sum_add_distrib]
  have hshift_prev : (∑ j : ZMod N, qPrev (fun r ↦ u (j - 1, r))) =
      ∑ j : ZMod N, qPrev (fun r ↦ u (j, r)) :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun _ ↦ rfl
  have hshift_C : (∑ j : ZMod N,
      (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockC h c *ᵥ (fun r ↦ u (j + 1, r))))) =
      ∑ j : ZMod N,
        (fun r ↦ u (j - 1, r)) ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockC h c *ᵥ (fun r ↦ u (j, r)))) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ ↦ by simp [sub_eq_add_neg, add_assoc]
  have hdiag_sum : ∀ j : ZMod N, qPrev (fun r ↦ u (j, r)) + qCurr (fun r ↦ u (j, r)) =
      (fun r ↦ u (j, r)) ⬝ᵥ (bfdCellMass h *ᵥ (bfdBlockB h c *ᵥ (fun r ↦ u (j, r)))) := fun j ↦ by
    simp only [qPrev, qCurr, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue,
      bfdCellMass_zero_zero, bfdCellMass_zero_one, bfdCellMass_one_zero, bfdCellMass_one_one,
      bfdBlockB_zero_zero, bfdBlockB_zero_one, bfdBlockB_one_zero, bfdBlockB_one_one]
    field_simp [hh]; ring
  rw [hshift_prev, hshift_C]; simp only [qMix, Finset.sum_add_distrib]
  simp_rw [← hdiag_sum, Finset.sum_add_distrib]; ring
/-- Global periodic DG dissipativity (`0 < h`, `c ∈ [-1, 1]`). -/
theorem dotProduct_bfdPeriodicMass_bfdPeriodicMatrix_nonpos {N : ℕ} [NeZero N]
    {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) (u : ZMod N × Fin 2 → ℝ) :
    u ⬝ᵥ (bfdPeriodicMass N h *ᵥ (bfdPeriodicMatrix N h c *ᵥ u)) ≤ 0 := by
  rw [dotProduct_bfdPeriodicMass_bfdPeriodicMatrix_eq_sum_theta hh.ne' (1 / 2) (1 / 2) c u]
  exact Finset.sum_nonpos fun j _ ↦ (thetaPeriodic_bfd_eq_quadForm hh.ne' _ _ _ _ _) ▸
    dotProduct_thetaPeriodicMatrix_mulVec_nonpos hh hc_lo hc_hi _
/-- Matrix-level `bfdPeriodicMass`-semiboundedness (`α = 0`) of `bfdPeriodicMatrix N h c`. -/
theorem isMatrixSemibounded_bfdPeriodicMatrix (N : ℕ) [NeZero N]
    {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    IsMatrixSemibounded (bfdPeriodicMass N h) (bfdPeriodicMatrix N h c) 0 :=
  (isMatrixSemibounded_iff _ _ _).mpr fun v ↦ by
    simpa using dotProduct_bfdPeriodicMass_bfdPeriodicMatrix_nonpos hh hc_lo hc_hi v
/-- Semiboundedness (`α = 0`) of `(bfdPeriodicMatrix N h c).toLin'` in `bfdPeriodicMass`. -/
theorem isSemiboundedOp_bfdPeriodicMatrix (N : ℕ) [NeZero N]
    {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    @IsSemiboundedOp (ZMod N × Fin 2 → ℝ)
      ((bfdPeriodicMass N h).toNormedAddCommGroup (bfdPeriodicMass_posDef N hh))
      ((bfdPeriodicMass N h).toInnerProductSpace (bfdPeriodicMass_posDef N hh).posSemidef)
      (bfdPeriodicMatrix N h c).toLin' 0 :=
  (isSemiboundedOp_toLin'_ofMatrix_iff (bfdPeriodicMass_posDef N hh) _ _).mpr
    (isMatrixSemibounded_bfdPeriodicMatrix N hh hc_lo hc_hi)

/-- Intended-domain non-vacuity check at `N = 4` and optimal 5th-order `c = -4 / 13 ∈ [-1, 1]`. -/
theorem bfd_periodic_optimal_nonvacuity :
    0 < bfdStep 4 ∧ (∀ j < 4, ∀ s : Fin 2,
        0 < bfdBlockNode (bfdStep 4) j s ∧ bfdBlockNode (bfdStep 4) j s < 2 * Real.pi) ∧
      (bfdPeriodicMass 4 (bfdStep 4)).PosDef ∧
      (-thetaPeriodicTruncMatrix (bfdStep 4) (-4 / 13)).PosDef ∧
      ∀ u : ZMod 4 × Fin 2 → ℝ, u ⬝ᵥ (bfdPeriodicMass 4 (bfdStep 4) *ᵥ
        (bfdPeriodicMatrix 4 (bfdStep 4) (-4 / 13) *ᵥ u)) ≤ 0 := by
  have hh : 0 < bfdStep 4 := bfdStep_pos (by decide)
  have hlo : (-1 : ℝ) ≤ -4 / 13 := by norm_num
  have hhi : (-4 / 13 : ℝ) ≤ 1 := by norm_num
  exact ⟨hh, fun j hj s ↦ bfdBlockNode_mem_Ioo hj s, bfdPeriodicMass_posDef 4 hh,
    neg_thetaPeriodicTruncMatrix_posDef hh hlo hhi,
    dotProduct_bfdPeriodicMass_bfdPeriodicMatrix_nonpos hh hlo hhi⟩
/-- Hypothesis-sharpness witness for `thetaPeriodicMatrix`: not negative semidefinite at `c = 3`. -/
theorem thetaPeriodicMatrix_not_nonpos_at_three {h : ℝ} (hh : 0 < h) :
    ∃ x : Fin 4 → ℝ, 0 < x ⬝ᵥ (thetaPeriodicMatrix h 3 *ᵥ x) := by
  refine ⟨![1, 0, 0, 0], ?_⟩
  rw [show (![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ (thetaPeriodicMatrix h 3 *ᵥ ![1, 0, 0, 0]) =
      5 / (12 * h) by
    simp only [dotProduct, mulVec, Fin.sum_univ_four, Fin.isValue, thetaPeriodicMatrix,
      Matrix.smul_apply, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, head_cons, tail_cons, smul_eq_mul]; ring]; positivity
/-- Hypothesis-sharpness witness for global dissipativity at `c = 3 ∉ [-1, 1]` and `N = 4`. -/
theorem bfdPeriodicMatrix_not_dissipative_at_three {h : ℝ} (hh : 0 < h) :
    ∃ u : ZMod 4 × Fin 2 → ℝ, 0 < u ⬝ᵥ (bfdPeriodicMass 4 h *ᵥ (bfdPeriodicMatrix 4 h 3 *ᵥ u)) := by
  let u : ZMod 4 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0; refine ⟨u, ?_⟩
  have hval : u ⬝ᵥ (bfdPeriodicMass 4 h *ᵥ (bfdPeriodicMatrix 4 h 3 *ᵥ u)) = 7 / (18 * h) := by
    rw [bfdPeriodicMass_dotProduct_mulVec, Finset.sum_eq_single 0 (fun j _ hj0 ↦ by
      rw [show (fun r ↦ u (j, r)) = 0 from funext fun r ↦ by simp [u, hj0], zero_dotProduct])
      (by simp)]
    have hm0 : (fun s ↦ (bfdPeriodicMatrix 4 h 3 *ᵥ u) (0, s)) =
        bfdBlockB h 3 *ᵥ (fun r ↦ u (0, r)) := by
      ext s; rw [bfdPeriodicMatrix_mulVec,
        show (fun r : Fin 2 ↦ u ((0 : ZMod 4) - 1, r)) = 0 from funext fun r ↦ by
          dsimp [u]; split_ifs with hp; exacts [absurd (Prod.mk.inj hp).1 (by decide), rfl],
        show (fun r : Fin 2 ↦ u ((0 : ZMod 4) + 1, r)) = 0 from funext fun r ↦ by
          dsimp [u]; split_ifs with hp; exacts [absurd (Prod.mk.inj hp).1 (by decide), rfl],
        mulVec_zero, mulVec_zero, zero_add, add_zero]
    rw [hm0]; simp only [u, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, Prod.mk.injEq,
      and_true, and_false, zero_ne_one, ↓reduceIte, bfdCellMass_zero_zero, bfdCellMass_zero_one,
      bfdCellMass_one_zero, bfdCellMass_one_one, bfdBlockB_zero_zero, bfdBlockB_zero_one,
      bfdBlockB_one_zero, bfdBlockB_one_one]; field_simp [hh.ne']; ring
  rw [hval]; positivity

end Papers.arxiv_2407_03338
