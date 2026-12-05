module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.Defs
public import Papers.arxiv_2411_19152.CybenkoUAT

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tunable Single-Qubit Data Re-Uploading Universality (Theorem A6)

This module proves **Theorem A6** (`th.dru_tunable`, `main.tex:608-617`), establishing that the
monotone sequence `tunableFamily m L` of output functions `x ↦ ⟨0| U_L^w(θ, φ, W, λ; x) |0⟩` of
single-qubit circuits with tunable encoding weights `w_j · x` is uniformly universal on
`BoundedUnitContinuous (Cube m)`.

## Main definitions

- `tunableFamily`: the family `ℋ_L` of single-qubit tunable re-uploading output functions of
  depth `L` (`eq.dru_tunable`, `main.tex:610-616`).

## Main results

- `universal_tunable_reuploading`: **Theorem A6** (`th.dru_tunable`, `main.tex:608-617`) —
  uniform universality of `tunableFamily m` on `BoundedUnitContinuous (Cube m)`.
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex

namespace Papers.arxiv_2411_19152

/-! ### Elementary `SU(2)` Off-Diagonal Exponential and Lie–Trotter Bound -/

/-- Skew-Hermitian generator `H(z) = [[0, z], [-conj z, 0]] ∈ su(2)`. -/
private def su2OffDiagGen (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else z)
    else (if j = 0 then -conj z else 0))

/-- Closed-form `SU(2)` exponential `E(z) = exp(H(z)) = [[cos ‖z‖, sinc ‖z‖ * z],
[-sinc ‖z‖ * conj z, cos ‖z‖]]`. -/
private noncomputable def su2OffDiagExp (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j : Fin 2 ↦
    if i = 0 then
      (if j = 0 then (Real.cos ‖z‖ : ℂ) else (Real.sinc ‖z‖ : ℂ) * z)
    else
      (if j = 0 then -((Real.sinc ‖z‖ : ℂ) * conj z) else (Real.cos ‖z‖ : ℂ)))

private lemma su2OffDiagExp_zero : su2OffDiagExp 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2OffDiagExp]

private lemma su2OffDiagExp_mem_su2 (z : ℂ) :
    su2OffDiagExp z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hsq : Real.cos ‖z‖ ^ 2 + (Real.sinc ‖z‖ * ‖z‖) ^ 2 = 1 := by
    by_cases hz : ‖z‖ = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz, div_mul_cancel₀ _ hz, Real.cos_sq_add_sin_sq]
  have hc_sq : (Real.cos ‖z‖ : ℂ) ^ 2 + ((Real.sinc ‖z‖ : ℂ) ^ 2 * (z * conj z)) = 1 := by
    rw [Complex.mul_conj']
    calc (Real.cos ‖z‖ : ℂ) ^ 2 + (Real.sinc ‖z‖ : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2
        = ((Real.cos ‖z‖ ^ 2 + (Real.sinc ‖z‖ * ‖z‖) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [hsq, Complex.ofReal_one]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, su2OffDiagExp, Matrix.of_apply,
        Matrix.one_apply, ↓reduceIte, Fin.reduceEq, Complex.star_def, map_neg, map_mul,
        Complex.conj_ofReal, Complex.conj_conj, neg_mul, mul_neg, neg_neg]
    · calc (Real.cos ‖z‖ : ℂ) * (Real.cos ‖z‖ : ℂ) +
            (Real.sinc ‖z‖ : ℂ) * z * ((Real.sinc ‖z‖ : ℂ) * conj z)
          = (Real.cos ‖z‖ : ℂ) ^ 2 + ((Real.sinc ‖z‖ : ℂ) ^ 2 * (z * conj z)) := by ring
        _ = 1 := hc_sq
    · ring
    · ring
    · calc (Real.sinc ‖z‖ : ℂ) * conj z * ((Real.sinc ‖z‖ : ℂ) * z) +
            (Real.cos ‖z‖ : ℂ) * (Real.cos ‖z‖ : ℂ)
          = (Real.cos ‖z‖ : ℂ) ^ 2 + ((Real.sinc ‖z‖ : ℂ) ^ 2 * (z * conj z)) := by ring
        _ = 1 := hc_sq
  · rw [Matrix.det_fin_two]
    simp only [su2OffDiagExp, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    calc (Real.cos ‖z‖ : ℂ) * (Real.cos ‖z‖ : ℂ) -
          (Real.sinc ‖z‖ : ℂ) * z * -((Real.sinc ‖z‖ : ℂ) * conj z)
        = (Real.cos ‖z‖ : ℂ) ^ 2 + ((Real.sinc ‖z‖ : ℂ) ^ 2 * (z * conj z)) := by ring
      _ = 1 := hc_sq

private lemma su2OffDiagExp_mem_u2 (z : ℂ) :
    su2OffDiagExp z ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (su2OffDiagExp_mem_su2 z)).1

private lemma su2OffDiagExp_polar (α β : ℝ) :
    su2OffDiagExp ((α : ℂ) * Complex.exp (I * β)) =
      rotZ (β / 2) * rotY α * rotZ (-(β / 2)) := by
  have hnorm : ‖(α : ℂ) * Complex.exp (I * β)‖ = |α| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hI : I * (β : ℂ) = (β : ℂ) * I := mul_comm _ _
    rw [hI, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsinc_mul : Real.sinc |α| * α = Real.sin α := by
    by_cases hα : α = 0
    · simp [hα]
    · have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
      rw [Real.sinc_of_ne_zero habs]
      rcases le_or_gt 0 α with hpos | hneg
      · rw [abs_of_nonneg hpos, div_mul_cancel₀ _ hα]
      · rw [abs_of_neg hneg, Real.sin_neg]
        field_simp [hα]
  have hcos : Real.cos |α| = Real.cos α := Real.cos_abs α
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, su2OffDiagExp, Matrix.of_apply,
      Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_00, rotZ_apply_01, rotZ_apply_10,
      rotZ_apply_11, rotY_apply_00, rotY_apply_01, rotY_apply_10, rotY_apply_11,
      ↓reduceIte, Fin.reduceEq, hnorm, hcos, mul_zero, zero_mul, add_zero, zero_add,
      map_mul, Complex.conj_ofReal]
  · rw [mul_right_comm, ← Complex.exp_add]
    have h0 : I * ((β / 2 : ℝ) : ℂ) + I * ((-(β / 2) : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  · have h1 : I * ((β / 2 : ℝ) : ℂ) + -(I * ((-(β / 2) : ℝ) : ℂ)) = I * (β : ℂ) := by
      push_cast; ring
    rw [mul_right_comm, ← Complex.exp_add, h1, ← mul_assoc, ← Complex.ofReal_mul, hsinc_mul]
    ring
  · have h1 : -(I * ((β / 2 : ℝ) : ℂ)) + I * ((-(β / 2) : ℝ) : ℂ) = -(I * (β : ℂ)) := by
      push_cast; ring
    have hconj : conj (Complex.exp (I * (β : ℂ))) = Complex.exp (-(I * (β : ℂ))) := by
      rw [← Complex.exp_conj]
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, mul_right_comm, ← Complex.exp_add, h1, ← mul_assoc, ← Complex.ofReal_mul, hsinc_mul]
    ring
  · rw [mul_right_comm, ← Complex.exp_add]
    have h0 : -(I * ((β / 2 : ℝ) : ℂ)) + -(I * ((-(β / 2) : ℝ) : ℂ)) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]

private lemma su2OffDiagExp_smul_add {u : ℂ} (hu : ‖u‖ = 1) (s t : ℝ) :
    su2OffDiagExp ((s : ℂ) * u) * su2OffDiagExp ((t : ℂ) * u) =
      su2OffDiagExp (((s + t : ℝ) : ℂ) * u) := by
  have hsinc : ∀ r : ℝ, (Real.sinc |r| : ℂ) * (r : ℂ) = (Real.sin r : ℂ) := by
    intro r
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hr : r = 0
    · simp [hr]
    · rw [Real.sinc_of_ne_zero (abs_ne_zero.mpr hr)]
      rcases le_or_gt 0 r with hpos | hneg
      · rw [abs_of_nonneg hpos, div_mul_cancel₀ _ hr]
      · rw [abs_of_neg hneg, Real.sin_neg]
        field_simp [hr]
  have hnorm : ∀ r : ℝ, ‖(r : ℂ) * u‖ = |r| := fun r ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one]
  have hu_conj : u * conj u = 1 := by
    rw [Complex.mul_conj', hu]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      su2OffDiagExp, Matrix.of_apply, ↓reduceIte, Fin.reduceEq, hnorm, Real.cos_abs,
      map_mul, Complex.conj_ofReal]
  · calc (Real.cos s : ℂ) * (Real.cos t : ℂ) +
          (Real.sinc |s| : ℂ) * ((s : ℂ) * u) * -((Real.sinc |t| : ℂ) * ((t : ℂ) * conj u))
        = (Real.cos s : ℂ) * (Real.cos t : ℂ) -
            ((Real.sinc |s| : ℂ) * (s : ℂ)) * ((Real.sinc |t| : ℂ) * (t : ℂ)) * (u * conj u) := by
          ring
      _ = (Real.cos s : ℂ) * (Real.cos t : ℂ) - (Real.sin s : ℂ) * (Real.sin t : ℂ) := by
          rw [hsinc s, hsinc t, hu_conj, mul_one]
      _ = (Real.cos (s + t) : ℂ) := by rw [Real.cos_add]; push_cast; ring
  · calc (Real.cos s : ℂ) * ((Real.sinc |t| : ℂ) * ((t : ℂ) * u)) +
          (Real.sinc |s| : ℂ) * ((s : ℂ) * u) * (Real.cos t : ℂ)
        = ((Real.cos s : ℂ) * ((Real.sinc |t| : ℂ) * (t : ℂ)) +
            ((Real.sinc |s| : ℂ) * (s : ℂ)) * (Real.cos t : ℂ)) * u := by ring
      _ = (Real.sin (s + t) : ℂ) * u := by
          rw [hsinc s, hsinc t, Real.sin_add]; push_cast; ring
      _ = (Real.sinc |s + t| : ℂ) * (((s + t : ℝ) : ℂ) * u) := by
          rw [← mul_assoc, hsinc (s + t)]
  · calc -((Real.sinc |s| : ℂ) * ((s : ℂ) * conj u)) * (Real.cos t : ℂ) +
          (Real.cos s : ℂ) * -((Real.sinc |t| : ℂ) * ((t : ℂ) * conj u))
        = -(((Real.sinc |s| : ℂ) * (s : ℂ)) * (Real.cos t : ℂ) +
            (Real.cos s : ℂ) * ((Real.sinc |t| : ℂ) * (t : ℂ))) * conj u := by ring
      _ = -((Real.sin (s + t) : ℂ) * conj u) := by
          rw [hsinc s, hsinc t, Real.sin_add]; push_cast; ring
      _ = -((Real.sinc |s + t| : ℂ) * (((s + t : ℝ) : ℂ) * conj u)) := by
          rw [← mul_assoc, hsinc (s + t)]
  · calc -((Real.sinc |s| : ℂ) * ((s : ℂ) * conj u)) *
            ((Real.sinc |t| : ℂ) * ((t : ℂ) * u)) +
          (Real.cos s : ℂ) * (Real.cos t : ℂ)
        = (Real.cos s : ℂ) * (Real.cos t : ℂ) -
            ((Real.sinc |s| : ℂ) * (s : ℂ)) * ((Real.sinc |t| : ℂ) * (t : ℂ)) * (u * conj u) := by
          ring
      _ = (Real.cos s : ℂ) * (Real.cos t : ℂ) - (Real.sin s : ℂ) * (Real.sin t : ℂ) := by
          rw [hsinc s, hsinc t, hu_conj, mul_one]
      _ = (Real.cos (s + t) : ℂ) := by rw [Real.cos_add]; push_cast; ring

private lemma matProd_const_su2OffDiagExp (K : ℕ) (hK : 0 < K) (z : ℂ) :
    matProd K (fun _ : Fin K ↦ su2OffDiagExp (z / (K : ℂ))) = su2OffDiagExp z := by
  by_cases hz : z = 0
  · subst hz
    simp only [zero_div, su2OffDiagExp_zero]
    induction K with
    | zero => exact absurd hK (lt_irrefl 0)
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp [matProd_succ, matProd_zero]
      · rw [matProd_succ, ih (Nat.pos_of_ne_zero hn), one_mul]
  · let u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    have hz_u : z = (‖z‖ : ℂ) * u := by
      dsimp only [u]
      exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).symm
    have hpow : ∀ n : ℕ,
        matProd n (fun _ : Fin n ↦ su2OffDiagExp (((‖z‖ / (K : ℝ) : ℝ) : ℂ) * u)) =
          su2OffDiagExp ((((n : ℝ) * (‖z‖ / (K : ℝ)) : ℝ) : ℂ) * u) := by
      intro n
      induction n with
      | zero => simp [matProd_zero, su2OffDiagExp_zero]
      | succ n ih =>
        rw [matProd_succ, ih, su2OffDiagExp_smul_add hu]
        congr 2
        push_cast
        ring
    have harg : z / (K : ℂ) = ((‖z‖ / (K : ℝ) : ℝ) : ℂ) * u := by
      conv_lhs => rw [hz_u]
      push_cast
      ring
    simp_rw [harg]
    rw [hpow K]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hmul : (K : ℝ) * (‖z‖ / (K : ℝ)) = ‖z‖ := mul_div_cancel₀ _ hK0
    rw [hmul, ← hz_u]

private lemma abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
  have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  have hnonneg : 0 ≤ 1 - Real.cos t := by
    rw [h1]; positivity
  rw [abs_sub_comm, abs_of_nonneg hnonneg, h1]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)),
      abs_nonneg (t / 2)]
  nlinarith

private lemma abs_sin_sub_self_le {t : ℝ} (ht : 0 ≤ t) : |Real.sin t - t| ≤ t ^ 2 / 2 := by
  have hle : Real.sin t ≤ t := Real.sin_le ht
  have hnonneg : 0 ≤ t - Real.sin t := sub_nonneg.mpr hle
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - s + Real.sin s
  let g' : ℝ → ℝ := fun s ↦ s - 1 + Real.cos s
  have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (1 - Real.sin s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) + Real.cos x) (1 + -Real.sin s) s :=
      ((hasDerivAt_id s).sub_const 1).add (Real.hasDerivAt_cos s)
    simpa [g', sub_eq_add_neg] using h1
  have hg'_nonneg : ∀ s ≥ 0, 0 ≤ g' s := by
    intro s hs
    have hmono : MonotoneOn g' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hg'_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg'_deriv x).differentiableAt.differentiableWithinAt)
        (fun x _ ↦ by
          rw [(hg'_deriv x).deriv]
          linarith [Real.sin_le_one x])
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hmono (Set.self_mem_Ici) hs hs
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (1 * s + s * 1) s := by
      have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * s + s * 1) s :=
        (hasDerivAt_id' s).mul (hasDerivAt_id' s)
      have heq : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ x * x := funext fun x ↦ sq x
      rw [heq]
      exact hmul
    have h1 := ((hsq.div_const 2).sub (hasDerivAt_id s)).add (Real.hasDerivAt_sin s)
    have hval : (1 * s + s * 1) / 2 - 1 + Real.cos s = g' s := by dsimp [g']; ring
    rw [hval] at h1
    exact h1
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hg_deriv x).deriv]
        exact hg'_nonneg x (interior_subset hx))
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : 0 ≤ g t := by
    rw [← hg0]
    exact hg_mono (Set.self_mem_Ici) ht ht
  dsimp [g] at hgt
  linarith

private lemma frobeniusNorm_su2OffDiagExp_sub_linear (w : ℂ) :
    frobeniusNorm (su2OffDiagExp w - (1 + su2OffDiagGen w)) ≤ ‖w‖ ^ 2 := by
  have h1 : ‖(Real.cos ‖w‖ : ℂ) - 1‖ ≤ ‖w‖ ^ 2 / 2 := by
    rw [show (Real.cos ‖w‖ : ℂ) - 1 = ((Real.cos ‖w‖ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_cos_sub_one_le ‖w‖
  have h2 : ‖(Real.sinc ‖w‖ : ℂ) * w - w‖ ≤ ‖w‖ ^ 2 / 2 := by
    by_cases hw : w = 0
    · simp [hw]
    · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hfactor : (Real.sinc ‖w‖ : ℂ) * w - w = (((Real.sin ‖w‖ - ‖w‖) / ‖w‖ : ℝ) : ℂ) * w := by
        rw [Real.sinc_of_ne_zero hnw]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hnw]
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (norm_pos_iff.mpr hw), div_mul_cancel₀ _ hnw]
      exact abs_sin_sub_self_le (norm_nonneg w)
  have h2' : ‖-((Real.sinc ‖w‖ : ℂ) * conj w) - -conj w‖ ≤ ‖w‖ ^ 2 / 2 := by
    have heq : -((Real.sinc ‖w‖ : ℂ) * conj w) - -conj w =
        -(conj ((Real.sinc ‖w‖ : ℂ) * w - w)) := by
      simp [map_sub, map_mul, Complex.conj_ofReal]
      ring
    rw [heq, norm_neg, Complex.norm_conj]
    exact h2
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _) (sq_nonneg ‖w‖), frobeniusNorm_sq]
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    su2OffDiagExp, su2OffDiagGen, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    add_zero, zero_add]
  have h1sq : ‖(Real.cos ‖w‖ : ℂ) - 1‖ ^ 2 ≤ (‖w‖ ^ 2 / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2sq : ‖(Real.sinc ‖w‖ : ℂ) * w - w‖ ^ 2 ≤ (‖w‖ ^ 2 / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h2'sq : ‖-((Real.sinc ‖w‖ : ℂ) * conj w) - -conj w‖ ^ 2 ≤ (‖w‖ ^ 2 / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2' 2
  nlinarith

private lemma frobeniusNorm_mul_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _)
      (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B)),
    mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq]
  have hrow : ∀ i j : n, ‖(A * B) i j‖ ^ 2 ≤
      (∑ k : n, ‖A i k‖ ^ 2) * (∑ k : n, ‖B k j‖ ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    calc ‖∑ k : n, A i k * B k j‖ ^ 2
        ≤ (∑ k : n, ‖A i k * B k j‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ = (∑ k : n, ‖A i k‖ * ‖B k j‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ k : n, ‖A i k‖ ^ 2) * (∑ k : n, ‖B k j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖A i k‖) (fun k ↦ ‖B k j‖)
  calc ∑ i : n, ∑ j : n, ‖(A * B) i j‖ ^ 2
      ≤ ∑ i : n, ∑ j : n, (∑ k : n, ‖A i k‖ ^ 2) * (∑ k : n, ‖B k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
    _ = ∑ i : n, (∑ k : n, ‖A i k‖ ^ 2) * (∑ j : n, ∑ k : n, ‖B k j‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : n, ∑ k : n, ‖A i k‖ ^ 2) * (∑ j : n, ∑ k : n, ‖B k j‖ ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i : n, ∑ k : n, ‖A i k‖ ^ 2) * (∑ k : n, ∑ j : n, ‖B k j‖ ^ 2) := by
        congr 1
        exact Finset.sum_comm

private lemma frobeniusNorm_su2OffDiagGen (w : ℂ) :
    frobeniusNorm (su2OffDiagGen w) = Real.sqrt 2 * ‖w‖ := by
  rw [← sq_eq_sq₀ (frobeniusNorm_nonneg _) (by positivity), frobeniusNorm_sq, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Fin.sum_univ_two, su2OffDiagGen, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, norm_zero, norm_neg, Complex.norm_conj]
  ring

private lemma su2OffDiagGen_add (a b : ℂ) :
    su2OffDiagGen (a + b) = su2OffDiagGen a + su2OffDiagGen b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2OffDiagGen, map_add]
  ring

private lemma su2OffDiagGen_zero : su2OffDiagGen 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2OffDiagGen]

private lemma frobeniusNorm_matProd_su2OffDiagExp_sub_linear (R : ℕ) (w : Fin R → ℂ) :
    frobeniusNorm (matProd R (fun r ↦ su2OffDiagExp (w r)) -
        (1 + su2OffDiagGen (∑ r : Fin R, w r))) ≤
      (1 + 2 * ∑ r : Fin R, ‖w r‖) * (∑ r : Fin R, ‖w r‖) ^ 2 +
        2 * (∑ r : Fin R, ‖w r‖) ^ 2 := by
  induction R with
  | zero =>
    simp [matProd_zero, su2OffDiagGen_zero]
  | succ R ih =>
    let U := matProd R (fun i ↦ su2OffDiagExp (w i.castSucc))
    let S : ℂ := ∑ i : Fin R, w i.castSucc
    let M : ℝ := ∑ i : Fin R, ‖w i.castSucc‖
    let a : ℂ := w (Fin.last R)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hS_le : ‖S‖ ≤ M := norm_sum_le _ _
    have hsum_eq : ∑ r : Fin (R + 1), w r = S + a := Fin.sum_univ_castSucc w
    have hM_eq : ∑ r : Fin (R + 1), ‖w r‖ = M + ‖a‖ := Fin.sum_univ_castSucc (fun r ↦ ‖w r‖)
    rw [matProd_succ, hsum_eq, hM_eq, su2OffDiagGen_add]
    have hsplit : su2OffDiagExp a * U - (1 + (su2OffDiagGen S + su2OffDiagGen a)) =
        su2OffDiagExp a * (U - (1 + su2OffDiagGen S)) +
        (su2OffDiagExp a - (1 + su2OffDiagGen a)) * (1 + su2OffDiagGen S) +
        su2OffDiagGen a * su2OffDiagGen S := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hsplit]
    have h1 : frobeniusNorm (su2OffDiagExp a * (U - (1 + su2OffDiagGen S))) =
        frobeniusNorm (U - (1 + su2OffDiagGen S)) :=
      frobeniusNorm_mul_left_unitary (su2OffDiagExp_mem_u2 a) _
    have h2 : frobeniusNorm ((su2OffDiagExp a - (1 + su2OffDiagGen a)) * (1 + su2OffDiagGen S)) ≤
        (1 + 2 * M) * ‖a‖ ^ 2 := by
      have hdecomp : (su2OffDiagExp a - (1 + su2OffDiagGen a)) * (1 + su2OffDiagGen S) =
          (su2OffDiagExp a - (1 + su2OffDiagGen a)) +
          (su2OffDiagExp a - (1 + su2OffDiagGen a)) * su2OffDiagGen S := by
        rw [Matrix.mul_add, Matrix.mul_one]
      rw [hdecomp]
      have hstep := frobeniusNorm_su2OffDiagExp_sub_linear a
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      calc frobeniusNorm ((su2OffDiagExp a - (1 + su2OffDiagGen a)) +
              (su2OffDiagExp a - (1 + su2OffDiagGen a)) * su2OffDiagGen S)
          ≤ frobeniusNorm (su2OffDiagExp a - (1 + su2OffDiagGen a)) +
            frobeniusNorm ((su2OffDiagExp a - (1 + su2OffDiagGen a)) * su2OffDiagGen S) :=
              frobeniusNorm_add_le _ _
        _ ≤ frobeniusNorm (su2OffDiagExp a - (1 + su2OffDiagGen a)) +
            frobeniusNorm (su2OffDiagExp a - (1 + su2OffDiagGen a)) *
              frobeniusNorm (su2OffDiagGen S) := by
              gcongr
              exact frobeniusNorm_mul_le _ _
        _ = (1 + Real.sqrt 2 * ‖S‖) * frobeniusNorm (su2OffDiagExp a - (1 + su2OffDiagGen a)) := by
              rw [frobeniusNorm_su2OffDiagGen]; ring
        _ ≤ (1 + 2 * M) * ‖a‖ ^ 2 := by
              refine mul_le_mul ?_ hstep (frobeniusNorm_nonneg _) (by positivity)
              nlinarith [norm_nonneg S]
    have h3 : frobeniusNorm (su2OffDiagGen a * su2OffDiagGen S) ≤ 2 * ‖a‖ * M := by
      calc frobeniusNorm (su2OffDiagGen a * su2OffDiagGen S)
          ≤ frobeniusNorm (su2OffDiagGen a) * frobeniusNorm (su2OffDiagGen S) :=
            frobeniusNorm_mul_le _ _
        _ = (Real.sqrt 2 * ‖a‖) * (Real.sqrt 2 * ‖S‖) := by
            rw [frobeniusNorm_su2OffDiagGen, frobeniusNorm_su2OffDiagGen]
        _ = (Real.sqrt 2 * Real.sqrt 2) * ‖a‖ * ‖S‖ := by ring
        _ = 2 * ‖a‖ * ‖S‖ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * ‖a‖ * M := by gcongr
    have hih := ih (fun i ↦ w i.castSucc)
    calc frobeniusNorm (su2OffDiagExp a * (U - (1 + su2OffDiagGen S)) +
            (su2OffDiagExp a - (1 + su2OffDiagGen a)) * (1 + su2OffDiagGen S) +
            su2OffDiagGen a * su2OffDiagGen S)
        ≤ frobeniusNorm (su2OffDiagExp a * (U - (1 + su2OffDiagGen S)) +
            (su2OffDiagExp a - (1 + su2OffDiagGen a)) * (1 + su2OffDiagGen S)) +
          frobeniusNorm (su2OffDiagGen a * su2OffDiagGen S) := frobeniusNorm_add_le _ _
      _ ≤ (frobeniusNorm (su2OffDiagExp a * (U - (1 + su2OffDiagGen S))) +
            frobeniusNorm ((su2OffDiagExp a - (1 + su2OffDiagGen a)) * (1 + su2OffDiagGen S))) +
          frobeniusNorm (su2OffDiagGen a * su2OffDiagGen S) := by
            gcongr
            exact frobeniusNorm_add_le _ _
      _ ≤ ((1 + 2 * M) * M ^ 2 + 2 * M ^ 2) + (1 + 2 * M) * ‖a‖ ^ 2 + 2 * ‖a‖ * M := by
            rw [h1]
            linarith
      _ ≤ (1 + 2 * (M + ‖a‖)) * (M + ‖a‖) ^ 2 + 2 * (M + ‖a‖) ^ 2 := by
            nlinarith [norm_nonneg a, sq_nonneg M, sq_nonneg ‖a‖]

/-- Quantitative `SU(2)` Lie–Trotter product bound: for any `z : Fin R → ℂ` with
`M = ∑ r, ‖z r‖` and any `K ≥ 1`,
`‖(∏_r su2OffDiagExp (z r / K))^K - su2OffDiagExp (∑_r z r)‖_F ≤ (4 + 2 M) M² / K`. -/
private lemma su2_lie_trotter_bound (R K : ℕ) (hK : 0 < K) (z : Fin R → ℂ) :
    frobeniusNorm (matProd K (fun _ ↦ matProd R (fun r ↦ su2OffDiagExp (z r / (K : ℂ)))) -
        su2OffDiagExp (∑ r : Fin R, z r)) ≤
      (4 + 2 * (∑ r : Fin R, ‖z r‖)) * (∑ r : Fin R, ‖z r‖) ^ 2 / (K : ℝ) := by
  let M : ℝ := ∑ r : Fin R, ‖z r‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  let A : Matrix (Fin 2) (Fin 2) ℂ := matProd R (fun r ↦ su2OffDiagExp (z r / (K : ℂ)))
  let B : Matrix (Fin 2) (Fin 2) ℂ := su2OffDiagExp ((∑ r : Fin R, z r) / (K : ℂ))
  have hA_u : A ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    matProd_mem_unitaryGroup fun r ↦ su2OffDiagExp_mem_u2 _
  have hB_u : B ∈ Matrix.unitaryGroup (Fin 2) ℂ := su2OffDiagExp_mem_u2 _
  have hsum_w : ∑ r : Fin R, z r / (K : ℂ) = (∑ r : Fin R, z r) / (K : ℂ) :=
    (Finset.sum_div _ _ _).symm
  have hsum_norm : ∑ r : Fin R, ‖z r / (K : ℂ)‖ = M / (K : ℝ) := by
    simp only [norm_div, Complex.norm_natCast]
    exact (Finset.sum_div _ _ _).symm
  have hone_step : frobeniusNorm (A - B) ≤ (4 + 2 * M) * (M / (K : ℝ)) ^ 2 := by
    have hsplit : A - B =
        (A - (1 + su2OffDiagGen (∑ r : Fin R, z r / (K : ℂ)))) +
        -(B - (1 + su2OffDiagGen ((∑ r : Fin R, z r) / (K : ℂ)))) := by
      rw [hsum_w]; abel
    rw [hsplit]
    have h1 := frobeniusNorm_matProd_su2OffDiagExp_sub_linear R (fun r ↦ z r / (K : ℂ))
    rw [hsum_norm] at h1
    have h2 : frobeniusNorm (-(B - (1 + su2OffDiagGen ((∑ r : Fin R, z r) / (K : ℂ))))) ≤
        (M / (K : ℝ)) ^ 2 := by
      rw [frobeniusNorm_neg]
      calc frobeniusNorm (B - (1 + su2OffDiagGen ((∑ r : Fin R, z r) / (K : ℂ))))
          ≤ ‖(∑ r : Fin R, z r) / (K : ℂ)‖ ^ 2 := frobeniusNorm_su2OffDiagExp_sub_linear _
        _ ≤ (M / (K : ℝ)) ^ 2 := by
            rw [norm_div, Complex.norm_natCast]
            gcongr
            exact norm_sum_le _ _
    have hMK : M / (K : ℝ) ≤ M := div_le_self hM_nn hKge1
    calc frobeniusNorm ((A - (1 + su2OffDiagGen (∑ r : Fin R, z r / (K : ℂ)))) +
            -(B - (1 + su2OffDiagGen ((∑ r : Fin R, z r) / (K : ℂ)))))
        ≤ frobeniusNorm (A - (1 + su2OffDiagGen (∑ r : Fin R, z r / (K : ℂ)))) +
          frobeniusNorm (-(B - (1 + su2OffDiagGen ((∑ r : Fin R, z r) / (K : ℂ))))) :=
            frobeniusNorm_add_le _ _
      _ ≤ ((1 + 2 * (M / (K : ℝ))) * (M / (K : ℝ)) ^ 2 + 2 * (M / (K : ℝ)) ^ 2) +
            (M / (K : ℝ)) ^ 2 := add_le_add h1 h2
      _ = (4 + 2 * (M / (K : ℝ))) * (M / (K : ℝ)) ^ 2 := by ring
      _ ≤ (4 + 2 * M) * (M / (K : ℝ)) ^ 2 := by
            gcongr
  rw [← matProd_const_su2OffDiagExp K hK (∑ r : Fin R, z r)]
  calc frobeniusNorm (matProd K (fun _ ↦ A) - matProd K (fun _ ↦ B))
      ≤ ∑ _j : Fin K, frobeniusNorm (A - B) :=
        frobeniusNorm_matProd_sub_le K (fun _ ↦ hA_u) (fun _ ↦ hB_u)
    _ = (K : ℝ) * frobeniusNorm (A - B) := by simp
    _ ≤ (K : ℝ) * ((4 + 2 * M) * (M / (K : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hone_step hKpos.le
    _ = (4 + 2 * M) * M ^ 2 / (K : ℝ) := by
        field_simp [hKpos.ne']

/-! ### Realizing Trotterized `su2OffDiagExp` Products as `tunableCircuit` -/

private lemma su2OffDiagExp_polar_eq_tunable_three {m : ℕ}
    (α φ : ℝ) (w : Fin m → ℝ) :
    ∃ (θ' φ' : Fin 3 → ℝ) (w' : Fin 3 → Fin m → ℝ), ∀ x : Fin m → ℝ,
      matProd 3 (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (∑ k : Fin m, w' j k * x k)) =
        su2OffDiagExp ((α : ℂ) * Complex.exp (I * (((∑ k : Fin m, w k * x k) + φ : ℝ) : ℂ))) := by
  let θ' : Fin 3 → ℝ := fun j ↦ if j = 0 then -(φ / 2) else if j = 1 then 0 else φ / 2
  let φ' : Fin 3 → ℝ := fun j ↦ if j = 1 then α else 0
  let w' : Fin 3 → Fin m → ℝ := fun j ↦
    if j = 0 then (fun _ ↦ 0) else if j = 1 then (fun k ↦ -(w k / 2)) else (fun k ↦ w k / 2)
  refine ⟨θ', φ', w', fun x ↦ ?_⟩
  rw [su2OffDiagExp_polar]
  have h3 : matProd 3 (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (∑ k : Fin m, w' j k * x k)) =
      (rotZ (θ' 2) * rotY (φ' 2) * rotZ (∑ k : Fin m, w' 2 k * x k)) *
      ((rotZ (θ' 1) * rotY (φ' 1) * rotZ (∑ k : Fin m, w' 1 k * x k)) *
      (rotZ (θ' 0) * rotY (φ' 0) * rotZ (∑ k : Fin m, w' 0 k * x k))) := by
    rw [matProd_succ, matProd_succ, matProd_succ, matProd_zero, Matrix.mul_one]
    rfl
  rw [h3]
  have hw0 : ∑ k : Fin m, w' 0 k * x k = 0 := by simp [w']
  have hw1 : ∑ k : Fin m, w' 1 k * x k = -((∑ k : Fin m, w k * x k) / 2) := by
    simp only [w', Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hw2 : ∑ k : Fin m, w' 2 k * x k = (∑ k : Fin m, w k * x k) / 2 := by
    simp only [w', Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [θ', φ', hw0, hw1, hw2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    rotZ_zero, rotY_zero, Matrix.mul_one, Matrix.one_mul]
  rw [← rotZ_add, Matrix.mul_assoc (rotY α), ← rotZ_add, ← Matrix.mul_assoc]
  congr 1
  · congr 2; ring
  · congr 1; ring

private lemma matProd_tunable_concat {m : ℕ} {L₁ L₂ : ℕ}
    (θ₁ φ₁ : Fin L₁ → ℝ) (w₁ : Fin L₁ → Fin m → ℝ)
    (θ₂ φ₂ : Fin L₂ → ℝ) (w₂ : Fin L₂ → Fin m → ℝ) :
    ∃ (θ φ : Fin (L₁ + L₂) → ℝ) (w : Fin (L₁ + L₂) → Fin m → ℝ), ∀ x : Fin m → ℝ,
      matProd (L₁ + L₂) (fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (∑ k : Fin m, w j k * x k)) =
        matProd L₂ (fun j ↦ rotZ (θ₂ j) * rotY (φ₂ j) * rotZ (∑ k : Fin m, w₂ j k * x k)) *
        matProd L₁ (fun j ↦ rotZ (θ₁ j) * rotY (φ₁ j) * rotZ (∑ k : Fin m, w₁ j k * x k)) := by
  let θ : Fin (L₁ + L₂) → ℝ := Fin.append θ₁ θ₂
  let φ : Fin (L₁ + L₂) → ℝ := Fin.append φ₁ φ₂
  let w : Fin (L₁ + L₂) → Fin m → ℝ := Fin.append w₁ w₂
  refine ⟨θ, φ, w, fun x ↦ ?_⟩
  rw [matProd_add]
  congr 1
  · congr 1; funext j; simp [θ, φ, w, Fin.append_right]
  · congr 1; funext j; simp [θ, φ, w, Fin.append_left]

private lemma matProd_tunable_repeat {m : ℕ} {L : ℕ}
    (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (K : ℕ) :
    ∃ (θ' φ' : Fin (L * K) → ℝ) (w' : Fin (L * K) → Fin m → ℝ), ∀ x : Fin m → ℝ,
      matProd (L * K) (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (∑ k : Fin m, w' j k * x k)) =
        matProd K (fun _ ↦
          matProd L (fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (∑ k : Fin m, w j k * x k))) := by
  induction K with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun x ↦ by simp [matProd_zero]⟩
  | succ K ih =>
    obtain ⟨θK, φK, wK, hK⟩ := ih
    obtain ⟨θ', φ', w', h'⟩ := matProd_tunable_concat θK φK wK θ φ w
    refine ⟨θ', φ', w', fun x ↦ ?_⟩
    change matProd (L * K + L)
        (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (∑ k : Fin m, w' j k * x k)) = _
    rw [h' x, hK x, matProd_succ]

private lemma matProd_tunable_of_exp_factors {m : ℕ} (R : ℕ)
    (α φ : Fin R → ℝ) (w : Fin R → Fin m → ℝ) :
    ∃ (θ' φ' : Fin (3 * R) → ℝ) (w' : Fin (3 * R) → Fin m → ℝ), ∀ x : Fin m → ℝ,
      matProd (3 * R) (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (∑ k : Fin m, w' j k * x k)) =
        matProd R (fun r ↦ su2OffDiagExp
          ((α r : ℂ) * Complex.exp (I * (((∑ k : Fin m, w r k * x k) + φ r : ℝ) : ℂ)))) := by
  induction R with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun x ↦ by simp [matProd_zero]⟩
  | succ R ih =>
    obtain ⟨θR, φR, wR, hR⟩ := ih (fun i ↦ α i.castSucc) (fun i ↦ φ i.castSucc)
      (fun i ↦ w i.castSucc)
    obtain ⟨θ1, φ1, w1, h1⟩ := su2OffDiagExp_polar_eq_tunable_three
      (α (Fin.last R)) (φ (Fin.last R)) (w (Fin.last R))
    obtain ⟨θ', φ', w', h'⟩ := matProd_tunable_concat θR φR wR θ1 φ1 w1
    have heq : 3 * R + 3 = 3 * (R + 1) := by ring
    let e : Fin (3 * (R + 1)) ≃ Fin (3 * R + 3) := finCongr heq.symm
    refine ⟨fun j ↦ θ' (e j), fun j ↦ φ' (e j), fun j ↦ w' (e j), fun x ↦ ?_⟩
    rw [matProd_cast heq (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (∑ k : Fin m, w' j k * x k)),
      h' x, h1 x, hR x, matProd_succ]

/-! ### Continuous Radial `arcsin` Pre-Image -/

private noncomputable def arcsinDiv (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.arcsin r / r

private lemma continuousOn_arcsinDiv : ContinuousOn arcsinDiv (Set.Ioo (-1 : ℝ) 1) := by
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0
    have hderiv : HasDerivAt Real.arcsin 1 0 := by
      simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
    have hlim : Filter.Tendsto (fun s : ℝ ↦ Real.arcsin s / s) (𝓝[≠] 0) (𝓝 1) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
      have hslope : slope Real.arcsin 0 = fun s ↦ Real.arcsin s / s := by
        funext s
        simp [slope_def_field, Real.arcsin_zero]
      rw [hslope] at h1
      exact h1
    have hlim' : Filter.Tendsto arcsinDiv (𝓝[≠] 0) (𝓝 (arcsinDiv 0)) := by
      simp only [arcsinDiv, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      simp [arcsinDiv, hs']
    exact (continuousAt_iff_punctured_nhds.mpr hlim').continuousWithinAt
  · have hcont : ContinuousAt (fun s : ℝ ↦ Real.arcsin s / s) r :=
      Real.continuous_arcsin.continuousAt.div continuousAt_id hr0
    have hcongr : arcsinDiv =ᶠ[𝓝 r] fun s : ℝ ↦ Real.arcsin s / s := by
      filter_upwards [isOpen_ne.mem_nhds hr0] with s hs
      simp [arcsinDiv, hs]
    exact (hcont.congr hcongr.symm).continuousWithinAt

/-! ### Theorem A6: Universality of Single-Qubit Tunable Re-Uploading (`th.dru_tunable`) -/

/-- Family `ℋ_L` of output functions `x ↦ ⟨0| U_L^w(θ, φ, W, λ; x) |0⟩` of depth-`L` tunable
single-qubit data re-uploading circuits (`th.dru_tunable`, `eq.dru_tunable`, `main.tex:608-617`). -/
def tunableFamily (m L : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (θ₀ φ₀ lam : ℝ),
    h = fun x : Cube m ↦ circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1)}

/-- Membership characterization for `tunableFamily`. -/
theorem mem_tunableFamily_iff {m L : ℕ} {h : Cube m → ℂ} :
    h ∈ tunableFamily m L ↔
      ∃ (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (θ₀ φ₀ lam : ℝ),
        h = fun x : Cube m ↦ circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) := by rfl

/-- Monotonicity of `tunableFamily m L` in depth `L`. -/
theorem tunableFamily_mono (m L : ℕ) : tunableFamily m L ⊆ tunableFamily m (L + 1) := by
  rintro h ⟨θ, φ, w, θ₀, φ₀, lam, rfl⟩
  refine ⟨Fin.snoc θ 0, Fin.snoc φ 0, Fin.snoc w (fun _ ↦ 0), θ₀, φ₀, lam, funext fun x ↦ ?_⟩
  simp only [circuitOutput_eq, tunableCircuit_eq, matProd_succ, Fin.snoc_last, Fin.snoc_castSucc]
  simp [rotZ_zero, rotY_zero]

/-- **Theorem A6** (`th.dru_tunable`, `main.tex:608-617`): the sequence of output function families
`tunableFamily m L` of single-qubit circuits with tunable encoding weights `w_j · x` is uniformly
universal with respect to continuous functions `f : [0, 1]^m → ℂ` satisfying `|f(x)|² ≤ 1`. -/
theorem universal_tunable_reuploading (m : ℕ) :
    IsUniversalUniform (tunableFamily m)
      {f : Cube m → ℂ | Continuous f ∧ ∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalUniform_iff]
  refine ⟨tunableFamily_mono m, fun f ⟨hf_cont, hf_bd⟩ ε hε ↦ ?_⟩
  let η : ℝ := min (1 / 2) (ε / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_eps : η ≤ ε / 3 := min_le_right _ _
  let fη : Cube m → ℂ := fun x ↦ ((1 - η : ℝ) : ℂ) * f x
  have hfη_cont : Continuous fη := continuous_const.mul hf_cont
  have hf_norm_le : ∀ x : Cube m, ‖f x‖ ≤ 1 := fun x ↦ by
    have h1 := hf_bd x
    nlinarith [norm_nonneg (f x)]
  have hfη_norm_le : ∀ x : Cube m, ‖fη x‖ ≤ 1 - η := fun x ↦ by
    have h1η : 0 ≤ 1 - η := by linarith [hη_le_half]
    simp only [fη, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1η]
    nlinarith [hf_norm_le x]
  have hf_fη_le : ∀ x : Cube m, ‖f x - fη x‖ ≤ ε / 3 := fun x ↦ by
    have hdiff : f x - fη x = (η : ℂ) * f x := by dsimp [fη]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    nlinarith [hf_norm_le x, hη_le_eps]
  let h : Cube m → ℂ := fun x ↦ (arcsinDiv ‖fη x‖ : ℂ) * fη x
  have hh_cont : Continuous h := by
    have hcomp : Continuous (fun x : Cube m ↦ arcsinDiv ‖fη x‖) :=
      continuousOn_arcsinDiv.comp_continuous (continuous_norm.comp hfη_cont) fun x ↦
        ⟨by linarith [norm_nonneg (fη x)], by linarith [hfη_norm_le x]⟩
    exact (Complex.continuous_ofReal.comp hcomp).mul hfη_cont
  have hh_norm : ∀ x : Cube m, ‖h x‖ = Real.arcsin ‖fη x‖ := fun x ↦ by
    by_cases hx : fη x = 0
    · simp [h, hx, Real.arcsin_zero]
    · have hnx : 0 < ‖fη x‖ := norm_pos_iff.mpr hx
      have hnn : 0 ≤ Real.arcsin ‖fη x‖ := Real.arcsin_nonneg.mpr hnx.le
      simp only [h, arcsinDiv, hnx.ne', ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']
  have hh_le_pi2 : ∀ x : Cube m, ‖h x‖ ≤ Real.pi / 2 := fun x ↦ by
    rw [hh_norm x]
    exact Real.arcsin_le_pi_div_two _
  have hE_h : ∀ x : Cube m, su2OffDiagExp (h x) 0 1 = fη x := fun x ↦ by
    simp only [su2OffDiagExp, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, hh_norm x]
    by_cases hx : fη x = 0
    · simp [h, hx]
    · have hnx : 0 < ‖fη x‖ := norm_pos_iff.mpr hx
      have harc_pos : 0 < Real.arcsin ‖fη x‖ :=
        Real.arcsin_pos.mpr hnx
      have hsin_arc : Real.sin (Real.arcsin ‖fη x‖) = ‖fη x‖ :=
        Real.sin_arcsin (by linarith) (by linarith [hfη_norm_le x])
      simp only [h, arcsinDiv, hnx.ne', ↓reduceIte, Real.sinc_of_ne_zero harc_pos.ne', hsin_arc]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      have hcancel : ‖fη x‖ / Real.arcsin ‖fη x‖ * (Real.arcsin ‖fη x‖ / ‖fη x‖) = 1 := by
        field_simp [hnx.ne', harc_pos.ne']
      rw [hcancel, Complex.ofReal_one, one_mul]
  let Φ : ℂ → ℂ := fun z ↦ (Real.sinc ‖z‖ : ℂ) * z
  have hΦ_cont : Continuous Φ :=
    (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp continuous_norm)).mul continuous_id
  let B : Set ℂ := Metric.closedBall (0 : ℂ) (Real.pi / 2 + 1)
  have hB_uc : UniformContinuousOn Φ B :=
    (isCompact_closedBall (0 : ℂ) (Real.pi / 2 + 1)).uniformContinuousOn_of_continuous
      hΦ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hB_uc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hB_uc (ε / 3) (by positivity)
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have huat := isUniversalUniform_iff.mp (uat_exp_universal_real_weights m)
  obtain ⟨R, g, hg_mem, hhg⟩ := huat.2 h hh_cont δ hδ_pos
  obtain ⟨α, w, φ, rfl⟩ := mem_uatFamilyReal_iff.mp hg_mem
  have hΦ_close : ∀ x : Cube m, ‖fη x - su2OffDiagExp (uatSumReal
      (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1‖ ≤ ε / 3 := fun x ↦ by
    have hhx_mem : h x ∈ B := by
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      linarith [hh_le_pi2 x]
    have hgx_mem : uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x ∈ B := by
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      have htri := norm_sub_norm_le (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) (h x)
      have hdist := hhg x
      rw [norm_sub_rev] at hdist
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      linarith [hh_le_pi2 x]
    have hdist_lt : dist (h x) (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) < δ₀ := by
      rw [dist_eq_norm]
      have hδ2 : δ ≤ δ₀ / 2 := min_le_right _ _
      linarith [hhg x]
    have hlt := hδ₀ (h x) hhx_mem _ hgx_mem hdist_lt
    rw [dist_eq_norm] at hlt
    have hΦ_eq : ∀ z : ℂ, Φ z = su2OffDiagExp z 0 1 := fun z ↦ by
      simp [Φ, su2OffDiagExp]
    rw [← hE_h x, ← hΦ_eq (h x), ← hΦ_eq]
    exact hlt.le
  let M : ℝ := ∑ r : Fin R, |α r|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((4 + 2 * M) * M ^ 2 / (ε / 3))
  let K : ℕ := K₀ + 1
  have hK_pos : 0 < K := Nat.succ_pos K₀
  have hK_bound : (4 + 2 * M) * M ^ 2 / (K : ℝ) ≤ ε / 3 := by
    have hK_gt : (4 + 2 * M) * M ^ 2 / (ε / 3) < (K : ℝ) := by
      have : (K₀ : ℝ) < (K : ℝ) := by dsimp [K]; push_cast; linarith
      linarith
    rw [div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < ε / 3 by positivity)).mp hK_gt
    linarith
  obtain ⟨θR, φR, wR, hblock⟩ :=
    matProd_tunable_of_exp_factors R (fun r ↦ α r / (K : ℝ)) φ w
  obtain ⟨θT, φT, wT, hrep⟩ := matProd_tunable_repeat θR φR wR K
  refine ⟨3 * R * K,
    fun x : Cube m ↦ circuitOutput (tunableCircuit (3 * R * K) θT φT wT 0 (-(Real.pi / 2)) 0 x.1),
    ⟨θT, φT, wT, 0, -(Real.pi / 2), 0, rfl⟩, fun x ↦ ?_⟩
  let z : Fin R → ℂ := fun r ↦
    (α r : ℂ) * Complex.exp (I * (((∑ k : Fin m, w r k * x.1 k) + φ r : ℝ) : ℂ))
  have hz_norm : ∀ r : Fin R, ‖z r‖ = |α r| := fun r ↦ by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hI : I * (((∑ k : Fin m, w r k * x.1 k) + φ r : ℝ) : ℂ) =
        (((∑ k : Fin m, w r k * x.1 k) + φ r : ℝ) : ℂ) * I := mul_comm _ _
    rw [hI, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hM_eq : ∑ r : Fin R, ‖z r‖ = M := Finset.sum_congr rfl fun r _ ↦ hz_norm r
  have hsum_z : ∑ r : Fin R, z r = uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x :=
    (uatSumReal_eq (fun t ↦ Complex.exp (I * t)) R α w φ x).symm
  have htrot_eq :
      tunableCircuit (3 * R * K) θT φT wT 0 (-(Real.pi / 2)) 0 x.1 =
        matProd K (fun _ ↦ matProd R (fun r ↦ su2OffDiagExp (z r / (K : ℂ)))) *
          rotY (-(Real.pi / 2)) := by
    rw [tunableCircuit_eq, hrep x.1]
    simp only [rotZ_zero, Matrix.one_mul, Matrix.mul_one]
    congr 1
    congr 1
    funext _
    rw [hblock x.1]
    congr 1
    funext r
    congr 1
    simp only [z]
    push_cast
    ring
  have hE_rotY : (su2OffDiagExp (∑ r : Fin R, z r) * rotY (-(Real.pi / 2))) 0 0 =
      su2OffDiagExp (∑ r : Fin R, z r) 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, rotY_apply_00, rotY_apply_10,
      Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  have htrot_err :
      ‖su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1 -
        circuitOutput (tunableCircuit (3 * R * K) θT φT wT 0 (-(Real.pi / 2)) 0 x.1)‖ ≤
      ε / 3 := by
    rw [circuitOutput_eq, htrot_eq, ← hsum_z, ← hE_rotY, norm_sub_rev, ← Matrix.sub_apply]
    calc ‖(matProd K (fun _ ↦ matProd R (fun r ↦ su2OffDiagExp (z r / (K : ℂ)))) *
            rotY (-(Real.pi / 2)) -
            su2OffDiagExp (∑ r : Fin R, z r) * rotY (-(Real.pi / 2))) 0 0‖
        ≤ frobeniusNorm ((matProd K (fun _ ↦ matProd R (fun r ↦ su2OffDiagExp (z r / (K : ℂ)))) -
            su2OffDiagExp (∑ r : Fin R, z r)) * rotY (-(Real.pi / 2))) := by
          rw [Matrix.sub_mul]
          exact norm_apply_le_frobeniusNorm _ 0 0
      _ = frobeniusNorm (matProd K (fun _ ↦ matProd R (fun r ↦ su2OffDiagExp (z r / (K : ℂ)))) -
            su2OffDiagExp (∑ r : Fin R, z r)) :=
          frobeniusNorm_mul_right_unitary
            (Matrix.mem_specialUnitaryGroup_iff.mp (rotY_mem_specialUnitaryGroup _)).1 _
      _ ≤ (4 + 2 * (∑ r : Fin R, ‖z r‖)) * (∑ r : Fin R, ‖z r‖) ^ 2 / (K : ℝ) :=
          su2_lie_trotter_bound R K hK_pos z
      _ = (4 + 2 * M) * M ^ 2 / (K : ℝ) := by rw [hM_eq]
      _ ≤ ε / 3 := hK_bound
  have htri1 := norm_add_le (f x - fη x)
    (fη x - su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1)
  have htri2 := norm_add_le
    (f x - su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1)
    (su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1 -
      circuitOutput (tunableCircuit (3 * R * K) θT φT wT 0 (-(Real.pi / 2)) 0 x.1))
  have h1 : (f x - fη x) +
      (fη x - su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1) =
      f x - su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1 := by ring
  have h2 : (f x - su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1) +
      (su2OffDiagExp (uatSumReal (fun t ↦ Complex.exp (I * t)) R α w φ x) 0 1 -
        circuitOutput (tunableCircuit (3 * R * K) θT φT wT 0 (-(Real.pi / 2)) 0 x.1)) =
      f x - circuitOutput (tunableCircuit (3 * R * K) θT φT wT 0 (-(Real.pi / 2)) 0 x.1) := by
    ring
  rw [h1] at htri1
  rw [h2] at htri2
  linarith [hf_fη_le x, hΦ_close x, htrot_err]

end Papers.arxiv_2411_19152
