/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v4),
   https://arxiv.org/abs/2405.09728v4, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09728.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Examples 1 and 2 and Perturbation Hiding of Zero Modes

This module formalizes Examples 1 and 2 of Monkman and Sirker (`arXiv:2405.09728v4`),
including the exact semi-infinite and finite-chain kernels, winding numbers, explicit
zero-mode wavefunctions, hidden zero modes, and opposite-direction hopping perturbations.

## Main declarations

* Example 1 (`example1Symbol`): Fourier coefficients `blochFourierCoeff_example1Symbol`,
  point gap `example1Symbol_det_ne_zero`, winding `example1Symbol_winding`, index
  `example1_index`, Coburn kernel dimensions `example1_ker_dim`, explicit semi-infinite
  zero mode `example1ZeroMode`, and finite-chain results (`example1_finite_ker_eq_bot`,
  `example1_finite_eigenvector_iff`, `example1TruncatedVec_isHiddenZeroModeSeq`).
* Example 2 (`example2Symbol`): `3 × 3` multiband symbol of Eq. (104), Fourier coefficients
  `blochFourierCoeff_example2Symbol`, winding numbers, `T_{Ã} ≠ T_{Ã^T}`, explicit semi-infinite
  kernels (`example2_ker_eq_bot`, `example2_ker_adjoint`, `example2_ker_reflected`,
  `example2_ker_reflected_adjoint`), `splittingNullity`, and finite-chain kernel
  `example2_finite_ker`.
* Opposite-hopping perturbations (`example2PerturbedSymbol`, `example2PerturbedOnSiteSymbol`):
  drop of `splittingNullity` from `2` to `1`, vanishing finite-chain kernels, and hidden zero
  modes for perturbed finite chains.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v4`, `hidden_arxiv_v4.tex`):
Example 1 (lines 85–96, Eq. (94)), Example 2 (Eqs. (104)–(119), line 120, Fig. 1, and line 127).
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_09728

section Helpers

private lemma norm_fourier_eq_one (k : ℤ) (t : UnitAddCircle) :
    ‖(fourier (T := 1) k t : ℂ)‖ = 1 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [fourier_coe_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * (k : ℝ) * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma fourierCoeff_const_circle (c : ℂ) (m : ℤ) :
    fourierCoeff (ContinuousMap.const UnitAddCircle c : UnitAddCircle → ℂ) m =
      if m = 0 then c else 0 := by
  have hfn : (ContinuousMap.const UnitAddCircle c : UnitAddCircle → ℂ) =
      c • (fourier (T := 1) 0 : UnitAddCircle → ℂ) := by ext t; simp
  rw [hfn, fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite, smul_eq_mul]
  split_ifs <;> simp

private lemma fourierCoeff_one_circle (m : ℤ) :
    fourierCoeff ((1 : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) m =
      if m = 0 then 1 else 0 := by
  simpa using fourierCoeff_const_circle (1 : ℂ) m

private lemma fourierCoeff_add_circle (a b : C(UnitAddCircle, ℂ)) (m : ℤ) :
    fourierCoeff ((a + b : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) m =
      fourierCoeff (a : UnitAddCircle → ℂ) m + fourierCoeff (b : UnitAddCircle → ℂ) m := by
  have ha : Integrable (a : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (b : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact congrFun (fourierCoeff.add ha hb) m

private lemma fourierCoeff_smul_circle (c : ℂ) (a : C(UnitAddCircle, ℂ)) (m : ℤ) :
    fourierCoeff ((c • a : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) m =
      c * fourierCoeff (a : UnitAddCircle → ℂ) m :=
  fourierCoeff.const_smul (a : UnitAddCircle → ℂ) c m

private lemma circleWindingNumber_add_pert {c : ℂ} (k : ℤ) (b : C(UnitAddCircle, ℂ))
    (hc : c ≠ 0) (hb : ∀ t : UnitAddCircle, ‖b t‖ < ‖c‖) :
    (∀ t : UnitAddCircle, (ContinuousMap.const UnitAddCircle c * fourier (T := 1) k + b) t ≠ 0) ∧
      circleWindingNumber (ContinuousMap.const UnitAddCircle c * fourier (T := 1) k + b) = k := by
  let a : C(UnitAddCircle, ℂ) := ContinuousMap.const UnitAddCircle c * fourier (T := 1) k
  have hlt : ∀ t : UnitAddCircle, ‖(a + b) t - a t‖ < ‖a t‖ := fun t ↦ by
    have hna : ‖a t‖ = ‖c‖ := by
      rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, norm_mul,
        norm_fourier_eq_one, mul_one]
    simpa [hna] using hb t
  have hw := circleWindingNumber_eq_of_norm_sub_lt hlt
  refine ⟨hw.1, hw.2.trans ?_⟩
  rw [circleWindingNumber_mul (fun _ ↦ hc) (fourier_apply_ne_zero k),
    circleWindingNumber_const hc, circleWindingNumber_fourier, zero_add]

private lemma hardyCoeff_tendsto_zero {n : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (a : Fin n) :
    Tendsto (fun r : ℕ ↦ ‖⟪siteBasisVec n r a, f⟫_ℂ‖) atTop (𝓝 0) := by
  have hmem := (hardyBasis.repr (vecHardyFinEquiv n f a)).2
  have hs := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hmem
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simp only [h2, Real.rpow_two] at hs
  have hsum : Summable fun r : ℕ ↦ ‖⟪siteBasisVec n r a, f⟫_ℂ‖ ^ 2 := by
    simpa only [inner_siteBasisVec] using hs
  have ht := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at ht
  exact ht

private lemma finiteRange_reflected {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (reflectedSymbol A) j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_reflectedSymbol]; exact hM (-j) (by simpa using hj)

private lemma finiteRange_star {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (star A) j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_star, hM (-j) (by simpa using hj), Matrix.conjTranspose_zero]

private lemma inner_toeplitz_range_one_zero {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (a : Fin n) :
    ⟪siteBasisVec n 0 a, continuousBlockToeplitz A f⟫_ℂ =
      ∑ b : Fin n,
        (blochFourierCoeff A 0 a b * ⟪siteBasisVec n 0 b, f⟫_ℂ +
          blochFourierCoeff A 1 a b * ⟪siteBasisVec n 1 b, f⟫_ℂ) := by
  rw [inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange A 1 hM f 0 a]
  simp only [Nat.cast_zero, sub_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.cast_one]
  rw [← Finset.sum_add_distrib]

private lemma inner_toeplitz_range_one_succ {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (s : ℕ) (a : Fin n) :
    ⟪siteBasisVec n (s + 1) a, continuousBlockToeplitz A f⟫_ℂ =
      ∑ b : Fin n,
        (blochFourierCoeff A (-1) a b * ⟪siteBasisVec n s b, f⟫_ℂ +
          blochFourierCoeff A 0 a b * ⟪siteBasisVec n (s + 1) b, f⟫_ℂ +
          blochFourierCoeff A 1 a b * ⟪siteBasisVec n (s + 2) b, f⟫_ℂ) := by
  rw [inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange A 1 hM f (s + 1) a]
  have hrest : ∑ c ∈ Finset.range s, ∑ b : Fin n,
      blochFourierCoeff A ((c : ℤ) - ((s + 1 : ℕ) : ℤ)) a b * ⟪siteBasisVec n c b, f⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hlt : c < s := Finset.mem_range.mp hc
    rw [hM _ (by omega)]; simp
  rw [show s + 1 + 1 + 1 = s + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, hrest, zero_add,
    show (s : ℤ) - ((s + 1 : ℕ) : ℤ) = -1 by omega,
    show ((s + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 0 by omega,
    show ((s + 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 1 by omega]
  simp only [← Finset.sum_add_distrib]

private lemma sum_fin_tridiag {m : ℕ} (g : Fin (m + 1) → ℂ) (r : Fin (m + 1))
    (hg : ∀ c : Fin (m + 1), 1 < ((c : ℤ) - r).natAbs → g c = 0) :
    ∑ c : Fin (m + 1), g c =
      (if _ : 0 < (r : ℕ) then g ⟨(r : ℕ) - 1, by omega⟩ else 0) + g r +
        (if _ : (r : ℕ) < m then g ⟨(r : ℕ) + 1, by omega⟩ else 0) := by
  have hdec : ∀ c : Fin (m + 1), g c =
      (if (c : ℕ) + 1 = (r : ℕ) then g c else 0) + (if c = r then g c else 0) +
        (if (c : ℕ) = (r : ℕ) + 1 then g c else 0) := by
    intro c
    by_cases h1 : (c : ℕ) + 1 = (r : ℕ)
    · have h2 : c ≠ r := fun h ↦ by subst h; omega
      have h3 : (c : ℕ) ≠ (r : ℕ) + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3), add_zero, add_zero]
    · by_cases h2 : c = r
      · subst h2
        have h3 : (c : ℕ) ≠ (c : ℕ) + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3), zero_add, add_zero]
      · by_cases h3 : (c : ℕ) = (r : ℕ) + 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), zero_add, zero_add]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h3), zero_add, zero_add]
          exact hg c (by have : (c : ℕ) ≠ (r : ℕ) := fun h ↦ h2 (Fin.ext h); omega)
  rw [Finset.sum_congr rfl fun c _ ↦ hdec c, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hM : (∑ c : Fin (m + 1), if c = r then g c else 0) = g r := by simp
  have hL : (∑ c : Fin (m + 1), if (c : ℕ) + 1 = (r : ℕ) then g c else 0) =
      if _ : 0 < (r : ℕ) then g ⟨(r : ℕ) - 1, by omega⟩ else 0 := by
    by_cases hr : 0 < (r : ℕ)
    · simp only [hr, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨(r : ℕ) - 1, by omega⟩ : Fin (m + 1))]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (show ((r : ℕ) - 1) + 1 = r by omega) h
      · intro c _ hc
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hc
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hr, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hR : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then g c else 0) =
      if _ : (r : ℕ) < m then g ⟨(r : ℕ) + 1, by omega⟩ else 0 := by
    by_cases hr : (r : ℕ) < m
    · simp only [hr, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1))]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · intro c _ hc
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hc
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hr, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := Fin.isLt c; omega
  rw [hL, hM, hR]

private lemma blockFiniteSection_range_one_coord {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (m : ℕ) (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (r : Fin (m + 1)) (a : Fin n) :
    blockFiniteSection A m x (r, a) =
      (if _ : 0 < (r : ℕ) then
        ∑ b : Fin n, blochFourierCoeff A (-1) a b * x (⟨(r : ℕ) - 1, by omega⟩, b) else 0) +
      (∑ b : Fin n, blochFourierCoeff A 0 a b * x (r, b)) +
      (if _ : (r : ℕ) < m then
        ∑ b : Fin n, blochFourierCoeff A 1 a b * x (⟨(r : ℕ) + 1, by omega⟩, b) else 0) := by
  rw [blockFiniteSection_apply_coord, sum_fin_tridiag _ r fun c hc ↦
    Finset.sum_eq_zero fun b _ ↦ by rw [hM _ hc]; simp]
  congr 1
  · congr 1
    · by_cases hr : 0 < (r : ℕ)
      · simp only [hr, ↓reduceDIte]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show (⟨(r : ℕ) - 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = -1 by dsimp; omega]
      · simp only [hr, ↓reduceDIte]
    · simp
  · by_cases hr : (r : ℕ) < m
    · simp only [hr, ↓reduceDIte]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = 1 by dsimp; omega]
    · simp only [hr, ↓reduceDIte]

private lemma isHiddenZeroModeSeq_normalized_of_leak {n : ℕ} {m : ℕ → ℕ}
    (H : ∀ k, EuclideanSpace ℂ (Fin (m k + 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (m k + 1) × Fin n))
    (w : ∀ k, EuclideanSpace ℂ (Fin (m k + 1) × Fin n))
    (p0 p1 : ∀ k, Fin (m k + 1) × Fin n) (c_lb : ℝ) (hc_lb : 0 < c_lb)
    (h1 : ∀ᶠ k in atTop, w k (p1 k) ≠ 0 ∧ H k (w k) (p1 k) = 0 ∧ H k (w k) (p0 k) ≠ 0)
    (hnorm : ∀ᶠ k in atTop, c_lb ≤ ‖w k‖)
    (hleak : Tendsto (fun k ↦ ‖H k (w k)‖) atTop (𝓝 0)) :
    IsHiddenZeroModeSeq H (fun k ↦ ‖w k‖⁻¹ • w k) := by
  have hsm : ∀ k, H k (‖w k‖⁻¹ • w k) = ‖w k‖⁻¹ • H k (w k) := fun k ↦ by
    change (H k).restrictScalars ℝ (‖w k‖⁻¹ • w k) = ‖w k‖⁻¹ • (H k).restrictScalars ℝ (w k)
    exact map_smul _ _ _
  rw [isHiddenZeroModeSeq_iff]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1, hnorm] with k ⟨hp1, hHp1, hHp0⟩ hlb E₀ heig
    have hwne : ‖w k‖ ≠ 0 := (lt_of_lt_of_le hc_lb hlb).ne'
    rw [hsm, smul_comm] at heig
    have hscaled : H k (w k) = E₀ • w k := by
      have := congrArg (fun z ↦ ‖w k‖ • z) heig
      simpa [smul_smul, mul_inv_cancel₀ hwne] using this
    have hc1 := congrArg (fun z : EuclideanSpace ℂ (Fin (m k + 1) × Fin n) ↦ z (p1 k)) hscaled
    rw [hHp1, PiLp.smul_apply, smul_eq_mul] at hc1
    have hE0 : E₀ = 0 := (mul_eq_zero.mp hc1.symm).resolve_right hp1
    have hc0 := congrArg (fun z : EuclideanSpace ℂ (Fin (m k + 1) × Fin n) ↦ z (p0 k)) hscaled
    rw [hE0, zero_smul, PiLp.zero_apply] at hc0
    exact hHp0 hc0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnorm] with k hlb
    have hwne : ‖w k‖ ≠ 0 := (lt_of_lt_of_le hc_lb hlb).ne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hwne]
  · refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_
      (by simpa using hleak.const_mul c_lb⁻¹)
    filter_upwards [hnorm] with k hlb
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (lt_of_lt_of_le hc_lb hlb) hc_lb).mpr hlb)
      (norm_nonneg _)

end Helpers

section Example1

/-- Exact Fourier coefficients of `example1Symbol` (line 86): `h_0 = 1`, `h_1 = 2`,
and `h_j = 0` for `j ∉ {0, 1}`. -/
theorem blochFourierCoeff_example1Symbol (j : ℤ) :
    blochFourierCoeff example1Symbol j =
      if j = 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ)
      else if j = 1 then (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      else 0 := by
  ext a b
  rw [Fin.eq_zero a, Fin.eq_zero b, blochFourierCoeff_entry]
  have hcont : continuousMatrixEntry example1Symbol 0 0 =
      (1 : C(UnitAddCircle, ℂ)) + (2 : ℂ) • fourier (T := 1) (-1) := by ext t; simp
  rw [hcont, fourierCoeff_add_circle, fourierCoeff_one_circle, fourierCoeff_smul_circle,
    fourierCoeff_fourier_eq_ite]
  by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1
  · subst hj0; exact absurd hj1 (by norm_num)
  · subst hj0; simp
  · subst hj1; simp
  · simp [hj0, hj1, show -j ≠ -1 from by omega]

@[simp]
theorem blochFourierCoeff_example1Symbol_zero : blochFourierCoeff example1Symbol 0 = 1 := by
  simp [blochFourierCoeff_example1Symbol]

@[simp]
theorem blochFourierCoeff_example1Symbol_one :
    blochFourierCoeff example1Symbol 1 = (2 : ℂ) • 1 := by
  simp [blochFourierCoeff_example1Symbol]

theorem blochFourierCoeff_example1Symbol_ne {j : ℤ} (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    blochFourierCoeff example1Symbol j = 0 := by
  simp [blochFourierCoeff_example1Symbol, hj0, hj1]

private lemma example1_finiteRange :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff example1Symbol j = 0 := fun _ hj ↦
  blochFourierCoeff_example1Symbol_ne (by omega) (by omega)

/-- Point-gap condition for Example 1: `det(h(k)) = 1 + 2 e^{-ik} ≠ 0` everywhere. -/
theorem example1Symbol_det_ne_zero (t : UnitAddCircle) : (example1Symbol t).det ≠ 0 := by
  rw [Matrix.det_fin_one, example1Symbol_apply]
  intro h
  have hn := congrArg norm (show (2 : ℂ) * fourier (T := 1) (-1) t = -1 by linear_combination h)
  rw [norm_mul, norm_fourier_eq_one, mul_one, norm_neg, norm_one] at hn
  norm_num at hn

/-- Winding number of Example 1: `ℐ = -1` (line 86). -/
theorem example1Symbol_winding : circleWindingNumber (detContinuousMap example1Symbol) = -1 := by
  have hdet : detContinuousMap example1Symbol =
      ContinuousMap.const UnitAddCircle (2 : ℂ) * fourier (T := 1) (-1) + 1 := by
    ext t; simp [detContinuousMap_apply]; ring
  rw [hdet]
  exact (circleWindingNumber_add_pert (-1) 1 (by norm_num) fun t ↦ by norm_num).2

/-- Fredholm index of Example 1: `ind(H) = -ℐ = 1`. -/
theorem example1_index : (continuousBlockToeplitz example1Symbol).index = 1 := by
  rw [index_continuousBlockToeplitz example1Symbol_det_ne_zero, example1Symbol_winding]; norm_num

/-- Kernel dimensions and boundary nullity of Example 1 via Coburn's lemma. -/
theorem example1_ker_dim :
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz example1Symbol :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1)))) = 1 ∧
    LinearMap.ker ((continuousBlockToeplitz example1Symbol).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ ∧
    Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz example1Symbol).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1)))) = 0 ∧
    splittingNullity example1Symbol = 1 := by
  have hcob := coburn_alternative_finOne example1Symbol_det_ne_zero
  have hind := index_continuousBlockToeplitz_eq_finrank_sub example1Symbol_det_ne_zero
  rw [example1_index] at hind
  have hadj : LinearMap.ker ((continuousBlockToeplitz example1Symbol).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ :=
    hcob.1.resolve_left fun hbot ↦ by rw [hbot, finrank_bot] at hind; omega
  have hfin_adj : Module.finrank ℂ (LinearMap.ker
      ((continuousBlockToeplitz example1Symbol).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) = 0 := by rw [hadj, finrank_bot]
  have hfin_ker : Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz example1Symbol :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1)))) = 1 := by rw [hfin_adj] at hind; omega
  refine ⟨hfin_ker, hadj, hfin_adj, ?_⟩
  rw [splittingNullity_def, hfin_ker,
    ← finrank_ker_adjoint_continuousBlockToeplitz_finOne example1Symbol, hfin_adj]

private lemma norm_sq_example1_term (r : ℕ) :
    ‖(((-1 : ℝ) ^ r * Real.sqrt 3 / (2 : ℝ) ^ (r + 1) : ℝ) : ℂ)‖ ^ 2 =
      (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ r := by
  have hm1 : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : ((2 : ℝ) ^ (r + 1)) ^ 2 = 4 * (4 : ℝ) ^ r := by
    rw [← pow_mul, show (r + 1) * 2 = 2 * r + 2 by ring, pow_add, pow_mul]; norm_num; ring
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num), hm1, h4, one_mul, one_div, inv_pow, div_eq_mul_inv, mul_inv]
  ring

theorem example1_coeff_summable :
    ∀ _ : Fin 1, Summable fun r : ℕ ↦
      ‖(((-1 : ℝ) ^ r * Real.sqrt 3 / (2 : ℝ) ^ (r + 1) : ℝ) : ℂ)‖ ^ 2 := fun _ ↦ by
  simp_rw [norm_sq_example1_term]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- Explicit normalized semi-infinite right zero mode `v_r = (-1)^r √3 / 2^{r+1}` of
Example 1 (line 86). -/
def example1ZeroMode : VecHardySpace (EuclideanSpace ℂ (Fin 1)) :=
  vecHardyOfSeq
    (fun r (_ : Fin 1) ↦ (((-1 : ℝ) ^ r * Real.sqrt 3 / (2 : ℝ) ^ (r + 1) : ℝ) : ℂ))
    example1_coeff_summable

theorem example1ZeroMode_def :
    example1ZeroMode = vecHardyOfSeq
      (fun r (_ : Fin 1) ↦ (((-1 : ℝ) ^ r * Real.sqrt 3 / (2 : ℝ) ^ (r + 1) : ℝ) : ℂ))
      example1_coeff_summable := by
  simp only [example1ZeroMode]

theorem inner_siteBasisVec_example1ZeroMode (r : ℕ) (a : Fin 1) :
    ⟪siteBasisVec 1 r a, example1ZeroMode⟫_ℂ =
      (((-1 : ℝ) ^ r * Real.sqrt 3 / (2 : ℝ) ^ (r + 1) : ℝ) : ℂ) := by
  rw [example1ZeroMode_def, inner_siteBasisVec_vecHardyOfSeq]

theorem norm_example1ZeroMode : ‖example1ZeroMode‖ = 1 := by
  have hsq : ‖example1ZeroMode‖ ^ 2 = 1 := by
    rw [example1ZeroMode_def, norm_sq_vecHardyOfSeq, Fin.sum_univ_one]
    simp_rw [norm_sq_example1_term]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  nlinarith [norm_nonneg example1ZeroMode]

theorem continuousBlockToeplitz_example1ZeroMode :
    continuousBlockToeplitz example1Symbol example1ZeroMode = 0 := by
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  intro r a; rw [Fin.eq_zero a]
  have hm1 : blochFourierCoeff example1Symbol (-1) = 0 :=
    blochFourierCoeff_example1Symbol_ne (by omega) (by omega)
  cases r with
  | zero =>
    rw [inner_toeplitz_range_one_zero example1_finiteRange, Fin.sum_univ_one]
    simp_rw [inner_siteBasisVec_example1ZeroMode]
    simp only [blochFourierCoeff_example1Symbol_zero, blochFourierCoeff_example1Symbol_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, one_mul, mul_one]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show (-1 : ℝ) ^ 0 * Real.sqrt 3 / (2 : ℝ) ^ (0 + 1) +
        2 * ((-1 : ℝ) ^ 1 * Real.sqrt 3 / (2 : ℝ) ^ (1 + 1)) = 0 by ring, Complex.ofReal_zero]
  | succ s =>
    rw [inner_toeplitz_range_one_succ example1_finiteRange, Fin.sum_univ_one]
    simp_rw [inner_siteBasisVec_example1ZeroMode]
    simp only [hm1, Matrix.zero_apply, zero_mul, zero_add,
      blochFourierCoeff_example1Symbol_zero, blochFourierCoeff_example1Symbol_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, one_mul, mul_one]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show (-1 : ℝ) ^ (s + 1) * Real.sqrt 3 / (2 : ℝ) ^ (s + 1 + 1) +
        2 * ((-1 : ℝ) ^ (s + 2) * Real.sqrt 3 / (2 : ℝ) ^ (s + 2 + 1)) = 0 by
        rw [pow_succ (-1 : ℝ) (s + 1), pow_succ (2 : ℝ) (s + 1 + 1)]; ring,
      Complex.ofReal_zero]

theorem example1_ker_eq_span :
    LinearMap.ker (continuousBlockToeplitz example1Symbol :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1))) =
      Submodule.span ℂ {example1ZeroMode} := by
  have hne : example1ZeroMode ≠ 0 := fun h ↦ by
    have := norm_example1ZeroMode; rw [h, norm_zero] at this; norm_num at this
  have hle : Submodule.span ℂ {example1ZeroMode} ≤
      LinearMap.ker (continuousBlockToeplitz example1Symbol :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact continuousBlockToeplitz_example1ZeroMode
  have hker := example1_ker_dim.1
  have : Module.Free ℂ (LinearMap.ker (continuousBlockToeplitz example1Symbol :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1)))) :=
    Module.Free.of_divisionRing _ _
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz example1Symbol :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1)))) :=
    Module.finite_of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_singleton hne).trans hker.symm)).symm

private lemma example1_finite_coord_lt {m : ℕ}
    (v : EuclideanSpace ℂ (Fin (m + 1) × Fin 1)) {r : Fin (m + 1)} (hr : (r : ℕ) < m) :
    blockFiniteSection example1Symbol m v (r, 0) =
      v (r, 0) + 2 * v (⟨(r : ℕ) + 1, by omega⟩, 0) := by
  rw [blockFiniteSection_range_one_coord example1_finiteRange]
  have hm1 : blochFourierCoeff example1Symbol (-1) = 0 :=
    blochFourierCoeff_example1Symbol_ne (by omega) (by omega)
  simp only [hm1, Fin.sum_univ_one, Matrix.zero_apply, zero_mul, dite_eq_ite, ite_self, zero_add,
    blochFourierCoeff_example1Symbol_zero, blochFourierCoeff_example1Symbol_one,
    Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one, one_mul, hr, ↓reduceDIte]

private lemma example1_finite_coord_ge {m : ℕ}
    (v : EuclideanSpace ℂ (Fin (m + 1) × Fin 1)) {r : Fin (m + 1)} (hr : ¬ (r : ℕ) < m) :
    blockFiniteSection example1Symbol m v (r, 0) = v (r, 0) := by
  rw [blockFiniteSection_range_one_coord example1_finiteRange]
  have hm1 : blochFourierCoeff example1Symbol (-1) = 0 :=
    blochFourierCoeff_example1Symbol_ne (by omega) (by omega)
  simp only [hm1, Fin.sum_univ_one, Matrix.zero_apply, zero_mul, dite_eq_ite, ite_self, zero_add,
    blochFourierCoeff_example1Symbol_zero, Matrix.one_apply_eq, one_mul, hr, ↓reduceDIte, add_zero]

private lemma example1_finite_eig_eq_zero {m : ℕ} {E : ℂ} (hE : E ≠ 1)
    {v : EuclideanSpace ℂ (Fin (m + 1) × Fin 1)}
    (heig : blockFiniteSection example1Symbol m v = E • v) : v = 0 := by
  have hzero : ∀ d : ℕ, ∀ r : Fin (m + 1), m - (r : ℕ) ≤ d → v (r, 0) = 0 := by
    intro d
    induction d with
    | zero =>
      intro r hdr
      have hc := congrArg (fun w : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) ↦ w (r, 0)) heig
      rw [example1_finite_coord_ge v (by omega), PiLp.smul_apply, smul_eq_mul] at hc
      exact (mul_eq_zero.mp (show (1 - E) * v (r, 0) = 0 by linear_combination hc)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hE))
    | succ d ih =>
      intro r hdr
      by_cases hrm : (r : ℕ) < m
      · have hc := congrArg (fun w : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) ↦ w (r, 0)) heig
        rw [example1_finite_coord_lt v hrm, PiLp.smul_apply, smul_eq_mul,
          ih ⟨(r : ℕ) + 1, by omega⟩ (by dsimp; omega), mul_zero, add_zero] at hc
        exact (mul_eq_zero.mp (show (1 - E) * v (r, 0) = 0 by linear_combination hc)).resolve_left
          (sub_ne_zero.mpr (Ne.symm hE))
      · exact ih r (by omega)
  ext p; rcases p with ⟨r, a⟩; rw [Fin.eq_zero a]; exact hzero m r (Nat.sub_le m r)

/-- Finite-chain kernel of Example 1 vanishes for every length `m` (line 89). -/
theorem example1_finite_ker_eq_bot (m : ℕ) :
    LinearMap.ker (blockFiniteSection example1Symbol m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 1) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 1)) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    exact example1_finite_eig_eq_zero (E := 0) (by norm_num) (by simpa using hv)

/-- Unique finite-chain eigenvector of Example 1: eigenvalue `E = 1` with eigenvector
`(1, 0, …, 0)^T` (line 89). -/
theorem example1_finite_eigenvector_iff (m : ℕ) (E : ℂ)
    (v : EuclideanSpace ℂ (Fin (m + 1) × Fin 1)) (hv : v ≠ 0) :
    blockFiniteSection example1Symbol m v = E • v ↔
      E = 1 ∧ v ∈ Submodule.span ℂ {PiLp.single 2 ((0 : Fin (m + 1)), (0 : Fin 1)) (1 : ℂ)} := by
  constructor
  · intro heig
    have heval : E = 1 := by
      by_contra hE; exact hv (example1_finite_eig_eq_zero hE heig)
    subst heval; refine ⟨rfl, ?_⟩
    have hrest : ∀ r : Fin (m + 1), r ≠ 0 → v (r, 0) = 0 := fun r hr0 ↦ by
      have hrpos : 0 < (r : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
      have hpred : (r : ℕ) - 1 < m := by have := Fin.isLt r; omega
      let r0 : Fin (m + 1) := ⟨(r : ℕ) - 1, by omega⟩
      have hr0_lt : (r0 : ℕ) < m := by simpa [r0] using hpred
      have hr0_eq : (⟨(r0 : ℕ) + 1, by omega⟩ : Fin (m + 1)) = r :=
        Fin.ext (by dsimp [r0]; omega)
      have hc := congrArg (fun w : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) ↦ w (r0, 0)) heig
      rw [example1_finite_coord_lt v hr0_lt, one_smul, hr0_eq] at hc
      exact (mul_eq_zero.mp (show (2 : ℂ) * v (r, 0) = 0 by linear_combination hc)).resolve_left
        (by norm_num)
    have hveq : v = v (0, 0) • PiLp.single 2 ((0 : Fin (m + 1)), (0 : Fin 1)) (1 : ℂ) := by
      ext p; rcases p with ⟨r, a⟩; rw [Fin.eq_zero a]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hne : (r, (0 : Fin 1)) ≠ ((0 : Fin (m + 1)), (0 : Fin 1)) := fun h ↦
          hr0 (congrArg Prod.fst h)
        rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, hrest r hr0]
    rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rintro ⟨rfl, hspan⟩
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    ext p; rcases p with ⟨r, a⟩; rw [Fin.eq_zero a, one_smul]
    by_cases hlt : (r : ℕ) < m
    · rw [example1_finite_coord_lt _ hlt]
      have hne : (⟨(r : ℕ) + 1, by omega⟩, (0 : Fin 1)) ≠
          ((0 : Fin (m + 1)), (0 : Fin 1)) := by
        intro h; have := congrArg (fun q ↦ (q.1 : ℕ)) h; dsimp at this; omega
      simp [hne]
    · rw [example1_finite_coord_ge _ hlt]

/-- Action of `H_m` on the truncated right zero mode `example1TruncatedVec m` (line 96). -/
theorem example1TruncatedVec_image (m : ℕ) :
    blockFiniteSection example1Symbol m (example1TruncatedVec m) =
      (((-1 : ℝ) ^ m * Real.sqrt 3 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) •
        PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (0 : Fin 1)) (1 : ℂ) := by
  ext p; rcases p with ⟨r, a⟩; rw [Fin.eq_zero a, PiLp.smul_apply, smul_eq_mul]
  by_cases hrm : (r : ℕ) < m
  · rw [example1_finite_coord_lt _ hrm, example1TruncatedVec_apply, example1TruncatedVec_apply]
    have hne : (r, (0 : Fin 1)) ≠ (⟨m, Nat.lt_succ_self m⟩, (0 : Fin 1)) := by
      intro h; have := congrArg (fun q ↦ (q.1 : ℕ)) h; dsimp at this; omega
    rw [PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show (-1 : ℝ) ^ (r : ℕ) * Real.sqrt 3 / (2 : ℝ) ^ ((r : ℕ) + 1) +
        2 * ((-1 : ℝ) ^ ((r : ℕ) + 1) * Real.sqrt 3 / (2 : ℝ) ^ ((r : ℕ) + 1 + 1)) = 0 by
        rw [pow_succ (-1 : ℝ) (r : ℕ), pow_succ (2 : ℝ) ((r : ℕ) + 1)]; ring,
      Complex.ofReal_zero]
  · have hreq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show (r : ℕ) = m by
      have := Fin.isLt r; omega)
    subst hreq
    rw [example1_finite_coord_ge _ hrm, example1TruncatedVec_apply, PiLp.single_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]

theorem example1TruncatedVec_norm_image (m : ℕ) :
    ‖blockFiniteSection example1Symbol m (example1TruncatedVec m)‖ =
      Real.sqrt 3 / (2 : ℝ) ^ (m + 1) := by
  rw [example1TruncatedVec_image, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Real.sqrt_nonneg 3), abs_of_nonneg (by positivity)]

theorem example1TruncatedVec_norm_sq (m : ℕ) :
    ‖example1TruncatedVec m‖ ^ 2 = 1 - 1 / (4 : ℝ) ^ (m + 1) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, example1TruncatedVec_apply]
  have hsum : (∑ r : Fin (m + 1),
      ‖(((-1 : ℝ) ^ (r : ℕ) * Real.sqrt 3 / (2 : ℝ) ^ ((r : ℕ) + 1) : ℝ) : ℂ)‖ ^ 2) =
      ∑ r : Fin (m + 1), (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (r : ℕ) :=
    Finset.sum_congr rfl fun r _ ↦ norm_sq_example1_term (r : ℕ)
  rw [hsum, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ r) (m + 1),
    ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1), one_div_pow]
  ring

/-- `example1TruncatedVec` is a hidden zero mode sequence for `example1Symbol` (Eq. (94)). -/
theorem example1TruncatedVec_isHiddenZeroModeSeq :
    IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection example1Symbol m) example1TruncatedVec := by
  rw [isHiddenZeroModeSeq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [eventually_atTop]
    refine ⟨1, fun m hm E₀ h ↦ ?_⟩
    have hvne : example1TruncatedVec m ≠ 0 := fun hv0 ↦ by
      have hc := congrArg (fun w : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) ↦ w (0, 0)) hv0
      rw [example1TruncatedVec_apply] at hc
      have hcR : (0 : ℝ) = Real.sqrt 3 / 2 := Complex.ofReal_injective (by simpa using hc.symm)
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
      ((example1_finite_eigenvector_iff m E₀ (example1TruncatedVec m) hvne).mp h).2
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) ↦
      w (⟨1, by omega⟩, 0)) hα
    have hne : (⟨1, by omega⟩, (0 : Fin 1)) ≠ ((0 : Fin (m + 1)), (0 : Fin 1)) := by
      intro h; have := congrArg (fun q ↦ (q.1 : ℕ)) h; dsimp at this; omega
    rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      smul_zero, example1TruncatedVec_apply] at h1
    simp only [pow_one, one_add_one_eq_two] at h1
    have h1R : (0 : ℝ) = (-1 : ℝ) * Real.sqrt 3 / (2 : ℝ) ^ 2 :=
      Complex.ofReal_injective (by simpa using h1)
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · have hnorm : ∀ m : ℕ, ‖example1TruncatedVec m‖ = Real.sqrt (1 - (1 / 4 : ℝ) ^ (m + 1)) :=
      fun m ↦ by rw [← Real.sqrt_sq (norm_nonneg (example1TruncatedVec m)),
        example1TruncatedVec_norm_sq, one_div_pow]
    simp_rw [hnorm]
    have hpow : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (1 / 4 : ℝ) ^ (m + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub h0
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hpow
    simpa [Function.comp_def] using hcomp
  · simp_rw [example1TruncatedVec_norm_image]
    have h0 : Tendsto (fun m : ℕ ↦ Real.sqrt 3 * (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
      simpa using ht.const_mul (Real.sqrt 3)
    simpa [div_eq_mul_inv, one_div_pow] using h0

/-- Normalized version of `example1TruncatedVec_isHiddenZeroModeSeq`. -/
theorem example1TruncatedVec_normalized_isHiddenZeroModeSeq :
    IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection example1Symbol m)
      (fun m ↦ ‖example1TruncatedVec m‖⁻¹ • example1TruncatedVec m) := by
  refine isHiddenZeroModeSeq_normalized_of_leak (fun m ↦ blockFiniteSection example1Symbol m)
    example1TruncatedVec (fun m ↦ (⟨m, Nat.lt_succ_self m⟩, 0)) (fun m ↦ (0, 0)) (1 / 2)
    (by norm_num) ?_ ?_ ?_
  · rw [eventually_atTop]
    refine ⟨1, fun m hm ↦ ?_⟩
    have hv0 : example1TruncatedVec m (0, 0) ≠ 0 := by
      rw [example1TruncatedVec_apply]
      intro h; simp at h
    have h00 : blockFiniteSection example1Symbol m (example1TruncatedVec m) (0, 0) = 0 := by
      rw [example1TruncatedVec_image, PiLp.smul_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by
          intro hq; have := congrArg (fun q ↦ (q.1 : ℕ)) hq; dsimp at this; omega)), smul_zero]
    have hm0 : blockFiniteSection example1Symbol m (example1TruncatedVec m)
        (⟨m, Nat.lt_succ_self m⟩, 0) ≠ 0 := by
      rw [example1TruncatedVec_image, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      intro h
      have hR : ((-1 : ℝ) ^ m * Real.sqrt 3 / (2 : ℝ) ^ (m + 1) : ℝ) = 0 :=
        Complex.ofReal_injective h
      have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hR).resolve_right (by positivity)) with hp | hs
      · exact pow_ne_zero m (by norm_num) hp
      · linarith
    exact ⟨hv0, h00, hm0⟩
  · refine Eventually.of_forall fun m ↦ ?_
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖example1TruncatedVec m‖ ^ 2 := by
      rw [example1TruncatedVec_norm_sq]
      have h4 : 1 / (4 : ℝ) ^ (m + 1) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m))
      linarith
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  · have hbas := example1TruncatedVec_isHiddenZeroModeSeq
    rw [isHiddenZeroModeSeq_iff] at hbas
    exact hbas.2.2

end Example1

end Papers.arxiv_2405_09728

end
end
