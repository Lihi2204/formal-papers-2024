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

public import Papers.arxiv_2405_09728.SublatticeModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Exact Kernels, Localization, No-Line-Gap, and Adiabatic Deformation (`arXiv:2405.09728v4`, Sec. 6)

This module completes the formalization of Section 6 (`hidden_arxiv_v4.tex`, lines 176–195,
Figs. 2–3) of Monkman and Sirker (`arXiv:2405.09728v4`), covering:

1. Exact semi-infinite kernel dimensions and `splittingNullity` (`K`) for both `α = 1` and
   `α = -1` (`K = 2` for `x > 0.9 y`, `K = 1` for `0 < x < 0.9 y`).
2. Line-188 boundary-localization analysis: right eigenvectors of the `α = 1` finite
   chain vanish at `r = 0` and include an exact mode localized at `r = m`, whereas left
   eigenvectors `(H_m)† w = λ w` (and `(H_m)^T w = λ w`) are strictly localized at `r = 0`.
3. Absence of any line gap for `α = 1` under both open and periodic boundary conditions.
4. For `α = -1`: vanishing finite-chain kernels (`y ≠ 0`), an explicit hidden zero mode sequence
   for all `x, y`, and exact fine-tuned open-boundary spectrum `±√y, ±0.9i` at `x = 9 / 10`
   (the `α = -1, x > 0.9 y` invariant analysis and gap-preserving Hermitian adiabatic deformation
   are formalized in `Papers.arxiv_2405_09728.SublatticeAdiabatic`).

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v4`, `hidden_arxiv_v4.tex`):
Section 6, lines 176–195, Eqs. (179) and (190), Figs. 2–3.

## Formalization notes

Line 188 of `hidden_arxiv_v4.tex` states that in both cases of `α = 1` *"all eigenstates are
localized at the left boundary."* `sublatticeFinite_l188_rightEigenvector_counterexample` shows that
all right eigenvectors vanish at `r = 0` (for `x ≠ 9 + 10 y` with `m ≥ 1`, and unconditionally for
`m ≥ 2`), while `sublatticeFinite_leftEigenvector_localized_at_left` (and
`sublatticeFinite_transpose_leftEigenvector_localized_at_left`) gives the sharp left-eigenvector
localization result.
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory Module Polynomial TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology unitInterval

namespace Papers.arxiv_2405_09728

section Helpers

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

private lemma norm_fourier_unit (k : ℤ) (t : UnitAddCircle) :
    ‖(fourier (T := 1) k t : ℂ)‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma fourierCoeff_const_fn (c : ℂ) (m : ℤ) :
    fourierCoeff (fun _ : UnitAddCircle ↦ c) m = if m = 0 then c else 0 := by
  rw [show (fun _ : UnitAddCircle ↦ c) = c • (fourier (T := 1) 0 : UnitAddCircle → ℂ) from
    funext fun _ ↦ by simp, fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite]
  split_ifs <;> simp

private lemma fourier_sub_neg_eq (k j : ℤ) :
    fourierCoeff (fourier (T := 1) k : UnitAddCircle → ℂ) (-j) =
      if j = -k then 1 else 0 := by
  rw [fourierCoeff_fourier_eq_ite]; split_ifs <;> first | rfl | omega

private lemma hardyCoeff_tendsto_zero {n : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (a : Fin n) :
    Tendsto (fun r : ℕ ↦ ‖⟪siteBasisVec n r a, f⟫_ℂ‖) atTop (𝓝 0) := by
  have hs := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (hardyBasis.repr (vecHardyFinEquiv n f a)).2
  simp only [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two] at hs
  have hsum : Summable fun r : ℕ ↦ ‖⟪siteBasisVec n r a, f⟫_ℂ‖ ^ 2 := by
    simpa only [inner_siteBasisVec] using hs
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero

private lemma finiteRange_reflected {n : ℕ} {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (reflectedSymbol A) j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_reflectedSymbol]; exact hM (-j) (by simpa using hj)

private lemma continuousBlockToeplitz_range_one_eq_zero_iff {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    continuousBlockToeplitz A f = 0 ↔ ∀ (r : ℕ) (a : Fin n),
      (if r = 0 then 0 else
        ∑ b : Fin n, blochFourierCoeff A (-1) a b * ⟪siteBasisVec n (r - 1) b, f⟫_ℂ) +
      (∑ b : Fin n, blochFourierCoeff A 0 a b * ⟪siteBasisVec n r b, f⟫_ℂ) +
      (∑ b : Fin n, blochFourierCoeff A 1 a b * ⟪siteBasisVec n (r + 1) b, f⟫_ℂ) = 0 := by
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  refine forall₂_congr fun r a ↦ ?_
  rw [inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange A 1 hM f r a]
  rcases r with _ | s
  · simp [Finset.sum_range_succ]
  · have hrest : ∑ c ∈ Finset.range s, ∑ b : Fin n,
        blochFourierCoeff A ((c : ℤ) - ((s + 1 : ℕ) : ℤ)) a b * ⟪siteBasisVec n c b, f⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun b _ ↦ by
        have := Finset.mem_range.mp hc; rw [hM _ (by omega)]; simp
    rw [show s + 1 + 1 + 1 = s + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hrest, zero_add, show (s : ℤ) - ((s + 1 : ℕ) : ℤ) = -1 by omega,
      show ((s + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 0 by omega,
      show ((s + 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 1 by omega]
    simp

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
  let g (c : Fin (m + 1)) := ∑ b : Fin n, blochFourierCoeff A ((c : ℤ) - r) a b * x (c, b)
  have hdec (c : Fin (m + 1)) : g c = (if (c : ℕ) + 1 = (r : ℕ) then g c else 0) +
      (if c = r then g c else 0) + (if (c : ℕ) = (r : ℕ) + 1 then g c else 0) := by
    by_cases h1 : (c : ℕ) + 1 = (r : ℕ)
    · have h2 : c ≠ r := fun h ↦ by subst h; omega
      simp [h1, h2, show (c : ℕ) ≠ (r : ℕ) + 1 by omega]
    · by_cases h2 : c = r
      · subst h2; simp
      · by_cases h3 : (c : ℕ) = (r : ℕ) + 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp [h2, h3]
        · have hg0 : g c = 0 := Finset.sum_eq_zero fun b _ ↦ by
            have : (c : ℕ) ≠ (r : ℕ) := fun h ↦ h2 (Fin.ext h)
            rw [hM _ (by omega)]; simp
          simp only [h1, h2, h3, ↓reduceIte, add_zero, hg0]
  rw [blockFiniteSection_apply_coord, Finset.sum_congr rfl fun c _ ↦ hdec c,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hL : (∑ c : Fin (m + 1), if (c : ℕ) + 1 = (r : ℕ) then g c else 0) =
      if _ : 0 < (r : ℕ) then
        ∑ b : Fin n, blochFourierCoeff A (-1) a b * x (⟨(r : ℕ) - 1, by omega⟩, b) else 0 := by
    split_ifs with hr
    · have hc : ∀ c : Fin (m + 1),
          ((c : ℕ) + 1 = (r : ℕ)) ↔ c = ⟨(r : ℕ) - 1, by omega⟩ := fun c ↦ by
        simp [Fin.ext_iff]; omega
      simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, g]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show (⟨(r : ℕ) - 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = -1 by dsimp; omega]
    · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hR : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then g c else 0) =
      if _ : (r : ℕ) < m then
        ∑ b : Fin n, blochFourierCoeff A 1 a b * x (⟨(r : ℕ) + 1, by omega⟩, b) else 0 := by
    split_ifs with hr
    · have hc : ∀ c : Fin (m + 1),
          ((c : ℕ) = (r : ℕ) + 1) ↔ c = ⟨(r : ℕ) + 1, by omega⟩ := fun c ↦ by rw [Fin.ext_iff]
      simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, g]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = 1 by dsimp; omega]
    · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := c.isLt; omega
  rw [hL, hR]; simp [g]

private lemma isHiddenZeroModeSeq_normalized_of_leak {n : ℕ} {m : ℕ → ℕ}
    (H : ∀ k, EuclideanSpace ℂ (Fin (m k + 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (m k + 1) × Fin n))
    (w : ∀ k, EuclideanSpace ℂ (Fin (m k + 1) × Fin n))
    (p0 p1 : ∀ k, Fin (m k + 1) × Fin n) (c_lb : ℝ) (hc_lb : 0 < c_lb)
    (h1 : ∀ᶠ k in atTop, w k (p1 k) ≠ 0 ∧ H k (w k) (p1 k) = 0 ∧ H k (w k) (p0 k) ≠ 0)
    (hnorm : ∀ᶠ k in atTop, c_lb ≤ ‖w k‖)
    (hleak : Tendsto (fun k ↦ ‖H k (w k)‖) atTop (𝓝 0)) :
    IsHiddenZeroModeSeq H (fun k ↦ ‖w k‖⁻¹ • w k) := by
  have hsm (k) : H k (‖w k‖⁻¹ • w k) = ‖w k‖⁻¹ • H k (w k) := by
    change (H k).restrictScalars ℝ (‖w k‖⁻¹ • w k) = ‖w k‖⁻¹ • (H k).restrictScalars ℝ (w k)
    exact map_smul _ _ _
  rw [isHiddenZeroModeSeq_iff]
  refine ⟨?_, tendsto_const_nhds.congr' ?_, squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using hleak.const_mul c_lb⁻¹)⟩
  · filter_upwards [h1, hnorm] with k ⟨hp1, hHp1, hHp0⟩ hlb E₀ heig
    have hwne : ‖w k‖ ≠ 0 := (lt_of_lt_of_le hc_lb hlb).ne'
    rw [hsm, smul_comm] at heig
    have hsc : H k (w k) = E₀ • w k := by
      simpa [smul_smul, mul_inv_cancel₀ hwne] using congrArg (fun z ↦ ‖w k‖ • z) heig
    have hc1 := congrArg (fun z : EuclideanSpace ℂ (Fin (m k + 1) × Fin n) ↦ z (p1 k)) hsc
    rw [hHp1, PiLp.smul_apply, smul_eq_mul] at hc1
    have hE0 : E₀ = 0 := (mul_eq_zero.mp hc1.symm).resolve_right hp1
    have hc0 := congrArg (fun z : EuclideanSpace ℂ (Fin (m k + 1) × Fin n) ↦ z (p0 k)) hsc
    rw [hE0, zero_smul, PiLp.zero_apply] at hc0; exact hHp0 hc0
  · filter_upwards [hnorm] with k hlb
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (lt_of_lt_of_le hc_lb hlb).ne']
  · filter_upwards [hnorm] with k hlb
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (lt_of_lt_of_le hc_lb hlb) hc_lb).mpr hlb)
      (norm_nonneg _)

private lemma circleWindingNumber_eq_of_unit_path {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → C(UnitAddCircle, ℂ))
    (hcont : Continuous (fun p : Set.Icc a b × UnitAddCircle ↦ γ p.1.1 p.2))
    (hne : ∀ s ∈ Set.Icc a b, ∀ t : UnitAddCircle, γ s t ≠ 0) :
    circleWindingNumber (γ a) = circleWindingNumber (γ b) := by
  let u : Set.Icc a b → (C(UnitAddCircle, ℂ))ˣ := fun s ↦
    { val := γ s.1, inv := ⟨fun t ↦ (γ s.1 t)⁻¹, (γ s.1).continuous.inv₀ (hne s.1 s.2)⟩
      val_inv := by ext t; exact mul_inv_cancel₀ (hne s.1 s.2 t)
      inv_val := by ext t; exact inv_mul_cancel₀ (hne s.1 s.2 t) }
  have hu : Continuous u := Units.continuous_iff.mpr
    ⟨ContinuousMap.continuous_of_continuous_uncurry (fun s : Set.Icc a b ↦ γ s.1) hcont,
      ContinuousMap.continuous_of_continuous_uncurry _
        (hcont.inv₀ fun p ↦ hne p.1.1 p.1.2 p.2)⟩
  have hpre : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  exact (congrFun (IsLocallyConstant.eq_const
    (isLocallyConstant_circleWindingNumber.comp_continuous hu)
    ⟨a, Set.left_mem_Icc.mpr hab⟩) ⟨b, Set.right_mem_Icc.mpr hab⟩).symm

private lemma euclideanSpace_inner_single_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) (p : ι) : ⟪PiLp.single 2 p (1 : ℂ), x⟫_ℂ = x p := by
  rw [PiLp.inner_apply, Finset.sum_eq_single p] <;> simp +contextual

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) : x = ∑ p : ι, x p • PiLp.single 2 p (1 : ℂ) := by
  ext p; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p] <;>
    simp +contextual [PiLp.smul_apply, eq_comm]

private lemma geom_2x2_summable (z w : ℂ) (hz : ‖z‖ < 1) (a : Fin 2) :
    Summable fun r : ℕ ↦ ‖(if a = 0 then z ^ r else w * z ^ r)‖ ^ 2 := by
  have hq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hbase : Summable fun r : ℕ ↦ (‖z‖ ^ 2) ^ r := summable_geometric_of_lt_one (sq_nonneg _) hq
  have heq (r : ℕ) : (‖z‖ ^ r) ^ 2 = (‖z‖ ^ 2) ^ r := by rw [← pow_mul, mul_comm r 2, pow_mul]
  rcases fin2_cases a with rfl | rfl
  · simpa only [↓reduceIte, norm_pow, heq] using hbase
  · simpa only [Fin.reduceEq, ↓reduceIte, norm_mul, norm_pow, mul_pow, heq] using
      hbase.mul_left (‖w‖ ^ 2)

end Helpers

section ExactSemiInfiniteKernels

private lemma blochFourierCoeff_2x2_aux (A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ))
    {α : ℤ} (hα : α ≠ 0) (M0 : Matrix (Fin 2) (Fin 2) ℂ)
    (h01 : (continuousMatrixEntry A 0 1 : UnitAddCircle → ℂ) = (fourier (T := 1) α : _ → ℂ))
    (hother : ∀ a b : Fin 2, ¬(a = 0 ∧ b = 1) →
      (continuousMatrixEntry A a b : UnitAddCircle → ℂ) = fun _ ↦ M0 a b)
    (hM0 : M0 0 1 = 0) (j : ℤ) :
    blochFourierCoeff A j = if j = 0 then M0 else if j = -α then !![0, (1 : ℂ); 0, 0] else 0 := by
  ext a b; rw [blochFourierCoeff_entry]
  by_cases hab : a = 0 ∧ b = 1
  · rcases hab with ⟨rfl, rfl⟩; rw [h01, fourier_sub_neg_eq]
    by_cases hj0 : j = 0 <;> by_cases hja : j = -α <;> simp_all
  · rw [hother a b hab, fourierCoeff_const_fn]
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      by_cases hj0 : j = 0 <;> by_cases hja : j = -α <;> simp_all

/-- Exact Fourier coefficients of the upper `2 × 2` block `sublatticeUpperBlock`. -/
theorem blochFourierCoeff_sublatticeUpperBlock (j : ℤ) :
    blochFourierCoeff sublatticeUpperBlock j =
      if j = 0 then !![(9 / 10 : ℂ), 0; 1, 1] else if j = -1 then !![0, (1 : ℂ); 0, 0] else 0 :=
  blochFourierCoeff_2x2_aux sublatticeUpperBlock (by norm_num) !![(9 / 10 : ℂ), 0; 1, 1]
    (funext fun t ↦ by simp) (fun a b hab ↦ funext fun t ↦ by
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp_all)
    (by simp) j

/-- Exact Fourier coefficients of the lower `2 × 2` block `sublatticeLowerBlock α x y` for
nonzero `α`. -/
theorem blochFourierCoeff_sublatticeLowerBlock {α : ℤ} (hα : α ≠ 0) (x y : ℝ) (j : ℤ) :
    blochFourierCoeff (sublatticeLowerBlock α x y) j =
      if j = 0 then !![-(9 / 10 : ℂ), 0; (x : ℂ), (y : ℂ)]
      else if j = -α then !![0, (1 : ℂ); 0, 0] else 0 :=
  blochFourierCoeff_2x2_aux (sublatticeLowerBlock α x y) hα
    !![-(9 / 10 : ℂ), 0; (x : ℂ), (y : ℂ)] (funext fun t ↦ by simp) (fun a b hab ↦ funext fun t ↦ by
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp_all)
    (by simp) j

@[simp]
theorem reflectedSymbol_sublatticeLowerBlock (α : ℤ) (x y : ℝ) :
    reflectedSymbol (sublatticeLowerBlock α x y) = sublatticeLowerBlock (-α) x y := by
  ext t i j; simp only [reflectedSymbol_apply, sublatticeLowerBlock_apply, fourier_neg]
  split_ifs <;> simp

/-- Upper-cell nearest-neighbor hopping matrix `E_{0,3}` appearing at `j = -1` for `α = -1`. -/
def sublatticeHMinusNeg1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 3 then 1 else 0

theorem sublatticeHMinusNeg1_def :
    sublatticeHMinusNeg1 =
      Matrix.of fun i j : Fin 4 ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 3 then 1 else 0 := by
  simp only [sublatticeHMinusNeg1]

@[simp]
theorem sublatticeHMinusNeg1_apply (i j : Fin 4) :
    sublatticeHMinusNeg1 i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 3 then 1 else 0 := by
  simp only [sublatticeHMinusNeg1, Matrix.of_apply]

/-- Lower-cell nearest-neighbor hopping matrix `E_{2,1}` appearing at `j = 1` for `α = -1`. -/
def sublatticeHMinusPos1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 else 0

theorem sublatticeHMinusPos1_def :
    sublatticeHMinusPos1 =
      Matrix.of fun i j : Fin 4 ↦ if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 else 0 := by
  simp only [sublatticeHMinusPos1]

@[simp]
theorem sublatticeHMinusPos1_apply (i j : Fin 4) :
    sublatticeHMinusPos1 i j = if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 else 0 := by
  simp only [sublatticeHMinusPos1, Matrix.of_apply]

/-- Exact real-space Fourier coefficients of `sublatticeModelSymbol (-1) x y`. -/
theorem blochFourierCoeff_sublatticeModelSymbol_neg_one (x y : ℝ) (j : ℤ) :
    blochFourierCoeff (sublatticeModelSymbol (-1) x y) j =
      if j = 0 then sublatticeH0 x y else if j = -1 then sublatticeHMinusNeg1
      else if j = 1 then sublatticeHMinusPos1 else 0 := by
  ext a b; rw [blochFourierCoeff_entry]
  by_cases h03 : a = 0 ∧ b = 3
  · rcases h03 with ⟨rfl, rfl⟩
    rw [show (continuousMatrixEntry (sublatticeModelSymbol (-1) x y) 0 3 : UnitAddCircle → ℂ) =
      (fourier (T := 1) 1 : _ → ℂ) from funext fun t ↦ by simp, fourier_sub_neg_eq]
    by_cases hj0 : j = 0 <;> by_cases hjm : j = -1 <;> by_cases hjp : j = 1 <;> simp [hj0, hjm, hjp]
  · by_cases h21 : a = 2 ∧ b = 1
    · rcases h21 with ⟨rfl, rfl⟩
      rw [show (continuousMatrixEntry (sublatticeModelSymbol (-1) x y) 2 1 : UnitAddCircle → ℂ) =
        (fourier (T := 1) (-1) : _ → ℂ) from funext fun t ↦ by simp, fourier_sub_neg_eq]
      by_cases hj0 : j = 0 <;> by_cases hjm : j = -1 <;> by_cases hjp : j = 1 <;>
        simp [hj0, hjm, hjp]
    · rw [show (continuousMatrixEntry (sublatticeModelSymbol (-1) x y) a b : UnitAddCircle → ℂ) =
          fun _ ↦ sublatticeH0 x y a b from funext fun t ↦ by
        rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases b with rfl | rfl | rfl | rfl <;> simp_all, fourierCoeff_const_fn]
      rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
        by_cases hj0 : j = 0 <;> by_cases hjm : j = -1 <;> by_cases hjp : j = 1 <;> simp_all

private lemma ker_2x2_pos_eq_bot (A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ))
    (a b c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (hc0 : blochFourierCoeff A 0 = !![a, 0; b, c])
    (hcm1 : blochFourierCoeff A (-1) = !![0, (1 : ℂ); 0, 0]) (hcp1 : blochFourierCoeff A 1 = 0) :
    LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    continuousBlockToeplitz_range_one_eq_zero_iff hM] at hf
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  have hrow1 (r : ℕ) : b * ⟪siteBasisVec 2 r 0, f⟫_ℂ + c * ⟪siteBasisVec 2 r 1, f⟫_ℂ = 0 := by
    have hz := hf r 1; rw [hcm1, hc0, hcp1] at hz
    simpa [Fin.sum_univ_two] using hz
  have hind : ∀ r : ℕ, ⟪siteBasisVec 2 r 0, f⟫_ℂ = 0 ∧ ⟪siteBasisVec 2 r 1, f⟫_ℂ = 0 := fun r ↦ by
    induction r with
    | zero =>
      have hz := hf 0 0; rw [hcm1, hc0, hcp1] at hz; simp only [↓reduceIte, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.zero_apply, zero_mul, add_zero, zero_add] at hz
      have h0 : ⟪siteBasisVec 2 0 0, f⟫_ℂ = 0 := (mul_eq_zero.mp hz).resolve_left ha
      exact ⟨h0, (mul_eq_zero.mp (by simpa [h0] using hrow1 0)).resolve_left hc⟩
    | succ s ih =>
      have hz := hf (s + 1) 0; rw [hcm1, hc0, hcp1] at hz; simp only [Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, zero_mul,
        add_zero, zero_add, one_mul] at hz
      rw [ih.2, zero_add] at hz
      have h0 : ⟪siteBasisVec 2 (s + 1) 0, f⟫_ℂ = 0 := (mul_eq_zero.mp hz).resolve_left ha
      exact ⟨h0, (mul_eq_zero.mp (by simpa [h0] using hrow1 (s + 1))).resolve_left hc⟩
  intro r i; rcases fin2_cases i with rfl | rfl <;> [exact (hind r).1; exact (hind r).2]

private lemma ker_2x2_neg_recurrence (A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ))
    (a b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (hc0 : blochFourierCoeff A 0 = !![a, 0; b, c])
    (hcm1 : blochFourierCoeff A (-1) = 0) (hcp1 : blochFourierCoeff A 1 = !![0, (1 : ℂ); 0, 0])
    {f : VecHardySpace (EuclideanSpace ℂ (Fin 2))} (hf : continuousBlockToeplitz A f = 0) (r : ℕ) :
    ⟪siteBasisVec 2 r 0, f⟫_ℂ = (a * c / b) ^ r * ⟪siteBasisVec 2 0 0, f⟫_ℂ ∧
    ⟪siteBasisVec 2 r 1, f⟫_ℂ = -(b / c) * ⟪siteBasisVec 2 r 0, f⟫_ℂ := by
  rw [continuousBlockToeplitz_range_one_eq_zero_iff hM] at hf
  have hrow1 (k : ℕ) : ⟪siteBasisVec 2 k 1, f⟫_ℂ = -(b / c) * ⟪siteBasisVec 2 k 0, f⟫_ℂ := by
    have hz := hf k 1; rw [hcm1, hc0, hcp1] at hz
    simp only [Fin.sum_univ_two, Matrix.zero_apply, zero_mul, add_zero, ite_self, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, zero_add] at hz
    field_simp [hc]; linear_combination hz
  induction r with
  | zero => exact ⟨by simp, hrow1 0⟩
  | succ s ih =>
    have hz := hf s 0; rw [hcm1, hc0, hcp1] at hz
    simp only [Fin.sum_univ_two, Matrix.zero_apply, zero_mul, add_zero, ite_self, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, one_mul] at hz
    rw [hrow1 (s + 1)] at hz
    have h0' : ⟪siteBasisVec 2 (s + 1) 0, f⟫_ℂ = (a * c / b) * ⟪siteBasisVec 2 s 0, f⟫_ℂ := by
      have hmul : b * ⟪siteBasisVec 2 (s + 1) 0, f⟫_ℂ = a * c * ⟪siteBasisVec 2 s 0, f⟫_ℂ := by
        have h' := congrArg (c * ·) hz; field_simp [hc] at h'; linear_combination -h'
      field_simp [hb]; linear_combination hmul
    exact ⟨by rw [h0', ih.1, pow_succ', mul_assoc], by rw [hrow1 (s + 1)]⟩

private lemma ker_2x2_neg_eq_bot (A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ))
    (a b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) (hr : 1 ≤ ‖a * c / b‖)
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (hc0 : blochFourierCoeff A 0 = !![a, 0; b, c])
    (hcm1 : blochFourierCoeff A (-1) = 0) (hcp1 : blochFourierCoeff A 1 = !![0, (1 : ℂ); 0, 0]) :
    LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  have hnorm : ∀ r : ℕ, ‖⟪siteBasisVec 2 0 0, f⟫_ℂ‖ ≤ ‖⟪siteBasisVec 2 r 0, f⟫_ℂ‖ := fun r ↦ by
    rw [(ker_2x2_neg_recurrence A a b c hb hc hM hc0 hcm1 hcp1 hf r).1, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)
  have h00 : ⟪siteBasisVec 2 0 0, f⟫_ℂ = 0 := norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (hardyCoeff_tendsto_zero f 0) hnorm)
    (norm_nonneg _))
  intro r i; rcases ker_2x2_neg_recurrence A a b c hb hc hM hc0 hcm1 hcp1 hf r with ⟨h1, h2⟩
  rcases fin2_cases i with rfl | rfl <;> simp [h1, h2, h00]

private lemma ker_2x2_neg_eq_span (A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ))
    (a b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (hc0 : blochFourierCoeff A 0 = !![a, 0; b, c])
    (hcm1 : blochFourierCoeff A (-1) = 0) (hcp1 : blochFourierCoeff A 1 = !![0, (1 : ℂ); 0, 0])
    (v : VecHardySpace (EuclideanSpace ℂ (Fin 2)))
    (hv : ∀ r : ℕ, ⟪siteBasisVec 2 r 0, v⟫_ℂ = (a * c / b) ^ r ∧
      ⟪siteBasisVec 2 r 1, v⟫_ℂ = -(b / c) * (a * c / b) ^ r) :
    LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = Submodule.span ℂ {v} := by
  have hzero : continuousBlockToeplitz A v = 0 := by
    rw [continuousBlockToeplitz_range_one_eq_zero_iff hM]; intro r i
    rw [hcm1, hc0, hcp1]
    rcases fin2_cases i with rfl | rfl <;>
      simp only [Fin.sum_univ_two, Matrix.zero_apply, zero_mul, add_zero, zero_add, ite_self,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        Fin.isValue]
    · rw [(hv r).1, (hv (r + 1)).2, pow_succ']; field_simp [hb, hc]; ring
    · rw [(hv r).1, (hv r).2]; field_simp [hc]; ring
  ext f; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  refine ⟨fun hf ↦ ⟨⟪siteBasisVec 2 0 0, f⟫_ℂ, ?_⟩,
    fun ⟨d, hd⟩ ↦ by rw [← hd, map_smul, hzero, smul_zero]⟩
  rw [← sub_eq_zero, eq_zero_iff_forall_inner_siteBasisVec_eq_zero]; intro r i
  rcases ker_2x2_neg_recurrence A a b c hb hc hM hc0 hcm1 hcp1 hf r with ⟨h1, h2⟩
  rw [inner_sub_right, inner_smul_right]
  rcases fin2_cases i with rfl | rfl <;> simp only [h1, h2, (hv r).1, (hv r).2] <;> ring

private lemma upperBlock_finiteRange :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff sublatticeUpperBlock j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_sublatticeUpperBlock]; split_ifs <;> first | omega | rfl

private lemma lowerBlock_finiteRange {α : ℤ} (hα : α = 1 ∨ α = -1) (x y : ℝ) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (sublatticeLowerBlock α x y) j = 0 := fun j hj ↦ by
  have hne : α ≠ 0 := by rcases hα with rfl | rfl <;> norm_num
  rw [blochFourierCoeff_sublatticeLowerBlock hne]; split_ifs <;> rcases hα with rfl | rfl <;>
    first | omega | rfl

/-- The semi-infinite upper-block Toeplitz operator `T_{h₁}` has trivial kernel. -/
theorem ker_continuousBlockToeplitz_sublatticeUpperBlock_eq_bot :
    LinearMap.ker (continuousBlockToeplitz sublatticeUpperBlock :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = ⊥ :=
  ker_2x2_pos_eq_bot sublatticeUpperBlock (9 / 10 : ℂ) 1 1 (by norm_num) (by norm_num)
    upperBlock_finiteRange (by simp [blochFourierCoeff_sublatticeUpperBlock])
    (by simp [blochFourierCoeff_sublatticeUpperBlock])
    (by simp [blochFourierCoeff_sublatticeUpperBlock])

theorem upperReflected_summable :
    ∀ a : Fin 2, Summable fun r : ℕ ↦
      ‖(if a = 0 then (9 / 10 : ℂ) ^ r else -((9 / 10 : ℂ) ^ r))‖ ^ 2 := fun a ↦ by
  simpa using geom_2x2_summable (9 / 10 : ℂ) (-1 : ℂ)
    (by rw [show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num) a

/-- Explicit semi-infinite zero mode `v_r = (9/10)^r (1, -1)` of `T_{\tilde{h₁}}`. -/
def sublatticeUpperReflectedZeroMode : VecHardySpace (EuclideanSpace ℂ (Fin 2)) :=
  vecHardyOfSeq (fun r a ↦ if a = 0 then (9 / 10 : ℂ) ^ r else -((9 / 10 : ℂ) ^ r))
    upperReflected_summable

theorem sublatticeUpperReflectedZeroMode_def :
    sublatticeUpperReflectedZeroMode =
      vecHardyOfSeq (fun r a ↦ if a = 0 then (9 / 10 : ℂ) ^ r else -((9 / 10 : ℂ) ^ r))
        upperReflected_summable := by simp only [sublatticeUpperReflectedZeroMode]

theorem inner_siteBasisVec_sublatticeUpperReflectedZeroMode (r : ℕ) (a : Fin 2) :
    ⟪siteBasisVec 2 r a, sublatticeUpperReflectedZeroMode⟫_ℂ =
      if a = 0 then (9 / 10 : ℂ) ^ r else -((9 / 10 : ℂ) ^ r) := by
  rw [sublatticeUpperReflectedZeroMode_def, inner_siteBasisVec_vecHardyOfSeq]

theorem sublatticeUpperReflectedZeroMode_ne_zero : sublatticeUpperReflectedZeroMode ≠ 0 := by
  intro h; have hc := congrArg (⟪siteBasisVec 2 0 0, ·⟫_ℂ) h
  rw [inner_siteBasisVec_sublatticeUpperReflectedZeroMode, inner_zero_right] at hc; simp at hc

theorem ker_continuousBlockToeplitz_reflected_sublatticeUpperBlock_eq_span :
    LinearMap.ker (continuousBlockToeplitz (reflectedSymbol sublatticeUpperBlock) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) =
      Submodule.span ℂ {sublatticeUpperReflectedZeroMode} :=
  ker_2x2_neg_eq_span (reflectedSymbol sublatticeUpperBlock) (9 / 10 : ℂ) 1 1 (by norm_num)
    (by norm_num) (finiteRange_reflected upperBlock_finiteRange)
    (by simp [blochFourierCoeff_sublatticeUpperBlock])
    (by simp [blochFourierCoeff_sublatticeUpperBlock])
    (by simp [blochFourierCoeff_sublatticeUpperBlock]) sublatticeUpperReflectedZeroMode fun r ↦ by
      rw [inner_siteBasisVec_sublatticeUpperReflectedZeroMode,
        inner_siteBasisVec_sublatticeUpperReflectedZeroMode]; norm_num

theorem finrank_ker_reflected_sublatticeUpperBlock :
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz
      (reflectedSymbol sublatticeUpperBlock) : VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2)))) = 1 := by
  rw [ker_continuousBlockToeplitz_reflected_sublatticeUpperBlock_eq_span]
  exact finrank_span_singleton sublatticeUpperReflectedZeroMode_ne_zero

/-- Exact boundary nullity `splittingNullity sublatticeUpperBlock = 1`. -/
theorem splittingNullity_sublatticeUpperBlock : splittingNullity sublatticeUpperBlock = 1 := by
  rw [splittingNullity_def, ker_continuousBlockToeplitz_sublatticeUpperBlock_eq_bot, finrank_bot,
    finrank_ker_reflected_sublatticeUpperBlock]

/-- For `y ≠ 0`, `ker T_{h₂(α=1)} = ⊥`. -/
theorem ker_continuousBlockToeplitz_sublatticeLowerBlock_one_eq_bot (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    LinearMap.ker (continuousBlockToeplitz (sublatticeLowerBlock 1 x y) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = ⊥ :=
  ker_2x2_pos_eq_bot (sublatticeLowerBlock 1 x y) (-(9 / 10 : ℂ)) (x : ℂ) (y : ℂ)
    (by norm_num) (Complex.ofReal_ne_zero.mpr hy) (lowerBlock_finiteRange (Or.inl rfl) x y)
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (1 : ℤ) ≠ 0)])
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (1 : ℤ) ≠ 0)])
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (1 : ℤ) ≠ 0)])

/-- For `0 < x < 0.9 * y`, `ker T_{h₂(α=-1)} = ⊥`. -/
theorem ker_continuousBlockToeplitz_sublatticeLowerBlock_neg_one_eq_bot {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x < (9 / 10 : ℝ) * y) :
    LinearMap.ker (continuousBlockToeplitz (sublatticeLowerBlock (-1) x y) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
  refine ker_2x2_neg_eq_bot (sublatticeLowerBlock (-1) x y) (-(9 / 10 : ℂ)) (x : ℂ) (y : ℂ)
    (Complex.ofReal_ne_zero.mpr hx.ne') (Complex.ofReal_ne_zero.mpr hy.ne') ?_
    (lowerBlock_finiteRange (Or.inr rfl) x y)
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (-1 : ℤ) ≠ 0)])
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (-1 : ℤ) ≠ 0)])
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (-1 : ℤ) ≠ 0)])
  rw [show (-(9 / 10 : ℂ)) * (y : ℂ) / (x : ℂ) = -(((9 / 10 : ℝ) * y / x : ℝ) : ℂ) by
    push_cast; ring, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    le_div_iff₀ hx]
  linarith

theorem lowerZeroMode_summable {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) (a : Fin 2) :
    Summable fun r : ℕ ↦ ‖(if a = 0 then (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r
      else -((x : ℂ) / (y : ℂ)) * (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r)‖ ^ 2 := by
  have hz : ‖(-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ)))‖ < 1 := by
    rw [norm_neg, show (9 / 10 : ℂ) * (y : ℂ) / (x : ℂ) = (((9 / 10 : ℝ) * y / x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_one hx]
    exact hxy
  exact geom_2x2_summable _ (-((x : ℂ) / (y : ℂ))) hz a

/-- Explicit semi-infinite zero mode of `T_{h₂(α=-1)}` for `0.9 * y < x`. -/
def sublatticeLowerZeroMode {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) : VecHardySpace (EuclideanSpace ℂ (Fin 2)) :=
  vecHardyOfSeq (fun r a ↦ if a = 0 then (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r
      else -((x : ℂ) / (y : ℂ)) * (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r)
    (lowerZeroMode_summable hx hy hxy)

theorem sublatticeLowerZeroMode_def {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) :
    sublatticeLowerZeroMode hx hy hxy =
      vecHardyOfSeq (fun r a ↦ if a = 0 then (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r
        else -((x : ℂ) / (y : ℂ)) * (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r)
      (lowerZeroMode_summable hx hy hxy) := by simp only [sublatticeLowerZeroMode]

theorem inner_siteBasisVec_sublatticeLowerZeroMode {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) (r : ℕ) (a : Fin 2) :
    ⟪siteBasisVec 2 r a, sublatticeLowerZeroMode hx hy hxy⟫_ℂ =
      if a = 0 then (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r
      else -((x : ℂ) / (y : ℂ)) * (-((9 / 10 : ℂ) * (y : ℂ) / (x : ℂ))) ^ r := by
  rw [sublatticeLowerZeroMode_def, inner_siteBasisVec_vecHardyOfSeq]

theorem sublatticeLowerZeroMode_ne_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) : sublatticeLowerZeroMode hx hy hxy ≠ 0 := by
  intro h; have hc := congrArg (⟪siteBasisVec 2 0 0, ·⟫_ℂ) h
  rw [inner_siteBasisVec_sublatticeLowerZeroMode, inner_zero_right] at hc; simp at hc

theorem ker_continuousBlockToeplitz_sublatticeLowerBlock_neg_one_eq_span {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : (9 / 10 : ℝ) * y < x) :
    LinearMap.ker (continuousBlockToeplitz (sublatticeLowerBlock (-1) x y) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2))) =
      Submodule.span ℂ {sublatticeLowerZeroMode hx hy hxy} :=
  ker_2x2_neg_eq_span (sublatticeLowerBlock (-1) x y) (-(9 / 10 : ℂ)) (x : ℂ) (y : ℂ)
    (Complex.ofReal_ne_zero.mpr hx.ne') (Complex.ofReal_ne_zero.mpr hy.ne')
    (lowerBlock_finiteRange (Or.inr rfl) x y)
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (-1 : ℤ) ≠ 0)])
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (-1 : ℤ) ≠ 0)])
    (by simp [blochFourierCoeff_sublatticeLowerBlock (by norm_num : (-1 : ℤ) ≠ 0)])
    (sublatticeLowerZeroMode hx hy hxy) fun r ↦ by
      rw [inner_siteBasisVec_sublatticeLowerZeroMode, inner_siteBasisVec_sublatticeLowerZeroMode]
      simp only [↓reduceIte, Fin.reduceEq]; constructor <;> ring

theorem finrank_ker_sublatticeLowerBlock_neg_one_gt {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (9 / 10 : ℝ) * y < x) :
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (sublatticeLowerBlock (-1) x y) :
      VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2)))) = 1 := by
  rw [ker_continuousBlockToeplitz_sublatticeLowerBlock_neg_one_eq_span hx hy hxy]
  exact finrank_span_singleton (sublatticeLowerZeroMode_ne_zero hx hy hxy)

/-- Exact boundary nullity of the lower `2 × 2` block `sublatticeLowerBlock α x y`. -/
theorem splittingNullity_sublatticeLowerBlock {α : ℤ} (hα : α = 1 ∨ α = -1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ (9 / 10 : ℝ) * y) :
    splittingNullity (sublatticeLowerBlock α x y) =
      if (9 / 10 : ℝ) * y < x then 1 else 0 := by
  rw [splittingNullity_def, reflectedSymbol_sublatticeLowerBlock]
  have hneg : Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz
      (sublatticeLowerBlock (-1) x y) : VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 2)))) =
      if (9 / 10 : ℝ) * y < x then 1 else 0 := by
    split_ifs with hgt
    · exact finrank_ker_sublatticeLowerBlock_neg_one_gt hx hy hgt
    · rw [ker_continuousBlockToeplitz_sublatticeLowerBlock_neg_one_eq_bot hx hy
        (lt_of_le_of_ne (not_lt.mp hgt) hxy), finrank_bot]
  rcases hα with rfl | rfl
  · rw [ker_continuousBlockToeplitz_sublatticeLowerBlock_one_eq_bot x hy.ne', finrank_bot,
      zero_add]; exact hneg
  · rw [show (-(-1 : ℤ)) = 1 by norm_num,
      ker_continuousBlockToeplitz_sublatticeLowerBlock_one_eq_bot x hy.ne', finrank_bot, add_zero]
    exact hneg

/-- Exact total boundary nullity `K = splittingNullity (sublatticeModelSymbol α x y)` (`K = 2`
for `0.9 * y < x`, `K = 1` for `0 < x < 0.9 * y`). -/
theorem splittingNullity_sublatticeModelSymbol {α : ℤ} (hα : α = 1 ∨ α = -1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ (9 / 10 : ℝ) * y) :
    splittingNullity (sublatticeModelSymbol α x y) =
      if (9 / 10 : ℝ) * y < x then 2 else 1 := by
  rw [sublatticeModelSymbol_eq_offDiag, splittingNullity_sublatticeOffDiagSymbol
    sublatticeUpperBlock_det_ne_zero ((sublatticeLowerBlock_det_ne_zero_iff hα hx hy).mpr hxy),
    splittingNullity_sublatticeUpperBlock, splittingNullity_sublatticeLowerBlock hα hx hy hxy]
  split_ifs <;> norm_num

/-- Exact semi-infinite kernel dimensions for `T_H`, `T_{\tilde{H}}`, `T_H†`, and
`T_{\tilde{H}}†` of `sublatticeModelSymbol α x y` (`α = ±1`, `x, y > 0`, `x ≠ 0.9 y`). -/
theorem finrank_ker_sublatticeModelSymbol {α : ℤ} (hα : α = 1 ∨ α = -1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ (9 / 10 : ℝ) * y) :
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (sublatticeModelSymbol α x y) :
        VecHardySpace (EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 4)))) =
      (if α = -1 ∧ (9 / 10 : ℝ) * y < x then 1 else 0) ∧
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz
        (reflectedSymbol (sublatticeModelSymbol α x y)) :
        VecHardySpace (EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 4)))) =
      (if α = 1 then (if (9 / 10 : ℝ) * y < x then 2 else 1) else 1) ∧
    Module.finrank ℂ (LinearMap.ker
        ((continuousBlockToeplitz (sublatticeModelSymbol α x y)).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 4)))) =
      (if α = 1 ∧ (9 / 10 : ℝ) * y < x then 2 else 1) ∧
    Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz
        (reflectedSymbol (sublatticeModelSymbol α x y))).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 4)))) =
      (if α = -1 ∧ (9 / 10 : ℝ) * y < x then 1 else 0) := by
  have hdet : ∀ t, (sublatticeModelSymbol α x y t).det ≠ 0 :=
    (sublatticeModelSymbol_det_ne_zero_iff hα hx hy).mpr hxy
  have hdet_ref : ∀ t, (reflectedSymbol (sublatticeModelSymbol α x y) t).det ≠ 0 := fun t ↦ by
    rw [reflectedSymbol_apply]; exact hdet (-t)
  have hind := (index_continuousBlockToeplitz hdet).symm.trans
    (index_continuousBlockToeplitz_eq_finrank_sub hdet)
  have hind_ref := (index_continuousBlockToeplitz hdet_ref).symm.trans
    (index_continuousBlockToeplitz_eq_finrank_sub hdet_ref)
  rw [winding_sublatticeModelSymbol α hx.le hy.le hxy] at hind
  rw [circleWindingNumber_det_reflectedSymbol hdet,
    winding_sublatticeModelSymbol α hx.le hy.le hxy] at hind_ref
  have hker : Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz
      (sublatticeModelSymbol α x y) : VecHardySpace (EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 4)))) =
      if α = -1 ∧ (9 / 10 : ℝ) * y < x then 1 else 0 := by
    have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz
        (sublatticeLowerBlock α x y) : VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 2)))) :=
      (isFredholm_continuousBlockToeplitz_iff.mpr
        ((sublatticeLowerBlock_det_ne_zero_iff hα hx hy).mpr hxy)).finite_ker
    have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz sublatticeUpperBlock :
        VecHardySpace (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 2)))) :=
      (isFredholm_continuousBlockToeplitz_iff.mpr sublatticeUpperBlock_det_ne_zero).finite_ker
    rw [show (continuousBlockToeplitz (sublatticeModelSymbol α x y) :
          VecHardySpace (EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin 4))) =
        (continuousBlockToeplitz (sublatticeOffDiagSymbol sublatticeUpperBlock
          (sublatticeLowerBlock α x y)) :
          VecHardySpace (EuclideanSpace ℂ (Fin (2 + 2))) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin (2 + 2)))) from by
        rw [sublatticeModelSymbol_eq_offDiag]]
    rw [(kerSublatticeOffDiagEquiv sublatticeUpperBlock (sublatticeLowerBlock α x y)).finrank_eq,
      Module.finrank_prod, ker_continuousBlockToeplitz_sublatticeUpperBlock_eq_bot,
      finrank_bot, add_zero]
    rcases hα with rfl | rfl
    · simp [ker_continuousBlockToeplitz_sublatticeLowerBlock_one_eq_bot x hy.ne']
    · by_cases hgt : (9 / 10 : ℝ) * y < x
      · simp [hgt, finrank_ker_sublatticeLowerBlock_neg_one_gt hx hy hgt]
      · simp [hgt, ker_continuousBlockToeplitz_sublatticeLowerBlock_neg_one_eq_bot hx hy
          (lt_of_le_of_ne (not_lt.mp hgt) hxy)]
  have hker_ref : Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz
      (reflectedSymbol (sublatticeModelSymbol α x y)) :
      VecHardySpace (EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 4)))) =
      if α = 1 then (if (9 / 10 : ℝ) * y < x then 2 else 1) else 1 := by
    have hsp := splittingNullity_sublatticeModelSymbol hα hx hy hxy
    rw [splittingNullity_def, hker] at hsp
    rcases hα with rfl | rfl <;> by_cases hgt : (9 / 10 : ℝ) * y < x <;> simp [hgt] at hsp ⊢ <;>
      omega
  refine ⟨hker, hker_ref, ?_, ?_⟩ <;> rcases hα with rfl | rfl <;>
    by_cases hgt : (9 / 10 : ℝ) * y < x <;> simp [hker, hker_ref, hgt] at hind hind_ref ⊢ <;> omega

end ExactSemiInfiniteKernels

section BoundaryLocalizationAnalysis

/-- Explicit right-boundary eigenvector `(0, 1, 0, √y)` supported at `r = m` of `H_m` (`α = 1`). -/
def sublatticeFiniteRightBoundaryEigenvector (y : ℝ) (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin 4) :=
  WithLp.toLp 2 fun p : Fin (m + 1) × Fin 4 ↦
    if (p.1 : ℕ) = m then if p.2 = 1 then 1 else if p.2 = 3 then (Real.sqrt y : ℂ) else 0 else 0

theorem sublatticeFiniteRightBoundaryEigenvector_def (y : ℝ) (m : ℕ) :
    sublatticeFiniteRightBoundaryEigenvector y m = WithLp.toLp 2 fun p : Fin (m + 1) × Fin 4 ↦
      if (p.1 : ℕ) = m then if p.2 = 1 then 1 else if p.2 = 3 then (Real.sqrt y : ℂ) else 0
      else 0 := by simp only [sublatticeFiniteRightBoundaryEigenvector]

@[simp]
theorem sublatticeFiniteRightBoundaryEigenvector_apply (y : ℝ) (m : ℕ)
    (r : Fin (m + 1)) (a : Fin 4) :
    sublatticeFiniteRightBoundaryEigenvector y m (r, a) =
      if (r : ℕ) = m then
        if a = 1 then 1 else if a = 3 then (Real.sqrt y : ℂ) else 0
      else 0 := by simp only [sublatticeFiniteRightBoundaryEigenvector, WithLp.ofLp_toLp]

theorem sublatticeFiniteRightBoundaryEigenvector_ne_zero (y : ℝ) (m : ℕ) :
    sublatticeFiniteRightBoundaryEigenvector y m ≠ 0 := by
  intro h; have hc := congrFun (congrArg WithLp.ofLp h) (⟨m, Nat.lt_succ_self m⟩, 1); simp at hc

/-- **Line 188 Right-Eigenvector Localization Counterexample (`hidden_arxiv_v4.tex:188`)**:
Line 188 asserts that in both cases of `α = 1` *"all eigenstates are localized at the left
boundary."* Every right eigenvector `v` of `H_m` vanishes at `r = 0` (when `m ≥ 1` and
`x ≠ 9 + 10 y`, or unconditionally for `m ≥ 2`), and `sublatticeFiniteRightBoundaryEigenvector y m`
is a nonzero right eigenvector at `λ = √y` supported strictly at the right boundary `r = m`. -/
theorem sublatticeFinite_l188_rightEigenvector_counterexample {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {m : ℕ} (hm : (x ≠ 9 + 10 * y ∧ 1 ≤ m) ∨ 2 ≤ m) :
    (∀ (lam : ℂ) (v : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)),
      blockFiniteSection (sublatticeModelSymbol 1 x y) m v = lam • v →
      (∀ a : Fin 4, v (0, a) = 0) ∧
      (∀ r : Fin (m + 1), (r : ℕ) + 1 < m → ∀ a : Fin 4, v (r, a) = 0) ∧
      (x ≠ 9 + 10 * y → ∀ r : Fin (m + 1), (r : ℕ) < m → ∀ a : Fin 4, v (r, a) = 0)) ∧
    (sublatticeFiniteRightBoundaryEigenvector y m ≠ 0 ∧
      blockFiniteSection (sublatticeModelSymbol 1 x y) m
          (sublatticeFiniteRightBoundaryEigenvector y m) =
        (Real.sqrt y : ℂ) • sublatticeFiniteRightBoundaryEigenvector y m ∧
      ∀ (r : Fin (m + 1)) (a : Fin 4), (r : ℕ) < m →
        sublatticeFiniteRightBoundaryEigenvector y m (r, a) = 0) := by
  refine ⟨fun lam v hv ↦ ?_, sublatticeFiniteRightBoundaryEigenvector_ne_zero y m, ?_, ?_⟩
  · refine ⟨fun a ↦ ?_,
      fun r hr a ↦ sublatticeFinite_rightEigenvector_eq_zero_of_lt_pred hx hy m lam v hv r hr a,
      fun hne r hr a ↦ sublatticeFinite_rightEigenvector_eq_zero_of_lt hx hy hne m lam v hv r hr a⟩
    rcases hm with ⟨hne, hm1⟩ | hm2
    · exact sublatticeFinite_rightEigenvector_eq_zero_of_lt hx hy hne m lam v hv 0 hm1 a
    · exact sublatticeFinite_rightEigenvector_eq_zero_of_lt_pred hx hy m lam v hv 0 hm2 a
  · have hsq : (Real.sqrt y : ℂ) * (Real.sqrt y : ℂ) = (y : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hy.le]
    ext ⟨r, a⟩
    rw [← ContinuousLinearMap.coe_coe, ← toEuclideanLin_sublatticeFiniteMatrix,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [sublatticeFiniteMatrix_apply, sublatticeFiniteRightBoundaryEigenvector_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))]
    · simp only [Fin.sum_univ_four]
      by_cases hrm : (r : ℕ) = m
      · have hreq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm
        subst hreq; rcases fin4_cases a with rfl | rfl | rfl | rfl <;> simp [hsq]
      · have hne : (r : ℕ) ≠ (m : ℕ) + 1 := by have := r.isLt; omega
        rcases fin4_cases a with rfl | rfl | rfl | rfl <;> simp [Fin.ext_iff, hrm, hne]
    · exact fun c _ hc ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [show (c : ℕ) ≠ m from fun h ↦ hc (Fin.ext h)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · intro r a hr; rw [sublatticeFiniteRightBoundaryEigenvector_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr.ne)]

/-- Explicit left-boundary eigenvector `(w_0)^* = (√y (x - 9/10), √y (y + 81/100), 9x/10 + y,
y + 81/100)` supported strictly at `r = 0` for `(H_m)† w = √y w`. -/
def sublatticeFiniteLeftBoundaryVector (x y : ℝ) (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin 4) :=
  WithLp.toLp 2 fun p : Fin (m + 1) × Fin 4 ↦
    if (p.1 : ℕ) = 0 then
      if p.2 = 0 then (Real.sqrt y : ℂ) * ((x : ℂ) - 9 / 10)
      else if p.2 = 1 then (Real.sqrt y : ℂ) * ((y : ℂ) + 81 / 100)
      else if p.2 = 2 then (9 / 10 : ℂ) * (x : ℂ) + (y : ℂ) else (y : ℂ) + 81 / 100
    else 0

theorem sublatticeFiniteLeftBoundaryVector_def (x y : ℝ) (m : ℕ) :
    sublatticeFiniteLeftBoundaryVector x y m = WithLp.toLp 2 fun p : Fin (m + 1) × Fin 4 ↦
      if (p.1 : ℕ) = 0 then if p.2 = 0 then (Real.sqrt y : ℂ) * ((x : ℂ) - 9 / 10)
        else if p.2 = 1 then (Real.sqrt y : ℂ) * ((y : ℂ) + 81 / 100)
        else if p.2 = 2 then (9 / 10 : ℂ) * (x : ℂ) + (y : ℂ) else (y : ℂ) + 81 / 100
      else 0 := by simp only [sublatticeFiniteLeftBoundaryVector]

@[simp]
theorem sublatticeFiniteLeftBoundaryVector_apply (x y : ℝ) (m : ℕ)
    (r : Fin (m + 1)) (a : Fin 4) :
    sublatticeFiniteLeftBoundaryVector x y m (r, a) =
      if (r : ℕ) = 0 then
        if a = 0 then (Real.sqrt y : ℂ) * ((x : ℂ) - 9 / 10)
        else if a = 1 then (Real.sqrt y : ℂ) * ((y : ℂ) + 81 / 100)
        else if a = 2 then (9 / 10 : ℂ) * (x : ℂ) + (y : ℂ) else (y : ℂ) + 81 / 100
      else 0 := by simp only [sublatticeFiniteLeftBoundaryVector, WithLp.ofLp_toLp]

theorem sublatticeFiniteLeftBoundaryVector_ne_zero (x : ℝ) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    sublatticeFiniteLeftBoundaryVector x y m ≠ 0 := by
  intro h; have hc := congrFun (congrArg WithLp.ofLp h) (0, 3)
  simp only [sublatticeFiniteLeftBoundaryVector_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, PiLp.zero_apply] at hc
  have hr := congrArg Complex.re hc; simp at hr; linarith

/-- **Sharp L188 Localization Repair**: Every left eigenvector `(H_m)† w = λ w` (`α = 1`) is
localized at the left boundary (`w (r, a) = 0` for `r > 1` unconditionally, and for `r > 0` when
`x ≠ 9 + 10 y`), and `sublatticeFiniteLeftBoundaryVector x y m` is an explicit nonzero left
eigenvector at `λ = √y` supported strictly at `r = 0`. -/
theorem sublatticeFinite_leftEigenvector_localized_at_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (m : ℕ) :
    (∀ (lam : ℂ) (w : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)),
      (blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint w = lam • w →
      (∀ r : Fin (m + 1), 1 < (r : ℕ) → ∀ a : Fin 4, w (r, a) = 0) ∧
      (x ≠ 9 + 10 * y → ∀ r : Fin (m + 1), 0 < (r : ℕ) → ∀ a : Fin 4, w (r, a) = 0)) ∧
    (sublatticeFiniteLeftBoundaryVector x y m ≠ 0 ∧
      (blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint
          (sublatticeFiniteLeftBoundaryVector x y m) =
        (Real.sqrt y : ℂ) • sublatticeFiniteLeftBoundaryVector x y m ∧
      ∀ (r : Fin (m + 1)) (a : Fin 4), 0 < (r : ℕ) →
        sublatticeFiniteLeftBoundaryVector x y m (r, a) = 0) := by
  refine ⟨fun lam w hw ↦ ⟨sublatticeFinite_leftEigenvector_eq_zero_of_gt_succ hx hy m lam w hw,
      fun hne ↦ sublatticeFinite_leftEigenvector_eq_zero_of_gt hx hy hne m lam w hw⟩,
    sublatticeFiniteLeftBoundaryVector_ne_zero x hy.le m, ?_, ?_⟩
  · have hsq : (Real.sqrt y : ℂ) ^ 2 = (y : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hy.le]
    let wL := sublatticeFiniteLeftBoundaryVector x y m
    have hwL_sum : wL = ∑ b : Fin 4, wL (0, b) • PiLp.single 2 ((0 : Fin (m + 1)), b) (1 : ℂ) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single wL, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · exact fun c _ hc ↦ Finset.sum_eq_zero fun b _ ↦ by
          simp [wL, show (c : ℕ) ≠ 0 from fun h ↦ hc (Fin.ext h)]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    ext ⟨r, a⟩
    rw [← euclideanSpace_inner_single_left ((blockFiniteSection _ m).adjoint wL) (r, a),
      ContinuousLinearMap.adjoint_inner_right]
    conv_lhs => rw [hwL_sum]
    simp only [inner_sum, inner_smul_right]
    have hterm (b : Fin 4) : ⟪blockFiniteSection (sublatticeModelSymbol 1 x y) m
        (PiLp.single 2 (r, a) (1 : ℂ)), PiLp.single 2 ((0 : Fin (m + 1)), b) (1 : ℂ)⟫_ℂ =
        star (blochFourierCoeff (sublatticeModelSymbol 1 x y) (r : ℤ) b a) := by
      rw [← inner_conj_symm, inner_blockFiniteSection_single]; simp
    simp_rw [hterm, blochFourierCoeff_sublatticeModelSymbol_one]
    by_cases hr0 : (r : ℕ) = 0
    · have hreq : r = 0 := Fin.ext hr0; subst hreq
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, ↓reduceIte,
        Fin.sum_univ_four, sublatticeH0_apply, PiLp.smul_apply, smul_eq_mul, wL,
        sublatticeFiniteLeftBoundaryVector_apply]
      rcases fin4_cases a with rfl | rfl | rfl | rfl
      · simp; ring_nf; simp [hsq]
      · simp; ring_nf; simp [hsq]; ring
      · simp; ring
      · simp
    · have hrpos : (r : ℤ) ≠ 0 ∧ (r : ℤ) ≠ -1 := by omega
      simp [hrpos.2, wL, hr0]
  · intro r a hr; rw [sublatticeFiniteLeftBoundaryVector_apply,
      ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma sublatticeFiniteMatrix_conjTranspose_eq_transpose (x y : ℝ) (m : ℕ) :
    (sublatticeFiniteMatrix x y m)ᴴ = (sublatticeFiniteMatrix x y m)ᵀ := by
  ext ⟨r, a⟩ ⟨c, b⟩
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, sublatticeFiniteMatrix_apply]
  split_ifs <;> rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl <;> simp [sublatticeH0_apply,
      sublatticeHNeg1_apply]

private lemma toEuclideanLin_sublatticeFiniteMatrix_transpose (x y : ℝ) (m : ℕ) :
    Matrix.toEuclideanLin (sublatticeFiniteMatrix x y m)ᵀ =
      ((blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) := by
  ext w p
  rw [ContinuousLinearMap.coe_coe, ← euclideanSpace_inner_single_left
    ((blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint w) p,
    ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.coe_coe,
    ← toEuclideanLin_sublatticeFiniteMatrix]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsingle : (∑ x_1, sublatticeFiniteMatrix x y m q x_1 *
      (PiLp.single 2 p (1 : ℂ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)).ofLp x_1) =
      sublatticeFiniteMatrix x y m q p := by
    rw [Finset.sum_eq_single p (fun _ _ hb ↦ by simp [hb])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp
  have hreal : (starRingEnd ℂ) (sublatticeFiniteMatrix x y m q p) =
      sublatticeFiniteMatrix x y m q p := by
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun (sublatticeFiniteMatrix_conjTranspose_eq_transpose x y m) p) q
  rw [hsingle, hreal, mul_comm]

/-- **Transpose Convention for Line 188 Left-Eigenvector Localization**: because `H_m` has real
entries, `(H_m)ᵀ = (H_m)†`, so every left eigenvector `(H_m)ᵀ w = λ w` (`α = 1`) is likewise
localized at the left boundary (`w (r, a) = 0` for `r > 1`, and for `r > 0` when `x ≠ 9 + 10 y`),
witnessed at `λ = √y` by `sublatticeFiniteLeftBoundaryVector x y m`. -/
theorem sublatticeFinite_transpose_leftEigenvector_localized_at_left
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    (∀ (lam : ℂ) (w : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)),
      Matrix.toEuclideanLin (sublatticeFiniteMatrix x y m)ᵀ w = lam • w →
      (∀ r : Fin (m + 1), 1 < (r : ℕ) → ∀ a : Fin 4, w (r, a) = 0) ∧
      (x ≠ 9 + 10 * y → ∀ r : Fin (m + 1), 0 < (r : ℕ) → ∀ a : Fin 4, w (r, a) = 0)) ∧
    (sublatticeFiniteLeftBoundaryVector x y m ≠ 0 ∧
      Matrix.toEuclideanLin (sublatticeFiniteMatrix x y m)ᵀ
          (sublatticeFiniteLeftBoundaryVector x y m) =
        (Real.sqrt y : ℂ) • sublatticeFiniteLeftBoundaryVector x y m ∧
      ∀ (r : Fin (m + 1)) (a : Fin 4), 0 < (r : ℕ) →
        sublatticeFiniteLeftBoundaryVector x y m (r, a) = 0) := by
  simpa only [toEuclideanLin_sublatticeFiniteMatrix_transpose, ContinuousLinearMap.coe_coe] using
    sublatticeFinite_leftEigenvector_localized_at_left hx hy m

end BoundaryLocalizationAnalysis

section NoLineGapAlphaOne

/-- Characteristic determinant formula for a `4 × 4` block off-diagonal matrix with `2 × 2` blocks:
`det ([[0, B], [C, 0]] - λ I) = λ^4 - tr(B C) λ^2 + det(B) det(C)`. -/
theorem det_sublatticeOffDiagSymbol_sub_scalar
    (B C : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ)) (lam : ℂ) (t : UnitAddCircle) :
    (sublatticeOffDiagSymbol B C t - lam • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      lam ^ 4 - (B t * C t).trace * lam ^ 2 + (B t).det * (C t).det := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := sublatticeOffDiagSymbol B C t - lam • 1
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    sublatticeOffDiagSymbol_apply, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
    Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.lt_add_one, ↓reduceDIte,
    Fin.reduceEq, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num; ring

/-- For `α = 1`, `x, y > 0`, `x ≠ 0.9 y`, every open ray `{r e^{i θ} : r > 0}` intersects the
periodic-boundary spectrum of `sublatticeModelSymbol 1 x y`. -/
theorem sublatticeModelSymbol_one_no_ray_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ (9 / 10 : ℝ) * y) (θ : ℝ) :
    ∃ r > (0 : ℝ), ∃ t : UnitAddCircle,
      (sublatticeModelSymbol 1 x y t -
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • 1).det = 0 := by
  let c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    rw [show c = Complex.exp ((θ : ℂ) * Complex.I) by simp [c, mul_comm]]
    exact Complex.norm_exp_ofReal_mul_I θ
  let B := sublatticeUpperBlock; let C := sublatticeLowerBlock 1 x y
  let γ : ℝ → C(UnitAddCircle, ℂ) := fun r ↦
    { toFun := fun t ↦ (sublatticeModelSymbol 1 x y t - ((r : ℂ) * c) • 1).det
      continuous_toFun := ((sublatticeModelSymbol 1 x y).continuous.sub
        continuous_const).matrix_det }
  have hγ_eq (r : ℝ) (t : UnitAddCircle) :
      γ r t = ((r : ℂ) * c) ^ 4 - (B t * C t).trace * ((r : ℂ) * c) ^ 2 +
        (B t).det * (C t).det := by
    change (sublatticeModelSymbol 1 x y t - ((r : ℂ) * c) • 1).det = _
    rw [sublatticeModelSymbol_eq_offDiag, det_sublatticeOffDiagSymbol_sub_scalar]
  have htr_le (t : UnitAddCircle) : ‖(B t * C t).trace‖ ≤ x + y + 2 := by
    have htr : (B t * C t).trace = -(81 / 100 : ℂ) + (x : ℂ) * fourier (T := 1) 1 t +
        fourier (T := 1) 1 t + (y : ℂ) := by
      simp [B, C, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [htr]
    have h1 := norm_add_le (-(81 / 100 : ℂ) + (x : ℂ) * fourier (T := 1) 1 t +
      fourier (T := 1) 1 t) (y : ℂ)
    have h2 := norm_add_le (-(81 / 100 : ℂ) + (x : ℂ) * fourier (T := 1) 1 t)
      (fourier (T := 1) 1 t)
    have h3 := norm_add_le (-(81 / 100 : ℂ)) ((x : ℂ) * fourier (T := 1) 1 t)
    rw [norm_neg, show ‖(81 / 100 : ℂ)‖ = (81 / 100 : ℝ) by norm_num, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hx.le, norm_fourier_unit, mul_one] at h3
    rw [norm_fourier_unit] at h2
    rw [Complex.norm_real, Real.norm_of_nonneg hy.le] at h1
    linarith
  have hdet_le (t : UnitAddCircle) : ‖(B t).det * (C t).det‖ ≤ 2 * ((9 / 10 : ℝ) * y + x) := by
    rw [norm_mul, det_sublatticeUpperBlock, det_sublatticeLowerBlock]
    refine mul_le_mul ((norm_sub_le _ _).trans (by
      rw [show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num, norm_fourier_unit]; norm_num))
      ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _) (by positivity)
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hx.le,
      show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num, norm_fourier_unit, mul_one]
  let R : ℝ := 1 + (x + y + 2) + 2 * ((9 / 10 : ℝ) * y + x)
  have hR3 : 3 < R := by dsimp [R]; linarith
  let aR : C(UnitAddCircle, ℂ) := ContinuousMap.const UnitAddCircle (((R : ℂ) * c) ^ 4)
  have hlt (t : UnitAddCircle) : ‖γ R t - aR t‖ < ‖aR t‖ := by
    have haR : ‖aR t‖ = R ^ 4 := by
      rw [show aR t = ((R : ℂ) * c) ^ 4 from rfl, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), hc_norm, mul_one]
    have hsub : γ R t - aR t =
        -((B t * C t).trace * ((R : ℂ) * c) ^ 2) + (B t).det * (C t).det := by
      rw [hγ_eq]; simp only [aR, ContinuousMap.const_apply]; ring
    have hrc2 : ‖((R : ℂ) * c) ^ 2‖ = R ^ 2 := by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hc_norm,
        mul_one]
    rw [haR, hsub]
    calc ‖-((B t * C t).trace * ((R : ℂ) * c) ^ 2) + (B t).det * (C t).det‖
        ≤ ‖(B t * C t).trace‖ * R ^ 2 + ‖(B t).det * (C t).det‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_mul, hrc2])
      _ ≤ (x + y + 2) * R ^ 2 + 2 * ((9 / 10 : ℝ) * y + x) := by
          linarith [mul_le_mul_of_nonneg_right (htr_le t) (sq_nonneg R), hdet_le t]
      _ ≤ (x + y + 2) * R ^ 2 + 2 * ((9 / 10 : ℝ) * y + x) * R ^ 2 := by
          have h1R : (1 : ℝ) ≤ R ^ 2 := by nlinarith
          nlinarith [show 0 ≤ 2 * ((9 / 10 : ℝ) * y + x) by positivity]
      _ = (R - 1) * R ^ 2 := by dsimp [R]; ring
      _ < R ^ 2 * R ^ 2 := mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
      _ = R ^ 4 := by ring
  have hwR : circleWindingNumber (γ R) = 0 := by
    have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
    exact (circleWindingNumber_eq_of_norm_sub_lt hlt).2.trans
      (circleWindingNumber_const (pow_ne_zero 4 (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (by linarith)) hc0)))
  have hw0 : circleWindingNumber (γ 0) ≠ 0 := by
    have hγ0 : γ 0 = detContinuousMap (sublatticeModelSymbol 1 x y) := by ext t; simp [γ]
    rw [hγ0, winding_sublatticeModelSymbol 1 hx.le hy.le hxy]; split_ifs <;> norm_num
  by_contra hgap; push Not at hgap
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) R × UnitAddCircle ↦ γ p.1.1 p.2) :=
    Continuous.matrix_det <| ((sublatticeModelSymbol 1 x y).continuous.comp continuous_snd).sub
      (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).smul continuous_const)
  exact hw0 ((circleWindingNumber_eq_of_unit_path (by linarith : (0 : ℝ) ≤ R) γ hcont
    fun s hs t ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa [γ] using (sublatticeModelSymbol_det_ne_zero_iff (Or.inl rfl) hx hy).mpr hxy t
      · exact hgap s hs_pos t).trans hwR)

/-- **Absence of Line Gap for `α = 1` (`hidden_arxiv_v4.tex:192`)**:
For all `x, y > 0` (`x ≠ 0.9 y`), both the open-boundary spectrum (nonzero real `±√y` and
purely imaginary `±0.9i`) and the periodic-boundary spectrum (hitting every ray `r e^{i θ}` in
`ℂ`) prevent any line gap through `0`. -/
theorem sublattice_alpha_one_no_line_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ (9 / 10 : ℝ) * y) (m : ℕ) :
    (∃ lam1 lam2 : ℂ,
      Module.End.HasEigenvalue (blockFiniteSection (sublatticeModelSymbol 1 x y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) lam1 ∧ lam1.im = 0 ∧ lam1 ≠ 0 ∧
      Module.End.HasEigenvalue (blockFiniteSection (sublatticeModelSymbol 1 x y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) lam2 ∧ lam2.re = 0 ∧ lam2 ≠ 0) ∧
    (∀ θ : ℝ, ∃ r > (0 : ℝ), ∃ t : UnitAddCircle,
      (sublatticeModelSymbol 1 x y t -
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • 1).det = 0) ∧
    (∃ r1 > (0 : ℝ), ∃ t1 : UnitAddCircle,
      (sublatticeModelSymbol 1 x y t1 - (r1 : ℂ) • 1).det = 0) ∧
    (∃ r2 > (0 : ℝ), ∃ t2 : UnitAddCircle,
      (sublatticeModelSymbol 1 x y t2 - ((r2 : ℂ) * Complex.I) • 1).det = 0) := by
  refine ⟨sublatticeFinite_exists_real_and_imag_eigenvalues x hy m,
    sublatticeModelSymbol_one_no_ray_gap hx hy hxy, ?_, ?_⟩
  · obtain ⟨r, hr, t, ht⟩ := sublatticeModelSymbol_one_no_ray_gap hx hy hxy 0
    exact ⟨r, hr, t, by simpa using ht⟩
  · obtain ⟨r, hr, t, ht⟩ := sublatticeModelSymbol_one_no_ray_gap hx hy hxy (Real.pi / 2)
    have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
      rw [show Complex.I * ↑(Real.pi / 2) = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    exact ⟨r, hr, t, by rwa [hexp] at ht⟩

end NoLineGapAlphaOne

section AlphaNegOneAndAdiabaticDeformation

private lemma neg_one_finiteRange (x y : ℝ) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (sublatticeModelSymbol (-1) x y) j = 0 := by
  intro j hj; rw [blochFourierCoeff_sublatticeModelSymbol_neg_one]
  split_ifs <;> first | omega | rfl

/-- Exact 4-orbital finite-chain coordinates of
`blockFiniteSection (sublatticeModelSymbol (-1) x y) m`. -/
theorem sublatticeModel_neg_one_coord (x y : ℝ) (m : ℕ)
    (v : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) (r : Fin (m + 1)) :
    blockFiniteSection (sublatticeModelSymbol (-1) x y) m v (r, 0) =
      (9 / 10 : ℂ) * v (r, 2) +
        (if h : 0 < (r : ℕ) then v (⟨(r : ℕ) - 1, by omega⟩, 3) else 0) ∧
    blockFiniteSection (sublatticeModelSymbol (-1) x y) m v (r, 1) =
      v (r, 2) + v (r, 3) ∧
    blockFiniteSection (sublatticeModelSymbol (-1) x y) m v (r, 2) =
      -(9 / 10 : ℂ) * v (r, 0) +
        (if h : (r : ℕ) < m then v (⟨(r : ℕ) + 1, by omega⟩, 1) else 0) ∧
    blockFiniteSection (sublatticeModelSymbol (-1) x y) m v (r, 3) =
      (x : ℂ) * v (r, 0) + (y : ℂ) * v (r, 1) := by
  have hsum4 : ∀ f : Fin 4 → ℂ, (∑ b : Fin 4, f b) = f 0 + f 1 + f 2 + f 3 := by
    intro f; rw [Fin.sum_univ_four, add_assoc, add_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blockFiniteSection_range_one_coord (neg_one_finiteRange x y)]
    simp only [blochFourierCoeff_sublatticeModelSymbol_neg_one, hsum4]
    norm_num [sublatticeH0_apply, sublatticeHMinusNeg1_apply, sublatticeHMinusPos1_apply]
    ring
  · rw [blockFiniteSection_range_one_coord (neg_one_finiteRange x y)]
    simp only [blochFourierCoeff_sublatticeModelSymbol_neg_one, hsum4]
    norm_num [sublatticeH0_apply, sublatticeHMinusNeg1_apply, sublatticeHMinusPos1_apply]
  · rw [blockFiniteSection_range_one_coord (neg_one_finiteRange x y)]
    simp only [blochFourierCoeff_sublatticeModelSymbol_neg_one, hsum4]
    norm_num [sublatticeH0_apply, sublatticeHMinusNeg1_apply, sublatticeHMinusPos1_apply]
  · rw [blockFiniteSection_range_one_coord (neg_one_finiteRange x y)]
    simp only [blochFourierCoeff_sublatticeModelSymbol_neg_one, hsum4]
    norm_num [sublatticeH0_apply, sublatticeHMinusNeg1_apply, sublatticeHMinusPos1_apply]

/-- For all `x : ℝ`, `y ≠ 0`, and `m : ℕ`, the finite open-boundary chain `H_m` (`α = -1`) has
trivial kernel and does not have `0` as an eigenvalue. -/
theorem ker_blockFiniteSection_sublatticeModel_neg_one (x : ℝ) {y : ℝ} (hy : y ≠ 0) (m : ℕ) :
    LinearMap.ker (blockFiniteSection (sublatticeModelSymbol (-1) x y) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) = ⊥ ∧
    ¬Module.End.HasEigenvalue (blockFiniteSection (sublatticeModelSymbol (-1) x y) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) 0 := by
  have hker : LinearMap.ker (blockFiniteSection (sublatticeModelSymbol (-1) x y) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    have hc (r : Fin (m + 1)) (a : Fin 4) :
        blockFiniteSection (sublatticeModelSymbol (-1) x y) m v (r, a) = 0 :=
      congrFun (congrArg WithLp.ofLp hv) (r, a)
    have h23 : ∀ (k : ℕ) (hk : k < m + 1), v (⟨k, hk⟩, 2) = 0 ∧ v (⟨k, hk⟩, 3) = 0 := by
      intro k hk; induction k with
      | zero =>
        have h0 := (sublatticeModel_neg_one_coord x y m v ⟨0, hk⟩).1
        have h1 := (sublatticeModel_neg_one_coord x y m v ⟨0, hk⟩).2.1
        rw [hc ⟨0, hk⟩ 0] at h0; rw [hc ⟨0, hk⟩ 1] at h1
        simp only [lt_self_iff_false, ↓reduceDIte, add_zero] at h0
        have hv2 : v (⟨0, hk⟩, 2) = 0 :=
          (mul_eq_zero.mp h0.symm).resolve_left (by norm_num)
        rw [hv2, zero_add] at h1
        exact ⟨hv2, h1.symm⟩
      | succ s ih =>
        have h0 := (sublatticeModel_neg_one_coord x y m v ⟨s + 1, hk⟩).1
        have h1 := (sublatticeModel_neg_one_coord x y m v ⟨s + 1, hk⟩).2.1
        rw [hc ⟨s + 1, hk⟩ 0] at h0; rw [hc ⟨s + 1, hk⟩ 1] at h1
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at h0
        rw [(ih (by omega)).2, add_zero] at h0
        have hv2 : v (⟨s + 1, hk⟩, 2) = 0 :=
          (mul_eq_zero.mp h0.symm).resolve_left (by norm_num)
        rw [hv2, zero_add] at h1
        exact ⟨hv2, h1.symm⟩
    have h01 : ∀ (d : ℕ) (hd : d ≤ m),
        v (⟨m - d, by omega⟩, 0) = 0 ∧ v (⟨m - d, by omega⟩, 1) = 0 := by
      intro d hd; induction d with
      | zero =>
        have h2 := (sublatticeModel_neg_one_coord x y m v ⟨m - 0, by omega⟩).2.2.1
        have h3 := (sublatticeModel_neg_one_coord x y m v ⟨m - 0, by omega⟩).2.2.2
        rw [hc ⟨m - 0, by omega⟩ 2] at h2; rw [hc ⟨m - 0, by omega⟩ 3] at h3
        simp only [Nat.sub_zero, lt_self_iff_false, ↓reduceDIte, add_zero] at h2
        have hv0 : v (⟨m - 0, by omega⟩, 0) = 0 :=
          (mul_eq_zero.mp h2.symm).resolve_left (by norm_num)
        rw [hv0, mul_zero, zero_add] at h3
        exact ⟨hv0, (mul_eq_zero.mp h3.symm).resolve_left (Complex.ofReal_ne_zero.mpr hy)⟩
      | succ d ih =>
        have h2 := (sublatticeModel_neg_one_coord x y m v ⟨m - (d + 1), by omega⟩).2.2.1
        have h3 := (sublatticeModel_neg_one_coord x y m v ⟨m - (d + 1), by omega⟩).2.2.2
        rw [hc ⟨m - (d + 1), by omega⟩ 2] at h2; rw [hc ⟨m - (d + 1), by omega⟩ 3] at h3
        split_ifs at h2 with hlt
        · rw [show (⟨(⟨m - (d + 1), by omega⟩ : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 1)) =
              ⟨m - d, by omega⟩ from Fin.ext (by dsimp; omega), (ih (by omega)).2, add_zero] at h2
          have hv0 : v (⟨m - (d + 1), by omega⟩, 0) = 0 :=
            (mul_eq_zero.mp h2.symm).resolve_left (by norm_num)
          rw [hv0, mul_zero, zero_add] at h3
          exact ⟨hv0, (mul_eq_zero.mp h3.symm).resolve_left (Complex.ofReal_ne_zero.mpr hy)⟩
        · exfalso; dsimp at hlt; omega
    ext ⟨r, a⟩; rcases fin4_cases a with rfl | rfl | rfl | rfl
    · simpa [show m - (m - r.1) = r.1 by omega] using (h01 (m - r.1) (by omega)).1
    · simpa [show m - (m - r.1) = r.1 by omega] using (h01 (m - r.1) (by omega)).2
    · exact (h23 r.1 r.isLt).1
    · exact (h23 r.1 r.isLt).2
  refine ⟨hker, ?_⟩
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, hker]; exact not_not.mpr rfl

/-- Explicit hidden zero mode `w_m(r, ·) = (9/10)^(m - r) (0, 0, 1, -1)` of `H_m` (`α = -1`). -/
def sublatticeMinusHiddenVec (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 4) :=
  WithLp.toLp 2 fun p : Fin (m + 1) × Fin 4 ↦
    if p.2 = 2 then (9 / 10 : ℂ) ^ (m - (p.1 : ℕ))
    else if p.2 = 3 then -((9 / 10 : ℂ) ^ (m - (p.1 : ℕ))) else 0

theorem sublatticeMinusHiddenVec_def (m : ℕ) :
    sublatticeMinusHiddenVec m = WithLp.toLp 2 fun p : Fin (m + 1) × Fin 4 ↦
      if p.2 = 2 then (9 / 10 : ℂ) ^ (m - (p.1 : ℕ))
      else if p.2 = 3 then -((9 / 10 : ℂ) ^ (m - (p.1 : ℕ))) else 0 := by
  simp only [sublatticeMinusHiddenVec]

@[simp]
theorem sublatticeMinusHiddenVec_apply (m : ℕ) (r : Fin (m + 1)) (a : Fin 4) :
    sublatticeMinusHiddenVec m (r, a) =
      if a = 2 then (9 / 10 : ℂ) ^ (m - (r : ℕ))
      else if a = 3 then -((9 / 10 : ℂ) ^ (m - (r : ℕ))) else 0 := by
  simp only [sublatticeMinusHiddenVec, WithLp.ofLp_toLp]

theorem blockFiniteSection_sublatticeMinusHiddenVec (x y : ℝ) (m : ℕ) :
    blockFiniteSection (sublatticeModelSymbol (-1) x y) m (sublatticeMinusHiddenVec m) =
      ((9 / 10 : ℂ) ^ (m + 1)) • PiLp.single 2 ((0 : Fin (m + 1)), (0 : Fin 4)) (1 : ℂ) := by
  ext ⟨r, a⟩
  rcases sublatticeModel_neg_one_coord x y m (sublatticeMinusHiddenVec m) r with
    ⟨h0, h1, h2, h3⟩
  rcases fin4_cases a with rfl | rfl | rfl | rfl
  · rw [h0, sublatticeMinusHiddenVec_apply]
    simp only [↓reduceIte]
    split_ifs with hr0
    · rw [sublatticeMinusHiddenVec_apply]
      have hne : r ≠ 0 := fun h ↦ by subst h; simp at hr0
      simp only [Fin.reduceEq, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Prod.mk.injEq, hne, false_and, mul_zero]
      have hexp : m - ((r : ℕ) - 1) = m - (r : ℕ) + 1 := by have := r.isLt; omega
      rw [hexp, pow_succ']; ring
    · have hrval : (r : ℕ) = 0 := Nat.eq_zero_of_not_pos hr0
      have hr : r = 0 := Fin.ext hrval
      subst hr
      simp [pow_succ']
  · rw [h1]; simp
  · rw [h2]; split_ifs <;> simp
  · rw [h3]; simp

/-- Normalized `sublatticeMinusHiddenVec` forms an explicit `IsHiddenZeroModeSeq` for all
`x, y : ℝ` (`α = -1`), explaining the hidden zero mode in the `K = 1`, `x < 0.9 y` phase. -/
theorem sublatticeMinusHiddenVec_isHiddenZeroModeSeq (x y : ℝ) :
    IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection (sublatticeModelSymbol (-1) x y) m)
      (fun m ↦ ‖sublatticeMinusHiddenVec m‖⁻¹ • sublatticeMinusHiddenVec m) := by
  refine isHiddenZeroModeSeq_normalized_of_leak _ sublatticeMinusHiddenVec
    (fun m ↦ ((0 : Fin (m + 1)), (0 : Fin 4)))
    (fun m ↦ (⟨m, Nat.lt_succ_self m⟩, (2 : Fin 4)))
    1 one_pos (Eventually.of_forall fun m ↦ ⟨by simp, ?_, ?_⟩)
    (Eventually.of_forall fun m ↦ ?_) ?_
  · rw [blockFiniteSection_sublatticeMinusHiddenVec]; simp
  · rw [blockFiniteSection_sublatticeMinusHiddenVec]; simp
  · simpa using PiLp.norm_apply_le (sublatticeMinusHiddenVec m)
      (⟨m, Nat.lt_succ_self m⟩, (2 : Fin 4))
  · have ht : Tendsto (fun m ↦ (9 / 10 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    refine ht.congr fun m ↦ ?_
    rw [blockFiniteSection_sublatticeMinusHiddenVec, norm_smul, PiLp.norm_single, norm_one,
      mul_one, norm_pow, show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num]

/-- Finite open-boundary matrix of `blockFiniteSection (sublatticeModelSymbol (-1) (9/10) y) m`
at the fine-tuned value `x = 9 / 10`. -/
def sublatticeNegOneFiniteMatrix (y : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 4) (Fin (m + 1) × Fin 4) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then sublatticeH0 (9 / 10) y p.2 q.2
    else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then sublatticeHMinusNeg1 p.2 q.2
    else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then sublatticeHMinusPos1 p.2 q.2
    else 0

theorem sublatticeNegOneFiniteMatrix_def (y : ℝ) (m : ℕ) :
    sublatticeNegOneFiniteMatrix y m = Matrix.of fun p q : Fin (m + 1) × Fin 4 ↦
      if p.1 = q.1 then sublatticeH0 (9 / 10) y p.2 q.2
      else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then sublatticeHMinusNeg1 p.2 q.2
      else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then sublatticeHMinusPos1 p.2 q.2
      else 0 := by simp only [sublatticeNegOneFiniteMatrix]

@[simp]
theorem sublatticeNegOneFiniteMatrix_apply (y : ℝ) (m : ℕ) (p q : Fin (m + 1) × Fin 4) :
    sublatticeNegOneFiniteMatrix y m p q =
      if p.1 = q.1 then sublatticeH0 (9 / 10) y p.2 q.2
      else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then sublatticeHMinusNeg1 p.2 q.2
      else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then sublatticeHMinusPos1 p.2 q.2
      else 0 := by simp only [sublatticeNegOneFiniteMatrix, Matrix.of_apply]

theorem toEuclideanLin_sublatticeNegOneFiniteMatrix (y : ℝ) (m : ℕ) :
    Matrix.toEuclideanLin (sublatticeNegOneFiniteMatrix y m) =
      (blockFiniteSection (sublatticeModelSymbol (-1) (9 / 10) y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) := by
  ext v ⟨r, a⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ContinuousLinearMap.coe_coe, blockFiniteSection_apply_coord,
    blochFourierCoeff_sublatticeModelSymbol_neg_one]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (c : ℤ) - r = 0 ↔ r = c := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
  have h2 : (c : ℤ) - r = -1 ↔ (r : ℕ) = (c : ℕ) + 1 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have h3 : (c : ℤ) - r = 1 ↔ (c : ℕ) = (r : ℕ) + 1 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  simp only [sublatticeNegOneFiniteMatrix_apply, h1, h2, h3]
  split_ifs <;> simp

private def qCellMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, -1, 0, 1]

private def qiCellMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 1]

private lemma qCell_mul_qiCell_apply (a b : Fin 4) :
    ∑ d : Fin 4, qCellMat a d * qiCellMat d b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_four, qCellMat, qiCellMat]

/-- At `x = 9 / 10` (`α = -1`), the finite open-boundary chain has the exact same characteristic
polynomial `((X - √y)(X + √y)(X - 9i/10)(X + 9i/10))^(m+1)` as `α = 1`, showing why `x ≠ 9/10`
is required for zero-converging OBC eigenvalues. -/
theorem charpoly_sublatticeNegOne_fineTuned {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    (sublatticeNegOneFiniteMatrix y m).charpoly =
      ((X - C (Real.sqrt y : ℂ)) * (X + C (Real.sqrt y : ℂ)) *
        (X - C ((9 / 10 : ℂ) * Complex.I)) * (X + C ((9 / 10 : ℂ) * Complex.I))) ^ (m + 1) := by
  let Q : Matrix (Fin (m + 1) × Fin 4) (Fin (m + 1) × Fin 4) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then qCellMat p.2 q.2 else 0
  let Qi : Matrix (Fin (m + 1) × Fin 4) (Fin (m + 1) × Fin 4) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then qiCellMat p.2 q.2 else 0
  have hQinv : Q * Qi = 1 := by
    ext ⟨r, a⟩ ⟨c, b⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrc : r = c
    · subst hrc; rw [Finset.sum_eq_single r]
      · simp only [Q, Qi, Matrix.of_apply, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
        exact qCell_mul_qiCell_apply a b
      · intro k _ hk; simp [Q, Qi, hk.symm]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [Matrix.one_apply, Prod.mk.injEq, hrc, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun d _ ↦ by
        by_cases hrk : r = k
        · have hkc : k ≠ c := fun h ↦ hrc (hrk.trans h)
          simp [Q, Qi, hrk, hkc]
        · simp [Q, hrk]
  let M' : Matrix (Fin (m + 1) × Fin 4) (Fin (m + 1) × Fin 4) ℂ :=
    Qi * sublatticeNegOneFiniteMatrix y m * Q
  have hchar : M'.charpoly = (sublatticeNegOneFiniteMatrix y m).charpoly := by
    dsimp [M']
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQinv, Matrix.one_mul]
  have hM'_eq (r c : Fin (m + 1)) (a b : Fin 4) :
      M' (r, a) (c, b) = (qiCellMat *
        (if r = c then sublatticeH0 (9 / 10) y
         else if (r : ℕ) = (c : ℕ) + 1 then sublatticeHMinusNeg1
         else if (c : ℕ) = (r : ℕ) + 1 then sublatticeHMinusPos1 else 0) * qCellMat) a b := by
    dsimp [M']
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp only [Qi, Matrix.of_apply, ↓reduceIte]
      have hR : ∑ d : Fin 4, qiCellMat a d *
          ((sublatticeNegOneFiniteMatrix y m * Q) (r, d) (c, b)) =
          ∑ d : Fin 4, qiCellMat a d *
            ∑ e : Fin 4, (if r = c then sublatticeH0 (9 / 10) y d e
              else if (r : ℕ) = (c : ℕ) + 1 then sublatticeHMinusNeg1 d e
              else if (c : ℕ) = (r : ℕ) + 1 then sublatticeHMinusPos1 d e else 0) *
                qCellMat e b := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        congr 1; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
        · simp [Q]
        · intro k _ hk; simp [Q, hk]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      rw [hR]; simp only [Matrix.mul_apply, Fin.sum_univ_four]
      split_ifs <;> (try simp only [Matrix.zero_apply]) <;> ring
    · exact fun k _ hk ↦ Finset.sum_eq_zero fun d _ ↦ by simp [Qi, hk.symm]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  let D0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, (9 / 10 : ℂ), 0, 0; -(9 / 10 : ℂ), 0, 0, 0;
    0, 0, 0, 1; 0, 0, (y : ℂ), 0]
  let Dm1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, -1, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  let Dp1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 1, 0]
  have hD0 : qiCellMat * sublatticeH0 (9 / 10) y * qCellMat = D0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
        qiCellMat, qCellMat, D0]
  have hDm1 : qiCellMat * sublatticeHMinusNeg1 * qCellMat = Dm1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
        qiCellMat, qCellMat, Dm1]
  have hDp1 : qiCellMat * sublatticeHMinusPos1 * qCellMat = Dp1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
        qiCellMat, qCellMat, Dp1]
  let idx : Fin (m + 1) × Fin 4 → ℕ := fun p ↦
    if (p.2 : ℕ) < 2 then m - p.1.1 else m + 1 + p.1.1
  have htri : M'.BlockTriangular idx := by
    intro ⟨r, a⟩ ⟨c, b⟩ hlt
    have hr := r.isLt
    have hc := c.isLt
    rw [hM'_eq]
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, hD0]
      fin_cases a <;> fin_cases b <;>
        simp only [idx, D0, Matrix.of_apply, Matrix.cons_val', Nat.reduceLT,
          ↓reduceIte] at hlt ⊢ <;>
        first | rfl | omega
    · by_cases hm1 : (r : ℕ) = (c : ℕ) + 1
      · simp only [hrc, ↓reduceIte, hm1, hDm1]
        fin_cases a <;> fin_cases b <;>
          simp only [idx, Dm1, Matrix.of_apply, Matrix.cons_val', Nat.reduceLT,
            ↓reduceIte] at hlt ⊢ <;>
          first | rfl | omega
      · by_cases hp1 : (c : ℕ) = (r : ℕ) + 1
        · simp only [eq_false hrc, eq_false hm1, eq_true hp1, ↓reduceIte, hDp1]
          fin_cases a <;> fin_cases b <;>
            simp only [idx, Dp1, Matrix.of_apply, Matrix.cons_val', Nat.reduceLT, ↓reduceIte]
              at hlt ⊢ <;>
            first | rfl | omega
        · simp [hrc, hm1, hp1]
  have himg : Finset.image idx Finset.univ = Finset.range ((m + 1) + (m + 1)) := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨r, a, rfl⟩; dsimp [idx]; split_ifs <;> omega
    · intro hk; by_cases hk1 : k < m + 1
      · exact ⟨⟨m - k, by omega⟩, 0, by simp [idx]; omega⟩
      · exact ⟨⟨k - (m + 1), by omega⟩, 2, by simp [idx]; omega⟩
  have hblk1 (k : ℕ) (hk : k < m + 1) :
      (M'.toSquareBlock idx k).charpoly = X ^ 2 + C ((9 / 10 : ℂ) ^ 2) := by
    let e : Fin 2 ≃ { p : Fin (m + 1) × Fin 4 // idx p = k } :=
      { toFun := fun i ↦ ⟨(⟨m - k, by omega⟩, ⟨i.1, by omega⟩), by
          have hi := i.isLt; simp only [idx]; split_ifs; omega⟩
        invFun := fun p ↦ ⟨p.1.2.1, by
          have hp1 := p.1.1.isLt; have := p.2; dsimp [idx] at this; split_ifs at this <;> omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨r, a⟩, hp⟩ ↦ Subtype.ext (Prod.ext
          (Fin.ext (by
            have hr := r.isLt
            change m - k = (r : ℕ)
            dsimp [idx] at hp
            split_ifs at hp <;> omega))
          (Fin.ext rfl)) }
    have hmat : (M'.toSquareBlock idx k).reindex e.symm e.symm =
        !![0, (9 / 10 : ℂ); -(9 / 10 : ℂ), 0] := by
      ext i j; simp only [Matrix.reindex_apply, Matrix.toSquareBlock_def, Matrix.submatrix_apply,
        Matrix.of_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk]
      rw [hM'_eq]; simp only [↓reduceIte, hD0]
      fin_cases i <;> fin_cases j <;> simp [D0]
    rw [← Matrix.charpoly_reindex e.symm, hmat, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
    have hpow : (9 / 10 : ℂ) * (9 / 10 : ℂ) = (9 / 10 : ℂ) ^ 2 := by ring
    simp only [map_zero, sub_zero, zero_sub, map_neg, neg_neg]
    rw [neg_mul, ← map_mul, hpow]
    ring
  have hblk2 (k : ℕ) (hk : k < m + 1) :
      (M'.toSquareBlock idx ((m + 1) + k)).charpoly = X ^ 2 - C (y : ℂ) := by
    let e : Fin 2 ≃ { p : Fin (m + 1) × Fin 4 // idx p = (m + 1) + k } :=
      { toFun := fun i ↦ ⟨(⟨k, hk⟩, ⟨i.1 + 2, by omega⟩), by simp [idx]⟩
        invFun := fun p ↦ ⟨p.1.2.1 - 2, by
          have hp1 := p.1.1.isLt; have hp2 := p.1.2.isLt
          have := p.2; dsimp [idx] at this; split_ifs at this <;> omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨⟨r, a⟩, hp⟩ ↦ Subtype.ext (Prod.ext
          (Fin.ext (by
            have hr := r.isLt
            change k = (r : ℕ)
            dsimp [idx] at hp
            split_ifs at hp <;> omega))
          (Fin.ext (by
            have hr := r.isLt; have ha := a.isLt
            change ((a : ℕ) - 2) + 2 = (a : ℕ)
            dsimp [idx] at hp
            split_ifs at hp <;> omega))) }
    have hmat : (M'.toSquareBlock idx ((m + 1) + k)).reindex e.symm e.symm =
        !![0, (1 : ℂ); (y : ℂ), 0] := by
      ext i j; simp only [Matrix.reindex_apply, Matrix.toSquareBlock_def, Matrix.submatrix_apply,
        Matrix.of_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk]
      rw [hM'_eq]; simp only [↓reduceIte, hD0]
      fin_cases i <;> fin_cases j <;> simp [D0]
    rw [← Matrix.charpoly_reindex e.symm, hmat, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
    simp only [map_zero, sub_zero, zero_sub, map_one]
    ring
  rw [← hchar, htri.charpoly, himg, Finset.prod_range_add]
  have hp1 : ∏ k ∈ Finset.range (m + 1), (M'.toSquareBlock idx k).charpoly =
      (X ^ 2 + C ((9 / 10 : ℂ) ^ 2)) ^ (m + 1) := by
    rw [Finset.prod_congr rfl fun k hk ↦ hblk1 k (Finset.mem_range.mp hk), Finset.prod_const,
      Finset.card_range]
  have hp2 : ∏ k ∈ Finset.range (m + 1), (M'.toSquareBlock idx ((m + 1) + k)).charpoly =
      (X ^ 2 - C (y : ℂ)) ^ (m + 1) := by
    rw [Finset.prod_congr rfl fun k hk ↦ hblk2 k (Finset.mem_range.mp hk), Finset.prod_const,
      Finset.card_range]
  rw [hp1, hp2, ← mul_pow]
  have hsq : (Real.sqrt y : ℂ) ^ 2 = (y : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hy]
  have hi : ((9 / 10 : ℂ) * Complex.I) ^ 2 = -((9 / 10 : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [← hsq, ← neg_neg ((9 / 10 : ℂ) ^ 2), ← hi, map_pow, map_neg, map_pow]
  congr 1; ring

/-- At `x = 9 / 10`, the finite `α = -1` chain has the exact `m`-independent eigenvalues
`±√y, ±0.9i`. -/
theorem sublattice_neg_one_fineTuned_eigenvalue_iff {y : ℝ} (hy : 0 ≤ y) (m : ℕ) (lam : ℂ) :
    Module.End.HasEigenvalue (blockFiniteSection (sublatticeModelSymbol (-1) (9 / 10) y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) lam ↔
      lam = (Real.sqrt y : ℂ) ∨ lam = -(Real.sqrt y : ℂ) ∨
        lam = (9 / 10 : ℂ) * Complex.I ∨ lam = -((9 / 10 : ℂ) * Complex.I) := by
  rw [← toEuclideanLin_sublatticeNegOneFiniteMatrix, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    show (Matrix.toEuclideanLin (sublatticeNegOneFiniteMatrix y m)) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
        (sublatticeNegOneFiniteMatrix y m) from rfl,
    Matrix.charpoly_toLin, charpoly_sublatticeNegOne_fineTuned hy m, Polynomial.IsRoot.def,
    Polynomial.eval_pow, pow_eq_zero_iff (Nat.succ_ne_zero m), Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_mul]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

end AlphaNegOneAndAdiabaticDeformation
end Papers.arxiv_2405_09728
end
end
