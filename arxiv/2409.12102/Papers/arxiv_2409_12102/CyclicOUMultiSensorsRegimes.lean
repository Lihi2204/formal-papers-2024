module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2409_12102.CyclicOUMultiSensors

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multi-Sensor Cyclic Ornstein–Uhlenbeck Process: First and Second Asymptotic Regimes

This module formalizes Chapter 4, Section 4.4 (Theorems 4.12–4.13 and Conjecture 4.5) of Vivek
Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), deriving
the tridiagonal Toeplitz spectrum and leading eigenvector limit in the first regime (`ε → ∞`),
the second-regime (`ε → 0⁺`) asymptotic expansion, the counterexample to literal eq. (4.54), and
Conjecture 4.5.

## Main declarations

- **First regime tridiagonal spectrum and leading eigenvector limit (Theorem 4.12)**:
  `multiSensorTridiagMode`, `multiSensorTridiagNorm`, `multiSensorFirstRegimeLeadingVec`,
  `norm_multiSensorFirstRegimeLeadingVec`, `multiSensorFirstRegimeCoeff_p1_apply`,
  `multiSensorFirstRegimeCoeff_mulVec_tridiagMode`,
  `I_smul_multiSensorFirstRegimeCoeff_mulVec_tridiagMode`,
  `tendsto_multiSensor_firstRegime_leading_eigenvector`.
- **Second regime asymptotic expansion and Conjecture 4.5 (Theorem 4.13)**:
  `multiSensorSecondRegimeLimit`, `isMatrixBigOZeroRight_ouLeadMatrix_multiSensor`,
  `multiSensorSecondRegimeLimitLiteral`, `multiSensorSecondRegimeLimitLiteral_counterexample`,
  `MultiSensorSecondRegimeEigenvectorConjecture`.

## Source correspondence

Corresponds to `Chapter4/ch4-cyclicouprocess.tex`
(`arXiv:2409.12102v1`), Section 4.4 (lines 681–795): Theorems 4.12–4.13 and Conjecture 4.5.

## Formalization notes

- **Theorem 4.13, eq. (4.54)** (`arXiv:2409.12102v1`, line 734): the asymptotic formula wrote
  `ω_{m+n}^{1 - ℓ}` instead of `ω_{m+n}^{ℓ}` (matching eq. (4.47)); disproved by
  `multiSensorSecondRegimeLimitLiteral_counterexample` at `N = 3, L = 1, p = 1, b_p = -1, d = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Filter Matrix Topology

/-! ### 1. First Regime Tridiagonal Spectrum and Leading Eigenvector Limit (Theorem 4.12) -/

section FirstRegimeLeadingEigenvector

/-- The `k`-th unnormalized tridiagonal Toeplitz eigenvector of Theorem 4.12 (`0 ≤ k ≤ L`),
with `N - L - 1` leading zeros followed by `I^(r+1) * sin((r+1)(k+1)π / (L+2))`. -/
def multiSensorTridiagMode (N L : ℕ) (k : Fin (L + 1)) : Fin N → ℂ :=
  fun j ↦
    if N - L - 1 ≤ (j : ℕ) then
      Complex.I ^ ((j : ℕ) - (N - L - 1) + 1) *
        (Real.sin (((j : ℕ) - (N - L - 1) + 1 : ℕ) * (((k : ℕ) + 1 : ℕ) : ℝ) *
          Real.pi / (L + 2)) : ℂ)
    else 0

/-- Definitional unfolding of `multiSensorTridiagMode`. -/
theorem multiSensorTridiagMode_def (N L : ℕ) (k : Fin (L + 1)) :
    multiSensorTridiagMode N L k = fun j : Fin N ↦
      if N - L - 1 ≤ (j : ℕ) then
        Complex.I ^ ((j : ℕ) - (N - L - 1) + 1) *
          (Real.sin (((j : ℕ) - (N - L - 1) + 1 : ℕ) * (((k : ℕ) + 1 : ℕ) : ℝ) *
            Real.pi / (L + 2)) : ℂ)
      else 0 := by rfl

@[simp, grind =]
theorem multiSensorTridiagMode_apply (N L : ℕ) (k : Fin (L + 1)) (j : Fin N) :
    multiSensorTridiagMode N L k j =
      if N - L - 1 ≤ (j : ℕ) then
        Complex.I ^ ((j : ℕ) - (N - L - 1) + 1) *
          (Real.sin (((j : ℕ) - (N - L - 1) + 1 : ℕ) * (((k : ℕ) + 1 : ℕ) : ℝ) *
            Real.pi / (L + 2)) : ℂ)
      else 0 := by rfl

/-- Normalization denominator `√(∑_{r=0}^L sin²((r+1)(k+1)π / (L+2)))` in Theorem 4.12. -/
def multiSensorTridiagNorm (L : ℕ) (k : Fin (L + 1)) : ℝ :=
  Real.sqrt (∑ r : Fin (L + 1),
    Real.sin ((((r : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (L + 2)) ^ 2)

/-- Definitional unfolding of `multiSensorTridiagNorm`. -/
theorem multiSensorTridiagNorm_def (L : ℕ) (k : Fin (L + 1)) :
    multiSensorTridiagNorm L k =
      Real.sqrt (∑ r : Fin (L + 1),
        Real.sin ((((r : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 1 : ℕ) : ℝ) *
          Real.pi / (L + 2)) ^ 2) := by rfl

/-- `multiSensorTridiagNorm L k` is strictly positive for all `k : Fin (L + 1)`. -/
theorem multiSensorTridiagNorm_pos (L : ℕ) (k : Fin (L + 1)) :
    0 < multiSensorTridiagNorm L k := by
  rw [multiSensorTridiagNorm_def]
  refine Real.sqrt_pos.mpr ?_
  let f : Fin (L + 1) → ℝ := fun r ↦
    Real.sin ((((r : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (L + 2)) ^ 2
  have hterm0 : 0 < f 0 := by
    refine sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    have hk : (((k : ℕ) + 1 : ℕ) : ℝ) < (L : ℝ) + 2 := by
      exact_mod_cast (show (k : ℕ) + 1 < L + 2 by omega)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 2)]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul]; nlinarith [Real.pi_pos]
  exact lt_of_lt_of_le hterm0
    (Finset.single_le_sum (f := f) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))

/-- The normalized asymptotic leading eigenvector of Theorem 4.12 (eq. 4.53). -/
def multiSensorFirstRegimeLeadingVec (N L : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦
    ((multiSensorTridiagNorm L 0)⁻¹ : ℂ) * multiSensorTridiagMode N L 0 j

/-- Definitional unfolding of `multiSensorFirstRegimeLeadingVec`. -/
theorem multiSensorFirstRegimeLeadingVec_def (N L : ℕ) :
    multiSensorFirstRegimeLeadingVec N L =
      WithLp.toLp 2 fun j : Fin N ↦
        ((multiSensorTridiagNorm L 0)⁻¹ : ℂ) * multiSensorTridiagMode N L 0 j := by rfl

@[simp, grind =]
theorem multiSensorFirstRegimeLeadingVec_apply (N L : ℕ) (j : Fin N) :
    multiSensorFirstRegimeLeadingVec N L j =
      ((multiSensorTridiagNorm L 0)⁻¹ : ℂ) * multiSensorTridiagMode N L 0 j := by rfl

private lemma norm_tridiagMode_eq (N L : ℕ) (hLN : L < N) (k : Fin (L + 1)) :
    ‖WithLp.toLp 2 (multiSensorTridiagMode N L k)‖ = multiSensorTridiagNorm L k := by
  have hsq : ‖WithLp.toLp 2 (multiSensorTridiagMode N L k)‖ ^ 2 =
      multiSensorTridiagNorm L k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, multiSensorTridiagNorm_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsplit : ∑ j : Fin N, ‖multiSensorTridiagMode N L k j‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - L - 1 ≤ (j : ℕ)),
          ‖multiSensorTridiagMode N L k j‖ ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [*]
    rw [hsplit]
    refine Finset.sum_nbij' (fun j ↦ ⟨(j : ℕ) - (N - L - 1), by omega⟩)
      (fun r ↦ ⟨N - L - 1 + (r : ℕ), by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
      (fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; ext; dsimp; omega)
      (fun r _ ↦ by ext; dsimp; omega) (fun j hj ↦ ?_)
    have hj' := (Finset.mem_filter.mp hj).2
    simp only [multiSensorTridiagMode_apply, hj', ite_true, norm_mul, norm_pow, Complex.norm_I,
      one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (multiSensorTridiagNorm_pos L k).le).mp hsq

/-- For `L < N`, `multiSensorFirstRegimeLeadingVec N L` is a unit vector. -/
theorem norm_multiSensorFirstRegimeLeadingVec {N L : ℕ} (hLN : L < N) :
    ‖multiSensorFirstRegimeLeadingVec N L‖ = 1 := by
  have hsmul : multiSensorFirstRegimeLeadingVec N L =
      (((multiSensorTridiagNorm L 0)⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (multiSensorTridiagMode N L 0) := by
    ext j; simp [multiSensorFirstRegimeLeadingVec_apply]
  rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (multiSensorTridiagNorm_pos L 0)), norm_tridiagMode_eq N L hLN 0,
    inv_mul_cancel₀ (multiSensorTridiagNorm_pos L 0).ne']

/-- Explicit block-tridiagonal form of `multiSensorFirstRegimeCoeff` for `p = 1` (1-indexed
`p = 2`), `b_2 = -1`, `d = 1`, and `1 ≤ L < N`. -/
theorem multiSensorFirstRegimeCoeff_p1_apply {N L : ℕ} (hL1 : 1 ≤ L) (hLN : L < N) (j k : Fin N) :
    multiSensorFirstRegimeCoeff N L hLN.le ⟨1, by omega⟩ (-1) 1 j k =
      (if (j : ℕ) + 1 = (k : ℕ) ∧ N - L ≤ (k : ℕ) then (-1 / 2 : ℝ) else 0) +
      (if (k : ℕ) + 1 = (j : ℕ) ∧ N - L ≤ (j : ℕ) then (1 / 2 : ℝ) else 0) := by
  have hsub1 : ∀ ℓ : Fin L, ((lastSensor hLN.le ℓ - ⟨1, by omega⟩ : Fin N) : ℕ) =
      N - 1 - (ℓ : ℕ) - 1 := fun ℓ ↦ by
    rw [Fin.sub_def]; simp only [lastSensor_val]
    have h1 : N - 1 + (N - 1 - (ℓ : ℕ)) = (N - 1 - (ℓ : ℕ) - 1) + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [multiSensorFirstRegimeCoeff_apply, Finset.sum_sub_distrib]
  have hsum_dir : ∀ a b : Fin N,
      (∑ ℓ : Fin L,
        if a = lastSensor hLN.le ℓ - ⟨1, by omega⟩ ∧ b = lastSensor hLN.le ℓ
        then (-1 : ℝ) * 1 / 2 else 0) =
      if (a : ℕ) + 1 = (b : ℕ) ∧ N - L ≤ (b : ℕ) then (-1 / 2 : ℝ) else 0 := fun a b ↦ by
    by_cases hcond : (a : ℕ) + 1 = (b : ℕ) ∧ N - L ≤ (b : ℕ)
    · let ℓ₀ : Fin L := ⟨N - 1 - (b : ℕ), by omega⟩
      rw [ite_eq_left]
      · rw [Finset.sum_eq_single ℓ₀]
        · have hb : b = lastSensor hLN.le ℓ₀ := by ext; simp [ℓ₀, lastSensor_val]; omega
          have ha : a = lastSensor hLN.le ℓ₀ - ⟨1, by omega⟩ := by
            ext; rw [hsub1 ℓ₀]; simp [ℓ₀]; omega
          simp [ha, hb]
        · intro ℓ _ hne
          have hnb : b ≠ lastSensor hLN.le ℓ := fun heq ↦ hne <| by
            have := congrArg Fin.val heq; simp only [lastSensor_val] at this; ext; simp [ℓ₀]; omega
          simp [hnb]
        · intro h; exact absurd (Finset.mem_univ ℓ₀) h
      · exact hcond
    · rw [ite_eq_right]
      · refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hnot : ¬ (a = lastSensor hLN.le ℓ - ⟨1, by omega⟩ ∧ b = lastSensor hLN.le ℓ) := by
          rintro ⟨ha, hb⟩; apply hcond
          have hbv := congrArg Fin.val hb; have hav := congrArg Fin.val ha
          rw [hsub1 ℓ] at hav; simp only [lastSensor_val] at hbv; omega
        simp [hnot]
      · exact hcond
  rw [hsum_dir j k, hsum_dir k j]; split_ifs <;> ring

/-- **Theorem 4.12 (tridiagonal eigenpairs)**: for `1 ≤ L < N` and `k : Fin (L + 1)`,
`multiSensorTridiagMode N L k` is an eigenvector of `A₀` with eigenvalue
`-I * cos((k + 1)π / (L + 2))`. -/
theorem multiSensorFirstRegimeCoeff_mulVec_tridiagMode {N L : ℕ} (hL1 : 1 ≤ L) (hLN : L < N)
    (k : Fin (L + 1)) :
    (multiSensorFirstRegimeCoeff N L hLN.le ⟨1, by omega⟩ (-1) 1).map Complex.ofReal *ᵥ
        multiSensorTridiagMode N L k =
      (-Complex.I * (Real.cos ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (L + 2)) : ℂ)) •
        multiSensorTridiagMode N L k := by
  set θ : ℝ := (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (L + 2)
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
    multiSensorFirstRegimeCoeff_p1_apply hL1 hLN, Pi.smul_apply, smul_eq_mul]
  have hsplit :
      ∑ r : Fin N,
        (((if (j : ℕ) + 1 = (r : ℕ) ∧ N - L ≤ (r : ℕ) then (-1 / 2 : ℝ) else 0) +
          (if (r : ℕ) + 1 = (j : ℕ) ∧ N - L ≤ (j : ℕ) then (1 / 2 : ℝ) else 0) : ℝ) : ℂ) *
          multiSensorTridiagMode N L k r =
      (∑ r : Fin N,
        (if (j : ℕ) + 1 = (r : ℕ) ∧ N - L ≤ (r : ℕ) then (-1 / 2 : ℂ) else 0) *
          multiSensorTridiagMode N L k r) +
      (∑ r : Fin N,
        (if (r : ℕ) + 1 = (j : ℕ) ∧ N - L ≤ (j : ℕ) then (1 / 2 : ℂ) else 0) *
          multiSensorTridiagMode N L k r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.ofReal_add, add_mul]; congr 1 <;> (split_ifs <;> push_cast <;> ring)
  rw [hsplit]
  by_cases hj : N - L - 1 ≤ (j : ℕ)
  · set m : ℕ := (j : ℕ) - (N - L - 1)
    have hsup :
        ∑ r : Fin N,
          (if (j : ℕ) + 1 = (r : ℕ) ∧ N - L ≤ (r : ℕ) then (-1 / 2 : ℂ) else 0) *
            multiSensorTridiagMode N L k r =
        (-1 / 2 : ℂ) * (Complex.I ^ (m + 2) * (Real.sin (((m + 2 : ℕ) : ℝ) * θ) : ℂ)) := by
      by_cases hlast : (j : ℕ) + 1 < N
      · let r₁ : Fin N := ⟨(j : ℕ) + 1, hlast⟩
        rw [Finset.sum_eq_single r₁]
        · have hr1 : N - L ≤ (r₁ : ℕ) := by dsimp [r₁]; omega
          have hr1' : N - L - 1 ≤ (r₁ : ℕ) := by omega
          have hidx : (r₁ : ℕ) - (N - L - 1) + 1 = m + 2 := by dsimp [r₁, m]; omega
          simp only [r₁, hr1, hr1', multiSensorTridiagMode_apply, hidx, and_self, ite_true]
          congr 4; dsimp [θ]; ring
        · intro r _ hne; simp [show ¬ ((j : ℕ) + 1 = (r : ℕ)) from fun h ↦ hne (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      · have hzero : ∑ r : Fin N,
            (if (j : ℕ) + 1 = (r : ℕ) ∧ N - L ≤ (r : ℕ) then (-1 / 2 : ℂ) else 0) *
              multiSensorTridiagMode N L k r = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [show ¬ ((j : ℕ) + 1 = (r : ℕ)) by omega]
        have hsin0 : Real.sin (((m + 2 : ℕ) : ℝ) * θ) = 0 := by
          have hmL : m = L := by omega
          have hpos : ((L : ℝ) + 2) ≠ 0 := by positivity
          rw [hmL, show (((L + 2 : ℕ) : ℝ) * θ) = (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi by
            dsimp [θ]; push_cast; field_simp [hpos], Real.sin_nat_mul_pi]
        rw [hzero, hsin0, Complex.ofReal_zero, mul_zero, mul_zero]
    have hsub :
        ∑ r : Fin N,
          (if (r : ℕ) + 1 = (j : ℕ) ∧ N - L ≤ (j : ℕ) then (1 / 2 : ℂ) else 0) *
            multiSensorTridiagMode N L k r =
        (1 / 2 : ℂ) * (Complex.I ^ m * (Real.sin ((m : ℝ) * θ) : ℂ)) := by
      by_cases hfirst : N - L ≤ (j : ℕ)
      · let r₀ : Fin N := ⟨(j : ℕ) - 1, by omega⟩
        rw [Finset.sum_eq_single r₀]
        · have hr0 : (r₀ : ℕ) + 1 = (j : ℕ) := by dsimp [r₀]; omega
          have hr0' : N - L - 1 ≤ (r₀ : ℕ) := by dsimp [r₀]; omega
          have hidx : (r₀ : ℕ) - (N - L - 1) + 1 = m := by dsimp [r₀, m]; omega
          simp only [r₀, hr0, hfirst, hr0', multiSensorTridiagMode_apply, hidx, and_self, ite_true]
          congr 4; dsimp [θ]; ring
        · intro r _ hne
          simp [show ¬ ((r : ℕ) + 1 = (j : ℕ)) from fun h ↦ hne (Fin.ext (by dsimp [r₀]; omega))]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · have hm0 : m = 0 := by omega
        rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hfirst], hm0]; simp
    rw [hsup, hsub, multiSensorTridiagMode_apply, ite_eq_left]; swap; · exact hj
    have htrigC :
        (Real.sin (((m + 2 : ℕ) : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) =
          2 * (Real.sin ((((m + 1 : ℕ) : ℝ)) * θ) : ℂ) * (Real.cos θ : ℂ) := by
      exact_mod_cast (show Real.sin (((m + 2 : ℕ) : ℝ) * θ) + Real.sin ((m : ℝ) * θ) =
          2 * Real.sin ((((m + 1 : ℕ) : ℝ)) * θ) * Real.cos θ by
        rw [show (((m + 2 : ℕ) : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) + θ by push_cast; ring,
          show ((m : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
          Real.sin_add, Real.sin_sub]; ring)
    rw [show (((j : ℕ) - (N - L - 1) + 1 : ℕ) : ℝ) * (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (L + 2) =
        (((m + 1 : ℕ) : ℝ)) * θ by dsimp [m, θ]; ring,
      show (j : ℕ) - (N - L - 1) + 1 = m + 1 from rfl,
      show Complex.I ^ (m + 2) = -Complex.I ^ m by rw [pow_add, Complex.I_sq]; ring,
      pow_succ Complex.I m]
    linear_combination (1 / 2 : ℂ) * Complex.I ^ m * htrigC +
      (Complex.I ^ m * (Real.sin ((((m + 1 : ℕ) : ℝ)) * θ) : ℂ) * (Real.cos θ : ℂ)) * Complex.I_sq
  · simp only [multiSensorTridiagMode_apply, ite_eq_right (fun h ↦ absurd h hj), mul_zero]
    rw [Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right (fun h ↦ by omega), zero_mul],
      Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right (fun h ↦ by omega), zero_mul], add_zero]

/-- Corresponding Hermitian eigenpair of `Complex.I • A₀.map Complex.ofReal` with real eigenvalue
`cos((k + 1)π / (L + 2))`. -/
theorem I_smul_multiSensorFirstRegimeCoeff_mulVec_tridiagMode {N L : ℕ} (hL1 : 1 ≤ L) (hLN : L < N)
    (k : Fin (L + 1)) :
    (Complex.I • (multiSensorFirstRegimeCoeff N L hLN.le ⟨1, by omega⟩ (-1) 1).map
        Complex.ofReal) *ᵥ multiSensorTridiagMode N L k =
      (Real.cos ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (L + 2)) : ℂ) •
        multiSensorTridiagMode N L k := by
  rw [Matrix.smul_mulVec, multiSensorFirstRegimeCoeff_mulVec_tridiagMode hL1 hLN k, smul_smul]
  congr 1
  linear_combination -(Real.cos ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (L + 2)) : ℂ) * Complex.I_sq

private lemma hermitian_eigenvalues₀_of_orthonormalBasis {m : ℕ}
    {H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hH : H.IsHermitian)
    (b : OrthonormalBasis (Fin (m + 2)) ℂ (EuclideanSpace ℂ (Fin (m + 2))))
    (μ : Fin (m + 2) → ℝ) (hb : ∀ i, H.toEuclideanLin (b i) = (μ i : ℂ) • b i)
    (j₀ : Fin (m + 2)) (c₁ : ℝ) (hc₁ : c₁ < μ j₀) (hμ_le : ∀ i, i ≠ j₀ → μ i ≤ c₁) :
    hH.eigenvalues₀ 0 = μ j₀ ∧ hH.eigenvalues₀ 1 ≤ c₁ := by
  have hquad_b : ∀ x : EuclideanSpace ℂ (Fin (m + 2)),
      (⟪x, H.toEuclideanLin x⟫_ℂ).re = ∑ i : Fin (m + 2), μ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := fun x ↦ by
    have hTx : H.toEuclideanLin x = ∑ i, ((μ i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
      conv_lhs => rw [(b.sum_repr' x).symm]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hb i, smul_smul, mul_comm]
    rw [hTx, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_assoc, ← inner_conj_symm x (b i), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 2))))
  let u₀ := hH.eigenvectorBasis (e 0)
  let u₁ := hH.eigenvectorBasis (e 1)
  have hu_eig : ∀ k : Fin (Fintype.card (Fin (m + 2))),
      H.toEuclideanLin (hH.eigenvectorBasis (e k)) =
        (hH.eigenvalues₀ k : ℂ) • hH.eigenvectorBasis (e k) := fun k ↦ by
    rw [hH.toEuclideanLin_eigenvectorBasis (e k)]
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]; rfl
  have htop : hH.eigenvalues₀ 0 = μ j₀ := by
    refine le_antisymm ?_ ?_
    · have h1 : (⟪u₀, H.toEuclideanLin u₀⟫_ℂ).re = hH.eigenvalues₀ 0 := by
        rw [hu_eig 0, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hH.eigenvectorBasis.orthonormal.1 (e 0)]; simp
      rw [← h1, hquad_b u₀]
      calc ∑ i, μ i * ‖⟪b i, u₀⟫_ℂ‖ ^ 2
          ≤ ∑ i, μ j₀ * ‖⟪b i, u₀⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (if hi : i = j₀ then hi ▸ le_rfl else (hμ_le i hi).trans hc₁.le) (sq_nonneg _)
        _ = μ j₀ := by
            rw [← Finset.mul_sum, b.sum_sq_norm_inner_right u₀,
              hH.eigenvectorBasis.orthonormal.1 (e 0), one_pow, mul_one]
    · have hq : ⟪b j₀, H.toEuclideanLin (b j₀)⟫_ℂ =
          ∑ i, (hH.eigenvalues i : ℂ) * (‖⟪hH.eigenvectorBasis i, b j₀⟫_ℂ‖ : ℂ) ^ 2 := by
        conv_lhs => rw [(hH.eigenvectorBasis.sum_repr' (b j₀)).symm]
        exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis _
      have h1 : (⟪b j₀, H.toEuclideanLin (b j₀)⟫_ℂ).re = μ j₀ := by
        rw [hb j₀, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j₀]; simp
      rw [← h1, hq, Complex.re_sum]
      calc ∑ i, ((hH.eigenvalues i : ℂ) * (‖⟪hH.eigenvectorBasis i, b j₀⟫_ℂ‖ : ℂ) ^ 2).re
          ≤ ∑ i, hH.eigenvalues₀ 0 * ‖⟪hH.eigenvectorBasis i, b j₀⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
              exact mul_le_mul_of_nonneg_right (hH.eigenvalues₀_antitone (Fin.zero_le _))
                (sq_nonneg _)
        _ = hH.eigenvalues₀ 0 := by
            rw [← Finset.mul_sum, hH.eigenvectorBasis.sum_sq_norm_inner_right (b j₀),
              b.orthonormal.1 j₀, one_pow, mul_one]
  refine ⟨htop, ?_⟩
  have he01 : e 0 ≠ e 1 := fun heq ↦ by
    have h01 := congrArg Fin.val (e.injective heq)
    have h1v : ((1 : Fin (Fintype.card (Fin (m + 2)))) : ℕ) = 1 := by
      change 1 % Fintype.card (Fin (m + 2)) = 1
      rw [Fintype.card_fin]; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_zero, h1v] at h01; exact Nat.zero_ne_one h01
  have horth : ⟪u₀, u₁⟫_ℂ = 0 := hH.eigenvectorBasis.orthonormal.2 he01
  have hu0n : ‖u₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e 0)
  have hu1n : ‖u₁‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e 1)
  have hcombine : ∀ α β : ℂ, ⟪b j₀, α • u₀ + β • u₁⟫_ℂ = 0 →
      (α ≠ 0 ∨ β ≠ 0) → hH.eigenvalues₀ 1 ≤ c₁ := fun α β hzero hne ↦ by
    set x : EuclideanSpace ℂ (Fin (m + 2)) := α • u₀ + β • u₁
    have hnorm_sq : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      dsimp [x]
      have h0 : ⟪α • u₀, β • u₁⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, horth]; simp
      simp_rw [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, norm_smul, norm_smul,
        hu0n, hu1n, mul_one, mul_one]
    have hx_pos : 0 < ‖x‖ ^ 2 := by
      rw [hnorm_sq]; rcases hne with hα | hβ
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr hα), sq_nonneg ‖β‖]
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr hβ), sq_nonneg ‖α‖]
    have hlo : hH.eigenvalues₀ 1 * ‖x‖ ^ 2 ≤ (⟪x, H.toEuclideanLin x⟫_ℂ).re := by
      have hTx : H.toEuclideanLin x =
          (α * (hH.eigenvalues₀ 0 : ℂ)) • u₀ + (β * (hH.eigenvalues₀ 1 : ℂ)) • u₁ := by
        dsimp [x]; rw [map_add, map_smul, map_smul, hu_eig 0, hu_eig 1, smul_smul, smul_smul]
      have hre : (⟪x, H.toEuclideanLin x⟫_ℂ).re =
          hH.eigenvalues₀ 0 * ‖α‖ ^ 2 + hH.eigenvalues₀ 1 * ‖β‖ ^ 2 := by
        rw [hTx]; dsimp [x]
        have hu10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, horth, hu10,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu0n, hu1n]
        simp only [mul_zero, add_zero, zero_add, Complex.add_re, RCLike.ofReal_one, one_pow,
          mul_one]
        have ht : ∀ (r : ℝ) (z : ℂ), ((starRingEnd ℂ) z * (z * (r : ℂ))).re = r * ‖z‖ ^ 2 :=
          fun r z ↦ by
            rw [show (starRingEnd ℂ) z * (z * (r : ℂ)) = (r : ℂ) * (z * (starRingEnd ℂ) z)
                by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
              Complex.ofReal_re]
        rw [ht, ht]
      rw [hre, hnorm_sq]
      nlinarith [hH.eigenvalues₀_antitone (Fin.zero_le (1 : Fin (Fintype.card (Fin (m + 2))))),
        sq_nonneg ‖α‖]
    have hhi : (⟪x, H.toEuclideanLin x⟫_ℂ).re ≤ c₁ * ‖x‖ ^ 2 := by
      rw [hquad_b x, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i = j₀
      · subst hi; simp [x, hzero]
      · exact mul_le_mul_of_nonneg_right (hμ_le i hi) (sq_nonneg _)
    nlinarith
  by_cases h1 : ⟪b j₀, u₁⟫_ℂ = 0
  · exact hcombine 0 1 (by simp [h1]) (Or.inr one_ne_zero)
  · exact hcombine ⟪b j₀, u₁⟫_ℂ (-⟪b j₀, u₀⟫_ℂ)
      (by rw [inner_add_right, inner_smul_right, inner_smul_right]; ring) (Or.inl h1)

private lemma multiSensorFirstRegimeCoeff_spectral_gap {m L : ℕ} (hL1 : 1 ≤ L) (hLN : L < m + 2) :
    (isHermitian_I_smul_map_ofReal (transpose_multiSensorFirstRegimeCoeff (m + 2) L hLN.le
        ⟨1, by omega⟩ (-1) 1)).eigenvalues₀ 0 = Real.cos (Real.pi / (L + 2)) ∧
    (isHermitian_I_smul_map_ofReal (transpose_multiSensorFirstRegimeCoeff (m + 2) L hLN.le
        ⟨1, by omega⟩ (-1) 1)).eigenvalues₀ 1 <
      (isHermitian_I_smul_map_ofReal (transpose_multiSensorFirstRegimeCoeff (m + 2) L hLN.le
        ⟨1, by omega⟩ (-1) 1)).eigenvalues₀ 0 ∧
    (Complex.I • (multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1).map
        Complex.ofReal) *ᵥ (multiSensorFirstRegimeLeadingVec (m + 2) L).ofLp =
      ((isHermitian_I_smul_map_ofReal (transpose_multiSensorFirstRegimeCoeff (m + 2) L hLN.le
        ⟨1, by omega⟩ (-1) 1)).eigenvalues₀ 0 : ℂ) •
        (multiSensorFirstRegimeLeadingVec (m + 2) L).ofLp := by
  let A₀ := multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1
  have hH₀ : (Complex.I • A₀.map Complex.ofReal).IsHermitian :=
    isHermitian_I_smul_map_ofReal (transpose_multiSensorFirstRegimeCoeff _ _ _ _ _ _)
  let K : ℕ := m + 2 - L - 1
  let f : Fin (m + 2) → EuclideanSpace ℂ (Fin (m + 2)) := fun i ↦
    if hi : (i : ℕ) < K then WithLp.toLp 2 (Pi.single i (1 : ℂ))
    else (((multiSensorTridiagNorm L ⟨(i : ℕ) - K, by omega⟩)⁻¹ : ℝ) : ℂ) •
      WithLp.toLp 2 (multiSensorTridiagMode (m + 2) L ⟨(i : ℕ) - K, by omega⟩)
  let μ : Fin (m + 2) → ℝ := fun i ↦
    if (i : ℕ) < K then 0
    else Real.cos (((((i : ℕ) - K) + 1 : ℕ) : ℝ) * Real.pi / (L + 2))
  have hf_eig : ∀ i : Fin (m + 2),
      (Complex.I • A₀.map Complex.ofReal).toEuclideanLin (f i) = (μ i : ℂ) • f i := fun i ↦ by
    by_cases hi : (i : ℕ) < K
    · simp only [f, μ, hi, dite_true, ite_true, Complex.ofReal_zero, zero_smul]
      ext j; change ((Complex.I • A₀.map Complex.ofReal) *ᵥ Pi.single i (1 : ℂ)) j = 0
      dsimp [A₀]
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
        Matrix.col_apply, Matrix.map_apply,
        show (1 : Fin (m + 2)) = ⟨1, by omega⟩ from rfl,
        multiSensorFirstRegimeCoeff_p1_apply hL1 hLN,
        ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]
      simp
    · simp only [f, μ, hi, dite_false, ite_false]; rw [map_smul, smul_comm]; congr 1; ext j
      exact congrFun (I_smul_multiSensorFirstRegimeCoeff_mulVec_tridiagMode hL1 hLN
        ⟨(i : ℕ) - K, by omega⟩) j
  have hmix : ∀ a b : Fin (m + 2), (a : ℕ) < K → ¬ (b : ℕ) < K → ⟪f a, f b⟫_ℂ = 0 :=
    fun a b ha hb ↦ by
      simp only [f, ha, hb, dite_true, dite_false, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hra : r = a
      · subst hra
        rw [multiSensorTridiagMode_apply, ite_eq_right (fun h ↦ by omega), mul_zero, zero_mul]
      · simp [Pi.single_eq_of_ne hra]
  have hf_ortho : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      by_cases hi : (i : ℕ) < K
      · have hnorm : ‖WithLp.toLp 2 (Pi.single i (1 : ℂ) : Fin (m + 2) → ℂ)‖ = 1 := by
          have hsq : ‖WithLp.toLp 2 (Pi.single i (1 : ℂ) : Fin (m + 2) → ℂ)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
            · simp
            · intro r _ hr; simp [Pi.single_eq_of_ne hr]
            · intro h; exact absurd (Finset.mem_univ i) h
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)
        simp only [f, hi, dite_true, inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow]
      · simp only [f, hi, dite_false, inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (multiSensorTridiagNorm_pos L _)),
          norm_tridiagMode_eq (m + 2) L hLN _,
          inv_mul_cancel₀ (multiSensorTridiagNorm_pos L _).ne', RCLike.ofReal_one, one_pow]
    · simp only [hij, ite_false]
      by_cases hi : (i : ℕ) < K <;> by_cases hj : (j : ℕ) < K
      · simp only [f, hi, hj, dite_true, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_eq_zero fun r _ ↦ by
          by_cases hri : r = i; · subst hri; simp [Pi.single_eq_of_ne hij]
          · simp [Pi.single_eq_of_ne hri]
      · exact hmix i j hi hj
      · rw [← inner_conj_symm, hmix j i hj hi, map_zero]
      · have h1 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH₀) (f i) (f j)
        rw [hf_eig i, hf_eig j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
        have hμne : (μ i : ℂ) - (μ j : ℂ) ≠ 0 :=
          sub_ne_zero.mpr <| Complex.ofReal_injective.ne <| by
            simp only [μ, hi, hj, ite_false]; intro heq
            have hmem : ∀ r : Fin (m + 2), ¬ (r : ℕ) < K →
                ((((r : ℕ) - K) + 1 : ℕ) : ℝ) * Real.pi / (L + 2) ∈ Set.Icc 0 Real.pi :=
              fun r hr ↦ ⟨by positivity, (div_le_iff₀ (by positivity)).mpr <| by
                have : (((r : ℕ) - K + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by
                  exact_mod_cast (by omega : _ ≤ _)
                nlinarith [Real.pi_pos]⟩
            have hinj := Real.strictAntiOn_cos.injOn (hmem i hi) (hmem j hj) heq
            have hmul : (((i : ℕ) - K + 1 : ℕ) : ℝ) * (Real.pi / (L + 2)) =
                (((j : ℕ) - K + 1 : ℕ) : ℝ) * (Real.pi / (L + 2)) := by
              linarith [show (((i : ℕ) - K + 1 : ℕ) : ℝ) * Real.pi / (L + 2) =
                  (((i : ℕ) - K + 1 : ℕ) : ℝ) * (Real.pi / (L + 2)) by ring,
                show (((j : ℕ) - K + 1 : ℕ) : ℝ) * Real.pi / (L + 2) =
                  (((j : ℕ) - K + 1 : ℕ) : ℝ) * (Real.pi / (L + 2)) by ring]
            have hnat : (i : ℕ) - K + 1 = (j : ℕ) - K + 1 := by
              exact_mod_cast mul_right_cancel₀ (by positivity : Real.pi / ((L : ℝ) + 2) ≠ 0) hmul
            exact hij (Fin.ext (by omega))
        exact (mul_eq_zero.mp (by rw [sub_mul, h1, sub_self])).resolve_left hμne
  let b : OrthonormalBasis (Fin (m + 2)) ℂ (EuclideanSpace ℂ (Fin (m + 2))) :=
    (basisOfOrthonormalOfCardEqFinrank hf_ortho (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hf_ortho)
  have hb_eq : ∀ i, b i = f i := fun i ↦ by simp [b, coe_basisOfOrthonormalOfCardEqFinrank]
  let j₀ : Fin (m + 2) := ⟨K, by omega⟩
  have hμj₀ : μ j₀ = Real.cos (Real.pi / (L + 2)) := by simp [μ, j₀]
  let c₁ : ℝ := max 0 (Real.cos (2 * Real.pi / (L + 2)))
  have hc₁_lt : c₁ < μ j₀ := by
    rw [hμj₀]
    have hpos_arg : (0 : ℝ) < Real.pi / ((L : ℝ) + 2) := by positivity
    refine max_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩)
      (Real.strictAntiOn_cos ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩
        (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)))
    · have : (3 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 3 ≤ L + 2 by omega)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 2)]; nlinarith [Real.pi_pos]
    · have : (2 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 2 ≤ L + 2 by omega)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 2)]; nlinarith [Real.pi_pos]
  have hμ_le : ∀ i : Fin (m + 2), i ≠ j₀ → μ i ≤ c₁ := fun i hi ↦ by
    by_cases hlt : (i : ℕ) < K
    · simp only [μ, hlt, ite_true]; exact le_max_left _ _
    · simp only [μ, hlt, ite_false]
      refine le_trans (Real.strictAntiOn_cos.antitoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_)
        (le_max_right _ _)
      · have : (2 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 2 ≤ L + 2 by omega)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 2)]; nlinarith [Real.pi_pos]
      · have : (((i : ℕ) - K + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (by omega : _ ≤ _)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 2)]; nlinarith [Real.pi_pos]
      · have hne : (i : ℕ) ≠ K := fun h ↦ hi (Fin.ext h)
        have h2r : (2 : ℝ) ≤ (((i : ℕ) - K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2r Real.pi_pos.le)
          (by positivity)
  obtain ⟨htop_eq, hsecond_le⟩ := hermitian_eigenvalues₀_of_orthonormalBasis hH₀ b μ
    (fun i ↦ by rw [hb_eq]; exact hf_eig i) j₀ c₁ hc₁_lt hμ_le
  have hv₀_eq : multiSensorFirstRegimeLeadingVec (m + 2) L = f j₀ := by
    ext r; simp [f, j₀, multiSensorFirstRegimeLeadingVec_apply]
  refine ⟨htop_eq.trans hμj₀, by linarith, ?_⟩
  rw [htop_eq, hv₀_eq]; ext r; exact congrFun (congrArg WithLp.ofLp (hf_eig j₀)) r

/-- **Theorem 4.12** (eq. 4.53): For `1 ≤ L < N`, `p = 1` (1-indexed `p = 2`), `b_2 = -1`, `d = 1`,
and `ouDiffusion S = multiSensorDiffDiag N L 1`, the top eigenvalue of `ε • (I • Q(ε))` converges
to `cos(π / (L + 2))` as `ε → ∞`, and any family of eventually unit top eigenvectors of
`I • Q(ε)` converges up to phase (and directly when phase-aligned) to
`multiSensorFirstRegimeLeadingVec N L`. -/
theorem tendsto_multiSensor_firstRegime_leading_eigenvector {N M L : ℕ} [NeZero N]
    (hL1 : 1 ≤ L) (hLN : L < N) {S : Matrix (Fin N) (Fin M) ℝ}
    (hS : ouDiffusion S = multiSensorDiffDiag N L 1)
    {u : ℝ → EuclideanSpace ℂ (Fin N)} (hu_norm : ∀ᶠ ε in atTop, ‖u ε‖ = 1)
    (hu_eig : ∀ᶠ ε in atTop,
      (Complex.I • (ouLeadMatrix (perturbedCirculantFriction
          (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S).map Complex.ofReal) *ᵥ (u ε).ofLp =
        ((isHermitian_I_smul_map_ofReal (transpose_ouLeadMatrix
          (perturbedCirculantFriction (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S)).eigenvalues₀
          ⟨0, by simp [NeZero.pos N]⟩ : ℂ) • (u ε).ofLp) :
    Tendsto (fun ε ↦ ε * (isHermitian_I_smul_map_ofReal (transpose_ouLeadMatrix
        (perturbedCirculantFriction (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S)).eigenvalues₀
        ⟨0, by simp [NeZero.pos N]⟩)
      atTop (𝓝 (Real.cos (Real.pi / (L + 2)))) ∧
    Tendsto (fun ε ↦ ‖u ε - ⟪multiSensorFirstRegimeLeadingVec N L, u ε⟫_ℂ •
        multiSensorFirstRegimeLeadingVec N L‖) atTop (𝓝 0) ∧
    ((∀ᶠ ε in atTop,
        0 ≤ (⟪multiSensorFirstRegimeLeadingVec N L, u ε⟫_ℂ).re ∧
        (⟪multiSensorFirstRegimeLeadingVec N L, u ε⟫_ℂ).im = 0) →
      Tendsto u atTop (𝓝 (multiSensorFirstRegimeLeadingVec N L))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  have hidx0 : (⟨0, by simp [NeZero.pos (m + 2)]⟩ : Fin (Fintype.card (Fin (m + 2)))) = 0 :=
    Fin.ext (by simp)
  simp only [hidx0] at hu_eig ⊢
  obtain ⟨htop_eq, hgap, hv₀_eig⟩ := multiSensorFirstRegimeCoeff_spectral_gap hL1 hLN
  have hlim : Tendsto
      (fun ε : ℝ ↦ ε • ouLeadMatrix (perturbedCirculantFriction
        (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S)
      atTop (𝓝 (multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1)) := by
    refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ ?_
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp <| isMatrixBigOAtTop_ouLeadMatrix_multiSensor
      (N := m + 2) (L := L) (p := ⟨1, by omega⟩) (b_p := -1) (d := 1)
      (by intro h; have := congrArg Fin.val h; simp at this) (by norm_num) hLN.le hS j k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero.const_mul (max C 0)))
    filter_upwards [hC, Filter.eventually_gt_atTop (0 : ℝ)] with ε hεC hε0
    have h1 : |ouLeadMatrix (perturbedCirculantFriction
          (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
        ε⁻¹ * multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k| ≤
        C * (1 / ε ^ 2) := by
      have h' : ‖((ouLeadMatrix (perturbedCirculantFriction
            (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
          ε⁻¹ * multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k : ℝ) : ℂ)‖ ≤
          C * (1 / ε ^ 2) := by
        simpa [Matrix.sub_apply, Matrix.map_apply, multiSensorFirstRegimeApprox_apply,
          Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / ε ^ 2)] using hεC
      rwa [Complex.norm_real, Real.norm_eq_abs] at h'
    have habs_eq :
        |ε * ouLeadMatrix (perturbedCirculantFriction
            (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
          multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k| =
        ε * |ouLeadMatrix (perturbedCirculantFriction
            (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
          ε⁻¹ * multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k| := by
      calc |ε * ouLeadMatrix (perturbedCirculantFriction
              (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
            multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k|
          = |ε * (ouLeadMatrix (perturbedCirculantFriction
              (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
            ε⁻¹ * multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k)| := by
            congr 1; field_simp [hε0.ne']
        _ = |ε| * |ouLeadMatrix (perturbedCirculantFriction
              (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
            ε⁻¹ * multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k| :=
            abs_mul _ _
        _ = ε * |ouLeadMatrix (perturbedCirculantFriction
              (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
            ε⁻¹ * multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k| := by
            rw [abs_of_pos hε0]
    rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, habs_eq]
    calc ε * |ouLeadMatrix (perturbedCirculantFriction
            (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S j k -
          ε⁻¹ * multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1 j k|
        ≤ ε * (max C 0 * (1 / ε ^ 2)) := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))) hε0.le
      _ = max C 0 * ε⁻¹ := by field_simp [hε0.ne']
  have hres := tendsto_skewSymm_leading_eigenvector_of_tendsto
    (fun ε ↦ transpose_ouLeadMatrix (perturbedCirculantFriction
      (Function.update 0 ⟨1, by omega⟩ (-1)) ε) S)
    (transpose_multiSensorFirstRegimeCoeff (m + 2) L hLN.le ⟨1, by omega⟩ (-1) 1)
    (Filter.eventually_gt_atTop (0 : ℝ)) hlim hgap
    (norm_multiSensorFirstRegimeLeadingVec hLN) hv₀_eig hu_norm hu_eig
  rwa [htop_eq] at hres

end FirstRegimeLeadingEigenvector

/-! ### 2. Second Regime Asymptotic Expansion, Counterexample, and Conjecture 4.5 -/

section SecondRegime

/-- Repaired second-regime limit matrix `A` in Theorem 4.13 (using `ω_{m+n}^{ℓ + 1}` for
`ℓ : Fin L`, matching 1-indexed `ω_{m+n}^ℓ` from Theorem 4.10). -/
def multiSensorSecondRegimeLimit (N L : ℕ) [NeZero N] (p : Fin N) (d : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((d : ℂ) / N) •
    ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
      (if m = 0 ∧ n = 0 then (0 : ℂ)
       else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
           fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1)) /
         (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) •
        Matrix.vecMulVec (circulantMode N m) (circulantMode N n)

/-- Definitional unfolding of `multiSensorSecondRegimeLimit`. -/
theorem multiSensorSecondRegimeLimit_def (N L : ℕ) [NeZero N] (p : Fin N) (d : ℝ) :
    multiSensorSecondRegimeLimit N L p d =
      ((d : ℂ) / N) •
        ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
          (if m = 0 ∧ n = 0 then (0 : ℂ)
           else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
               fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1)) /
             (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) •
            Matrix.vecMulVec (circulantMode N m) (circulantMode N n) := by rfl

private lemma norm_fourierRoot (N : ℕ) (n : Fin N) : ‖fourierRoot N n‖ = 1 := by
  rw [fourierRoot_def, show 2 * Real.pi * Complex.I * (n : ℕ) / N =
      ((2 * Real.pi * (n : ℕ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma fourierRoot_pow_re_lt_one {N : ℕ} [NeZero N] {p : Fin N}
    (hcop : Nat.Coprime (p : ℕ) N) {m : Fin N} (hm : m ≠ 0) :
    (fourierRoot N m ^ (p : ℕ)).re < 1 := by
  have hre : (fourierRoot N m ^ (p : ℕ)).re =
      Real.cos (2 * Real.pi * (m : ℕ) * (p : ℕ) / N) := by
    rw [fourierRoot_def, ← Complex.exp_nat_mul,
      show ((p : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (m : ℕ) / N) =
        ((2 * Real.pi * (m : ℕ) * (p : ℕ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  refine lt_of_le_of_ne (hre ▸ Real.cos_le_one _) fun heq ↦ hm ?_
  have hcos1 : Real.cos (2 * Real.pi * (m : ℕ) * (p : ℕ) / N) = 1 := hre ▸ heq
  have hsin0 : Real.sin (2 * Real.pi * (m : ℕ) * (p : ℕ) / N) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * (m : ℕ) * (p : ℕ) / N)
    rw [hcos1, one_pow] at hsq; exact sq_eq_zero_iff.mp (by linarith)
  have hexp1 : fourierRoot N m ^ (p : ℕ) = 1 := by
    rw [fourierRoot_def, ← Complex.exp_nat_mul,
      show ((p : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (m : ℕ) / N) =
        ((2 * Real.pi * (m : ℕ) * (p : ℕ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos1, hsin0]; simp
  rw [fourierRoot_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hexp1
  obtain ⟨k, hk⟩ := hexp1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul := congrArg (· * (N : ℂ)) hk
  rw [show ((p : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (m : ℕ) / N) * (N : ℂ) =
        (2 * Real.pi * Complex.I) * (((m : ℕ) * (p : ℕ) : ℤ) : ℂ) by
        push_cast; field_simp [hN0],
    show ((k : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) =
        (2 * Real.pi * Complex.I) * ((k * N : ℤ) : ℂ) by push_cast; ring] at hmul
  have hint : ((m : ℕ) * (p : ℕ) : ℤ) = k * N :=
    Int.cast_injective (α := ℂ) (mul_left_cancel₀ h2piI hmul)
  have hdvd : N ∣ (m : ℕ) * (p : ℕ) :=
    Int.ofNat_dvd.mp ⟨k, by push_cast; linarith⟩
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_right hdvd) m.isLt)

private lemma isBigO_zeroRight_div_add_sub {b_p : ℝ} (hb_p : b_p < 0) {w : ℂ}
    (hz_re : 0 < ((b_p : ℂ) * w).re) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦ (b_p : ℂ) / (2 * (ε : ℂ) + (b_p : ℂ) * w) - w⁻¹) id := by
  set z : ℂ := (b_p : ℂ) * w
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; exact hz_re.false
  have hbp_ne : (b_p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_p.ne
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * |b_p| / (‖z‖ * z.re), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h2εz_norm : z.re ≤ ‖2 * (ε : ℂ) + z‖ :=
    (show z.re ≤ (2 * (ε : ℂ) + z).re by simp; linarith).trans (Complex.re_le_norm _)
  have h2εz_ne : 2 * (ε : ℂ) + z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h2εz_norm; linarith
  have hinv : w⁻¹ = (b_p : ℂ) / z := by
    dsimp [z]; rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hbp_ne, one_mul]
  rw [hinv, show (b_p : ℂ) / (2 * (ε : ℂ) + z) - (b_p : ℂ) / z =
      (-2 * (b_p : ℂ) * (ε : ℂ)) / ((2 * (ε : ℂ) + z) * z) by field_simp [h2εz_ne, hz_ne]; ring,
    norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hε]
  have hprod : ‖z‖ * z.re ≤ ‖2 * (ε : ℂ) + z‖ * ‖z‖ := by
    rw [mul_comm ‖z‖ z.re]; exact mul_le_mul_of_nonneg_right h2εz_norm (norm_nonneg z)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  calc 2 * |b_p| * ε / (‖2 * (ε : ℂ) + z‖ * ‖z‖)
      ≤ 2 * |b_p| * ε / (‖z‖ * z.re) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = 2 * |b_p| / (‖z‖ * z.re) * ε := by ring

/-- **Theorem 4.13** (repaired eq. 4.54): In the second regime (`ε → 0⁺`),
`ouLeadMatrix (B ε) S - multiSensorSecondRegimeLimit N L p d = O(ε)` entrywise. -/
theorem isMatrixBigOZeroRight_ouLeadMatrix_multiSensor {N M L : ℕ} [NeZero N]
    {p : Fin N} (hp0 : p ≠ 0) (hcop : Nat.Coprime (p : ℕ) N)
    {b_p d : ℝ} (hb_p : b_p < 0) (hL : L ≤ N)
    {S : Matrix (Fin N) (Fin M) ℝ} (hS : ouDiffusion S = multiSensorDiffDiag N L d) :
    IsMatrixBigOZeroRight
      (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map
          Complex.ofReal - multiSensorSecondRegimeLimit N L p d)
      id := by
  intro j k
  have heq :
      (fun ε : ℝ ↦ ((ouLeadMatrix (perturbedCirculantFriction (Function.update 0 p b_p) ε) S).map
          Complex.ofReal - multiSensorSecondRegimeLimit N L p d) j k) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ((d : ℂ) / N) *
        ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
          if m = 0 ∧ n = 0 then (0 : ℂ)
          else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
            (circulantMode N m j * circulantMode N n k)) *
            ((b_p : ℂ) / (2 * (ε : ℂ) +
                (b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) -
              (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [map_ofReal_ouLeadMatrix_multiSensor hp0 hb_p hL hε hS, multiSensorSecondRegimeLimit_def]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hmn
    · rcases hmn with ⟨rfl, rfl⟩; simp
    · rw [Complex.ofReal_mul]; ring
  have hterm_bigO : ∀ (m n : Fin N) (ℓ : Fin L),
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun ε : ℝ ↦
          if m = 0 ∧ n = 0 then (0 : ℂ)
          else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
            fourierRoot N (m + n) ^ ((ℓ : ℕ) + 1) *
            (circulantMode N m j * circulantMode N n k)) *
            ((b_p : ℂ) / (2 * (ε : ℂ) +
                (b_p : ℂ) * (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) -
              (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)⁻¹))
        id := by
    intro m n ℓ
    by_cases hmn : m = 0 ∧ n = 0
    · simp only [hmn, and_self, ite_true]; exact Asymptotics.isBigO_zero _ _
    · simp only [hmn, ite_false]
      have hz_re : 0 < ((b_p : ℂ) *
          (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)).re := by
        rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re]
        have hm_le : (fourierRoot N m ^ (p : ℕ)).re ≤ 1 := by
          simpa [norm_fourierRoot] using Complex.re_le_norm (fourierRoot N m ^ (p : ℕ))
        have hn_le : (fourierRoot N n ^ (p : ℕ)).re ≤ 1 := by
          simpa [norm_fourierRoot] using Complex.re_le_norm (fourierRoot N n ^ (p : ℕ))
        have hlt : (fourierRoot N m ^ (p : ℕ)).re +
            (fourierRoot N n ^ (p : ℕ)).re - (2 : ℂ).re < 0 := by
          norm_num
          by_cases hm : m = 0
          · linarith [fourierRoot_pow_re_lt_one hcop (fun h ↦ hmn ⟨hm, h⟩)]
          · linarith [fourierRoot_pow_re_lt_one hcop hm]
        nlinarith
      exact (isBigO_zeroRight_div_add_sub hb_p hz_re).const_mul_left _
  refine Asymptotics.IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
  simpa using
    (Asymptotics.IsBigO.sum (s := Finset.univ) fun (m : Fin N) _ ↦
      Asymptotics.IsBigO.sum (s := Finset.univ) fun (n : Fin N) _ ↦
        Asymptotics.IsBigO.sum (s := Finset.univ) fun (ℓ : Fin L) _ ↦
          hterm_bigO m n ℓ).const_mul_left
      ((d : ℂ) / N)

/-- Literal second-regime limit matrix of eq. (4.54) (`arXiv:2409.12102v1`, line 734), which wrote
exponent `1 - ℓ_paper` (0-indexed `-(ℓ : ℤ)`) instead of `ℓ_paper` (`(ℓ : ℕ) + 1`). -/
def multiSensorSecondRegimeLimitLiteral (N L : ℕ) [NeZero N] (p : Fin N) (d : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((d : ℂ) / N) •
    ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
      (if m = 0 ∧ n = 0 then (0 : ℂ)
       else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
           fourierRoot N (m + n) ^ (-(ℓ : ℤ))) /
         (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) •
        Matrix.vecMulVec (circulantMode N m) (circulantMode N n)

/-- Definitional unfolding of `multiSensorSecondRegimeLimitLiteral`. -/
theorem multiSensorSecondRegimeLimitLiteral_def (N L : ℕ) [NeZero N] (p : Fin N) (d : ℝ) :
    multiSensorSecondRegimeLimitLiteral N L p d =
      ((d : ℂ) / N) •
        ∑ m : Fin N, ∑ n : Fin N, ∑ ℓ : Fin L,
          (if m = 0 ∧ n = 0 then (0 : ℂ)
           else ((fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) *
               fourierRoot N (m + n) ^ (-(ℓ : ℤ))) /
             (fourierRoot N m ^ (p : ℕ) + fourierRoot N n ^ (p : ℕ) - 2)) •
            Matrix.vecMulVec (circulantMode N m) (circulantMode N n) := by rfl

/-- Counterexample to literal eq. (4.54) (`arXiv:2409.12102v1`, line 734): for `N = 3`, `L = 1`,
`p = 1`, `b_p = -1`, `d = 1`, and `S = multiSensorVolatility 3 1 1`, the true limit matrix has
`(0, 1)`-entry `-1/9`, whereas literal eq. (4.54) has `(0, 1)`-entry `2/9` and fails the `O(ε)`
expansion as `ε → 0⁺`. -/
theorem multiSensorSecondRegimeLimitLiteral_counterexample :
    ouDiffusion (multiSensorVolatility 3 1 1) = multiSensorDiffDiag 3 1 1 ∧
      multiSensorSecondRegimeLimit 3 1 1 1 0 1 = -(1 / 9 : ℂ) ∧
      multiSensorSecondRegimeLimitLiteral 3 1 1 1 0 1 = (2 / 9 : ℂ) ∧
      ¬ IsMatrixBigOZeroRight
          (fun ε ↦ (ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 3) (-1)) ε)
              (multiSensorVolatility 3 1 1)).map Complex.ofReal -
            multiSensorSecondRegimeLimitLiteral 3 1 1 1)
          id := by
  have hS : ouDiffusion (multiSensorVolatility 3 1 1) = multiSensorDiffDiag 3 1 1 :=
    ouDiffusion_multiSensorVolatility (by norm_num)
  set ω : ℂ := fourierRoot 3 1
  have hω3 : ω ^ 3 = 1 := fourierRoot_pow_card 3 1
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    have hcos : ω.re = Real.cos (2 * Real.pi / 3) := by
      dsimp [ω]; rw [fourierRoot_def]
      simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
      rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    rw [hcos, Complex.one_re, hcos23] at hre; norm_num at hre
  have hω_sum : 1 + ω + ω ^ 2 = 0 :=
    (mul_eq_zero.mp (show (ω - 1) * (1 + ω + ω ^ 2) = 0 by linear_combination hω3)).resolve_left
      (sub_ne_zero.mpr hω_ne1)
  have hω2 : fourierRoot 3 2 = ω ^ 2 := by
    dsimp [ω]; rw [fourierRoot_def, fourierRoot_def, ← Complex.exp_nat_mul]
    congr 1; simp; ring
  have hsqrt3 : (1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3 : ℂ) = 1 / 3 := by
    rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hden1 : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne1
  have hden2 : ω ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hω_ne1 (by linear_combination -ω * h + hω3)
  have hq : ∀ (α : ℕ),
      ((1 : ℂ) / 3) * ∑ m : Fin 3, ∑ n : Fin 3,
          (if m = 0 ∧ n = 0 then (0 : ℂ)
           else ((fourierRoot 3 m - fourierRoot 3 n) * fourierRoot 3 (m + n) ^ α) /
             (fourierRoot 3 m + fourierRoot 3 n - 2)) *
          (circulantMode 3 m 0 * circulantMode 3 n 1) =
        (1 / 9 : ℂ) * (-(ω ^ (α + 1)) - ω ^ (2 * α + 2) + ω ^ α + ω ^ (2 * α) +
          ((ω - ω ^ 2) * ω ^ 2 + (ω ^ 2 - ω) * ω) / (-3)) := by
    intro α
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
    have hω1 : fourierRoot 3 1 = ω := by rfl
    simp only [Fin.sum_univ_three, circulantMode_apply, Fin.val_zero, Fin.val_one, Nat.cast_ofNat,
      pow_zero, pow_one, mul_one, fourierRoot_zero, hω1, hω2, zero_add, add_zero, h12, h21,
      one_pow, true_and, and_true, and_self, one_ne_zero, h2ne0, ite_true, ite_false,
      zero_mul, sub_self, zero_div]
    rw [show (1 : ℂ) + ω - 2 = -(1 - ω) by ring, show (1 : ℂ) + ω ^ 2 - 2 = -(1 - ω ^ 2) by ring,
      show ω + 1 - 2 = ω - 1 by ring, show ω ^ 2 + 1 - 2 = ω ^ 2 - 1 by ring,
      show ω + ω ^ 2 - 2 = -3 by linear_combination hω_sum,
      show ω ^ 2 + ω - 2 = -3 by linear_combination hω_sum,
      show (1 - ω) * ω ^ α / -(1 - ω) = -(ω ^ α) by
        rw [mul_div_right_comm, div_neg,
          div_self (neg_ne_zero.mp (by rw [neg_sub]; exact hden1))]; ring,
      show (1 - ω ^ 2) * (ω ^ 2) ^ α / -(1 - ω ^ 2) = -((ω ^ 2) ^ α) by
        rw [mul_div_right_comm, div_neg,
          div_self (neg_ne_zero.mp (by rw [neg_sub]; exact hden2))]; ring,
      show (ω - 1) * ω ^ α / (ω - 1) = ω ^ α by rw [mul_div_right_comm, div_self hden1, one_mul],
      show (ω ^ 2 - 1) * (ω ^ 2) ^ α / (ω ^ 2 - 1) = (ω ^ 2) ^ α by
        rw [mul_div_right_comm, div_self hden2, one_mul],
      ← pow_mul, pow_succ, pow_succ, pow_succ]
    have hpull : ∀ x : ℂ,
        x * ((1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3 : ℂ)) = (1 / 3 : ℂ) * x := fun x ↦ by
      linear_combination x * hsqrt3
    have hpull' : ∀ x y : ℂ,
        x * ((1 / Real.sqrt 3 : ℂ) * ((1 / Real.sqrt 3 : ℂ) * y)) = (1 / 3 : ℂ) * (x * y) :=
      fun x y ↦ by linear_combination (x * y) * hsqrt3
    simp only [hpull, hpull']; ring
  have htrue : multiSensorSecondRegimeLimit 3 1 1 1 0 1 = -(1 / 9 : ℂ) := by
    have h1 := hq 1
    simp only [multiSensorSecondRegimeLimit_def, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, pow_one, smul_eq_mul,
      Complex.ofReal_one, Nat.cast_ofNat]
    rw [h1]
    linear_combination (-(2 / 27 : ℂ) * ω - 2 / 27) * hω3 + (1 / 27 : ℂ) * hω_sum
  have hlit : multiSensorSecondRegimeLimitLiteral 3 1 1 1 0 1 = (2 / 9 : ℂ) := by
    have h0 := hq 0
    simp only [multiSensorSecondRegimeLimitLiteral_def, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      neg_zero, zpow_zero, pow_one, smul_eq_mul, Complex.ofReal_one, Nat.cast_ofNat]
    simp only [pow_zero] at h0
    rw [h0]
    linear_combination ((1 / 27 : ℂ) * ω - 2 / 27) * hω3 + (-(2 / 27 : ℂ)) * hω_sum
  refine ⟨hS, htrue, hlit, fun hbad ↦ ?_⟩
  have hgood := isMatrixBigOZeroRight_ouLeadMatrix_multiSensor (N := 3) (L := 1) (p := 1)
    (b_p := -1) (d := 1) (by decide) (by decide) (by norm_num) (by omega) hS 0 1
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hgood.sub (hbad 0 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hball⟩ := hC
  let ε : ℝ := min (δ / 2) (1 / (6 * (|C| + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hbound := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) hε_pos
  have hval :
      (((ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 3) (-1)) ε)
          (multiSensorVolatility 3 1 1)).map Complex.ofReal -
        multiSensorSecondRegimeLimit 3 1 1 1) 0 1 -
      ((ouLeadMatrix (perturbedCirculantFriction (Function.update 0 (1 : Fin 3) (-1)) ε)
          (multiSensorVolatility 3 1 1)).map Complex.ofReal -
        multiSensorSecondRegimeLimitLiteral 3 1 1 1) 0 1) = ((1 / 3 : ℝ) : ℂ) := by
    simp only [Matrix.sub_apply, htrue, hlit]; norm_num
  rw [hval, id_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_of_pos hε_pos] at hbound
  have hCε : C * ε ≤ |C| * (1 / (6 * (|C| + 1))) :=
    mul_le_mul (le_abs_self C) (min_le_right _ _) hε_pos.le (abs_nonneg C)
  have hlt : |C| * (1 / (6 * (|C| + 1))) < 1 / 3 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg C]
  linarith

/-- **Conjecture 4.5** (`arXiv:2409.12102v1`, lines 742–748): Phase ordering and unimodal modulus
structure of the leading eigenvector of the repaired second-regime limit matrix
`multiSensorSecondRegimeLimit N L 1 1` for `1 ≤ L < N`.

Because `A` is real skew-symmetric, `(-Complex.I • A)` is Hermitian and its largest real eigenvalue
`lam` corresponds to the leading positive-imaginary eigenpair `A *ᵥ v = (i * lam) • v`.
In 0-indexed `Fin N`, the peak and zero-phase index is `N - L` (1-indexed `N - L + 1`, the first
noise-injected sensor, matching eq. (4.55), the increasing-modulus range `1 ≤ ℓ ≤ N - L`, and the
`N = 10, L = 4` numerical table where the peak occurs at 1-indexed `7 = N - L + 1`). -/
def MultiSensorSecondRegimeEigenvectorConjecture (N L : ℕ) [NeZero N] (hL1 : 1 ≤ L) (hLN : L < N) :
    Prop :=
  let A : Matrix (Fin N) (Fin N) ℂ := multiSensorSecondRegimeLimit N L ⟨1, by omega⟩ 1
  ∃ (lam : ℝ) (v : EuclideanSpace ℂ (Fin N)),
    ‖v‖ = 1 ∧
    (-Complex.I • A) *ᵥ v.ofLp = (lam : ℂ) • v.ofLp ∧
    (∀ (μ : ℝ) (w : Fin N → ℂ), w ≠ 0 → (-Complex.I • A) *ᵥ w = (μ : ℂ) • w → μ ≤ lam) ∧
    Complex.arg (v ⟨N - L, by omega⟩) = 0 ∧
    (∀ j k : Fin N, N - L ≤ (j : ℕ) → j < k → Complex.arg (v k) < Complex.arg (v j)) ∧
    (∀ j : Fin N, (hj : (j : ℕ) < N - L) → ‖v j‖ < ‖v ⟨(j : ℕ) + 1, by omega⟩‖) ∧
    (∀ j : Fin N, N - L ≤ (j : ℕ) → (hj : (j : ℕ) + 1 < N) →
      ‖v ⟨(j : ℕ) + 1, hj⟩‖ < ‖v j‖)

/-- Definitional unfolding of `MultiSensorSecondRegimeEigenvectorConjecture`. -/
theorem multiSensorSecondRegimeEigenvectorConjecture_def (N L : ℕ) [NeZero N] (hL1 : 1 ≤ L)
    (hLN : L < N) :
    MultiSensorSecondRegimeEigenvectorConjecture N L hL1 hLN ↔
      (let A : Matrix (Fin N) (Fin N) ℂ := multiSensorSecondRegimeLimit N L ⟨1, by omega⟩ 1
      ∃ (lam : ℝ) (v : EuclideanSpace ℂ (Fin N)),
        ‖v‖ = 1 ∧
        (-Complex.I • A) *ᵥ v.ofLp = (lam : ℂ) • v.ofLp ∧
        (∀ (μ : ℝ) (w : Fin N → ℂ), w ≠ 0 → (-Complex.I • A) *ᵥ w = (μ : ℂ) • w → μ ≤ lam) ∧
        Complex.arg (v ⟨N - L, by omega⟩) = 0 ∧
        (∀ j k : Fin N, N - L ≤ (j : ℕ) → j < k → Complex.arg (v k) < Complex.arg (v j)) ∧
        (∀ j : Fin N, (hj : (j : ℕ) < N - L) → ‖v j‖ < ‖v ⟨(j : ℕ) + 1, by omega⟩‖) ∧
        (∀ j : Fin N, N - L ≤ (j : ℕ) → (hj : (j : ℕ) + 1 < N) →
          ‖v ⟨(j : ℕ) + 1, hj⟩‖ < ‖v j‖)) := by exact Iff.rfl

/-- **Refutation of the literal modulus inequality in Conjecture 4.5** (`arXiv:2409.12102v1`,
`Chapter4/ch4-cyclicouprocess.tex:747`): the compiled thesis writes
`|v_{1,ℓ}(A)| < |v_{1,ℓ+1}(A)|` for `1 ≤ ℓ ≤ N - L` and `|v_{1,ℓ}(A)| > |v_{1,ℓ+1}(A)|` for
`N - L ≤ ℓ < N - 1`. Whenever `2 ≤ L < N`, the index `ℓ = N - L` (0-indexed `j = N - L - 1`)
belongs to both ranges, making the literal conjunction contradictory for every vector `v`. -/
theorem multiSensorSecondRegimeEigenvectorConjectureLiteral_false {N L : ℕ}
    (hL2 : 2 ≤ L) (hLN : L < N) (v : Fin N → ℂ) :
    ¬ ((∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ N - L →
          (h1 : ℓ - 1 < N) → (h2 : ℓ < N) →
          ‖v ⟨ℓ - 1, h1⟩‖ < ‖v ⟨ℓ, h2⟩‖) ∧
        (∀ ℓ : ℕ, N - L ≤ ℓ → ℓ < N - 1 →
          (h1 : ℓ - 1 < N) → (h2 : ℓ < N) →
          ‖v ⟨ℓ, h2⟩‖ < ‖v ⟨ℓ - 1, h1⟩‖)) := by
  rintro ⟨hinc, hdec⟩
  have h1 : ‖v ⟨N - L - 1, by omega⟩‖ < ‖v ⟨N - L, by omega⟩‖ :=
    hinc (N - L) (by omega) le_rfl (by omega) (by omega)
  have h2 : ‖v ⟨N - L, by omega⟩‖ < ‖v ⟨N - L - 1, by omega⟩‖ :=
    hdec (N - L) le_rfl (by omega) (by omega) (by omega)
  linarith

end SecondRegime

end Papers.arxiv_2409_12102
