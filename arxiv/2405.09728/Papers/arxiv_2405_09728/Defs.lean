/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v3),
   https://arxiv.org/abs/2405.09728v3, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.ToeplitzSplitting
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions for "Hidden Zero Modes and Topology of Multiband Non-Hermitian Systems"

This module defines the shared Bloch-Hamiltonian symbols, real-space Fourier coefficients,
semi-infinite site basis and state-reconstruction helpers, hidden zero mode sequence predicate,
generalized Loschmidt echo, and concrete Example 1 and non-Hermitian SSH operators used across
the formalization of Monkman and Sirker (`arXiv:2405.09728v3`).

## Main declarations

* `Papers.arxiv_2405_09728.blochSymbolOfPeriodic`: lifts a `2π`-periodic continuous Bloch
  Hamiltonian `h : ℝ → Matrix (Fin n) (Fin n) ℂ` to `C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)`.
* `Papers.arxiv_2405_09728.blochFourierCoeff`: real-space hopping matrices
  `h_j = (2π)⁻¹ ∫_0^{2π} h(k) e^{i k j} dk`, Eq. (64) (`(H)_{(r,a),(c,b)} = (h_{c-r})_{a,b}`).
* `Papers.arxiv_2405_09728.siteBasisVec` and `Papers.arxiv_2405_09728.vecHardyOfSeq`: canonical
  orthonormal site basis `|r, a⟩` on `BlockToeplitz.VecHardySpace (EuclideanSpace ℂ (Fin n))` and
  square-summable state synthesis.
* `Papers.arxiv_2405_09728.IsHiddenZeroModeSeq`: hidden zero mode sequence predicate of Eq. (94).
* `Papers.arxiv_2405_09728.timeEvolve` and `Papers.arxiv_2405_09728.loschmidtEcho`:
  non-unitary evolution `e^{-i t H} ψ` and generalized Loschmidt echo of Eq. (301).
* `Papers.arxiv_2405_09728.pauliZ`, `Papers.arxiv_2405_09728.example1Symbol`,
  `Papers.arxiv_2405_09728.example1TruncatedVec`, `Papers.arxiv_2405_09728.sshSymbol`, and
  `Papers.arxiv_2405_09728.sshTruncatedRightVec`.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v3`, `hidden_arxiv_v4.tex`):
Eqs. (49), (64), (94), (213), (264), (301), and Example 1 (line 86).
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_09728

section BlochFourier

private def periodicScaled {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    ℝ → Matrix (Fin n) (Fin n) ℂ :=
  fun r ↦ h (2 * Real.pi * r)

private lemma periodicScaled_periodic {n : ℕ} {h : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hper : Function.Periodic h (2 * Real.pi)) :
    Function.Periodic (periodicScaled h) 1 := fun r ↦ by
  simp only [periodicScaled, mul_add, mul_one]
  exact hper (2 * Real.pi * r)

/-- Lift a `2π`-periodic continuous matrix Bloch Hamiltonian `h(k)` to a continuous matrix symbol
`A(t) = h(2π t)` on `UnitAddCircle = ℝ / ℤ`. -/
def blochSymbolOfPeriodic {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) where
  toFun := (periodicScaled_periodic hper).lift
  continuous_toFun :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
      (hcont.comp (continuous_const.mul continuous_id))

@[simp]
theorem blochSymbolOfPeriodic_apply_coe {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) (r : ℝ) :
    blochSymbolOfPeriodic h hper hcont (r : UnitAddCircle) = h (2 * Real.pi * r) := by
  simp [blochSymbolOfPeriodic, Function.Periodic.lift_coe, periodicScaled]

theorem blochSymbolOfPeriodic_apply_div_two_pi {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) (k : ℝ) :
    blochSymbolOfPeriodic h hper hcont (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) = h k := by
  rw [blochSymbolOfPeriodic_apply_coe]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Matrix Fourier coefficient `h_j = (2π)⁻¹ ∫_0^{2π} h(k) e^{i k j} dk` matching Eq. (64)
of Monkman and Sirker (`h(k) = A(k / 2π)`). -/
def blochFourierCoeff {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (j : ℤ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ k in (0 : ℝ)..(2 * Real.pi),
        A (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) a b *
          Complex.exp (Complex.I * (k : ℂ) * (j : ℂ))

theorem blochFourierCoeff_def {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (j : ℤ) :
    blochFourierCoeff A j = Matrix.of fun a b ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ k in (0 : ℝ)..(2 * Real.pi),
          A (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) a b *
            Complex.exp (Complex.I * (k : ℂ) * (j : ℂ)) := by
  simp only [blochFourierCoeff]

theorem blochFourierCoeff_entry {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (j : ℤ) (a b : Fin n) :
    blochFourierCoeff A j a b =
      fourierCoeff (continuousMatrixEntry A a b : UnitAddCircle → ℂ) (-j) := by
  rw [blochFourierCoeff_def, Matrix.of_apply, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [neg_neg, zero_add, div_one, one_smul]
  have hfn : (fun t : ℝ ↦
      (@fourier 1 j (t : UnitAddCircle) : ℂ) • (continuousMatrixEntry A a b (t : UnitAddCircle))) =
      fun t : ℝ ↦
        A (((((2 * Real.pi * t) / (2 * Real.pi) : ℝ) : UnitAddCircle))) a b *
          Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) * (j : ℂ)) := by
    funext t
    have hdiv : (2 * Real.pi * t) / (2 * Real.pi) = t := by field_simp [Real.pi_ne_zero]
    rw [hdiv, continuousMatrixEntry_apply, smul_eq_mul, mul_comm, fourier_coe_apply]
    congr 2
    push_cast
    ring
  rw [hfn]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun k : ℝ ↦ A (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) a b *
      Complex.exp (Complex.I * (k : ℂ) * (j : ℂ)))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) (by positivity)
  simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at hcomp
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using hcomp.symm

@[simp]
theorem blochFourierCoeff_reflectedSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (j : ℤ) :
    blochFourierCoeff (reflectedSymbol A) j = blochFourierCoeff A (-j) := by
  ext a b
  rw [blochFourierCoeff_entry, blochFourierCoeff_entry, neg_neg,
    continuousMatrixEntry_reflectedSymbol]
  simpa [Function.comp_def] using
    TauCeti.fourierCoeff_comp_neg (continuousMatrixEntry A a b : UnitAddCircle → ℂ) (-j)

@[simp]
theorem blochFourierCoeff_transposeSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (j : ℤ) :
    blochFourierCoeff (transposeSymbol A) j = (blochFourierCoeff A j)ᵀ := by
  ext a b
  rw [Matrix.transpose_apply, blochFourierCoeff_entry, blochFourierCoeff_entry]
  have htr : (continuousMatrixEntry (transposeSymbol A) a b : UnitAddCircle → ℂ) =
      continuousMatrixEntry A b a := by
    ext t; simp [transposeSymbol_apply]
  rw [htr]

@[simp]
theorem blochFourierCoeff_star {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (j : ℤ) :
    blochFourierCoeff (star A) j = (blochFourierCoeff A (-j))ᴴ := by
  ext a b
  rw [Matrix.conjTranspose_apply, blochFourierCoeff_entry, blochFourierCoeff_entry, neg_neg]
  have hst : (continuousMatrixEntry (star A) a b : UnitAddCircle → ℂ) =
      fun t ↦ starRingEnd ℂ (continuousMatrixEntry A b a t) := by
    ext t; simp [continuousMatrixEntry_star, RCLike.star_def]
  rw [hst, fourierCoeff, fourierCoeff, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, map_mul, fourier_neg, starRingEnd_self_apply]

@[simp]
theorem blochFourierCoeff_zero {n : ℕ} (j : ℤ) :
    blochFourierCoeff (0 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) j = 0 := by
  ext a b
  rw [blochFourierCoeff_def, Matrix.of_apply]
  simp

@[simp]
theorem blochFourierCoeff_add {n : ℕ} (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (j : ℤ) :
    blochFourierCoeff (A + B) j = blochFourierCoeff A j + blochFourierCoeff B j := by
  ext a b
  rw [Matrix.add_apply, blochFourierCoeff_entry, blochFourierCoeff_entry, blochFourierCoeff_entry]
  have hA : Integrable (continuousMatrixEntry A a b : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle :=
    (continuousMatrixEntry A a b).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hB : Integrable (continuousMatrixEntry B a b : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle :=
    (continuousMatrixEntry B a b).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAB : (continuousMatrixEntry (A + B) a b : UnitAddCircle → ℂ) =
      (continuousMatrixEntry A a b : UnitAddCircle → ℂ) +
        (continuousMatrixEntry B a b : UnitAddCircle → ℂ) := by
    ext t; simp
  rw [hAB]
  exact congrFun (fourierCoeff.add hA hB) (-j)

@[simp]
theorem blochFourierCoeff_smul {n : ℕ} (c : ℂ)
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (j : ℤ) :
    blochFourierCoeff (c • A) j = c • blochFourierCoeff A j := by
  ext a b
  rw [Matrix.smul_apply, blochFourierCoeff_entry, blochFourierCoeff_entry]
  have hcA : (continuousMatrixEntry (c • A) a b : UnitAddCircle → ℂ) =
      c • (continuousMatrixEntry A a b : UnitAddCircle → ℂ) := by
    ext t; simp
  rw [hcA]
  exact fourierCoeff.const_smul (continuousMatrixEntry A a b : UnitAddCircle → ℂ) c (-j)

@[simp]
theorem blochFourierCoeff_neg {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (j : ℤ) :
    blochFourierCoeff (-A) j = -blochFourierCoeff A j := by
  rw [← neg_one_smul ℂ A, blochFourierCoeff_smul, neg_one_smul]

@[simp]
theorem blochFourierCoeff_sub {n : ℕ} (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (j : ℤ) :
    blochFourierCoeff (A - B) j = blochFourierCoeff A j - blochFourierCoeff B j := by
  rw [sub_eq_add_neg, blochFourierCoeff_add, blochFourierCoeff_neg, sub_eq_add_neg]

/-- Fourier coefficient of a single continuous exponential character `fourier k` on
`UnitAddCircle`. -/
@[simp]
theorem fourierCoeff_fourier_eq_ite (k m : ℤ) :
    fourierCoeff (fourier (T := 1) k : UnitAddCircle → ℂ) m = if m = k then 1 else 0 := by
  rw [fourierCoeff_fourier, Pi.single_apply, eq_comm]

end BlochFourier

section RealSpaceOperators

/-- Orthonormal real-space site basis vector `|r, a⟩` (site `r : ℕ`, internal orbital `a : Fin n`)
in `BlockToeplitz.VecHardySpace (EuclideanSpace ℂ (Fin n))`. -/
def siteBasisVec (n r : ℕ) (a : Fin n) : VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  (vecHardyFinEquiv n).symm (lp.single 2 a (hardyBasis r))

theorem siteBasisVec_def (n r : ℕ) (a : Fin n) :
    siteBasisVec n r a = (vecHardyFinEquiv n).symm (lp.single 2 a (hardyBasis r)) := by
  simp only [siteBasisVec]

theorem orthonormal_siteBasisVec (n : ℕ) :
    Orthonormal ℂ (fun p : ℕ × Fin n ↦ siteBasisVec n p.1 p.2) := by
  rw [orthonormal_iff_ite]
  intro p₁ p₂
  rw [siteBasisVec_def, siteBasisVec_def, ← (vecHardyFinEquiv n).inner_map_map,
    (vecHardyFinEquiv n).apply_symm_apply, (vecHardyFinEquiv n).apply_symm_apply,
    lp.inner_eq_tsum, tsum_fintype]
  by_cases ha : p₁.2 = p₂.2
  · rw [Finset.sum_eq_single p₁.2]
    · simp only [lp.single_apply, ha, Pi.single_eq_same]
      rw [(orthonormal_iff_ite.mp hardyBasis.orthonormal) p₁.1 p₂.1]
      by_cases hr : p₁.1 = p₂.1 <;> simp [Prod.ext_iff, hr, ha]
    · intro b _ hb
      simp [lp.single_apply, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero fun b _ ↦ by
      by_cases hb1 : p₁.2 = b <;> by_cases hb2 : p₂.2 = b
      · exact absurd (hb1.trans hb2.symm) ha
      · simp [lp.single_apply, hb2]
      · simp [lp.single_apply, hb1]
      · simp [lp.single_apply, hb1]]
    simp [show p₁ ≠ p₂ from fun h ↦ ha (congrArg Prod.snd h)]

theorem inner_siteBasisVec (n r : ℕ) (a : Fin n)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    ⟪siteBasisVec n r a, f⟫_ℂ = hardyBasis.repr (vecHardyFinEquiv n f a) r := by
  rw [siteBasisVec_def, ← (vecHardyFinEquiv n).inner_map_map,
    (vecHardyFinEquiv n).apply_symm_apply, lp.inner_eq_tsum, tsum_fintype,
    Finset.sum_eq_single a]
  · simp [lp.single_apply, hardyBasis.repr_apply_apply]
  · intro b _ hba; simp [lp.single_apply, hba]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem eq_zero_iff_forall_inner_siteBasisVec_eq_zero (n : ℕ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    f = 0 ↔ ∀ (r : ℕ) (a : Fin n), ⟪siteBasisVec n r a, f⟫_ℂ = 0 := by
  constructor
  · intro hf r a; simp [hf]
  · intro h
    apply (vecHardyFinEquiv n).injective
    apply lp.ext
    funext a
    apply hardyBasis.repr.injective
    apply lp.ext
    funext r
    have hr := h r a
    rw [inner_siteBasisVec] at hr
    simpa using hr

theorem blockFiniteInclusion_single_eq_siteBasisVec (n m : ℕ) (r : Fin (m + 1)) (a : Fin n) :
    blockFiniteInclusion n m (PiLp.single 2 (r, a) (1 : ℂ)) = siteBasisVec n (r : ℕ) a := by
  rw [blockFiniteInclusion_single, siteBasisVec_def]

theorem inner_continuousBlockToeplitz_siteBasisVec {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (r c : ℕ) (a b : Fin n) :
    ⟪siteBasisVec n r a, continuousBlockToeplitz A (siteBasisVec n c b)⟫_ℂ =
      blochFourierCoeff A ((c : ℤ) - r) a b := by
  let m := max r c
  let r' : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le (le_max_left r c)⟩
  let c' : Fin (m + 1) := ⟨c, Nat.lt_succ_of_le (le_max_right r c)⟩
  have hr : siteBasisVec n r a = blockFiniteInclusion n m (PiLp.single 2 (r', a) (1 : ℂ)) :=
    (blockFiniteInclusion_single_eq_siteBasisVec n m r' a).symm
  have hc : siteBasisVec n c b = blockFiniteInclusion n m (PiLp.single 2 (c', b) (1 : ℂ)) :=
    (blockFiniteInclusion_single_eq_siteBasisVec n m c' b).symm
  have hsec := blockFiniteSection_single_inner A m r' c' a b
  rw [blockFiniteSection_apply, ← adjoint_blockFiniteInclusion,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap] at hsec
  rw [hr, hc, hsec, blochFourierCoeff_entry]
  simp [r', c']

theorem inner_blockFiniteSection_single {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ)
    (r c : Fin (m + 1)) (a b : Fin n) :
    ⟪PiLp.single 2 (r, a) (1 : ℂ),
        blockFiniteSection A m (PiLp.single 2 (c, b) (1 : ℂ))⟫_ℂ =
      blochFourierCoeff A ((c : ℤ) - r) a b := by
  rw [blockFiniteSection_single_inner, blochFourierCoeff_entry]
  congr 1
  ring

private lemma euclideanSpace_inner_single_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) (p : ι) :
    ⟪PiLp.single 2 p (1 : ℂ), x⟫_ℂ = x p := by
  rw [PiLp.inner_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) :
    x = ∑ p : ι, x p • PiLp.single 2 p (1 : ℂ) := by
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p]
  · simp [PiLp.smul_apply]
  · intro q _ hqp; simp [PiLp.smul_apply, hqp.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem blockFiniteSection_apply_coord {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ)
    (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (r : Fin (m + 1)) (a : Fin n) :
    blockFiniteSection A m x (r, a) =
      ∑ c : Fin (m + 1), ∑ b : Fin n, blochFourierCoeff A ((c : ℤ) - r) a b * x (c, b) := by
  rw [← euclideanSpace_inner_single_left (blockFiniteSection A m x) (r, a)]
  conv_lhs => rw [euclideanSpace_eq_sum_single x]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, inner_blockFiniteSection_single,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (M : ℕ)
    (hM : ∀ j : ℤ, M < j.natAbs → blochFourierCoeff A j = 0)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (r : ℕ) (a : Fin n) :
    ⟪siteBasisVec n r a, continuousBlockToeplitz A f⟫_ℂ =
      ∑ c ∈ Finset.range (r + M + 1), ∑ b : Fin n,
        blochFourierCoeff A ((c : ℤ) - r) a b * ⟪siteBasisVec n c b, f⟫_ℂ := by
  let g : VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
    (continuousBlockToeplitz A).adjoint (siteBasisVec n r a)
  have hg_coeff (c : ℕ) (b : Fin n) :
      hardyBasis.repr (vecHardyFinEquiv n g b) c =
        star (blochFourierCoeff A ((c : ℤ) - r) a b) := by
    rw [← inner_siteBasisVec]
    change ⟪siteBasisVec n c b, (continuousBlockToeplitz A).adjoint (siteBasisVec n r a)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, RCLike.star_def,
      ← inner_conj_symm (continuousBlockToeplitz A (siteBasisVec n c b)) (siteBasisVec n r a),
      inner_continuousBlockToeplitz_siteBasisVec]
  let g₀ : VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
    ∑ c ∈ Finset.range (r + M + 1), ∑ b : Fin n,
      star (blochFourierCoeff A ((c : ℤ) - r) a b) • siteBasisVec n c b
  have hg_eq : g = g₀ := by
    rw [← sub_eq_zero, eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
    intro c b
    rw [inner_sub_right, inner_siteBasisVec, hg_coeff]
    have hsum : ⟪siteBasisVec n c b, g₀⟫_ℂ =
        ∑ c' ∈ Finset.range (r + M + 1), ∑ b' : Fin n,
          star (blochFourierCoeff A ((c' : ℤ) - r) a b') *
            ⟪siteBasisVec n c b, siteBasisVec n c' b'⟫_ℂ := by
      simp [g₀, inner_sum, inner_smul_right]
    have horton : ∀ c' b', ⟪siteBasisVec n c b, siteBasisVec n c' b'⟫_ℂ =
        if (c, b) = (c', b') then (1 : ℂ) else 0 := fun c' b' ↦
      (orthonormal_iff_ite.mp (orthonormal_siteBasisVec n)) (c, b) (c', b')
    simp_rw [horton] at hsum
    by_cases hc : c < r + M + 1
    · rw [Finset.sum_eq_single c] at hsum
      · rw [Finset.sum_eq_single b] at hsum
        · simp [hsum]
        · intro b' _ hb'; simp [hb'.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro c' _ hc'
        exact Finset.sum_eq_zero fun b' _ ↦ by simp [hc'.symm]
      · intro hm; exact absurd (Finset.mem_range.mpr hc) hm
    · have hgt : M < ((c : ℤ) - r).natAbs := by omega
      have h0 : blochFourierCoeff A ((c : ℤ) - r) a b = 0 := by
        rw [hM ((c : ℤ) - r) hgt]; rfl
      rw [hsum, h0, star_zero, sub_eq_zero]
      symm
      refine Finset.sum_eq_zero fun c' hc' ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
      have hne : (c, b) ≠ (c', b') := by
        intro h; have h1 : c = c' := congrArg Prod.fst h
        exact hc (h1 ▸ Finset.mem_range.mp hc')
      simp [hne]
  change ⟪siteBasisVec n r a, continuousBlockToeplitz A f⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪g, f⟫_ℂ = _
  rw [hg_eq]
  simp only [g₀, sum_inner, inner_smul_left, starRingEnd_apply, star_star]

/-- Synthesize a square-summable semi-infinite state in
`VecHardySpace (EuclideanSpace ℂ (Fin n))` from site amplitudes `c : ℕ → Fin n → ℂ`. -/
def vecHardyOfSeq {n : ℕ} (c : ℕ → Fin n → ℂ)
    (hc : ∀ a : Fin n, Summable fun r : ℕ ↦ ‖c r a‖ ^ 2) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  (vecHardyFinEquiv n).symm
    ⟨fun a ↦ hardyBasis.repr.symm
      ⟨fun r ↦ c r a, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        (by simpa [Real.rpow_two] using hc a)⟩, Memℓp.all _⟩

theorem inner_siteBasisVec_vecHardyOfSeq {n : ℕ} (c : ℕ → Fin n → ℂ)
    (hc : ∀ a : Fin n, Summable fun r : ℕ ↦ ‖c r a‖ ^ 2) (r : ℕ) (a : Fin n) :
    ⟪siteBasisVec n r a, vecHardyOfSeq c hc⟫_ℂ = c r a := by
  rw [inner_siteBasisVec, vecHardyOfSeq, (vecHardyFinEquiv n).apply_symm_apply]
  simp

theorem norm_sq_vecHardyOfSeq {n : ℕ} (c : ℕ → Fin n → ℂ)
    (hc : ∀ a : Fin n, Summable fun r : ℕ ↦ ‖c r a‖ ^ 2) :
    ‖vecHardyOfSeq c hc‖ ^ 2 = ∑ a : Fin n, ∑' r : ℕ, ‖c r a‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [vecHardyOfSeq, (vecHardyFinEquiv n).symm.norm_map]
  let v : Fin n → lp (fun _ : ℕ ↦ ℂ) 2 := fun a ↦
    ⟨fun r ↦ c r a, (memℓp_gen_iff h2).mpr (by simpa [Real.rpow_two] using hc a)⟩
  let seq : Fin n → HardySpace := fun a ↦ hardyBasis.repr.symm (v a)
  have hlp := lp.norm_rpow_eq_tsum h2 (⟨seq, Memℓp.all _⟩ : lp (fun _ : Fin n ↦ HardySpace) 2)
  simp only [h2eq, Real.rpow_two, tsum_fintype] at hlp
  rw [hlp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [seq]
  rw [(hardyBasis.repr.symm).norm_map (v a)]
  have hinner := lp.norm_rpow_eq_tsum h2 (v a)
  simp only [h2eq, Real.rpow_two] at hinner
  exact hinner

end RealSpaceOperators

section HiddenZeroModes

/-- A sequence of finite-chain vectors `v m` is a **hidden zero mode** for `H m` (Eq. (94) of
Monkman and Sirker) when `v m` is asymptotically normalized (`‖v m‖ → 1`), eventually not an
eigenvector of `H m`, and satisfies `‖H m (v m)‖ → 0` as `m → ∞`. -/
def IsHiddenZeroModeSeq {E : ℕ → Type*}
    [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]
    (H : ∀ m, E m →L[ℂ] E m) (v : ∀ m, E m) : Prop :=
  (∀ᶠ m in atTop, ∀ E₀ : ℂ, H m (v m) ≠ E₀ • v m) ∧
  Tendsto (fun m ↦ ‖v m‖) atTop (𝓝 1) ∧
  Tendsto (fun m ↦ ‖H m (v m)‖) atTop (𝓝 0)

theorem isHiddenZeroModeSeq_iff {E : ℕ → Type*}
    [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]
    (H : ∀ m, E m →L[ℂ] E m) (v : ∀ m, E m) :
    IsHiddenZeroModeSeq H v ↔
      (∀ᶠ m in atTop, ∀ E₀ : ℂ, H m (v m) ≠ E₀ • v m) ∧
      Tendsto (fun m ↦ ‖v m‖) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ ‖H m (v m)‖) atTop (𝓝 0) := Iff.rfl

/-- Diagonal `2 × 2` Pauli matrix `σ_z = diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 else -1) else 0

theorem pauliZ_def :
    pauliZ = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then 1 else -1) else 0 := by
  simp only [pauliZ]

@[simp]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  simp only [pauliZ, Matrix.of_apply]

@[simp]
theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem pauliZ_conj_neg_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliZ * M * pauliZ = -M ↔ M 0 0 = 0 ∧ M 1 1 = 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ_apply, Matrix.neg_apply] at h00 h11
    norm_num at h00 h11
    have hc0 : (2 : ℂ) * M 0 0 = 0 := by linear_combination h00
    have hc1 : (2 : ℂ) * M 1 1 = 0 := by linear_combination h11
    exact ⟨(mul_eq_zero.mp hc0).resolve_left (by norm_num),
      (mul_eq_zero.mp hc1).resolve_left (by norm_num)⟩
  · intro ⟨h00, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h00, h11]

end HiddenZeroModes

section LoschmidtEcho

/-- Non-unitary Schrödinger time evolution `|ψ(t)⟩ = e^{-i t H} |ψ⟩`. -/
def timeEvolve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (t : ℝ) (ψ : E) : E :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ψ

theorem timeEvolve_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t : ℝ) (ψ : E) :
    timeEvolve H t ψ = NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ψ := by
  simp only [timeEvolve]

@[simp]
theorem timeEvolve_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (ψ : E) :
    timeEvolve H 0 ψ = ψ := by
  rw [timeEvolve_def]
  simp

theorem timeEvolve_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t s : ℝ) (ψ : E) :
    timeEvolve H (t + s) ψ = timeEvolve H t (timeEvolve H s ψ) := by
  rw [timeEvolve_def, timeEvolve_def, timeEvolve_def]
  have hcomm : Commute (-(Complex.I * (t : ℂ)) • H) (-(Complex.I * (s : ℂ)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  have hsum : -(Complex.I * ((t + s : ℝ) : ℂ)) • H =
      -(Complex.I * (t : ℂ)) • H + -(Complex.I * (s : ℂ)) • H := by
    push_cast; simp only [mul_add, neg_add, add_smul]
  rw [hsum, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
    ((NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _),
    mul_apply_eq_comp]

theorem timeEvolve_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t : ℝ) {ψ : E} (hψ : ψ ≠ 0) :
    timeEvolve H t ψ ≠ 0 := by
  intro h
  have hback : timeEvolve H (-t) (timeEvolve H t ψ) = ψ := by
    rw [← timeEvolve_add, neg_add_cancel, timeEvolve_zero]
  rw [h, timeEvolve_def, map_zero] at hback
  exact hψ hback.symm

/-- Generalized Loschmidt echo `ℒ(t) = ⟨ψ, e^{-i t H} ψ⟩ / ‖e^{-i t H} ψ‖` (Eq. (301) of
Monkman and Sirker). -/
def loschmidtEcho {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (ψ : E) (t : ℝ) : ℂ :=
  ⟪ψ, timeEvolve H t ψ⟫_ℂ / (‖timeEvolve H t ψ‖ : ℂ)

theorem loschmidtEcho_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (ψ : E) (t : ℝ) :
    loschmidtEcho H ψ t = ⟪ψ, timeEvolve H t ψ⟫_ℂ / (‖timeEvolve H t ψ‖ : ℂ) := by
  simp only [loschmidtEcho]

@[simp]
theorem loschmidtEcho_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H : E →L[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    loschmidtEcho H ψ 0 = 1 := by
  rw [loschmidtEcho_def, timeEvolve_zero, hψ, inner_self_eq_norm_sq_to_K, hψ]
  simp

end LoschmidtEcho

section SharedModels

/-- Scalar Bloch symbol `h(k) = 1 + 2 e^{-ik}` of Example 1 (line 86 of Monkman and Sirker). -/
def example1Symbol : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ) :=
  ofMatrixContinuousMap (Matrix.of fun _ _ ↦ 1 + (2 : ℂ) • fourier (T := 1) (-1))

theorem example1Symbol_def :
    example1Symbol =
      ofMatrixContinuousMap (Matrix.of fun _ _ ↦ 1 + (2 : ℂ) • fourier (T := 1) (-1)) := by
  simp only [example1Symbol]

@[simp]
theorem example1Symbol_apply (t : UnitAddCircle) :
    example1Symbol t 0 0 = 1 + 2 * fourier (T := 1) (-1) t := by
  simp [example1Symbol]

/-- Finite truncated right zero mode `v_r = (-1)^r √3 / 2^{r+1}` of Example 1 (line 96). -/
def example1TruncatedVec (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) :=
  WithLp.toLp 2 fun p : Fin (m + 1) × Fin 1 ↦
    (((-1 : ℝ) ^ (p.1 : ℕ) * Real.sqrt 3 / (2 : ℝ) ^ ((p.1 : ℕ) + 1) : ℝ) : ℂ)

theorem example1TruncatedVec_def (m : ℕ) :
    example1TruncatedVec m = WithLp.toLp 2 fun p : Fin (m + 1) × Fin 1 ↦
      (((-1 : ℝ) ^ (p.1 : ℕ) * Real.sqrt 3 / (2 : ℝ) ^ ((p.1 : ℕ) + 1) : ℝ) : ℂ) := by
  simp only [example1TruncatedVec]

@[simp]
theorem example1TruncatedVec_apply (m : ℕ) (p : Fin (m + 1) × Fin 1) :
    example1TruncatedVec m p =
      (((-1 : ℝ) ^ (p.1 : ℕ) * Real.sqrt 3 / (2 : ℝ) ^ ((p.1 : ℕ) + 1) : ℝ) : ℂ) := by
  simp only [example1TruncatedVec, WithLp.ofLp_toLp]

/-- `2 × 2` Bloch symbol of the non-Hermitian SSH model (Eq. (213) of Monkman and Sirker). -/
def sshSymbol (t₁ γ : ℝ) : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then
      ContinuousMap.const UnitAddCircle ((t₁ + γ / 2 : ℝ) : ℂ) + fourier (T := 1) (-1)
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then
      ContinuousMap.const UnitAddCircle ((t₁ - γ / 2 : ℝ) : ℂ) + fourier (T := 1) 1
    else 0

theorem sshSymbol_def (t₁ γ : ℝ) :
    sshSymbol t₁ γ = ofMatrixContinuousMap (Matrix.of fun i j : Fin 2 ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then
        ContinuousMap.const UnitAddCircle ((t₁ + γ / 2 : ℝ) : ℂ) + fourier (T := 1) (-1)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then
        ContinuousMap.const UnitAddCircle ((t₁ - γ / 2 : ℝ) : ℂ) + fourier (T := 1) 1
      else 0) := by
  simp only [sshSymbol]

@[simp]
theorem sshSymbol_apply_00 (t₁ γ : ℝ) (t : UnitAddCircle) :
    sshSymbol t₁ γ t 0 0 = 0 := by
  simp [sshSymbol]

@[simp]
theorem sshSymbol_apply_11 (t₁ γ : ℝ) (t : UnitAddCircle) :
    sshSymbol t₁ γ t 1 1 = 0 := by
  simp [sshSymbol]

@[simp]
theorem sshSymbol_apply_01 (t₁ γ : ℝ) (t : UnitAddCircle) :
    sshSymbol t₁ γ t 0 1 = ((t₁ + γ / 2 : ℝ) : ℂ) + fourier (T := 1) (-1) t := by
  simp [sshSymbol]

@[simp]
theorem sshSymbol_apply_10 (t₁ γ : ℝ) (t : UnitAddCircle) :
    sshSymbol t₁ γ t 1 0 = ((t₁ - γ / 2 : ℝ) : ℂ) + fourier (T := 1) 1 t := by
  simp [sshSymbol]

/-- Finite truncated right zero mode `v` of the non-Hermitian SSH chain (Eq. (264)). -/
def sshTruncatedRightVec (t₁ γ : ℝ) (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) :=
  WithLp.toLp 2 fun p : Fin (m + 1) × Fin 2 ↦
    if p.2 = 0 then 0
    else ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (p.1 : ℕ) : ℝ) : ℂ)

theorem sshTruncatedRightVec_def (t₁ γ : ℝ) (m : ℕ) :
    sshTruncatedRightVec t₁ γ m = WithLp.toLp 2 fun p : Fin (m + 1) × Fin 2 ↦
      if p.2 = 0 then 0
      else ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (p.1 : ℕ) : ℝ) : ℂ) := by
  simp only [sshTruncatedRightVec]

@[simp]
theorem sshTruncatedRightVec_apply (t₁ γ : ℝ) (m : ℕ) (p : Fin (m + 1) × Fin 2) :
    sshTruncatedRightVec t₁ γ m p =
      if p.2 = 0 then 0
      else ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (p.1 : ℕ) : ℝ) : ℂ) := by
  simp only [sshTruncatedRightVec, WithLp.ofLp_toLp]

end SharedModels

end Papers.arxiv_2405_09728

end
end
