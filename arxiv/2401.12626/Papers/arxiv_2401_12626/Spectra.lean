module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.BlockIndex
public import Papers.arxiv_2401_12626.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Hardy.Toeplitz
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Fredholm.Basic

/-!
# Spectral Theory of Tridiagonal $k$-Toeplitz and $k$-Laurent Operators

Formalization of Sections 2.2 and 2.3 of Ammari--Barandun--De Bruijn--Liu--Thalhammer,
*Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the
non-Hermitian skin effect* (`arXiv:2401.12626v1`):

- **Operator and shift bridges**: `tridiagToeplitzOp_eq_blockToeplitzLp`,
  `tridiagLaurentOp_eq_blockLaurentLp`, `leadingMinorB0_sub_const`, `tridiagHardyOp_sub_const`,
  `tridiagToeplitzOp_sub_const`, and `adjoint_tridiagHardyOp`.
- **F. and M. Riesz boundary uniqueness (Theorem 2.1)**: scalar (`thm_F_M_riesz`,
  `thm_F_M_riesz_ae`) and vector (`thm_F_M_riesz_vec`, `thm_F_M_riesz_vec_ae`) boundary-zero
  measure-zero theorems on `H²(𝕋)` and `H²(𝕋, ℂᵏ)`.
- **Coburn's lemma for tridiagonal `k`-Toeplitz operators (Theorem 2.2)**:
  `thm_coburn_tridiagonal`, proving that when `det(f)` does not vanish identically on `𝕋`,
  either `T(f)` has trivial kernel, `T(f)` has dense range, or the leading `(k - 1) × (k - 1)`
  principal minor `B₀` of `A₀` has nontrivial kernel (with a common kernel vector in
  `ker(z₀⁻¹ A_{-1} + A₀) ∩ ker(A₁)` for some `z₀ ∈ (ℂ \ {0}) ∪ {∞}`).
- **Essential spectrum and Gohberg index (Theorems 2.3 and 2.4)**:
  `isFredholm_tridiagToeplitzOp_iff`, `essentialSpectrum_tridiagToeplitzOp`,
  `thm_essential_spectrum`, `index_tridiagToeplitzOp`, `thm_winding_number`, and
  `thm_winding_number_block`.
- **Full spectrum characterization and `k = 2` optimality examples (Theorem 2.5)**:
  `thm_winding_spectrum`, `optimality_example_outside_spectrum`, and
  `optimality_example_in_spectrum`.
- **Tridiagonal `k`-Laurent spectrum (Theorem 2.6)**: `thm_laurent_spectrum`.

## Main declarations

- Bridges: `tridiagToeplitzOp_eq_blockToeplitzLp`, `tridiagLaurentOp_eq_blockLaurentLp`,
  `leadingMinorB0_sub_const`, `tridiagHardyOp_sub_const`, `tridiagToeplitzOp_sub_const`,
  `adjoint_tridiagHardyOp`.
- Theorem 2.1: `thm_F_M_riesz`, `thm_F_M_riesz_ae`, `thm_F_M_riesz_vec`, `thm_F_M_riesz_vec_ae`.
- Theorem 2.2: `thm_coburn_tridiagonal`.
- Theorems 2.3 & 2.4: `isFredholm_tridiagToeplitzOp_iff`, `essentialSpectrum_tridiagToeplitzOp`,
  `thm_essential_spectrum`, `index_tridiagToeplitzOp`, `thm_winding_number`,
  `thm_winding_number_block`.
- Theorem 2.5 & examples: `thm_winding_spectrum`, `optimality_example_outside_spectrum`,
  `optimality_example_in_spectrum`.
- Theorem 2.6: `thm_laurent_spectrum`.

## Source correspondence

Corresponds to `spectrum_tridiag.tex` (`arXiv:2401.12626v1`):
- `\label{thm: F. and M. Riesz}`: `thm_F_M_riesz`, `thm_F_M_riesz_ae`, `thm_F_M_riesz_vec`,
  `thm_F_M_riesz_vec_ae`.
- `\label{thm: coburns lemma tridiagonal}`: `thm_coburn_tridiagonal`.
- `\label{thm: essential spectrum}`: `isFredholm_tridiagToeplitzOp_iff`,
  `essentialSpectrum_tridiagToeplitzOp`, `thm_essential_spectrum`.
- `\label{thm: windingnumber}`: `index_tridiagToeplitzOp`, `thm_winding_number`,
  `thm_winding_number_block`.
- `\label{thm: windingspectrum}` and surrounding `k = 2` examples: `thm_winding_spectrum`,
  `optimality_example_outside_spectrum`, `optimality_example_in_spectrum`.
- Section 2.3 tridiagonal `k`-Laurent spectrum theorem: `thm_laurent_spectrum`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2401_12626

/-! ### 1. Operator and Shift Bridges -/

/-- `tridiagToeplitzOp hk a b c` coincides with `Toeplitz.blockToeplitzLp` for the symbol
`tridiagSymbolCircle hk a b c`. -/
theorem tridiagToeplitzOp_eq_blockToeplitzLp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    tridiagToeplitzOp hk a b c =
      Toeplitz.blockToeplitzLp hk (tridiagSymbolCircle hk a b c) := by
  rw [tridiagToeplitzOp_def, tridiagHardyOp_def, Toeplitz.blockToeplitzLp_def]

/-- `tridiagLaurentOp hk a b c` coincides with `Toeplitz.blockLaurentLp` for the symbol
`tridiagSymbolCircle hk a b c`. -/
theorem tridiagLaurentOp_eq_blockLaurentLp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    tridiagLaurentOp hk a b c =
      Toeplitz.blockLaurentLp hk (tridiagSymbolCircle hk a b c) := by
  rw [tridiagLaurentOp_def, tridiagLaurentCircleOp_def, Toeplitz.blockLaurentLp_def]

/-- Shifting the diagonal entries `a` by `-μ` shifts `leadingMinorB0` by `-μ • 1`. -/
theorem leadingMinorB0_sub_const {k : ℕ} (a b c : Fin k → ℂ) (μ : ℂ) :
    leadingMinorB0 (fun i ↦ a i - μ) b c =
      leadingMinorB0 a b c - μ • (1 : Matrix (Fin (k - 1)) (Fin (k - 1)) ℂ) := by
  ext i j
  simp only [leadingMinorB0_apply, blockA0_sub_const, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · have hval : (⟨i.1, by omega⟩ : Fin k) ≠ ⟨j.1, by omega⟩ := fun h' ↦
      h (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h'))
    simp [h, hval]

/-- Shifting the diagonal entries `a` by `-μ` shifts `tridiagHardyOp` by `-μ • 1`. -/
theorem tridiagHardyOp_sub_const {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    tridiagHardyOp hk (fun i ↦ a i - μ) b c =
      tridiagHardyOp hk a b c -
        μ • (1 : Toeplitz.HardyVecSpace k →L[ℂ] Toeplitz.HardyVecSpace k) := by
  rw [tridiagHardyOp_def, tridiagHardyOp_def, tridiagSymbolCircle_sub_const,
    Toeplitz.blockToeplitz_sub_smul]

/-- Shifting the diagonal entries `a` by `-μ` shifts `tridiagToeplitzOp` by `-μ • 1`. -/
theorem tridiagToeplitzOp_sub_const {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    tridiagToeplitzOp hk (fun i ↦ a i - μ) b c =
      tridiagToeplitzOp hk a b c -
        μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [tridiagToeplitzOp_eq_blockToeplitzLp, tridiagToeplitzOp_eq_blockToeplitzLp,
    tridiagSymbolCircle_sub_const, Toeplitz.blockToeplitzLp_sub_smul]

/-- The Hilbert-space adjoint of `tridiagHardyOp hk a b c` is
`tridiagHardyOp hk (star ∘ a) (star ∘ c) (star ∘ b)`. -/
theorem adjoint_tridiagHardyOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    ContinuousLinearMap.adjoint (tridiagHardyOp hk a b c) =
      tridiagHardyOp hk (star ∘ a) (star ∘ c) (star ∘ b) := by
  rw [tridiagHardyOp_def, tridiagHardyOp_def, Toeplitz.adjoint_blockToeplitz]
  congr 1
  ext t i j
  exact congrFun (congrFun (conjTranspose_tridiagSymbolCircle hk a b c t) i) j

/-! ### 2. F. and M. Riesz Boundary Uniqueness (Theorem 2.1) -/

/-- **Theorem 2.1 (F. and M. Riesz, scalar Hardy space `a.e.` form)**: every nonzero function in
`TauCeti.HardySpace` is nonzero almost everywhere on `UnitAddCircle`. -/
theorem thm_F_M_riesz_ae {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t ≠ 0 :=
  TauCeti.HardySpace.ae_ne_zero hf

/-- **Theorem 2.1 (F. and M. Riesz, scalar Hardy space)**: if `f : TauCeti.HardySpace` is
nonzero, then its boundary zero set `{t : UnitAddCircle | f t = 0}` has Haar measure zero. -/
theorem thm_F_M_riesz {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    AddCircle.haarAddCircle (T := 1)
      {t : UnitAddCircle | (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = 0} = 0 := by
  simpa [MeasureTheory.ae_iff] using thm_F_M_riesz_ae hf

/-- **Theorem 2.1 (F. and M. Riesz, vector Hardy space `a.e.` form)**: every nonzero vector
Hardy function `g : Toeplitz.HardyVecSpace k` is nonzero almost everywhere on `UnitAddCircle`. -/
theorem thm_F_M_riesz_vec_ae {k : ℕ} {g : Toeplitz.HardyVecSpace k} (hg : g ≠ 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ∃ j : Fin k, (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t ≠ 0 := by
  have hj : ∃ j : Fin k, g j ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (PiLp.ext h)
  obtain ⟨j, hj⟩ := hj
  exact (thm_F_M_riesz_ae hj).mono fun t ht ↦ ⟨j, ht⟩

/-- **Theorem 2.1 (F. and M. Riesz, vector Hardy space)**: if `g : Toeplitz.HardyVecSpace k` is
nonzero, then the set `{t : UnitAddCircle | ∀ j, (g j) t = 0}` has Haar measure zero. -/
theorem thm_F_M_riesz_vec {k : ℕ} {g : Toeplitz.HardyVecSpace k} (hg : g ≠ 0) :
    AddCircle.haarAddCircle (T := 1)
      {t : UnitAddCircle |
        ∀ j : Fin k, (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = 0} = 0 := by
  have h := thm_F_M_riesz_vec_ae hg
  rw [MeasureTheory.ae_iff] at h
  simpa using h

/-! ### 3. Coburn's Lemma for Tridiagonal $k$-Toeplitz Operators (Theorem 2.2) -/

private lemma inv_fourier_one (t : UnitAddCircle) :
    (fourier (T := 1) 1 t)⁻¹ = fourier (T := 1) (-1) t :=
  inv_eq_of_mul_eq_one_left (TauCeti.fourier_neg_mul_fourier (T := 1) 1 t)

private lemma continuousMatrixToLinf_tridiag_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (i j : Fin k) :
    Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j =
      blockAMinus1 hk b i j • fourierLp (T := 1) ∞ (-1) +
        Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (blockA0 a b c i j) +
        blockAPlus1 hk c i j • fourierLp (T := 1) ∞ 1 := by
  let μ := AddCircle.haarAddCircle (T := 1)
  refine Lp.ext_iff.mpr ?_
  have h0 : ⇑(Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j) =ᵐ[μ]
      fun t ↦ tridiagSymbolCircle hk a b c t i j := by
    rw [Toeplitz.continuousMatrixToLinf_apply]
    exact ContinuousMap.coeFn_toLp (μ := μ) (𝕜 := ℂ) (p := ∞) _
  filter_upwards [h0,
    Lp.coeFn_add (blockAMinus1 hk b i j • fourierLp (T := 1) ∞ (-1) +
      Lp.const ∞ μ (blockA0 a b c i j)) (blockAPlus1 hk c i j • fourierLp (T := 1) ∞ 1),
    Lp.coeFn_add (blockAMinus1 hk b i j • fourierLp (T := 1) ∞ (-1))
      (Lp.const ∞ μ (blockA0 a b c i j)),
    Lp.coeFn_smul (blockAMinus1 hk b i j) (fourierLp (T := 1) ∞ (-1)),
    Lp.coeFn_smul (blockAPlus1 hk c i j) (fourierLp (T := 1) ∞ 1),
    Lp.coeFn_const ∞ μ (blockA0 a b c i j),
    coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) ∞ 1]
    with t ht hadd1 hadd2 hsmul1 hsmul2 hconst hf1 hf2
  rw [ht, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsmul1, hsmul2, Pi.smul_apply, Pi.smul_apply,
    hconst, hf1, hf2, tridiagSymbolCircle_apply, tridiagSymbol_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, inv_fourier_one,
    Function.const_apply]
  ring

private lemma fourierBasis_repr_tridiag_smul {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (i j : Fin k) (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (q : ℤ) :
    (fourierBasis (T := 1)).repr
        (Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j • g) q =
      blockAMinus1 hk b i j * (fourierBasis (T := 1)).repr g (q + 1) +
        blockA0 a b c i j * (fourierBasis (T := 1)).repr g q +
        blockAPlus1 hk c i j * (fourierBasis (T := 1)).repr g (q - 1) := by
  rw [continuousMatrixToLinf_tridiag_apply, ← Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_add, Lp.multiplicationOperator_add,
    Lp.multiplicationOperator_smul, Lp.multiplicationOperator_smul,
    Lp.multiplicationOperator_const, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_apply, map_add, map_add, map_smul, map_smul, map_smul,
    lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, fourierBasis_repr, fourierBasis_repr, fourierBasis_repr,
    TauCeti.fourierCoeff_fourierLp_smul, TauCeti.fourierCoeff_fourierLp_smul,
    ← fourierBasis_repr, ← fourierBasis_repr, ← fourierBasis_repr]
  simp [sub_neg_eq_add]

private def tridiagAmbient {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (g : Toeplitz.HardyVecSpace k) (i : Fin k) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  ∑ j : Fin k,
    Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j •
      (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))

private lemma tridiagHardyOp_eq_zero_iff_mem_orth {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (g : Toeplitz.HardyVecSpace k) :
    tridiagHardyOp hk a b c g = 0 ↔
      ∀ i : Fin k, tridiagAmbient hk a b c g i ∈ TauCeti.hardySubmoduleᗮ := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hcoe : ((tridiagHardyOp hk a b c g i : TauCeti.HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      TauCeti.hardySubmodule.starProjection (tridiagAmbient hk a b c g i) := by
    rw [tridiagHardyOp_def, Toeplitz.blockToeplitz_apply, Submodule.coe_sum]
    simp_rw [TauCeti.coe_toeplitz_apply, ← map_sum, tridiagAmbient]
  simp only [PiLp.zero_apply]
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, hcoe, Submodule.starProjection_apply_eq_zero_iff]

private lemma lp_coeFn_sum_unit {E ι : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (F : ι → Lp E 2 (AddCircle.haarAddCircle (T := 1))) :
    (⇑(∑ r ∈ s, F r) : UnitAddCircle → E) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ ∑ r ∈ s, F r t := by
  let μ := AddCircle.haarAddCircle (T := 1)
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E 2 μ] with t ht
    rw [ht, Pi.zero_apply, Finset.sum_empty]
  | cons a s ha ih =>
    rw [Finset.sum_cons ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ r ∈ s, F r), ih] with t hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_cons ha]

private lemma haarAddCircle_pos_of_nonempty_open {U : Set UnitAddCircle} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < AddCircle.haarAddCircle (T := 1) U := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hsub : closedBall t₀ r ⊆ U :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hball
  have hvol : AddCircle.haarAddCircle (T := 1) = (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have h2r : 2 * r ≤ 1 := by have : r ≤ 1 / 4 := min_le_right _ _; linarith
  have hcball : (0 : ℝ≥0∞) < AddCircle.haarAddCircle (T := 1) (closedBall t₀ r) := by
    rw [hvol, AddCircle.volume_closedBall, min_eq_right h2r]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact hcball.trans_le (measure_mono hsub)

private lemma tridiagAmbient_ne_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hdet : ∃ t₀ : UnitAddCircle, (tridiagSymbolCircle hk a b c t₀).det ≠ 0)
    {g : Toeplitz.HardyVecSpace k} (hg : g ≠ 0) :
    ∃ i : Fin k, tridiagAmbient hk a b c g i ≠ 0 := by
  by_contra hall
  push Not at hall
  let μ := AddCircle.haarAddCircle (T := 1)
  have hae_row (i : Fin k) :
      (fun t : UnitAddCircle ↦
        ∑ j : Fin k, tridiagSymbolCircle hk a b c t i j * (g j : Lp ℂ 2 μ) t) =ᵐ[μ] 0 := by
    have hsum0 := lp_coeFn_sum_unit Finset.univ fun j : Fin k ↦
      Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j • (g j : Lp ℂ 2 μ)
    have hterm : ∀ j : Fin k,
        (fun t : UnitAddCircle ↦
          (Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j •
            (g j : Lp ℂ 2 μ)) t) =ᵐ[μ]
          fun t ↦ tridiagSymbolCircle hk a b c t i j * (g j : Lp ℂ 2 μ) t := fun j ↦ by
      have hL := Lp.multiplicationOperator_ae
        (Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j) (g j : Lp ℂ 2 μ)
      have hC := ContinuousMap.coeFn_toLp (μ := μ) (𝕜 := ℂ) (p := ∞)
        (ContinuousMap.comp ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j,
          continuous_apply_apply i j⟩ (tridiagSymbolCircle hk a b c))
      filter_upwards [hL, hC] with t ht1 ht2
      rw [← Lp.multiplicationOperator_apply, ht1, smul_eq_mul,
        Toeplitz.continuousMatrixToLinf_apply, ht2]
      rfl
    have h0 : ⇑(tridiagAmbient hk a b c g i) =ᵐ[μ] (0 : UnitAddCircle → ℂ) := by
      rw [hall i]; exact Lp.coeFn_zero ℂ 2 μ
    filter_upwards [hsum0, h0, Filter.eventually_all.mpr hterm] with t hs ht0 hts
    exact (Finset.sum_congr rfl fun j _ ↦ (hts j).symm).trans (hs.symm.trans ht0)
  have hae_both := (Filter.eventually_all.mpr hae_row).and (thm_F_M_riesz_vec_ae hg)
  let U : Set UnitAddCircle := {t : UnitAddCircle | (tridiagSymbolCircle hk a b c t).det ≠ 0}
  have hU_pos : 0 < μ U := haarAddCircle_pos_of_nonempty_open
    (isOpen_ne.preimage (tridiagSymbolCircle hk a b c).continuous.matrix_det) hdet
  have hex : ∃ t ∈ U,
      (∀ i : Fin k, ∑ j : Fin k, tridiagSymbolCircle hk a b c t i j * (g j : Lp ℂ 2 μ) t = 0) ∧
      ∃ j : Fin k, (g j : Lp ℂ 2 μ) t ≠ 0 := by
    by_contra hnone
    have hae_notU : ∀ᵐ t ∂μ, t ∉ U := hae_both.mono fun t ⟨hm, hj⟩ htU ↦ hnone ⟨t, htU, hm, hj⟩
    rw [ae_iff] at hae_notU
    exact hU_pos.ne' (by simpa using hae_notU)
  obtain ⟨t, htU, hmul, j₀, hj₀⟩ := hex
  exact hj₀ (congrFun (Matrix.eq_zero_of_mulVec_eq_zero htU (funext hmul)) j₀)

private lemma fourierBasis_repr_tridiagAmbient_neg_one {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (g : Toeplitz.HardyVecSpace k) (i : Fin k) :
    (fourierBasis (T := 1)).repr (tridiagAmbient hk a b c g i) (-1) =
      (blockAMinus1 hk b *ᵥ fun j ↦ TauCeti.hardyBasis.repr (g j) 0) i := by
  rw [tridiagAmbient, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp_rw [fourierBasis_repr_tridiag_smul, fourierBasis_repr]
  have hsum : (∑ j : Fin k,
      (blockAMinus1 hk b i j * fourierCoeff (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) 0 +
        blockA0 a b c i j * fourierCoeff (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (-1) +
        blockAPlus1 hk c i j *
          fourierCoeff (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (-2))) =
      ∑ j : Fin k, blockAMinus1 hk b i j * TauCeti.hardyBasis.repr (g j) 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Nat.cast_zero (R := ℤ), ← TauCeti.hardyBasis_repr,
      TauCeti.HardySpace.fourierCoeff_eq_zero (g j) (by norm_num),
      TauCeti.HardySpace.fourierCoeff_eq_zero (g j) (by norm_num)]
    ring
  simpa [Matrix.mulVec, dotProduct] using hsum

private lemma fourierBasis_repr_tridiagAmbient_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (g : Toeplitz.HardyVecSpace k) (i : Fin k) :
    (fourierBasis (T := 1)).repr (tridiagAmbient hk a b c g i) 0 =
      (blockAMinus1 hk b *ᵥ (fun j ↦ TauCeti.hardyBasis.repr (g j) 1) +
        blockA0 a b c *ᵥ fun j ↦ TauCeti.hardyBasis.repr (g j) 0) i := by
  rw [tridiagAmbient, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp_rw [fourierBasis_repr_tridiag_smul, fourierBasis_repr]
  have hsum : (∑ j : Fin k,
      (blockAMinus1 hk b i j * fourierCoeff (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) 1 +
        blockA0 a b c i j * fourierCoeff (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) 0 +
        blockAPlus1 hk c i j *
          fourierCoeff (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (-1))) =
      ∑ j : Fin k,
        (blockAMinus1 hk b i j * TauCeti.hardyBasis.repr (g j) 1 +
          blockA0 a b c i j * TauCeti.hardyBasis.repr (g j) 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_zero (R := ℤ),
      ← TauCeti.hardyBasis_repr, ← TauCeti.hardyBasis_repr,
      TauCeti.HardySpace.fourierCoeff_eq_zero (g j) (by norm_num), mul_zero, add_zero]
  simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum

private lemma tridiagAmbient_eq_smul_fourierBasis_neg_one {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {g : Toeplitz.HardyVecSpace k} (hg : tridiagHardyOp hk a b c g = 0) (i : Fin k) :
    tridiagAmbient hk a b c g i =
      ((blockAMinus1 hk b *ᵥ fun j ↦ TauCeti.hardyBasis.repr (g j) 0) i) •
        fourierBasis (T := 1) (-1) := by
  have hmem : tridiagAmbient hk a b c g i ∈ TauCeti.hardySubmoduleᗮ :=
    (tridiagHardyOp_eq_zero_iff_mem_orth hk a b c g).mp hg i
  refine (fourierBasis (T := 1)).repr.injective (lp.ext (funext fun q ↦ ?_))
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
    lp.single_apply]
  rcases lt_trichotomy q (-1) with hlt | rfl | hgt
  · have hlt_repr : (fourierBasis (T := 1)).repr (tridiagAmbient hk a b c g i) q = 0 := by
      rw [tridiagAmbient, map_sum, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [fourierBasis_repr_tridiag_smul, fourierBasis_repr, fourierBasis_repr, fourierBasis_repr,
        TauCeti.HardySpace.fourierCoeff_eq_zero (g j) (by omega),
        TauCeti.HardySpace.fourierCoeff_eq_zero (g j) (by omega),
        TauCeti.HardySpace.fourierCoeff_eq_zero (g j) (by omega)]
      ring
    rw [hlt_repr, Pi.single_eq_of_ne (hlt.ne : q ≠ -1), mul_zero]
  · simp [fourierBasis_repr_tridiagAmbient_neg_one]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have hcoeff0 := (TauCeti.mem_hardySubmodule_orthogonal_iff (tridiagAmbient hk a b c g i)).mp
      hmem n
    rw [fourierBasis_repr, hcoeff0, Pi.single_eq_of_ne (by omega : (n : ℤ) ≠ -1), mul_zero]

private lemma adjoint_tridiagAmbient_inner_smul {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (g h : Toeplitz.HardyVecSpace k) (n : ℕ) :
    ∑ i : Fin k,
      ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) •
          (h i : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        tridiagAmbient hk a b c g i⟫_ℂ =
      ∑ j : Fin k,
        ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) •
            tridiagAmbient hk (star ∘ a) (star ∘ c) (star ∘ b) h j,
          (g j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
  let μ := AddCircle.haarAddCircle (T := 1)
  let F := Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c)
  let F' := Toeplitz.continuousMatrixToLinf
    (tridiagSymbolCircle hk (star ∘ a) (star ∘ c) (star ∘ b))
  have hF' : ∀ j i : Fin k, F' j i = star (F i j) := fun j i ↦ by
    have hsym : tridiagSymbolCircle hk (star ∘ a) (star ∘ c) (star ∘ b) =
        ContinuousMap.comp ⟨Matrix.conjTranspose, continuous_star⟩
          (tridiagSymbolCircle hk a b c) := by
      ext t r s
      exact (congrFun (congrFun (conjTranspose_tridiagSymbolCircle hk a b c t) r) s).symm
    change Toeplitz.continuousMatrixToLinf
      (tridiagSymbolCircle hk (star ∘ a) (star ∘ c) (star ∘ b)) j i = star (F i j)
    rw [hsym, Toeplitz.continuousMatrixToLinf_conjTranspose, Matrix.of_apply]
  calc ∑ i : Fin k,
        ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (h i : Lp ℂ 2 μ),
          ∑ j : Fin k, F i j • (g j : Lp ℂ 2 μ)⟫_ℂ
      = ∑ i : Fin k, ∑ j : Fin k,
          ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (h i : Lp ℂ 2 μ),
            F i j • (g j : Lp ℂ 2 μ)⟫_ℂ :=
          Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    _ = ∑ j : Fin k, ∑ i : Fin k,
          ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (F' j i • (h i : Lp ℂ 2 μ)),
            (g j : Lp ℂ 2 μ)⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Lp.multiplicationOperator_apply (F i j),
            ← ContinuousLinearMap.adjoint_inner_left, Lp.adjoint_multiplicationOperator,
            Lp.multiplicationOperator_apply, ← hF' j i]
          have hcomm :
              F' j i • (fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (h i : Lp ℂ 2 μ)) =
                fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (F' j i • (h i : Lp ℂ 2 μ)) := by
            simp only [← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.comp_apply]
            exact congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T (h i : Lp ℂ 2 μ))
              (Lp.commute_multiplicationOperator (F' j i)
                (fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ)))
          rw [hcomm]
    _ = ∑ j : Fin k,
          ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) •
              tridiagAmbient hk (star ∘ a) (star ∘ c) (star ∘ b) h j,
            (g j : Lp ℂ 2 μ)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sum_inner, tridiagAmbient, ← Lp.multiplicationOperator_apply, map_sum]
          refine congrArg (fun x ↦ ⟪x, (g j : Lp ℂ 2 μ)⟫_ℂ)
            (Finset.sum_congr rfl fun i _ ↦ ?_)
          exact (Lp.multiplicationOperator_apply _ _).symm

private lemma coburn_last_coord_eq_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hdet : ∃ t₀ : UnitAddCircle, (tridiagSymbolCircle hk a b c t₀).det ≠ 0)
    {g h : Toeplitz.HardyVecSpace k} (hh_ne : h ≠ 0)
    (hg : tridiagHardyOp hk a b c g = 0)
    (hh : tridiagHardyOp hk (star ∘ a) (star ∘ c) (star ∘ b) h = 0) (n : ℕ) :
    TauCeti.hardyBasis.repr (g ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) n = 0 := by
  let μ := AddCircle.haarAddCircle (T := 1)
  let w : Fin k → ℂ := fun i ↦ TauCeti.hardyBasis.repr (h i) 0
  let u : Fin k → ℂ := blockAMinus1 hk (star ∘ c) *ᵥ w
  have hdet_adj : ∃ t₀ : UnitAddCircle,
      (tridiagSymbolCircle hk (star ∘ a) (star ∘ c) (star ∘ b) t₀).det ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := hdet
    refine ⟨t₀, ?_⟩
    rw [← conjTranspose_tridiagSymbolCircle hk a b c t₀, Matrix.det_conjTranspose]
    exact star_ne_zero.mpr ht₀
  obtain ⟨j₀, hj₀⟩ := tridiagAmbient_ne_zero hk (star ∘ a) (star ∘ c) (star ∘ b) hdet_adj hh_ne
  have hu_ne : u j₀ ≠ 0 := by
    intro hu0
    apply hj₀
    rw [tridiagAmbient_eq_smul_fourierBasis_neg_one hk (star ∘ a) (star ∘ c) (star ∘ b) hh j₀]
    change u j₀ • fourierBasis (T := 1) (-1) = 0
    rw [hu0, zero_smul]
  have hu_only (j : Fin k) : u j =
      if j.1 = k - 1 then star (c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) * w ⟨0, hk⟩ else 0 := by
    change ∑ r : Fin k, blockAMinus1 hk (star ∘ c) j r * w r = _
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [blockAMinus1_apply]
    · intro r _ hr
      have hr0 : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
      simp [blockAMinus1_apply, hr0]
    · simp
  have hj0_eq : j₀ = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    by_contra hne
    have hval : j₀.1 ≠ k - 1 := fun hv ↦ hne (Fin.ext hv)
    exact hu_ne ((hu_only j₀).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hval))
  have hlast_ne : u ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ≠ 0 := hj0_eq ▸ hu_ne
  have hinner0 :
      ∑ i : Fin k,
        ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (h i : Lp ℂ 2 μ),
          tridiagAmbient hk a b c g i⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Submodule.inner_right_of_mem_orthogonal
      (TauCeti.fourierLp_natCast_smul_mem_hardySubmodule (n + 1) (h i).2)
      ((tridiagHardyOp_eq_zero_iff_mem_orth hk a b c g).mp hg i)
  have hinner_rhs :
      ∑ j : Fin k,
        ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) •
            tridiagAmbient hk (star ∘ a) (star ∘ c) (star ∘ b) h j,
          (g j : Lp ℂ 2 μ)⟫_ℂ =
      ∑ j : Fin k, star (u j) * TauCeti.hardyBasis.repr (g j) n := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tridiagAmbient_eq_smul_fourierBasis_neg_one hk (star ∘ a) (star ∘ c) (star ∘ b) hh j]
    change ⟪fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (u j • fourierBasis (T := 1) (-1)),
      (g j : Lp ℂ 2 μ)⟫_ℂ = _
    have hsmul :
        fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) • (u j • fourierBasis (T := 1) (-1)) =
          u j • fourierBasis (T := 1) (n : ℤ) := by
      rw [← Lp.multiplicationOperator_apply, map_smul, Lp.multiplicationOperator_apply,
        TauCeti.fourierLp_smul_fourierBasis]
      have hidx : ((n + 1 : ℕ) : ℤ) + (-1 : ℤ) = (n : ℤ) := by omega
      rw [hidx]
    rw [hsmul, inner_smul_left (𝕜 := ℂ), starRingEnd_apply]
    change star (u j) * ⟪fourierBasis (T := 1) (n : ℤ), (g j : Lp ℂ 2 μ)⟫_ℂ = _
    rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, ← TauCeti.hardyBasis_repr]
  have hsum0 : ∑ j : Fin k, star (u j) * TauCeti.hardyBasis.repr (g j) n = 0 := by
    rw [← hinner_rhs, ← adjoint_tridiagAmbient_inner_smul hk a b c g h n, hinner0]
  rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] at hsum0
  · exact (mul_eq_zero.mp hsum0).resolve_left (star_ne_zero.mpr hlast_ne)
  · intro j _ hj
    have hjval : j.1 ≠ k - 1 := fun hv ↦ hj (Fin.ext hv)
    rw [hu_only j, ite_eq_right_iff.mpr fun h ↦ absurd h hjval, star_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma denseRange_iff_ker_adjoint_eq_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    DenseRange T ↔ LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap = ⊥ := by
  have h1 : DenseRange T ↔ T.range.topologicalClosure = ⊤ := by
    rw [← SetLike.coe_set_eq, Submodule.topologicalClosure_coe, Submodule.top_coe]
    exact dense_iff_closure_eq
  rw [h1, Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range]

/-- **Theorem 2.2 (Coburn's lemma; tridiagonal `k`-Toeplitz version)**: if `det(f)` does not
vanish identically on `UnitAddCircle`, then either `tridiagToeplitzOp hk a b c` has trivial
kernel, or it has dense range, or the leading `(k - 1) × (k - 1)` principal minor `leadingMinorB0`
has nontrivial kernel and there exists `z₀ ∈ (ℂ \ {0}) ∪ {∞}` (modeled as `Option ℂ` with
`z₀ ≠ some 0` and `none` representing `∞`) such that
`ker(z₀⁻¹ A_{-1} + A₀) ∩ ker(A₁) ≠ ⊥`. -/
theorem thm_coburn_tridiagonal {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hdet : ∃ t₀ : UnitAddCircle, (tridiagSymbolCircle hk a b c t₀).det ≠ 0) :
    LinearMap.ker (tridiagToeplitzOp hk a b c).toLinearMap = ⊥ ∨
      DenseRange (tridiagToeplitzOp hk a b c) ∨
      (LinearMap.ker (leadingMinorB0 a b c).mulVecLin ≠ ⊥ ∧
        ∃ z₀ : Option ℂ, z₀ ≠ some 0 ∧
          (LinearMap.ker
              (Matrix.mulVecLin (Option.elim z₀ 0 Inv.inv • blockAMinus1 hk b + blockA0 a b c)) ⊓
            LinearMap.ker (Matrix.mulVecLin (blockAPlus1 hk c))) ≠ ⊥) := by
  by_cases hker : LinearMap.ker (tridiagToeplitzOp hk a b c).toLinearMap = ⊥
  · exact Or.inl hker
  by_cases hdense : DenseRange (tridiagToeplitzOp hk a b c)
  · exact Or.inr (Or.inl hdense)
  right; right
  let e := Toeplitz.hardyVecEquivLp hk
  have hker_hardy : LinearMap.ker (tridiagHardyOp hk a b c).toLinearMap ≠ ⊥ := by
    intro hbot
    apply hker
    rw [LinearMap.ker_eq_bot] at hbot ⊢
    rw [tridiagToeplitzOp_def]
    exact e.injective.comp (hbot.comp e.symm.injective)
  have hdense_hardy : ¬ DenseRange (tridiagHardyOp hk a b c) := by
    intro hd
    apply hdense
    rw [tridiagToeplitzOp_def]
    exact (e.surjective.denseRange).comp
      (hd.comp e.symm.surjective.denseRange (tridiagHardyOp hk a b c).continuous) e.continuous
  have hker_adj : LinearMap.ker
      (tridiagHardyOp hk (star ∘ a) (star ∘ c) (star ∘ b)).toLinearMap ≠ ⊥ := by
    rw [← adjoint_tridiagHardyOp]
    exact mt (denseRange_iff_ker_adjoint_eq_bot _).mpr hdense_hardy
  obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_hardy
  obtain ⟨h, hh_mem, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_adj
  change tridiagHardyOp hk a b c g = 0 at hg_mem
  change tridiagHardyOp hk (star ∘ a) (star ∘ c) (star ∘ b) h = 0 at hh_mem
  have hlast_zero : ∀ n : ℕ,
      TauCeti.hardyBasis.repr (g ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) n = 0 :=
    fun n ↦ coburn_last_coord_eq_zero hk a b c hdet hh_ne hg_mem hh_mem n
  have hk_ne_one : k ≠ 1 := by
    intro hk1
    subst hk1
    apply hg_ne
    refine PiLp.ext fun i ↦ ?_
    have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Fin.val_eq_zero i)
    subst hi
    have hz : TauCeti.hardyBasis.repr (g ⟨0, Nat.one_pos⟩) = 0 :=
      lp.ext (funext fun n ↦ by simpa using hlast_zero n)
    exact TauCeti.hardyBasis.repr.map_eq_zero_iff.mp hz
  have hk2 : 2 ≤ k := by omega
  let v0 : Fin k → ℂ := fun j ↦ TauCeti.hardyBasis.repr (g j) 0
  let v1 : Fin k → ℂ := fun j ↦ TauCeti.hardyBasis.repr (g j) 1
  obtain ⟨i₀, hi₀⟩ := tridiagAmbient_ne_zero hk a b c hdet hg_ne
  have hmv_ne : (blockAMinus1 hk b *ᵥ v0) i₀ ≠ 0 := by
    intro h0
    apply hi₀
    rw [tridiagAmbient_eq_smul_fourierBasis_neg_one hk a b c hg_mem i₀]
    change (blockAMinus1 hk b *ᵥ v0) i₀ • fourierBasis (T := 1) (-1) = 0
    rw [h0, zero_smul]
  have hmv_only (i : Fin k) : (blockAMinus1 hk b *ᵥ v0) i =
      if i.1 = k - 1 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * v0 ⟨0, hk⟩ else 0 := by
    change ∑ j : Fin k, blockAMinus1 hk b i j * v0 j = _
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [blockAMinus1_apply]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      simp [blockAMinus1_apply, hj0]
    · simp
  have hi0_eq : i₀ = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    by_contra hne
    have hval : i₀.1 ≠ k - 1 := fun hv ↦ hne (Fin.ext hv)
    exact hmv_ne ((hmv_only i₀).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hval))
  have hd_ne : b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * v0 ⟨0, hk⟩ ≠ 0 := by
    have hbm_last : (blockAMinus1 hk b *ᵥ v0) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ =
        b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * v0 ⟨0, hk⟩ := by
      rw [hmv_only, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [← hbm_last, ← hi0_eq]
    exact hmv_ne
  have hv0_0_ne : v0 ⟨0, hk⟩ ≠ 0 := (mul_ne_zero_iff.mp hd_ne).2
  have hv0_last : v0 ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 := hlast_zero 0
  have hq0 : ∀ i : Fin k, (blockAMinus1 hk b *ᵥ v1 + blockA0 a b c *ᵥ v0) i = 0 := fun i ↦ by
    have hmem : tridiagAmbient hk a b c g i ∈ TauCeti.hardySubmoduleᗮ :=
      (tridiagHardyOp_eq_zero_iff_mem_orth hk a b c g).mp hg_mem i
    have hcoeff0 : (fourierBasis (T := 1)).repr (tridiagAmbient hk a b c g i) 0 = 0 := by
      rw [fourierBasis_repr]
      exact (TauCeti.mem_hardySubmodule_orthogonal_iff _).mp hmem 0
    rwa [fourierBasis_repr_tridiagAmbient_zero] at hcoeff0
  have hA0_lt (i : Fin k) (hi : i.1 < k - 1) : (blockA0 a b c *ᵥ v0) i = 0 := by
    have hbm1 : (blockAMinus1 hk b *ᵥ v1) i = 0 := by
      change ∑ j : Fin k, blockAMinus1 hk b i j * v1 j = 0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [blockAMinus1_apply, hi.ne]
    simpa [hbm1] using hq0 i
  let u0 : Fin (k - 1) → ℂ := fun i ↦ v0 ⟨i.1, by omega⟩
  have hu0_ne : u0 ≠ 0 := fun h0 ↦ hv0_0_ne (congrFun h0 ⟨0, by omega⟩)
  have hu0_ker : leadingMinorB0 a b c *ᵥ u0 = 0 := by
    ext r
    simp only [Pi.zero_apply]
    have hsum_eq : (leadingMinorB0 a b c *ᵥ u0) r = (blockA0 a b c *ᵥ v0) ⟨r.1, by omega⟩ := by
      simp only [Matrix.mulVec, dotProduct, leadingMinorB0_apply, u0]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hlast : v0 (Fin.last m) = 0 := hv0_last
      rw [Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    exact hsum_eq.trans (hA0_lt ⟨r.1, by omega⟩ r.2)
  refine ⟨?_, ?_⟩
  · intro hbot
    rw [LinearMap.ker_eq_bot] at hbot
    exact hu0_ne (hbot (hu0_ker.trans (map_zero _).symm))
  · let s : ℂ := (blockA0 a b c *ᵥ v0) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let d : ℂ := b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * v0 ⟨0, hk⟩
    have hv0_ne : v0 ≠ 0 := fun h0 ↦ hv0_0_ne (congrFun h0 ⟨0, hk⟩)
    have hv0_A1 : (blockAPlus1 hk c).mulVecLin v0 = 0 := by
      ext r
      change ∑ j : Fin k, blockAPlus1 hk c r j * v0 j = 0
      rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩]
      · simp [hv0_last]
      · intro j _ hj
        have hjk : j.1 ≠ k - 1 := fun hv ↦ hj (Fin.ext hv)
        simp [blockAPlus1_apply, hjk]
      · simp
    have hker_of (α : ℂ) (hα : α * d + s = 0) :
        (Matrix.mulVecLin (α • blockAMinus1 hk b + blockA0 a b c)) v0 = 0 := by
      ext r
      change ((α • blockAMinus1 hk b + blockA0 a b c) *ᵥ v0) r = 0
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hr : r.1 = k - 1
      · have hr_eq : r = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext hr
        subst hr_eq
        have hbm : (blockAMinus1 hk b *ᵥ v0) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = d := by
          rw [hmv_only, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rwa [hbm]
      · have hbm : (blockAMinus1 hk b *ᵥ v0) r = 0 := by
          rw [hmv_only, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
        rw [hbm, mul_zero, zero_add]
        exact hA0_lt r (by omega)
    by_cases hs : s = 0
    · refine ⟨none, by simp, ?_⟩
      intro hbot
      have hmem : v0 ∈ LinearMap.ker (Matrix.mulVecLin
            (Option.elim none (0 : ℂ) Inv.inv • blockAMinus1 hk b + blockA0 a b c)) ⊓
          LinearMap.ker (Matrix.mulVecLin (blockAPlus1 hk c)) :=
        ⟨hker_of 0 (by simp [hs]), hv0_A1⟩
      rw [hbot] at hmem
      exact hv0_ne hmem
    · refine ⟨some (-(d / s)), by simp [d, hd_ne, hs], ?_⟩
      intro hbot
      have hval : Option.elim (some (-(d / s))) (0 : ℂ) Inv.inv * d + s = 0 := by
        change (-(d / s))⁻¹ * d + s = 0
        rw [inv_neg, inv_div, neg_mul, div_mul_cancel₀ _ hd_ne]
        ring
      have hmem : v0 ∈ LinearMap.ker (Matrix.mulVecLin (Option.elim (some (-(d / s))) (0 : ℂ)
            Inv.inv • blockAMinus1 hk b + blockA0 a b c)) ⊓
          LinearMap.ker (Matrix.mulVecLin (blockAPlus1 hk c)) :=
        ⟨hker_of _ hval, hv0_A1⟩
      rw [hbot] at hmem
      exact hv0_ne hmem

/-! ### 4. Essential Spectrum, Gohberg Index, Full Spectrum, Optimality, and Laurent Operators -/

/-- Fredholmness criterion for `tridiagToeplitzOp`: `T(f)` is Fredholm on `ℓ²(ℕ, ℂ)` if and only
if `det(f(e^{2π i t})) ≠ 0` for all `t : UnitAddCircle`. -/
theorem isFredholm_tridiagToeplitzOp_iff {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    (tridiagToeplitzOp hk a b c).IsFredholm ↔
      ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t).det ≠ 0 := by
  rw [tridiagToeplitzOp_eq_blockToeplitzLp]
  exact Toeplitz.isFredholm_blockToeplitzLp_iff hk (tridiagSymbolCircle hk a b c)

/-- **Essential spectrum of `tridiagToeplitzOp`**:
`σ_ess(T(f)) = σ_det(f)`. -/
theorem essentialSpectrum_tridiagToeplitzOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    ContinuousLinearMap.essentialSpectrum ℂ (tridiagToeplitzOp hk a b c) = sigmaDet hk a b c := by
  rw [tridiagToeplitzOp_eq_blockToeplitzLp, sigmaDet_def]
  exact Toeplitz.essentialSpectrum_blockToeplitzLp hk (tridiagSymbolCircle hk a b c)

/-- **Theorem 2.3 (Essential spectrum of tridiagonal `k`-Toeplitz operators)**:
`T(f)` is Fredholm iff `det(f)` has no zeros on `UnitAddCircle`, and
`σ_ess(T(f)) = σ_det(f)`. -/
theorem thm_essential_spectrum {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    ((tridiagToeplitzOp hk a b c).IsFredholm ↔
      ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t).det ≠ 0) ∧
    ContinuousLinearMap.essentialSpectrum ℂ (tridiagToeplitzOp hk a b c) =
      sigmaDet hk a b c :=
  ⟨isFredholm_tridiagToeplitzOp_iff hk a b c, essentialSpectrum_tridiagToeplitzOp hk a b c⟩

/-- **Gohberg index formula for `tridiagToeplitzOp`**: when `det(f)` has no zeros on
`UnitAddCircle`, `Ind T(f) = -wind(det ∘ f, 0)`. -/
theorem index_tridiagToeplitzOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hf : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t).det ≠ 0) :
    (tridiagToeplitzOp hk a b c).index =
      -Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolCircle hk a b c t).det,
          (tridiagSymbolCircle hk a b c).continuous.matrix_det⟩ hf := by
  rw [tridiagToeplitzOp_eq_blockToeplitzLp]
  exact Toeplitz.index_blockToeplitzLp hk (tridiagSymbolCircle hk a b c) hf

/-- **Theorem 2.4 (Gohberg's index theorem for tridiagonal `k`-Toeplitz operators)**:
`T(f)` is Fredholm iff `det(f)` never vanishes on `UnitAddCircle`, in which case
`Ind T(f) = -wind(det(f(𝕋)), 0)`. -/
theorem thm_winding_number {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    ((tridiagToeplitzOp hk a b c).IsFredholm ↔
      ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t).det ≠ 0) ∧
    (∀ hf : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t).det ≠ 0,
      (tridiagToeplitzOp hk a b c).index =
        -Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolCircle hk a b c t).det,
            (tridiagSymbolCircle hk a b c).continuous.matrix_det⟩ hf) :=
  ⟨isFredholm_tridiagToeplitzOp_iff hk a b c, fun hf ↦ index_tridiagToeplitzOp hk a b c hf⟩

/-- **Theorem 2.4 (Gohberg's index theorem for general continuous block Toeplitz operators)**:
for any `k ≥ 1` and `f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)`,
`Toeplitz.blockToeplitzLp hk f` is Fredholm on `ℓ²(ℕ, ℂ)` iff `det(f)` never vanishes on
`UnitAddCircle`, in which case `Ind(blockToeplitzLp hk f) = -wind(det(f(𝕋)), 0)`. -/
theorem thm_winding_number_block {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    ((Toeplitz.blockToeplitzLp hk f).IsFredholm ↔
      ∀ t : UnitAddCircle, (f t).det ≠ 0) ∧
    (∀ hf : ∀ t : UnitAddCircle, (f t).det ≠ 0,
      (Toeplitz.blockToeplitzLp hk f).index =
        -Toeplitz.unitCircleWinding
          ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf) :=
  ⟨Toeplitz.isFredholm_blockToeplitzLp_iff hk f,
    fun hf ↦ Toeplitz.index_blockToeplitzLp hk f hf⟩

private lemma isUnit_of_isInvertible_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsInvertible) : IsUnit T :=
  ⟨⟨T, T.inverse, hT.self_comp_inverse, hT.inverse_comp_self⟩, rfl⟩

private lemma isUnit_neg_iff' {R : Type*} [Ring R] {a : R} : IsUnit (-a) ↔ IsUnit a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsUnit.neg⟩

/-- **Theorem 2.5 (Spectral characterization of tridiagonal `k`-Toeplitz operators)**:
`σ_det(f) ∪ σ_wind(f) ⊆ σ(T(f)) ⊆ σ_det(f) ∪ σ_wind(f) ∪ σ(B₀)`. -/
theorem thm_winding_spectrum {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    (sigmaDet hk a b c ∪ sigmaWind hk a b c ⊆ spectrum ℂ (tridiagToeplitzOp hk a b c)) ∧
      (spectrum ℂ (tridiagToeplitzOp hk a b c) ⊆
        sigmaDet hk a b c ∪ sigmaWind hk a b c ∪ spectrum ℂ (leadingMinorB0 a b c)) := by
  refine ⟨?_, ?_⟩
  · intro μ hμ
    rcases hμ with hdet | hwind
    · rw [← essentialSpectrum_tridiagToeplitzOp hk a b c] at hdet
      exact ContinuousLinearMap.essentialSpectrum_subset_spectrum _ hdet
    · rw [mem_sigmaWind_iff] at hwind
      obtain ⟨hμ_det, hμ_wind⟩ := hwind
      rw [tridiagToeplitzOp_eq_blockToeplitzLp]
      exact Toeplitz.mem_spectrum_blockToeplitzLp_of_unitCircleWinding_ne_zero hk
        (tridiagSymbolCircle hk a b c) hμ_det hμ_wind
  · intro μ hμ
    by_cases hdet : μ ∈ sigmaDet hk a b c
    · exact Or.inl (Or.inl hdet)
    by_cases hwind : μ ∈ sigmaWind hk a b c
    · exact Or.inl (Or.inr hwind)
    right
    have hdet_ne : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0 := by
      rw [mem_sigmaDet_iff] at hdet; push Not at hdet; exact hdet
    have hdet_sub :
        ∀ t : UnitAddCircle, (tridiagSymbolCircle hk (fun i ↦ a i - μ) b c t).det ≠ 0 :=
      fun t ↦ by simpa [tridiagSymbolCircle_sub_const] using hdet_ne t
    let Tμ := tridiagToeplitzOp hk (fun i ↦ a i - μ) b c
    have hTμ_eq : Tμ = tridiagToeplitzOp hk a b c - μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : ℕ ↦ ℂ) 2) := tridiagToeplitzOp_sub_const hk a b c μ
    have hTμ_fred : Tμ.IsFredholm :=
      (isFredholm_tridiagToeplitzOp_iff hk (fun i ↦ a i - μ) b c).mpr hdet_sub
    have hw0 : Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolCircle hk (fun i ↦ a i - μ) b c t).det,
          (tridiagSymbolCircle hk (fun i ↦ a i - μ) b c).continuous.matrix_det⟩ hdet_sub = 0 := by
      by_contra hne
      apply hwind
      rw [mem_sigmaWind_iff]
      refine ⟨hdet_ne, ?_⟩
      let φ₁ : C(UnitAddCircle, ℂ) :=
        ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
          ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩
      let φ₂ : C(UnitAddCircle, ℂ) :=
        ⟨fun t ↦ (tridiagSymbolCircle hk (fun i ↦ a i - μ) b c t).det,
          (tridiagSymbolCircle hk (fun i ↦ a i - μ) b c).continuous.matrix_det⟩
      have hcongr : Toeplitz.unitCircleWinding φ₁ hdet_ne =
          Toeplitz.unitCircleWinding φ₂ hdet_sub :=
        Toeplitz.unitCircleWinding_congr hdet_ne hdet_sub fun t ↦ by
          change (tridiagSymbolCircle hk a b c t - μ • 1).det =
            (tridiagSymbolCircle hk (fun i ↦ a i - μ) b c t).det
          rw [tridiagSymbolCircle_sub_const, ContinuousMap.sub_apply, ContinuousMap.const_apply]
      rwa [hcongr]
    have hTμ_idx : Tμ.index = 0 := by
      rw [index_tridiagToeplitzOp hk (fun i ↦ a i - μ) b c hdet_sub, hw0, neg_zero]
    have hTμ_not_unit : ¬ IsUnit Tμ := by
      have hspec : ¬ IsUnit (μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) -
          tridiagToeplitzOp hk a b c) := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hμ
      rw [hTμ_eq, ← neg_sub (μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
        (tridiagToeplitzOp hk a b c), isUnit_neg_iff']
      exact hspec
    have hTμ_not_inv : ¬ Tμ.IsInvertible := fun hinv ↦
      hTμ_not_unit (isUnit_of_isInvertible_clm hinv)
    have hker_ne : LinearMap.ker Tμ.toLinearMap ≠ ⊥ := fun hbot ↦
      hTμ_not_inv
        (hTμ_fred.isInvertible_of_injective_of_index_eq_zero (LinearMap.ker_eq_bot.mp hbot)
          hTμ_idx)
    have hdense_not : ¬ DenseRange Tμ := fun hdense ↦
      hTμ_not_inv (hTμ_fred.isInvertible_of_index_eq_zero hTμ_idx
        (Or.inr ((denseRange_iff_ker_adjoint_eq_bot Tμ).mp hdense)))
    rcases thm_coburn_tridiagonal hk (fun i ↦ a i - μ) b c ⟨0, hdet_sub 0⟩ with
      h1 | h2 | ⟨h3, _⟩
    · exact absurd h1 hker_ne
    · exact absurd h2 hdense_not
    · obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
      have hv_mul : (leadingMinorB0 a b c - μ • 1) *ᵥ v = 0 := by
        rw [← leadingMinorB0_sub_const]; exact hv_mem
      have hdet0 : (leadingMinorB0 a b c - μ • 1).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩
      have hdet0' : (μ • (1 : Matrix (Fin (k - 1)) (Fin (k - 1)) ℂ) - leadingMinorB0 a b c).det =
          0 := by
        have hneg : μ • (1 : Matrix (Fin (k - 1)) (Fin (k - 1)) ℂ) - leadingMinorB0 a b c =
            -(leadingMinorB0 a b c - μ • 1) := by abel
        rw [hneg, Matrix.det_neg, hdet0, mul_zero]
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, hdet0']
      exact not_isUnit_zero

private lemma tridiag_two_det (r : ℝ) (t : UnitAddCircle)
    {a b c : Fin 2 → ℂ} (ha : a = ![0, 1]) (hb : b = ![1, (r : ℂ)]) (hc : c = ![1, (r : ℂ)]) :
    (tridiagSymbolCircle Nat.zero_lt_two a b c t).det =
      -(((‖1 + (r : ℂ) * fourier (T := 1) 1 t‖ ^ 2 : ℝ) : ℂ)) := by
  subst ha; subst hb; subst hc
  let z : ℂ := fourier (T := 1) 1 t
  have hz_inv : z⁻¹ = star z := by
    change (fourier (T := 1) 1 t)⁻¹ = star (fourier (T := 1) 1 t)
    rw [inv_fourier_one, RCLike.star_def, ← fourier_neg]
  have h00 :
      tridiagSymbolCircle Nat.zero_lt_two ![0, 1] ![1, (r : ℂ)] ![1, (r : ℂ)] t 0 0 = 0 := by
    simp [tridiagSymbolCircle_apply, tridiagSymbol_apply_of_two_le]
  have h01 : tridiagSymbolCircle Nat.zero_lt_two ![0, 1] ![1, (r : ℂ)] ![1, (r : ℂ)] t 0 1 =
      1 + (r : ℂ) * z := by
    simp [tridiagSymbolCircle_apply, tridiagSymbol_apply_of_two_le, z]; ring
  have h10 : tridiagSymbolCircle Nat.zero_lt_two ![0, 1] ![1, (r : ℂ)] ![1, (r : ℂ)] t 1 0 =
      1 + (r : ℂ) * z⁻¹ := by
    simp [tridiagSymbolCircle_apply, tridiagSymbol_apply_of_two_le, z]; ring
  rw [Matrix.det_fin_two, h00, zero_mul, zero_sub, h01, h10]
  have hconj : 1 + (r : ℂ) * z⁻¹ = star (1 + (r : ℂ) * z) := by
    rw [hz_inv]; simp [Complex.conj_ofReal]
  have hprod : (1 + (r : ℂ) * z) * star (1 + (r : ℂ) * z) =
      ((‖1 + (r : ℂ) * z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hconj, hprod]

private lemma tridiag_two_common (r : ℝ) (hr : ‖(r : ℂ)‖ ≠ 1)
    {a b c : Fin 2 → ℂ} (ha : a = ![0, 1]) (hb : b = ![1, (r : ℂ)]) (hc : c = ![1, (r : ℂ)]) :
    (∀ t : UnitAddCircle, (tridiagSymbolCircle Nat.zero_lt_two a b c t).det ≠ 0) ∧
      (∀ hf : ∀ t : UnitAddCircle, (tridiagSymbolCircle Nat.zero_lt_two a b c t).det ≠ 0,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolCircle Nat.zero_lt_two a b c t).det,
            (tridiagSymbolCircle Nat.zero_lt_two a b c).continuous.matrix_det⟩ hf = 0) ∧
      (0 : ℂ) ∉ sigmaDet Nat.zero_lt_two a b c ∧
      (0 : ℂ) ∉ sigmaWind Nat.zero_lt_two a b c ∧
      (0 : ℂ) ∈ spectrum ℂ (leadingMinorB0 a b c) := by
  have hnorm_pos : ∀ t : UnitAddCircle, 0 < ‖1 + (r : ℂ) * fourier (T := 1) 1 t‖ := fun t ↦ by
    have h1 : ‖fourier (T := 1) 1 t‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ hr ?_)
    have htri := abs_norm_sub_norm_le (1 : ℂ) (-((r : ℂ) * fourier (T := 1) 1 t))
    rw [sub_neg_eq_add, h0, norm_neg, norm_one, norm_mul, h1, mul_one, abs_nonpos_iff,
      sub_eq_zero] at htri
    exact htri.symm
  have hf_ne : ∀ t : UnitAddCircle, (tridiagSymbolCircle Nat.zero_lt_two a b c t).det ≠ 0 :=
    fun t ↦ tridiag_two_det r t ha hb hc ▸
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (hnorm_pos t)).ne')
  have hwind0 : ∀ hf : ∀ t : UnitAddCircle, (tridiagSymbolCircle Nat.zero_lt_two a b c t).det ≠ 0,
      Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolCircle Nat.zero_lt_two a b c t).det,
          (tridiagSymbolCircle Nat.zero_lt_two a b c).continuous.matrix_det⟩ hf = 0 := fun hf ↦ by
    let φ : C(UnitAddCircle, ℂ) := ⟨fun t ↦ (tridiagSymbolCircle Nat.zero_lt_two a b c t).det,
      (tridiagSymbolCircle Nat.zero_lt_two a b c).continuous.matrix_det⟩
    let H : C(unitInterval × UnitAddCircle, ℂ) :=
      ⟨fun p ↦ ((1 - (p.1 : ℝ) : ℝ) : ℂ) * φ p.2 + ((p.1 : ℝ) : ℂ) * (-1), by fun_prop⟩
    have hH_ne : ∀ p : unitInterval × UnitAddCircle, H p ≠ 0 := fun ⟨s, t⟩ h0 ↦ by
      have hφ_re : (φ t).re < 0 := by
        rw [show φ t = -(((‖1 + (r : ℂ) * fourier (T := 1) 1 t‖ ^ 2 : ℝ) : ℂ)) from
          tridiag_two_det r t ha hb hc, Complex.neg_re, Complex.ofReal_re]
        linarith [sq_pos_of_pos (hnorm_pos t)]
      have hre' : (1 - (s : ℝ)) * (φ t).re + (s : ℝ) * (-1) = 0 :=
        by simpa [H] using congrArg Complex.re h0
      rcases eq_or_lt_of_le (s.2.1 : (0 : ℝ) ≤ s) with hs_zero | hs_pos
      · rw [← hs_zero] at hre'; linarith
      · nlinarith [sub_nonneg.mpr s.2.2]
    have hH0 : ∀ t : UnitAddCircle, (H.curry 0) t ≠ 0 := fun t ↦ hH_ne (0, t)
    have hH1 : ∀ t : UnitAddCircle, (H.curry 1) t ≠ 0 := fun t ↦ hH_ne (1, t)
    have h0 : Toeplitz.unitCircleWinding φ hf = Toeplitz.unitCircleWinding (H.curry 0) hH0 :=
      Toeplitz.unitCircleWinding_congr hf hH0 fun t ↦ by simp [H]
    have h1 : Toeplitz.unitCircleWinding (H.curry 1) hH1 =
        Toeplitz.unitCircleWinding (ContinuousMap.const UnitAddCircle (-1))
          (fun _ ↦ neg_ne_zero.mpr one_ne_zero) :=
      Toeplitz.unitCircleWinding_congr hH1 (fun _ ↦ neg_ne_zero.mpr one_ne_zero)
        fun t ↦ by simp [H]
    rw [h0, Toeplitz.unitCircleWinding_eq_of_homotopy H hH_ne, h1,
      Toeplitz.unitCircleWinding_const]
  have h0_not_det : (0 : ℂ) ∉ sigmaDet Nat.zero_lt_two a b c := by
    rw [mem_sigmaDet_iff]; push Not; simpa using hf_ne
  have h0_not_wind : (0 : ℂ) ∉ sigmaWind Nat.zero_lt_two a b c := by
    rw [mem_sigmaWind_iff]; rintro ⟨h, hw⟩; apply hw
    let ψ₀ : C(UnitAddCircle, ℂ) :=
      ⟨fun t ↦ (tridiagSymbolCircle Nat.zero_lt_two a b c t - (0 : ℂ) • 1).det,
        ((tridiagSymbolCircle Nat.zero_lt_two a b c).continuous.sub continuous_const).matrix_det⟩
    let ψ : C(UnitAddCircle, ℂ) :=
      ⟨fun t ↦ (tridiagSymbolCircle Nat.zero_lt_two a b c t).det,
        (tridiagSymbolCircle Nat.zero_lt_two a b c).continuous.matrix_det⟩
    have hcongr : Toeplitz.unitCircleWinding ψ₀ h = Toeplitz.unitCircleWinding ψ hf_ne :=
      Toeplitz.unitCircleWinding_congr h hf_ne fun t ↦ by
        change (tridiagSymbolCircle Nat.zero_lt_two a b c t - (0 : ℂ) • 1).det =
          (tridiagSymbolCircle Nat.zero_lt_two a b c t).det
        rw [zero_smul, sub_zero]
    exact hcongr.trans (hwind0 hf_ne)
  have h0_B0 : (0 : ℂ) ∈ spectrum ℂ (leadingMinorB0 a b c) := by
    have hB0 : leadingMinorB0 a b c = 0 := by
      ext i j
      have hi : i = 0 := Fin.ext (Fin.val_eq_zero i)
      have hj : j = 0 := Fin.ext (Fin.val_eq_zero j)
      subst hi; subst hj
      simp [leadingMinorB0_apply, blockA0_apply, ha]
    rw [hB0, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, sub_zero,
      Matrix.isUnit_iff_isUnit_det]
    simp
  exact ⟨hf_ne, hwind0, h0_not_det, h0_not_wind, h0_B0⟩

/-- **Optimality example 1 for Theorem 2.5**: for `a = ![0, 1]`, `b = ![1, 1/2]`, `c = ![1, 1/2]`,
`0 ∉ σ_det(f)`, `0 ∉ σ_wind(f)`, `0 ∈ σ(B₀)`, and `0 ∉ σ(T(f))`. -/
theorem optimality_example_outside_spectrum :
    let a : Fin 2 → ℂ := ![0, 1]
    let b : Fin 2 → ℂ := ![1, 1 / 2]
    let c : Fin 2 → ℂ := ![1, 1 / 2]
    (0 : ℂ) ∉ sigmaDet Nat.zero_lt_two a b c ∧
      (0 : ℂ) ∉ sigmaWind Nat.zero_lt_two a b c ∧
      (0 : ℂ) ∈ spectrum ℂ (leadingMinorB0 a b c) ∧
      (0 : ℂ) ∉ spectrum ℂ (tridiagToeplitzOp Nat.zero_lt_two a b c) := by
  intro a b c
  have hnorm_half : ‖((1 / 2 : ℝ) : ℂ)‖ ≠ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have hb_eq : b = ![1, ((1 / 2 : ℝ) : ℂ)] := by ext i; fin_cases i <;> simp [b]
  have hc_eq : c = ![1, ((1 / 2 : ℝ) : ℂ)] := by ext i; fin_cases i <;> simp [c]
  obtain ⟨hdet_ne, hwind0, h0_not_det, h0_not_wind, h0_B0⟩ :=
    tridiag_two_common (1 / 2) hnorm_half rfl hb_eq hc_eq
  refine ⟨h0_not_det, h0_not_wind, h0_B0, ?_⟩
  let T := tridiagToeplitzOp Nat.zero_lt_two a b c
  have hfred : T.IsFredholm :=
    (isFredholm_tridiagToeplitzOp_iff Nat.zero_lt_two a b c).mpr hdet_ne
  have hidx : T.index = 0 := by
    rw [index_tridiagToeplitzOp Nat.zero_lt_two a b c hdet_ne, hwind0 hdet_ne, neg_zero]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun x hx ↦ by
    have hTx (m : ℕ) : (T x) m = 0 := congrFun (congrArg Subtype.val hx) m
    have hodd : ∀ n : ℕ, x (2 * n + 1) = 0 := fun n ↦ by
      induction n with
      | zero =>
        have hz := tridiagToeplitzOp_apply_zero Nat.zero_lt_two a b c x
        change (T x) 0 = _ at hz
        have ha0 : a ⟨0, Nat.zero_lt_two⟩ = 0 := by simp [a]
        have hb0 : b ⟨0, Nat.zero_lt_two⟩ = 1 := by simp [b]
        rw [hTx 0, ha0, hb0, zero_mul, zero_add, one_mul] at hz
        exact hz.symm
      | succ m ih =>
        have hs := tridiagToeplitzOp_apply_succ Nat.zero_lt_two a b c x (2 * m + 1)
        change (T x) (2 * m + 1 + 1) = _ at hs
        have hc1 : c ⟨(2 * m + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = 1 / 2 := by
          simp [c, show (2 * m + 1) % 2 = 1 by omega]
        have ha0 : a ⟨(2 * m + 1 + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = 0 := by
          simp [a, show (2 * m + 1 + 1) % 2 = 0 by omega]
        have hb0 : b ⟨(2 * m + 1 + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = 1 := by
          simp [b, show (2 * m + 1 + 1) % 2 = 0 by omega]
        rw [hTx (2 * m + 1 + 1), hc1, ha0, hb0, ih, mul_zero, zero_mul, zero_add, zero_add,
          one_mul] at hs
        simpa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using hs.symm
    have heven : ∀ n : ℕ, x (2 * n) = (-2 : ℂ) ^ n * x 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        have hs := tridiagToeplitzOp_apply_succ Nat.zero_lt_two a b c x (2 * m)
        change (T x) (2 * m + 1) = _ at hs
        have hc0 : c ⟨(2 * m) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = 1 := by
          simp [c, show (2 * m) % 2 = 0 by omega]
        have ha1 : a ⟨(2 * m + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = 1 := by
          simp [a, show (2 * m + 1) % 2 = 1 by omega]
        have hb1 : b ⟨(2 * m + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = 1 / 2 := by
          simp [b, show (2 * m + 1) % 2 = 1 by omega]
        rw [hTx (2 * m + 1), hc0, ha1, hb1, hodd m, one_mul, mul_zero, add_zero] at hs
        have hstep : x (2 * m + 2) = (-2 : ℂ) * x (2 * m) := by linear_combination -2 * hs
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_succ', hstep, ih]; ring
    have hx0 : x 0 = 0 := by
      by_contra hx0_ne
      have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * ‖x 0‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
          (norm_pos_iff.mpr hx0_ne)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow.eventually_ge_atTop (‖x‖ + 1))
      have hle : ‖x (2 * N)‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x (2 * N)
      have hn2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
      have heq_norm : ‖x (2 * N)‖ = (2 : ℝ) ^ N * ‖x 0‖ := by
        rw [heven N, norm_mul, norm_pow, hn2]
      linarith [heq_norm ▸ hN N le_rfl]
    refine lp.ext (funext fun m ↦ ?_)
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [show n + n = 2 * n by omega, heven n, hx0, mul_zero]; rfl
    · rw [hodd n]; rfl
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, isUnit_neg_iff',
    not_not]
  exact isUnit_of_isInvertible_clm (hfred.isInvertible_of_injective_of_index_eq_zero hinj hidx)

/-- **Optimality example 2 for Theorem 2.5**: for `a = ![0, 1]`, `b = ![1, 2]`, `c = ![1, 2]`,
`0 ∉ σ_det(f)`, `0 ∉ σ_wind(f)`, `0 ∈ σ(B₀)`, and `0 ∈ σ(T(f))`. -/
theorem optimality_example_in_spectrum :
    let a : Fin 2 → ℂ := ![0, 1]
    let b : Fin 2 → ℂ := ![1, 2]
    let c : Fin 2 → ℂ := ![1, 2]
    (0 : ℂ) ∉ sigmaDet Nat.zero_lt_two a b c ∧
      (0 : ℂ) ∉ sigmaWind Nat.zero_lt_two a b c ∧
      (0 : ℂ) ∈ spectrum ℂ (leadingMinorB0 a b c) ∧
      (0 : ℂ) ∈ spectrum ℂ (tridiagToeplitzOp Nat.zero_lt_two a b c) := by
  intro a b c
  have hnorm_two : ‖((2 : ℝ) : ℂ)‖ ≠ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have hb_eq : b = ![1, ((2 : ℝ) : ℂ)] := by ext i; fin_cases i <;> simp [b]
  have hc_eq : c = ![1, ((2 : ℝ) : ℂ)] := by ext i; fin_cases i <;> simp [c]
  obtain ⟨_, _, h0_not_det, h0_not_wind, h0_B0⟩ :=
    tridiag_two_common 2 hnorm_two rfl hb_eq hc_eq
  refine ⟨h0_not_det, h0_not_wind, h0_B0, ?_⟩
  let uFun : ℕ → ℂ := fun n ↦ if n % 2 = 0 then (-1 / 2 : ℂ) ^ (n / 2) else 0
  have hu_mem : Memℓp uFun 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    simp only [ENNReal.toReal_ofNat]
    by_cases hn : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hnorm : ‖uFun (2 * m)‖ = (1 / 2 : ℝ) ^ m := by simp [uFun, norm_pow]
      rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (m : ℝ) * 2 = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    · simp [uFun, hn]
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨uFun, hu_mem⟩
  have hu0 : u ≠ 0 := fun h0 ↦ by
    simpa [u, uFun] using congrFun (congrArg Subtype.val h0) 0
  have hker : tridiagToeplitzOp Nat.zero_lt_two a b c u = 0 := by
    refine lp.ext (funext fun n ↦ ?_)
    rw [lp.coeFn_zero, Pi.zero_apply]
    cases n with
    | zero =>
      rw [tridiagToeplitzOp_apply_zero]
      have hu1 : u 1 = 0 := by simp [u, uFun]
      simp [a, hu1]
    | succ m =>
      rw [tridiagToeplitzOp_apply_succ]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [show r + r = 2 * r by omega]
        have hmod0 : (2 * r) % 2 = 0 := by omega
        have hmod1 : (2 * r + 1) % 2 = 1 := by omega
        have hmod2 : (2 * r + 2) % 2 = 0 := by omega
        have hdiv2 : (2 * r + 2) / 2 = r + 1 := by omega
        simp [a, b, c, u, uFun, hmod0, hmod1, hmod2, hdiv2, pow_succ']; ring
      · simp [a, b, c, u, uFun, show (2 * r + 1) % 2 = 1 by omega,
          show (2 * r + 1 + 1) % 2 = 0 by omega, show (2 * r + 1 + 2) % 2 = 1 by omega]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, isUnit_neg_iff']
  exact fun hunit ↦ hu0 ((ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1 (by simp [hker]))

/-- **Theorem 2.6 (Spectrum of tridiagonal `k`-Laurent operators)**:
`σ(L(f)) = σ_ess(L(f)) = σ_det(f)`. -/
theorem thm_laurent_spectrum {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    spectrum ℂ (tridiagLaurentOp hk a b c) =
      ContinuousLinearMap.essentialSpectrum ℂ (tridiagLaurentOp hk a b c) ∧
    ContinuousLinearMap.essentialSpectrum ℂ (tridiagLaurentOp hk a b c) =
      sigmaDet hk a b c := by
  rw [tridiagLaurentOp_eq_blockLaurentLp, Toeplitz.spectrum_blockLaurentLp,
    Toeplitz.essentialSpectrum_blockLaurentLp, sigmaDet_def]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2401_12626
end
