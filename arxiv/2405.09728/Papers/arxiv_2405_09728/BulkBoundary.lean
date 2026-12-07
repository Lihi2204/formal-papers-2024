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

public import Papers.arxiv_2405_09728.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fredholm.SelfAdjoint

/-!
# Bulk--Boundary Correspondence, K-Splitting, and SVD Hidden Zero Modes

This module formalizes Sections 1--5 of Monkman and Sirker (`arXiv:2405.09728v3`):

1. **Hermitian singular values, Bloch winding numbers, and real-spectrum triviality
   (Sections 1--2, L42, Eqs. 54--56, L58)**:
   singular values as square roots of eigenvalues of `H† H`, Hermitian identity `s_i = |λ_i|`,
   point-gap equivalence on `UnitAddCircle`, smooth logarithmic-derivative and eigenvalue-sum
   integral formulas for `ℐ = wind(det h)`, vanishing for real eigenvalues (both smooth diagonal
   branches and arbitrary continuous Hamiltonians with real characteristic roots), and simultaneous
   vanishing of winding number and Fredholm index for point-gapped Hermitian Bloch Hamiltonians.
2. **Semi-infinite block Toeplitz index, Coburn's lemma, and line-76 conjugation duality
   (Section 3, Eqs. 64, 74, 79, L76, L83)**: real-space matrix entries `h_{c-r}`, Fredholm
   index formula `ind(H) = dim ker(H) - dim ker(H†)`, Gohberg's index theorem `ℐ = -ind(H)`,
   self-adjoint index vanishing, Coburn's scalar alternative (`n = 1`), and the line-76
   counterexample disproving literal subspace equality `ker(H†) = ker(H^T)` (using only standard
   Lean axioms) together with its sharp antilinear-isometry and real-Fourier repairs.
3. **Reflected Hamiltonians, Bottcher's K-splitting theorem, and SVD hidden zero modes
   (Sections 4--5, L98, Eqs. 133, 138, 140, 142, 145--147, 154, 159, L161)**:
   winding negation under reflection, scalar vs. multiband transpose distinction, K-splitting of
   finite-section singular values, exact scalar count `K = |ℐ|`, multiband lower bound
   `|ℐ| ≤ K`, and orthonormal right singular vector families yielding `K` asymptotic/hidden zero
   modes.

## Main declarations

* `Papers.arxiv_2405_09728.pointGap_iff_blochSymbol`,
  `Papers.arxiv_2405_09728.winding_eq_logDeriv_integral`,
  `Papers.arxiv_2405_09728.winding_eq_sum_eigenvalue_integral`,
  `Papers.arxiv_2405_09728.winding_eq_zero_of_real_eigenvalues`,
  `Papers.arxiv_2405_09728.winding_eq_zero_of_real_charpoly_roots`,
  `Papers.arxiv_2405_09728.winding_and_index_eq_zero_of_isHermitian`.
* `Papers.arxiv_2405_09728.semiInfinite_and_finite_matrix_entries`,
  `Papers.arxiv_2405_09728.index_eq_finrank_sub_adjoint`,
  `Papers.arxiv_2405_09728.winding_eq_neg_index`,
  `Papers.arxiv_2405_09728.index_eq_zero_of_isSelfAdjoint`,
  `Papers.arxiv_2405_09728.transpose_symbol_inner_eq`,
  `Papers.arxiv_2405_09728.ker_adjoint_ne_ker_transpose_counterexample`,
  `Papers.arxiv_2405_09728.ker_adjoint_antilinearEquiv_ker_transpose`,
  `Papers.arxiv_2405_09728.finrank_ker_adjoint_eq_finrank_ker_transpose`,
  `Papers.arxiv_2405_09728.ker_adjoint_eq_ker_transpose_of_realFourier`,
  `Papers.arxiv_2405_09728.coburn_scalar_alternative`,
  `Papers.arxiv_2405_09728.coburn_scalar_sign_cases`.
* `Papers.arxiv_2405_09728.reflected_winding_eq_neg`,
  `Papers.arxiv_2405_09728.scalar_reflected_eq_transpose`,
  `Papers.arxiv_2405_09728.exists_block_reflected_ne_transpose`,
  `Papers.arxiv_2405_09728.k_splitting_theorem`,
  `Papers.arxiv_2405_09728.scalar_splittingNullity_eq_natAbs_winding`,
  `Papers.arxiv_2405_09728.multiband_splittingNullity_adjoint_eq`,
  `Papers.arxiv_2405_09728.multiband_two_mul_splittingNullity_ge`,
  `Papers.arxiv_2405_09728.svd_hidden_zero_modes`,
  `Papers.arxiv_2405_09728.sq_singularValues_hasEigenvalue_adjoint_comp_self`,
  `Papers.arxiv_2405_09728.singularValues_hermitian_eq_abs_eigenvalues`.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v3`, `hidden_arxiv_v4.tex`):
Sections 1--5 (lines 42, 46--161), Eqs. (54)--(56), (64), (74), (79), (133), (138), (140), (142),
(145)--(147), (154), and (159). All results are proved under standard Lean axioms.

## Formalization notes

Line 76 (`hidden_arxiv_v4.tex:76`, `arXiv:2405.09728v3`) writes `\ker(H^\dagger) = \ker(H^T)` as
a subspace identity. This fails for non-real hopping coefficients
(`ker_adjoint_ne_ker_transpose_counterexample`). Entrywise conjugation `vecHardyConj` yields an
antilinear isometric isomorphism `ker(H†) ≃ₗᵢ⋆[ℂ] ker(H^T)` (and `ℝ`-linear isometric
isomorphism `ker(H†) ≃ₗᵢ[ℝ] ker(H^T)`), so the dimensions agree
(`finrank_ker_adjoint_eq_finrank_ker_transpose`), and literal subspace equality holds when all
Fourier matrices `h_j` are real (`ker_adjoint_eq_ker_transpose_of_realFourier`).
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory Module TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_09728

section WindingAndHermitian

/-- A `2π`-periodic continuous Bloch Hamiltonian `h(k)` has a point gap at `E = 0`
(`∀ k, det h(k) ≠ 0`) if and only if its lifted symbol on `UnitAddCircle` is everywhere
invertible. -/
theorem pointGap_iff_blochSymbol {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) :
    (∀ k : ℝ, (h k).det ≠ 0) ↔
      (∀ t : UnitAddCircle, (blochSymbolOfPeriodic h hper hcont t).det ≠ 0) := by
  constructor
  · intro hk t
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [blochSymbolOfPeriodic_apply_coe]
    exact hk (2 * Real.pi * r)
  · intro ht k
    rw [← blochSymbolOfPeriodic_apply_div_two_pi h hper hcont k]
    exact ht _

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun k ↦ ∏ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert i s his ih =>
    have hfn : (fun k ↦ ∏ j ∈ insert i s, f j k) = fun k ↦ f i k * ∏ j ∈ s, f j k := by
      funext k; exact Finset.prod_insert his
    rw [hfn]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma contDiff_matrix_det {n : ℕ} {h : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hc1 : ∀ i j : Fin n, ContDiff ℝ 1 (fun k ↦ h k i j)) :
    ContDiff ℝ 1 (fun k ↦ (h k).det) := by
  have hdet_eq : (fun k ↦ (h k).det) =
      fun k ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, h k (σ i) i := by
    funext k
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  exact contDiff_finset_prod Finset.univ (fun i k ↦ h k (σ i) i) fun i _ ↦ hc1 (σ i) i

/-- Logarithmic-derivative integral formula for the Bloch winding number of a `C¹` `2π`-periodic
point-gapped Bloch Hamiltonian. -/
theorem winding_eq_logDeriv_integral {n : ℕ} {h : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hper : Function.Periodic h (2 * Real.pi))
    (hc1 : ∀ i j : Fin n, ContDiff ℝ 1 (fun k ↦ h k i j))
    (hgap : ∀ k : ℝ, (h k).det ≠ 0) :
    (circleWindingNumber (detContinuousMap (blochSymbolOfPeriodic h hper
        (continuous_matrix fun i j ↦ (hc1 i j).continuous))) : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ k in (0 : ℝ)..(2 * Real.pi), deriv (fun s ↦ (h s).det) k / (h k).det := by
  refine BlockToeplitz.circleWindingNumber_eq_integral (contDiff_matrix_det hc1) hgap fun k ↦ ?_
  rw [detContinuousMap_apply, blochSymbolOfPeriodic_apply_div_two_pi]

/-- Eigenvalue-sum integral formula for the Bloch winding number when `det h(k) = ∏ j, eig j k`
with `2π`-periodic `C¹` nowhere-vanishing eigenvalues `eig j`. -/
theorem winding_eq_sum_eigenvalue_integral {n : ℕ} {h : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h)
    {eig : Fin n → ℝ → ℂ}
    (heig_per : ∀ j, Function.Periodic (eig j) (2 * Real.pi))
    (heig_c1 : ∀ j, ContDiff ℝ 1 (eig j))
    (heig_ne : ∀ j k, eig j k ≠ 0)
    (hdet : ∀ k : ℝ, (h k).det = ∏ j : Fin n, eig j k) :
    ∃ eigSym : Fin n → C(UnitAddCircle, ℂ),
      (∀ j k, eigSym j (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) = eig j k) ∧
      (∀ j t, eigSym j t ≠ 0) ∧
      circleWindingNumber (detContinuousMap (blochSymbolOfPeriodic h hper hcont)) =
        ∑ j : Fin n, circleWindingNumber (eigSym j) ∧
      (circleWindingNumber (detContinuousMap (blochSymbolOfPeriodic h hper hcont)) : ℂ) =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∫ k in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin n, deriv (eig j) k / eig j k := by
  refine BlockToeplitz.circleWindingNumber_prod_eigenvalues heig_per heig_c1 heig_ne fun k ↦ ?_
  rw [blochSymbolOfPeriodic_apply_div_two_pi]
  exact hdet k

/-- If every smooth periodic eigenvalue branch of a point-gapped Bloch Hamiltonian is real, then
its total winding number vanishes. -/
theorem winding_eq_zero_of_real_eigenvalues {n : ℕ} {h : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h)
    {eig : Fin n → ℝ → ℂ}
    (heig_per : ∀ j, Function.Periodic (eig j) (2 * Real.pi))
    (heig_c1 : ∀ j, ContDiff ℝ 1 (eig j))
    (heig_ne : ∀ j k, eig j k ≠ 0)
    (hdet : ∀ k : ℝ, (h k).det = ∏ j : Fin n, eig j k)
    (hreal : ∀ j k, (eig j k).im = 0) :
    circleWindingNumber (detContinuousMap (blochSymbolOfPeriodic h hper hcont)) = 0 := by
  obtain ⟨eigSym, heigSym, heigSym_ne, hsum, -⟩ :=
    winding_eq_sum_eigenvalue_integral hper hcont heig_per heig_c1 heig_ne hdet
  rw [hsum]
  refine Finset.sum_eq_zero fun j _ ↦
    BlockToeplitz.circleWindingNumber_eq_zero_of_im_eq_zero (heigSym_ne j) fun t ↦ ?_
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hdiv : (2 * Real.pi * r) / (2 * Real.pi) = r := by field_simp [Real.pi_ne_zero]
  rw [← hdiv, heigSym j (2 * Real.pi * r)]
  exact hreal j (2 * Real.pi * r)

private lemma multiset_prod_im_eq_zero {s : Multiset ℂ} (hs : ∀ z ∈ s, z.im = 0) :
    s.prod.im = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a.im = 0 := hs a (Multiset.mem_cons_self a t)
    have ht : t.prod.im = 0 := ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.prod_cons, Complex.mul_im, ha, ht, mul_zero, zero_mul, add_zero]

/-- If every characteristic root of a continuous `2π`-periodic point-gapped Bloch Hamiltonian is
real (without assuming smooth diagonalizable eigenvalue branches), its winding number vanishes. -/
theorem winding_eq_zero_of_real_charpoly_roots {n : ℕ}
    {h : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h)
    (hgap : ∀ k : ℝ, (h k).det ≠ 0)
    (hreal : ∀ (k : ℝ) (μ : ℂ), (h k).charpoly.IsRoot μ → μ.im = 0) :
    circleWindingNumber (detContinuousMap (blochSymbolOfPeriodic h hper hcont)) = 0 := by
  refine BlockToeplitz.circleWindingNumber_eq_zero_of_im_eq_zero
    ((pointGap_iff_blochSymbol h hper hcont).mp hgap) fun t ↦ ?_
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [detContinuousMap_apply, blochSymbolOfPeriodic_apply_coe, Matrix.det_eq_prod_roots_charpoly]
  refine multiset_prod_im_eq_zero fun μ hμ ↦ hreal (2 * Real.pi * r) μ ?_
  exact (Polynomial.mem_roots (h (2 * Real.pi * r)).charpoly_monic.ne_zero).mp hμ

/-- For a point-gapped Hermitian Bloch symbol, both the determinant winding number and the
semi-infinite block Toeplitz Fredholm index vanish. -/
theorem winding_and_index_eq_zero_of_isHermitian {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hHerm : ∀ t : UnitAddCircle, (A t).IsHermitian)
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    circleWindingNumber (detContinuousMap A) = 0 ∧ (continuousBlockToeplitz A).index = 0 :=
  BlockToeplitz.index_continuousBlockToeplitz_eq_zero_of_isHermitian hHerm hA

end WindingAndHermitian

section SemiInfiniteIndexAndDuality

/-- Real-space matrix elements of the semi-infinite block Toeplitz operator and its finite
sections equal the Fourier hopping matrices `h_{c - r}`. -/
theorem semiInfinite_and_finite_matrix_entries {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    (∀ (r c : ℕ) (a b : Fin n),
      ⟪siteBasisVec n r a, continuousBlockToeplitz A (siteBasisVec n c b)⟫_ℂ =
        blochFourierCoeff A ((c : ℤ) - r) a b) ∧
    (∀ (m : ℕ) (r c : Fin (m + 1)) (a b : Fin n),
      ⟪PiLp.single 2 (r, a) (1 : ℂ),
          blockFiniteSection A m (PiLp.single 2 (c, b) (1 : ℂ))⟫_ℂ =
        blochFourierCoeff A ((c : ℤ) - r) a b) :=
  ⟨fun r c a b ↦ inner_continuousBlockToeplitz_siteBasisVec A r c a b,
    fun m r c a b ↦ inner_blockFiniteSection_single A m r c a b⟩

/-- Fredholm index of a point-gapped semi-infinite block Toeplitz operator in terms of the kernel
dimensions of `T_A` and `T_A†`. -/
theorem index_eq_finrank_sub_adjoint {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (continuousBlockToeplitz A).index =
      (Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n)))) : ℤ) -
        Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n)))) :=
  BlockToeplitz.index_continuousBlockToeplitz_eq_finrank_sub hA

/-- Gohberg's block Toeplitz index theorem: the Bloch winding number equals the negative Fredholm
index of the semi-infinite Hamiltonian. -/
theorem winding_eq_neg_index {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (circleWindingNumber (detContinuousMap A) : ℤ) = -(continuousBlockToeplitz A).index := by
  rw [BlockToeplitz.index_continuousBlockToeplitz hA, neg_neg]

/-- Every self-adjoint Fredholm operator on a Hilbert space has Fredholm index zero. -/
theorem index_eq_zero_of_isSelfAdjoint {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : T.IsFredholm) (hself : IsSelfAdjoint T) :
    T.index = 0 :=
  ContinuousLinearMap.index_eq_zero_of_isSelfAdjoint hT hself

/-- A pointwise Hermitian continuous Bloch symbol induces a self-adjoint block Toeplitz operator,
which therefore has Fredholm index zero whenever it is point-gapped. -/
theorem isSelfAdjoint_continuousBlockToeplitz_of_isHermitian {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hHerm : ∀ t : UnitAddCircle, (A t).IsHermitian) :
    IsSelfAdjoint (continuousBlockToeplitz A) := by
  have hstar : star A = A := by
    ext t i j
    exact congrFun (congrFun (hHerm t).eq i) j
  rw [IsSelfAdjoint, star_continuousBlockToeplitz, hstar]

/-- Matrix-element characterization of the real-space transpose operator `H^T`: in the site basis
`siteBasisVec`, `continuousBlockToeplitz (reflectedSymbol (transposeSymbol A))` has transposed
matrix entries relative to `continuousBlockToeplitz A`. -/
theorem transpose_symbol_inner_eq {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (r c : ℕ) (a b : Fin n) :
    ⟪siteBasisVec n r a,
        continuousBlockToeplitz (reflectedSymbol (transposeSymbol A))
          (siteBasisVec n c b)⟫_ℂ =
      ⟪siteBasisVec n c b, continuousBlockToeplitz A (siteBasisVec n r a)⟫_ℂ := by
  rw [inner_continuousBlockToeplitz_siteBasisVec, inner_continuousBlockToeplitz_siteBasisVec,
    blochFourierCoeff_reflectedSymbol, blochFourierCoeff_transposeSymbol, Matrix.transpose_apply]
  congr 2
  omega

private def l76CounterexampleSymbol : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ) :=
  ofMatrixContinuousMap (Matrix.of fun _ _ ↦ 1 - (2 * Complex.I) • fourier (T := 1) 1)

private lemma l76CounterexampleSymbol_det_ne_zero (t : UnitAddCircle) :
    (l76CounterexampleSymbol t).det ≠ 0 := by
  intro hdet
  have h0 : (1 : ℂ) - 2 * Complex.I * fourier (T := 1) 1 t = 0 := by
    simpa [l76CounterexampleSymbol, Matrix.det_fin_one] using hdet
  have h1 : (2 : ℂ) * Complex.I * fourier (T := 1) 1 t = 1 := sub_eq_zero.mp h0 |>.symm
  have hnorm : ‖(2 : ℂ) * Complex.I * fourier (T := 1) 1 t‖ = ‖(1 : ℂ)‖ := congrArg norm h1
  have hf : ‖(fourier (T := 1) 1 t : ℂ)‖ = 1 := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [fourier_coe_apply]
    have hexp : 2 * ↑Real.pi * Complex.I * (1 : ℤ) * (r : ℂ) / (1 : ℝ) =
        ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, hf, mul_one, norm_one] at hnorm
  norm_num at hnorm

private lemma l76CounterexampleSymbol_blochFourierCoeff (j : ℤ) :
    blochFourierCoeff l76CounterexampleSymbol j 0 0 =
      (if -j = 0 then (1 : ℂ) else 0) -
        2 * Complex.I * (if -j = 1 then (1 : ℂ) else 0) := by
  rw [blochFourierCoeff_entry]
  have hentry :
      (continuousMatrixEntry l76CounterexampleSymbol 0 0 : UnitAddCircle → ℂ) =
        (fourier (T := 1) 0 : UnitAddCircle → ℂ) +
          (-(2 * Complex.I)) • (fourier (T := 1) 1 : UnitAddCircle → ℂ) := by
    funext t
    simp [l76CounterexampleSymbol, sub_eq_add_neg]
  have hint0 : Integrable (fourier (T := 1) 0 : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    (fourier (T := 1) 0).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable ((-(2 * Complex.I)) • (fourier (T := 1) 1 : UnitAddCircle → ℂ))
      AddCircle.haarAddCircle :=
    (((-(2 * Complex.I)) • fourier (T := 1) 1).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hentry, congrFun (fourierCoeff.add hint0 hint1) (-j), Pi.add_apply,
    fourierCoeff.const_smul (fourier (T := 1) 1 : UnitAddCircle → ℂ) (-(2 * Complex.I)) (-j),
    fourierCoeff_fourier_eq_ite, fourierCoeff_fourier_eq_ite, smul_eq_mul]
  ring

/-- Counterexample refuting the literal subspace claim `ker(H†) = ker(H^T)`: for the point-gapped
scalar Bloch symbol `h(k) = 1 - 2i e^{ik}`, the vector `v_r = (i/2)^r` satisfies `H† v = 0` while
`H^T v ≠ 0`, so `ker(H†) ≠ ker(H^T)` as subspaces of `VecHardySpace (EuclideanSpace ℂ (Fin 1))`. -/
theorem ker_adjoint_ne_ker_transpose_counterexample :
    ∃ (A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ))
      (v : VecHardySpace (EuclideanSpace ℂ (Fin 1))),
      (∀ t : UnitAddCircle, (A t).det ≠ 0) ∧
      (continuousBlockToeplitz A).adjoint v = 0 ∧
      continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) v ≠ 0 ∧
      LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) ≠
      LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) := by
  let A := l76CounterexampleSymbol
  let c : ℕ → Fin 1 → ℂ := fun r _ ↦ (Complex.I / 2) ^ r
  have hc : ∀ a : Fin 1, Summable fun r : ℕ ↦ ‖c r a‖ ^ 2 := fun _ ↦ by
    have hterm : (fun r : ℕ ↦ ‖(Complex.I / 2) ^ r‖ ^ 2) = fun r : ℕ ↦ ((1 / 4 : ℝ) ^ r) := by
      funext r
      rw [norm_pow, norm_div, Complex.norm_I, Complex.norm_ofNat, ← pow_mul, mul_comm r 2,
        pow_mul]
      norm_num
    rw [hterm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let v : VecHardySpace (EuclideanSpace ℂ (Fin 1)) := vecHardyOfSeq c hc
  have hstar_coeff (j : ℤ) :
      blochFourierCoeff (star A) j 0 0 =
        (if j = 0 then (1 : ℂ) else 0) + 2 * Complex.I * (if j = 1 then (1 : ℂ) else 0) := by
    rw [blochFourierCoeff_star, Matrix.conjTranspose_apply,
      l76CounterexampleSymbol_blochFourierCoeff, neg_neg]
    simp only [star_sub, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
    split_ifs <;> simp
  have htr_coeff (j : ℤ) :
      blochFourierCoeff (reflectedSymbol (transposeSymbol A)) j 0 0 =
        (if j = 0 then (1 : ℂ) else 0) - 2 * Complex.I * (if j = 1 then (1 : ℂ) else 0) := by
    rw [blochFourierCoeff_reflectedSymbol, blochFourierCoeff_transposeSymbol,
      Matrix.transpose_apply, l76CounterexampleSymbol_blochFourierCoeff, neg_neg]
  have hstar_fin : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (star A) j = 0 := fun j hj ↦ by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    rw [Matrix.zero_apply, hstar_coeff]
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [h0, h1]
  have htr_fin : ∀ j : ℤ, 1 < j.natAbs →
      blochFourierCoeff (reflectedSymbol (transposeSymbol A)) j = 0 := fun j hj ↦ by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    rw [Matrix.zero_apply, htr_coeff]
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [h0, h1]
  have hadj_zero : (continuousBlockToeplitz A).adjoint v = 0 := by
    rw [adjoint_continuousBlockToeplitz, eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
    intro r a
    rw [Fin.eq_zero a]
    rw [inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange (star A) 1 hstar_fin v r 0]
    simp only [Fin.sum_univ_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ x ∈ Finset.range r,
        blochFourierCoeff (star A) ((x : ℤ) - r) 0 0 * ⟪siteBasisVec 1 x 0, v⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxlt : x < r := Finset.mem_range.mp hx
      rw [hstar_coeff]
      have h0 : (x : ℤ) - r ≠ 0 := by omega
      have h1 : (x : ℤ) - r ≠ 1 := by omega
      simp [h0, h1]
    rw [hlow, zero_add, hstar_coeff, hstar_coeff, inner_siteBasisVec_vecHardyOfSeq,
      inner_siteBasisVec_vecHardyOfSeq]
    have hsub0 : (r : ℤ) - r = 0 := sub_self _
    have hsub1 : ((r + 1 : ℕ) : ℤ) - r = 1 := by omega
    rw [hsub0, hsub1]
    simp only [c, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, one_mul,
      pow_succ]
    have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.I / 2) ^ r * hI
  have htr_ne : continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) v ≠ 0 := by
    intro hzero
    have h0 : ⟪siteBasisVec 1 0 0,
        continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) v⟫_ℂ = 0 := by
      rw [hzero, inner_zero_right]
    rw [inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange _ 1 htr_fin v 0 0] at h0
    simp only [Fin.sum_univ_one, zero_add] at h0
    rw [Finset.sum_range_succ, Finset.sum_range_one, htr_coeff, htr_coeff,
      inner_siteBasisVec_vecHardyOfSeq, inner_siteBasisVec_vecHardyOfSeq] at h0
    simp only [c, Nat.cast_zero, sub_self, ↓reduceIte, zero_ne_one, mul_zero, sub_zero,
      pow_zero, Nat.cast_one, sub_zero, one_ne_zero, zero_sub, pow_one, mul_one] at h0
    have h2 : (1 : ℂ) + -(2 * Complex.I) * (Complex.I / 2) = 2 := by
      have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination -hI
    rw [h2] at h0
    norm_num at h0
  refine ⟨A, v, l76CounterexampleSymbol_det_ne_zero, hadj_zero, htr_ne, fun hker ↦ ?_⟩
  have hmem : v ∈ LinearMap.ker ((continuousBlockToeplitz A).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 1))) := hadj_zero
  rw [hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
  exact htr_ne hmem

private lemma vecHardyConj_mem_ker_transpose {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    {x : VecHardySpace (EuclideanSpace ℂ (Fin n))}
    (hx : x ∈ LinearMap.ker ((continuousBlockToeplitz A).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    vecHardyConj n x ∈ LinearMap.ker
      (continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n))) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  have heq := vecHardyConj_adjoint_vecHardyConj A (vecHardyConj n x)
  rw [← vecHardyConj_symm_apply (vecHardyConj n x), (vecHardyConj n).symm_apply_apply, hx,
    map_zero] at heq
  exact heq.symm

private lemma vecHardyConj_mem_ker_adjoint {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    {y : VecHardySpace (EuclideanSpace ℂ (Fin n))}
    (hy : y ∈ LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    vecHardyConj n y ∈ LinearMap.ker ((continuousBlockToeplitz A).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n))) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
  have heq := vecHardyConj_adjoint_vecHardyConj A y
  rw [hy] at heq
  exact (vecHardyConj n).injective (heq.trans (map_zero (vecHardyConj n)).symm)

/-- Sharp repair of the L76 subspace claim: entrywise Fourier conjugation `vecHardyConj n`
restricts to an `ℝ`-linear isometric isomorphism between `ker(H†)` and `ker(H^T)`. -/
def ker_adjoint_antilinearEquiv_ker_transpose {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n))) ≃ₗᵢ[ℝ]
      LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n))) where
  toFun x := ⟨vecHardyConj n x.1, vecHardyConj_mem_ker_transpose A x.2⟩
  invFun y := ⟨vecHardyConj n y.1, vecHardyConj_mem_ker_adjoint A y.2⟩
  map_add' _ _ := Subtype.ext (map_add (vecHardyConj n) _ _)
  map_smul' r x := Subtype.ext <| by
    change vecHardyConj n ((r : ℂ) • x.1) = (r : ℂ) • vecHardyConj n x.1
    rw [(vecHardyConj n).map_smulₛₗ, Complex.conj_ofReal]
  left_inv x := Subtype.ext <| by
    have h := (vecHardyConj n).symm_apply_apply x.1
    rw [vecHardyConj_symm_apply] at h
    exact h
  right_inv y := Subtype.ext <| by
    have h := (vecHardyConj n).symm_apply_apply y.1
    rw [vecHardyConj_symm_apply] at h
    exact h
  norm_map' x := (vecHardyConj n).norm_map x.1

@[simp]
theorem ker_adjoint_antilinearEquiv_ker_transpose_apply {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (x : LinearMap.ker ((continuousBlockToeplitz A).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    ((ker_adjoint_antilinearEquiv_ker_transpose A x :
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) = vecHardyConj n x.1 := by
  simp only [ker_adjoint_antilinearEquiv_ker_transpose]; rfl

/-- The antilinear conjugation isometry preserves `ℂ`-dimension:
`dim ker(H†) = dim ker(H^T)` for every continuous matrix symbol `A`. -/
theorem finrank_ker_adjoint_eq_finrank_ker_transpose {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) =
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz
        (reflectedSymbol (transposeSymbol A)) :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) :=
  BlockToeplitz.finrank_ker_adjoint_continuousBlockToeplitz A

/-- When every real-space Fourier hopping matrix `blochFourierCoeff A j` has real entries,
`H† = H^T` as operators and hence `ker(H†) = ker(H^T)` holds literally as subspaces. -/
theorem ker_adjoint_eq_ker_transpose_of_realFourier {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hreal : ∀ (j : ℤ) (a b : Fin n), (blochFourierCoeff A j a b).im = 0) :
    LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n))) =
      LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n))) := by
  have hsym : star A = reflectedSymbol (transposeSymbol A) := by
    ext t a b
    have hdiff : continuousMatrixEntry (star A) a b -
        continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) a b = 0 := by
      refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun m ↦ ?_
      have h1 : Integrable (continuousMatrixEntry (star A) a b : UnitAddCircle → ℂ)
          AddCircle.haarAddCircle :=
        (continuousMatrixEntry (star A) a b).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable
          ((-1 : ℂ) • (continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) a b :
            UnitAddCircle → ℂ)) AddCircle.haarAddCircle :=
        (((-1 : ℂ) • continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) a b).continuous)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hcoe : (⇑(continuousMatrixEntry (star A) a b -
          continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) a b) :
            UnitAddCircle → ℂ) =
          (continuousMatrixEntry (star A) a b : UnitAddCircle → ℂ) +
            (-1 : ℂ) • (continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) a b :
              UnitAddCircle → ℂ) := by
        funext s; simp [sub_eq_add_neg]
      rw [hcoe, congrFun (fourierCoeff.add h1 h2) m, Pi.add_apply,
        fourierCoeff.const_smul
          (continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) a b : UnitAddCircle → ℂ)
          (-1 : ℂ) m, smul_eq_mul]
      have hc1 : fourierCoeff (continuousMatrixEntry (star A) a b : UnitAddCircle → ℂ) m =
          blochFourierCoeff (star A) (-m) a b := by
        rw [blochFourierCoeff_entry, neg_neg]
      have hc2 : fourierCoeff
          (continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) a b : UnitAddCircle → ℂ)
          m = blochFourierCoeff (reflectedSymbol (transposeSymbol A)) (-m) a b := by
        rw [blochFourierCoeff_entry, neg_neg]
      rw [hc1, hc2, blochFourierCoeff_star, blochFourierCoeff_reflectedSymbol,
        blochFourierCoeff_transposeSymbol, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        neg_neg, Complex.star_def, Complex.conj_eq_iff_im.mpr (hreal m b a)]
      ring
    have ht := congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) hdiff
    exact sub_eq_zero.mp ht
  rw [adjoint_continuousBlockToeplitz, hsym]

/-- Coburn's alternative for scalar (`n = 1`) point-gapped Toeplitz Hamiltonians: at least one
of `ker T_A` or `ker T_A†` is trivial, and the sum of their dimensions equals `|ℐ|`. -/
theorem coburn_scalar_alternative {A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ ∨
      LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥) ∧
    (Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) +
      Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) =
      (circleWindingNumber (detContinuousMap A)).natAbs) := by
  obtain ⟨hcob, hsum⟩ := BlockToeplitz.coburn_alternative_finOne hA
  rw [← BlockToeplitz.finrank_ker_adjoint_continuousBlockToeplitz_finOne A] at hsum
  exact ⟨hcob, hsum⟩

/-- Sign dichotomy of Coburn's lemma in the scalar (`n = 1`) case: negative winding fixes
`ker T_A† = ⊥` and `dim ker T_A = (-ℐ).toNat`, while positive winding fixes `ker T_A = ⊥` and
`dim ker T_A† = ℐ.toNat`. -/
theorem coburn_scalar_sign_cases {A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (circleWindingNumber (detContinuousMap A) < 0 →
      LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ ∧
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) =
        (-circleWindingNumber (detContinuousMap A)).toNat) ∧
    (0 < circleWindingNumber (detContinuousMap A) →
      LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ ∧
      Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) =
        (circleWindingNumber (detContinuousMap A)).toNat) := by
  have hind := index_eq_finrank_sub_adjoint hA
  rw [BlockToeplitz.index_continuousBlockToeplitz hA] at hind
  obtain ⟨hcob, -⟩ := coburn_scalar_alternative hA
  constructor
  · intro hneg
    have hbot : LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ := by
      rcases hcob with h1 | h2
      · rw [h1, finrank_bot] at hind; omega
      · exact h2
    refine ⟨hbot, ?_⟩
    rw [hbot, finrank_bot] at hind
    omega
  · intro hpos
    have hbot : LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ := by
      rcases hcob with h1 | h2
      · exact h1
      · rw [h2, finrank_bot] at hind; omega
    refine ⟨hbot, ?_⟩
    rw [hbot, finrank_bot] at hind
    omega

end SemiInfiniteIndexAndDuality

section ReflectedAndKSplitting

/-- Reflecting the momentum `k ↦ -k` negates the winding number of a point-gapped Bloch symbol. -/
theorem reflected_winding_eq_neg {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    circleWindingNumber (detContinuousMap (reflectedSymbol A)) =
      -circleWindingNumber (detContinuousMap A) :=
  BlockToeplitz.circleWindingNumber_det_reflectedSymbol hA

/-- In the scalar (`n = 1`) case, the reflected symbol coincides with the reflected transposed
symbol, so `T_{Ã} = H^T`. -/
theorem scalar_reflected_eq_transpose (A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ)) :
    reflectedSymbol (transposeSymbol A) = reflectedSymbol A := by
  ext t i j
  fin_cases i
  fin_cases j
  simp [reflectedSymbol_apply, transposeSymbol_apply]

/-- For every multiband dimension `n ≥ 2`, there exists a point-gapped continuous matrix symbol
`A` for which the reflected Hamiltonian `T_{Ã}` differs from the transposed Hamiltonian
`T_{Ã^T} = H^T`. -/
theorem exists_block_reflected_ne_transpose {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ),
      (∀ t : UnitAddCircle, (A t).det ≠ 0) ∧
      continuousBlockToeplitz (reflectedSymbol A) ≠
        continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.transvection i0 i1 1
  let A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) := ContinuousMap.const UnitAddCircle M
  refine ⟨A, fun _ ↦ ?_, fun heq ↦ ?_⟩
  · change M.det ≠ 0
    rw [Matrix.det_transvection_of_ne i0 i1 hne]
    exact one_ne_zero
  · have hinner := congrArg
      (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦
        ⟪siteBasisVec n 0 i0, T (siteBasisVec n 0 i1)⟫_ℂ) heq
    rw [inner_continuousBlockToeplitz_siteBasisVec, inner_continuousBlockToeplitz_siteBasisVec,
      sub_self, blochFourierCoeff_reflectedSymbol, blochFourierCoeff_reflectedSymbol,
      blochFourierCoeff_transposeSymbol, neg_zero, Matrix.transpose_apply] at hinner
    have hcoeff (a b : Fin n) : blochFourierCoeff A 0 a b = M a b := by
      rw [blochFourierCoeff_def, Matrix.of_apply]
      simp only [A, ContinuousMap.const_apply, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast
      field_simp [hpi]
    rw [hcoeff i0 i1, hcoeff i1 i0] at hinner
    have h01 : M i0 i1 = 1 := by simp [M, Matrix.transvection, hne]
    have h10 : M i1 i0 = 0 := by simp [M, Matrix.transvection, hne.symm]
    rw [h01, h10] at hinner
    exact one_ne_zero hinner

/-- Bottcher's `K`-splitting theorem for finite block Toeplitz sections of a point-gapped Bloch
Hamiltonian: with `K = splittingNullity A = dim ker(T_A) + dim ker(T_{Ã})`, the `K` smallest
singular values of `H_m(A)` converge to `0` while every higher singular value converges to a
strictly positive limit `μ > 0`. -/
theorem k_splitting_theorem {n : ℕ} [NeZero n]
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    splittingNullity A =
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) +
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) ∧
    (∀ r < splittingNullity A,
      Tendsto (fun m ↦ (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r))
        atTop (𝓝 0)) ∧
    (∀ r, splittingNullity A ≤ r →
      ∃ μ > 0, Tendsto (fun m ↦ (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r))
        atTop (𝓝 μ)) :=
  ⟨splittingNullity_def A, (k_splitting_blockFiniteSection hA).1,
    (k_splitting_blockFiniteSection hA).2⟩

/-- In the scalar (`n = 1`) case, the `K`-splitting count equals `|ℐ|`. -/
theorem scalar_splittingNullity_eq_natAbs_winding
    {A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    splittingNullity A = (circleWindingNumber (detContinuousMap A)).natAbs := by
  rw [splittingNullity_def, (BlockToeplitz.coburn_alternative_finOne hA).2]

/-- In the multiband case, `K = splittingNullity A` also equals the sum of adjoint kernel
dimensions `dim ker(T_A†) + dim ker(T_{Ã}†)`. -/
theorem multiband_splittingNullity_adjoint_eq {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    splittingNullity A =
      Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) +
      Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz (reflectedSymbol A)).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) := by
  have hAt : ∀ t : UnitAddCircle, (reflectedSymbol A t).det ≠ 0 := fun t ↦ hA (-t)
  have h1 := index_eq_finrank_sub_adjoint hA
  have h2 := index_eq_finrank_sub_adjoint hAt
  have href := index_continuousBlockToeplitz_reflectedSymbol hA
  rw [splittingNullity_def]
  omega

private lemma two_mul_splitting_arith (K dH dHt dHa dHta : ℕ) (w : ℤ)
    (hK1 : K = dH + dHt) (hK2 : K = dHa + dHta)
    (h1 : -w = (dH : ℤ) - dHa) (h2 : w = (dHt : ℤ) - dHta) :
    2 * K = dH + dHt + dHa + dHta ∧
    |(dH : ℤ) - dHa| + |(dHt : ℤ) - dHta| ≤ (dH : ℤ) + dHt + dHa + dHta ∧
    |(dH : ℤ) - dHa| + |(dHt : ℤ) - dHta| = 2 * |w| ∧
    w.natAbs ≤ K := by
  rcases le_total 0 w with hnn | hnp
  · rw [← h1, ← h2, abs_neg, abs_of_nonneg hnn]
    omega
  · rw [← h1, ← h2, abs_neg, abs_of_nonpos hnp]
    omega

/-- Multiband bulk--boundary lower bound: `2 K` equals the four-kernel sum, dominates the sum of
index absolute values `|dim ker T_A - dim ker T_A†| + |dim ker T_{Ã} - dim ker T_{Ã}†| = 2 |ℐ|`,
and hence `|ℐ| ≤ K`. -/
theorem multiband_two_mul_splittingNullity_ge {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    let dH := Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n))))
    let dHt := Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n))))
    let dHa := Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n))))
    let dHta := Module.finrank ℂ
      (LinearMap.ker ((continuousBlockToeplitz (reflectedSymbol A)).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n))))
    2 * splittingNullity A = dH + dHt + dHa + dHta ∧
    |(dH : ℤ) - dHa| + |(dHt : ℤ) - dHta| ≤ (dH : ℤ) + dHt + dHa + dHta ∧
    |(dH : ℤ) - dHa| + |(dHt : ℤ) - dHta| =
      2 * |circleWindingNumber (detContinuousMap A)| ∧
    (circleWindingNumber (detContinuousMap A)).natAbs ≤ splittingNullity A := by
  have hAt : ∀ t : UnitAddCircle, (reflectedSymbol A t).det ≠ 0 := fun t ↦ hA (-t)
  have hK1 := splittingNullity_def A
  have hK2 := multiband_splittingNullity_adjoint_eq hA
  have h1 := index_eq_finrank_sub_adjoint hA
  have h2 := index_eq_finrank_sub_adjoint hAt
  rw [BlockToeplitz.index_continuousBlockToeplitz hA] at h1
  rw [BlockToeplitz.index_continuousBlockToeplitz hAt, reflected_winding_eq_neg hA, neg_neg] at h2
  exact two_mul_splitting_arith _ _ _ _ _ _ hK1 hK2 h1 h2

/-- SVD construction of the `K = splittingNullity A` orthonormal asymptotic/hidden zero mode
sequences: for `r < K`, the right singular vectors `v_{m, r}` of `H_m(A)` satisfy
`H_m† H_m v_{m, r} = s_{M-1-r}^2 v_{m, r}`, `H_m v_{m, r} = s_{M-1-r} u_{m, r}`,
`‖H_m v_{m, r}‖ = s_{M-1-r} → 0`, are eventually orthonormal across `r < K`, and satisfy
`|ℐ| ≤ K` (with equality `K = |ℐ|` for scalar `n = 1`). -/
theorem svd_hidden_zero_modes {n : ℕ} [NeZero n]
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    ∃ (v u : ∀ m : ℕ, Fin (splittingNullity A) → EuclideanSpace ℂ (Fin (m + 1) × Fin n)),
      (∀ m r, ‖v m r‖ = 1) ∧
      (∀ᶠ m in atTop, Orthonormal ℂ (v m)) ∧
      (∀ (m : ℕ) (r : Fin (splittingNullity A)),
        let H : EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin n) := blockFiniteSection A m
        let s : ℝ := H.singularValues
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - (r : ℕ))
        (blockFiniteSection A m).adjoint (blockFiniteSection A m (v m r)) =
          ((s ^ 2 : ℝ) : ℂ) • v m r ∧
        blockFiniteSection A m (v m r) = ((s : ℝ) : ℂ) • u m r ∧
        ‖blockFiniteSection A m (v m r)‖ = s) ∧
      (∀ r : Fin (splittingNullity A),
        Tendsto (fun m ↦ ‖blockFiniteSection A m (v m r)‖) atTop (𝓝 0)) ∧
      (circleWindingNumber (detContinuousMap A)).natAbs ≤ splittingNullity A := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdim (m : ℕ) :
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) = (m + 1) * n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdim_pos (m : ℕ) :
      0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) := by
    rw [hdim m]
    exact Nat.mul_pos (Nat.succ_pos m) hn_pos
  let idx (m : ℕ) (r : Fin (splittingNullity A)) :
      Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n))) :=
    ⟨Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - (r : ℕ),
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (hdim_pos m) Nat.zero_lt_one)⟩
  let v : ∀ m : ℕ, Fin (splittingNullity A) → EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
    fun m r ↦ (blockFiniteSection A m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin n)).rightSingularBasis (idx m r)
  let u : ∀ m : ℕ, Fin (splittingNullity A) → EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
    fun m r ↦ (blockFiniteSection A m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin n)).leftSingularVector (idx m r)
  refine ⟨v, u, ?_, ?_, ?_, ?_, (multiband_two_mul_splittingNullity_ge hA).2.2.2⟩
  · intro m r
    exact (blockFiniteSection A m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin n)).rightSingularBasis.orthonormal.1 (idx m r)
  · filter_upwards [eventually_ge_atTop (splittingNullity A)] with m hm
    have hK_le : splittingNullity A ≤
        Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) := by
      rw [hdim m]
      calc splittingNullity A ≤ m := hm
        _ ≤ m + 1 := Nat.le_succ m
        _ = (m + 1) * 1 := (mul_one _).symm
        _ ≤ (m + 1) * n := Nat.mul_le_mul_left _ hn_pos
    have hinj : Function.Injective (idx m) := by
      intro r₁ r₂ heq
      have hval : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - (r₁ : ℕ) =
          Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - (r₂ : ℕ) :=
        congrArg Fin.val heq
      exact Fin.ext (by omega)
    exact (blockFiniteSection A m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin n)).rightSingularBasis.orthonormal.comp (idx m) hinj
  · intro m r
    refine ⟨?_, ?_, ?_⟩
    · have hgram := LinearMap.adjoint_comp_self_rightSingularBasis
        (blockFiniteSection A m : EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (idx m r)
      rw [LinearMap.comp_apply, ContinuousLinearMap.adjoint_toLinearMap,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe] at hgram
      exact hgram
    · have happ := LinearMap.apply_rightSingularBasis
        (blockFiniteSection A m : EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (idx m r)
      rw [ContinuousLinearMap.coe_coe] at happ
      exact happ
    · have hnorm := LinearMap.norm_apply_rightSingularBasis
        (blockFiniteSection A m : EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (idx m r)
      rw [ContinuousLinearMap.coe_coe] at hnorm
      exact hnorm
  · intro r
    have hnorm (m : ℕ) : ‖blockFiniteSection A m (v m r)‖ =
        (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - (r : ℕ)) :=
      LinearMap.norm_apply_rightSingularBasis _ (idx m r)
    simp_rw [hnorm]
    exact (k_splitting_blockFiniteSection hA).1 r.1 r.2

/-- Every right singular mode sequence with `r < splittingNullity A` that is eventually not an
eigenvector of `H_m(A)` is a genuine `IsHiddenZeroModeSeq`. -/
theorem isHiddenZeroModeSeq_of_rightSingular_not_eigenvector {n : ℕ} [NeZero n]
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0)
    {r : ℕ} (hr : r < splittingNullity A) :
    ∃ v : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin n),
      (∀ m, ‖v m‖ = 1) ∧
      Tendsto (fun m ↦ ‖blockFiniteSection A m (v m)‖) atTop (𝓝 0) ∧
      ((∀ᶠ m in atTop, ∀ E₀ : ℂ, blockFiniteSection A m (v m) ≠ E₀ • v m) →
        IsHiddenZeroModeSeq (blockFiniteSection A) v) := by
  obtain ⟨v, hv_norm, -, hv_tend⟩ :=
    tendsto_norm_apply_rightSingularBasis_of_lt_splittingNullity hA hr
  refine ⟨v, hv_norm, hv_tend, fun hne ↦ ?_⟩
  rw [isHiddenZeroModeSeq_iff]
  exact ⟨hne, by simp [hv_norm], hv_tend⟩

end ReflectedAndKSplitting

section SingularValuesAndHermitian

/-- Each squared singular value `H.singularValues r ^ 2` is an eigenvalue of the Gram operator
`H† ∘ H`, witnessed by the right singular basis vector `H.rightSingularBasis r`. -/
theorem sq_singularValues_hasEigenvalue_adjoint_comp_self {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (H : E →ₗ[𝕜] F) (r : Fin (Module.finrank 𝕜 E)) :
    Module.End.HasEigenvector (LinearMap.adjoint H ∘ₗ H)
        ((H.singularValues r ^ 2 : ℝ) : 𝕜) (H.rightSingularBasis r) ∧
      Module.End.HasEigenvalue (LinearMap.adjoint H ∘ₗ H)
        ((H.singularValues r ^ 2 : ℝ) : 𝕜) := by
  have heig : Module.End.HasEigenvector (LinearMap.adjoint H ∘ₗ H)
      ((H.singularValues r ^ 2 : ℝ) : 𝕜) (H.rightSingularBasis r) := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨H.adjoint_comp_self_rightSingularBasis r, H.rightSingularBasis.toBasis.ne_zero r⟩
  exact ⟨heig, Module.End.hasEigenvalue_of_hasEigenvector heig⟩

/-- For a self-adjoint (Hermitian) linear operator `H` on a finite-dimensional inner product space,
its eigenbasis vectors satisfy `(H† ∘ H) v_i = |λ_i|² v_i`, and its singular values coincide with
the eigenvalues sorted in descending order of absolute value `|λ_i|`. -/
theorem singularValues_hermitian_eq_abs_eigenvalues {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {H : E →ₗ[𝕜] E} (hH : H.IsSymmetric) :
    (∀ i : Fin (Module.finrank 𝕜 E),
      (LinearMap.adjoint H ∘ₗ H) (hH.eigenvectorBasis rfl i) =
        ((‖(hH.eigenvalues rfl i : 𝕜)‖ ^ 2 : ℝ) : 𝕜) • hH.eigenvectorBasis rfl i) ∧
    ∃ π : Fin (Module.finrank 𝕜 E) ≃ Fin (Module.finrank 𝕜 E),
      Antitone (fun k ↦ |hH.eigenvalues rfl (π k)|) ∧
      ∀ k : Fin (Module.finrank 𝕜 E), H.singularValues k = |hH.eigenvalues rfl (π k)| := by
  let v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E := hH.eigenvectorBasis rfl
  let lam : Fin (Module.finrank 𝕜 E) → ℝ := hH.eigenvalues rfl
  have hdiag : H = Matrix.toLin v.toBasis v.toBasis
      (Matrix.diagonal (RCLike.ofReal (K := 𝕜) ∘ lam)) := by
    have hm : LinearMap.toMatrix v.toBasis v.toBasis H =
        Matrix.diagonal (RCLike.ofReal (K := 𝕜) ∘ lam) :=
      hH.toMatrix_eigenvectorBasis rfl
    rw [← Matrix.toLin_toMatrix v.toBasis v.toBasis H, hm]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [LinearMap.comp_apply, hH.adjoint_eq, hH.apply_eigenvectorBasis rfl i, map_smul,
      hH.apply_eigenvectorBasis rfl i, smul_smul, ← sq, RCLike.norm_ofReal, sq_abs]
    norm_cast
  · let π : Equiv.Perm (Fin (Module.finrank 𝕜 E)) := Tuple.sortDesc fun i ↦ |lam i|
    have hanti : Antitone fun k ↦ |lam (π k)| := Tuple.antitone_sortDesc fun i ↦ |lam i|
    have hanti_norm : Antitone fun k ↦ ‖(RCLike.ofReal (K := 𝕜) ∘ lam) (π k)‖ := by
      simpa only [Function.comp_def, RCLike.norm_ofReal (K := 𝕜)] using hanti
    refine ⟨π, hanti, fun k ↦ ?_⟩
    conv_lhs => rw [hdiag]
    simpa only [Function.comp_def, RCLike.norm_ofReal (K := 𝕜)] using
      Matrix.singularValues_toLin_diagonal v (RCLike.ofReal (K := 𝕜) ∘ lam) π hanti_norm k

private lemma lowerSingularValue_add_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T M : E →L[𝕜] F) {r : ℕ} (hr : r < Module.finrank 𝕜 E) :
    (T + M).lowerSingularValue r ≤ T.lowerSingularValue r + ‖M‖ := by
  have hex : ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = r + 1 := by
    let b := Module.finBasis 𝕜 E
    let f : Fin (r + 1) → E := fun i ↦ b ⟨i, by omega⟩
    have hf : LinearIndependent 𝕜 f :=
      b.linearIndependent.comp (fun i : Fin (r + 1) ↦ (⟨i, by omega⟩ : Fin (Module.finrank 𝕜 E)))
        fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    exact ⟨Submodule.span 𝕜 (Set.range f), inferInstance,
      (finrank_span_eq_card hf).trans (Fintype.card_fin (r + 1))⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨c', V, hc', hclt, hV_fin, hV_dim, hbound⟩ :=
    T.exists_finrank_norm_le_of_lowerSingularValue_lt hex (lt_add_of_pos_right _ hε)
  have hle : (T + M).lowerSingularValue r ≤ c' + ‖M‖ := by
    refine (T + M).lowerSingularValue_le_of_exists (add_nonneg hc' (norm_nonneg M)) hV_fin hV_dim
      fun x hx ↦ ?_
    calc
      ‖(T + M) x‖ = ‖T x + M x‖ := rfl
      _ ≤ ‖T x‖ + ‖M x‖ := norm_add_le _ _
      _ ≤ c' * ‖x‖ + ‖M‖ * ‖x‖ := add_le_add (hbound x hx) (M.le_opNorm x)
      _ = (c' + ‖M‖) * ‖x‖ := by ring
  linarith

/-- Weyl stability of singular values under arbitrary additive perturbations (Sec. 1, L42 and
App. A.1, L240/L244): `|s_k(T + M) - s_k(T)| ≤ ‖M‖` for every `k < dim E`. -/
theorem singularValues_add_pert_abs_sub_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T M : E →L[𝕜] F) {k : ℕ} (hk : k < Module.finrank 𝕜 E) :
    |((T + M : E →L[𝕜] F) : E →ₗ[𝕜] F).singularValues k -
      (T : E →ₗ[𝕜] F).singularValues k| ≤ ‖M‖ := by
  let r : ℕ := Module.finrank 𝕜 E - 1 - k
  have hr : r < Module.finrank 𝕜 E := by omega
  have hidx : Module.finrank 𝕜 E - 1 - r = k := by omega
  have h1 := lowerSingularValue_add_le T M hr
  have h2 := lowerSingularValue_add_le (T + M) (-M) hr
  rw [add_neg_cancel_right, norm_neg] at h2
  rw [T.lowerSingularValue_finiteDim hr, (T + M).lowerSingularValue_finiteDim hr, hidx] at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end SingularValuesAndHermitian

end Papers.arxiv_2405_09728

end
end
