module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v2, https://arxiv.org/abs/2411.08295v2, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.AlternatingProjections
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Maximum Speed Limit of Projection Samplers

Formalization of Section 5 of Choi–Hird–Wang (`arXiv:2411.08295`), analyzing necessary and
sufficient conditions for projection samplers to achieve the stationary matrix $\Pi$ in finite
steps ($R_n = \Pi$) or in the limit ($R_\infty = \Pi$), together with a characterization and
spectral gap lower bound on the discrete uniform state space. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.08295».threePointP`, `Papers.«arxiv-2411.08295».threePointQ`,
  `Papers.«arxiv-2411.08295».permutedMixture_threePointP_eq_stationaryProj`,
  `Papers.«arxiv-2411.08295».half_mul_add_mul_threePoint_eq_stationaryProj`:
  Section 5.1 three-point example and exact spectra.
* `Papers.«arxiv-2411.08295».trace_eq_one_of_altProjSeq_eq_stationaryProj`,
  `Papers.«arxiv-2411.08295».trace_eq_one_of_altProjLimit_eq_stationaryProj`,
  `Papers.«arxiv-2411.08295».altProjSeq_ne_stationaryProj_of_pos_eigenvalues`:
  Corollary 5.1 (`cor:necessaryofRnPi`) and its positive-definite consequence.
* `Papers.«arxiv-2411.08295».exists_common_eigenvalue_of_mul_eq_mul`,
  `Papers.«arxiv-2411.08295».exists_common_eigenvalue_of_permutedMixture_eq_stationaryProj`:
  Sylvester common-eigenvalue criterion and Corollary 5.2.
* `Papers.«arxiv-2411.08295».transpositionQ`,
  `Papers.«arxiv-2411.08295».altProjLimit_transpositionQ_eq`,
  `Papers.«arxiv-2411.08295».altProjLimit_transpositionQ_eq_stationaryProj_iff`,
  `Papers.«arxiv-2411.08295».spectralGap_altProjLimit_transpositionQ`:
  Theorem 5.1 (`thm:characterizeRinfty`) and the exact spectral gap formula.
* `Papers.«arxiv-2411.08295».weightedFrobeniusNormSq_sub_stationaryProj_le_sub_one_iff`,
  `Papers.«arxiv-2411.08295».half_le_spectralGap_altProjLimit_transpositionQ`,
  `Papers.«arxiv-2411.08295».altProjLimit_transpositionQ_lazyMix_eq_stationaryProj`:
  Proposition 5.1 (`prop:spectralgaplow`), lazy-mixture tuning, and zero-trace case.

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 5.1 (lines 871–919): three-point example achieving $\overline{P}(Q) = \Pi$.
* Section 5.2, Corollary 5.1 (`cor:necessaryofRnPi`, lines 921–932): trace obstruction.
* Section 5.3, Corollary 5.2 (lines 939–955): Sylvester equation obstruction.
* Section 5.4, Theorem 5.1 (`thm:characterizeRinfty`, lines 957–1019) & Proposition 5.1
  (`prop:spectralgaplow`, lines 1022–1081): uniform-distribution limit characterization,
  spectral gap lower bound $1/2$, lazy-mixture modification, and zero-trace remark.
-/

public section

open scoped BigOperators Matrix Polynomial
open Finset Matrix ProbabilityTheory PaperLib.ProbabilityTheory

namespace Papers.arxiv_2411_08295

/-! ### 0. Shared Uniform-Distribution and Trace Helpers -/

section UniformHelpers

variable {S : Type*} [Fintype S]

/-- The uniform distribution on a nonempty finite state space has full support. -/
private theorem fullSupportProbDist_uniformDist [Nonempty S] :
    FullSupportProbDist (uniformDist S) := by
  rw [fullSupportProbDist_def]
  refine ⟨isProbDist_uniformDist S, fun x ↦ ?_⟩
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- For the uniform distribution on a nonempty finite state space, $\pi$-reversibility is
equivalent to matrix symmetry $P^\top = P$. -/
theorem isReversibleMeasure_uniformDist_iff_isSymm [Nonempty S] (P : Matrix S S ℝ) :
    IsReversibleMeasure P (uniformDist S) ↔ P.IsSymm := by
  have hne : ((Fintype.card S : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  constructor
  · intro hrev
    ext x y
    have h := hrev y x
    rw [uniformDist_apply, uniformDist_apply] at h
    rw [Matrix.transpose_apply]
    exact mul_left_cancel₀ hne h
  · intro hsymm x y
    rw [uniformDist_apply, uniformDist_apply, show P y x = P x y from by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm x) y]

/-- The trace of the stationary projection matrix $\Pi$ is $1$. -/
theorem trace_stationaryProj {π : S → ℝ} (hπ : IsProbDist π) :
    (stationaryProj π).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, stationaryProj_apply]
  exact hπ.sum_eq_one

/-- For a reversible stochastic matrix $P \in \mathcal{L}(\pi)$, the trace equals
$1 + \sum_j \lambda_j(P)$ over the mean-zero eigenvalues. -/
theorem trace_eq_one_add_sum_meanZeroEigenvalues [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : FullSupportProbDist π) :
    P.trace = 1 + ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
      meanZeroEigenvalues hP hrev hπ.pos j := by
  have _ : Nonempty S := hπ.isProbDist.nonempty
  set lam := meanZeroEigenvalues hP hrev hπ.pos
  have hcp := charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos
  have hdeg : P.charpoly.natDegree = Fintype.card S := Matrix.charpoly_natDegree_eq_dim P
  have hcard_ne : Fintype.card S ≠ 0 := Fintype.card_ne_zero
  have hnext_lhs : P.charpoly.nextCoeff = -P.trace := by
    rw [Polynomial.nextCoeff, hdeg, ite_eq_right_iff.mpr (fun h ↦ absurd h hcard_ne),
      Matrix.trace_eq_neg_charpoly_coeff, neg_neg]
  have hmonic_prod : (∏ j, (Polynomial.X - Polynomial.C (lam j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)
  have hnext_rhs : P.charpoly.nextCoeff = -(1 + ∑ j, lam j) := by
    rw [hcp, Polynomial.Monic.nextCoeff_mul (Polynomial.monic_X_sub_C (1 : ℝ)) hmonic_prod,
      Polynomial.Monic.nextCoeff_prod _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)]
    simp only [Polynomial.nextCoeff_X_sub_C, Finset.sum_neg_distrib]
    ring
  linarith

end UniformHelpers

/-! ### 1. Section 5.1: Three-Point Example Achieving $\overline{P}(Q) = \Pi$ -/

section ThreePointExample

/-- The three-point transition matrix $P$ of Section 5.1. -/
noncomputable def threePointP : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / 2, 1 / 3, 1 / 6], ![1 / 3, 1 / 6, 1 / 2], ![1 / 6, 1 / 2, 1 / 3]]

lemma threePointP_def :
    threePointP = ![![1 / 2, 1 / 3, 1 / 6], ![1 / 3, 1 / 6, 1 / 2], ![1 / 6, 1 / 2, 1 / 3]] := by
  rfl

/-- The three-point involution transition matrix $Q$ of Section 5.1 (swapping states $0$
and $1$). -/
noncomputable def threePointQ : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

lemma threePointQ_def :
    threePointQ = ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] := by
  rfl

theorem isStochasticMatrix_threePointP : IsStochasticMatrix threePointP := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [threePointP_def]
  · fin_cases x <;> norm_num [threePointP_def, Fin.sum_univ_three]

theorem isReversibleMeasure_threePointP :
    IsReversibleMeasure threePointP (uniformDist (Fin 3)) := by
  rw [isReversibleMeasure_uniformDist_iff_isSymm]
  ext x y
  rw [Matrix.transpose_apply]
  fin_cases x <;> fin_cases y <;> norm_num [threePointP_def]

theorem isStochasticMatrix_threePointQ : IsStochasticMatrix threePointQ := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [threePointQ_def]
  · fin_cases x <;> norm_num [threePointQ_def, Fin.sum_univ_three]

theorem isIsometricInvolution_threePointQ :
    IsIsometricInvolution (uniformDist (Fin 3)) threePointQ := by
  rw [isIsometricInvolution_iff]
  refine ⟨?_, ?_⟩
  · ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases x <;> fin_cases y <;> norm_num [threePointQ_def, Fin.sum_univ_three]
  · rw [← isReversibleMeasure_iff_weightedAdjoint_eq
      (fullSupportProbDist_uniformDist (S := Fin 3)).pos,
      isReversibleMeasure_uniformDist_iff_isSymm]
    ext x y
    rw [Matrix.transpose_apply]
    fin_cases x <;> fin_cases y <;> norm_num [threePointQ_def]

theorem threePointP_trace : threePointP.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  norm_num [threePointP_def]

theorem threePointQ_mul_threePointP :
    threePointQ * threePointP =
      ![![1 / 3, 1 / 6, 1 / 2], ![1 / 2, 1 / 3, 1 / 6], ![1 / 6, 1 / 2, 1 / 3]] := by
  ext x y
  rw [Matrix.mul_apply]
  fin_cases x <;> fin_cases y <;>
    norm_num [threePointP_def, threePointQ_def, Fin.sum_univ_three]

theorem threePointP_mul_threePointQ :
    threePointP * threePointQ =
      ![![1 / 3, 1 / 2, 1 / 6], ![1 / 6, 1 / 3, 1 / 2], ![1 / 2, 1 / 6, 1 / 3]] := by
  ext x y
  rw [Matrix.mul_apply]
  fin_cases x <;> fin_cases y <;>
    norm_num [threePointP_def, threePointQ_def, Fin.sum_univ_three]

theorem threePointQ_mul_threePointP_mul_threePointQ :
    threePointQ * threePointP * threePointQ =
      ![![1 / 6, 1 / 3, 1 / 2], ![1 / 3, 1 / 2, 1 / 6], ![1 / 2, 1 / 6, 1 / 3]] := by
  ext x y
  rw [Matrix.mul_apply, threePointQ_mul_threePointP]
  fin_cases x <;> fin_cases y <;> norm_num [threePointQ_def, Fin.sum_univ_three]

theorem permutedMixture_threePointP_eq_stationaryProj :
    permutedMixture (uniformDist (Fin 3)) threePointQ threePointP =
      stationaryProj (uniformDist (Fin 3)) := by
  ext x y
  rw [permutedMixture_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    (isReversibleMeasure_iff_weightedAdjoint_eq
      (fullSupportProbDist_uniformDist (S := Fin 3)).pos threePointP).mp
      isReversibleMeasure_threePointP,
    threePointQ_mul_threePointP_mul_threePointQ, stationaryProj_apply, uniformDist_apply,
    Fintype.card_fin]
  fin_cases x <;> fin_cases y <;> norm_num [threePointP_def]

theorem half_mul_add_mul_threePoint_eq_stationaryProj :
    (1 / 2 : ℝ) • (threePointP * threePointQ + threePointQ * threePointP) =
      stationaryProj (uniformDist (Fin 3)) := by
  ext x y
  rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, threePointP_mul_threePointQ,
    threePointQ_mul_threePointP, stationaryProj_apply, uniformDist_apply, Fintype.card_fin]
  fin_cases x <;> fin_cases y <;> norm_num

/-- Helper: characteristic polynomial of a $3 \times 3$ matrix over a commutative ring via
`Matrix.det_fin_three`. -/
private lemma charpoly_fin_three_eq {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) *
        (Polynomial.X - Polynomial.C (M 2 2)) -
      (Polynomial.X - Polynomial.C (M 0 0)) * Polynomial.C (M 1 2) * Polynomial.C (M 2 1) -
      Polynomial.C (M 0 1) * Polynomial.C (M 1 0) * (Polynomial.X - Polynomial.C (M 2 2)) -
      Polynomial.C (M 0 1) * Polynomial.C (M 1 2) * Polynomial.C (M 2 0) -
      Polynomial.C (M 0 2) * Polynomial.C (M 1 0) * Polynomial.C (M 2 1) -
      Polynomial.C (M 0 2) * (Polynomial.X - Polynomial.C (M 1 1)) * Polynomial.C (M 2 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- Exact characteristic polynomial of `threePointP`:
$(X - 1)(X - \frac{1}{2\sqrt{3}})(X + \frac{1}{2\sqrt{3}})$. -/
theorem charpoly_threePointP :
    threePointP.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
      (Polynomial.X - Polynomial.C (1 / (2 * √3))) *
      (Polynomial.X + Polynomial.C (1 / (2 * √3))) := by
  rw [charpoly_fin_three_eq]
  have hsq : Polynomial.C (1 / (2 * √3 : ℝ)) * Polynomial.C (1 / (2 * √3 : ℝ)) =
      Polynomial.C (1 / 12 : ℝ) := by
    rw [← map_mul]; congr 1
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  have h1 : (Polynomial.X - Polynomial.C (1 : ℝ)) *
      (Polynomial.X - Polynomial.C (1 / (2 * √3))) *
      (Polynomial.X + Polynomial.C (1 / (2 * √3))) =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
        (Polynomial.X ^ 2 - Polynomial.C (1 / 12 : ℝ)) := by
    linear_combination -(Polynomial.X - Polynomial.C (1 : ℝ)) * hsq
  rw [h1]
  simp only [threePointP_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-- Eigenvalues of `threePointP` are $\{1, \pm \frac{1}{2\sqrt{3}}\}$. -/
theorem isRoot_charpoly_threePointP_iff (r : ℝ) :
    threePointP.charpoly.IsRoot r ↔
      r = 1 ∨ r = 1 / (2 * √3) ∨ r = -(1 / (2 * √3)) := by
  rw [Polynomial.IsRoot.def, charpoly_threePointP]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> [exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr rfl);
      exact Or.inr (by ring)]

/-- Exact characteristic polynomial of `threePointQ`: $(X - 1)^2 (X + 1)$. -/
theorem charpoly_threePointQ :
    threePointQ.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 * (Polynomial.X + Polynomial.C (1 : ℝ)) := by
  rw [charpoly_fin_three_eq]
  simp only [threePointQ_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Exact real characteristic polynomial of `threePointQ * threePointP`:
$(X - 1)(X^2 + \frac{1}{12})$. -/
theorem charpoly_threePointQ_mul_threePointP :
    (threePointQ * threePointP).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X ^ 2 + Polynomial.C (1 / 12 : ℝ)) := by
  rw [charpoly_fin_three_eq, threePointQ_mul_threePointP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Exact characteristic polynomial of `threePointQ * threePointP` over $\mathbb{C}$:
$(X - 1)(X - \frac{\sqrt{3}}{6} i)(X + \frac{\sqrt{3}}{6} i)$. -/
theorem charpoly_threePointQ_mul_threePointP_complex :
    ((threePointQ * threePointP).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
      (Polynomial.X - Polynomial.C ((√3 / 6 : ℝ) * Complex.I)) *
      (Polynomial.X + Polynomial.C ((√3 / 6 : ℝ) * Complex.I)) := by
  have hmap : ((threePointQ * threePointP).map Complex.ofReal).charpoly =
      (threePointQ * threePointP).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (threePointQ * threePointP) Complex.ofRealHom
  have hsq : (((√3 / 6 : ℝ) : ℂ) * Complex.I) ^ 2 = -(1 / 12 : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hmap, charpoly_threePointQ_mul_threePointP]
  apply Polynomial.funext
  intro z
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Complex.ofRealHom_eq_coe]
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have h12 : ((1 / 12 : ℝ) : ℂ) = 1 / 12 := by norm_num
  rw [h1, h12]
  linear_combination (z - 1) * hsq

/-- Exact characteristic polynomial of `threePointP * threePointQ` over $\mathbb{C}$. -/
theorem charpoly_threePointP_mul_threePointQ_complex :
    ((threePointP * threePointQ).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
      (Polynomial.X - Polynomial.C ((√3 / 6 : ℝ) * Complex.I)) *
      (Polynomial.X + Polynomial.C ((√3 / 6 : ℝ) * Complex.I)) := by
  have h1 : ((threePointP * threePointQ).map Complex.ofReal).charpoly =
      (threePointP * threePointQ).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (threePointP * threePointQ) Complex.ofRealHom
  have h2 : ((threePointQ * threePointP).map Complex.ofReal).charpoly =
      (threePointQ * threePointP).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (threePointQ * threePointP) Complex.ofRealHom
  rw [h1, Matrix.charpoly_mul_comm, ← h2, charpoly_threePointQ_mul_threePointP_complex]

/-- Exact characteristic polynomial of `threePointQ * threePointP * threePointQ`. -/
theorem charpoly_threePointQ_mul_threePointP_mul_threePointQ :
    (threePointQ * threePointP * threePointQ).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
      (Polynomial.X - Polynomial.C (1 / (2 * √3))) *
      (Polynomial.X + Polynomial.C (1 / (2 * √3))) := by
  rw [charpoly_conj_eq isIsometricInvolution_threePointQ.mul_self, charpoly_threePointP]

/-- Exact characteristic polynomial of `stationaryProj (uniformDist (Fin 3))`: $(X - 1) X^2$. -/
theorem charpoly_stationaryProj_fin_three :
    (stationaryProj (uniformDist (Fin 3))).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X ^ 2 := by
  rw [charpoly_fin_three_eq]
  simp only [stationaryProj_apply, uniformDist_apply, Fintype.card_fin]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  norm_num
  ring

end ThreePointExample

/-! ### 2. Section 5.2: Corollary 5.1 (Trace Necessary Condition) -/

section Corollary51

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Corollary 5.1 (`cor:necessaryofRnPi`), finite-step case: if $R_n = \Pi$ for some $n \in
\mathbb{N}$, then $\mathrm{Tr}(P) = 1$. -/
theorem trace_eq_one_of_altProjSeq_eq_stationaryProj {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    {n : ℕ} (hRn : altProjSeq π hm Qs P n = stationaryProj π) :
    P.trace = 1 := by
  rw [← trace_altProjSeq hm hπ hQ n, hRn, trace_stationaryProj hπ.isProbDist]

/-- Corollary 5.1 (`cor:necessaryofRnPi`), limit case: for $P \in \mathcal{L}(\pi)$, if
$R_\infty = \Pi$, then $\mathrm{Tr}(P) = 1$. -/
theorem trace_eq_one_of_altProjLimit_eq_stationaryProj {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hLim : altProjLimit π hm Qs P = stationaryProj π) :
    P.trace = 1 := by
  rw [← trace_altProjLimit hm hπ hP hrev hQ hQst, hLim, trace_stationaryProj hπ.isProbDist]

/-- Positive-definite reversible chains on a nontrivial state space satisfy $\mathrm{Tr}(P) > 1$. -/
theorem one_lt_trace_of_pos_eigenvalues [Nontrivial S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hpos : ∀ j, 0 < meanZeroEigenvalues hP hrev hπ.pos j) :
    1 < P.trace := by
  rw [trace_eq_one_add_sum_meanZeroEigenvalues hP hrev hπ]
  have hsum : 0 < ∑ j, meanZeroEigenvalues hP hrev hπ.pos j :=
    Finset.sum_pos (fun j _ ↦ hpos j) (meanZeroFin_nonempty hπ.isProbDist)
  linarith

/-- Consequence of Corollary 5.1: if $P \in \mathcal{L}(\pi)$ is positive-definite on a nontrivial
state space, then $R_n \ne \Pi$ for all $n \in \mathbb{N}$. -/
theorem altProjSeq_ne_stationaryProj_of_pos_eigenvalues [Nontrivial S] {π : S → ℝ} {m : ℕ}
    (hm : 0 < m) {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hpos : ∀ j, 0 < meanZeroEigenvalues hP hrev hπ.pos j)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k)) (n : ℕ) :
    altProjSeq π hm Qs P n ≠ stationaryProj π := fun h ↦
  (one_lt_trace_of_pos_eigenvalues hπ hP hrev hpos).ne'
    (trace_eq_one_of_altProjSeq_eq_stationaryProj hm hπ hQ h)

/-- Consequence of Corollary 5.1: if $P \in \mathcal{L}(\pi)$ is positive-definite on a nontrivial
state space, then $R_\infty \ne \Pi$. -/
theorem altProjLimit_ne_stationaryProj_of_pos_eigenvalues [Nontrivial S] {π : S → ℝ} {m : ℕ}
    (hm : 0 < m) {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hpos : ∀ j, 0 < meanZeroEigenvalues hP hrev hπ.pos j)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    altProjLimit π hm Qs P ≠ stationaryProj π := fun h ↦
  (one_lt_trace_of_pos_eigenvalues hπ hP hrev hpos).ne'
    (trace_eq_one_of_altProjLimit_eq_stationaryProj hm hπ hP hrev hQ hQst h)

end Corollary51

/-! ### 3. Section 5.3: Corollary 5.2 via Sylvester's Equation -/

section Corollary52

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma pow_mul_eq_mul_pow_of_mul_eq {A B X : Matrix S S ℂ}
    (hAX : A * X = X * B) (k : ℕ) : A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAX, Matrix.mul_assoc]

private lemma aeval_mul_eq_mul_aeval_of_mul_eq {A B X : Matrix S S ℂ}
    (hAX : A * X = X * B) (p : ℂ[X]) :
    Polynomial.aeval A p * X = X * Polynomial.aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul]
    rw [pow_mul_eq_mul_pow_of_mul_eq hAX k]

private lemma isUnit_list_prod {R : Type*} [Monoid R] {l : List R}
    (hl : ∀ a ∈ l, IsUnit a) : IsUnit l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact (hl a List.mem_cons_self).mul (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))

/-- Sylvester common-eigenvalue lemma over $\mathbb{C}$: if $A X = X B$ has a nonzero solution
$X \ne 0$, then $A$ and $B$ share a complex eigenvalue. -/
theorem exists_common_eigenvalue_of_mul_eq_mul {A B X : Matrix S S ℂ}
    (hX : X ≠ 0) (hAX : A * X = X * B) :
    ∃ μ : ℂ, A.charpoly.IsRoot μ ∧ B.charpoly.IsRoot μ := by
  have haeval : Polynomial.aeval A B.charpoly * X = 0 := by
    rw [aeval_mul_eq_mul_aeval_of_mul_eq hAX B.charpoly, Matrix.aeval_self_charpoly,
      Matrix.mul_zero]
  have hsplits : B.charpoly.Splits := by
    simpa [Polynomial.map_id] using IsAlgClosed.splits_domain (f := RingHom.id ℂ) B.charpoly
  have hprod : B.charpoly = (B.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod :=
    hsplits.eq_prod_roots_of_monic B.charpoly_monic
  obtain ⟨L, hL⟩ := Quot.exists_rep B.charpoly.roots
  have hL_prod : B.charpoly = (L.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    rw [hprod, ← hL]; rfl
  have haeval_prod : Polynomial.aeval A B.charpoly =
      (L.map fun μ ↦ A - μ • (1 : Matrix S S ℂ)).prod := by
    rw [hL_prod, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun μ _ ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one]
  by_contra hnone
  push Not at hnone
  have hunit_each : ∀ M ∈ L.map (fun μ ↦ A - μ • (1 : Matrix S S ℂ)), IsUnit M := by
    rintro M hM
    obtain ⟨μ, hμL, rfl⟩ := List.mem_map.mp hM
    have hμB : B.charpoly.IsRoot μ := by
      have hmem : μ ∈ B.charpoly.roots := by rw [← hL]; exact hμL
      exact (Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hmem
    have hμA : A.charpoly.eval μ ≠ 0 := fun hA ↦ hnone μ hA hμB
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (A - μ • (1 : Matrix S S ℂ)).det =
        (-1 : ℂ) ^ Fintype.card S * A.charpoly.eval μ := by
      rw [Matrix.eval_charpoly, show A - μ • (1 : Matrix S S ℂ) = -(Matrix.scalar S μ - A) by
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> ring, Matrix.det_neg]
    rw [hdet]
    exact ((isUnit_neg_one.pow _).mul (Ne.isUnit hμA))
  have hunit : IsUnit (Polynomial.aeval A B.charpoly) := by
    rw [haeval_prod]
    exact isUnit_list_prod hunit_each
  obtain ⟨u, hu⟩ := hunit
  have hX0 : X = 0 := by
    have := congrArg (fun M ↦ (u⁻¹ : (Matrix S S ℂ)ˣ).val * M) haeval
    simpa [← hu, ← Matrix.mul_assoc] using this
  exact hX hX0

/-- On a nontrivial state space, an isometric involution transition matrix $Q$ cannot equal the
full-support stationary projection $\Pi$. -/
theorem isIsometricInvolution_ne_stationaryProj [Nontrivial S] {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    Q ≠ stationaryProj π := by
  intro hEq
  obtain ⟨ψ, _, rfl⟩ := (isIsometricInvolution_and_stochastic_iff_permMatrix hπ Q).mp ⟨hQ, hQst⟩
  obtain ⟨x⟩ : Nonempty S := hπ.isProbDist.nonempty
  obtain ⟨y, hy⟩ := exists_ne (ψ x)
  have h := congrFun (congrFun hEq x) y
  rw [permMatrix_apply_eq, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hy), stationaryProj_apply] at h
  exact (hπ.pos y).ne h

/-- Corollary 5.2: on a nontrivial state space, if $P \in \mathcal{S}(\pi)$ and
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ satisfy $\overline{P}(Q) = \Pi$, then $P$ and $-P^*$
share at least one complex eigenvalue. -/
theorem exists_common_eigenvalue_of_permutedMixture_eq_stationaryProj [Nontrivial S]
    {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hMix : permutedMixture π Q P = stationaryProj π) :
    ∃ μ : ℂ, (P.map Complex.ofReal).charpoly.IsRoot μ ∧
      (-(weightedAdjoint π P).map Complex.ofReal).charpoly.IsRoot μ := by
  have hQstat : IsStationaryMeasure Q π :=
    (isReversibleMeasure_of_isIsometricInvolution hπ hQ).isStationaryMeasure hQst
  have hPQ_add : P * Q + Q * weightedAdjoint π P = (2 : ℝ) • stationaryProj π := by
    have h1 : P + Q * weightedAdjoint π P * Q = (2 : ℝ) • stationaryProj π := by
      have h2 := congrArg (fun M : Matrix S S ℝ ↦ (2 : ℝ) • M) hMix
      rw [permutedMixture_def, smul_smul] at h2
      simpa using h2
    have hPiQ : stationaryProj π * Q = stationaryProj π := by
      ext x y
      simp only [Matrix.mul_apply, stationaryProj_apply]
      rw [isStationaryMeasure_iff] at hQstat
      simpa [Matrix.vecMul, dotProduct] using congrFun hQstat y
    have h3 := congrArg (fun M : Matrix S S ℝ ↦ M * Q) h1
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hQ.mul_self, Matrix.mul_one,
      hPiQ] at h3
    exact h3
  have hPPi : P * stationaryProj π = stationaryProj π := by
    ext x y
    simp only [Matrix.mul_apply, stationaryProj_apply, ← sum_mul, hP.row_sum x, one_mul]
  have hPiPstar : stationaryProj π * weightedAdjoint π P = stationaryProj π := by
    ext x y
    simp only [Matrix.mul_apply, stationaryProj_apply, weightedAdjoint_apply]
    have hterm : ∀ z : S, π z * (π y / π z * P y z) = π y * P y z := fun z ↦ by
      field_simp [hπ.ne_zero z]
    simp_rw [hterm, ← mul_sum, hP.row_sum y, mul_one]
  have hsylv_real : P * (Q - stationaryProj π) =
      (Q - stationaryProj π) * (-weightedAdjoint π P) := by
    rw [Matrix.mul_sub, hPPi, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_neg, hPiPstar]
    have h4 : P * Q - stationaryProj π = stationaryProj π - Q * weightedAdjoint π P := by
      ext x y
      have hxy := congrFun (congrFun hPQ_add x) y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at hxy ⊢
      linarith
    rw [h4]
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hX_ne : (Q - stationaryProj π).map Complex.ofReal ≠ 0 := by
    intro h0
    apply isIsometricInvolution_ne_stationaryProj hπ hQ hQst
    apply sub_eq_zero.mp
    ext x y
    have hxy := congrFun (congrFun h0 x) y
    exact Complex.ofReal_injective (by simpa [Matrix.map_apply] using hxy)
  have hsylv_C : P.map Complex.ofReal * (Q - stationaryProj π).map Complex.ofReal =
      (Q - stationaryProj π).map Complex.ofReal * (-(weightedAdjoint π P).map Complex.ofReal) := by
    have hmul : ∀ A B : Matrix S S ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B ↦ by
      ext x y
      simp [Matrix.map_apply, Matrix.mul_apply]
    rw [← hmul, hsylv_real, hmul]
    congr 1
    ext x y
    simp [Matrix.map_apply]
  exact exists_common_eigenvalue_of_mul_eq_mul hX_ne hsylv_C

private lemma isRoot_charpoly_neg_iff {A : Matrix S S ℂ} (μ : ℂ) :
    (-A).charpoly.IsRoot μ ↔ A.charpoly.IsRoot (-μ) := by
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.eval_charpoly]
  have h : Matrix.scalar S μ - (-A) = -(Matrix.scalar S (-μ) - A) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [h, Matrix.det_neg, mul_eq_zero]
  simp

/-- For a reversible stochastic matrix $P \in \mathcal{L}(\pi)$, if $P$ and $-P$ share no real
eigenvalue (i.e., $p_P(r) = 0 \implies p_P(-r) \ne 0$), then $\overline{P}(Q) \ne \Pi$. -/
theorem permutedMixture_ne_stationaryProj_of_no_neg_root [Nontrivial S]
    {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hno : ∀ r : ℝ, P.charpoly.IsRoot r → ¬ P.charpoly.IsRoot (-r)) :
    permutedMixture π Q P ≠ stationaryProj π := by
  intro hMix
  obtain ⟨μ, hμ1, hμ2⟩ :=
    exists_common_eigenvalue_of_permutedMixture_eq_stationaryProj hπ hP hQ hQst hMix
  rw [(isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos P).mp hrev,
    isRoot_charpoly_neg_iff] at hμ2
  have hcp := charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos
  have hmap : (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map P Complex.ofRealHom
  have hreal : ∀ z : ℂ, (P.map Complex.ofReal).charpoly.IsRoot z →
      ∃ r : ℝ, z = (r : ℂ) ∧ P.charpoly.IsRoot r := by
    intro z hz
    rw [Polynomial.IsRoot.def, hmap, hcp, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod] at hz
    rcases mul_eq_zero.mp hz with h1 | hprod
    · refine ⟨1, sub_eq_zero.mp (by simpa using h1), ?_⟩
      rw [Polynomial.IsRoot.def, hcp]; simp
    · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      refine ⟨meanZeroEigenvalues hP hrev hπ.pos j, by simpa using hj, ?_⟩
      rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ j) (by simp))
  obtain ⟨r, rfl, hr1⟩ := hreal μ hμ1
  obtain ⟨r', hr', hr2⟩ := hreal (-↑r) hμ2
  have hr'_eq : r' = -r := Complex.ofReal_injective (by simpa using hr'.symm)
  rw [hr'_eq] at hr2
  exact hno r hr1 hr2

/-- Consequence of Corollary 5.2: if $P \in \mathcal{L}(\pi)$ is positive-definite on a nontrivial
state space, then $\overline{P}(Q) \ne \Pi$. -/
theorem permutedMixture_ne_stationaryProj_of_pos_eigenvalues [Nontrivial S]
    {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hpos : ∀ j, 0 < meanZeroEigenvalues hP hrev hπ.pos j) :
    permutedMixture π Q P ≠ stationaryProj π := by
  refine permutedMixture_ne_stationaryProj_of_no_neg_root hπ hP hrev hQ hQst fun r hr1 hr2 ↦ ?_
  have hroot_pos : ∀ t : ℝ, P.charpoly.IsRoot t → 0 < t := by
    intro t ht
    rw [Polynomial.IsRoot.def,
      charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at ht
    rcases mul_eq_zero.mp ht with h1 | hprod
    · linarith [sub_eq_zero.mp h1]
    · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      rw [hj]; exact hpos j
  linarith [hroot_pos r hr1, hroot_pos (-r) hr2]

/-- Consequence of Corollary 5.2 (repaired with nonsingularity): if $P \in \mathcal{L}(\pi)$ has
all eigenvalues nonzero and pairwise distinct in absolute value, then $\overline{P}(Q) \ne \Pi$. -/
theorem permutedMixture_ne_stationaryProj_of_nonsingular_distinct_abs [Nontrivial S]
    {π : S → ℝ} {P Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q)
    (hnz : ∀ j, meanZeroEigenvalues hP hrev hπ.pos j ≠ 0)
    (hne1 : ∀ j, |meanZeroEigenvalues hP hrev hπ.pos j| ≠ 1)
    (hinj : Function.Injective (fun j ↦ |meanZeroEigenvalues hP hrev hπ.pos j|)) :
    permutedMixture π Q P ≠ stationaryProj π := by
  refine permutedMixture_ne_stationaryProj_of_no_neg_root hπ hP hrev hQ hQst fun r hr1 hr2 ↦ ?_
  have hroot : ∀ t : ℝ, P.charpoly.IsRoot t →
      t = 1 ∨ ∃ j, t = meanZeroEigenvalues hP hrev hπ.pos j := by
    intro t ht
    rw [Polynomial.IsRoot.def,
      charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ.isProbDist hπ.pos,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at ht
    rcases mul_eq_zero.mp ht with h1 | hprod
    · exact Or.inl (sub_eq_zero.mp h1)
    · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      exact Or.inr ⟨j, hj⟩
  rcases hroot r hr1 with rfl | ⟨j₁, rfl⟩ <;> rcases hroot (-_) hr2 with h1 | ⟨j₂, h2⟩
  · linarith
  · exact hne1 j₂ (by rw [← h2]; norm_num)
  · exact hne1 j₁ (by rw [show meanZeroEigenvalues hP hrev hπ.pos j₁ = -1 by linarith]; norm_num)
  · have heq : j₁ = j₂ := hinj (by dsimp only; rw [← h2, abs_neg])
    rw [heq] at h2
    exact hnz j₂ (by linarith)

/-- Counterexample to the literal distinct-eigenvalue-moduli remark in Section 5.3
(`main_May2025_black.tex:955`): on `Fin 2` with uniform $\pi$, $P = \Pi$ has characteristic
polynomial $(X - 1) X$ (eigenvalues $\{1, 0\}$ with pairwise distinct absolute values) yet
$\overline{P}(Q) = \Pi$ for $Q = Q_{(0\,1)}$. -/
theorem not_permutedMixture_ne_stationaryProj_of_distinct_abs :
    ∃ (π : Fin 2 → ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ),
      FullSupportProbDist π ∧
      IsStochasticMatrix P ∧
      IsReversibleMeasure P π ∧
      IsIsometricInvolution π Q ∧
      IsStochasticMatrix Q ∧
      P.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X ∧
      (∀ r₁ r₂ : ℝ, P.charpoly.IsRoot r₁ → P.charpoly.IsRoot r₂ →
        |r₁| = |r₂| → r₁ = r₂) ∧
      permutedMixture π Q P = stationaryProj π := by
  let π : Fin 2 → ℝ := uniformDist (Fin 2)
  let P : Matrix (Fin 2) (Fin 2) ℝ := stationaryProj π
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ
  have hπ : FullSupportProbDist π := fullSupportProbDist_uniformDist
  have hQboth : IsIsometricInvolution π Q ∧ IsStochasticMatrix Q := by
    rw [isIsometricInvolution_and_stochastic_iff_permMatrix hπ Q]
    exact ⟨Equiv.swap 0 1,
      (isEquiProbInvolution_iff _ _).mpr ⟨fun x ↦ Equiv.swap_apply_self 0 1 x, fun _ ↦ rfl⟩,
      rfl⟩
  have hP_piq := isPiQSelfAdjoint_stationaryProj hπ hQboth.1 hQboth.2
  obtain ⟨hPst, _, hPadj⟩ := (isPiQSelfAdjoint_iff π Q P).mp hP_piq
  have hPrev : IsReversibleMeasure P π := by
    rw [isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos]
    exact weightedAdjoint_stationaryProj hπ.ne_zero
  have hcp : P.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, P, stationaryProj_apply, π, uniformDist_apply, Fintype.card_fin]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    norm_num; ring
  have hroots : ∀ r : ℝ, P.charpoly.IsRoot r → r = 1 ∨ r = 0 := by
    intro r hr
    rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    exact hr
  have hdist : ∀ r₁ r₂ : ℝ, P.charpoly.IsRoot r₁ → P.charpoly.IsRoot r₂ →
      |r₁| = |r₂| → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 habs
    rcases hroots r₁ h1 with rfl | rfl <;> rcases hroots r₂ h2 with rfl | rfl <;>
      first | rfl | norm_num at habs
  have hmix : permutedMixture π Q P = stationaryProj π := by
    rw [permutedMixture_def, hPadj, conj_conj_eq hQboth.1.mul_self]
    ext x y; simp [P]; ring
  exact ⟨π, P, Q, hπ, hPst, hPrev, hQboth.1, hQboth.2, hcp, hdist, hmix⟩

end Corollary52

/-! ### 4. Section 5.4: Theorem 5.1, Spectral Gap Formula, and Proposition 5.1 -/

section UniformTranspositions

/-- Permutation matrix $Q_{1, j+2}$ on `Fin n` induced by swapping state `0` with state `j + 1`
for `j : Fin (n - 1)`. -/
def transpositionQ (n : ℕ) (j : Fin (n - 1)) : Matrix (Fin n) (Fin n) ℝ :=
  (Equiv.swap (⟨0, have := j.isLt; by omega⟩ : Fin n)
    ⟨j.1 + 1, have := j.isLt; by omega⟩).permMatrix ℝ

lemma transpositionQ_def (n : ℕ) (j : Fin (n - 1)) :
    transpositionQ n j =
      (Equiv.swap (⟨0, have := j.isLt; by omega⟩ : Fin n)
        ⟨j.1 + 1, have := j.isLt; by omega⟩).permMatrix ℝ := by
  rfl

theorem transpositionQ_isStochasticMatrix (n : ℕ) (j : Fin (n - 1)) :
    IsStochasticMatrix (transpositionQ n j) := by
  rw [transpositionQ_def]
  exact isStochasticMatrix_permMatrix _

theorem transpositionQ_isIsometricInvolution (n : ℕ) (j : Fin (n - 1)) :
    IsIsometricInvolution (uniformDist (Fin n)) (transpositionQ n j) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, have := j.isLt; by omega⟩⟩
  refine ((isIsometricInvolution_and_stochastic_iff_permMatrix
    (fullSupportProbDist_uniformDist (S := Fin n)) (transpositionQ n j)).mpr ?_).1
  refine ⟨Equiv.swap ⟨0, have := j.isLt; by omega⟩ ⟨j.1 + 1, have := j.isLt; by omega⟩,
    (isEquiProbInvolution_iff _ _).mpr
      ⟨fun x ↦ congrArg (fun e : Equiv.Perm (Fin n) ↦ e x) (Equiv.swap_swap _ _),
      fun x ↦ by simp [uniformDist_apply]⟩, transpositionQ_def n j⟩

/-- Entrywise characterization of matrices in `commonFrobSubspace (transpositionQ n)`: all diagonal
entries are equal and all off-diagonal entries are equal. -/
private lemma mem_commonFrobSubspace_transpositionQ_entries {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ commonFrobSubspace (transpositionQ n)) :
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    (∀ x : Fin n, M x x = M z0 z0) ∧
      (∀ x y : Fin n, x ≠ y → M x y = M z0 z1) := by
  intro z0 z1
  have hz0_val : z0.1 = 0 := rfl
  have hz1_val : z1.1 = 1 := rfl
  have hz10 : z1 ≠ z0 := fun h ↦ by
    have := congrArg Fin.val h
    omega
  have hinv : ∀ (j : Fin (n - 1)) (x y : Fin n),
      M x y = M (Equiv.swap z0 ⟨j.1 + 1, by omega⟩ x) (Equiv.swap z0 ⟨j.1 + 1, by omega⟩ y) := by
    intro j x y
    have hconj := (mem_commonFrobSubspace_iff (transpositionQ n) M).mp hM j
    have hxy := congrFun (congrFun hconj x) y
    rw [transpositionQ_def, Matrix.mul_assoc, permMatrix_mul_apply, mul_permMatrix_apply,
      Equiv.symm_swap] at hxy
    exact hxy
  have hdiag : ∀ x : Fin n, M x x = M z0 z0 := by
    intro x
    by_cases hx : x = z0
    · subst hx; rfl
    · have hx1 : 1 ≤ x.1 := by
        by_contra hlt; exact hx (Fin.ext (by omega))
      let j : Fin (n - 1) := ⟨x.1 - 1, by omega⟩
      have hj : (⟨j.1 + 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp [j]; omega)
      have h := hinv j z0 z0
      rw [hj, Equiv.swap_apply_left] at h
      exact h.symm
  have hrow0 : ∀ y : Fin n, y ≠ z0 → M z0 y = M z0 z1 := by
    intro y hy0
    by_cases hy1 : y = z1
    · subst hy1; rfl
    · have hy_ge : 1 ≤ y.1 := by
        by_contra hlt; exact hy0 (Fin.ext (by omega))
      let j : Fin (n - 1) := ⟨y.1 - 1, by omega⟩
      have hj : (⟨j.1 + 1, by omega⟩ : Fin n) = y := Fin.ext (by dsimp [j]; omega)
      have h1 : M z0 z1 = M y z1 := by
        have h := hinv j z0 z1
        rw [hj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz10 (Ne.symm hy1)] at h
        exact h
      have h2 : M y z1 = M y z0 := by
        have h := hinv ⟨0, by omega⟩ y z1
        have h0eq : (⟨(0 : ℕ) + 1, by omega⟩ : Fin n) = z1 := Fin.ext rfl
        rw [h0eq, Equiv.swap_apply_of_ne_of_ne hy0 hy1, Equiv.swap_apply_right] at h
        exact h
      have h3 : M y z0 = M z0 y := by
        have h := hinv j y z0
        rw [hj, Equiv.swap_apply_right, Equiv.swap_apply_left] at h
        exact h
      linarith
  refine ⟨hdiag, fun x y hxy ↦ ?_⟩
  by_cases hx0 : x = z0
  · subst hx0; exact hrow0 y hxy.symm
  · have hx_ge : 1 ≤ x.1 := by
      by_contra hlt; exact hx0 (Fin.ext (by omega))
    let j : Fin (n - 1) := ⟨x.1 - 1, by omega⟩
    have hj : (⟨j.1 + 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp [j]; omega)
    by_cases hy0 : y = z0
    · subst hy0
      have h := hinv j x z0
      rw [hj, Equiv.swap_apply_right, Equiv.swap_apply_left] at h
      rw [h, hrow0 x hx0]
    · have h := hinv j x y
      rw [hj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hxy.symm] at h
      rw [h, hrow0 y hy0]

/-- Theorem 5.1 (`thm:characterizeRinfty`), explicit entry and linear-combination formula:
on the uniform state space `Fin n` ($n \ge 2$) with $P = P^\top \in \mathcal{L}(\pi)$ and
transpositions $(Q_{1,j})_{j=2}^n$, the limit $R_\infty$ equals
$(n b) \Pi + (a - b) I$ with $a = \mathrm{Tr}(P)/n \in [0, 1]$ and
$b = (1 - a)/(n - 1) \in [0, 1]$ satisfying $n b + (a - b) = 1$. -/
theorem altProjLimit_transpositionQ_eq {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsStochasticMatrix P) (hsymm : P.IsSymm) :
    let π := uniformDist (Fin n)
    let L := altProjLimit π (by omega : 0 < n - 1) (transpositionQ n) P
    let a := P.trace / (n : ℝ)
    let b := (1 - a) / ((n : ℝ) - 1)
    a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
      (n : ℝ) * b + (a - b) = 1 ∧
      (∀ x : Fin n, L x x = a) ∧
      (∀ x y : Fin n, x ≠ y → L x y = b) ∧
      L = ((n : ℝ) * b) • stationaryProj π + (a - b) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set π := uniformDist (Fin n)
  set hm : 0 < n - 1 := by omega
  set L := altProjLimit π hm (transpositionQ n) P
  have hπ : FullSupportProbDist π := fullSupportProbDist_uniformDist
  have hrev : IsReversibleMeasure P π := (isReversibleMeasure_uniformDist_iff_isSymm P).mpr hsymm
  have hQ := transpositionQ_isIsometricInvolution n
  have hQst := transpositionQ_isStochasticMatrix n
  obtain ⟨hL_st, _, _, hL_frob⟩ := altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst
  obtain ⟨hdiag, hoff⟩ := mem_commonFrobSubspace_transpositionQ_entries hn hL_frob
  set z0 : Fin n := ⟨0, by omega⟩
  set z1 : Fin n := ⟨1, by omega⟩
  have hdiagL : ∀ x : Fin n, L x x = L z0 z0 := hdiag
  have hoffL : ∀ x y : Fin n, x ≠ y → L x y = L z0 z1 := hoff
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htr : L.trace = P.trace := trace_altProjLimit hm hπ hP hrev hQ hQst
  have ha_eq : L z0 z0 = P.trace / (n : ℝ) := by
    have hLtr : L.trace = (n : ℝ) * L z0 z0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_congr rfl fun x _ ↦ hdiagL x, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [← htr, hLtr, mul_div_cancel_left₀ _ hn_pos.ne']
  have hrow_sum : L z0 z0 + ((n : ℝ) - 1) * L z0 z1 = 1 := by
    have hs := hL_st.row_sum z0
    rw [← Finset.add_sum_erase _ _ (mem_univ z0)] at hs
    have hrest : ∑ y ∈ univ.erase z0, L z0 y = ((n : ℝ) - 1) * L z0 z1 := by
      rw [Finset.sum_congr rfl fun y hy ↦ hoffL z0 y (Ne.symm (mem_erase.mp hy).1),
        Finset.sum_const, Finset.card_erase_of_mem (mem_univ z0), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hb_eq : L z0 z1 = (1 - P.trace / (n : ℝ)) / ((n : ℝ) - 1) := by
    rw [← ha_eq]
    field_simp [hn1_pos.ne']
    linarith
  have hEntry_Icc : ∀ x y : Fin n, L x y ∈ Set.Icc (0 : ℝ) 1 := fun x y ↦
    ⟨hL_st.nonneg x y,
      (single_le_sum (fun z _ ↦ hL_st.nonneg x z) (mem_univ y)).trans_eq (hL_st.row_sum x)⟩
  set a := P.trace / (n : ℝ)
  set b := (1 - a) / ((n : ℝ) - 1)
  have hab_lin : (n : ℝ) * b + (a - b) = 1 := by
    dsimp only [b]; field_simp [hn1_pos.ne']; ring
  have hdiag' : ∀ x : Fin n, L x x = a := fun x ↦ (hdiagL x).trans ha_eq
  have hoff' : ∀ x y : Fin n, x ≠ y → L x y = b := fun x y hxy ↦ (hoffL x y hxy).trans hb_eq
  have hmat : L = ((n : ℝ) * b) • stationaryProj π + (a - b) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, stationaryProj_apply,
      uniformDist_apply, Fintype.card_fin, Matrix.one_apply, π]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hdiag' x]
      field_simp [hn_pos.ne']
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), hoff' x y hxy]
      field_simp [hn_pos.ne']
      ring
  refine ⟨?_, ?_, hab_lin, hdiag', hoff', hmat⟩
  · rw [← ha_eq]; exact hEntry_Icc z0 z0
  · change b ∈ Set.Icc (0 : ℝ) 1; rw [← hb_eq]; exact hEntry_Icc z0 z1

/-- Theorem 5.1 (`thm:characterizeRinfty`), necessary and sufficient condition:
$R_\infty = \Pi \iff \mathrm{Tr}(P) = 1$. -/
theorem altProjLimit_transpositionQ_eq_stationaryProj_iff {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) (hsymm : P.IsSymm) :
    altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1) (transpositionQ n) P =
      stationaryProj (uniformDist (Fin n)) ↔ P.trace = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hπ : FullSupportProbDist (uniformDist (Fin n)) := fullSupportProbDist_uniformDist
  have hrev : IsReversibleMeasure P (uniformDist (Fin n)) :=
    (isReversibleMeasure_uniformDist_iff_isSymm P).mpr hsymm
  constructor
  · exact trace_eq_one_of_altProjLimit_eq_stationaryProj (by omega) hπ hP hrev
      (transpositionQ_isIsometricInvolution n) (transpositionQ_isStochasticMatrix n)
  · intro htr
    obtain ⟨_, _, _, _, _, hmat⟩ := altProjLimit_transpositionQ_eq hn hP hsymm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hb_eq : (1 - P.trace / (n : ℝ)) / ((n : ℝ) - 1) = (n : ℝ)⁻¹ := by
      rw [htr]; field_simp [hn_pos.ne', hn1_pos.ne']
    have ha_eq : P.trace / (n : ℝ) = (n : ℝ)⁻¹ := by rw [htr, one_div]
    rw [hmat, hb_eq, ha_eq, sub_self, zero_smul, add_zero, mul_inv_cancel₀ hn_pos.ne', one_smul]

/-- Exact right spectral gap of $R_\infty$ in Theorem 5.1:
$\gamma(R_\infty) = n b = \frac{n - \mathrm{Tr}(P)}{n - 1}$. -/
theorem spectralGap_altProjLimit_transpositionQ {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) (hsymm : P.IsSymm) :
    let a := P.trace / (n : ℝ)
    let b := (1 - a) / ((n : ℝ) - 1)
    (altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1) (transpositionQ n) P).spectralGap =
      (n : ℝ) * b := by
  dsimp only
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  set π := uniformDist (Fin n)
  set hm : 0 < n - 1 := by omega
  set L := altProjLimit π hm (transpositionQ n) P
  set a := P.trace / (n : ℝ)
  set b := (1 - a) / ((n : ℝ) - 1)
  have hπ : FullSupportProbDist π := fullSupportProbDist_uniformDist
  have hrev : IsReversibleMeasure P π := (isReversibleMeasure_uniformDist_iff_isSymm P).mpr hsymm
  obtain ⟨hL_st, hL_rev, _, _⟩ := altProjLimit_mem_reversible_and_common hm hπ hP hrev
    (transpositionQ_isIsometricInvolution n) (transpositionQ_isStochasticMatrix n)
  obtain ⟨_, _, hab_lin, _, _, hmat⟩ := altProjLimit_transpositionQ_eq hn hP hsymm
  have hLmat : L = ((n : ℝ) * b) • stationaryProj π + (a - b) • 1 := hmat
  have hsym_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ, symmetrizedMarkov M π = M := fun M ↦ by
    ext x y
    simp only [symmetrizedMarkov_apply, uniformDist_apply, π]
    have hsq : √((Fintype.card (Fin n) : ℝ)⁻¹) ≠ 0 :=
      (Real.sqrt_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))).ne'
    field_simp [hsq]
  have heig_const : ∀ j, meanZeroEigenvalues hL_st hL_rev hπ.pos j = a - b := by
    intro j
    set u : EuclideanSpace ℝ (Fin n) :=
      (meanZeroEigenvectorBasis hL_st hL_rev hπ.pos j : EuclideanSpace ℝ (Fin n))
    have hu_mem : u ∈ meanZeroSubmodule π := (meanZeroEigenvectorBasis hL_st hL_rev hπ.pos j).2
    have hPiu : stationaryProj π *ᵥ ⇑u = 0 := by
      simpa [hsym_eq] using symmetrizedMarkov_stationaryProj_mulVec_meanZero hπ.pos hu_mem
    have hLu1 : L *ᵥ ⇑u = (a - b) • ⇑u := by
      rw [hLmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hPiu, smul_zero,
        zero_add, Matrix.one_mulVec]
    have hLu2 : L *ᵥ ⇑u = meanZeroEigenvalues hL_st hL_rev hπ.pos j • ⇑u := by
      simpa [hsym_eq] using mulVec_meanZeroEigenvectorBasis hL_st hL_rev hπ.pos j
    have hu_ne : (⇑u : Fin n → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖u‖ = 1 :=
        (meanZeroEigenvectorBasis hL_st hL_rev hπ.pos).orthonormal.norm_eq_one j
      have hu0 : u = 0 := by ext x; exact congrFun h0 x
      rw [hu0, norm_zero] at hnorm
      norm_num at hnorm
    exact smul_left_injective ℝ hu_ne (hLu2.symm.trans hLu1)
  have hlam2 : L.secondEigenvalue = a - b := by
    rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hL_st hL_rev hπ.isProbDist hπ.pos]
    simp_rw [heig_const]
    exact Finset.sup'_const (meanZeroFin_nonempty hπ.isProbDist) (a - b)
  rw [Matrix.spectralGap_def, hlam2]
  linarith

/-- For the uniform distribution on `Fin n` ($n \ge 1$), the $\pi$-weighted squared-Frobenius norm
coincides with the standard unweighted squared-Frobenius norm $\sum_{x,y} M(x, y)^2$. -/
theorem weightedFrobeniusNormSq_uniformDist_eq {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobeniusNormSq (uniformDist (Fin n)) M =
      ∑ x : Fin n, ∑ y : Fin n, M x y ^ 2 := by
  rw [weightedFrobeniusNormSq_eq_sum]
  have hne : ((Fintype.card (Fin n) : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [uniformDist_apply, uniformDist_apply, div_self hne, one_mul]

/-- Proposition 5.1 (`prop:spectralgaplow`), Frobenius-distance equivalence (unweighted form):
for a row-stochastic matrix $P$ on `Fin n` ($n \ge 1$),
$\|P - \Pi\|_F^2 \le \|P - I\|_F^2 \iff \mathrm{Tr}(P) \le \frac{n + 1}{2}$. -/
theorem frobeniusNormSq_sub_stationaryProj_le_sub_one_iff {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) :
    (∑ x : Fin n, ∑ y : Fin n, (P x y - stationaryProj (uniformDist (Fin n)) x y) ^ 2) ≤
      (∑ x : Fin n, ∑ y : Fin n, (P x y - (1 : Matrix (Fin n) (Fin n) ℝ) x y) ^ 2) ↔
      P.trace ≤ ((n : ℝ) + 1) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsumP : ∑ x : Fin n, ∑ y : Fin n, P x y = (n : ℝ) := by
    simp_rw [hP.row_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hPi : ∑ x : Fin n, ∑ y : Fin n, (P x y - stationaryProj (uniformDist (Fin n)) x y) ^ 2 =
      (∑ x : Fin n, ∑ y : Fin n, P x y ^ 2) - 1 := by
    have hexp : ∀ x y : Fin n, (P x y - stationaryProj (uniformDist (Fin n)) x y) ^ 2 =
        P x y ^ 2 - (2 / (n : ℝ)) * P x y + ((n : ℝ)⁻¹) ^ 2 := fun x y ↦ by
      simp only [stationaryProj_apply, uniformDist_apply, Fintype.card_fin]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumP,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  have hI : ∑ x : Fin n, ∑ y : Fin n, (P x y - (1 : Matrix (Fin n) (Fin n) ℝ) x y) ^ 2 =
      (∑ x : Fin n, ∑ y : Fin n, P x y ^ 2) - 2 * P.trace + (n : ℝ) := by
    have hexp : ∀ x y : Fin n, (P x y - (1 : Matrix (Fin n) (Fin n) ℝ) x y) ^ 2 =
        P x y ^ 2 - 2 * (P x y * (if x = y then (1 : ℝ) else 0)) +
        (if x = y then (1 : ℝ) else 0) := fun x y ↦ by
      rw [Matrix.one_apply]
      split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  rw [hPi, hI]
  constructor <;> intro h <;> linarith

/-- Proposition 5.1 (`prop:spectralgaplow`), Frobenius-distance equivalence (weighted form):
$\|P - \Pi\|_{F, \pi}^2 \le \|P - I\|_{F, \pi}^2 \iff \mathrm{Tr}(P) \le \frac{n + 1}{2}$. -/
theorem weightedFrobeniusNormSq_sub_stationaryProj_le_sub_one_iff {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) :
    weightedFrobeniusNormSq (uniformDist (Fin n)) (P - stationaryProj (uniformDist (Fin n))) ≤
      weightedFrobeniusNormSq (uniformDist (Fin n)) (P - 1) ↔
      P.trace ≤ ((n : ℝ) + 1) / 2 := by
  have _ : NeZero n := ⟨by omega⟩
  rw [weightedFrobeniusNormSq_uniformDist_eq, weightedFrobeniusNormSq_uniformDist_eq]
  simpa [Matrix.sub_apply] using frobeniusNormSq_sub_stationaryProj_le_sub_one_iff hn hP

/-- Proposition 5.1 (`prop:spectralgaplow`), spectral gap lower bound: if
$\mathrm{Tr}(P) \le \frac{n + 1}{2}$ (equivalently $\|P - \Pi\|_F \le \|P - I\|_F$), then
$\gamma(R_\infty) \ge \frac{1}{2}$. -/
theorem half_le_spectralGap_altProjLimit_transpositionQ {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) (hsymm : P.IsSymm)
    (htr : P.trace ≤ ((n : ℝ) + 1) / 2) :
    (1 / 2 : ℝ) ≤
      (altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1)
        (transpositionQ n) P).spectralGap := by
  rw [spectralGap_altProjLimit_transpositionQ hn hP hsymm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsimp : (n : ℝ) * ((1 - P.trace / (n : ℝ)) / ((n : ℝ) - 1)) =
      ((n : ℝ) - P.trace) / ((n : ℝ) - 1) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hsimp, div_le_div_iff₀ (by norm_num) hn1_pos]
  linarith

/-- Proposition 5.1 (`prop:spectralgaplow`), Frobenius-distance formulation: if
$\|P - \Pi\|_{F,\pi}^2 \le \|P - I\|_{F,\pi}^2$, then $\gamma(R_\infty) \ge \frac{1}{2}$. -/
theorem half_le_spectralGap_altProjLimit_transpositionQ_of_frob {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) (hsymm : P.IsSymm)
    (hfrob : weightedFrobeniusNormSq (uniformDist (Fin n))
        (P - stationaryProj (uniformDist (Fin n))) ≤
      weightedFrobeniusNormSq (uniformDist (Fin n)) (P - 1)) :
    (1 / 2 : ℝ) ≤
      (altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1)
        (transpositionQ n) P).spectralGap :=
  half_le_spectralGap_altProjLimit_transpositionQ hn hP hsymm
    ((weightedFrobeniusNormSq_sub_stationaryProj_le_sub_one_iff (by omega) hP).mp hfrob)

/-- Lazy-mixture tuning corollary (Section 5.4): if $c = \mathrm{Tr}(P) \in [0, 1)$, then
$\alpha = \frac{1 - c}{n - c} \in (0, 1]$ and $P' = \alpha I + (1 - \alpha) P$ is symmetric
stochastic with $\mathrm{Tr}(P') = 1$, $R_\infty(P') = \Pi$, and
$\gamma(R_\infty(P')) = 1 \ge 1/2$. -/
theorem altProjLimit_transpositionQ_lazyMix_eq_stationaryProj {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) (hsymm : P.IsSymm)
    (hc : P.trace < 1) :
    let α := (1 - P.trace) / ((n : ℝ) - P.trace)
    let P' := α • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - α) • P
    α ∈ Set.Icc (0 : ℝ) 1 ∧
      IsStochasticMatrix P' ∧
      P'.IsSymm ∧
      P'.trace = 1 ∧
      altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1) (transpositionQ n) P' =
        stationaryProj (uniformDist (Fin n)) ∧
      (altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1)
        (transpositionQ n) P').spectralGap = 1 := by
  have hc_nn : 0 ≤ P.trace := sum_nonneg fun x _ ↦ hP.nonneg x x
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) - P.trace := by linarith
  set α := (1 - P.trace) / ((n : ℝ) - P.trace)
  set P' := α • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - α) • P
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hden_pos.le
  have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have h1st : IsStochasticMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have : (1 : Matrix (Fin n) (Fin n) ℝ) = (1 : Equiv.Perm (Fin n)).permMatrix ℝ :=
      Matrix.permMatrix_one.symm
    rw [this]
    exact isStochasticMatrix_permMatrix _
  have hP'_st : IsStochasticMatrix P' := isStochasticMatrix_convex hα0 hα1 h1st hP
  have hP'_symm : P'.IsSymm := by
    ext x y
    simp only [P', Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, eq_comm]
    have hPxy : P y x = P x y := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm x) y
    rw [hPxy]
  have hP'_tr : P'.trace = 1 := by
    have h1tr : (1 : Matrix (Fin n) (Fin n) ℝ).trace = (n : ℝ) := by
      simp [Matrix.trace]
    rw [show P'.trace = α * (1 : Matrix (Fin n) (Fin n) ℝ).trace + (1 - α) * P.trace by
      simp [P', Matrix.trace_add, Matrix.trace_smul], h1tr]
    dsimp only [α]
    field_simp [hden_pos.ne']
    ring
  have hLim : altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1) (transpositionQ n) P' =
      stationaryProj (uniformDist (Fin n)) :=
    (altProjLimit_transpositionQ_eq_stationaryProj_iff hn hP'_st hP'_symm).mpr hP'_tr
  have hgap : (altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1)
      (transpositionQ n) P').spectralGap = 1 := by
    rw [spectralGap_altProjLimit_transpositionQ hn hP'_st hP'_symm, hP'_tr]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    field_simp [hn_pos.ne', hn1_pos.ne']
  exact ⟨⟨hα0, hα1⟩, hP'_st, hP'_symm, hP'_tr, hLim, hgap⟩

/-- Zero-trace special case (Section 5.4): if $P \in \mathcal{L}(\pi)$ has $\mathrm{Tr}(P) = 0$
(equivalently $P(x, x) = 0$ for all $x$), then $R_\infty(x, x) = 0$ and
$R_\infty(x, y) = \frac{1}{n - 1}$ for $x \ne y$, with $R_\infty \ne \Pi$. -/
theorem altProjLimit_transpositionQ_of_trace_zero {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStochasticMatrix P) (hsymm : P.IsSymm)
    (htr : P.trace = 0) :
    let L := altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1) (transpositionQ n) P
    (∀ x : Fin n, L x x = 0) ∧
      (∀ x y : Fin n, x ≠ y → L x y = 1 / ((n : ℝ) - 1)) ∧
      L ≠ stationaryProj (uniformDist (Fin n)) := by
  obtain ⟨_, _, _, hdiag, hoff, _⟩ := altProjLimit_transpositionQ_eq hn hP hsymm
  have hne : altProjLimit (uniformDist (Fin n)) (by omega : 0 < n - 1) (transpositionQ n) P ≠
      stationaryProj (uniformDist (Fin n)) := by
    intro h
    have := (altProjLimit_transpositionQ_eq_stationaryProj_iff hn hP hsymm).mp h
    linarith
  refine ⟨fun x ↦ by simpa [htr] using hdiag x,
    fun x y hxy ↦ by simpa [htr] using hoff x y hxy, hne⟩

end UniformTranspositions

end Papers.arxiv_2411_08295
