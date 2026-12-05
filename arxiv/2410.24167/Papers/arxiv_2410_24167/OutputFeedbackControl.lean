module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bosso, Marco Borghesi, Andrea
   Iannelli, Giuseppe Notarstefano, Andrew R. Teel, "Derivative-Free Data-Driven Control of
   Continuous-Time Linear Time-Invariant Systems", arXiv:2410.24167,
   https://arxiv.org/abs/2410.24167. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24167.OutputFeedbackRealization
public import Papers.arxiv_2410_24167.Preliminaries

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Derivative-Free Data-Driven Control from Input-Output Data — Controller Design

This module formalizes Section `\ref{sec:output_feedback}`, Subsection "Controller Design"
(`\label{alg:input_output_data}`, `\eqref{eq:dataset_output}`–`\eqref{eq:controller_output}`, and
Theorem 2 `\label{thm:output}`) of Alessandro Bosso, Marco Borghesi, Andrea Iannelli, Giuseppe
Notarstefano, and Andrew R. Teel, *Derivative-Free Data-Driven Control of Continuous-Time Linear
Time-Invariant Systems* (`arXiv:2410.24167`), proved under standard Lean axioms on top of
`Mathlib`, `TauCeti`, `PaperLib`, `Papers.arxiv_2410_24167.Preliminaries`, and
`Papers.arxiv_2410_24167.OutputFeedbackRealization`:

1. **Diagonal filter tuning**:
   PBH controllability `isControllable_diagonal_of_ne_zero` of diagonal pairs
   `(Matrix.diagonal d, replicateCol (Fin 1) ell)` with injective `d` and nowhere-zero `ell`,
   Hurwitz stability `isHurwitzStable_diagonal_neg` of `Matrix.diagonal (fun i ↦ -lam i)` for
   `0 < lam i`, and direct specialization of `lemma_Pi` and `lemma_ctrb_output`.
2. **Mismatch error `\eqref{eq:epsilon_output}`–`\eqref{eq:open_loop_output}`, auxiliary dynamics
   `\eqref{eq:chi}`, and virtual augmented system `\eqref{eq:virtual_system}`**:
   mismatch injection matrix `outputFilterD`, realization mismatch error `outputMismatchError`,
   coupled differential equations `outputMismatchError_hasDerivWithinAt`, exact initial-condition
   factorization `outputMismatchError_eq_mulVec_chi`, virtual augmented system matrices
   `virtualAugmentedF` and `virtualAugmentedG`, and trajectory/batch correspondence
   `virtualAugmented_isInputStateTrajectoryOn` and `virtualAugmented_sampleBatch_eq`.
3. **Algorithm 2 and Theorem 2**:
   the output-feedback data LMI `isOutputDataLMISol` (`\eqref{eq:LMI_output}`) and gain
   `outputDataGain` (`\eqref{eq:K_output}`), closed-loop interconnection matrix
   `outputClosedLoopMatrix` (`\eqref{eq:plant_output}` + `\eqref{eq:controller_output}`),
   triangularizing coordinate change proving closed-loop Hurwitz stability
   `outputClosedLoopMatrix_isHurwitzStable`, LMI feasibility `thm_output_feasible`, Hurwitz
   stability `thm_output_hurwitz`, and global exponential stability
   `thm_output_globallyExpStable`.

## Main declarations

- `isControllable_diagonal_of_ne_zero`, `isHurwitzStable_diagonal_neg`,
  `exists_outputRealizationIntertwiner_of_diagonal`.
- `outputFilterD`, `outputMismatchError`, `outputMismatchError_hasDerivWithinAt`,
  `outputMismatchError_eq_mulVec_chi`, `virtualAugmentedF`, `virtualAugmentedG`,
  `virtualAugmented_isInputStateTrajectoryOn`, `virtualAugmented_sampleBatch_eq`.
- `isOutputDataLMISol`, `outputDataGain`, `outputClosedLoopMatrix`,
  `outputClosedLoopMatrix_mulVec_elim`, `outputClosedLoopMatrix_isHurwitzStable`,
  `thm_output_feasible`, `thm_output_hurwitz`, `thm_output_globallyExpStable`.

## Source correspondence

Corresponds to `arxiv_continuous_time_data_driven.tex`,
Section `\ref{sec:output_feedback}`, Subsection "Controller Design"
(`\label{alg:input_output_data}`, `\eqref{eq:dataset_output}`–`\eqref{eq:controller_output}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_24167

open Matrix

/-! ### 1. Diagonal Filter Tuning -/

section DiagonalFilterTuning

/-- A diagonal SISO pair `(Matrix.diagonal d, replicateCol (Fin 1) ell)` is controllable whenever
`d` has pairwise distinct entries (`Function.Injective d`) and every entry of `ell` is nonzero. -/
theorem isControllable_diagonal_of_ne_zero {n : ℕ} {d ell : Fin n → ℝ}
    (hd : Function.Injective d) (hell : ∀ i, ell i ≠ 0) :
    (Matrix.diagonal d).IsControllable (Matrix.replicateCol (Fin 1) ell) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro μ v hv_ne hv_eig hv_B
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hμ : μ = φ (d i₀) := by
    have h0 := congrFun hv_eig i₀
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, apply_ite] at h0
    exact (h0.resolve_right hi₀).symm
  have hv_zero : ∀ i : Fin n, i ≠ i₀ → v i = 0 := by
    intro i hne
    have hi := congrFun hv_eig i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, apply_ite, hμ] at hi
    exact hi.resolve_left (Complex.ofReal_injective.ne (hd.ne hne))
  have hsum := congrFun hv_B 0
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.replicateCol_apply, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single i₀] at hsum
  · have hell_c : φ (ell i₀) ≠ 0 := Complex.ofReal_ne_zero.mpr (hell i₀)
    exact hi₀ ((mul_eq_zero.mp hsum).resolve_left hell_c)
  · intro i _ hne
    rw [hv_zero i hne, mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ i₀)).elim

/-- A diagonal matrix `Matrix.diagonal (fun i ↦ -lam i)` with strictly positive `lam i` is Hurwitz
stable. -/
theorem isHurwitzStable_diagonal_neg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    (Matrix.diagonal (fun i ↦ -lam i)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_diagonal_iff]
  intro i
  exact neg_lt_zero.mpr (hlam i)

/-- Diagonal filter tuning of Algorithm `\ref{alg:input_output_data}` satisfies all hypotheses of
Lemmas `\ref{lemma:Pi}` and `\ref{lemma:ctrb_output}`, yielding intertwiners `(Π₁, Π₂, θ₁, θ₂)`
and controllability of the non-minimal observer realization. -/
theorem exists_outputRealizationIntertwiner_of_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c lam ell : Fin n → ℝ}
    (hctrlA : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hobsA : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hlam_inj : Function.Injective lam) (hell : ∀ i, ell i ≠ 0) :
    let Lam : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ -lam i)
    ∃ (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) (theta1 theta2 : Fin n → ℝ),
      IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2 ∧
        (outputFilterF Lam ell theta1 theta2).IsControllable (outputFilterG ell) := by
  intro Lam
  have hd_inj : Function.Injective (fun i ↦ -lam i) := neg_injective.comp hlam_inj
  have hctrlLam : Lam.IsControllable (Matrix.replicateCol (Fin 1) ell) :=
    isControllable_diagonal_of_ne_zero hd_inj hell
  have hsep : Lam.charpoly.Separable :=
    separable_charpoly_diagonal_of_injective hd_inj
  obtain ⟨Pi1, Pi2, theta1, theta2, hPi⟩ := lemma_Pi hctrlA hobsA hctrlLam hsep
  exact ⟨Pi1, Pi2, theta1, theta2, hPi, lemma_ctrb_output hctrlA hobsA hctrlLam hPi⟩

end DiagonalFilterTuning

/-! ### 2. Mismatch Error, Auxiliary Dynamics, and Virtual Augmented System -/

section MismatchAndVirtualSystem

/-- Mismatch injection matrix `D := [ℓ cᵀ; 0]` in `\eqref{eq:open_loop_output}`. -/
def outputFilterD {n : ℕ} (ell c : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows (Matrix.vecMulVec ell c) 0

/-- Definitional unfolding of `outputFilterD`. -/
theorem outputFilterD_def {n : ℕ} (ell c : Fin n → ℝ) :
    outputFilterD ell c = Matrix.fromRows (Matrix.vecMulVec ell c) 0 :=
  rfl

/-- Entrywise evaluation of `outputFilterD`. -/
@[simp, grind =]
theorem outputFilterD_apply {n : ℕ} (ell c : Fin n → ℝ) (i : Fin n ⊕ Fin n) (j : Fin n) :
    outputFilterD ell c i j = Matrix.fromRows (Matrix.vecMulVec ell c) 0 i j :=
  rfl

/-- Output-feedback realization mismatch error `\epsilon(t) := x(t) - \Pi \hat{\zeta}(t)`
defined in `\eqref{eq:epsilon_output}`. -/
def outputMismatchError {n : ℕ} (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (z_hat : ℝ → Fin n ⊕ Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  x t - Matrix.fromCols Pi1 Pi2 *ᵥ z_hat t

/-- Definitional unfolding of `outputMismatchError`. -/
theorem outputMismatchError_def {n : ℕ} (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (z_hat : ℝ → Fin n ⊕ Fin n → ℝ) :
    outputMismatchError Pi1 Pi2 x z_hat = fun t ↦ x t - Matrix.fromCols Pi1 Pi2 *ᵥ z_hat t :=
  rfl

/-- Pointwise evaluation of `outputMismatchError`. -/
@[simp, grind =]
theorem outputMismatchError_apply {n : ℕ} (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (z_hat : ℝ → Fin n ⊕ Fin n → ℝ) (t : ℝ) :
    outputMismatchError Pi1 Pi2 x z_hat t = x t - Matrix.fromCols Pi1 Pi2 *ᵥ z_hat t :=
  rfl

/-- When `\hat{\zeta}(0) = 0`, the initial mismatch error satisfies `\epsilon(0) = x(0)`. -/
theorem outputMismatchError_zero_of_init_zero {n : ℕ} (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) {z_hat : ℝ → Fin n ⊕ Fin n → ℝ} (hz0 : z_hat 0 = 0) :
    outputMismatchError Pi1 Pi2 x z_hat 0 = x 0 := by
  simp [outputMismatchError, hz0]

private lemma fromCols_mul_outputFilterD {n : ℕ} (ell c : Fin n → ℝ)
    (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromCols Pi1 Pi2 * outputFilterD ell c =
      Matrix.vecMulVec (Pi1 *ᵥ ell) c := by
  ext i j
  simp only [outputFilterD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.vecMulVec_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma observer_filter_rhs_eq_compact_add_mismatch {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2)
    (x : Fin n → ℝ) (u : Fin 1 → ℝ) (z_hat : Fin n ⊕ Fin n → ℝ) :
    Matrix.fromBlocks Lam 0 0 Lam *ᵥ z_hat +
        Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0
          (Matrix.replicateCol (Fin 1) ell) *ᵥ
          Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x) u =
      outputFilterF Lam ell theta1 theta2 *ᵥ z_hat + outputFilterG ell *ᵥ u +
        outputFilterD ell c *ᵥ (x - Matrix.fromCols Pi1 Pi2 *ᵥ z_hat) := by
  have hC := hPi.intertwine_C
  have htheta1 : ∀ j : Fin n, theta1 j = ∑ r : Fin n, c r * Pi1 r j := fun j ↦ by
    have h0 := congrFun (congrFun hC 0) (Sum.inl j)
    simpa [outputFilterC_def, Matrix.mul_apply] using h0
  have htheta2 : ∀ j : Fin n, theta2 j = ∑ r : Fin n, c r * Pi2 r j := fun j ↦ by
    have h0 := congrFun (congrFun hC 0) (Sum.inr j)
    simpa [outputFilterC_def, Matrix.mul_apply] using h0
  ext (i | i)
  · simp only [outputFilterF_def, outputFilterG_def, outputFilterD, Pi.add_apply, Pi.sub_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, htheta1, htheta2]
    simp only [add_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]
    rw [Finset.sum_comm (f := fun r j ↦ c r * (ell i * (Pi1 r j * z_hat (Sum.inl j)))),
      Finset.sum_comm (f := fun r j ↦ c r * (ell i * (Pi2 r j * z_hat (Sum.inr j))))]
    abel
  · simp only [outputFilterF_def, outputFilterG_def, outputFilterD, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inr, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, Matrix.replicateCol_apply,
      Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]

/-- **Coupled open-loop mismatch dynamics `\eqref{eq:open_loop_output}`**:
under `IsOutputRealizationIntertwiner`, along an input-state trajectory `(x, u)` of `(A, b)` and
observer filter trajectory `\hat{\zeta}` of `\eqref{eq:filter_output_obs}`, the mismatch error
`\epsilon = x - \Pi \hat{\zeta}` obeys `\dot{\epsilon} = (A - \Pi_1 \ell c^\top) \epsilon` and
`\dot{\hat{\zeta}} = F \hat{\zeta} + g u + D \epsilon` on `[0, T]`. -/
theorem outputMismatchError_hasDerivWithinAt {n : ℕ} {T : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2)
    {u : ℝ → Fin 1 → ℝ} {x : ℝ → Fin n → ℝ} {z_hat : ℝ → Fin n ⊕ Fin n → ℝ}
    (hx : IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u x)
    (hz : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks Lam 0 0 Lam)
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x t) (u t)) z_hat)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (outputMismatchError Pi1 Pi2 x z_hat)
        ((A - Matrix.vecMulVec (Pi1 *ᵥ ell) c) *ᵥ outputMismatchError Pi1 Pi2 x z_hat t)
        (Set.Icc 0 T) t ∧
      HasDerivWithinAt z_hat
        (outputFilterF Lam ell theta1 theta2 *ᵥ z_hat t + outputFilterG ell *ᵥ u t +
          outputFilterD ell c *ᵥ outputMismatchError Pi1 Pi2 x z_hat t)
        (Set.Icc 0 T) t := by
  have hz_deriv : HasDerivWithinAt z_hat
      (outputFilterF Lam ell theta1 theta2 *ᵥ z_hat t + outputFilterG ell *ᵥ u t +
        outputFilterD ell c *ᵥ outputMismatchError Pi1 Pi2 x z_hat t)
      (Set.Icc 0 T) t :=
    (hz t ht).congr_deriv (observer_filter_rhs_eq_compact_add_mismatch hPi (x t) (u t) (z_hat t))
  refine ⟨?_, hz_deriv⟩
  let Pi : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromCols Pi1 Pi2
  have heps_raw := (hx t ht).sub (hasDerivWithinAt_mulVec Pi hz_deriv)
  refine heps_raw.congr_deriv ?_
  have hPiF : Pi *ᵥ (outputFilterF Lam ell theta1 theta2 *ᵥ z_hat t) = (A * Pi) *ᵥ z_hat t := by
    rw [Matrix.mulVec_mulVec, hPi.intertwine_F]
  have hPiG : Pi *ᵥ (outputFilterG ell *ᵥ u t) = Matrix.replicateCol (Fin 1) b *ᵥ u t := by
    rw [Matrix.mulVec_mulVec, hPi.intertwine_G]
  have hPiD : Pi *ᵥ (outputFilterD ell c *ᵥ outputMismatchError Pi1 Pi2 x z_hat t) =
      Matrix.vecMulVec (Pi1 *ᵥ ell) c *ᵥ outputMismatchError Pi1 Pi2 x z_hat t := by
    rw [Matrix.mulVec_mulVec, fromCols_mul_outputFilterD]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hPiF, hPiG, hPiD, ← Matrix.mulVec_mulVec]
  simp only [outputMismatchError_apply, Pi]
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
  abel

/-- **Exact initial-condition factorization `\epsilon(t) = L \chi(t)`**:
for diagonal `\Lambda = \mathrm{diag}(d)` with `0 \le T`, `\hat{\zeta}(0) = 0`,
`H \Lambda H^{-1} = A - \Pi_1 \ell c^\top`, and `\chi` solving `\dot{\chi} = \Lambda \chi`
with `\chi(0) = [1 \cdots 1]^\top`, the mismatch error satisfies `\epsilon(t) = L \chi(t)`
for all `t \in [0, T]`, where `L_{i,j} = H_{i,j} (H^{-1} x(0))_j`. -/
theorem outputMismatchError_eq_mulVec_chi {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c ell theta1 theta2 : Fin n → ℝ}
    {d : Fin n → ℝ} {Pi1 Pi2 H : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → Fin 1 → ℝ} {x : ℝ → Fin n → ℝ}
    {z_hat : ℝ → Fin n ⊕ Fin n → ℝ} {chi : ℝ → Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c (Matrix.diagonal d) ell Pi1 Pi2 theta1 theta2)
    (hx : IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u x)
    (hz : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d))
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x t) (u t)) z_hat)
    (hz0 : z_hat 0 = 0)
    (hH_det : IsUnit H.det)
    (hHLam : H * Matrix.diagonal d * H⁻¹ = A - Matrix.vecMulVec (Pi1 *ᵥ ell) c)
    (hchi : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt chi (Matrix.diagonal d *ᵥ chi t) (Set.Icc 0 T) t)
    (hchi0 : chi 0 = fun _ ↦ 1) :
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ H i j * (H⁻¹ *ᵥ x 0) j
    ∀ t ∈ Set.Icc (0 : ℝ) T, outputMismatchError Pi1 Pi2 x z_hat t = L *ᵥ chi t := by
  intro L t ht
  let eps : ℝ → Fin n → ℝ := outputMismatchError Pi1 Pi2 x z_hat
  let y : ℝ → Fin n → ℝ := fun s ↦ H⁻¹ *ᵥ eps s
  have hH_inv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_det
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  have hy_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y (Matrix.diagonal d *ᵥ y s) (Set.Icc 0 T) s := by
    intro s hs
    have hd := hasDerivWithinAt_mulVec H⁻¹ (outputMismatchError_hasDerivWithinAt hPi hx hz hs).1
    refine hd.congr_deriv ?_
    calc
      H⁻¹ *ᵥ ((A - Matrix.vecMulVec (Pi1 *ᵥ ell) c) *ᵥ eps s)
          = (H⁻¹ * (H * Matrix.diagonal d * H⁻¹)) *ᵥ eps s := by
            rw [← hHLam, Matrix.mulVec_mulVec]
      _ = ((H⁻¹ * H) * Matrix.diagonal d) *ᵥ (H⁻¹ *ᵥ eps s) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Matrix.diagonal d *ᵥ y s := by rw [hH_inv, Matrix.one_mul]
  have hy_coord : ∀ j : Fin n, y t j = (H⁻¹ *ᵥ x 0) j * chi t j := by
    intro j
    have hyj := hasDerivWithinAt_diagonal_exp_eq hT d hy_deriv ht j
    have hchij := hasDerivWithinAt_diagonal_exp_eq hT d hchi ht j
    have hy0 : y 0 = H⁻¹ *ᵥ x 0 := by
      dsimp only [y, eps]
      rw [outputMismatchError_zero_of_init_zero Pi1 Pi2 x hz0]
    rw [hyj, hy0, hchij, hchi0, mul_one, mul_comm]
  have heps_eq : eps t = H *ᵥ y t := by
    calc
      eps t = (H * H⁻¹) *ᵥ eps t := by rw [hHH_inv, Matrix.one_mulVec]
      _ = H *ᵥ y t := by rw [Matrix.mulVec_mulVec]
  change eps t = L *ᵥ chi t
  rw [heps_eq]
  ext i
  simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, hy_coord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- State matrix of the virtual augmented system `\eqref{eq:virtual_system}` on
`Fin n ⊕ (Fin n ⊕ Fin n)`. -/
def virtualAugmentedF {n : ℕ} (Lam : Matrix (Fin n) (Fin n) ℝ)
    (ell c theta1 theta2 : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks Lam 0 (outputFilterD ell c * L) (outputFilterF Lam ell theta1 theta2)

/-- Definitional unfolding of `virtualAugmentedF`. -/
theorem virtualAugmentedF_def {n : ℕ} (Lam : Matrix (Fin n) (Fin n) ℝ)
    (ell c theta1 theta2 : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    virtualAugmentedF Lam ell c theta1 theta2 L =
      Matrix.fromBlocks Lam 0 (outputFilterD ell c * L) (outputFilterF Lam ell theta1 theta2) :=
  rfl

/-- Input vector of the virtual augmented system `\eqref{eq:virtual_system}` on
`Fin n ⊕ (Fin n ⊕ Fin n)`. -/
def virtualAugmentedG {n : ℕ} (ell : Fin n → ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin 1) ℝ :=
  Matrix.fromRows 0 (outputFilterG ell)

/-- Definitional unfolding of `virtualAugmentedG`. -/
theorem virtualAugmentedG_def {n : ℕ} (ell : Fin n → ℝ) :
    virtualAugmentedG ell = Matrix.fromRows 0 (outputFilterG ell) :=
  rfl

/-- **Virtual augmented trajectory theorem `\eqref{eq:virtual_system}`**:
along `(x, u)`, `\hat{\zeta}`, and `\chi` on `[0, T]`, the stacked state
`z_{\mathrm{a}}(t) := [\chi(t); \hat{\zeta}(t)]` is an input-state trajectory of
`(virtualAugmentedF (Matrix.diagonal d) ell c theta1 theta2 L, virtualAugmentedG ell)` on `[0, T]`.
-/
theorem virtualAugmented_isInputStateTrajectoryOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c ell theta1 theta2 : Fin n → ℝ}
    {d : Fin n → ℝ} {Pi1 Pi2 H : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → Fin 1 → ℝ} {x : ℝ → Fin n → ℝ}
    {z_hat : ℝ → Fin n ⊕ Fin n → ℝ} {chi : ℝ → Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c (Matrix.diagonal d) ell Pi1 Pi2 theta1 theta2)
    (hx : IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u x)
    (hz : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d))
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x t) (u t)) z_hat)
    (hz0 : z_hat 0 = 0)
    (hH_det : IsUnit H.det)
    (hHLam : H * Matrix.diagonal d * H⁻¹ = A - Matrix.vecMulVec (Pi1 *ᵥ ell) c)
    (hchi : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt chi (Matrix.diagonal d *ᵥ chi t) (Set.Icc 0 T) t)
    (hchi0 : chi 0 = fun _ ↦ 1) :
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ H i j * (H⁻¹ *ᵥ x 0) j
    IsInputStateTrajectoryOn T
      (virtualAugmentedF (Matrix.diagonal d) ell c theta1 theta2 L)
      (virtualAugmentedG ell) u (fun t ↦ Sum.elim (chi t) (z_hat t)) := by
  intro L t ht
  have heps := outputMismatchError_eq_mulVec_chi hT hPi hx hz hz0 hH_det hHLam hchi hchi0 t ht
  have hz' := (outputMismatchError_hasDerivWithinAt hPi hx hz ht).2
  rw [heps] at hz'
  have hcoord : ∀ idx : Fin n ⊕ (Fin n ⊕ Fin n),
      HasDerivWithinAt (fun τ ↦ Sum.elim (chi τ) (z_hat τ) idx)
        (Sum.elim (Matrix.diagonal d *ᵥ chi t)
          (outputFilterF (Matrix.diagonal d) ell theta1 theta2 *ᵥ z_hat t +
            outputFilterG ell *ᵥ u t + outputFilterD ell c *ᵥ (L *ᵥ chi t)) idx)
        (Set.Icc 0 T) t := by
    rintro (i | j)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivWithinAt
        (x := chi t) (s := Set.univ)).comp_hasDerivWithinAt
        (𝕜 := ℝ) t (hchi t ht) (Set.subset_univ _)
    · exact ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) j).hasFDerivWithinAt
        (x := z_hat t) (s := Set.univ)).comp_hasDerivWithinAt
        (𝕜 := ℝ) t hz' (Set.subset_univ _)
  have hpi := (hasFDerivWithinAt_pi.mpr fun idx ↦ (hcoord idx).hasFDerivWithinAt).hasDerivWithinAt
  refine hpi.congr_deriv ?_
  ext (i | j)
  · simp [virtualAugmentedF, virtualAugmentedG, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec]
  · simp [virtualAugmentedF, virtualAugmentedG, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, Matrix.mulVec_mulVec]
    abel

/-- Sampled batch identity `\dot{Z}_{\mathrm{a}} = F_{\mathrm{a}} Z_{\mathrm{a}} + g_{\mathrm{a}} U`
for the virtual augmented system `\eqref{eq:virtual_system}`. -/
theorem virtualAugmented_sampleBatch_eq {n N : ℕ} {T T_s : ℝ}
    (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c ell theta1 theta2 : Fin n → ℝ}
    {d : Fin n → ℝ} {Pi1 Pi2 H : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → Fin 1 → ℝ} {x : ℝ → Fin n → ℝ}
    {z_hat z_hat_dot : ℝ → Fin n ⊕ Fin n → ℝ} {chi chi_dot : ℝ → Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c (Matrix.diagonal d) ell Pi1 Pi2 theta1 theta2)
    (hx : IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u x)
    (hz : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d))
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x t) (u t)) z_hat)
    (hz0 : z_hat 0 = 0)
    (hz' : ∀ k : Fin N,
      HasDerivWithinAt z_hat (z_hat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    (hH_det : IsUnit H.det)
    (hHLam : H * Matrix.diagonal d * H⁻¹ = A - Matrix.vecMulVec (Pi1 *ᵥ ell) c)
    (hchi : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt chi (Matrix.diagonal d *ᵥ chi t) (Set.Icc 0 T) t)
    (hchi0 : chi 0 = fun _ ↦ 1)
    (hchi' : ∀ k : Fin N,
      HasDerivWithinAt chi (chi_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s)) :
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ H i j * (H⁻¹ *ᵥ x 0) j
    sampleBatch T_s N (fun t ↦ Sum.elim (chi_dot t) (z_hat_dot t)) =
      virtualAugmentedF (Matrix.diagonal d) ell c theta1 theta2 L *
        sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t)) +
        virtualAugmentedG ell * sampleBatch T_s N u := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext idx k; exact Fin.elim0 k
  · have hT : 0 ≤ T :=
      (mul_nonneg (Nat.cast_nonneg N) hTs.le).trans hNT
    have hza := virtualAugmented_isInputStateTrajectoryOn hT hPi hx hz hz0 hH_det hHLam hchi hchi0
    have hza' : ∀ k : Fin N,
        HasDerivWithinAt (fun t ↦ Sum.elim (chi t) (z_hat t))
          (Sum.elim (chi_dot ((k : ℝ) * T_s)) (z_hat_dot ((k : ℝ) * T_s)))
          (Set.Icc 0 T) ((k : ℝ) * T_s) := by
      intro k
      have hcoord : ∀ idx : Fin n ⊕ (Fin n ⊕ Fin n),
          HasDerivWithinAt (fun τ ↦ Sum.elim (chi τ) (z_hat τ) idx)
            (Sum.elim (chi_dot ((k : ℝ) * T_s)) (z_hat_dot ((k : ℝ) * T_s)) idx)
            (Set.Icc 0 T) ((k : ℝ) * T_s) := by
        rintro (i | j)
        · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivWithinAt
            (x := chi ((k : ℝ) * T_s)) (s := Set.univ)).comp_hasDerivWithinAt
            (𝕜 := ℝ) ((k : ℝ) * T_s) (hchi' k) (Set.subset_univ _)
        · exact ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) j).hasFDerivWithinAt
            (x := z_hat ((k : ℝ) * T_s)) (s := Set.univ)).comp_hasDerivWithinAt
            (𝕜 := ℝ) ((k : ℝ) * T_s) (hz' k) (Set.subset_univ _)
      simpa using
        (hasFDerivWithinAt_pi.mpr fun idx ↦ (hcoord idx).hasFDerivWithinAt).hasDerivWithinAt
    exact sampleBatch_eq_add_of_isInputStateTrajectoryOn hTs hNT hza hza'

end MismatchAndVirtualSystem

/-! ### 3. Algorithm 2 and Theorem 2 -/

section Algorithm2AndTheorem2

/-- Output-feedback data-driven stabilization LMI `\eqref{eq:LMI_output}`:
`-(Za_dot * Q + Qᵀ * Za_dotᵀ) ≻ 0` and `Za * Q ≻ 0`. -/
def isOutputDataLMISol {n N : ℕ}
    (Za Za_dot : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ) : Prop :=
  (-(Za_dot * Q + Qᵀ * Za_dotᵀ)).PosDef ∧ (Za * Q).PosDef

/-- Definitional unfolding of `isOutputDataLMISol`. -/
theorem isOutputDataLMISol_def {n N : ℕ}
    (Za Za_dot : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ) :
    isOutputDataLMISol Za Za_dot Q =
      ((-(Za_dot * Q + Qᵀ * Za_dotᵀ)).PosDef ∧ (Za * Q).PosDef) :=
  rfl

/-- Characterization of `isOutputDataLMISol`. -/
@[grind =]
theorem isOutputDataLMISol_iff {n N : ℕ}
    {Za Za_dot : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin N) ℝ}
    {Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ} :
    isOutputDataLMISol Za Za_dot Q ↔
      (-(Za_dot * Q + Qᵀ * Za_dotᵀ)).PosDef ∧ (Za * Q).PosDef :=
  Iff.rfl

/-- Data-driven observer-based controller gain `K := U Q (Z_a Q)⁻¹ [0; I_{2n}]` defined in
`\eqref{eq:K_output}`. -/
noncomputable def outputDataGain {n N : ℕ}
    (U : Matrix (Fin 1) (Fin N) ℝ)
    (Za : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ) :
    Matrix (Fin 1) (Fin n ⊕ Fin n) ℝ :=
  U * Q * (Za * Q)⁻¹ * Matrix.fromRows 0 (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)

/-- Definitional unfolding of `outputDataGain`. -/
theorem outputDataGain_def {n N : ℕ}
    (U : Matrix (Fin 1) (Fin N) ℝ)
    (Za : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ) :
    outputDataGain U Za Q =
      U * Q * (Za * Q)⁻¹ * Matrix.fromRows 0 (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  rfl

/-- Closed-loop system matrix on `(x, \hat{\zeta}_c) \in \mathbb{R}^n \times \mathbb{R}^{2n}`
for the interconnection of plant `\eqref{eq:plant_output}` (`\dot{x} = A x + b u`, `y = c^\top x`)
and dynamic controller `\eqref{eq:controller_output}`
(`\dot{\hat{\zeta}}_c = \mathrm{diag}(\Lambda, \Lambda) \hat{\zeta}_c +
\mathrm{diag}(\ell, \ell) [y; u]`, `u = K \hat{\zeta}_c`). -/
def outputClosedLoopMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (Lam : Matrix (Fin n) (Fin n) ℝ) (ell : Fin n → ℝ)
    (K : Matrix (Fin 1) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b * K)
    (outputFilterD ell c)
    (Matrix.fromBlocks Lam 0 0 Lam + outputFilterG ell * K)

/-- Definitional unfolding of `outputClosedLoopMatrix`. -/
theorem outputClosedLoopMatrix_def {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (Lam : Matrix (Fin n) (Fin n) ℝ) (ell : Fin n → ℝ)
    (K : Matrix (Fin 1) (Fin n ⊕ Fin n) ℝ) :
    outputClosedLoopMatrix A b c Lam ell K =
      Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b * K)
        (outputFilterD ell c)
        (Matrix.fromBlocks Lam 0 0 Lam + outputFilterG ell * K) :=
  rfl

/-- Matrix-vector action of `outputClosedLoopMatrix` matches the closed-loop interconnection of
plant `\eqref{eq:plant_output}` and dynamic controller `\eqref{eq:controller_output}`. -/
theorem outputClosedLoopMatrix_mulVec_elim {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (Lam : Matrix (Fin n) (Fin n) ℝ) (ell : Fin n → ℝ)
    (K : Matrix (Fin 1) (Fin n ⊕ Fin n) ℝ)
    (x : Fin n → ℝ) (ζc : Fin n ⊕ Fin n → ℝ) :
    outputClosedLoopMatrix A b c Lam ell K *ᵥ Sum.elim x ζc =
      Sum.elim
        (A *ᵥ x + Matrix.replicateCol (Fin 1) b *ᵥ (K *ᵥ ζc))
        (Matrix.fromBlocks Lam 0 0 Lam *ᵥ ζc +
          Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0
            (Matrix.replicateCol (Fin 1) ell) *ᵥ
            Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x) (K *ᵥ ζc)) := by
  ext (i | j)
  · simp [outputClosedLoopMatrix, Matrix.fromBlocks_mulVec, Matrix.mulVec_mulVec]
  · cases j with
    | inl i =>
      simp [outputClosedLoopMatrix, outputFilterD, outputFilterG_def, Matrix.fromBlocks_mulVec,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, add_comm]
    | inr k =>
      simp [outputClosedLoopMatrix, outputFilterD, outputFilterG_def, Matrix.fromBlocks_mulVec,
        Matrix.fromRows_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec]

private lemma outputFilterD_mul_fromCols_eq_sub_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    outputFilterD ell c * Matrix.fromCols Pi1 Pi2 =
      outputFilterF Lam ell theta1 theta2 - Matrix.fromBlocks Lam 0 0 Lam := by
  have hC := hPi.intertwine_C
  have htheta1 : ∀ j : Fin n, theta1 j = ∑ r : Fin n, c r * Pi1 r j := fun j ↦ by
    have h0 := congrFun (congrFun hC 0) (Sum.inl j)
    simpa [outputFilterC_def, Matrix.mul_apply] using h0
  have htheta2 : ∀ j : Fin n, theta2 j = ∑ r : Fin n, c r * Pi2 r j := fun j ↦ by
    have h0 := congrFun (congrFun hC 0) (Sum.inr j)
    simpa [outputFilterC_def, Matrix.mul_apply] using h0
  ext (i | k) (j | l)
  · simp only [outputFilterD, outputFilterF_def, Matrix.mul_apply, Matrix.fromRows_apply_inl,
      Matrix.vecMulVec_apply, Matrix.fromCols_apply_inl, Matrix.sub_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.add_apply, htheta1, Finset.mul_sum]
    rw [add_sub_cancel_left]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp only [outputFilterD, outputFilterF_def, Matrix.mul_apply, Matrix.fromRows_apply_inl,
      Matrix.vecMulVec_apply, Matrix.fromCols_apply_inr, Matrix.sub_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sub_zero, htheta2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp [outputFilterD, outputFilterF_def]
  · simp [outputFilterD, outputFilterF_def]

/-- **Closed-loop Hurwitz stability under triangularizing similarity transformation**:
when `\Lambda` is Hurwitz, `(Π₁, Π₂, θ₁, θ₂)` satisfies `IsOutputRealizationIntertwiner`, and
`F + g * K` is Hurwitz, the closed-loop interconnection matrix
`outputClosedLoopMatrix A b c Lam ell K` on `(x, \hat{\zeta}_c)` is Hurwitz stable. -/
theorem outputClosedLoopMatrix_isHurwitzStable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hLam : Lam.IsHurwitzStable)
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2)
    {K : Matrix (Fin 1) (Fin n ⊕ Fin n) ℝ}
    (hK : (outputFilterF Lam ell theta1 theta2 + outputFilterG ell * K).IsHurwitzStable) :
    (outputClosedLoopMatrix A b c Lam ell K).IsHurwitzStable := by
  let Pi : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromCols Pi1 Pi2
  let D : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := outputFilterD ell c
  let F : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := outputFilterF Lam ell theta1 theta2
  let G : Matrix (Fin n ⊕ Fin n) (Fin 1) ℝ := outputFilterG ell
  let L0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks Lam 0 0 Lam
  let Atilde : Matrix (Fin n) (Fin n) ℝ := A - Matrix.vecMulVec (Pi1 *ᵥ ell) c
  let P : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-Pi) 0
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  let Pinv : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) Pi 0
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  have hPinv_mul : Pinv * P = 1 := by
    simp only [Pinv, P, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    ext (i | j) (k | l) <;> simp [Matrix.one_apply]
  have hP_unit : IsUnit P.det := Matrix.isUnit_det_of_left_inverse hPinv_mul
  have hPinv_eq : P⁻¹ = Pinv := by
    calc
      P⁻¹ = P⁻¹ * (P * Pinv) := by
        have hPPinv : P * Pinv = 1 := by
          simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
            Matrix.zero_mul, Matrix.mul_zero, add_zero]
          ext (i | j) (k | l) <;> simp [Matrix.one_apply]
        rw [hPPinv, Matrix.mul_one]
      _ = (P⁻¹ * P) * Pinv := by rw [Matrix.mul_assoc]
      _ = Pinv := by rw [Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
  have hPiD : Pi * D = Matrix.vecMulVec (Pi1 *ᵥ ell) c :=
    fromCols_mul_outputFilterD ell c Pi1 Pi2
  have hPiG : Pi * G = Matrix.replicateCol (Fin 1) b := hPi.intertwine_G
  have hDPi : D * Pi = F - L0 := outputFilterD_mul_fromCols_eq_sub_diag hPi
  have hb11_pre : (1 : Matrix (Fin n) (Fin n) ℝ) * A + -Pi * D = Atilde := by
    rw [Matrix.one_mul, Matrix.neg_mul, hPiD, ← sub_eq_add_neg]
  have hb11 :
      ((1 : Matrix (Fin n) (Fin n) ℝ) * A + -Pi * D) * (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) * (Matrix.replicateCol (Fin 1) b * K) +
          -Pi * (L0 + G * K)) *
          (0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) = Atilde := by
    rw [hb11_pre, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hb12 :
      ((1 : Matrix (Fin n) (Fin n) ℝ) * A + -Pi * D) * Pi +
        ((1 : Matrix (Fin n) (Fin n) ℝ) * (Matrix.replicateCol (Fin 1) b * K) +
          -Pi * (L0 + G * K)) *
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 0 := by
    rw [hb11_pre, Matrix.mul_one, Matrix.one_mul]
    have hPiGK : Pi * (G * K) = Matrix.replicateCol (Fin 1) b * K := by
      rw [← Matrix.mul_assoc, hPiG]
    have hAtildePi : Atilde * Pi = Pi * L0 := by
      calc
        Atilde * Pi = A * Pi - (Pi * D) * Pi := by
          dsimp [Atilde]
          rw [Matrix.sub_mul, hPiD]
        _ = Pi * F - Pi * (D * Pi) := by rw [hPi.intertwine_F, Matrix.mul_assoc]
        _ = Pi * (F - (F - L0)) := by rw [hDPi, ← Matrix.mul_sub]
        _ = Pi * L0 := by rw [sub_sub_cancel]
    calc
      Atilde * Pi + (Matrix.replicateCol (Fin 1) b * K + -Pi * (L0 + G * K))
          = Pi * L0 + (Matrix.replicateCol (Fin 1) b * K + (-(Pi * L0) + -(Pi * (G * K)))) := by
            rw [hAtildePi, Matrix.neg_mul, Matrix.mul_add, neg_add]
      _ = 0 := by
            rw [hPiGK]
            abel
  have hb21 :
      ((0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) * A +
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * D) *
          (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) * (Matrix.replicateCol (Fin 1) b * K) +
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * (L0 + G * K)) *
          (0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) = D := by
    simp
  have hb22 :
      ((0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) * A +
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * D) * Pi +
        ((0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) * (Matrix.replicateCol (Fin 1) b * K) +
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * (L0 + G * K)) *
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = F + G * K := by
    simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, zero_add]
    rw [hDPi, ← add_assoc, sub_add_cancel]
  have hconj :
      P * outputClosedLoopMatrix A b c Lam ell K * P⁻¹ =
        Matrix.fromBlocks Atilde 0 D (F + G * K) := by
    rw [hPinv_eq]
    dsimp only [P, Pinv, D, L0, outputClosedLoopMatrix]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hb11, hb12, hb21, hb22]
  obtain ⟨H, hH_det, hHLam⟩ := hPi.exists_similar
  have hAtilde_stable : Atilde.IsHurwitzStable := by
    dsimp only [Atilde]
    rw [← hHLam]
    exact (isHurwitzStable_conj_iff hH_det).mpr hLam
  rw [← isHurwitzStable_conj_iff hP_unit, hconj, Matrix.isHurwitzStable_iff,
    Matrix.charpoly_fromBlocks_zero₁₂]
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  rcases hz with hz₁ | hz₂
  · exact (Matrix.isHurwitzStable_iff.mp hAtilde_stable) z hz₁
  · exact (Matrix.isHurwitzStable_iff.mp hK) z hz₂

private def equivThreeMul (n : ℕ) : Fin n ⊕ (Fin n ⊕ Fin n) ≃ Fin (3 * n) :=
  (Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm.trans
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin n))).trans
      (finSumFinEquiv.trans (finCongr (by ring : n + n + n = 3 * n))))

private lemma posDef_submatrix_of_injective {ι κ : Type*} (M : Matrix ι ι ℝ)
    (hM : M.PosDef) {f : κ → ι} (hf : Function.Injective f) :
    (M.submatrix f f).PosDef := by
  classical
  refine ⟨hM.1.submatrix _, fun x hx ↦ ?_⟩
  have hmap : x.mapDomain f ≠ 0 := by
    intro h0
    apply hx
    have hinv := congrArg (Finsupp.comapDomain f · hf.injOn) h0
    simpa [Finsupp.comapDomain_mapDomain _ hf] using hinv
  simpa [Finsupp.sum_mapDomain_index, add_mul, mul_add] using hM.2 hmap

private lemma posDef_reindex_iff {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (M.reindex e e).PosDef ↔ M.PosDef := by
  constructor
  · intro hM
    have h := posDef_submatrix_of_injective (M.reindex e e) hM e.injective
    convert h using 1
    ext i j
    simp
  · intro hM
    exact posDef_submatrix_of_injective M hM e.symm.injective

private lemma rank_fromRows_reindex_left {ι₁ ι₂ κ ρ : Type*} [Fintype ρ] (e : ι₁ ≃ ι₂)
    (M₁ : Matrix ι₁ ρ ℝ) (M₂ : Matrix κ ρ ℝ) :
    (Matrix.fromRows (M₁.reindex e (Equiv.refl ρ)) M₂).rank = (Matrix.fromRows M₁ M₂).rank := by
  have hmul :
      Matrix.fromRows (M₁.reindex e (Equiv.refl ρ)) M₂ =
        (Matrix.fromRows M₁ M₂).reindex (Equiv.sumCongr e (Equiv.refl κ)) (Equiv.refl ρ) := by
    ext (i | j) k <;> simp
  rw [hmul, Matrix.rank_reindex]

private lemma reindex_add {ι₁ ι₂ κ₁ κ₂ : Type*}
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M N : Matrix ι₁ κ₁ ℝ) :
    (M + N).reindex e₁ e₂ = M.reindex e₁ e₂ + N.reindex e₁ e₂ := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma reindex_mul_reindex_mid {ι₁ ι₂ κ₁ κ₂ ρ₁ ρ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (e₃ : ρ₁ ≃ ρ₂)
    (M : Matrix ι₁ κ₁ ℝ) (N : Matrix κ₁ ρ₁ ℝ) :
    (M.reindex e₁ e₂) * (N.reindex e₂ e₃) = (M * N).reindex e₁ e₃ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e₂.symm.sum_comp fun a ↦ M (e₁.symm i) a * N a (e₃.symm j)

private lemma isOutputDataLMISol_iff_reindex {n N : ℕ}
    (Za Za_dot : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ) :
    isOutputDataLMISol Za Za_dot Q ↔
      IsDePersisTesiLMISol
        (Za.reindex (equivThreeMul n) (Equiv.refl (Fin N)))
        (Za_dot.reindex (equivThreeMul n) (Equiv.refl (Fin N)))
        (Q.reindex (Equiv.refl (Fin N)) (equivThreeMul n)) := by
  let e : Fin n ⊕ (Fin n ⊕ Fin n) ≃ Fin (3 * n) := equivThreeMul n
  let idN : Fin N ≃ Fin N := Equiv.refl (Fin N)
  have hZQ : (Matrix.reindex e idN Za) * (Matrix.reindex idN e Q) = (Za * Q).reindex e e :=
    reindex_mul_reindex_mid e idN e Za Q
  have hZdotQ :
      (Matrix.reindex e idN Za_dot) * (Matrix.reindex idN e Q) = (Za_dot * Q).reindex e e :=
    reindex_mul_reindex_mid e idN e Za_dot Q
  rw [isOutputDataLMISol_iff, isDePersisTesiLMISol_iff, hZQ, posDef_reindex_iff e]
  refine and_congr ?_ Iff.rfl
  rw [← posDef_reindex_iff e]
  have hneg :
      (-(Za_dot * Q + Qᵀ * Za_dotᵀ)).reindex e e =
        -(Matrix.reindex e idN Za_dot * Matrix.reindex idN e Q +
          (Matrix.reindex idN e Q)ᵀ * (Matrix.reindex e idN Za_dot)ᵀ) := by
    rw [hZdotQ]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hneg]

private lemma isContinuousStabilizable_reindex {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ρ]
    (e : ι ≃ κ) {A : Matrix ι ι ℝ} {B : Matrix ι ρ ℝ}
    (hstab : Matrix.IsContinuousStabilizable A B) :
    Matrix.IsContinuousStabilizable (A.reindex e e) (B.reindex e (Equiv.refl ρ)) := by
  let idρ : ρ ≃ ρ := Equiv.refl ρ
  obtain ⟨K₀, hK₀⟩ := Matrix.isContinuousStabilizable_iff.mp hstab
  rw [Matrix.isContinuousStabilizable_iff]
  refine ⟨K₀.reindex idρ e, ?_⟩
  have heq :
      (A.reindex e e) + (B.reindex e idρ) * (K₀.reindex idρ e) = (A + B * K₀).reindex e e := by
    rw [reindex_mul_reindex_mid e idρ e B K₀, ← reindex_add]
  rw [heq, Matrix.isHurwitzStable_reindex_iff]
  exact hK₀

private lemma virtualAugmented_isContinuousStabilizable {n : ℕ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} (hLam : Lam.IsHurwitzStable)
    {ell c theta1 theta2 : Fin n → ℝ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hctrl : (outputFilterF Lam ell theta1 theta2).IsControllable (outputFilterG ell)) :
    Matrix.IsContinuousStabilizable
      (virtualAugmentedF Lam ell c theta1 theta2 L) (virtualAugmentedG ell) := by
  obtain ⟨K₀, hK₀⟩ := Matrix.isContinuousStabilizable_iff.mp hctrl.isContinuousStabilizable
  rw [Matrix.isContinuousStabilizable_iff]
  let Ka : Matrix (Fin 1) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
    Matrix.fromCols (0 : Matrix (Fin 1) (Fin n) ℝ) K₀
  refine ⟨Ka, ?_⟩
  have hcl :
      virtualAugmentedF Lam ell c theta1 theta2 L + virtualAugmentedG ell * Ka =
        Matrix.fromBlocks Lam 0 (outputFilterD ell c * L)
          (outputFilterF Lam ell theta1 theta2 + outputFilterG ell * K₀) := by
    ext (i | j) (k | l) <;>
      simp [virtualAugmentedF, virtualAugmentedG, Ka, Matrix.mul_apply]
  rw [hcl, Matrix.isHurwitzStable_iff, Matrix.charpoly_fromBlocks_zero₁₂]
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  rcases hz with hz₁ | hz₂
  · exact (Matrix.isHurwitzStable_iff.mp hLam) z hz₁
  · exact (Matrix.isHurwitzStable_iff.mp hK₀) z hz₂

/-- **Theorem 2, part 1 (`\label{thm:output}`, LMI feasibility)**:
under Assumption `\ref{hyp:ctrb_obs}`, Algorithm `\ref{alg:input_output_data}` filter tuning
(`0 < lam i`, `Function.Injective lam`, `ell i ≠ 0`, `0 < T_s`, `(N : ℝ) * T_s ≤ T`), and the
stacked rank excitation condition `\eqref{eq:ZaU_rank}` (`rank [Z_a; U] = 3n + 1`), the
output-feedback data LMI `\eqref{eq:LMI_output}` is feasible. -/
theorem thm_output_feasible {n N : ℕ}
    {T T_s : ℝ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c lam ell : Fin n → ℝ}
    (hctrlA : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hobsA : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hlam_pos : ∀ i, 0 < lam i) (hlam_inj : Function.Injective lam) (hell : ∀ i, ell i ≠ 0)
    {u y : ℝ → Fin 1 → ℝ} {x : ℝ → Fin n → ℝ}
    {z_hat z_hat_dot : ℝ → Fin n ⊕ Fin n → ℝ} {chi chi_dot : ℝ → Fin n → ℝ}
    (hx : IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u x)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, y t = Matrix.replicateRow (Fin 1) c *ᵥ x t)
    (hz : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ -lam i)) 0 0
        (Matrix.diagonal (fun i ↦ -lam i)))
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (y t) (u t)) z_hat)
    (hz0 : z_hat 0 = 0)
    (hz' : ∀ k : Fin N,
      HasDerivWithinAt z_hat (z_hat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    (hchi : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt chi (Matrix.diagonal (fun i ↦ -lam i) *ᵥ chi t) (Set.Icc 0 T) t)
    (hchi0 : chi 0 = fun _ ↦ 1)
    (hchi' : ∀ k : Fin N,
      HasDerivWithinAt chi (chi_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    (hexc :
      (Matrix.fromRows
        (sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t)))
        (sampleBatch T_s N u)).rank = 3 * n + 1) :
    ∃ Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ,
      isOutputDataLMISol
        (sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t)))
        (sampleBatch T_s N (fun t ↦ Sum.elim (chi_dot t) (z_hat_dot t))) Q := by
  let Lam : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ -lam i)
  obtain ⟨Pi1, Pi2, theta1, theta2, hPi, hctrl_of⟩ :=
    exists_outputRealizationIntertwiner_of_diagonal hctrlA hobsA hlam_inj hell
  obtain ⟨H, hH_det, hHLam⟩ := hPi.exists_similar
  have hz_x : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks Lam 0 0 Lam)
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x t) (u t)) z_hat := by
    intro t ht
    refine (hz t ht).congr_deriv ?_
    simp [Lam, hy t ht]
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ H i j * (H⁻¹ *ᵥ x 0) j
  let e : Fin n ⊕ (Fin n ⊕ Fin n) ≃ Fin (3 * n) := equivThreeMul n
  let idN : Fin N ≃ Fin N := Equiv.refl (Fin N)
  let id1 : Fin 1 ≃ Fin 1 := Equiv.refl (Fin 1)
  let Za := sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t))
  let Za_dot := sampleBatch T_s N (fun t ↦ Sum.elim (chi_dot t) (z_hat_dot t))
  let U := sampleBatch T_s N u
  let Fa' : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ :=
    (virtualAugmentedF Lam ell c theta1 theta2 L).reindex e e
  let Ga' : Matrix (Fin (3 * n)) (Fin 1) ℝ := (virtualAugmentedG ell).reindex e id1
  let Za' : Matrix (Fin (3 * n)) (Fin N) ℝ := Za.reindex e idN
  let Za_dot' : Matrix (Fin (3 * n)) (Fin N) ℝ := Za_dot.reindex e idN
  have hstab : Matrix.IsContinuousStabilizable Fa' Ga' :=
    isContinuousStabilizable_reindex e
      (virtualAugmented_isContinuousStabilizable (isHurwitzStable_diagonal_neg hlam_pos) L hctrl_of)
  have hbatch_eq : Za_dot' = Fa' * Za' + Ga' * U := by
    have hU : U = U.reindex id1 idN := by
      ext i k
      simp [id1, idN]
    rw [hU, reindex_mul_reindex_mid e e idN, reindex_mul_reindex_mid e id1 idN,
      ← reindex_add,
      ← virtualAugmented_sampleBatch_eq hTs hNT hPi hx hz_x hz0 hz' hH_det hHLam hchi hchi0 hchi']
  have hexc' : IsExcitingBatch Za' U := by
    rw [isExcitingBatch_iff, rank_fromRows_reindex_left e Za U, hexc]
  obtain ⟨Q', hQ'⟩ := dePersisTesi_lmi_feasible hstab hbatch_eq hexc'
  refine ⟨Q'.reindex idN e.symm, (isOutputDataLMISol_iff_reindex Za Za_dot _).mpr ?_⟩
  have hQ'_id : (Q'.reindex idN e.symm).reindex idN e = Q' := by
    ext i j
    simp [idN]
  rw [hQ'_id]
  exact hQ'

/-- **Theorem 2, part 2a (`\label{thm:output}`, Hurwitz stability)**:
for any solution `Q` of the output-feedback data LMI `\eqref{eq:LMI_output}`, the controller gain
`K := outputDataGain U Za Q` renders `F + g * K` Hurwitz stable, and the closed-loop
interconnection `outputClosedLoopMatrix A b c Lam ell K` is Hurwitz stable. -/
theorem thm_output_hurwitz {n N : ℕ}
    {T T_s : ℝ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c lam ell theta1 theta2 : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ}
    (hlam_pos : ∀ i, 0 < lam i)
    (hPi : IsOutputRealizationIntertwiner A b c
      (Matrix.diagonal (fun i ↦ -lam i)) ell Pi1 Pi2 theta1 theta2)
    {u y : ℝ → Fin 1 → ℝ} {x : ℝ → Fin n → ℝ}
    {z_hat z_hat_dot : ℝ → Fin n ⊕ Fin n → ℝ} {chi chi_dot : ℝ → Fin n → ℝ}
    (hx : IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u x)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, y t = Matrix.replicateRow (Fin 1) c *ᵥ x t)
    (hz : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ -lam i)) 0 0
        (Matrix.diagonal (fun i ↦ -lam i)))
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (y t) (u t)) z_hat)
    (hz0 : z_hat 0 = 0)
    (hz' : ∀ k : Fin N,
      HasDerivWithinAt z_hat (z_hat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    (hchi : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt chi (Matrix.diagonal (fun i ↦ -lam i) *ᵥ chi t) (Set.Icc 0 T) t)
    (hchi0 : chi 0 = fun _ ↦ 1)
    (hchi' : ∀ k : Fin N,
      HasDerivWithinAt chi (chi_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    {Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ}
    (hQ : isOutputDataLMISol
      (sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t)))
      (sampleBatch T_s N (fun t ↦ Sum.elim (chi_dot t) (z_hat_dot t))) Q) :
    let Lam : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ -lam i)
    let K := outputDataGain (sampleBatch T_s N u)
      (sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t))) Q
    (outputFilterF Lam ell theta1 theta2 + outputFilterG ell * K).IsHurwitzStable ∧
      (outputClosedLoopMatrix A b c Lam ell K).IsHurwitzStable := by
  intro Lam K
  obtain ⟨H, hH_det, hHLam⟩ := hPi.exists_similar
  have hz_x : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks Lam 0 0 Lam)
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (Matrix.replicateRow (Fin 1) c *ᵥ x t) (u t)) z_hat := by
    intro t ht
    refine (hz t ht).congr_deriv ?_
    simp [Lam, hy t ht]
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ H i j * (H⁻¹ *ᵥ x 0) j
  let e : Fin n ⊕ (Fin n ⊕ Fin n) ≃ Fin (3 * n) := equivThreeMul n
  let idN : Fin N ≃ Fin N := Equiv.refl (Fin N)
  let id1 : Fin 1 ≃ Fin 1 := Equiv.refl (Fin 1)
  let Za := sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t))
  let Za_dot := sampleBatch T_s N (fun t ↦ Sum.elim (chi_dot t) (z_hat_dot t))
  let U := sampleBatch T_s N u
  let Fa' : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ :=
    (virtualAugmentedF Lam ell c theta1 theta2 L).reindex e e
  let Ga' : Matrix (Fin (3 * n)) (Fin 1) ℝ := (virtualAugmentedG ell).reindex e id1
  let Za' : Matrix (Fin (3 * n)) (Fin N) ℝ := Za.reindex e idN
  let Za_dot' : Matrix (Fin (3 * n)) (Fin N) ℝ := Za_dot.reindex e idN
  let Q' : Matrix (Fin N) (Fin (3 * n)) ℝ := Q.reindex idN e
  have hbatch_eq : Za_dot' = Fa' * Za' + Ga' * U := by
    have hU : U = U.reindex id1 idN := by
      ext i k
      simp [id1, idN]
    rw [hU, reindex_mul_reindex_mid e e idN, reindex_mul_reindex_mid e id1 idN,
      ← reindex_add,
      ← virtualAugmented_sampleBatch_eq hTs hNT hPi hx hz_x hz0 hz' hH_det hHLam hchi hchi0 hchi']
  have hQ' : IsDePersisTesiLMISol Za' Za_dot' Q' :=
    (isOutputDataLMISol_iff_reindex Za Za_dot Q).mp hQ
  obtain ⟨_, hFaGaK'_stable⟩ := dePersisTesi_lmi_sound hbatch_eq hQ'
  have hZaQ_eq : Za' * Q' = (Za * Q).reindex e e :=
    reindex_mul_reindex_mid e idN e Za Q
  have hinv_eq : (Za' * Q')⁻¹ = ((Za * Q)⁻¹).reindex e e := by
    rw [hZaQ_eq]
    have hZaQ_unit : IsUnit (Za * Q).det := (Matrix.isUnit_iff_isUnit_det (Za * Q)).mp hQ.2.isUnit
    have hmul : ((Za * Q)⁻¹).reindex e e * (Za * Q).reindex e e = 1 := by
      rw [reindex_mul_reindex_mid e e e, Matrix.nonsing_inv_mul (Za * Q) hZaQ_unit]
      ext i j
      simp [Matrix.one_apply]
    have hre_unit : IsUnit ((Za * Q).reindex e e).det :=
      Matrix.isUnit_det_of_left_inverse hmul
    calc
      ((Za * Q).reindex e e)⁻¹
          = 1 * ((Za * Q).reindex e e)⁻¹ := (Matrix.one_mul _).symm
      _ = (((Za * Q)⁻¹).reindex e e * (Za * Q).reindex e e) * ((Za * Q).reindex e e)⁻¹ := by
        rw [hmul]
      _ = ((Za * Q)⁻¹).reindex e e * ((Za * Q).reindex e e * ((Za * Q).reindex e e)⁻¹) := by
        rw [Matrix.mul_assoc]
      _ = ((Za * Q)⁻¹).reindex e e := by
        rw [Matrix.mul_nonsing_inv _ hre_unit, Matrix.mul_one]
  let Kaug : Matrix (Fin 1) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ := U * Q * (Za * Q)⁻¹
  have haug_eq :
      Fa' + Ga' * (U * Q' * (Za' * Q')⁻¹) =
        (virtualAugmentedF Lam ell c theta1 theta2 L +
          virtualAugmentedG ell * Kaug).reindex e e := by
    have hU : U = U.reindex id1 idN := by
      ext i k
      simp [id1, idN]
    rw [hinv_eq, hU, reindex_mul_reindex_mid id1 idN e U Q,
      reindex_mul_reindex_mid id1 e e (U * Q) (Za * Q)⁻¹,
      reindex_mul_reindex_mid e id1 e (virtualAugmentedG ell) Kaug,
      ← reindex_add]
  have haug_stable :
      (virtualAugmentedF Lam ell c theta1 theta2 L +
        virtualAugmentedG ell * Kaug).IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_reindex_iff e, ← haug_eq]
    exact hFaGaK'_stable
  let Kchi : Matrix (Fin 1) (Fin n) ℝ :=
    Kaug * Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) 0
  have hK_eq :
      K = Kaug * Matrix.fromRows 0 (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := rfl
  have hKaug : Kaug = Matrix.fromCols Kchi K := by
    rw [hK_eq]
    ext i (k | l) <;>
      simp [Kchi, Matrix.mul_apply, Matrix.one_apply]
  have hblocks :
      virtualAugmentedF Lam ell c theta1 theta2 L + virtualAugmentedG ell * Kaug =
        Matrix.fromBlocks Lam 0 (outputFilterD ell c * L + outputFilterG ell * Kchi)
          (outputFilterF Lam ell theta1 theta2 + outputFilterG ell * K) := by
    rw [hKaug]
    ext (i | j) (k | l) <;>
      simp [virtualAugmentedF, virtualAugmentedG, Matrix.mul_apply]
  rw [hblocks, Matrix.isHurwitzStable_iff, Matrix.charpoly_fromBlocks_zero₁₂] at haug_stable
  have hFGK_stable :
      (outputFilterF Lam ell theta1 theta2 + outputFilterG ell * K).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    exact haug_stable z (by simp [hz])
  exact ⟨hFGK_stable,
    outputClosedLoopMatrix_isHurwitzStable (isHurwitzStable_diagonal_neg hlam_pos) hPi hFGK_stable⟩

/-- **Theorem 2, part 2b (`\label{thm:output}`, global exponential stability)**:
under Assumption `\ref{hyp:ctrb_obs}` and Algorithm `\ref{alg:input_output_data}` filter tuning,
for any solution `Q` of `\eqref{eq:LMI_output}`, the origin `(x, \hat{\zeta}_c) = 0` of the
closed-loop interconnection of plant `\eqref{eq:plant_output}` and dynamic controller
`\eqref{eq:controller_output}` with `K = U Q (Z_a Q)⁻¹ [0; I_{2n}]` is globally exponentially
stable regardless of the initial controller filter state `\hat{\zeta}_c(0)`. -/
theorem thm_output_globallyExpStable {n N : ℕ}
    {T T_s : ℝ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c lam ell : Fin n → ℝ}
    (hctrlA : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hobsA : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hlam_pos : ∀ i, 0 < lam i) (hlam_inj : Function.Injective lam) (hell : ∀ i, ell i ≠ 0)
    {u y : ℝ → Fin 1 → ℝ} {x : ℝ → Fin n → ℝ}
    {z_hat z_hat_dot : ℝ → Fin n ⊕ Fin n → ℝ} {chi chi_dot : ℝ → Fin n → ℝ}
    (hx : IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u x)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, y t = Matrix.replicateRow (Fin 1) c *ᵥ x t)
    (hz : IsInputStateTrajectoryOn T
      (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ -lam i)) 0 0
        (Matrix.diagonal (fun i ↦ -lam i)))
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0 (Matrix.replicateCol (Fin 1) ell))
      (fun t ↦ Sum.elim (y t) (u t)) z_hat)
    (hz0 : z_hat 0 = 0)
    (hz' : ∀ k : Fin N,
      HasDerivWithinAt z_hat (z_hat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    (hchi : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt chi (Matrix.diagonal (fun i ↦ -lam i) *ᵥ chi t) (Set.Icc 0 T) t)
    (hchi0 : chi 0 = fun _ ↦ 1)
    (hchi' : ∀ k : Fin N,
      HasDerivWithinAt chi (chi_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    {Q : Matrix (Fin N) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ}
    (hQ : isOutputDataLMISol
      (sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t)))
      (sampleBatch T_s N (fun t ↦ Sum.elim (chi_dot t) (z_hat_dot t))) Q) :
    let Lam : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ -lam i)
    let K := outputDataGain (sampleBatch T_s N u)
      (sampleBatch T_s N (fun t ↦ Sum.elim (chi t) (z_hat t))) Q
    IsGloballyExpStable (outputClosedLoopMatrix A b c Lam ell K) := by
  obtain ⟨Pi1, Pi2, theta1, theta2, hPi, _⟩ :=
    exists_outputRealizationIntertwiner_of_diagonal hctrlA hobsA hlam_inj hell
  have hcl_stable :=
    (thm_output_hurwitz hTs hNT hlam_pos hPi hx hy hz hz0 hz' hchi hchi0 hchi' hQ).2
  exact isGloballyExpStable_of_isHurwitzStable hcl_stable

end Algorithm2AndTheorem2

end Papers.arxiv_2410_24167
