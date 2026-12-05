module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.Defs

import PaperLib.Analysis.ODE.Caratheodory

/-!
# Deterministic Lyapunov ODEs, Fundamental Matrix, and Positivity Principles

Deterministic Carathéodory linear matrix ODE theory for Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`): global well-posedness and symmetry of `IsLyapunovSol` (`lyapunovSol`),
invertible fundamental matrix `fundamentalMatrix`, variation-of-constants formulas, and forward /
backward stochastic-Lyapunov positivity principles (`lines 609–621, 815–886, 1291`).

## Main declarations

- `Papers.arxiv_2412_20650.lyapunovSol`, `Papers.arxiv_2412_20650.isLyapunovSol_lyapunovSol`,
  `Papers.arxiv_2412_20650.memDetLinfty_lyapunovSol`,
  `Papers.arxiv_2412_20650.IsLyapunovSol.eqOn_lyapunovSol`,
  `Papers.arxiv_2412_20650.IsLyapunovSol.eqOn`,
  `Papers.arxiv_2412_20650.exists_isLyapunovSol`.
- `Papers.arxiv_2412_20650.fundamentalMatrix`,
  `Papers.arxiv_2412_20650.absolutelyContinuousOnInterval_fundamentalMatrix`,
  `Papers.arxiv_2412_20650.continuousOn_fundamentalMatrix`,
  `Papers.arxiv_2412_20650.memDetLinfty_fundamentalMatrix`,
  `Papers.arxiv_2412_20650.fundamentalMatrix_self`,
  `Papers.arxiv_2412_20650.ae_hasDerivAt_fundamentalMatrix`,
  `Papers.arxiv_2412_20650.isUnit_fundamentalMatrix`.
- `Papers.arxiv_2412_20650.backward_lyapunov_eq_add_integral`,
  `Papers.arxiv_2412_20650.forward_lyapunov_eq_conj_add_integral`,
  `Papers.arxiv_2412_20650.posSemidef_of_forward_lyapunov_posSemidef`,
  `Papers.arxiv_2412_20650.posDef_of_backward_stochasticLyapunov_posDef`,
  `Papers.arxiv_2412_20650.posSemidef_of_backward_stochasticLyapunov_posSemidef`,
  `Papers.arxiv_2412_20650.posDef_of_backward_lyapunov_posDef`,
  `Papers.arxiv_2412_20650.posSemidef_of_backward_lyapunov_posSemidef`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`): Section 3.2
  (`lines 609–621`), Proposition 3.3 (`lines 815–886`), and Section 4 (`line 1291`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Matrix Calculus Helpers, Lyapunov ODE, and Fundamental Transition Matrix -/

section MatrixCalculusHelpers

private lemma ac_continuousOn_normed {E : Type*} [NormedAddCommGroup E] {v : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hv : AbsolutelyContinuousOnInterval v a b) : ContinuousOn v (Icc a b) := by
  simpa only [uIcc_of_le hab] using hv.continuousOn

private lemma memDetLinfty_of_ac {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {v : ℝ → E}
    (hv : AbsolutelyContinuousOnInterval v 0 T) : MemDetLinfty T v :=
  memDetLinfty_of_continuousOn (ac_continuousOn_normed T.coe_nonneg hv)

private lemma integrableOn_zero_normed {E : Type*} [NormedAddCommGroup E] {a b : ℝ} :
    IntegrableOn (fun _ : ℝ ↦ (0 : E)) (Icc a b) := integrableOn_zero

private lemma integrableOn_norm_of_memDetLinfty {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    {v : ℝ → E} (hv : MemDetLinfty T v) : IntegrableOn (fun t ↦ ‖v t‖) (Icc (0 : ℝ) T) :=
  hv.integrableOn.norm

private lemma continuousOn_matrix_of_ac {n m : ℕ} {v : ℝ → Matrix (Fin n) (Fin m) ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : AbsolutelyContinuousOnInterval v a b) : ContinuousOn v (Icc a b) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hlip : LipschitzWith 1 (fun M : Matrix (Fin n) (Fin m) ℝ ↦ M i j) :=
    LipschitzWith.of_dist_le_mul fun M N ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Matrix.sub_apply] using
        Matrix.norm_apply_le_frobenius_norm (M - N) i j
  exact uIcc_of_le hab ▸ (hlip.comp_absolutelyContinuousOnInterval hv).continuousOn

private def matrixTransposeCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose, map_add' := fun _ _ ↦ Matrix.transpose_add _ _,
      map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ } 1
    (fun M ↦ by simp [Matrix.frobenius_norm_transpose])

private def matrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) : Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm M i j

private def matrixSingleCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ Matrix.single i j r
      map_add' := fun a b ↦ by ext i' j'; simp [Matrix.single, ite_add_zero]
      map_smul' := fun c a ↦ by ext i' j'; simp [Matrix.single] } 1
    fun r ↦ by
      change ‖Matrix.single i j r‖ ≤ 1 * ‖r‖; rw [one_mul, Matrix.frobenius_norm_def]
      have hsum : (∑ i' : Fin n, ∑ j' : Fin m, ‖Matrix.single i j r i' j'‖ ^ (2 : ℝ)) =
          ‖r‖ ^ (2 : ℝ) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
            simp [Matrix.single, hi'.symm]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
          Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Matrix.single, hj'.symm])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [Matrix.single]
      rw [hsum, ← Real.rpow_mul (norm_nonneg r)]; norm_num

@[simp] private lemma matrixTransposeCLM_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    matrixTransposeCLM n m M = Mᵀ := rfl
@[simp] private lemma matrixEntryCLM_apply {n m : ℕ} (i : Fin n) (j : Fin m)
    (M : Matrix (Fin n) (Fin m) ℝ) : matrixEntryCLM i j M = M i j := rfl
@[simp] private lemma matrixSingleCLM_apply {n m : ℕ} (i : Fin n) (j : Fin m) (r : ℝ) :
    matrixSingleCLM i j r = Matrix.single i j r := rfl
private lemma matrix_eq_sum_singleCLM {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin m, matrixSingleCLM i j (M i j) := by
  ext i' j'; simp [Matrix.sum_apply, Matrix.single, ite_and]

private lemma ac_finset_sum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i s hi ih =>
      exact ((hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun t _ ↦ by
          simp [Finset.sum_insert hi]

/-- Time derivative of matrix transposition `fun s ↦ (U s)ᵀ`. -/
theorem hasDerivAt_matrix_transpose {n m : ℕ} {U : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U' : Matrix (Fin n) (Fin m) ℝ} {t : ℝ} (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s ↦ (U s)ᵀ) U'ᵀ t :=
  (matrixTransposeCLM n m).hasFDerivAt.comp_hasDerivAt t hU

/-- Matrix transposition preserves `AbsolutelyContinuousOnInterval`. -/
theorem absolutelyContinuousOnInterval_matrix_transpose {n m : ℕ}
    {U : ℝ → Matrix (Fin n) (Fin m) ℝ} {a b : ℝ} (hU : AbsolutelyContinuousOnInterval U a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ (U s)ᵀ) a b :=
  (matrixTransposeCLM n m).lipschitzWith.comp_absolutelyContinuousOnInterval hU

private lemma hasDerivAt_matrix_mul {n k m : ℕ} {U : ℝ → Matrix (Fin n) (Fin k) ℝ}
    {V : ℝ → Matrix (Fin k) (Fin m) ℝ} {U' : Matrix (Fin n) (Fin k) ℝ}
    {V' : Matrix (Fin k) (Fin m) ℝ} {t : ℝ} (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ U s * V s) (U' * V t + U t * V') t := by
  have hij (i : Fin n) (j : Fin m) :
      HasDerivAt (fun s ↦ (U s * V s) i j) ((U' * V t + U t * V') i j) t := by
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun l _ ↦ ((matrixEntryCLM i l).hasFDerivAt.comp_hasDerivAt t hU).mul
      ((matrixEntryCLM l j).hasFDerivAt.comp_hasDerivAt t hV)
  have hsum : HasDerivAt (fun s ↦ ∑ i, ∑ j, matrixSingleCLM i j ((U s * V s) i j))
      (∑ i, ∑ j, matrixSingleCLM i j ((U' * V t + U t * V') i j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (matrixSingleCLM i j).hasFDerivAt.comp_hasDerivAt t (hij i j)
  exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    matrix_eq_sum_singleCLM (U s * V s))).congr_deriv
      (matrix_eq_sum_singleCLM (U' * V t + U t * V')).symm

private lemma absolutelyContinuousOnInterval_matrix_mul {n k m : ℕ}
    {U : ℝ → Matrix (Fin n) (Fin k) ℝ} {V : ℝ → Matrix (Fin k) (Fin m) ℝ} {a b : ℝ}
    (hU : AbsolutelyContinuousOnInterval U a b) (hV : AbsolutelyContinuousOnInterval V a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ U s * V s) a b := by
  have hij (i : Fin n) (j : Fin m) :
      AbsolutelyContinuousOnInterval (fun s ↦ (U s * V s) i j) a b := by
    simp only [Matrix.mul_apply]; exact ac_finset_sum Finset.univ fun l _ ↦
      ((matrixEntryCLM i l).lipschitzWith.comp_absolutelyContinuousOnInterval hU).mul
        ((matrixEntryCLM l j).lipschitzWith.comp_absolutelyContinuousOnInterval hV)
  exact (ac_finset_sum Finset.univ fun i _ ↦ ac_finset_sum Finset.univ fun j _ ↦
    (matrixSingleCLM i j).lipschitzWith.comp_absolutelyContinuousOnInterval (hij i j)).congr
      fun s _ ↦ (matrix_eq_sum_singleCLM (U s * V s)).symm

private def matrixQuadFormCLM {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ ⟪matVecMul M x, y⟫_ℝ
      map_add' := fun M N ↦ by rw [add_matVecMul, inner_add_left]
      map_smul' := fun c M ↦ by simp [smul_matVecMul, inner_smul_left] } (‖x‖ * ‖y‖)
    fun M ↦ by
      change ‖⟪matVecMul M x, y⟫_ℝ‖ ≤ (‖x‖ * ‖y‖) * ‖M‖
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_matVecMul_le M x) (norm_nonneg y)).trans_eq (by ring))
@[simp] private lemma matrixQuadFormCLM_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) : matrixQuadFormCLM x y M = ⟪matVecMul M x, y⟫_ℝ := rfl

private lemma clm_intervalIntegral_comm_of_memDetLinfty {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {T : ℝ≥0} {g : ℝ → E} (hg : MemDetLinfty T g) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) T) :
    L (∫ s in a..b, g s) = ∫ s in a..b, L (g s) :=
  (L.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hg.integrableOn.mono_set hsub))).symm

private lemma intervalIntegral_congr_ae_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), f s = g s) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with s hs hmem
  exact hs (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hmem))

private lemma posSemidef_intervalIntegral {n : ℕ} {T : ℝ≥0} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : MemDetLinfty T M) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) T)
    (hpsd : ∀ᵐ s ∂volume.restrict (Icc a b), (M s).PosSemidef) :
    (∫ s in a..b, M s).PosSemidef := by
  have hSymm : (∫ s in a..b, M s).IsSymm := by
    rw [Matrix.IsSymm, ← matrixTransposeCLM_apply]
    exact (clm_intervalIntegral_comm_of_memDetLinfty (matrixTransposeCLM n n) hM hab hsub).trans
      (intervalIntegral_congr_ae_of_le hab (hpsd.mono fun s hs ↦ hs.1.eq))
  refine (posSemidef_iff_isSymm_and_inner_nonneg _).mpr ⟨hSymm, fun y ↦ ?_⟩
  rw [← matrixQuadFormCLM_apply y y]
  exact (intervalIntegral.integral_nonneg_of_ae_restrict hab
    (hpsd.mono fun s hs ↦ posSemidef_inner_matVecMul_nonneg hs y)).trans_eq
    (clm_intervalIntegral_comm_of_memDetLinfty (matrixQuadFormCLM y y) hM hab hsub).symm

end MatrixCalculusHelpers

section LyapunovAndFundamentalMatrix

private lemma isCaratheodoryLipschitzOn_lyapunovRHS {n : ℕ} {T : ℝ≥0}
    {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : MemDetLinfty T A) (hQ : MemDetLinfty T Q) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (X : Matrix (Fin n) (Fin n) ℝ) ↦ -(X * A t + (A t)ᵀ * X + Q t)) 0 T
      (fun t ↦ 2 * ‖A t‖) := by
  refine ⟨T.coe_nonneg, (integrableOn_norm_of_memDetLinfty hA).const_mul 2,
    Eventually.of_forall fun _ ↦ by positivity, fun X ↦ ((((memDetLinfty_const T X).mul hA).add
      (hA.transpose.mul (memDetLinfty_const T X))).add hQ).neg.2.aestronglyMeasurable,
    by simpa using hQ.neg.integrableOn, Eventually.of_forall fun t X Y ↦ ?_⟩
  rw [show -(X * A t + (A t)ᵀ * X + Q t) - -(Y * A t + (A t)ᵀ * Y + Q t) =
    -((X - Y) * A t + (A t)ᵀ * (X - Y)) by simp [Matrix.sub_mul, Matrix.mul_sub]; abel, norm_neg]
  exact ((norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
    (Matrix.frobenius_norm_mul _ _))).trans_eq (by rw [Matrix.frobenius_norm_transpose]; ring)

/-- Totalized Carathéodory solution `Φ` of $\dot{\Phi} + \Phi A + A^\top \Phi + Q = 0$,
$\Phi(0) = -G$ (`lines 609–621` of `main.tex`). -/
def lyapunovSol {n : ℕ} (T : ℝ≥0) (A Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) : ℝ → Matrix (Fin n) (Fin n) ℝ :=
  @dite _ (MemDetLinfty T A ∧ MemDetLinfty T Q) (Classical.dec _)
    (fun h ↦ (isCaratheodoryLipschitzOn_lyapunovRHS h.1 h.2).forwardSol (-G)) (fun _ ↦ 0)

/-- Every solution of `IsLyapunovSol` is continuous on `[0, T]`. -/
theorem IsLyapunovSol.continuousOn {n : ℕ} {T : ℝ≥0} {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : IsLyapunovSol T A Q G Φ) : ContinuousOn Φ (Icc (0 : ℝ) T) :=
  continuousOn_matrix_of_ac T.coe_nonneg hΦ.1

/-- Every solution of `IsLyapunovSol` belongs to `MemDetLinfty T`. -/
theorem IsLyapunovSol.memDetLinfty {n : ℕ} {T : ℝ≥0} {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : IsLyapunovSol T A Q G Φ) : MemDetLinfty T Φ := memDetLinfty_of_ac hΦ.1

/-- `lyapunovSol T A Q G` satisfies `IsLyapunovSol` (`lines 609–621` of `main.tex`). -/
theorem isLyapunovSol_lyapunovSol {n : ℕ} {T : ℝ≥0} {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hA : MemDetLinfty T A) (hQ : MemDetLinfty T Q)
    (hQsymm : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (Q t).IsSymm) (hG : G.IsSymm) :
    IsLyapunovSol T A Q G (lyapunovSol T A Q G) := by
  have hf := isCaratheodoryLipschitzOn_lyapunovRHS hA hQ
  rw [show lyapunovSol T A Q G = hf.forwardSol (-G) from
    dite_eq_left_of_eq_true (eq_true ⟨hA, hQ⟩)]
  set Φ := hf.forwardSol (-G); have hΦ_ac := hf.absolutelyContinuousOnInterval_forwardSol (-G)
  have hΦ0 : Φ 0 = -G := hf.forwardSol_initial (-G)
  refine ⟨hΦ_ac, ?_, hΦ0, hf.ae_hasDerivAt_forwardSol (-G)⟩
  let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (Φ t)ᵀ
  have hΨ_ac := absolutelyContinuousOnInterval_matrix_transpose hΦ_ac
  have hΨ_cont := ac_continuousOn_normed T.coe_nonneg hΨ_ac
  have hΨ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Ψ (-(Ψ t * A t + (A t)ᵀ * Ψ t + Q t)) t := by
    filter_upwards [hf.ae_hasDerivAt_forwardSol (-G), hQsymm] with t hd hQt
    exact (hasDerivAt_matrix_transpose hd).congr_deriv (by
      simp only [Ψ, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, hQt.eq]; abel)
  have hΨ_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    T.coe_nonneg (hf.integrableOn_comp hΨ_cont)).mp ⟨hΨ_ac, hΨ_deriv⟩
  have heq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := -G) hΨ_cont
    (fun s hs ↦ by simpa [hΦ0, hG.eq] using hΨ_int s hs)
  exact fun _ ht ↦ heq ht

/-- `lyapunovSol T A Q G` always belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_lyapunovSol {n : ℕ} (T : ℝ≥0) (A Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) : MemDetLinfty T (lyapunovSol T A Q G) := by
  by_cases h : MemDetLinfty T A ∧ MemDetLinfty T Q
  · rw [show lyapunovSol T A Q G =
      (isCaratheodoryLipschitzOn_lyapunovRHS h.1 h.2).forwardSol (-G) from
      dite_eq_left_of_eq_true (eq_true h)]
    exact memDetLinfty_of_continuousOn
      ((isCaratheodoryLipschitzOn_lyapunovRHS h.1 h.2).continuousOn_forwardSol (-G))
  · rw [show lyapunovSol T A Q G = 0 from dite_eq_right_of_eq_false (eq_false h)]
    exact memDetLinfty_zero T

/-- Uniqueness of solutions to `IsLyapunovSol` on `[0, T]`. -/
theorem IsLyapunovSol.eqOn_lyapunovSol {n : ℕ} {T : ℝ≥0} {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : MemDetLinfty T A) (hQ : MemDetLinfty T Q) (hΦ : IsLyapunovSol T A Q G Φ) :
    EqOn Φ (lyapunovSol T A Q G) (Icc (0 : ℝ) T) := by
  have hf := isCaratheodoryLipschitzOn_lyapunovRHS hA hQ
  rw [show lyapunovSol T A Q G = hf.forwardSol (-G) from
    dite_eq_left_of_eq_true (eq_true ⟨hA, hQ⟩)]
  have hΦ_cont := ac_continuousOn_normed T.coe_nonneg hΦ.1
  have hint := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    T.coe_nonneg (hf.integrableOn_comp hΦ_cont)).mp ⟨hΦ.1, hΦ.2.2.2⟩
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := -G) hΦ_cont fun t ht ↦ by
    simpa only [hΦ.2.2.1] using hint t ht

/-- Any two Carathéodory solutions of `IsLyapunovSol T A Q G` coincide on `[0, T]`. -/
theorem IsLyapunovSol.eqOn {n : ℕ} {T : ℝ≥0} {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {Φ₁ Φ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : MemDetLinfty T A) (hQ : MemDetLinfty T Q)
    (hΦ₁ : IsLyapunovSol T A Q G Φ₁) (hΦ₂ : IsLyapunovSol T A Q G Φ₂) :
    EqOn Φ₁ Φ₂ (Icc (0 : ℝ) T) :=
  (hΦ₁.eqOn_lyapunovSol hA hQ).trans (hΦ₂.eqOn_lyapunovSol hA hQ).symm

/-- Global existence and uniqueness on `[0, T]` for `IsLyapunovSol` (`lines 609–621`). -/
theorem exists_isLyapunovSol {n : ℕ} {T : ℝ≥0} {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hA : MemDetLinfty T A) (hQ : MemDetLinfty T Q)
    (hQsymm : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (Q t).IsSymm) (hG : G.IsSymm) :
    ∃ Φ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsLyapunovSol T A Q G Φ ∧ MemDetLinfty T Φ ∧
      ∀ Ψ, IsLyapunovSol T A Q G Ψ → EqOn Ψ Φ (Icc (0 : ℝ) T) :=
  ⟨lyapunovSol T A Q G, isLyapunovSol_lyapunovSol hA hQ hQsymm hG,
    memDetLinfty_lyapunovSol T A Q G, fun _ hΨ ↦ hΨ.eqOn_lyapunovSol hA hQ⟩

private lemma isCaratheodoryLipschitzOn_leftMul {n : ℕ} {T : ℝ≥0}
    {F : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) :
    ODE.IsCaratheodoryLipschitzOn (fun t (X : Matrix (Fin n) (Fin n) ℝ) ↦ F t * X)
      0 T (fun t ↦ ‖F t‖) :=
  ⟨T.coe_nonneg, integrableOn_norm_of_memDetLinfty hF, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun X ↦ (hF.mul (memDetLinfty_const T X)).2.aestronglyMeasurable,
    by simpa only [Matrix.mul_zero] using integrableOn_zero_normed,
    Eventually.of_forall fun t X Y ↦ by
      rw [← Matrix.mul_sub]; exact Matrix.frobenius_norm_mul (F t) (X - Y)⟩

private lemma isCaratheodoryLipschitzOn_rightNegMul {n : ℕ} {T : ℝ≥0}
    {F : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) :
    ODE.IsCaratheodoryLipschitzOn (fun t (X : Matrix (Fin n) (Fin n) ℝ) ↦ -X * F t)
      0 T (fun t ↦ ‖F t‖) :=
  ⟨T.coe_nonneg, integrableOn_norm_of_memDetLinfty hF, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun X ↦ ((memDetLinfty_const T (-X)).mul hF).2.aestronglyMeasurable,
    by simpa only [neg_zero, Matrix.zero_mul] using integrableOn_zero_normed,
    Eventually.of_forall fun t X Y ↦ by
      rw [show -X * F t - -Y * F t = -(X - Y) * F t by simp [Matrix.sub_mul]; abel,
        Matrix.neg_mul, norm_neg, mul_comm]; exact Matrix.frobenius_norm_mul (X - Y) (F t)⟩

private lemma rightNegMul_forwardSol_mul_leftMul_forwardSol {n : ℕ} {T : ℝ≥0}
    {F : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (isCaratheodoryLipschitzOn_rightNegMul hF).forwardSol 1 t *
        (isCaratheodoryLipschitzOn_leftMul hF).forwardSol 1 t = 1 ∧
      (isCaratheodoryLipschitzOn_leftMul hF).forwardSol 1 t *
        (isCaratheodoryLipschitzOn_rightNegMul hF).forwardSol 1 t = 1 := by
  set Φ₀ := (isCaratheodoryLipschitzOn_leftMul hF).forwardSol 1
  set Θ₀ := (isCaratheodoryLipschitzOn_rightNegMul hF).forwardSol 1
  have hprod_ac := absolutelyContinuousOnInterval_matrix_mul
    ((isCaratheodoryLipschitzOn_rightNegMul hF).absolutelyContinuousOnInterval_forwardSol 1)
    ((isCaratheodoryLipschitzOn_leftMul hF).absolutelyContinuousOnInterval_forwardSol 1)
  have hprod_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun s ↦ Θ₀ s * Φ₀ s) 0 t := by
    filter_upwards [(isCaratheodoryLipschitzOn_rightNegMul hF).ae_hasDerivAt_forwardSol 1,
      (isCaratheodoryLipschitzOn_leftMul hF).ae_hasDerivAt_forwardSol 1] with t hdΘ hdΦ
    exact (hasDerivAt_matrix_mul hdΘ hdΦ).congr_deriv
      (by simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
  have hprod_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      T.coe_nonneg integrableOn_zero_normed).mp ⟨hprod_ac, hprod_deriv⟩
  intro t ht
  have h1 : Θ₀ t * Φ₀ t = 1 := by
    simpa [Φ₀, Θ₀, (isCaratheodoryLipschitzOn_rightNegMul hF).forwardSol_initial,
      (isCaratheodoryLipschitzOn_leftMul hF).forwardSol_initial] using hprod_eq t ht
  have hdet : IsUnit (Φ₀ t).det := IsUnit.mk0 (Φ₀ t).det fun h0 ↦ by
    have hd := congrArg Matrix.det h1; simp [Matrix.det_mul, h0] at hd
  refine ⟨h1, ?_⟩
  rw [show Θ₀ t = (Φ₀ t)⁻¹ by
    rw [← Matrix.one_mul (Φ₀ t)⁻¹, ← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.mul_one], Matrix.mul_nonsing_inv _ hdet]

/-- Fundamental matrix solution `Ψ(t) = fundamentalMatrix T F t₀ t` solving $\dot{\Psi} = F \Psi$
a.e. with $\Psi(t_0) = I$ (`lines 830–846` of `main.tex`). -/
def fundamentalMatrix {n : ℕ} (T : ℝ≥0) (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  @dite _ (MemDetLinfty T F) (Classical.dec _)
    (fun hF t ↦ (isCaratheodoryLipschitzOn_leftMul hF).forwardSol 1 t *
      (isCaratheodoryLipschitzOn_rightNegMul hF).forwardSol 1 t₀) (fun _ _ ↦ 1)

private lemma fundamentalMatrix_of_pos {n : ℕ} {T : ℝ≥0} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : MemDetLinfty T F) (t₀ : ℝ) : fundamentalMatrix T F t₀ = fun t ↦
      (isCaratheodoryLipschitzOn_leftMul hF).forwardSol 1 t *
        (isCaratheodoryLipschitzOn_rightNegMul hF).forwardSol 1 t₀ :=
  dite_eq_left_of_eq_true (eq_true hF)
private lemma fundamentalMatrix_of_neg {n : ℕ} {T : ℝ≥0} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : ¬ MemDetLinfty T F) (t₀ : ℝ) : fundamentalMatrix T F t₀ = fun _ ↦ 1 :=
  dite_eq_right_of_eq_false (eq_false hF)

/-- Absolute continuity of `fundamentalMatrix T F t₀` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_fundamentalMatrix {n : ℕ} (T : ℝ≥0)
    (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) :
    AbsolutelyContinuousOnInterval (fundamentalMatrix T F t₀) 0 T := by
  by_cases hF : MemDetLinfty T F
  · rw [fundamentalMatrix_of_pos hF]; exact absolutelyContinuousOnInterval_matrix_mul
      ((isCaratheodoryLipschitzOn_leftMul hF).absolutelyContinuousOnInterval_forwardSol 1)
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [fundamentalMatrix_of_neg hF]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Continuity of `fundamentalMatrix T F t₀` on `[0, T]`. -/
theorem continuousOn_fundamentalMatrix {n : ℕ} (T : ℝ≥0) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ : ℝ) : ContinuousOn (fundamentalMatrix T F t₀) (Icc (0 : ℝ) T) :=
  continuousOn_matrix_of_ac T.coe_nonneg (absolutelyContinuousOnInterval_fundamentalMatrix T F t₀)

/-- `fundamentalMatrix T F t₀` belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_fundamentalMatrix {n : ℕ} (T : ℝ≥0) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ : ℝ) : MemDetLinfty T (fundamentalMatrix T F t₀) :=
  memDetLinfty_of_ac (absolutelyContinuousOnInterval_fundamentalMatrix T F t₀)

/-- Normalization `fundamentalMatrix T F t₀ t₀ = 1` for `t₀ ∈ [0, T]`. -/
@[simp] theorem fundamentalMatrix_self {n : ℕ} {T : ℝ≥0} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) : fundamentalMatrix T F t₀ t₀ = 1 := by
  by_cases hF : MemDetLinfty T F
  · rw [fundamentalMatrix_of_pos hF]
    exact (rightNegMul_forwardSol_mul_leftMul_forwardSol hF t₀ ht₀).2
  · rw [fundamentalMatrix_of_neg hF]

/-- Almost-everywhere differential equation `Ψ'(t) = F(t) * Ψ(t)` for `fundamentalMatrix`. -/
theorem ae_hasDerivAt_fundamentalMatrix {n : ℕ} {T : ℝ≥0} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : MemDetLinfty T F) (t₀ : ℝ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fundamentalMatrix T F t₀) (F t * fundamentalMatrix T F t₀ t) t := by
  filter_upwards [(isCaratheodoryLipschitzOn_leftMul hF).ae_hasDerivAt_forwardSol 1] with t hd
  rw [fundamentalMatrix_of_pos hF]
  exact (hasDerivAt_matrix_mul hd (hasDerivAt_const t _)).congr_deriv (by simp [Matrix.mul_assoc])

/-- Pointwise invertibility `IsUnit (fundamentalMatrix T F t₀ t)` for `t₀, t ∈ [0, T]`. -/
theorem isUnit_fundamentalMatrix {n : ℕ} {T : ℝ≥0} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    IsUnit (fundamentalMatrix T F t₀ t) := by
  by_cases hF : MemDetLinfty T F
  · set Φ₀ := (isCaratheodoryLipschitzOn_leftMul hF).forwardSol 1
    set Θ₀ := (isCaratheodoryLipschitzOn_rightNegMul hF).forwardSol 1
    rw [fundamentalMatrix_of_pos hF]
    have ht0_p := rightNegMul_forwardSol_mul_leftMul_forwardSol hF t₀ ht₀
    have ht_p := rightNegMul_forwardSol_mul_leftMul_forwardSol hF t ht
    refine ⟨⟨Φ₀ t * Θ₀ t₀, Φ₀ t₀ * Θ₀ t, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Θ₀ t₀), ht0_p.1, Matrix.one_mul, ht_p.2]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Θ₀ t), ht_p.1, Matrix.one_mul, ht0_p.2]
  · rw [fundamentalMatrix_of_neg hF]; exact isUnit_one

/-- Backward variation-of-constants formula for $\dot{\Delta} = -(\Delta F + F^\top \Delta + N)$
on `[0, T]`. -/
theorem backward_lyapunov_eq_add_integral {n : ℕ} {T : ℝ≥0}
    {F N Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) (hN : MemDetLinfty T N)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T)
    (hΔ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Δ (-(Δ t * F t + (F t)ᵀ * Δ t + N t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) :
    Δ t₀ = (fundamentalMatrix T F t₀ T)ᵀ * Δ T * fundamentalMatrix T F t₀ T +
      ∫ s in t₀..T, (fundamentalMatrix T F t₀ s)ᵀ * N s * fundamentalMatrix T F t₀ s := by
  let Ψ := fundamentalMatrix T F t₀
  let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (Ψ s)ᵀ * Δ s * Ψ s
  have hH_ac := absolutelyContinuousOnInterval_matrix_mul
    (absolutelyContinuousOnInterval_matrix_mul
      (absolutelyContinuousOnInterval_matrix_transpose
        (absolutelyContinuousOnInterval_fundamentalMatrix T F t₀)) hΔ_ac)
    (absolutelyContinuousOnInterval_fundamentalMatrix T F t₀)
  have hΨ_mem := memDetLinfty_fundamentalMatrix T F t₀
  have hH_deriv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt H (-((Ψ s)ᵀ * N s * Ψ s)) s := by
    filter_upwards [ae_hasDerivAt_fundamentalMatrix hF t₀, hΔ_deriv] with s hdΨ hdΔ
    exact (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hdΨ) hdΔ) hdΨ).congr_deriv (by
        simp only [Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_assoc]; abel)
  have hsub :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      T.coe_nonneg ((hΨ_mem.transpose.mul hN).mul hΨ_mem).neg.integrableOn).mp
      ⟨hH_ac, hH_deriv⟩ t₀ ht₀
  simpa [H, Ψ, fundamentalMatrix_self ht₀, sub_neg_eq_add] using hsub

/-- Forward variation-of-constants formula (`lines 847–849` of `main.tex`). -/
theorem forward_lyapunov_eq_conj_add_integral {n : ℕ} {T : ℝ≥0}
    {F N Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) (hN : MemDetLinfty T N)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T)
    (hΔ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Δ (-(Δ t * F t + (F t)ᵀ * Δ t - N t)) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let Φ := fundamentalMatrix T F 0
    Δ t = ((Φ t)⁻¹)ᵀ * (Δ 0 + ∫ s in (0 : ℝ)..t, (Φ s)ᵀ * N s * Φ s) * (Φ t)⁻¹ := by
  intro Φ
  let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (Φ s)ᵀ * Δ s * Φ s
  have hH_ac := absolutelyContinuousOnInterval_matrix_mul
    (absolutelyContinuousOnInterval_matrix_mul
      (absolutelyContinuousOnInterval_matrix_transpose
        (absolutelyContinuousOnInterval_fundamentalMatrix T F 0)) hΔ_ac)
    (absolutelyContinuousOnInterval_fundamentalMatrix T F 0)
  have hΦ_mem := memDetLinfty_fundamentalMatrix T F 0
  have hH_deriv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt H ((Φ s)ᵀ * N s * Φ s) s := by
    filter_upwards [ae_hasDerivAt_fundamentalMatrix hF 0, hΔ_deriv] with s hdΦ hdΔ
    exact (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hdΦ) hdΔ) hdΦ).congr_deriv (by
        simp only [Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel)
  have hadd := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    T.coe_nonneg ((hΦ_mem.transpose.mul hN).mul hΦ_mem).integrableOn).mp ⟨hH_ac, hH_deriv⟩ t ht
  have hadd' : H t = Δ 0 + ∫ s in (0 : ℝ)..t, (Φ s)ᵀ * N s * Φ s := by
    simpa [H, Φ] using hadd
  have hdet := (Matrix.isUnit_iff_isUnit_det (Φ t)).mp
    (isUnit_fundamentalMatrix (F := F) ⟨le_rfl, T.coe_nonneg⟩ ht)
  have hdetT : IsUnit (Φ t)ᵀ.det := by simpa only [Matrix.det_transpose] using hdet
  rw [← hadd']
  calc Δ t = ((Φ t)ᵀ⁻¹ * (Φ t)ᵀ) * Δ t * (Φ t * (Φ t)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
          Matrix.mul_one]
    _ = ((Φ t)⁻¹)ᵀ * H t * (Φ t)⁻¹ := by simp [H, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- Forward symmetric linear matrix ODE positivity principle (`lines 830–850` of `main.tex`). -/
theorem posSemidef_of_forward_lyapunov_posSemidef {n : ℕ} {T : ℝ≥0}
    {F N Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) (hN : MemDetLinfty T N)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T)
    (hΔ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Δ (-(Δ t * F t + (F t)ᵀ * Δ t - N t)) t)
    (hN_psd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (N t).PosSemidef)
    (hΔ0 : (Δ 0).PosSemidef) : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).PosSemidef := by
  intro t ht; rw [forward_lyapunov_eq_conj_add_integral hF hN hΔ_ac hΔ_deriv ht]
  set Φ := fundamentalMatrix T F 0
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have hΦ_mem := memDetLinfty_fundamentalMatrix T F 0
  have hpsd_int := posSemidef_intervalIntegral ((hΦ_mem.transpose.mul hN).mul hΦ_mem) ht.1 hsub <|
    (ae_restrict_of_ae_restrict_of_subset hsub hN_psd).mono fun s hs ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hs.conjTranspose_mul_mul_same (Φ s)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hΔ0.add hpsd_int).conjTranspose_mul_mul_same (Φ t)⁻¹

/-- **Backward Stochastic-Lyapunov Strict Positivity Principle**
(`lines 867–886` of `main.tex`). -/
theorem posDef_of_backward_stochasticLyapunov_posDef {n : ℕ} {T : ℝ≥0}
    {F G M Δ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : MemDetLinfty T F) (hG : MemDetLinfty T G) (hM : MemDetLinfty T M)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T) (hΔ_symm : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm)
    (hΔ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Δ (-(Δ t * F t + (F t)ᵀ * Δ t + (G t)ᵀ * Δ t * G t + M t)) t)
    (hM_psd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (M t).PosSemidef)
    (hΔT : (Δ T).PosDef) : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).PosDef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun t ht ↦ (posDef_iff_isSymm_and_inner_pos (Δ t)).mpr
      ⟨hΔ_symm t ht, fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hΔ_cont := ac_continuousOn_normed T.coe_nonneg hΔ_ac
  let N : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (G s)ᵀ * Δ s * G s + M s
  have hN_mem : MemDetLinfty T N := ((hG.transpose.mul (memDetLinfty_of_ac hΔ_ac)).mul hG).add hM
  by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hnot_pd₁⟩ := hnot
  let S : Set ℝ := { t ∈ Icc (0 : ℝ) T |
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪matVecMul (Δ t) x, x⟫_ℝ ≤ 0 }
  have hmem_S_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ¬ (Δ t).PosDef ↔ t ∈ S := by
    rw [posDef_iff_isSymm_and_inner_pos]; simp only [hΔ_symm t ht, true_and, not_forall, not_lt]
    refine ⟨fun ⟨x, hx, hle⟩ ↦ ?_, fun ⟨_, x, hx_sp, hle⟩ ↦ ⟨x, fun hx0 ↦ by
      rw [Metric.mem_sphere, hx0, dist_self] at hx_sp; norm_num at hx_sp, hle⟩⟩
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact ⟨ht, ‖x‖⁻¹ • x, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ hnx.ne'], by
      rw [matVecMul_smul, inner_smul_left, inner_smul_right, conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnx.le)
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnx.le) hle)⟩
  have ht₁S : t₁ ∈ S := (hmem_S_iff ht₁).mp hnot_pd₁
  have hS_bdd : BddAbove S := ⟨T, fun _ h ↦ h.1.2⟩
  let t₀ := sSup S
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) T :=
    ⟨ht₁.1.trans (le_csSup hS_bdd ht₁S), csSup_le ⟨t₁, ht₁S⟩ fun _ h ↦ h.1.2⟩
  have ht₀S : t₀ ∈ S := by
    by_cases hmem : t₀ ∈ S
    · exact hmem
    · choose s hsS hs_gt using fun k : ℕ ↦ exists_lt_of_lt_csSup ⟨t₁, ht₁S⟩
        (show t₀ - 1 / (k + 1 : ℝ) < sSup S by
          change t₀ - 1 / (k + 1 : ℝ) < t₀
          linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
      have hs_lim : Tendsto s atTop (𝓝 t₀) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [le_csSup hS_bdd (hsS k)])]
          linarith [hs_gt k]) tendsto_one_div_add_atTop_nhds_zero_nat
      choose x hx_sp hx_le using fun k ↦ (hsS k).2
      obtain ⟨x₀, hx₀_sp, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hx_sp
      have hΔ_lim : Tendsto (fun k ↦ Δ (s (φ k))) atTop (𝓝 (Δ t₀)) :=
        (hΔ_cont t₀ ht₀_Icc).tendsto.comp <|
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hs_lim.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun k ↦ (hsS (φ k)).1)
      have hmv_lim : Tendsto (fun k ↦ matVecMul (Δ (s (φ k))) (x (φ k)))
          atTop (𝓝 (matVecMul (Δ t₀) x₀)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hzero_lim : Tendsto (fun k ↦ ‖Δ (s (φ k)) - Δ t₀‖ * 1 + ‖Δ t₀‖ * ‖x (φ k) - x₀‖)
            atTop (𝓝 0) := by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hΔ_lim).mul_const 1).add
            ((tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).const_mul ‖Δ t₀‖)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero_lim
        have hnorm1 : ‖x (φ k)‖ = 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hx_sp (φ k)
        calc ‖matVecMul (Δ (s (φ k))) (x (φ k)) - matVecMul (Δ t₀) x₀‖
            = ‖matVecMul (Δ (s (φ k)) - Δ t₀) (x (φ k)) + matVecMul (Δ t₀) (x (φ k) - x₀)‖ := by
              rw [sub_matVecMul, matVecMul_sub]; abel_nf
          _ ≤ ‖Δ (s (φ k)) - Δ t₀‖ * 1 + ‖Δ t₀‖ * ‖x (φ k) - x₀‖ := by
              rw [← hnorm1]; exact (norm_add_le _ _).trans
                (add_le_add (norm_matVecMul_le _ _) (norm_matVecMul_le _ _))
      exact ⟨ht₀_Icc, x₀, hx₀_sp, le_of_tendsto (Filter.Tendsto.inner (𝕜 := ℝ) hmv_lim hφ_lim)
        (Eventually.of_forall fun k ↦ hx_le (φ k))⟩
  have ht₀_lt : t₀ < (T : ℝ) := lt_of_le_of_ne ht₀_Icc.2 fun hEq ↦ by
    rw [hEq] at ht₀S; exact (hmem_S_iff ⟨T.coe_nonneg, le_rfl⟩).mpr ht₀S hΔT
  have hpsd_Ioc : ∀ s ∈ Ioc t₀ (T : ℝ), (Δ s).PosSemidef := fun s hs ↦
    (not_not.mp ((hmem_S_iff ⟨ht₀_Icc.1.trans hs.1.le, hs.2⟩).not.mpr
      fun hsS ↦ hs.1.not_ge (le_csSup hS_bdd hsS))).posSemidef
  have hrep := backward_lyapunov_eq_add_integral hF hN_mem hΔ_ac
    (hΔ_deriv.mono fun s hs ↦ hs.congr_deriv (by simp [N, add_assoc])) ht₀_Icc
  set Ψ := fundamentalMatrix T F t₀
  have hΨT_inj : Function.Injective (Ψ T).mulVec := fun u v huv ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det (Ψ T)).mp
      (isUnit_fundamentalMatrix (F := F) ht₀_Icc ⟨T.coe_nonneg, le_rfl⟩)
    calc u = (Ψ T)⁻¹ *ᵥ ((Ψ T) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = v := by rw [huv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hterm_pd : ((Ψ T)ᵀ * Δ T * Ψ T).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΔT.conjTranspose_mul_mul_same hΨT_inj
  have hsub : Icc t₀ (T : ℝ) ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left ht₀_Icc.1
  have hΨ_mem := memDetLinfty_fundamentalMatrix T F t₀
  have hN_psd_sub : ∀ᵐ s ∂volume.restrict (Icc t₀ (T : ℝ)), ((Ψ s)ᵀ * N s * Ψ s).PosSemidef := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hM_psd,
      (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ t₀)] with s hsM hs_ne hs
    have hGΔG : ((G s)ᵀ * Δ s * G s).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hpsd_Ioc s ⟨hs.1.lt_of_ne' hs_ne, hs.2⟩).conjTranspose_mul_mul_same (G s)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hGΔG.add (hsM (hsub hs))).conjTranspose_mul_mul_same (Ψ s)
  have hint_psd := posSemidef_intervalIntegral ((hΨ_mem.transpose.mul hN_mem).mul hΨ_mem)
    ht₀_lt.le hsub hN_psd_sub
  exact (hmem_S_iff ht₀_Icc).mpr ht₀S (by rw [hrep]; exact hterm_pd.add_posSemidef hint_psd)

/-- **Backward Stochastic-Lyapunov Positivity Principle** (`lines 867–886` of `main.tex`). -/
theorem posSemidef_of_backward_stochasticLyapunov_posSemidef {n : ℕ} {T : ℝ≥0}
    {F G M Δ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : MemDetLinfty T F) (hG : MemDetLinfty T G) (hM : MemDetLinfty T M)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T) (hΔ_symm : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm)
    (hΔ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Δ (-(Δ t * F t + (F t)ᵀ * Δ t + (G t)ᵀ * Δ t * G t + M t)) t)
    (hM_psd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (M t).PosSemidef)
    (hΔT : (Δ T).PosSemidef) : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).PosSemidef := by
  obtain ⟨CF, _, hCF⟩ := hF.exists_ae_norm_le; obtain ⟨CG, _, hCG⟩ := hG.exists_ae_norm_le
  let c₀ : ℝ := 2 * CF + CG ^ 2 + 1
  let w : ℝ → ℝ := fun t ↦ Real.exp (c₀ * ((T : ℝ) - t))
  have hw_ac :
      AbsolutelyContinuousOnInterval (fun t ↦ w t • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 T :=
    (((Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))).smul
      contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have hw_mem := memDetLinfty_of_ac hw_ac
  have hpert : ∀ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) T, (Δ t + (ε * w t) • 1).PosDef := by
    intro ε hε
    let wε : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (ε * w t) • 1
    let Δε : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Δ t + wε t
    let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ c₀ • 1 - (F t + (F t)ᵀ + (G t)ᵀ * G t)
    let Mε : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ M t + wε t * R t
    have hR_mem :=
      (memDetLinfty_const T (c₀ • 1)).sub ((hF.add hF.transpose).add (hG.transpose.mul hG))
    have hwε_ac : AbsolutelyContinuousOnInterval wε 0 T := by
      simpa only [wε, smul_smul] using hw_ac.const_smul ε
    have hwε_mem : MemDetLinfty T wε := by simpa only [wε, smul_smul] using hw_mem.smul ε
    have hΔε_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt Δε (-(Δε t * F t + (F t)ᵀ * Δε t + (G t)ᵀ * Δε t * G t + Mε t)) t := by
      filter_upwards [hΔ_deriv] with t hdΔ
      have hd_sc : HasDerivAt (fun s ↦ ε * w s) (-(ε * w t * c₀)) t := by
        simpa [w, mul_assoc, mul_comm, mul_left_comm] using
          (((hasDerivAt_const t (T : ℝ)).sub (hasDerivAt_id t)).const_mul c₀).exp.const_mul ε
      refine (hdΔ.add (hd_sc.smul_const (1 : Matrix (Fin n) (Fin n) ℝ))).congr_deriv ?_
      simp only [Δε, wε, Mε, R, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, smul_smul]; ext i j; simp; ring
    have hMε_psd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (Mε t).PosSemidef := by
      filter_upwards [hM_psd, hCF, hCG] with t htM htF htG
      have hR_symm : (R t).IsSymm := by
        rw [Matrix.IsSymm]; simp only [R, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_one, Matrix.transpose_add, Matrix.transpose_transpose,
          Matrix.transpose_mul]; rw [add_comm (F t)ᵀ (F t)]
      have hR_psd : (R t).PosSemidef := (posSemidef_iff_isSymm_and_inner_nonneg (R t)).mpr
        ⟨hR_symm, fun x ↦ by
          have hFx : ⟪matVecMul (F t) x, x⟫_ℝ ≤ CF * ‖x‖ ^ 2 :=
            (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
              ((norm_matVecMul_le (F t) x).trans (mul_le_mul_of_nonneg_right htF
                (norm_nonneg x))) (norm_nonneg x)).trans_eq (by ring))
          have hFTx : ⟪matVecMul (F t)ᵀ x, x⟫_ℝ = ⟪matVecMul (F t) x, x⟫_ℝ := by
            rw [inner_matVecMul_left, Matrix.transpose_transpose, real_inner_comm]
          have hGx : ⟪matVecMul ((G t)ᵀ * G t) x, x⟫_ℝ ≤ CG ^ 2 * ‖x‖ ^ 2 := by
            rw [← matVecMul_matVecMul, inner_matVecMul_left, Matrix.transpose_transpose,
              real_inner_self_eq_norm_sq]
            have hle :=
              (norm_matVecMul_le (G t) x).trans (mul_le_mul_of_nonneg_right htG (norm_nonneg x))
            nlinarith [norm_nonneg (matVecMul (G t) x), norm_nonneg x]
          simp only [R, sub_matVecMul, add_matVecMul, smul_matVecMul, one_matVecMul,
            inner_sub_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
            conj_trivial, hFTx]
          dsimp only [c₀]; nlinarith [sq_nonneg ‖x‖]⟩
      have hsc_nn : 0 ≤ ε * w t := mul_nonneg hε.le (Real.exp_pos _).le
      have hR_smul : ((ε * w t) • R t).PosSemidef := hR_psd.smul hsc_nn
      exact htM.add (by simpa only [wε, Matrix.smul_mul, Matrix.one_mul] using hR_smul)
    have hΔεT : (Δε T).PosDef := by
      dsimp only [Δε, wε]; rw [show w T = 1 by simp [w], mul_one]
      exact Matrix.PosDef.posSemidef_add hΔT (Matrix.PosDef.one.smul hε)
    exact posDef_of_backward_stochasticLyapunov_posDef hF hG (hM.add (hwε_mem.mul hR_mem))
      (hΔ_ac.add hwε_ac) (fun t ht ↦ (hΔ_symm t ht).add (Matrix.isSymm_one.smul (ε * w t)))
      hΔε_deriv hMε_psd hΔεT
  intro t ht
  refine (posSemidef_iff_isSymm_and_inner_nonneg (Δ t)).mpr ⟨hΔ_symm t ht, fun x ↦ ?_⟩
  by_contra hneg; push Not at hneg
  let ε : ℝ := -⟪matVecMul (Δ t) x, x⟫_ℝ / (2 * (w t * ‖x‖ ^ 2 + 1))
  have hw_pos : 0 < w t := Real.exp_pos _
  have hden : 0 < w t * ‖x‖ ^ 2 + 1 := by positivity
  have hnn := posSemidef_inner_matVecMul_nonneg
    (hpert ε (div_pos (by linarith) (by positivity)) t ht).posSemidef x
  rw [add_matVecMul, smul_matVecMul, one_matVecMul, inner_add_left, inner_smul_left,
    real_inner_self_eq_norm_sq, conj_trivial] at hnn
  have hmul := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith) :
    (w t * ‖x‖ ^ 2) / (w t * ‖x‖ ^ 2 + 1) ≤ 1)
    (show 0 ≤ -⟪matVecMul (Δ t) x, x⟫_ℝ / 2 by linarith)
  have heq : (-⟪matVecMul (Δ t) x, x⟫_ℝ / 2) * ((w t * ‖x‖ ^ 2) / (w t * ‖x‖ ^ 2 + 1)) =
      ε * w t * ‖x‖ ^ 2 := by dsimp only [ε]; field_simp [hden.ne']
  linarith

/-- **Symmetric Backward Linear Matrix ODE Strict Positivity Principle**
(`lines 815–886, 1291` of `main.tex`). -/
theorem posDef_of_backward_lyapunov_posDef {n : ℕ} {T : ℝ≥0}
    {F M Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) (hM : MemDetLinfty T M)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T) (hΔ_symm : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm)
    (hΔ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Δ (-(Δ t * F t + (F t)ᵀ * Δ t + M t)) t)
    (hM_psd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (M t).PosSemidef)
    (hΔT : (Δ T).PosDef) : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).PosDef :=
  posDef_of_backward_stochasticLyapunov_posDef hF (memDetLinfty_zero T) hM hΔ_ac hΔ_symm
    (by simpa using hΔ_deriv) hM_psd hΔT

/-- **Symmetric Backward Linear Matrix ODE Positivity Principle**
(`lines 815–886, 1291` of `main.tex`). -/
theorem posSemidef_of_backward_lyapunov_posSemidef {n : ℕ} {T : ℝ≥0}
    {F M Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : MemDetLinfty T F) (hM : MemDetLinfty T M)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T) (hΔ_symm : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm)
    (hΔ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Δ (-(Δ t * F t + (F t)ᵀ * Δ t + M t)) t)
    (hM_psd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (M t).PosSemidef)
    (hΔT : (Δ T).PosSemidef) : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).PosSemidef :=
  posSemidef_of_backward_stochasticLyapunov_posSemidef hF (memDetLinfty_zero T) hM hΔ_ac hΔ_symm
    (by simpa using hΔ_deriv) hM_psd hΔT

end LyapunovAndFundamentalMatrix

end Papers.arxiv_2412_20650

end
