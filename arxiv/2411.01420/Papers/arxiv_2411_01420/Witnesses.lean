module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_01420.CircuitProperties
public import Papers.arxiv_2411_01420.LowMemoryAnalysis

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Non-Degenerate Joint-Hypothesis Witnesses and Source-Note Counterexamples

Provides unconditional, concrete, non-degenerate joint-hypothesis witnesses on a genuine
non-commuting $d = 2$ qubit system ($\rho = |+\rangle\langle +|$, $M_0 = |0\rangle\langle 0|$,
$M_1 = |+\rangle\langle +|$ with $[M_0, M_1] \ne 0$) inhabiting every headline theorem of
Pulkit Sinha, *Dimension Independent and Computationally Efficient Shadow Tomography*
(`arXiv:2411.01420`), together with compiling counterexample witnesses for the source discrepancies
documented in `Papers/arxiv_2411_01420/README.md` (`## Formalization Notes`).

## Main results

- `isDensityMatrix_witnessRho`, `isProjector_witnessM`, `commutator_witnessM_ne_zero`,
  `expectVal_witnessM_zero`, `expectVal_witnessM_one`: non-commuting qubit witness system.
- `witness_lem_single_estimation`, `witness_thm_sample_cmpl`, `witness_cor_main`,
  `witness_main_thm`, `witness_lem_low_mem_single`, `witness_thm_smpl_cmpl_low_mem`,
  `witness_cor_low_mem`: unconditional non-vacuity instantiations of all headline theorems.
- `subGaussianNorm_literal_noExp_false`: compiling counterexample to the omitted-`\exp` /
  unrestricted-`t` literal definition at `main.tex:300`.
- `algo2_generator_norm_exceeds_one`: compiling counterexample showing
  $\|(\lambda_j / n) M_j\| = \pi > 1$ at the tail of $R$ (`main.tex:791`), repaired by
  `norm_exp_conj_projector_sub_le`.
-/

public section

noncomputable section

open Cslib.Quantum Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2411_01420

/-! ### Non-Commuting $d = 2$ Qubit Witness System -/

section QubitWitness

/-- Non-degenerate qubit density matrix $\rho = |+\rangle\langle +|$ on `Bool`. -/
def witnessRho : Matrix Bool Bool ℂ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℂ)

theorem witnessRho_apply (a b : Bool) : witnessRho a b = (1 / 2 : ℂ) := by
  rw [witnessRho, Matrix.of_apply]

theorem isDensityMatrix_witnessRho : IsDensityMatrix witnessRho := by
  refine ⟨?_, ?_⟩
  · let A : Matrix Unit Bool ℂ := Matrix.of fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have h : witnessRho = Aᴴ * A := by
      ext a b
      simp only [witnessRho_apply, A, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_unique, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  · rw [Matrix.trace, Fintype.sum_bool]
    simp only [Matrix.diag_apply, witnessRho_apply]
    norm_num

theorem isProjector_witnessRho : IsProjector witnessRho := by
  rw [isProjector_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext a b
    simp [Matrix.conjTranspose_apply, witnessRho_apply]
  · ext a b
    simp only [Matrix.mul_apply, Fintype.sum_bool, witnessRho_apply]
    norm_num

/-- Two non-commuting qubit orthogonal projectors: $M_0 = |0\rangle\langle 0|$ and
$M_1 = |+\rangle\langle +|$. -/
def witnessM : Fin 2 → Matrix Bool Bool ℂ
  | ⟨0, _⟩ => Cslib.Quantum.pureState (Cslib.Quantum.ket false)
  | ⟨1, _⟩ => witnessRho

theorem witnessM_zero_eq :
    witnessM 0 = Cslib.Quantum.pureState (Cslib.Quantum.ket false) := by
  rw [witnessM.eq_def]

theorem witnessM_one_eq : witnessM 1 = witnessRho := by
  rw [witnessM.eq_def]

theorem isProjector_witnessM (j : Fin 2) : IsProjector (witnessM j) := by
  fin_cases j
  · dsimp only
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, witnessM_zero_eq, isProjector_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian]
      ext a b
      cases a <;> cases b <;>
        simp [Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
    · ext a b
      cases a <;> cases b <;>
        simp [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  · dsimp only
    rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, witnessM_one_eq]
    exact isProjector_witnessRho

theorem isPOVMElement_witnessM (j : Fin 2) : IsPOVMElement (witnessM j) :=
  (isProjector_witnessM j).isPOVMElement

/-- The two witness projectors genuinely do not commute: $([M_0, M_1])_{0,1} = 1/2 \ne 0$. -/
theorem commutator_witnessM_ne_zero : commutator (witnessM 0) (witnessM 1) ≠ 0 := by
  intro hzero
  have hent := congrFun (congrFun hzero false) true
  rw [commutator_eq] at hent
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_bool, witnessM_zero_eq,
    witnessM_one_eq, witnessRho_apply, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply,
    Matrix.zero_apply] at hent
  norm_num at hent

theorem expectVal_witnessM_zero : expectVal witnessRho (witnessM 0) = 1 / 2 := by
  rw [expectVal_eq_re_trace, Matrix.trace, Fintype.sum_bool]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, witnessM_zero_eq,
    witnessRho_apply, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  norm_num

theorem expectVal_witnessM_one : expectVal witnessRho (witnessM 1) = 1 := by
  rw [expectVal_eq_re_trace, Matrix.trace, Fintype.sum_bool]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, witnessM_one_eq,
    witnessRho_apply]
  norm_num

end QubitWitness

/-! ### Unconditional Non-Vacuity Witnesses for All Headline Theorems -/

section HeadlineWitnesses

private lemma log_two_bounds : (0.69 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.7 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩

private lemma log_four_bounds : (1.38 : ℝ) < Real.log 4 ∧ Real.log 4 < 1.4 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have ⟨h1, h2⟩ := log_two_bounds
  rw [h4]
  exact ⟨by linarith, by linarith⟩

private lemma sqrt_two_lt : Real.sqrt 2 < 1.5 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Unconditional joint-hypothesis witness inhabiting Lemma 3.1 (`lem_single_estimation`). -/
theorem witness_lem_single_estimation :
    ((algorithm1SinglePMF witnessRho isDensityMatrix_witnessRho (witnessM 0)
        (isPOVMElement_witnessM 0) 1000 100).toOuterMeasure
      {b | (1 / 2 : ℝ) < |algorithm1Estimate b - expectVal witnessRho (witnessM 0)|}).toReal ≤
        1 / 2 := by
  have hlog := log_two_bounds.2
  refine lem_single_estimation witnessRho isDensityMatrix_witnessRho (witnessM 0)
    (isPOVMElement_witnessM 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by omega)
  norm_num; linarith

/-- Unconditional joint-hypothesis witness inhabiting Theorem 3.2 (`thm_sample_cmpl`). -/
theorem witness_thm_sample_cmpl :
    ((algorithm1PMF witnessRho isDensityMatrix_witnessRho witnessM
        isPOVMElement_witnessM 50000 2000).toOuterMeasure
      {b | (1 / 2 : ℝ) < |algorithm1Estimate (b 1) - expectVal witnessRho (witnessM 1)|}).toReal ≤
        1 / 2 := by
  have hlog := log_two_bounds.2
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  refine thm_sample_cmpl witnessRho isDensityMatrix_witnessRho witnessM isPOVMElement_witnessM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by omega) ?_ ?_ 1
  · norm_num; linarith
  · norm_num; nlinarith [Real.log_pos one_lt_two]
  · norm_num; nlinarith [Real.log_pos one_lt_two]

/-- Unconditional joint-hypothesis witness inhabiting Corollary 3.3 (`cor_main`). -/
theorem witness_cor_main :
    let k := Nat.ceil (360 * (1 / (1 / 2 : ℝ) ^ 2) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)))
    ((algorithm1PMF witnessRho isDensityMatrix_witnessRho witnessM
        isPOVMElement_witnessM 50000 k).toOuterMeasure
      {b | ∃ i : Fin 2, (1 / 2 : ℝ) <
        |algorithm1Estimate (b i) - expectVal witnessRho (witnessM i)|}).toReal ≤ 1 / 2 := by
  have hlog4 := log_four_bounds.2
  have hsq2 := sqrt_two_lt
  refine cor_main (by norm_num) witnessRho isDensityMatrix_witnessRho witnessM
    isPOVMElement_witnessM (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num
  have hpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

/-- Unconditional joint-hypothesis witness inhabiting Theorem 1.1 (`main_thm`). -/
theorem witness_main_thm :
    let k := Nat.ceil (360 * (1 / (1 / 2 : ℝ) ^ 2) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)))
    (((algorithm1PMF witnessRho isDensityMatrix_witnessRho witnessM
          isPOVMElement_witnessM 50000 k).toOuterMeasure
        {b | ∃ i : Fin 2, (1 / 2 : ℝ) <
          |algorithm1Estimate (b i) - expectVal witnessRho (witnessM i)|}).toReal ≤ 1 / 2) ∧
    (orderedProd ((List.finRange 2).map fun i ↦
        orderedProd ((List.finRange 50000).map fun r ↦
          copyRoundUnitary (witnessM i) 50000 2 k r i)) =
      orderedProd ((List.finRange 50000).map fun r ↦
        orderedProd ((List.finRange 2).map fun i ↦
          copyRoundUnitary (witnessM i) 50000 2 k r i))) := by
  have hlog4 := log_four_bounds.2
  have hsq2 := sqrt_two_lt
  have hmain := main_thm (by norm_num) witnessRho isDensityMatrix_witnessRho witnessM
    isPOVMElement_witnessM (ε := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n := 50000) (by
      norm_num
      have hpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith)
  exact ⟨hmain.1, hmain.2.1⟩

/-- Unconditional joint-hypothesis witness inhabiting Lemma A.1 (`lem_low_mem_single`). -/
theorem witness_lem_low_mem_single :
    ((algo2SinglePMF witnessRho isDensityMatrix_witnessRho (witnessM 0)
        (isProjector_witnessM 0).isHermitian 100 (by norm_num : 100 < 20000)).toOuterMeasure
      {μ | (1 / 2 : ℝ) < |algo2Estimate 100 20000 μ - expectVal witnessRho (witnessM 0)|}).toReal ≤
        1 / 2 := by
  have hlog8 : Real.log (8 : ℝ) < 2.1 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast
    linarith [log_two_bounds.2]
  have hlog8_pos : (0 : ℝ) < Real.log 8 := Real.log_pos (by norm_num)
  refine lem_low_mem_single isDensityMatrix_witnessRho (isProjector_witnessM 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · norm_num; linarith
  · norm_num
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Unconditional joint-hypothesis witness inhabiting Theorem A.2 (`thm_smpl_cmpl_low_mem`). -/
theorem witness_thm_smpl_cmpl_low_mem :
    ((algo2PMF witnessRho isDensityMatrix_witnessRho witnessM isProjector_witnessM 1000000
        (by norm_num : 200000 < 2 * 1000000 ^ 2)).toOuterMeasure
      {μ | (1 / 2 : ℝ) <
        |algo2Estimate 1000000 (2 * 1000000 ^ 2) (μ 1) -
          expectVal witnessRho (witnessM 1)|}).toReal ≤ 1 / 2 := by
  have ⟨hlog_lo, hlog_hi⟩ := log_two_bounds
  refine thm_smpl_cmpl_low_mem isDensityMatrix_witnessRho isProjector_witnessM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ 1
  · norm_num; linarith
  · norm_num
    rw [show (1 / 180 : ℝ) * (250000000000 / Real.log 2) = (250000000000 / 180) / Real.log 2 by
        ring,
      le_div_iff₀ (by linarith)]
    linarith
  · norm_num; linarith
  · norm_num; linarith

/-- Unconditional joint-hypothesis witness inhabiting the simultaneous Algorithm 2 corollary
(`cor_low_mem`). -/
theorem witness_cor_low_mem :
    let p := Nat.ceil (26000 * (2 : ℝ) * (1 / (1 / 2 : ℝ) ^ 2) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)))
    let N := 2 * 50000 ^ 2
    have hpN : p < N := by
      have hlog4 := log_four_bounds.2
      have hp_le : (p : ℝ) < 26000 * 2 * 4 * 1.4 + 1 := by
        have hceil : (p : ℝ) <
            26000 * (2 : ℝ) * (1 / (1 / 2 : ℝ) ^ 2) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) + 1 :=
          Nat.ceil_lt_add_one
            (by positivity : 0 ≤ 26000 * (2 : ℝ) * (1 / (1 / 2 : ℝ) ^ 2) *
              Real.log ((2 : ℝ) / (1 / 2 : ℝ)))
        have : 26000 * (2 : ℝ) * (1 / (1 / 2 : ℝ) ^ 2) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) <
            26000 * 2 * 4 * 1.4 := by norm_num; linarith
        linarith
      exact Nat.cast_lt (α := ℝ).mp (by dsimp only [N]; push_cast; linarith)
    ((algo2PMF witnessRho isDensityMatrix_witnessRho witnessM isProjector_witnessM 50000
        hpN).toOuterMeasure
      {μ | ∃ i : Fin 2, (1 / 2 : ℝ) <
        |algo2Estimate 50000 N (μ i) - expectVal witnessRho (witnessM i)|}).toReal ≤ 1 / 2 := by
  have hlog4 := log_four_bounds.2
  have hsq2 := sqrt_two_lt
  exact cor_low_mem (by norm_num) isDensityMatrix_witnessRho isProjector_witnessM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n := 50000) (by
      norm_num
      have hpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith)

end HeadlineWitnesses

/-! ### Compiling Counterexample Witnesses for `## Formalization Notes` -/

section FormalizationNoteWitnesses

/-- Compiling counterexample to the literal omitted-`\exp` / unrestricted-`t` sub-Gaussian norm
formula at `main.tex:300`:
1. Without `t > 0`, the literal set $\{t \in \mathbb{R} : \mathbb{E}[X^2 / t^2] \le 2\}$ for
   $X \equiv 1$ contains every $t \le -1$, so it is unbounded below in $\mathbb{R}$.
2. Even restricting to $t > 0$, omitting `\exp` gives
   $\inf\{t > 0 : 1/t^2 \le 2\} = 1/\sqrt{2} < 1$, whereas the true Orlicz $\psi_2$-norm
   `subGaussianNorm (fun _ ↦ 1) (Measure.dirac ())` is strictly greater than $1$ (as $e^1 > 2$). -/
theorem subGaussianNorm_literal_noExp_false :
    (∀ M : ℝ, ∃ t : ℝ, t < M ∧ (∫ _ : Unit, (1 : ℝ) ^ 2 / t ^ 2 ∂(Measure.dirac ())) ≤ 2) ∧
      ((Real.sqrt 2)⁻¹ < 1 ∧
        ENNReal.ofReal 1 < subGaussianNorm (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ())) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M
    refine ⟨min (M - 1) (-1), lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    rw [integral_dirac]
    have ht : min (M - 1) (-1) ≤ -1 := min_le_right _ _
    have hsq : 1 ≤ (min (M - 1) (-1)) ^ 2 := by nlinarith
    have hdiv : (1 : ℝ) ^ 2 / (min (M - 1) (-1)) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  · rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [lt_iff_not_ge]
    intro hle
    have hlint := lintegral_exp_div_sq_le_two_of_subGaussianNorm_le
      (X := fun _ : Unit ↦ (1 : ℝ)) (μ := Measure.dirac ())
      aemeasurable_const zero_lt_one hle
    rw [lintegral_dirac'] at hlint
    · simp only [one_pow, div_one] at hlint
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : ENNReal.ofReal 2 < ENNReal.ofReal (Real.exp 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).mpr he
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2eq] at hlint
      exact not_lt_of_ge hlint h2
    · exact measurable_const

/-- Compiling counterexample to `main.tex:791`'s claim that $\|(\lambda_j / n) M_j\| \le 1$ in
Appendix A: for every $n \ge 1$ ($N = 2 n^2$), at Fourier index $l = 0$ (where
$|\lambda_j| = \pi n$), the projector `witnessM 0` satisfies
$\|(\lambda_j / n) M_0\| = \pi > 1$. Our formalization repairs this step unconditionally via
`norm_exp_conj_projector_sub_le` without requiring $\|(\lambda_j / n) M_j\| \le 1$. -/
theorem algo2_generator_norm_exceeds_one {n : ℕ} (hn : 0 < n) :
    let N := 2 * n ^ 2
    let l0 : Fin (2 * N) := ⟨0, by positivity⟩
    1 < ‖((algo2Lambda n N l0 / (n : ℝ) : ℝ) : ℂ) • witnessM 0‖ := by
  intro N l0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiag : witnessM 0 = Matrix.diagonal (fun b : Bool ↦ if b then (0 : ℂ) else 1) := by
    ext a b
    cases a <;> cases b <;>
      simp [witnessM_zero_eq, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  have hnorm_M0 : ‖witnessM 0‖ = 1 := by
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ by cases b <;> simp
    · simpa using (norm_le_pi_norm (fun b : Bool ↦ if b then (0 : ℂ) else 1) false)
  rw [norm_smul, hnorm_M0, mul_one, Complex.norm_real, Real.norm_eq_abs, algo2Lambda_eq,
    centeredInt_eq]
  simp only [l0, N, Nat.cast_zero, zero_sub, Int.cast_neg]
  push_cast
  have heq : Real.pi * -(2 * (n : ℝ) ^ 2) / (2 * (n : ℝ)) / (n : ℝ) = -Real.pi := by
    field_simp [hn_pos.ne']
  rw [heq, abs_neg, abs_of_pos Real.pi_pos]
  linarith [Real.pi_gt_three]

end FormalizationNoteWitnesses

end Papers.arxiv_2411_01420
