module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marieke Heidema, Henk van Waarde, Bart
   Besselink, "Learning in memristive electrical circuits", arXiv:2409.15136v1,
   https://arxiv.org/abs/2409.15136v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2409_15136.Reading
public import Papers.arxiv_2409_15136.Writing

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Applications of Memristive Crossbar Arrays: Matrix-Vector Products and Least Squares

Formalization of Section V (`Applications/MatrixProduct.tex` and `Applications/LeastSquares.tex`)
of H. M. Heidema, H. J. van Waarde, and B. Besselink, *Learning in Memristive Electrical Circuits*
(`arXiv:2409.15136`).

## Main declarations

- **Matrix-vector products (`Applications/MatrixProduct.tex`)**: `matVecInput`, `matVecInput_def`,
  `matVecInput_inl`, `matVecInput_inr`, `intervalIntegrable_matVecInput`,
  `crossbarFlux_matVecInput_at_center`, `crossbarFlux_matVecInput_of_ge`,
  `isCrossbarSolution_matVecInput`, `matVecCurrent_at_center`, `approximate_matVec_after_writing`,
  `split_matrix_sub_pos`, `split_matVec_sqrtAddCharge`, `split_matVec_arbitrary_sqrtAddCharge`.
- **Grounded-column currents and least squares (`Applications/LeastSquares.tex`)**:
  `groundedCols_current_eq_neg_transpose_mulVec`, `pinv_toEuclideanLin_eq_moorePenroseInverse`,
  `isLeastSquaresSol_neg_pinv_mulVec`, `unique_leastSquares_of_mulVec_injective`,
  `unique_leastSquares_of_rank_eq`.
- **Counterexample for single-crossbar overdetermined least squares**:
  `leastSquares_singleCrossbar_counterexample`.
- **Repaired least-squares formulations**: `groundedCols_pinv_of_mem_range`,
  `groundedCols_pinv_of_vecMul_injective`, `groundedCols_inv_of_square`,
  `groundedColsRowPulseInput`, `groundedColsRowPulseInput_def`, `groundedColsRowPulseInput_inl`,
  `groundedColsRowPulseInput_inr`, `groundedColsRowPulse_colCurrent_at_center`,
  `normalEqFeedbackInput`, `normalEqFeedbackInput_def`, `normalEqFeedbackInput_inl`,
  `normalEqFeedbackInput_inr`, `intervalIntegrable_normalEqFeedbackInput`,
  `crossbarFlux_normalEqFeedbackInput_at_center`, `crossbarFlux_normalEqFeedbackInput_of_ge`,
  `normalEqCrossbar_colCurrent_at_center`, `normalEqCrossbarSolution_eq_neg_pinv_mulVec`.
- **Joint intended-domain benchmark**: `intendedDomain_twoByTwo_benchmark`.

## Source correspondence

- `Applications/MatrixProduct.tex`: Eq. `\eqref{eqn: application 1}` (`matVecInput`),
  one-step evaluation (`crossbarFlux_matVecInput_at_center`, `crossbarFlux_matVecInput_of_ge`,
  `matVecCurrent_at_center`), post-writing error bound (`approximate_matVec_after_writing`),
  and Remark 5 (`split_matrix_sub_pos`, `split_matVec_sqrtAddCharge`,
  `split_matVec_arbitrary_sqrtAddCharge`).
- `Applications/LeastSquares.tex`: Eq. `\eqref{eqn: reading current sources}`
  (`groundedCols_current_eq_neg_transpose_mulVec`), Euclidean least-squares bridge
  (`pinv_toEuclideanLin_eq_moorePenroseInverse`, `isLeastSquaresSol_neg_pinv_mulVec`,
  `unique_leastSquares_of_mulVec_injective`), counterexample to lines 12–22
  (`leastSquares_singleCrossbar_counterexample`), and repaired single-array and normal-equation
  two-array circuits (`groundedCols_pinv_of_vecMul_injective`, `groundedCols_inv_of_square`,
  `normalEqCrossbarSolution_eq_neg_pinv_mulVec`).

## Formalization notes

- `Applications/LeastSquares.tex` (lines 12–22) claims that applying column current pulses
  `J_l^A(t) = f_l(t)` to a single grounded-column crossbar array (`P^A = 0`) realizing a full
  column-rank matrix `A : Matrix (Fin m) (Fin n) ℝ` yields row voltages `P^B(s) = -A† b` at `t = s`
  solving `min_x ‖A x + b‖₂`. This fails whenever `m > n`: (1) `P^B(s)` has `m` coordinates whereas
  `-A† b` has `n` coordinates (`b : Fin m → ℝ`), while the column currents `J^A` have `n`
  coordinates; and (2) Eq. `\eqref{eqn: reading current sources}` (`-Aᵀ P^B = J^A`) is
  underdetermined (`n < m`), admitting distinct grounded-column `IsCrossbarSolution` trajectories
  with identical initial flux `φ(0) = 0` and identical column currents `J^A(t) = f(t)` yet
  distinct row potentials `P^B(s)` (`leastSquares_singleCrossbar_counterexample`). The claim holds
  when `A` has full row rank and `P^B(s) ∈ range A.mulVecLin` (or `A` is square invertible,
  yielding `-(Aᵀ)⁻¹ b` in `groundedCols_inv_of_square`), and holds for arbitrary full-column-rank
  `m × n` matrices via a coupled two-array normal-equation circuit realizing `(Aᵀ A) x = -Aᵀ b`
  (`normalEqCrossbarSolution_eq_neg_pinv_mulVec`).
-/

@[expose] public section

namespace Papers.arxiv_2409_15136

open scoped Matrix

private lemma intervalIntegrable_pi_of_coords {ι : Type*} [Fintype ι] {f : ℝ → ι → ℝ}
    {a b : ℝ} (h : ∀ i : ι, IntervalIntegrable (fun u ↦ f u i) MeasureTheory.volume a b) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ⟨MeasureTheory.integrable_pi_iff.mpr fun i ↦ (h i).1,
    MeasureTheory.integrable_pi_iff.mpr fun i ↦ (h i).2⟩

/-! ### 1. Matrix-vector products -/

section MatrixProduct

/-- Input voltage vector `P(t) : Fin n ⊕ Fin m → ℝ` for one-step matrix-vector multiplication:
each column `l` receives `pulseWave τ s (b l) t`, and every row terminal is grounded (`0`). -/
noncomputable def matVecInput {m n : ℕ} (τ s : ℝ) (b : Fin n → ℝ) (t : ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun l ↦ pulseWave τ s (b l) t) (fun _ ↦ 0)

theorem matVecInput_def {m n : ℕ} (τ s : ℝ) (b : Fin n → ℝ) (t : ℝ) :
    matVecInput (m := m) τ s b t =
      Sum.elim (fun l ↦ pulseWave τ s (b l) t) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem matVecInput_inl {m n : ℕ} (τ s : ℝ) (b : Fin n → ℝ) (t : ℝ) (l : Fin n) :
    matVecInput (m := m) τ s b t (Sum.inl l) = pulseWave τ s (b l) t := rfl

@[simp, grind =]
theorem matVecInput_inr {m n : ℕ} (τ s : ℝ) (b : Fin n → ℝ) (t : ℝ) (k : Fin m) :
    matVecInput (m := m) τ s b t (Sum.inr k) = 0 := rfl

/-- The driving term `(crossbarIncidence m n)ᵀ *ᵥ matVecInput τ s b u` is interval integrable on
`[0, T]` for every `T : ℝ`. -/
theorem intervalIntegrable_matVecInput {m n : ℕ} (τ s : ℝ) (b : Fin n → ℝ) (T : ℝ) :
    IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ matVecInput τ s b u)
      MeasureTheory.volume 0 T := by
  refine intervalIntegrable_pi_of_coords fun lk ↦ ?_
  simp only [crossbarIncidence_transpose_mulVec, matVecInput_inl, matVecInput_inr, sub_zero]
  exact intervalIntegrable_pulseWave τ s (b lk.1) 0 T

/-- At the pulse midpoint `t = s`, all memristor fluxes equal their initial values `φ₀`. -/
theorem crossbarFlux_matVecInput_at_center {m n : ℕ} {τ s : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (b : Fin n → ℝ) (φ₀ : Fin n × Fin m → ℝ) :
    crossbarFlux (fun _ ↦ 1) (matVecInput τ s b) φ₀ s = φ₀ := by
  ext ⟨l, k⟩
  rw [crossbarFlux_one_apply (intervalIntegrable_matVecInput τ s b s) l k]
  simp only [matVecInput_inl, matVecInput_inr, sub_zero, integral_pulseWave_at_center hτ hs,
    add_zero]

/-- At any horizon `T ≥ s + 2τ`, all memristor fluxes return to their initial values `φ₀`
(non-destructive evaluation). -/
theorem crossbarFlux_matVecInput_of_ge {m n : ℕ} {τ s T : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (hT : s + 2 * τ ≤ T) (b : Fin n → ℝ) (φ₀ : Fin n × Fin m → ℝ) :
    crossbarFlux (fun _ ↦ 1) (matVecInput τ s b) φ₀ T = φ₀ := by
  ext ⟨l, k⟩
  rw [crossbarFlux_one_apply (intervalIntegrable_matVecInput τ s b T) l k]
  simp only [matVecInput_inl, matVecInput_inr, sub_zero, integral_pulseWave_of_ge hτ hs hT,
    add_zero]

/-- The canonical flux/current pair driven by `matVecInput` satisfies `IsCrossbarSolution` on
`[0, T]` for every `T ≥ 0`. -/
theorem isCrossbarSolution_matVecInput {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ) {τ s T : ℝ}
    (hT : 0 ≤ T) (b : Fin n → ℝ) (φ₀ : Fin n × Fin m → ℝ) :
    IsCrossbarSolution g T (fun _ ↦ 1) (matVecInput τ s b)
      (crossbarFlux (fun _ ↦ 1) (matVecInput τ s b) φ₀)
      (crossbarCurrent g (fun _ ↦ 1) (matVecInput τ s b) φ₀) :=
  isCrossbarSolution_crossbarFlux_of_integrable g hT (fun _ ↦ 1) (matVecInput τ s b) φ₀
    (by simpa only [Matrix.one_mulVec] using intervalIntegrable_matVecInput τ s b T)

/-- Exact one-step matrix-vector product: at `t = s`, the negated row currents recover `A *ᵥ b`
when `memductanceMat g φ₀ = A`. -/
theorem matVecCurrent_at_center {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ) {τ s : ℝ}
    (hτ : 0 < τ) (hs : 2 * τ ≤ s) {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin n → ℝ)
    (φ₀ : Fin n × Fin m → ℝ) (hA : memductanceMat g φ₀ = A) :
    (fun k ↦ -crossbarCurrent g (fun _ ↦ 1) (matVecInput τ s b) φ₀ s (Sum.inr k)) = A *ᵥ b := by
  ext k; rw [crossbarCurrent_inr, neg_neg]
  simp only [Matrix.one_mulVec, memductanceDiag_mulVec, crossbarIncidence_transpose_mulVec,
    matVecInput_inl, matVecInput_inr, sub_zero, crossbarFlux_matVecInput_at_center hτ hs b φ₀,
    pulseWave_at_center hτ]
  simp only [← memductanceMat_apply g φ₀, hA, Matrix.mulVec, dotProduct]

/-- End-to-end write-then-evaluate error bound: after solving the writing problem for target `A`
within tolerance `ε`, applying `matVecInput τ s b` to `crossbarFlux S_w P_w φ₀ T_w` approximates
`(A *ᵥ b) k` within `ε * ∑ l, |b l|`. -/
theorem approximate_matVec_after_writing {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ε T_w τ s : ℝ} {φ₀ : Fin n × Fin m → ℝ}
    {S_w : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} {P_w : ℝ → Fin n ⊕ Fin m → ℝ}
    (hw : SolvesWritingProblem g A ε φ₀ T_w S_w P_w) (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (b : Fin n → ℝ) (k : Fin m) :
    |(-crossbarCurrent g (fun _ ↦ 1) (matVecInput τ s b)
        (crossbarFlux S_w P_w φ₀ T_w) s (Sum.inr k)) - (A *ᵥ b) k| ≤
      ε * ∑ l : Fin n, |b l| := by
  have hcur := matVecCurrent_at_center g hτ hs b (crossbarFlux S_w P_w φ₀ T_w) rfl
  have hentry : ∀ l : Fin n, |memductanceMat g (crossbarFlux S_w P_w φ₀ T_w) k l - A k l| ≤ ε :=
    fun l ↦ by rw [abs_sub_comm]; exact (solvesWritingProblem_iff.mp hw).2.2.2 k l
  rw [congrFun hcur k]
  calc |((memductanceMat g (crossbarFlux S_w P_w φ₀ T_w) *ᵥ b) k) - (A *ᵥ b) k|
      = |∑ l : Fin n, (memductanceMat g (crossbarFlux S_w P_w φ₀ T_w) k l - A k l) * b l| := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    _ ≤ ∑ l : Fin n, |(memductanceMat g (crossbarFlux S_w P_w φ₀ T_w) k l - A k l) * b l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin n, |memductanceMat g (crossbarFlux S_w P_w φ₀ T_w) k l - A k l| * |b l| :=
        Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
    _ ≤ ∑ l : Fin n, ε * |b l| :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hentry l) (abs_nonneg _)
    _ = ε * ∑ l : Fin n, |b l| := (Finset.mul_sum _ _ _).symm

/-- Every real matrix `A : Matrix (Fin m) (Fin n) ℝ` decomposes as `A = B - C` with entrywise
positive `B` and `C`. -/
theorem split_matrix_sub_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ B C : Matrix (Fin m) (Fin n) ℝ,
      (∀ k l, 0 < B k l) ∧ (∀ k l, 0 < C k l) ∧ A = B - C := by
  refine ⟨Matrix.of fun k l ↦ max (A k l) 0 + 1, Matrix.of fun k l ↦ max (-A k l) 0 + 1,
    fun k l ↦ lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one,
    fun k l ↦ lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one, ?_⟩
  ext k l; simp only [Matrix.sub_apply, Matrix.of_apply]
  rcases le_total 0 (A k l) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring

/-- Differential two-array realization of signed matrix-vector products: any real matrix `A`
decomposes as `B - C` such that subtracting the `matVecInput` row currents of two `sqrtAddCharge`
crossbar arrays prepared at `B` and `C` computes `A *ᵥ b` non-destructively for every
`b : Fin n → ℝ`. -/
theorem split_matVec_sqrtAddCharge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ B C : Matrix (Fin m) (Fin n) ℝ,
      (∀ k l, 0 < B k l) ∧ (∀ k l, 0 < C k l) ∧ A = B - C ∧
      ∃ β_B β_C : ℝ,
        IsCrossbarMemristorArray (fun k l ↦ sqrtAddCharge (B k l)) β_B ∧
        IsCrossbarMemristorArray (fun k l ↦ sqrtAddCharge (C k l)) β_C ∧
        ∀ (b : Fin n → ℝ) {τ s T : ℝ}, 0 < τ → 2 * τ ≤ s → s + 2 * τ ≤ T →
          ((fun k ↦ -crossbarCurrent (fun k l ↦ sqrtAddCharge (B k l))
            (fun _ ↦ 1) (matVecInput τ s b) 0 s (Sum.inr k)) -
          (fun k ↦ -crossbarCurrent (fun k l ↦ sqrtAddCharge (C k l))
            (fun _ ↦ 1) (matVecInput τ s b) 0 s (Sum.inr k))) = A *ᵥ b ∧
          crossbarFlux (fun _ ↦ 1) (matVecInput τ s b) (0 : Fin n × Fin m → ℝ) T = 0 := by
  obtain ⟨B, C, hB, hC, rfl⟩ := split_matrix_sub_pos A
  refine ⟨B, C, hB, hC, rfl, _, _,
    sqrtAdd_isCrossbarMemristorArray B hB, sqrtAdd_isCrossbarMemristorArray C hC,
    fun b τ s T hτ hs hT ↦ ⟨?_, crossbarFlux_matVecInput_of_ge hτ hs hT b 0⟩⟩
  have hmatB : memductanceMat (fun k l ↦ sqrtAddCharge (B k l)) 0 = B := by
    ext k l; simp [memductanceMat_apply, memductance_sqrtAddCharge_zero]
  have hmatC : memductanceMat (fun k l ↦ sqrtAddCharge (C k l)) 0 = C := by
    ext k l; simp [memductanceMat_apply, memductance_sqrtAddCharge_zero]
  rw [matVecCurrent_at_center _ hτ hs b 0 hmatB, matVecCurrent_at_center _ hτ hs b 0 hmatC,
    Matrix.sub_mulVec]

/-- On two pre-existing `sqrtAddCharge` crossbar arrays with arbitrary positive scale matrices
`M₁, M₂`, every real matrix `A` splits as `B - C` with `B, C` in their respective
`desiredMemductances`, so suitable fluxes `φ_B, φ_C` compute `A *ᵥ b` as the difference of row
currents. -/
theorem split_matVec_arbitrary_sqrtAddCharge {m n : ℕ} (A M₁ M₂ : Matrix (Fin m) (Fin n) ℝ)
    (hM₁ : ∀ k l, 0 < M₁ k l) (hM₂ : ∀ k l, 0 < M₂ k l) :
    ∃ B C : Matrix (Fin m) (Fin n) ℝ,
      B ∈ desiredMemductances (fun k l ↦ sqrtAddCharge (M₁ k l)) ∧
      C ∈ desiredMemductances (fun k l ↦ sqrtAddCharge (M₂ k l)) ∧
      A = B - C ∧
      ∃ φ_B φ_C : Fin n × Fin m → ℝ,
        ∀ (b : Fin n → ℝ) {τ s : ℝ}, 0 < τ → 2 * τ ≤ s →
          ((fun k ↦ -crossbarCurrent (fun k l ↦ sqrtAddCharge (M₁ k l))
            (fun _ ↦ 1) (matVecInput τ s b) φ_B s (Sum.inr k)) -
          (fun k ↦ -crossbarCurrent (fun k l ↦ sqrtAddCharge (M₂ k l))
            (fun _ ↦ 1) (matVecInput τ s b) φ_C s (Sum.inr k))) = A *ᵥ b := by
  obtain ⟨B, C, hB, hC, rfl⟩ := split_matrix_sub_pos A
  have hBmem : B ∈ desiredMemductances (fun k l ↦ sqrtAddCharge (M₁ k l)) := by
    rw [desiredMemductances_sqrtAddCharge M₁ hM₁]; exact hB
  have hCmem : C ∈ desiredMemductances (fun k l ↦ sqrtAddCharge (M₂ k l)) := by
    rw [desiredMemductances_sqrtAddCharge M₂ hM₂]; exact hC
  obtain ⟨φ_B, hφB⟩ := hBmem.2; obtain ⟨φ_C, hφC⟩ := hCmem.2
  refine ⟨B, C, hBmem, hCmem, rfl, φ_B, φ_C, fun b τ s hτ hs ↦ ?_⟩
  rw [matVecCurrent_at_center _ hτ hs b φ_B hφB, matVecCurrent_at_center _ hτ hs b φ_C hφC,
    Matrix.sub_mulVec]

end MatrixProduct

/-! ### 2. Grounded-column currents and Euclidean least-squares bridge -/

section LeastSquaresBridge

private lemma toEuclideanLin_toLp (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma neg_pinv_mulVec_eq_of_normal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {b : Fin m → ℝ} {x : Fin n → ℝ}
    (h : (Aᵀ * A) *ᵥ x = -(Aᵀ *ᵥ b)) : -(A.pinv *ᵥ b) = x := by
  have hunit : IsUnit (Aᵀ * A) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hn := Matrix.conjTranspose_mul_self_mulVec_pinv A (-b)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hn
  have hlhs : (Aᵀ * A) *ᵥ (-(A.pinv *ᵥ b)) = -(Aᵀ *ᵥ b) := by
    rw [← Matrix.mulVec_neg, hn, Matrix.mulVec_neg]
  exact Matrix.mulVec_injective_iff_isUnit.mpr hunit (hlhs.trans h.symm)

private lemma transpose_pinv_mul_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ).pinv * Aᵀ * A = A := by
  have hpinv_c : (Aᵀ).pinv = A.pinvᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose A
  have hsym : (A * A.pinv)ᵀ = A * A.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv A).eq
  rw [hpinv_c, ← Matrix.transpose_mul, hsym, Matrix.mul_pinv_mul_self]

/-- Under grounded columns (`P^A = 0`) and closed switches (`S = 1`), the column-terminal currents
satisfy `J^A(t) = -((W(φ(t)))ᵀ *ᵥ P^B(t))`. -/
theorem groundedCols_current_eq_neg_transpose_mulVec {m n : ℕ}
    {g : Fin m → Fin n → ℝ → ℝ} {T : ℝ}
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ : ℝ → Fin n × Fin m → ℝ}
    {J : ℝ → Fin n ⊕ Fin m → ℝ}
    (h : IsCrossbarSolution g T (fun _ ↦ 1) P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hPA : ∀ l : Fin n, P t (Sum.inl l) = 0) :
    (fun l ↦ J t (Sum.inl l)) = -((memductanceMat g (φ t))ᵀ *ᵥ (fun k ↦ P t (Sum.inr k))) := by
  ext l
  rw [isCrossbarSolution_col_current_of_groundedCols h ht hPA l]
  simp [Matrix.mulVec, dotProduct]

/-- `Matrix.pinv` agrees with `LinearMap.moorePenroseInverse` under `Matrix.toEuclideanLin`. -/
theorem pinv_toEuclideanLin_eq_moorePenroseInverse {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse A.toEuclideanLin).mp
    (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose A.mul_pinv_mul_self
      A.pinv_mul_self_mul_pinv A.isHermitian_mul_pinv A.isHermitian_pinv_mul)

/-- `-(A.pinv *ᵥ b)` realizes a `ContinuousLinearMap.IsLeastSquaresSol` for
`A.toEuclideanLin.toContinuousLinearMap` with right-hand side `WithLp.toLp 2 (-b)`. -/
theorem isLeastSquaresSol_neg_pinv_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    ContinuousLinearMap.IsLeastSquaresSol A.toEuclideanLin.toContinuousLinearMap
      (WithLp.toLp 2 (-b)) (WithLp.toLp 2 (-(A.pinv *ᵥ b))) := by
  have hxStar_lp :
      A.toEuclideanLin.toContinuousLinearMap.toLinearMap.moorePenroseInverse (WithLp.toLp 2 (-b)) =
      WithLp.toLp 2 (-(A.pinv *ᵥ b)) := by
    change A.toEuclideanLin.moorePenroseInverse (WithLp.toLp 2 (-b)) =
      WithLp.toLp 2 (-(A.pinv *ᵥ b))
    rw [← pinv_toEuclideanLin_eq_moorePenroseInverse A, toEuclideanLin_toLp, Matrix.mulVec_neg]
  rw [← hxStar_lp]
  exact ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse
    A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (-b))

/-- For full-column-rank `A : Matrix (Fin m) (Fin n) ℝ` (`Function.Injective A.mulVec`) and any
`b : Fin m → ℝ`, `xStar := -(A.pinv *ᵥ b) = -(((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b)` is the unique Euclidean
least-squares minimizer of `x ↦ ‖WithLp.toLp 2 (A *ᵥ x + b)‖`. -/
theorem unique_leastSquares_of_mulVec_injective {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec) (b : Fin m → ℝ) :
    let xStar := -(A.pinv *ᵥ b)
    xStar = -(((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) ∧
    (∀ x : Fin n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ xStar + b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x + b)‖) ∧
    (∀ x : Fin n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ x + b)‖ = ‖WithLp.toLp 2 (A *ᵥ xStar + b)‖ ↔ x = xStar) := by
  intro xStar
  let A_clm := A.toEuclideanLin.toContinuousLinearMap
  have hsol : ContinuousLinearMap.IsLeastSquaresSol A_clm (WithLp.toLp 2 (-b))
      (WithLp.toLp 2 xStar) := isLeastSquaresSol_neg_pinv_mulVec A b
  have hnorm_eq : ∀ x : Fin n → ℝ,
      A_clm (WithLp.toLp 2 x) - WithLp.toLp 2 (-b) = WithLp.toLp 2 (A *ᵥ x + b) := fun x ↦ by
    change A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 (-b) = WithLp.toLp 2 (A *ᵥ x + b)
    rw [toEuclideanLin_toLp]; ext k; simp [sub_eq_add_neg]
  have hpinv := Matrix.pinv_eq_of_mulVec_injective hA
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpinv
  refine ⟨by dsimp only [xStar]; rw [hpinv], fun x ↦ ?_,
    fun x ↦ ⟨fun heq ↦ ?_, fun hxe ↦ hxe ▸ rfl⟩⟩
  · simpa only [hnorm_eq] using ContinuousLinearMap.isLeastSquaresSol_iff.mp hsol (WithLp.toLp 2 x)
  · have hpyth := ContinuousLinearMap.norm_apply_sub_sq_eq_add_of_isLeastSquaresSol hsol
      (WithLp.toLp 2 x)
    rw [hnorm_eq x, hnorm_eq xStar, heq] at hpyth
    have hzero : ‖A_clm (WithLp.toLp 2 x - WithLp.toLp 2 xStar)‖ = 0 := by
      nlinarith [sq_nonneg ‖A_clm (WithLp.toLp 2 x - WithLp.toLp 2 xStar)‖]
    have h0 := norm_eq_zero.mp hzero
    rw [map_sub, show A_clm (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) from
        toEuclideanLin_toLp m n A x,
      show A_clm (WithLp.toLp 2 xStar) = WithLp.toLp 2 (A *ᵥ xStar) from
        toEuclideanLin_toLp m n A xStar, ← WithLp.toLp_sub] at h0
    exact hA (sub_eq_zero.mp (by simpa using congrArg WithLp.ofLp h0))

/-- Equivalent rank-condition form `A.rank = n` of `unique_leastSquares_of_mulVec_injective`. -/
theorem unique_leastSquares_of_rank_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = n) (b : Fin m → ℝ) :
    let xStar := -(A.pinv *ᵥ b)
    xStar = -(((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) ∧
    (∀ x : Fin n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ xStar + b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x + b)‖) ∧
    (∀ x : Fin n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ x + b)‖ = ‖WithLp.toLp 2 (A *ᵥ xStar + b)‖ ↔ x = xStar) :=
  unique_leastSquares_of_mulVec_injective
    ((Matrix.rank_eq_card_iff_mulVec_injective A).mp (by simpa using hA)) b

end LeastSquaresBridge

/-! ### 3. Piecewise pulse integration and inverse `sqrtAddCharge` helpers -/

section PiecewiseHelpers

private noncomputable def pulseAntideriv (τ s a t : ℝ) : ℝ :=
  if t ≤ s - 2 * τ then 0
  else if t ≤ s - τ then -a * (t - (s - 2 * τ))
  else if t ≤ s + τ then a * (t - s)
  else if t ≤ s + 2 * τ then a * (s + 2 * τ - t)
  else 0

private lemma pulseAntideriv_zero {τ s a : ℝ} (hs : 2 * τ ≤ s) : pulseAntideriv τ s a 0 = 0 := by
  simp [pulseAntideriv, show (0 : ℝ) ≤ s - 2 * τ by linarith]

private lemma pulseAntideriv_center {τ s a : ℝ} (hτ : 0 < τ) : pulseAntideriv τ s a s = 0 := by
  simp [pulseAntideriv, show ¬ (s ≤ s - 2 * τ) by linarith,
    show ¬ (s ≤ s - τ) by linarith, show s ≤ s + τ by linarith]

private lemma pulseAntideriv_of_ge {τ s a t : ℝ} (hτ : 0 < τ) (ht : s + 2 * τ ≤ t) :
    pulseAntideriv τ s a t = 0 := by
  simp only [pulseAntideriv]; split_ifs with h1 h2 h3 h4
  · rfl
  · linarith
  · linarith
  · have : t = s + 2 * τ := by linarith
    subst this; ring
  · rfl

private lemma pulsePiece_integral {F DF : ℝ → ℝ} {τ s a p q c : ℝ} {L : ℝ → ℝ}
    (hpq : p ≤ q) (hDF : Continuous DF) (hF : ∀ y, HasDerivAt F (DF y) y)
    (hpw : ∀ u ∈ Set.Ioo p q, pulseWave τ s a u = c)
    (hL_eq : ∀ u ∈ Set.Icc p q, pulseAntideriv τ s a u = L u)
    (hL_deriv : ∀ u, HasDerivAt L c u) :
    IntervalIntegrable (fun u ↦ DF (pulseAntideriv τ s a u) * pulseWave τ s a u)
      MeasureTheory.volume p q ∧
      ∫ u in p..q, DF (pulseAntideriv τ s a u) * pulseWave τ s a u =
        F (pulseAntideriv τ s a q) - F (pulseAntideriv τ s a p) := by
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun u ↦ (hL_deriv u).continuousAt
  have hg_int : IntervalIntegrable (fun u ↦ DF (L u) * c) MeasureTheory.volume p q :=
    ((hDF.comp hL_cont).mul continuous_const).intervalIntegrable p q
  have heq : Set.EqOn (fun u ↦ DF (pulseAntideriv τ s a u) * pulseWave τ s a u)
      (fun u ↦ DF (L u) * c) (Set.Ioo p q) := fun u hu ↦ by
    dsimp only; rw [hL_eq u ⟨hu.1.le, hu.2.le⟩, hpw u hu]
  have hf_int : IntervalIntegrable (fun u ↦ DF (pulseAntideriv τ s a u) * pulseWave τ s a u)
      MeasureTheory.volume p q := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).mp hg_int).congr_fun
      heq.symm measurableSet_Ioo
  rw [intervalIntegral.integral_congr_Ioo_of_le hpq heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hF (L u)).comp u (hL_deriv u)) hg_int]
  dsimp only [Function.comp_def]; rw [← hL_eq p ⟨le_rfl, hpq⟩, ← hL_eq q ⟨hpq, le_rfl⟩]
  exact ⟨hf_int, rfl⟩

private lemma intervalIntegrable_and_integral_comp_pulseAntideriv
    {F DF : ℝ → ℝ} {τ s a t : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s) (ht : 0 ≤ t)
    (hDF : Continuous DF) (hF : ∀ y, HasDerivAt F (DF y) y) :
    IntervalIntegrable (fun u ↦ DF (pulseAntideriv τ s a u) * pulseWave τ s a u)
      MeasureTheory.volume 0 t ∧
      ∫ u in (0 : ℝ)..t, DF (pulseAntideriv τ s a u) * pulseWave τ s a u =
        F (pulseAntideriv τ s a t) - F 0 := by
  let goal (p q : ℝ) : Prop :=
    IntervalIntegrable (fun u ↦ DF (pulseAntideriv τ s a u) * pulseWave τ s a u)
      MeasureTheory.volume p q ∧
      ∫ u in p..q, DF (pulseAntideriv τ s a u) * pulseWave τ s a u =
        F (pulseAntideriv τ s a q) - F (pulseAntideriv τ s a p)
  suffices goal 0 t by simpa [goal, pulseAntideriv_zero hs] using this
  have hglue : ∀ {p m q : ℝ}, goal p m → goal m q → goal p q := fun ⟨hi1, hI1⟩ ⟨hi2, hI2⟩ ↦
    ⟨hi1.trans hi2, by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hI1, hI2]; ring⟩
  have p0 : ∀ {p q : ℝ}, q ≤ s - 2 * τ → p ≤ q → goal p q := fun {p q} hq hpq ↦
    pulsePiece_integral hpq hDF hF (fun _ hu ↦ pulseWave_eq_zero_of_lt (lt_of_lt_of_le hu.2 hq))
      (fun u hu ↦ by simp [pulseAntideriv, le_trans hu.2 hq]) (fun u ↦ hasDerivAt_const u 0)
  have p1 : ∀ {p q : ℝ}, s - 2 * τ ≤ p → q ≤ s - τ → p ≤ q → goal p q := fun {p q} hp hq hpq ↦
    pulsePiece_integral (c := -a) (L := fun x ↦ -a * (x - (s - 2 * τ))) hpq hDF hF
      (fun u hu ↦ by
        have h : s - 2 * τ ≤ u ∧ u < s - τ := ⟨le_trans hp hu.1.le, lt_of_lt_of_le hu.2 hq⟩
        simp [pulseWave_def, h])
      (fun u hu ↦ by
        dsimp only [pulseAntideriv]; split_ifs with h1
        · have : u = s - 2 * τ := le_antisymm h1 (le_trans hp hu.1); subst this; ring
        · rfl
        all_goals linarith [hq, hu.2])
      (fun u ↦ by simpa using HasDerivAt.const_mul (-a) ((hasDerivAt_id u).sub_const (s - 2 * τ)))
  have p2 : ∀ {p q : ℝ}, s - τ ≤ p → q ≤ s + τ → p ≤ q → goal p q := fun {p q} hp hq hpq ↦
    pulsePiece_integral (c := a) (L := fun x ↦ a * (x - s)) hpq hDF hF
      (fun u hu ↦ by
        have h1 : ¬ (u < s - τ) := not_lt.mpr (le_trans hp hu.1.le)
        have h2 : s - τ ≤ u ∧ u < s + τ := ⟨le_trans hp hu.1.le, lt_of_lt_of_le hu.2 hq⟩
        simp [pulseWave_def, h1, h2])
      (fun u hu ↦ by
        dsimp only [pulseAntideriv]; split_ifs with h1 h2
        · linarith [hτ, hp, hu.1]
        · have : u = s - τ := le_antisymm h2 (le_trans hp hu.1); subst this; ring
        · rfl
        all_goals linarith [hq, hu.2])
      (fun u ↦ by simpa using HasDerivAt.const_mul a ((hasDerivAt_id u).sub_const s))
  have p3 : ∀ {p q : ℝ}, s + τ ≤ p → q ≤ s + 2 * τ → p ≤ q → goal p q := fun {p q} hp hq hpq ↦
    pulsePiece_integral (c := -a) (L := fun x ↦ a * (s + 2 * τ - x)) hpq hDF hF
      (fun u hu ↦ by
        have h1 : ¬ (u < s - τ) := not_lt.mpr (by linarith [hτ, hp, hu.1])
        have h2 : ¬ (u < s + τ) := not_lt.mpr (le_trans hp hu.1.le)
        have h3 : s + τ ≤ u ∧ u < s + 2 * τ := ⟨le_trans hp hu.1.le, lt_of_lt_of_le hu.2 hq⟩
        simp [pulseWave_def, h1, h2, h3])
      (fun u hu ↦ by
        dsimp only [pulseAntideriv]; split_ifs with h1 h2 h3
        · linarith [hτ, hp, hu.1]
        · linarith [hτ, hp, hu.1]
        · have : u = s + τ := le_antisymm h3 (le_trans hp hu.1); subst this; ring
        · rfl
        · linarith [hq, hu.2])
      (fun u ↦ by
        simpa using HasDerivAt.const_mul a ((hasDerivAt_const u (s + 2 * τ)).sub (hasDerivAt_id u)))
  have p4 : ∀ {p q : ℝ}, s + 2 * τ ≤ p → p ≤ q → goal p q := fun {p q} hp hpq ↦
    pulsePiece_integral hpq hDF hF (fun _ hu ↦ pulseWave_eq_zero_of_ge (le_trans hp hu.1.le))
      (fun _ hu ↦ pulseAntideriv_of_ge hτ (le_trans hp hu.1)) (fun u ↦ hasDerivAt_const u 0)
  by_cases ht0 : t ≤ s - 2 * τ
  · exact p0 ht0 ht
  have seg0 := p0 (p := 0) (q := s - 2 * τ) le_rfl (by linarith)
  by_cases ht1 : t ≤ s - τ
  · exact hglue seg0 (p1 le_rfl ht1 (le_of_not_ge ht0))
  have seg01 := hglue seg0 (p1 (p := s - 2 * τ) (q := s - τ) le_rfl le_rfl (by linarith))
  by_cases ht2 : t ≤ s + τ
  · exact hglue seg01 (p2 le_rfl ht2 (le_of_not_ge ht1))
  have seg02 := hglue seg01 (p2 (p := s - τ) (q := s + τ) le_rfl le_rfl (by linarith))
  by_cases ht3 : t ≤ s + 2 * τ
  · exact hglue seg02 (p3 le_rfl ht3 (le_of_not_ge ht2))
  have seg03 := hglue seg02 (p3 (p := s + τ) (q := s + 2 * τ) le_rfl le_rfl (by linarith))
  exact hglue seg03 (p4 le_rfl (le_of_not_ge ht3))

private lemma integral_pulseWave_eq_pulseAntideriv {τ s a t : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, pulseWave τ s a u = pulseAntideriv τ s a t := by
  simpa using (intervalIntegrable_and_integral_comp_pulseAntideriv (F := id) (DF := fun _ ↦ 1)
    (a := a) hτ hs ht continuous_const (fun y ↦ hasDerivAt_id y)).2

private lemma surjective_sqrtAddCharge {a : ℝ} (ha : 0 < a) :
    Function.Surjective (sqrtAddCharge a) := by
  intro y
  have hpos_sum : ∀ φ : ℝ, 0 < φ + √(φ ^ 2 + 1) := fun φ ↦ by
    have habs : |φ| < √(φ ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg φ) (lt_add_one _)
    linarith [neg_abs_le φ]
  have hform : ∀ φ : ℝ,
      sqrtAddCharge a φ = (a / 2) * (φ * (φ + √(φ ^ 2 + 1)) + Real.arsinh φ) := fun φ ↦ by
    rw [sqrtAddCharge_def, Real.arsinh, add_comm 1 (φ ^ 2)]; ring
  let L := Real.sinh (min 0 (2 * y / a))
  let U := Real.sinh (max 0 (2 * y / a))
  have hL0 : L ≤ 0 := by
    rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone (min_le_left _ _)
  have h0U : 0 ≤ U := by
    rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone (le_max_left _ _)
  have hL_le : sqrtAddCharge a L ≤ y := by
    rw [hform L]
    calc (a / 2) * (L * (L + √(L ^ 2 + 1)) + Real.arsinh L)
        ≤ (a / 2) * (0 + 2 * y / a) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_nonpos_of_nonpos_of_nonneg hL0 (hpos_sum L).le)
            (by rw [Real.arsinh_sinh]; exact min_le_right _ _)) (by positivity)
      _ = y := by field_simp [ha.ne']; ring
  have hy_le : y ≤ sqrtAddCharge a U := by
    rw [hform U]
    calc y = (a / 2) * (0 + 2 * y / a) := by field_simp [ha.ne']; ring
      _ ≤ (a / 2) * (U * (U + √(U ^ 2 + 1)) + Real.arsinh U) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_nonneg h0U (hpos_sum U).le)
            (by rw [Real.arsinh_sinh]; exact le_max_right _ _)) (by positivity)
  obtain ⟨φ, _, hφ⟩ := intermediate_value_Icc (hL0.trans h0U)
    (isFluxMemristor_sqrtAddCharge ha).continuous.continuousOn ⟨hL_le, hy_le⟩
  exact ⟨φ, hφ⟩

private noncomputable def sqrtAddChargeInv (a : ℝ) (ha : 0 < a) (q : ℝ) : ℝ :=
  (surjective_sqrtAddCharge ha q).choose

private lemma sqrtAddCharge_sqrtAddChargeInv {a : ℝ} (ha : 0 < a) (q : ℝ) :
    sqrtAddCharge a (sqrtAddChargeInv a ha q) = q := (surjective_sqrtAddCharge ha q).choose_spec

private lemma sqrtAddChargeInv_sqrtAddCharge {a : ℝ} (ha : 0 < a) (φ : ℝ) :
    sqrtAddChargeInv a ha (sqrtAddCharge a φ) = φ :=
  (isFluxMemristor_sqrtAddCharge ha).strictMono.injective (sqrtAddCharge_sqrtAddChargeInv ha _)

private lemma continuous_sqrtAddChargeInv {a : ℝ} (ha : 0 < a) :
    Continuous (sqrtAddChargeInv a ha) := by
  have hf := (isFluxMemristor_sqrtAddCharge ha).strictMono
  rw [Metric.continuous_iff]
  intro q ε hε
  let δ := min (q - sqrtAddCharge a (sqrtAddChargeInv a ha q - ε))
    (sqrtAddCharge a (sqrtAddChargeInv a ha q + ε) - q)
  have hfgq := sqrtAddCharge_sqrtAddChargeInv ha q
  have h1 : sqrtAddCharge a (sqrtAddChargeInv a ha q - ε) < q := by
    simpa only [hfgq] using hf (sub_lt_self (sqrtAddChargeInv a ha q) hε)
  have h2 : q < sqrtAddCharge a (sqrtAddChargeInv a ha q + ε) := by
    simpa only [hfgq] using hf (lt_add_of_pos_right (sqrtAddChargeInv a ha q) hε)
  refine ⟨δ, lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun q' hq' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hq' ⊢
  have hlo : sqrtAddCharge a (sqrtAddChargeInv a ha q - ε) <
      sqrtAddCharge a (sqrtAddChargeInv a ha q') := by
    rw [sqrtAddCharge_sqrtAddChargeInv ha q']; linarith [min_le_left
      (q - sqrtAddCharge a (sqrtAddChargeInv a ha q - ε))
      (sqrtAddCharge a (sqrtAddChargeInv a ha q + ε) - q)]
  have hhi : sqrtAddCharge a (sqrtAddChargeInv a ha q') <
      sqrtAddCharge a (sqrtAddChargeInv a ha q + ε) := by
    rw [sqrtAddCharge_sqrtAddChargeInv ha q']; linarith [min_le_right
      (q - sqrtAddCharge a (sqrtAddChargeInv a ha q - ε))
      (sqrtAddCharge a (sqrtAddChargeInv a ha q + ε) - q)]
  exact ⟨by linarith [hf.lt_iff_lt.mp hlo], by linarith [hf.lt_iff_lt.mp hhi]⟩

private lemma hasDerivAt_sqrtAddChargeInv {a : ℝ} (ha : 0 < a) (q : ℝ) :
    HasDerivAt (sqrtAddChargeInv a ha)
      (memductance (sqrtAddCharge a) (sqrtAddChargeInv a ha q))⁻¹ q := by
  have hmem_pos : 0 < memductance (sqrtAddCharge a) (sqrtAddChargeInv a ha q) := by
    rw [memductance_sqrtAddCharge]
    have habs : |sqrtAddChargeInv a ha q| < √((sqrtAddChargeInv a ha q) ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_one _)
    exact mul_pos ha (by linarith [neg_abs_le (sqrtAddChargeInv a ha q)])
  have hf : HasDerivAt (sqrtAddCharge a)
      (memductance (sqrtAddCharge a) (sqrtAddChargeInv a ha q)) (sqrtAddChargeInv a ha q) := by
    rw [memductance_sqrtAddCharge]; exact hasDerivAt_sqrtAddCharge a _
  exact hf.of_local_left_inverse (continuous_sqrtAddChargeInv ha).continuousAt
    hmem_pos.ne' (Filter.Eventually.of_forall (sqrtAddCharge_sqrtAddChargeInv ha))

end PiecewiseHelpers

/-! ### 4. Counterexample for single-crossbar overdetermined least squares -/

section LeastSquaresCounterexample

private lemma counterexample_trajectory {k₀ : Fin 2}
    (A : Matrix (Fin 2) (Fin 1) ℝ) (hA : ∀ k l, 0 < A k l) :
    let g : Fin 2 → Fin 1 → ℝ → ℝ := fun k l ↦ sqrtAddCharge (A k l)
    ∃ P φ J, IsCrossbarSolution g 4 (fun _ ↦ 1) P φ J ∧
      φ 0 = 0 ∧ φ 2 = 0 ∧ φ 4 = 0 ∧ (∀ t l, P t (Sum.inl l) = 0) ∧
      (∀ t l, J t (Sum.inl l) = pulseWave 1 2 5 t) ∧
      (∀ k, P 2 (Sum.inr k) = if k = k₀ then -5 / A k₀ 0 else 0) := by
  intro g; let a := A k₀ 0; have ha : 0 < a := hA k₀ 0
  let F : ℝ → ℝ := fun q ↦ sqrtAddChargeInv a ha (sqrtAddCharge a 0 + q)
  let P : ℝ → Fin 1 ⊕ Fin 2 → ℝ := fun t ↦ Sum.elim (fun _ ↦ 0) (fun k ↦ if k = k₀ then
    -(pulseWave 1 2 5 t / memductance (g k₀ 0) (F (pulseAntideriv 1 2 5 t))) else 0)
  let φ : ℝ → Fin 1 × Fin 2 → ℝ := fun t lk ↦ if lk.2 = k₀ then F (pulseAntideriv 1 2 5 t) else 0
  let J : ℝ → Fin 1 ⊕ Fin 2 → ℝ := fun t ↦
    (crossbarIncidence 2 1) *ᵥ (memductanceDiag g (φ t) *ᵥ ((crossbarIncidence 2 1)ᵀ *ᵥ P t))
  let DF : ℝ → ℝ := fun q ↦ (memductance (g k₀ 0) (F q))⁻¹
  have hg_arr := sqrtAdd_isCrossbarMemristorArray A hA
  have hDF_pos : ∀ q, 0 < memductance (g k₀ 0) (F q) := fun q ↦ hg_arr.memductance_pos k₀ 0 (F q)
  have hDF_cont : Continuous DF := ((hg_arr.memductance_continuous k₀ 0).comp
    ((continuous_sqrtAddChargeInv ha).comp (continuous_const.add continuous_id))).inv₀
    (fun q ↦ (hDF_pos q).ne')
  have hF_deriv : ∀ q, HasDerivAt F (DF q) q := fun q ↦ by
    simpa only [Function.comp_def, mul_one, DF, g, F] using
      (hasDerivAt_sqrtAddChargeInv ha (sqrtAddCharge a 0 + q)).comp q
        ((hasDerivAt_id q).const_add _)
  have hF0 : F 0 = 0 := by simp only [F, add_zero]; exact sqrtAddChargeInv_sqrtAddCharge ha 0
  have hφ0 : φ 0 = 0 := by
    ext ⟨l, k⟩; simp [φ, pulseAntideriv_zero (by norm_num : (2 : ℝ) * 1 ≤ 2), hF0]
  have hφ2 : φ 2 = 0 := by ext ⟨l, k⟩; simp [φ, pulseAntideriv_center one_pos, hF0]
  have hφ4 : φ 4 = 0 := by
    ext ⟨l, k⟩; simp [φ, pulseAntideriv_of_ge one_pos (by norm_num : (2 : ℝ) + 2 * 1 ≤ 4), hF0]
  have heq : (fun u ↦ pulseWave 1 2 5 u / memductance (g k₀ 0) (F (pulseAntideriv 1 2 5 u))) =
      fun u ↦ DF (pulseAntideriv 1 2 5 u) * pulseWave 1 2 5 u := by
    ext u; simp [DF, div_eq_inv_mul]
  have hint : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun u ↦ (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) *ᵥ (crossbarIncidence 2 1)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t := fun t ht0 ↦ intervalIntegrable_pi_of_coords fun lk ↦ by
    simp only [Matrix.one_mulVec, crossbarIncidence_transpose_mulVec, P, Sum.elim_inl, Sum.elim_inr,
      zero_sub]
    by_cases hk : lk.2 = k₀
    · simp only [hk, ↓reduceIte, neg_neg, heq]
      exact (intervalIntegrable_and_integral_comp_pulseAntideriv one_pos
        (by norm_num : (2 : ℝ) * 1 ≤ 2) ht0 hDF_cont hF_deriv).1
    · simp [hk]
  have hsol : IsCrossbarSolution g 4 (fun _ ↦ 1) P φ J := by
    rw [isCrossbarSolution_iff]
    refine ⟨by norm_num, fun t ht ↦ ⟨⟨hint t ht.1, ?_⟩, by simp [J]⟩⟩
    ext ⟨l, k⟩
    have hcoord := (ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (l, k)) (hint t ht.1)).symm
    simp only [ContinuousLinearMap.proj_apply] at hcoord
    simp only [Pi.add_apply, hφ0, Pi.zero_apply, zero_add]
    rw [hcoord]
    simp only [Matrix.one_mulVec, crossbarIncidence_transpose_mulVec, P, Sum.elim_inl, Sum.elim_inr,
      zero_sub]
    by_cases hk : k = k₀
    · simp only [φ, hk, ↓reduceIte, neg_neg, heq]
      rw [(intervalIntegrable_and_integral_comp_pulseAntideriv one_pos
        (by norm_num : (2 : ℝ) * 1 ≤ 2) ht.1 hDF_cont hF_deriv).2, hF0, sub_zero]
    · simp [φ, hk]
  have hJ_inl : ∀ t l, J t (Sum.inl l) = pulseWave 1 2 5 t := fun t l ↦ by
    rw [Fin.eq_zero l]
    simp only [J, crossbarIncidence_mulVec_inl, memductanceDiag_mulVec,
      crossbarIncidence_transpose_mulVec, P, Sum.elim_inl, Sum.elim_inr, zero_sub]
    rw [Finset.sum_eq_single k₀]
    · simp only [↓reduceIte, φ]; field_simp [(hDF_pos (pulseAntideriv 1 2 5 t)).ne']
    · intro k _ hk; simp [hk]
    · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim
  have hP2 : ∀ k, P 2 (Sum.inr k) = if k = k₀ then -5 / a else 0 := fun k ↦ by
    simp only [P, Sum.elim_inr]; split_ifs with hk
    · rw [pulseWave_at_center one_pos, pulseAntideriv_center one_pos, hF0,
        memductance_sqrtAddCharge_zero]; ring
    · rfl
  exact ⟨P, φ, J, hsol, hφ0, hφ2, hφ4, fun _ _ ↦ rfl, hJ_inl, hP2⟩

/-- On a concrete `2 × 1` `sqrtAddCharge` crossbar array with full column rank `A = [1, 2]ᵀ`,
`A ∈ desiredMemductances g`, and `memductanceMat g 0 = A`, driving the column current with
`pulseWave 1 2 5 t` under grounded columns (`P^A = 0`) neither matches the dimension of
`-A.pinv *ᵥ b_ls : Fin 1 → ℝ` nor uniquely determines the row potentials `P^B(2) : Fin 2 → ℝ`: two
distinct grounded-column `IsCrossbarSolution` trajectories share `φ(0) = φ(2) = φ(4) = 0` and the
exact same column current `J^A(t) = pulseWave 1 2 5 t` yet produce distinct row voltages `![-5, 0]`
and `![0, -5 / 2]` at `t = 2`, neither equal to `-(Aᵀ.pinv *ᵥ ![5]) = ![-1, -2]`. -/
theorem leastSquares_singleCrossbar_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k.1 = 0 then 1 else 2
    let g : Fin 2 → Fin 1 → ℝ → ℝ := fun k l ↦ sqrtAddCharge (A k l)
    let φ₀ : Fin 1 × Fin 2 → ℝ := 0
    IsCrossbarMemristorArray g 7 ∧ A ∈ desiredMemductances g ∧ memductanceMat g φ₀ = A ∧
    Function.Injective A.mulVec ∧ A.rank = 1 ∧
    -(A.pinv *ᵥ ![5, 0]) = ![-1] ∧ -(Aᵀ.pinv *ᵥ (fun _ : Fin 1 ↦ 5)) = ![-1, -2] ∧
    Fintype.card (Fin 2) ≠ Fintype.card (Fin 1) ∧
    ∃ P₁ φ₁ J₁ P₂ φ₂ J₂,
      IsCrossbarSolution g 4 (fun _ ↦ 1) P₁ φ₁ J₁ ∧
      IsCrossbarSolution g 4 (fun _ ↦ 1) P₂ φ₂ J₂ ∧
      φ₁ 0 = φ₀ ∧ φ₂ 0 = φ₀ ∧ φ₁ 2 = φ₀ ∧ φ₂ 2 = φ₀ ∧ φ₁ 4 = φ₀ ∧ φ₂ 4 = φ₀ ∧
      (∀ t l, P₁ t (Sum.inl l) = 0) ∧ (∀ t l, P₂ t (Sum.inl l) = 0) ∧
      (∀ t l, J₁ t (Sum.inl l) = pulseWave 1 2 5 t) ∧
      (∀ t l, J₂ t (Sum.inl l) = pulseWave 1 2 5 t) ∧
      (fun k ↦ P₁ 2 (Sum.inr k)) = ![-5, 0] ∧ (fun k ↦ P₂ 2 (Sum.inr k)) = ![0, -5 / 2] ∧
      (fun k ↦ P₁ 2 (Sum.inr k)) ≠ (fun k ↦ P₂ 2 (Sum.inr k)) ∧
      (fun k ↦ P₁ 2 (Sum.inr k)) ≠ -(Aᵀ.pinv *ᵥ (fun _ : Fin 1 ↦ 5)) ∧
      (fun k ↦ P₂ 2 (Sum.inr k)) ≠ -(Aᵀ.pinv *ᵥ (fun _ : Fin 1 ↦ 5)) := by
  intro A g φ₀
  have hApos : ∀ k l, 0 < A k l := fun k l ↦ by fin_cases k <;> fin_cases l <;> norm_num [A]
  have h7 : (2 * (∑ k : Fin 2, ∑ l : Fin 1, A k l) + 1) = 7 := by
    simp [A, Fin.sum_univ_two]; norm_num
  have hg : IsCrossbarMemristorArray g 7 := h7 ▸ sqrtAdd_isCrossbarMemristorArray A hApos
  have hmat0 : memductanceMat g φ₀ = A := by
    ext k l; simp [g, φ₀, memductanceMat_apply, memductance_sqrtAddCharge_zero]
  have hinj : Function.Injective A.mulVec := fun x y hxy ↦ by
    have h0 := congrFun hxy 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.val_zero,
      ↓reduceIte, one_mul] at h0
    ext l; rw [Fin.eq_zero l]; exact h0
  have h00 : A 0 0 = 1 := by simp [A]
  have h10 : A 1 0 = 2 := by simp [A]
  have hpinv1 : -(A.pinv *ᵥ ![5, 0]) = ![-1] := neg_pinv_mulVec_eq_of_normal hinj <| by
    ext l; fin_cases l
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, h00, h10]; norm_num
  have hpinvT : -(Aᵀ.pinv *ᵥ (fun _ : Fin 1 ↦ 5)) = ![-1, -2] := by
    have hp_r : (![-1, -2] : Fin 2 → ℝ) = A *ᵥ ![-1] := by
      ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, h00, h10]
    have hATp : Aᵀ *ᵥ (![-1, -2] : Fin 2 → ℝ) = -(fun _ : Fin 1 ↦ (5 : ℝ)) := by
      ext l; fin_cases l; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]; norm_num
    calc -(Aᵀ.pinv *ᵥ (fun _ : Fin 1 ↦ 5)) = Aᵀ.pinv *ᵥ -(fun _ : Fin 1 ↦ (5 : ℝ)) :=
          by rw [Matrix.mulVec_neg]
      _ = (Aᵀ.pinv * Aᵀ * A) *ᵥ ![-1] := by
          rw [← hATp, hp_r]; simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      _ = ![-1, -2] := by rw [transpose_pinv_mul_transpose_mul_self A, ← hp_r]
  obtain ⟨P₁, φ₁, J₁, hsol1, hφ1_0, hφ1_2, hφ1_4, hP1_inl, hJ1_inl, hP1_2⟩ :=
    counterexample_trajectory (k₀ := 0) A hApos
  obtain ⟨P₂, φ₂, J₂, hsol2, hφ2_0, hφ2_2, hφ2_4, hP2_inl, hJ2_inl, hP2_2⟩ :=
    counterexample_trajectory (k₀ := 1) A hApos
  have hP1_v : (fun k ↦ P₁ 2 (Sum.inr k)) = ![-5, 0] := by
    ext k; rw [hP1_2 k]; fin_cases k <;> simp [h00]
  have hP2_v : (fun k ↦ P₂ 2 (Sum.inr k)) = ![0, -5 / 2] := by
    ext k; rw [hP2_2 k]; fin_cases k <;> simp [h10]
  refine ⟨hg, hmat0 ▸ memductanceMat_mem_desiredMemductances hg φ₀, hmat0, hinj,
    by simpa using (Matrix.rank_eq_card_iff_mulVec_injective A).mpr hinj, hpinv1, hpinvT, by decide,
    P₁, φ₁, J₁, P₂, φ₂, J₂, hsol1, hsol2, hφ1_0, hφ2_0, hφ1_2, hφ2_2, hφ1_4, hφ2_4,
    hP1_inl, hP2_inl, hJ1_inl, hJ2_inl, hP1_v, hP2_v,
    by rw [hP1_v, hP2_v]; exact fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    by rw [hP1_v, hpinvT]; exact fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    by rw [hP2_v, hpinvT]; exact fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩

end LeastSquaresCounterexample

/-! ### 5. Repaired Section V.B theorems -/

section RepairedLeastSquares

/-- Repair A (column-space minimum-norm uniqueness): on any crossbar solution with grounded columns
at `s ∈ [0, T]` where `memductanceMat g (φ s) = A` and `J s (Sum.inl l) = pulseWave τ s (b l) s`
(`0 < τ`), any row potential vector `(fun k ↦ P s (Sum.inr k))` in `LinearMap.range A.mulVecLin`
uniquely equals `-((Aᵀ).pinv *ᵥ b)`, which is also the minimum-`ℓ²`-norm solution of
`-(Aᵀ *ᵥ p) = b`. -/
theorem groundedCols_pinv_of_mem_range {m n : ℕ}
    {g : Fin m → Fin n → ℝ → ℝ} {T s τ : ℝ}
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ : ℝ → Fin n × Fin m → ℝ}
    {J : ℝ → Fin n ⊕ Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin n → ℝ)
    (hsol : IsCrossbarSolution g T (fun _ ↦ 1) P φ J) (hs : s ∈ Set.Icc 0 T) (hτ : 0 < τ)
    (hPA : ∀ l : Fin n, P s (Sum.inl l) = 0) (hA : memductanceMat g (φ s) = A)
    (hJ : ∀ l : Fin n, J s (Sum.inl l) = pulseWave τ s (b l) s)
    (hrange : (fun k ↦ P s (Sum.inr k)) ∈ LinearMap.range A.mulVecLin) :
    (fun k ↦ P s (Sum.inr k)) = -((Aᵀ).pinv *ᵥ b) ∧
    ∀ p : Fin m → ℝ, -(Aᵀ *ᵥ p) = b →
      ‖WithLp.toLp 2 (-((Aᵀ).pinv *ᵥ b))‖ ≤ ‖WithLp.toLp 2 p‖ := by
  have hcur := groundedCols_current_eq_neg_transpose_mulVec hsol hs hPA
  have hJb : (fun l ↦ J s (Sum.inl l)) = b := by ext l; rw [hJ l, pulseWave_at_center hτ]
  rw [hJb, hA] at hcur
  obtain ⟨u, hu⟩ := hrange; rw [Matrix.mulVecLin_apply] at hu
  have hp_eq : (fun k ↦ P s (Sum.inr k)) = -((Aᵀ).pinv *ᵥ b) := by
    have hAT : Aᵀ *ᵥ (fun k ↦ P s (Sum.inr k)) = -b := by
      ext l; have hl := congrFun hcur l; dsimp only [Pi.neg_apply] at hl ⊢; linarith
    calc (fun k ↦ P s (Sum.inr k)) = A *ᵥ u := hu.symm
      _ = (Aᵀ).pinv *ᵥ (Aᵀ *ᵥ (A *ᵥ u)) := by
          conv_lhs => rw [← transpose_pinv_mul_transpose_mul_self A]
          simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      _ = -((Aᵀ).pinv *ᵥ b) := by rw [hu, hAT, Matrix.mulVec_neg]
  refine ⟨hp_eq, fun p hp ↦ ?_⟩
  let AT_clm := Aᵀ.toEuclideanLin.toContinuousLinearMap
  have hp_sol : ContinuousLinearMap.IsLeastSquaresSol AT_clm (WithLp.toLp 2 (-b))
      (WithLp.toLp 2 p) := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff]; intro _
    have hzero : AT_clm (WithLp.toLp 2 p) - WithLp.toLp 2 (-b) = 0 := by
      change Aᵀ.toEuclideanLin (WithLp.toLp 2 p) - WithLp.toLp 2 (-b) = 0
      rw [toEuclideanLin_toLp]; ext l
      have hl : (Aᵀ *ᵥ p) l = -b l := by
        have h := congrFun hp l; dsimp only [Pi.neg_apply] at h ⊢; linarith
      simp [hl]
    rw [hzero, norm_zero]; exact norm_nonneg _
  have hmp_eq : AT_clm.toLinearMap.moorePenroseInverse (WithLp.toLp 2 (-b)) =
      WithLp.toLp 2 (-((Aᵀ).pinv *ᵥ b)) := by
    change Aᵀ.toEuclideanLin.moorePenroseInverse (WithLp.toLp 2 (-b)) =
      WithLp.toLp 2 (-((Aᵀ).pinv *ᵥ b))
    rw [← pinv_toEuclideanLin_eq_moorePenroseInverse Aᵀ, toEuclideanLin_toLp, Matrix.mulVec_neg]
  simpa only [← hmp_eq] using
    ContinuousLinearMap.norm_moorePenroseInverse_le_of_isLeastSquaresSol hp_sol

/-- Repair A (full-row-rank case): when `A = memductanceMat g (φ s)` has full row rank
(`Function.Injective A.vecMul`), `LinearMap.range A.mulVecLin = ⊤` and any grounded-column
crossbar solution with `J s (Sum.inl l) = pulseWave τ s (b l) s` (`0 < τ`) uniquely forces
`(fun k ↦ P s (Sum.inr k)) = -((Aᵀ).pinv *ᵥ b) = -(((A * Aᵀ)⁻¹ * A) *ᵥ b)`. -/
theorem groundedCols_pinv_of_vecMul_injective {m n : ℕ}
    {g : Fin m → Fin n → ℝ → ℝ} {T s τ : ℝ}
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ : ℝ → Fin n × Fin m → ℝ}
    {J : ℝ → Fin n ⊕ Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin n → ℝ)
    (hrow : Function.Injective A.vecMul)
    (hsol : IsCrossbarSolution g T (fun _ ↦ 1) P φ J) (hs : s ∈ Set.Icc 0 T) (hτ : 0 < τ)
    (hPA : ∀ l : Fin n, P s (Sum.inl l) = 0) (hA : memductanceMat g (φ s) = A)
    (hJ : ∀ l : Fin n, J s (Sum.inl l) = pulseWave τ s (b l) s) :
    LinearMap.range A.mulVecLin = ⊤ ∧
    (fun k ↦ P s (Sum.inr k)) = -((Aᵀ).pinv *ᵥ b) ∧
    -((Aᵀ).pinv *ᵥ b) = -(((A * Aᵀ)⁻¹ * A) *ᵥ b) := by
  have hunit : IsUnit (A * Aᵀ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mpr hrow
  have hdet : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hrange : LinearMap.range A.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro v _; refine ⟨Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ v), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hp := (groundedCols_pinv_of_mem_range b hsol hs hτ hPA hA hJ (hrange ▸ Submodule.mem_top)).1
  have hAT_inj : Function.Injective Aᵀ.mulVec := fun x y hxy ↦ hrow (by
    simpa [Matrix.mulVec_transpose] using hxy)
  have hpinvT : (Aᵀ).pinv = (A * Aᵀ)⁻¹ * A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hAT_inj
  exact ⟨hrange, hp, by rw [hpinvT]⟩

/-- Repair A (square invertible case): when `A = memductanceMat g φ₀` is square (`n × n`) and
invertible (`Function.Injective A.mulVec`), any grounded-column solution returning to `φ s = φ₀`
with `J s (Sum.inl l) = pulseWave τ s (b l) s` (`0 < τ`) uniquely has
`(fun k ↦ P s (Sum.inr k)) = -((Aᵀ).pinv *ᵥ b) = -((Aᵀ)⁻¹ *ᵥ b)`
(and `-(A.pinv *ᵥ b) = -(A⁻¹ *ᵥ b)` when `A` is symmetric). -/
theorem groundedCols_inv_of_square {n : ℕ}
    {g : Fin n → Fin n → ℝ → ℝ} {T s τ : ℝ}
    {P : ℝ → Fin n ⊕ Fin n → ℝ} {φ : ℝ → Fin n × Fin n → ℝ}
    {J : ℝ → Fin n ⊕ Fin n → ℝ} {φ₀ : Fin n × Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ)
    (hA : Function.Injective A.mulVec)
    (hsol : IsCrossbarSolution g T (fun _ ↦ 1) P φ J) (hs : s ∈ Set.Icc 0 T) (hτ : 0 < τ)
    (hPA : ∀ l : Fin n, P s (Sum.inl l) = 0)
    (hφ0 : memductanceMat g φ₀ = A) (hφs : φ s = φ₀)
    (hJ : ∀ l : Fin n, J s (Sum.inl l) = pulseWave τ s (b l) s) :
    (fun k ↦ P s (Sum.inr k)) = -((Aᵀ).pinv *ᵥ b) ∧
    -((Aᵀ).pinv *ᵥ b) = -((Aᵀ)⁻¹ *ᵥ b) ∧
    (A.IsSymm → (fun k ↦ P s (Sum.inr k)) = -(A.pinv *ᵥ b) ∧ -(A.pinv *ᵥ b) = -(A⁻¹ *ᵥ b)) := by
  have hunitA : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hA
  have hunitAT : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hunitA)
  have hrow : Function.Injective A.vecMul := fun x y hxy ↦
    Matrix.mulVec_injective_iff_isUnit.mpr hunitAT (by simpa [Matrix.mulVec_transpose] using hxy)
  have hp := (groundedCols_pinv_of_vecMul_injective b hrow hsol hs hτ hPA (hφs ▸ hφ0) hJ).2.1
  refine ⟨hp, by rw [Matrix.IsUnit.pinv_eq_inv hunitAT], fun hsym ↦
    ⟨by rw [hp, hsym.eq], by rw [Matrix.IsUnit.pinv_eq_inv hunitA]⟩⟩

/-- Input voltage vector `P(t) : Fin n ⊕ Fin m → ℝ` for Phase 1 of the normal-equation crossbar
circuit: grounded columns (`0`) and tri-phase row voltage pulses `pulseWave τ s (b k) t`. -/
noncomputable def groundedColsRowPulseInput {m n : ℕ} (τ s : ℝ) (b : Fin m → ℝ) (t : ℝ) :
    Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun k ↦ pulseWave τ s (b k) t)

theorem groundedColsRowPulseInput_def {m n : ℕ} (τ s : ℝ) (b : Fin m → ℝ) (t : ℝ) :
    groundedColsRowPulseInput (m := m) (n := n) τ s b t =
      Sum.elim (fun _ ↦ 0) (fun k ↦ pulseWave τ s (b k) t) := rfl

@[simp, grind =]
theorem groundedColsRowPulseInput_inl {m n : ℕ} (τ s : ℝ) (b : Fin m → ℝ) (t : ℝ) (l : Fin n) :
    groundedColsRowPulseInput (m := m) (n := n) τ s b t (Sum.inl l) = 0 := rfl

@[simp, grind =]
theorem groundedColsRowPulseInput_inr {m n : ℕ} (τ s : ℝ) (b : Fin m → ℝ) (t : ℝ) (k : Fin m) :
    groundedColsRowPulseInput (m := m) (n := n) τ s b t (Sum.inr k) = pulseWave τ s (b k) t := rfl

/-- The driving term `(crossbarIncidence m n)ᵀ *ᵥ groundedColsRowPulseInput τ s b u` is interval
integrable on `[0, T]`. -/
theorem intervalIntegrable_groundedColsRowPulseInput {m n : ℕ} (τ s : ℝ) (b : Fin m → ℝ)
    (T : ℝ) :
    IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ groundedColsRowPulseInput τ s b u)
      MeasureTheory.volume 0 T := by
  refine intervalIntegrable_pi_of_coords fun lk ↦ ?_
  simp only [crossbarIncidence_transpose_mulVec, groundedColsRowPulseInput_inl,
    groundedColsRowPulseInput_inr, zero_sub]
  exact (intervalIntegrable_pulseWave τ s (b lk.2) 0 T).neg

/-- Phase 1 of the normal-equation crossbar circuit: applying `groundedColsRowPulseInput τ s b`
to an array with `memductanceMat g φ₀ = A` yields a genuine `IsCrossbarSolution` preserving
`φ(s) = φ₀`, `φ(T) = φ₀`, and outputting column currents `J₁^A(s) = -(Aᵀ *ᵥ b)`. -/
theorem groundedColsRowPulse_colCurrent_at_center {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    {τ s T : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s) (hT : s + 2 * τ ≤ T)
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (hA : memductanceMat g φ₀ = A) :
    let P₁ := groundedColsRowPulseInput (m := m) (n := n) τ s b
    let φ₁ := crossbarFlux (fun _ ↦ 1) P₁ φ₀
    let J₁ := crossbarCurrent g (fun _ ↦ 1) P₁ φ₀
    IsCrossbarSolution g T (fun _ ↦ 1) P₁ φ₁ J₁ ∧
    φ₁ s = φ₀ ∧ φ₁ T = φ₀ ∧ (fun l ↦ J₁ s (Sum.inl l)) = -(Aᵀ *ᵥ b) := by
  intro P₁ φ₁ J₁
  have hT0 : 0 ≤ T := by linarith
  have hsol : IsCrossbarSolution g T (fun _ ↦ 1) P₁ φ₁ J₁ :=
    isCrossbarSolution_crossbarFlux_of_integrable g hT0 (fun _ ↦ 1) P₁ φ₀
      (by simpa only [Matrix.one_mulVec] using intervalIntegrable_groundedColsRowPulseInput τ s b T)
  have hφs : φ₁ s = φ₀ := by
    ext ⟨l, k⟩; dsimp only [φ₁]
    rw [crossbarFlux_one_apply (intervalIntegrable_groundedColsRowPulseInput τ s b s) l k]
    simp [intervalIntegral.integral_neg, integral_pulseWave_at_center hτ hs]
  have hφT : φ₁ T = φ₀ := by
    ext ⟨l, k⟩; dsimp only [φ₁]
    rw [crossbarFlux_one_apply (intervalIntegrable_groundedColsRowPulseInput τ s b T) l k]
    simp [intervalIntegral.integral_neg, integral_pulseWave_of_ge hτ hs hT]
  have hJ : (fun l ↦ J₁ s (Sum.inl l)) = -(Aᵀ *ᵥ b) := by
    have hcur := groundedCols_current_eq_neg_transpose_mulVec hsol ⟨by linarith, by linarith⟩
      (fun l ↦ groundedColsRowPulseInput_inl τ s b s l)
    rw [hφs, hA] at hcur
    have hPb : (fun k ↦ P₁ s (Sum.inr k)) = b := by ext k; simp [P₁, pulseWave_at_center hτ]
    rwa [hPb] at hcur
  exact ⟨hsol, hφs, hφT, hJ⟩

/-- Grounded-column buffered row-voltage input to Array 1 in Phase 2 of the normal-equation
circuit: row potentials equal the negated row currents `-J₂^B(t)` of Array 2 driven by
`matVecInput τ s x`. -/
noncomputable def normalEqFeedbackInput {m n : ℕ} (g₂ : Fin m → Fin n → ℝ → ℝ)
    (τ s : ℝ) (x : Fin n → ℝ) (φ₀₂ : Fin n × Fin m → ℝ) (t : ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ ↦ 0)
    (fun k ↦ -crossbarCurrent g₂ (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ t (Sum.inr k))

theorem normalEqFeedbackInput_def {m n : ℕ} (g₂ : Fin m → Fin n → ℝ → ℝ)
    (τ s : ℝ) (x : Fin n → ℝ) (φ₀₂ : Fin n × Fin m → ℝ) (t : ℝ) :
    normalEqFeedbackInput g₂ τ s x φ₀₂ t =
      Sum.elim (fun _ ↦ 0)
        (fun k ↦ -crossbarCurrent g₂ (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ t (Sum.inr k)) := rfl

@[simp, grind =]
theorem normalEqFeedbackInput_inl {m n : ℕ} (g₂ : Fin m → Fin n → ℝ → ℝ)
    (τ s : ℝ) (x : Fin n → ℝ) (φ₀₂ : Fin n × Fin m → ℝ) (t : ℝ) (l : Fin n) :
    normalEqFeedbackInput g₂ τ s x φ₀₂ t (Sum.inl l) = 0 := rfl

@[simp, grind =]
theorem normalEqFeedbackInput_inr {m n : ℕ} (g₂ : Fin m → Fin n → ℝ → ℝ)
    (τ s : ℝ) (x : Fin n → ℝ) (φ₀₂ : Fin n × Fin m → ℝ) (t : ℝ) (k : Fin m) :
    normalEqFeedbackInput g₂ τ s x φ₀₂ t (Sum.inr k) =
      -crossbarCurrent g₂ (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ t (Sum.inr k) := rfl

private lemma intervalIntegrable_and_integral_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {I : ι → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b ∧
      ∫ u in a..b, f i u = I i) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) MeasureTheory.volume a b ∧
      ∫ u in a..b, (∑ i ∈ s, f i u) = ∑ i ∈ s, I i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h1 := h j (Finset.mem_insert_self j s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have heq : (fun u ↦ ∑ i ∈ insert j s, f i u) = fun u ↦ f j u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert hj
    rw [heq, Finset.sum_insert hj]
    exact ⟨h1.1.add h2.1, by rw [intervalIntegral.integral_add h1.1 h2.1, h1.2, h2.2]⟩

private lemma normalEqFeedback_row_integral {m n : ℕ} {g₂ : Fin m → Fin n → ℝ → ℝ} {β₂ : ℝ}
    (hg₂ : IsCrossbarMemristorArray g₂ β₂) {τ s t : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s) (ht : 0 ≤ t)
    (x : Fin n → ℝ) (φ₀₂ : Fin n × Fin m → ℝ) (k : Fin m) :
    IntervalIntegrable
        (fun u ↦ -crossbarCurrent g₂ (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ u (Sum.inr k))
        MeasureTheory.volume 0 t ∧
      ∫ u in (0 : ℝ)..t,
          -crossbarCurrent g₂ (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ u (Sum.inr k) =
        ∑ l : Fin n,
          (g₂ k l (φ₀₂ (l, k) + pulseAntideriv τ s (x l) t) - g₂ k l (φ₀₂ (l, k))) := by
  have heq :
      (fun u ↦ -crossbarCurrent g₂ (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ u (Sum.inr k)) =
      fun u ↦ ∑ l : Fin n, memductance (g₂ k l)
        (crossbarFlux (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ u (l, k)) * pulseWave τ s (x l) u := by
    ext u; rw [crossbarCurrent_inr, neg_neg]
    simp only [Matrix.one_mulVec, memductanceDiag_mulVec, crossbarIncidence_transpose_mulVec,
      matVecInput_inl, matVecInput_inr, sub_zero]
  rw [heq]
  refine intervalIntegrable_and_integral_sum Finset.univ fun l _ ↦ ?_
  let F : ℝ → ℝ := fun q ↦ g₂ k l (φ₀₂ (l, k) + q)
  let DF : ℝ → ℝ := fun q ↦ memductance (g₂ k l) (φ₀₂ (l, k) + q)
  have hDF_cont : Continuous DF :=
    (hg₂.memductance_continuous k l).comp (continuous_const.add continuous_id)
  have hF_deriv : ∀ q, HasDerivAt F (DF q) q := fun q ↦ by
    have hder : HasDerivAt (g₂ k l) (memductance (g₂ k l) (φ₀₂ (l, k) + q)) (φ₀₂ (l, k) + q) := by
      rw [memductance_def]; exact ((hg₂.isFluxMemristor k l).differentiable _).hasDerivAt
    simpa only [Function.comp_def, mul_one, F, DF] using hder.comp q ((hasDerivAt_id q).const_add _)
  have hpiece := intervalIntegrable_and_integral_comp_pulseAntideriv (a := x l)
    hτ hs ht hDF_cont hF_deriv
  have hmatch : Set.EqOn
      (fun u ↦ memductance (g₂ k l) (crossbarFlux (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ u (l, k)) *
        pulseWave τ s (x l) u)
      (fun u ↦ DF (pulseAntideriv τ s (x l) u) * pulseWave τ s (x l) u) (Set.Icc 0 t) :=
    fun u hu ↦ by
      have hfl : crossbarFlux (fun _ ↦ 1) (matVecInput τ s x) φ₀₂ u (l, k) =
          φ₀₂ (l, k) + pulseAntideriv τ s (x l) u := by
        rw [crossbarFlux_one_apply (intervalIntegrable_matVecInput τ s x u) l k]
        simp [integral_pulseWave_eq_pulseAntideriv hτ hs hu.1]
      simp only [DF, hfl]
  refine ⟨hpiece.1.congr fun u hu ↦
      (hmatch (Set.Ioc_subset_Icc_self (Set.uIoc_of_le ht ▸ hu))).symm, ?_⟩
  rw [intervalIntegral.integral_congr fun u hu ↦ hmatch (Set.uIcc_of_le ht ▸ hu), hpiece.2]
  dsimp only [F]; rw [add_zero]

/-- The driving term `(crossbarIncidence m n)ᵀ *ᵥ normalEqFeedbackInput g₂ τ s x φ₀₂ u` is
interval integrable on `[0, T]` for every `T ≥ 0`. -/
theorem intervalIntegrable_normalEqFeedbackInput {m n : ℕ} {g₂ : Fin m → Fin n → ℝ → ℝ}
    {β₂ τ s T : ℝ} (hg₂ : IsCrossbarMemristorArray g₂ β₂) (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (hT : 0 ≤ T) (x : Fin n → ℝ) (φ₀₂ : Fin n × Fin m → ℝ) :
    IntervalIntegrable
      (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ normalEqFeedbackInput g₂ τ s x φ₀₂ u)
      MeasureTheory.volume 0 T := by
  refine intervalIntegrable_pi_of_coords fun lk ↦ ?_
  simp only [crossbarIncidence_transpose_mulVec, normalEqFeedbackInput_inl,
    normalEqFeedbackInput_inr, zero_sub]
  exact (normalEqFeedback_row_integral hg₂ hτ hs hT x φ₀₂ lk.2).1.neg

private lemma crossbarFlux_normalEqFeedbackInput_eq_of_antideriv_zero {m n : ℕ}
    {g₂ : Fin m → Fin n → ℝ → ℝ} {β₂ τ s t : ℝ} (hg₂ : IsCrossbarMemristorArray g₂ β₂)
    (hτ : 0 < τ) (hs : 2 * τ ≤ s) (ht : 0 ≤ t) (x : Fin n → ℝ) (φ₀₁ φ₀₂ : Fin n × Fin m → ℝ)
    (hz : ∀ l : Fin n, pulseAntideriv τ s (x l) t = 0) :
    crossbarFlux (fun _ ↦ 1) (normalEqFeedbackInput g₂ τ s x φ₀₂) φ₀₁ t = φ₀₁ := by
  ext ⟨l, k⟩
  rw [crossbarFlux_one_apply (intervalIntegrable_normalEqFeedbackInput hg₂ hτ hs ht x φ₀₂) l k]
  simp only [normalEqFeedbackInput_inl, normalEqFeedbackInput_inr, zero_sub,
    intervalIntegral.integral_neg, (normalEqFeedback_row_integral hg₂ hτ hs ht x φ₀₂ k).2]
  simp [hz]

/-- At the pulse midpoint `t = s`, Array 1's flux under `normalEqFeedbackInput` returns to `φ₀₁`
even when `g₂` is nonlinear. -/
theorem crossbarFlux_normalEqFeedbackInput_at_center {m n : ℕ} {g₂ : Fin m → Fin n → ℝ → ℝ}
    {β₂ τ s : ℝ} (hg₂ : IsCrossbarMemristorArray g₂ β₂) (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (x : Fin n → ℝ) (φ₀₁ φ₀₂ : Fin n × Fin m → ℝ) :
    crossbarFlux (fun _ ↦ 1) (normalEqFeedbackInput g₂ τ s x φ₀₂) φ₀₁ s = φ₀₁ :=
  crossbarFlux_normalEqFeedbackInput_eq_of_antideriv_zero hg₂ hτ hs (by linarith) x φ₀₁ φ₀₂
    fun _ ↦ pulseAntideriv_center hτ

/-- At any horizon `T ≥ s + 2τ`, Array 1's flux under `normalEqFeedbackInput` returns to `φ₀₁`. -/
theorem crossbarFlux_normalEqFeedbackInput_of_ge {m n : ℕ} {g₂ : Fin m → Fin n → ℝ → ℝ}
    {β₂ τ s T : ℝ} (hg₂ : IsCrossbarMemristorArray g₂ β₂) (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (hT : s + 2 * τ ≤ T) (x : Fin n → ℝ) (φ₀₁ φ₀₂ : Fin n × Fin m → ℝ) :
    crossbarFlux (fun _ ↦ 1) (normalEqFeedbackInput g₂ τ s x φ₀₂) φ₀₁ T = φ₀₁ :=
  crossbarFlux_normalEqFeedbackInput_eq_of_antideriv_zero hg₂ hτ hs (by linarith) x φ₀₁ φ₀₂
    fun _ ↦ pulseAntideriv_of_ge hτ hT

/-- Phase 2 of the normal-equation crossbar circuit: feeding Array 2's negated row currents
(under `matVecInput τ s x`) as row potentials into grounded-column Array 1 yields genuine
`IsCrossbarSolution` trajectories on both arrays returning to `φ₀₁, φ₀₂` at `s` and `T`, with
Array 1's column current at `s` equal to `-((Aᵀ * A) *ᵥ x)`. -/
theorem normalEqCrossbar_colCurrent_at_center {m n : ℕ}
    (g₁ g₂ : Fin m → Fin n → ℝ → ℝ) {β₂ τ s T : ℝ}
    (hg₂ : IsCrossbarMemristorArray g₂ β₂) (hτ : 0 < τ) (hs : 2 * τ ≤ s) (hT : s + 2 * τ ≤ T)
    {A : Matrix (Fin m) (Fin n) ℝ} (x : Fin n → ℝ) (φ₀₁ φ₀₂ : Fin n × Fin m → ℝ)
    (hA₁ : memductanceMat g₁ φ₀₁ = A) (hA₂ : memductanceMat g₂ φ₀₂ = A) :
    let P₂ := matVecInput (m := m) τ s x
    let φ₂ := crossbarFlux (fun _ ↦ 1) P₂ φ₀₂
    let J₂ := crossbarCurrent g₂ (fun _ ↦ 1) P₂ φ₀₂
    let P₁' := normalEqFeedbackInput g₂ τ s x φ₀₂
    let φ₁' := crossbarFlux (fun _ ↦ 1) P₁' φ₀₁
    let J₁' := crossbarCurrent g₁ (fun _ ↦ 1) P₁' φ₀₁
    IsCrossbarSolution g₂ T (fun _ ↦ 1) P₂ φ₂ J₂ ∧
    IsCrossbarSolution g₁ T (fun _ ↦ 1) P₁' φ₁' J₁' ∧
    φ₂ s = φ₀₂ ∧ φ₂ T = φ₀₂ ∧ φ₁' s = φ₀₁ ∧ φ₁' T = φ₀₁ ∧
    (fun k ↦ -J₂ s (Sum.inr k)) = A *ᵥ x ∧
    (fun l ↦ J₁' s (Sum.inl l)) = -((Aᵀ * A) *ᵥ x) := by
  intro P₂ φ₂ J₂ P₁' φ₁' J₁'
  have hT0 : 0 ≤ T := by linarith
  have hsol1 : IsCrossbarSolution g₁ T (fun _ ↦ 1) P₁' φ₁' J₁' :=
    isCrossbarSolution_crossbarFlux_of_integrable g₁ hT0 (fun _ ↦ 1) P₁' φ₀₁
      (by simpa only [Matrix.one_mulVec] using
        intervalIntegrable_normalEqFeedbackInput hg₂ hτ hs hT0 x φ₀₂)
  have hφ1s := crossbarFlux_normalEqFeedbackInput_at_center hg₂ hτ hs x φ₀₁ φ₀₂
  have hJ2 := matVecCurrent_at_center g₂ hτ hs x φ₀₂ hA₂
  have hJ1 : (fun l ↦ J₁' s (Sum.inl l)) = -((Aᵀ * A) *ᵥ x) := by
    have hcur := groundedCols_current_eq_neg_transpose_mulVec hsol1 ⟨by linarith, by linarith⟩
      (fun l ↦ normalEqFeedbackInput_inl g₂ τ s x φ₀₂ s l)
    dsimp only [φ₁'] at hcur; rw [hφ1s, hA₁] at hcur
    have hP1r : (fun k ↦ P₁' s (Sum.inr k)) = A *ᵥ x := by
      simpa only [P₁', normalEqFeedbackInput_inr] using hJ2
    rwa [hP1r, Matrix.mulVec_mulVec] at hcur
  exact ⟨isCrossbarSolution_matVecInput g₂ (τ := τ) (s := s) hT0 x φ₀₂, hsol1,
    crossbarFlux_matVecInput_at_center hτ hs x φ₀₂,
    crossbarFlux_matVecInput_of_ge hτ hs hT x φ₀₂, hφ1s,
    crossbarFlux_normalEqFeedbackInput_of_ge hg₂ hτ hs hT x φ₀₁ φ₀₂, hJ2, hJ1⟩

/-- Repair B (coupled two-array normal-equation crossbar least squares): for ANY full-column-rank
matrix `A : Matrix (Fin m) (Fin n) ℝ` (`Function.Injective A.mulVec`) realized by two crossbar
arrays `(g₁, φ₀₁)` and `(g₂, φ₀₂)`, and any `b : Fin m → ℝ`:
1. Phase 1 on Array 1 with `groundedColsRowPulseInput τ s b` outputs `J₁^A(s) = -(Aᵀ *ᵥ b)`;
2. Phase 2 coupling Array 2 (`matVecInput τ s x`) to Array 1 (`normalEqFeedbackInput`) yields
   `J₁'^A(s) = -((Aᵀ * A) *ᵥ x)`;
3. There exists a unique `xStar : Fin n → ℝ` satisfying the KCL column-current balance
   `J₁'^A(s) + J₁^A(s) = 0`, namely `xStar = -(A.pinv *ᵥ b)`, which is the unique Euclidean
   least-squares minimizer of `x ↦ ‖WithLp.toLp 2 (A *ᵥ x + b)‖`. -/
theorem normalEqCrossbarSolution_eq_neg_pinv_mulVec {m n : ℕ}
    (g₁ g₂ : Fin m → Fin n → ℝ → ℝ) {β₂ τ s T : ℝ}
    (hg₂ : IsCrossbarMemristorArray g₂ β₂) (hτ : 0 < τ) (hs : 2 * τ ≤ s) (hT : s + 2 * τ ≤ T)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec) (b : Fin m → ℝ)
    (φ₀₁ φ₀₂ : Fin n × Fin m → ℝ)
    (hA₁ : memductanceMat g₁ φ₀₁ = A) (hA₂ : memductanceMat g₂ φ₀₂ = A) :
    let P₁ := groundedColsRowPulseInput (m := m) (n := n) τ s b
    let φ₁ := crossbarFlux (fun _ ↦ 1) P₁ φ₀₁
    let J₁ := crossbarCurrent g₁ (fun _ ↦ 1) P₁ φ₀₁
    IsCrossbarSolution g₁ T (fun _ ↦ 1) P₁ φ₁ J₁ ∧
    (fun l ↦ J₁ s (Sum.inl l)) = -(Aᵀ *ᵥ b) ∧
    (∀ x : Fin n → ℝ,
      let P₂ := matVecInput (m := m) τ s x
      let φ₂ := crossbarFlux (fun _ ↦ 1) P₂ φ₀₂
      let J₂ := crossbarCurrent g₂ (fun _ ↦ 1) P₂ φ₀₂
      let P₁' := normalEqFeedbackInput g₂ τ s x φ₀₂
      let φ₁' := crossbarFlux (fun _ ↦ 1) P₁' φ₀₁
      let J₁' := crossbarCurrent g₁ (fun _ ↦ 1) P₁' φ₀₁
      (IsCrossbarSolution g₂ T (fun _ ↦ 1) P₂ φ₂ J₂ ∧
        IsCrossbarSolution g₁ T (fun _ ↦ 1) P₁' φ₁' J₁' ∧
        ∀ l, J₁' s (Sum.inl l) + J₁ s (Sum.inl l) = 0) ↔ x = -(A.pinv *ᵥ b)) ∧
    (∃! xStar : Fin n → ℝ,
      (∀ l, crossbarCurrent g₁ (fun _ ↦ 1) (normalEqFeedbackInput g₂ τ s xStar φ₀₂) φ₀₁ s
        (Sum.inl l) + J₁ s (Sum.inl l) = 0) ∧
      xStar = -(A.pinv *ᵥ b)) ∧
    (∀ x : Fin n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ (-(A.pinv *ᵥ b)) + b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x + b)‖) := by
  intro P₁ φ₁ J₁
  obtain ⟨hsol1, _, _, hJ1⟩ := groundedColsRowPulse_colCurrent_at_center g₁ hτ hs hT b φ₀₁ hA₁
  have hiff : ∀ x : Fin n → ℝ,
      (∀ l : Fin n, crossbarCurrent g₁ (fun _ ↦ 1) (normalEqFeedbackInput g₂ τ s x φ₀₂) φ₀₁ s
        (Sum.inl l) + J₁ s (Sum.inl l) = 0) ↔ x = -(A.pinv *ᵥ b) := fun x ↦ by
    obtain ⟨_, _, _, _, _, _, _, hJ1'⟩ :=
      normalEqCrossbar_colCurrent_at_center g₁ g₂ hg₂ hτ hs hT x φ₀₁ φ₀₂ hA₁ hA₂
    have hsum : ∀ l, crossbarCurrent g₁ (fun _ ↦ 1) (normalEqFeedbackInput g₂ τ s x φ₀₂) φ₀₁ s
        (Sum.inl l) + J₁ s (Sum.inl l) = -((Aᵀ * A) *ᵥ x) l + -(Aᵀ *ᵥ b) l := fun l ↦ by
      dsimp only [J₁]; rw [congrFun hJ1' l, congrFun hJ1 l]; rfl
    constructor
    · intro hbal
      exact (neg_pinv_mulVec_eq_of_normal hA (by
        ext l; have hl := hbal l; rw [hsum l] at hl
        dsimp only [Pi.neg_apply] at hl ⊢; linarith)).symm
    · rintro rfl l
      have hnormal : (Aᵀ * A) *ᵥ (-(A.pinv *ᵥ b)) = -(Aᵀ *ᵥ b) := by
        have hn := Matrix.conjTranspose_mul_self_mulVec_pinv A (-b)
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hn
        rw [← Matrix.mulVec_neg, hn, Matrix.mulVec_neg]
      rw [hsum l, hnormal]; simp
  refine ⟨hsol1, hJ1, fun x ↦ ?_, ⟨-(A.pinv *ᵥ b), ⟨(hiff _).mpr rfl, rfl⟩, fun _ hy ↦ hy.2⟩,
    (unique_leastSquares_of_mulVec_injective hA b).2.1⟩
  obtain ⟨hsol2, hsol1', _⟩ :=
    normalEqCrossbar_colCurrent_at_center g₁ g₂ hg₂ hτ hs hT x φ₀₁ φ₀₂ hA₁ hA₂
  exact ⟨fun ⟨_, _, hbal⟩ ↦ (hiff x).mp hbal, fun hxeq ↦ ⟨hsol2, hsol1', (hiff x).mpr hxeq⟩⟩

end RepairedLeastSquares

/-! ### 6. Joint intended-domain benchmark -/

section IntendedDomainBenchmark

/-- Joint non-degenerate intended-domain sanity theorem on a concrete `2 × 2` invertible
`sqrtAddCharge` array `A = Matrix.of [[1, 2], [3, 5]]` and a concrete `2 × 1` overdetermined
`sqrtAddCharge` array `A_rect = Matrix.of [[1], [2]]`: all hypotheses and conclusions of
`IsCrossbarMemristorArray`, non-destructive reading, switch necessity, single-memristor,
sequential, and diagonal-parallel writing, one-step matrix-vector evaluation with post-writing
error bounds, and both square invertible and overdetermined normal-equation least squares hold
jointly and non-vacuously. -/
theorem intendedDomain_twoByTwo_benchmark :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun k l ↦ if k.1 = 0 then (if l.1 = 0 then 1 else 2) else (if l.1 = 0 then 3 else 5)
    let g : Fin 2 → Fin 2 → ℝ → ℝ := fun k l ↦ sqrtAddCharge (A k l)
    let φ₀ : Fin 2 × Fin 2 → ℝ := 0
    let φ_init : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let A_rect : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k.1 = 0 then 1 else 2
    let g_rect : Fin 2 → Fin 1 → ℝ → ℝ := fun k l ↦ sqrtAddCharge (A_rect k l)
    let φ₀_rect : Fin 1 × Fin 2 → ℝ := 0
    IsCrossbarMemristorArray g 23 ∧ IsCrossbarMemristorArray g_rect 7 ∧
    memductanceMat g φ₀ = A ∧ A ∈ desiredMemductances g ∧
    memductanceMat g_rect φ₀_rect = A_rect ∧ A_rect ∈ desiredMemductances g_rect ∧
    SolvesReadingProblem g (readingHorizon 1 (canonicalReadingTimes 1 2))
      (readingInput 1 (canonicalReadingTimes 1 2)) ∧
    reachableMemductances g φ₀ ⊂ desiredMemductances g ∧
    (∀ k l, ∃ N : ℕ,
      let P := writingSingleInput
        (writingVoltSeq (memductance (g k l)) (A k l) (φ_init (l, k)) 1 (1 / 25)) 1 N l
      |A k l - memductanceMat g (crossbarFlux (fun _ ↦ singleSwitch k l) P φ_init N) k l| ≤
        (1 / 4 : ℝ)) ∧
    SolvesWritingProblem g A (1 / 4) φ_init
      (∑ k : Fin 2, ∑ l : Fin 2, singleMemristorStopTime g A (1 / 4) φ_init 1 (1 / 25) k l)
      (concatSwitch (sequentialWritingPhases g A (1 / 4) φ_init 1 (1 / 25)))
      (concatInput (sequentialWritingPhases g A (1 / 4) φ_init 1 (1 / 25))) ∧
    ((diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)).length = 2 ∧
      SolvesWritingProblem g A (1 / 4) φ_init
        (concatHorizon (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)))
        (concatSwitch (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)))
        (concatInput (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)))) ∧
    ((fun k ↦ -crossbarCurrent g (fun _ ↦ 1) (matVecInput 1 2 ![1, -2]) φ₀ 2 (Sum.inr k)) =
        ![-3, -7] ∧
      crossbarFlux (fun _ ↦ 1) (matVecInput 1 2 ![1, -2]) φ₀ 4 = φ₀ ∧
      ∀ k : Fin 2,
        |(-crossbarCurrent g (fun _ ↦ 1) (matVecInput 1 2 ![1, -2])
            (crossbarFlux (concatSwitch (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)))
              (concatInput (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25))) φ_init
              (concatHorizon (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)))) 2 (Sum.inr k)) -
          (A *ᵥ ![1, -2]) k| ≤ 3 / 4) ∧
    (Function.Injective A.mulVec ∧ Function.Injective A.vecMul ∧ A.rank = 2 ∧
      -(A.pinv *ᵥ ![1, 2]) = ![1, -1] ∧
      (∀ x : Fin 2 → ℝ,
        ‖WithLp.toLp 2 (A *ᵥ ![1, -1] + ![1, 2])‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x + ![1, 2])‖)) ∧
    (Function.Injective A_rect.mulVec ∧ A_rect.rank = 1 ∧
      (∃! xStar : Fin 1 → ℝ,
        (∀ l, crossbarCurrent g_rect (fun _ ↦ 1)
            (normalEqFeedbackInput g_rect 1 2 xStar φ₀_rect) φ₀_rect 2 (Sum.inl l) +
          crossbarCurrent g_rect (fun _ ↦ 1)
            (groundedColsRowPulseInput 1 2 ![5, 0]) φ₀_rect 2 (Sum.inl l) = 0) ∧
        xStar = ![-1]) ∧
      ∀ x : Fin 1 → ℝ,
        ‖WithLp.toLp 2 (A_rect *ᵥ ![-1] + ![5, 0])‖ ≤ ‖WithLp.toLp 2 (A_rect *ᵥ x + ![5, 0])‖) := by
  intro A g φ₀ φ_init A_rect g_rect φ₀_rect
  have hApos : ∀ k l, 0 < A k l := fun k l ↦ by fin_cases k <;> fin_cases l <;> norm_num [A]
  have hAr_pos : ∀ k l, 0 < A_rect k l := fun k l ↦ by
    fin_cases k <;> fin_cases l <;> norm_num [A_rect]
  have h23 : (2 * (∑ k : Fin 2, ∑ l : Fin 2, A k l) + 1) = 23 := by
    simp [A, Fin.sum_univ_two]; norm_num
  have h7 : (2 * (∑ k : Fin 2, ∑ l : Fin 1, A_rect k l) + 1) = 7 := by
    simp [A_rect, Fin.sum_univ_two]; norm_num
  have hg : IsCrossbarMemristorArray g 23 := h23 ▸ sqrtAdd_isCrossbarMemristorArray A hApos
  have hg_rect : IsCrossbarMemristorArray g_rect 7 :=
    h7 ▸ sqrtAdd_isCrossbarMemristorArray A_rect hAr_pos
  have hmat0 : memductanceMat g φ₀ = A := by
    ext k l; simp [g, φ₀, memductanceMat_apply, memductance_sqrtAddCharge_zero]
  have hmat0_rect : memductanceMat g_rect φ₀_rect = A_rect := by
    ext k l; simp [g_rect, φ₀_rect, memductanceMat_apply, memductance_sqrtAddCharge_zero]
  have hdes : A ∈ desiredMemductances g := hmat0 ▸ memductanceMat_mem_desiredMemductances hg φ₀
  have hdes_rect : A_rect ∈ desiredMemductances g_rect :=
    hmat0_rect ▸ memductanceMat_mem_desiredMemductances hg_rect φ₀_rect
  have hαT : (1 / 25 : ℝ) * 1 < 2 / 23 := by norm_num
  have hterm : ∀ k l, ∃ N : ℕ,
      let P := writingSingleInput
        (writingVoltSeq (memductance (g k l)) (A k l) (φ_init (l, k)) 1 (1 / 25)) 1 N l
      |A k l - memductanceMat g (crossbarFlux (fun _ ↦ singleSwitch k l) P φ_init N) k l| ≤
        (1 / 4 : ℝ) := fun k l ↦ by
    obtain ⟨N, _, hbd, _⟩ := writingAlgorithm_terminates hg hdes (by norm_num : (0 : ℝ) < 1 / 4)
      k l (by norm_num : (0 : ℝ) < 1 / 25) one_pos hαT φ_init
    exact ⟨N, by simpa using hbd⟩
  have hdiag := diagonalParallelWriting_solves_problem hg hdes (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 25) one_pos hαT φ_init
  have hmv : (fun k ↦ -crossbarCurrent g (fun _ ↦ 1) (matVecInput 1 2 ![1, -2]) φ₀ 2 (Sum.inr k)) =
      ![-3, -7] := by
    rw [matVecCurrent_at_center g one_pos (by norm_num) ![1, -2] φ₀ hmat0]
    ext k; fin_cases k <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hmv_approx : ∀ k : Fin 2,
      |(-crossbarCurrent g (fun _ ↦ 1) (matVecInput 1 2 ![1, -2])
          (crossbarFlux (concatSwitch (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)))
            (concatInput (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25))) φ_init
            (concatHorizon (diagParallelPhases g A (1 / 4) φ_init 1 (1 / 25)))) 2 (Sum.inr k)) -
        (A *ᵥ ![1, -2]) k| ≤ 3 / 4 := fun k ↦ by
    have hbd := approximate_matVec_after_writing hdiag.2 one_pos
      (by norm_num : (2 : ℝ) * 1 ≤ 2) ![1, -2] k
    have hsum : ∑ l : Fin 2, |(![1, -2] : Fin 2 → ℝ) l| = 3 := by rw [Fin.sum_univ_two]; norm_num
    rw [hsum] at hbd; linarith
  have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦ by
    have h0 := congrFun hxy 0; have h1 := congrFun hxy 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext l; fin_cases l <;> simp <;> linarith
  have hA_vec_inj : Function.Injective A.vecMul := fun x y hxy ↦ by
    have h0 := congrFun hxy 0; have h1 := congrFun hxy 1
    simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    ext k; fin_cases k <;> simp <;> linarith
  have hpinvA : -(A.pinv *ᵥ ![1, 2]) = ![1, -1] := neg_pinv_mulVec_eq_of_normal hA_inj <| by
    have h00 : A 0 0 = 1 := by simp [A]
    have h01 : A 0 1 = 2 := by simp [A]
    have h10 : A 1 0 = 3 := by simp [A]
    have h11 : A 1 1 = 5 := by simp [A]
    ext l; fin_cases l <;>
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11] <;>
      norm_num
  have hAr_inj : Function.Injective A_rect.mulVec := fun x y hxy ↦ by
    have h0 := congrFun hxy 0
    simp only [A_rect, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Fin.val_zero, ↓reduceIte, one_mul] at h0
    ext l; rw [Fin.eq_zero l]; exact h0
  have hpinvAr : -(A_rect.pinv *ᵥ ![5, 0]) = ![-1] := neg_pinv_mulVec_eq_of_normal hAr_inj <| by
    ext l; fin_cases l
    have hr0 : A_rect 0 0 = 1 := by simp [A_rect]
    have hr1 : A_rect 1 0 = 2 := by simp [A_rect]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, hr0, hr1]
    norm_num
  have hnormeq := normalEqCrossbarSolution_eq_neg_pinv_mulVec g_rect g_rect hg_rect one_pos
    (by norm_num : (2 : ℝ) * 1 ≤ 2) (by norm_num : (2 : ℝ) + 2 * 1 ≤ 4) hAr_inj ![5, 0]
    φ₀_rect φ₀_rect hmat0_rect hmat0_rect
  refine ⟨hg, hg_rect, hmat0, hdes, hmat0_rect, hdes_rect,
    readingInput_solves_readingProblem (m := 2) (n := 2) g
      (isReadingSchedule_canonicalReadingTimes 2 one_pos),
    reachableMemductances_ssubset_desiredMemductances hg (le_refl 2) (le_refl 2) φ₀,
    hterm, sequentialWriting_solves_problem hg hdes (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 25) one_pos hαT φ_init,
    ⟨hdiag.1, hdiag.2⟩,
    ⟨hmv, crossbarFlux_matVecInput_of_ge one_pos (by norm_num) (by norm_num) ![1, -2] φ₀,
      hmv_approx⟩,
    ⟨hA_inj, hA_vec_inj, by simpa using (Matrix.rank_eq_card_iff_mulVec_injective A).mpr hA_inj,
      hpinvA, by simpa only [hpinvA] using
        (unique_leastSquares_of_mulVec_injective hA_inj ![1, 2]).2.1⟩,
    ⟨hAr_inj, by simpa using (Matrix.rank_eq_card_iff_mulVec_injective A_rect).mpr hAr_inj, ?_,
      by simpa only [hpinvAr] using hnormeq.2.2.2.2⟩⟩
  obtain ⟨xStar, ⟨hx_bal, hx_eq⟩, hx_uniq⟩ := hnormeq.2.2.2.1
  exact ⟨xStar, ⟨hx_bal, hx_eq.trans hpinvAr⟩,
    fun y ⟨hy_bal, hy_eq⟩ ↦ hx_uniq y ⟨hy_bal, hy_eq.trans hpinvAr.symm⟩⟩

end IntendedDomainBenchmark

end Papers.arxiv_2409_15136
