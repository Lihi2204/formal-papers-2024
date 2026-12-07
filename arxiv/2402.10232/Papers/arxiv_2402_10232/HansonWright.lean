module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v4),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.HansonWrightEngine

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# High-Dimensional Hanson-Wright Inequalities for `arXiv:2402.10232v4`

Formalization of the off-diagonal high-dimensional Hanson-Wright inequalities in Yingru Li,
*"Simple, unified analysis of Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v4`):

1. **Generalized HDHW (`thm:hdhw-gen`)**: parameterized MGF bounds
   (`mgf_vecQuadFormOffDiag_hadamard_le`, `mgf_vecQuadFormOffDiag_hadamard_le_tight`) and tail
   bounds with exact constants `64` and `8` (`measureReal_abs_vecQuadFormOffDiag_hadamard_ge_le`,
   sharpened `measureReal_abs_vecQuadFormOffDiag_hadamard_offDiag_ge_le`).
2. **HDHW (`thm:hdhw`)**: `b = 1` specialization (`mgf_vecQuadFormOffDiag_le`,
   `measureReal_abs_vecQuadFormOffDiag_ge_le`).
3. **Rank-1 sharpened HDHW (`thm:hdhw_rankOne`)**: `A = y yᵀ` specialization with tightened
   block norms giving constants `16`, `4` (MGF factors `3`, `9 / 4`).

## Source correspondence
* `sections/jl.tex`: `\label{thm:hdhw}`, `\label{thm:hdhw-gen}`.
* `sections/hanson-wright.tex`: Step 5 (optimization of `\lambda`).
* `appendix/general-hdhw.tex`: Step 5.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2402_10232

section HDHWMain

/-- **Parameterized generalized HDHW MGF bound (`thm:hdhw-gen`, arbitrary `L_op`)**. -/
theorem mgf_vecQuadFormOffDiag_hadamard_le_of_log_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0}
    {Kmax L_op : ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ k : Fin m, min ‖hadamardMat b A k‖₊ ‖(hadamardMat b A k).offDiagPart‖₊ ≤ L_op)
    {z0 c_log : ℝ} (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z)
    {lam : ℝ} (hlam : 4 * (Kmax : ℝ) ^ 2 * (L_op : ℝ) * |lam| ≤ Real.sqrt z0) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A
          (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))) ∂P ≤
        Real.exp (16 * c_log * lam ^ 2 *
          ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (hadamardMat b A k).offDiagPart i j ^ 2)) := by
  refine mgf_vecQuadFormOffDiag_hadamard_le_of_block_le hindep hX hKmax b A hz0_pos hz0_lt
    L_op.coe_nonneg hlog (fun Λ k ↦ (l2_opNorm_blockRestrict_hadamard_le b A k Λ).trans (by
      exact_mod_cast hL k))
    (fun Λ ↦ Finset.sum_le_sum fun k _ ↦ ?_) hlam
  rw [← sum_ite_mem_compl Λ (fun i j ↦ hadamardMat b A k i j ^ 2)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h
  · rw [Matrix.offDiagPart_apply_of_ne _ (ne_of_mem_of_not_mem h.1 (Finset.mem_compl.mp h.2))]
  · exact sq_nonneg _

/-- **Parameterized generalized HDHW MGF bound (`thm:hdhw-gen`)**. -/
theorem mgf_vecQuadFormOffDiag_hadamard_le_of_log_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) {z0 c_log : ℝ} (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z) {lam : ℝ}
    (hlam : 4 * (Kmax : ℝ) ^ 2 *
        ((Finset.univ.sup fun k : Fin m ↦
          min ‖hadamardMat b A k‖₊ ‖(hadamardMat b A k).offDiagPart‖₊ : ℝ≥0) : ℝ) * |lam| ≤
        Real.sqrt z0) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A
          (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))) ∂P ≤
        Real.exp (16 * c_log * lam ^ 2 *
          ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (hadamardMat b A k).offDiagPart i j ^ 2)) :=
  mgf_vecQuadFormOffDiag_hadamard_le_of_log_le_of_le hindep hX hKmax b A
    (fun k ↦ Finset.le_sup (f := fun j ↦ min ‖hadamardMat b A j‖₊
      ‖(hadamardMat b A j).offDiagPart‖₊) (Finset.mem_univ k)) hz0_pos hz0_lt hlog hlam

/-- **Generalized HDHW MGF bound (`z₀ = 9 / 16`, `c_log = 3 / 4`, factor `12`)**. -/
theorem mgf_vecQuadFormOffDiag_hadamard_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : 4 * (Kmax : ℝ) ^ 2 *
        ((Finset.univ.sup fun k : Fin m ↦ ‖hadamardMat b A k‖₊ : ℝ≥0) : ℝ) * |lam| ≤
        3 / 4) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A
          (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))) ∂P ≤
        Real.exp (12 * lam ^ 2 *
          ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (hadamardMat b A k).offDiagPart i j ^ 2)) := by
  have hsqrt : (3 / 4 : ℝ) = Real.sqrt (9 / 16) := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [show (16 * (3 / 4 : ℝ) : ℝ) = 12 by norm_num] using
    mgf_vecQuadFormOffDiag_hadamard_le_of_log_le_of_le hindep hX hKmax b A
      (L_op := Finset.univ.sup fun k : Fin m ↦ ‖hadamardMat b A k‖₊)
      (fun k ↦ (min_le_left _ _).trans
        (Finset.le_sup (f := fun j : Fin m ↦ ‖hadamardMat b A j‖₊) (Finset.mem_univ k)))
      (z0 := 9 / 16) (c_log := 3 / 4) (by norm_num) (by norm_num)
      (fun _ hz ↦ neg_half_log_one_sub_le_three_fourths hz) (hsqrt ▸ hlam)

/-- **Tightened generalized HDHW MGF bound (`z₀ = 21 / 100`, `c_log = 9 / 16`, factor `9`)**. -/
theorem mgf_vecQuadFormOffDiag_hadamard_le_tight {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : 4 * (Kmax : ℝ) ^ 2 *
        ((Finset.univ.sup fun k : Fin m ↦ ‖hadamardMat b A k‖₊ : ℝ≥0) : ℝ) * |lam| ≤
        Real.sqrt (21 / 100)) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A
          (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))) ∂P ≤
        Real.exp (9 * lam ^ 2 *
          ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (hadamardMat b A k).offDiagPart i j ^ 2)) := by
  simpa only [show (16 * (9 / 16 : ℝ) : ℝ) = 9 by norm_num] using
    mgf_vecQuadFormOffDiag_hadamard_le_of_log_le_of_le hindep hX hKmax b A
      (L_op := Finset.univ.sup fun k : Fin m ↦ ‖hadamardMat b A k‖₊)
      (fun k ↦ (min_le_left _ _).trans
        (Finset.le_sup (f := fun j : Fin m ↦ ‖hadamardMat b A j‖₊) (Finset.mem_univ k)))
      (z0 := 21 / 100) (c_log := 9 / 16) (by norm_num) (by norm_num)
      (fun _ hz ↦ neg_half_log_one_sub_le_nine_sixteenths hz) hlam

private lemma measureReal_ge_exp_min_of_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hmgf : ∀ lam : ℝ, 0 ≤ lam → 4 * L * lam ≤ 3 / 4 →
      Integrable (fun ω ↦ Real.exp (lam * S ω)) P ∧
        ∫ ω, Real.exp (lam * S ω) ∂P ≤ Real.exp (12 * lam ^ 2 * M))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ S ω} ≤ Real.exp (-min (t ^ 2 / (64 * M)) (t / (8 * L))) := by
  have hprob_le_one : P.real {ω | t ≤ S ω} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hprob_le_one]
  rcases hM.eq_or_lt with rfl | hM_pos
  · simp only [mul_zero, div_zero]
    rw [min_eq_left (div_nonneg ht (mul_nonneg (by norm_num) hL)), neg_zero, Real.exp_zero]
    exact hprob_le_one
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp only [mul_zero, div_zero]
    rw [min_eq_right (div_nonneg (sq_nonneg t) (mul_nonneg (by norm_num) hM_pos.le)),
      neg_zero, Real.exp_zero]
    exact hprob_le_one
  have hmarkov {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_bd : 4 * L * lam ≤ 3 / 4) :
      P.real {ω | t ≤ S ω} ≤ Real.exp (-lam * t + 12 * lam ^ 2 * M) := by
    have hm := hmgf lam hlam0 hlam_bd
    have h1 := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P) t hlam0 hm.1
    have h2 := mul_le_mul_of_nonneg_left hm.2 (Real.exp_nonneg (-lam * t))
    refine (h1.trans (by simpa [ProbabilityTheory.mgf] using h2)).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  rcases le_total (t * L) ((9 / 2 : ℝ) * M) with hreg1 | hreg2
  · set lam : ℝ := t / (24 * M)
    have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
    have hlam_bd : 4 * L * lam ≤ 3 / 4 := by
      dsimp [lam]; rw [show 4 * L * (t / (24 * M)) = (t * L) / (6 * M) by ring,
        div_le_iff₀ (by positivity)]; linarith
    refine (hmarkov hlam0 hlam_bd).trans (Real.exp_le_exp.mpr ?_)
    rw [show -lam * t + 12 * lam ^ 2 * M = -(t ^ 2 / (48 * M)) by
      dsimp [lam]; field_simp [hM_pos.ne']; ring, neg_le_neg_iff]
    exact (min_le_left _ _).trans
      (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith))
  · set lam : ℝ := 3 / (16 * L)
    have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
    have hlam_bd : 4 * L * lam ≤ 3 / 4 := by dsimp [lam]; field_simp [hL_pos.ne']; norm_num
    refine (hmarkov hlam0 hlam_bd).trans (Real.exp_le_exp.mpr ?_)
    rcases le_or_gt (t * L) (8 * M) with hmid | htail
    · rw [min_eq_left (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)]
      have hquad : (t * L - 3 * M) * (t * L - 9 * M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hclear : -lam * t + 12 * lam ^ 2 * M + t ^ 2 / (64 * M) =
          ((t * L - 3 * M) * (t * L - 9 * M)) / (64 * M * L ^ 2) := by
        dsimp [lam]; field_simp [hM_pos.ne', hL_pos.ne']; ring
      linarith [hclear ▸ div_nonpos_of_nonpos_of_nonneg hquad (by positivity : 0 ≤ 64 * M * L ^ 2)]
    · rw [min_eq_right (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)]
      have hclear : -lam * t + 12 * lam ^ 2 * M + t / (8 * L) =
          (27 * M - 4 * (t * L)) / (64 * L ^ 2) := by
        dsimp [lam]; field_simp [hL_pos.ne']; ring
      linarith [hclear ▸ div_nonpos_of_nonpos_of_nonneg (by linarith : 27 * M - 4 * (t * L) ≤ 0)
        (by positivity : 0 ≤ 64 * L ^ 2)]

private lemma vecQuadFormOffDiag_hadamard_eq_zero_of_sum_sq_eq_zero {m n : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (h0 : ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (hadamardMat b A k).offDiagPart i j ^ 2 = 0) :
    vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * x i k)) = 0 := by
  have hterm : ∀ k i j, (hadamardMat b A k).offDiagPart i j = 0 := fun k i j ↦
    sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0 k (Finset.mem_univ k) |> fun h1 ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _).mp h1 i (Finset.mem_univ i) |> fun h2 ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h2 j (Finset.mem_univ j))
  rw [vecQuadFormOffDiag_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · rfl
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hz := hterm k i j; rw [Matrix.offDiagPart_apply_of_ne _ hij, hadamardMat_apply] at hz
    calc A i j * (b j k * x j k * (b i k * x i k))
        = (A i j * b i k * b j k) * (x i k * x j k) := by ring
      _ = 0 := by rw [hz, zero_mul]

/-- **Generalized HDHW one-sided tail bound** (`thm:hdhw-gen`, off-diagonal & custom `L_op`). -/
theorem measureReal_vecQuadFormOffDiag_hadamard_ge_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0}
    {Kmax L_op : ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ k : Fin m, min ‖hadamardMat b A k‖₊ ‖(hadamardMat b A k).offDiagPart‖₊ ≤ L_op)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))} ≤
      Real.exp (-min
        (t ^ 2 / (64 * ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          (hadamardMat b A k).offDiagPart i j ^ 2)))
        (t / (8 * ((Kmax : ℝ) ^ 2 * (L_op : ℝ))))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsqrt : (3 / 4 : ℝ) = Real.sqrt (9 / 16) := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine measureReal_ge_exp_min_of_mgf_bound (by positivity) (by positivity) ?_ ht
  intro lam hlam0 hlam_bd
  have hmgf := mgf_vecQuadFormOffDiag_hadamard_le_of_log_le_of_le hindep hX hKmax b A hL
    (z0 := 9 / 16) (c_log := 3 / 4) (by norm_num) (by norm_num)
    (fun _ hz ↦ neg_half_log_one_sub_le_three_fourths hz) (lam := lam)
    (by simpa only [← hsqrt, abs_of_nonneg hlam0, mul_assoc] using hlam_bd)
  simpa only [show (16 * (3 / 4 : ℝ) : ℝ) = 12 by norm_num] using hmgf

/-- **Generalized HDHW two-sided tail bound (`thm:hdhw-gen`, off-diagonal Frobenius & custom
`L_op`)**. -/
theorem measureReal_abs_vecQuadFormOffDiag_hadamard_ge_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0}
    {Kmax L_op : ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ k : Fin m, min ‖hadamardMat b A k‖₊ ‖(hadamardMat b A k).offDiagPart‖₊ ≤ L_op)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))|} ≤
      2 * Real.exp (-min
        (t ^ 2 / (64 * ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          (hadamardMat b A k).offDiagPart i j ^ 2)))
        (t / (8 * ((Kmax : ℝ) ^ 2 * (L_op : ℝ))))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hpos := measureReal_vecQuadFormOffDiag_hadamard_ge_le_of_le hindep hX hKmax b A hL ht
  have hoff_neg : ∀ k : Fin m, (-hadamardMat b A k).offDiagPart =
      -(hadamardMat b A k).offDiagPart := fun k ↦ by
    ext i j; by_cases hij : i = j <;> simp [Matrix.offDiagPart_def, hij]
  have hL_neg : ∀ k : Fin m, min ‖hadamardMat b (-A) k‖₊
      ‖(hadamardMat b (-A) k).offDiagPart‖₊ ≤ L_op := fun k ↦ by
    rw [hadamardMat_neg, nnNorm_neg, hoff_neg, nnNorm_neg]
    exact hL k
  have hneg := measureReal_vecQuadFormOffDiag_hadamard_ge_le_of_le hindep hX hKmax b (-A) hL_neg ht
  have hsum_neg : (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        (-hadamardMat b A k).offDiagPart i j ^ 2) =
      ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (hadamardMat b A k).offDiagPart i j ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hoff_neg, Matrix.neg_apply, neg_sq]
  simp only [vecQuadFormOffDiag_neg, hadamardMat_neg, hsum_neg] at hneg
  have hsub : {ω | t ≤ |vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))|} ⊆
      {ω | t ≤ vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))} ∪
        {ω | t ≤ -vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))} :=
    fun ω hω ↦ by simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; exact le_abs.mp hω
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hpos hneg).trans_eq (by ring))

/-- **Generalized HDHW two-sided tail bound (`thm:hdhw-gen`, sharpened off-diagonal version)**. -/
theorem measureReal_abs_vecQuadFormOffDiag_hadamard_offDiag_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0}
    {Kmax : ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))|} ≤
      2 * Real.exp (-min
        (t ^ 2 / (64 * ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          (hadamardMat b A k).offDiagPart i j ^ 2)))
        (t / (8 * ((Kmax : ℝ) ^ 2 * ((Finset.univ.sup fun k : Fin m ↦
          min ‖hadamardMat b A k‖₊ ‖(hadamardMat b A k).offDiagPart‖₊ : ℝ≥0) : ℝ))))) :=
  measureReal_abs_vecQuadFormOffDiag_hadamard_ge_le_of_le hindep hX hKmax b A
    (fun k ↦ Finset.le_sup (f := fun j ↦ min ‖hadamardMat b A j‖₊
      ‖(hadamardMat b A j).offDiagPart‖₊) (Finset.mem_univ k)) ht

/-- **Generalized High-Dimensional Hanson-Wright inequality** (`thm:hdhw-gen`, `jl.tex:82`). -/
theorem measureReal_abs_vecQuadFormOffDiag_hadamard_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0}
    {Kmax : ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))|} ≤
      2 * Real.exp (-min
        (t ^ 2 / (64 * ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          hadamardMat b A k i j ^ 2)))
        (t / (8 * ((Kmax : ℝ) ^ 2 *
          ((Finset.univ.sup fun k : Fin m ↦ ‖hadamardMat b A k‖₊ : ℝ≥0) : ℝ))))) := by
  have h1 := measureReal_abs_vecQuadFormOffDiag_hadamard_ge_le_of_le hindep hX hKmax b A
    (L_op := Finset.univ.sup fun k : Fin m ↦ ‖hadamardMat b A k‖₊)
    (fun k ↦ (min_le_left _ _).trans
      (Finset.le_sup (f := fun j : Fin m ↦ ‖hadamardMat b A j‖₊) (Finset.mem_univ k))) ht
  rcases eq_or_ne Kmax 0 with rfl | hK0
  · simpa using h1
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ (_ : _ ∈ Finset.univ) ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ :
      0 ≤ ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (hadamardMat b A k).offDiagPart i j ^ 2) with
    h0 | hpos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
      have hle : P.real {ω | 0 ≤ |vecQuadFormOffDiag A
          (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))|} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        min_self, neg_zero, Real.exp_zero, mul_one]; linarith
    · have hemp : {ω : Ω | t ≤ |vecQuadFormOffDiag A
          (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [vecQuadFormOffDiag_hadamard_eq_zero_of_sum_sq_eq_zero b A _ h0.symm, abs_zero]
        exact ht_pos
      rw [hemp, measureReal_empty]; positivity
  · refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (min_le_min ?_ le_rfl))) zero_le_two)
    have hKpos : (0 : ℝ) < (Kmax : ℝ) ^ 4 :=
      pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)) 4
    have hfrob : ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (hadamardMat b A k).offDiagPart i j ^ 2 ≤
        ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, hadamardMat b A k i j ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ Matrix.sum_sq_offDiagPart_le (hadamardMat b A k)
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by gcongr)

private lemma mgf_vecQuadFormOffDiag_le_of_log_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (A : Matrix (Fin n) (Fin n) ℝ) {z0 c_log : ℝ}
    (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z)
    {lam : ℝ} (hlam : 4 * (Kmax : ℝ) ^ 2 * ‖A‖ * |lam| ≤ Real.sqrt z0) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A (fun i ↦ X i ω))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A (fun i ↦ X i ω)) ∂P ≤
        Real.exp (16 * c_log * lam ^ 2 *
          ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2)) := by
  let ones : Fin n → EuclideanSpace ℝ (Fin m) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hXeq : ∀ ω, (fun i ↦ WithLp.toLp 2 (fun k ↦ ones i k * X i ω k)) = fun i ↦ X i ω :=
    fun ω ↦ funext fun i ↦ by ext k; simp [ones]
  have hoff : ∀ k : Fin m, (hadamardMat ones A k).offDiagPart = A.offDiagPart :=
    fun k ↦ by rw [hadamardMat_one]
  have h1 := mgf_vecQuadFormOffDiag_hadamard_le_of_log_le_of_le hindep hX hKmax ones A
    (L_op := ‖A‖₊) (fun k ↦ (min_le_left _ _).trans_eq (by simp [ones]))
    hz0_pos hz0_lt hlog (lam := lam) hlam
  simpa only [hXeq, hoff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    show (Kmax : ℝ) ^ 4 * ((m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2) =
      (m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2 by ring] using h1

/-- **One-sided HDHW MGF bound (`b = 1`, `z₀ = 9 / 16`, `c_log = 3 / 4`, factor `12`)**. -/
theorem mgf_vecQuadFormOffDiag_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (A : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : 4 * (Kmax : ℝ) ^ 2 * ‖A‖ * |lam| ≤ 3 / 4) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A (fun i ↦ X i ω))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A (fun i ↦ X i ω)) ∂P ≤
        Real.exp (12 * lam ^ 2 *
          ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2)) := by
  have hsqrt : (3 / 4 : ℝ) = Real.sqrt (9 / 16) := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [show (16 * (3 / 4 : ℝ) : ℝ) = 12 by norm_num] using
    mgf_vecQuadFormOffDiag_le_of_log_le hindep hX hKmax A (by norm_num) (by norm_num)
      (fun _ hz ↦ neg_half_log_one_sub_le_three_fourths hz) (hsqrt ▸ hlam)

/-- **Tightened HDHW MGF bound (`b = 1`, `z₀ = 21 / 100`, `c_log = 9 / 16`, factor `9`)**. -/
theorem mgf_vecQuadFormOffDiag_le_tight {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (A : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : 4 * (Kmax : ℝ) ^ 2 * ‖A‖ * |lam| ≤ Real.sqrt (21 / 100)) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag A (fun i ↦ X i ω))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag A (fun i ↦ X i ω)) ∂P ≤
        Real.exp (9 * lam ^ 2 *
          ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2)) := by
  simpa only [show (16 * (9 / 16 : ℝ) : ℝ) = 9 by norm_num] using
    mgf_vecQuadFormOffDiag_le_of_log_le hindep hX hKmax A (by norm_num) (by norm_num)
      (fun _ hz ↦ neg_half_log_one_sub_le_nine_sixteenths hz) hlam

/-- **One-sided High-Dimensional Hanson-Wright inequality (`thm:hdhw`)**. -/
theorem measureReal_vecQuadFormOffDiag_ge_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ vecQuadFormOffDiag A (fun i ↦ X i ω)} ≤
      Real.exp (-min
        (t ^ 2 / (64 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
        (t / (8 * (Kmax : ℝ) ^ 2 * ‖A‖))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ones : Fin n → EuclideanSpace ℝ (Fin m) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hXeq : ∀ ω, (fun i ↦ WithLp.toLp 2 (fun k ↦ ones i k * X i ω k)) = fun i ↦ X i ω :=
    fun ω ↦ funext fun i ↦ by ext k; simp [ones]
  have hoff : ∀ k : Fin m, (hadamardMat ones A k).offDiagPart = A.offDiagPart :=
    fun k ↦ by rw [hadamardMat_one]
  have h1 := measureReal_vecQuadFormOffDiag_hadamard_ge_le_of_le hindep hX hKmax ones A
    (L_op := ‖A‖₊) (fun k ↦ (min_le_left _ _).trans_eq (by simp [ones])) ht
  simp only [hXeq, hoff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, coe_nnNorm] at h1
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul, mul_zero, div_zero] at h1 ⊢; rwa [← mul_assoc] at h1
  rcases eq_or_ne Kmax 0 with rfl | hK0
  · simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, div_zero] at h1 ⊢; exact h1
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ (_ : _ ∈ Finset.univ) ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _ : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2) with h0 | hpos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · have hle : P.real {ω | 0 ≤ vecQuadFormOffDiag A (fun i ↦ X i ω)} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      simp [hle]
    · have hemp : {ω : Ω | t ≤ vecQuadFormOffDiag A (fun i ↦ X i ω)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hzero : ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (hadamardMat ones A k).offDiagPart i j ^ 2 = 0 := by
          simp [hoff, ← h0]
        have hz := vecQuadFormOffDiag_hadamard_eq_zero_of_sum_sq_eq_zero ones A
          (fun i ↦ X i ω) hzero
        rw [hXeq ω] at hz
        linarith
      rw [hemp, measureReal_empty]; exact Real.exp_nonneg _
  · refine h1.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_min ?_ (le_of_eq (by ring)))))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hK_pos : (0 : ℝ) < (Kmax : ℝ) ^ 4 :=
      pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)) 4
    have hfrob := Matrix.sum_sq_offDiagPart_le A
    rw [show 64 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 =
        64 * ((Kmax : ℝ) ^ 4 * ((m : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2)) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by gcongr)

/-- **High-Dimensional Hanson-Wright inequality (`thm:hdhw`, `sections/jl.tex:23-31`)**:
`P.real {ω | t ≤ |vecQuadFormOffDiag A X ω|} ≤
  2 * exp (-min (t^2 / (64 * m * Kmax^4 * ‖A‖_F^2)) (t / (8 * Kmax^2 * ‖A‖)))`. -/
theorem measureReal_abs_vecQuadFormOffDiag_ge_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |vecQuadFormOffDiag A (fun i ↦ X i ω)|} ≤
      2 * Real.exp (-min
        (t ^ 2 / (64 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
        (t / (8 * (Kmax : ℝ) ^ 2 * ‖A‖))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hpos := measureReal_vecQuadFormOffDiag_ge_le hindep hX hKmax A ht
  have hneg : P.real {ω | t ≤ -vecQuadFormOffDiag A (fun i ↦ X i ω)} ≤
      Real.exp (-min
        (t ^ 2 / (64 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
        (t / (8 * (Kmax : ℝ) ^ 2 * ‖A‖))) := by
    simpa only [vecQuadFormOffDiag_neg, Matrix.neg_apply, neg_sq, norm_neg] using
      measureReal_vecQuadFormOffDiag_ge_le hindep hX hKmax (-A) ht
  have hsub : {ω | t ≤ |vecQuadFormOffDiag A (fun i ↦ X i ω)|} ⊆
      {ω | t ≤ vecQuadFormOffDiag A (fun i ↦ X i ω)} ∪
        {ω | t ≤ -vecQuadFormOffDiag A (fun i ↦ X i ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; exact le_abs.mp hω
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hpos hneg).trans_eq (by ring))

private lemma rankOne_block_opNorm_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (Λ : Finset (Fin n)) :
    ‖Matrix.of (fun i j : Fin n ↦
        if i ∈ Λ ∧ j ∈ Λᶜ then Matrix.vecMulVec y.ofLp y.ofLp i j else 0)‖ ≤
      (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  let y1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i ∈ Λ then y i else 0)
  let y2 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ if j ∈ Λᶜ then y j else 0)
  have hmat : Matrix.of (fun i j : Fin n ↦
      if i ∈ Λ ∧ j ∈ Λᶜ then Matrix.vecMulVec y.ofLp y.ofLp i j else 0) =
      Matrix.vecMulVec y1.ofLp y2.ofLp := by
    ext i j; by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λᶜ <;>
      simp [y1, y2, Matrix.vecMulVec_apply, hi]
  have hnorm_sum : ‖y1‖ ^ 2 + ‖y2‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ Λ <;> simp [y1, y2, hi]
  have hprod : ‖y1‖ * ‖y2‖ ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, ← pow_mul]; nlinarith [sq_nonneg (‖y1‖ ^ 2 - ‖y2‖ ^ 2)]
  rw [hmat, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    (le_of_sq_le_sq ?_ (by positivity)).trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg u))
  have hmul : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec y1.ofLp y2.ofLp)) u‖ ^ 2 =
      ‖y1‖ ^ 2 * ⟪y2, u⟫_ℝ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    rw [show ∑ j : Fin n, y1 i * y2 j * u j = y1 i * ∑ j : Fin n, u j * y2 j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, mul_pow]
  rw [hmul, mul_pow, mul_pow, mul_assoc]
  have hcs : ⟪y2, u⟫_ℝ ^ 2 ≤ ‖y2‖ ^ 2 * ‖u‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y2 u) 2
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

private lemma rankOne_block_frob_le {m n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (Λ : Finset (Fin n)) :
    ∑ _k : Fin m, ∑ i ∈ Λ, ∑ j ∈ Λᶜ, (Matrix.vecMulVec y.ofLp y.ofLp i j) ^ 2 ≤
      (1 / 4 : ℝ) * (m : ℝ) * ‖y‖ ^ 4 := by
  have hsum_y : (∑ i ∈ Λ, y i ^ 2) + ∑ j ∈ Λᶜ, y j ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_add_sum_compl]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hblock : ∑ i ∈ Λ, ∑ j ∈ Λᶜ, (Matrix.vecMulVec y.ofLp y.ofLp i j) ^ 2 =
      (∑ i ∈ Λ, y i ^ 2) * ∑ j ∈ Λᶜ, y j ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.vecMulVec_apply, mul_pow]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hblock]
  have h4 : (∑ i ∈ Λ, y i ^ 2) * ∑ j ∈ Λᶜ, y j ^ 2 ≤ (1 / 4 : ℝ) * ‖y‖ ^ 4 := by
    nlinarith [sq_nonneg ((∑ i ∈ Λ, y i ^ 2) - ∑ j ∈ Λᶜ, y j ^ 2)]
  exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg m)).trans_eq (by ring)

/-- **Parameterized rank-1 sharpened HDHW MGF bound** (`A = y yᵀ`, factor `4 * c_log`). -/
theorem mgf_vecQuadFormOffDiag_vecMulVec_le_of_log_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (y : EuclideanSpace ℝ (Fin n)) {z0 c_log : ℝ} (hz0_pos : 0 < z0)
    (hz0_lt : z0 < 1) (hlog : ∀ z ∈ Set.Icc 0 z0, -(1 / 2 : ℝ) * Real.log (1 - z) ≤ c_log * z)
    {lam : ℝ} (hlam : 2 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 * |lam| ≤ Real.sqrt z0) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp)
        (fun i ↦ X i ω))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp)
          (fun i ↦ X i ω)) ∂P ≤
        Real.exp (4 * c_log * lam ^ 2 * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4)) := by
  let ones : Fin n → EuclideanSpace ℝ (Fin m) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hXeq : ∀ ω, (fun i ↦ WithLp.toLp 2 (fun k ↦ ones i k * X i ω k)) = fun i ↦ X i ω :=
    fun ω ↦ funext fun i ↦ by ext k; simp [ones]
  have h1 := mgf_vecQuadFormOffDiag_hadamard_le_of_block_le hindep hX hKmax ones
    (Matrix.vecMulVec y.ofLp y.ofLp) (L_block := (1 / 2 : ℝ) * ‖y‖ ^ 2)
    (F_block := (1 / 4 : ℝ) * (m : ℝ) * ‖y‖ ^ 4) hz0_pos hz0_lt (by positivity) hlog
    (fun Λ k ↦ by simpa only [ones, hadamardMat_one] using rankOne_block_opNorm_le y Λ)
    (fun Λ ↦ by simpa only [ones, hadamardMat_one] using rankOne_block_frob_le (m := m) y Λ)
    (lam := lam) (by simpa only [show 4 * (Kmax : ℝ) ^ 2 * ((1 / 2 : ℝ) * ‖y‖ ^ 2) * |lam| =
      2 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 * |lam| by ring] using hlam)
  simpa only [hXeq, show 16 * c_log * lam ^ 2 * ((Kmax : ℝ) ^ 4 * ((1 / 4 : ℝ) * (m : ℝ) *
      ‖y‖ ^ 4)) = 4 * c_log * lam ^ 2 * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4) by ring] using h1

/-- **Rank-1 sharpened HDHW MGF bound (`z₀ = 9 / 16`, `c_log = 3 / 4`, factor `3`)**. -/
theorem mgf_vecQuadFormOffDiag_vecMulVec_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : 2 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 * |lam| ≤ 3 / 4) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp)
        (fun i ↦ X i ω))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp)
          (fun i ↦ X i ω)) ∂P ≤
        Real.exp (3 * lam ^ 2 * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4)) := by
  have hsqrt : (3 / 4 : ℝ) = Real.sqrt (9 / 16) := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [show (4 * (3 / 4 : ℝ) : ℝ) = 3 by norm_num] using
    mgf_vecQuadFormOffDiag_vecMulVec_le_of_log_le hindep hX hKmax y
      (z0 := 9 / 16) (c_log := 3 / 4) (by norm_num) (by norm_num)
      (fun _ hz ↦ neg_half_log_one_sub_le_three_fourths hz) (hsqrt ▸ hlam)

/-- **Tightened rank-1 sharpened HDHW MGF bound (`z₀ = 21 / 100`, `c_log = 9 / 16`, `9 / 4`)**. -/
theorem mgf_vecQuadFormOffDiag_vecMulVec_le_tight {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : 2 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 * |lam| ≤ Real.sqrt (21 / 100)) :
    Integrable (fun ω ↦ Real.exp (lam * vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp)
        (fun i ↦ X i ω))) P ∧
      ∫ ω, Real.exp (lam * vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp)
          (fun i ↦ X i ω)) ∂P ≤
        Real.exp ((9 / 4 : ℝ) * lam ^ 2 * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4)) := by
  simpa only [show (4 * (9 / 16 : ℝ) : ℝ) = 9 / 4 by norm_num] using
    mgf_vecQuadFormOffDiag_vecMulVec_le_of_log_le hindep hX hKmax y
      (z0 := 21 / 100) (c_log := 9 / 16) (by norm_num) (by norm_num)
      (fun _ hz ↦ neg_half_log_one_sub_le_nine_sixteenths hz) hlam

/-- **Rank-1 sharpened HDHW tail bound (`thm:hdhw_rankOne`)**:
`P.real {ω | t ≤ |vecQuadFormOffDiag (vecMulVec y y) X ω|} ≤
  2 * exp (-min (t^2 / (16 * m * Kmax^4 * ‖y‖^4)) (t / (4 * Kmax^2 * ‖y‖^2)))`. -/
theorem measureReal_abs_vecQuadFormOffDiag_vecMulVec_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0}
    {Kmax : ℝ≥0} (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp) (fun i ↦ X i ω)|} ≤
      2 * Real.exp (-min
        (t ^ 2 / (16 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4))
        (t / (4 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h1 : P.real {ω | t ≤ vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp) (fun i ↦ X i ω)} ≤
      Real.exp (-min (t ^ 2 / (16 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4))
        (t / (4 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2))) := by
    have h0 := measureReal_ge_exp_min_of_mgf_bound
      (S := fun ω ↦ vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp) (fun i ↦ X i ω))
      (M := (1 / 4 : ℝ) * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4))
      (L := (1 / 2 : ℝ) * ((Kmax : ℝ) ^ 2 * ‖y‖ ^ 2)) (by positivity) (by positivity)
      (fun lam hlam0 hlam_bd ↦ by
        have hm := mgf_vecQuadFormOffDiag_vecMulVec_le hindep hX hKmax y (lam := lam)
          (by simpa only [abs_of_nonneg hlam0,
            show 4 * ((1 / 2 : ℝ) * ((Kmax : ℝ) ^ 2 * ‖y‖ ^ 2)) * lam =
              2 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 * lam by ring] using hlam_bd)
        simpa only [show 12 * lam ^ 2 * ((1 / 4 : ℝ) * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4)) =
          3 * lam ^ 2 * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4) by ring] using hm) ht
    simpa only [show 64 * ((1 / 4 : ℝ) * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4)) =
        16 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4 by ring,
      show 8 * ((1 / 2 : ℝ) * ((Kmax : ℝ) ^ 2 * ‖y‖ ^ 2)) =
        4 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 by ring] using h0
  have hneg : P.real {ω | t ≤ -vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp)
      (fun i ↦ X i ω)} ≤
      Real.exp (-min (t ^ 2 / (16 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4))
        (t / (4 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2))) := by
    have h0 := measureReal_ge_exp_min_of_mgf_bound
      (S := fun ω ↦ -vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp) (fun i ↦ X i ω))
      (M := (1 / 4 : ℝ) * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4))
      (L := (1 / 2 : ℝ) * ((Kmax : ℝ) ^ 2 * ‖y‖ ^ 2)) (by positivity) (by positivity)
      (fun lam hlam0 hlam_bd ↦ by
        have hm := mgf_vecQuadFormOffDiag_vecMulVec_le hindep hX hKmax y
          (lam := -lam) (by simpa only [abs_neg, abs_of_nonneg hlam0,
            show 4 * ((1 / 2 : ℝ) * ((Kmax : ℝ) ^ 2 * ‖y‖ ^ 2)) * lam =
              2 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 * lam by ring] using hlam_bd)
        simpa only [neg_mul, mul_neg, neg_sq,
          show 12 * lam ^ 2 * ((1 / 4 : ℝ) * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4)) =
            3 * lam ^ 2 * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4) by ring] using hm) ht
    simpa only [show 64 * ((1 / 4 : ℝ) * ((m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4)) =
        16 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ‖y‖ ^ 4 by ring,
      show 8 * ((1 / 2 : ℝ) * ((Kmax : ℝ) ^ 2 * ‖y‖ ^ 2)) =
        4 * (Kmax : ℝ) ^ 2 * ‖y‖ ^ 2 by ring] using h0
  have hsub : {ω | t ≤ |vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp) (fun i ↦ X i ω)|} ⊆
      {ω | t ≤ vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp) (fun i ↦ X i ω)} ∪
        {ω | t ≤ -vecQuadFormOffDiag (Matrix.vecMulVec y.ofLp y.ofLp) (fun i ↦ X i ω)} :=
    fun ω hω ↦ by simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; exact le_abs.mp hω
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add h1 hneg).trans_eq (by ring))

end HDHWMain

end Papers.arxiv_2402_10232
