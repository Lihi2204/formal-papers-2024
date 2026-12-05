module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_11744.BlockEncoding
public import Papers.arxiv_2407_11744.QSVT

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_11744.PolyApproxAmp
import Papers.arxiv_2407_11744.QSP
import Papers.arxiv_2407_11744.SparseBlockEncoding
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# QSVT Robustness, Hermitian Polynomial Transformation, and Singular-Value Amplification

This module builds on `QSVT` to prove unconditionally under standard Lean axioms:

1. **QSVT Perturbation Robustness** (Gilyén, Su, Low, Wiebe 2019, Lemma 22):
   `qsvt_robustness_even` and `qsvt_robustness_odd` via Hermitian dilation and Sz.-Nagy dilation.
2. **Lemma `lemma: qsvt` / `lemma: theorem56`** (`main.tex:218-229`, Gilyén et al. Theorem 56):
   `lemma_qsvt` implementing an arbitrary-parity degree-`d` real polynomial `P` (`|P| ≤ 1/2` on
   `[-1, 1]`) of a Hermitian matrix `A / α` as a `(1, a + 2, 4 d √(ε / α))`-block-encoding.
3. **Lemma `lemma: amp_amp`** (`main.tex:341-357`, Gilyén et al. Theorem 30):
   `lemma_amp_amp` implementing uniform singular-value amplification `A ↦ γ A`
   (`‖A‖ ≤ (1 - δ) / γ`) as a `(1, a + 1, ε)`-block-encoding of odd degree
   `O((γ / δ) log(γ / ε))`.
-/

public section

namespace Papers.arxiv_2407_11744

open Polynomial Matrix Finset
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

/-! ### QSVT Perturbation Robustness (Gilyén et al. Lemma 22) via Hermitian Dilation -/

/-- Hermitian dilation `ℋ(M) = [[0, M], [Mᴴ, 0]]` of an arbitrary matrix `M`. -/
private def hermDilation {ι : Type*} (M : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  fun p q ↦
    match p.1, q.1 with
    | false, false => 0
    | false, true  => M p.2 q.2
    | true,  false => Mᴴ p.2 q.2
    | true,  true  => 0

private theorem hermDilation_isHermitian {ι : Type*} (M : Matrix ι ι ℂ) :
    (hermDilation M).IsHermitian := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [hermDilation, conjTranspose_apply]

private theorem hermDilation_sub {ι : Type*} (M N : Matrix ι ι ℂ) :
    hermDilation (M - N) = hermDilation M - hermDilation N := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [hermDilation]

private theorem l2_opNorm_hermDilation_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ‖hermDilation M‖ ≤ ‖M‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let v₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ v.ofLp (false, i))
  let v₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ v.ofLp (true, i))
  have hnorm_v : ‖v‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_bool]
    exact add_comm _ _
  have hnorm_out : ‖toEuclideanCLM (𝕜 := ℂ) (hermDilation M) v‖ ^ 2 =
      ‖toEuclideanCLM (𝕜 := ℂ) M v₁‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℂ) Mᴴ v₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · congr 1
      simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_bool, hermDilation, zero_mul, Finset.sum_const_zero, add_zero, v₁]
    · congr 1
      simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_bool, hermDilation, zero_mul, Finset.sum_const_zero, zero_add, v₀]
  have hb1 : ‖toEuclideanCLM (𝕜 := ℂ) M v₁‖ ≤ ‖M‖ * ‖v₁‖ := by
    rw [Matrix.cstar_norm_def]; exact ContinuousLinearMap.le_opNorm _ _
  have hb0 : ‖toEuclideanCLM (𝕜 := ℂ) Mᴴ v₀‖ ≤ ‖M‖ * ‖v₀‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose M, Matrix.cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ _
  have hsq : ‖toEuclideanCLM (𝕜 := ℂ) (hermDilation M) v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
    rw [hnorm_out, mul_pow, hnorm_v]
    have h1 : ‖toEuclideanCLM (𝕜 := ℂ) M v₁‖ ^ 2 ≤ (‖M‖ * ‖v₁‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb1 2
    have h0 : ‖toEuclideanCLM (𝕜 := ℂ) Mᴴ v₀‖ ^ 2 ≤ (‖M‖ * ‖v₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb0 2
    nlinarith [mul_pow ‖M‖ ‖v₀‖ 2, mul_pow ‖M‖ ‖v₁‖ 2]
  nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℂ) (hermDilation M) v),
    mul_nonneg (norm_nonneg M) (norm_nonneg v)]

private theorem l2_opNorm_submatrix_block_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Bool × ι) (Bool × ι) ℂ) (b₁ b₂ : Bool) :
    ‖X.submatrix (fun i ↦ (b₁, i)) (fun j ↦ (b₂, j))‖ ≤ ‖X‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ (Bool × ι) :=
    WithLp.toLp 2 (fun p ↦ if p.1 = b₂ then v.ofLp p.2 else 0)
  have hwnorm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b₂]
      · simp [w]
      · intro b _ hb; exact Finset.sum_eq_zero fun j _ ↦ by simp [w, hb]
      · simp
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hout :
      ‖toEuclideanCLM (𝕜 := ℂ) (X.submatrix (fun i ↦ (b₁, i)) (fun j ↦ (b₂, j))) v‖ ≤
        ‖toEuclideanCLM (𝕜 := ℂ) X w‖ := by
    have hsq :
        ‖toEuclideanCLM (𝕜 := ℂ) (X.submatrix (fun i ↦ (b₁, i)) (fun j ↦ (b₂, j))) v‖ ^ 2 ≤
          ‖toEuclideanCLM (𝕜 := ℂ) X w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum (f := fun b ↦ ∑ i : ι,
          ‖(toEuclideanCLM (𝕜 := ℂ) X w).ofLp (b, i)‖ ^ 2)
        (fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b₁))
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, submatrix_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b₂]
      · simp [w]
      · intro b _ hb; exact Finset.sum_eq_zero fun j _ ↦ by simp [w, hb]
      · simp
    nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℂ)
      (X.submatrix (fun i ↦ (b₁, i)) (fun j ↦ (b₂, j))) v),
      norm_nonneg (toEuclideanCLM (𝕜 := ℂ) X w)]
  calc ‖toEuclideanCLM (𝕜 := ℂ) (X.submatrix (fun i ↦ (b₁, i)) (fun j ↦ (b₂, j))) v‖
      ≤ ‖toEuclideanCLM (𝕜 := ℂ) X w‖ := hout
    _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) X‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖toEuclideanCLM (𝕜 := ℂ) X‖ * ‖v‖ := by rw [hwnorm]

private def blockDiag {ι : Type*} (A B : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  fun p q ↦ match p.1, q.1 with
    | false, false => A p.2 q.2
    | false, true  => 0
    | true,  false => 0
    | true,  true  => B p.2 q.2

private theorem blockDiag_one {ι : Type*} [DecidableEq ι] :
    blockDiag (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiag, Matrix.one_apply]

private theorem blockDiag_add {ι : Type*} (A₁ B₁ A₂ B₂ : Matrix ι ι ℂ) :
    blockDiag A₁ B₁ + blockDiag A₂ B₂ = blockDiag (A₁ + A₂) (B₁ + B₂) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiag]

private theorem blockDiag_smul {ι : Type*} (c : ℝ) (A B : Matrix ι ι ℂ) :
    c • blockDiag A B = blockDiag (c • A) (c • B) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiag]

private theorem blockDiag_mul {ι : Type*} [Fintype ι] (A₁ B₁ A₂ B₂ : Matrix ι ι ℂ) :
    blockDiag A₁ B₁ * blockDiag A₂ B₂ = blockDiag (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiag, Matrix.mul_apply, Fintype.sum_prod_type]

private theorem blockDiag_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (n : ℕ) :
    blockDiag A B ^ n = blockDiag (A ^ n) (B ^ n) := by
  induction n with
  | zero => exact blockDiag_one.symm
  | succ n ih => rw [pow_succ, ih, blockDiag_mul, ← pow_succ, ← pow_succ]

private theorem blockDiag_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (Q : ℝ[X]) :
    aeval (blockDiag A B) Q = blockDiag (aeval A Q) (aeval B Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, blockDiag_add]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      blockDiag_pow, blockDiag_smul]

private theorem hermDilation_sq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    hermDilation M * hermDilation M = blockDiag (M * Mᴴ) (Mᴴ * M) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [hermDilation, blockDiag, Matrix.mul_apply, Fintype.sum_prod_type]

private theorem svPolyEven_hermDilation_true_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℝ[X]) (M : Matrix ι ι ℂ) :
    (svPolyEven P (hermDilation M)).submatrix (fun i ↦ (true, i)) (fun j ↦ (true, j)) =
      svPolyEven P M := by
  rw [svPolyEven_eq_aeval, svPolyEven_eq_aeval, (hermDilation_isHermitian M).eq, hermDilation_sq,
    blockDiag_aeval]
  ext i j
  rfl

private theorem svPolyOdd_hermDilation_false_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℝ[X]) (M : Matrix ι ι ℂ) :
    (svPolyOdd P (hermDilation M)).submatrix (fun i ↦ (false, i)) (fun j ↦ (true, j)) =
      svPolyOdd P M := by
  rw [svPolyOdd_eq_mul_aeval, svPolyOdd_eq_mul_aeval, (hermDilation_isHermitian M).eq,
    hermDilation_sq, blockDiag_aeval]
  ext i j
  simp [submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, hermDilation, blockDiag]

/-- Elementary contraction inequality: for `0 ≤ δ ≤ 2`, `δ + √(2 δ) ≤ 4 √δ`. -/
private theorem add_sqrt_two_mul_le_four_sqrt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    δ + Real.sqrt (2 * δ) ≤ 4 * Real.sqrt δ := by
  have h1 : δ ≤ Real.sqrt (2 * δ) := by
    rw [Real.le_sqrt hδ0 (by linarith)]
    nlinarith
  have h2 : Real.sqrt (2 * δ) ≤ 2 * Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num)]
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
  linarith

private theorem l2_opNorm_topLeftBlock_qsvtRealUnitary_sub_le {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq κ] [DecidableEq ι] (a₀ : κ) {U V : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) (hV : V ∈ unitaryGroup (κ × ι) ℂ)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    ‖topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U d Ψ) -
      topLeftBlock (false, a₀) (qsvtRealUnitary a₀ V d Ψ)‖ ≤ (d : ℝ) * ‖U - V‖ := by
  have hPr := ancillaProj_isOrthogonalProjector (ι := ι) a₀
  rw [topLeftBlock_qsvtRealUnitary, topLeftBlock_qsvtRealUnitary, ← smul_sub]
  have hrew : (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
        topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ))) -
      (topLeftBlock a₀ (qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
        topLeftBlock a₀ (qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d (-Ψ))) =
      topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ -
        qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d Ψ) +
      topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ) -
        qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d (-Ψ)) := by
    ext i j; simp [topLeftBlock_apply]; ring
  rw [hrew, norm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have hp : ‖topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ -
        qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d Ψ)‖ ≤ (d : ℝ) * ‖U - V‖ :=
    (l2_opNorm_topLeftBlock_le a₀ _).trans (l2_opNorm_qsvtSeq_sub_le hU hV hPr hPr d Ψ)
  have hm : ‖topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ) -
        qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d (-Ψ))‖ ≤ (d : ℝ) * ‖U - V‖ :=
    (l2_opNorm_topLeftBlock_le a₀ _).trans (l2_opNorm_qsvtSeq_sub_le hU hV hPr hPr d (-Ψ))
  have hadd := norm_add_le
    (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ -
      qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d Ψ))
    (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ) -
      qsvtSeq V (ancillaProj a₀) (ancillaProj a₀) d (-Ψ)))
  linarith

/-- **QSVT Robustness (Even Parity, Gilyén et al. Lemma 22)**:
for contractions `A, B` (`‖A‖ ≤ 1, ‖B‖ ≤ 1`) and even `P` of degree `≤ d` (`d` even, `|P| ≤ 1`),
`‖svPolyEven P A - svPolyEven P B‖ ≤ 4 * d * √‖A - B‖`. -/
theorem qsvt_robustness_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {d : ℕ} (hd : Even d) {P : ℝ[X]} (hdeg : P.natDegree ≤ d)
    (heven : ∀ x : ℝ, P.eval (-x) = P.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ‖svPolyEven P A - svPolyEven P B‖ ≤ 4 * (d : ℝ) * Real.sqrt ‖A - B‖ := by
  have hHA := hermDilation_isHermitian A
  have hHB := hermDilation_isHermitian B
  have hHAn : ‖hermDilation A‖ ≤ 1 := (l2_opNorm_hermDilation_le A).trans hA
  have hHBn : ‖hermDilation B‖ ≤ 1 := (l2_opNorm_hermDilation_le B).trans hB
  let WA := szNagyDilation hHA
  let WB := szNagyDilation hHB
  have hWA := isExactBlockEncoding_szNagyDilation hHA hHAn
  have hWB := isExactBlockEncoding_szNagyDilation hHB hHBn
  have hpar : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x := fun x ↦ by
    rw [hd.neg_one_pow, one_mul, heven x]
  obtain ⟨Ψ, hΨ⟩ := qsp_real_poly_reflection hdeg hpar hbdd
  have hA_eq : topLeftBlock (false, false) (qsvtRealUnitary false WA d Ψ) =
      svPolyEven P (hermDilation A) :=
    ((isExactBlockEncoding_iff _ _ _).mp
      (qsvt_exact_even_of_phases hWA hd heven fun x hx ↦ (hΨ x hx).1)).2
  have hB_eq : topLeftBlock (false, false) (qsvtRealUnitary false WB d Ψ) =
      svPolyEven P (hermDilation B) :=
    ((isExactBlockEncoding_iff _ _ _).mp
      (qsvt_exact_even_of_phases hWB hd heven fun x hx ↦ (hΨ x hx).1)).2
  have hsub : svPolyEven P A - svPolyEven P B =
      (svPolyEven P (hermDilation A) - svPolyEven P (hermDilation B)).submatrix
        (fun i ↦ (true, i)) (fun j ↦ (true, j)) := by
    rw [← svPolyEven_hermDilation_true_true P A, ← svPolyEven_hermDilation_true_true P B]
    rfl
  have hWdiff : ‖WA - WB‖ ≤ 4 * Real.sqrt ‖A - B‖ := by
    have h1 := l2_opNorm_szNagyDilation_sub_le hHA hHB hHAn hHBn
    have hAB : ‖hermDilation A - hermDilation B‖ ≤ ‖A - B‖ := by
      rw [← hermDilation_sub]; exact l2_opNorm_hermDilation_le (A - B)
    have hAB2 : ‖A - B‖ ≤ 2 := by
      calc ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
        _ ≤ 1 + 1 := add_le_add hA hB
        _ = 2 := by norm_num
    calc ‖WA - WB‖ ≤ ‖hermDilation A - hermDilation B‖ +
            Real.sqrt (2 * ‖hermDilation A - hermDilation B‖) := h1
      _ ≤ ‖A - B‖ + Real.sqrt (2 * ‖A - B‖) :=
          add_le_add hAB (Real.sqrt_le_sqrt (by linarith))
      _ ≤ 4 * Real.sqrt ‖A - B‖ := add_sqrt_two_mul_le_four_sqrt (norm_nonneg _) hAB2
  calc ‖svPolyEven P A - svPolyEven P B‖
      ≤ ‖svPolyEven P (hermDilation A) - svPolyEven P (hermDilation B)‖ := by
        rw [hsub]; exact l2_opNorm_submatrix_block_le _ true true
    _ = ‖topLeftBlock (false, false) (qsvtRealUnitary false WA d Ψ) -
          topLeftBlock (false, false) (qsvtRealUnitary false WB d Ψ)‖ := by rw [hA_eq, hB_eq]
    _ ≤ (d : ℝ) * ‖WA - WB‖ :=
        l2_opNorm_topLeftBlock_qsvtRealUnitary_sub_le false
          ((isExactBlockEncoding_iff _ _ _).mp hWA).1 ((isExactBlockEncoding_iff _ _ _).mp hWB).1
          d Ψ
    _ ≤ (d : ℝ) * (4 * Real.sqrt ‖A - B‖) :=
        mul_le_mul_of_nonneg_left hWdiff (Nat.cast_nonneg _)
    _ = 4 * (d : ℝ) * Real.sqrt ‖A - B‖ := by ring

/-- **QSVT Robustness (Odd Parity, Gilyén et al. Lemma 22)**:
for contractions `A, B` (`‖A‖ ≤ 1, ‖B‖ ≤ 1`) and odd `P` of degree `≤ d` (`d` odd, `|P| ≤ 1`),
`‖svPolyOdd P A - svPolyOdd P B‖ ≤ 4 * d * √‖A - B‖`. -/
theorem qsvt_robustness_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {d : ℕ} (hd : Odd d) {P : ℝ[X]} (hdeg : P.natDegree ≤ d)
    (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ‖svPolyOdd P A - svPolyOdd P B‖ ≤ 4 * (d : ℝ) * Real.sqrt ‖A - B‖ := by
  have hHA := hermDilation_isHermitian A
  have hHB := hermDilation_isHermitian B
  have hHAn : ‖hermDilation A‖ ≤ 1 := (l2_opNorm_hermDilation_le A).trans hA
  have hHBn : ‖hermDilation B‖ ≤ 1 := (l2_opNorm_hermDilation_le B).trans hB
  let WA := szNagyDilation hHA
  let WB := szNagyDilation hHB
  have hWA := isExactBlockEncoding_szNagyDilation hHA hHAn
  have hWB := isExactBlockEncoding_szNagyDilation hHB hHBn
  have hpar : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x := fun x ↦ by
    rw [hd.neg_one_pow, neg_one_mul, hodd x]
  obtain ⟨Ψ, hΨ⟩ := qsp_real_poly_reflection hdeg hpar hbdd
  have hA_eq : topLeftBlock (false, false) (qsvtRealUnitary false WA d Ψ) =
      svPolyOdd P (hermDilation A) :=
    ((isExactBlockEncoding_iff _ _ _).mp
      (qsvt_exact_odd_of_phases hWA hd hodd fun x hx ↦ (hΨ x hx).1)).2
  have hB_eq : topLeftBlock (false, false) (qsvtRealUnitary false WB d Ψ) =
      svPolyOdd P (hermDilation B) :=
    ((isExactBlockEncoding_iff _ _ _).mp
      (qsvt_exact_odd_of_phases hWB hd hodd fun x hx ↦ (hΨ x hx).1)).2
  have hsub : svPolyOdd P A - svPolyOdd P B =
      (svPolyOdd P (hermDilation A) - svPolyOdd P (hermDilation B)).submatrix
        (fun i ↦ (false, i)) (fun j ↦ (true, j)) := by
    rw [← svPolyOdd_hermDilation_false_true P A, ← svPolyOdd_hermDilation_false_true P B]
    rfl
  have hWdiff : ‖WA - WB‖ ≤ 4 * Real.sqrt ‖A - B‖ := by
    have h1 := l2_opNorm_szNagyDilation_sub_le hHA hHB hHAn hHBn
    have hAB : ‖hermDilation A - hermDilation B‖ ≤ ‖A - B‖ := by
      rw [← hermDilation_sub]; exact l2_opNorm_hermDilation_le (A - B)
    have hAB2 : ‖A - B‖ ≤ 2 := by
      calc ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
        _ ≤ 1 + 1 := add_le_add hA hB
        _ = 2 := by norm_num
    calc ‖WA - WB‖ ≤ ‖hermDilation A - hermDilation B‖ +
            Real.sqrt (2 * ‖hermDilation A - hermDilation B‖) := h1
      _ ≤ ‖A - B‖ + Real.sqrt (2 * ‖A - B‖) :=
          add_le_add hAB (Real.sqrt_le_sqrt (by linarith))
      _ ≤ 4 * Real.sqrt ‖A - B‖ := add_sqrt_two_mul_le_four_sqrt (norm_nonneg _) hAB2
  calc ‖svPolyOdd P A - svPolyOdd P B‖
      ≤ ‖svPolyOdd P (hermDilation A) - svPolyOdd P (hermDilation B)‖ := by
        rw [hsub]; exact l2_opNorm_submatrix_block_le _ false true
    _ = ‖topLeftBlock (false, false) (qsvtRealUnitary false WA d Ψ) -
          topLeftBlock (false, false) (qsvtRealUnitary false WB d Ψ)‖ := by rw [hA_eq, hB_eq]
    _ ≤ (d : ℝ) * ‖WA - WB‖ :=
        l2_opNorm_topLeftBlock_qsvtRealUnitary_sub_le false
          ((isExactBlockEncoding_iff _ _ _).mp hWA).1 ((isExactBlockEncoding_iff _ _ _).mp hWB).1
          d Ψ
    _ ≤ (d : ℝ) * (4 * Real.sqrt ‖A - B‖) :=
        mul_le_mul_of_nonneg_left hWdiff (Nat.cast_nonneg _)
    _ = 4 * (d : ℝ) * Real.sqrt ‖A - B‖ := by ring

/-! ### Lemma `lemma: qsvt` / `lemma: theorem56` (`main.tex:218-229`, Gilyén Theorem 56) -/

/-- Hadamard-LCU average of two unitaries `U₁, U₂` on the same space using 1 extra `Bool` ancilla:
top-left block `(false, a₀)` is `(1/2) (topLeftBlock a₀ U₁ + topLeftBlock a₀ U₂)`. -/
private noncomputable def lcuAverageUnitary {κ ι : Type*}
    (U₁ U₂ : Matrix (κ × ι) (κ × ι) ℂ) :
    Matrix ((Bool × κ) × ι) ((Bool × κ) × ι) ℂ :=
  fun p q ↦
    match p.1.1, q.1.1 with
    | false, false => (1 / 2 : ℂ) * (U₁ (p.1.2, p.2) (q.1.2, q.2) + U₂ (p.1.2, p.2) (q.1.2, q.2))
    | false, true  => (1 / 2 : ℂ) * (U₁ (p.1.2, p.2) (q.1.2, q.2) - U₂ (p.1.2, p.2) (q.1.2, q.2))
    | true,  false => (1 / 2 : ℂ) * (U₁ (p.1.2, p.2) (q.1.2, q.2) - U₂ (p.1.2, p.2) (q.1.2, q.2))
    | true,  true  => (1 / 2 : ℂ) * (U₁ (p.1.2, p.2) (q.1.2, q.2) + U₂ (p.1.2, p.2) (q.1.2, q.2))

private theorem lcuAverageUnitary_mem_unitary {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {U₁ U₂ : Matrix (κ × ι) (κ × ι) ℂ}
    (h1 : U₁ ∈ unitaryGroup (κ × ι) ℂ) (h2 : U₂ ∈ unitaryGroup (κ × ι) ℂ) :
    lcuAverageUnitary U₁ U₂ ∈ unitaryGroup ((Bool × κ) × ι) ℂ := by
  have hU1 : U₁ * U₁ᴴ = 1 := mem_unitaryGroup_iff.mp h1
  have hU2 : U₂ * U₂ᴴ = 1 := mem_unitaryGroup_iff.mp h2
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext ⟨⟨b₁, a₁⟩, i₁⟩ ⟨⟨b₂, a₂⟩, i₂⟩
  have hp := congrFun (congrFun hU1 (a₁, i₁)) (a₂, i₂)
  have hm := congrFun (congrFun hU2 (a₁, i₁)) (a₂, i₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq] at hp hm
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  cases b₁ <;> cases b₂ <;> simp only [lcuAverageUnitary, Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and, ↓reduceIte, star_mul', star_add, star_sub, star_div₀, star_one,
    star_ofNat]
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (U₁ (a₁, i₁) (x, y) - U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) - star (U₂ (a₂, i₂) (x, y)))) +
          1 / 2 * (U₁ (a₁, i₁) (x, y) + U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) + star (U₂ (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, U₁ (a₁, i₁) (x, y) * star (U₁ (a₂, i₂) (x, y))) +
            (∑ x : κ, ∑ y : ι, U₂ (a₁, i₁) (x, y) * star (U₂ (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = if a₁ = a₂ ∧ i₁ = i₂ then 1 else 0 := by rw [hp, hm]; ring
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (U₁ (a₁, i₁) (x, y) - U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) + star (U₂ (a₂, i₂) (x, y)))) +
          1 / 2 * (U₁ (a₁, i₁) (x, y) + U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) - star (U₂ (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, U₁ (a₁, i₁) (x, y) * star (U₁ (a₂, i₂) (x, y))) -
            (∑ x : κ, ∑ y : ι, U₂ (a₁, i₁) (x, y) * star (U₂ (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = 0 := by rw [hp, hm]; ring
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (U₁ (a₁, i₁) (x, y) + U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) - star (U₂ (a₂, i₂) (x, y)))) +
          1 / 2 * (U₁ (a₁, i₁) (x, y) - U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) + star (U₂ (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, U₁ (a₁, i₁) (x, y) * star (U₁ (a₂, i₂) (x, y))) -
            (∑ x : κ, ∑ y : ι, U₂ (a₁, i₁) (x, y) * star (U₂ (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = 0 := by rw [hp, hm]; ring
  · calc ∑ x : κ, ∑ y : ι,
          (1 / 2 * (U₁ (a₁, i₁) (x, y) + U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) + star (U₂ (a₂, i₂) (x, y)))) +
          1 / 2 * (U₁ (a₁, i₁) (x, y) - U₂ (a₁, i₁) (x, y)) *
            (1 / 2 * (star (U₁ (a₂, i₂) (x, y)) - star (U₂ (a₂, i₂) (x, y)))))
        = (1 / 2 : ℂ) * ((∑ x : κ, ∑ y : ι, U₁ (a₁, i₁) (x, y) * star (U₁ (a₂, i₂) (x, y))) +
            (∑ x : κ, ∑ y : ι, U₂ (a₁, i₁) (x, y) * star (U₂ (a₂, i₂) (x, y)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = if a₁ = a₂ ∧ i₁ = i₂ then 1 else 0 := by rw [hp, hm]; ring

private theorem topLeftBlock_lcuAverageUnitary {κ ι : Type*} (a₀ : κ)
    (U₁ U₂ : Matrix (κ × ι) (κ × ι) ℂ) :
    topLeftBlock (false, a₀) (lcuAverageUnitary U₁ U₂) =
      (1 / 2 : ℂ) • (topLeftBlock a₀ U₁ + topLeftBlock a₀ U₂) := by
  ext i j; simp [topLeftBlock_apply, lcuAverageUnitary]

/-- **Lemma `lemma: qsvt` / `lemma: theorem56`** (`main.tex:218-229`, Gilyén et al. Theorem 56):
given an `(α, ε)`-block-encoding `U` of a Hermitian matrix `A` (`α > 0`, `‖A‖ ≤ α`) and a real
polynomial `P` of degree at most `d` satisfying `|P(x)| ≤ 1 / 2` for all `x ∈ [-1, 1]`, there
exists a unitary `U'` using `2` additional ancilla qubits (`Bool × Bool × κ`) that is a
`(1, 4 d √(ε / α))`-block-encoding of `P(A / α)`. -/
theorem lemma_qsvt {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {α ε : ℝ} (hα : 0 < α)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ α)
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hU : IsBlockEncoding a₀ α ε A U)
    {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) :
    ∃ U' : Matrix ((Bool × (Bool × κ)) × ι) ((Bool × (Bool × κ)) × ι) ℂ,
      IsBlockEncoding (false, (false, a₀)) 1 (4 * (d : ℝ) * Real.sqrt (ε / α))
        (aeval ((α : ℂ)⁻¹ • A) P) U' := by
  rw [isBlockEncoding_iff] at hU
  obtain ⟨hUunit, hUerr⟩ := hU
  set Ã : Matrix ι ι ℂ := topLeftBlock a₀ U
  set B : Matrix ι ι ℂ := (α : ℂ)⁻¹ • A
  have hUexact : IsExactBlockEncoding a₀ Ã U :=
    (isExactBlockEncoding_iff a₀ Ã U).mpr ⟨hUunit, rfl⟩
  have hÃnorm : ‖Ã‖ ≤ 1 :=
    (l2_opNorm_topLeftBlock_le a₀ U).trans (l2_opNorm_le_one_of_mem_unitaryGroup hUunit)
  have hBnorm : ‖B‖ ≤ 1 := by
    simp only [B, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα)]
    rw [inv_mul_le_iff₀ hα, mul_one]; exact hAnorm
  have hBHerm : B.IsHermitian := by
    change ((α : ℂ)⁻¹ • A)ᴴ = (α : ℂ)⁻¹ • A
    rw [conjTranspose_smul, hA.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hdiff : ‖B - Ã‖ ≤ ε / α := by
    have hrew : B - Ã = (α : ℂ)⁻¹ • (A - (α : ℂ) • Ã) := by
      simp only [B, smul_sub, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hα)), one_smul]
    rw [hrew, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hUerr (le_of_lt hα)
  let Pe : ℝ[X] := P + P.comp (-X)
  let Po : ℝ[X] := P - P.comp (-X)
  have hPe_even : ∀ x : ℝ, Pe.eval (-x) = Pe.eval x := fun x ↦ by
    simp [Pe, Polynomial.eval_comp]; ring
  have hPo_odd : ∀ x : ℝ, Po.eval (-x) = -Po.eval x := fun x ↦ by
    simp [Po, Polynomial.eval_comp]
  have hPe_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pe.eval x| ≤ 1 := fun x hx ↦ by
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [Pe, eval_add, Polynomial.eval_comp, eval_neg, eval_X]
    calc |P.eval x + P.eval (-x)| ≤ |P.eval x| + |P.eval (-x)| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hbdd x hx) (hbdd (-x) hnx)
      _ = 1 := by norm_num
  have hPo_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Po.eval x| ≤ 1 := fun x hx ↦ by
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [Po, eval_sub, Polynomial.eval_comp, eval_neg, eval_X]
    calc |P.eval x - P.eval (-x)| ≤ |P.eval x| + |P.eval (-x)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hbdd x hx) (hbdd (-x) hnx)
      _ = 1 := by norm_num
  have hneg_deg : (P.comp (-X)).natDegree ≤ d := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have h1 : (-X : ℝ[X]).natDegree = 1 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    rw [h1, mul_one]; exact hdeg
  have hPe_deg_raw : Pe.natDegree ≤ d :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hdeg hneg_deg)
  have hPo_deg_raw : Po.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg hneg_deg)
  let de : ℕ := 2 * (d / 2)
  have hde_even : Even de := ⟨d / 2, by omega⟩
  have hde_le : de ≤ d := by omega
  have hPe_deg : Pe.natDegree ≤ de := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    by_cases hkd : d < k
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPe_deg_raw hkd)
    · have hk_odd : Odd k := ⟨d / 2, by omega⟩
      exact coeff_zero_of_even hPe_even hk_odd
  obtain ⟨Ψe, hUe⟩ := qsvt_exact_even hUexact hde_even hPe_deg hPe_even hPe_bdd
  have hP_split : P = C (1 / 2 : ℝ) * (Pe + Po) := by
    simp only [Pe, Po]
    have h2 : (P + P.comp (-X)) + (P - P.comp (-X)) = C 2 * P := by
      rw [show (C (2 : ℝ)) = 2 by rfl]; ring
    rw [h2, ← mul_assoc, ← Polynomial.C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one,
      one_mul]
  have hP_aeval : aeval B P = (1 / 2 : ℂ) • (svPolyEven Pe B + svPolyOdd Po B) := by
    rw [svPolyEven_eq_aeval_of_isHermitian hPe_even hBHerm,
      svPolyOdd_eq_aeval_of_isHermitian hPo_odd hBHerm, hP_split, map_mul, map_add, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    ext i j
    simp [Complex.real_smul]
    ring
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hP0 : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
    obtain ⟨Ψp, hUp⟩ := qsvt_exact_even hUexact ⟨0, rfl⟩ hdeg
      (fun x ↦ by rw [hP0]; simp) (fun x hx ↦ (hbdd x hx).trans (by norm_num))
    have hUp_iff := (isExactBlockEncoding_iff _ _ _).mp hUp
    refine ⟨lcuAverageUnitary (qsvtRealUnitary a₀ U 0 Ψp) (qsvtRealUnitary a₀ U 0 Ψp),
      (isBlockEncoding_iff _ _ _ _ _).mpr ⟨lcuAverageUnitary_mem_unitary hUp_iff.1 hUp_iff.1, ?_⟩⟩
    rw [topLeftBlock_lcuAverageUnitary, hUp_iff.2, Complex.ofReal_one, one_smul]
    have hconst : svPolyEven P Ã = aeval B P := by
      rw [hP0, svPolyEven_C]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hconst, ← two_smul ℂ, smul_smul]
    norm_num
  · let do_ : ℕ := if Odd d then d else d - 1
    have hdo_odd : Odd do_ := by
      unfold do_
      split_ifs with h
      · exact h
      · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp h
        exact ⟨m - 1, by omega⟩
    have hdo_le : do_ ≤ d := by unfold do_; split_ifs <;> omega
    have hPo_deg : Po.natDegree ≤ do_ := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hkd : d < k
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPo_deg_raw hkd)
      · have hk_eq : k = d := by unfold do_ at hk; split_ifs at hk <;> omega
        have hk_ev : Even k := by
          unfold do_ at hk
          split_ifs at hk with hodd
          · omega
          · rw [hk_eq]; exact Nat.not_odd_iff_even.mp hodd
        exact coeff_zero_of_odd hPo_odd hk_ev
    obtain ⟨Ψo, hUo⟩ := qsvt_exact_odd hUexact hdo_odd hPo_deg hPo_odd hPo_bdd
    have hUe_iff := (isExactBlockEncoding_iff _ _ _).mp hUe
    have hUo_iff := (isExactBlockEncoding_iff _ _ _).mp hUo
    refine ⟨lcuAverageUnitary (qsvtRealUnitary a₀ U de Ψe) (qsvtRealUnitary a₀ U do_ Ψo),
      (isBlockEncoding_iff _ _ _ _ _).mpr ⟨lcuAverageUnitary_mem_unitary hUe_iff.1 hUo_iff.1, ?_⟩⟩
    rw [topLeftBlock_lcuAverageUnitary, hUe_iff.2, hUo_iff.2, Complex.ofReal_one, one_smul,
      hP_aeval, ← smul_sub]
    have hrew : (svPolyEven Pe B + svPolyOdd Po B) - (svPolyEven Pe Ã + svPolyOdd Po Ã) =
        (svPolyEven Pe B - svPolyEven Pe Ã) + (svPolyOdd Po B - svPolyOdd Po Ã) := by abel
    rw [hrew, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hre := qsvt_robustness_even hBnorm hÃnorm hde_even hPe_deg hPe_even hPe_bdd
    have hro := qsvt_robustness_odd hBnorm hÃnorm hdo_odd hPo_deg hPo_odd hPo_bdd
    have hsq_le : Real.sqrt ‖B - Ã‖ ≤ Real.sqrt (ε / α) := Real.sqrt_le_sqrt hdiff
    have hde_cast : (de : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hde_le
    have hdo_cast : (do_ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdo_le
    calc (1 / 2 : ℝ) * ‖(svPolyEven Pe B - svPolyEven Pe Ã) + (svPolyOdd Po B - svPolyOdd Po Ã)‖
        ≤ (1 / 2 : ℝ) * (‖svPolyEven Pe B - svPolyEven Pe Ã‖ +
            ‖svPolyOdd Po B - svPolyOdd Po Ã‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (4 * (de : ℝ) * Real.sqrt ‖B - Ã‖ +
            4 * (do_ : ℝ) * Real.sqrt ‖B - Ã‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hre hro) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (4 * (d : ℝ) * Real.sqrt (ε / α) +
            4 * (d : ℝ) * Real.sqrt (ε / α)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · exact mul_le_mul (by linarith) hsq_le (Real.sqrt_nonneg _) (by positivity)
          · exact mul_le_mul (by linarith) hsq_le (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (d : ℝ) * Real.sqrt (ε / α) := by ring

/-! ### Lemma `lemma: amp_amp` (`main.tex:341-357`, Gilyén et al. Theorem 30) -/

/-- **Lemma `lemma: amp_amp` (Uniform Singular Value Amplification)** (`main.tex:341-357`,
Gilyén et al. 2019 Theorem 30): given an exact block encoding `U` of `A` with
`‖A‖ ≤ (1 - δ) / γ` (`γ > 1`, `δ ∈ (0, 1/2)`, `ε ∈ (0, 1/2)`), there exists an odd degree
`d = O((γ / δ) log(γ / ε))` and a 1-extra-ancilla QSVT unitary `U_amp` that is a `(1, ε)`-block
encoding of `γ • A`. -/
theorem lemma_amp_amp {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {A : Matrix ι ι ℂ} (hAnorm : ‖A‖ ≤ (1 - δ) / γ)
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hU : IsExactBlockEncoding a₀ A U) :
    ∃ (d : ℕ) (Ψ : Fin (d + 1) → ℝ),
      Odd d ∧
      (d : ℝ) ≤ 1200 * (γ / δ) * Real.log (32 * γ / ε) + 21 ∧
      IsBlockEncoding (false, a₀) 1 ε ((γ : ℂ) • A) (qsvtRealUnitary a₀ U d Ψ) := by
  obtain ⟨P, hP_odd, hP_deg, hP_bdd, hP_amp⟩ := polyApprox_amp hγ hδ0 hδ1 hε0 hε1
  let d : ℕ := if Odd P.natDegree then P.natDegree else P.natDegree + 1
  have hd_odd : Odd d := by
    unfold d; split_ifs with h
    · exact h
    · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp h
      exact ⟨m, by omega⟩
  have hP_le_d : P.natDegree ≤ d := by unfold d; split_ifs <;> omega
  have hd_le : (d : ℝ) ≤ (P.natDegree : ℝ) + 1 := by
    have : d ≤ P.natDegree + 1 := by unfold d; split_ifs <;> omega
    exact_mod_cast this
  obtain ⟨Ψ, hUamp⟩ := qsvt_exact_odd hU hd_odd hP_le_d hP_odd hP_bdd
  have hUamp_iff := (isExactBlockEncoding_iff _ _ _).mp hUamp
  refine ⟨d, Ψ, hd_odd, by linarith, (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hUamp_iff.1, ?_⟩⟩
  rw [Complex.ofReal_one, one_smul, hUamp_iff.2]
  set H : Matrix ι ι ℂ := Aᴴ * A
  have hHpos : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : H.IsHermitian := hHpos.isHermitian
  have hdiff_eq : (γ : ℂ) • A - svPolyOdd P A =
      A * aeval H (C γ - oddHalfPoly P) := by
    rw [svPolyOdd_eq_mul_aeval, map_sub, aeval_C, Algebra.algebraMap_eq_smul_one, mul_sub,
      Algebra.mul_smul_comm, mul_one]
    ext i j
    simp [H, Complex.real_smul]
  rw [hdiff_eq, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hε0) fun v ↦ ?_
  let c : ι → ℂ := fun k ↦ inner ℂ (hH.eigenvectorBasis k) v
  have hv_norm_sq : ‖v‖ ^ 2 = ∑ k : ι, ‖c k‖ ^ 2 := by
    have hparse := hH.eigenvectorBasis.sum_sq_norm_inner_right v
    simpa [c] using hparse.symm
  let w : EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) (A * aeval H (C γ - oddHalfPoly P)) v
  have hw_sq : ‖w‖ ^ 2 = ∑ k : ι,
      ‖c k‖ ^ 2 *
        ((γ * Real.sqrt (hH.eigenvalues k) - P.eval (Real.sqrt (hH.eigenvalues k))) ^ 2) := by
    have hv_exp : v.ofLp = ∑ k : ι, c k • (hH.eigenvectorBasis k).ofLp := by
      have := congrArg WithLp.ofLp (hH.eigenvectorBasis.sum_repr' v)
      simpa [c] using this.symm
    have heig_act : ∀ k : ι,
        aeval H (C γ - oddHalfPoly P) *ᵥ (hH.eigenvectorBasis k).ofLp =
          (((C γ - oddHalfPoly P).eval (hH.eigenvalues k) : ℝ) : ℂ) •
            (hH.eigenvectorBasis k).ofLp := by
      intro k
      refine aeval_mulVec_of_eigenvector ?_ _
      ext j
      have := congrFun (hH.mulVec_eigenvectorBasis k) j
      simpa only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] using this
    have hw_norm : ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w w := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have hinner_w : inner ℂ w w =
        star (aeval H (C γ - oddHalfPoly P) *ᵥ v.ofLp) ⬝ᵥ
          (H *ᵥ (aeval H (C γ - oddHalfPoly P) *ᵥ v.ofLp)) := by
      have h1 : inner ℂ w w = star w.ofLp ⬝ᵥ w.ofLp := by
        rw [PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, mul_comm]; rfl
      rw [h1]
      have hw_of : w.ofLp = A *ᵥ (aeval H (C γ - oddHalfPoly P) *ᵥ v.ofLp) := by
        change (toEuclideanCLM (𝕜 := ℂ) (A * aeval H (C γ - oddHalfPoly P)) v).ofLp = _
        rw [Matrix.ofLp_toEuclideanCLM, mulVec_mulVec]
      rw [hw_of, star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
    set u : EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) (aeval H (C γ - oddHalfPoly P)) v
    have hu_exp : u.ofLp = ∑ k : ι,
        (c k * (((C γ - oddHalfPoly P).eval (hH.eigenvalues k) : ℝ) : ℂ)) •
          (hH.eigenvectorBasis k).ofLp := by
      simp only [u, Matrix.ofLp_toEuclideanCLM, hv_exp, mulVec_sum, mulVec_smul, heig_act,
        smul_smul]
    have hHu_exp : (H *ᵥ u.ofLp) = ∑ k : ι,
        (c k * (((C γ - oddHalfPoly P).eval (hH.eigenvalues k) : ℝ) : ℂ) *
          (hH.eigenvalues k : ℂ)) • (hH.eigenvectorBasis k).ofLp := by
      rw [hu_exp, mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_smul]
      have hHv : H *ᵥ (hH.eigenvectorBasis k).ofLp =
          (hH.eigenvalues k : ℂ) • (hH.eigenvectorBasis k).ofLp := by
        ext j
        have := congrFun (hH.mulVec_eigenvectorBasis k) j
        simpa only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] using this
      rw [hHv, smul_smul]
    have horth : ∀ j k : ι,
        star (hH.eigenvectorBasis j).ofLp ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
          if j = k then 1 else 0 := by
      intro j k
      have h1 : star (hH.eigenvectorBasis j).ofLp ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
          inner ℂ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
        rw [PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, mul_comm]; rfl
      rw [h1]
      exact orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k
    have hdot_eval : star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) =
        ∑ k : ι, ((‖c k‖ ^ 2 *
          ((γ * Real.sqrt (hH.eigenvalues k) -
            P.eval (Real.sqrt (hH.eigenvalues k))) ^ 2) : ℝ) : ℂ) := by
      rw [hHu_exp, hu_exp, star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_sum, Finset.sum_eq_single j]
      · rw [star_smul, smul_dotProduct, dotProduct_smul, horth j j]
        simp only [↓reduceIte, smul_eq_mul, mul_one]
        have hlam0 : 0 ≤ hH.eigenvalues j := hHpos.eigenvalues_nonneg j
        set σ : ℝ := Real.sqrt (hH.eigenvalues j)
        have hσ2 : σ ^ 2 = hH.eigenvalues j := Real.sq_sqrt hlam0
        have hodd_ev : (C γ - oddHalfPoly P).eval (hH.eigenvalues j) * σ =
            γ * σ - P.eval σ := by
          have hcomp := congrArg (Polynomial.eval σ) (oddHalfPoly_comp_sq hP_odd)
          simp only [eval_mul, eval_X, Polynomial.eval_comp, eval_pow, hσ2] at hcomp
          simp only [eval_sub, eval_C]
          linarith
        have hcsq : star (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hval : star (((C γ - oddHalfPoly P).eval (hH.eigenvalues j) : ℝ) : ℂ) *
            (((C γ - oddHalfPoly P).eval (hH.eigenvalues j) : ℝ) : ℂ) *
            (hH.eigenvalues j : ℂ) =
            (((γ * σ - P.eval σ) ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          rw [← hodd_ev, ← hσ2]
          ring
        calc star (c j * (((C γ - oddHalfPoly P).eval (hH.eigenvalues j) : ℝ) : ℂ)) *
              (c j * (((C γ - oddHalfPoly P).eval (hH.eigenvalues j) : ℝ) : ℂ) *
                (hH.eigenvalues j : ℂ))
            = (star (c j) * c j) *
              (star (((C γ - oddHalfPoly P).eval (hH.eigenvalues j) : ℝ) : ℂ) *
                (((C γ - oddHalfPoly P).eval (hH.eigenvalues j) : ℝ) : ℂ) *
                (hH.eigenvalues j : ℂ)) := by rw [star_mul']; ring
          _ = ((‖c j‖ ^ 2 : ℝ) : ℂ) * (((γ * σ - P.eval σ) ^ 2 : ℝ) : ℂ) := by
              rw [hcsq, hval]
          _ = _ := by push_cast; rfl
      · intro k _ hkj
        rw [star_smul, smul_dotProduct, dotProduct_smul, horth j k,
          show (if j = k then (1 : ℂ) else 0) = 0 from by simp [Ne.symm hkj],
          smul_eq_mul, smul_eq_mul, mul_zero, mul_zero]
      · simp
    have hfinal : ((‖w‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k : ι, ‖c k‖ ^ 2 *
          (γ * Real.sqrt (hH.eigenvalues k) -
            P.eval (Real.sqrt (hH.eigenvalues k))) ^ 2 : ℝ) : ℂ) := by
      rw [hw_norm, hinner_w]
      change star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = _
      rw [hdot_eval, Complex.ofReal_sum]
    exact Complex.ofReal_injective hfinal
  have hterm : ∀ k : ι,
      (γ * Real.sqrt (hH.eigenvalues k) - P.eval (Real.sqrt (hH.eigenvalues k))) ^ 2 ≤ ε ^ 2 := by
    intro k
    have hlam0 : 0 ≤ hH.eigenvalues k := hHpos.eigenvalues_nonneg k
    set σ : ℝ := Real.sqrt (hH.eigenvalues k)
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ_le : σ ≤ (1 - δ) / γ := by
      have h1 : ‖hH.eigenvalues k‖ ≤ ‖hH.eigenvalues‖ := norm_le_pi_norm hH.eigenvalues k
      rw [Real.norm_eq_abs, abs_of_nonneg hlam0, ← hH.l2_opNorm_eq_norm_eigenvalues] at h1
      have hHn : ‖H‖ ≤ ((1 - δ) / γ) ^ 2 := by
        calc ‖Aᴴ * A‖ ≤ ‖Aᴴ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖A‖ * ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ ((1 - δ) / γ) * ((1 - δ) / γ) :=
              mul_le_mul hAnorm hAnorm (norm_nonneg _) (div_nonneg (by linarith) (by linarith))
          _ = ((1 - δ) / γ) ^ 2 := (sq _).symm
      have hlam_le : hH.eigenvalues k ≤ ((1 - δ) / γ) ^ 2 := h1.trans hHn
      calc σ = Real.sqrt (hH.eigenvalues k) := rfl
        _ ≤ Real.sqrt (((1 - δ) / γ) ^ 2) := Real.sqrt_le_sqrt hlam_le
        _ = (1 - δ) / γ := Real.sqrt_sq (div_nonneg (by linarith) (by linarith))
    have hamp := hP_amp σ (by rwa [abs_of_nonneg hσ0])
    rw [abs_of_nonneg hσ0, abs_sub_comm] at hamp
    have hγσ : γ * σ ≤ 1 := by
      have h1 : γ * σ ≤ 1 - δ := by
        rwa [le_div_iff₀ (by linarith : 0 < γ), mul_comm] at hσ_le
      linarith
    have hle_eps : |γ * σ - P.eval σ| ≤ ε := by
      calc |γ * σ - P.eval σ| ≤ ε * γ * σ := hamp
        _ = ε * (γ * σ) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hγσ (le_of_lt hε0)
        _ = ε := mul_one _
    rw [← sq_abs (γ * σ - P.eval σ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle_eps 2
  have hsq : ‖w‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
    rw [hw_sq, mul_pow, hv_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (ε ^ 2)]
    exact mul_le_mul_of_nonneg_left (hterm k) (sq_nonneg _)
  nlinarith [norm_nonneg w, mul_nonneg (le_of_lt hε0) (norm_nonneg v)]

end Papers.arxiv_2407_11744
