module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.IndependentDataRisk
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Independent Linear Data Model: Theorem 1, Corollary 1, and Non-Degenerate Witness

Formalizes Theorem 1 (`\label{thm:independent}`, `\eqref{formula ind}`), uniqueness and model
equivalence (`independent_optimal_unique`), Corollary 1 (`\label{corol:iid}`, `iid_optimal_pgd`
and `iid_optimal_unique`), and a concrete non-degenerate `d = 2, n = 2` witness
(`independent_nondegenerate_witness`) on top of `IndependentDataLaw` and `IndependentDataRisk`.

## Main declarations

* `Papers.arxiv_2407_10005.independent_optimal_pgd`,
  `Papers.arxiv_2407_10005.s_mul_wBarOpt_eq_inv`,
  `Papers.arxiv_2407_10005.independent_optimal_pgd_inv_trace`,
  `Papers.arxiv_2407_10005.independent_optimal_unique`.
* `Papers.arxiv_2407_10005.iid_optimal_pgd`,
  `Papers.arxiv_2407_10005.iid_optimal_unique`.
* `Papers.arxiv_2407_10005.independent_nondegenerate_witness`.

## Source correspondence

* `sec/main.tex`:
  `\label{thm:independent}`, `\eqref{formula ind}`, `\label{corol:iid}`.
* `app/proof_iid.tex`: Proof of Theorem 1 (incl. line 82 trace
  identity).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_10005

/-! ### 1. Theorem 1, Corollary 1, and witness -/

section Theorem1AndCorollary1

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

private lemma cfcSqrt_transpose (S : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma cfcSqrt_mul_cfcSqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S hS.nonneg

private lemma posDef_sandwich {S T : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) : (CFC.sqrt S * T * CFC.sqrt S).PosDef := by
  let R := CFC.sqrt S
  have hRT : Rᵀ = R := cfcSqrt_transpose S
  have hTT : Tᵀ = T := by simpa using hT.isHermitian.eq
  have hR_unit : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hsymm : (R * T * R).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hRT, hTT, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hRv : R.mulVec v ≠ 0 := fun h0 ↦ hv <| by
    have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
    calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (R⁻¹ * R).mulVec v := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = R⁻¹.mulVec (R.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hRT]
  exact hT.dotProduct_mulVec_pos hRv

private lemma posDef_inv_mat {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : S⁻¹.PosDef := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hST : Sᵀ = S := by simpa using hS.isHermitian.eq
  have hsymm : S⁻¹.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_nonsing_inv, hST]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hSv : S⁻¹.mulVec v ≠ 0 := fun h0 ↦ hv <| by
    calc v = (S * S⁻¹).mulVec v := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      _ = S.mulVec (S⁻¹.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hpos := hS.dotProduct_mulVec_pos hSv
  have hleft : S.mulVec (S⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rwa [hleft, dotProduct_comm] at hpos

private lemma posDef_trace_nonneg {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : 0 ≤ S.trace :=
  Finset.sum_nonneg fun _ _ ↦ hS.posSemidef.diag_nonneg

private lemma trace_mul_transpose_nonneg (B : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ (B * Bᵀ).trace := by
  have heq : (B * Bᵀ).trace = ∑ i : Fin d, ∑ j : Fin d, (B i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [heq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma trace_mul_transpose_eq_zero_iff (B : Matrix (Fin d) (Fin d) ℝ) :
    (B * Bᵀ).trace = 0 ↔ B = 0 := by
  have heq : (B * Bᵀ).trace = ∑ i : Fin d, ∑ j : Fin d, (B i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [heq]
  constructor
  · intro h0
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h0; subst h0; simp

private lemma pgdRisk_independent_complete_square
    {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let M := S.trace + σ ^ 2
    let W_bar_opt := ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹
    let Δ := CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt
    pgdRisk P X x β ξ ξ_query W =
      (M - (n : ℝ) * (S * W_bar_opt).trace) +
        (n : ℝ) * (n + 1 : ℝ) * ((Δ * CFC.sqrt S) * (Δ * CFC.sqrt S)ᵀ).trace +
        (n : ℝ) * M * (Δ * Δᵀ).trace := by
  dsimp only
  let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
  let M := S.trace + σ ^ 2
  let A := (n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹
  let W_bar_opt := A⁻¹
  let W_bar := CFC.sqrt Sx * W * CFC.sqrt Sx
  let Δ := W_bar - W_bar_opt
  have hS_pd : S.PosDef := posDef_sandwich hSx hSβ
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hS_symm : Sᵀ = S := by simpa using hS_pd.isHermitian.eq
  have hM_nn : 0 ≤ M := add_nonneg (posDef_trace_nonneg hS_pd) (sq_nonneg σ)
  have hA_pd : A.PosDef := by
    have hSinvT : S⁻¹ᵀ = S⁻¹ := by simpa using (posDef_inv_mat hS_pd).isHermitian.eq
    have hsymm : A.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      simp only [A, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hSinvT]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    have hpos1 : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _) fun h0 ↦
        hv (funext fun k ↦ mul_self_eq_zero.mp ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0.symm k
        (Finset.mem_univ k)
    have hnn2 : 0 ≤ v ⬝ᵥ S⁻¹.mulVec v := by
      simpa [star_trivial] using (posDef_inv_mat hS_pd).posSemidef.dotProduct_mulVec_nonneg v
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial]
    nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  have hAW : A * W_bar_opt = 1 := Matrix.mul_nonsing_inv A hA_det
  have hWA : W_bar_opt * A = 1 := Matrix.nonsing_inv_mul A hA_det
  have hWT : W_bar_optᵀ = W_bar_opt := by
    have hAT : Aᵀ = A := by simpa using hA_pd.isHermitian.eq
    rw [Matrix.transpose_nonsing_inv, hAT]
  have h_eq1 : ((n + 1 : ℝ) • S + M • (1 : Matrix (Fin d) (Fin d) ℝ)) * W_bar_opt = S := by
    have hSA : S * A = (n + 1 : ℝ) • S + M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp only [A, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_nonsing_inv S hS_det]
    rw [← hSA, Matrix.mul_assoc, hAW, Matrix.mul_one]
  have h_comm : S * W_bar_opt = W_bar_opt * S := by
    have hAS : A * S = (n + 1 : ℝ) • S + M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp only [A, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.nonsing_inv_mul S hS_det]
    have hSA : S * A = (n + 1 : ℝ) • S + M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp only [A, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_nonsing_inv S hS_det]
    calc S * W_bar_opt = W_bar_opt * (A * S) * W_bar_opt := by
          rw [← Matrix.mul_assoc, hWA, Matrix.one_mul]
      _ = W_bar_opt * (S * A) * W_bar_opt := by rw [hAS, hSA]
      _ = W_bar_opt * S * (A * W_bar_opt) := by simp only [Matrix.mul_assoc]
      _ = W_bar_opt * S := by rw [hAW, Matrix.mul_one]
  have hW_eq : W_bar = W_bar_opt + Δ := by simp [Δ]
  have hWT_eq : W_barᵀ = W_bar_opt + Δᵀ := by rw [hW_eq, Matrix.transpose_add, hWT]
  have htr_lin : (S * W_bar).trace = (S * W_bar_opt).trace + (S * Δ).trace := by
    rw [hW_eq, Matrix.mul_add, Matrix.trace_add]
  have htr_q1 : (S * (W_barᵀ * W_bar)).trace =
      (S * (W_bar_opt * W_bar_opt)).trace + 2 * (S * W_bar_opt * Δ).trace +
        (S * (Δᵀ * Δ)).trace := by
    rw [hWT_eq, hW_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hc1 : (S * (W_bar_opt * Δ)).trace = (S * W_bar_opt * Δ).trace := by
      rw [← Matrix.mul_assoc]
    have hc2 : (S * (Δᵀ * W_bar_opt)).trace = (S * W_bar_opt * Δ).trace := by
      calc (S * (Δᵀ * W_bar_opt)).trace
          = ((S * (Δᵀ * W_bar_opt))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (W_bar_opt * (Δ * S)).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              hWT, hS_symm]
            exact congrArg Matrix.trace (Matrix.mul_assoc W_bar_opt Δ S)
        _ = (Δ * S * W_bar_opt).trace := Matrix.trace_mul_comm W_bar_opt (Δ * S)
        _ = (Δ * (S * W_bar_opt)).trace := congrArg Matrix.trace (Matrix.mul_assoc Δ S W_bar_opt)
        _ = (S * W_bar_opt * Δ).trace := Matrix.trace_mul_comm Δ (S * W_bar_opt)
    rw [hc1, hc2]
    ring
  have htr_q2 : (W_bar * W_barᵀ).trace =
      (W_bar_opt * W_bar_opt).trace + 2 * (W_bar_opt * Δ).trace + (Δ * Δᵀ).trace := by
    rw [hW_eq, Matrix.transpose_add, hWT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hc1 : (W_bar_opt * Δᵀ).trace = (W_bar_opt * Δ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hWT,
        Matrix.trace_mul_comm]
    have hc2 : (Δ * W_bar_opt).trace = (W_bar_opt * Δ).trace := Matrix.trace_mul_comm Δ W_bar_opt
    rw [hc1, hc2]
    ring
  have h_const_id : ((n : ℝ) * (n + 1 : ℝ)) * (S * (W_bar_opt * W_bar_opt)).trace +
      ((n : ℝ) * M) * (W_bar_opt * W_bar_opt).trace = (n : ℝ) * (S * W_bar_opt).trace := by
    have hmat : (((n + 1 : ℝ) • S + M • (1 : Matrix (Fin d) (Fin d) ℝ)) * W_bar_opt *
        W_bar_opt).trace = (n + 1 : ℝ) * (S * (W_bar_opt * W_bar_opt)).trace +
        M * (W_bar_opt * W_bar_opt).trace := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [h_eq1] at hmat
    rw [hmat]
    ring
  have h_cross_id : (n : ℝ) * (n + 1 : ℝ) * (S * W_bar_opt * Δ).trace +
      (n : ℝ) * M * (W_bar_opt * Δ).trace = (n : ℝ) * (S * Δ).trace := by
    have hmat : (((n + 1 : ℝ) • S + M • (1 : Matrix (Fin d) (Fin d) ℝ)) * W_bar_opt * Δ).trace =
        (n + 1 : ℝ) * (S * W_bar_opt * Δ).trace + M * (W_bar_opt * Δ).trace := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [h_eq1] at hmat
    rw [hmat]
    ring
  have h_sqrt_id : (S * (Δᵀ * Δ)).trace = ((Δ * CFC.sqrt S) * (Δ * CFC.sqrt S)ᵀ).trace := by
    calc (S * (Δᵀ * Δ)).trace
        = ((Δᵀ * Δ) * S).trace := Matrix.trace_mul_comm S (Δᵀ * Δ)
      _ = (Δᵀ * (Δ * S)).trace := congrArg Matrix.trace (Matrix.mul_assoc Δᵀ Δ S)
      _ = ((Δ * S) * Δᵀ).trace := Matrix.trace_mul_comm Δᵀ (Δ * S)
      _ = (Δ * (CFC.sqrt S * CFC.sqrt S) * Δᵀ).trace := by
          rw [cfcSqrt_mul_cfcSqrt hS_pd.posSemidef]
      _ = ((Δ * CFC.sqrt S) * (Δ * CFC.sqrt S)ᵀ).trace := by
          rw [Matrix.transpose_mul, cfcSqrt_transpose S]
          exact congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
  rw [pgdRisk_independent_eq hSx.posSemidef hSβ.posSemidef h W, htr_lin, htr_q1, htr_q2,
    h_sqrt_id]
  linear_combination h_const_id + 2 * h_cross_id

/-- For independent Gaussian linear data with positive-definite `Σx` and `Σβ`,
`W_opt = (CFC.sqrt Σx)⁻¹ * W_bar_opt * (CFC.sqrt Σx)⁻¹` (where
`W_bar_opt = ((n + 1) • 1 + M • Σ⁻¹)⁻¹`, `Σ = CFC.sqrt Σx * Σβ * CFC.sqrt Σx`,
`M = Σ.trace + σ²`) globally minimizes `pgdRisk` for all `n, d : ℕ`, attaining
`optPgdRisk = optAttRisk = optSsmRisk = M - n * (Σ * W_bar_opt).trace`. -/
theorem independent_optimal_pgd
    {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let M := S.trace + σ ^ 2
    let W_bar_opt := ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹
    let W_opt := (CFC.sqrt Sx)⁻¹ * W_bar_opt * (CFC.sqrt Sx)⁻¹
    IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt ∧
    pgdRisk P X x β ξ ξ_query W_opt = M - (n : ℝ) * (S * W_bar_opt).trace ∧
    optPgdRisk P X x β ξ ξ_query = M - (n : ℝ) * (S * W_bar_opt).trace ∧
    optAttRisk P X x β ξ ξ_query = M - (n : ℝ) * (S * W_bar_opt).trace ∧
    optSsmRisk P X x β ξ ξ_query = M - (n : ℝ) * (S * W_bar_opt).trace := by
  dsimp only
  let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
  let M := S.trace + σ ^ 2
  let W_bar_opt := ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹
  let W_opt := (CFC.sqrt Sx)⁻¹ * W_bar_opt * (CFC.sqrt Sx)⁻¹
  have hRx_det : IsUnit (CFC.sqrt Sx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  have hW_bar_opt_eq : CFC.sqrt Sx * W_opt * CFC.sqrt Sx = W_bar_opt := by
    calc CFC.sqrt Sx * W_opt * CFC.sqrt Sx
        = (CFC.sqrt Sx * (CFC.sqrt Sx)⁻¹) * W_bar_opt * ((CFC.sqrt Sx)⁻¹ * CFC.sqrt Sx) := by
          simp only [W_opt, Matrix.mul_assoc]
      _ = W_bar_opt := by
          rw [Matrix.mul_nonsing_inv _ hRx_det, Matrix.nonsing_inv_mul _ hRx_det,
            Matrix.one_mul, Matrix.mul_one]
  have hS_pd : S.PosDef := posDef_sandwich hSx hSβ
  have hM_nn : 0 ≤ M := add_nonneg (posDef_trace_nonneg hS_pd) (sq_nonneg σ)
  have hW_val : pgdRisk P X x β ξ ξ_query W_opt = M - (n : ℝ) * (S * W_bar_opt).trace := by
    rw [pgdRisk_independent_complete_square hSx hSβ h W_opt, hW_bar_opt_eq, sub_self,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, mul_zero, mul_zero, add_zero, add_zero]
  have hmin : IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt := fun W _ ↦ by
    change pgdRisk P X x β ξ ξ_query W_opt ≤ pgdRisk P X x β ξ ξ_query W
    rw [hW_val, pgdRisk_independent_complete_square hSx hSβ h W]
    have ht1 := trace_mul_transpose_nonneg
      ((CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt) * CFC.sqrt S)
    have ht2 := trace_mul_transpose_nonneg (CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt)
    have hp1 : 0 ≤ (n : ℝ) * (n + 1 : ℝ) *
        (((CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt) * CFC.sqrt S) *
          ((CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt) * CFC.sqrt S)ᵀ).trace := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) * (n + 1 : ℝ) := by positivity
      exact mul_nonneg hn1 ht1
    have hp2 : 0 ≤ (n : ℝ) * M *
        ((CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt) *
          (CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt)ᵀ).trace := by
      have hnM : (0 : ℝ) ≤ (n : ℝ) * M := mul_nonneg (Nat.cast_nonneg n) hM_nn
      exact mul_nonneg hnM ht2
    linarith
  have hopt_pgd : optPgdRisk P X x β ξ ξ_query = M - (n : ℝ) * (S * W_bar_opt).trace := by
    rw [← hW_val]
    refine le_antisymm (optPgdRisk_le ..) ?_
    rw [optPgdRisk_def]
    exact le_csInf (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ hW ▸ hmin (Set.mem_univ W)
  have heqv := optRisk_equivalence_of_isIndependentLinearData h
  exact ⟨hmin, hW_val, hopt_pgd, heqv.1.symm.trans hopt_pgd, heqv.2.2.1.symm.trans hopt_pgd⟩

/-- Inverse-covariance trace identity `Σ * W_bar_opt = ((n + 1) • Σ⁻¹ + M • (Σ ^ 2)⁻¹)⁻¹` from
Appendix B.2 (`app/proof_iid.tex:82`) for positive-definite `Σ` and `0 ≤ M`. -/
theorem s_mul_wBarOpt_eq_inv {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (M : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    S * ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹ =
      ((n + 1 : ℝ) • S⁻¹ + M • (S ^ 2)⁻¹)⁻¹ := by
  let A : Matrix (Fin d) (Fin d) ℝ := (n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹
  let B : Matrix (Fin d) (Fin d) ℝ := (n + 1 : ℝ) • S⁻¹ + M • (S ^ 2)⁻¹
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hS2_det : IsUnit (S ^ 2).det := by rw [sq, Matrix.det_mul]; exact hS_det.mul hS_det
  have hSinv_pd : S⁻¹.PosDef := posDef_inv_mat hS
  have hA_pd : A.PosDef := by
    have hSinvT : S⁻¹ᵀ = S⁻¹ := by simpa using hSinv_pd.isHermitian.eq
    have hsymm : A.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      simp only [A, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hSinvT]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    have hpos1 : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h0 ↦
        hv (funext fun k ↦ mul_self_eq_zero.mp ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0.symm k
        (Finset.mem_univ k)
    have hnn2 : 0 ≤ v ⬝ᵥ S⁻¹.mulVec v := by
      simpa [star_trivial] using hSinv_pd.posSemidef.dotProduct_mulVec_nonneg v
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial]
    nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  have hS2_mul : (S ^ 2)⁻¹ * S = S⁻¹ := by
    calc (S ^ 2)⁻¹ * S
        = (S ^ 2)⁻¹ * (S * S * S⁻¹) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
      _ = ((S ^ 2)⁻¹ * (S ^ 2)) * S⁻¹ := by rw [sq, ← Matrix.mul_assoc]
      _ = S⁻¹ := by rw [Matrix.nonsing_inv_mul (S ^ 2) hS2_det, Matrix.one_mul]
  have hBS : B * S = A := by
    simp only [B, Matrix.add_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul S hS_det, hS2_mul, A]
  exact (Matrix.inv_eq_right_inv (by
    calc B * (S * A⁻¹) = (B * S) * A⁻¹ := (Matrix.mul_assoc B S A⁻¹).symm
      _ = A * A⁻¹ := by rw [hBS]
      _ = 1 := Matrix.mul_nonsing_inv A hA_det)).symm

/-- Equivalent form of Theorem 1 (`app/proof_iid.tex:82`) expressing the optimal population risk
directly as $M - n\,\mathrm{tr}(((n + 1)\Sigma^{-1} + M \Sigma^{-2})^{-1})$. -/
theorem independent_optimal_pgd_inv_trace
    {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let M := S.trace + σ ^ 2
    let W_bar_opt := ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹
    let W_opt := (CFC.sqrt Sx)⁻¹ * W_bar_opt * (CFC.sqrt Sx)⁻¹
    IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt ∧
    pgdRisk P X x β ξ ξ_query W_opt = M - (n : ℝ) * (((n + 1 : ℝ) • S⁻¹ + M • (S ^ 2)⁻¹)⁻¹).trace ∧
    optPgdRisk P X x β ξ ξ_query = M - (n : ℝ) * (((n + 1 : ℝ) • S⁻¹ + M • (S ^ 2)⁻¹)⁻¹).trace ∧
    optAttRisk P X x β ξ ξ_query = M - (n : ℝ) * (((n + 1 : ℝ) • S⁻¹ + M • (S ^ 2)⁻¹)⁻¹).trace ∧
    optSsmRisk P X x β ξ ξ_query = M - (n : ℝ) * (((n + 1 : ℝ) • S⁻¹ + M • (S ^ 2)⁻¹)⁻¹).trace := by
  dsimp only
  have hS_pd : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).PosDef := posDef_sandwich hSx hSβ
  have hM_nn : 0 ≤ (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace + σ ^ 2 :=
    add_nonneg (posDef_trace_nonneg hS_pd) (sq_nonneg σ)
  have heq := s_mul_wBarOpt_eq_inv hS_pd _ hM_nn n
  have hthm := independent_optimal_pgd hSx hSβ h
  dsimp only at hthm
  rw [heq] at hthm
  exact hthm

/-- When `0 < n`, `W_opt` is the unique global minimizer of `pgdRisk` under independent Gaussian
linear data, canonical linear attention and all-ones H3 SSM achieve the optimal risk, and every
optimal linear-attention predictor agrees `P`-a.e. with `pgdPred W_opt`. -/
theorem independent_optimal_unique (hn : 0 < n)
    {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let M := S.trace + σ ^ 2
    let W_bar_opt := ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹
    let W_opt := (CFC.sqrt Sx)⁻¹ * W_bar_opt * (CFC.sqrt Sx)⁻¹
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W → W = W_opt) ∧
    attRisk P X x β ξ ξ_query (attWkOfPgd (d := d)) (attWqOfPgd W_opt)
      (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) = optAttRisk P X x β ξ ξ_query ∧
    (∀ (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ),
      attRisk P X x β ξ ξ_query Wk Wq Wv v = optAttRisk P X x β ξ ξ_query →
      attEffectiveWeight Wk Wq Wv v = W_opt ∧
      (fun ω ↦ attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) =ᵐ[P]
        (fun ω ↦ pgdPred W_opt (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω))) ∧
    ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W_opt) (ssmWqOfWpgd (d := d))
      (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
      optSsmRisk P X x β ξ ξ_query := by
  dsimp only
  let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
  let M := S.trace + σ ^ 2
  let W_bar_opt := ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹
  let W_opt := (CFC.sqrt Sx)⁻¹ * W_bar_opt * (CFC.sqrt Sx)⁻¹
  have hthm := independent_optimal_pgd hSx hSβ h
  have hS_pd : S.PosDef := posDef_sandwich hSx hSβ
  have hM_nn : 0 ≤ M := add_nonneg (posDef_trace_nonneg hS_pd) (sq_nonneg σ)
  have hRx_det : IsUnit (CFC.sqrt Sx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  have hS_det : IsUnit (CFC.sqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hS_pd.isStrictlyPositive.isUnit_cfcSqrt S)
  have huniq : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W → W = W_opt := by
    intro W hW
    have heq_risk : pgdRisk P X x β ξ ξ_query W = pgdRisk P X x β ξ ξ_query W_opt :=
      le_antisymm (hW (Set.mem_univ W_opt)) (hthm.1 (Set.mem_univ W))
    rw [pgdRisk_independent_complete_square hSx hSβ h W, hthm.2.1] at heq_risk
    let Δ := CFC.sqrt Sx * W * CFC.sqrt Sx - W_bar_opt
    have hΔ1_nn : 0 ≤ (n : ℝ) * (n + 1 : ℝ) * ((Δ * CFC.sqrt S) * (Δ * CFC.sqrt S)ᵀ).trace :=
      mul_nonneg (by positivity) (trace_mul_transpose_nonneg (Δ * CFC.sqrt S))
    have hΔ2_nn : 0 ≤ (n : ℝ) * M * (Δ * Δᵀ).trace :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hM_nn) (trace_mul_transpose_nonneg Δ)
    have hterm1 : (n : ℝ) * (n + 1 : ℝ) * ((Δ * CFC.sqrt S) * (Δ * CFC.sqrt S)ᵀ).trace = 0 := by
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) * (n + 1 : ℝ) := by positivity
    have htr0 : ((Δ * CFC.sqrt S) * (Δ * CFC.sqrt S)ᵀ).trace = 0 :=
      (mul_eq_zero.mp hterm1).resolve_left hn_pos.ne'
    have hΔS : Δ * CFC.sqrt S = 0 := (trace_mul_transpose_eq_zero_iff (Δ * CFC.sqrt S)).mp htr0
    have hΔ0 : Δ = 0 := by
      calc Δ = Δ * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
        _ = (Δ * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hΔS, Matrix.zero_mul]
    have hW_bar : CFC.sqrt Sx * W * CFC.sqrt Sx = W_bar_opt := sub_eq_zero.mp hΔ0
    calc W = ((CFC.sqrt Sx)⁻¹ * CFC.sqrt Sx) * W * (CFC.sqrt Sx * (CFC.sqrt Sx)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hRx_det, Matrix.mul_nonsing_inv _ hRx_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = (CFC.sqrt Sx)⁻¹ * (CFC.sqrt Sx * W * CFC.sqrt Sx) * (CFC.sqrt Sx)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = W_opt := by rw [hW_bar]
  obtain ⟨W₁, hW₁, hW₁_uniq⟩ :=
    optAttPred_ae_eq_optPgdPred_of_isIndependentLinearData hn hSx hSβ h
  have hW₁_min : IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W₁ := fun W _ ↦ by
    rw [hW₁.1]; exact optPgdRisk_le P X x β ξ ξ_query W
  obtain rfl : W₁ = W_opt := huniq W₁ hW₁_min
  have heqv := optRisk_equivalence_of_isIndependentLinearData h
  refine ⟨huniq, hW₁.2.1, hW₁.2.2, heqv.2.2.2 W_opt ?_⟩
  rw [hthm.2.1, hthm.2.2.1]

/-- Noiseless i.i.d. specialization $\Sigma_x = I_d$, $\Sigma_\beta = I_d$, $\sigma = 0$, giving
$W_\star = \frac{1}{n + d + 1} I_d$ and
$\mathcal{L}_{\mathrm{gd}}^\star = \mathcal{L}_{\mathrm{att}}^\star =
\mathcal{L}_{\mathrm{ssm}}^\star = d - \frac{nd}{n + d + 1}$. -/
theorem iid_optimal_pgd
    {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h : IsIndependentLinearData P (1 : Matrix (Fin d) (Fin d) ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ) 0 X x β ξ ξ_query) :
    let W_opt : Matrix (Fin d) (Fin d) ℝ :=
      ((n + d + 1 : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)
    IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt ∧
    pgdRisk P X x β ξ ξ_query W_opt = (d : ℝ) - ((n * d : ℝ) / (n + d + 1 : ℝ)) ∧
    optPgdRisk P X x β ξ ξ_query = (d : ℝ) - ((n * d : ℝ) / (n + d + 1 : ℝ)) ∧
    optAttRisk P X x β ξ ξ_query = (d : ℝ) - ((n * d : ℝ) / (n + d + 1 : ℝ)) ∧
    optSsmRisk P X x β ξ ξ_query = (d : ℝ) - ((n * d : ℝ) / (n + d + 1 : ℝ)) := by
  have hthm := independent_optimal_pgd (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef) h
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := CFC.sqrt_one
  have hS : CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
      CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [hsqrt1, Matrix.one_mul, Matrix.one_mul]
  have hM : (1 : Matrix (Fin d) (Fin d) ℝ).trace + (0 : ℝ) ^ 2 = (d : ℝ) := by
    simp [Matrix.trace_one]
  have hne : (n + d + 1 : ℝ) ≠ 0 := by positivity
  have hinv_smul : (((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹)⁻¹) =
      ((n + d + 1 : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hsum : (n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ =
        (n + d + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [inv_one, ← add_smul]
      congr 1; ring
    rw [hsum]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne,
      one_smul]
  have hW_eq : (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
      (((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
          CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ)).trace + (0 : ℝ) ^ 2) •
          (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
            CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)⁻¹) *
      (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      ((n + d + 1 : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hS, hM, hinv_smul, hsqrt1, inv_one, Matrix.one_mul, Matrix.mul_one]
  have hval_eq : ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
        CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ)).trace + (0 : ℝ) ^ 2) -
      (n : ℝ) * ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
          CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
            CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ)).trace + (0 : ℝ) ^ 2) •
            (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
              CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)⁻¹)).trace =
      (d : ℝ) - ((n * d : ℝ) / (n + d + 1 : ℝ)) := by
    rw [hS, hM, hinv_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    ring
  dsimp only at hthm ⊢
  rw [hW_eq, hval_eq] at hthm
  exact hthm

/-- When `0 < n`, `((n + d + 1 : ℝ)⁻¹) • 1` is the unique global minimizer of `pgdRisk` under
noiseless i.i.d. Gaussian linear data, and optimal linear attention and all-ones H3 SSM coincide
with it. -/
theorem iid_optimal_unique (hn : 0 < n)
    {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h : IsIndependentLinearData P (1 : Matrix (Fin d) (Fin d) ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ) 0 X x β ξ ξ_query) :
    let W_opt : Matrix (Fin d) (Fin d) ℝ :=
      ((n + d + 1 : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W → W = W_opt) ∧
    attRisk P X x β ξ ξ_query (attWkOfPgd (d := d)) (attWqOfPgd W_opt)
      (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) = optAttRisk P X x β ξ ξ_query ∧
    (∀ (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ),
      attRisk P X x β ξ ξ_query Wk Wq Wv v = optAttRisk P X x β ξ ξ_query →
      attEffectiveWeight Wk Wq Wv v = W_opt ∧
      (fun ω ↦ attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) =ᵐ[P]
        (fun ω ↦ pgdPred W_opt (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω))) ∧
    ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W_opt) (ssmWqOfWpgd (d := d))
      (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
      optSsmRisk P X x β ξ ξ_query := by
  have huniq := independent_optimal_unique hn
    (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef) h
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := CFC.sqrt_one
  have hS : CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
      CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [hsqrt1, Matrix.one_mul, Matrix.one_mul]
  have hM : (1 : Matrix (Fin d) (Fin d) ℝ).trace + (0 : ℝ) ^ 2 = (d : ℝ) := by
    simp [Matrix.trace_one]
  have hne : (n + d + 1 : ℝ) ≠ 0 := by positivity
  have hW_eq : (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
      (((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
          CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ)).trace + (0 : ℝ) ^ 2) •
          (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) *
            CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)⁻¹) *
      (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      ((n + d + 1 : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hS, hM, inv_one, ← add_smul,
      show (n + 1 : ℝ) + (d : ℝ) = (n + d + 1 : ℝ) by ring]
    have hinv : ((n + d + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        ((n + d + 1 : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne,
        one_smul]
    rw [hinv, hsqrt1, inv_one, Matrix.one_mul, Matrix.mul_one]
  dsimp only at huniq ⊢
  rw [hW_eq] at huniq
  exact huniq

/-- Non-diagonal covariate covariance witness (`d = 2`). -/
def witnessSx : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Anisotropic task covariance witness (`d = 2`). -/
def witnessSβ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 3 else 1) else 0

private lemma posDef_witnessSx : witnessSx.PosDef := by
  have hsymm : witnessSx.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSx]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hquad : v ⬝ᵥ witnessSx.mulVec v =
      (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessSx, Matrix.of_apply]
    norm_num
    ring
  have hnz : (v 0) ^ 2 + (v 1) ^ 2 > 0 := by
    by_contra h0
    have hsq0 : (v 0) ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hsq1 : (v 1) ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp hsq0
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp hsq1
    exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])
  rw [star_trivial, hquad]
  nlinarith [sq_nonneg (v 0 + v 1)]

private lemma posDef_witnessSβ : witnessSβ.PosDef := by
  have hsymm : witnessSβ.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSβ]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hquad : v ⬝ᵥ witnessSβ.mulVec v = 3 * (v 0) ^ 2 + (v 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessSβ, Matrix.of_apply]
    norm_num
    ring
  have hnz : (v 0) ^ 2 + (v 1) ^ 2 > 0 := by
    by_contra h0
    have hsq0 : (v 0) ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hsq1 : (v 1) ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp hsq0
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp hsq1
    exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])
  rw [star_trivial, hquad]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Non-degenerate `d = 2, n = 2` witness with non-diagonal `Σx`, non-isotropic `Σβ`, and
nonzero noise `σ = 1 / 2`, jointly satisfying `IsIndependentLinearData`, `HasZeroOddDataMoments`,
`HasIndependentZeroOddNoise`, demonstration exchangeability, strong convexity, unique optimal PGD
parameter, and optimal risk equivalence across PGD, linear attention, WPGD, and H3 SSM. -/
theorem independent_nondegenerate_witness :
    let P := indepDataLaw 2 2 witnessSx witnessSβ (1 / 2)
    let X : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ω ↦ Matrix.of fun i k ↦ ω.1 i k
    let x : _ → Fin 2 → ℝ := fun ω ↦ ω.2.1.ofLp
    let β : _ → Fin 2 → ℝ := fun ω ↦ ω.2.2.1.ofLp
    let ξ : _ → Fin 2 → ℝ := fun ω i ↦ ω.2.2.2 i.castSucc
    let ξ_query : _ → ℝ := fun ω ↦ ω.2.2.2 (Fin.last 2)
    let S := CFC.sqrt witnessSx * witnessSβ * CFC.sqrt witnessSx
    let M := S.trace + (1 / 2 : ℝ) ^ 2
    let W_bar_opt := ((2 + 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M • S⁻¹)⁻¹
    let W_opt := (CFC.sqrt witnessSx)⁻¹ * W_bar_opt * (CFC.sqrt witnessSx)⁻¹
    witnessSx 0 1 ≠ 0 ∧ witnessSβ 0 0 ≠ witnessSβ 1 1 ∧
    IsIndependentLinearData P witnessSx witnessSβ (1 / 2) X x β ξ ξ_query ∧
    HasZeroOddDataMoments P X x β ∧
    HasIndependentZeroOddNoise P X x β ξ ξ_query ∧
    HasExchangeableDemos P X x β ξ ξ_query ∧
    (∃ m > 0, StrongConvexOn (Set.univ : Set (Matrix (Fin 2) (Fin 2) ℝ)) m
      (pgdRisk P X x β ξ ξ_query)) ∧
    IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W_opt ∧
    (∀ W, IsMinOn (pgdRisk P X x β ξ ξ_query) Set.univ W → W = W_opt) ∧
    optPgdRisk P X x β ξ ξ_query = M - 2 * (S * W_bar_opt).trace ∧
    optAttRisk P X x β ξ ξ_query = M - 2 * (S * W_bar_opt).trace ∧
    optSsmRisk P X x β ξ ξ_query = M - 2 * (S * W_bar_opt).trace := by
  have h := isIndependentLinearData_indepDataLaw 2 2 witnessSx witnessSβ (1 / 2)
  have hpgd := independent_optimal_pgd posDef_witnessSx posDef_witnessSβ h
  have huniq := independent_optimal_unique (by decide : 0 < 2)
    posDef_witnessSx posDef_witnessSβ h
  refine ⟨by norm_num [witnessSx], by norm_num [witnessSβ], h,
    hasZeroOddDataMoments_of_isIndependentLinearData h,
    hasIndependentZeroOddNoise_of_isIndependentLinearData h,
    hasExchangeableDemos_of_isIndependentLinearData h,
    pgdRisk_strongConvexOn_of_isIndependentLinearData (by decide : 0 < 2)
      posDef_witnessSx posDef_witnessSβ h,
    hpgd.1, huniq.1, ?_, ?_, ?_⟩
  · simpa using hpgd.2.2.1
  · simpa using hpgd.2.2.2.1
  · simpa using hpgd.2.2.2.2

end Theorem1AndCorollary1

end Papers.arxiv_2407_10005
