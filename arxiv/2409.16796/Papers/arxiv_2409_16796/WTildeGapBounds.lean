module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Claire Carson, Jakub Hercík, "The
   Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods",
   arXiv:2409.16796, https://arxiv.org/abs/2409.16796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16796.WGapBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preconditioned w̃-Gap Erratum Counterexamples and Repaired Bounds

This module formalizes Section 4.5 of Carson and Hercík (`arXiv:2409.16796`), covering:

1. **Counterexamples to literal Section 4.5 formulas**: `exists_counterexample_deltatwk` and
   `exists_counterexample_wtildeboundpred` disprove both the concrete and `$+ O(\epsilon^2)$`
   asymptotic (`\lesssim`) versions of `\eqref{deltatwk}` and `\eqref{wtildeboundpred}` on
   non-diagonal `2 × 2` SPD matrices `A`, non-identity diagonal SPD `M`, strictly positive `E`,
   and nonzero Krylov vectors.
2. **Repaired normwise bounds using `‖E‖`**: `l2_opNorm_le_of_entryAbs_le`,
   `norm_deltaWTilde_le_repaired`, `wTildeGapBoundRepaired`, `wTildeGapQuadCoeff`,
   `wTildeGap_repaired_le`, and `isBigO_wTildeGap_repaired`.
3. **Joint non-vacuity witness**: `exists_wGap_witness_fin_two` jointly inhabits `wGap_flStep_le`,
   `wGap_flStep_le_algBound`, and `wTildeGap_repaired_le` on a non-diagonal `2 × 2` SPD system.

## Main declarations

- `Papers.arxiv_2409_16796.wTildeGapBoundRepaired`,
  `Papers.arxiv_2409_16796.wTildeGapQuadCoeff`.
- `Papers.arxiv_2409_16796.exists_counterexample_deltatwk`,
  `Papers.arxiv_2409_16796.exists_counterexample_wtildeboundpred`.
- `Papers.arxiv_2409_16796.l2_opNorm_le_of_entryAbs_le`,
  `Papers.arxiv_2409_16796.norm_deltaWTilde_le_repaired`,
  `Papers.arxiv_2409_16796.wTildeGap_repaired_le`,
  `Papers.arxiv_2409_16796.isBigO_wTildeGap_repaired`.
- `Papers.arxiv_2409_16796.exists_wGap_witness_fin_two`.

## Source correspondence

- Carson & Hercík (`arXiv:2409.16796`), Section 4.5 (`\eqref{deltatwk}`, `\eqref{wtildeboundpred}`):
  `wTildeGapBoundRepaired`, `l2_opNorm_le_of_entryAbs_le`, `norm_deltaWTilde_le_repaired`,
  `wTildeGap_repaired_le`, `isBigO_wTildeGap_repaired`.

## Formalization Notes

- Section 4.5 (`\eqref{deltatwk}` and `\eqref{wtildeboundpred}`, `arXiv:2409.16796`):
  assuming `|δ_{M⁻¹}| ≤ f(n) ε E` entrywise, `\eqref{deltatwk}` writes
  `‖δ_{w̃_k}‖ ≤ f(n) ε ‖δ_{M⁻¹}‖ ‖w_k‖` with `‖δ_{M⁻¹}‖` in place of `‖E‖`, and
  `\eqref{wtildeboundpred}` writes
  `Δ_{w̃'_k} ≲ (2(c + 3)‖M⁻¹‖ + 2 f(n)‖δ_{M⁻¹}‖) ε ‖A‖ (‖r̃_{k-1}‖ + ‖r̃_k‖)` with
  `‖δ_{M⁻¹}‖` in place of `‖E‖`. Because `‖δ_{M⁻¹}‖` scales like `ε ‖E‖`, the `‖δ_{M⁻¹}‖` term
  is `O(ε^2)` rather than `O(ε)` and is strictly smaller than `‖δ_{w̃_k}‖` and the `w̃`-gap on
  elementary `2 × 2` examples even in the absence of all other rounding errors. Counterexamples
  are formalized in `exists_counterexample_deltatwk` and `exists_counterexample_wtildeboundpred`,
  and the repaired bounds using `‖E‖` are proved in `norm_deltaWTilde_le_repaired`,
  `wTildeGap_repaired_le`, and `isBigO_wTildeGap_repaired`.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2409_16796

/-! ### Repaired preconditioned w̃-gap bound definition -/

section WTildeDefinitions

/-- Repaired first-order preconditioned `w̃`-gap bound
`(2 (c + 3) ‖M⁻¹‖ + 2 f(n) ‖E‖) ε ‖A‖ (‖r̃_{k-1}‖ + ‖r̃_k‖)` using `‖E‖` instead of `‖δ_{M⁻¹}‖`. -/
def wTildeGapBoundRepaired
    (c fNorm normMInv normE ε normA rTildePrevNorm rTildeCurrNorm : ℝ) : ℝ :=
  (2 * (c + 3) * normMInv + 2 * fNorm * normE) * ε * normA * (rTildePrevNorm + rTildeCurrNorm)

/-- Definitional expansion of `wTildeGapBoundRepaired`. -/
theorem wTildeGapBoundRepaired_def
    (c fNorm normMInv normE ε normA rTildePrevNorm rTildeCurrNorm : ℝ) :
    wTildeGapBoundRepaired c fNorm normMInv normE ε normA rTildePrevNorm rTildeCurrNorm =
      (2 * (c + 3) * normMInv + 2 * fNorm * normE) * ε * normA *
        (rTildePrevNorm + rTildeCurrNorm) := by rfl

/-- `wTildeGapBoundRepaired` vanishes at `ε = 0`. -/
@[simp, grind =] theorem wTildeGapBoundRepaired_zero_eps
    (c fNorm normMInv normE normA rTildePrevNorm rTildeCurrNorm : ℝ) :
    wTildeGapBoundRepaired c fNorm normMInv normE 0 normA rTildePrevNorm rTildeCurrNorm = 0 := by
  simp [wTildeGapBoundRepaired_def]

/-- Nonnegativity of `wTildeGapBoundRepaired` under nonnegative parameters. -/
theorem wTildeGapBoundRepaired_nonneg
    {c fNorm normMInv normE ε normA rTildePrevNorm rTildeCurrNorm : ℝ}
    (hc : 0 ≤ c) (hf : 0 ≤ fNorm) (hM : 0 ≤ normMInv) (hE : 0 ≤ normE) (hε : 0 ≤ ε)
    (hA : 0 ≤ normA) (hrP : 0 ≤ rTildePrevNorm) (hrC : 0 ≤ rTildeCurrNorm) :
    0 ≤ wTildeGapBoundRepaired c fNorm normMInv normE ε normA rTildePrevNorm rTildeCurrNorm := by
  rw [wTildeGapBoundRepaired_def]; positivity

end WTildeDefinitions

/-! ### Section 4.5: Preconditioned w̃-gap erratum counterexamples and repaired bounds -/

section WTildeErratumAndRepair

private lemma norm_toEuclideanLin_le' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := A.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv m ℝ).symm (A.mulVec v.ofLp) = A.toEuclideanLin v := rfl
  rwa [heq] at h

private lemma isBigO_mul_sq_of_nonneg_of_le_quarter' {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 → |f u| ≤ C * u ^ 2) :
    f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : Set.Icc (0 : ℝ) (1 / 4) ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (1 / 4 : ℝ), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
  filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  exact hf u hu.1 hu.2

private lemma l2_opNorm_symm_two_const {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.of ![![a, b], ![b, a]]‖ = a + b := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, a]]
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    B.toEuclideanLin.toContinuousLinearMap
  change ‖T‖ = a + b
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun v ↦ ?_
    change ‖B.toEuclideanLin v‖ ≤ (a + b) * ‖v‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : 2 * (v.ofLp 0 * v.ofLp 1) ≤ (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
      have := two_mul_le_add_sq (v.ofLp 0) (v.ofLp 1); linarith
    have hab : 4 * a * b * (v.ofLp 0 * v.ofLp 1) ≤
        2 * a * b * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) := by nlinarith [mul_nonneg ha hb]
    nlinarith
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hv : ‖v‖ = Real.sqrt 2 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [v]
    have hTv : B.toEuclideanLin v = (a + b) • v := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [B, v, Matrix.toLpLin_apply, add_comm]
    have hle := T.le_opNorm v
    change ‖B.toEuclideanLin v‖ ≤ ‖T‖ * ‖v‖ at hle
    rw [hTv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hv] at hle
    exact le_of_mul_le_mul_right hle (by positivity)

private lemma norm_toLp_fin_two_diag_or_anti (x s : ℝ) (hs : s ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, s * x] : EuclideanSpace ℝ (Fin 2))‖ = |x| * Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : ‖(![x, s * x] : Fin 2 → ℝ) 0‖ ^ 2 = x ^ 2 := by simp [Real.norm_eq_abs]
  have h1 : ‖(![x, s * x] : Fin 2 → ℝ) 1‖ ^ 2 = x ^ 2 := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, mul_pow, hs,
      one_mul]
  change Real.sqrt (‖(![x, s * x] : Fin 2 → ℝ) 0‖ ^ 2 + ‖(![x, s * x] : Fin 2 → ℝ) 1‖ ^ 2) = _
  rw [h0, h1, ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, mul_comm]

private lemma eventually_linear_plus_sq_lt {k₀ k₁ k₂ : ℝ} (hk : k₁ < k₀) :
    ∀ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), k₁ * ε + k₂ * ε ^ 2 + C * ε ^ 2 < k₀ * ε := by
  intro C; set d : ℝ := |k₂ + C| + 1; have hd : 0 < d := by positivity
  refine Filter.Eventually.mono (Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hk) hd)) fun ε ⟨hε0, hεd⟩ ↦ ?_
  have h1 : ε * d < k₀ - k₁ := (lt_div_iff₀ hd).mp hεd
  have h2 : (k₂ + C) * ε ≤ |k₂ + C| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le
  nlinarith

private lemma not_isBigO_sq_of_eventually_lt {lhs rhs : ℝ → ℝ}
    (h : ∀ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), rhs ε + C * ε ^ 2 < lhs ε) :
    ¬ ((fun ε : ℝ ↦ max 0 (lhs ε - rhs ε)) =O[𝓝[≥] 0] (fun ε : ℝ ↦ ε ^ 2)) := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound
  have hC' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖max 0 (lhs ε - rhs ε)‖ ≤ C * ‖ε ^ 2‖ :=
    hC.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε_pos, hε_lt, hε_bound⟩ := (hpos.and ((h (max C 0)).and hC')).exists
  have hdiff : 0 ≤ lhs ε - rhs ε := by
    have : 0 ≤ max C 0 * ε ^ 2 := mul_nonneg (le_max_right C 0) (sq_nonneg ε); linarith
  rw [max_eq_right hdiff, Real.norm_eq_abs, abs_of_nonneg hdiff, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ε)] at hε_bound
  have hCle : C * ε ^ 2 ≤ max C 0 * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg ε)
  linarith

private lemma posDef_fin_two_symm {a b c : ℝ}
    (hpos : ∀ v₀ v₁ : ℝ, v₀ ≠ 0 ∨ v₁ ≠ 0 → 0 < a * v₀ ^ 2 + 2 * b * v₀ * v₁ + c * v₁ ^ 2) :
    (Matrix.of ![![a, b], ![b, c]]).PosDef := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, c]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
    fun v hv ↦ ?_
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  have hcalc : star v ⬝ᵥ B.mulVec v = a * (v 0) ^ 2 + 2 * b * v 0 * v 1 + c * (v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_apply]
    change v 0 * (B 0 0 * v 0 + B 0 1 * v 1) + v 1 * (B 1 0 * v 0 + B 1 1 * v 1) = _
    have h00 : B 0 0 = a := rfl; have h01 : B 0 1 = b := rfl
    have h10 : B 1 0 = b := rfl; have h11 : B 1 1 = c := rfl
    rw [h00, h01, h10, h11]; ring
  rw [hcalc]; exact hpos (v 0) (v 1) hv'

private lemma spd_example_A_posDef : (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).PosDef :=
  posDef_fin_two_symm fun v₀ v₁ hv ↦ by
    have h : 2 * v₀ ^ 2 + 2 * 1 * v₀ * v₁ + 2 * v₁ ^ 2 =
        (v₀ + v₁) ^ 2 + v₀ ^ 2 + v₁ ^ 2 := by ring
    rw [h]; rcases hv with h0 | h1 <;> positivity

private lemma spd_example_M_posDef : (Matrix.diagonal ![(2 : ℝ), 1]).PosDef := by
  rw [show (Matrix.diagonal ![(2 : ℝ), 1]) = Matrix.of ![![(2 : ℝ), 0], ![0, 1]] by
    ext i j; fin_cases i <;> fin_cases j <;> simp]
  exact posDef_fin_two_symm fun v₀ v₁ hv ↦ by
    have h : 2 * v₀ ^ 2 + 2 * 0 * v₀ * v₁ + 1 * v₁ ^ 2 = 2 * v₀ ^ 2 + v₁ ^ 2 := by ring
    rw [h]; rcases hv with h0 | h1 <;> positivity

/-- Counterexample disproving both inequalities and the `+ O(ε²)` asymptotic form of
`\eqref{deltatwk}` using `‖δ_{M⁻¹}‖` in place of `‖E‖`: with non-diagonal SPD `A`, non-identity
SPD `M`, strictly positive `E`, positive constant polynomial `f`, `wCurr = A rTildeCurr ≠ 0`, and
`|δ_{M⁻¹}(ε)| ≤ f(2) ε E`, both `f(2) ε ‖δ_{M⁻¹}‖ ‖w_k‖ < ‖δ_{w̃_k}‖` and
`f(2) ε ‖δ_{M⁻¹}‖ ‖A‖ ‖r̃_k‖ + C ε² < ‖δ_{w̃_k}‖` hold at `ε₀ = 1 / 4` and asymptotically as
`ε → 0⁺`. -/
theorem exists_counterexample_deltatwk :
    ∃ (A M E : Matrix (Fin 2) (Fin 2) ℝ) (δMInv : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (f : ℕ → ℝ) (ε₀ : ℝ) (rTildeCurr wCurr : EuclideanSpace ℝ (Fin 2))
      (δwTilde : ℝ → EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ M.PosDef ∧ A 0 1 ≠ 0 ∧ M ≠ 1 ∧
      (∀ i j, 0 < E i j) ∧ (∀ n, 0 < f n) ∧ (∀ n, f n = f 0) ∧
      rTildeCurr ≠ 0 ∧ wCurr = A.toEuclideanLin rTildeCurr ∧
      (∀ ε, δwTilde ε = (δMInv ε).toEuclideanLin wCurr) ∧
      (∀ ε, 0 ≤ ε → ∀ i j, |(δMInv ε) i j| ≤ f 2 * ε * E i j) ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      f 2 * ε₀ * ‖δMInv ε₀‖ * ‖wCurr‖ < ‖δwTilde ε₀‖ ∧
      f 2 * ε₀ * ‖δMInv ε₀‖ * ‖A‖ * ‖rTildeCurr‖ < ‖δwTilde ε₀‖ ∧
      (∀ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        f 2 * ε * ‖δMInv ε‖ * ‖A‖ * ‖rTildeCurr‖ + C * ε ^ 2 < ‖δwTilde ε‖) ∧
      ¬ ((fun ε : ℝ ↦ max 0 (‖δwTilde ε‖ - f 2 * ε * ‖δMInv ε‖ * ‖A‖ * ‖rTildeCurr‖))
        =O[𝓝[≥] 0] (fun ε : ℝ ↦ ε ^ 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  let f : ℕ → ℝ := fun _ ↦ 1
  let δMInv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ (f 2 * ε) • E
  let rTildeCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let wCurr : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin rTildeCurr
  let δwTilde : ℝ → EuclideanSpace ℝ (Fin 2) := fun ε ↦ (δMInv ε).toEuclideanLin wCurr
  have hA_norm : ‖A‖ = 3 :=
    (l2_opNorm_symm_two_const (a := 2) (b := 1) (by norm_num) (by norm_num)).trans (by norm_num)
  have hE_norm : ‖E‖ = 2 :=
    (l2_opNorm_symm_two_const (a := 1) (b := 1) (by norm_num) (by norm_num)).trans (by norm_num)
  have hrC_norm : ‖rTildeCurr‖ = Real.sqrt 2 := by
    simpa [rTildeCurr] using norm_toLp_fin_two_diag_or_anti 1 1 (by norm_num)
  have hw_eq : wCurr = WithLp.toLp 2 ![3, 3] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      norm_num [wCurr, A, rTildeCurr, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hw_norm : ‖wCurr‖ = 3 * Real.sqrt 2 := by
    simpa [hw_eq, abs_of_pos (by norm_num : (0 : ℝ) < 3)] using
      norm_toLp_fin_two_diag_or_anti 3 1 (by norm_num)
  have hdw_eq : ∀ ε : ℝ, δwTilde ε = WithLp.toLp 2 ![6 * ε, 6 * ε] := fun ε ↦ by
    refine WithLp.ofLp_injective 2 (funext (Fin.forall_fin_two.mpr ?_))
    constructor <;>
      (simp only [δwTilde, δMInv, hw_eq, f, E, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, WithLp.ofLp_toLp]
       norm_num; ring)
  have hdw_norm : ∀ {ε : ℝ}, 0 ≤ ε → ‖δwTilde ε‖ = 6 * Real.sqrt 2 * ε := fun {ε} hε ↦ by
    have h := norm_toLp_fin_two_diag_or_anti (6 * ε) 1 (by norm_num)
    rw [one_mul, abs_of_nonneg (by positivity)] at h
    simpa [hdw_eq ε, mul_comm, mul_assoc, mul_left_comm] using h
  have hδ_norm : ∀ {ε : ℝ}, 0 ≤ ε → ‖δMInv ε‖ = 2 * ε := fun {ε} hε ↦ by
    simp only [δMInv, f, one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, hE_norm]; ring
  have hev : ∀ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      f 2 * ε * ‖δMInv ε‖ * ‖A‖ * ‖rTildeCurr‖ + C * ε ^ 2 < ‖δwTilde ε‖ := by
    intro C; have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    refine (hpos.and (eventually_linear_plus_sq_lt (k₀ := 6 * Real.sqrt 2) (k₁ := 0)
      (k₂ := 6 * Real.sqrt 2) (by positivity) C)).mono fun ε ⟨hε, hbound⟩ ↦ ?_
    rw [hδ_norm hε.le, hA_norm, hrC_norm, hdw_norm hε.le]
    have hfl : f 2 = 1 := rfl; rw [hfl]; linarith [hbound]
  refine ⟨A, M, E, δMInv, f, 1 / 4, rTildeCurr, wCurr, δwTilde,
    spd_example_A_posDef, spd_example_M_posDef, by norm_num [A],
    fun hM1 ↦ by simpa [M] using congr_fun (congr_fun hM1 0) 0,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [E],
    fun _ ↦ by norm_num [f], fun _ ↦ rfl,
    fun hr0 ↦ by simpa [rTildeCurr] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) hr0) 0,
    rfl, fun _ ↦ rfl,
    fun ε hε i j ↦ by fin_cases i <;> fin_cases j <;> simp [δMInv, E, f, abs_of_nonneg hε],
    by norm_num, by norm_num, ?_, ?_, hev, not_isBigO_sq_of_eventually_lt hev⟩
  · rw [hδ_norm (by norm_num), hw_norm, hdw_norm (by norm_num)]
    have hs : 0 < Real.sqrt 2 := by positivity
    have hfl : f 2 = 1 := rfl; rw [hfl]; nlinarith
  · rw [hδ_norm (by norm_num), hA_norm, hrC_norm, hdw_norm (by norm_num)]
    have hs : 0 < Real.sqrt 2 := by positivity
    have hfl : f 2 = 1 := rfl; rw [hfl]; nlinarith

/-- Counterexample disproving both the concrete and `\lesssim` (`+ O(ε²)`) forms of
`\eqref{wtildeboundpred}` using `‖δ_{M⁻¹}‖` in place of `‖E‖`: with non-diagonal SPD `A`,
non-identity SPD `M`, strictly positive `E`, positive constant polynomial `f`, nonzero `r̃_{k-1}`,
`s̃_{k-1}`, `r̃_k`, `α_{k-1}`, and `|δ_{M⁻¹}(ε)| ≤ f(2) ε E`, the `w̃`-gap exceeds the literal
`\eqref{wtildeboundpred}` formula plus any `C ε²` term as `ε → 0⁺` (and concretely at
`ε₀ = 1 / 1000`). -/
theorem exists_counterexample_wtildeboundpred :
    ∃ (A M E : Matrix (Fin 2) (Fin 2) ℝ) (δMInv : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (f : ℕ → ℝ) (ε₀ : ℝ)
      (rTildePrev sTildePrev wPrev uPrev rTildeCurr wCurr : EuclideanSpace ℝ (Fin 2))
      (αPrev : ℝ) (wTildePrev uTildePrev : EuclideanSpace ℝ (Fin 2))
      (wTildeCurr : ℝ → EuclideanSpace ℝ (Fin 2))
      (wTildeCurrPrime : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ M.PosDef ∧ A 0 1 ≠ 0 ∧ M ≠ 1 ∧
      (∀ i j, 0 < E i j) ∧ (∀ n, 0 < f n) ∧ (∀ n, f n = f 0) ∧
      (∀ i, (rowSupport A i).card ≤ 2) ∧
      rTildePrev ≠ 0 ∧ sTildePrev ≠ 0 ∧ αPrev ≠ 0 ∧ rTildeCurr ≠ 0 ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      (∀ ε, 0 ≤ ε → ∀ i j, |(δMInv ε) i j| ≤ f 2 * ε * E i j) ∧
      rTildeCurr = rTildePrev - αPrev • sTildePrev ∧
      wPrev = A.toEuclideanLin rTildePrev ∧ uPrev = A.toEuclideanLin sTildePrev ∧
      wCurr = A.toEuclideanLin rTildeCurr ∧
      wTildePrev = M⁻¹.toEuclideanLin wPrev ∧ uTildePrev = M⁻¹.toEuclideanLin uPrev ∧
      (∀ ε, wTildeCurr ε = M⁻¹.toEuclideanLin wCurr + (δMInv ε).toEuclideanLin wCurr) ∧
      wTildeCurrPrime = wTildePrev - αPrev • uTildePrev ∧
      (2 * ((2 : ℝ) * Real.sqrt 2 + 3) * ‖M⁻¹‖ + 2 * f 2 * ‖δMInv ε₀‖) * ε₀ * ‖A‖ *
        (‖rTildePrev‖ + ‖rTildeCurr‖) <
        wGap (wTildeCurr ε₀) wTildeCurrPrime ∧
      (∀ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (2 * ((2 : ℝ) * Real.sqrt 2 + 3) * ‖M⁻¹‖ + 2 * f 2 * ‖δMInv ε‖) * ε * ‖A‖ *
          (‖rTildePrev‖ + ‖rTildeCurr‖) + C * ε ^ 2 <
          wGap (wTildeCurr ε) wTildeCurrPrime) ∧
      ¬ ((fun ε : ℝ ↦ max 0 (wGap (wTildeCurr ε) wTildeCurrPrime -
          (2 * ((2 : ℝ) * Real.sqrt 2 + 3) * ‖M⁻¹‖ + 2 * f 2 * ‖δMInv ε‖) * ε * ‖A‖ *
            (‖rTildePrev‖ + ‖rTildeCurr‖))) =O[𝓝[≥] 0] (fun ε : ℝ ↦ ε ^ 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1000, 1], ![1, 1000]]
  let f : ℕ → ℝ := fun _ ↦ 1
  let δMInv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ (f 2 * ε) • E
  let rTildePrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let sTildePrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let αPrev : ℝ := 1
  let rTildeCurr := rTildePrev - αPrev • sTildePrev
  let wPrev := A.toEuclideanLin rTildePrev; let uPrev := A.toEuclideanLin sTildePrev
  let wCurr := A.toEuclideanLin rTildeCurr
  let wTildePrev := M⁻¹.toEuclideanLin wPrev; let uTildePrev := M⁻¹.toEuclideanLin uPrev
  let wTildeCurr : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ε ↦ M⁻¹.toEuclideanLin wCurr + (δMInv ε).toEuclideanLin wCurr
  let wTildeCurrPrime := wTildePrev - αPrev • uTildePrev
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 2, 1] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_norm : ‖M⁻¹‖ = 1 := by
    rw [hMinv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ (by simpa using norm_le_pi_norm (![(1 / 2 : ℝ), 1]) 1)
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_norm : ‖A‖ = 3 :=
    (l2_opNorm_symm_two_const (a := 2) (b := 1) (by norm_num) (by norm_num)).trans (by norm_num)
  have hE_norm : ‖E‖ = 1001 :=
    (l2_opNorm_symm_two_const (a := 1000) (b := 1) (by norm_num) (by norm_num)).trans (by norm_num)
  have hδ_norm : ∀ {ε : ℝ}, 0 ≤ ε → ‖δMInv ε‖ = 1001 * ε := fun {ε} hε ↦ by
    simp only [δMInv, f, one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, hE_norm]; ring
  have hrP_norm : ‖rTildePrev‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [rTildePrev]
  have hrC_eq : rTildeCurr = WithLp.toLp 2 ![1, -1] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [rTildeCurr, rTildePrev, αPrev, sTildePrev]
  have hrC_norm : ‖rTildeCurr‖ = Real.sqrt 2 := by
    simpa [hrC_eq] using norm_toLp_fin_two_diag_or_anti 1 (-1) (by norm_num)
  have hwC_eq : wCurr = WithLp.toLp 2 ![1, -1] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      norm_num [wCurr, A, hrC_eq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hgap_vec : ∀ ε : ℝ,
      wTildeCurr ε - wTildeCurrPrime = WithLp.toLp 2 ![999 * ε, -(999 * ε)] := fun ε ↦ by
    have hprime : wTildeCurrPrime = M⁻¹.toEuclideanLin wCurr := by
      simp only [wTildeCurrPrime, wTildePrev, uTildePrev, wCurr, rTildeCurr, wPrev, uPrev,
        ← map_smul, ← map_sub]
    rw [hprime, show M⁻¹.toEuclideanLin wCurr + (δMInv ε).toEuclideanLin wCurr -
        M⁻¹.toEuclideanLin wCurr = (δMInv ε).toEuclideanLin wCurr from add_sub_cancel_left _ _]
    refine WithLp.ofLp_injective 2 (funext (Fin.forall_fin_two.mpr ?_))
    constructor <;>
      (simp only [δMInv, hwC_eq, f, E, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, WithLp.ofLp_toLp]
       norm_num; ring)
  have hgap_val : ∀ {ε : ℝ}, 0 ≤ ε →
      wGap (wTildeCurr ε) wTildeCurrPrime = 999 * Real.sqrt 2 * ε := fun {ε} hε ↦ by
    have h := norm_toLp_fin_two_diag_or_anti (999 * ε) (-1) (by norm_num)
    rw [neg_one_mul, abs_of_nonneg (by positivity)] at h
    simpa [wGap_def, hgap_vec ε, mul_comm, mul_assoc, mul_left_comm] using h
  have hs1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hev : ∀ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (2 * ((2 : ℝ) * Real.sqrt 2 + 3) * ‖M⁻¹‖ + 2 * f 2 * ‖δMInv ε‖) * ε * ‖A‖ *
        (‖rTildePrev‖ + ‖rTildeCurr‖) + C * ε ^ 2 < wGap (wTildeCurr ε) wTildeCurrPrime := by
    intro C; have hk : 42 + 30 * Real.sqrt 2 < 999 * Real.sqrt 2 := by nlinarith
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    refine (hpos.and (eventually_linear_plus_sq_lt (k₁ := 42 + 30 * Real.sqrt 2)
      (k₂ := 6006 * (1 + Real.sqrt 2)) hk C)).mono fun ε ⟨hε, hbound⟩ ↦ ?_
    rw [hM_norm, hδ_norm hε.le, hA_norm, hrP_norm, hrC_norm, hgap_val hε.le]
    have hfl : f 2 = 1 := rfl; rw [hfl]
    calc (2 * (2 * Real.sqrt 2 + 3) * 1 + 2 * 1 * (1001 * ε)) * ε * 3 * (1 + Real.sqrt 2) +
          C * ε ^ 2
        = (18 + 12 * (Real.sqrt 2 * Real.sqrt 2) + 30 * Real.sqrt 2) * ε +
            6006 * (1 + Real.sqrt 2) * ε ^ 2 + C * ε ^ 2 := by ring
      _ = (42 + 30 * Real.sqrt 2) * ε + 6006 * (1 + Real.sqrt 2) * ε ^ 2 + C * ε ^ 2 := by
            rw [Real.mul_self_sqrt (by norm_num)]; ring
      _ < 999 * Real.sqrt 2 * ε := hbound
  refine ⟨A, M, E, δMInv, f, 1 / 1000, rTildePrev, sTildePrev, wPrev, uPrev, rTildeCurr, wCurr,
    αPrev, wTildePrev, uTildePrev, wTildeCurr, wTildeCurrPrime,
    spd_example_A_posDef, spd_example_M_posDef, by norm_num [A],
    fun hM1 ↦ by simpa [M] using congr_fun (congr_fun hM1 0) 0,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [E],
    fun _ ↦ by norm_num [f], fun _ ↦ rfl,
    fun i ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2),
    fun h ↦ by simpa [rTildePrev] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) h) 0,
    fun h ↦ by simpa [sTildePrev] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) h) 1,
    by norm_num [αPrev],
    fun h ↦ by have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h) 0
               rw [hrC_eq] at h0; norm_num at h0,
    by norm_num, by norm_num,
    fun ε hε i j ↦ by
      fin_cases i <;> fin_cases j <;>
        (simp only [δMInv, E, f, one_mul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          abs_mul, abs_of_nonneg hε]; norm_num),
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, rfl, ?_, hev, not_isBigO_sq_of_eventually_lt hev⟩
  rw [hM_norm, hδ_norm (by norm_num), hA_norm, hrP_norm, hrC_norm, hgap_val (by norm_num)]
  have hfl : f 2 = 1 := rfl; rw [hfl]; nlinarith

/-- Entrywise absolute-value monotonicity for the `ℓ²` operator norm: if `|B i j| ≤ C i j` for all
`i, j`, then `‖B‖ ≤ ‖C‖`. -/
theorem l2_opNorm_le_of_entryAbs_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B C : Matrix m n ℝ} (h : ∀ i j, |B i j| ≤ C i j) :
    ‖B‖ ≤ ‖C‖ := by
  let T : Matrix m n ℝ →ₗ[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap
  change ‖T B‖ ≤ ‖T C‖
  refine ContinuousLinearMap.opNorm_le_bound (T B) (norm_nonneg (T C)) fun v ↦ ?_
  let vAbs : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ |v.ofLp j|
  have hv_norm : ‖vAbs‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [vAbs]
  have hBv_le : ‖B.toEuclideanLin v‖ ≤ ‖C.toEuclideanLin vAbs‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hpt : |(B.toEuclideanLin v).ofLp i| ≤ (C.toEuclideanLin vAbs).ofLp i := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      calc |∑ j : n, B i j * v.ofLp j|
          ≤ ∑ j : n, |B i j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, |B i j| * |v.ofLp j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : n, C i j * |v.ofLp j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hpt)]
    exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
  have hCv : ‖C.toEuclideanLin vAbs‖ ≤ ‖T C‖ * ‖vAbs‖ := by simpa [T] using (T C).le_opNorm vAbs
  calc ‖T B v‖ = ‖B.toEuclideanLin v‖ := rfl
    _ ≤ ‖C.toEuclideanLin vAbs‖ := hBv_le
    _ ≤ ‖T C‖ * ‖vAbs‖ := hCv
    _ = ‖T C‖ * ‖v‖ := by rw [hv_norm]

/-- Repaired preconditioner error bound: if `|δMInv i j| ≤ fNorm * ε * E i j` entrywise with
`0 ≤ fNorm` and `0 ≤ ε`, then `‖δMInv.toEuclideanLin w‖ ≤ fNorm * ε * ‖E‖ * ‖w‖`. -/
theorem norm_deltaWTilde_le_repaired {n : ℕ} (δMInv E : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) {fNorm ε : ℝ} (hf : 0 ≤ fNorm) (hε : 0 ≤ ε)
    (hδ : ∀ i j, |δMInv i j| ≤ fNorm * ε * E i j) :
    ‖δMInv.toEuclideanLin w‖ ≤ fNorm * ε * ‖E‖ * ‖w‖ := by
  have hmat : ‖δMInv‖ ≤ fNorm * ε * ‖E‖ := by
    have hsmul : ∀ i j, |δMInv i j| ≤ ((fNorm * ε) • E) i j := fun i j ↦ by
      simpa [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hδ i j
    calc ‖δMInv‖ ≤ ‖(fNorm * ε) • E‖ := l2_opNorm_le_of_entryAbs_le hsmul
      _ = fNorm * ε * ‖E‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf hε)]
  exact (norm_toEuclideanLin_le' δMInv w).trans (mul_le_mul_of_nonneg_right hmat (norm_nonneg w))

/-- Explicit nonnegative quadratic-order coefficient `C_wt` in the repaired preconditioned `w̃`-gap
bound. -/
noncomputable def wTildeGapQuadCoeff (m n : ℕ) (fNorm normMInv normE : ℝ) : ℝ :=
  normMInv * (16 * ((m : ℝ) * Real.sqrt n) +
      6 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 39) +
    fNorm * normE * (6 * ((m : ℝ) * Real.sqrt n) +
      2 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 16)

/-- Definitional expansion of `wTildeGapQuadCoeff`. -/
theorem wTildeGapQuadCoeff_def (m n : ℕ) (fNorm normMInv normE : ℝ) :
    wTildeGapQuadCoeff m n fNorm normMInv normE =
      normMInv * (16 * ((m : ℝ) * Real.sqrt n) +
          6 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 39) +
        fNorm * normE * (6 * ((m : ℝ) * Real.sqrt n) +
          2 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 16) := by rfl

/-- Nonnegativity of `wTildeGapQuadCoeff` under nonnegative parameters. -/
theorem wTildeGapQuadCoeff_nonneg (m n : ℕ) {fNorm normMInv normE : ℝ}
    (hf : 0 ≤ fNorm) (hM : 0 ≤ normMInv) (hE : 0 ≤ normE) :
    0 ≤ wTildeGapQuadCoeff m n fNorm normMInv normE := by
  rw [wTildeGapQuadCoeff_def]
  have := FloatingPoint.binomQuadCoeff_nonneg m (by norm_num : (0 : ℝ) ≤ 1 / 4)
  positivity

private lemma wTildeGap_norm_sum_le {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (rTildeCurr rTildePrev sTildePrev wCurr wPrev uPrev
      wTildeCurr wTildePrev uTildePrev wTildeCurrPrime
      δrTilde δwCurr δwPrev δuPrev δwTildePrev δuTildePrev δwTildeCurr δwTildePrime :
      EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (hr : rTildeCurr = rTildePrev - αPrev • sTildePrev + δrTilde)
    (hu : uPrev = A.toEuclideanLin sTildePrev + δuPrev)
    (hwpv : wPrev = A.toEuclideanLin rTildePrev + δwPrev)
    (hwc : wCurr = A.toEuclideanLin rTildeCurr + δwCurr)
    (hwTP : wTildePrev = M⁻¹.toEuclideanLin wPrev + δwTildePrev)
    (huTP : uTildePrev = M⁻¹.toEuclideanLin uPrev + δuTildePrev)
    (hwTC : wTildeCurr = M⁻¹.toEuclideanLin wCurr + δwTildeCurr)
    (hwTCP : wTildeCurrPrime = wTildePrev - αPrev • uTildePrev + δwTildePrime) :
    ‖wTildeCurr - wTildeCurrPrime‖ ≤
      ‖M⁻¹‖ * (‖δwPrev‖ + ‖δwCurr‖ + |αPrev| * ‖δuPrev‖ + ‖A‖ * ‖δrTilde‖) +
        ‖δwTildePrev‖ + ‖δwTildeCurr‖ + |αPrev| * ‖δuTildePrev‖ + ‖δwTildePrime‖ := by
  have hsplit : wCurr - (wPrev - αPrev • uPrev) =
      -δwPrev + δwCurr + αPrev • δuPrev + A.toEuclideanLin δrTilde := by
    simpa using wGap_identity A rTildeCurr rTildePrev sTildePrev wCurr wPrev
      (wPrev - αPrev • uPrev) uPrev δrTilde δwCurr δwPrev 0 δuPrev αPrev hr (by simp) hu hwpv hwc
  have hwt : wTildeCurr - wTildeCurrPrime =
      M⁻¹.toEuclideanLin (wCurr - (wPrev - αPrev • uPrev)) -
        δwTildePrev + δwTildeCurr + αPrev • δuTildePrev - δwTildePrime := by
    rw [hwTC, hwTCP, hwTP, huTP]; simp only [map_sub, map_smul]; module
  rw [hwt, hsplit]
  set e := -δwPrev + δwCurr + αPrev • δuPrev + A.toEuclideanLin δrTilde
  have he : ‖e‖ ≤ ‖δwPrev‖ + ‖δwCurr‖ + |αPrev| * ‖δuPrev‖ + ‖A‖ * ‖δrTilde‖ := by
    have hsm : ‖αPrev • δuPrev‖ = |αPrev| * ‖δuPrev‖ := by rw [norm_smul, Real.norm_eq_abs]
    linarith [norm_add_le (-δwPrev + δwCurr + αPrev • δuPrev) (A.toEuclideanLin δrTilde),
      norm_add_le (-δwPrev + δwCurr) (αPrev • δuPrev), norm_add_le (-δwPrev) δwCurr,
      norm_neg δwPrev, norm_toEuclideanLin_le' A δrTilde]
  have hMlin : ‖M⁻¹.toEuclideanLin e‖ ≤
      ‖M⁻¹‖ * (‖δwPrev‖ + ‖δwCurr‖ + |αPrev| * ‖δuPrev‖ + ‖A‖ * ‖δrTilde‖) :=
    (norm_toEuclideanLin_le' M⁻¹ e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hsm : ‖αPrev • δuTildePrev‖ = |αPrev| * ‖δuTildePrev‖ := by rw [norm_smul, Real.norm_eq_abs]
  linarith [norm_sub_le (M⁻¹.toEuclideanLin e - δwTildePrev + δwTildeCurr + αPrev • δuTildePrev)
    δwTildePrime, norm_add_le (M⁻¹.toEuclideanLin e - δwTildePrev + δwTildeCurr)
    (αPrev • δuTildePrev), norm_add_le (M⁻¹.toEuclideanLin e - δwTildePrev) δwTildeCurr,
    norm_sub_le (M⁻¹.toEuclideanLin e) δwTildePrev]

private lemma wTildeGap_group1_scalar_le {c q ε nA nM rP rC asP dr dwP dwC du : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hA : 0 ≤ nA) (hM : 0 ≤ nM)
    (hdwP : dwP ≤ (c * ε + q * ε ^ 2) * nA * rP)
    (hdwC : dwC ≤ (c * ε + q * ε ^ 2) * nA * rC)
    (hdu : du ≤ (c * ε + q * ε ^ 2) * nA * asP)
    (hdr : dr ≤ (3 * ε + 20 * ε ^ 2) * (rP + rC))
    (hs_lin : ε * asP ≤ (ε + 8 * ε ^ 2) * (rP + rC)) (hs_three : asP ≤ 3 * (rP + rC)) :
    nM * (dwP + dwC + du + nA * dr) ≤
      nM * nA * (rP + rC) * ((2 * c + 3) * ε + (8 * c + 4 * q + 20) * ε ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_left hs_lin (mul_nonneg hc hA)
  have h2 := mul_le_mul_of_nonneg_left hs_three (by positivity : 0 ≤ q * nA * ε ^ 2)
  have hdu' : du ≤ nA * (rP + rC) * (c * ε + (8 * c + 3 * q) * ε ^ 2) := by
    linarith [show (c * ε + q * ε ^ 2) * nA * asP =
        c * nA * (ε * asP) + q * nA * ε ^ 2 * asP by ring,
      show c * nA * ((ε + 8 * ε ^ 2) * (rP + rC)) + q * nA * ε ^ 2 * (3 * (rP + rC)) =
        nA * (rP + rC) * (c * ε + (8 * c + 3 * q) * ε ^ 2) by ring]
  have hdr' : nA * dr ≤ nA * (rP + rC) * (3 * ε + 20 * ε ^ 2) :=
    (mul_le_mul_of_nonneg_left hdr hA).trans_eq (by ring)
  have hsum : dwP + dwC + du + nA * dr ≤
      nA * (rP + rC) * ((2 * c + 3) * ε + (8 * c + 4 * q + 20) * ε ^ 2) := by
    linarith [show (c * ε + q * ε ^ 2) * nA * rP + (c * ε + q * ε ^ 2) * nA * rC +
        nA * (rP + rC) * (c * ε + (8 * c + 3 * q) * ε ^ 2) +
        nA * (rP + rC) * (3 * ε + 20 * ε ^ 2) =
        nA * (rP + rC) * ((2 * c + 3) * ε + (8 * c + 4 * q + 20) * ε ^ 2) by ring]
  exact (mul_le_mul_of_nonneg_left hsum hM).trans_eq (by ring)

private lemma wTildeGap_group2_scalar_le {c q ε fE nA rP rC asP wP wC uP dwTP dwTC duTP : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4) (hfE : 0 ≤ fE) (hA : 0 ≤ nA)
    (hR : 0 ≤ rP + rC)
    (hwP : wP ≤ (1 + (c + q / 4) * ε) * nA * rP) (hwC : wC ≤ (1 + (c + q / 4) * ε) * nA * rC)
    (huP : uP ≤ (1 + (c + q / 4) * ε) * nA * asP)
    (hdwTP : dwTP ≤ fE * ε * wP) (hdwTC : dwTC ≤ fE * ε * wC) (hduTP : duTP ≤ fE * ε * uP)
    (hs_lin : ε * asP ≤ (ε + 8 * ε ^ 2) * (rP + rC)) :
    dwTP + dwTC + duTP ≤ fE * nA * (rP + rC) * (2 * ε + (8 + 4 * c + q) * ε ^ 2) := by
  have hcq : 0 ≤ c + q / 4 := by linarith
  have hw_sum : wP + wC + uP ≤ (1 + (c + q / 4) * ε) * nA * (rP + rC + asP) := by
    linarith [show (1 + (c + q / 4) * ε) * nA * rP + (1 + (c + q / 4) * ε) * nA * rC +
        (1 + (c + q / 4) * ε) * nA * asP =
        (1 + (c + q / 4) * ε) * nA * (rP + rC + asP) by ring]
  have hsum1 : dwTP + dwTC + duTP ≤
      fE * nA * ((1 + (c + q / 4) * ε) * (ε * (rP + rC + asP))) :=
    (by linarith : dwTP + dwTC + duTP ≤ fE * ε * (wP + wC + uP)).trans
      ((mul_le_mul_of_nonneg_left hw_sum (mul_nonneg hfE hε)).trans_eq (by ring))
  have heps : ε * (rP + rC + asP) ≤ (2 * ε + 8 * ε ^ 2) * (rP + rC) := by
    linarith [show ε * (rP + rC + asP) = ε * (rP + rC) + ε * asP by ring]
  have hpoly : (1 + (c + q / 4) * ε) * (2 * ε + 8 * ε ^ 2) ≤ 2 * ε + (8 + 4 * c + q) * ε ^ 2 := by
    have : 0 ≤ ε ^ 2 * (8 * (c + q / 4)) * (1 / 4 - ε) := by
      have : 0 ≤ 1 / 4 - ε := by linarith
      positivity
    linarith [show 2 * ε + (8 + 4 * c + q) * ε ^ 2 -
        (1 + (c + q / 4) * ε) * (2 * ε + 8 * ε ^ 2) =
      ε ^ 2 * (8 * (c + q / 4)) * (1 / 4 - ε) by ring]
  have hinner : (1 + (c + q / 4) * ε) * (ε * (rP + rC + asP)) ≤
      (2 * ε + (8 + 4 * c + q) * ε ^ 2) * (rP + rC) :=
    ((mul_le_mul_of_nonneg_left heps (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hpoly hR)
  exact hsum1.trans ((mul_le_mul_of_nonneg_left hinner (mul_nonneg hfE hA)).trans_eq (by ring))

private lemma wTildeGap_group3_scalar_le {c q ε nA nM fE rP rC asP wTP uTP dwTP : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hA : 0 ≤ nA) (hM : 0 ≤ nM) (hfE : 0 ≤ fE) (hR : 0 ≤ rP + rC) (hrC : 0 ≤ rC)
    (hwTP : wTP ≤ (nM + fE * ε) * (1 + (c + q / 4) * ε) * nA * rP)
    (huTP : uTP ≤ (nM + fE * ε) * (1 + (c + q / 4) * ε) * nA * asP)
    (hdwTP : dwTP ≤ ε * (wTP + 2 * uTP) + ε ^ 2 * uTP)
    (hs_lin : ε * asP ≤ (ε + 8 * ε ^ 2) * (rP + rC)) (hs_three : asP ≤ 3 * (rP + rC)) :
    dwTP ≤ nM * nA * (rP + rC) * (3 * ε + (19 + 8 * c + 2 * q) * ε ^ 2) +
      fE * nA * (rP + rC) * ((8 + 2 * c + q / 2) * ε ^ 2) := by
  have hcq : 0 ≤ c + q / 4 := by linarith
  have heps_w : ε * rP + (2 * ε + ε ^ 2) * asP ≤ (3 * ε + 19 * ε ^ 2) * (rP + rC) := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : rP ≤ rP + rC) hε
    have h2 := mul_le_mul_of_nonneg_left hs_lin (by norm_num : (0 : ℝ) ≤ 2)
    have h3 := mul_le_mul_of_nonneg_left hs_three (sq_nonneg ε)
    linarith [show (2 * ε + ε ^ 2) * asP = 2 * (ε * asP) + ε ^ 2 * asP by ring]
  have hstep1 : dwTP ≤
      (nM + fE * ε) * (1 + (c + q / 4) * ε) * nA * ((3 * ε + 19 * ε ^ 2) * (rP + rC)) := by
    have h1 := mul_le_mul_of_nonneg_left hwTP hε
    have h2 := mul_le_mul_of_nonneg_left huTP (by positivity : 0 ≤ 2 * ε + ε ^ 2)
    have hcomb : dwTP ≤ (nM + fE * ε) * (1 + (c + q / 4) * ε) * nA *
        (ε * rP + (2 * ε + ε ^ 2) * asP) := by
      linarith [show (2 * ε + ε ^ 2) * uTP = 2 * ε * uTP + ε ^ 2 * uTP by ring]
    exact hcomb.trans (mul_le_mul_of_nonneg_left heps_w (by positivity))
  have hpolyM : (1 + (c + q / 4) * ε) * (3 * ε + 19 * ε ^ 2) ≤
      3 * ε + (19 + 8 * c + 2 * q) * ε ^ 2 := by
    have : 0 ≤ ε ^ 2 * (c + q / 4) * (5 - 19 * ε) := by
      have : 0 ≤ 5 - 19 * ε := by linarith
      positivity
    linarith [show 3 * ε + (19 + 8 * c + 2 * q) * ε ^ 2 -
      (1 + (c + q / 4) * ε) * (3 * ε + 19 * ε ^ 2) = ε ^ 2 * (c + q / 4) * (5 - 19 * ε) by ring]
  have hpolyE : ε * (1 + (c + q / 4) * ε) * (3 * ε + 19 * ε ^ 2) ≤ (8 + 2 * c + q / 2) * ε ^ 2 := by
    have h1 : 3 * ε + 19 * ε ^ 2 ≤ 8 * ε := by nlinarith
    have h2 : 1 + (c + q / 4) * ε ≤ 1 + c / 4 + q / 16 := by
      linarith [mul_le_mul_of_nonneg_left hεq hcq]
    have h3 : (1 + c / 4 + q / 16) * (8 * ε) ≤ (8 + 2 * c + q / 2) * ε := by
      linarith [show (1 + c / 4 + q / 16) * (8 * ε) = (8 + 2 * c + q / 2) * ε by ring]
    have h4 := (mul_le_mul h2 h1 (by positivity) (by positivity)).trans h3
    linarith [mul_le_mul_of_nonneg_left h4 hε,
      show ε * ((8 + 2 * c + q / 2) * ε) = (8 + 2 * c + q / 2) * ε ^ 2 by ring]
  have hsplit : (nM + fE * ε) * (1 + (c + q / 4) * ε) * nA * ((3 * ε + 19 * ε ^ 2) * (rP + rC)) =
      nM * nA * (rP + rC) * ((1 + (c + q / 4) * ε) * (3 * ε + 19 * ε ^ 2)) +
        fE * nA * (rP + rC) * (ε * (1 + (c + q / 4) * ε) * (3 * ε + 19 * ε ^ 2)) := by ring
  have hA_R : 0 ≤ nA * (rP + rC) := mul_nonneg hA hR
  linarith [mul_le_mul_of_nonneg_left hpolyM (mul_nonneg hM hA_R),
    mul_le_mul_of_nonneg_left hpolyE (mul_nonneg hfE hA_R)]

/-- Repaired finite-precision preconditioned `w̃`-gap bound using `‖E‖`:
`wGap wTildeCurr wTildeCurrPrime ≤`
`  wTildeGapBoundRepaired c fNorm ‖M⁻¹‖ ‖E‖ ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr‖ +`
`  wTildeGapQuadCoeff m n fNorm ‖M⁻¹‖ ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2`. -/
theorem wTildeGap_repaired_le {n m : ℕ} (A M E : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i, (rowSupport A i).card ≤ m)
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ δwtp₁ δwtp₂ : Fin n → ℝ)
    (δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ : Fin n → Fin n → ℝ)
    (δMInvPrev δMInvU δMInvCurr : Matrix (Fin n) (Fin n) ℝ)
    {fNorm ε : ℝ} (hf : 0 ≤ fNorm) (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hδr₁ : ∀ i, |δr₁ i| ≤ ε) (hδr₂ : ∀ i, |δr₂ i| ≤ ε)
    (hδwtp₁ : ∀ i, |δwtp₁ i| ≤ ε) (hδwtp₂ : ∀ i, |δwtp₂ i| ≤ ε)
    (hδw₁ : ∀ i j, |δw₁ i j| ≤ ε) (hηw₁ : ∀ i j, |ηw₁ i j| ≤ ε)
    (hδu₁ : ∀ i j, |δu₁ i j| ≤ ε) (hηu₁ : ∀ i j, |ηu₁ i j| ≤ ε)
    (hδw₂ : ∀ i j, |δw₂ i j| ≤ ε) (hηw₂ : ∀ i j, |ηw₂ i j| ≤ ε)
    (hδMPrev : ∀ i j, |δMInvPrev i j| ≤ fNorm * ε * E i j)
    (hδMU : ∀ i j, |δMInvU i j| ≤ fNorm * ε * E i j)
    (hδMCurr : ∀ i j, |δMInvCurr i j| ≤ fNorm * ε * E i j) :
    let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δr₁ δr₂
    let wPrev := flMatVec A rTildePrev δw₁ ηw₁
    let uPrev := flMatVec A sTildePrev δu₁ ηu₁
    let wCurr := flMatVec A rTildeCurr δw₂ ηw₂
    let wTildePrev := M⁻¹.toEuclideanLin wPrev + δMInvPrev.toEuclideanLin wPrev
    let uTildePrev := M⁻¹.toEuclideanLin uPrev + δMInvU.toEuclideanLin uPrev
    let wTildeCurr := M⁻¹.toEuclideanLin wCurr + δMInvCurr.toEuclideanLin wCurr
    let wTildeCurrPrime := flAxpySub wTildePrev αPrev uTildePrev δwtp₁ δwtp₂
    wGap wTildeCurr wTildeCurrPrime ≤
      wTildeGapBoundRepaired ((m : ℝ) * Real.sqrt n) fNorm ‖M⁻¹‖ ‖E‖ ε ‖A‖
        ‖rTildePrev‖ ‖rTildeCurr‖ +
        wTildeGapQuadCoeff m n fNorm ‖M⁻¹‖ ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 := by
  intro rTildeCurr wPrev uPrev wCurr wTildePrev uTildePrev wTildeCurr wTildeCurrPrime
  set c : ℝ := (m : ℝ) * Real.sqrt n
  set q : ℝ := Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)
  set δrTilde := rTildeCurr - (rTildePrev - αPrev • sTildePrev)
  set δwPrev := wPrev - A.toEuclideanLin rTildePrev
  set δuPrev := uPrev - A.toEuclideanLin sTildePrev
  set δwCurr := wCurr - A.toEuclideanLin rTildeCurr
  set δwTildePrev := δMInvPrev.toEuclideanLin wPrev
  set δuTildePrev := δMInvU.toEuclideanLin uPrev
  set δwTildeCurr := δMInvCurr.toEuclideanLin wCurr
  set δwTildePrime := wTildeCurrPrime - (wTildePrev - αPrev • uTildePrev)
  have hnorm_sum := wTildeGap_norm_sum_le A M rTildeCurr rTildePrev sTildePrev wCurr wPrev uPrev
    wTildeCurr wTildePrev uTildePrev wTildeCurrPrime δrTilde δwCurr δwPrev δuPrev
    δwTildePrev δuTildePrev δwTildeCurr δwTildePrime αPrev
    (by simp [δrTilde]) (by simp [δuPrev]) (by simp [δwPrev]) (by simp [δwCurr])
    rfl rfl rfl (by simp [δwTildePrime])
  have hq : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _)
    (FloatingPoint.binomQuadCoeff_nonneg m (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hA : 0 ≤ ‖A‖ := norm_nonneg A; have hM : 0 ≤ ‖M⁻¹‖ := norm_nonneg M⁻¹
  have hE : 0 ≤ ‖E‖ := norm_nonneg E; have hrC : 0 ≤ ‖rTildeCurr‖ := norm_nonneg _
  have hR : 0 ≤ ‖rTildePrev‖ + ‖rTildeCurr‖ := add_nonneg (norm_nonneg _) hrC
  obtain ⟨hs_lin, hs_three⟩ := smul_norm_sPrev_eps_bounds rTildePrev sTildePrev αPrev
    δr₁ δr₂ hε hεq hδr₁ hδr₂
  have huP_err : |αPrev| * ‖δuPrev‖ ≤ (c * ε + q * ε ^ 2) * ‖A‖ * (|αPrev| * ‖sTildePrev‖) :=
    (mul_le_mul_of_nonneg_left (norm_flMatVec_sub_le_quarter A sTildePrev δu₁ ηu₁ hε hεq hm
      hδu₁ hηu₁) (abs_nonneg αPrev)).trans_eq (by ring)
  have hwP_mag := norm_flMatVec_le_quarter A rTildePrev δw₁ ηw₁ hε hεq hm hδw₁ hηw₁
  have hwC_mag := norm_flMatVec_le_quarter A rTildeCurr δw₂ ηw₂ hε hεq hm hδw₂ hηw₂
  have huP_mag : |αPrev| * ‖uPrev‖ ≤ (1 + (c + q / 4) * ε) * ‖A‖ * (|αPrev| * ‖sTildePrev‖) :=
    (mul_le_mul_of_nonneg_left (norm_flMatVec_le_quarter A sTildePrev δu₁ ηu₁ hε hεq hm
      hδu₁ hηu₁) (abs_nonneg αPrev)).trans_eq (by ring)
  have hdwTP : ‖δwTildePrev‖ ≤ fNorm * ‖E‖ * ε * ‖wPrev‖ :=
    (norm_deltaWTilde_le_repaired δMInvPrev E wPrev hf hε hδMPrev).trans_eq (by ring)
  have hdwTC : ‖δwTildeCurr‖ ≤ fNorm * ‖E‖ * ε * ‖wCurr‖ :=
    (norm_deltaWTilde_le_repaired δMInvCurr E wCurr hf hε hδMCurr).trans_eq (by ring)
  have hduTP_raw : ‖δuTildePrev‖ ≤ fNorm * ‖E‖ * ε * ‖uPrev‖ :=
    (norm_deltaWTilde_le_repaired δMInvU E uPrev hf hε hδMU).trans_eq (by ring)
  have hduTP : |αPrev| * ‖δuTildePrev‖ ≤ fNorm * ‖E‖ * ε * (|αPrev| * ‖uPrev‖) :=
    (mul_le_mul_of_nonneg_left hduTP_raw (abs_nonneg αPrev)).trans_eq (by ring)
  have hwTP_mag : ‖wTildePrev‖ ≤
      (‖M⁻¹‖ + fNorm * ‖E‖ * ε) * (1 + (c + q / 4) * ε) * ‖A‖ * ‖rTildePrev‖ := by
    have ht : ‖wTildePrev‖ ≤ (‖M⁻¹‖ + fNorm * ‖E‖ * ε) * ‖wPrev‖ :=
      ((norm_add_le (M⁻¹.toEuclideanLin wPrev) δwTildePrev).trans
        (add_le_add (norm_toEuclideanLin_le' M⁻¹ wPrev) hdwTP)).trans_eq (by ring)
    exact (ht.trans (mul_le_mul_of_nonneg_left hwP_mag (by positivity))).trans_eq (by ring)
  have huTP_mag : |αPrev| * ‖uTildePrev‖ ≤
      (‖M⁻¹‖ + fNorm * ‖E‖ * ε) * (1 + (c + q / 4) * ε) * ‖A‖ * (|αPrev| * ‖sTildePrev‖) := by
    have ht : ‖uTildePrev‖ ≤ (‖M⁻¹‖ + fNorm * ‖E‖ * ε) * ‖uPrev‖ :=
      ((norm_add_le (M⁻¹.toEuclideanLin uPrev) δuTildePrev).trans
        (add_le_add (norm_toEuclideanLin_le' M⁻¹ uPrev) hduTP_raw)).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_left ht (abs_nonneg αPrev)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left huP_mag (by positivity : 0 ≤ ‖M⁻¹‖ + fNorm * ‖E‖ * ε)).trans_eq
        (by ring))
  have hg1 := wTildeGap_group1_scalar_le (by positivity) hq hA hM
    (norm_flMatVec_sub_le_quarter A rTildePrev δw₁ ηw₁ hε hεq hm hδw₁ hηw₁)
    (norm_flMatVec_sub_le_quarter A rTildeCurr δw₂ ηw₂ hε hεq hm hδw₂ hηw₂) huP_err
    (delta_rTilde_flAxpySub_le rTildePrev sTildePrev αPrev δr₁ δr₂ hε hεq hδr₁ hδr₂)
    hs_lin hs_three
  have hg2 := wTildeGap_group2_scalar_le (by positivity) hq hε hεq (mul_nonneg hf hE) hA hR
    hwP_mag hwC_mag huP_mag hdwTP hdwTC hduTP hs_lin
  have hg3 := wTildeGap_group3_scalar_le (by positivity) hq hε hεq hA hM (mul_nonneg hf hE) hR hrC
    hwTP_mag huTP_mag ((norm_flAxpySub_sub_le wTildePrev αPrev uTildePrev δwtp₁ δwtp₂ hε
      hδwtp₁ hδwtp₂).trans_eq (by ring)) hs_lin hs_three
  have hE_mul : fNorm * ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) *
      (8 + 4 * c + q + (8 + 2 * c + q / 2)) * ε ^ 2 ≤
      fNorm * ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * (6 * c + 2 * q + 16) * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (sq_nonneg ε)
  rw [wGap_def, wTildeGapBoundRepaired_def, wTildeGapQuadCoeff_def]
  change ‖wTildeCurr - wTildeCurrPrime‖ ≤
    (2 * (c + 3) * ‖M⁻¹‖ + 2 * fNorm * ‖E‖) * ε * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) +
      (‖M⁻¹‖ * (16 * c + 6 * q + 39) + fNorm * ‖E‖ * (6 * c + 2 * q + 16)) * ‖A‖ *
        (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2
  linarith [show ‖M⁻¹‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) *
        ((2 * c + 3) * ε + (8 * c + 4 * q + 20) * ε ^ 2) +
      fNorm * ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * (2 * ε + (8 + 4 * c + q) * ε ^ 2) +
      (‖M⁻¹‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * (3 * ε + (19 + 8 * c + 2 * q) * ε ^ 2) +
        fNorm * ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ((8 + 2 * c + q / 2) * ε ^ 2)) +
      fNorm * ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * (6 * c + 2 * q + 16) * ε ^ 2 =
    (2 * (c + 3) * ‖M⁻¹‖ + 2 * fNorm * ‖E‖) * ε * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) +
      (‖M⁻¹‖ * (16 * c + 6 * q + 39) + fNorm * ‖E‖ * (6 * c + 2 * q + 16)) * ‖A‖ *
        (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 +
      fNorm * ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) *
        (8 + 4 * c + q + (8 + 2 * c + q / 2)) * ε ^ 2 by ring]

/-- Asymptotic $O(\epsilon^2)$ remainder bound for the repaired preconditioned `w̃`-gap:
the excess of `wGap (wTildeCurr ε) (wTildeCurrPrime ε)` above `wTildeGapBoundRepaired` is `O(ε^2)`
as `ε → 0⁺`. -/
theorem isBigO_wTildeGap_repaired {n m : ℕ} (A M E : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i, (rowSupport A i).card ≤ m)
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ δwtp₁ δwtp₂ : ℝ → Fin n → ℝ)
    (δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ : ℝ → Fin n → Fin n → ℝ)
    (δMInvPrev δMInvU δMInvCurr : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {fNorm : ℝ} (hf : 0 ≤ fNorm)
    (hδr₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δr₁ ε i| ≤ ε)
    (hδr₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δr₂ ε i| ≤ ε)
    (hδwtp₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δwtp₁ ε i| ≤ ε)
    (hδwtp₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δwtp₂ ε i| ≤ ε)
    (hδw₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δw₁ ε i j| ≤ ε)
    (hηw₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηw₁ ε i j| ≤ ε)
    (hδu₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δu₁ ε i j| ≤ ε)
    (hηu₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηu₁ ε i j| ≤ ε)
    (hδw₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δw₂ ε i j| ≤ ε)
    (hηw₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηw₂ ε i j| ≤ ε)
    (hδMPrev : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δMInvPrev ε i j| ≤ fNorm * ε * E i j)
    (hδMU : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δMInvU ε i j| ≤ fNorm * ε * E i j)
    (hδMCurr : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δMInvCurr ε i j| ≤ fNorm * ε * E i j) :
    let rTildeCurr := fun ε : ℝ ↦ flAxpySub rTildePrev αPrev sTildePrev (δr₁ ε) (δr₂ ε)
    let wPrev := fun ε : ℝ ↦ flMatVec A rTildePrev (δw₁ ε) (ηw₁ ε)
    let uPrev := fun ε : ℝ ↦ flMatVec A sTildePrev (δu₁ ε) (ηu₁ ε)
    let wCurr := fun ε : ℝ ↦ flMatVec A (rTildeCurr ε) (δw₂ ε) (ηw₂ ε)
    let wTildePrev := fun ε : ℝ ↦
      M⁻¹.toEuclideanLin (wPrev ε) + (δMInvPrev ε).toEuclideanLin (wPrev ε)
    let uTildePrev := fun ε : ℝ ↦
      M⁻¹.toEuclideanLin (uPrev ε) + (δMInvU ε).toEuclideanLin (uPrev ε)
    let wTildeCurr := fun ε : ℝ ↦
      M⁻¹.toEuclideanLin (wCurr ε) + (δMInvCurr ε).toEuclideanLin (wCurr ε)
    let wTildeCurrPrime := fun ε : ℝ ↦
      flAxpySub (wTildePrev ε) αPrev (uTildePrev ε) (δwtp₁ ε) (δwtp₂ ε)
    (fun ε : ℝ ↦ max 0
      (wGap (wTildeCurr ε) (wTildeCurrPrime ε) -
        wTildeGapBoundRepaired ((m : ℝ) * Real.sqrt n) fNorm ‖M⁻¹‖ ‖E‖ ε ‖A‖
          ‖rTildePrev‖ ‖rTildeCurr ε‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  intro rTildeCurr wPrev uPrev wCurr wTildePrev uTildePrev wTildeCurr wTildeCurrPrime
  set R_max : ℝ :=
    ‖rTildePrev‖ + (5 / 4 : ℝ) * ‖rTildePrev‖ + (25 / 16 : ℝ) * |αPrev| * ‖sTildePrev‖
  set C : ℝ := wTildeGapQuadCoeff m n fNorm ‖M⁻¹‖ ‖E‖ * ‖A‖ * R_max
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg
    (wTildeGapQuadCoeff_nonneg m n hf (norm_nonneg M⁻¹) (norm_nonneg E)) (norm_nonneg A))
    (by positivity)
  refine isBigO_mul_sq_of_nonneg_of_le_quarter' (C := C) fun ε hε hεq ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hstep := wTildeGap_repaired_le A M E hm rTildePrev sTildePrev αPrev
    (δr₁ ε) (δr₂ ε) (δwtp₁ ε) (δwtp₂ ε) (δw₁ ε) (ηw₁ ε) (δu₁ ε) (ηu₁ ε) (δw₂ ε) (ηw₂ ε)
    (δMInvPrev ε) (δMInvU ε) (δMInvCurr ε) hf hε hεq (hδr₁ ε hε) (hδr₂ ε hε)
    (hδwtp₁ ε hε) (hδwtp₂ ε hε) (hδw₁ ε hε) (hηw₁ ε hε) (hδu₁ ε hε) (hηu₁ ε hε)
    (hδw₂ ε hε) (hηw₂ ε hε) (hδMPrev ε hε) (hδMU ε hε) (hδMCurr ε hε)
  have hR_le : ‖rTildePrev‖ + ‖rTildeCurr ε‖ ≤ R_max := by
    have := norm_flAxpySub_le_quarter rTildePrev αPrev sTildePrev (δr₁ ε) (δr₂ ε)
      hε hεq (hδr₁ ε hε) (hδr₂ ε hε)
    simp only [R_max]; linarith
  have hquad_le : wTildeGapQuadCoeff m n fNorm ‖M⁻¹‖ ‖E‖ * ‖A‖ *
      (‖rTildePrev‖ + ‖rTildeCurr ε‖) * ε ^ 2 ≤ C * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (mul_nonneg
      (wTildeGapQuadCoeff_nonneg m n hf (norm_nonneg M⁻¹) (norm_nonneg E)) (norm_nonneg A)))
      (sq_nonneg ε)
  linarith

end WTildeErratumAndRepair

/-! ### Non-vacuity witness on `Fin 2` -/

section NonVacuity

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist a non-diagonal `2 × 2` SPD
matrix `A`, a non-identity diagonal preconditioner `M`, nonzero vectors `r̃_{k-1}`, `s̃_{k-1}`,
`α_{k-1} ≠ 0`, `ε > 0`, and bounded rounding errors such that both the `w`-gap and repaired
`w̃`-gap are strictly positive and satisfy `wGap_flStep_le`, `wGap_flStep_le_algBound`, and
`wTildeGap_repaired_le`. -/
theorem exists_wGap_witness_fin_two :
    ∃ (A M E : Matrix (Fin 2) (Fin 2) ℝ)
      (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin 2)) (αPrev fNorm ε : ℝ)
      (δr₁ δr₂ δwp₁ δwp₂ : Fin 2 → ℝ)
      (δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ : Fin 2 → Fin 2 → ℝ)
      (δMInvPrev δMInvU δMInvCurr : Matrix (Fin 2) (Fin 2) ℝ),
      A 0 1 ≠ 0 ∧ M ≠ 1 ∧ 0 ≤ fNorm ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ i, (rowSupport A i).card ≤ 2) ∧
      (∀ i, |δr₁ i| ≤ ε ∧ |δr₂ i| ≤ ε ∧ |δwp₁ i| ≤ ε ∧ |δwp₂ i| ≤ ε) ∧
      (∀ i j, |δw₁ i j| ≤ ε ∧ |ηw₁ i j| ≤ ε ∧ |δu₁ i j| ≤ ε ∧ |ηu₁ i j| ≤ ε ∧
        |δw₂ i j| ≤ ε ∧ |ηw₂ i j| ≤ ε) ∧
      (∀ i j, |δMInvPrev i j| ≤ fNorm * ε * E i j ∧
        |δMInvU i j| ≤ fNorm * ε * E i j ∧ |δMInvCurr i j| ≤ fNorm * ε * E i j) ∧
      let wPrev := flMatVec A rTildePrev δw₁ ηw₁
      let wTildePrev := M⁻¹.toEuclideanLin wPrev + δMInvPrev.toEuclideanLin wPrev
      let uPrev := flMatVec A sTildePrev δu₁ ηu₁
      let uTildePrev := M⁻¹.toEuclideanLin uPrev + δMInvU.toEuclideanLin uPrev
      let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δr₁ δr₂
      let wCurr := flMatVec A rTildeCurr δw₂ ηw₂
      let wCurrPrime := flAxpySub wPrev αPrev uPrev δwp₁ δwp₂
      let wTildeCurr := M⁻¹.toEuclideanLin wCurr + δMInvCurr.toEuclideanLin wCurr
      let wTildeCurrPrime := flAxpySub wTildePrev αPrev uTildePrev δwp₁ δwp₂
      0 < wGap wCurr wCurrPrime ∧
      0 < wGap wTildeCurr wTildeCurrPrime ∧
      wGap wCurr wCurrPrime ≤
        wGapBound ((2 : ℝ) * Real.sqrt 2) ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr‖ +
          wGapQuadCoeff 2 2 * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 ∧
      wGap wCurr wCurrPrime ≤
        wGapAlgBound ((2 : ℝ) * Real.sqrt 2) ε ‖A‖ ‖rTildeCurr‖ ‖rTildePrev‖ αPrev ‖sTildePrev‖ +
          wGapAlgQuadCoeff 2 2 * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖ + |αPrev| * ‖sTildePrev‖) *
            ε ^ 2 ∧
      wGap wTildeCurr wTildeCurrPrime ≤
        wTildeGapBoundRepaired ((2 : ℝ) * Real.sqrt 2) fNorm ‖M⁻¹‖ ‖E‖ ε ‖A‖
          ‖rTildePrev‖ ‖rTildeCurr‖ +
          wTildeGapQuadCoeff 2 2 fNorm ‖M⁻¹‖ ‖E‖ * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) *
            ε ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := 1
  let rTildePrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let sTildePrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let αPrev : ℝ := 1; let fNorm : ℝ := 1; let ε : ℝ := 1 / 8
  let δw₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 8
  let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev 0 0
  let wPrev := flMatVec A rTildePrev 0 0; let uPrev := flMatVec A sTildePrev 0 0
  let wCurr := flMatVec A rTildeCurr δw₂ 0; let wCurrPrime := flAxpySub wPrev αPrev uPrev 0 0
  let wTildePrev := M⁻¹.toEuclideanLin wPrev + (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin wPrev
  let uTildePrev := M⁻¹.toEuclideanLin uPrev + (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin uPrev
  let wTildeCurr := M⁻¹.toEuclideanLin wCurr + (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin wCurr
  let wTildeCurrPrime := flAxpySub wTildePrev αPrev uTildePrev 0 0
  have hm : ∀ i, (rowSupport A i).card ≤ 2 := fun i ↦
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hsupp0 : rowSupport A 0 = Finset.univ := by ext j; fin_cases j <;> simp [A]
  have hrC_eq : rTildeCurr = WithLp.toLp 2 ![1, -1] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [rTildeCurr, rTildePrev, αPrev, sTildePrev]
  have hwC0 : wCurr.ofLp 0 = 9 / 8 := by
    rw [flMatVec_apply]; dsimp only
    have hcard : (rowSupport A 0).card = 2 := by rw [hsupp0, Finset.card_univ, Fintype.card_fin]
    have hlt : ((rowSupport A 0).orderEmbOfFin rfl ⟨0, by omega⟩ : Fin 2) <
        ((rowSupport A 0).orderEmbOfFin rfl ⟨1, by omega⟩ : Fin 2) :=
      ((rowSupport A 0).orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
    have he0 : ((rowSupport A 0).orderEmbOfFin rfl ⟨0, by omega⟩ : Fin 2) = 0 := by omega
    have he1 : ((rowSupport A 0).orderEmbOfFin rfl ⟨1, by omega⟩ : Fin 2) = 1 := by omega
    have hdot : ∀ {c : ℕ} (hc2 : c = 2) (g₁ g₂ g₃ g₄ : Fin c → ℝ) (h0 : 0 < c) (h1 : 1 < c),
        g₁ ⟨0, h0⟩ = 2 → g₁ ⟨1, h1⟩ = 1 → g₂ ⟨0, h0⟩ = 1 → g₂ ⟨1, h1⟩ = -1 →
        g₃ ⟨0, h0⟩ = 1 / 8 → g₃ ⟨1, h1⟩ = 1 / 8 → g₄ ⟨1, h1⟩ = 0 →
        FloatingPoint.flDot g₁ g₂ g₃ g₄ = 9 / 8 := by
      intro c hc2 g₁ g₂ g₃ g₄ h0 h1 ha0 ha1 hb0 hb1 hc0 hc1 hd1; subst hc2
      rw [FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ]
      have hinit : Fin.init (fun k : Fin 2 ↦ g₁ k * g₂ k * (1 + g₃ k)) = fun _ ↦ (9 / 4 : ℝ) := by
        ext i; fin_cases i
        change g₁ ⟨0, h0⟩ * g₂ ⟨0, h0⟩ * (1 + g₃ ⟨0, h0⟩) = 9 / 4; rw [ha0, hb0, hc0]; norm_num
      rw [hinit, FloatingPoint.flSum_one]
      change ((9 / 4 : ℝ) + g₁ ⟨1, h1⟩ * g₂ ⟨1, h1⟩ * (1 + g₃ ⟨1, h1⟩)) * (1 + g₄ ⟨1, h1⟩) = 9 / 8
      rw [ha1, hb1, hc1, hd1]; norm_num
    refine hdot hcard _ _ _ _ (by omega) (by omega) (by rw [he0]; rfl) (by rw [he1]; rfl)
      (by change rTildeCurr.ofLp _ = 1; rw [he0, hrC_eq]; rfl)
      (by change rTildeCurr.ofLp _ = -1; rw [he1, hrC_eq]; rfl) rfl rfl rfl
  have hwCP0 : wCurrPrime.ofLp 0 = 1 := by
    simp only [wCurrPrime, flAxpySub_zero_pert, wPrev, uPrev, flMatVec_zero_pert,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec_apply]
    norm_num [A, rTildePrev, sTildePrev, αPrev, Fin.sum_univ_two]
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 2, 1] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hgap_pos : 0 < wGap wCurr wCurrPrime := by
    rw [wGap_def]; refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hc := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    simp only [PiLp.sub_apply, PiLp.zero_apply] at hc; rw [hwC0, hwCP0] at hc; norm_num at hc
  have hwTC_pos : 0 < wGap wTildeCurr wTildeCurrPrime := by
    rw [wGap_def]; refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hc := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    have hM_mul (v : EuclideanSpace ℝ (Fin 2)) :
        (M⁻¹.toEuclideanLin v).ofLp 0 = (1 / 2 : ℝ) * v.ofLp 0 := by
      rw [hMinv, Matrix.toLpLin_apply]; simp [Matrix.mulVec_diagonal]
    have hdiff0 : (wTildeCurr - wTildeCurrPrime).ofLp 0 = 1 / 16 := by
      have hwP0 : wPrev.ofLp 0 = 2 := by simp [wPrev, A, rTildePrev, Matrix.toLpLin_apply]
      have huP0 : uPrev.ofLp 0 = 1 := by simp [uPrev, A, sTildePrev, Matrix.toLpLin_apply]
      simp only [wTildeCurr, wTildeCurrPrime, flAxpySub_zero_pert, wTildePrev, uTildePrev,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_zero, hM_mul,
        hwC0, hwP0, huP0, αPrev]; norm_num
    simp only [PiLp.zero_apply] at hc; rw [hdiff0] at hc; norm_num at hc
  have hz : ∀ i : Fin 2, |(0 : Fin 2 → ℝ) i| ≤ ε := fun _ ↦ by norm_num [ε]
  have hz2 : ∀ i j : Fin 2, |(0 : Fin 2 → Fin 2 → ℝ) i j| ≤ ε := fun _ _ ↦ by norm_num [ε]
  have hdw2 : ∀ i j : Fin 2, |δw₂ i j| ≤ ε := fun _ _ ↦ by norm_num [δw₂, ε]
  have hM0 : ∀ i j : Fin 2, |(0 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ fNorm * ε * E i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [E, fNorm, ε]
  have hε0 : (0 : ℝ) ≤ ε := by norm_num [ε]
  have hεq : ε ≤ 1 / 4 := by norm_num [ε]
  refine ⟨A, M, E, rTildePrev, sTildePrev, αPrev, fNorm, ε, 0, 0, 0, 0, 0, 0, 0, 0, δw₂, 0,
    0, 0, 0, by norm_num [A], fun hM1 ↦ by simpa [M] using congr_fun (congr_fun hM1 0) 0,
    by norm_num, by norm_num, hεq, hm, fun _ ↦ by norm_num [ε],
    fun _ _ ↦ by norm_num [δw₂, ε], fun i j ↦ ⟨hM0 i j, hM0 i j, hM0 i j⟩,
    hgap_pos, hwTC_pos,
    wGap_flStep_le A hm rTildePrev sTildePrev αPrev 0 0 0 0 0 0 0 0 δw₂ 0
      hε0 hεq hz hz hz hz hz2 hz2 hz2 hz2 hdw2 hz2,
    wGap_flStep_le_algBound A hm rTildePrev sTildePrev αPrev 0 0 0 0 0 0 0 0 δw₂ 0
      hε0 hεq hz hz hz hz hz2 hz2 hz2 hz2 hdw2 hz2,
    wTildeGap_repaired_le A M E hm rTildePrev sTildePrev αPrev 0 0 0 0 0 0 0 0 δw₂ 0
      0 0 0 (by norm_num [fNorm]) hε0 hεq hz hz hz hz hz2 hz2 hz2 hz2 hdw2 hz2 hM0 hM0 hM0⟩

end NonVacuity

end Papers.arxiv_2409_16796
