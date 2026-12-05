module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahia Hadj Ali, Ania Adil, Fazia Bedouhene,
   "Modulating function-based fast convergent observer for the Coupled Tanks system",
   arXiv:2412.18471 (v1), https://arxiv.org/abs/2412.18471. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_18471.CoupledTanks
public import Papers.arxiv_2412_18471.Preliminaries
public import Papers.arxiv_2412_18471.Transformation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexamples for Source Discrepancies in `arXiv:2412.18471v1`

This module formalizes concrete, standing-assumption-compliant counterexamples
under standard Lean axioms for four discrepancies in
`moad.tex` (`arXiv:2412.18471v1`).

## Main declarations

* `erratum_expModulating_three_deriv2_zero` and `erratum_expModulating_three_not_literal`: the
  second derivative of `(1 - exp(-(t - t₀))) ^ 3` vanishes at `t₀ + log 3 > t₀`.
* `literalLemma1GTwo`, `literalLemma1GTwoAlt`, and `erratum_lemma1_fin_two`: for `n = 2` and
  `expModulating 2 0` at `t = 1`, the exact matrix `(T_2(d') + T_2(d) * A_2) * T_2(d)⁻¹` disagrees
  with both literal readings of the claimed first column of `G_2`.
* `erratum_theorem1_blowup`: explicit `Fin 2` nonlinear system and observer satisfying every
  hypothesis of the fast-convergence theorem (including `ϖ > 0`) whose state-estimation error grows
  unboundedly on `[tₐ, ∞)` for every `tₐ > 0`.
* `erratum_theorem1_zeroDrift_kappa`: explicit `Fin 2` zero-drift linear witness (`f = 0, g = 0,
  u = 0`) satisfying every hypothesis at `tₐ = 1` where `‖z 1 - zHat 1‖` strictly exceeds the
  claimed `κ` expression under both operator-norm and squared-operator-norm readings of `τ_{tₐ}`.
* `erratum_coupledTanks_det_at_038013`, `erratum_coupledTanks_det_at_03801`, and
  `erratum_coupledTanks_xi2_sign_mismatch`: determinant threshold below `0.01` at `t = 0.3801` and
  `t = 0.38013`, and second-row output-injection sign mismatch for the coupled-tanks example.

## Source correspondence

* `moad.tex`, Section 2, Definition 2:
  `erratum_expModulating_three_deriv2_zero`, `erratum_expModulating_three_not_literal`, alongside
  `not_exists_isLiteralModulatingFunction_of_three_le` in `Preliminaries`.
* `moad.tex`, Section 3.1, Lemma 1 and Eq. (4):
  `literalLemma1GTwo`, `literalLemma1GTwoAlt`, `erratum_lemma1_fin_two`.
* `moad.tex`, Section 3.2, Theorem 1:
  `erratum_theorem1_blowup`, `erratum_theorem1_zeroDrift_kappa`.
* `moad.tex`, Section 4:
  `erratum_coupledTanks_det_at_038013`, `erratum_coupledTanks_det_at_03801`,
  `erratum_coupledTanks_xi2_sign_mismatch`.
-/

public section

open Filter Set Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2412_18471

/-! ### Helper Identities for `expModulating 2 0` and Symmetric `2 × 2` Matrices -/

section Helpers

private lemma iteratedDerivWithin_expModulating_two_eq {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t =
      iteratedDeriv k (expModulating 2 0) t :=
  _root_.iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    ((contDiff_expModulating 2 0).contDiffAt.of_le le_top) ht

private lemma expModulating_two_deriv_zero (t : ℝ) :
    iteratedDeriv 0 (expModulating 2 0) t = (1 - Real.exp (-t)) ^ 2 := by
  simp [expModulating_apply]

private lemma expModulating_two_deriv_one (t : ℝ) :
    iteratedDeriv 1 (expModulating 2 0) t = 2 * Real.exp (-t) * (1 - Real.exp (-t)) := by
  rw [iteratedDeriv_expModulating_eq_sum 2 1 0 t, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
    rw [show -(2 * t) = (-t) + (-t) by ring, Real.exp_add, sq]
  norm_num [Nat.choose]
  rw [hexp2]
  ring

private lemma expModulating_two_deriv_two (t : ℝ) :
    iteratedDeriv 2 (expModulating 2 0) t = 2 * Real.exp (-t) * (2 * Real.exp (-t) - 1) := by
  rw [iteratedDeriv_expModulating_eq_sum 2 2 0 t, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
    rw [show -(2 * t) = (-t) + (-t) by ring, Real.exp_add, sq]
  norm_num [Nat.choose]
  rw [hexp2]
  ring

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  rw [Real.exp_neg]
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).2 (by linarith)

private lemma modulatingMatrix_two_inv_eq (d : ℕ → ℝ) (hd : d 0 ≠ 0) :
    (modulatingMatrix 2 d)⁻¹ = !![1 / d 0, 0; d 1 / d 0 ^ 2, 1 / d 0] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [modulatingMatrix_two]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp
    ring
  · field_simp

private lemma exists_unit_inner_eq_eigenvalues₀_fin_two {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsHermitian) (k : Fin (Fintype.card (Fin 2))) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ⟪u, B.toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  refine ⟨b k, b.orthonormal.1 k, ?_⟩
  have heig : B.toEuclideanLin (b k) = hB.eigenvalues₀ k • b k :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]

private lemma inner_toEuclideanLin_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, B.toEuclideanLin u⟫_ℝ =
      u 0 * (B 0 0 * u 0 + B 0 1 * u 1) + u 1 * (B 1 0 * u 0 + B 1 1 * u 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma fin_two_vec_ne_zero_iff (x : Fin 2 → ℝ) :
    x ≠ 0 ↔ 0 < x 0 ^ 2 + x 1 ^ 2 := by
  constructor
  · intro hx
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  · intro hpos hx0
    subst hx0
    simp at hpos

end Helpers

/-! ### Erratum 1: Literal Modulating Function Vacuity (`m ≥ 3`) -/

section Erratum1

/-- The second derivative of `expModulating 3 t₀` vanishes at the strict interior point
`t₀ + Real.log 3 > t₀`. -/
theorem erratum_expModulating_three_deriv2_zero (t₀ : ℝ) :
    iteratedDeriv 2 (expModulating 3 t₀) (t₀ + Real.log 3) = 0 := by
  rw [iteratedDeriv_expModulating_eq_sum 3 2 t₀ (t₀ + Real.log 3), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have hexp1 : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hexp2 : Real.exp (-(2 * Real.log 3)) = 1 / 9 := by
    rw [show -(2 * Real.log 3) = (-Real.log 3) + (-Real.log 3) by ring, Real.exp_add, hexp1]
    norm_num
  have hexp3 : Real.exp (-(3 * Real.log 3)) = 1 / 27 := by
    rw [show -(3 * Real.log 3) = -(2 * Real.log 3) + (-Real.log 3) by ring, Real.exp_add, hexp2,
      hexp1]
    norm_num
  norm_num [Nat.choose]
  rw [hexp1, hexp2, hexp3]
  norm_num

/-- Consequently, `expModulating 3 t₀` cannot satisfy `IsLiteralModulatingFunction 3 t₀` for any
bound sequence `M`. -/
theorem erratum_expModulating_three_not_literal (t₀ : ℝ) (M : ℕ → ℝ) :
    ¬ IsLiteralModulatingFunction 3 t₀ (expModulating 3 t₀) M :=
  fun h ↦ not_exists_isLiteralModulatingFunction_of_three_le (le_rfl) t₀
    ⟨expModulating 3 t₀, M, h⟩

end Erratum1

/-! ### Erratum 2: Transformed System Matrix `G_2` -/

section Erratum2

/-- Literal `2 × 2` transformed system matrix `G_2(d)` with first column
`[α^{(3)}_{1,0} d 1 / d 0, (-1)^2 d 2 / d 0]ᵀ`. -/
noncomputable def literalLemma1GTwo (d : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 * d 1 / d 0, 1; (-1 : ℝ) ^ 2 * d 2 / d 0, 0]

/-- Definitional unfolding of `literalLemma1GTwo`. -/
theorem literalLemma1GTwo_def (d : ℕ → ℝ) :
    literalLemma1GTwo d = !![1 * d 1 / d 0, 1; (-1 : ℝ) ^ 2 * d 2 / d 0, 0] := by rfl

/-- Entrywise evaluation of `literalLemma1GTwo`. -/
@[simp, grind =]
theorem literalLemma1GTwo_apply (d : ℕ → ℝ) (r c : Fin 2) :
    literalLemma1GTwo d r c =
      (!![1 * d 1 / d 0, 1; (-1 : ℝ) ^ 2 * d 2 / d 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) r c := by
  rfl

/-- Alternative literal reading of the `2 × 2` transformed system matrix `G_2(d)` replacing the
last row's first-column entry with `α^{(3)}_{2,1} d 2 / d 0 = -2 * d 2 / d 0`. -/
noncomputable def literalLemma1GTwoAlt (d : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 * d 1 / d 0, 1; -2 * d 2 / d 0, 0]

/-- Definitional unfolding of `literalLemma1GTwoAlt`. -/
theorem literalLemma1GTwoAlt_def (d : ℕ → ℝ) :
    literalLemma1GTwoAlt d = !![1 * d 1 / d 0, 1; -2 * d 2 / d 0, 0] := by rfl

/-- Entrywise evaluation of `literalLemma1GTwoAlt`. -/
@[simp, grind =]
theorem literalLemma1GTwoAlt_apply (d : ℕ → ℝ) (r c : Fin 2) :
    literalLemma1GTwoAlt d r c =
      (!![1 * d 1 / d 0, 1; -2 * d 2 / d 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) r c := by
  rfl

/-- For `μ = expModulating 2 0` at `t = 1`, all three derivatives `μ(1)`, `μ'(1)`, and `μ''(1)`
are nonzero, and `(T_2(d') + T_2(d) * A_2) * T_2(d)⁻¹` disagrees with both `literalLemma1GTwo d`
and `literalLemma1GTwoAlt d`. -/
theorem erratum_lemma1_fin_two :
    let μ := expModulating 2 0
    let d : ℕ → ℝ := fun k ↦ iteratedDeriv k μ 1
    μ 1 ≠ 0 ∧ iteratedDeriv 1 μ 1 ≠ 0 ∧ iteratedDeriv 2 μ 1 ≠ 0 ∧
      (modulatingMatrix 2 (fun k ↦ d (k + 1)) + modulatingMatrix 2 d * brunovskyA 2) *
          (modulatingMatrix 2 d)⁻¹ ≠ literalLemma1GTwo d ∧
      (modulatingMatrix 2 (fun k ↦ d (k + 1)) + modulatingMatrix 2 d * brunovskyA 2) *
          (modulatingMatrix 2 d)⁻¹ ≠ literalLemma1GTwoAlt d := by
  dsimp only
  set μ := expModulating 2 0
  set d : ℕ → ℝ := fun k ↦ iteratedDeriv k μ 1
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
  have hexp_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := exp_neg_one_lt_half
  have hd0 : μ 1 ≠ 0 := expModulating_ne_zero_of_gt 2 (by norm_num)
  have hd0' : d 0 ≠ 0 := by simpa [d, iteratedDeriv_zero] using hd0
  have hd1_val : iteratedDeriv 1 μ 1 = 2 * Real.exp (-1) * (1 - Real.exp (-1)) :=
    expModulating_two_deriv_one 1
  have hd1 : iteratedDeriv 1 μ 1 ≠ 0 := by
    rw [hd1_val]
    nlinarith
  have hd2_val : iteratedDeriv 2 μ 1 = 2 * Real.exp (-1) * (2 * Real.exp (-1) - 1) :=
    expModulating_two_deriv_two 1
  have hd2 : iteratedDeriv 2 μ 1 ≠ 0 := by
    rw [hd2_val]
    nlinarith
  have hG :
      (modulatingMatrix 2 (fun k ↦ d (k + 1)) + modulatingMatrix 2 d * brunovskyA 2) *
          (modulatingMatrix 2 d)⁻¹ = modulatingG 2 d := by
    rw [brunovskyA_def]
    exact lemma1_modulatingG_eq (by omega : 1 ≤ 2) d hd0'
  have h00 : modulatingG 2 d 0 0 = 2 * d 1 / d 0 := by
    simp [modulatingG_apply, modulatingBAlpha_apply, TauCeti.superdiagonalShift_apply]
  have hne1 : modulatingG 2 d ≠ literalLemma1GTwo d := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    rw [h00, literalLemma1GTwo_apply] at h0
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at h0
    have hd1' : d 1 ≠ 0 := hd1
    rw [one_mul, mul_div_assoc] at h0
    have : d 1 / d 0 = 0 := by linarith
    exact hd1' ((div_eq_zero_iff.mp this).resolve_right hd0')
  have hne2 : modulatingG 2 d ≠ literalLemma1GTwoAlt d := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    rw [h00, literalLemma1GTwoAlt_apply] at h0
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at h0
    have hd1' : d 1 ≠ 0 := hd1
    rw [one_mul, mul_div_assoc] at h0
    have : d 1 / d 0 = 0 := by linarith
    exact hd1' ((div_eq_zero_iff.mp this).resolve_right hd0')
  refine ⟨hd0, hd1, hd2, ?_, ?_⟩
  · rwa [hG]
  · rwa [hG]

end Erratum2

/-! ### Erratum 3: Fast-Convergent Observer Convergence Discrepancies -/

section Erratum3a

private noncomputable def blowupF (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (663 / 1250 : ℝ) * z 0

private noncomputable def blowupK : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 2; 1 / 2]

private noncomputable def blowupP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 1000, -1 / 1000; -1 / 1000, 5 / 1000]

private noncomputable def blowupQ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 / 1000, 0; 0, 2 / 1000]

private noncomputable def blowupXiHat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(50 / 77 : ℝ) * (Real.exp (t / 50) - Real.exp (-38 * t / 25)),
      (50 / 77 : ℝ) * ((38 / 25 : ℝ) * Real.exp (t / 50) + (1 / 50 : ℝ) * Real.exp (-38 * t / 25))]

private lemma blowupP_posDef : blowupP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [blowupP]
  · have hpos := (fin_two_vec_ne_zero_iff x).1 hx
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, blowupP, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hx1 : x 1 = 0
    · rw [hx1] at hpos ⊢
      nlinarith
    · have hx1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (x 0 - x 1)]

private lemma blowupQ_posDef : blowupQ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [blowupQ]
  · have hpos := (fin_two_vec_ne_zero_iff x).1 hx
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, blowupQ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith

private lemma blowup_lyapunov :
    (brunovskyA 2 - blowupK * brunovskyC 2)ᵀ * blowupP +
      blowupP * (brunovskyA 2 - blowupK * brunovskyC 2) = -blowupQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.neg_apply, Fin.sum_univ_two, Fin.sum_univ_one, blowupK, blowupP, blowupQ,
      brunovskyA_apply, brunovskyC_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    norm_num

private lemma blowup_varpi_pos (hP : blowupP.PosDef) (hQ : blowupQ.PosDef) :
    let lamMaxP := hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMinQ := hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    0 < lamMinQ / lamMaxP -
      expModulatingTightBound 2 0 * lamMaxP *
        (1 + (1 / 10 : ℝ) ^ 2 + ((663 / 1250 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2) / lamMaxP) := by
  dsimp only
  set lamMaxP := hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMinQ := hQ.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hP_le_tr : lamMaxP ≤ blowupP.trace := hP.posSemidef.eigenvalues₀_zero_le_trace
  have hP_tr : blowupP.trace = 6 / 1000 := by
    simp [blowupP, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hP_le : lamMaxP ≤ 6 / 1000 := hP_tr ▸ hP_le_tr
  have hP_ge : (1 / 1000 : ℝ) ≤ lamMaxP := by
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hup := hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
    have hinner : ⟪e₀, blowupP.toEuclideanLin e₀⟫_ℝ = 1 / 1000 := by
      rw [inner_toEuclideanLin_fin_two]
      simp [e₀, blowupP]
    rw [hinner, he₀, one_pow, mul_one] at hup
    exact hup
  have hP_pos : 0 < lamMaxP := by linarith
  have hQ_ge : (2 / 1000 : ℝ) ≤ lamMinQ := by
    obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_eigenvalues₀_fin_two hQ.isHermitian
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hsq
    dsimp only [lamMinQ]
    rw [← hu_eq, inner_toEuclideanLin_fin_two]
    simp only [blowupQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hM0 : expModulatingTightBound 2 0 = 1 := by simp [expModulatingTightBound_apply]
  rw [hM0, one_mul]
  have hcancel :
      lamMaxP * (1 + (1 / 10 : ℝ) ^ 2 + ((663 / 1250 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2) / lamMaxP) =
        lamMaxP * (1 + (1 / 10 : ℝ) ^ 2) + ((663 / 1250 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2) := by
    field_simp [hP_pos.ne']
  rw [hcancel]
  have hdiv : (1 / 3 : ℝ) ≤ lamMinQ / lamMaxP := by
    rw [le_div_iff₀ hP_pos]
    nlinarith
  nlinarith

private lemma blowup_xiHat_hasDerivAt (t : ℝ) (ht : 0 ≤ t) :
    let μ := expModulating 2 0
    let yHat : ℝ → ℝ := fun s ↦ (blowupXiHat s).ofLp 0 / μ s
    let zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      WithLp.toLp 2 ((modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) s))⁻¹ *ᵥ
        (blowupXiHat s).ofLp)
    HasDerivAt (fun s ↦ (blowupXiHat s).ofLp)
      (brunovskyA 2 *ᵥ (blowupXiHat t).ofLp +
        outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t •
          modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
        brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (blowupF (zHat t) + (0 : ℝ) * 0)) +
        blowupK *ᵥ (fun _ ↦ μ t * (outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t - yHat t))) t := by
  dsimp only
  set μ := expModulating 2 0
  set yHat : ℝ → ℝ := fun s ↦ (blowupXiHat s).ofLp 0 / μ s
  set zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    WithLp.toLp 2 ((modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) s))⁻¹ *ᵥ
      (blowupXiHat s).ofLp)
  have h_prod : μ t * blowupF (zHat t) = (663 / 1250 : ℝ) * (blowupXiHat t).ofLp 0 := by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have hμ0 : μ 0 = 0 := by simp [μ, expModulating_apply]
      have hξ0 : (blowupXiHat 0).ofLp 0 = 0 := by simp [blowupXiHat]
      rw [hμ0, hξ0, zero_mul, mul_zero]
    · have hμpos : 0 < μ t := expModulating_pos_of_gt 2 htpos
      have hd0 : iteratedDerivWithin 0 μ (Set.Ici 0) t ≠ 0 := by
        rw [iteratedDerivWithin_zero]
        exact hμpos.ne'
      have hz0 : zHat t 0 = (blowupXiHat t).ofLp 0 / μ t := by
        dsimp [zHat]
        rw [modulatingMatrix_two_inv_eq _ hd0]
        simp [iteratedDerivWithin_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul,
          mul_comm]
      dsimp [blowupF]
      rw [hz0]
      field_simp [hμpos.ne']
  have h_yHat : μ t * (0 - yHat t) = -(blowupXiHat t).ofLp 0 := by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have hμ0 : μ 0 = 0 := by simp [μ, expModulating_apply]
      have hξ0 : (blowupXiHat 0).ofLp 0 = 0 := by simp [blowupXiHat]
      rw [hμ0, hξ0, zero_mul, neg_zero]
    · have hμpos : 0 < μ t := expModulating_pos_of_gt 2 htpos
      dsimp [yHat]
      rw [zero_sub, mul_neg, mul_div_cancel₀ _ hμpos.ne']
  have he1 : HasDerivAt (fun s ↦ Real.exp (s / 50)) ((1 / 50 : ℝ) * Real.exp (t / 50)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s / 50) (1 / 50) t := (hasDerivAt_id t).div_const 50
    exact (hlin.exp).congr_deriv (by ring)
  have he2 :
      HasDerivAt (fun s ↦ Real.exp (-38 * s / 25))
        ((-38 / 25 : ℝ) * Real.exp (-38 * t / 25)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -38 * s / 25) (-38 / 25) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -38 * s) (-38) t := by
        simpa using (hasDerivAt_id t).const_mul (-38 : ℝ)
      exact (h1.div_const 25).congr_deriv (by ring)
    exact (hlin.exp).congr_deriv (by ring)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> dsimp only
  · have hcomp0 :
        HasDerivAt
          (fun s ↦ (50 / 77 : ℝ) * (Real.exp (s / 50) - Real.exp (-38 * s / 25)))
          ((50 / 77 : ℝ) *
            ((1 / 50 : ℝ) * Real.exp (t / 50) - (-38 / 25 : ℝ) * Real.exp (-38 * t / 25))) t :=
      (he1.sub he2).const_mul (50 / 77 : ℝ)
    have hrhs0 :
        (brunovskyA 2 *ᵥ (blowupXiHat t).ofLp +
            outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t •
              modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
            brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (blowupF (zHat t) + 0 * 0)) +
            blowupK *ᵥ (fun _ ↦ μ t * (outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t - yHat t))) 0 =
          (50 / 77 : ℝ) *
            ((1 / 50 : ℝ) * Real.exp (t / 50) - (-38 / 25 : ℝ) * Real.exp (-38 * t / 25)) := by
      have hout : outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t = 0 := by simp [outputOf_apply]
      rw [hout, zero_smul, add_zero, mul_zero, add_zero, h_prod, h_yHat, Pi.add_apply,
        Pi.add_apply, brunovskyA_mulVec_apply, brunovskyB0_mulVec_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, blowupK, Matrix.of_apply,
        Matrix.cons_val_zero]
      dsimp [blowupXiHat]
      norm_num
      ring
    exact hrhs0 ▸ hcomp0
  · have hcomp1 :
        HasDerivAt
          (fun s ↦ (50 / 77 : ℝ) *
            ((38 / 25 : ℝ) * Real.exp (s / 50) + (1 / 50 : ℝ) * Real.exp (-38 * s / 25)))
          ((50 / 77 : ℝ) *
            ((38 / 25 : ℝ) * ((1 / 50 : ℝ) * Real.exp (t / 50)) +
              (1 / 50 : ℝ) * ((-38 / 25 : ℝ) * Real.exp (-38 * t / 25)))) t :=
      ((he1.const_mul (38 / 25 : ℝ)).add (he2.const_mul (1 / 50 : ℝ))).const_mul (50 / 77 : ℝ)
    have hrhs1 :
        (brunovskyA 2 *ᵥ (blowupXiHat t).ofLp +
            outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t •
              modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
            brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (blowupF (zHat t) + 0 * 0)) +
            blowupK *ᵥ (fun _ ↦ μ t * (outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t - yHat t))) 1 =
          (50 / 77 : ℝ) *
            ((38 / 25 : ℝ) * ((1 / 50 : ℝ) * Real.exp (t / 50)) +
              (1 / 50 : ℝ) * ((-38 / 25 : ℝ) * Real.exp (-38 * t / 25))) := by
      have hout : outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t = 0 := by simp [outputOf_apply]
      rw [hout, zero_smul, add_zero, mul_zero, add_zero, h_prod, h_yHat, Pi.add_apply,
        Pi.add_apply, brunovskyA_mulVec_apply, brunovskyB0_mulVec_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, blowupK, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp [blowupXiHat]
      norm_num
      ring
    exact hrhs1 ▸ hcomp1

/-- **Exponential blowup counterexample**: there exist a `Fin 2` nonlinear system, affine-Lipschitz
bounds, bounded input, second-order modulating function `expModulating 2 0`, gain `K`, symmetric
positive-definite Lyapunov matrices `P, Q`, trajectory `z`, and observer trajectory `ξHat`
satisfying every hypothesis (including `ϖ > 0`), yet for every activation time `tₐ > 0` and every
bound `κ`, there exists `t ≥ tₐ` with `κ < ‖z t - zHat t‖`. -/
theorem erratum_theorem1_blowup :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → ℝ) (μ : ℝ → ℝ) (M : ℕ → ℝ)
      (γf δf γg δg Mu : ℝ) (K : Matrix (Fin 2) (Fin 1) ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ)
      (z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) (hP : P.PosDef) (hQ : Q.PosDef),
      Matrix.IsObservable (brunovskyA 2) (brunovskyC 2) ∧
      IsAffineLipschitzBound f γf δf ∧
      IsAffineLipschitzBound g γg δg ∧
      IsBoundedInputFrom 0 u Mu ∧
      IsModulatingFunction 2 0 μ M ∧
      (brunovskyA 2 - K * brunovskyC 2)ᵀ * P + P * (brunovskyA 2 - K * brunovskyC 2) = -Q ∧
      (∀ t > 0, IsUnit (modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t))) ∧
      0 < hQ.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
          hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        M 0 * hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          (1 + Mu ^ 2 + (γf ^ 2 + γg ^ 2) / hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ∧
      IsBrunovskySystemTrajectory 2 0 f g u z ∧
      (ξHat 0).ofLp 0 = 0 ∧
      ξHat 0 ≠ WithLp.toLp 2
        (modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) 0) *ᵥ (z 0).ofLp) ∧
      (∀ t ≥ 0, (ξHat t).ofLp 0 = μ t * ((ξHat t).ofLp 0 / μ t)) ∧
      (∀ t ≥ 0,
        let yHat : ℝ → ℝ := fun s ↦ (ξHat s).ofLp 0 / μ s
        let zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
          WithLp.toLp 2
            ((modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) s))⁻¹ *ᵥ
              (ξHat s).ofLp)
        HasDerivAt (fun s ↦ (ξHat s).ofLp)
          (brunovskyA 2 *ᵥ (ξHat t).ofLp +
            outputOf z t • modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
            brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (f (zHat t) + g (zHat t) * u t)) +
            K *ᵥ (fun _ ↦ μ t * (outputOf z t - yHat t))) t) ∧
      (∀ tₐ > (0 : ℝ), ∀ κ : ℝ, ∃ t ≥ tₐ,
        let zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
          WithLp.toLp 2
            ((modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) s))⁻¹ *ᵥ
              (ξHat s).ofLp)
        κ < ‖z t - zHat t‖) := by
  refine ⟨blowupF, 0, 0, expModulating 2 0, expModulatingTightBound 2, 663 / 1250, 1 / 100,
    1 / 100, 1 / 100, 1 / 10, blowupK, blowupP, blowupQ, 0, blowupXiHat, blowupP_posDef,
    blowupQ_posDef, isObservable_brunovsky 2, ?_, ?_, ?_, ?_, blowup_lyapunov, ?_,
    blowup_varpi_pos blowupP_posDef blowupQ_posDef, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    have hnorm : (z₁ 0 - z₂ 0) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [sq_nonneg]
    dsimp [blowupF]
    have hsub : ((663 / 1250 : ℝ) * z₁ 0 - (663 / 1250 : ℝ) * z₂ 0) ^ 2 =
        (663 / 1250 : ℝ) ^ 2 * (z₁ 0 - z₂ 0) ^ 2 := by ring
    rw [hsub]
    nlinarith
  · refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    simp only [Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · refine ⟨by norm_num, fun t _ ↦ ?_⟩
    simp only [Pi.zero_apply, abs_zero]
    norm_num
  · exact isModulatingFunction_expModulating_tight (by omega : 1 ≤ 2) 0
  · intro t ht
    rw [isUnit_modulatingMatrix_iff (by omega : 1 ≤ 2)]
    rw [iteratedDerivWithin_zero]
    exact expModulating_ne_zero_of_gt 2 ht
  · intro t _
    simp only [Pi.zero_apply]
    have hrhs : brunovskyA 2 *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp +
        psiVec 2 blowupF 0 0 0 = 0 := by
      ext i
      fin_cases i <;> simp [blowupF, psiVec_apply]
    rw [hrhs]
    exact hasDerivAt_const t (0 : Fin 2 → ℝ)
  · simp [blowupXiHat]
  · intro h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp [blowupXiHat] at h1
    norm_num at h1
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp [blowupXiHat, expModulating_apply]
    · have hμne : expModulating 2 0 t ≠ 0 := expModulating_ne_zero_of_gt 2 htpos
      field_simp [hμne]
  · intro t ht
    simpa using blowup_xiHat_hasDerivAt t ht
  · intro tₐ htₐ κ
    set t : ℝ := max tₐ (77 * (max κ 0 + 1))
    have ht_ge_ta : tₐ ≤ t := le_max_left _ _
    have ht_ge_rhs : 77 * (max κ 0 + 1) ≤ t := le_max_right _ _
    have ht_pos : 0 < t := lt_of_lt_of_le htₐ ht_ge_ta
    refine ⟨t, ht_ge_ta, ?_⟩
    have hμ_pos : 0 < expModulating 2 0 t := expModulating_pos_of_gt 2 ht_pos
    have hμ_le : expModulating 2 0 t ≤ 1 := expModulating_le_one 2 ht_pos.le
    have hd0 : iteratedDerivWithin 0 (expModulating 2 0) (Set.Ici 0) t ≠ 0 := by
      rw [iteratedDerivWithin_zero]
      exact hμ_pos.ne'
    have hcomp0 :
        ((modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t))⁻¹ *ᵥ
            (blowupXiHat t).ofLp) 0 =
          (blowupXiHat t).ofLp 0 / expModulating 2 0 t := by
      rw [modulatingMatrix_two_inv_eq _ hd0]
      simp [iteratedDerivWithin_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul,
        mul_comm]
    have hnorm_ge :
        |(blowupXiHat t).ofLp 0 / expModulating 2 0 t| ≤
          ‖(0 : EuclideanSpace ℝ (Fin 2)) -
            WithLp.toLp 2
              ((modulatingMatrix 2
                (fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t))⁻¹ *ᵥ
                (blowupXiHat t).ofLp)‖ := by
      rw [zero_sub, norm_neg]
      have hcoord := PiLp.norm_apply_le
        (WithLp.toLp 2
          ((modulatingMatrix 2
            (fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t))⁻¹ *ᵥ
            (blowupXiHat t).ofLp)) 0
      rwa [WithLp.ofLp_toLp, hcomp0, Real.norm_eq_abs] at hcoord
    have hexp_lo : 1 + t / 50 ≤ Real.exp (t / 50) := by linarith [Real.add_one_le_exp (t / 50)]
    have hexp_hi : Real.exp (-38 * t / 25) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hxi_lo : t / 77 ≤ (blowupXiHat t).ofLp 0 := by
      dsimp [blowupXiHat]
      nlinarith
    have hxi_nonneg : 0 ≤ (blowupXiHat t).ofLp 0 := by linarith
    have hdiv_ge : (blowupXiHat t).ofLp 0 ≤ (blowupXiHat t).ofLp 0 / expModulating 2 0 t :=
      le_div_self hxi_nonneg hμ_pos hμ_le
    have habs_ge : t / 77 ≤ |(blowupXiHat t).ofLp 0 / expModulating 2 0 t| :=
      le_trans (le_trans hxi_lo hdiv_ge) (le_abs_self _)
    have hκ_lt : κ < t / 77 := by
      have hmax : κ ≤ max κ 0 := le_max_left κ 0
      linarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hκ_lt habs_ge) hnorm_ge

end Erratum3a

section Erratum3b

private noncomputable def zdK : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1]

private noncomputable def zdP : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 10, -1 / 20; -1 / 20, 1 / 10]

private noncomputable def zdQ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 10, -1 / 10; -1 / 10, 1 / 10]

private noncomputable def zdXiHat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 / 10000 : ℝ) * t * Real.exp (-t),
    -(1 / 10000 : ℝ) * (1 + t) * Real.exp (-t)]

private lemma zdP_posDef : zdP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [zdP]
  · have hpos := (fin_two_vec_ne_zero_iff x).1 hx
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, zdP, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1)]

private lemma zdQ_posDef : zdQ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [zdQ]
  · have hpos := (fin_two_vec_ne_zero_iff x).1 hx
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, zdQ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hx0 : x 0 = 0
    · rw [hx0] at hpos ⊢
      nlinarith
    · have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith [sq_nonneg (x 0 - x 1)]

private lemma zd_lyapunov :
    (brunovskyA 2 - zdK * brunovskyC 2)ᵀ * zdP + zdP * (brunovskyA 2 - zdK * brunovskyC 2) =
      -zdQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.neg_apply, Fin.sum_univ_two, Fin.sum_univ_one, zdK, zdP, zdQ, brunovskyA_apply,
      brunovskyC_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma zdP_eigenvalue_bounds (hP : zdP.PosDef) :
    let lamMinP := hP.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let lamMaxP := hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    (1 / 20 : ℝ) ≤ lamMinP ∧ lamMaxP ≤ (3 / 20 : ℝ) := by
  dsimp only
  constructor
  · obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_eigenvalues₀_fin_two hP.isHermitian
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hsq
    rw [← hu_eq, inner_toEuclideanLin_fin_two]
    simp only [zdP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u 0 - u 1)]
  · obtain ⟨u, hu_norm, hu_eq⟩ :=
      exists_unit_inner_eq_eigenvalues₀_fin_two hP.isHermitian ⟨0, Fintype.card_pos⟩
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hsq
    rw [← hu_eq, inner_toEuclideanLin_fin_two]
    simp only [zdP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u 0 + u 1)]

private lemma zdQ_lambdaMin_ge (hQ : zdQ.PosDef) :
    (1 / 20 : ℝ) ≤ hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_eigenvalues₀_fin_two hQ.isHermitian
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
  have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hsq
  rw [← hu_eq, inner_toEuclideanLin_fin_two]
  simp only [zdQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (2 * u 0 - u 1), sq_nonneg (u 0)]

private lemma zd_varpi_bounds (hP : zdP.PosDef) (hQ : zdQ.PosDef) :
    let lamMaxP := hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMinQ := hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let ϖ := lamMinQ / lamMaxP -
      expModulatingTightBound 2 0 * lamMaxP *
        (1 + (1 / 100 : ℝ) ^ 2 + ((1 / 100 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2) / lamMaxP)
    (1 / 6 : ℝ) < ϖ := by
  dsimp only
  obtain ⟨hPmin, hPmax⟩ := zdP_eigenvalue_bounds hP
  have hQmin : (1 / 20 : ℝ) ≤ hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    zdQ_lambdaMin_ge hQ
  have hPmax_ge : (1 / 20 : ℝ) ≤ hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hPmin.trans (hP.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
  have hPmax_pos : 0 < hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by linarith
  have hM0 : expModulatingTightBound 2 0 = 1 := by simp [expModulatingTightBound_apply]
  rw [hM0, one_mul]
  have hcancel :
      hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          (1 + (1 / 100 : ℝ) ^ 2 + ((1 / 100 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2) /
            hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) =
        hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (1 + (1 / 100 : ℝ) ^ 2) +
          ((1 / 100 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2) := by
    field_simp [hPmax_pos.ne']
  rw [hcancel]
  have hdiv : (1 / 3 : ℝ) ≤ hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [le_div_iff₀ hPmax_pos]
    nlinarith
  linarith

private lemma zd_Tinv_norm_le {t : ℝ} (ht : 1 ≤ t) :
    ‖(modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t))⁻¹‖ ≤
      12 := by
  set d : ℕ → ℝ := fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t
  have ht0 : 0 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
  have hexp_lt_half : Real.exp (-t) < 1 / 2 := lt_of_le_of_lt hexp_le exp_neg_one_lt_half
  have hd0_eq : d 0 = (1 - Real.exp (-t)) ^ 2 := by
    simp only [d, iteratedDerivWithin_zero, expModulating_apply, sub_zero]
  have hd1_eq : d 1 = 2 * Real.exp (-t) * (1 - Real.exp (-t)) := by
    dsimp [d]
    rw [iteratedDerivWithin_expModulating_two_eq ht0, expModulating_two_deriv_one]
  have hd0_gt : (1 / 4 : ℝ) < d 0 := by
    rw [hd0_eq]
    nlinarith
  have hd0_ne : d 0 ≠ 0 := by linarith
  have hd1_nonneg : 0 ≤ d 1 := by
    rw [hd1_eq]
    nlinarith
  have hd1_le : d 1 ≤ 1 / 2 := by
    rw [hd1_eq]
    nlinarith [sq_nonneg (Real.exp (-t) - 1 / 2)]
  have hinv_d0 : 1 / d 0 ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hinv_d0_nn : 0 ≤ 1 / d 0 := by positivity
  have hsub_le : d 1 / d 0 ^ 2 ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    have hd0sq : (1 / 16 : ℝ) ≤ d 0 ^ 2 := by nlinarith
    nlinarith
  have hsub_nn : 0 ≤ d 1 / d 0 ^ 2 := by positivity
  have hinv_sq : (1 / d 0) ^ 2 ≤ 16 := by nlinarith
  have hsub_sq : (d 1 / d 0 ^ 2) ^ 2 ≤ 64 := by nlinarith
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hc0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹ x) 0 = (1 / d 0) * x 0 := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, modulatingMatrix_two_inv_eq d hd0_ne]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹ x) 1 =
      (d 1 / d 0 ^ 2) * x 0 + (1 / d 0) * x 1 := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, modulatingMatrix_two_inv_eq d hd0_ne]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hc0, hc1]
  have h0_sq : ((1 / d 0) * x 0) ^ 2 ≤ 16 * x 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg (x 0))
  have h1_sq : ((d 1 / d 0 ^ 2) * x 0 + (1 / d 0) * x 1) ^ 2 ≤
      2 * (64 * x 0 ^ 2 + 16 * x 1 ^ 2) := by
    have hxy : ((d 1 / d 0 ^ 2) * x 0 + (1 / d 0) * x 1) ^ 2 ≤
        2 * (((d 1 / d 0 ^ 2) * x 0) ^ 2 + ((1 / d 0) * x 1) ^ 2) := by
      nlinarith [sq_nonneg ((d 1 / d 0 ^ 2) * x 0 - (1 / d 0) * x 1)]
    have ha : ((d 1 / d 0 ^ 2) * x 0) ^ 2 ≤ 64 * x 0 ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsub_sq (sq_nonneg (x 0))
    have hb : ((1 / d 0) * x 1) ^ 2 ≤ 16 * x 1 ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg (x 1))
    linarith
  nlinarith [sq_nonneg (x 1)]

private lemma zd_Tinv_norm_ge_one {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ ‖(modulatingMatrix 2
      (fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t))⁻¹‖ := by
  set d : ℕ → ℝ := fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t
  have htpos : 0 < t := by linarith
  have hμpos : 0 < expModulating 2 0 t := expModulating_pos_of_gt 2 htpos
  have hμle : expModulating 2 0 t ≤ 1 := expModulating_le_one 2 htpos.le
  have hd0_eq : d 0 = expModulating 2 0 t := by
    simp only [d, iteratedDerivWithin_zero]
  have hd0_ne : d 0 ≠ 0 := by rw [hd0_eq]; exact hμpos.ne'
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹).le_opNorm e₀
  rw [he₀, mul_one] at hle
  have hc0 : 1 / d 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹ e₀‖ := by
    have hcoord := PiLp.norm_apply_le
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹ e₀) 0
    have hval : (Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹ e₀) 0 = 1 / d 0 := by
      rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
        modulatingMatrix_two_inv_eq d hd0_ne]
      simp [e₀, Matrix.mulVec, dotProduct]
    rw [hval, Real.norm_eq_abs, abs_of_pos (by rw [hd0_eq]; positivity)] at hcoord
    exact hcoord
  have hinv_ge : 1 ≤ 1 / d 0 := by
    rw [hd0_eq]
    exact one_le_one_div hμpos hμle
  exact le_trans hinv_ge (le_trans hc0 hle)

private lemma zd_xiHat_hasDerivAt (t : ℝ) (ht : 0 ≤ t) :
    let μ := expModulating 2 0
    let yHat : ℝ → ℝ := fun s ↦ (zdXiHat s).ofLp 0 / μ s
    let zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      WithLp.toLp 2 ((modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) s))⁻¹ *ᵥ
        (zdXiHat s).ofLp)
    HasDerivAt (fun s ↦ (zdXiHat s).ofLp)
      (brunovskyA 2 *ᵥ (zdXiHat t).ofLp +
        outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t •
          modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
        brunovskyB0 2 *ᵥ (fun _ ↦ μ t * ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) (zHat t) + 0 * 0)) +
        zdK *ᵥ (fun _ ↦ μ t * (outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t - yHat t))) t := by
  dsimp only
  set μ := expModulating 2 0
  set yHat : ℝ → ℝ := fun s ↦ (zdXiHat s).ofLp 0 / μ s
  have h_yHat : μ t * (0 - yHat t) = -(zdXiHat t).ofLp 0 := by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have hμ0 : μ 0 = 0 := by simp [μ, expModulating_apply]
      have hξ0 : (zdXiHat 0).ofLp 0 = 0 := by simp [zdXiHat]
      rw [hμ0, hξ0, zero_mul, neg_zero]
    · have hμpos : 0 < μ t := expModulating_pos_of_gt 2 htpos
      dsimp [yHat]
      rw [zero_sub, mul_neg, mul_div_cancel₀ _ hμpos.ne']
  have he : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> dsimp only
  · have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 10000 : ℝ) * s) (-(1 / 10000 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 / 10000 : ℝ))
    have hcomp0 :
        HasDerivAt (fun s ↦ -(1 / 10000 : ℝ) * s * Real.exp (-s))
          ((-(1 / 10000 : ℝ)) * Real.exp (-t) +
            (-(1 / 10000 : ℝ) * t) * (-Real.exp (-t))) t :=
      hlin.mul he
    have hrhs0 :
        (brunovskyA 2 *ᵥ (zdXiHat t).ofLp +
            outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t •
              modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
            brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (0 + 0 * 0)) +
            zdK *ᵥ (fun _ ↦ μ t * (outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t - yHat t))) 0 =
          (-(1 / 10000 : ℝ)) * Real.exp (-t) + (-(1 / 10000 : ℝ) * t) * (-Real.exp (-t)) := by
      have hout : outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t = 0 := by simp [outputOf_apply]
      have hb0 : brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (0 + (0 : ℝ) * 0)) = 0 := by
        ext j
        simp [Matrix.mulVec]
      rw [hout, zero_smul, add_zero, hb0, add_zero, h_yHat, Pi.add_apply, brunovskyA_mulVec_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, zdK, Matrix.of_apply,
        Matrix.cons_val_zero]
      dsimp [zdXiHat]
      norm_num
      ring
    exact hrhs0 ▸ hcomp0
  · have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 10000 : ℝ) * (1 + s)) (-(1 / 10000 : ℝ)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul (-(1 / 10000 : ℝ))
    have hcomp1 :
        HasDerivAt (fun s ↦ -(1 / 10000 : ℝ) * (1 + s) * Real.exp (-s))
          ((-(1 / 10000 : ℝ)) * Real.exp (-t) +
            (-(1 / 10000 : ℝ) * (1 + t)) * (-Real.exp (-t))) t :=
      hlin.mul he
    have hrhs1 :
        (brunovskyA 2 *ᵥ (zdXiHat t).ofLp +
            outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t •
              modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
            brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (0 + 0 * 0)) +
            zdK *ᵥ (fun _ ↦ μ t * (outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t - yHat t))) 1 =
          (-(1 / 10000 : ℝ)) * Real.exp (-t) +
            (-(1 / 10000 : ℝ) * (1 + t)) * (-Real.exp (-t)) := by
      have hout : outputOf (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t = 0 := by simp [outputOf_apply]
      have hb0 : brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (0 + (0 : ℝ) * 0)) = 0 := by
        ext j
        simp [Matrix.mulVec]
      rw [hout, zero_smul, add_zero, hb0, add_zero, h_yHat, Pi.add_apply, brunovskyA_mulVec_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, zdK, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp [zdXiHat]
      norm_num
      ring
    exact hrhs1 ▸ hcomp1

/-- **Zero-drift `κ` formula mismatch counterexample**: even for `f = 0`, `g = 0`, `u = 0` at
`tₐ = 1`, there exist a `Fin 2` observer satisfying all hypotheses with `ϖ > 0` such that the
actual error `‖z 1 - zHat 1‖` strictly exceeds the claimed `κ` expression under both
`τ_{tₐ} = sup_{t ≥ tₐ} ‖T_2⁻¹(μ(t))‖` and `τ_{tₐ} = sup_{t ≥ tₐ} ‖T_2⁻¹(μ(t))‖ ^ 2`. -/
theorem erratum_theorem1_zeroDrift_kappa :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → ℝ) (μ : ℝ → ℝ) (M : ℕ → ℝ)
      (γf δf γg δg Mu : ℝ) (K : Matrix (Fin 2) (Fin 1) ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ)
      (z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) (hP : P.PosDef) (hQ : Q.PosDef),
      f = 0 ∧ g = 0 ∧ u = 0 ∧
      Matrix.IsObservable (brunovskyA 2) (brunovskyC 2) ∧
      IsAffineLipschitzBound f γf δf ∧
      IsAffineLipschitzBound g γg δg ∧
      IsBoundedInputFrom 0 u Mu ∧
      IsModulatingFunction 2 0 μ M ∧
      (brunovskyA 2 - K * brunovskyC 2)ᵀ * P + P * (brunovskyA 2 - K * brunovskyC 2) = -Q ∧
      (∀ t ≥ (1 : ℝ), IsUnit (modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t))) ∧
      let lamMinP := hP.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let lamMaxP := hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
      let lamMinQ := hQ.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let ϖ := lamMinQ / lamMaxP -
        M 0 * lamMaxP * (1 + Mu ^ 2 + (γf ^ 2 + γg ^ 2) / lamMaxP)
      let Tinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
        (modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t))⁻¹
      let tauLin := sSup {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖}
      let tauSq := sSup {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖ ^ 2}
      let kappaLin := tauLin * (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-ϖ * (1 - 0)) +
        tauLin * (M 0 * (δf ^ 2 + δg ^ 2) / (ϖ * lamMinP)) * (1 - Real.exp (-ϖ * (1 - 0)))
      let kappaSq := tauSq * (lamMaxP / lamMinP) * ‖ξHat 0‖ ^ 2 * Real.exp (-ϖ * (1 - 0)) +
        tauSq * (M 0 * (δf ^ 2 + δg ^ 2) / (ϖ * lamMinP)) * (1 - Real.exp (-ϖ * (1 - 0)))
      let zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 (Tinv s *ᵥ (ξHat s).ofLp)
      0 < ϖ ∧
      IsBrunovskySystemTrajectory 2 0 f g u z ∧
      (ξHat 0).ofLp 0 = 0 ∧
      ξHat 0 ≠ WithLp.toLp 2
        (modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) 0) *ᵥ (z 0).ofLp) ∧
      (∀ t ≥ 0, (ξHat t).ofLp 0 = μ t * ((ξHat t).ofLp 0 / μ t)) ∧
      (∀ t ≥ 0,
        let yHat : ℝ → ℝ := fun s ↦ (ξHat s).ofLp 0 / μ s
        HasDerivAt (fun s ↦ (ξHat s).ofLp)
          (brunovskyA 2 *ᵥ (ξHat t).ofLp +
            outputOf z t • modulatingBAlpha 2 (fun k ↦ iteratedDerivWithin k μ (Set.Ici 0) t) +
            brunovskyB0 2 *ᵥ (fun _ ↦ μ t * (f (zHat t) + g (zHat t) * u t)) +
            K *ᵥ (fun _ ↦ μ t * (outputOf z t - yHat t))) t) ∧
      0 < kappaLin ∧ 0 < kappaSq ∧
      kappaLin < ‖z 1 - zHat 1‖ ∧ kappaSq < ‖z 1 - zHat 1‖ := by
  refine ⟨0, 0, 0, expModulating 2 0, expModulatingTightBound 2, 1 / 100, 1 / 10 ^ 10, 1 / 100,
    1 / 10 ^ 10, 1 / 100, zdK, zdP, zdQ, 0, zdXiHat, zdP_posDef, zdQ_posDef, rfl, rfl, rfl,
    isObservable_brunovsky 2, ?_, ?_, ?_, ?_, zd_lyapunov, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    simp only [Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    simp only [Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · refine ⟨by norm_num, fun t _ ↦ ?_⟩
    simp only [Pi.zero_apply, abs_zero]
    norm_num
  · exact isModulatingFunction_expModulating_tight (by omega : 1 ≤ 2) 0
  · intro t ht
    rw [isUnit_modulatingMatrix_iff (by omega : 1 ≤ 2), iteratedDerivWithin_zero]
    exact expModulating_ne_zero_of_gt 2 (by linarith)
  · dsimp only
    set lamMinP := zdP_posDef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set lamMaxP := zdP_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    set lamMinQ := zdQ_posDef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set ϖ := lamMinQ / lamMaxP -
      expModulatingTightBound 2 0 * lamMaxP *
        (1 + (1 / 100 : ℝ) ^ 2 + ((1 / 100 : ℝ) ^ 2 + (1 / 100 : ℝ) ^ 2) / lamMaxP)
    set Tinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      (modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k (expModulating 2 0) (Set.Ici 0) t))⁻¹
    set tauLin := sSup {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖}
    set tauSq := sSup {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖ ^ 2}
    set kappaLin := tauLin * (lamMaxP / lamMinP) * ‖zdXiHat 0‖ ^ 2 * Real.exp (-ϖ * (1 - 0)) +
      tauLin * (expModulatingTightBound 2 0 * ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) /
        (ϖ * lamMinP)) * (1 - Real.exp (-ϖ * (1 - 0)))
    set kappaSq := tauSq * (lamMaxP / lamMinP) * ‖zdXiHat 0‖ ^ 2 * Real.exp (-ϖ * (1 - 0)) +
      tauSq * (expModulatingTightBound 2 0 * ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) /
        (ϖ * lamMinP)) * (1 - Real.exp (-ϖ * (1 - 0)))
    set zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 (Tinv s *ᵥ (zdXiHat s).ofLp)
    have hϖ_gt : (1 / 6 : ℝ) < ϖ := zd_varpi_bounds zdP_posDef zdQ_posDef
    have hϖ_pos : 0 < ϖ := by linarith
    obtain ⟨hPmin, hPmax⟩ := zdP_eigenvalue_bounds zdP_posDef
    have hPmin_pos : 0 < lamMinP := by linarith
    have hPmax_pos : 0 < lamMaxP := lt_of_lt_of_le hPmin_pos
      (zdP_posDef.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
    have hSLin_ne : {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖}.Nonempty := ⟨‖Tinv 1‖, 1, le_rfl, rfl⟩
    have hSSq_ne : {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖ ^ 2}.Nonempty :=
      ⟨‖Tinv 1‖ ^ 2, 1, le_rfl, rfl⟩
    have hSLin_bdd : BddAbove {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖} :=
      ⟨12, fun _ ⟨t, ht, hr⟩ ↦ hr ▸ zd_Tinv_norm_le ht⟩
    have hSSq_bdd : BddAbove {r : ℝ | ∃ t ≥ (1 : ℝ), r = ‖Tinv t‖ ^ 2} := by
      refine ⟨144, fun _ ⟨t, ht, hr⟩ ↦ ?_⟩
      have h12 := zd_Tinv_norm_le ht
      rw [hr]
      nlinarith [norm_nonneg (Tinv t)]
    have htauLin_le : tauLin ≤ 12 := csSup_le hSLin_ne fun _ ⟨t, ht, hr⟩ ↦ hr ▸ zd_Tinv_norm_le ht
    have htauSq_le : tauSq ≤ 144 := csSup_le hSSq_ne fun _ ⟨t, ht, hr⟩ ↦ by
      have h12 := zd_Tinv_norm_le ht
      rw [hr]
      nlinarith [norm_nonneg (Tinv t)]
    have htauLin_ge : 1 ≤ tauLin :=
      le_trans (zd_Tinv_norm_ge_one le_rfl) (le_csSup hSLin_bdd ⟨1, le_rfl, rfl⟩)
    have htauSq_ge : 1 ≤ tauSq := by
      have h1 := zd_Tinv_norm_ge_one le_rfl
      exact le_trans (by nlinarith) (le_csSup hSSq_bdd ⟨1, le_rfl, rfl⟩)
    have hxi0_sq : ‖zdXiHat 0‖ ^ 2 = (1 / 10 ^ 8 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [zdXiHat]
      norm_num
    have hexp_le : Real.exp (-ϖ * (1 - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hexp_pos : 0 < Real.exp (-ϖ * (1 - 0)) := Real.exp_pos _
    have hM0 : expModulatingTightBound 2 0 = 1 := by simp [expModulatingTightBound_apply]
    have hratio : lamMaxP / lamMinP ≤ 3 := by
      rw [div_le_iff₀ hPmin_pos]
      linarith
    have h0_lt_kappaLin : 0 < kappaLin := by
      have ht1 : 0 < tauLin * (lamMaxP / lamMinP) * ‖zdXiHat 0‖ ^ 2 * Real.exp (-ϖ * (1 - 0)) := by
        rw [hxi0_sq]
        positivity
      have ht2 : 0 ≤ tauLin * (expModulatingTightBound 2 0 *
          ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) / (ϖ * lamMinP)) *
          (1 - Real.exp (-ϖ * (1 - 0))) := by
        rw [hM0]
        have hsub : 0 ≤ 1 - Real.exp (-ϖ * (1 - 0)) := sub_nonneg.2 hexp_le
        positivity
      exact add_pos_of_pos_of_nonneg ht1 ht2
    have h0_lt_kappaSq : 0 < kappaSq := by
      have ht1 : 0 < tauSq * (lamMaxP / lamMinP) * ‖zdXiHat 0‖ ^ 2 * Real.exp (-ϖ * (1 - 0)) := by
        rw [hxi0_sq]
        positivity
      have ht2 : 0 ≤ tauSq * (expModulatingTightBound 2 0 *
          ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) / (ϖ * lamMinP)) *
          (1 - Real.exp (-ϖ * (1 - 0))) := by
        rw [hM0]
        have hsub : 0 ≤ 1 - Real.exp (-ϖ * (1 - 0)) := sub_nonneg.2 hexp_le
        positivity
      exact add_pos_of_pos_of_nonneg ht1 ht2
    have hkappa_bound : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 144 →
        τ * (lamMaxP / lamMinP) * ‖zdXiHat 0‖ ^ 2 * Real.exp (-ϖ * (1 - 0)) +
          τ * (expModulatingTightBound 2 0 *
            ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) / (ϖ * lamMinP)) *
            (1 - Real.exp (-ϖ * (1 - 0))) ≤ 1 / 100000 := by
      intro τ hτ0 hτ144
      rw [hxi0_sq, hM0]
      have hterm1 : τ * (lamMaxP / lamMinP) * (1 / 10 ^ 8 : ℝ) * Real.exp (-ϖ * (1 - 0)) ≤
          144 * 3 * (1 / 10 ^ 8 : ℝ) * 1 := by
        have h1 : τ * (lamMaxP / lamMinP) * (1 / 10 ^ 8 : ℝ) ≤ 144 * 3 * (1 / 10 ^ 8 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hτ144 hratio (div_nonneg hPmax_pos.le hPmin_pos.le) (by norm_num))
            (by norm_num)
        exact mul_le_mul h1 hexp_le hexp_pos.le (by norm_num)
      have hvarpi_den : (1 / 120 : ℝ) ≤ ϖ * lamMinP := by nlinarith
      have hden_pos : 0 < ϖ * lamMinP := by positivity
      have hfrac_le :
          1 * ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) / (ϖ * lamMinP) ≤
            (2 / 10 ^ 20 : ℝ) / (1 / 120 : ℝ) := by
        gcongr
        norm_num
      have hsub_le : 1 - Real.exp (-ϖ * (1 - 0)) ≤ 1 := by linarith
      have hsub_nn : 0 ≤ 1 - Real.exp (-ϖ * (1 - 0)) := by linarith
      have hterm2 : τ * (1 * ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) / (ϖ * lamMinP)) *
          (1 - Real.exp (-ϖ * (1 - 0))) ≤ 144 * ((2 / 10 ^ 20 : ℝ) / (1 / 120 : ℝ)) * 1 := by
        have h1 : τ * (1 * ((1 / 10 ^ 10 : ℝ) ^ 2 + (1 / 10 ^ 10 : ℝ) ^ 2) / (ϖ * lamMinP)) ≤
            144 * ((2 / 10 ^ 20 : ℝ) / (1 / 120 : ℝ)) :=
          mul_le_mul hτ144 hfrac_le (by positivity) (by norm_num)
        exact mul_le_mul h1 hsub_le hsub_nn (by positivity)
      linarith
    have hkappaLin_le : kappaLin ≤ 1 / 100000 := hkappa_bound (by linarith) (by linarith)
    have hkappaSq_le : kappaSq ≤ 1 / 100000 := hkappa_bound (by linarith) htauSq_le
    have herr_ge : (1 / 30000 : ℝ) < ‖(0 : EuclideanSpace ℝ (Fin 2)) - zHat 1‖ := by
      have hμ1_pos : 0 < expModulating 2 0 1 := expModulating_pos_of_gt 2 (by norm_num)
      have hμ1_le : expModulating 2 0 1 ≤ 1 := expModulating_le_one 2 (by norm_num)
      have hd0 : iteratedDerivWithin 0 (expModulating 2 0) (Set.Ici 0) 1 ≠ 0 := by
        rw [iteratedDerivWithin_zero]
        exact hμ1_pos.ne'
      have hz1 : zHat 1 0 = (-(1 / 10000 : ℝ) * Real.exp (-1)) / expModulating 2 0 1 := by
        dsimp [zHat, Tinv]
        rw [modulatingMatrix_two_inv_eq _ hd0]
        simp [zdXiHat, iteratedDerivWithin_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          div_eq_inv_mul, mul_comm]
      have hcoord : |zHat 1 0| ≤ ‖(0 : EuclideanSpace ℝ (Fin 2)) - zHat 1‖ := by
        rw [zero_sub, norm_neg]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zHat 1) 0
      have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp_neg1_gt : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (Real.exp_pos 1) hexp1_lt3
      have hnum_gt : (1 / 30000 : ℝ) < |(1 / 10000 : ℝ) * Real.exp (-1)| := by
        rw [abs_of_pos (by positivity)]
        linarith
      have hz_abs : (1 / 10000 : ℝ) * Real.exp (-1) ≤ |zHat 1 0| := by
        rw [hz1, abs_div, abs_of_pos hμ1_pos, neg_mul, abs_neg,
          abs_of_pos (show (0 : ℝ) < (1 / 10000 : ℝ) * Real.exp (-1) by positivity)]
        exact le_div_self (by positivity) hμ1_pos hμ1_le
      linarith
    have herr_gt : (1 / 100000 : ℝ) < ‖(0 : ℝ → EuclideanSpace ℝ (Fin 2)) 1 - zHat 1‖ := by
      rw [Pi.zero_apply]
      linarith
    refine ⟨hϖ_pos, ?_, ?_, ?_, ?_, ?_, h0_lt_kappaLin, h0_lt_kappaSq,
      lt_of_le_of_lt hkappaLin_le herr_gt, lt_of_le_of_lt hkappaSq_le herr_gt⟩
    · intro t _
      simp only [Pi.zero_apply]
      have hrhs : brunovskyA 2 *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp + psiVec 2 0 0 0 0 = 0 := by
        ext i
        fin_cases i <;> simp [psiVec_apply]
      rw [hrhs]
      exact hasDerivAt_const t (0 : Fin 2 → ℝ)
    · simp [zdXiHat]
    · intro h
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
      simp [zdXiHat] at h1
    · intro t ht
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp [zdXiHat, expModulating_apply]
      · have hμne : expModulating 2 0 t ≠ 0 := expModulating_ne_zero_of_gt 2 htpos
        field_simp [hμne]
    · intro t ht
      simpa using zd_xiHat_hasDerivAt t ht

end Erratum3b

/-! ### Erratum 4: Coupled Tanks Determinant Threshold and Second-Row Sign -/

section Erratum4

/-- For `μ = expModulating 2 0` and any `t` in `[0, 38013 / 100000]`, the determinant of
`T_2(μ(t))` is strictly less than `1 / 100`. -/
theorem erratum_coupledTanks_det_of_le_038013 {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 38013 / 100000) :
    (modulatingMatrix 2 (fun k ↦ iteratedDeriv k (expModulating 2 0) t)).det < 1 / 100 := by
  set x : ℝ := 38013 / 100000
  have hx0 : 0 ≤ x := by norm_num [x]
  have hx1 : x ≤ 1 := by norm_num [x]
  have hexp_ub :
      Real.exp x ≤
        (∑ m ∈ Finset.range 8, x ^ m / m.factorial) +
          x ^ 8 * (8 + 1) / ((8 : ℕ).factorial * 8) :=
    Real.exp_bound' hx0 hx1 (by norm_num)
  set U : ℝ :=
    (∑ m ∈ Finset.range 8, x ^ m / m.factorial) +
      x ^ 8 * (8 + 1) / ((8 : ℕ).factorial * 8)
  have hU_gt : 1 < U := by
    dsimp [U, x]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hinv_le : U⁻¹ ≤ Real.exp (-x) := by
    rw [Real.exp_neg]
    exact inv_anti₀ hexp_pos hexp_ub
  have hexp_t_ge : Real.exp (-x) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hexp_t_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsub_nonneg : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.2 hexp_t_le
  have hsub_le : 1 - Real.exp (-t) ≤ 1 - U⁻¹ := by linarith
  have hdet :
      (modulatingMatrix 2 (fun k ↦ iteratedDeriv k (expModulating 2 0) t)).det =
        (1 - Real.exp (-t)) ^ 4 := by
    rw [det_modulatingMatrix_two, iteratedDeriv_zero, expModulating_apply]
    ring
  have hpow_le : (1 - Real.exp (-t)) ^ 4 ≤ (1 - U⁻¹) ^ 4 :=
    pow_le_pow_left₀ hsub_nonneg hsub_le 4
  have hU_lt : (1 - U⁻¹) ^ 4 < 1 / 100 := by
    dsimp [U, x]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hdet]
  exact lt_of_le_of_lt hpow_le hU_lt

/-- At the stated activation time `tₐ = 0.38013` with `μ = expModulating 2 0`,
`det T_2(μ(0.38013)) < 0.01`. -/
theorem erratum_coupledTanks_det_at_038013 :
    (modulatingMatrix 2 (fun k ↦ iteratedDeriv k (expModulating 2 0) (38013 / 100000))).det <
      1 / 100 :=
  erratum_coupledTanks_det_of_le_038013 (by norm_num) le_rfl

/-- At `tₐ = 0.3801 > 0.38` with `μ = expModulating 2 0`, `det T_2(μ(0.3801)) < 0.01`. -/
theorem erratum_coupledTanks_det_at_03801 :
    (modulatingMatrix 2 (fun k ↦ iteratedDeriv k (expModulating 2 0) (3801 / 10000))).det <
      1 / 100 :=
  erratum_coupledTanks_det_of_le_038013 (by norm_num) (by norm_num)

/-- On the physical Coupled Tanks apparatus `coupledTanksBenchmark` with trajectory
`z(t) = [8 - 4 e^{-t}, 4 e^{-t}]ᵀ` (`z(0) = [4, 4]ᵀ`, staying inside `coupledTanksPhysicalDomain`
under a bounded pump input `Vp`), the second component of `coupledTanksTransformedState z`
satisfies `ξ₂'(1) = μ(1) φ(z(1), Vp(1)) - μ''(1) y(1)` and strictly disagrees with the
`+ μ''(1) y(1)` expression `μ(1) φ(z(1), Vp(1)) + μ''(1) y(1)`. -/
theorem erratum_coupledTanks_xi2_sign_mismatch :
    let p := coupledTanksBenchmark
    let z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![8 - 4 * Real.exp (-t), 4 * Real.exp (-t)]
    let Vp : ℝ → ℝ :=
      fun t ↦ (-4 * Real.exp (-t) - coupledTanksDrift p (z t)) / coupledTanksInputCoeff p (z t)
    z 0 = WithLp.toLp 2 ![4, 4] ∧
      (∀ t ≥ 0, z t ∈ coupledTanksPhysicalDomain p) ∧
      IsCoupledTanksTrajectory p 0 Vp z ∧
      IsBoundedInputFrom 0 Vp 6000 ∧
      HasDerivAt (fun s ↦ coupledTanksTransformedState z s 1)
        (coupledTanksMu 1 * coupledTanksPhi p (z 1) (Vp 1) -
          iteratedDeriv 2 coupledTanksMu 1 * outputOf z 1) 1 ∧
      coupledTanksMu 1 * coupledTanksPhi p (z 1) (Vp 1) -
          iteratedDeriv 2 coupledTanksMu 1 * outputOf z 1 ≠
        coupledTanksMu 1 * coupledTanksPhi p (z 1) (Vp 1) +
          iteratedDeriv 2 coupledTanksMu 1 * outputOf z 1 := by
  dsimp only
  set p := coupledTanksBenchmark
  set z : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![8 - 4 * Real.exp (-t), 4 * Real.exp (-t)]
  set Vp : ℝ → ℝ :=
    fun t ↦ (-4 * Real.exp (-t) - coupledTanksDrift p (z t)) / coupledTanksInputCoeff p (z t)
  have hz0_init : z 0 = WithLp.toLp 2 ![4, 4] := by
    ext i; fin_cases i <;> simp [z]; norm_num
  have hz_dom : ∀ t ≥ 0, z t ∈ coupledTanksPhysicalDomain p := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [mem_coupledTanksPhysicalDomain_iff]
    have hz0 : 4 ≤ z t 0 := by change 4 ≤ 8 - 4 * Real.exp (-t); linarith
    have hz1 : 0 < z t 1 := by change 0 < 4 * Real.exp (-t); linarith
    have hsqrt : 0 < Real.sqrt (2 * p.g * z t 0) :=
      Real.sqrt_pos.2 (mul_pos (mul_pos two_pos p.g_pos) (by linarith))
    exact ⟨by linarith, add_pos (mul_pos p.At2_pos hz1) (mul_pos p.Ao2_pos hsqrt)⟩
  have hphi_eq : ∀ t ≥ 0, coupledTanksPhi p (z t) (Vp t) = -4 * Real.exp (-t) := by
    intro t ht
    rw [coupledTanksPhi_eq_affine]
    have hcoeff_ne : coupledTanksInputCoeff p (z t) ≠ 0 :=
      (coupledTanksInputCoeff_neg_of_mem_domain (hz_dom t ht)).ne
    change coupledTanksDrift p (z t) +
      coupledTanksInputCoeff p (z t) *
        ((-4 * Real.exp (-t) - coupledTanksDrift p (z t)) / coupledTanksInputCoeff p (z t)) =
      -4 * Real.exp (-t)
    rw [mul_div_cancel₀ _ hcoeff_ne]
    ring
  have hz_traj : IsCoupledTanksTrajectory p 0 Vp z := by
    rw [isCoupledTanksTrajectory_iff_coords]
    refine ⟨hz_dom, fun t ht ↦ ?_⟩
    rw [hphi_eq t ht]
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    refine ⟨?_, ?_⟩
    · change HasDerivAt (fun s ↦ 8 - 4 * Real.exp (-s)) (4 * Real.exp (-t)) t
      exact ((hasDerivAt_const t (8 : ℝ)).sub (hexp_d.const_mul 4)).congr_deriv (by ring)
    · change HasDerivAt (fun s ↦ 4 * Real.exp (-s)) (-4 * Real.exp (-t)) t
      exact (hexp_d.const_mul 4).congr_deriv (by ring)
  have hVp_bdd : IsBoundedInputFrom 0 Vp 6000 := by
    rw [isBoundedInputFrom_iff]
    refine ⟨by norm_num, fun t ht ↦ ?_⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hz0_ge : 4 ≤ z t 0 := by change 4 ≤ 8 - 4 * Real.exp (-t); linarith
    have hz0_le : z t 0 ≤ 8 := by change 8 - 4 * Real.exp (-t) ≤ 8; linarith
    have hz1_pos : 0 < z t 1 := by change 0 < 4 * Real.exp (-t); linarith
    have hz1_le : z t 1 ≤ 4 := by change 4 * Real.exp (-t) ≤ 4; linarith
    have hpg : p.g = 981 := coupledTanksBenchmark_g
    have hp1 : p.At1 = 155179 / 10000 := coupledTanksBenchmark_At1
    have hp2 : p.At2 = 155179 / 10000 := coupledTanksBenchmark_At2
    have ho1 : p.Ao1 = 1781 / 10000 := coupledTanksBenchmark_Ao1
    have ho2 : p.Ao2 = 1781 / 10000 := coupledTanksBenchmark_Ao2
    have hkp : p.Kp = 33 / 10 := coupledTanksBenchmark_Kp
    have hsqrt_lo : 88 ≤ Real.sqrt (2 * p.g * z t 0) := by
      rw [hpg, Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsqrt_hi : Real.sqrt (2 * p.g * z t 0) ≤ 126 := by
      rw [hpg, Real.sqrt_le_left (by norm_num)]; linarith
    have hdrift_abs : |coupledTanksDrift p (z t)| ≤ 2 := by
      rw [coupledTanksDrift_apply]
      have ht1 : |-(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2)| ≤ 1 := by
        rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_pos p.Ao1_pos)
          p.g_pos)) (mul_pos p.At1_pos p.At2_pos)), hp1, hp2, ho1, hpg]
        norm_num
      have ht2 : |(p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))| ≤ 1 := by
        have hpos_term : 0 ≤ (p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0)) :=
          mul_nonneg (div_nonneg (mul_nonneg p.Ao2_pos.le p.g_pos.le) p.At2_pos.le)
            (div_nonneg hz1_pos.le (by linarith))
        rw [abs_of_nonneg hpos_term]
        have hratio : z t 1 / Real.sqrt (2 * p.g * z t 0) ≤ 4 / 88 :=
          div_le_div₀ (by norm_num) hz1_le (by norm_num) hsqrt_lo
        calc
          (p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))
              ≤ (p.Ao2 * p.g / p.At2) * (4 / 88) :=
                mul_le_mul_of_nonneg_left hratio
                  (div_nonneg (mul_nonneg p.Ao2_pos.le p.g_pos.le) p.At2_pos.le)
          _ ≤ 1 := by rw [ho2, hpg, hp2]; norm_num
      calc
        |-(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) -
            (p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))|
            ≤ |-(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2)| +
                |(p.Ao2 * p.g / p.At2) * (z t 1 / Real.sqrt (2 * p.g * z t 0))| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add ht1 ht2
        _ = 2 := by norm_num
    have hcoeff_lo : (1 / 1000 : ℝ) ≤ |coupledTanksInputCoeff p (z t)| := by
      have hneg := coupledTanksInputCoeff_neg_of_mem_domain (hz_dom t ht)
      rw [abs_of_neg hneg, coupledTanksInputCoeff_apply]
      have hdenom_le : p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0)) ≤
          48640 := by rw [hp1, hp2, ho2]; nlinarith
      have hdenom_pos :
          0 < p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0)) :=
        mul_pos (mul_pos p.At1_pos p.At2_pos) (coupledTanks_denom_pos (hz_dom t ht))
      have hnum_ge : (80 : ℝ) ≤ p.Ao1 ^ 2 * p.g * p.Kp := by rw [ho1, hpg, hkp]; norm_num
      calc
        (1 / 1000 : ℝ) ≤ 80 / 48640 := by norm_num
        _ ≤ (p.Ao1 ^ 2 * p.g * p.Kp) /
              (p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0))) :=
            div_le_div₀ (by linarith [hnum_ge]) hnum_ge hdenom_pos hdenom_le
        _ = -(-(p.Ao1 ^ 2 * p.g * p.Kp) /
              (p.At1 * p.At2 * (p.At2 * z t 1 + p.Ao2 * Real.sqrt (2 * p.g * z t 0)))) := by ring
    have hnum_le : |-4 * Real.exp (-t) - coupledTanksDrift p (z t)| ≤ 6 := by
      have h1 : |-4 * Real.exp (-t)| ≤ 4 := by
        rw [abs_mul, abs_neg, abs_of_pos hexp_pos]; norm_num; linarith
      calc
        |-4 * Real.exp (-t) - coupledTanksDrift p (z t)|
            ≤ |-4 * Real.exp (-t)| + |coupledTanksDrift p (z t)| := abs_sub _ _
        _ ≤ 4 + 2 := add_le_add h1 hdrift_abs
        _ = 6 := by norm_num
    change |(-4 * Real.exp (-t) - coupledTanksDrift p (z t)) /
      coupledTanksInputCoeff p (z t)| ≤ 6000
    rw [abs_div]
    calc
      |-4 * Real.exp (-t) - coupledTanksDrift p (z t)| / |coupledTanksInputCoeff p (z t)|
          ≤ 6 / (1 / 1000) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hcoeff_lo
      _ = 6000 := by norm_num
  have hderiv1 := (hasDerivAt_coupledTanksTransformedState hz_traj (by norm_num : (0 : ℝ) ≤ 1)).2
  have hd2_ne : iteratedDeriv 2 coupledTanksMu 1 ≠ 0 := by
    rw [coupledTanksMu_def, expModulating_two_deriv_two]
    have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
    have hexp_lt : Real.exp (-1 : ℝ) < 1 / 2 := exp_neg_one_lt_half
    nlinarith
  have hy1_pos : 0 < outputOf z 1 := by
    have hy1_eq : outputOf z 1 = 8 - 4 * Real.exp (-1 : ℝ) := by simp [z, outputOf_apply]
    rw [hy1_eq]
    linarith [exp_neg_one_lt_half]
  have hsign :
      coupledTanksMu 1 * coupledTanksPhi p (z 1) (Vp 1) -
          iteratedDeriv 2 coupledTanksMu 1 * outputOf z 1 ≠
        coupledTanksMu 1 * coupledTanksPhi p (z 1) (Vp 1) +
          iteratedDeriv 2 coupledTanksMu 1 * outputOf z 1 := by
    intro heq
    have hmul_zero : iteratedDeriv 2 coupledTanksMu 1 * outputOf z 1 = 0 := by linarith
    exact mul_ne_zero hd2_ne hy1_pos.ne' hmul_zero
  exact ⟨hz0_init, hz_dom, hz_traj, hVp_bdd, hderiv1, hsign⟩

end Erratum4

end Papers.arxiv_2412_18471
