module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex W. Neal Riasanovsky, Sarah El Kazdadi,
   "Efficient $1$-bit tensor approximations", arXiv:2410.01799,
   https://arxiv.org/abs/2410.01799. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01799.TensorGeneralization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Iterative Algorithm 14: Tensor Least Squares Decomposition (Section 5.3)

This module formalizes the full iterative recursive Algorithm 14 (`tensorLeastSquaresDecomp`,
`tensorLeastSquaresResidual`) from Section 5.3 of Alex W. Neal Riasanovsky and Sarah El Kazdadi,
*Efficient $1$-bit tensor approximations* (`arXiv:2410.01799`), together with its global
least-squares optimality, normal-equation satisfaction, residual monotonicity, per-step comparison
with Algorithm 13, exponential convergence, and pairwise-orthogonal equivalence with Algorithm 13.
-/

public section

namespace Papers.arxiv_2410_01799

open scoped Matrix RealInnerProductSpace

/-- Full iterative Algorithm 14 (`tensor_least_squares`, Section 5.3): starting from empty
factors at width `0`, repeatedly queries `oracle` on the current least-squares residual
`r_k = a - S_k · c_k`, appends `s_{k+1} ∈ σ(n)`, and updates `c_{k+1}` to a global
least-squares minimizer of `‖a - S_{k+1} · c‖₂`. -/
noncomputable def tensorLeastSquaresDecomp {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) : (w : ℕ) → TensorSignedCutDecomp n w
  | 0 => ⟨Fin.elim0, Fin.elim0⟩
  | m + 1 =>
    let prev := tensorLeastSquaresDecomp a oracle m
    let sNext := oracle (prev.residual a)
    let factorsNext := Fin.snoc prev.factors sNext
    ⟨Classical.choose (exists_tensorLeastSquares_minimizer a factorsNext), factorsNext⟩

/-- The `w`-th residual tensor `r_w = a - S_w · c_w` produced by Algorithm 14. -/
noncomputable def tensorLeastSquaresResidual {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) : Tensor n :=
  (tensorLeastSquaresDecomp a oracle w).residual a

/-- At every width `w`, Algorithm 14 produces least-squares optimal coefficients `c_w` and its
residual `r_w` is the orthogonal projection of `a` onto `range(S_w)ᗮ` (Section 5.3). -/
theorem tensorLeastSquaresDecomp_optimal {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) :
    (∀ c : Fin w → ℝ,
      ‖(tensorLeastSquaresDecomp a oracle w).residual a‖ ≤
        ‖(TensorSignedCutDecomp.mk c (tensorLeastSquaresDecomp a oracle w).factors).residual a‖) ∧
    (tensorLeastSquaresDecomp a oracle w).residual a =
      (LinearMap.range
        (tensorDesignOp (tensorLeastSquaresDecomp a oracle w).factors))ᗮ.starProjection a := by
  cases w with
  | zero =>
    constructor
    · intro c
      have hc : c = (tensorLeastSquaresDecomp a oracle 0).coeffs := Subsingleton.elim _ _
      rw [hc]
    · have hres0 : (tensorLeastSquaresDecomp a oracle 0).residual a = a := by
        simp [tensorLeastSquaresDecomp, TensorSignedCutDecomp.residual_eq_sub,
          TensorSignedCutDecomp.approxTensor_eq_sum]
      rw [hres0]
      refine (Submodule.starProjection_eq_self_iff.mpr ?_).symm
      rintro v ⟨c, rfl⟩
      have hc : c = 0 := Subsingleton.elim _ _
      simp [hc]
  | succ m =>
    exact Classical.choose_spec
      (exists_tensorLeastSquares_minimizer a
        (Fin.snoc (tensorLeastSquaresDecomp a oracle m).factors
          (oracle ((tensorLeastSquaresDecomp a oracle m).residual a))))

/-- At every width `w`, the coefficients and residual of Algorithm 14 satisfy the normal equations
`(S_wᵀ S_w) c_w = S_wᵀ a` and orthogonality `⟨s_j, r_w⟩ = 0` (Section 5.3). -/
theorem tensorLeastSquaresDecomp_normal_eq {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) :
    let D := tensorLeastSquaresDecomp a oracle w
    tensorGram D.factors *ᵥ D.coeffs = tensorRhs a D.factors ∧
      ∀ j : Fin w, ⟪rankOneSignTensor (D.factors j), D.residual a⟫ = 0 := by
  intro D
  have hopt := (tensorLeastSquaresDecomp_optimal a oracle w).1
  refine ⟨?_, ?_⟩
  · exact (tensorLeastSquares_iff_normal_eq a D.factors D.coeffs).mp hopt
  · exact (tensorLeastSquares_iff_orthogonal a D.factors D.coeffs).mp hopt

/-- Monotonicity of Algorithm 14 across iterations: `‖r_{w+1}‖₂ ≤ ‖r_w‖₂`. -/
theorem tensorLeastSquaresDecomp_residual_monotone {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) :
    ‖tensorLeastSquaresResidual a oracle (w + 1)‖ ≤ ‖tensorLeastSquaresResidual a oracle w‖ := by
  unfold tensorLeastSquaresResidual
  have hmono := tensorLeastSquares_residual_monotone a
    (tensorLeastSquaresDecomp a oracle (w + 1)).factors
    (tensorLeastSquaresDecomp a oracle w).coeffs
    (tensorLeastSquaresDecomp a oracle (w + 1)).coeffs
    (tensorLeastSquaresDecomp_optimal a oracle (w + 1)).1
  have hf :
      (fun j : Fin w ↦ (tensorLeastSquaresDecomp a oracle (w + 1)).factors j.castSucc) =
        (tensorLeastSquaresDecomp a oracle w).factors := by
    ext j r
    simp only [tensorLeastSquaresDecomp, Fin.snoc_castSucc]
  rw [hf] at hmono
  exact hmono

/-- At every step `m`, Algorithm 14 achieves `L²` residual norm at most one Algorithm 13 greedy
step applied to `r_m`. -/
theorem tensorLeastSquaresDecomp_step_le_greedyStep {k : ℕ} {n : Fin k → ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (m : ℕ) :
    let r := tensorLeastSquaresResidual a oracle m
    let s := oracle r
    ‖tensorLeastSquaresResidual a oracle (m + 1)‖ ≤ ‖tensorGreedyStep r s‖ := by
  intro r s
  let prev := tensorLeastSquaresDecomp a oracle m
  let α := ⟪rankOneSignTensor s, r⟫ / ∏ i : Fin k, (n i : ℝ)
  let cTry : Fin (m + 1) → ℝ := Fin.snoc prev.coeffs α
  have hf : (tensorLeastSquaresDecomp a oracle (m + 1)).factors =
      Fin.snoc prev.factors s := by
    simp only [tensorLeastSquaresDecomp, prev, s, r, tensorLeastSquaresResidual]
  have htry :
      (TensorSignedCutDecomp.mk cTry
          (tensorLeastSquaresDecomp a oracle (m + 1)).factors).residual a =
        tensorGreedyStep r s := by
    rw [TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum,
      Fin.sum_univ_castSucc]
    have hpref :
        (∑ j : Fin m,
          cTry j.castSucc •
            rankOneSignTensor ((tensorLeastSquaresDecomp a oracle (m + 1)).factors j.castSucc)) =
          prev.approxTensor := by
      rw [TensorSignedCutDecomp.approxTensor_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cTry]
      rw [hf, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hlast :
        cTry (Fin.last m) •
            rankOneSignTensor ((tensorLeastSquaresDecomp a oracle (m + 1)).factors (Fin.last m)) =
          α • rankOneSignTensor s := by
      dsimp only [cTry]
      rw [hf, Fin.snoc_last, Fin.snoc_last]
    rw [hpref, hlast, ← sub_sub, ← TensorSignedCutDecomp.residual_eq_sub, tensorGreedyStep_def]
    rfl
  rw [← htry]
  exact (tensorLeastSquaresDecomp_optimal a oracle (m + 1)).1 cTry

/-- Per-step squared `L²` error bound for Algorithm 14:
`‖r_{m+1}‖₂² ≤ ‖r_m‖₂² - c_{m+1}² / ∏_i n_i`. -/
theorem tensorLeastSquaresDecomp_step_norm_sq_le {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (a : Tensor n) (oracle : Tensor n → SignTensorFactors n) (m : ℕ) :
    let r := tensorLeastSquaresResidual a oracle m
    let s := oracle r
    ‖tensorLeastSquaresResidual a oracle (m + 1)‖ ^ 2 ≤
      ‖r‖ ^ 2 - ⟪rankOneSignTensor s, r⟫ ^ 2 / ∏ i : Fin k, (n i : ℝ) := by
  intro r s
  have hle := tensorLeastSquaresDecomp_step_le_greedyStep a oracle m
  have hsq : ‖tensorLeastSquaresResidual a oracle (m + 1)‖ ^ 2 ≤ ‖tensorGreedyStep r s‖ ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hle
  rwa [tensorGreedyStep_norm_sq hn r s] at hsq

/-- Exponential convergence of full iterative Algorithm 14: if `|c_{j+1}| ≥ α ‖r_j‖₂` for
all `j < w`, then `‖r_w‖₂² ≤ (1 - α² / ∏_i n_i)^w ‖a‖₂²`. -/
theorem tensorLeastSquaresDecomp_exp_decay {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (a : Tensor n) (oracle : Tensor n → SignTensorFactors n)
    (w : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hprop : ∀ j < w,
      α * ‖tensorLeastSquaresResidual a oracle j‖ ≤
        |⟪rankOneSignTensor (oracle (tensorLeastSquaresResidual a oracle j)),
          tensorLeastSquaresResidual a oracle j⟫|) :
    ‖tensorLeastSquaresResidual a oracle w‖ ^ 2 ≤
      (1 - α ^ 2 / ∏ i : Fin k, (n i : ℝ)) ^ w * ‖a‖ ^ 2 := by
  set P : ℝ := ∏ i : Fin k, (n i : ℝ)
  have hPpos : 0 < P := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hn i)
  have h0 : tensorLeastSquaresResidual a oracle 0 = a := by
    rw [tensorLeastSquaresResidual, tensorLeastSquaresDecomp,
      TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum]
    simp
  have hdecay := geometricDecay_of_step (f := fun j ↦ ‖tensorLeastSquaresResidual a oracle j‖ ^ 2)
    (w := w) (q := 1 - α ^ 2 / P)
    (fun j ↦ sq_nonneg _)
    (fun j _ ↦ by
      simpa only [sq] using
        mul_self_le_mul_self (norm_nonneg _)
          (tensorLeastSquaresDecomp_residual_monotone a oracle j))
    (fun j hj ↦ by
      have hstep := tensorLeastSquaresDecomp_step_norm_sq_le hn a oracle j
      have hsq : (α * ‖tensorLeastSquaresResidual a oracle j‖) ^ 2 ≤
          ⟪rankOneSignTensor (oracle (tensorLeastSquaresResidual a oracle j)),
            tensorLeastSquaresResidual a oracle j⟫ ^ 2 := by
        simpa [sq, sq_abs] using
          mul_self_le_mul_self (mul_nonneg hα (norm_nonneg _)) (hprop j hj)
      have hdiv : (α * ‖tensorLeastSquaresResidual a oracle j‖) ^ 2 / P ≤
          ⟪rankOneSignTensor (oracle (tensorLeastSquaresResidual a oracle j)),
            tensorLeastSquaresResidual a oracle j⟫ ^ 2 / P :=
        div_le_div_of_nonneg_right hsq (le_of_lt hPpos)
      have hrhs : ‖tensorLeastSquaresResidual a oracle j‖ ^ 2 -
          (α * ‖tensorLeastSquaresResidual a oracle j‖) ^ 2 / P =
          (1 - α ^ 2 / P) * ‖tensorLeastSquaresResidual a oracle j‖ ^ 2 := by ring
      dsimp only at hstep
      exact le_trans hstep (le_trans (sub_le_sub_left hdiv _) (le_of_eq hrhs)))
  rwa [h0] at hdecay

/-- Unconditional exponential convergence for full iterative Algorithm 14 under a
`γ`-approximate tensor signed cut norm oracle (for `k > 0` and `n_i > 0`). -/
theorem approxCut_tensorLeastSquaresDecomp_exp_decay {k : ℕ} {n : Fin k → ℕ}
    (hk : 0 < k) (hn : ∀ i, 0 < n i) (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n) (w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (happrox : ∀ j < w,
      γ * tensorSignedCutNorm (tensorLeastSquaresResidual a oracle j) ≤
        |⟪rankOneSignTensor (oracle (tensorLeastSquaresResidual a oracle j)),
          tensorLeastSquaresResidual a oracle j⟫|) :
    ‖tensorLeastSquaresResidual a oracle w‖ ^ 2 ≤
      (1 - γ ^ 2 / ∏ i : Fin k, (n i : ℝ)) ^ w * ‖a‖ ^ 2 :=
  tensorLeastSquaresDecomp_exp_decay hn a oracle w hγ fun j hj ↦
    le_trans (mul_le_mul_of_nonneg_left (norm_le_tensorSignedCutNorm hk _) hγ) (happrox j hj)

/-- When the rank-1 sign tensors produced by Algorithm 13 up to width `w` are pairwise
orthogonal, the full iterative Algorithm 14 produces the exact same sign tensor factors,
coefficients, and residual as Algorithm 13 at every width `m ≤ w`. -/
theorem tensorLeastSquaresDecomp_eq_greedyDecomp_of_pairwise_orthogonal {k : ℕ}
    {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) {w : ℕ} (a : Tensor n)
    (oracle : Tensor n → SignTensorFactors n)
    (horth : ∀ i j : Fin w, i ≠ j →
      ⟪rankOneSignTensor ((tensorGreedyDecomp a oracle w).factors i),
        rankOneSignTensor ((tensorGreedyDecomp a oracle w).factors j)⟫ = 0) :
    ∀ m ≤ w,
      tensorLeastSquaresDecomp a oracle m = tensorGreedyDecomp a oracle m ∧
        tensorLeastSquaresResidual a oracle m = tensorGreedyResidual a oracle m := by
  have hprod : ∏ i : Fin k, (n i : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn i))
  intro m hm
  induction m with
  | zero =>
    constructor
    · ext j <;> exact Fin.elim0 j
    · rw [tensorLeastSquaresResidual, tensorLeastSquaresDecomp,
        TensorSignedCutDecomp.residual_eq_sub, TensorSignedCutDecomp.approxTensor_eq_sum,
        tensorGreedyResidual_zero]
      simp
  | succ m ih =>
    obtain ⟨ihD, ihR⟩ := ih (Nat.le_of_succ_le hm)
    have hfactors :
        (tensorLeastSquaresDecomp a oracle (m + 1)).factors =
          (tensorGreedyDecomp a oracle (m + 1)).factors := by
      ext j r
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have h1 : (tensorLeastSquaresDecomp a oracle (m + 1)).factors (Fin.last m) =
            oracle (tensorLeastSquaresResidual a oracle m) := by
          simp only [tensorLeastSquaresDecomp, Fin.snoc_last]
          rfl
        have h2 : (tensorGreedyDecomp a oracle (m + 1)).factors (Fin.last m) =
            oracle (tensorGreedyResidual a oracle m) := by
          rw [tensorGreedyDecomp_factors]
          rfl
        rw [h1, h2, ihR]
      · have h1 : (tensorLeastSquaresDecomp a oracle (m + 1)).factors j'.castSucc =
            (tensorLeastSquaresDecomp a oracle m).factors j' := by
          simp only [tensorLeastSquaresDecomp, Fin.snoc_castSucc]
        have h2 : (tensorGreedyDecomp a oracle (m + 1)).factors j'.castSucc =
            (tensorGreedyDecomp a oracle m).factors j' := by
          rw [tensorGreedyDecomp_factors, tensorGreedyDecomp_factors]
          rfl
        rw [h1, h2, ihD]
    have horth_m1 : ∀ i j : Fin (m + 1), i ≠ j →
        ⟪rankOneSignTensor ((tensorGreedyDecomp a oracle (m + 1)).factors i),
          rankOneSignTensor ((tensorGreedyDecomp a oracle (m + 1)).factors j)⟫ = 0 := by
      intro i j hij
      let i' : Fin w := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
      let j' : Fin w := ⟨j.1, lt_of_lt_of_le j.2 hm⟩
      have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
      have h0 := horth i' j' hij'
      rw [tensorGreedyDecomp_factors, tensorGreedyDecomp_factors] at h0 ⊢
      exact h0
    have hnorm_ls := (tensorLeastSquaresDecomp_normal_eq a oracle (m + 1)).1
    rw [hfactors] at hnorm_ls
    have hnorm_gr :=
      (tensorLeastSquares_iff_normal_eq a (tensorGreedyDecomp a oracle (m + 1)).factors
        (tensorGreedyDecomp a oracle (m + 1)).coeffs).mp
        (tensorLeastSquares_eq_greedy_of_pairwise_orthogonal hn a oracle horth_m1).2
    have hcoeffs :
        (tensorLeastSquaresDecomp a oracle (m + 1)).coeffs =
          (tensorGreedyDecomp a oracle (m + 1)).coeffs := by
      ext i
      have hi :
          (tensorGram (tensorGreedyDecomp a oracle (m + 1)).factors *ᵥ
            (tensorLeastSquaresDecomp a oracle (m + 1)).coeffs) i =
          (tensorGram (tensorGreedyDecomp a oracle (m + 1)).factors *ᵥ
            (tensorGreedyDecomp a oracle (m + 1)).coeffs) i := by
        rw [hnorm_ls, hnorm_gr]
      have hmul : ∀ c : Fin (m + 1) → ℝ,
          (tensorGram (tensorGreedyDecomp a oracle (m + 1)).factors *ᵥ c) i =
            (∏ r : Fin k, (n r : ℝ)) * c i := by
        intro c
        rw [Matrix.mulVec, dotProduct]
        simp_rw [tensorGram_apply]
        have hdiag : ∀ j : Fin (m + 1),
            (∏ r : Fin k,
              (signVecToReal ((tensorGreedyDecomp a oracle (m + 1)).factors i r) ⬝ᵥ
                signVecToReal ((tensorGreedyDecomp a oracle (m + 1)).factors j r))) * c j =
            if j = i then (∏ r : Fin k, (n r : ℝ)) * c i else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji
            simp [dotProduct_signVecToReal_self]
          · simp only [hji, ↓reduceIte]
            have h0 := horth_m1 i j (Ne.symm hji)
            rw [rankOneSignTensor_inner] at h0
            rw [h0, zero_mul]
        simp_rw [hdiag]
        rw [Finset.sum_ite_eq' Finset.univ i]
        simp
      rw [hmul, hmul] at hi
      exact mul_left_cancel₀ hprod hi
    have hD_eq :
        tensorLeastSquaresDecomp a oracle (m + 1) = tensorGreedyDecomp a oracle (m + 1) := by
      ext j
      · exact congrFun hcoeffs j
      · exact congrFun (congrFun (congrFun hfactors j) _) _
    refine ⟨hD_eq, ?_⟩
    rw [tensorLeastSquaresResidual, hD_eq, tensorGreedyDecomp_residual_eq]

end Papers.arxiv_2410_01799
