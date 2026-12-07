module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v4), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ModifiedShuOsher
public import Papers.arxiv_2402_12140.StabilityPolynomial

/-!
# Stability Polynomials, Order-2 Equivalence, and Banach-Space Convergence

Formalization of the linear-to-nonlinear second-order accuracy equivalence and global Banach-space
convergence theorem (`manuscript.tex` lines 669 and 1124) of *Many-Stage Optimal Stabilized
Runge-Kutta Methods for Hyperbolic Partial Differential Equations* (`arXiv:2402.12140v4`,
`manuscript.tex`).

## Main declarations

- `Papers.«arxiv-2402.12140».ButcherTableau`: `stabilityPoly`, `stabilityPoly_def`,
  `coeff_stabilityPoly_zero`, `coeff_stabilityPoly_succ`, `eval_stabilityPoly_zero`,
  `natDegree_stabilityPoly_le`, `eval_map_stabilityPoly`,
  `hasExpAccuracyOrder_two_stabilityPoly_iff`, `norm_explicitStep_local_error_le`,
  `exists_explicitStep_flowOfLipschitz_local_error_le`,
  `exists_explicitStep_iterate_sub_flowOfLipschitz_le`.

## Source correspondence

- `manuscript.tex` lines 669 & 1124 (linear-to-nonlinear order-2 equivalence and Banach-space
  convergence for explicit, node-consistent Butcher tableaux).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

open scoped Matrix Topology
open Papers.arxiv_2402_12140.Polynomial

/-! ### Stability Polynomial, Order-2 Equivalence, and Banach-Space Convergence -/

namespace ButcherTableau

open _root_.ButcherTableau

section StabilityPolyAndOrderTwo

variable {s : ℕ}

/-- Real stability polynomial `P_T(z) = 1 + ∑_{k=0}^{s-1} (bᵀ A^k 1) z^{k+1}` associated with an
explicit Butcher tableau `T : ButcherTableau s`. -/
noncomputable def stabilityPoly (T : ButcherTableau s) : Polynomial ℝ :=
  1 + ∑ k ∈ Finset.range s,
    Polynomial.C (dotProduct T.weights (T.matrix ^ k *ᵥ 1)) * Polynomial.X ^ (k + 1)

/-- Definitional unfolding of `ButcherTableau.stabilityPoly`. -/
lemma stabilityPoly_def (T : ButcherTableau s) :
    stabilityPoly T = 1 + ∑ k ∈ Finset.range s,
      Polynomial.C (dotProduct T.weights (T.matrix ^ k *ᵥ 1)) * Polynomial.X ^ (k + 1) := rfl

/-- Constant coefficient of `T.stabilityPoly`: `coeff 0 = 1`. -/
@[simp, grind =] lemma coeff_stabilityPoly_zero (T : ButcherTableau s) :
    (stabilityPoly T).coeff 0 = 1 := by
  rw [stabilityPoly_def, Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero,
    Polynomial.finsetSum_coeff]; simp

/-- Positive-degree coefficients of `T.stabilityPoly`:
`coeff (k + 1) = bᵀ A^k 1` for `k < s`, and `0` otherwise. -/
@[simp, grind =] lemma coeff_stabilityPoly_succ (T : ButcherTableau s) (k : ℕ) :
    (stabilityPoly T).coeff (k + 1) =
      if k < s then dotProduct T.weights (T.matrix ^ k *ᵥ 1) else 0 := by
  rw [stabilityPoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right (Nat.succ_ne_zero k), zero_add, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm; exact ite_eq_right (by omega)
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  · exact Finset.sum_eq_zero fun m hm ↦ by
      have := Finset.mem_range.mp hm; exact ite_eq_right (by omega)

/-- Evaluation of `T.stabilityPoly` at `0` equals `1`. -/
@[simp, grind =] lemma eval_stabilityPoly_zero (T : ButcherTableau s) :
    (stabilityPoly T).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_stabilityPoly_zero]

/-- Degree bound `T.stabilityPoly.natDegree ≤ s`. -/
theorem natDegree_stabilityPoly_le (T : ButcherTableau s) : (stabilityPoly T).natDegree ≤ s := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le s).trans_lt hj).ne'
  rw [coeff_stabilityPoly_succ, ite_eq_right (by omega)]

private lemma map_ofReal_matrix_pow (A : Matrix (Fin s) (Fin s) ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = A.map Complex.ofReal ^ k := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply]

/-- For every explicit Butcher tableau `T : ButcherTableau s` and `z : ℂ`,
`(T.stabilityPoly.map Complex.ofRealHom).eval z = T.stabilityFunction z`. -/
theorem eval_map_stabilityPoly {T : ButcherTableau s} (hT : T.IsExplicit) (z : ℂ) :
    ((stabilityPoly T).map Complex.ofRealHom).eval z = T.stabilityFunction z := by
  have hz_sl : (z • T.complexMatrix).IsStrictlyLower := Matrix.IsStrictlyLower.smul z (by
    rw [complexMatrix_def]; exact (isExplicit_iff_isStrictlyLower.mp hT).map Complex.ofReal_zero)
  have hdet : (T.stabilityPencil z).det = 1 :=
    (T.stabilityPencil_def z).symm ▸ Matrix.det_one_sub_eq_one_of_isStrictlyLower hz_sl
  rw [stabilityFunction_of_det_ne_zero T (hdet ▸ one_ne_zero), stabilityPencil_def,
    Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower hz_sl, Matrix.sum_mulVec, dotProduct_sum,
    Finset.mul_sum, stabilityPoly_def, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hdot : T.complexWeights ⬝ᵥ (T.complexMatrix ^ k *ᵥ 1) =
      ((T.weights ⬝ᵥ (T.matrix ^ k *ᵥ 1) : ℝ) : ℂ) := by
    rw [complexMatrix_def, ← map_ofReal_matrix_pow]
    simp [dotProduct, Matrix.mulVec, complexWeights_apply]
  have hmul : z * (T.complexWeights ⬝ᵥ ((z • T.complexMatrix) ^ k *ᵥ 1)) =
      ((T.weights ⬝ᵥ (T.matrix ^ k *ᵥ 1) : ℝ) : ℂ) * z ^ (k + 1) := by
    rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot, pow_succ']; ring
  simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using
    hmul.symm

/-- **Linear-to-Nonlinear Second-Order Equivalence** (`manuscript.tex` lines 669 & 1124):
for any `s : ℕ` and any explicit, node-consistent Butcher tableau `T : ButcherTableau s`,
exponential accuracy order 2 of `T.stabilityPoly` is equivalent to `T.IsOrderTwo`. -/
theorem hasExpAccuracyOrder_two_stabilityPoly_iff {T : ButcherTableau s} (hT : T.IsExplicit)
    (hnc : T.IsNodeConsistent) :
    HasExpAccuracyOrder (stabilityPoly T) 2 ↔ T.IsOrderTwo := by
  rw [hasExpAccuracyOrder_iff, isOrderTwo_iff, isOrderOne_iff]
  rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
  · have hs : s = 0 := by omega
    subst hs
    exact ⟨fun h ↦ absurd (h 1 (by omega)) (by simp), fun ⟨h1, _⟩ ↦ absurd h1 (by simp)⟩
  · subst hs1
    refine ⟨fun h ↦ absurd (h 2 le_rfl) (by simp), fun ⟨_, h2⟩ ↦ ?_⟩
    have hnode : T.nodes 0 = 0 := by
      rw [isNodeConsistent_iff.mp hnc 0]; simp [hT 0 0 le_rfl]
    simp [hnode] at h2
  · have hc1 : (stabilityPoly T).coeff 1 = ∑ i : Fin s, T.weights i := by
      rw [coeff_stabilityPoly_succ T 0, ite_eq_left (by omega), pow_zero, Matrix.one_mulVec]
      simp [dotProduct]
    have hc2 : (stabilityPoly T).coeff 2 = ∑ i : Fin s, T.weights i * T.nodes i := by
      rw [coeff_stabilityPoly_succ T 1, ite_eq_left (by omega), pow_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [isNodeConsistent_iff.mp hnc i]; simp [Matrix.mulVec, dotProduct]
    refine ⟨fun h ↦ ⟨by simpa [hc1] using h 1 (by omega), by simpa [hc2] using h 2 le_rfl⟩,
      fun ⟨h1, h2⟩ j hj ↦ ?_⟩
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;> simp [hc1, hc2, h1, h2]

end StabilityPolyAndOrderTwo

section BanachOrderTwoConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_le_of_hasDerivWithinAt_le {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma norm_taylor_one_remainder_le {f : E → E} {K₂ : NNReal}
    (hf_diff : Differentiable ℝ f) (hf'_lip : LipschitzWith K₂ (fderiv ℝ f)) (y₀ x : E) :
    ‖f x - f y₀ - (fderiv ℝ f y₀) (x - y₀)‖ ≤ (K₂ : ℝ) / 2 * ‖x - y₀‖ ^ 2 := by
  let G : ℝ → E := fun t ↦ f (y₀ + t • (x - y₀)) - t • (fderiv ℝ f y₀) (x - y₀) - f y₀
  let G' : ℝ → E := fun t ↦ (fderiv ℝ f (y₀ + t • (x - y₀)) - fderiv ℝ f y₀) (x - y₀)
  have hres := norm_le_of_hasDerivWithinAt_le (G := G) (G' := G')
    (B := fun t ↦ (K₂ : ℝ) / 2 * ‖x - y₀‖ ^ 2 * t ^ 2)
    (B' := fun t ↦ (K₂ : ℝ) * ‖x - y₀‖ ^ 2 * t) (b := 1) zero_le_one (by simp [G]) (by simp)
    (fun t _ ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ y₀ + s • (x - y₀)) (x - y₀) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - y₀)).const_add y₀
      have h1 := (hf_diff (y₀ + t • (x - y₀))).hasFDerivAt.comp_hasDerivAt t hl
      have h2 : HasDerivAt (fun s : ℝ ↦ s • (fderiv ℝ f y₀) (x - y₀))
          ((fderiv ℝ f y₀) (x - y₀)) t := by
        simpa using (hasDerivAt_id t).smul_const ((fderiv ℝ f y₀) (x - y₀))
      exact (((h1.sub h2).sub_const (f y₀)).congr_deriv (by dsimp [G']; simp)).hasDerivWithinAt)
    (fun t ↦ ((hasDerivAt_pow 2 t).const_mul ((K₂ : ℝ) / 2 * ‖x - y₀‖ ^ 2)).congr_deriv (by ring))
    (fun t ht ↦ by
      have hlip : ‖fderiv ℝ f (y₀ + t • (x - y₀)) - fderiv ℝ f y₀‖ ≤
          (K₂ : ℝ) * (t * ‖x - y₀‖) := by
        simpa [dist_eq_norm, norm_smul, abs_of_nonneg ht.1] using
          hf'_lip.dist_le_mul (y₀ + t • (x - y₀)) y₀
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))).trans_eq (by ring))
  have heq : f x - f y₀ - (fderiv ℝ f y₀) (x - y₀) = G 1 := by dsimp [G]; simp; abel
  rw [heq]; simpa using hres

private lemma norm_explicitStages_sub_base_le {s : ℕ} (T : ButcherTableau s) {f : E → E}
    {K : NNReal} (hf : LipschitzWith K f) {h h₀ : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (y₀ : E)
    (i : Fin s) :
    ‖T.explicitStages f h y₀ i - y₀‖ ≤
      T.rowSumNorm * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * ‖f y₀‖ * h := by
  let α : ℝ := h₀ * T.rowSumNorm * (K : ℝ)
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (hh.1.le.trans hh.2) T.rowSumNorm_nonneg) K.coe_nonneg
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      ‖T.explicitStages f h y₀ m - y₀‖ ≤ h * T.rowSumNorm * (1 + α) ^ m.1 * ‖f y₀‖ by
    have hpow : (1 + α) ^ i.1 ≤ (1 + α) ^ (s - 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt i.2)
    exact ((hrec i.1 i rfl).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (mul_nonneg hh.1.le T.rowSumNorm_nonneg) (norm_nonneg _))).trans_eq (by ring))
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm; rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [explicitStages_apply, hm0, pow_zero, mul_one]
      simp [mul_nonneg (mul_nonneg hh.1.le T.rowSumNorm_nonneg) (norm_nonneg _)]
    · rw [explicitStages_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
      have hfac_nn : 0 ≤ (1 + α * (1 + α) ^ (m.1 - 1)) * ‖f y₀‖ :=
        mul_nonneg (add_nonneg zero_le_one (mul_nonneg hα (pow_nonneg (by linarith) _)))
          (norm_nonneg _)
      have h1 : ‖∑ j : Fin s, if j.1 < m.1 then
            T.matrix m j • f (T.explicitStages f h y₀ j) else 0‖ ≤
          ∑ j : Fin s, |T.matrix m j| * ((1 + α * (1 + α) ^ (m.1 - 1)) * ‖f y₀‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          by_cases hj : j.1 < m.1
          · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hlip : ‖f (T.explicitStages f h y₀ j) - f y₀‖ ≤
                (K : ℝ) * ‖T.explicitStages f h y₀ j - y₀‖ := by
              simpa [dist_eq_norm] using hf.dist_le_mul _ y₀
            have hfj : ‖f (T.explicitStages f h y₀ j)‖ ≤
                ‖f y₀‖ + (K : ℝ) * ‖T.explicitStages f h y₀ j - y₀‖ := by
              rw [← add_sub_cancel (f y₀) (f (T.explicitStages f h y₀ j))]
              exact (norm_add_le _ _).trans (add_le_add le_rfl hlip)
            have hpowj : (1 + α) ^ j.1 ≤ (1 + α) ^ (m.1 - 1) :=
              pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hj)
            have hj_bd : ‖T.explicitStages f h y₀ j - y₀‖ ≤
                h₀ * T.rowSumNorm * (1 + α) ^ (m.1 - 1) * ‖f y₀‖ :=
              (ih j.1 (hm ▸ hj) j rfl).trans (mul_le_mul_of_nonneg_right (mul_le_mul
                (mul_le_mul_of_nonneg_right hh.2 T.rowSumNorm_nonneg) hpowj
                (pow_nonneg (by linarith) _) (mul_nonneg (hh.1.le.trans hh.2)
                  T.rowSumNorm_nonneg)) (norm_nonneg _))
            exact (hfj.trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hj_bd K.coe_nonneg))).trans_eq (by dsimp only [α]; ring)
          · rw [ite_eq_right hj, norm_zero]; exact mul_nonneg (abs_nonneg _) hfac_nn)
      rw [← Finset.sum_mul] at h1
      have hsum_le := h1.trans (mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m)
        hfac_nn)
      have hm_pow : 1 + α * (1 + α) ^ (m.1 - 1) ≤ (1 + α) ^ m.1 := by
        have h_one : 1 ≤ (1 + α) ^ (m.1 - 1) := one_le_pow₀ (by linarith)
        have h_succ : (1 + α) ^ m.1 = (1 + α) ^ (m.1 - 1) * (1 + α) := by
          rw [← pow_succ, Nat.sub_add_cancel hm_pos]
        linarith
      exact ((mul_le_mul_of_nonneg_left hsum_le hh.1.le).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_pow (norm_nonneg _))
          T.rowSumNorm_nonneg) hh.1.le)).trans_eq (by ring)

private noncomputable def orderTwoLocalConst {s : ℕ} (T : ButcherTableau s) (K K₂ : NNReal)
    (h₀_bd M₀ : ℝ) : ℝ :=
  let C_s : ℝ := T.rowSumNorm * (1 + h₀_bd * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
  let C_rk : ℝ := T.weightNorm *
    ((K₂ : ℝ) / 2 * (C_s * M₀) ^ 2 + (K : ℝ) ^ 2 * T.rowSumNorm * C_s * M₀)
  C_rk + ((K₂ : ℝ) * M₀ ^ 2 + (K : ℝ) ^ 2 * M₀) / 6

private lemma orderTwoLocalConst_nonneg {s : ℕ} (T : ButcherTableau s) (K K₂ : NNReal)
    {h₀_bd M₀ : ℝ} (hh₀ : 0 ≤ h₀_bd) (hM₀ : 0 ≤ M₀) :
    0 ≤ orderTwoLocalConst T K K₂ h₀_bd M₀ := by
  dsimp only [orderTwoLocalConst]
  have hCs : 0 ≤ T.rowSumNorm * (1 + h₀_bd * T.rowSumNorm * (K : ℝ)) ^ (s - 1) := mul_nonneg
    T.rowSumNorm_nonneg (pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg hh₀ T.rowSumNorm_nonneg) K.coe_nonneg)) _)
  exact add_nonneg (mul_nonneg T.weightNorm_nonneg (add_nonneg (mul_nonneg (by positivity)
    (sq_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) T.rowSumNorm_nonneg) hCs)
      hM₀))) (div_nonneg (add_nonneg (mul_nonneg K₂.coe_nonneg (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) hM₀)) (by norm_num))

private lemma norm_rk_taylor_two_remainder_le {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (hord : T.IsOrderTwo) {f : E → E} {K K₂ : NNReal}
    (hf : LipschitzWith K f) (hf_diff : Differentiable ℝ f)
    (hf'_lip : LipschitzWith K₂ (fderiv ℝ f)) {h h₀ M₀ : ℝ} (hh : h ∈ Set.Ioc 0 h₀) {y₀ : E}
    (hy₀_bound : ‖f y₀‖ ≤ M₀) :
    let C_stage : ℝ := T.rowSumNorm * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    let C_rk : ℝ := T.weightNorm *
      ((K₂ : ℝ) / 2 * (C_stage * M₀) ^ 2 + (K : ℝ) ^ 2 * T.rowSumNorm * C_stage * M₀)
    ‖T.explicitStep f h y₀ - (y₀ + h • f y₀ + (h ^ 2 / 2) • (fderiv ℝ f y₀) (f y₀))‖ ≤
      C_rk * h ^ 3 := by
  intro C_stage C_rk
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans hy₀_bound
  have hCstage_nn : 0 ≤ C_stage := mul_nonneg T.rowSumNorm_nonneg (pow_nonneg (add_nonneg
    zero_le_one (mul_nonneg (mul_nonneg (hh.1.le.trans hh.2) T.rowSumNorm_nonneg) K.coe_nonneg)) _)
  let Y : Fin s → E := T.explicitStages f h y₀
  have hY_stage : ∀ i : Fin s, ‖Y i - y₀‖ ≤ C_stage * M₀ * h := fun i ↦
    (norm_explicitStages_sub_base_le T hf hh y₀ i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy₀_bound hCstage_nn) hh.1.le)
  let Df₀ : E →L[ℝ] E := fderiv ℝ f y₀
  let R_stage : Fin s → E := fun i ↦ f (Y i) - f y₀ - (h * T.nodes i) • Df₀ (f y₀)
  have hY_first : ∀ i : Fin s,
      ‖(Y i - y₀) - (h * T.nodes i) • f y₀‖ ≤ T.rowSumNorm * (K : ℝ) * C_stage * M₀ * h ^ 2 := by
    intro i
    have hYi : Y i - y₀ = h • ∑ j : Fin s, T.matrix i j • f (Y j) := by
      have hs := isStageSolution_iff_forall.mp (T.isStageSolution_explicitStages hT f h y₀) i
      dsimp only [Y]; rw [← hs, add_sub_cancel_left]
    have hn : (h * T.nodes i) • f y₀ = h • ∑ j : Fin s, T.matrix i j • f y₀ := by
      rw [isNodeConsistent_iff.mp hnc i, mul_smul, Finset.sum_smul, Finset.smul_sum]
    rw [show (Y i - y₀) - (h * T.nodes i) • f y₀ =
        h • ∑ j : Fin s, T.matrix i j • (f (Y j) - f y₀) by
      rw [hYi, hn, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [← smul_sub],
      norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
    have h1 : ‖∑ j : Fin s, T.matrix i j • (f (Y j) - f y₀)‖ ≤
        ∑ j : Fin s, |T.matrix i j| * ((K : ℝ) * (C_stage * M₀ * h)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hd := hf.dist_le_mul (Y j) y₀; rw [dist_eq_norm, dist_eq_norm] at hd
        exact mul_le_mul_of_nonneg_left
          (hd.trans (mul_le_mul_of_nonneg_left (hY_stage j) K.coe_nonneg)) (abs_nonneg _))
    rw [← Finset.sum_mul] at h1
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
      (T.sum_abs_matrix_le_rowSumNorm i) (mul_nonneg K.coe_nonneg
        (mul_nonneg (mul_nonneg hCstage_nn hM₀_nn) hh.1.le)))) hh.1.le).trans_eq (by ring)
  have hR_le : ∀ i : Fin s, ‖R_stage i‖ ≤
      ((K₂ : ℝ) / 2 * (C_stage * M₀) ^ 2 + (K : ℝ) ^ 2 * T.rowSumNorm * C_stage * M₀) * h ^ 2 := by
    intro i
    have hsp : R_stage i = (f (Y i) - f y₀ - Df₀ (Y i - y₀)) +
        Df₀ ((Y i - y₀) - (h * T.nodes i) • f y₀) := by simp only [R_stage, map_sub, map_smul]; abel
    have h1 : ‖f (Y i) - f y₀ - Df₀ (Y i - y₀)‖ ≤ (K₂ : ℝ) / 2 * (C_stage * M₀) ^ 2 * h ^ 2 :=
      (norm_taylor_one_remainder_le hf_diff hf'_lip y₀ (Y i)).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hY_stage i) 2) (by positivity)).trans_eq (by ring))
    have h2 : ‖Df₀ ((Y i - y₀) - (h * T.nodes i) • f y₀)‖ ≤
        (K : ℝ) ^ 2 * T.rowSumNorm * C_stage * M₀ * h ^ 2 :=
      ((Df₀.le_opNorm _).trans (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf) (hY_first i)
        (norm_nonneg _) K.coe_nonneg)).trans_eq (by ring)
    exact (hsp ▸ norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hrk_exp : T.explicitStep f h y₀ =
      y₀ + h • f y₀ + (h ^ 2 / 2) • Df₀ (f y₀) + h • ∑ i : Fin s, T.weights i • R_stage i := by
    rw [explicitStep_eq_add_smul]
    have hterm : ∀ i : Fin s, T.weights i • f (Y i) = T.weights i • f y₀ +
        (h * (T.weights i * T.nodes i)) • Df₀ (f y₀) + T.weights i • R_stage i := fun i ↦ by
      rw [show f (Y i) = f y₀ + (h * T.nodes i) • Df₀ (f y₀) + R_stage i by simp [R_stage],
        smul_add, smul_add, smul_smul, mul_left_comm]
    change y₀ + h • ∑ i : Fin s, T.weights i • f (Y i) = _
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
    rw [hord.1, hord.2, one_smul, smul_add, smul_add, smul_smul,
      show h * (h * (1 / 2 : ℝ)) = h ^ 2 / 2 by ring]; abel
  rw [hrk_exp, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
  have h1 : ‖∑ i : Fin s, T.weights i • R_stage i‖ ≤ ∑ i : Fin s, |T.weights i| *
      (((K₂ : ℝ) / 2 * (C_stage * M₀) ^ 2 + (K : ℝ) ^ 2 * T.rowSumNorm * C_stage * M₀) * h ^ 2) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hR_le i) (abs_nonneg _))
  rw [← Finset.sum_mul, ← weightNorm_def] at h1
  exact (mul_le_mul_of_nonneg_left h1 hh.1.le).trans_eq (by dsimp only [C_rk]; ring)

private lemma norm_flow_taylor_two_remainder_le {f : E → E} {K K₂ : NNReal}
    (hf : LipschitzWith K f) (hf_diff : Differentiable ℝ f)
    (hf'_lip : LipschitzWith K₂ (fderiv ℝ f)) {y : ℝ → E} {h M₀ : ℝ} (hh : 0 < h)
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hM₀ : ∀ t ∈ Set.Icc 0 h, ‖f (y t)‖ ≤ M₀) :
    let L_g : ℝ := (K₂ : ℝ) * M₀ ^ 2 + (K : ℝ) ^ 2 * M₀
    ‖y h - (y 0 + h • f (y 0) + (h ^ 2 / 2) • (fderiv ℝ f (y 0)) (f (y 0)))‖ ≤ L_g / 6 * h ^ 3 := by
  intro L_g
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hh.le⟩)
  let Df₀ : E →L[ℝ] E := fderiv ℝ f (y 0)
  have hy_lip : ∀ t ∈ Set.Icc 0 h, ‖y t - y 0‖ ≤ M₀ * t := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right ht.2
    exact norm_le_of_hasDerivWithinAt_le (G := fun s ↦ y s - y 0) (G' := fun s ↦ f (y s))
      (B := fun s ↦ M₀ * s) (B' := fun _ ↦ M₀) ht.1 (sub_self _) (mul_zero _)
      (fun u hu ↦ ((hy_ode u (hsub hu)).mono hsub).sub_const (y 0))
      (fun u ↦ (hasDerivAt_id u).const_mul M₀ |>.congr_deriv (by ring))
      (fun u hu ↦ hM₀ u (hsub (Set.Ico_subset_Icc_self hu)))
  let g : ℝ → E := fun t ↦ f (y t); let g' : ℝ → E := fun t ↦ (fderiv ℝ f (y t)) (f (y t))
  have hg'_lip : ∀ t ∈ Set.Icc 0 h, ‖g' t - Df₀ (f (y 0))‖ ≤ L_g * t := fun t ht ↦ by
    have hsp : g' t - Df₀ (f (y 0)) =
        (fderiv ℝ f (y t) - Df₀) (f (y t)) + Df₀ (f (y t) - f (y 0)) := by
      simp only [g', Df₀, sub_apply, map_sub]; abel
    have h1 : ‖(fderiv ℝ f (y t) - Df₀) (f (y t))‖ ≤ (K₂ : ℝ) * M₀ ^ 2 * t := by
      have hd := hf'_lip.dist_le_mul (y t) (y 0); rw [dist_eq_norm, dist_eq_norm] at hd
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hd.trans
        (mul_le_mul_of_nonneg_left (hy_lip t ht) K₂.coe_nonneg)) (hM₀ t ht) (norm_nonneg _)
        (mul_nonneg K₂.coe_nonneg (mul_nonneg hM₀_nn ht.1)))).trans_eq (by ring)
    have h2 : ‖Df₀ (f (y t) - f (y 0))‖ ≤ (K : ℝ) ^ 2 * M₀ * t := by
      have hd := hf.dist_le_mul (y t) (y 0); rw [dist_eq_norm, dist_eq_norm] at hd
      exact ((Df₀.le_opNorm _).trans (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf) (hd.trans
        (mul_le_mul_of_nonneg_left (hy_lip t ht) K.coe_nonneg)) (norm_nonneg _)
        K.coe_nonneg)).trans_eq (by ring)
    exact (hsp ▸ norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [L_g]; ring))
  have hg_quad : ∀ t ∈ Set.Icc 0 h, ‖f (y t) - f (y 0) - t • Df₀ (f (y 0))‖ ≤ L_g / 2 * t ^ 2 := by
    intro t ht; have hsub : Set.Icc 0 t ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right ht.2
    exact norm_le_of_hasDerivWithinAt_le (G := fun s ↦ g s - g 0 - s • Df₀ (f (y 0)))
      (G' := fun s ↦ g' s - Df₀ (f (y 0))) (B := fun s ↦ L_g / 2 * s ^ 2) (B' := fun s ↦ L_g * s)
      ht.1 (by simp [g]) (by simp)
      (fun u hu ↦ (((((hf_diff (y u)).hasFDerivAt.comp_hasDerivWithinAt u
        (hy_ode u (hsub hu))).mono hsub).sub_const (g 0))).sub
        (by simpa using (hasDerivWithinAt_id u (Set.Icc 0 t)).smul_const (Df₀ (f (y 0)))))
      (fun u ↦ (((hasDerivAt_pow 2 u).const_mul (L_g / 2)).congr_deriv (by ring)))
      (fun u hu ↦ hg'_lip u (hsub (Set.Ico_subset_Icc_self hu)))
  rw [show y h - (y 0 + h • f (y 0) + (h ^ 2 / 2) • Df₀ (f (y 0))) =
      y h - y 0 - h • f (y 0) - (h ^ 2 / 2) • Df₀ (f (y 0)) by abel]
  exact norm_le_of_hasDerivWithinAt_le
    (G := fun t ↦ y t - y 0 - t • f (y 0) - (t ^ 2 / 2) • Df₀ (f (y 0)))
    (G' := fun t ↦ f (y t) - f (y 0) - t • Df₀ (f (y 0))) (B := fun t ↦ L_g / 6 * t ^ 3)
    (B' := fun t ↦ L_g / 2 * t ^ 2) hh.le (by simp) (by simp)
    (fun u hu ↦ by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ t • f (y 0)) (f (y 0)) (Set.Icc 0 h) u := by
        simpa using (hasDerivWithinAt_id u (Set.Icc 0 h)).smul_const (f (y 0))
      have hqd : HasDerivWithinAt (fun t : ℝ ↦ (t ^ 2 / 2) • Df₀ (f (y 0)))
          (u • Df₀ (f (y 0))) (Set.Icc 0 h) u :=
        (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)).hasDerivWithinAt.smul_const _
      exact (((hy_ode u hu).sub_const (y 0)).sub hlin).sub hqd)
    (fun u ↦ (((hasDerivAt_pow 3 u).const_mul (L_g / 6)).congr_deriv (by ring)))
    (fun u hu ↦ hg_quad u (Set.Ico_subset_Icc_self hu))

/-- **Banach-Space Order-2 Local Truncation Error** (`manuscript.tex` lines 669 & 1124):
for any explicit, node-consistent Butcher tableau `T` with `T.IsOrderTwo` (with NO `[0, 1]`
restriction on `T.nodes` and NO `[FiniteDimensional]` assumption on `E`), any `C^{1,1}` vector
field `f`, and any trajectory `y` solving `y' = f ∘ y` on `[0, h]` (`0 < h ≤ h₀`) with
`‖f (y t)‖ ≤ M₀` on `[0, h]`, `‖T.explicitStep f h (y 0) - y h‖ ≤ C_loc * h ^ 3`. -/
theorem norm_explicitStep_local_error_le {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (hord : T.IsOrderTwo) {f : E → E} {K K₂ : NNReal}
    (hf : LipschitzWith K f) (hf_diff : Differentiable ℝ f)
    (hf'_lip : LipschitzWith K₂ (fderiv ℝ f)) {y : ℝ → E} {h h₀ M₀ : ℝ}
    (hh : h ∈ Set.Ioc 0 h₀)
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hM₀ : ∀ t ∈ Set.Icc 0 h, ‖f (y t)‖ ≤ M₀) :
    let C_stage : ℝ := T.rowSumNorm * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    let C_rk : ℝ := T.weightNorm *
      ((K₂ : ℝ) / 2 * (C_stage * M₀) ^ 2 + (K : ℝ) ^ 2 * T.rowSumNorm * C_stage * M₀)
    let L_g : ℝ := (K₂ : ℝ) * M₀ ^ 2 + (K : ℝ) ^ 2 * M₀
    ‖T.explicitStep f h (y 0) - y h‖ ≤ (C_rk + L_g / 6) * h ^ 3 := by
  intro C_stage C_rk L_g
  have h1 := norm_rk_taylor_two_remainder_le hT hnc hord hf hf_diff hf'_lip hh
    (hM₀ 0 ⟨le_rfl, hh.1.le⟩)
  have h2 := norm_flow_taylor_two_remainder_le hf hf_diff hf'_lip hh.1 hy_ode hM₀
  have htri : T.explicitStep f h (y 0) - y h = (T.explicitStep f h (y 0) - (y 0 + h • f (y 0) +
      (h ^ 2 / 2) • (fderiv ℝ f (y 0)) (f (y 0)))) -
      (y h - (y 0 + h • f (y 0) + (h ^ 2 / 2) • (fderiv ℝ f (y 0)) (f (y 0)))) := by abel
  rw [htri]; exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma norm_f_flowOfLipschitz_le [CompleteSpace E] {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (x₀ : E) (t : ℝ) :
    ‖f (TauCeti.flowOfLipschitz f hf t x₀)‖ ≤ Real.exp ((K : ℝ) * |t|) * ‖f x₀‖ := by
  let g : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz f hf s x₀
  have hg : ∀ s : ℝ, HasDerivAt g (f (g s)) s := fun s ↦ TauCeti.hasDerivAt_flowOfLipschitz hf x₀ s
  have hshift : HasDerivAt (fun δ : ℝ ↦ t + δ) (1 : ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hgt : HasDerivAt g (f (g t)) (t + 0) := by simpa using hg t
  have hd : HasDerivAt (fun δ : ℝ ↦ g (t + δ)) (f (g t)) 0 := by
    simpa [g, Function.comp_def] using hgt.scomp (0 : ℝ) hshift
  have h1 : Filter.Tendsto (fun δ : ℝ ↦ ‖δ⁻¹ • (g (t + δ) - g t)‖) (𝓝[≠] 0) (𝓝 ‖f (g t)‖) := by
    simpa [slope_def_module] using (hasDerivAt_iff_tendsto_slope.mp hd).norm
  have h2 : Filter.Tendsto (fun δ : ℝ ↦ Real.exp ((K : ℝ) * |t|) * ‖δ⁻¹ • (g δ - g 0)‖)
      (𝓝[≠] 0) (𝓝 (Real.exp ((K : ℝ) * |t|) * ‖f x₀‖)) := by
    have h0 : g 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz f hf) x₀
    simpa [slope_def_module, h0] using
      ((hasDerivAt_iff_tendsto_slope.mp (hg 0)).norm).const_mul (Real.exp ((K : ℝ) * |t|))
  refine le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun δ _ ↦ ?_)
  have hlip : ‖g (t + δ) - g t‖ ≤ Real.exp ((K : ℝ) * |t|) * ‖g δ - g 0‖ := by
    dsimp only [g]; rw [Flow.map_add (TauCeti.flowOfLipschitz f hf) t δ x₀]
    conv_lhs => arg 1; arg 2; rw [← Flow.map_zero_apply (TauCeti.flowOfLipschitz f hf) x₀]
    simpa [dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le] using
      (TauCeti.lipschitzWith_flowOfLipschitz hf t).dist_le_mul
        (TauCeti.flowOfLipschitz f hf δ x₀) (TauCeti.flowOfLipschitz f hf 0 x₀)
  dsimp only; rw [norm_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left hlip (norm_nonneg _)).trans_eq (by ring)

/-- **Banach-Space Order-2 Local Error for `TauCeti.flowOfLipschitz`**: for any explicit,
node-consistent `T` with `T.IsOrderTwo` and `C^{1,1}` field `f`, there exists `C_loc ≥ 0`
such that `‖T.explicitStep f h x₀ - TauCeti.flowOfLipschitz f hf h x₀‖ ≤ C_loc * h ^ 3`
for all `h ∈ (0, h₀]`. -/
theorem exists_explicitStep_flowOfLipschitz_local_error_le [CompleteSpace E] {s : ℕ}
    {T : ButcherTableau s} (hT : T.IsExplicit) (hnc : T.IsNodeConsistent) (hord : T.IsOrderTwo)
    {f : E → E} {K K₂ : NNReal} (hf : LipschitzWith K f) (hf_diff : Differentiable ℝ f)
    (hf'_lip : LipschitzWith K₂ (fderiv ℝ f)) (h₀ : ℝ) (x₀ : E) :
    ∃ C_loc ≥ 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ →
      ‖T.explicitStep f h x₀ - TauCeti.flowOfLipschitz f hf h x₀‖ ≤ C_loc * h ^ 3 := by
  let M₀ : ℝ := Real.exp ((K : ℝ) * max h₀ 0) * ‖f x₀‖
  refine ⟨orderTwoLocalConst T K K₂ (max h₀ 0) M₀,
    orderTwoLocalConst_nonneg T K K₂ (le_max_right _ _)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), fun {h} hh ↦ ?_⟩
  have hh_max : h ∈ Set.Ioc 0 (max h₀ 0) := ⟨hh.1, hh.2.trans (le_max_left _ _)⟩
  have hM₀ : ∀ t ∈ Set.Icc 0 h, ‖f (TauCeti.flowOfLipschitz f hf t x₀)‖ ≤ M₀ := fun t ht ↦ by
    refine (norm_f_flowOfLipschitz_le hf x₀ t).trans ?_
    have habs : |t| ≤ max h₀ 0 := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hh_max.2
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left habs K.coe_nonneg)) (norm_nonneg _)
  have hy0 := Flow.map_zero_apply (TauCeti.flowOfLipschitz f hf) x₀
  simpa [orderTwoLocalConst, hy0] using norm_explicitStep_local_error_le hT hnc hord hf hf_diff
    hf'_lip hh_max (fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hf x₀ t).hasDerivWithinAt) hM₀

/-- **Banach-Space Order-2 Global Convergence** (`manuscript.tex` lines 669 & 1124):
for any explicit, node-consistent Butcher tableau `T` with `T.IsOrderTwo` (with NO `[0, 1]`
restriction on `T.nodes` and NO `[FiniteDimensional]` assumption on `E`) and any `C^{1,1}` vector
field `f`, there exists `C_glob ≥ 0` such that for all `h ∈ (0, h₀]`, `y₀ : E`, and `n : ℕ`
with `(n : ℝ) * h ≤ T_end`, the global error satisfies
`‖(T.explicitStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤`
`exp(Λ * (n * h)) * ‖y₀ - x₀‖ + C_glob * h ^ 2`. -/
theorem exists_explicitStep_iterate_sub_flowOfLipschitz_le [CompleteSpace E] {s : ℕ}
    {T : ButcherTableau s} (hT : T.IsExplicit) (hnc : T.IsNodeConsistent) (hord : T.IsOrderTwo)
    {f : E → E} {K K₂ : NNReal} (hf : LipschitzWith K f) (hf_diff : Differentiable ℝ f)
    (hf'_lip : LipschitzWith K₂ (fderiv ℝ f)) (h₀ T_end : ℝ) (x₀ : E) :
    ∃ C_glob ≥ 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ → ∀ (y₀ : E) {n : ℕ}, (n : ℝ) * h ≤ T_end →
      let Λ : ℝ := T.weightNorm * (K : ℝ) * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
      ‖(T.explicitStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
        Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C_glob * h ^ 2 := by
  let M₀ : ℝ := Real.exp ((K : ℝ) * max T_end 0) * ‖f x₀‖
  let C_loc : ℝ := orderTwoLocalConst T K K₂ (max h₀ 0) M₀
  let Λ_bd : ℝ := T.weightNorm * (K : ℝ) * (1 + max h₀ 0 * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
  have hC_loc_nn : 0 ≤ C_loc := orderTwoLocalConst_nonneg T K K₂ (le_max_right _ _)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hΛ_bd_nn : 0 ≤ Λ_bd := mul_nonneg (mul_nonneg T.weightNorm_nonneg K.coe_nonneg)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg
      (mul_nonneg (le_max_right _ _) T.rowSumNorm_nonneg) K.coe_nonneg)) _)
  refine ⟨C_loc * gronwallEnvelope Λ_bd (max T_end 0),
    mul_nonneg hC_loc_nn (gronwallEnvelope_nonneg hΛ_bd_nn (le_max_right _ _)), ?_⟩
  intro h hh y₀ n hnT Λ
  have hΛ_eq : Λ_bd = Λ := by simp [Λ_bd, Λ, max_eq_left (hh.1.le.trans hh.2)]
  have hΛ_nn : 0 ≤ Λ := hΛ_eq ▸ hΛ_bd_nn
  have hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T_end - τ),
      ‖localTruncationDefect (T.explicitStep f) (TauCeti.flowOfLipschitz f hf) τ
        (TauCeti.flowOfLipschitz f hf t x₀)‖ ≤ C_loc * τ ^ 3 := fun τ hτ t ht ↦ by
    let z : ℝ → E := fun u ↦ TauCeti.flowOfLipschitz f hf u (TauCeti.flowOfLipschitz f hf t x₀)
    have hz0 := Flow.map_zero_apply (TauCeti.flowOfLipschitz f hf)
      (TauCeti.flowOfLipschitz f hf t x₀)
    have hM₀_z : ∀ u ∈ Set.Icc 0 τ, ‖f (z u)‖ ≤ M₀ := fun u hu ↦ by
      rw [show z u = TauCeti.flowOfLipschitz f hf (u + t) x₀ from
        (Flow.map_add (TauCeti.flowOfLipschitz f hf) u t x₀).symm]
      refine (norm_f_flowOfLipschitz_le hf x₀ (u + t)).trans ?_
      rw [abs_of_nonneg (add_nonneg hu.1 ht.1)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [hu.2, ht.2, le_max_left T_end 0]) K.coe_nonneg)) (norm_nonneg _)
    rw [localTruncationDefect_apply]
    simpa only [z, hz0, C_loc, orderTwoLocalConst] using norm_explicitStep_local_error_le hT hnc
      hord hf hf_diff hf'_lip ⟨hτ.1, hτ.2.trans (le_max_left _ _)⟩
      (fun u _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hf _ u).hasDerivWithinAt) hM₀_z
  have hconv := norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope hf y₀ x₀
    (T.hasLipschitzIncrement_explicitStep K.coe_nonneg
      (fun u v ↦ by simpa [dist_eq_norm] using hf.dist_le_mul u v) h₀)
    hΛ_nn hC_loc_nn hloc hh hnT
  have henv_le : gronwallEnvelope Λ (n * h) ≤ gronwallEnvelope Λ_bd (max T_end 0) := by
    rw [hΛ_eq, max_eq_left ((mul_nonneg (Nat.cast_nonneg n) hh.1.le).trans hnT)]
    rcases hΛ_nn.eq_or_lt with hΛ0 | hΛ_pos
    · simp [← hΛ0, hnT]
    · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hnT hΛ_nn)) 1) hΛ_nn
  refine hconv.trans (add_le_add le_rfl ?_)
  rw [mul_assoc, mul_comm (h ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv_le hC_loc_nn) (sq_nonneg h)

end BanachOrderTwoConvergence

end ButcherTableau

end Papers.arxiv_2402_12140
