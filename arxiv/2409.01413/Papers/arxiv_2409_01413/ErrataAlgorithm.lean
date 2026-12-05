module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.ErrataBasic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Algorithm and Drift Counterexamples for Compiled Source Discrepancies in PIHT

This module formalizes concrete counterexamples on `EuclideanSpace ℝ (Fin n)` with globally
smooth, Lipschitz-gradient objectives for Proposition 2, Definition 4, Algorithm 1 (`γ ∈ (0, 1)`),
Lemma 4 (full-norm clipping), `\eqref{cond_delta_b}` at `0`, and expected Lyapunov drift under
support dropping in `arXiv:2409.01413` (`main_rev_coap.tex`). All results are proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2409_01413.errata_prop2_unglued`: Counterexample showing that the unglued
  second inequality of Proposition 2 fails on a globally `1`-smooth bounded objective.
- `Papers.arxiv_2409_01413.errata_modelAccurate_quadratic_small_delta`: Counterexample showing
  that Definition 4's `δ^2` model-accuracy bound fails on `f(x) = (1/2) ‖x‖^2` for small `δ > 0`.
- `Papers.arxiv_2409_01413.errata_gamma_lt_one_inverts_radius`: Counterexample showing that
  `γ ∈ (0, 1)` shrinks `nextRadius` on accepted steps and expands it on rejected steps.
- `Papers.arxiv_2409_01413.errata_lemma4_full_clipping_rejected`: Counterexample showing that
  full-norm clipping can violate the literal acceptance test `IsAcceptedLiteral` under the
  hypotheses of Lemma 4.
- `Papers.arxiv_2409_01413.errata_thm2_cond_delta_b_impossible_at_zero`: Proof that the
  step-comparison condition `\eqref{cond_delta_b}` is impossible at `x = 0` for any `f`.
- `Papers.arxiv_2409_01413.errata_thm2_support_drop_positive_drift`: Single-step expected
  Lyapunov drift counterexample showing positive expected drift when noisy support-dropping steps
  have nonzero probability.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### 4. Proposition 2 unglued evaluation (Section 3, lines 487–494) -/

section Proposition2Erratum

private lemma errataProp2_hasGradientAt (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (v 0))
      (errataVec2 (Real.cos (u 0)) 0) u := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ))
  have he0 : ∀ v : EuclideanSpace ℝ (Fin 2), e0 v = v 0 := fun v ↦ by
    simp [e0, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.single_apply]
  have hc0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) e0 u := by
    have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) = ⇑e0 := funext fun v ↦ (he0 v).symm
    rw [hfun]; exact e0.hasFDerivAt
  have hcomp := (Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u hc0
  have hf_eq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (v 0)) =
      Real.sin ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) := rfl
  rw [hasGradientAt_iff_hasFDerivAt, hf_eq]
  convert hcomp using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [he0, errataVec2_zero, errataVec2_one]; ring

private lemma errataProp2_lipschitzWith :
    LipschitzWith 1 (gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (v 0))) := by
  have hgrad_eq : ∀ u, gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (v 0)) u =
      errataVec2 (Real.cos (u 0)) 0 := fun u ↦ (errataProp2_hasGradientAt u).gradient
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hgrad_eq, hgrad_eq,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, errataVec2_zero, errataVec2_one, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hcos : |Real.cos (u 0) - Real.cos (v 0)| ≤ |u 0 - v 0| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (u 0) (v 0)
  have hsq : (Real.cos (u 0) - Real.cos (v 0)) ^ 2 ≤ (u 0 - v 0) ^ 2 :=
    sq_le_sq.mpr hcos
  linarith [sq_nonneg (u 1 - v 1)]

private lemma errataProp2_isModelAccurate :
    IsModelAccurate 2 2 1 ({1} : Finset (Fin 2))
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (v 0)) 0
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]) := by
  let g : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hgrad_eq : ∀ u, gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (v 0)) u =
      errataVec2 (Real.cos (u 0)) 0 := fun u ↦ (errataProp2_hasGradientAt u).gradient
  rw [isModelAccurate_iff]
  intro z _
  refine ⟨?_, ?_⟩
  · rw [hgrad_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : (errataVec2 (Real.cos (z 0)) 0 - g) 0 = Real.cos (z 0) - 1 := by
      simp [g, errataVec2_zero]
    have h1 : (errataVec2 (Real.cos (z 0)) 0 - g) 1 = 0 := by
      simp [g, errataVec2_one]
    rw [h0, h1, zero_pow (by decide), add_zero]
    have hbd : |Real.cos (z 0) - 1| ≤ 2 := by
      have hc := Real.cos_le_one (z 0)
      have hc' := Real.neg_one_le_cos (z 0)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (Real.cos (z 0) - 1) ^ 2 ≤ 4 := by
      rw [← sq_abs (Real.cos (z 0) - 1)]
      nlinarith [abs_nonneg (Real.cos (z 0) - 1), hbd]
    linarith
  · have hinner : ⟪g, z - 0⟫_ℝ = z 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g]
    have hsin : |Real.sin (z 0) - z 0| ≤ 2 * |z 0| := by
      calc |Real.sin (z 0) - z 0|
          ≤ |Real.sin (z 0)| + |z 0| := abs_sub _ _
        _ ≤ |z 0| + |z 0| := add_le_add (Real.abs_sin_le_abs) le_rfl
        _ = 2 * |z 0| := by ring
    have hz0_le : |z 0| ≤ ‖z - 0‖ := by
      have hsq : (z 0) ^ 2 ≤ ‖z - 0‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [sub_zero]
        linarith [sq_nonneg (z 1)]
      exact abs_le.mpr ⟨by nlinarith [norm_nonneg (z - 0)], by nlinarith [norm_nonneg (z - 0)]⟩
    have h0 : WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [h0, Real.sin_zero, sub_zero,
      show (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] = g from rfl, hinner]
    calc |Real.sin (z 0) - z 0|
        ≤ 2 * |z 0| := hsin
      _ ≤ 2 * ‖z - 0‖ := by gcongr
      _ = 2 * ‖z - 0‖ * 1 ^ 2 := by ring

/-- Counterexample showing that the literal unglued second inequality of Proposition 2 fails even
for a bounded, globally `1`-smooth objective: on `EuclideanSpace ℝ (Fin 2)` with `I = {1}`,
`x = 0`, `g = (1, 0)^T`, `δ = 1`, `κf = 2`, `κg = 2`, and `f(u) = Real.sin (u 0)`,
`IsModelAccurate 2 2 1 {1} f 0 g` holds globally, yet at `y = (π / 2, 0)^T` we have
`‖subspaceProj {1} (y - x)‖ = 0 ≤ 1` and
`|f y - f x - ⟪subspaceProj {1} g, subspaceProj {1} (y - x)⟫_ℝ| = 1 > 0`. -/
theorem errata_prop2_unglued :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ Real.sin (u 0)
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let I : Finset (Fin 2) := {1}
    let y : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.pi / 2, 0]
    Differentiable ℝ f ∧
      LipschitzWith 1 (gradient f) ∧
      IsModelAccurate 2 2 1 I f x g ∧
      ‖subspaceProj I (y - x)‖ = 0 ∧
      ‖subspaceProj I (y - x)‖ ≤ 1 ∧
      |f y - f x - ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ| = 1 ∧
      (2 : ℝ) * ‖subspaceProj I (y - x)‖ * (1 : ℝ) ^ 2 = 0 ∧
      ¬ (|f y - f x - ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ| ≤
        2 * ‖subspaceProj I (y - x)‖ * (1 : ℝ) ^ 2) := by
  intro f x g I y
  have hDiff : Differentiable ℝ f := fun u ↦ (errataProp2_hasGradientAt u).differentiableAt
  have hy_proj : subspaceProj I (y - x) = 0 := by
    ext i; fin_cases i <;> simp [I, y, x]
  have hy_proj_norm : ‖subspaceProj I (y - x)‖ = 0 := by rw [hy_proj, norm_zero]
  have hdiff_val : |f y - f x - ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ| = 1 := by
    rw [hy_proj, inner_zero_right, sub_zero]
    simp [f, x, y]
  have hrhs : (2 : ℝ) * ‖subspaceProj I (y - x)‖ * (1 : ℝ) ^ 2 = 0 := by rw [hy_proj_norm]; ring
  have hfail : ¬ (|f y - f x - ⟪subspaceProj I g, subspaceProj I (y - x)⟫_ℝ| ≤
      2 * ‖subspaceProj I (y - x)‖ * (1 : ℝ) ^ 2) := by
    rw [hdiff_val, hrhs]; norm_num
  exact ⟨hDiff, errataProp2_lipschitzWith, errataProp2_isModelAccurate, hy_proj_norm,
    by rw [hy_proj_norm]; norm_num, hdiff_val, hrhs, hfail⟩

end Proposition2Erratum

/-! ### 5. Definition 4 `δ_k^2` scaling on smooth quadratics (Section 3, line 482) -/

section ModelAccurateQuadraticErratum

/-- Impossibility of `IsModelAccurate` for small `δ > 0` on the `1`-smooth strictly convex
quadratic `f(x) = (1 / 2) * ‖x‖ ^ 2`: for any `κf > 0`, any `0 < δ < 1 / (2 * κf)`, any nonempty
`I : Finset (Fin n)`, any `x`, and every gradient model `g`, `¬ IsModelAccurate κf κg δ I f x g`.
-/
theorem errata_modelAccurate_quadratic_small_delta {n : ℕ} {κf κg δ : ℝ} (hκf : 0 < κf)
    (hδ : 0 < δ) (hδ_small : δ < 1 / (2 * κf)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (x g : EuclideanSpace ℝ (Fin n)) :
    ¬ IsModelAccurate κf κg δ I (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      x g := by
  intro hAcc
  obtain ⟨i, hi⟩ := hI
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_proj : subspaceProj I e = e := by
    ext j
    by_cases hj : j ∈ I
    · simp [hj]
    · have hne : j ≠ i := fun hji ↦ hj (hji ▸ hi)
      simp [e, hj, hne]
  let yPlus : EuclideanSpace ℝ (Fin n) := x + δ • e
  let yMinus : EuclideanSpace ℝ (Fin n) := x - δ • e
  have hproj_plus : ‖subspaceProj I (yPlus - x)‖ ≤ δ := by
    have hsub : yPlus - x = δ • e := by simp [yPlus]
    rw [hsub, subspaceProj_smul, he_proj, norm_smul, Real.norm_of_nonneg hδ.le, he_norm, mul_one]
  have hproj_minus : ‖subspaceProj I (yMinus - x)‖ ≤ δ := by
    have hsub : yMinus - x = (-δ) • e := by simp [yMinus, neg_smul]
    rw [hsub, subspaceProj_smul, he_proj, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hδ.le, he_norm, mul_one]
  have hnorm_plus : ‖yPlus - x‖ = δ := by
    have hsub : yPlus - x = δ • e := by simp [yPlus]
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ.le, he_norm, mul_one]
  have hnorm_minus : ‖yMinus - x‖ = δ := by
    have hsub : yMinus - x = -(δ • e) := by simp [yMinus]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, he_norm, mul_one]
  have hacc_plus := (isModelAccurate_iff.mp hAcc yPlus hproj_plus).2
  have hacc_minus := (isModelAccurate_iff.mp hAcc yMinus hproj_minus).2
  rw [hnorm_plus] at hacc_plus
  rw [hnorm_minus] at hacc_minus
  have hquad_id : ((1 / 2 : ℝ) * ‖yPlus‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪g, yPlus - x⟫_ℝ) +
      ((1 / 2 : ℝ) * ‖yMinus‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪g, yMinus - x⟫_ℝ) = δ ^ 2 := by
    have hsum_vec : (yPlus - x) + (yMinus - x) = 0 := by simp [yPlus, yMinus]
    have hpar_plus : ‖yPlus‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, δ • e⟫_ℝ + ‖δ • e‖ ^ 2 := by
      simpa [yPlus] using norm_add_sq_real x (δ • e)
    have hpar_minus : ‖yMinus‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, δ • e⟫_ℝ + ‖δ • e‖ ^ 2 := by
      simpa [yMinus] using norm_sub_sq_real x (δ • e)
    have hde_norm : ‖δ • e‖ ^ 2 = δ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, he_norm, mul_one]
    have hinner_cancel : ⟪g, yPlus - x⟫_ℝ + ⟪g, yMinus - x⟫_ℝ = 0 := by
      rw [← inner_add_right, hsum_vec, inner_zero_right]
    linarith
  have hcomb : δ ^ 2 ≤ 2 * κf * δ ^ 3 := by
    have h1 := le_trans (le_abs_self _) hacc_plus
    have h2 := le_trans (le_abs_self _) hacc_minus
    linarith
  have hlt : 2 * κf * δ < 1 := (lt_div_iff₀' (by positivity : 0 < 2 * κf)).mp hδ_small
  have hcontra : 2 * κf * δ ^ 3 < δ ^ 2 := by
    have : 2 * κf * δ ^ 3 = (2 * κf * δ) * δ ^ 2 := by ring
    rw [this]
    exact mul_lt_of_lt_one_left (sq_pos_of_pos hδ) hlt
  linarith

end ModelAccurateQuadraticErratum

/-! ### 6. Algorithm 1 `γ ∈ (0, 1)` inversion and Lemma 4 full-norm clipping -/

section AlgorithmAndLemma4Errata

/-- For `0 < γ < 1` and `0 < δ ≤ δmax`, the literal trust-region update `nextRadius` shrinks on
accepted steps (`nextRadius γ δmax δ true < δ`) and expands on rejected steps
(`δ < nextRadius γ δmax δ false`), exceeding `δmax` when `δ = δmax`. -/
theorem errata_gamma_lt_one_inverts_radius {γ δmax δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ : 0 < δ) (_hδmax : δ ≤ δmax) :
    nextRadius γ δmax δ true ≤ γ * δ ∧
      nextRadius γ δmax δ true < δ ∧
      δ < nextRadius γ δmax δ false ∧
      δmax < nextRadius γ δmax δmax false := by
  have hγ_inv : 1 < γ⁻¹ := one_lt_inv₀ hγ0 |>.mpr hγ1
  have htrue_le : nextRadius γ δmax δ true ≤ γ * δ := by
    rw [nextRadius_true]; exact min_le_left _ _
  have htrue_lt : nextRadius γ δmax δ true < δ :=
    lt_of_le_of_lt htrue_le (mul_lt_of_lt_one_left hδ hγ1)
  have hfalse_gt : δ < nextRadius γ δmax δ false := by
    rw [nextRadius_false]; exact lt_mul_of_one_lt_left hδ hγ_inv
  have hmax_lt : δmax < nextRadius γ δmax δmax false := by
    rw [nextRadius_false]; exact lt_mul_of_one_lt_left (lt_of_lt_of_le hδ _hδmax) hγ_inv
  exact ⟨htrue_le, htrue_lt, hfalse_gt, hmax_lt⟩

/-- Counterexample showing that full-norm clipping (`clippedStepScale α δ g`) can violate the
literal acceptance test `IsAcceptedLiteral` under every hypothesis of Lemma 4: on
`EuclideanSpace ℝ (Fin 2)` with `K = 1`, `f(u) = -100 * u 0 + 10000 * u 1`, `x = (1, 0)^T`,
`g = (-100, 10000)^T`, `α = 1`, `δ = δmax = 1 / 4`, `η₁ = 1 / 2`, `η₂ = 24`, `εf = 1`,
`κf = 8`, `κg = 1`, `I = {0}` from `σ = Equiv.refl (Fin 2)`, we have
`δ ≤ min (1 / η₂) ((1 - η₁) / (2 * εf + κf * δmax)) * ‖subspaceProj I g‖`, exact accuracy
conditions hold, and yet `¬ IsAcceptedLiteral (1 / 2) 24 (1 / 4) I g (f x) (f xHat)`. -/
theorem errata_lemma4_full_clipping_rejected :
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (-100 : ℝ) * u 0 + 10000 * u 1
    let g : EuclideanSpace ℝ (Fin 2) := gradient f x
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let I := topKIndices 1 σ
    let xHat := pihtTrialPoint 1 (1 / 4) I x g
    x ∈ sparseSet 2 1 ∧
      Differentiable ℝ f ∧
      LipschitzWith 0 (gradient f) ∧
      σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (1 / 4) x g)) ∧
      I = {0} ∧
      IsFuncEstimateAccurate 1 (1 / 4) f x xHat (f x) (f xHat) ∧
      IsModelAccurate 8 1 (1 / 4) I f x g ∧
      (1 / 4 : ℝ) ≤ min (1 / (24 : ℝ)) ((1 - 1 / 2) / (2 * 1 + 8 * (1 / 4))) *
        ‖subspaceProj I g‖ ∧
      ¬ IsAcceptedLiteral (1 / 2) 24 (1 / 4) I g (f x) (f xHat) := by
  intro x f g σ I xHat
  have hf_eq : f = errataCoordLinear (-100) 10000 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hgrad_eq : ∀ u, gradient f u = errataVec2 (-100) 10000 :=
    hf_eq ▸ errataCoordLinear_gradient_eq (-100) 10000
  have hg_eq : g = errataVec2 (-100) 10000 := hgrad_eq x
  have hDiff : Differentiable ℝ f := hf_eq ▸ errataCoordLinear_differentiable (-100) 10000
  have hLip : LipschitzWith 0 (gradient f) :=
    hf_eq ▸ errataCoordLinear_lipschitzWith_gradient (-100) 10000
  have hinact : inactiveSet x = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_feas : x ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hg_norm_sq : ‖g‖ ^ 2 = 100010000 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg_eq]
    norm_num [errataVec2_zero, errataVec2_one]
  have hg_norm_ge : 10000 < ‖g‖ := by nlinarith [norm_nonneg g]
  have hscale : clippedStepScale 1 (1 / 4) g = (1 / 4 : ℝ) / ‖g‖ :=
    clippedStepScale_eq_div_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hg_norm_ge; linarith)
      (by linarith)
  have hsort : σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (1 / 4) x g)) := by
    have hsc_pos : 0 < clippedStepScale 1 (1 / 4) g := by
      rw [hscale]; exact div_pos (by norm_num) (by linarith)
    have hsc_lt : clippedStepScale 1 (1 / 4) g < 1 / 40000 := by
      rw [hscale, div_lt_iff₀ (by linarith)]; linarith
    have hp0 : pihtClippedPoint 1 (1 / 4) x g 0 = 1 + 100 * clippedStepScale 1 (1 / 4) g := by
      rw [pihtClippedPoint_apply, hg_eq]; simp [x, errataVec2_zero]; ring
    have hp1 : pihtClippedPoint 1 (1 / 4) x g 1 = -(10000 * clippedStepScale 1 (1 / 4) g) := by
      rw [pihtClippedPoint_apply, hg_eq]; simp [x, errataVec2_one]; ring
    refine errataRefl_mem_sortingPerms_absVec_fin_two ?_
    rw [hp0, hp1, abs_neg, abs_of_pos (by nlinarith), abs_of_pos (by nlinarith)]
    nlinarith
  have hI : I = {0} := by ext i; fin_cases i <;> simp [I, σ, mem_topKIndices_iff]
  have hF_acc : IsFuncEstimateAccurate 1 (1 / 4) f x xHat (f x) (f xHat) := by
    rw [isFuncEstimateAccurate_iff]; norm_num
  have hM_acc : IsModelAccurate 8 1 (1 / 4) I f x g := by
    rw [hg_eq, hf_eq]
    exact errataCoordLinear_isModelAccurate 8 1 (1 / 4) (by norm_num) zero_le_one (by norm_num) I
      (-100) 10000 x
  have hgI_norm : ‖subspaceProj I g‖ = 100 := by
    have hsq : ‖subspaceProj I g‖ ^ 2 = 10000 := by
      rw [norm_subspaceProj_sq, hI, Finset.sum_singleton, hg_eq]; norm_num [errataVec2_zero]
    nlinarith [norm_nonneg (subspaceProj I g)]
  have hcond : (1 / 4 : ℝ) ≤ min (1 / (24 : ℝ)) ((1 - 1 / 2) / (2 * 1 + 8 * (1 / 4))) *
      ‖subspaceProj I g‖ := by
    rw [hgI_norm]; norm_num
  have hnot_acc : ¬ IsAcceptedLiteral (1 / 2) 24 (1 / 4) I g (f x) (f xHat) := by
    rw [isAcceptedLiteral_iff, hgI_norm]
    rintro ⟨h1, _⟩
    have hxHat0 : xHat 0 = 1 + 25 / ‖g‖ := by
      dsimp only [xHat]
      rw [pihtTrialPoint_apply, ite_eq_left (by rw [hI]; simp), hscale, hg_eq]
      simp [x, errataVec2_zero]; ring
    have hxHat1 : xHat 1 = 0 := by simp [xHat, hI]
    have hdiff_val : f x - f xHat = 2500 / ‖g‖ := by
      simp [f, x, hxHat0, hxHat1]; ring
    rw [hdiff_val] at h1
    have h2 : (1 / 2 : ℝ) * (100 * (1 / 4)) ≤ 2500 / ‖g‖ := (le_div_iff₀ (by norm_num)).mp h1
    have h2' : (25 / 2 : ℝ) ≤ 2500 / ‖g‖ := by linarith
    have h3 : (25 / 2 : ℝ) * ‖g‖ ≤ 2500 := (le_div_iff₀ (by linarith)).mp h2'
    linarith
  exact ⟨hx_feas, hDiff, hLip, hsort, hI, hF_acc, hM_acc, hcond, hnot_acc⟩

end AlgorithmAndLemma4Errata

/-! ### 7. Theorem 3 `\eqref{cond_delta_b}` at `x = 0` and support-dropping positive drift -/

section Theorem2Errata

/-- Impossibility of `\eqref{cond_delta_b}` at `x = 0`: for any `1 ≤ K`, `α > 0`, `δ > 0`,
`κf > 0`, `δmax > 0`, any support `I`, and any objective `f`, the literal threshold `a` satisfies
`a * ‖0 - pihtTrialPoint α δ I 0 (gradient f 0)‖ < δ`, because the projected clipped step has
norm at most `δ` while `a < 1 / 2`. -/
theorem errata_thm2_cond_delta_b_impossible_at_zero {n K : ℕ} (hK : 1 ≤ K) {α δ κf δmax : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hκf : 0 < κf) (hδmax : 0 < δmax) (I : Finset (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    let a := 1 / (2 * α * κf * δmax + 2 * Real.sqrt K)
    a * ‖(0 : EuclideanSpace ℝ (Fin n)) - pihtTrialPoint α δ I 0 (gradient f 0)‖ < δ := by
  intro a
  have hsqrt : (1 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hden : 2 < 2 * α * κf * δmax + 2 * Real.sqrt K := by
    have hpos : 0 < 2 * α * κf * δmax := by positivity
    linarith
  have ha_lt : a < 1 / 2 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have ha_pos : 0 < a := one_div_pos.mpr (by linarith)
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin n)) - pihtTrialPoint α δ I 0 (gradient f 0)‖ ≤ δ := by
    have hsub : (0 : EuclideanSpace ℝ (Fin n)) - pihtTrialPoint α δ I 0 (gradient f 0) =
        subspaceProj I (clippedStepScale α δ (gradient f 0) • gradient f 0) := by
      ext i; by_cases hi : i ∈ I <;> simp [pihtTrialPoint_apply, hi]
    rw [hsub]
    exact (norm_subspaceProj_le I _).trans (norm_clippedStepScale_smul_le hα.le hδ.le _)
  calc a * ‖(0 : EuclideanSpace ℝ (Fin n)) - pihtTrialPoint α δ I 0 (gradient f 0)‖
      ≤ a * δ := mul_le_mul_of_nonneg_left hnorm ha_pos.le
    _ < (1 / 2 : ℝ) * δ := mul_lt_mul_of_pos_right ha_lt hδ
    _ < δ := by linarith

private lemma errataSupportDrop_hasGradientAt (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ 10 * Real.sin (v 1))
      (errataVec2 0 (10 * Real.cos (u 1))) u := by
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (1 : ℝ))
  have he1 : ∀ v : EuclideanSpace ℝ (Fin 2), e1 v = v 1 := fun v ↦ by
    simp [e1, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  have hc1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) e1 u := by
    have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) = ⇑e1 := funext fun v ↦ (he1 v).symm
    rw [hfun]; exact e1.hasFDerivAt
  have hcomp := ((Real.hasDerivAt_sin (u 1)).const_mul 10).comp_hasFDerivAt u hc1
  have hf_eq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ 10 * Real.sin (v 1)) =
      (fun y : ℝ ↦ 10 * Real.sin y) ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) := rfl
  rw [hasGradientAt_iff_hasFDerivAt, hf_eq]
  convert hcomp using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [he1, errataVec2_zero, errataVec2_one]; ring

private lemma errataSupportDrop_lipschitzWith :
    LipschitzWith 10 (gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ 10 * Real.sin (v 1))) := by
  have hgrad_eq : ∀ u, gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ 10 * Real.sin (v 1)) u =
      errataVec2 0 (10 * Real.cos (u 1)) := fun u ↦ (errataSupportDrop_hasGradientAt u).gradient
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, hgrad_eq, hgrad_eq,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)),
    mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, errataVec2_zero, errataVec2_one, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have hcos : |Real.cos (u 1) - Real.cos (v 1)| ≤ |u 1 - v 1| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (u 1) (v 1)
  have hsq : (Real.cos (u 1) - Real.cos (v 1)) ^ 2 ≤ (u 1 - v 1) ^ 2 :=
    sq_le_sq.mpr hcos
  have h100 : (10 * Real.cos (u 1) - 10 * Real.cos (v 1)) ^ 2 =
      10 ^ 2 * (Real.cos (u 1) - Real.cos (v 1)) ^ 2 := by ring
  rw [h100]
  nlinarith [sq_nonneg (u 0 - v 0)]

private lemma errataSupportDrop_dPhiBad_ge {γ ν δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hν0 : 0 < ν) (hν1 : ν < 1) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 10 * Real.sin (u 1)
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(6 / 5 : ℝ) * δ, 0]
    let gBad : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
    let xHatBad := pihtTrialPoint 1 δ (topKIndices 1 (Equiv.swap (0 : Fin 2) 1)) x gBad
    let dPhiBad := ν * (f (nextIterate x xHatBad true) - f x) +
      (1 - ν) * ((nextRadius γ 1 δ true) ^ 2 - δ ^ 2)
    ν * (20 / (Real.pi * Real.sqrt 2)) * δ - (1 - ν) * δ ^ 2 ≤ dPhiBad := by
  intro f x gBad xHatBad dPhiBad
  have hIBad : topKIndices 1 (Equiv.swap (0 : Fin 2) 1) = {1} := by
    ext i; fin_cases i <;> simp [mem_topKIndices_iff]
  have hgBad_norm : ‖gBad‖ = Real.sqrt 2 := by
    have hsq : ‖gBad‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [gBad]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
      (by rw [hsq, Real.sq_sqrt (by norm_num)])
  have hscBad : clippedStepScale 1 δ gBad = δ / Real.sqrt 2 := by
    have hsq2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hle : δ ≤ 1 * ‖gBad‖ := by rw [hgBad_norm, one_mul]; nlinarith
    exact (clippedStepScale_eq_div_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hgBad_norm; linarith) hle).trans (by rw [hgBad_norm])
  have hxHatBad1 : xHatBad 1 = δ / Real.sqrt 2 := by
    dsimp only [xHatBad]
    rw [pihtTrialPoint_apply, ite_eq_left (by rw [hIBad]; simp), hscBad]
    simp [gBad, x]
  have hf_x : f x = 0 := by simp [f, x]
  have hf_xHatBad : 2 / Real.pi * (δ / Real.sqrt 2) ≤ (f xHatBad - f x) / 10 := by
    rw [hf_x, sub_zero]
    simp only [f, hxHatBad1]
    have hmul : 10 * Real.sin (δ / Real.sqrt 2) / 10 = Real.sin (δ / Real.sqrt 2) := by ring
    rw [hmul]
    have hsq2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have harg_nonneg : 0 ≤ δ / Real.sqrt 2 := (div_pos hδ0 (by linarith)).le
    have harg_le : δ / Real.sqrt 2 ≤ Real.pi / 2 := by
      have h1 : δ / Real.sqrt 2 ≤ 1 / 2 := (div_le_self hδ0.le hsq2.le).trans hδ_half
      linarith [Real.two_le_pi]
    exact Real.mul_le_sin harg_nonneg harg_le
  have hnext_rad_le : (nextRadius γ 1 δ true) ^ 2 ≥ 0 := sq_nonneg _
  dsimp only [dPhiBad]
  rw [nextIterate_true]
  have hf_step : 20 / (Real.pi * Real.sqrt 2) * δ ≤ f xHatBad - f x := by
    have : 20 / (Real.pi * Real.sqrt 2) * δ = 10 * (2 / Real.pi * (δ / Real.sqrt 2)) := by ring
    linarith
  have h1 : ν * (20 / (Real.pi * Real.sqrt 2) * δ) ≤ ν * (f xHatBad - f x) :=
    mul_le_mul_of_nonneg_left hf_step hν0.le
  have h2 : -(1 - ν) * δ ^ 2 ≤ (1 - ν) * ((nextRadius γ 1 δ true) ^ 2 - δ ^ 2) := by
    nlinarith [sub_pos.mpr hν1, hnext_rad_le]
  linarith

private lemma errataSupportDrop_good_props {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 10 * Real.sin (u 1)
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(6 / 5 : ℝ) * δ, 0]
    let gGood : EuclideanSpace ℝ (Fin 2) := gradient f x
    let IGood := topKIndices 1 (Equiv.refl (Fin 2))
    let xHatGood := pihtTrialPoint 1 δ IGood x gGood
    Equiv.refl (Fin 2) ∈ sortingPerms (absVec (pihtClippedPoint 1 δ x gGood)) ∧
      ¬ IsAcceptedLiteral (1 / 4) (1 / 2) δ IGood gGood (f x) (f xHatGood) := by
  intro f x gGood IGood xHatGood
  have hgGood_eq : gGood = errataVec2 0 10 := by
    rw [show gGood = gradient f x from rfl, (errataSupportDrop_hasGradientAt x).gradient]
    ext i; fin_cases i <;> simp [x, errataVec2_zero, errataVec2_one]
  have hgGood_norm : ‖gGood‖ = 10 := by
    have hsq : ‖gGood‖ ^ 2 = 100 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hgGood_eq]
      norm_num [errataVec2_zero, errataVec2_one]
    nlinarith [norm_nonneg gGood]
  have hscGood : clippedStepScale 1 δ gGood = δ / 10 :=
    clippedStepScale_eq_div_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hgGood_norm; norm_num at hgGood_norm)
      (by rw [hgGood_norm]; linarith)
    |>.trans (by rw [hgGood_norm])
  have hsortGood : Equiv.refl (Fin 2) ∈ sortingPerms (absVec (pihtClippedPoint 1 δ x gGood)) := by
    have hp0 : pihtClippedPoint 1 δ x gGood 0 = (6 / 5 : ℝ) * δ := by
      rw [pihtClippedPoint_apply, hgGood_eq]; simp [x, errataVec2_zero]
    have hp1 : pihtClippedPoint 1 δ x gGood 1 = -δ := by
      rw [pihtClippedPoint_apply, hscGood, hgGood_eq]; simp [x, errataVec2_one]
    refine errataRefl_mem_sortingPerms_absVec_fin_two ?_
    rw [hp0, hp1, abs_neg, abs_of_pos hδ0, abs_of_pos (by linarith)]
    linarith
  have hIGood : IGood = {0} := by ext i; fin_cases i <;> simp [IGood, mem_topKIndices_iff]
  have hgGoodI : subspaceProj IGood gGood = 0 := by
    rw [hIGood, hgGood_eq]; ext i; fin_cases i <;> simp [errataVec2_zero]
  have haccGood : ¬ IsAcceptedLiteral (1 / 4) (1 / 2) δ IGood gGood (f x) (f xHatGood) := by
    rw [isAcceptedLiteral_iff, hgGoodI, norm_zero]
    intro h
    linarith [h.2]
  exact ⟨hsortGood, haccGood⟩

private lemma errataSupportDrop_bad_props {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 10 * Real.sin (u 1)
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(6 / 5 : ℝ) * δ, 0]
    let gBad : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
    let IBad := topKIndices 1 (Equiv.swap (0 : Fin 2) 1)
    Equiv.swap (0 : Fin 2) 1 ∈ sortingPerms (absVec (pihtClippedPoint 1 δ x gBad)) ∧
      IsAcceptedLiteral (1 / 4) (1 / 2) δ IBad gBad (f x) (f x - 10 * δ) := by
  intro f x gBad IBad
  have hgBad_norm : ‖gBad‖ = Real.sqrt 2 := by
    have hsq : ‖gBad‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [gBad]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
      (by rw [hsq, Real.sq_sqrt (by norm_num)])
  have hscBad : clippedStepScale 1 δ gBad = δ / Real.sqrt 2 := by
    have hsq2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hle : δ ≤ 1 * ‖gBad‖ := by rw [hgBad_norm, one_mul]; nlinarith
    exact (clippedStepScale_eq_div_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hgBad_norm; linarith) hle).trans (by rw [hgBad_norm])
  have hsortBad : Equiv.swap 0 1 ∈ sortingPerms (absVec (pihtClippedPoint 1 δ x gBad)) := by
    have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hsq2_lt' : Real.sqrt 2 < 5 / 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hdiv_pos : 0 < δ / Real.sqrt 2 := div_pos hδ0 (by linarith)
    have hdiv_lt : δ / Real.sqrt 2 < δ := div_lt_self hδ0 hsq2_gt
    have hdiv_gt_3_5 : (3 / 5 : ℝ) * δ < δ / Real.sqrt 2 :=
      (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
    have hp0 : pihtClippedPoint 1 δ x gBad 0 = (6 / 5 : ℝ) * δ - δ / Real.sqrt 2 := by
      rw [pihtClippedPoint_apply, hscBad]; simp [gBad, x]
    have hp1 : pihtClippedPoint 1 δ x gBad 1 = δ / Real.sqrt 2 := by
      rw [pihtClippedPoint_apply, hscBad]; simp [gBad, x]
    refine errataSwap_mem_sortingPerms_absVec_fin_two ?_
    rw [hp0, hp1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  have hIBad : IBad = {1} := by ext i; fin_cases i <;> simp [IBad, mem_topKIndices_iff]
  have hgBadI_norm : ‖subspaceProj IBad gBad‖ = 1 := by
    have hsq : ‖subspaceProj IBad gBad‖ ^ 2 = 1 := by
      rw [norm_subspaceProj_sq, hIBad, Finset.sum_singleton]; norm_num [gBad]
    nlinarith [norm_nonneg (subspaceProj IBad gBad)]
  have haccBad : IsAcceptedLiteral (1 / 4) (1 / 2) δ IBad gBad (f x) (f x - 10 * δ) := by
    rw [isAcceptedLiteral_iff, hgBadI_norm]
    constructor
    · rw [show f x - (f x - 10 * δ) = 10 * δ by ring, one_mul,
        mul_div_cancel_right₀ _ hδ0.ne']
      norm_num
    · nlinarith
  exact ⟨hsortBad, haccBad⟩

/-- Single-step expected Lyapunov drift counterexample for support dropping: on
`EuclideanSpace ℝ (Fin 2)` (`K = 1`), for the `10`-smooth bounded objective
`f(u) = 10 * Real.sin (u 1)` at `x = (6/5 * δ, 0)^T` with `0 < δ ≤ δ₀`, exact gradient
`gGood = (0, 10)^T` with `α = 1`, `η₁ = 1/4`, `η₂ = 1/2` gives `pihtClippedPoint = (6/5 * δ, -δ)^T`
with `|x 0| = 6/5 * δ > δ`, so `IGood = {0}` and `[∇ f(x)]_{IGood} = 0` rejects (`false`),
yielding `dPhiGood = -(1 - ν) * (1 - γ⁻¹ ^ 2) * δ^2 < 0`. Meanwhile, the noisy gradient
`gBad = (1, -1)^T` with noisy values `f0 = f x`, `fs = f x - 10 * δ` selects `IBad = {1}`, accepts
`xHatBad = (0, δ / √2)`, and yields `dPhiBad > 0` of order `δ`. For sufficiently small `δ > 0`,
the expected Lyapunov drift `(1 - pBad) * dPhiGood + pBad * dPhiBad` is strictly positive. -/
theorem errata_thm2_support_drop_positive_drift {θ β γ ν : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 1 < γ) (hν0 : 0 < ν) (hν1 : ν < 1) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 10 * Real.sin (u 1)
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      let x : EuclideanSpace ℝ (Fin 2) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(6 / 5 : ℝ) * δ, 0]
      let gGood : EuclideanSpace ℝ (Fin 2) := gradient f x
      let gBad : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
      let IGood := topKIndices 1 (Equiv.refl (Fin 2))
      let IBad := topKIndices 1 (Equiv.swap 0 1)
      let xHatGood := pihtTrialPoint 1 δ IGood x gGood
      let xHatBad := pihtTrialPoint 1 δ IBad x gBad
      let dPhiGood := ν * (f (nextIterate x xHatGood false) - f x) +
        (1 - ν) * ((nextRadius γ 1 δ false) ^ 2 - δ ^ 2)
      let dPhiBad := ν * (f (nextIterate x xHatBad true) - f x) +
        (1 - ν) * ((nextRadius γ 1 δ true) ^ 2 - δ ^ 2)
      let pBad := (1 - θ) * (1 - β)
      Differentiable ℝ f ∧
        LipschitzWith 10 (gradient f) ∧
        x ∈ sparseSet 2 1 ∧
        Equiv.refl (Fin 2) ∈ sortingPerms (absVec (pihtClippedPoint 1 δ x gGood)) ∧
        Equiv.swap 0 1 ∈ sortingPerms (absVec (pihtClippedPoint 1 δ x gBad)) ∧
        ¬ IsAcceptedLiteral (1 / 4) (1 / 2) δ IGood gGood (f x) (f xHatGood) ∧
        IsAcceptedLiteral (1 / 4) (1 / 2) δ IBad gBad (f x) (f x - 10 * δ) ∧
        0 < (1 - pBad) * dPhiGood + pBad * dPhiBad := by
  intro f
  have hDiff : Differentiable ℝ f :=
    fun u ↦ (errataSupportDrop_hasGradientAt u).differentiableAt
  let pBad : ℝ := (1 - θ) * (1 - β)
  have hpBad : 0 < pBad := mul_pos (sub_pos.mpr hθ1) (sub_pos.mpr hβ1)
  have hpBad_le : pBad < 1 := by
    have : 0 < θ + β - θ * β := by nlinarith
    linarith
  let A : ℝ := pBad * ν * (20 / (Real.pi * Real.sqrt 2))
  let B : ℝ := (1 - pBad) * (1 - ν) * (1 - γ⁻¹ ^ 2) + pBad * (1 - ν)
  have hA_pos : 0 < A := by
    have hpi : 0 < Real.pi * Real.sqrt 2 := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
    exact mul_pos (mul_pos hpBad hν0) (div_pos (by norm_num) hpi)
  have hB_pos : 0 < B := by
    have hγ1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
    have hγ0 : 0 < γ⁻¹ := inv_pos.mpr (zero_lt_one.trans hγ)
    have hsq : γ⁻¹ ^ 2 < 1 := by nlinarith
    have h1 : 0 < (1 - pBad) * (1 - ν) * (1 - γ⁻¹ ^ 2) :=
      mul_pos (mul_pos (sub_pos.mpr hpBad_le) (sub_pos.mpr hν1)) (sub_pos.mpr hsq)
    have h2 : 0 ≤ pBad * (1 - ν) := mul_nonneg hpBad.le (sub_pos.mpr hν1).le
    linarith
  refine ⟨min (1 / 2) (A / (2 * B)), lt_min (by norm_num) (div_pos hA_pos (by positivity)), ?_⟩
  intro δ hδ0 hδ_le x gGood gBad IGood IBad xHatGood xHatBad dPhiGood dPhiBad pBad'
  have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (min_le_left _ _)
  have hδ_AB : δ ≤ A / (2 * B) := hδ_le.trans (min_le_right _ _)
  have hinact : inactiveSet x = {0} := by
    ext i; fin_cases i <;> simp [x]
    linarith
  have hx_feas : x ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hGood := errataSupportDrop_good_props hδ0 hδ_half
  have hBad := errataSupportDrop_bad_props hδ0 hδ_half
  have hdPhiGood : dPhiGood = -(1 - ν) * (1 - γ⁻¹ ^ 2) * δ ^ 2 := by
    dsimp only [dPhiGood]
    rw [nextIterate_false, sub_self, mul_zero, zero_add, nextRadius_false, mul_pow]
    ring
  have hdPhiBad_ge : ν * (20 / (Real.pi * Real.sqrt 2)) * δ - (1 - ν) * δ ^ 2 ≤ dPhiBad :=
    errataSupportDrop_dPhiBad_ge hδ0 hδ_half hν0 hν1
  have hlin_comb : 0 < (1 - pBad') * dPhiGood + pBad' * dPhiBad := by
    have hp_eq : pBad' = pBad := rfl
    rw [hp_eq, hdPhiGood]
    have hmid : (1 - pBad) * (-(1 - ν) * (1 - γ⁻¹ ^ 2) * δ ^ 2) +
        pBad * (ν * (20 / (Real.pi * Real.sqrt 2)) * δ - (1 - ν) * δ ^ 2) =
        A * δ - B * δ ^ 2 := by
      dsimp only [A, B]; ring
    have hAB_step : B * δ ^ 2 ≤ (1 / 2 : ℝ) * (A * δ) := by
      have h1 : B * δ ≤ A / 2 := by
        calc B * δ ≤ B * (A / (2 * B)) := mul_le_mul_of_nonneg_left hδ_AB hB_pos.le
          _ = (B * A) / (B * 2) := by rw [mul_div_assoc', mul_comm 2 B]
          _ = A / 2 := mul_div_mul_left A 2 hB_pos.ne'
      calc B * δ ^ 2 = (B * δ) * δ := by ring
        _ ≤ (A / 2) * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
        _ = (1 / 2 : ℝ) * (A * δ) := by ring
    have hpos_diff : 0 < A * δ - B * δ ^ 2 := by linarith [mul_pos hA_pos hδ0]
    have hle_rhs := mul_le_mul_of_nonneg_left hdPhiBad_ge hpBad.le
    linarith
  exact ⟨hDiff, errataSupportDrop_lipschitzWith, hx_feas, hGood.1, hBad.1,
    hGood.2, hBad.2, hlin_comb⟩

end Theorem2Errata

end Papers.arxiv_2409_01413
