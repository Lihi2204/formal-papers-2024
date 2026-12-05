module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.RandomizedQuantization
public import Papers.arxiv_2405_15593.WeightDecay
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# MicroAdamW Regularized Descent and Non-Convex Convergence

Regularized objective primitives, single-step descent, entrywise $\ell^\infty$ moment and ratio
bounds, momentum-tracking contraction, non-convex convergence theorems, and a 4D non-vacuity
witness for MicroAdamW (`arXiv:2405.15593v1`, Appendix E.4) under standard Lean axioms.

## Main declarations
- `vSqrt`, `uVec`, `weightedNormSq`, `lambdaSeq`, `gradient_regObjective`,
  `microAdamW_regObjective_descent`, `microAdamW_linfty_and_ratio_bounds`.
- `microAdamW_expected_momentum_diff_sq_le`, `microAdamW_regObjective_nonconvex_convergence`,
  `microAdamW_positive_weight_decay_convergence`, `microAdamW_nonconvex_convergence`,
  `exists_microAdamW_positive_weight_decay_instance`.

## Source correspondence
- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v1`, Appendix E.4,
  `\label{ass:quant}`–`\label{ass:var}`, lines 1432–1647): momentum
  tracking (`microAdamW_expected_momentum_diff_sq_le`, lines 1432–1470), regularized descent &
  $\ell^\infty$ ratio (`microAdamW_regObjective_descent`, `microAdamW_linfty_and_ratio_bounds`,
  lines 1557–1585), and non-convex convergence (`microAdamW_regObjective_nonconvex_convergence`,
  `microAdamW_positive_weight_decay_convergence`, `microAdamW_nonconvex_convergence`, lines
  1591–1647).

## Formalization Notes
Appendix E.4 (`MicroAdam_CameraReady.tex`, lines 1432–1647) has four statement discrepancies with
counterexamples in `WeightDecayCounterexamples.lean` (see `README.md#formalization-notes`): (1) line
1443 swaps
$\beta_1$ and $1 - \beta_1$ vs. Algorithm 4 (line 1422), repaired with $\alpha_1 = 1 - \beta_1$ in
`microAdamW_expected_momentum_diff_sq_le`; (2) $\lambda_t$ (`lambdaSeq`, lines 1557–1577) has
$\lambda_0 = 0 < \lambda_1$, repaired on step-frozen
$f(\theta) + \frac{\lambda}{2}\|\theta\|_{\widehat{v}}^2$ in `microAdamW_regObjective_descent`; (3)
$\|\tilde{g}_t\|_\infty \ge c_{s,\infty}$ (lines 1579–1585) allows coordinate decay and omits
$1 - \beta_2$, repaired under entrywise $c_s \le |\tilde{g}_{\tau,i}| \le c_\infty$ in
`microAdamW_linfty_and_ratio_bounds`; and (4) $\widehat{v}_t \to \widehat{v}_{t+1}$ drift (lines
1591–1647) is tracked in `microAdamW_regObjective_nonconvex_convergence`, bounded for $\lambda > 0$
via $R = \max(\|\theta_1\|, B_m / (\lambda c_1))$ and $c_2 - c_1$ in
`microAdamW_positive_weight_decay_convergence`, and specialized to $\lambda = 0$ in
`microAdamW_nonconvex_convergence`.
-/
@[expose] public section
namespace Papers.arxiv_2405_15593
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient
/-! ### Regularized objective primitives and descent lemma -/
section RegularizedPrimitives
variable {d : ℕ}
/-- Entrywise preconditioner root $\widehat{v} = \sqrt{v + \epsilon}$. -/
noncomputable def vSqrt (v : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ Real.sqrt (v i + ε)
/-- Definitional unfolding of `vSqrt`. -/
theorem vSqrt_def (v : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    vSqrt v ε = WithLp.toLp 2 fun i ↦ Real.sqrt (v i + ε) := rfl
/-- Coordinate application of `vSqrt`. -/
@[simp, grind =] theorem vSqrt_apply (v : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (i : Fin d) :
    vSqrt v ε i = Real.sqrt (v i + ε) := rfl
/-- Continuity of `vSqrt` in the second-moment vector $v$. -/
theorem continuous_vSqrt {ε : ℝ} : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ vSqrt v ε) := by
  unfold vSqrt; fun_prop
/-- Weight-decayed momentum direction $u = m + \lambda (\theta \otimes \widehat{v})$. -/
noncomputable def uVec (m θ vHat : EuclideanSpace ℝ (Fin d)) (lam : ℝ) : EuclideanSpace ℝ (Fin d) :=
  m + lam • vecMul θ vHat
/-- Definitional unfolding of `uVec`. -/
theorem uVec_def (m θ vHat : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    uVec m θ vHat lam = m + lam • vecMul θ vHat := rfl
/-- Coordinate application of `uVec`. -/
@[simp, grind =] theorem uVec_apply (m θ vHat : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (i : Fin d) :
    uVec m θ vHat lam i = m i + lam * (θ i * vHat i) := rfl
/-- Weighted squared norm (`⟪θ, vecMul vHat θ⟫_ℝ`). -/
noncomputable def weightedNormSq (θ vHat : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪θ, vecMul vHat θ⟫_ℝ
/-- Definitional unfolding of `weightedNormSq`. -/
theorem weightedNormSq_def (θ vHat : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq θ vHat = ⟪θ, vecMul vHat θ⟫_ℝ := rfl
/-- Coordinate-sum form of `weightedNormSq`. -/
theorem weightedNormSq_eq_sum (θ vHat : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq θ vHat = ∑ i : Fin d, vHat i * (θ i) ^ 2 := by
  rw [weightedNormSq_def, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecMul_apply, RCLike.inner_apply, conj_trivial]; ring
/-- Joint continuity of `weightedNormSq`. -/
theorem continuous_weightedNormSq : Continuous
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ weightedNormSq p.1 p.2) := by
  rw [funext fun p : EuclideanSpace ℝ (Fin d) × _ ↦ weightedNormSq_eq_sum p.1 p.2]; fun_prop
private lemma weightedNormSq_bounds {θ vHat : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (h0 : ∀ i, 0 ≤ vHat i) (hB : ∀ i, vHat i ≤ B) :
    0 ≤ weightedNormSq θ vHat ∧ weightedNormSq θ vHat ≤ B * ‖θ‖ ^ 2 := by
  rw [weightedNormSq_eq_sum, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (h0 i) (sq_nonneg _), Finset.sum_le_sum fun i _ ↦ by
    simp only [Real.norm_eq_abs, sq_abs]; exact mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)⟩
/-- Geometric partial-sum weight-decay schedule
$\lambda_t = \frac{\lambda}{2} \sum_{i=1}^t \left(\frac{1 - q}{2}\right)^i$ ($t \ge 1$,
$\lambda_0 = 0$). -/
noncomputable def lambdaSeq (lam q : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else (lam / 2) * ∑ i ∈ Finset.Icc 1 t, ((1 - q) / 2) ^ i
/-- Definitional unfolding of `lambdaSeq`. -/
theorem lambdaSeq_def (lam q : ℝ) (t : ℕ) : lambdaSeq lam q t =
    if t = 0 then 0 else (lam / 2) * ∑ i ∈ Finset.Icc 1 t, ((1 - q) / 2) ^ i := rfl
/-- Initial value $\lambda_0 = 0$ of `lambdaSeq`. -/
@[simp, grind =] theorem lambdaSeq_zero (lam q : ℝ) : lambdaSeq lam q 0 = 0 := by simp [lambdaSeq]
/-- Value of `lambdaSeq` at $t = 1$. -/
theorem lambdaSeq_one (lam q : ℝ) : lambdaSeq lam q 1 = (lam / 2) * ((1 - q) / 2) := by
  simp [lambdaSeq]
private lemma hasGradientAt_mul_weightedNormSq (c : ℝ) (vHat θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x ↦ c * weightedNormSq x vHat) ((2 * c) • vecMul θ vHat) θ := by
  rw [funext fun x ↦ congrArg (c * ·) (weightedNormSq_eq_sum x vHat), hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin d, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ vHat i * (x i) ^ 2)
      ((2 * (vHat i * θ i)) • EuclideanSpace.proj (𝕜 := ℝ) i) θ := fun i ↦ by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := θ)
    refine (((hp.mul hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply, EuclideanSpace.coe_proj, sq])).const_mul (vHat i)).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  refine ((HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
    fun i _ ↦ hterm i).const_mul c).congr_fderiv ?_
  ext u; rw [smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.smul_apply, vecMul_apply,
    RCLike.inner_apply, conj_trivial]; ring
/-- Gradient of $f_{\mathrm{reg}}(\theta) = f(\theta) + \frac{\lambda}{2}\|\theta\|_{\widehat{v}}^2$
equals $\nabla f(\theta) + \lambda (\theta \otimes \widehat{v})$. -/
theorem gradient_regObjective {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (vHat : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x ↦ f x + (lam / 2) * weightedNormSq x vHat) θ =
      gradient f θ + lam • vecMul θ vHat := by
  have h2 := hasGradientAt_mul_weightedNormSq (lam / 2) vHat θ
  rw [show 2 * (lam / 2) = lam by ring] at h2
  exact (hasGradientAt_iff_hasFDerivAt.mpr <| by
    rw [map_add]; exact (hf θ).hasGradientAt.hasFDerivAt.add h2.hasFDerivAt).gradient
private lemma norm_vecMul_le_of_abs_le {u v : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ c) : ‖vecMul u v‖ ≤ c * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [vecMul_apply, Real.norm_eq_abs, sq_abs, mul_pow]; rw [← sq_abs (v i)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2)
    (sq_nonneg (u i))).trans_eq (mul_comm _ _)
private lemma weightDecay_step_apply {θ m vHat : EuclideanSpace ℝ (Fin d)} {η lam : ℝ} (i : Fin d)
    (hne : vHat i ≠ 0) :
    (((1 - η * lam) • θ - η • WithLp.toLp 2 (fun j ↦ m j / vHat j)) - θ) i =
      -(η * (uVec m θ vHat lam i / vHat i)) := by
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, uVec_apply]; field_simp [hne]; ring
private lemma norm_weightDecay_step_sq_le {θ m vHat : EuclideanSpace ℝ (Fin d)} {η lam c₁ : ℝ}
    (hc₁ : 0 < c₁) (hvHat : ∀ i, c₁ ≤ vHat i) :
    ‖((1 - η * lam) • θ - η • WithLp.toLp 2 (fun i ↦ m i / vHat i)) - θ‖ ^ 2 ≤
      (η ^ 2 / c₁ ^ 2) * ‖uVec m θ vHat lam‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [weightDecay_step_apply i (lt_of_lt_of_le hc₁ (hvHat i)).ne']
  simp only [Real.norm_eq_abs, sq_abs, neg_sq, mul_pow, div_pow, div_mul_eq_mul_div,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg η) (sq_nonneg _)) (sq_pos_of_pos hc₁)
    (pow_le_pow_left₀ hc₁.le (hvHat i) 2)
/-- Single-step descent bound for the quadratic-regularized objective
$f_{\mathrm{reg}}(\theta) = f(\theta) + \frac{\lambda}{2} \|\theta\|_{\widehat{v}}^2$ along a
decoupled weight-decay step $(1 - \eta \lambda)\theta - \eta m / \widehat{v}$ for $L$-smooth $f$,
$\lambda \ge 0$, $0 < c_1 \le \widehat{v}_i \le c_2$, and
$0 \le \eta \le c_1^2 / (2 (L + \lambda c_2) c_2)$. -/
theorem microAdamW_regObjective_descent {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L lam c₁ c₂ η : ℝ} {θ m vHat : EuclideanSpace ℝ (Fin d)}
    (hf : IsSmoothLowerBounded f fStar L) (hlam : 0 ≤ lam) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hvHat : ∀ i, c₁ ≤ vHat i ∧ vHat i ≤ c₂)
    (hη0 : 0 ≤ η) (hη_le : η ≤ c₁ ^ 2 / (2 * (L + lam * c₂) * c₂)) :
    let fReg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x + (lam / 2) * weightedNormSq x vHat
    let θ_next : EuclideanSpace ℝ (Fin d) :=
      (1 - η * lam) • θ - η • WithLp.toLp 2 (fun i ↦ m i / vHat i)
    fReg θ_next ≤ fReg θ + (η / (2 * c₁)) * ‖gradient f θ - m‖ ^ 2 -
      (η / (2 * c₂)) * ‖gradient fReg θ‖ ^ 2 - (η / (4 * c₂)) * ‖uVec m θ vHat lam‖ ^ 2 := by
  intro fReg θ_next; have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hL_reg : 0 < L + lam * c₂ := by nlinarith [hf.1]
  have hfReg_diff : Differentiable ℝ fReg := fun x ↦
    (hf.2.1 x).add (hasGradientAt_mul_weightedNormSq (lam / 2) vHat x).differentiableAt
  have hfReg_lip : ∀ x y, ‖gradient fReg x - gradient fReg y‖ ≤ (L + lam * c₂) * ‖x - y‖ := by
    intro x y; dsimp only [fReg]
    rw [gradient_regObjective hf.2.1 vHat lam x, gradient_regObjective hf.2.1 vHat lam y,
      show (gradient f x + lam • vecMul x vHat) - (gradient f y + lam • vecMul y vHat) =
        (gradient f x - gradient f y) + lam • vecMul (x - y) vHat by
          ext i; simp [vecMul_apply]; ring]
    have hvec := norm_vecMul_le_of_abs_le (u := x - y) hc₂.le fun i ↦
      abs_le.mpr ⟨by linarith [hc₁, (hvHat i).1], (hvHat i).2⟩
    have htri := norm_add_le (gradient f x - gradient f y) (lam • vecMul (x - y) vHat)
    rw [norm_smul, Real.norm_of_nonneg hlam] at htri
    exact (htri.trans (add_le_add (hf.2.2.2 x y) (mul_le_mul_of_nonneg_left hvec hlam))).trans_eq
      (by ring)
  have hfReg_smooth : TauCeti.HasLipschitzGrad (L + lam * c₂) fReg (gradient fReg) :=
    ⟨hL_reg.le, fun x ↦ (hfReg_diff x).hasGradientAt.hasFDerivAt, hfReg_lip⟩
  have hdesc := hfReg_smooth.apply_le_add_inner_add_div_norm_sq θ θ_next
  set u := uVec m θ vHat lam; set gR := gradient fReg θ
  have hdiff_grad : gR - u = gradient f θ - m := by
    ext i; rw [show gR = gradient f θ + lam • vecMul θ vHat from
      gradient_regObjective hf.2.1 vHat lam θ]
    simp only [u, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, uVec_apply, vecMul_apply,
      smul_eq_mul]; ring
  have hinner_eq : ⟪gR, θ_next - θ⟫_ℝ = -(η / 2) * ((∑ i, (gR i) ^ 2 / vHat i) +
      (∑ i, (u i) ^ 2 / vHat i) - (∑ i, (gR i - u i) ^ 2 / vHat i)) := by
    rw [PiLp.inner_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : vHat i ≠ 0 := (lt_of_lt_of_le hc₁ (hvHat i).1).ne'
    rw [weightDecay_step_apply i hne, RCLike.inner_apply, conj_trivial]; field_simp [hne]; ring
  have hsum_lo : ∀ w : EuclideanSpace ℝ (Fin d), (1 / c₂) * ‖w‖ ^ 2 ≤ ∑ i, (w i) ^ 2 / vHat i := by
    intro w; rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le hc₁ (hvHat i).1) (hvHat i).2
  have hsum_diff : ∑ i : Fin d, (gR i - u i) ^ 2 / vHat i ≤ (1 / c₁) * ‖gR - u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hc₁ (hvHat i).1
  have hquad_coeff : (L + lam * c₂) / 2 * (η ^ 2 / c₁ ^ 2) ≤ η / (4 * c₂) := by
    have hle := (le_div_iff₀ (by positivity : 0 < 2 * (L + lam * c₂) * c₂)).mp hη_le
    rw [show (L + lam * c₂) / 2 * (η ^ 2 / c₁ ^ 2) = ((L + lam * c₂) * η ^ 2) / (2 * c₁ ^ 2) by
        ring, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add (hsum_lo gR) (hsum_lo u)) hsum_diff) (by linarith : 0 ≤ η / 2)
  have hquad_le : (L + lam * c₂) / 2 * ‖θ_next - θ‖ ^ 2 ≤ (η / (4 * c₂)) * ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (norm_weightDecay_step_sq_le hc₁ fun i ↦ (hvHat i).1)
      (by positivity)).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hquad_coeff (sq_nonneg _))
  have hid : -(η / 2) * ((1 / c₂) * ‖gR‖ ^ 2 + (1 / c₂) * ‖u‖ ^ 2 - (1 / c₁) * ‖gR - u‖ ^ 2) +
      (η / (4 * c₂)) * ‖u‖ ^ 2 = (η / (2 * c₁)) * ‖gR - u‖ ^ 2 - (η / (2 * c₂)) * ‖gR‖ ^ 2 -
        (η / (4 * c₂)) * ‖u‖ ^ 2 := by field_simp [hc₁.ne', hc₂.ne']; ring
  rw [← hdiff_grad]; linarith
end RegularizedPrimitives
/-! ### Repaired $\ell^\infty$ moment & ratio, momentum-tracking, and convergence theorems -/
section LinftyRatioBounds
variable {d : ℕ} {Ξ_g Ξ_q : Type*}
  {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η lam : ℝ} {η_seq : ℕ → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}
/-- Uniform $\ell^\infty$ bounds on the first and second moments $m_t$, $v_t + \epsilon$ and
coordinatewise ratio bounds on $(v_{t,i} + \epsilon)^p / (v_{t+1,i} + \epsilon)^p$ for
$p \in (0, 1)$ along MicroAdamW under entrywise compressed-gradient bounds
$0 \le c_s \le |\tilde{g}_{\tau, i}| \le c_\infty$. -/
theorem microAdamW_linfty_and_ratio_bounds {c_s c_inf : ℝ} (hcs : 0 ≤ c_s) (hcs_le : c_s ≤ c_inf)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε)
    (ω : MicroAdamSample Ξ_g Ξ_q) {N : ℕ}
    (hg_upper : ∀ τ ∈ Finset.Icc 1 N,
      ‖WithLp.ofLp (microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ τ ω)‖ ≤ c_inf)
    (hg_lower : ∀ τ ∈ Finset.Icc 1 N, ∀ i : Fin d,
      c_s ≤ |microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ τ ω i|) :
    (∀ t ≤ N,
      ‖WithLp.ofLp (microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ≤ c_inf ∧
      ‖WithLp.ofLp (microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω) +
          fun _ ↦ ε‖ ≤ c_inf ^ 2 + ε) ∧
    (∀ t, t + 1 ≤ N → ∀ (i : Fin d) {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      let μ' := (1 - β₂) * c_inf ^ 2 / ((1 - β₂) * c_s ^ 2 + ε)
      ((microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω i + ε) ^ p) /
        ((microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t + 1) ω i + ε) ^ p) ∈
        Set.Icc (1 - μ') (1 + μ')) ∧
    (∀ t, t + 1 ≤ N → ∀ (i : Fin d) {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      c_s ^ 2 ≤ microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω i →
      let μ'' := (1 - β₂) * c_inf ^ 2 / (c_s ^ 2 + ε)
      ((microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω i + ε) ^ p) /
        ((microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ (t + 1) ω i + ε) ^ p) ∈
        Set.Icc (1 - μ'') (1 + μ'')) := by
  let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
  let v := microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
  let gT := microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
  have hc_inf : 0 ≤ c_inf := le_trans hcs hcs_le; have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hv_nn : ∀ t i, 0 ≤ v t ω i := fun t i ↦ microAdamWV_nonneg hβ₂0 hβ₂1.le t ω i
  have hg_abs : ∀ τ ∈ Finset.Icc 1 N, ∀ i : Fin d, |gT τ ω i| ≤ c_inf := fun τ hτ i ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (WithLp.ofLp (gT τ ω)) i).trans (hg_upper τ hτ)
  have hg_sq : ∀ τ ∈ Finset.Icc 1 N, ∀ i : Fin d, (gT τ ω i) ^ 2 ≤ c_inf ^ 2 := fun τ hτ i ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg_abs τ hτ i) 2
  have hm_rec : ∀ t i, m (t + 1) ω i = β₁ * m t ω i + (1 - β₁) * gT (t + 1) ω i := fun t i ↦ by
    simpa [Nat.add_sub_cancel, smul_eq_mul] using
      congrArg (· i) (microAdamWM_of_pos (Nat.succ_pos t) ω : m (t + 1) ω = _)
  have hv_rec : ∀ t i, v (t + 1) ω i = β₂ * v t ω i + (1 - β₂) * (gT (t + 1) ω i) ^ 2 := by
    intro t i; simpa [Nat.add_sub_cancel, smul_eq_mul, vecSq_apply] using
      congrArg (· i) (microAdamWV_of_pos (Nat.succ_pos t) ω : v (t + 1) ω = _)
  have hm_entry : ∀ t ≤ N, ∀ i : Fin d, |m t ω i| ≤ c_inf := by
    intro t ht i; induction t with
    | zero => simpa [m] using hc_inf
    | succ t ih =>
      rw [hm_rec t i]; have htri := abs_add_le (β₁ * m t ω i) ((1 - β₁) * gT (t + 1) ω i)
      rw [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg (sub_nonneg.mpr hβ₁1)] at htri
      nlinarith [ih (Nat.le_of_succ_le ht), hg_abs _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩) i]
  have hv_entry : ∀ t ≤ N, ∀ i : Fin d, v t ω i ≤ c_inf ^ 2 := by
    intro t ht i; induction t with
    | zero => simpa [v] using sq_nonneg c_inf
    | succ t ih =>
      rw [hv_rec t i]
      nlinarith [ih (Nat.le_of_succ_le ht), hg_sq _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩) i]
  have hpart1 : ∀ t ≤ N, ‖WithLp.ofLp (m t ω)‖ ≤ c_inf ∧
      ‖WithLp.ofLp (v t ω) + fun _ ↦ ε‖ ≤ c_inf ^ 2 + ε := fun t ht ↦
    ⟨(pi_norm_le_iff_of_nonneg hc_inf).mpr (hm_entry t ht),
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        change ‖v t ω i + ε‖ ≤ c_inf ^ 2 + ε
        rw [Real.norm_of_nonneg (by linarith [hv_nn t i])]; linarith [hv_entry t ht i]⟩
  have hratio_step : ∀ t, t + 1 ≤ N → ∀ (i : Fin d) {D p : ℝ}, 0 < D → D ≤ v (t + 1) ω i + ε →
      p ∈ Set.Ioo (0 : ℝ) 1 → ((v t ω i + ε) ^ p) / ((v (t + 1) ω i + ε) ^ p) ∈
        Set.Icc (1 - (1 - β₂) * c_inf ^ 2 / D) (1 + (1 - β₂) * c_inf ^ 2 / D) := by
    intro t htN i D p hD hDb hp
    set a := v t ω i + ε; set b := v (t + 1) ω i + ε; set μ := (1 - β₂) * c_inf ^ 2 / D
    have hb : 0 < b := lt_of_lt_of_le hD hDb; have ha : 0 < a := by linarith [hv_nn t i]
    have hq_pos : 0 < a / b := div_pos ha hb; have hμ_nn : 0 ≤ μ := by positivity
    have hdiff : |a - b| ≤ (1 - β₂) * c_inf ^ 2 := by
      rw [show a - b = (1 - β₂) * (v t ω i - (gT (t + 1) ω i) ^ 2) by
        dsimp only [a, b]; rw [hv_rec t i]; ring, abs_mul, abs_of_pos h1β₂]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [hv_nn t i, hg_sq (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, htN⟩) i],
          by linarith [hv_entry t (Nat.le_of_succ_le htN) i, sq_nonneg (gT (t + 1) ω i)]⟩) h1β₂.le
    have hq_abs : |a / b - 1| ≤ μ := by
      rw [show a / b - 1 = (a - b) / b by field_simp [hb.ne'], abs_div, abs_of_pos hb,
        div_le_iff₀ hb, show μ * b = (1 - β₂) * c_inf ^ 2 * (b / D) by dsimp only [μ]; ring]
      exact hdiff.trans (le_mul_of_one_le_right (by positivity) ((one_le_div hD).mpr hDb))
    rw [← Real.div_rpow ha.le hb.le p]; refine ⟨?_, ?_⟩
    · rcases le_or_gt 1 (a / b) with hge | hlt
      · linarith [Real.one_rpow p ▸ Real.rpow_le_rpow zero_le_one hge hp.1.le]
      · linarith [Real.rpow_one (a / b) ▸ Real.rpow_le_rpow_of_exponent_ge hq_pos hlt.le hp.2.le,
          (abs_le.mp hq_abs).1]
    · rcases le_or_gt (a / b) 1 with hle | hgt
      · linarith [Real.one_rpow p ▸ Real.rpow_le_rpow hq_pos.le hle hp.1.le]
      · linarith [Real.rpow_one (a / b) ▸ Real.rpow_le_rpow_of_exponent_le hgt.le hp.2.le,
          (abs_le.mp hq_abs).2]
  have hgt_lo : ∀ t, t + 1 ≤ N → ∀ i : Fin d, c_s ^ 2 ≤ (gT (t + 1) ω i) ^ 2 := fun t htN i ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ hcs
      (hg_lower (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, htN⟩) i) 2
  exact ⟨hpart1, fun t htN i p hp ↦ hratio_step t htN i (by positivity)
    (by rw [hv_rec t i]; nlinarith [hv_nn t i, hgt_lo t htN i]) hp,
    fun t htN i p hp hvt_lo ↦ hratio_step t htN i (by positivity)
      (by rw [hv_rec t i]; nlinarith [hgt_lo t htN i]) hp⟩
end LinftyRatioBounds
section RepairedConvergence
variable {d : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]
  {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η lam : ℝ} {η_seq : ℕ → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}
private lemma norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E] {a : ℝ}
    (ha : 0 < a) (x y : E) : ‖x + y‖ ^ 2 ≤ (1 + a) * ‖x‖ ^ 2 + (1 + 1 / a) * ‖y‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hdiv := div_le_div_of_nonneg_right
    (by nlinarith [sq_nonneg (a * ‖x‖ - ‖y‖)] : 2 * a * ‖x‖ * ‖y‖ ≤ a ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2) ha.le
  rw [show 2 * a * ‖x‖ * ‖y‖ / a = 2 * ‖x‖ * ‖y‖ by field_simp [ha.ne'],
    show (a ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2) / a = a * ‖x‖ ^ 2 + (1 / a) * ‖y‖ ^ 2 by
      field_simp [ha.ne']] at hdiv; nlinarith
private lemma integrable_sq_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → EuclideanSpace ℝ (Fin d)}
    (hFm : Measurable F) (hFb : ∃ B, ∀ ω, ‖F ω‖ ≤ B) : Integrable (fun ω ↦ ‖F ω‖ ^ 2) μ := by
  obtain ⟨B, hB⟩ := hFb; refine Integrable.of_bound (hFm.norm.pow_const 2).aestronglyMeasurable
    (B ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2
private lemma bdd_sub {α E : Type*} [SeminormedAddCommGroup E] {F₁ F₂ : α → E}
    (h₁ : ∃ B, ∀ ω, ‖F₁ ω‖ ≤ B) (h₂ : ∃ B, ∀ ω, ‖F₂ ω‖ ≤ B) : ∃ B, ∀ ω, ‖F₁ ω - F₂ ω‖ ≤ B := by
  obtain ⟨B₁, h₁⟩ := h₁; obtain ⟨B₂, h₂⟩ := h₂
  exact ⟨B₁ + B₂, fun ω ↦ (norm_sub_le _ _).trans (add_le_add (h₁ ω) (h₂ ω))⟩
private lemma bdd_add_smul {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F₁ F₂ : α → E}
    (h₁ : ∃ B, ∀ ω, ‖F₁ ω‖ ≤ B) (h₂ : ∃ B, ∀ ω, ‖F₂ ω‖ ≤ B) (c : ℝ) :
    ∃ B, ∀ ω, ‖F₁ ω + c • F₂ ω‖ ≤ B := by
  obtain ⟨B₁, h₁⟩ := h₁; obtain ⟨B₂, h₂⟩ := h₂
  refine ⟨B₁ + |c| * B₂, fun ω ↦ (norm_add_le _ _).trans (add_le_add (h₁ ω) ?_)⟩
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h₂ ω) (abs_nonneg c)
private lemma integral_le_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g a b c : α → ℝ} {k₁ k₂ k₃ : ℝ} (hg : ∀ ω, 0 ≤ g ω)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hle : ∀ ω, g ω ≤ k₁ * a ω + k₂ * b ω + k₃ * c ω) :
    ∫ ω, g ω ∂μ ≤ k₁ * ∫ ω, a ω ∂μ + k₂ * ∫ ω, b ω ∂μ + k₃ * ∫ ω, c ω ∂μ := by
  have h1 := ha.const_mul k₁; have h2 := hb.const_mul k₂; have h3 := hc.const_mul k₃
  have h12 : Integrable (fun ω ↦ k₁ * a ω + k₂ * b ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ k₁ * a ω + k₂ * b ω + k₃ * c ω) μ := h12.add h3
  refine (integral_mono_of_nonneg (ae_of_all _ hg) h123 (ae_of_all _ hle)).trans_eq ?_
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul]
private lemma integral_le_desc5 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g a b c d' e : α → ℝ} {k₁ k₂ k₃ k₄ : ℝ} (hg : Integrable g μ) (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d' μ) (he : Integrable e μ)
    (hle : ∀ ω, g ω ≤ a ω + k₁ * b ω + k₂ * c ω - k₃ * d' ω - k₄ * e ω) :
    ∫ ω, g ω ∂μ ≤ ∫ ω, a ω ∂μ + k₁ * ∫ ω, b ω ∂μ + k₂ * ∫ ω, c ω ∂μ -
      k₃ * ∫ ω, d' ω ∂μ - k₄ * ∫ ω, e ω ∂μ := by
  have h1 := hb.const_mul k₁; have h2 := hc.const_mul k₂
  have h3 := hd.const_mul k₃; have h4 := he.const_mul k₄
  have hab : Integrable (fun ω ↦ a ω + k₁ * b ω) μ := ha.add h1
  have habc : Integrable (fun ω ↦ a ω + k₁ * b ω + k₂ * c ω) μ := hab.add h2
  have habcd : Integrable (fun ω ↦ a ω + k₁ * b ω + k₂ * c ω - k₃ * d' ω) μ := habc.sub h3
  have hall : Integrable (fun ω ↦ a ω + k₁ * b ω + k₂ * c ω - k₃ * d' ω - k₄ * e ω) μ :=
    habcd.sub h4
  refine (integral_mono hg hall hle).trans_eq ?_
  rw [integral_sub habcd h4, integral_sub habc h3, integral_add hab h2, integral_add ha h1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
/-- One-step expected squared momentum-tracking contraction for MicroAdamW with smoothing weight
$\alpha_1 = 1 - \beta_1 \in (0, 1]$, bounding $\mathbb{E}\|m_t - \nabla f(\theta_t)\|^2$ via the
previous tracking error, expected squared step norm, and compressed-gradient discrepancy. -/
theorem microAdamW_expected_momentum_diff_sq_le
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {q ω_q fStar L G : ℝ}
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam η_seq θ₁ N G)
    (hqω : (1 + ω_q) * q < 1) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    let P := microAdamMeasure μ_g μ_q; let α₁ := 1 - β₁
    let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
    let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
    let gT := microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
    ∫ ω, ‖m t ω - gradient f (θ t ω)‖ ^ 2 ∂P ≤
      (1 - α₁ / 2) * ∫ ω, ‖m (t - 1) ω - gradient f (θ (t - 1) ω)‖ ^ 2 ∂P +
      (2 / α₁) * L ^ 2 * ∫ ω, ‖θ t ω - θ (t - 1) ω‖ ^ 2 ∂P +
      α₁ * ∫ ω, ‖gradient f (θ t ω) - gT t ω‖ ^ 2 ∂P := by
  intro P α₁ θ m gT; have hα_pos : 0 < α₁ := sub_pos.mpr hβ₁1
  obtain ⟨hgT_bdd, hm_bdd, hθ_bdd, hgf_bdd⟩ :=
    microAdamW_trajectory_bounds hC hQ hf hGrad hqω hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε
  have hθ_m : ∀ s, Measurable (θ s) := measurable_microAdamWTheta hC.1 hQ.2.1.measurable hGrad.2.1
  have hm_m : ∀ s, Measurable (m s) := measurable_microAdamWM hC.1 hQ.2.1.measurable hGrad.2.1
  have hgf_m : ∀ s, Measurable (fun ω ↦ gradient f (θ s ω)) :=
    fun s ↦ hf.hasLipschitzGrad.continuous_grad.measurable.comp (hθ_m s)
  refine integral_le_add3 (fun _ ↦ sq_nonneg _)
    (integrable_sq_of_bdd ((hm_m _).sub (hgf_m _)) (bdd_sub (hm_bdd _ (by omega))
      (hgf_bdd _ (by omega)))) (integrable_sq_of_bdd ((hθ_m t).sub (hθ_m _))
      (bdd_sub (hθ_bdd _ (by omega)) (hθ_bdd _ (by omega))))
    (integrable_sq_of_bdd ((hgf_m t).sub (measurable_microAdamWCompGrad hC.1 hQ.2.1.measurable
      hGrad.2.1 t)) (bdd_sub (hgf_bdd _ (by omega)) (hgT_bdd t htN))) fun ω ↦ ?_
  set u := m (t - 1) ω - gradient f (θ t ω); set v := gT t ω - gradient f (θ t ω)
  have hconv_id : m t ω - gradient f (θ t ω) = β₁ • u + α₁ • v := by
    rw [show m t ω = β₁ • m (t - 1) ω + (1 - β₁) • gT t ω from microAdamWM_of_pos ht1 ω]
    ext i; simp only [u, v, α₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hjensen : ‖β₁ • u + α₁ • v‖ ^ 2 ≤ β₁ * ‖u‖ ^ 2 + α₁ * ‖v‖ ^ 2 := by
    have htri := norm_add_le (β₁ • u) (α₁ • v)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁0, Real.norm_of_nonneg hα_pos.le] at htri
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      mul_nonneg (mul_nonneg hβ₁0 hα_pos.le) (sq_nonneg (‖u‖ - ‖v‖)),
      show (β₁ * ‖u‖ ^ 2 + α₁ * ‖v‖ ^ 2) - (β₁ * ‖u‖ + α₁ * ‖v‖) ^ 2 =
        β₁ * α₁ * (‖u‖ - ‖v‖) ^ 2 by dsimp only [α₁]; ring]
  have hyoung := norm_add_sq_le_young (a := α₁ / 2) (by linarith)
    (m (t - 1) ω - gradient f (θ (t - 1) ω)) (gradient f (θ (t - 1) ω) - gradient f (θ t ω))
  rw [sub_add_sub_cancel] at hyoung
  have hc1 : β₁ * (1 + α₁ / 2) ≤ 1 - α₁ / 2 := by dsimp only [α₁]; nlinarith [sq_nonneg (1 - β₁)]
  have hc2 : β₁ * (1 + 1 / (α₁ / 2)) ≤ 2 / α₁ := by
    rw [show β₁ * (1 + 1 / (α₁ / 2)) = (1 - α₁) * (α₁ + 2) / α₁ by
      dsimp only [α₁]; field_simp [hα_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [hα_pos]) hα_pos.le
  have hlip : ‖gradient f (θ (t - 1) ω) - gradient f (θ t ω)‖ ^ 2 ≤
      L ^ 2 * ‖θ t ω - θ (t - 1) ω‖ ^ 2 := by
    simpa [mul_pow, norm_sub_rev] using
      pow_le_pow_left₀ (norm_nonneg _) (hf.2.2.2 (θ (t - 1) ω) (θ t ω)) 2
  rw [hconv_id, ← show ‖v‖ ^ 2 = ‖gradient f (θ t ω) - gT t ω‖ ^ 2 from
    congrArg (· ^ 2) (norm_sub_rev (gT t ω) (gradient f (θ t ω)))]
  refine (hjensen.trans (add_le_add_left (mul_le_mul_of_nonneg_left hyoung hβ₁0) _)).trans ?_
  rw [show β₁ * ((1 + α₁ / 2) * ‖m (t - 1) ω - gradient f (θ (t - 1) ω)‖ ^ 2 +
      (1 + 1 / (α₁ / 2)) * ‖gradient f (θ (t - 1) ω) - gradient f (θ t ω)‖ ^ 2) + α₁ * ‖v‖ ^ 2 =
      (β₁ * (1 + α₁ / 2)) * ‖m (t - 1) ω - gradient f (θ (t - 1) ω)‖ ^ 2 +
      (β₁ * (1 + 1 / (α₁ / 2))) * ‖gradient f (θ (t - 1) ω) - gradient f (θ t ω)‖ ^ 2 +
      α₁ * ‖v‖ ^ 2 by ring, mul_assoc (2 / α₁)]
  gcongr
private lemma sum_Icc_sub_succ (f : ℕ → ℝ) :
    ∀ n : ℕ, 1 ≤ n → ∑ t ∈ Finset.Icc 1 n, (f t - f (t + 1)) = f 1 - f (n + 1)
  | 0, h => by omega
  | n + 1, _ => by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_sub_succ f n (Nat.pos_of_ne_zero hn)]; ring
/-- Non-convex stationarity bound for MicroAdamW with general weight decay $\lambda \ge 0$ on
$f_{\mathrm{reg}, t}(\theta) = f(\theta) + \frac{\lambda}{2} \|\theta\|_{\widehat{v}_t}^2$,
bounding the Cesàro average of $\mathbb{E}\|\nabla f_{\mathrm{reg}, t}(\theta_t)\|^2$ via initial
Lyapunov gap, cumulative preconditioner drift, and compression plus stochastic-gradient noise. -/
theorem microAdamW_regObjective_nonconvex_convergence
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ} {q ω_q fStar L G σ c₁ c₂ : ℝ}
    (hT : 1 ≤ T) (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) G)
    (hVar : HasBoundedGradVarianceWOn C Q gradOracle μ_g μ_q f
      β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) σ)
    (hqω : (1 + ω_q) * q < 1) (hlam : 0 ≤ lam) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hvHat : ∀ t ∈ Finset.Icc 1 T, ∀ ω (i : Fin d),
      c₁ ≤ Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω i + ε) ∧
      Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω i + ε) ≤ c₂)
    (hη_pos : 0 < η) (hη_desc : η ≤ c₁ ^ 2 / (2 * (L + lam * c₂) * c₂))
    (hη_lyap : η ≤ ((1 - β₁) * c₁ / (2 * L)) * Real.sqrt (c₁ / (2 * c₂))) :
    let P := microAdamMeasure μ_g μ_q; let α₁ := 1 - β₁
    let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
    let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
    let v := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
    let fReg : ℕ → MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t ω x ↦ f x + (lam / 2) * weightedNormSq x (vSqrt (v t ω) ε)
    let Ψ₁ := ∫ ω, fReg 1 ω (θ 1 ω) ∂P +
      (η / (c₁ * α₁)) * ∫ ω, ‖m 1 ω - gradient f (θ 1 ω)‖ ^ 2 ∂P
    let E_noise :=
      9 * ((1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) * G ^ 2 + 6 * G ^ 2 + 3 * σ ^ 2
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient (fReg t ω) (θ t ω)‖ ^ 2 ∂P ≤
      (2 * c₂ / (η * T)) * (Ψ₁ - fStar) +
      (lam * c₂ / (η * T)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, (weightedNormSq (θ (t + 1) ω) (vSqrt (v (t + 1) ω) ε) -
          weightedNormSq (θ (t + 1) ω) (vSqrt (v t ω) ε)) ∂P +
      (2 * c₂ / c₁) * E_noise := by
  intro P α₁ θ m v fReg Ψ₁ E_noise
  let gT := microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
  have hα_pos : 0 < α₁ := sub_pos.mpr hβ₁1; have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hL_pos : 0 < L := hf.1; let V : ℝ := η / (c₁ * α₁); have hV_pos : 0 < V := by positivity
  let vH : ℕ → MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d) := fun s ω ↦ vSqrt (v s ω) ε
  let Ψ (t : ℕ) := ∫ ω, fReg t ω (θ t ω) ∂P + V * ∫ ω, ‖m t ω - gradient f (θ t ω)‖ ^ 2 ∂P
  have hcoeff_u : V * (2 / α₁) * L ^ 2 * (η ^ 2 / c₁ ^ 2) ≤ η / (4 * c₂) := by
    have hsq := pow_le_pow_left₀ hη_pos.le hη_lyap 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hsq' : η ^ 2 ≤ α₁ ^ 2 * c₁ ^ 3 / ((2 * L) ^ 2 * (2 * c₂)) := by
      convert hsq using 1; dsimp only [α₁]; ring
    have h1 := (le_div_iff₀ (by positivity : 0 < (2 * L) ^ 2 * (2 * c₂))).mp hsq'
    rw [show V * (2 / α₁) * L ^ 2 * (η ^ 2 / c₁ ^ 2) = (2 * η ^ 3 * L ^ 2) / (α₁ ^ 2 * c₁ ^ 3) by
        dsimp only [V]; field_simp [hα_pos.ne', hc₁.ne'],
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  obtain ⟨_, hm_bdd, hθ_bdd, hgf_bdd⟩ :=
    microAdamW_trajectory_bounds hC hQ hf hGrad hqω hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε
  have hθ_m : ∀ s, Measurable (θ s) := measurable_microAdamWTheta hC.1 hQ.2.1.measurable hGrad.2.1
  have hm_m : ∀ s, Measurable (m s) := measurable_microAdamWM hC.1 hQ.2.1.measurable hGrad.2.1
  have hvH_m : ∀ s, Measurable (vH s) := fun s ↦
    continuous_vSqrt.measurable.comp (measurable_microAdamWV hC.1 hQ.2.1.measurable hGrad.2.1 s)
  let B_vH := Real.sqrt (((1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G) ^ 2 + ε)
  have hwn_int : ∀ s ≤ T + 1, ∀ r ≤ T + 1,
      Integrable (fun ω ↦ weightedNormSq (θ s ω) (vH r ω)) P := fun s hs r hr ↦ by
    obtain ⟨Bθ, hBθ⟩ := hθ_bdd s (Nat.le_succ_of_le hs)
    refine Integrable.of_bound
      (continuous_weightedNormSq.measurable.comp ((hθ_m s).prodMk (hvH_m r))).aestronglyMeasurable
      (B_vH * Bθ ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hb := weightedNormSq_bounds (θ := θ s ω) (vHat := vH r ω) (fun _ ↦ Real.sqrt_nonneg _)
      fun i ↦ Real.sqrt_le_sqrt (add_le_add_left
        (microAdamW_norm_v_le hC hQ hGrad hqω hβ₂0 hβ₂1 hr ω i) ε)
    rw [Real.norm_of_nonneg hb.1]; exact hb.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hBθ ω) 2) (Real.sqrt_nonneg _))
  have hf_int : ∀ s ≤ T + 1, Integrable (fun ω ↦ f (θ s ω)) P := fun s hs ↦ by
    obtain ⟨Bθ, hBθ⟩ := hθ_bdd s (Nat.le_succ_of_le hs); set M := max Bθ 0
    refine Integrable.of_bound
      (hf.hasLipschitzGrad.continuous.measurable.comp (hθ_m s)).aestronglyMeasurable
      (|fStar| + |f 0| + ‖gradient f 0‖ * M + L / 2 * M ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hup := hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq 0 (θ s ω)
    rw [sub_zero] at hup; have hθle : ‖θ s ω‖ ≤ M := (hBθ ω).trans (le_max_left Bθ 0)
    have hin := (real_inner_le_norm (gradient f 0) (θ s ω)).trans
      (mul_le_mul_of_nonneg_left hθle (norm_nonneg _))
    have hnn : 0 ≤ ‖gradient f 0‖ * M + L / 2 * M ^ 2 := by positivity
    have hnsq := pow_le_pow_left₀ (norm_nonneg _) hθle 2; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hf.2.2.1 (θ s ω), neg_abs_le fStar, abs_nonneg (f 0)],
      by nlinarith [le_abs_self (f 0), abs_nonneg fStar]⟩
  have hfReg_int : ∀ s ≤ T + 1, Integrable (fun ω ↦ fReg s ω (θ s ω)) P := fun s hs ↦
    (hf_int s hs).add ((hwn_int s hs s hs).const_mul (lam / 2))
  let drift : ℕ → ℝ := fun t ↦ ∫ ω, (weightedNormSq (θ (t + 1) ω) (vH (t + 1) ω) -
    weightedNormSq (θ (t + 1) ω) (vH t ω)) ∂P
  have hcont_mul : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      vecMul p.1 p.2) := by
    rw [funext fun p : EuclideanSpace ℝ (Fin d) × _ ↦ vecMul_def p.1 p.2]; fun_prop
  have hstep_lyap : ∀ t ∈ Finset.Icc 1 T, Ψ (t + 1) ≤ Ψ t + (lam / 2) * drift t -
      (η / (2 * c₂)) * ∫ ω, ‖gradient (fReg t ω) (θ t ω)‖ ^ 2 ∂P + (η / c₁) * E_noise := by
    intro t ht; have ht1 := (Finset.mem_Icc.mp ht).1; have htT := (Finset.mem_Icc.mp ht).2
    have hθ_succ_eq : ∀ ω, θ (t + 1) ω = (1 - η * lam) • θ t ω -
        η • WithLp.toLp 2 (fun i ↦ m t ω i / vH t ω i) := fun ω ↦ by
      change microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (t + 1) ω = _
      rw [microAdamWTheta_succ ht1]; ext i; simp [θ, m, vH, v, adamPrecond_apply]
    have hgf_m := hf.hasLipschitzGrad.continuous_grad.measurable.comp (hθ_m t)
    have hvec_m := hcont_mul.measurable.comp ((hθ_m t).prodMk (hvH_m t))
    have hgReg_m : Measurable (fun ω ↦ gradient (fReg t ω) (θ t ω)) := by
      rw [funext fun ω ↦ gradient_regObjective hf.2.1 (vH t ω) lam (θ t ω)]
      exact hgf_m.add (hvec_m.const_smul lam)
    obtain ⟨Bθ, hBθ⟩ := hθ_bdd t (by omega)
    have hvec_bdd : ∃ B, ∀ ω, ‖vecMul (θ t ω) (vH t ω)‖ ≤ B := ⟨c₂ * Bθ, fun ω ↦
      (norm_vecMul_le_of_abs_le hc₂.le fun i ↦ by
        dsimp only [vH]; rw [vSqrt_apply]
        exact abs_le.mpr ⟨by linarith [hc₁, (hvHat t ht ω i).1], (hvHat t ht ω i).2⟩).trans
        (mul_le_mul_of_nonneg_left (hBθ ω) hc₂.le)⟩
    have hint_diff : Integrable (fun ω ↦ ‖m t ω - gradient f (θ t ω)‖ ^ 2) P :=
      integrable_sq_of_bdd ((hm_m t).sub hgf_m)
        (bdd_sub (hm_bdd t (by omega)) (hgf_bdd t (by omega)))
    have hint_gReg : Integrable (fun ω ↦ ‖gradient (fReg t ω) (θ t ω)‖ ^ 2) P := by
      obtain ⟨B, hB⟩ := bdd_add_smul (hgf_bdd t (by omega)) hvec_bdd lam
      exact integrable_sq_of_bdd hgReg_m ⟨B, fun ω ↦ by
        rw [gradient_regObjective hf.2.1 (vH t ω) lam (θ t ω)]; exact hB ω⟩
    have hint_u : Integrable (fun ω ↦ ‖uVec (m t ω) (θ t ω) (vH t ω) lam‖ ^ 2) P := by
      obtain ⟨B, hB⟩ := bdd_add_smul (hm_bdd t (by omega)) hvec_bdd lam
      exact integrable_sq_of_bdd ((hm_m t).add (hvec_m.const_smul lam))
        ⟨B, fun ω ↦ by rw [uVec_def]; exact hB ω⟩
    have hint_drift : Integrable (fun ω ↦ weightedNormSq (θ (t + 1) ω) (vH (t + 1) ω) -
        weightedNormSq (θ (t + 1) ω) (vH t ω)) P :=
      (hwn_int (t + 1) (by omega) (t + 1) (by omega)).sub (hwn_int (t + 1) (by omega) t (by omega))
    have hdesc_int := integral_le_desc5 (hfReg_int (t + 1) (by omega)) (hfReg_int t (by omega))
      hint_drift hint_diff hint_gReg hint_u
      (k₁ := lam / 2) (k₂ := η / (2 * c₁)) (k₃ := η / (2 * c₂)) (k₄ := η / (4 * c₂)) fun ω ↦ by
        have hdesc := microAdamW_regObjective_descent (θ := θ t ω) (m := m t ω) (vHat := vH t ω)
          hf hlam hc₁ hc₁₂ (hvHat t ht ω) hη_pos.le hη_desc
        dsimp only at hdesc; rw [← hθ_succ_eq ω, norm_sub_rev (gradient f (θ t ω)) (m t ω)] at hdesc
        dsimp only [fReg, vH] at hdesc ⊢; linarith
    have hmom : ∫ ω, ‖m (t + 1) ω - gradient f (θ (t + 1) ω)‖ ^ 2 ∂P ≤
        (1 - α₁ / 2) * ∫ ω, ‖m t ω - gradient f (θ t ω)‖ ^ 2 ∂P +
        (2 / α₁) * L ^ 2 * ∫ ω, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P +
        α₁ * ∫ ω, ‖gradient f (θ (t + 1) ω) - gT (t + 1) ω‖ ^ 2 ∂P := by
      simpa only [Nat.add_sub_cancel] using microAdamW_expected_momentum_diff_sq_le hC hQ hf hGrad
        hqω hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε (t := t + 1) (Nat.succ_pos t) (by omega)
    have hstep_sq : ∫ ω, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P ≤
        (η ^ 2 / c₁ ^ 2) * ∫ ω, ‖uVec (m t ω) (θ t ω) (vH t ω) lam‖ ^ 2 ∂P := by
      rw [← integral_const_mul]; refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hint_u.const_mul _) (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [hθ_succ_eq ω]
      exact norm_weightDecay_step_sq_le hc₁ fun i ↦ (hvHat t ht ω i).1
    have hgrad_err : ∫ ω, ‖gradient f (θ (t + 1) ω) - gT (t + 1) ω‖ ^ 2 ∂P ≤ E_noise := by
      linarith [microAdamW_expected_grad_sub_compGrad_sq_le hC hQ hf hGrad hVar hqω
        (t := t + 1) (Nat.succ_pos t) (by omega),
        microAdamW_expected_error_sq_le hC hQ hGrad hqω (t := t + 1) (Nat.succ_pos t) (by omega)]
    have h2 : V * ((2 / α₁) * L ^ 2 * ∫ ω, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P) ≤
        (η / (4 * c₂)) * ∫ ω, ‖uVec (m t ω) (θ t ω) (vH t ω) lam‖ ^ 2 ∂P :=
      (by linarith [mul_le_mul_of_nonneg_left hstep_sq (by positivity : 0 ≤ V * (2 / α₁) * L ^ 2)] :
        _ ≤ (V * (2 / α₁) * L ^ 2 * (η ^ 2 / c₁ ^ 2)) * _).trans
        (mul_le_mul_of_nonneg_right hcoeff_u (integral_nonneg fun _ ↦ sq_nonneg _))
    have hV_α : V * α₁ = η / c₁ := by dsimp only [V]; field_simp [hα_pos.ne']
    have h3 : V * (α₁ * ∫ ω, ‖gradient f (θ (t + 1) ω) - gT (t + 1) ω‖ ^ 2 ∂P) ≤
        (η / c₁) * E_noise := by
      rw [← mul_assoc, hV_α]; exact mul_le_mul_of_nonneg_left hgrad_err (by positivity)
    have hVc : (V * (1 - α₁ / 2)) * ∫ ω, ‖m t ω - gradient f (θ t ω)‖ ^ 2 ∂P +
        (η / (2 * c₁)) * ∫ ω, ‖m t ω - gradient f (θ t ω)‖ ^ 2 ∂P =
        V * ∫ ω, ‖m t ω - gradient f (θ t ω)‖ ^ 2 ∂P := by
      rw [← add_mul]; exact congrArg (· * _) (by dsimp [V]; field_simp [hα_pos.ne', hc₁.ne']; ring)
    have h1 := mul_le_mul_of_nonneg_left hmom hV_pos.le; rw [mul_add, mul_add, ← mul_assoc V] at h1
    dsimp only [Ψ, drift] at hdesc_int ⊢; linarith
  set S_g := ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient (fReg t ω) (θ t ω)‖ ^ 2 ∂P
  set S_d := ∑ t ∈ Finset.Icc 1 T, drift t
  have hsum' : ∑ t ∈ Finset.Icc 1 T, ((η / (2 * c₂)) * ∫ ω, ‖gradient (fReg t ω) (θ t ω)‖ ^ 2 ∂P) ≤
      ∑ t ∈ Finset.Icc 1 T, ((Ψ t - Ψ (t + 1)) + (lam / 2) * drift t + (η / c₁) * E_noise) :=
    Finset.sum_le_sum fun t ht ↦ by linarith [hstep_lyap t ht]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Icc_sub_succ Ψ T hT,
    ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum'
  have hΨ_lb : fStar ≤ Ψ (T + 1) := by
    have hf_lb : fStar ≤ ∫ ω, fReg (T + 1) ω (θ (T + 1) ω) ∂P :=
      (by simp : fStar = ∫ _ω, fStar ∂P).trans_le
        (integral_mono (integrable_const _) (hfReg_int (T + 1) le_rfl) fun ω ↦ by
          dsimp only [fReg]; rw [weightedNormSq_eq_sum]; simp only [vSqrt_apply]
          have hnn : 0 ≤ ∑ i : Fin d, Real.sqrt (v (T + 1) ω i + ε) * (θ (T + 1) ω i) ^ 2 :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
          linarith [hf.2.2.1 (θ (T + 1) ω), mul_nonneg (by linarith : 0 ≤ lam / 2) hnn])
    dsimp only [Ψ]; linarith [mul_nonneg hV_pos.le
      (integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖m (T + 1) ω - gradient f (θ (T + 1) ω)‖)]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmul := mul_le_mul_of_nonneg_left (by linarith [show Ψ 1 = Ψ₁ from rfl] :
    (η / (2 * c₂)) * S_g ≤ (Ψ₁ - fStar) + (lam / 2) * S_d + (T : ℝ) * ((η / c₁) * E_noise))
    (by positivity : 0 ≤ 2 * c₂ / (η * T))
  rwa [show (2 * c₂ / (η * T)) * ((η / (2 * c₂)) * S_g) = (1 / (T : ℝ)) * S_g by
      field_simp [hη_pos.ne', hc₂.ne', hT_pos.ne'],
    show (2 * c₂ / (η * T)) * ((Ψ₁ - fStar) + (lam / 2) * S_d + (T : ℝ) * ((η / c₁) * E_noise)) =
      (2 * c₂ / (η * T)) * (Ψ₁ - fStar) + (lam * c₂ / (η * T)) * S_d + (2 * c₂ / c₁) * E_noise by
      field_simp [hη_pos.ne', hc₁.ne', hc₂.ne', hT_pos.ne']] at hmul
/-- Non-convex stationarity bound for MicroAdamW under strictly positive decoupled weight decay
($0 < \lambda$, $\eta \lambda \le 1$), controlling preconditioner drift uniformly via the
horizon-independent radius $R = \max(\|\theta_1\|, B_m / (\lambda c_1))$ and $c_2 - c_1$. -/
theorem microAdamW_positive_weight_decay_convergence
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ} {q ω_q fStar L G σ c₁ c₂ : ℝ}
    (hT : 1 ≤ T) (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) G)
    (hVar : HasBoundedGradVarianceWOn C Q gradOracle μ_g μ_q f
      β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) σ)
    (hqω : (1 + ω_q) * q < 1) (hlam : 0 < lam) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hvHat : ∀ t ∈ Finset.Icc 1 (T + 1), ∀ ω (i : Fin d),
      c₁ ≤ Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω i + ε) ∧
      Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω i + ε) ≤ c₂)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (hη_desc : η ≤ c₁ ^ 2 / (2 * (L + lam * c₂) * c₂))
    (hη_lyap : η ≤ ((1 - β₁) * c₁ / (2 * L)) * Real.sqrt (c₁ / (2 * c₂))) :
    let P := microAdamMeasure μ_g μ_q; let α₁ := 1 - β₁
    let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
    let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
    let v := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
    let fReg : ℕ → MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t ω x ↦ f x + (lam / 2) * weightedNormSq x (vSqrt (v t ω) ε)
    let Ψ₁ := ∫ ω, fReg 1 ω (θ 1 ω) ∂P +
      (η / (c₁ * α₁)) * ∫ ω, ‖m 1 ω - gradient f (θ 1 ω)‖ ^ 2 ∂P
    let B_m := (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G
    let R := max ‖θ₁‖ (B_m / (lam * c₁))
    let E_noise :=
      9 * ((1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) * G ^ 2 + 6 * G ^ 2 + 3 * σ ^ 2
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient (fReg t ω) (θ t ω)‖ ^ 2 ∂P ≤
      (2 * c₂ / (η * T)) * (Ψ₁ - fStar) + (lam * c₂ * (c₂ - c₁) * R ^ 2) / η +
      (2 * c₂ / c₁) * E_noise := by
  intro P α₁ θ m v fReg Ψ₁ B_m R E_noise
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have ht_sub : ∀ {t}, t ∈ Finset.Icc 1 T → t ∈ Finset.Icc 1 (T + 1) := fun ht ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩
  have hGrad_T : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam (fun _ ↦ η) θ₁ T G :=
    ⟨hGrad.1, hGrad.2.1, fun t ht1 htT ↦ hGrad.2.2.1 t ht1 (Nat.le_succ_of_le htT),
      fun t ht ↦ hGrad.2.2.2 t (ht_sub ht)⟩
  have hvHat_T : ∀ t ∈ Finset.Icc 1 T, ∀ ω (i : Fin d), c₁ ≤ Real.sqrt (v t ω i + ε) ∧
      Real.sqrt (v t ω i + ε) ≤ c₂ := fun t ht ↦ hvHat t (ht_sub ht)
  have hbase := microAdamW_regObjective_nonconvex_convergence hT hC hQ hf hGrad hVar hqω hlam.le
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hc₁ hc₁₂ hvHat_T hη_pos hη_desc hη_lyap; dsimp only at hbase
  set d_fn := fun t ω ↦ weightedNormSq (θ (t + 1) ω) (vSqrt (v (t + 1) ω) ε) -
    weightedNormSq (θ (t + 1) ω) (vSqrt (v t ω) ε)
  have hdrift_step : ∀ t ∈ Finset.Icc 1 T, ∫ ω, d_fn t ω ∂P ≤ (c₂ - c₁) * R ^ 2 := by
    intro t ht; have htT := (Finset.mem_Icc.mp ht).2
    have hv_m : ∀ r, Measurable (fun ω ↦ vSqrt (v r ω) ε) := fun r ↦
      (continuous_vSqrt (ε := ε)).measurable.comp
        (measurable_microAdamWV hC.1 hQ.2.1.measurable hGrad.2.1 r)
    have hθ_m := measurable_microAdamWTheta (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam)
      (η_seq := fun _ ↦ η) (θ₁ := θ₁) hC.1 hQ.2.1.measurable hGrad.2.1 (t + 1)
    have hmeas : Measurable (d_fn t) :=
      (continuous_weightedNormSq.measurable.comp (hθ_m.prodMk (hv_m (t + 1)))).sub
        (continuous_weightedNormSq.measurable.comp (hθ_m.prodMk (hv_m t)))
    have habs_le : ∀ ω, |d_fn t ω| ≤ (c₂ - c₁) * R ^ 2 := fun ω ↦ by
      have hR_le : ‖θ (t + 1) ω‖ ≤ R := microAdamW_norm_theta_le hC hQ hGrad_T hqω hβ₁0 hβ₁1.le
        hlam hη_pos hη_lam hc₁ ω (fun s hs i ↦ (hvHat_T s hs ω i).1)
        (Nat.succ_pos t) (Nat.succ_le_succ htT)
      have hv_diff (i : Fin d) : |vSqrt (v (t + 1) ω) ε i - vSqrt (v t ω) ε i| ≤ c₂ - c₁ := by
        have h1 := hvHat (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, Nat.succ_le_succ htT⟩) ω i
        have h0 := hvHat_T t ht ω i; simp only [vSqrt_apply]
        exact abs_le.mpr ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩
      dsimp only [d_fn]; rw [weightedNormSq_eq_sum, weightedNormSq_eq_sum, ← Finset.sum_sub_distrib]
      have hmid : ∑ i : Fin d, |vSqrt (v (t + 1) ω) ε i * (θ (t + 1) ω i) ^ 2 -
          vSqrt (v t ω) ε i * (θ (t + 1) ω i) ^ 2| ≤ ∑ i : Fin d, (c₂ - c₁) * (θ (t + 1) ω i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (θ (t + 1) ω i))]
          exact mul_le_mul_of_nonneg_right (hv_diff i) (sq_nonneg _)
      refine ((Finset.abs_sum_le_sum_abs _ _).trans hmid).trans ?_
      rw [← Finset.mul_sum, show ∑ i : Fin d, (θ (t + 1) ω i) ^ 2 = ‖θ (t + 1) ω‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR_le 2) (by linarith)
    exact (integral_mono (Integrable.of_bound hmeas.aestronglyMeasurable ((c₂ - c₁) * R ^ 2)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact habs_le ω)) (integrable_const _)
      fun ω ↦ (le_abs_self _).trans (habs_le ω)).trans_eq (by simp)
  have hsum_drift : ∑ t ∈ Finset.Icc 1 T, ∫ ω, d_fn t ω ∂P ≤ (T : ℝ) * ((c₂ - c₁) * R ^ 2) :=
    (Finset.sum_le_sum hdrift_step).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
  have hscaled := (mul_le_mul_of_nonneg_left hsum_drift
    (by positivity : 0 ≤ lam * c₂ / (η * T))).trans_eq (by field_simp [hη_pos.ne', hT_pos.ne'] :
      (lam * c₂ / (η * T)) * ((T : ℝ) * ((c₂ - c₁) * R ^ 2)) = (lam * c₂ * (c₂ - c₁) * R ^ 2) / η)
  linarith
/-- Non-convex stationarity bound for MicroAdamW at zero weight decay ($\lambda = 0$), bounding the
Cesàro average of $\mathbb{E}\|\nabla f(\theta_t)\|^2$ in terms of the initial Lyapunov gap and
compression plus stochastic-gradient noise. -/
theorem microAdamW_nonconvex_convergence
    {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q} [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ} {q ω_q fStar L G σ c₁ c₂ : ℝ}
    (hT : 1 ≤ T) (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η 0 (fun _ ↦ η) θ₁ (T + 1) G)
    (hVar : HasBoundedGradVarianceWOn C Q gradOracle μ_g μ_q f
      β₁ β₂ ε η 0 (fun _ ↦ η) θ₁ (T + 1) σ)
    (hqω : (1 + ω_q) * q < 1) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hvHat : ∀ t ∈ Finset.Icc 1 T, ∀ ω (i : Fin d),
      c₁ ≤ Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η 0 (fun _ ↦ η) θ₁ t ω i + ε) ∧
      Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η 0 (fun _ ↦ η) θ₁ t ω i + ε) ≤ c₂)
    (hη_pos : 0 < η) (hη_desc : η ≤ c₁ ^ 2 / (2 * L * c₂))
    (hη_lyap : η ≤ ((1 - β₁) * c₁ / (2 * L)) * Real.sqrt (c₁ / (2 * c₂))) :
    let P := microAdamMeasure μ_g μ_q; let α₁ := 1 - β₁
    let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η 0 (fun _ ↦ η) θ₁
    let m := microAdamWM C Q gradOracle β₁ β₂ ε η 0 (fun _ ↦ η) θ₁
    let Ψ₁ := ∫ ω, f (θ 1 ω) ∂P +
      (η / (c₁ * α₁)) * ∫ ω, ‖m 1 ω - gradient f (θ 1 ω)‖ ^ 2 ∂P
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (θ t ω)‖ ^ 2 ∂P ≤
      (2 * c₂ / (η * T)) * (Ψ₁ - fStar) +
      (2 * c₂ / c₁) * (9 * ((1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) * G ^ 2 +
        6 * G ^ 2 + 3 * σ ^ 2) := by
  have hgen := microAdamW_regObjective_nonconvex_convergence (lam := 0) hT hC hQ hf hGrad hVar
    hqω le_rfl hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hc₁ hc₁₂ hvHat hη_pos (by simpa using hη_desc) hη_lyap
  dsimp only at hgen; have hfReg_eq : ∀ t (ω : MicroAdamSample Ξ_g Ξ_q), (fun x ↦ f x + ((0 : ℝ) /
      2) * weightedNormSq x (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η 0 (fun _ ↦ η) θ₁ t ω) ε)) =
      f := fun _ _ ↦ by funext x; simp
  simpa only [hfReg_eq, zero_mul, zero_div, add_zero] using hgen
end RepairedConvergence
/-! ### Multidimensional Smooth Non-Convex Intended-Domain Non-Vacuity Witness (`d = 4`) -/
section NonVacuityWitness
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private noncomputable def wdTrigObj (θ : E4) : ℝ := ∑ i : Fin 4, (1 - Real.cos (θ i))
private noncomputable def wdTrigGrad (θ : E4) : E4 := WithLp.toLp 2 fun i ↦ Real.sin (θ i)
private lemma hasGradientAt_wdTrigObj (θ : E4) : HasGradientAt wdTrigObj (wdTrigGrad θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hc : ∀ i : Fin 4, HasFDerivAt (fun y : E4 ↦ 1 - Real.cos (y i))
      (Real.sin (θ i) • EuclideanSpace.proj (𝕜 := ℝ) i) θ := fun i ↦ by
    refine ((hasFDerivAt_const (1 : ℝ) θ).sub ((Real.hasDerivAt_cos (θ i)).comp_hasFDerivAt θ
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)).congr_fderiv ?_
    ext u; simp only [sub_apply, zero_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hc i).congr_fderiv ?_
  ext u; rw [sum_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, wdTrigGrad,
      RCLike.inner_apply, conj_trivial]; ring
private lemma norm_gradient_wdTrigObj_le (θ : E4) : ‖gradient wdTrigObj θ‖ ≤ 2 := by
  rw [(hasGradientAt_wdTrigObj θ).gradient]
  have hsq : ‖wdTrigGrad θ‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum (g := fun _ : Fin 4 ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by norm_num)
    simp only [wdTrigGrad, Real.norm_eq_abs, sq_abs]; exact Real.sin_sq_le_one (θ i)
  nlinarith [norm_nonneg (wdTrigGrad θ)]
private lemma isSmoothLowerBounded_wdTrigObj : IsSmoothLowerBounded wdTrigObj 0 1 := by
  refine ⟨zero_lt_one, fun θ ↦ (hasGradientAt_wdTrigObj θ).differentiableAt,
    fun θ ↦ Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Real.cos_le_one (θ i)), fun x y ↦ ?_⟩
  rw [one_mul, (hasGradientAt_wdTrigObj x).gradient, (hasGradientAt_wdTrigObj y).gradient,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [wdTrigGrad, PiLp.sub_apply, Real.norm_eq_abs]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x i) (y i)) 2
private lemma not_convexOn_wdTrigObj : ¬ ConvexOn ℝ Set.univ wdTrigObj := fun hconv ↦ by
  let x : E4 := 0; let y : E4 := WithLp.toLp 2 ![2 * Real.pi, 0, 0, 0]
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hfy : wdTrigObj y = 0 := by rw [wdTrigObj, Fin.sum_univ_four]; simp [y, Real.cos_two_pi]
  have hfm : wdTrigObj ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 2 := by
    rw [wdTrigObj, Fin.sum_univ_four]; simp [x, y]; norm_num
  rw [show wdTrigObj x = 0 by simp [wdTrigObj, x], hfy, hfm] at hmid; norm_num at hmid
/-- Four-dimensional smooth non-convex joint non-vacuity witness instantiating
`microAdamW_positive_weight_decay_convergence` with Top-$2$ gradient compression, $4$-bit
`randQuant` error quantization, $f(\theta) = \sum_{i=1}^4 (1 - \cos \theta_i)$, symmetric
Bernoulli gradient noise, positive weight decay, and initialization $\theta_1 = (1, 2, 3, 4)$. -/
theorem exists_microAdamW_positive_weight_decay_instance (T : ℕ) (hT : 1 ≤ T) :
    ∃ (C : E4 → E4) (Q : Uniform01 → E4 → E4) (μ_g : Measure Bool)
      (gradOracle : ℕ → Bool → E4 → E4) (f : E4 → ℝ) (θ₁ : E4)
      (q ω_q fStar L G σ β₁ β₂ ε η lam c₁ c₂ : ℝ),
      ¬ ConvexOn ℝ Set.univ f ∧ gradient f θ₁ ≠ 0 ∧ 0 < σ ∧ 0 < q ∧ 0 < ω_q ∧ (1 + ω_q) * q < 1 ∧
      IsProbabilityMeasure μ_g ∧ IsContractiveGradCompressor C q ∧
      IsUnbiasedErrorCompressor Q uniform01Measure ω_q ∧ IsSmoothLowerBounded f fStar L ∧
      IsUnbiasedBoundedGradWOn C Q gradOracle μ_g f β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) G ∧
      HasBoundedGradVarianceWOn C Q gradOracle μ_g uniform01Measure f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) σ ∧
      0 < lam ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ t ∈ Finset.Icc 1 (T + 1), ∀ ω (i : Fin 4),
        c₁ ≤ Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω i + ε) ∧
        Real.sqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω i + ε) ≤ c₂) ∧
      0 < η ∧ η * lam ≤ 1 ∧ η ≤ c₁ ^ 2 / (2 * (L + lam * c₂) * c₂) ∧
      η ≤ ((1 - β₁) * c₁ / (2 * L)) * Real.sqrt (c₁ / (2 * c₂)) ∧
      (let P := microAdamMeasure μ_g uniform01Measure; let α₁ := 1 - β₁
       let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
       let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
       let v := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
       let fReg (t : ℕ) (ω : MicroAdamSample Bool Uniform01) (x : E4) : ℝ :=
         f x + (lam / 2) * weightedNormSq x (vSqrt (v t ω) ε)
       let Ψ₁ := ∫ ω, fReg 1 ω (θ 1 ω) ∂P +
         (η / (c₁ * α₁)) * ∫ ω, ‖m 1 ω - gradient f (θ 1 ω)‖ ^ 2 ∂P
       let B_m := (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G
       let R := max ‖θ₁‖ (B_m / (lam * c₁))
       let E_noise :=
         9 * ((1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) * G ^ 2 + 6 * G ^ 2 + 3 * σ ^ 2
       (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient (fReg t ω) (θ t ω)‖ ^ 2 ∂P ≤
         (2 * c₂ / (η * T)) * (Ψ₁ - fStar) + (lam * c₂ * (c₂ - c₁) * R ^ 2) / η +
         (2 * c₂ / c₁) * E_noise) := by
  let C := Optimization.topKApply (Fin 4) 2; let Q := randQuant (d := 4) 4
  let e₀ : E4 := EuclideanSpace.single 0 1; let θ₁ : E4 := WithLp.toLp 2 ![1, 2, 3, 4]
  let gradOracle : ℕ → Bool → E4 → E4 :=
    fun _ ξ θ ↦ gradient wdTrigObj θ + (if ξ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀
  let q : ℝ := 1 / Real.sqrt 2; let ω_q : ℝ := 2 / 15; let G : ℝ := 5 / 2; let L : ℝ := 1
  let σ : ℝ := 1 / 2; let β₁ : ℝ := 9 / 10; let β₂ : ℝ := 99 / 100; let ε : ℝ := 1 / 100
  let lam : ℝ := 1 / 100; let B_m : ℝ := (1 + q) * (1 + (1 + ω_q) * q / (1 - (1 + ω_q) * q)) * G
  let c₁ : ℝ := Real.sqrt ε; let c₂ : ℝ := Real.sqrt (B_m ^ 2 + ε)
  let η : ℝ := min (1 / lam) (min (c₁ ^ 2 / (2 * (L + lam * c₂) * c₂))
    (((1 - β₁) * c₁ / (2 * L)) * Real.sqrt (c₁ / (2 * c₂))))
  let θt := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
  let vt := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
  have hq_pos : 0 < q := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hC : IsContractiveGradCompressor C q := by
    have htop := isContractiveGradCompressor_topK (d := 4) (k := 2) (by decide) (by decide)
    push_cast at htop; rwa [show Real.sqrt (1 - (2 : ℝ) / (4 : ℝ)) = q by
      dsimp only [q]; rw [show (1 : ℝ) - 2 / 4 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
        Real.sqrt_one]] at htop
  have hQ : IsUnbiasedErrorCompressor Q uniform01Measure ω_q := by
    have hrq := isUnbiasedErrorCompressor_randQuant (d := 4) (b := 4) (by decide) (by decide)
    push_cast at hrq; rwa [show Real.sqrt (2 * ((4 : ℝ) - 2)) / ((2 : ℝ) ^ 4 - 1) = ω_q by
      dsimp only [ω_q]; rw [show (2 : ℝ) * (4 - 2) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at hrq
  have hqω : (1 + ω_q) * q < 1 := by
    have hsq : (17 : ℝ) ^ 2 < (15 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    dsimp [q, ω_q]; rw [show (1 + (2 : ℝ) / 15) * (1 / Real.sqrt 2) = 17 / (15 * Real.sqrt 2) by
      ring, div_lt_one (by positivity)]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hf : IsSmoothLowerBounded wdTrigObj 0 L := isSmoothLowerBounded_wdTrigObj
  have hgrad_ne : gradient wdTrigObj θ₁ ≠ 0 := fun h0 ↦ by
    have hc0 : gradient wdTrigObj θ₁ 0 = 0 := by rw [h0]; simp
    rw [(hasGradientAt_wdTrigObj θ₁).gradient] at hc0; change Real.sin 1 = 0 at hc0
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' hc0
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hGrad : IsUnbiasedBoundedGradWOn C Q gradOracle Optimization.fairCoinMeasure wdTrigObj
      β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) G := by
    refine ⟨by norm_num, fun _ ↦ ?_, fun t _ _ θ ↦ ?_, fun t ht ω ↦ ?_⟩
    · exact (hf.hasLipschitzGrad.continuous_grad.measurable.comp measurable_snd).add
        (((Measurable.of_discrete : Measurable fun b : Bool ↦
          if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)).comp measurable_fst).smul_const e₀)
    · refine ⟨Integrable.of_bound Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
          (max ‖gradOracle t true θ‖ ‖gradOracle t false θ‖) (ae_of_all _ fun b ↦ by
            cases b <;> simp),
        (Optimization.integral_fairCoinMeasure (fun ξ ↦ gradOracle t ξ θ)).trans ?_⟩
      dsimp only [gradOracle]
      simp only [↓reduceIte, Bool.false_eq_true, smul_add, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rw [microAdamWGrad_of_pos (Finset.mem_Icc.mp ht).1]; dsimp only [gradOracle, G]
      have hns : ‖(if (ω (t - 1)).1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀‖ = 1 / 2 := by
        rw [norm_smul, he0_norm, mul_one]; cases (ω (t - 1)).1 <;> norm_num
      linarith [norm_add_le (gradient wdTrigObj (θt t ω))
        ((if (ω (t - 1)).1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀),
        norm_gradient_wdTrigObj_le (θt t ω)]
  have hVar : HasBoundedGradVarianceWOn C Q gradOracle Optimization.fairCoinMeasure
      uniform01Measure wdTrigObj β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (T + 1) σ := ⟨by norm_num,
    fun t ht ↦ by
      have hconst : ∀ ω : MicroAdamSample Bool Uniform01,
          ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω -
            gradient wdTrigObj (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω)‖
              ^ 2 = σ ^ 2 := fun ω ↦ by
        rw [microAdamWGrad_of_pos (Finset.mem_Icc.mp ht).1]; dsimp only [gradOracle, σ]
        rw [add_sub_cancel_left, norm_smul, he0_norm, mul_one]; cases (ω (t - 1)).1 <;> norm_num
      simp_rw [hconst, integral_const, probReal_univ, one_smul, le_rfl]⟩
  have hlam : 0 < lam := (by norm_num); have hε : 0 < ε := (by norm_num)
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr hε; have hL : 0 < L := (by norm_num)
  have hc₁₂ : c₁ ≤ c₂ := Real.sqrt_le_sqrt (by linarith [sq_nonneg B_m])
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂; have h1β₁ : 0 < 1 - β₁ := (by norm_num)
  have hvHat (t) (ht : t ∈ Finset.Icc 1 (T + 1)) (ω) (i : Fin 4) : c₁ ≤ Real.sqrt (vt t ω i + ε) ∧
      Real.sqrt (vt t ω i + ε) ≤ c₂ := ⟨Real.sqrt_le_sqrt (le_add_of_nonneg_left
      (microAdamWV_nonneg (by norm_num) (by norm_num) t ω i)), Real.sqrt_le_sqrt (add_le_add_left
      (microAdamW_norm_v_le hC hQ hGrad hqω (by norm_num) (by norm_num) (Finset.mem_Icc.mp ht).2
        ω i) ε)⟩
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_lam : η * lam ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hlam.le).trans_eq (one_div_mul_cancel hlam.ne')
  have hη_desc : η ≤ c₁ ^ 2 / (2 * (L + lam * c₂) * c₂) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hη_lyap : η ≤ ((1 - β₁) * c₁ / (2 * L)) * Real.sqrt (c₁ / (2 * c₂)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨C, Q, Optimization.fairCoinMeasure, gradOracle, wdTrigObj, θ₁, q, ω_q, 0, L, G, σ, β₁, β₂,
    ε, η, lam, c₁, c₂, not_convexOn_wdTrigObj, hgrad_ne, by norm_num, hq_pos, by norm_num, hqω,
    inferInstance, hC, hQ, hf, hGrad, hVar, hlam, by norm_num, by norm_num,
    by norm_num, by norm_num, hε, hc₁, hc₁₂, hvHat, hη_pos, hη_lam, hη_desc, hη_lyap,
    microAdamW_positive_weight_decay_convergence hT hC hQ hf hGrad hVar hqω hlam (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hε hc₁ hc₁₂ hvHat hη_pos hη_lam hη_desc hη_lyap⟩
end NonVacuityWitness
end Papers.arxiv_2405_15593
