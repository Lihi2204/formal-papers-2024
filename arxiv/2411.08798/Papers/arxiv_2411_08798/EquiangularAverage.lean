module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v1), https://arxiv.org/abs/2411.08798v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08798.Reparameterization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Average Vector Fixed Point and Loss Monotonicity in Equiangular Frames

Formalizes the Section 3 average-vector fixed-point lemma (L460–479) and the Appendix C
monotonicity analysis of $L_\beta(\bar{w})$ in $\beta \in [0, 1]$ (L483–488, L976–995) of
Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v1`).

## Main declarations

* `avgVec`, `norm_sum_equiangular_sq`, `norm_avgVec_eq_one`, `inner_avgVec_eq`: normalized
  average $\bar{w} = \|\sum_{j=1}^k v_j\|^{-1} \sum_{j=1}^k v_j$ of the index vectors and its
  norm and inner products for an equiangular frame.
* `isSphericalFixedPoint_avgVec`, `isSphericalFixedPoint_avgVec_of_two_le`: $\bar{w}$ is a
  spherical fixed point of `dualSphereLoss` when the index vectors form an equiangular frame.
* `equiangularAvgLoss`, `loss_avgVec_equiangular`, `loss_avgVec_at_zero`, `loss_avgVec_at_one`,
  `hasDerivAt_equiangularAvgLoss`, `deriv_equiangularAvgLoss_neg`, `loss_avgVec_strictAntiOn`,
  `loss_avgVec_one_lt_zero`: closed-form series for $L_\beta(\bar{w})$, boundary values at
  $\beta = 0$ and $\beta = 1$, negative derivative on $(0, 1)$, and strict decrease on $[0, 1]$ for
  $k \ge 2$.
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Average Index Vector and Equiangular Fixed-Point Lemma -/

section AverageVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized sum of the index vectors $\bar{w} = \|\sum_{j=1}^k v_j\|^{-1} \sum_{j=1}^k v_j$. -/
noncomputable def avgVec {k : ℕ} (v : Fin k → E) : E :=
  ‖∑ j : Fin k, v j‖⁻¹ • ∑ j : Fin k, v j

/-- Definitional expansion of `avgVec`. -/
@[grind =]
theorem avgVec_def {k : ℕ} (v : Fin k → E) :
    avgVec v = ‖∑ j : Fin k, v j‖⁻¹ • ∑ j : Fin k, v j := by
  rfl

private lemma inner_sum_equiangular {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) (i : Fin k) :
    ⟪v i, ∑ j : Fin k, v j⟫_ℝ = 1 + β * ((k : ℝ) - 1) := by
  have hones := congrFun (equiangular_gram_mulVec_ones hequi) i
  simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    at hones
  rw [inner_sum, hones]

/-- Squared norm of the sum of index vectors in an equiangular frame:
$\|\sum_{j=1}^k v_j\|^2 = k (1 + \beta (k - 1))$. -/
theorem norm_sum_equiangular_sq {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) :
    ‖∑ j : Fin k, v j‖ ^ 2 = (k : ℝ) * (1 + β * ((k : ℝ) - 1)) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum_equiangular hequi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma one_add_beta_mul_sub_pos {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) :
    0 < 1 + β * ((k : ℝ) - 1) := by
  linarith [mul_nonneg hβ0 (sub_nonneg.mpr (Nat.one_le_cast.mpr hk))]

private lemma norm_sum_equiangular_eq_sqrt {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) :
    ‖∑ j : Fin k, v j‖ = Real.sqrt ((k : ℝ) * (1 + β * ((k : ℝ) - 1))) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_equiangular_sq hequi]

/-- For an equiangular frame with $k \ge 1$, the average vector $\bar{w}$ has unit norm. -/
theorem norm_avgVec_eq_one {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) :
    ‖avgVec v‖ = 1 := by
  rw [avgVec_def, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < ‖∑ j : Fin k, v j‖ := by
    rw [norm_sum_equiangular_eq_sqrt hequi]
    exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk) (one_add_beta_mul_sub_pos hk hequi.1))
  rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Inner product of $\bar{w}$ with each index vector in an equiangular frame:
$\langle \bar{w}, v_j \rangle = \sqrt{\frac{1 + \beta(k - 1)}{k}}$. -/
theorem inner_avgVec_eq {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) (j : Fin k) :
    ⟪avgVec v, v j⟫_ℝ = Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt j.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set A : ℝ := 1 + β * ((k : ℝ) - 1)
  have hA_pos : 0 < A := one_add_beta_mul_sub_pos hk hequi.1
  rw [avgVec_def, real_inner_smul_left, real_inner_comm (v j) (∑ i : Fin k, v i),
    inner_sum_equiangular hequi, norm_sum_equiangular_eq_sqrt hequi]
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * A) := Real.sqrt_pos.mpr (mul_pos hk_pos hA_pos)
  rw [inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne']
  calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_pos.le).symm
    _ = Real.sqrt ((k : ℝ) * A * (A / (k : ℝ))) := by congr 1; field_simp [hk_pos.ne']
    _ = Real.sqrt ((k : ℝ) * A) * Real.sqrt (A / (k : ℝ)) :=
        Real.sqrt_mul (mul_pos hk_pos hA_pos).le _

/-- Coordinate evaluation of `projVec v (avgVec v)` for an equiangular frame. -/
theorem projVec_avgVec_apply {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) (j : Fin k) :
    projVec v (avgVec v) j = Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) := by
  rw [projVec_apply, real_inner_comm, inner_avgVec_eq hequi j]

private lemma hasGradientAt_dualSphereLoss_complete [CompleteSpace E] {k : ℕ}
    {σ σ_star : ℝ → ℝ} {v : Fin k → E} {C : ℝ} {w : E} {g₀ : EuclideanSpace ℝ (Fin k)}
    (hg₀ : HasGradientAt (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      g₀ (WithLp.toLp 2 (projVec v w))) :
    HasGradientAt (dualSphereLoss σ σ_star v C) (∑ j : Fin k, g₀.ofLp j • v j) w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg₀ ⊢
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ∑ j : Fin k, (innerSL ℝ (v j)).smulRight (EuclideanSpace.single j (1 : ℝ))
  have hP_eq : ∀ x : E, P x = WithLp.toLp 2 (projVec v x) := fun x ↦ by
    ext i; simp [P, Pi.single_apply]
  have hcomp : HasFDerivAt (dualSphereLoss σ σ_star v C)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) g₀).comp P) w :=
    ((hP_eq w).symm ▸ hg₀).comp w P.hasFDerivAt |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [hP_eq x])
  refine hcomp.congr_fderiv ?_
  ext dx
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hP_eq dx,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_inner, real_inner_smul_left,
    projVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit Euclidean gradient of `dualSphereLoss` at $\bar{w}$ for an equiangular frame, showing
that $\nabla L_{\mathrm{dual}}(\bar{w})$ is a scalar multiple of $\bar{w}$. -/
theorem hasGradientAt_dualSphereLoss_avgVec [CompleteSpace E] {k : ℕ} (hk : 1 ≤ k)
    {σ σ_star : ℝ → ℝ} {p_star : ℕ} {lam_max : ℝ}
    (hp : HasInformationExponent σ_star p_star)
    {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    (hlam : (1 + β * ((k : ℝ) - 1)) / (k : ℝ) < lam_max)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max) (C : ℝ) :
    HasGradientAt (dualSphereLoss σ σ_star v C)
      ((-(∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          (Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ))) ^ (r + p_star - 1)) *
        ‖∑ j : Fin k, v j‖) • avgVec v)
      (avgVec v) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hA_pos : 0 < 1 + β * ((k : ℝ) - 1) := one_add_beta_mul_sub_pos hk hequi.1
  have hquot_pos : 0 < (1 + β * ((k : ℝ) - 1)) / (k : ℝ) := div_pos hA_pos hk_pos
  have hu : ∀ j : Fin k, |(WithLp.toLp 2 (projVec v (avgVec v))).ofLp j| < Real.sqrt lam_max := by
    intro j
    change |projVec v (avgVec v) j| < Real.sqrt lam_max
    rw [projVec_avgVec_apply hequi j, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_lt_sqrt hquot_pos.le hlam
  have hg := hasGradientAt_dualSphereLoss_complete
    (hasGradientAt_dualLoss (hquot_pos.trans hlam) hp hconv k C hu)
  have heq : (∑ j : Fin k,
      (-(∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          (WithLp.toLp 2 (projVec v (avgVec v))).ofLp j ^ (r + p_star - 1))) • v j) =
      (-(∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          (Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ))) ^ (r + p_star - 1)) *
        ‖∑ j : Fin k, v j‖) • avgVec v := by
    change (∑ j : Fin k,
      (-(∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          projVec v (avgVec v) j ^ (r + p_star - 1))) • v j) = _
    simp_rw [projVec_avgVec_apply hequi]
    rw [← Finset.smul_sum, avgVec_def, smul_smul]
    have hnorm_pos : 0 < ‖∑ j : Fin k, v j‖ := by
      rw [norm_sum_equiangular_eq_sqrt hequi]
      exact Real.sqrt_pos.mpr (mul_pos hk_pos hA_pos)
    congr 1
    field_simp [hnorm_pos.ne']
  exact heq ▸ hg

/-- For an equiangular frame with $k \ge 1$ and series convergence beyond
$\frac{1 + \beta(k - 1)}{k}$, $\bar{w}$ is a spherical fixed point of `dualSphereLoss`. -/
theorem isSphericalFixedPoint_avgVec [CompleteSpace E] {k : ℕ} (hk : 1 ≤ k)
    {σ σ_star : ℝ → ℝ} {p_star : ℕ} {lam_max : ℝ}
    (hp : HasInformationExponent σ_star p_star)
    {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    (hlam : (1 + β * ((k : ℝ) - 1)) / (k : ℝ) < lam_max)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max) (C : ℝ) :
    IsSphericalFixedPoint (dualSphereLoss σ σ_star v C) (avgVec v) := by
  have hnorm := norm_avgVec_eq_one hk hequi
  refine ⟨hnorm, ?_⟩
  rw [(hasGradientAt_dualSphereLoss_avgVec hk hp hequi hlam hconv C).gradient,
    sphereProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one,
    sub_self]

/-- Specialization of `isSphericalFixedPoint_avgVec` to $k \ge 2$ at the exact largest eigenvalue
$\lambda_{\max}(A) = 1 + \beta(k - 1)$ of the equiangular Gram matrix. -/
theorem isSphericalFixedPoint_avgVec_of_two_le [CompleteSpace E] {k : ℕ} (hk : 2 ≤ k)
    {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    (hp : HasInformationExponent σ_star p_star)
    {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    (hconv : AssumpSeriesConvergence σ σ_star p_star (1 + β * ((k : ℝ) - 1))) (C : ℝ) :
    IsSphericalFixedPoint (dualSphereLoss σ σ_star v C) (avgVec v) := by
  have hk1 : 1 ≤ k := by omega
  have hA_pos : 0 < 1 + β * ((k : ℝ) - 1) := one_add_beta_mul_sub_pos hk1 hequi.1
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact isSphericalFixedPoint_avgVec hk1 hp hequi (div_lt_self hA_pos hk_gt) hconv C

end AverageVector

/-! ### Dependence of $L_\beta(\bar{w})$ on the Equiangular Correlation $\beta$ -/

section LossAtAverage

/-- Closed-form correlation loss at $\bar{w}$ as a function of $\beta$:
$L_\beta(\bar{w}) = C - \sum_{r=0}^\infty c_{r+p^*} k
\left(\frac{1 + (k - 1)\beta}{k}\right)^{(r+p^*)/2}$. -/
noncomputable def equiangularAvgLoss (c : ℕ → ℝ) (p_star k : ℕ) (C β : ℝ) : ℝ :=
  C - ∑' r : ℕ, c (r + p_star) * (k : ℝ) *
    ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2)

/-- Definitional expansion of `equiangularAvgLoss`. -/
theorem equiangularAvgLoss_def (c : ℕ → ℝ) (p_star k : ℕ) (C : ℝ) :
    equiangularAvgLoss c p_star k C = fun β ↦
      C - ∑' r : ℕ, c (r + p_star) * (k : ℝ) *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2) := by
  rfl

/-- Pointwise evaluation of `equiangularAvgLoss`. -/
@[simp, grind =]
theorem equiangularAvgLoss_apply (c : ℕ → ℝ) (p_star k : ℕ) (C β : ℝ) :
    equiangularAvgLoss c p_star k C β =
      C - ∑' r : ℕ, c (r + p_star) * (k : ℝ) *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2) := by
  rfl

/-- Evaluation of `dualSphereLoss` at $\bar{w}$ for an equiangular frame equals
`equiangularAvgLoss`. -/
theorem loss_avgVec_equiangular {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    (hp : HasInformationExponent σ_star p_star) (h0 : normHermiteCoeff σ_star 0 = 0)
    {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β) (C : ℝ)
    (hsum : Summable fun p : ℕ ↦ corrCoeff σ σ_star p *
      (Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ))) ^ p) :
    dualSphereLoss σ σ_star v C (avgVec v) =
      equiangularAvgLoss (corrCoeff σ σ_star) p_star k C β := by
  have hsum_j : ∀ j : Fin k,
      Summable fun p : ℕ ↦ corrCoeff σ σ_star p * projVec v (avgVec v) j ^ p := fun j ↦ by
    simpa only [projVec_avgVec_apply hequi j] using hsum
  have hds : dualSphereLoss σ σ_star v C (avgVec v) =
      dualLoss σ σ_star k C (projVec v (avgVec v)) := by simp
  rw [hds, dualLoss_eq_tsum_corrCoeff hp h0 k C hsum_j, equiangularAvgLoss_apply]
  congr 1
  refine tsum_congr fun r ↦ ?_
  have hq_nn : 0 ≤ (1 + ((k : ℝ) - 1) * β) / (k : ℝ) := by
    rw [mul_comm ((k : ℝ) - 1) β]
    exact div_nonneg (one_add_beta_mul_sub_pos hk hequi.1).le (Nat.cast_pos.mpr hk).le
  have hpow : ∀ j : Fin k, projVec v (avgVec v) j ^ (r + p_star) =
      ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2) := fun j ↦ by
    rw [projVec_avgVec_apply hequi j, mul_comm β ((k : ℝ) - 1), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
    congr 1; ring
  simp_rw [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Value of $L_\beta(\bar{w})$ at $\beta = 0$ (orthogonal frame):
$C - \sum_{r=0}^\infty c_{r+p^*} k^{1 - (r+p^*)/2}$. -/
theorem loss_avgVec_at_zero (c : ℕ → ℝ) (p_star : ℕ) {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    equiangularAvgLoss c p_star k C 0 =
      C - ∑' r : ℕ, c (r + p_star) * (k : ℝ) ^ (1 - ((r + p_star : ℕ) : ℝ) / 2) := by
  rw [equiangularAvgLoss_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  congr 1
  refine tsum_congr fun r ↦ ?_
  have h0 : (1 + ((k : ℝ) - 1) * 0) / (k : ℝ) = (k : ℝ)⁻¹ := by rw [mul_zero, add_zero, one_div]
  rw [h0, Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le, mul_assoc]
  congr 1
  calc (k : ℝ) * (k : ℝ) ^ (-(((r + p_star : ℕ) : ℝ) / 2))
      = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(((r + p_star : ℕ) : ℝ) / 2)) := by rw [Real.rpow_one]
    _ = (k : ℝ) ^ (1 - ((r + p_star : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hk_pos, sub_eq_add_neg]

/-- Value of $L_\beta(\bar{w})$ at $\beta = 1$ (collapsed single-index frame):
$C - \sum_{r=0}^\infty c_{r+p^*} k$. -/
theorem loss_avgVec_at_one (c : ℕ → ℝ) (p_star : ℕ) {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    equiangularAvgLoss c p_star k C 1 =
      C - ∑' r : ℕ, c (r + p_star) * (k : ℝ) := by
  rw [equiangularAvgLoss_apply]
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  congr 1
  refine tsum_congr fun r ↦ ?_
  have h1 : (1 + ((k : ℝ) - 1) * 1) / (k : ℝ) = 1 := by field_simp [hk_ne]; ring
  rw [h1, Real.one_rpow, mul_one]

private lemma rpow_sub_one_le_sqrt_of_Icc {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ ((p : ℝ) / 2 - 1) ≤ Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hk)
  set q : ℝ := (1 + ((k : ℝ) - 1) * β) / (k : ℝ)
  have hq_ge : (k : ℝ)⁻¹ ≤ q := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hk1 hβ.1]) hk_pos.le
  have hq_pos : 0 < q := (inv_pos.mpr hk_pos).trans_le hq_ge
  have hq_le_one : q ≤ 1 := (div_le_one hk_pos).mpr (by nlinarith [hβ.2, hk1])
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hexp : ((1 : ℕ) : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp]
    calc q ^ (-(1 / 2 : ℝ)) ≤ ((k : ℝ)⁻¹) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hk_pos) hq_ge (by norm_num)
      _ = Real.sqrt (k : ℝ) := by
          rw [Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le, Real.sqrt_eq_rpow]
          congr 1; ring
  · have hexp_nn : 0 ≤ (p : ℝ) / 2 - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    calc q ^ ((p : ℝ) / 2 - 1) ≤ (1 : ℝ) ^ ((p : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow hq_pos.le hq_le_one hexp_nn
      _ = 1 := Real.one_rpow _
      _ ≤ Real.sqrt (k : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hk)

private lemma term_bound_on_Icc {c : ℕ → ℝ} {p_star k : ℕ} (_hp1 : 1 ≤ p_star) (hk : 2 ≤ k)
    (hc_nn : ∀ p ≥ p_star, 0 ≤ c p) (r : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ c (r + p_star) * (k : ℝ) *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2) ∧
      c (r + p_star) * (k : ℝ) *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2) ≤
        c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))
  have hq_pos : 0 < (1 + ((k : ℝ) - 1) * β) / (k : ℝ) :=
    div_pos (by nlinarith [hβ.1, hk_sub_nn]) hk_pos
  have hq_le1 : (1 + ((k : ℝ) - 1) * β) / (k : ℝ) ≤ 1 :=
    (div_le_one hk_pos).mpr (by nlinarith [hβ.2, hk_sub_nn])
  have hrpow_le1 : ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2) ≤ 1 :=
    (Real.rpow_le_rpow hq_pos.le hq_le1 (by positivity)).trans_eq (Real.one_rpow _)
  have hc_r : 0 ≤ c (r + p_star) := hc_nn _ (by omega)
  have hp_ge1 : (1 : ℝ) ≤ ((r + p_star : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  refine ⟨mul_nonneg (mul_nonneg hc_r hk_pos.le) (Real.rpow_nonneg hq_pos.le _), ?_⟩
  calc c (r + p_star) * (k : ℝ) *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2)
      ≤ c (r + p_star) * (k : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hrpow_le1 (mul_nonneg hc_r hk_pos.le)
    _ = c (r + p_star) * (k : ℝ) := mul_one _
    _ ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc_r hp_ge1) hk_pos.le

private lemma deriv_term_bound_on_Ioo {c : ℕ → ℝ} {p_star k : ℕ} (hp1 : 1 ≤ p_star) (hk : 2 ≤ k)
    (hc_nn : ∀ p ≥ p_star, 0 ≤ c p) (r : ℕ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) / 2 *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2 - 1) *
        ((k : ℝ) - 1) ∧
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) / 2 *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2 - 1) *
        ((k : ℝ) - 1) ≤
        c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (Real.sqrt (k : ℝ) * ((k : ℝ) - 1) / 2) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_sub_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hk1)
  have hq_pos : 0 < (1 + ((k : ℝ) - 1) * β) / (k : ℝ) :=
    div_pos (by nlinarith [hβ.1, hk_sub_nn]) hk_pos
  have hc_r : 0 ≤ c (r + p_star) := hc_nn _ (by omega)
  have hb := rpow_sub_one_le_sqrt_of_Icc hk1 (p := r + p_star) (by omega) ⟨hβ.1.le, hβ.2.le⟩
  refine ⟨mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hc_r (Nat.cast_nonneg _)) (by norm_num))
    (Real.rpow_nonneg hq_pos.le _)) hk_sub_nn, ?_⟩
  calc c (r + p_star) * ((r + p_star : ℕ) : ℝ) / 2 *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2 - 1) * ((k : ℝ) - 1)
      ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) / 2 * Real.sqrt (k : ℝ) * ((k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
          (div_nonneg (mul_nonneg hc_r (Nat.cast_nonneg _)) (by norm_num))) hk_sub_nn
    _ = c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          (Real.sqrt (k : ℝ) * ((k : ℝ) - 1) / 2) := by ring

/-- Term-by-term derivative of $L_\beta(\bar{w})$ with respect to $\beta \in (0, 1)$:
$\frac{d}{d\beta} L_\beta(\bar{w}) = -\sum_{r=0}^\infty \frac{c_{r+p^*}(r+p^*)}{2}
\left(\frac{1 + (k - 1)\beta}{k}\right)^{(r+p^*)/2 - 1} (k - 1)$. -/
theorem hasDerivAt_equiangularAvgLoss {c : ℕ → ℝ} {p_star k : ℕ} (hp1 : 1 ≤ p_star)
    (hk : 2 ≤ k) (hc_nn : ∀ p ≥ p_star, 0 ≤ c p)
    (hsum : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ))
    (C : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (equiangularAvgLoss c p_star k C)
      (-(∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) / 2 *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2 - 1) *
        ((k : ℝ) - 1)))
      β := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))
  let g : ℕ → ℝ → ℝ := fun r y ↦ c (r + p_star) * (k : ℝ) *
    ((1 + ((k : ℝ) - 1) * y) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2)
  let g' : ℕ → ℝ → ℝ := fun r y ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) / 2 *
    ((1 + ((k : ℝ) - 1) * y) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2 - 1) * ((k : ℝ) - 1)
  have hg_deriv : ∀ r y, y ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (g r) (g' r y) y := by
    intro r y hy
    have hq_pos : 0 < (1 + ((k : ℝ) - 1) * y) / (k : ℝ) :=
      div_pos (by nlinarith [hy.1, hk_sub_nn]) hk_pos
    have hlin : HasDerivAt (fun z : ℝ ↦ (1 + ((k : ℝ) - 1) * z) / (k : ℝ))
        (((k : ℝ) - 1) / (k : ℝ)) y :=
      (((hasDerivAt_id y).const_mul ((k : ℝ) - 1)).const_add 1 |>.div_const (k : ℝ)).congr_deriv
        (by ring)
    have hrpow := hlin.rpow_const (p := ((r + p_star : ℕ) : ℝ) / 2) (Or.inl hq_pos.ne')
    refine (hrpow.const_mul (c (r + p_star) * (k : ℝ))).congr_deriv ?_
    dsimp only [g']; field_simp [hk_pos.ne']
  have hg'_bound : ∀ r y, y ∈ Set.Ioo (0 : ℝ) 1 →
      ‖g' r y‖ ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (Real.sqrt (k : ℝ) * ((k : ℝ) - 1) / 2) := fun r y hy ↦ by
    have hb := deriv_term_bound_on_Ioo hp1 hk hc_nn r hy
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hg0 : Summable fun r : ℕ ↦ g r β :=
    Summable.of_nonneg_of_le (fun r ↦ (term_bound_on_Icc hp1 hk hc_nn r ⟨hβ.1.le, hβ.2.le⟩).1)
      (fun r ↦ (term_bound_on_Icc hp1 hk hc_nn r ⟨hβ.1.le, hβ.2.le⟩).2) (hsum.mul_right (k : ℝ))
  have htsum_d := hasDerivAt_tsum_of_isPreconnected (hsum.mul_right _) isOpen_Ioo
    isPreconnected_Ioo hg_deriv hg'_bound hβ hg0 hβ
  exact (((hasDerivAt_const β C).sub htsum_d).congr_deriv (zero_sub _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (equiangularAvgLoss_apply c p_star k C y).symm)

/-- For $k \ge 2$, $p^* \ge 1$, $c_{p^*} > 0$, and $c_p \ge 0$ for $p \ge p^*$, the derivative
$\frac{d}{d\beta} L_\beta(\bar{w})$ is strictly negative on $(0, 1)$. -/
theorem deriv_equiangularAvgLoss_neg {c : ℕ → ℝ} {p_star k : ℕ} (hp1 : 1 ≤ p_star)
    (hk : 2 ≤ k) (hc_pos : 0 < c p_star) (hc_nn : ∀ p ≥ p_star, 0 ≤ c p)
    (hsum : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ))
    (C : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (equiangularAvgLoss c p_star k C) β < 0 := by
  rw [(hasDerivAt_equiangularAvgLoss hp1 hk hc_nn hsum C hβ).deriv, neg_lt_zero]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hq_pos : 0 < (1 + ((k : ℝ) - 1) * β) / (k : ℝ) :=
    div_pos (by nlinarith [hβ.1, hk_sub_pos]) hk_pos
  have hf_summable : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) / 2 *
      ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2 - 1) * ((k : ℝ) - 1) :=
    Summable.of_nonneg_of_le (fun r ↦ (deriv_term_bound_on_Ioo hp1 hk hc_nn r hβ).1)
      (fun r ↦ (deriv_term_bound_on_Ioo hp1 hk hc_nn r hβ).2) (hsum.mul_right _)
  have hf0_pos : 0 < c (0 + p_star) * ((0 + p_star : ℕ) : ℝ) / 2 *
      ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((0 + p_star : ℕ) : ℝ) / 2 - 1) * ((k : ℝ) - 1) := by
    rw [zero_add]
    exact mul_pos (mul_pos (div_pos (mul_pos hc_pos (Nat.cast_pos.mpr hp1)) (by norm_num))
      (Real.rpow_pos_of_pos hq_pos _)) hk_sub_pos
  exact lt_of_lt_of_le hf0_pos
    (hf_summable.le_tsum 0 fun r _ ↦ (deriv_term_bound_on_Ioo hp1 hk hc_nn r hβ).1)

/-- Strict decrease (`StrictAntiOn`) of $\beta \mapsto L_\beta(\bar{w})$ on $[0, 1]$ for $k \ge 2$,
$p^* \ge 1$, $c_{p^*} > 0$, and $c_p \ge 0$. -/
theorem loss_avgVec_strictAntiOn {c : ℕ → ℝ} {p_star k : ℕ} (hp1 : 1 ≤ p_star)
    (hk : 2 ≤ k) (hc_pos : 0 < c p_star) (hc_nn : ∀ p ≥ p_star, 0 ≤ c p)
    (hsum : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ)) (C : ℝ) :
    StrictAntiOn (equiangularAvgLoss c p_star k C) (Set.Icc (0 : ℝ) 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))
  have hcont_tsum : ContinuousOn
      (fun β : ℝ ↦ ∑' r : ℕ, c (r + p_star) * (k : ℝ) *
        ((1 + ((k : ℝ) - 1) * β) / (k : ℝ)) ^ (((r + p_star : ℕ) : ℝ) / 2))
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun r ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (k : ℝ))
      (fun r ↦ ?_) (hsum.mul_right (k : ℝ)) (fun r β hβ ↦ ?_)
    · refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun β hβ ↦ Or.inl ?_)
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div_const _
      · exact (div_pos (by nlinarith [hβ.1, hk_sub_nn]) hk_pos).ne'
    · have hb := term_bound_on_Icc hp1 hk hc_nn r hβ
      rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hcont : ContinuousOn (equiangularAvgLoss c p_star k C) (Set.Icc (0 : ℝ) 1) := by
    rw [equiangularAvgLoss_def]; exact continuousOn_const.sub hcont_tsum
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont fun β hβ ↦ ?_
  rw [interior_Icc] at hβ
  exact deriv_equiangularAvgLoss_neg hp1 hk hc_pos hc_nn hsum C hβ

/-- Endpoint comparison $L_1(\bar{w}) < L_0(\bar{w})$ for $k \ge 2$, $p^* \ge 1$, $c_{p^*} > 0$,
and $c_p \ge 0$. -/
theorem loss_avgVec_one_lt_zero {c : ℕ → ℝ} {p_star k : ℕ} (hp1 : 1 ≤ p_star)
    (hk : 2 ≤ k) (hc_pos : 0 < c p_star) (hc_nn : ∀ p ≥ p_star, 0 ≤ c p)
    (hsum : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ)) (C : ℝ) :
    equiangularAvgLoss c p_star k C 1 < equiangularAvgLoss c p_star k C 0 :=
  loss_avgVec_strictAntiOn hp1 hk hc_pos hc_nn hsum C ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one

end LossAtAverage

end Papers.arxiv_2411_08798
