module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10276.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Reduction to Compactly Supported Lipschitz Functions (Section 3)

Formalization of Section 3 of Bobkov and Götze, *Quantified Cramér–Wold Continuity Theorem for
the Kantorovich Transport Distance* (`arXiv:2412.10276`):

- Radial distance cutoff $\psi_r(x) = \max(0, 1 - \frac{2}{r} \mathrm{dist}(B_{r/2}, x))$
  and truncated test function $u_r = u \cdot \psi_r$ satisfying $\|u_r\|_{\mathrm{Lip}} \le 3$
  and $\frac{1}{3} u_r \in U_r$.
- Tail $L^1$ bound $\int_{\|x\| > r/2} \|x\| \, d\mu(x) \le b^p (2 / r)^{p - 1}$ under a $p$-th
  moment bound $\int \|x\|^p \, d\mu(x) \le b^p$ ($p > 1$).
- **Lemma 3.1** (`wassersteinEDist_toReal_le_truncatedWassersteinW1`):
  $$W_1(\mu, \nu) \le 3 \, W^{(r)}(\mu, \nu) + 4 b \left(\frac{2b}{r}\right)^{p - 1}.$$

## Main declarations

- `Papers.arxiv_2412_10276.radialCutoff`
- `Papers.arxiv_2412_10276.truncatedLipFun`
- `Papers.arxiv_2412_10276.lipschitzWith_truncatedLipFun`
- `Papers.arxiv_2412_10276.setIntegral_norm_gt_half_le`
- `Papers.arxiv_2412_10276.wassersteinEDist_toReal_le_truncatedWassersteinW1`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 3, Equation (3.1), and Lemma 3.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_10276

/-! ### 1. Radial Distance Cutoff $\psi_r$ and Truncated Lipschitz Functions $u_r$ -/

section Cutoff

/-- Radial Lipschitz cutoff $\psi_r(x) = \max(0, 1 - \frac{2}{r} \mathrm{dist}(B_{r/2}, x))$
from Section 3. -/
def radialCutoff {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (1 - (2 / r) *
    Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)))

/-- Definitional expansion of `radialCutoff`. -/
theorem radialCutoff_def {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialCutoff r x = max 0 (1 - (2 / r) *
      Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2))) := rfl

/-- `radialCutoff r x` is always nonnegative. -/
theorem radialCutoff_nonneg {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialCutoff r x :=
  le_max_left 0 _

/-- For $0 < r$, `radialCutoff r x ≤ 1`. -/
theorem radialCutoff_le_one {d : ℕ} {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    radialCutoff r x ≤ 1 := by
  rw [radialCutoff_def, max_le_iff]
  refine ⟨zero_le_one, ?_⟩
  have hdist : 0 ≤ Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) :=
    Metric.infDist_nonneg
  have hmul : 0 ≤ (2 / r) *
      Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
    positivity
  linarith

private lemma abs_infDist_sub_infDist_le_dist {d : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : s.Nonempty)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |Metric.infDist x s - Metric.infDist y s| ≤ dist x y := by
  have h1 : ∀ a b : EuclideanSpace ℝ (Fin d),
      Metric.infDist a s - dist a b ≤ Metric.infDist b s := by
    intro a b
    refine (Metric.le_infDist hs).2 fun z hz ↦ ?_
    have haz : Metric.infDist a s ≤ dist a z := Metric.infDist_le_dist_of_mem hz
    have htri : dist a z ≤ dist a b + dist b z := dist_triangle a b z
    linarith
  rw [abs_le]
  constructor
  · have := h1 y x
    rw [dist_comm y x] at this
    linarith
  · have := h1 x y
    linarith

/-- For $0 < r$, `radialCutoff r` is $(2 / r)$-Lipschitz. -/
theorem lipschitzWith_radialCutoff (d : ℕ) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (2 / r)) (radialCutoff (d := d) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal (2 / r) (by positivity), radialCutoff_def, radialCutoff_def]
  set s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)
  have hs : s.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  set dx := Metric.infDist x s
  set dy := Metric.infDist y s
  have hmax : |max 0 (1 - (2 / r) * dx) - max 0 (1 - (2 / r) * dy)| ≤
      |(1 - (2 / r) * dx) - (1 - (2 / r) * dy)| := by
    rcases le_total 0 (1 - (2 / r) * dx) with hx | hx <;>
      rcases le_total 0 (1 - (2 / r) * dy) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
      linarith [le_abs_self ((1 - (2 / r) * dx) - (1 - (2 / r) * dy))]
    · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
      linarith [neg_le_abs ((1 - (2 / r) * dx) - (1 - (2 / r) * dy))]
    · simp [max_eq_left hx, max_eq_left hy]
  have hsub : |(1 - (2 / r) * dx) - (1 - (2 / r) * dy)| = (2 / r) * |dx - dy| := by
    rw [show (1 - (2 / r) * dx) - (1 - (2 / r) * dy) = (2 / r) * (dy - dx) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 / r), abs_sub_comm]
  have hinf : |dx - dy| ≤ dist x y := abs_infDist_sub_infDist_le_dist s hs x y
  calc |max 0 (1 - (2 / r) * dx) - max 0 (1 - (2 / r) * dy)|
      ≤ (2 / r) * |dx - dy| := hmax.trans_eq hsub
    _ ≤ (2 / r) * dist x y := mul_le_mul_of_nonneg_left hinf (by positivity)

/-- On the closed ball $\|x\| \le r / 2$, `radialCutoff r x = 1`. -/
theorem radialCutoff_eq_one_of_norm_le {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ r / 2) :
    radialCutoff r x = 1 := by
  have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [radialCutoff_def, Metric.infDist_zero_of_mem hmem, mul_zero, sub_zero]
  exact max_eq_right zero_le_one

/-- Outside the open ball of radius $r$ ($\|x\| \ge r > 0$), `radialCutoff r x = 0`. -/
theorem radialCutoff_eq_zero_of_le_norm {d : ℕ} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : r ≤ ‖x‖) :
    radialCutoff r x = 0 := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hinf : r / 2 ≤
      Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
    refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have htri : ‖x‖ ≤ ‖y‖ + dist x y := by
      simpa [dist_eq_norm] using norm_le_insert' x y
    linarith
  rw [radialCutoff_def, max_eq_left]
  have hmul : 1 ≤ (2 / r) *
      Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
    calc (1 : ℝ) = (2 / r) * (r / 2) := by field_simp [hr.ne']
      _ ≤ (2 / r) *
            Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) :=
          mul_le_mul_of_nonneg_left hinf (by positivity)
  linarith

/-- Truncated Lipschitz test function $u_r(x) = u(x) \psi_r(x)$ from Section 3. -/
def truncatedLipFun {d : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x * radialCutoff r x

/-- Definitional expansion of `truncatedLipFun`. -/
theorem truncatedLipFun_def {d : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncatedLipFun r u x = u x * radialCutoff r x := rfl

/-- If $u(0) = 0$, then $u_r(0) = 0$. -/
theorem truncatedLipFun_zero {d : ℕ} (r : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu0 : u 0 = 0) :
    truncatedLipFun r u 0 = 0 := by
  simp [truncatedLipFun_def, hu0]

/-- Equation (3.1a): $u_r(x) = u(x)$ for $\|x\| \le r / 2$. -/
theorem truncatedLipFun_eq_of_norm_le {d : ℕ} {r : ℝ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ r / 2) :
    truncatedLipFun r u x = u x := by
  rw [truncatedLipFun_def, radialCutoff_eq_one_of_norm_le hx, mul_one]

/-- Equation (3.1b): $u_r(x) = 0$ for $\|x\| \ge r$ ($r > 0$). -/
theorem truncatedLipFun_eq_zero_of_le_norm {d : ℕ} {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : r ≤ ‖x‖) :
    truncatedLipFun r u x = 0 := by
  rw [truncatedLipFun_def, radialCutoff_eq_zero_of_le_norm hr hx, mul_zero]

/-- Pointwise bound $|u_r(x)| \le |u(x)|$ for $0 < r$. -/
theorem abs_truncatedLipFun_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |truncatedLipFun r u x| ≤ |u x| := by
  rw [truncatedLipFun_def, abs_mul, abs_of_nonneg (radialCutoff_nonneg r x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (radialCutoff_le_one hr x)

private lemma dist_truncatedLipFun_le_of_norm_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (huLip : LipschitzWith 1 u) (hu0 : u 0 = 0)
    (x y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ r) :
    |truncatedLipFun r u x - truncatedLipFun r u y| ≤ 3 * dist x y := by
  have hsplit : truncatedLipFun r u x - truncatedLipFun r u y =
      (u x - u y) * radialCutoff r x + u y * (radialCutoff r x - radialCutoff r y) := by
    simp only [truncatedLipFun_def]; ring
  have hu_xy : |u x - u y| ≤ dist x y := by
    simpa [Real.dist_eq] using huLip.dist_le_mul x y
  have huy : |u y| ≤ ‖y‖ := by
    have h := huLip.dist_le_mul y 0
    simpa [Real.dist_eq, hu0] using h
  have hpsi_x : |radialCutoff r x| ≤ 1 := by
    rw [abs_of_nonneg (radialCutoff_nonneg r x)]
    exact radialCutoff_le_one hr x
  have hpsi_xy : |radialCutoff r x - radialCutoff r y| ≤ (2 / r) * dist x y := by
    have h := (lipschitzWith_radialCutoff d hr).dist_le_mul x y
    rwa [Real.dist_eq, Real.coe_toNNReal (2 / r) (by positivity)] at h
  have ht1 : |(u x - u y) * radialCutoff r x| ≤ dist x y := by
    rw [abs_mul]
    exact (mul_le_mul hu_xy hpsi_x (abs_nonneg _) dist_nonneg).trans_eq (mul_one _)
  have ht2 : |u y * (radialCutoff r x - radialCutoff r y)| ≤ 2 * dist x y := by
    rw [abs_mul]
    calc |u y| * |radialCutoff r x - radialCutoff r y|
        ≤ r * ((2 / r) * dist x y) :=
          mul_le_mul (huy.trans hy) hpsi_xy (abs_nonneg _) hr.le
      _ = 2 * dist x y := by field_simp [hr.ne']
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- For $u$ with $\|u\|_{\mathrm{Lip}} \le 1$, $u(0) = 0$, and $r > 0$, the truncated function
$u_r = u \cdot \psi_r$ is $3$-Lipschitz (Section 3). -/
theorem lipschitzWith_truncatedLipFun {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (huLip : LipschitzWith 1 u) (hu0 : u 0 = 0) :
    LipschitzWith 3 (truncatedLipFun r u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_ofNat]
  by_cases hy : ‖y‖ ≤ r
  · exact dist_truncatedLipFun_le_of_norm_le hr huLip hu0 x y hy
  · by_cases hx : ‖x‖ ≤ r
    · rw [abs_sub_comm, dist_comm]
      exact dist_truncatedLipFun_le_of_norm_le hr huLip hu0 y x hx
    · push Not at hx hy
      rw [truncatedLipFun_eq_zero_of_le_norm hr u hx.le,
        truncatedLipFun_eq_zero_of_le_norm hr u hy.le, sub_self, abs_zero]
      positivity

/-- The scaled truncation $\frac{1}{3} u_r$ belongs to $U_r$ (`IsCompactLipBall r`). -/
theorem isCompactLipBall_third_smul_truncatedLipFun {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (huLip : LipschitzWith 1 u) (hu0 : u 0 = 0) :
    IsCompactLipBall r (fun x ↦ (1 / 3 : ℝ) * truncatedLipFun r u x) := by
  refine ⟨?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul,
      show (1 / 3 : ℝ) * truncatedLipFun r u x - (1 / 3 : ℝ) * truncatedLipFun r u y =
        (1 / 3 : ℝ) * (truncatedLipFun r u x - truncatedLipFun r u y) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have h := (lipschitzWith_truncatedLipFun hr huLip hu0).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_ofNat] at h
    linarith
  · simp [truncatedLipFun_zero r hu0]
  · intro x hx
    simp [truncatedLipFun_eq_zero_of_le_norm hr u hx.le]

end Cutoff

/-! ### 2. $L^p$ Tail Estimate and Lemma 3.1 -/

section Lemma3_1

private lemma integrable_norm_of_rpow_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p)
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hintp)
    continuous_norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), Pi.add_apply]
  by_cases hx : ‖x‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg x) p]
  · push Not at hx
    have hpow : ‖x‖ ≤ ‖x‖ ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx.le hp.le
    linarith

/-- Under a finite $p$-th moment $\int \|x\|^p \, d\mu(x) < \infty$ ($p > 1$) on a probability
measure $\mu$, $\mu$ has finite first moment. -/
theorem hasFiniteMoment_one_of_rpow_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p)
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ) :
    TauCeti.HasFiniteMoment 1 μ := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
  dsimp only [MemLp]
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
  have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖edist (0 : EuclideanSpace ℝ (Fin d)) y‖ₑ) =
      fun y ↦ ‖‖y‖‖ₑ := funext fun y ↦ by simp [edist_dist]
  rw [hcongr]
  exact (integrable_norm_of_rpow_le hp hintp).hasFiniteIntegral

/-- Tail $L^1$ bound from Section 3: for $p > 1$, $r > 0$, and $\int \|x\|^p \, d\mu(x) \le b^p$,
$\int_{\|x\| > r / 2} \|x\| \, d\mu(x) \le b^p (2 / r)^{p - 1}$. -/
theorem setIntegral_norm_gt_half_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {p b r : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hmom : ∫ x, ‖x‖ ^ p ∂μ ≤ b ^ p) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖}, ‖x‖ ∂μ ≤
      b ^ p * (2 / r) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hr2 : 0 < r / 2 := half_pos hr
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm |>.measurableSet
  have hpt : ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖},
      (r / 2) ^ (p - 1) * ‖x‖ ≤ ‖x‖ ^ p := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    have h1 : (r / 2) ^ (p - 1) ≤ ‖x‖ ^ (p - 1) :=
      Real.rpow_le_rpow hr2.le hx.le hp1.le
    have h2 : ‖x‖ ^ (p - 1) * ‖x‖ = ‖x‖ ^ p := by
      rw [← Real.rpow_add_one (hr2.trans hx).ne', sub_add_cancel]
    calc (r / 2) ^ (p - 1) * ‖x‖ ≤ ‖x‖ ^ (p - 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
      _ = ‖x‖ ^ p := h2
  have hint_set : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖} μ := by
    refine Integrable.mono' (hintp.integrableOn.const_mul (((r / 2) ^ (p - 1))⁻¹))
      continuous_norm.aestronglyMeasurable (ae_restrict_of_forall_mem hmeas fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hr2 (p - 1))).2 (hpt x hx)
  have hint_le : (r / 2) ^ (p - 1) *
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖}, ‖x‖ ∂μ ≤
      ∫ x, ‖x‖ ^ p ∂μ := by
    calc (r / 2) ^ (p - 1) *
          ∫ x in {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖}, ‖x‖ ∂μ
        = ∫ x in {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖},
            (r / 2) ^ (p - 1) * ‖x‖ ∂μ := by rw [integral_const_mul]
      _ ≤ ∫ x in {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖}, ‖x‖ ^ p ∂μ :=
          setIntegral_mono_on (hint_set.const_mul _) hintp.integrableOn hmeas hpt
      _ ≤ ∫ x, ‖x‖ ^ p ∂μ :=
          setIntegral_le_integral hintp (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)
  calc ∫ x in {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖}, ‖x‖ ∂μ
      ≤ (∫ x, ‖x‖ ^ p ∂μ) * ((r / 2) ^ (p - 1))⁻¹ := by
        rw [le_mul_inv_iff₀ (Real.rpow_pos_of_pos hr2 (p - 1)), mul_comm]
        exact hint_le
    _ ≤ b ^ p * ((r / 2) ^ (p - 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hmom (inv_nonneg.2 (Real.rpow_nonneg hr2.le _))
    _ = b ^ p * (2 / r) ^ (p - 1) := by
        rw [← Real.inv_rpow hr2.le, inv_div]

private lemma abs_integral_sub_truncatedLipFun_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {p b r : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hmom : ∫ x, ‖x‖ ^ p ∂μ ≤ b ^ p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (huLip : LipschitzWith 1 u) (hu0 : u 0 = 0) :
    |∫ x, u x ∂μ - ∫ x, truncatedLipFun r u x ∂μ| ≤ 2 * b ^ p * (2 / r) ^ (p - 1) := by
  have hfm := hasFiniteMoment_one_of_rpow_le hp hintp
  have huint : Integrable u μ := hfm.integrable_of_lipschitzWith huLip
  have hur_int : Integrable (truncatedLipFun r u) μ := by
    refine Integrable.mono' huint.norm
      ((lipschitzWith_truncatedLipFun hr huLip hu0).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_truncatedLipFun_le hr u x
  set S := {x : EuclideanSpace ℝ (Fin d) | r / 2 < ‖x‖}
  have hS_meas : MeasurableSet S :=
    isOpen_lt continuous_const continuous_norm |>.measurableSet
  have hdiff_zero : ∀ x ∉ S, u x - truncatedLipFun r u x = 0 := by
    intro x hx
    simp only [S, mem_ofPred_eq, not_lt] at hx
    rw [truncatedLipFun_eq_of_norm_le u hx, sub_self]
  have hdiff_bound : ∀ x, |u x - truncatedLipFun r u x| ≤ 2 * ‖x‖ := by
    intro x
    have hux : |u x| ≤ ‖x‖ := by
      have h := huLip.dist_le_mul x 0
      simpa [Real.dist_eq, hu0] using h
    calc |u x - truncatedLipFun r u x| ≤ |u x| + |truncatedLipFun r u x| := abs_sub _ _
      _ ≤ |u x| + |u x| := add_le_add_right (abs_truncatedLipFun_le hr u x) _
      _ ≤ 2 * ‖x‖ := by linarith
  have hunion : ∫ x in (univ \ S) ∪ S, (u x - truncatedLipFun r u x) ∂μ =
      ∫ x in univ \ S, (u x - truncatedLipFun r u x) ∂μ +
        ∫ x in S, (u x - truncatedLipFun r u x) ∂μ :=
    setIntegral_union (f := fun x ↦ u x - truncatedLipFun r u x)
      disjoint_sdiff_self_left hS_meas
      (huint.sub hur_int).integrableOn (huint.sub hur_int).integrableOn
  have h1 : ∫ x, u x ∂μ - ∫ x, truncatedLipFun r u x ∂μ =
      ∫ x in S, (u x - truncatedLipFun r u x) ∂μ := by
    rw [← integral_sub huint hur_int, ← setIntegral_univ (f := fun x ↦ u x - truncatedLipFun r u x),
      ← Set.sdiff_union_of_subset (subset_univ S), hunion]
    have hzero_compl : ∫ x in univ \ S, (u x - truncatedLipFun r u x) ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hdiff_zero x hx.2
    rw [hzero_compl, zero_add]
  have hnorm1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ :=
    integrable_norm_of_rpow_le hp hintp
  calc |∫ x, u x ∂μ - ∫ x, truncatedLipFun r u x ∂μ|
      = |∫ x in S, (u x - truncatedLipFun r u x) ∂μ| := by rw [h1]
    _ ≤ ∫ x in S, |u x - truncatedLipFun r u x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x in S, 2 * ‖x‖ ∂μ :=
        integral_mono (huint.sub hur_int).integrableOn.abs (hnorm1.integrableOn.const_mul 2)
          hdiff_bound
    _ = 2 * ∫ x in S, ‖x‖ ∂μ := integral_const_mul 2 _
    _ ≤ 2 * (b ^ p * (2 / r) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left (setIntegral_norm_gt_half_le hp hr hintp hmom) zero_le_two
    _ = 2 * b ^ p * (2 / r) ^ (p - 1) := by ring

/-- **Lemma 3.1** (Bobkov–Götze, `arXiv:2412.10276`, Section 3):
For probability measures $\mu, \nu$ on $\mathbb{R}^d$ satisfying $\int \|x\|^p \, d\mu \le b^p$
and $\int \|y\|^p \, d\nu \le b^p$ ($p > 1$, $b \ge 0$), and for every $r > 0$,
$$W_1(\mu, \nu) \le 3 \, W^{(r)}(\mu, \nu) + 4 b \left(\frac{2b}{r}\right)^{p - 1}.$$ -/
theorem wassersteinEDist_toReal_le_truncatedWassersteinW1 {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p b r : ℝ} (hp : 1 < p) (hb : 0 ≤ b) (hr : 0 < r)
    (hintμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hintν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ν)
    (hmomμ : ∫ x, ‖x‖ ^ p ∂μ ≤ b ^ p)
    (hmomν : ∫ x, ‖x‖ ^ p ∂ν ≤ b ^ p) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      3 * truncatedWassersteinW1 r μ ν + 4 * b * (2 * b / r) ^ (p - 1) := by
  have hfmμ := hasFiniteMoment_one_of_rpow_le hp hintμ
  have hfmν := hasFiniteMoment_one_of_rpow_le hp hintν
  have hrhs_nn : 0 ≤ 3 * truncatedWassersteinW1 r μ ν + 4 * b * (2 * b / r) ^ (p - 1) := by
    have := truncatedWassersteinW1_nonneg r μ ν
    positivity
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hfmμ hfmν 0]
  refine ENNReal.toReal_le_of_le_ofReal hrhs_nn ?_
  refine iSup₂_le fun u huLip ↦ iSup_le fun hu0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hur_mem := isCompactLipBall_third_smul_truncatedLipFun hr huLip hu0
  have htrunc_bound : |∫ x, truncatedLipFun r u x ∂μ - ∫ x, truncatedLipFun r u x ∂ν| ≤
      3 * truncatedWassersteinW1 r μ ν := by
    have hle := le_truncatedWassersteinW1 (μ := μ) (ν := ν) hr.le hur_mem
    have hthird : |∫ x, (1 / 3 : ℝ) * truncatedLipFun r u x ∂μ -
        ∫ x, (1 / 3 : ℝ) * truncatedLipFun r u x ∂ν| =
        (1 / 3 : ℝ) * |∫ x, truncatedLipFun r u x ∂μ - ∫ x, truncatedLipFun r u x ∂ν| := by
      rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [hthird] at hle
    linarith
  have htailμ := abs_integral_sub_truncatedLipFun_le hp hr hintμ hmomμ huLip hu0
  have htailν := abs_integral_sub_truncatedLipFun_le hp hr hintν hmomν huLip hu0
  have hdecomp : ∫ x, u x ∂μ - ∫ x, u x ∂ν =
      (∫ x, u x ∂μ - ∫ x, truncatedLipFun r u x ∂μ) +
        (∫ x, truncatedLipFun r u x ∂μ - ∫ x, truncatedLipFun r u x ∂ν) -
        (∫ x, u x ∂ν - ∫ x, truncatedLipFun r u x ∂ν) := by ring
  have hpow_eq : 4 * b ^ p * (2 / r) ^ (p - 1) = 4 * b * (2 * b / r) ^ (p - 1) := by
    have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
    have hbp : b ^ p = b * b ^ (p - 1) := by
      rcases eq_or_lt_of_le hb with rfl | hbpos
      · rw [Real.zero_rpow (zero_lt_one.trans hp).ne', zero_mul]
      · rw [← Real.rpow_one_add' hbpos.le (by linarith : 1 + (p - 1) ≠ 0), add_sub_cancel]
    calc 4 * b ^ p * (2 / r) ^ (p - 1)
        = 4 * b * (b ^ (p - 1) * (2 / r) ^ (p - 1)) := by rw [hbp]; ring
      _ = 4 * b * (b * (2 / r)) ^ (p - 1) := by
          rw [← Real.mul_rpow hb (by positivity)]
      _ = 4 * b * (2 * b / r) ^ (p - 1) := by
          congr 1
          exact congrArg (· ^ (p - 1)) (by ring)
  calc ∫ x, u x ∂μ - ∫ x, u x ∂ν
      ≤ |∫ x, u x ∂μ - ∫ x, u x ∂ν| := le_abs_self _
    _ ≤ |∫ x, u x ∂μ - ∫ x, truncatedLipFun r u x ∂μ| +
          |∫ x, truncatedLipFun r u x ∂μ - ∫ x, truncatedLipFun r u x ∂ν| +
          |∫ x, u x ∂ν - ∫ x, truncatedLipFun r u x ∂ν| := by
        rw [hdecomp]
        exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 2 * b ^ p * (2 / r) ^ (p - 1) + 3 * truncatedWassersteinW1 r μ ν +
          2 * b ^ p * (2 / r) ^ (p - 1) := by linarith
    _ = 3 * truncatedWassersteinW1 r μ ν + 4 * b ^ p * (2 / r) ^ (p - 1) := by ring
    _ = 3 * truncatedWassersteinW1 r μ ν + 4 * b * (2 * b / r) ^ (p - 1) := by rw [hpow_eq]

end Lemma3_1

end Papers.arxiv_2412_10276
