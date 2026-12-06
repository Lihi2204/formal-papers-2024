module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.Trajectories

import PaperLib.Analysis.ODE.PiecewiseGluing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-$C^1$ Adaptive-Control Example and Iterated Lie-Derivative Lipschitz Bounds

Formalizes the scalar non-$C^1$ adaptive-control example for `arXiv:2409.03871v1` under standard
Lean axioms and proves
global Lipschitz bounds for $f_i$,
$\mathcal{L}_{f_j} f_i$, and $\mathcal{L}_{f_m} \mathcal{L}_{f_j} f_i$ on $\mathbb{R}$, together
with verification of `AssumptionUi`, `AssumptionFiWith` (including the numerical bound $L \le
2838$), `AssumptionPi`, and the associated Lie-bracket system `(LBS)` trajectories.

## Main declarations

* `Papers.arxiv_2409_03871.exampleScalarF`, `Papers.arxiv_2409_03871.exampleVectorField`,
  `Papers.arxiv_2409_03871.examplePowers`, `Papers.arxiv_2409_03871.exampleInputVerbatim`,
  `Papers.arxiv_2409_03871.exampleInputRepaired`: adaptive-control vector fields, powers, and
  dither signals.
* `Papers.arxiv_2409_03871.exampleLip1`, `Papers.arxiv_2409_03871.exampleLip2`,
  `Papers.arxiv_2409_03871.exampleLip3`, `Papers.arxiv_2409_03871.exampleLipMax`: Lipschitz
  constant families $L_i$, $L_{ij}$, $L_{ijm}$, and their shared maximum.
* `Papers.arxiv_2409_03871.abs_exampleScalarF_sub_le`,
  `Papers.arxiv_2409_03871.norm_exampleVectorField_sub_le`,
  `Papers.arxiv_2409_03871.norm_lieDeriv_exampleVectorField_sub_le`,
  `Papers.arxiv_2409_03871.norm_lieDeriv2_exampleVectorField_sub_le`: global Lipschitz bounds up
  to third-order iterated Lie derivatives (`\label{lemma:lipschitz-properties-1}`–`3`).
* `Papers.arxiv_2409_03871.assumptionFiWith_exampleVectorField`,
  `Papers.arxiv_2409_03871.assumptionFiWith_example_numerical`: `AssumptionFiWith` and the
  numerical bound $L \le 2838$ for $(a, b, k) = (2, -3, 1/2)$.
* `Papers.arxiv_2409_03871.lbsVectorField_exampleVerbatim`,
  `Papers.arxiv_2409_03871.lbsVectorField_exampleRepaired`,
  `Papers.arxiv_2409_03871.lbsTrajectory_exampleVerbatim`,
  `Papers.arxiv_2409_03871.lbsTrajectory_exampleRepaired`: closed-form `(LBS)` dynamics and
  global exponential decay under the sign-repaired dither pair.

## Source correspondence

* `src/sections/simulation-example/`
  `00--simulation-example.extended.tex`: `\label{sec:simulation-example}`,
  `\label{eqn:example:lbs}`.
* `src/lemmata/lipschitz-properties-1.tex`:
  `\label{lemma:lipschitz-properties-1}`.
* `src/lemmata/lipschitz-properties-2.tex`:
  `\label{lemma:lipschitz-properties-2}`.
* `src/lemmata/lipschitz-properties-3.tex`:
  `\label{lemma:lipschitz-properties-3}`.

## Formalization Notes

* With verbatim dither signals $(u_1, u_2) = (\sin, \cos)$ in `arXiv:2409.03871v1`,
  $\gamma_{12} = -1/2$ and $[f_1, f_2](x) = -2 b^2 k x$ yield $\dot{\bar{x}} = (a + b^2 k)\bar{x}$
  rather than $(a - b^2 k)\bar{x}$; swapping to $(u_1, u_2) = (\cos, \sin)$
  (`exampleInputRepaired`) restores $\gamma_{12} = 1/2$ and $\dot{\bar{x}} = (a - b^2 k)\bar{x}$.
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators NNReal Topology

noncomputable section

/-! ### 1. Adaptive-control system definitions and Lipschitz constant families -/

/-- Scalar vector field components $f_0, f_1, f_2 : \mathbb{R} \to \mathbb{R}$ of the
adaptive-control example, vanishing at $x = 0$ via $|0| = 0$. -/
def exampleScalarF (a b k : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun x ↦ a * x
  | 1 => fun x ↦ b * k ^ (1 / 2 : ℝ) * |x| * Real.sin (Real.log ((1 / 2 : ℝ) * x ^ 2))
  | 2 => fun x ↦ b * k ^ (1 / 2 : ℝ) * |x| * Real.cos (Real.log ((1 / 2 : ℝ) * x ^ 2))

/-- Lifted autonomous vector fields $f_0, f_1, f_2$ on `EuclideanSpace ℝ (Fin 1)`. -/
def exampleVectorField (a b k : ℝ) (i : Fin 3) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ exampleScalarF a b k i (x.ofLp 0))

/-- Frequency exponents $p_1 = p_2 = 1/2$ of the adaptive-control example. -/
def examplePowers : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Verbatim dither signals $(u_1, u_2) = (\sin, \cos)$ of the adaptive-control example. -/
def exampleInputVerbatim : Fin 2 → ℝ → ℝ := ![Real.sin, Real.cos]

/-- Sign-repaired dither signals $(u_1, u_2) = (\cos, \sin)$ yielding $\gamma_{12} = 1/2$. -/
def exampleInputRepaired : Fin 2 → ℝ → ℝ := ![Real.cos, Real.sin]

/-- Level-1 Lipschitz constants $L_0 = |a|$ and $L_1 = L_2 = 3 |b| k^{1/2}$. -/
def exampleLip1 (a b k : ℝ) : Fin 3 → ℝ
  | 0 => |a|
  | 1 => 3 * |b| * k ^ (1 / 2 : ℝ)
  | 2 => 3 * |b| * k ^ (1 / 2 : ℝ)

/-- Level-2 Lipschitz constants $L_{ij} = 6 |b| k^{1/2} L_j + L_i L_j$. -/
def exampleLip2 (a b k : ℝ) (i j : Fin 3) : ℝ :=
  6 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k j +
    exampleLip1 a b k i * exampleLip1 a b k j

/-- Level-3 Lipschitz constants
$L_{ijm} = 16 |b| k^{1/2} L_j L_m + 6 |b| k^{1/2} L_i L_m + L_i L_j L_m$. -/
def exampleLip3 (a b k : ℝ) (i j m : Fin 3) : ℝ :=
  16 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k j * exampleLip1 a b k m +
    6 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k i * exampleLip1 a b k m +
    exampleLip1 a b k i * exampleLip1 a b k j * exampleLip1 a b k m

/-- Shared Lipschitz bound $L = \max_{i,j,m} \{L_i, L_{ij}, L_{ijm}\}$ across all three levels. -/
def exampleLipMax (a b k : ℝ) : ℝ :=
  max (Finset.univ.fold max 0 (exampleLip1 a b k))
    (max (Finset.univ.fold max 0 (fun ij : Fin 3 × Fin 3 ↦ exampleLip2 a b k ij.1 ij.2))
      (Finset.univ.fold max 0
        (fun ijm : Fin 3 × Fin 3 × Fin 3 ↦ exampleLip3 a b k ijm.1 ijm.2.1 ijm.2.2)))

/-! ### 2. One-dimensional lift and piecewise radial-log calculus helpers -/

private def toLp1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ r)

@[simp]
private lemma toLp1_zero : toLp1 0 = 0 := by
  ext i; simp [toLp1]

private lemma toLp1_sub (r s : ℝ) : toLp1 r - toLp1 s = toLp1 (r - s) := by
  ext i; simp [toLp1]

private lemma toLp1_smul_self (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    toLp1 (c * x.ofLp 0) = c • x := by
  ext i
  fin_cases i
  simp [toLp1]

private lemma norm_eq_abs_ofLp0 (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma norm_toLp1 (r : ℝ) : ‖toLp1 r‖ = |r| := by
  rw [norm_eq_abs_ofLp0]; rfl

private lemma ofLp0_eq_zero_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x.ofLp 0 = 0 ↔ x = 0 := by
  rw [← norm_eq_zero (a := x), norm_eq_abs_ofLp0, abs_eq_zero]

private def proj0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private def incl0CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toLp1 1)

private lemma incl0CLM_apply (r : ℝ) : incl0CLM r = toLp1 r := by
  ext i
  simp [incl0CLM, toLp1]

private lemma lift1_eq_comp (φ : ℝ → ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦ toLp1 (φ (y.ofLp 0))) =
      fun y ↦ incl0CLM (φ (proj0CLM y)) := by
  funext y
  rw [incl0CLM_apply]
  rfl

private lemma fderiv_toLp1_apply {φ : ℝ → ℝ} {y v : EuclideanSpace ℝ (Fin 1)} {d : ℝ}
    (hd : HasDerivAt φ d (y.ofLp 0)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ toLp1 (φ (z.ofLp 0))) y v =
      toLp1 (d * v.ofLp 0) := by
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ incl0CLM (φ (proj0CLM z)))
      (incl0CLM.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d |>.comp proj0CLM)) y :=
    incl0CLM.hasFDerivAt.comp y (hd.hasFDerivAt.comp y proj0CLM.hasFDerivAt)
  rw [lift1_eq_comp, hfd.fderiv]
  simp [incl0CLM_apply, proj0CLM, mul_comm]

private def logHalfSq (x : ℝ) : ℝ :=
  Real.log ((1 / 2 : ℝ) * x ^ 2)

private lemma hasDerivAt_logHalfSq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logHalfSq (2 / x) x := by
  have hpos : 0 < (1 / 2 : ℝ) * x ^ 2 := by positivity
  have hsq : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
    convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1
    ring
  change HasDerivAt (fun y ↦ Real.log ((1 / 2 : ℝ) * y ^ 2)) (2 / x) x
  convert hsq.log hpos.ne' using 1
  field_simp [hx]

private lemma continuousAt_logHalfSq {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt logHalfSq x :=
  (hasDerivAt_logHalfSq hx).continuousAt

/-- Key quotient-free radial-log derivative rule: for $x \neq 0$, the derivative of
$y \mapsto y \cdot A(\log(\tfrac{1}{2} y^2))$ at $x$ is $(A + 2 A')(\log(\tfrac{1}{2} x^2))$. -/
private lemma hasDerivAt_mul_comp_logHalfSq {A : ℝ → ℝ} {x d : ℝ} (hx : x ≠ 0)
    (hA : HasDerivAt A d (logHalfSq x)) :
    HasDerivAt (fun y ↦ y * A (logHalfSq y)) (A (logHalfSq x) + 2 * d) x := by
  have hcomp : HasDerivAt (fun y ↦ A (logHalfSq y)) (d * (2 / x)) x :=
    hA.comp x (hasDerivAt_logHalfSq hx)
  convert (hasDerivAt_id' x).mul hcomp using 1
  field_simp [hx]

private def radialLogFn (Apos Aneg : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then x * Apos (logHalfSq x)
  else if x < 0 then x * Aneg (logHalfSq x)
  else 0

@[simp]
private lemma radialLogFn_zero (Apos Aneg : ℝ → ℝ) : radialLogFn Apos Aneg 0 = 0 := by
  simp [radialLogFn]

private lemma radialLogFn_of_pos {Apos Aneg : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    radialLogFn Apos Aneg x = x * Apos (logHalfSq x) := by
  simp [radialLogFn, hx]

private lemma radialLogFn_of_neg {Apos Aneg : ℝ → ℝ} {x : ℝ} (hx : x < 0) :
    radialLogFn Apos Aneg x = x * Aneg (logHalfSq x) := by
  simp [radialLogFn, not_lt.mpr hx.le, hx]

private lemma abs_radialLogFn_le {Apos Aneg : ℝ → ℝ} {M : ℝ}
    (hpos : ∀ t, |Apos t| ≤ M) (hneg : ∀ t, |Aneg t| ≤ M) (x : ℝ) :
    |radialLogFn Apos Aneg x| ≤ M * |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [radialLogFn_of_neg hx, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hneg _) (abs_nonneg x)
  · simp [radialLogFn_zero]
  · rw [radialLogFn_of_pos hx, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpos _) (abs_nonneg x)

private lemma hasDerivAt_radialLogFn_of_pos {Apos Aneg : ℝ → ℝ} {x d : ℝ} (hx : 0 < x)
    (hA : HasDerivAt Apos d (logHalfSq x)) :
    HasDerivAt (radialLogFn Apos Aneg) (Apos (logHalfSq x) + 2 * d) x := by
  refine (hasDerivAt_mul_comp_logHalfSq hx.ne' hA).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact radialLogFn_of_pos hy

private lemma hasDerivAt_radialLogFn_of_neg {Apos Aneg : ℝ → ℝ} {x d : ℝ} (hx : x < 0)
    (hA : HasDerivAt Aneg d (logHalfSq x)) :
    HasDerivAt (radialLogFn Apos Aneg) (Aneg (logHalfSq x) + 2 * d) x := by
  refine (hasDerivAt_mul_comp_logHalfSq hx.ne hA).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact radialLogFn_of_neg hy

private lemma continuous_radialLogFn {Apos Aneg : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcpos : Continuous Apos) (hcneg : Continuous Aneg)
    (hbpos : ∀ t, |Apos t| ≤ M) (hbneg : ∀ t, |Aneg t| ≤ M) :
    Continuous (radialLogFn Apos Aneg) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcont : ContinuousAt (fun y ↦ y * Aneg (logHalfSq y)) x :=
      continuousAt_id.mul (hcneg.continuousAt.comp (continuousAt_logHalfSq hx.ne))
    refine hcont.congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (radialLogFn_of_neg hy).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq, radialLogFn_zero, sub_zero]
    rw [Real.dist_eq, sub_zero] at hy
    calc |radialLogFn Apos Aneg y|
      _ ≤ M * |y| := abs_radialLogFn_le hbpos hbneg y
      _ ≤ (M + 1) * |y| := by nlinarith [abs_nonneg y]
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · have hcont : ContinuousAt (fun y ↦ y * Apos (logHalfSq y)) x :=
      continuousAt_id.mul (hcpos.continuousAt.comp (continuousAt_logHalfSq hx.ne'))
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (radialLogFn_of_pos hy).symm

private lemma abs_radialLogFn_sub_le {Apos Aneg A'pos A'neg : ℝ → ℝ} {M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbpos : ∀ t, |Apos t| ≤ M) (hbneg : ∀ t, |Aneg t| ≤ M)
    (hdpos : ∀ t, HasDerivAt Apos (A'pos t) t) (hdneg : ∀ t, HasDerivAt Aneg (A'neg t) t)
    (hBpos : ∀ t, |Apos t + 2 * A'pos t| ≤ K) (hBneg : ∀ t, |Aneg t + 2 * A'neg t| ≤ K)
    (x y : ℝ) :
    |radialLogFn Apos Aneg x - radialLogFn Apos Aneg y| ≤ K * |x - y| := by
  have hcpos : Continuous Apos :=
    Differentiable.continuous fun z ↦ (hdpos z).differentiableAt
  have hcneg : Continuous Aneg :=
    Differentiable.continuous fun z ↦ (hdneg z).differentiableAt
  have hcont : Continuous (radialLogFn Apos Aneg) :=
    continuous_radialLogFn hM hcpos hcneg hbpos hbneg
  have hlip : LipschitzWith (Real.toNNReal K) (radialLogFn Apos Aneg) := by
    refine ODE.lipschitzWith_of_piecewise_hasDerivAt_bound ({0} : Finset ℝ) hcont fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by simpa using hz
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · refine ⟨Aneg (logHalfSq z) + 2 * A'neg (logHalfSq z),
        hasDerivAt_radialLogFn_of_neg hlt (hdneg _), ?_⟩
      rw [Real.coe_toNNReal K hK]
      exact hBneg _
    · refine ⟨Apos (logHalfSq z) + 2 * A'pos (logHalfSq z),
        hasDerivAt_radialLogFn_of_pos hgt (hdpos _), ?_⟩
      rw [Real.coe_toNNReal K hK]
      exact hBpos _
  simpa [Real.dist_eq, Real.coe_toNNReal K hK] using hlip.dist_le_mul x y

private lemma tendsto_lie_radialLogFn
    {Apos Aneg A'pos A'neg Qpos Qneg : ℝ → ℝ} {MB MQ : ℝ}
    (hMB : 0 ≤ MB) (hMQ : 0 ≤ MQ)
    (hdpos : ∀ s, HasDerivAt Apos (A'pos s) s)
    (hdneg : ∀ s, HasDerivAt Aneg (A'neg s) s)
    (hcBpos : Continuous fun s ↦ Apos s + 2 * A'pos s)
    (hcBneg : Continuous fun s ↦ Aneg s + 2 * A'neg s)
    (hcQpos : Continuous Qpos) (hcQneg : Continuous Qneg)
    (hBpos : ∀ s, |Apos s + 2 * A'pos s| ≤ MB)
    (hBneg : ∀ s, |Aneg s + 2 * A'neg s| ≤ MB)
    (hQpos : ∀ s, |Qpos s| ≤ MQ) (hQneg : ∀ s, |Qneg s| ≤ MQ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Tendsto
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ toLp1 (radialLogFn Apos Aneg (z.ofLp 0))) y
          (toLp1 (radialLogFn Qpos Qneg (y.ofLp 0))))
      (𝓝 x ⊓ ae volume)
      (𝓝 (toLp1 (radialLogFn
        (fun s ↦ (Apos s + 2 * A'pos s) * Qpos s)
        (fun s ↦ (Aneg s + 2 * A'neg s) * Qneg s) (x.ofLp 0)))) := by
  let Ppos : ℝ → ℝ := fun s ↦ (Apos s + 2 * A'pos s) * Qpos s
  let Pneg : ℝ → ℝ := fun s ↦ (Aneg s + 2 * A'neg s) * Qneg s
  have hrad_cont : Continuous (radialLogFn Ppos Pneg) :=
    continuous_radialLogFn (mul_nonneg hMB hMQ) (hcBpos.mul hcQpos) (hcBneg.mul hcQneg)
      (fun s ↦ by rw [abs_mul]; exact mul_le_mul (hBpos s) (hQpos s) (abs_nonneg _) hMB)
      (fun s ↦ by rw [abs_mul]; exact mul_le_mul (hBneg s) (hQneg s) (abs_nonneg _) hMB)
  have hG_cont : Continuous
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ toLp1 (radialLogFn Ppos Pneg (y.ofLp 0))) := by
    rw [lift1_eq_comp]
    exact incl0CLM.continuous.comp (hrad_cont.comp proj0CLM.continuous)
  have hae : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) ∈ ae volume :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  refine ((hG_cont.tendsto x).mono_left inf_le_left).congr' ?_
  filter_upwards [Filter.mem_inf_of_right hae] with y hy
  have hy0 : y.ofLp 0 ≠ 0 := fun h0 ↦ hy (ofLp0_eq_zero_iff.mp h0)
  rcases lt_or_gt_of_ne hy0 with hlt | hgt
  · have hdf := fderiv_toLp1_apply (y := y)
      (v := toLp1 (radialLogFn Qpos Qneg (y.ofLp 0)))
      (hasDerivAt_radialLogFn_of_neg (Apos := Apos) hlt (hdneg _))
    rw [hdf]
    dsimp [toLp1, Pneg]
    rw [radialLogFn_of_neg hlt, radialLogFn_of_neg hlt]
    congr 1; funext _; ring
  · have hdf := fderiv_toLp1_apply (y := y)
      (v := toLp1 (radialLogFn Qpos Qneg (y.ofLp 0)))
      (hasDerivAt_radialLogFn_of_pos (Aneg := Aneg) hgt (hdpos _))
    rw [hdf]
    dsimp [toLp1, Ppos]
    rw [radialLogFn_of_pos hgt, radialLogFn_of_pos hgt]
    congr 1; funext _; ring

/-! ### 3. Iterated Lie-derivative Lipschitz bounds (`\label{lemma:lipschitz-properties-1}`–`3`) -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma rpow_half_nonneg (k : ℝ) : 0 ≤ k ^ (1 / 2 : ℝ) := by
  rcases le_or_gt 0 k with hk | hk
  · exact Real.rpow_nonneg hk _
  · rw [Real.rpow_def_of_neg hk, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero]

private lemma abs_mul_rpow_half (b k : ℝ) :
    |b * k ^ (1 / 2 : ℝ)| = |b| * k ^ (1 / 2 : ℝ) := by
  rw [abs_mul, abs_of_nonneg (rpow_half_nonneg k)]

private lemma exampleLip1_nonneg (a b k : ℝ) (i : Fin 3) : 0 ≤ exampleLip1 a b k i := by
  have hk := rpow_half_nonneg k
  fin_cases i <;> dsimp [exampleLip1] <;> positivity

private lemma exampleLip2_nonneg (a b k : ℝ) (i j : Fin 3) : 0 ≤ exampleLip2 a b k i j := by
  have hk := rpow_half_nonneg k
  have hi := exampleLip1_nonneg a b k i
  have hj := exampleLip1_nonneg a b k j
  dsimp [exampleLip2]
  positivity

private lemma exampleLip3_nonneg (a b k : ℝ) (i j m : Fin 3) :
    0 ≤ exampleLip3 a b k i j m := by
  have hk := rpow_half_nonneg k
  have hi := exampleLip1_nonneg a b k i
  have hj := exampleLip1_nonneg a b k j
  have hm := exampleLip1_nonneg a b k m
  dsimp [exampleLip3]
  positivity

private def coeffA (s a c : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ a
  | 1 => fun r ↦ s * c * Real.sin r
  | 2 => fun r ↦ s * c * Real.cos r

private def coeffA' (s : ℝ) (_a c : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun r ↦ s * c * Real.cos r
  | 2 => fun r ↦ -s * c * Real.sin r

private def coeffB (s a c : ℝ) (i : Fin 3) (r : ℝ) : ℝ :=
  coeffA s a c i r + 2 * coeffA' s a c i r

private def coeffB' (s : ℝ) (_a c : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun r ↦ s * c * (Real.cos r - 2 * Real.sin r)
  | 2 => fun r ↦ s * c * (-Real.sin r - 2 * Real.cos r)

private def coeffB'' (s : ℝ) (_a c : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun r ↦ s * c * (-Real.sin r - 2 * Real.cos r)
  | 2 => fun r ↦ s * c * (-Real.cos r + 2 * Real.sin r)

private lemma hasDerivAt_coeffA (s a c : ℝ) (i : Fin 3) (r : ℝ) :
    HasDerivAt (coeffA s a c i) (coeffA' s a c i r) r := by
  rcases fin3_cases i with rfl | rfl | rfl <;> dsimp [coeffA, coeffA']
  · exact hasDerivAt_const r a
  · exact (Real.hasDerivAt_sin r).const_mul (s * c)
  · convert (Real.hasDerivAt_cos r).const_mul (s * c) using 1; ring

private lemma hasDerivAt_coeffB (s a c : ℝ) (i : Fin 3) (r : ℝ) :
    HasDerivAt (coeffB s a c i) (coeffB' s a c i r) r := by
  change HasDerivAt (fun z ↦ coeffA s a c i z + 2 * coeffA' s a c i z) (coeffB' s a c i r) r
  rcases fin3_cases i with rfl | rfl | rfl <;> dsimp [coeffA, coeffA', coeffB']
  · simpa using hasDerivAt_const r a
  · exact (((Real.hasDerivAt_sin r).const_mul (s * c)).add
      (((Real.hasDerivAt_cos r).const_mul (s * c)).const_mul 2)).congr_deriv (by ring)
  · exact (((Real.hasDerivAt_cos r).const_mul (s * c)).add
      (((Real.hasDerivAt_sin r).const_mul (-s * c)).const_mul 2)).congr_deriv (by ring)

private lemma hasDerivAt_coeffB' (s a c : ℝ) (i : Fin 3) (r : ℝ) :
    HasDerivAt (coeffB' s a c i) (coeffB'' s a c i r) r := by
  rcases fin3_cases i with rfl | rfl | rfl <;> dsimp [coeffB', coeffB'']
  · exact hasDerivAt_const r 0
  · exact (((Real.hasDerivAt_cos r).sub ((Real.hasDerivAt_sin r).const_mul 2)).const_mul
      (s * c)).congr_deriv (by ring)
  · exact (((Real.hasDerivAt_sin r).neg.sub ((Real.hasDerivAt_cos r).const_mul 2)).const_mul
      (s * c)).congr_deriv (by ring)

private lemma exampleScalarF_eq_radialLogFn (a b k : ℝ) (i : Fin 3) :
    exampleScalarF a b k i =
      radialLogFn (coeffA 1 a (b * k ^ (1 / 2 : ℝ)) i)
        (coeffA (-1) a (b * k ^ (1 / 2 : ℝ)) i) := by
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [radialLogFn_of_neg hx]
    fin_cases i <;> simp [exampleScalarF, coeffA, logHalfSq, abs_of_neg hx] <;> ring
  · fin_cases i <;> simp [exampleScalarF, radialLogFn]
  · rw [radialLogFn_of_pos hx]
    fin_cases i <;> simp [exampleScalarF, coeffA, logHalfSq, abs_of_pos hx] <;> ring

private lemma abs_coeffA_le {s : ℝ} (hs : |s| = 1) (a b k : ℝ) (i : Fin 3) (r : ℝ) :
    |coeffA s a (b * k ^ (1 / 2 : ℝ)) i r| ≤ exampleLip1 a b k i := by
  have hc := abs_mul_rpow_half b k
  have hk := rpow_half_nonneg k
  rcases fin3_cases i with rfl | rfl | rfl
  · simp [coeffA, exampleLip1]
  · dsimp [coeffA, exampleLip1]; rw [abs_mul, abs_mul, hs, one_mul, hc]
    exact (mul_le_mul_of_nonneg_left ((Real.abs_sin_le_one r).trans (by norm_num : (1 : ℝ) ≤ 3))
      (by positivity)).trans_eq (by ring)
  · dsimp [coeffA, exampleLip1]; rw [abs_mul, abs_mul, hs, one_mul, hc]
    exact (mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one r).trans (by norm_num : (1 : ℝ) ≤ 3))
      (by positivity)).trans_eq (by ring)

private lemma abs_coeffB_le {s : ℝ} (hs : |s| = 1) (a b k : ℝ) (i : Fin 3) (r : ℝ) :
    |coeffB s a (b * k ^ (1 / 2 : ℝ)) i r| ≤ exampleLip1 a b k i := by
  have hc := abs_mul_rpow_half b k
  have hk := rpow_half_nonneg k
  rcases fin3_cases i with rfl | rfl | rfl
  · simp [coeffB, coeffA, coeffA', exampleLip1]
  · dsimp [coeffB, coeffA, coeffA', exampleLip1]
    rw [show s * (b * k ^ (1 / 2 : ℝ)) * Real.sin r +
          2 * (s * (b * k ^ (1 / 2 : ℝ)) * Real.cos r) =
        s * (b * k ^ (1 / 2 : ℝ)) * (Real.sin r + 2 * Real.cos r) by ring,
      abs_mul, abs_mul, hs, one_mul, hc]
    have htrig : |Real.sin r + 2 * Real.cos r| ≤ 3 :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_two]; linarith [Real.abs_sin_le_one r, Real.abs_cos_le_one r])
    exact (mul_le_mul_of_nonneg_left htrig (by positivity)).trans_eq (by ring)
  · dsimp [coeffB, coeffA, coeffA', exampleLip1]
    rw [show s * (b * k ^ (1 / 2 : ℝ)) * Real.cos r +
          2 * (-s * (b * k ^ (1 / 2 : ℝ)) * Real.sin r) =
        s * (b * k ^ (1 / 2 : ℝ)) * (Real.cos r - 2 * Real.sin r) by ring,
      abs_mul, abs_mul, hs, one_mul, hc]
    have htrig : |Real.cos r - 2 * Real.sin r| ≤ 3 :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_two]; linarith [Real.abs_sin_le_one r, Real.abs_cos_le_one r])
    exact (mul_le_mul_of_nonneg_left htrig (by positivity)).trans_eq (by ring)

private lemma abs_coeffB'_le {s : ℝ} (hs : |s| = 1) (a b k : ℝ) (i : Fin 3) (r : ℝ) :
    |coeffB' s a (b * k ^ (1 / 2 : ℝ)) i r| ≤ 3 * |b| * k ^ (1 / 2 : ℝ) := by
  have hc := abs_mul_rpow_half b k
  have hk := rpow_half_nonneg k
  rcases fin3_cases i with rfl | rfl | rfl
  · dsimp [coeffB']; rw [abs_zero]; positivity
  · dsimp [coeffB']; rw [abs_mul, abs_mul, hs, one_mul, hc]
    have htrig : |Real.cos r - 2 * Real.sin r| ≤ 3 :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_two]; linarith [Real.abs_sin_le_one r, Real.abs_cos_le_one r])
    exact (mul_le_mul_of_nonneg_left htrig (by positivity)).trans_eq (by ring)
  · dsimp [coeffB']; rw [abs_mul, abs_mul, hs, one_mul, hc]
    have htrig : |-Real.sin r - 2 * Real.cos r| ≤ 3 :=
      (abs_sub _ _).trans (by
        rw [abs_neg, abs_mul, abs_two]; linarith [Real.abs_sin_le_one r, Real.abs_cos_le_one r])
    exact (mul_le_mul_of_nonneg_left htrig (by positivity)).trans_eq (by ring)

/-- Equilibrium at the origin for the scalar components $f_i(0) = 0$. -/
@[simp]
theorem exampleScalarF_zero (a b k : ℝ) (i : Fin 3) : exampleScalarF a b k i 0 = 0 := by
  fin_cases i <;> simp [exampleScalarF]

/-- Each scalar component $f_i$ is globally $L_i$-Lipschitz on $\mathbb{R}$. -/
theorem abs_exampleScalarF_sub_le (a b k : ℝ) (i : Fin 3) (x y : ℝ) :
    |exampleScalarF a b k i x - exampleScalarF a b k i y| ≤ exampleLip1 a b k i * |x - y| := by
  rw [exampleScalarF_eq_radialLogFn]
  exact abs_radialLogFn_sub_le (exampleLip1_nonneg a b k i) (exampleLip1_nonneg a b k i)
    (abs_coeffA_le (by norm_num) a b k i) (abs_coeffA_le (by norm_num) a b k i)
    (hasDerivAt_coeffA 1 a (b * k ^ (1 / 2 : ℝ)) i)
    (hasDerivAt_coeffA (-1) a (b * k ^ (1 / 2 : ℝ)) i)
    (abs_coeffB_le (by norm_num) a b k i) (abs_coeffB_le (by norm_num) a b k i) x y

/-- Equilibrium at the origin $f_i(t, 0) = 0$. -/
@[simp]
theorem exampleVectorField_zero (a b k : ℝ) (i : Fin 3) (t : ℝ) :
    exampleVectorField a b k i t 0 = 0 := by
  simpa [exampleVectorField, toLp1] using toLp1_zero

/-- Each lifted vector field $f_i$ is globally uniformly $L_i$-Lipschitz on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem norm_exampleVectorField_sub_le (a b k : ℝ) (i : Fin 3) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖exampleVectorField a b k i t x - exampleVectorField a b k i t y‖ ≤
      exampleLip1 a b k i * ‖x - y‖ := by
  change ‖toLp1 (exampleScalarF a b k i (x.ofLp 0)) -
      toLp1 (exampleScalarF a b k i (y.ofLp 0))‖ ≤ exampleLip1 a b k i * ‖x - y‖
  rw [toLp1_sub, norm_toLp1, norm_eq_abs_ofLp0]
  exact abs_exampleScalarF_sub_le a b k i (x.ofLp 0) (y.ofLp 0)

private def coeffC1 (s a c : ℝ) (i j : Fin 3) (r : ℝ) : ℝ :=
  coeffB s a c i r * coeffA s a c j r

private def coeffC1' (s a c : ℝ) (i j : Fin 3) (r : ℝ) : ℝ :=
  coeffB' s a c i r * coeffA s a c j r + coeffB s a c i r * coeffA' s a c j r

private def coeffD (s a c : ℝ) (i j : Fin 3) (r : ℝ) : ℝ :=
  coeffC1 s a c i j r + 2 * coeffC1' s a c i j r

private lemma coeffD_eq (s a c : ℝ) (i j : Fin 3) (r : ℝ) :
    coeffD s a c i j r =
      coeffB s a c i r * coeffB s a c j r + 2 * coeffB' s a c i r * coeffA s a c j r := by
  dsimp [coeffD, coeffC1, coeffC1', coeffB]
  ring

private lemma hasDerivAt_coeffC1 (s a c : ℝ) (i j : Fin 3) (r : ℝ) :
    HasDerivAt (coeffC1 s a c i j) (coeffC1' s a c i j r) r :=
  (hasDerivAt_coeffB s a c i r).mul (hasDerivAt_coeffA s a c j r)

private lemma abs_coeffC1_le {s : ℝ} (hs : |s| = 1) (a b k : ℝ) (i j : Fin 3) (r : ℝ) :
    |coeffC1 s a (b * k ^ (1 / 2 : ℝ)) i j r| ≤
      exampleLip1 a b k i * exampleLip1 a b k j := by
  rw [coeffC1, abs_mul]
  exact mul_le_mul (abs_coeffB_le hs a b k i r) (abs_coeffA_le hs a b k j r)
    (abs_nonneg _) (exampleLip1_nonneg a b k i)

private lemma abs_coeffD_le {s : ℝ} (hs : |s| = 1) (a b k : ℝ) (i j : Fin 3) (r : ℝ) :
    |coeffD s a (b * k ^ (1 / 2 : ℝ)) i j r| ≤ exampleLip2 a b k i j := by
  rw [coeffD_eq]
  have h1 : |coeffB s a (b * k ^ (1 / 2 : ℝ)) i r * coeffB s a (b * k ^ (1 / 2 : ℝ)) j r| ≤
      exampleLip1 a b k i * exampleLip1 a b k j := by
    rw [abs_mul]
    exact mul_le_mul (abs_coeffB_le hs a b k i r) (abs_coeffB_le hs a b k j r)
      (abs_nonneg _) (exampleLip1_nonneg a b k i)
  have h2 : |2 * coeffB' s a (b * k ^ (1 / 2 : ℝ)) i r * coeffA s a (b * k ^ (1 / 2 : ℝ)) j r| ≤
      6 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k j := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    have hb' := abs_coeffB'_le hs a b k i r
    have ha := abs_coeffA_le hs a b k j r
    have hk := rpow_half_nonneg k
    calc 2 * |coeffB' s a (b * k ^ (1 / 2 : ℝ)) i r| * |coeffA s a (b * k ^ (1 / 2 : ℝ)) j r|
      _ ≤ 2 * (3 * |b| * k ^ (1 / 2 : ℝ)) * exampleLip1 a b k j := by
          refine mul_le_mul ?_ ha (abs_nonneg _) (by positivity)
          linarith
      _ = 6 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k j := by ring
  refine (abs_add_le _ _).trans ?_
  dsimp [exampleLip2]
  linarith

private lemma tendsto_lie1_exampleVectorField_eq (a b k : ℝ) (i j : Fin 3) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Tendsto
      (fun y ↦ fderiv ℝ (exampleVectorField a b k i t) y (exampleVectorField a b k j t y))
      (𝓝 x ⊓ ae volume)
      (𝓝 (toLp1 (radialLogFn
        (coeffC1 1 a (b * k ^ (1 / 2 : ℝ)) i j)
        (coeffC1 (-1) a (b * k ^ (1 / 2 : ℝ)) i j) (x.ofLp 0)))) := by
  let c := b * k ^ (1 / 2 : ℝ)
  have hf_eq : ∀ m : Fin 3, exampleVectorField a b k m t =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        toLp1 (radialLogFn (coeffA 1 a c m) (coeffA (-1) a c m) (z.ofLp 0)) := by
    intro m; funext z
    change toLp1 (exampleScalarF a b k m (z.ofLp 0)) = _
    rw [exampleScalarF_eq_radialLogFn]
  rw [hf_eq i, hf_eq j]
  exact tendsto_lie_radialLogFn
    (exampleLip1_nonneg a b k i) (exampleLip1_nonneg a b k j)
    (hasDerivAt_coeffA 1 a c i) (hasDerivAt_coeffA (-1) a c i)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffB 1 a c i s).differentiableAt)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffB (-1) a c i s).differentiableAt)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffA 1 a c j s).differentiableAt)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffA (-1) a c j s).differentiableAt)
    (abs_coeffB_le (by norm_num) a b k i) (abs_coeffB_le (by norm_num) a b k i)
    (abs_coeffA_le (by norm_num) a b k j) (abs_coeffA_le (by norm_num) a b k j) x

private lemma lieDeriv_exampleVectorField_eq (a b k : ℝ) (i j : Fin 3) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i) t x =
      toLp1 (radialLogFn
        (coeffC1 1 a (b * k ^ (1 / 2 : ℝ)) i j)
        (coeffC1 (-1) a (b * k ^ (1 / 2 : ℝ)) i j) (x.ofLp 0)) :=
  lieDeriv_eq_of_tendsto (tendsto_lie1_exampleVectorField_eq a b k i j t x)

/-- Equilibrium $\mathcal{L}_{f_j} f_i(t, 0) = 0$ at the origin. -/
@[simp]
theorem lieDeriv_exampleVectorField_zero (a b k : ℝ) (i j : Fin 3) (t : ℝ) :
    lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i) t 0 = 0 := by
  rw [lieDeriv_exampleVectorField_eq]
  simp

/-- Equilibrium $\partial_1 \mathcal{L}_{f_j} f_i(t, 0) = 0$ at the origin. -/
@[simp]
theorem timePartial_lieDeriv_exampleVectorField_zero (a b k : ℝ) (i j : Fin 3) (t : ℝ) :
    timePartial (lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i)) t 0 = 0 := by
  simp [timePartial_def]

/-- Each first-order Lie derivative $\mathcal{L}_{f_j} f_i$ is globally uniformly
$L_{ij}$-Lipschitz on `EuclideanSpace ℝ (Fin 1)`. -/
theorem norm_lieDeriv_exampleVectorField_sub_le (a b k : ℝ) (i j : Fin 3) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i) t x -
        lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i) t y‖ ≤
      exampleLip2 a b k i j * ‖x - y‖ := by
  rw [lieDeriv_exampleVectorField_eq, lieDeriv_exampleVectorField_eq, toLp1_sub, norm_toLp1,
    norm_eq_abs_ofLp0]
  exact abs_radialLogFn_sub_le
    (mul_nonneg (exampleLip1_nonneg a b k i) (exampleLip1_nonneg a b k j))
    (exampleLip2_nonneg a b k i j)
    (abs_coeffC1_le (by norm_num) a b k i j) (abs_coeffC1_le (by norm_num) a b k i j)
    (hasDerivAt_coeffC1 1 a (b * k ^ (1 / 2 : ℝ)) i j)
    (hasDerivAt_coeffC1 (-1) a (b * k ^ (1 / 2 : ℝ)) i j)
    (abs_coeffD_le (by norm_num) a b k i j) (abs_coeffD_le (by norm_num) a b k i j)
    (x.ofLp 0) (y.ofLp 0)

private def coeffD' (s a c : ℝ) (i j : Fin 3) (r : ℝ) : ℝ :=
  coeffB' s a c i r * coeffB s a c j r + coeffB s a c i r * coeffB' s a c j r +
    2 * (coeffB'' s a c i r * coeffA s a c j r + coeffB' s a c i r * coeffA' s a c j r)

private lemma hasDerivAt_coeffD (s a c : ℝ) (i j : Fin 3) (r : ℝ) :
    HasDerivAt (coeffD s a c i j) (coeffD' s a c i j r) r := by
  have hfn : coeffD s a c i j = fun z ↦
      coeffB s a c i z * coeffB s a c j z + 2 * (coeffB' s a c i z * coeffA s a c j z) := by
    funext z; rw [coeffD_eq]; ring
  rw [hfn]
  exact ((hasDerivAt_coeffB s a c i r).mul (hasDerivAt_coeffB s a c j r)).add
    (((hasDerivAt_coeffB' s a c i r).mul (hasDerivAt_coeffA s a c j r)).const_mul 2)

private def coeffC2 (s a c : ℝ) (i j m : Fin 3) (r : ℝ) : ℝ :=
  coeffD s a c i j r * coeffA s a c m r

private def coeffC2' (s a c : ℝ) (i j m : Fin 3) (r : ℝ) : ℝ :=
  coeffD' s a c i j r * coeffA s a c m r + coeffD s a c i j r * coeffA' s a c m r

private def coeffE (s a c : ℝ) (i j m : Fin 3) (r : ℝ) : ℝ :=
  coeffC2 s a c i j m r + 2 * coeffC2' s a c i j m r

private lemma coeffE_eq (s a c : ℝ) (i j m : Fin 3) (r : ℝ) :
    coeffE s a c i j m r =
      coeffD s a c i j r * coeffB s a c m r + 2 * coeffD' s a c i j r * coeffA s a c m r := by
  dsimp [coeffE, coeffC2, coeffC2', coeffB]
  ring

private lemma hasDerivAt_coeffC2 (s a c : ℝ) (i j m : Fin 3) (r : ℝ) :
    HasDerivAt (coeffC2 s a c i j m) (coeffC2' s a c i j m r) r :=
  (hasDerivAt_coeffD s a c i j r).mul (hasDerivAt_coeffA s a c m r)

private lemma abs_coeffC2_le {s : ℝ} (hs : |s| = 1) (a b k : ℝ) (i j m : Fin 3) (r : ℝ) :
    |coeffC2 s a (b * k ^ (1 / 2 : ℝ)) i j m r| ≤
      exampleLip2 a b k i j * exampleLip1 a b k m := by
  rw [coeffC2, abs_mul]
  exact mul_le_mul (abs_coeffD_le hs a b k i j r) (abs_coeffA_le hs a b k m r)
    (abs_nonneg _) (exampleLip2_nonneg a b k i j)

private lemma abs_three_four_trig (r : ℝ) :
    |-3 * Real.sin r + 4 * Real.cos r| ≤ 5 ∧
      |-3 * Real.cos r - 4 * Real.sin r| ≤ 5 ∧
      |3 * Real.sin r - 4 * Real.cos r| ≤ 5 := by
  have hsc := Real.sin_sq_add_cos_sq r
  refine ⟨abs_le.mpr (abs_le_of_sq_le_sq' ?_ (by norm_num)),
    abs_le.mpr (abs_le_of_sq_le_sq' ?_ (by norm_num)),
    abs_le.mpr (abs_le_of_sq_le_sq' ?_ (by norm_num))⟩
  · nlinarith [sq_nonneg (4 * Real.sin r + 3 * Real.cos r)]
  · nlinarith [sq_nonneg (4 * Real.cos r - 3 * Real.sin r)]
  · nlinarith [sq_nonneg (4 * Real.sin r + 3 * Real.cos r)]

private lemma abs_two_coeffD'_le_of_pos_idx {s : ℝ} (hs : s ^ 2 = 1) (a c : ℝ)
    {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (r : ℝ) :
    |2 * coeffD' s a c i j r| ≤ 26 * c ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq r
  have hX1 : -1 ≤ 2 * Real.sin r * Real.cos r := by nlinarith [sq_nonneg (Real.sin r + Real.cos r)]
  have hX2 : 2 * Real.sin r * Real.cos r ≤ 1 := by nlinarith [sq_nonneg (Real.sin r - Real.cos r)]
  have hY1 : -1 ≤ Real.cos r ^ 2 - Real.sin r ^ 2 := by nlinarith [sq_nonneg (Real.cos r)]
  have hY2 : Real.cos r ^ 2 - Real.sin r ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin r)]
  have h12 : 2 * coeffD' s a c 1 2 r =
      c ^ 2 * (2 * (-6 * (2 * Real.sin r * Real.cos r) -
        7 * (Real.cos r ^ 2 - Real.sin r ^ 2))) := by
    dsimp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']
    linear_combination (2 * c ^ 2 * (-12 * Real.sin r * Real.cos r -
      7 * Real.cos r ^ 2 + 7 * Real.sin r ^ 2)) * hs
  rcases fin3_cases i with rfl | rfl | rfl
  · exact absurd rfl hi
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hj
    · have heq : 2 * coeffD' s a c 1 1 r =
          c ^ 2 * (2 * (-7 * (2 * Real.sin r * Real.cos r) +
            6 * (Real.cos r ^ 2 - Real.sin r ^ 2))) := by
        dsimp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']
        linear_combination (2 * c ^ 2 * (-14 * Real.sin r * Real.cos r +
          6 * Real.cos r ^ 2 - 6 * Real.sin r ^ 2)) * hs
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg c), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg c)
    · rw [h12, abs_mul, abs_of_nonneg (sq_nonneg c), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg c)
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hj
    · have h21 : 2 * coeffD' s a c 2 1 r = 2 * coeffD' s a c 1 2 r := by
        dsimp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']; ring
      rw [h21, h12, abs_mul, abs_of_nonneg (sq_nonneg c), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg c)
    · have heq : 2 * coeffD' s a c 2 2 r =
          c ^ 2 * (2 * (7 * (2 * Real.sin r * Real.cos r) -
            6 * (Real.cos r ^ 2 - Real.sin r ^ 2))) := by
        dsimp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']
        linear_combination (2 * c ^ 2 * (14 * Real.sin r * Real.cos r -
          6 * Real.cos r ^ 2 + 6 * Real.sin r ^ 2)) * hs
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg c), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg c)

private lemma abs_coeffE_le {s : ℝ} (hs : s ^ 2 = 1) (a b k : ℝ) (i j m : Fin 3) (r : ℝ) :
    |coeffE s a (b * k ^ (1 / 2 : ℝ)) i j m r| ≤ exampleLip3 a b k i j m := by
  have hsa : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  let c := b * k ^ (1 / 2 : ℝ)
  have hc : |c| = |b| * k ^ (1 / 2 : ℝ) := abs_mul_rpow_half b k
  have hc_nn : 0 ≤ |c| := abs_nonneg c
  have hk_nn := rpow_half_nonneg k
  have hLi := exampleLip1_nonneg a b k i
  have hLj := exampleLip1_nonneg a b k j
  have hLm := exampleLip1_nonneg a b k m
  have hBm : |coeffB s a c m r| ≤ exampleLip1 a b k m := abs_coeffB_le hsa a b k m r
  have hAm : |coeffA s a c m r| ≤ exampleLip1 a b k m := abs_coeffA_le hsa a b k m r
  rw [coeffE_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      have hD0 : coeffD s a c 0 0 r = a ^ 2 := by
        simp [coeffD_eq, coeffB, coeffA, coeffA', coeffB']; ring
      have hD'0 : 2 * coeffD' s a c 0 0 r = 0 := by
        simp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']
      rw [hD0, hD'0, abs_zero, zero_mul, add_zero, abs_pow]
      have h1 : |a| ^ 2 * |coeffB s a c m r| ≤ |a| * |a| * exampleLip1 a b k m := by
        rw [← sq]
        exact mul_le_mul_of_nonneg_left hBm (sq_nonneg |a|)
      dsimp only [exampleLip3]
      rw [show exampleLip1 a b k 0 = |a| from rfl]
      have hnonneg : 0 ≤ 16 * |b| * k ^ (1 / 2 : ℝ) * |a| * exampleLip1 a b k m +
          6 * |b| * k ^ (1 / 2 : ℝ) * |a| * exampleLip1 a b k m := by positivity
      linarith
    · have hD0 : coeffD s a c 0 j r = a * coeffB s a c j r := by
        simp [coeffD_eq, coeffB, coeffA, coeffA', coeffB']
      have hD'0 : 2 * coeffD' s a c 0 j r = 2 * a * coeffB' s a c j r := by
        simp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']; ring
      rw [hD0, hD'0, abs_mul, abs_mul, abs_mul, abs_two]
      have hBj := abs_coeffB_le hsa a b k j r
      have hB'j : |coeffB' s a c j r| ≤ 3 * |c| :=
        (abs_coeffB'_le hsa a b k j r).trans_eq (by rw [hc]; ring)
      have term1 : |a| * |coeffB s a c j r| * |coeffB s a c m r| ≤
          |a| * exampleLip1 a b k j * exampleLip1 a b k m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBj (abs_nonneg a)) hBm (abs_nonneg _)
          (mul_nonneg (abs_nonneg a) hLj)
      have term2 : 2 * |a| * |coeffB' s a c j r| * |coeffA s a c m r| ≤
          6 * |b| * k ^ (1 / 2 : ℝ) * |a| * exampleLip1 a b k m := by
        calc 2 * |a| * |coeffB' s a c j r| * |coeffA s a c m r|
          _ ≤ 2 * |a| * (3 * |c|) * exampleLip1 a b k m :=
              mul_le_mul (mul_le_mul_of_nonneg_left hB'j (by positivity)) hAm
                (abs_nonneg _) (by positivity)
          _ = 6 * |b| * k ^ (1 / 2 : ℝ) * |a| * exampleLip1 a b k m := by rw [hc]; ring
      dsimp only [exampleLip3]
      rw [show exampleLip1 a b k 0 = |a| from rfl]
      have hnonneg :
          0 ≤ 16 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k j * exampleLip1 a b k m := by
        positivity
      linarith
  · by_cases hj : j = 0
    · subst hj
      obtain ⟨ht1, ht2, ht3⟩ := abs_three_four_trig r
      have hD_bd : |coeffD s a c i 0 r| ≤ 5 * |c| * |a| := by
        rcases fin3_cases i with rfl | rfl | rfl
        · exact absurd rfl hi
        · have heq : coeffD s a c 1 0 r = s * c * a * (-3 * Real.sin r + 4 * Real.cos r) := by
            dsimp [coeffD, coeffC1, coeffC1', coeffB, coeffA, coeffA', coeffB']; ring
          rw [heq, abs_mul, abs_mul, abs_mul, hsa, one_mul]
          exact (mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq (by ring)
        · have heq : coeffD s a c 2 0 r = s * c * a * (-3 * Real.cos r - 4 * Real.sin r) := by
            dsimp [coeffD, coeffC1, coeffC1', coeffB, coeffA, coeffA', coeffB']; ring
          rw [heq, abs_mul, abs_mul, abs_mul, hsa, one_mul]
          exact (mul_le_mul_of_nonneg_left ht2 (by positivity)).trans_eq (by ring)
      have hD'_bd : |2 * coeffD' s a c i 0 r| ≤ 10 * |c| * |a| := by
        rcases fin3_cases i with rfl | rfl | rfl
        · exact absurd rfl hi
        · have heq : 2 * coeffD' s a c 1 0 r =
              2 * s * c * a * (-3 * Real.cos r - 4 * Real.sin r) := by
            dsimp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']; ring
          rw [heq, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, hsa, mul_one]
          exact (mul_le_mul_of_nonneg_left ht2 (by positivity)).trans_eq (by ring)
        · have heq : 2 * coeffD' s a c 2 0 r =
              2 * s * c * a * (3 * Real.sin r - 4 * Real.cos r) := by
            dsimp [coeffD', coeffB, coeffA, coeffA', coeffB', coeffB'']; ring
          rw [heq, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, hsa, mul_one]
          exact (mul_le_mul_of_nonneg_left ht3 (by positivity)).trans_eq (by ring)
      have term1 : |coeffD s a c i 0 r| * |coeffB s a c m r| ≤
          5 * |c| * |a| * exampleLip1 a b k m :=
        mul_le_mul hD_bd hBm (abs_nonneg _) (by positivity)
      have term2 : |2 * coeffD' s a c i 0 r| * |coeffA s a c m r| ≤
          10 * |c| * |a| * exampleLip1 a b k m :=
        mul_le_mul hD'_bd hAm (abs_nonneg _) (by positivity)
      have hLi_eq : exampleLip1 a b k i = 3 * |b| * k ^ (1 / 2 : ℝ) := by
        rcases fin3_cases i with rfl | rfl | rfl <;> [exact absurd rfl hi; rfl; rfl]
      dsimp only [exampleLip3]
      rw [show exampleLip1 a b k 0 = |a| from rfl, hLi_eq]
      rw [hc] at term1 term2
      have hdiff : 0 ≤ (4 * (|b| * k ^ (1 / 2 : ℝ)) * |a| +
          18 * (|b| * k ^ (1 / 2 : ℝ)) ^ 2) * exampleLip1 a b k m := by positivity
      linarith
    · have hLi_eq : exampleLip1 a b k i = 3 * |c| := by
        rcases fin3_cases i with rfl | rfl | rfl
        · exact absurd rfl hi
        · dsimp [exampleLip1]; rw [hc]; ring
        · dsimp [exampleLip1]; rw [hc]; ring
      have hLj_eq : exampleLip1 a b k j = 3 * |c| := by
        rcases fin3_cases j with rfl | rfl | rfl
        · exact absurd rfl hj
        · dsimp [exampleLip1]; rw [hc]; ring
        · dsimp [exampleLip1]; rw [hc]; ring
      have hD_bd : |coeffD s a c i j r| ≤ exampleLip2 a b k i j :=
        abs_coeffD_le hsa a b k i j r
      have hD'_bd : |2 * coeffD' s a c i j r| ≤ 16 * |c| * exampleLip1 a b k j := by
        have h26 := abs_two_coeffD'_le_of_pos_idx hs a c hi hj r
        rw [← sq_abs c] at h26
        rw [hLj_eq]
        nlinarith [sq_nonneg |c|]
      have term1 : |coeffD s a c i j r| * |coeffB s a c m r| ≤
          exampleLip2 a b k i j * exampleLip1 a b k m :=
        mul_le_mul hD_bd hBm (abs_nonneg _) (exampleLip2_nonneg a b k i j)
      have term2 : |2 * coeffD' s a c i j r| * |coeffA s a c m r| ≤
          16 * |c| * exampleLip1 a b k j * exampleLip1 a b k m :=
        mul_le_mul hD'_bd hAm (abs_nonneg _) (by positivity)
      dsimp only [exampleLip3, exampleLip2] at term1 ⊢
      rw [hLi_eq] at term1 ⊢
      rw [hLj_eq] at term1 term2 ⊢
      rw [hc] at term1 term2 ⊢
      linarith

private lemma tendsto_lie2_exampleVectorField_eq (a b k : ℝ) (i j m : Fin 3) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Tendsto
      (fun y ↦ fderiv ℝ
        (lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i) t) y
        (exampleVectorField a b k m t y))
      (𝓝 x ⊓ ae volume)
      (𝓝 (toLp1 (radialLogFn
        (coeffC2 1 a (b * k ^ (1 / 2 : ℝ)) i j m)
        (coeffC2 (-1) a (b * k ^ (1 / 2 : ℝ)) i j m) (x.ofLp 0)))) := by
  let c := b * k ^ (1 / 2 : ℝ)
  have hlie_eq : lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i) t =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        toLp1 (radialLogFn (coeffC1 1 a c i j) (coeffC1 (-1) a c i j) (z.ofLp 0)) := by
    funext z; exact lieDeriv_exampleVectorField_eq a b k i j t z
  have hfm_eq : exampleVectorField a b k m t =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        toLp1 (radialLogFn (coeffA 1 a c m) (coeffA (-1) a c m) (z.ofLp 0)) := by
    funext z
    change toLp1 (exampleScalarF a b k m (z.ofLp 0)) = _
    rw [exampleScalarF_eq_radialLogFn]
  rw [hlie_eq, hfm_eq]
  exact tendsto_lie_radialLogFn
    (exampleLip2_nonneg a b k i j) (exampleLip1_nonneg a b k m)
    (hasDerivAt_coeffC1 1 a c i j) (hasDerivAt_coeffC1 (-1) a c i j)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffD 1 a c i j s).differentiableAt)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffD (-1) a c i j s).differentiableAt)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffA 1 a c m s).differentiableAt)
    (Differentiable.continuous fun s ↦ (hasDerivAt_coeffA (-1) a c m s).differentiableAt)
    (abs_coeffD_le (by norm_num) a b k i j) (abs_coeffD_le (by norm_num) a b k i j)
    (abs_coeffA_le (by norm_num) a b k m) (abs_coeffA_le (by norm_num) a b k m) x

private lemma lieDeriv2_exampleVectorField_eq (a b k : ℝ) (i j m : Fin 3) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    lieDeriv (exampleVectorField a b k m)
        (lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i)) t x =
      toLp1 (radialLogFn
        (coeffC2 1 a (b * k ^ (1 / 2 : ℝ)) i j m)
        (coeffC2 (-1) a (b * k ^ (1 / 2 : ℝ)) i j m) (x.ofLp 0)) :=
  lieDeriv_eq_of_tendsto (tendsto_lie2_exampleVectorField_eq a b k i j m t x)

/-- Equilibrium $\mathcal{L}_{f_m}\mathcal{L}_{f_j} f_i(t, 0) = 0$ at the origin. -/
@[simp]
theorem lieDeriv2_exampleVectorField_zero (a b k : ℝ) (i j m : Fin 3) (t : ℝ) :
    lieDeriv (exampleVectorField a b k m)
      (lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i)) t 0 = 0 := by
  rw [lieDeriv2_exampleVectorField_eq]
  simp

/-- Each second-order iterated Lie derivative $\mathcal{L}_{f_m}\mathcal{L}_{f_j} f_i$ is globally
uniformly $L_{ijm}$-Lipschitz on `EuclideanSpace ℝ (Fin 1)`. -/
theorem norm_lieDeriv2_exampleVectorField_sub_le (a b k : ℝ) (i j m : Fin 3) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖lieDeriv (exampleVectorField a b k m)
          (lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i)) t x -
        lieDeriv (exampleVectorField a b k m)
          (lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i)) t y‖ ≤
      exampleLip3 a b k i j m * ‖x - y‖ := by
  rw [lieDeriv2_exampleVectorField_eq, lieDeriv2_exampleVectorField_eq, toLp1_sub, norm_toLp1,
    norm_eq_abs_ofLp0]
  exact abs_radialLogFn_sub_le
    (mul_nonneg (exampleLip2_nonneg a b k i j) (exampleLip1_nonneg a b k m))
    (exampleLip3_nonneg a b k i j m)
    (abs_coeffC2_le (by norm_num) a b k i j m) (abs_coeffC2_le (by norm_num) a b k i j m)
    (hasDerivAt_coeffC2 1 a (b * k ^ (1 / 2 : ℝ)) i j m)
    (hasDerivAt_coeffC2 (-1) a (b * k ^ (1 / 2 : ℝ)) i j m)
    (abs_coeffE_le (by norm_num) a b k i j m) (abs_coeffE_le (by norm_num) a b k i j m)
    (x.ofLp 0) (y.ofLp 0)

/-! ### 4. Verification of standing assumptions and associated `(LBS)` dynamics -/

@[simp] theorem exampleScalarF_zero_idx (a b k x : ℝ) : exampleScalarF a b k 0 x = a * x := rfl

@[simp] theorem exampleScalarF_one_idx (a b k x : ℝ) :
    exampleScalarF a b k 1 x =
      b * k ^ (1 / 2 : ℝ) * |x| * Real.sin (Real.log ((1 / 2 : ℝ) * x ^ 2)) := rfl

@[simp] theorem exampleScalarF_two_idx (a b k x : ℝ) :
    exampleScalarF a b k 2 x =
      b * k ^ (1 / 2 : ℝ) * |x| * Real.cos (Real.log ((1 / 2 : ℝ) * x ^ 2)) := rfl

theorem exampleVectorField_def (a b k : ℝ) (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    exampleVectorField a b k i t x =
      WithLp.toLp 2 (fun _ ↦ exampleScalarF a b k i (x.ofLp 0)) := rfl

@[simp] theorem exampleVectorField_ofLp (a b k : ℝ) (i : Fin 3) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    (exampleVectorField a b k i t x).ofLp j = exampleScalarF a b k i (x.ofLp 0) := rfl

@[simp] theorem exampleVectorField_zero_idx (a b k t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    exampleVectorField a b k 0 t x = a • x := by
  ext j; fin_cases j; simp [exampleVectorField]

theorem examplePowers_def : examplePowers = fun _ ↦ (1 / 2 : ℝ) := rfl
@[simp] theorem examplePowers_apply (i : Fin 2) : examplePowers i = 1 / 2 := rfl

theorem exampleInputVerbatim_def : exampleInputVerbatim = ![Real.sin, Real.cos] := rfl
@[simp] theorem exampleInputVerbatim_zero : exampleInputVerbatim 0 = Real.sin := rfl
@[simp] theorem exampleInputVerbatim_one : exampleInputVerbatim 1 = Real.cos := rfl

theorem exampleInputRepaired_def : exampleInputRepaired = ![Real.cos, Real.sin] := rfl
@[simp] theorem exampleInputRepaired_zero : exampleInputRepaired 0 = Real.cos := rfl
@[simp] theorem exampleInputRepaired_one : exampleInputRepaired 1 = Real.sin := rfl

@[simp] theorem exampleLip1_zero (a b k : ℝ) : exampleLip1 a b k 0 = |a| := rfl
@[simp] theorem exampleLip1_one (a b k : ℝ) : exampleLip1 a b k 1 = 3 * |b| * k ^ (1 / 2 : ℝ) :=
  rfl
@[simp] theorem exampleLip1_two (a b k : ℝ) : exampleLip1 a b k 2 = 3 * |b| * k ^ (1 / 2 : ℝ) :=
  rfl

theorem exampleLip2_def (a b k : ℝ) (i j : Fin 3) :
    exampleLip2 a b k i j =
      6 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k j +
        exampleLip1 a b k i * exampleLip1 a b k j := rfl

theorem exampleLip3_def (a b k : ℝ) (i j m : Fin 3) :
    exampleLip3 a b k i j m =
      16 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k j * exampleLip1 a b k m +
        6 * |b| * k ^ (1 / 2 : ℝ) * exampleLip1 a b k i * exampleLip1 a b k m +
        exampleLip1 a b k i * exampleLip1 a b k j * exampleLip1 a b k m := rfl

theorem exampleLipMax_def (a b k : ℝ) :
    exampleLipMax a b k =
      max (Finset.univ.fold max 0 (exampleLip1 a b k))
        (max (Finset.univ.fold max 0 (fun ij : Fin 3 × Fin 3 ↦ exampleLip2 a b k ij.1 ij.2))
          (Finset.univ.fold max 0
            (fun ijm : Fin 3 × Fin 3 × Fin 3 ↦
              exampleLip3 a b k ijm.1 ijm.2.1 ijm.2.2))) := rfl

theorem exampleLip1_le_exampleLipMax (a b k : ℝ) (i : Fin 3) :
    exampleLip1 a b k i ≤ exampleLipMax a b k := by
  refine le_trans ?_ (le_max_left _ _)
  rw [Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

theorem exampleLip2_le_exampleLipMax (a b k : ℝ) (i j : Fin 3) :
    exampleLip2 a b k i j ≤ exampleLipMax a b k := by
  refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
  rw [Finset.le_fold_max]; exact Or.inr ⟨(i, j), Finset.mem_univ _, le_rfl⟩

theorem exampleLip3_le_exampleLipMax (a b k : ℝ) (i j m : Fin 3) :
    exampleLip3 a b k i j m ≤ exampleLipMax a b k := by
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  rw [Finset.le_fold_max]; exact Or.inr ⟨(i, j, m), Finset.mem_univ _, le_rfl⟩

theorem exampleLipMax_nonneg (a b k : ℝ) : 0 ≤ exampleLipMax a b k :=
  (exampleLip1_nonneg a b k 0).trans (exampleLip1_le_exampleLipMax a b k 0)

theorem exampleLipMax_pos_of_ne_zero (a : ℝ) {b k : ℝ} (hb : b ≠ 0) (hk : 0 < k) :
    0 < exampleLipMax a b k :=
  (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hb)) (Real.rpow_pos_of_pos hk _)).trans_le
    (exampleLip1_le_exampleLipMax a b k 1)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Verification of `AssumptionUi` for the verbatim dither pair $(\sin, \cos)$. -/
theorem assumptionUi_exampleInputVerbatim : AssumptionUi exampleInputVerbatim where
  measurable i := by
    rcases fin2_cases i with rfl | rfl <;>
      [exact Real.continuous_sin.measurable; exact Real.continuous_cos.measurable]
  abs_le_one i t := by
    rcases fin2_cases i with rfl | rfl <;>
      [exact Real.abs_sin_le_one t; exact Real.abs_cos_le_one t]
  periodic i := by
    rcases fin2_cases i with rfl | rfl <;> intro t <;> simp [Real.sin_add, Real.cos_add]
  integral_zero i := by
    rcases fin2_cases i with rfl | rfl <;> simp [integral_sin, integral_cos]

/-- Verification of `AssumptionUi` for the sign-repaired dither pair $(\cos, \sin)$. -/
theorem assumptionUi_exampleInputRepaired : AssumptionUi exampleInputRepaired where
  measurable i := by
    rcases fin2_cases i with rfl | rfl <;>
      [exact Real.continuous_cos.measurable; exact Real.continuous_sin.measurable]
  abs_le_one i t := by
    rcases fin2_cases i with rfl | rfl <;>
      [exact Real.abs_cos_le_one t; exact Real.abs_sin_le_one t]
  periodic i := by
    rcases fin2_cases i with rfl | rfl <;> intro t <;> simp [Real.sin_add, Real.cos_add]
  integral_zero i := by
    rcases fin2_cases i with rfl | rfl <;> simp [integral_sin, integral_cos]

theorem examplePowers_mem_Ioo (i : Fin 2) : examplePowers i ∈ Ioo (0 : ℝ) 1 := by simp; norm_num

/-- The exponent vector $p = (1/2, 1/2)$ satisfies $p_i + p_j + p_m = 3/2 < 2$ for all triples. -/
theorem hasSubQuadraticTriplePowers_examplePowers :
    HasSubQuadraticTriplePowers examplePowers :=
  hasSubQuadraticTriplePowers_of_lt_two_thirds fun i ↦ by simp; norm_num

theorem thirdOrderCondition_exampleVectorField (a b k : ℝ) :
    ThirdOrderCondition (exampleVectorField a b k) examplePowers :=
  hasSubQuadraticTriplePowers_examplePowers.thirdOrderCondition (exampleVectorField a b k)

@[simp] theorem pPrime_examplePowers : pPrime examplePowers = 1 / 2 := by
  refine le_antisymm ?_ (by simpa using le_pPrime examplePowers 0)
  rw [pPrime_def, Finset.fold_max_le]; exact ⟨by norm_num, fun i _ ↦ by simp⟩

@[simp] theorem pDoublePrime_examplePowers : pDoublePrime examplePowers = 0 := by
  have hemp : powerPairsSubOne examplePowers = ∅ := by
    ext ij; rw [mem_powerPairsSubOne]; simp; norm_num
  rw [pDoublePrime_def, hemp, Finset.fold_empty]

@[simp] theorem pTriplePrime_examplePowers : pTriplePrime examplePowers = 3 / 2 := by
  have hle : (3 / 2 : ℝ) ≤ pTriplePrime examplePowers :=
    (le_pTriplePrime_of_lt_two (p := examplePowers) (i := 0) (j := 0) (m := 0)
      (by simp; norm_num)).trans_eq' (by simp; norm_num)
  refine le_antisymm ?_ hle
  rw [pTriplePrime_def, Finset.fold_max_le]; exact ⟨by norm_num, fun ijm _ ↦ by simp; norm_num⟩

@[simp] theorem pStar_examplePowers : pStar examplePowers = 1 / 2 := by
  rw [pStar_def, pPrime_examplePowers, pDoublePrime_examplePowers, pTriplePrime_examplePowers]
  norm_num

/-- Verification of `AssumptionPi` for `examplePowers` and any dither pair. -/
theorem assumptionPi_examplePowers (a b k : ℝ) (u : Fin 2 → ℝ → ℝ) :
    AssumptionPi (exampleVectorField a b k) u examplePowers := by
  rw [assumptionPi_def]; intro i j hij; simp only [examplePowers_apply] at hij; norm_num at hij

/-- Verification of `AssumptionPi` for the verbatim dither pair $(\sin, \cos)$. -/
theorem assumptionPi_exampleVerbatim (a b k : ℝ) :
    AssumptionPi (exampleVectorField a b k) exampleInputVerbatim examplePowers :=
  assumptionPi_examplePowers a b k exampleInputVerbatim

/-- Verification of `AssumptionPi` for the sign-repaired dither pair $(\cos, \sin)$. -/
theorem assumptionPi_exampleRepaired (a b k : ℝ) :
    AssumptionPi (exampleVectorField a b k) exampleInputRepaired examplePowers :=
  assumptionPi_examplePowers a b k exampleInputRepaired

private lemma timePartial_exampleVectorField (a b k : ℝ) (i : Fin 3) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    timePartial (exampleVectorField a b k i) t x = 0 := by
  rw [timePartial_def]; exact deriv_const t _

private lemma timePartial_lieDeriv_exampleVectorField (a b k : ℝ) (i j : Fin 3) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    timePartial (lieDeriv (exampleVectorField a b k j) (exampleVectorField a b k i)) t x = 0 := by
  rw [timePartial_def]; simp_rw [lieDeriv_exampleVectorField_eq]; exact deriv_const t _

/-- Verification of `AssumptionFiWith` for `exampleVectorField a b k` with any $L > 0$ satisfying
`exampleLipMax a b k ≤ L`. -/
theorem assumptionFiWith_exampleVectorField {a b k L : ℝ} (hL_pos : 0 < L)
    (hL : exampleLipMax a b k ≤ L) :
    AssumptionFiWith (exampleVectorField a b k) L where
  L_pos := hL_pos
  cont_f _ _ := continuous_const
  lip_f i t x y :=
    (norm_exampleVectorField_sub_le a b k i t x y).trans
      (mul_le_mul_of_nonneg_right ((exampleLip1_le_exampleLipMax a b k i).trans hL)
        (norm_nonneg _))
  zero_f i t := exampleVectorField_zero a b k i t
  diff_time_f _ _ _ := differentiableAt_const _
  cont_df _ _ := by simp_rw [timePartial_exampleVectorField]; exact continuous_const
  lip_df _ _ _ _ := by
    rw [timePartial_exampleVectorField, timePartial_exampleVectorField, sub_self, norm_zero]
    exact mul_nonneg hL_pos.le (norm_nonneg _)
  zero_df i t := timePartial_exampleVectorField a b k i t 0
  tendsto_lie1 i j t x := ⟨_, tendsto_lie1_exampleVectorField_eq a b k i j t x⟩
  cont_lie1 _ _ _ := by simp_rw [lieDeriv_exampleVectorField_eq]; exact continuous_const
  lip_lie1 i j t x y :=
    (norm_lieDeriv_exampleVectorField_sub_le a b k i j t x y).trans
      (mul_le_mul_of_nonneg_right ((exampleLip2_le_exampleLipMax a b k i j).trans hL)
        (norm_nonneg _))
  zero_lie1 i j t := lieDeriv_exampleVectorField_zero a b k i j t
  diff_time_lie1 _ _ _ _ := by
    simp_rw [lieDeriv_exampleVectorField_eq]; exact differentiableAt_const _
  cont_dlie1 _ _ _ := by simp_rw [timePartial_lieDeriv_exampleVectorField]; exact continuous_const
  lip_dlie1 _ _ _ _ _ := by
    rw [timePartial_lieDeriv_exampleVectorField, timePartial_lieDeriv_exampleVectorField,
      sub_self, norm_zero]
    exact mul_nonneg hL_pos.le (norm_nonneg _)
  zero_dlie1 i j t := timePartial_lieDeriv_exampleVectorField_zero a b k i j t
  tendsto_lie2 i j m t x := ⟨_, tendsto_lie2_exampleVectorField_eq a b k i j m t x⟩
  cont_lie2 _ _ _ _ := by simp_rw [lieDeriv2_exampleVectorField_eq]; exact continuous_const
  lip_lie2 i j m t x y :=
    (norm_lieDeriv2_exampleVectorField_sub_le a b k i j m t x y).trans
      (mul_le_mul_of_nonneg_right ((exampleLip3_le_exampleLipMax a b k i j m).trans hL)
        (norm_nonneg _))
  zero_lie2 i j m t := lieDeriv2_exampleVectorField_zero a b k i j m t

/-- Specialization of `AssumptionFiWith` to `L = exampleLipMax a b k` when $b \neq 0$ and $k > 0$.
-/
theorem assumptionFiWith_exampleLipMax (a : ℝ) {b k : ℝ} (hb : b ≠ 0) (hk : 0 < k) :
    AssumptionFiWith (exampleVectorField a b k) (exampleLipMax a b k) :=
  assumptionFiWith_exampleVectorField (exampleLipMax_pos_of_ne_zero a hb hk) le_rfl

/-- Existential regularity condition `AssumptionFi` for `exampleVectorField a b k`. -/
theorem assumptionFi_exampleVectorField (a b k : ℝ) :
    AssumptionFi (exampleVectorField a b k) := by
  rw [assumptionFi_def]
  exact ⟨max (exampleLipMax a b k) 1,
    assumptionFiWith_exampleVectorField (lt_max_of_lt_right zero_lt_one) (le_max_left _ _)⟩

/-- Numerical Lipschitz bound `exampleLipMax 2 (-3) (1 / 2) ≤ 2838` for the simulation parameters
$(a, b, k) = (2, -3, 1/2)$. -/
theorem exampleLipMax_numerical_le : exampleLipMax 2 (-3) (1 / 2) ≤ 2838 := by
  set s : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hs_nn : 0 ≤ s := rpow_half_nonneg (1 / 2)
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hs_le : s ≤ 3 / 4 := by nlinarith
  have hb_abs : |(-3 : ℝ)| = 3 := by norm_num
  have h1 : ∀ i : Fin 3, exampleLip1 2 (-3) (1 / 2) i ≤ 27 / 4 := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [hb_abs] <;> linarith
  have h2 : ∀ i j : Fin 3, exampleLip2 2 (-3) (1 / 2) i j ≤ 2838 := fun i j ↦ by
    have hi := exampleLip1_nonneg 2 (-3) (1 / 2) i; have hj := exampleLip1_nonneg 2 (-3) (1 / 2) j
    have hi' := h1 i; have hj' := h1 j
    rw [exampleLip2_def, hb_abs]
    change 6 * 3 * s * exampleLip1 2 (-3) (1 / 2) j +
      exampleLip1 2 (-3) (1 / 2) i * exampleLip1 2 (-3) (1 / 2) j ≤ 2838
    nlinarith
  have h3 : ∀ i j m : Fin 3, exampleLip3 2 (-3) (1 / 2) i j m ≤ 2838 := fun i j m ↦ by
    have hi := exampleLip1_nonneg 2 (-3) (1 / 2) i; have hj := exampleLip1_nonneg 2 (-3) (1 / 2) j
    have hm := exampleLip1_nonneg 2 (-3) (1 / 2) m
    have hi' := h1 i; have hj' := h1 j; have hm' := h1 m
    rw [exampleLip3_def, hb_abs]
    change 16 * 3 * s * exampleLip1 2 (-3) (1 / 2) j * exampleLip1 2 (-3) (1 / 2) m +
      6 * 3 * s * exampleLip1 2 (-3) (1 / 2) i * exampleLip1 2 (-3) (1 / 2) m +
      exampleLip1 2 (-3) (1 / 2) i * exampleLip1 2 (-3) (1 / 2) j *
        exampleLip1 2 (-3) (1 / 2) m ≤ 2838
    have hjm : exampleLip1 2 (-3) (1 / 2) j * exampleLip1 2 (-3) (1 / 2) m ≤ 729 / 16 := by
      nlinarith
    have him : exampleLip1 2 (-3) (1 / 2) i * exampleLip1 2 (-3) (1 / 2) m ≤ 729 / 16 := by
      nlinarith
    have ht1 := mul_le_mul (show 16 * 3 * s ≤ 36 by linarith) hjm (mul_nonneg hj hm) (by norm_num)
    have ht2 := mul_le_mul (show 6 * 3 * s ≤ 27 / 2 by linarith) him (mul_nonneg hi hm)
      (by norm_num)
    have ht3 := mul_le_mul hi' hjm (mul_nonneg hj hm) (by norm_num)
    linarith
  rw [exampleLipMax_def]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [Finset.fold_max_le]; exact ⟨by norm_num, fun i _ ↦ (h1 i).trans (by norm_num)⟩
  · rw [Finset.fold_max_le]; exact ⟨by norm_num, fun ij _ ↦ h2 ij.1 ij.2⟩
  · rw [Finset.fold_max_le]; exact ⟨by norm_num, fun ijm _ ↦ h3 ijm.1 ijm.2.1 ijm.2.2⟩

/-- Verification of `AssumptionFiWith` with $L = 2838$ for $(a, b, k) = (2, -3, 1/2)$. -/
theorem assumptionFiWith_example_numerical :
    AssumptionFiWith (exampleVectorField 2 (-3) (1 / 2)) 2838 :=
  assumptionFiWith_exampleVectorField (by norm_num) exampleLipMax_numerical_le

private lemma coeffC1_two_one_sub_one_two {s : ℝ} (hs : s ^ 2 = 1) (a c r : ℝ) :
    coeffC1 s a c 2 1 r - coeffC1 s a c 1 2 r = -2 * c ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq r
  dsimp [coeffC1, coeffB, coeffA, coeffA']
  linear_combination (-2 * s ^ 2 * c ^ 2) * hsc + (-2 * c ^ 2) * hs

/-- Closed-form essential Lie bracket $[f_1, f_2](t, x) = -2 b^2 k \, x$ for $k \ge 0$. -/
theorem lieBracketField_exampleVectorField (a b k : ℝ) (hk : 0 ≤ k) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    lieBracketField (exampleVectorField a b k 1) (exampleVectorField a b k 2) t x =
      (-2 * b ^ 2 * k) • x := by
  let c := b * k ^ (1 / 2 : ℝ)
  have hc_sq : c ^ 2 = b ^ 2 * k := by
    dsimp [c]; rw [mul_pow, ← Real.rpow_natCast (k ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hk]; norm_num
  rw [lieBracketField_def, lieDeriv_exampleVectorField_eq, lieDeriv_exampleVectorField_eq,
    toLp1_sub, ← toLp1_smul_self]
  congr 1
  rcases lt_trichotomy (x.ofLp 0) 0 with hu | hu | hu
  · rw [radialLogFn_of_neg hu, radialLogFn_of_neg hu, ← mul_sub,
      coeffC1_two_one_sub_one_two (by norm_num) a c (logHalfSq (x.ofLp 0)), hc_sq]; ring
  · rw [hu]; simp
  · rw [radialLogFn_of_pos hu, radialLogFn_of_pos hu, ← mul_sub,
      coeffC1_two_one_sub_one_two (by norm_num) a c (logHalfSq (x.ofLp 0)), hc_sq]; ring

/-- Single-period iterated dither integral $\gamma_{12} = -1/2$ for the verbatim dither pair
$(\sin, \cos)$. -/
theorem unitPeriodIteratedIntegral_exampleInputVerbatim :
    unitPeriodIteratedIntegral exampleInputVerbatim 0 1 = -1 / 2 := by
  rw [unitPeriodIteratedIntegral_def]
  simp only [exampleInputVerbatim_zero, exampleInputVerbatim_one]
  have hinner : ∀ θ : ℝ,
      (∫ τ in (0 : ℝ)..θ, Real.cos θ * Real.sin τ) = Real.cos θ - Real.cos θ ^ 2 := fun θ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]; ring
  have hcsq : Continuous (fun θ : ℝ ↦ Real.cos θ ^ 2) := Real.continuous_cos.pow 2
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (Real.continuous_cos.intervalIntegrable _ _)
    (hcsq.intervalIntegrable _ _), integral_cos, integral_cos_sq,
    Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
  field_simp [Real.pi_ne_zero]; ring

/-- Single-period iterated dither integral $\gamma_{12} = 1/2$ for the sign-repaired dither pair
$(\cos, \sin)$. -/
theorem unitPeriodIteratedIntegral_exampleInputRepaired :
    unitPeriodIteratedIntegral exampleInputRepaired 0 1 = 1 / 2 := by
  rw [unitPeriodIteratedIntegral_def]
  simp only [exampleInputRepaired_zero, exampleInputRepaired_one]
  have hinner : ∀ θ : ℝ,
      (∫ τ in (0 : ℝ)..θ, Real.sin θ * Real.cos τ) = Real.sin θ ^ 2 := fun θ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero, sq]
  simp_rw [hinner]
  rw [integral_sin_sq, Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
  field_simp [Real.pi_ne_zero]; ring

private lemma upperPairs_two : upperPairs 2 = {(0, 1)} := by
  ext ⟨i, j⟩; rw [mem_upperPairs, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> simp

/-- Associated `(LBS)` vector field $\bar{f}(t, x) = (a + b^2 k) x$ under the verbatim dither pair
$(\sin, \cos)$ for $k \ge 0$. -/
theorem lbsVectorField_exampleVerbatim (a b k : ℝ) (hk : 0 ≤ k) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    lbsVectorField (exampleVectorField a b k) exampleInputVerbatim examplePowers t x =
      (a + b ^ 2 * k) • x := by
  have hp1 : examplePowers 0 + examplePowers 1 = 1 := by simp; norm_num
  rw [lbsVectorField_def, upperPairs_two, Finset.sum_singleton, exampleVectorField_zero_idx,
    (lbsBracketTerm_of_eq_one hp1 t x).2, unitPeriodIteratedIntegral_exampleInputVerbatim]
  change a • x + (-1 / 2 : ℝ) •
    lieBracketField (exampleVectorField a b k 1) (exampleVectorField a b k 2) t x = _
  rw [lieBracketField_exampleVectorField a b k hk t x, smul_smul, ← add_smul]
  congr 1; ring

/-- Associated `(LBS)` vector field $\bar{f}(t, x) = (a - b^2 k) x$ under the sign-repaired dither
pair $(\cos, \sin)$ for $k \ge 0$. -/
theorem lbsVectorField_exampleRepaired (a b k : ℝ) (hk : 0 ≤ k) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    lbsVectorField (exampleVectorField a b k) exampleInputRepaired examplePowers t x =
      (a - b ^ 2 * k) • x := by
  have hp1 : examplePowers 0 + examplePowers 1 = 1 := by simp; norm_num
  rw [lbsVectorField_def, upperPairs_two, Finset.sum_singleton, exampleVectorField_zero_idx,
    (lbsBracketTerm_of_eq_one hp1 t x).2, unitPeriodIteratedIntegral_exampleInputRepaired]
  change a • x + (1 / 2 : ℝ) •
    lieBracketField (exampleVectorField a b k 1) (exampleVectorField a b k 2) t x = _
  rw [lieBracketField_exampleVectorField a b k hk t x, smul_smul, ← add_smul]
  congr 1; ring

private lemma isGlobalTrajectory_linear_smul
    {F : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {μ : ℝ}
    (hF : ∀ t x, F t x = μ • x) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    IsGlobalTrajectory F t₀ x₀ (fun t ↦ Real.exp (μ * (t - t₀)) • x₀) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (μ * (t - t₀)) • x₀
  have hγ_cont : Continuous γ :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
      continuous_const
  have hFγ : ∀ s : ℝ, F s (γ s) = (μ * Real.exp (μ * (s - t₀))) • x₀ := fun s ↦ by
    rw [hF, smul_smul]
  have hFγ_cont : Continuous (fun s ↦ F s (γ s)) := by
    simp_rw [hFγ]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).smul
      continuous_const
  rw [isGlobalTrajectory_def]
  refine ⟨hγ_cont, fun a b ↦ hFγ_cont.intervalIntegrable a b, fun t ↦ ?_⟩
  have hderiv : ∀ s ∈ uIcc t₀ t, HasDerivAt γ (F s (γ s)) s := fun s _ ↦ by
    rw [hFγ]
    have hlin : HasDerivAt (fun τ ↦ μ * (τ - t₀)) μ s :=
      (((hasDerivAt_id' s).sub_const t₀).const_mul μ).congr_deriv (by ring)
    exact (hlin.exp.congr_deriv (by ring)).smul_const x₀
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hFγ_cont.intervalIntegrable t₀ t)]
  dsimp [γ]; rw [sub_self, mul_zero, Real.exp_zero, one_smul]; abel

/-- Closed-form `(LBS)` trajectory $\bar{x}(t) = e^{(a + b^2 k)(t - t_0)} x_0$ under the verbatim
dither pair $(\sin, \cos)$ for $k \ge 0$. -/
theorem lbsTrajectory_exampleVerbatim (a b k : ℝ) (hk : 0 ≤ k) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    lbsTrajectory (exampleVectorField a b k) exampleInputVerbatim examplePowers t₀ x₀ t =
      Real.exp ((a + b ^ 2 * k) * (t - t₀)) • x₀ := by
  have htraj := isGlobalTrajectory_linear_smul (lbsVectorField_exampleVerbatim a b k hk) t₀ x₀
  have heq := eq_lbsTrajectory_of_isGlobalTrajectory assumptionUi_exampleInputVerbatim
    (assumptionFi_exampleVectorField a b k) (assumptionPi_exampleVerbatim a b k) htraj
  exact congrFun heq.symm t

/-- Closed-form `(LBS)` trajectory $\bar{x}(t) = e^{(a - b^2 k)(t - t_0)} x_0$ under the
sign-repaired dither pair $(\cos, \sin)$ for $k \ge 0$. -/
theorem lbsTrajectory_exampleRepaired (a b k : ℝ) (hk : 0 ≤ k) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    lbsTrajectory (exampleVectorField a b k) exampleInputRepaired examplePowers t₀ x₀ t =
      Real.exp ((a - b ^ 2 * k) * (t - t₀)) • x₀ := by
  have htraj := isGlobalTrajectory_linear_smul (lbsVectorField_exampleRepaired a b k hk) t₀ x₀
  have heq := eq_lbsTrajectory_of_isGlobalTrajectory assumptionUi_exampleInputRepaired
    (assumptionFi_exampleVectorField a b k) (assumptionPi_exampleRepaired a b k) htraj
  exact congrFun heq.symm t

/-- Norm of the `(LBS)` trajectory under the verbatim dither pair $(\sin, \cos)$ for $k \ge 0$. -/
theorem norm_lbsTrajectory_exampleVerbatim (a b k : ℝ) (hk : 0 ≤ k) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖lbsTrajectory (exampleVectorField a b k) exampleInputVerbatim examplePowers t₀ x₀ t‖ =
      Real.exp ((a + b ^ 2 * k) * (t - t₀)) * ‖x₀‖ := by
  rw [lbsTrajectory_exampleVerbatim a b k hk t₀ x₀ t, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- Norm of the `(LBS)` trajectory under the sign-repaired dither pair $(\cos, \sin)$ for
$k \ge 0$. -/
theorem norm_lbsTrajectory_exampleRepaired (a b k : ℝ) (hk : 0 ≤ k) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖lbsTrajectory (exampleVectorField a b k) exampleInputRepaired examplePowers t₀ x₀ t‖ =
      Real.exp ((a - b ^ 2 * k) * (t - t₀)) * ‖x₀‖ := by
  rw [lbsTrajectory_exampleRepaired a b k hk t₀ x₀ t, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- Global uniform exponential bound
$\|\bar{x}(t; t_0, x_0)\| \le 1 \cdot \|x_0\| e^{-(b^2 k - a)(t - t_0)}$ for the `(LBS)` trajectory
under `exampleInputRepaired` with $\bar{\alpha} = 1$ and $\bar{\beta} = b^2 k - a$. -/
theorem norm_lbsTrajectory_exampleRepaired_le (a b k : ℝ) (hk : 0 ≤ k) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖lbsTrajectory (exampleVectorField a b k) exampleInputRepaired examplePowers t₀ x₀ t‖ ≤
      1 * ‖x₀‖ * Real.exp (-(b ^ 2 * k - a) * (t - t₀)) := by
  rw [norm_lbsTrajectory_exampleRepaired a b k hk t₀ x₀ t]
  rw [show (a - b ^ 2 * k) * (t - t₀) = -(b ^ 2 * k - a) * (t - t₀) by ring]
  linarith

/-- Forward contraction $\|\bar{x}(t; t_0, x_0)\| \le \|x_0\|$ for $t \ge t_0$ whenever $k \ge 0$
and $a \le b^2 k$. -/
theorem norm_lbsTrajectory_exampleRepaired_le_init (a b k : ℝ) (hk : 0 ≤ k)
    (habk : a ≤ b ^ 2 * k) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖lbsTrajectory (exampleVectorField a b k) exampleInputRepaired examplePowers t₀ x₀ t‖ ≤
      ‖x₀‖ := by
  rw [norm_lbsTrajectory_exampleRepaired a b k hk t₀ x₀ t]
  have hexp : Real.exp ((a - b ^ 2 * k) * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr habk) (sub_nonneg.mpr ht))
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg x₀)).trans_eq (one_mul _)

end

end Papers.arxiv_2409_03871
