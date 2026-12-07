module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Tong Zhang,
   Gaojie Chen, Ju Liu, P. C. Ching, "An Efficient Sum-Rate Maximization Algorithm for Fluid
   Antenna-Assisted ISAC System", arXiv:2405.06516 (v3), https://arxiv.org/abs/2405.06516.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_06516.SystemModel
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extrapolated Projected Gradient and Global Quadratic Minorization for APV Optimization

Formalization of Section III-B from
Qian Zhang, Mingjie Shao, Tong Zhang, Gaojie Chen, Ju Liu, and P. C. Ching,
*An Efficient Sum-Rate Maximization Algorithm for Fluid Antenna-Assisted ISAC System*,
`arXiv:2405.06516v3`.

## Main declarations

- `Papers.arxiv_2405_06516.epgAlpha` and `Papers.arxiv_2405_06516.epgZeta`: Nesterov-type
  extrapolation parameter sequence (`epgAlpha k` corresponds to the paper's 1-based
  $\alpha_{k+1}$, and `epgZeta k` corresponds to $\zeta_{k+2} = (\alpha_{k+2} - 1)/\alpha_{k+2}
  \in [0, 1)$).
- `Papers.arxiv_2405_06516.realTrigF`, `Papers.arxiv_2405_06516.realTrigH`,
  `Papers.arxiv_2405_06516.imagTrigH`,
  `Papers.arxiv_2405_06516.normSq_inner_steeringVec_eq_realTrigF`,
  `Papers.arxiv_2405_06516.re_inner_steeringVec_eq_realTrigH`,
  `Papers.arxiv_2405_06516.hasDerivAt_realTrigH_coord`,
  `Papers.arxiv_2405_06516.hasDerivAt_realTrigF_coord`,
  `Papers.arxiv_2405_06516.wmmseQuadPart`,
  `Papers.arxiv_2405_06516.epgGradWmmse`, and
  `Papers.arxiv_2405_06516.hasDerivAt_wmmseQuadPart_coord`: real trigonometric representation
  of $|\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta_k)\mathbf{w}_i|^2$ and
  $\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta_k)\mathbf{w}_k$ and exact coordinate partial
  derivatives of the WMMSE objective with respect to $\mathbf{t}$.
- `Papers.arxiv_2405_06516.cos_ge_quadratic_minorizer`: second-order cosine lower bound
  $\cos x \ge \cos x_0 - \sin x_0 (x - x_0) - \frac{1}{2}(x - x_0)^2$.
- `Papers.arxiv_2405_06516.probingMinorizerMat`, `Papers.arxiv_2405_06516.probingMinorizerVec`,
  `Papers.arxiv_2405_06516.probingMinorizerConst`, and
  `Papers.arxiv_2405_06516.probingMinorizer`: global concave quadratic minorizer
  $g(\mathbf{t} \mid \tilde{\mathbf{t}}) = \mathbf{t}^{\mathrm{T}} \mathbf{D} \mathbf{t} -
  2\mathbf{d}^{\mathrm{T}} \mathbf{t} + c$ (Eq. (14)).
- `Papers.arxiv_2405_06516.probingPower_ge_probingMinorizer`,
  `Papers.arxiv_2405_06516.probingMinorizer_self_eq`,
  `Papers.arxiv_2405_06516.probingMinorizerMat_negSemidef`,
  `Papers.arxiv_2405_06516.convex_qcqpFeasibleSet`,
  `Papers.arxiv_2405_06516.projQcqpFeasibleSet`,
  `Papers.arxiv_2405_06516.epgStep`, and
  `Papers.arxiv_2405_06516.epgStep_fst_mem`: global minorization, tightness at
  $\mathbf{t} = \tilde{\mathbf{t}}$, negative semidefiniteness $\mathbf{D} \preceq 0$,
  convexity and closedness of the QCQP feasible set $\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}}
  \cap \mathcal{C}_{\mathsf{AC}}$ (Eq. (15)), Euclidean projection onto it, and the EPG update
  with feasibility preservation (Eqs. (12)–(15)).

## Source correspondence

- `CL2024_FA.tex:287-295` (`gradient_method`): EPG update and extrapolation sequence
  $(\alpha_i, \zeta_i)$.
- `CL2024_FA.tex:298-320`: real trigonometric identities for $f_{k,i}$ and $h_{k,k}$ and exact
  partial derivatives $\frac{\partial f_{k,i}}{\partial \mathbf{t}}$,
  $\frac{\partial h_{k,k}}{\partial \mathbf{t}}$, and $\nabla_{\mathbf{t}} \mathcal{F}(\mathbf{t})$.
- `CL2024_FA.tex:335-363` (`global_lower_bound`, `convex_x`): global concave quadratic minorizer
  $g(\mathbf{t} \mid \tilde{\mathbf{t}})$ and convex QCQP reformulation.

## Formalization notes

- `CL2024_FA.tex:295`: the prose initializes $\alpha_1 = 0$ (1-based) while evaluating
  $\zeta_{i+1} = \frac{\alpha_{i+1} - 1}{\alpha_{i+1}}$ for $i \ge 1$; we shift indices by $1$
  onto $\mathbb{N}$ (`epgAlpha k` $= \alpha_{k+1}$, `epgZeta k` $= \zeta_{k+2}$), giving
  `epgAlpha 0 = 0`, `epgAlpha 1 = 1`, `epgZeta 0 = 0`, and $\alpha_{k+2} \ge 1 > 0$ for all
  $k \in \mathbb{N}$.
- `CL2024_FA.tex:317-318`: expanding $\mathscr{R}\{\mathbf{b}_k(\mathbf{t})^{\mathrm{H}}
  \mathbf{w}_k\} = \rho_k \mathscr{R}\{u_k^* \delta_k^* \mathbf{a}^{\mathrm{H}}(\mathbf{t},
  \theta_k) \mathbf{w}_k\}$ gives an imaginary-part derivative term when
  $\mathscr{I}\{u_k^* \delta_k^*\} \ne 0$; `epgGradWmmse` includes the full complex-gain
  derivative and `epgGradWmmse_eq_of_im_eq_zero` recovers the printed real-product expression.
-/

public section

namespace Papers.arxiv_2405_06516

open scoped ComplexConjugate Matrix

/-- Nesterov-type inertial sequence shifted to 0-based `ℕ` (`epgAlpha k` $= \alpha_{k+1}$ in
`CL2024_FA.tex:295`): `epgAlpha 0 = 0`,
`epgAlpha (k + 1) = (1 + √(1 + 4 * epgAlpha k ^ 2)) / 2`. -/
@[expose] noncomputable def epgAlpha : ℕ → ℝ
  | 0 => 0
  | i + 1 => (1 + Real.sqrt (1 + 4 * epgAlpha i ^ 2)) / 2

/-- EPG extrapolation parameter `epgZeta k` $= \zeta_{k+2} = \frac{\alpha_{k+2} - 1}{\alpha_{k+2}}$
(`CL2024_FA.tex:295`). -/
@[expose] noncomputable def epgZeta (i : ℕ) : ℝ :=
  (epgAlpha (i + 1) - 1) / epgAlpha (i + 1)

/-- Initial inertial value `epgAlpha 0 = 0` (corresponding to $\alpha_1 = 0$ in
`CL2024_FA.tex:295`). -/
theorem epgAlpha_zero : epgAlpha 0 = 0 := rfl

/-- First positive inertial value `epgAlpha 1 = 1` (corresponding to $\alpha_2 = 1$). -/
theorem epgAlpha_one : epgAlpha 1 = 1 := by
  dsimp [epgAlpha]
  norm_num

/-- Initial extrapolation parameter `epgZeta 0 = 0` (corresponding to $\zeta_2 = 0$). -/
theorem epgZeta_zero : epgZeta 0 = 0 := by
  dsimp [epgZeta]
  rw [epgAlpha_one]
  norm_num

/-- For every $i \ge 1$, $\alpha_i \ge 1$ and $\alpha_i > 0$. -/
theorem one_le_epgAlpha_succ (i : ℕ) : 1 ≤ epgAlpha (i + 1) := by
  dsimp [epgAlpha]
  have hsqrt : 1 ≤ Real.sqrt (1 + 4 * epgAlpha i ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (epgAlpha i)])
  linarith

/-- Fundamental quadratic recurrence $\alpha_{i+1}^2 - \alpha_{i+1} = \alpha_i^2$. -/
theorem epgAlpha_sq_sub (i : ℕ) : epgAlpha (i + 1) ^ 2 - epgAlpha (i + 1) = epgAlpha i ^ 2 := by
  dsimp [epgAlpha]
  have hnonneg : 0 ≤ 1 + 4 * epgAlpha i ^ 2 := by positivity
  calc ((1 + Real.sqrt (1 + 4 * epgAlpha i ^ 2)) / 2) ^ 2 -
        (1 + Real.sqrt (1 + 4 * epgAlpha i ^ 2)) / 2
      = (Real.sqrt (1 + 4 * epgAlpha i ^ 2) ^ 2 - 1) / 4 := by ring
    _ = ((1 + 4 * epgAlpha i ^ 2) - 1) / 4 := by rw [Real.sq_sqrt hnonneg]
    _ = epgAlpha i ^ 2 := by ring

/-- Every EPG extrapolation coefficient satisfies $0 \le \zeta_{i+1} < 1$. -/
theorem epgZeta_mem_Ico (i : ℕ) : 0 ≤ epgZeta i ∧ epgZeta i < 1 := by
  have h1 := one_le_epgAlpha_succ i
  have hpos : 0 < epgAlpha (i + 1) := by linarith
  dsimp [epgZeta]
  refine ⟨div_nonneg (by linarith) (le_of_lt hpos), ?_⟩
  rw [div_lt_one hpos]
  linarith

/-- Cosine vector $\mathbf{g}_k(\mathbf{t}) = [\cos(v_k t_m)]_{m=1}^M$. -/
@[expose] noncomputable def steeringCosVec {M : ℕ} (v_k : ℝ) (t : Fin M → ℝ) : Fin M → ℝ :=
  fun m ↦ Real.cos (v_k * t m)

/-- Component evaluation of `steeringCosVec`. -/
theorem steeringCosVec_apply {M : ℕ} (v_k : ℝ) (t : Fin M → ℝ) (m : Fin M) :
    steeringCosVec v_k t m = Real.cos (v_k * t m) := rfl

/-- Sine vector $\mathbf{q}_k(\mathbf{t}) = [\sin(v_k t_m)]_{m=1}^M$. -/
@[expose] noncomputable def steeringSinVec {M : ℕ} (v_k : ℝ) (t : Fin M → ℝ) : Fin M → ℝ :=
  fun m ↦ Real.sin (v_k * t m)

/-- Component evaluation of `steeringSinVec`. -/
theorem steeringSinVec_apply {M : ℕ} (v_k : ℝ) (t : Fin M → ℝ) (m : Fin M) :
    steeringSinVec v_k t m = Real.sin (v_k * t m) := rfl

/-- Symmetric real outer-product matrix $\mathbf{C}_i = \mathbf{a}_i \mathbf{a}_i^{\mathrm{T}} +
\mathbf{b}_i \mathbf{b}_i^{\mathrm{T}}$ where $\mathbf{w}_i = \mathbf{a}_i + j \mathbf{b}_i$. -/
@[expose] noncomputable def beamRealSymMat {M : ℕ} (w_i : EuclideanSpace ℂ (Fin M)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m n ↦ (w_i m).re * (w_i n).re + (w_i m).im * (w_i n).im

/-- Component evaluation of `beamRealSymMat`. -/
theorem beamRealSymMat_apply {M : ℕ} (w_i : EuclideanSpace ℂ (Fin M)) (m n : Fin M) :
    beamRealSymMat w_i m n = (w_i m).re * (w_i n).re + (w_i m).im * (w_i n).im := rfl

/-- Skew-symmetric real matrix $\mathbf{D}_i = \mathbf{a}_i \mathbf{b}_i^{\mathrm{T}} -
\mathbf{b}_i \mathbf{a}_i^{\mathrm{T}}$ where $\mathbf{w}_i = \mathbf{a}_i + j \mathbf{b}_i$. -/
@[expose] noncomputable def beamRealSkewMat {M : ℕ} (w_i : EuclideanSpace ℂ (Fin M)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m n ↦ (w_i m).re * (w_i n).im - (w_i m).im * (w_i n).re

/-- Component evaluation of `beamRealSkewMat`. -/
theorem beamRealSkewMat_apply {M : ℕ} (w_i : EuclideanSpace ℂ (Fin M)) (m n : Fin M) :
    beamRealSkewMat w_i m n = (w_i m).re * (w_i n).im - (w_i m).im * (w_i n).re := rfl

/-- Real trigonometric form of $f_{k,i}(\mathbf{t}) =
\mathbf{g}_k^{\mathrm{T}} \mathbf{C}_i \mathbf{g}_k +
\mathbf{q}_k^{\mathrm{T}} \mathbf{C}_i \mathbf{q}_k +
2 \mathbf{g}_k^{\mathrm{T}} \mathbf{D}_i \mathbf{q}_k$ (`CL2024_FA.tex:301`). -/
@[expose] noncomputable def realTrigF {M : ℕ} (lam theta_k : ℝ)
    (w_i : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) : ℝ :=
  let vk := wavenumber lam theta_k
  let g := steeringCosVec vk t
  let q := steeringSinVec vk t
  let C := beamRealSymMat w_i
  let D := beamRealSkewMat w_i
  g ⬝ᵥ (C *ᵥ g) + q ⬝ᵥ (C *ᵥ q) + 2 * (g ⬝ᵥ (D *ᵥ q))

/-- Real trigonometric form of $h_{k,k}(\mathbf{t}) =
\mathbf{g}_k^{\mathrm{T}} \mathbf{a}_k + \mathbf{q}_k^{\mathrm{T}} \mathbf{b}_k$
(`CL2024_FA.tex:302`). -/
@[expose] noncomputable def realTrigH {M : ℕ} (lam theta_k : ℝ)
    (w_k : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) : ℝ :=
  let vk := wavenumber lam theta_k
  let g := steeringCosVec vk t
  let q := steeringSinVec vk t
  (g ⬝ᵥ fun m ↦ (w_k m).re) + (q ⬝ᵥ fun m ↦ (w_k m).im)

private lemma star_exp_I_mul_ofReal_mul (x : ℝ) (z : ℂ) :
    star (Complex.exp (Complex.I * (x : ℂ))) * z =
      ((Real.cos x : ℝ) : ℂ) * z - (Complex.I * ((Real.sin x : ℝ) : ℂ)) * z := by
  rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, Complex.star_def, map_add, map_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  ring

private lemma inner_steeringVec_re {M : ℕ} (lam theta_k : ℝ)
    (w_k : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) :
    (inner ℂ (steeringVec lam theta_k t) w_k).re =
      (steeringCosVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_k m).re) +
        (steeringSinVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_k m).im) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, steeringVec_apply,
    Complex.re_sum, steeringCosVec, steeringSinVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change (w_k m * star (Complex.exp (Complex.I * ((wavenumber lam theta_k * t m : ℝ) : ℂ)))).re =
    Real.cos (wavenumber lam theta_k * t m) * (w_k m).re +
      Real.sin (wavenumber lam theta_k * t m) * (w_k m).im
  rw [mul_comm (w_k m), star_exp_I_mul_ofReal_mul]
  rw [Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero, mul_zero, zero_sub, one_mul, zero_add]
  ring

private lemma inner_steeringVec_im {M : ℕ} (lam theta_k : ℝ)
    (w_i : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) :
    (inner ℂ (steeringVec lam theta_k t) w_i).im =
      (steeringCosVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_i m).im) -
        (steeringSinVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_i m).re) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, steeringVec_apply,
    Complex.im_sum, steeringCosVec, steeringSinVec, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change (w_i m * star (Complex.exp (Complex.I * ((wavenumber lam theta_k * t m : ℝ) : ℂ)))).im =
    Real.cos (wavenumber lam theta_k * t m) * (w_i m).im -
      Real.sin (wavenumber lam theta_k * t m) * (w_i m).re
  rw [mul_comm (w_i m), star_exp_I_mul_ofReal_mul]
  rw [Complex.sub_im, Complex.mul_im, Complex.mul_im, Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, add_zero, mul_zero, one_mul, sub_zero, zero_add]

/-- Identity $\mathscr{R}\{\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta_k) \mathbf{w}_k\} =
h_{k,k}(\mathbf{t})$ (`CL2024_FA.tex:302`). -/
theorem re_inner_steeringVec_eq_realTrigH {M : ℕ} (lam theta_k : ℝ)
    (w_k : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) :
    (inner ℂ (steeringVec lam theta_k t) w_k).re = realTrigH lam theta_k w_k t :=
  inner_steeringVec_re lam theta_k w_k t

/-- Identity $|\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta_k) \mathbf{w}_i|^2 =
f_{k,i}(\mathbf{t})$ (`CL2024_FA.tex:301`). -/
theorem normSq_inner_steeringVec_eq_realTrigF {M : ℕ} (lam theta_k : ℝ)
    (w_i : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) :
    ‖inner ℂ (steeringVec lam theta_k t) w_i‖ ^ 2 = realTrigF lam theta_k w_i t := by
  let z := inner ℂ (steeringVec lam theta_k t) w_i
  have hz_re : z.re =
      (steeringCosVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_i m).re) +
        (steeringSinVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_i m).im) :=
    inner_steeringVec_re lam theta_k w_i t
  have hz_im : z.im =
      (steeringCosVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_i m).im) -
        (steeringSinVec (wavenumber lam theta_k) t ⬝ᵥ fun m ↦ (w_i m).re) :=
    inner_steeringVec_im lam theta_k w_i t
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm_sq, hz_re, hz_im]
  dsimp [realTrigF, beamRealSymMat, beamRealSkewMat, dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hsq1 : ∀ f : Fin M → ℝ, (∑ m : Fin M, f m) ^ 2 = ∑ m : Fin M, ∑ n : Fin M, f m * f n := by
    intro f
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [add_sq, sub_sq]
  conv_lhs =>
    arg 1; arg 1; arg 1; rw [hsq1]
  conv_lhs =>
    arg 1; arg 2; rw [hsq1]
  conv_lhs =>
    arg 2; arg 1; arg 1; rw [hsq1]
  conv_lhs =>
    arg 2; arg 2; rw [hsq1]
  have hcross1 :
      2 * (∑ m : Fin M, steeringCosVec (wavenumber lam theta_k) t m * (w_i m).re) *
        (∑ n : Fin M, steeringSinVec (wavenumber lam theta_k) t n * (w_i n).im) =
      ∑ m : Fin M, ∑ n : Fin M,
        2 * (steeringCosVec (wavenumber lam theta_k) t m * (w_i m).re) *
          (steeringSinVec (wavenumber lam theta_k) t n * (w_i n).im) := by
    simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hcross2 :
      2 * (∑ m : Fin M, steeringCosVec (wavenumber lam theta_k) t m * (w_i m).im) *
        (∑ n : Fin M, steeringSinVec (wavenumber lam theta_k) t n * (w_i n).re) =
      ∑ m : Fin M, ∑ n : Fin M,
        2 * (steeringCosVec (wavenumber lam theta_k) t m * (w_i m).im) *
          (steeringSinVec (wavenumber lam theta_k) t n * (w_i n).re) := by
    simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hcross1, hcross2]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma hasDerivAt_cos_sin_lin (vk a b c t0 : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cos (vk * s) * a + Real.sin (vk * s) * b) + c)
      (vk * (Real.cos (vk * t0) * b - Real.sin (vk * t0) * a)) t0 := by
  have harg : HasDerivAt (fun s : ℝ ↦ vk * s) vk t0 := by
    simpa using (hasDerivAt_id t0).const_mul vk
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (vk * s)) (-Real.sin (vk * t0) * vk) t0 :=
    (Real.hasDerivAt_cos (vk * t0)).comp t0 harg
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (vk * s)) (Real.cos (vk * t0) * vk) t0 :=
    (Real.hasDerivAt_sin (vk * t0)).comp t0 harg
  convert ((hcos.mul_const a).add (hsin.mul_const b)).add_const c using 1
  ring

/-- Exact $m$-th coordinate derivative of $h_{k,k}(\mathbf{t})$ (`CL2024_FA.tex:311`):
$\frac{\partial h_{k,k}}{\partial t_m} = v_k (g_{m,k} b_{k,m} - q_{m,k} a_{k,m})$. -/
theorem hasDerivAt_realTrigH_coord {M : ℕ} (lam theta_k : ℝ)
    (w_k : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) (m : Fin M) :
    let vk := wavenumber lam theta_k
    HasDerivAt (fun s : ℝ ↦ realTrigH lam theta_k w_k (Function.update t m s))
      (vk * (Real.cos (vk * t m) * (w_k m).im - Real.sin (vk * t m) * (w_k m).re))
      (t m) := by
  intro vk
  have h_isolate : (fun s : ℝ ↦ realTrigH lam theta_k w_k (Function.update t m s)) =
      fun s : ℝ ↦
        (Real.cos (vk * s) * (w_k m).re + Real.sin (vk * s) * (w_k m).im) +
          ∑ n ∈ Finset.univ.erase m,
            (Real.cos (vk * t n) * (w_k n).re + Real.sin (vk * t n) * (w_k n).im) := by
    ext s
    dsimp [realTrigH, steeringCosVec, steeringSinVec, dotProduct]
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hn)]
  rw [h_isolate]
  exact hasDerivAt_cos_sin_lin vk (w_k m).re (w_k m).im _ (t m)

/-- Exact $m$-th coordinate derivative of $f_{k,i}(\mathbf{t})$ (`CL2024_FA.tex:309`):
$\frac{\partial f_{k,i}}{\partial t_m} =
2 v_k \left[ g_{m,k} (\mathbf{C}_i \mathbf{q}_k - \mathbf{D}_i \mathbf{g}_k)_m -
q_{m,k} (\mathbf{C}_i \mathbf{g}_k + \mathbf{D}_i \mathbf{q}_k)_m \right]$. -/
theorem hasDerivAt_realTrigF_coord {M : ℕ} (lam theta_k : ℝ)
    (w_i : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) (m : Fin M) :
    let vk := wavenumber lam theta_k
    let g := steeringCosVec vk t
    let q := steeringSinVec vk t
    let C := beamRealSymMat w_i
    let D := beamRealSkewMat w_i
    HasDerivAt (fun s : ℝ ↦ realTrigF lam theta_k w_i (Function.update t m s))
      (2 * vk * (g m * ((C *ᵥ q) m - (D *ᵥ g) m) - q m * ((C *ᵥ g) m + (D *ᵥ q) m)))
      (t m) := by
  intro vk g q C D
  have h_eq : (fun s : ℝ ↦ realTrigF lam theta_k w_i (Function.update t m s)) =
      fun s : ℝ ↦
        (realTrigH lam theta_k w_i (Function.update t m s)) ^ 2 +
          (((steeringCosVec vk (Function.update t m s) ⬝ᵥ fun n ↦ (w_i n).im) -
            (steeringSinVec vk (Function.update t m s) ⬝ᵥ fun n ↦ (w_i n).re))) ^ 2 := by
    ext s
    rw [← normSq_inner_steeringVec_eq_realTrigF, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      sq, sq, re_inner_steeringVec_eq_realTrigH, inner_steeringVec_im]
  rw [h_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ realTrigH lam theta_k w_i (Function.update t m s))
      (vk * (Real.cos (vk * t m) * (w_i m).im - Real.sin (vk * t m) * (w_i m).re))
      (t m) := hasDerivAt_realTrigH_coord lam theta_k w_i t m
  have h2 : HasDerivAt
      (fun s : ℝ ↦
        (steeringCosVec vk (Function.update t m s) ⬝ᵥ fun n ↦ (w_i n).im) -
          (steeringSinVec vk (Function.update t m s) ⬝ᵥ fun n ↦ (w_i n).re))
      (vk * (-Real.sin (vk * t m) * (w_i m).im - Real.cos (vk * t m) * (w_i m).re))
      (t m) := by
    have h_iso2 : (fun s : ℝ ↦
        (steeringCosVec vk (Function.update t m s) ⬝ᵥ fun n ↦ (w_i n).im) -
          (steeringSinVec vk (Function.update t m s) ⬝ᵥ fun n ↦ (w_i n).re)) =
        fun s : ℝ ↦
          (Real.cos (vk * s) * (w_i m).im + Real.sin (vk * s) * (-(w_i m).re)) +
            ∑ n ∈ Finset.univ.erase m,
              (Real.cos (vk * t n) * (w_i n).im - Real.sin (vk * t n) * (w_i n).re) := by
      ext s
      dsimp [steeringCosVec, steeringSinVec, dotProduct]
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [Function.update_self, mul_neg, ← sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hn)]
    rw [h_iso2]
    convert hasDerivAt_cos_sin_lin vk (w_i m).im (-(w_i m).re) _ (t m) using 1
    ring
  have hcomb := (h1.pow 2).add (h2.pow 2)
  convert hcomb using 1
  simp only [Function.update_eq_self]
  dsimp [realTrigH, g, q, C, D, steeringCosVec, steeringSinVec, beamRealSymMat, beamRealSkewMat,
    dotProduct, Matrix.mulVec, Matrix.of_apply, Nat.add_one_sub_one, pow_one]
  simp only [pow_one]
  have hr1 :
      2 * vk *
        (Real.cos (vk * t m) *
            ((∑ x : Fin M,
                ((w_i m).re * (w_i x).re + (w_i m).im * (w_i x).im) * Real.sin (vk * t x)) -
              ∑ x : Fin M,
                ((w_i m).re * (w_i x).im - (w_i m).im * (w_i x).re) * Real.cos (vk * t x)) -
          Real.sin (vk * t m) *
            ((∑ x : Fin M,
                ((w_i m).re * (w_i x).re + (w_i m).im * (w_i x).im) * Real.cos (vk * t x)) +
              ∑ x : Fin M,
                ((w_i m).re * (w_i x).im - (w_i m).im * (w_i x).re) * Real.sin (vk * t x))) =
      ∑ x : Fin M,
        2 * vk *
          (Real.cos (vk * t m) *
              (((w_i m).re * (w_i x).re + (w_i m).im * (w_i x).im) * Real.sin (vk * t x) -
                ((w_i m).re * (w_i x).im - (w_i m).im * (w_i x).re) * Real.cos (vk * t x)) -
            Real.sin (vk * t m) *
              (((w_i m).re * (w_i x).re + (w_i m).im * (w_i x).im) * Real.cos (vk * t x) +
                ((w_i m).re * (w_i x).im - (w_i m).im * (w_i x).re) * Real.sin (vk * t x))) := by
    simp only [mul_sub, mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  have hl1 :
      2 *
          ((∑ x : Fin M, Real.cos (vk * t x) * (w_i x).re) +
            ∑ x : Fin M, Real.sin (vk * t x) * (w_i x).im) *
          (vk * (Real.cos (vk * t m) * (w_i m).im - Real.sin (vk * t m) * (w_i m).re)) +
        2 *
          ((∑ x : Fin M, Real.cos (vk * t x) * (w_i x).im) -
            ∑ x : Fin M, Real.sin (vk * t x) * (w_i x).re) *
          (vk * (-Real.sin (vk * t m) * (w_i m).im - Real.cos (vk * t m) * (w_i m).re)) =
      ∑ x : Fin M,
        (2 * (Real.cos (vk * t x) * (w_i x).re + Real.sin (vk * t x) * (w_i x).im) *
            (vk * (Real.cos (vk * t m) * (w_i m).im - Real.sin (vk * t m) * (w_i m).re)) +
          2 * (Real.cos (vk * t x) * (w_i x).im - Real.sin (vk * t x) * (w_i x).re) *
            (vk * (-Real.sin (vk * t m) * (w_i m).im - Real.cos (vk * t m) * (w_i m).re))) := by
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hr1, hl1]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Second-order cosine minorization inequality: for all $x, x_0 \in \mathbb{R}$,
$$\cos(x) \ge \cos(x_0) - \sin(x_0)(x - x_0) - \frac{1}{2}(x - x_0)^2.$$ -/
theorem cos_ge_quadratic_minorizer (x x0 : ℝ) :
    Real.cos x0 - Real.sin x0 * (x - x0) - (1 / 2 : ℝ) * (x - x0) ^ 2 ≤ Real.cos x := by
  let ψ : ℝ → ℝ := fun s ↦ Real.cos (x0 + s) - Real.cos x0 + Real.sin x0 * s + (1 / 2 : ℝ) * s ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ -Real.sin (x0 + s) + Real.sin x0 + s
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ x0 + r) 1 s := (hasDerivAt_id s).const_add x0
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (x0 + r)) (-Real.sin (x0 + s)) s := by
      have hc : HasDerivAt (fun r : ℝ ↦ Real.cos (x0 + r)) (-Real.sin (x0 + s) * 1) s :=
        (Real.hasDerivAt_cos (x0 + s)).comp s h1
      rwa [mul_one] at hc
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.sin x0 * r) (Real.sin x0) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.sin x0)
    have hid : HasDerivAt (fun r : ℝ ↦ r) 1 s := hasDerivAt_id s
    have hsq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s s := by
      convert (hid.pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    exact ((hcos.sub_const (Real.cos x0)).add hlin).add hsq
  have hψ'_deriv : ∀ s : ℝ, HasDerivAt ψ' (1 - Real.cos (x0 + s)) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ x0 + r) 1 s := (hasDerivAt_id s).const_add x0
    have hsin : HasDerivAt (fun r : ℝ ↦ -Real.sin (x0 + r)) (-Real.cos (x0 + s)) s := by
      have hs : HasDerivAt (fun r : ℝ ↦ -Real.sin (x0 + r)) (-(Real.cos (x0 + s) * 1)) s :=
        ((Real.hasDerivAt_sin (x0 + s)).comp s h1).neg
      rwa [mul_one] at hs
    exact (hsin.add_const (Real.sin x0)).add (hasDerivAt_id s) |>.congr_deriv (by ring)
  have hψ'_mono : Monotone ψ' := by
    refine monotone_of_deriv_nonneg (fun s ↦ (hψ'_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hψ'_deriv s).deriv]
    linarith [Real.cos_le_one (x0 + s)]
  have hψ'_zero : ψ' 0 = 0 := by simp [ψ']
  have hψ_antitone : AntitoneOn ψ (Set.Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ))
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Iic] at hs
    rw [(hψ_deriv s).deriv, ← hψ'_zero]
    exact hψ'_mono (le_of_lt hs)
  have hψ_monotone : MonotoneOn ψ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hψ_deriv s).deriv, ← hψ'_zero]
    exact hψ'_mono (le_of_lt hs)
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  have hψ_nonneg : 0 ≤ ψ (x - x0) := by
    rcases le_total (x - x0) 0 with hle | hge
    · rw [← hψ_zero]
      exact hψ_antitone hle le_rfl hle
    · rw [← hψ_zero]
      exact hψ_monotone le_rfl hge hge
  dsimp [ψ] at hψ_nonneg
  have hx : x0 + (x - x0) = x := by ring
  rw [hx] at hψ_nonneg
  linarith

/-- Symmetric phase matrix $\phi_{mn}$ satisfying $R_{mn} = \|R_{mn}\| e^{j \phi_{mn}}$ and
$\phi_{nm} = -\phi_{mn}$ for all $m, n$ on any Hermitian matrix $\mathbf{R}$. -/
@[expose] noncomputable def hermPhase {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (m n : Fin M) : ℝ :=
  if m < n then Complex.arg (R m n)
  else if n < m then -Complex.arg (R n m)
  else 0

/-- Antisymmetry $\phi_{nm} = -\phi_{mn}$ for all $m, n$. -/
theorem hermPhase_swap {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (m n : Fin M) :
    hermPhase R n m = -hermPhase R m n := by
  dsimp [hermPhase]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right (not_lt.mpr (le_of_lt hlt)), ite_eq_left hlt, ite_eq_left hlt]
  · simp
  · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr (le_of_lt hgt)), ite_eq_left hgt, neg_neg]

/-- Polar representation $R_{mn} = \|R_{mn}\| e^{j \phi_{mn}}$ for every Hermitian matrix
$\mathbf{R}$ with non-negative diagonal entries. -/
theorem hermPhase_polar {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian)
    (hdiag : ∀ m : Fin M, 0 ≤ (R m m).re) (m n : Fin M) :
    R m n = ((‖R m n‖ : ℝ) : ℂ) * Complex.exp (((hermPhase R m n : ℝ) : ℂ) * Complex.I) := by
  dsimp [hermPhase]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_left hlt]
    exact (Complex.norm_mul_exp_arg_mul_I (R m n)).symm
  · rw [ite_eq_right (lt_irrefl m), ite_eq_right (lt_irrefl m), Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one]
    have hself : star (R m m) = R m m := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hR m) m
    have him : (R m m).im = 0 := Complex.conj_eq_iff_im.mp hself
    have hre_eq : R m m = ((R m m).re : ℂ) := Complex.ext rfl him
    rw [hre_eq, Complex.norm_real, Real.norm_of_nonneg (hdiag m)]
  · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), ite_eq_left hgt]
    have hsym : R m n = star (R n m) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hR m) n).symm
    rw [hsym, norm_star, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.star_def]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (R n m)]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, Complex.exp_neg]

/-- Phase-shifted angle $f(\tilde{t}_n, \tilde{t}_m) = v(\tilde{t}_n - \tilde{t}_m) + \phi_{mn}$
(`CL2024_FA.tex:349`). -/
@[expose] noncomputable def minorizerAngle {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) (m n : Fin M) : ℝ :=
  wavenumber lam theta * (tTilde n - tTilde m) + hermPhase (transmitCov w) m n

/-- Negative semidefinite quadratic minorizer matrix
$\mathbf{D} = -v^2 (\mathrm{diag}(\mathbf{r}) - \mathbf{R}_{\mathrm{abs}})$
(`CL2024_FA.tex:340`). -/
@[expose] noncomputable def probingMinorizerMat {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  let v := wavenumber lam theta
  let R := transmitCov w
  Matrix.of fun m n ↦
    -v ^ 2 * ((if m = n then ∑ l : Fin M, ‖R l n‖ else 0) - ‖R m n‖)

/-- Linear minorizer coefficient vector $\mathbf{d} \in \mathbb{R}^M$ (`CL2024_FA.tex:342`). -/
@[expose] noncomputable def probingMinorizerVec {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) : Fin M → ℝ :=
  let v := wavenumber lam theta
  let R := transmitCov w
  fun n ↦
    v * (∑ m : Fin M, ‖R m n‖ * Real.sin (minorizerAngle lam theta w tTilde m n)) -
      v ^ 2 * (∑ m : Fin M, ‖R m n‖ * (tTilde n - tTilde m))

/-- Constant minorizer offset $c \in \mathbb{R}$ (`CL2024_FA.tex:346`). -/
@[expose] noncomputable def probingMinorizerConst {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) : ℝ :=
  let v := wavenumber lam theta
  let R := transmitCov w
  ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ *
    (Real.cos (minorizerAngle lam theta w tTilde m n) +
      v * Real.sin (minorizerAngle lam theta w tTilde m n) * (tTilde n - tTilde m) -
      (1 / 2 : ℝ) * v ^ 2 * (tTilde n - tTilde m) ^ 2)

/-- Concave quadratic minorizer $g(\mathbf{t} \mid \tilde{\mathbf{t}}) =
\mathbf{t}^{\mathrm{T}} \mathbf{D} \mathbf{t} - 2 \mathbf{d}^{\mathrm{T}} \mathbf{t} + c$
(`CL2024_FA.tex:337`). -/
@[expose] noncomputable def probingMinorizer {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde t : Fin M → ℝ) : ℝ :=
  (t ⬝ᵥ (probingMinorizerMat lam theta w *ᵥ t)) -
    2 * (probingMinorizerVec lam theta w tTilde ⬝ᵥ t) +
    probingMinorizerConst lam theta w tTilde

/-- Cosine series expansion of the probing power:
$$P(\mathbf{w}, \mathbf{t}, \theta) = \sum_{m=1}^M \sum_{n=1}^M |R_{mn}|
\cos(v(t_n - t_m) + \phi_{mn}).$$ -/
theorem probingPower_eq_double_sum_cos {M K : ℕ} (lam theta : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    probingPower lam theta t w =
      ∑ m : Fin M, ∑ n : Fin M, ‖transmitCov w m n‖ *
        Real.cos (wavenumber lam theta * (t n - t m) + hermPhase (transmitCov w) m n) := by
  let R := transmitCov w
  have hdiag : ∀ m : Fin M, 0 ≤ (R m m).re := by
    intro m
    dsimp [R]
    rw [transmitCov_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  rw [probingPower_def]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, steeringVec_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hterm :
      star (Complex.exp (Complex.I * ((wavenumber lam theta * t m : ℝ) : ℂ))) *
        (R m n * Complex.exp (Complex.I * ((wavenumber lam theta * t n : ℝ) : ℂ))) =
      ((‖R m n‖ : ℝ) : ℂ) *
        Complex.exp (((wavenumber lam theta * (t n - t m) + hermPhase R m n : ℝ) : ℂ) *
          Complex.I) := by
    dsimp [R]
    conv_lhs => rw [hermPhase_polar (transmitCov_isHermitian w) hdiag m n]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, ← mul_assoc, mul_left_comm (Complex.exp _) ((‖R m n‖ : ℝ) : ℂ), ← Complex.exp_add,
      mul_assoc ((‖R m n‖ : ℝ) : ℂ), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hterm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Double-sum expansion of $g(\mathbf{t} \mid \tilde{\mathbf{t}})$ around $\tilde{\mathbf{t}}$. -/
private theorem probingMinorizer_eq_double_sum {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde t : Fin M → ℝ) :
    probingMinorizer lam theta w tTilde t =
      ∑ m : Fin M, ∑ n : Fin M, ‖transmitCov w m n‖ *
        (Real.cos (minorizerAngle lam theta w tTilde m n) -
          wavenumber lam theta * Real.sin (minorizerAngle lam theta w tTilde m n) *
            ((t n - t m) - (tTilde n - tTilde m)) -
          (1 / 2 : ℝ) * wavenumber lam theta ^ 2 * ((t n - t m) - (tTilde n - tTilde m)) ^ 2) := by
  let v := wavenumber lam theta
  let R := transmitCov w
  have hR_symm : ∀ m n : Fin M, ‖R n m‖ = ‖R m n‖ := by
    intro m n
    have h1 : R n m = star (R m n) := by
      dsimp [R]
      simpa [Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun (transmitCov_isHermitian w) n) m).symm
    rw [h1, norm_star]
  have hf_swap : ∀ m n : Fin M,
      minorizerAngle lam theta w tTilde n m = -minorizerAngle lam theta w tTilde m n := by
    intro m n
    dsimp [minorizerAngle]
    rw [hermPhase_swap]
    ring
  dsimp [probingMinorizer, probingMinorizerMat, probingMinorizerVec, probingMinorizerConst,
    dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hquad_part :
      (∑ m : Fin M, t m * ∑ n : Fin M,
        -v ^ 2 * ((if m = n then ∑ l : Fin M, ‖R l n‖ else 0) - ‖R m n‖) * t n) =
      ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-(1 / 2 : ℝ) * v ^ 2 * (t n - t m) ^ 2) := by
    have hdiag_sum :
        (∑ m : Fin M, t m * ∑ n : Fin M,
          -v ^ 2 * (if m = n then ∑ l : Fin M, ‖R l n‖ else 0) * t n) =
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t n ^ 2) := by
      have hlhs :
          (∑ m : Fin M, t m * ∑ n : Fin M,
            -v ^ 2 * (if m = n then ∑ l : Fin M, ‖R l n‖ else 0) * t n) =
          ∑ n : Fin M, (∑ m : Fin M, ‖R m n‖) * (-v ^ 2 * t n ^ 2) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        have : (∑ m : Fin M, t n * (-v ^ 2 * (if n = m then ∑ l : Fin M, ‖R l m‖ else 0) * t m)) =
            t n * (-v ^ 2 * (∑ l : Fin M, ‖R l n‖) * t n) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_eq_single n]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ n) h
        rw [this]
        ring
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_mul]
    have hoff_sum :
        (∑ m : Fin M, t m * ∑ n : Fin M, -v ^ 2 * (-‖R m n‖) * t n) =
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (v ^ 2 * t m * t n) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hsym_sq :
        (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t n ^ 2)) =
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t m ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hR_symm]
    calc (∑ m : Fin M, t m * ∑ n : Fin M,
            -v ^ 2 * ((if m = n then ∑ l : Fin M, ‖R l n‖ else 0) - ‖R m n‖) * t n)
        = (∑ m : Fin M, t m * ∑ n : Fin M,
            -v ^ 2 * (if m = n then ∑ l : Fin M, ‖R l n‖ else 0) * t n) +
          (∑ m : Fin M, t m * ∑ n : Fin M, -v ^ 2 * (-‖R m n‖) * t n) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t n ^ 2)) +
            (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (v ^ 2 * t m * t n)) := by
            rw [hdiag_sum, hoff_sum]
      _ = ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-(1 / 2 : ℝ) * v ^ 2 * (t n - t m) ^ 2) := by
            have hhalf :
                (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t n ^ 2)) =
                ∑ m : Fin M, ∑ n : Fin M,
                  ‖R m n‖ * (-(1 / 2 : ℝ) * v ^ 2 * t n ^ 2 - (1 / 2 : ℝ) * v ^ 2 * t m ^ 2) := by
              have h2 : 2 * (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t n ^ 2)) =
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t n ^ 2)) +
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t m ^ 2)) := by
                rw [two_mul, hsym_sq]
              have hrhs :
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t n ^ 2)) +
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * t m ^ 2)) =
                  2 * ∑ m : Fin M, ∑ n : Fin M,
                    ‖R m n‖ * (-(1 / 2 : ℝ) * v ^ 2 * t n ^ 2 - (1 / 2 : ℝ) * v ^ 2 * t m ^ 2) := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
              linarith
            rw [hhalf, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hlin_part :
      -2 * (∑ n : Fin M,
        (v * (∑ m : Fin M, ‖R m n‖ * Real.sin (minorizerAngle lam theta w tTilde m n)) -
          v ^ 2 * (∑ m : Fin M, ‖R m n‖ * (tTilde n - tTilde m))) * t n) =
      ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ *
        (-v * Real.sin (minorizerAngle lam theta w tTilde m n) * (t n - t m) +
          v ^ 2 * (tTilde n - tTilde m) * (t n - t m)) := by
    have hswap_sin :
        (∑ m : Fin M, ∑ n : Fin M,
          ‖R m n‖ * (-v * Real.sin (minorizerAngle lam theta w tTilde m n) * (-t m))) =
        ∑ m : Fin M, ∑ n : Fin M,
          ‖R m n‖ * (-v * Real.sin (minorizerAngle lam theta w tTilde m n) * t n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hR_symm, hf_swap, Real.sin_neg]
      ring
    have hswap_lin :
        (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (v ^ 2 * (tTilde n - tTilde m) * (-t m))) =
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (v ^ 2 * (tTilde n - tTilde m) * t n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hR_symm]
      ring
    have hlhs_rearr :
        -2 * (∑ n : Fin M,
          (v * (∑ m : Fin M, ‖R m n‖ * Real.sin (minorizerAngle lam theta w tTilde m n)) -
            v ^ 2 * (∑ m : Fin M, ‖R m n‖ * (tTilde n - tTilde m))) * t n) =
        2 * (∑ m : Fin M, ∑ n : Fin M,
          ‖R m n‖ * (-v * Real.sin (minorizerAngle lam theta w tTilde m n) * t n)) +
        2 * (∑ m : Fin M, ∑ n : Fin M,
          ‖R m n‖ * (v ^ 2 * (tTilde n - tTilde m) * t n)) := by
      have hl :
          -2 * (∑ n : Fin M,
            (v * (∑ m : Fin M, ‖R m n‖ * Real.sin (minorizerAngle lam theta w tTilde m n)) -
              v ^ 2 * (∑ m : Fin M, ‖R m n‖ * (tTilde n - tTilde m))) * t n) =
          ∑ n : Fin M, ∑ m : Fin M,
            (-2 * (v * (‖R m n‖ * Real.sin (minorizerAngle lam theta w tTilde m n)) * t n) +
              2 * (v ^ 2 * (‖R m n‖ * (tTilde n - tTilde m)) * t n)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sub_mul, mul_assoc v, mul_assoc (v ^ 2), Finset.sum_mul, Finset.sum_mul,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      have hr :
          2 * (∑ m : Fin M, ∑ n : Fin M,
            ‖R m n‖ * (-v * Real.sin (minorizerAngle lam theta w tTilde m n) * t n)) +
          2 * (∑ m : Fin M, ∑ n : Fin M,
            ‖R m n‖ * (v ^ 2 * (tTilde n - tTilde m) * t n)) =
          ∑ m : Fin M, ∑ n : Fin M,
            (2 * (‖R m n‖ * (-v * Real.sin (minorizerAngle lam theta w tTilde m n) * t n)) +
              2 * (‖R m n‖ * (v ^ 2 * (tTilde n - tTilde m) * t n))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hl, Finset.sum_comm, hr]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hlhs_rearr, two_mul, two_mul]
    conv_lhs =>
      arg 1
      arg 2
      rw [← hswap_sin]
    conv_lhs =>
      arg 2
      arg 2
      rw [← hswap_lin]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  change (∑ m : Fin M, t m * ∑ n : Fin M,
      -v ^ 2 * ((if m = n then ∑ l : Fin M, ‖R l n‖ else 0) - ‖R m n‖) * t n) -
    2 * (∑ n : Fin M,
      (v * (∑ m : Fin M, ‖R m n‖ * Real.sin (minorizerAngle lam theta w tTilde m n)) -
        v ^ 2 * (∑ m : Fin M, ‖R m n‖ * (tTilde n - tTilde m))) * t n) +
    (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ *
      (Real.cos (minorizerAngle lam theta w tTilde m n) +
        v * Real.sin (minorizerAngle lam theta w tTilde m n) * (tTilde n - tTilde m) -
        (1 / 2 : ℝ) * v ^ 2 * (tTilde n - tTilde m) ^ 2)) =
    ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ *
      (Real.cos (minorizerAngle lam theta w tTilde m n) -
        v * Real.sin (minorizerAngle lam theta w tTilde m n) *
          ((t n - t m) - (tTilde n - tTilde m)) -
        (1 / 2 : ℝ) * v ^ 2 * ((t n - t m) - (tTilde n - tTilde m)) ^ 2)
  rw [hquad_part, sub_eq_add_neg, ← neg_mul, hlin_part, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Global minorization property (`CL2024_FA.tex:337`, `global_lower_bound`):
for all $\mathbf{t}, \tilde{\mathbf{t}} \in \mathbb{R}^M$,
$$P(\mathbf{w}, \mathbf{t}, \theta) \ge g(\mathbf{t} \mid \tilde{\mathbf{t}}).$$ -/
theorem probingPower_ge_probingMinorizer {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde t : Fin M → ℝ) :
    probingMinorizer lam theta w tTilde t ≤ probingPower lam theta t w := by
  rw [probingMinorizer_eq_double_sum, probingPower_eq_double_sum_cos]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hcos := cos_ge_quadratic_minorizer
    (wavenumber lam theta * (t n - t m) + hermPhase (transmitCov w) m n)
    (minorizerAngle lam theta w tTilde m n)
  have hdiff :
      (wavenumber lam theta * (t n - t m) + hermPhase (transmitCov w) m n) -
        minorizerAngle lam theta w tTilde m n =
      wavenumber lam theta * ((t n - t m) - (tTilde n - tTilde m)) := by
    dsimp [minorizerAngle]
    ring
  rw [hdiff] at hcos
  convert hcos using 1
  ring

/-- Tightness of the minorizer at the expansion point $\mathbf{t} = \tilde{\mathbf{t}}$:
$g(\tilde{\mathbf{t}} \mid \tilde{\mathbf{t}}) = P(\mathbf{w}, \tilde{\mathbf{t}}, \theta)$. -/
theorem probingMinorizer_self_eq {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) :
    probingMinorizer lam theta w tTilde tTilde = probingPower lam theta tTilde w := by
  rw [probingMinorizer_eq_double_sum, probingPower_eq_double_sum_cos]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp [minorizerAngle]
  ring_nf

/-- Negative semidefiniteness $\mathbf{D} \preceq 0$ (`CL2024_FA.tex:340`, `363`):
for every $\mathbf{x} \in \mathbb{R}^M$,
$$\mathbf{x}^{\mathrm{T}} \mathbf{D} \mathbf{x} =
-\frac{1}{2} v^2 \sum_{m=1}^M \sum_{n=1}^M |R_{mn}| (x_n - x_m)^2 \le 0.$$ -/
theorem probingMinorizerMat_negSemidef {M K : ℕ} (lam theta : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (x : Fin M → ℝ) :
    x ⬝ᵥ (probingMinorizerMat lam theta w *ᵥ x) ≤ 0 := by
  let v := wavenumber lam theta
  let R := transmitCov w
  have hR_symm : ∀ m n : Fin M, ‖R n m‖ = ‖R m n‖ := by
    intro m n
    have h1 : R n m = star (R m n) := by
      dsimp [R]
      simpa [Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun (transmitCov_isHermitian w) n) m).symm
    rw [h1, norm_star]
  have hquad : x ⬝ᵥ (probingMinorizerMat lam theta w *ᵥ x) =
      -(1 / 2 : ℝ) * v ^ 2 *
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (x n - x m) ^ 2 := by
    dsimp [probingMinorizerMat, dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hdiag_sum :
        (∑ m : Fin M, x m * ∑ n : Fin M,
          -v ^ 2 * (if m = n then ∑ l : Fin M, ‖R l n‖ else 0) * x n) =
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x n ^ 2) := by
      have hlhs :
          (∑ m : Fin M, x m * ∑ n : Fin M,
            -v ^ 2 * (if m = n then ∑ l : Fin M, ‖R l n‖ else 0) * x n) =
          ∑ n : Fin M, (∑ m : Fin M, ‖R m n‖) * (-v ^ 2 * x n ^ 2) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        have : (∑ m : Fin M, x n * (-v ^ 2 * (if n = m then ∑ l : Fin M, ‖R l m‖ else 0) * x m)) =
            x n * (-v ^ 2 * (∑ l : Fin M, ‖R l n‖) * x n) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_eq_single n]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ n) h
        rw [this]
        ring
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_mul]
    have hoff_sum :
        (∑ m : Fin M, x m * ∑ n : Fin M, -v ^ 2 * (-‖R m n‖) * x n) =
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (v ^ 2 * x m * x n) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hsym_sq :
        (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x n ^ 2)) =
        ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x m ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hR_symm]
    calc (∑ m : Fin M, x m * ∑ n : Fin M,
            -v ^ 2 * ((if m = n then ∑ l : Fin M, ‖R l n‖ else 0) - ‖R m n‖) * x n)
        = (∑ m : Fin M, x m * ∑ n : Fin M,
            -v ^ 2 * (if m = n then ∑ l : Fin M, ‖R l n‖ else 0) * x n) +
          (∑ m : Fin M, x m * ∑ n : Fin M, -v ^ 2 * (-‖R m n‖) * x n) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x n ^ 2)) +
            (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (v ^ 2 * x m * x n)) := by
            rw [hdiag_sum, hoff_sum]
      _ = -(1 / 2 : ℝ) * v ^ 2 *
            ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (x n - x m) ^ 2 := by
            have hhalf :
                (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x n ^ 2)) =
                ∑ m : Fin M, ∑ n : Fin M,
                  ‖R m n‖ * (-(1 / 2 : ℝ) * v ^ 2 * x n ^ 2 - (1 / 2 : ℝ) * v ^ 2 * x m ^ 2) := by
              have h2 : 2 * (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x n ^ 2)) =
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x n ^ 2)) +
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x m ^ 2)) := by
                rw [two_mul, hsym_sq]
              have hrhs :
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x n ^ 2)) +
                  (∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (-v ^ 2 * x m ^ 2)) =
                  2 * ∑ m : Fin M, ∑ n : Fin M,
                    ‖R m n‖ * (-(1 / 2 : ℝ) * v ^ 2 * x n ^ 2 - (1 / 2 : ℝ) * v ^ 2 * x m ^ 2) := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
              linarith
            rw [hhalf, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hquad]
  have hsum_nonneg : 0 ≤ ∑ m : Fin M, ∑ n : Fin M, ‖R m n‖ * (x n - x m) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (norm_nonneg _) (sq_nonneg _)
  nlinarith [sq_nonneg v]

/-- Surrogate quadratic probing constraint set
$\mathcal{C}_q = \{ \mathbf{t} \in \mathbb{R}^M : g(\mathbf{t} \mid \tilde{\mathbf{t}}) \ge P_t \}$
(`CL2024_FA.tex:361`). -/
@[expose] noncomputable def surrogateProbingSet {M K : ℕ} (lam theta P_t : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) : Set (Fin M → ℝ) :=
  { t | P_t ≤ probingMinorizer lam theta w tTilde t }

/-- Inner-approximation property: every point feasible for the surrogate constraint
$\mathcal{C}_q$ satisfies the original non-convex probing constraint
$P(\mathbf{w}, \mathbf{t}, \theta) \ge P_t$. -/
theorem surrogateProbingSet_subset_probingSet {M K : ℕ} (lam theta P_t : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) :
    surrogateProbingSet lam theta P_t w tTilde ⊆
      { t | w ∈ probingSet lam theta P_t t } := by
  intro t ht
  exact le_trans ht (probingPower_ge_probingMinorizer lam theta w tTilde t)

/-- Convexity of the surrogate QCQP feasible set
$\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$
(`CL2024_FA.tex:358-363`, `convex_x`). -/
theorem convex_qcqpFeasibleSet {M K : ℕ} (lam theta P_t D D0 : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) :
    Convex ℝ (surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0) := by
  refine Convex.inter ?_ (convex_apvFeasibleSet D D0)
  intro x hx y hy a b ha hb hab
  change P_t ≤ probingMinorizer lam theta w tTilde x at hx
  change P_t ≤ probingMinorizer lam theta w tTilde y at hy
  change P_t ≤ probingMinorizer lam theta w tTilde (a • x + b • y)
  let Dmat := probingMinorizerMat lam theta w
  let dvec := probingMinorizerVec lam theta w tTilde
  let c0 := probingMinorizerConst lam theta w tTilde
  have hD_symm : ∀ m n : Fin M, Dmat m n = Dmat n m := by
    intro m n
    dsimp [Dmat, probingMinorizerMat, Matrix.of_apply]
    have hR : ‖transmitCov w m n‖ = ‖transmitCov w n m‖ := by
      have h1 : transmitCov w m n = star (transmitCov w n m) := by
        simpa [Matrix.conjTranspose_apply] using
          (congr_fun (congr_fun (transmitCov_isHermitian w) m) n).symm
      rw [h1, norm_star]
    by_cases hmn : m = n
    · subst hmn; rfl
    · rw [ite_eq_right (fun h ↦ absurd h hmn),
        ite_eq_right (fun h ↦ absurd h (Ne.symm hmn)), hR]
  have hquad_conc :
      a * (x ⬝ᵥ (Dmat *ᵥ x)) + b * (y ⬝ᵥ (Dmat *ᵥ y)) ≤
        (a • x + b • y) ⬝ᵥ (Dmat *ᵥ (a • x + b • y)) := by
    have hdiff_id :
        (a • x + b • y) ⬝ᵥ (Dmat *ᵥ (a • x + b • y)) -
          (a * (x ⬝ᵥ (Dmat *ᵥ x)) + b * (y ⬝ᵥ (Dmat *ᵥ y))) =
        -(a * b) * ((x - y) ⬝ᵥ (Dmat *ᵥ (x - y))) := by
      have hcross : y ⬝ᵥ (Dmat *ᵥ x) = x ⬝ᵥ (Dmat *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hD_symm]
        ring
      have h1 : (a • x + b • y) ⬝ᵥ (Dmat *ᵥ (a • x + b • y)) =
          a ^ 2 * (x ⬝ᵥ (Dmat *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (Dmat *ᵥ y)) +
            b ^ 2 * (y ⬝ᵥ (Dmat *ᵥ y)) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
        ring
      have h2 : (x - y) ⬝ᵥ (Dmat *ᵥ (x - y)) =
          (x ⬝ᵥ (Dmat *ᵥ x)) - 2 * (x ⬝ᵥ (Dmat *ᵥ y)) + (y ⬝ᵥ (Dmat *ᵥ y)) := by
        simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]
        ring
      rw [h1, h2]
      calc a ^ 2 * (x ⬝ᵥ (Dmat *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (Dmat *ᵥ y)) +
            b ^ 2 * (y ⬝ᵥ (Dmat *ᵥ y)) -
            (a * (x ⬝ᵥ (Dmat *ᵥ x)) + b * (y ⬝ᵥ (Dmat *ᵥ y)))
          = a ^ 2 * (x ⬝ᵥ (Dmat *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (Dmat *ᵥ y)) +
              b ^ 2 * (y ⬝ᵥ (Dmat *ᵥ y)) -
              (a + b) * (a * (x ⬝ᵥ (Dmat *ᵥ x)) + b * (y ⬝ᵥ (Dmat *ᵥ y))) := by
              rw [hab, one_mul]
        _ = -(a * b) * ((x ⬝ᵥ (Dmat *ᵥ x)) - 2 * (x ⬝ᵥ (Dmat *ᵥ y)) +
              (y ⬝ᵥ (Dmat *ᵥ y))) := by ring
    have hneg := probingMinorizerMat_negSemidef lam theta w (x - y)
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith
  have hlin_eq : dvec ⬝ᵥ (a • x + b • y) = a * (dvec ⬝ᵥ x) + b * (dvec ⬝ᵥ y) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  dsimp [probingMinorizer]
  change P_t ≤ (x ⬝ᵥ (Dmat *ᵥ x)) - 2 * (dvec ⬝ᵥ x) + c0 at hx
  change P_t ≤ (y ⬝ᵥ (Dmat *ᵥ y)) - 2 * (dvec ⬝ᵥ y) + c0 at hy
  change P_t ≤ ((a • x + b • y) ⬝ᵥ (Dmat *ᵥ (a • x + b • y))) -
    2 * (dvec ⬝ᵥ (a • x + b • y)) + c0
  rw [hlin_eq]
  have hcomb : P_t = a * P_t + b * P_t := by
    calc P_t = (a + b) * P_t := by rw [hab, one_mul]
      _ = a * P_t + b * P_t := by ring
  have hxa : a * P_t ≤ a * ((x ⬝ᵥ (Dmat *ᵥ x)) - 2 * (dvec ⬝ᵥ x) + c0) :=
    mul_le_mul_of_nonneg_left hx ha
  have hyb : b * P_t ≤ b * ((y ⬝ᵥ (Dmat *ᵥ y)) - 2 * (dvec ⬝ᵥ y) + c0) :=
    mul_le_mul_of_nonneg_left hy hb
  have hc0 : a * c0 + b * c0 = c0 := by
    calc a * c0 + b * c0 = (a + b) * c0 := by ring
      _ = c0 := by rw [hab, one_mul]
  linarith

/-! ### Exact WMMSE gradient with respect to $\mathbf{t}$ and EPG projection step -/

/-- Imaginary trigonometric form
$\tilde{h}_{k,k}(\mathbf{t}) = \mathscr{I}\{\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta_k)
\mathbf{w}_k\} = \mathbf{g}_k^{\mathrm{T}} \mathbf{b}_k - \mathbf{q}_k^{\mathrm{T}}
\mathbf{a}_k$. -/
@[expose] noncomputable def imagTrigH {M : ℕ} (lam theta_k : ℝ)
    (w_k : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) : ℝ :=
  let vk := wavenumber lam theta_k
  let g := steeringCosVec vk t
  let q := steeringSinVec vk t
  (g ⬝ᵥ fun m ↦ (w_k m).im) - (q ⬝ᵥ fun m ↦ (w_k m).re)

/-- Identity $\mathscr{I}\{\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta_k) \mathbf{w}_k\} =
\tilde{h}_{k,k}(\mathbf{t})$. -/
theorem im_inner_steeringVec_eq_imagTrigH {M : ℕ} (lam theta_k : ℝ)
    (w_k : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) :
    (inner ℂ (steeringVec lam theta_k t) w_k).im = imagTrigH lam theta_k w_k t :=
  inner_steeringVec_im lam theta_k w_k t

/-- Exact $m$-th coordinate derivative of $\tilde{h}_{k,k}(\mathbf{t})$:
$\frac{\partial \tilde{h}_{k,k}}{\partial t_m} = -v_k (g_{m,k} a_{k,m} + q_{m,k} b_{k,m})$. -/
theorem hasDerivAt_imagTrigH_coord {M : ℕ} (lam theta_k : ℝ)
    (w_k : EuclideanSpace ℂ (Fin M)) (t : Fin M → ℝ) (m : Fin M) :
    let vk := wavenumber lam theta_k
    HasDerivAt (fun s : ℝ ↦ imagTrigH lam theta_k w_k (Function.update t m s))
      (-vk * (Real.cos (vk * t m) * (w_k m).re + Real.sin (vk * t m) * (w_k m).im))
      (t m) := by
  intro vk
  have h_isolate : (fun s : ℝ ↦ imagTrigH lam theta_k w_k (Function.update t m s)) =
      fun s : ℝ ↦
        (Real.cos (vk * s) * (w_k m).im + Real.sin (vk * s) * (-(w_k m).re)) +
          ∑ n ∈ Finset.univ.erase m,
            (Real.cos (vk * t n) * (w_k n).im - Real.sin (vk * t n) * (w_k n).re) := by
    ext s
    dsimp [imagTrigH, steeringCosVec, steeringSinVec, dotProduct]
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self, mul_neg, ← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hn)]
  rw [h_isolate]
  convert hasDerivAt_cos_sin_lin vk (w_k m).im (-(w_k m).re) _ (t m) using 1
  ring

/-- The $\mathbf{t}$-dependent part of the WMMSE objective $\mathcal{F}(\mathbf{w}, \mathbf{t},
\mathbf{u}, \boldsymbol{\rho})$ under LoS channels
$\mathbf{h}_k(\mathbf{t}) = \delta_k \mathbf{a}(\mathbf{t}, \theta_k)$:
$$\mathcal{F}_{\mathbf{t}}(\mathbf{t}) = \sum_{k=1}^K \left[ \rho_k |u_k|^2 |\delta_k|^2
\sum_{i=1}^K f_{k,i}(\mathbf{t}) - 2 \rho_k \mathscr{R}\{u_k^* \delta_k^*
\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta_k) \mathbf{w}_k\} \right].$$ -/
@[expose] noncomputable def wmmseQuadPart {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (t : Fin M → ℝ) : ℝ :=
  ∑ k : Fin K,
    (rho k * Complex.normSq (u k) * Complex.normSq (delta k) *
        (∑ i : Fin K, realTrigF lam (thetaU k) (w i) t) -
      2 * (rho k * (star (u k) * star (delta k) *
        inner ℂ (steeringVec lam (thetaU k) t) (w k)).re))

/-- Definitional equation for `wmmseQuadPart`. -/
theorem wmmseQuadPart_def {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (t : Fin M → ℝ) :
    wmmseQuadPart lam thetaU delta w u rho t =
      ∑ k : Fin K,
        (rho k * Complex.normSq (u k) * Complex.normSq (delta k) *
            (∑ i : Fin K, realTrigF lam (thetaU k) (w i) t) -
          2 * (rho k * (star (u k) * star (delta k) *
            inner ℂ (steeringVec lam (thetaU k) t) (w k)).re)) := rfl

/-- Exact $m$-th coordinate gradient of $\mathcal{F}_{\mathbf{t}}(\mathbf{t})$
(`CL2024_FA.tex:314-320`, generalized to arbitrary complex $\delta_k, u_k$). -/
@[expose] noncomputable def epgGradWmmse {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (t : Fin M → ℝ) (m : Fin M) : ℝ :=
  ∑ k : Fin K,
    let vk := wavenumber lam (thetaU k)
    let g := steeringCosVec vk t
    let q := steeringSinVec vk t
    let df_sum := ∑ i : Fin K,
      let C := beamRealSymMat (w i)
      let D := beamRealSkewMat (w i)
      2 * vk * (g m * ((C *ᵥ q) m - (D *ᵥ g) m) - q m * ((C *ᵥ g) m + (D *ᵥ q) m))
    let dh_re := vk * (Real.cos (vk * t m) * (w k m).im - Real.sin (vk * t m) * (w k m).re)
    let dh_im := -vk * (Real.cos (vk * t m) * (w k m).re + Real.sin (vk * t m) * (w k m).im)
    let alpha := star (u k) * star (delta k)
    rho k * Complex.normSq (u k) * Complex.normSq (delta k) * df_sum -
      2 * rho k * alpha.re * dh_re + 2 * rho k * alpha.im * dh_im

/-- Definitional equation for `epgGradWmmse`. -/
theorem epgGradWmmse_def {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (t : Fin M → ℝ) (m : Fin M) :
    epgGradWmmse lam thetaU delta w u rho t m =
      ∑ k : Fin K,
        let vk := wavenumber lam (thetaU k)
        let g := steeringCosVec vk t
        let q := steeringSinVec vk t
        let df_sum := ∑ i : Fin K,
          let C := beamRealSymMat (w i)
          let D := beamRealSkewMat (w i)
          2 * vk * (g m * ((C *ᵥ q) m - (D *ᵥ g) m) - q m * ((C *ᵥ g) m + (D *ᵥ q) m))
        let dh_re := vk * (Real.cos (vk * t m) * (w k m).im - Real.sin (vk * t m) * (w k m).re)
        let dh_im := -vk * (Real.cos (vk * t m) * (w k m).re + Real.sin (vk * t m) * (w k m).im)
        let alpha := star (u k) * star (delta k)
        rho k * Complex.normSq (u k) * Complex.normSq (delta k) * df_sum -
          2 * rho k * alpha.re * dh_re + 2 * rho k * alpha.im * dh_im := rfl

/-- Exact $m$-th coordinate partial derivative $\frac{\partial \mathcal{F}_{\mathbf{t}}}
{\partial t_m}(\mathbf{t})$ (`CL2024_FA.tex:314-320`). -/
theorem hasDerivAt_wmmseQuadPart_coord {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (t : Fin M → ℝ) (m : Fin M) :
    HasDerivAt (fun s : ℝ ↦ wmmseQuadPart lam thetaU delta w u rho (Function.update t m s))
      (epgGradWmmse lam thetaU delta w u rho t m) (t m) := by
  dsimp [wmmseQuadPart, epgGradWmmse]
  rw [← Finset.sum_fn]
  refine HasDerivAt.sum fun k _ ↦ ?_
  have hsum_f :
      HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin K, realTrigF lam (thetaU k) (w i) (Function.update t m s))
        (∑ i : Fin K,
          let vk := wavenumber lam (thetaU k)
          let g := steeringCosVec vk t
          let q := steeringSinVec vk t
          let C := beamRealSymMat (w i)
          let D := beamRealSkewMat (w i)
          2 * vk * (g m * ((C *ᵥ q) m - (D *ᵥ g) m) - q m * ((C *ᵥ g) m + (D *ᵥ q) m)))
        (t m) := by
    rw [← Finset.sum_fn]
    exact HasDerivAt.sum fun i _ ↦ hasDerivAt_realTrigF_coord lam (thetaU k) (w i) t m
  have hterm1 := hsum_f.const_mul (rho k * Complex.normSq (u k) * Complex.normSq (delta k))
  have hlin_decomp : ∀ s : ℝ,
      2 * (rho k * ((starRingEnd ℂ) (u k) * (starRingEnd ℂ) (delta k) *
        inner ℂ (steeringVec lam (thetaU k) (Function.update t m s)) (w k)).re) =
      2 * rho k * ((starRingEnd ℂ) (u k) * (starRingEnd ℂ) (delta k)).re *
        realTrigH lam (thetaU k) (w k) (Function.update t m s) -
      2 * rho k * ((starRingEnd ℂ) (u k) * (starRingEnd ℂ) (delta k)).im *
        imagTrigH lam (thetaU k) (w k) (Function.update t m s) := by
    intro s
    rw [Complex.mul_re, re_inner_steeringVec_eq_realTrigH, im_inner_steeringVec_eq_imagTrigH]
    ring
  simp_rw [hlin_decomp]
  have hh_re := (hasDerivAt_realTrigH_coord lam (thetaU k) (w k) t m).const_mul
    (2 * rho k * ((starRingEnd ℂ) (u k) * (starRingEnd ℂ) (delta k)).re)
  have hh_im := (hasDerivAt_imagTrigH_coord lam (thetaU k) (w k) t m).const_mul
    (2 * rho k * ((starRingEnd ℂ) (u k) * (starRingEnd ℂ) (delta k)).im)
  convert hterm1.sub (hh_re.sub hh_im) using 1
  ring

/-- When $\mathscr{I}\{u_k^* \delta_k^*\} = 0$ for all $k$ (e.g. real channel gains and aligned
or real equalizer weights), the imaginary term vanishes and $\frac{\partial \mathcal{F}}
{\partial t_m}$ reduces directly to `CL2024_FA.tex:317-318`. -/
theorem epgGradWmmse_eq_of_im_eq_zero {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ)
    (him : ∀ k : Fin K, (star (u k) * star (delta k)).im = 0)
    (t : Fin M → ℝ) (m : Fin M) :
    epgGradWmmse lam thetaU delta w u rho t m =
      ∑ k : Fin K,
        let vk := wavenumber lam (thetaU k)
        let g := steeringCosVec vk t
        let q := steeringSinVec vk t
        let df_sum := ∑ i : Fin K,
          let C := beamRealSymMat (w i)
          let D := beamRealSkewMat (w i)
          2 * vk * (g m * ((C *ᵥ q) m - (D *ᵥ g) m) - q m * ((C *ᵥ g) m + (D *ᵥ q) m))
        let dh_re := vk * (Real.cos (vk * t m) * (w k m).im - Real.sin (vk * t m) * (w k m).re)
        rho k * Complex.normSq (u k) * Complex.normSq (delta k) * df_sum -
          2 * (rho k * (star (u k) * star (delta k)).re) * dh_re := by
  dsimp [epgGradWmmse]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := him k
  change rho k * Complex.normSq (u k) * Complex.normSq (delta k) * _ -
      2 * rho k * (star (u k) * star (delta k)).re * _ +
      2 * rho k * (star (u k) * star (delta k)).im * _ =
    rho k * Complex.normSq (u k) * Complex.normSq (delta k) * _ -
      2 * (rho k * (star (u k) * star (delta k)).re) * _
  rw [hk]
  ring

/-- Closedness of the QCQP feasible set
$\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$ in
`EuclideanSpace ℝ (Fin M)`. -/
theorem isClosed_qcqpFeasibleSet {M K : ℕ} (lam theta P_t D D0 : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde : Fin M → ℝ) :
    IsClosed { t : EuclideanSpace ℝ (Fin M) |
      (t : Fin M → ℝ) ∈ surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0 } := by
  have h_cq : IsClosed { t : EuclideanSpace ℝ (Fin M) |
      P_t ≤ probingMinorizer lam theta w tTilde (t : Fin M → ℝ) } := by
    refine isClosed_le continuous_const ?_
    dsimp [probingMinorizer, dotProduct, Matrix.mulVec]
    fun_prop
  have h_fr : IsClosed { t : EuclideanSpace ℝ (Fin M) |
      (t : Fin M → ℝ) ∈ apvRangeSet D } := by
    have heq : { t : EuclideanSpace ℝ (Fin M) | (t : Fin M → ℝ) ∈ apvRangeSet D } =
        ⋂ m : Fin M, ({ t : EuclideanSpace ℝ (Fin M) | 0 ≤ t m } ∩
          { t : EuclideanSpace ℝ (Fin M) | t m ≤ D }) := by
      ext t; simp only [Set.mem_ofPred_eq, mem_apvRangeSet_iff, Set.mem_iInter, Set.mem_inter_iff]
    rw [heq]
    refine isClosed_iInter fun m ↦ IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  have h_ac : IsClosed { t : EuclideanSpace ℝ (Fin M) |
      (t : Fin M → ℝ) ∈ apvSpacingSet D0 } := by
    have heq : { t : EuclideanSpace ℝ (Fin M) | (t : Fin M → ℝ) ∈ apvSpacingSet D0 } =
        ⋂ m : Fin M, ⋂ hm : 0 < (m : ℕ),
          { t : EuclideanSpace ℝ (Fin M) | D0 ≤ t m - t ⟨(m : ℕ) - 1, by omega⟩ } := by
      ext t; simp only [Set.mem_ofPred_eq, mem_apvSpacingSet_iff, Set.mem_iInter]
    rw [heq]
    refine isClosed_iInter fun m ↦ isClosed_iInter fun hm ↦ ?_
    exact isClosed_le continuous_const (by fun_prop)
  have h_inter : { t : EuclideanSpace ℝ (Fin M) |
      (t : Fin M → ℝ) ∈ surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0 } =
      { t : EuclideanSpace ℝ (Fin M) |
        P_t ≤ probingMinorizer lam theta w tTilde (t : Fin M → ℝ) } ∩
      ({ t : EuclideanSpace ℝ (Fin M) | (t : Fin M → ℝ) ∈ apvRangeSet D } ∩
        { t : EuclideanSpace ℝ (Fin M) | (t : Fin M → ℝ) ∈ apvSpacingSet D0 }) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, surrogateProbingSet, mem_apvFeasibleSet_iff]
  rw [h_inter]
  exact h_cq.inter (h_fr.inter h_ac)

/-- Euclidean projection $\Pi_{\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap
\mathcal{C}_{\mathsf{AC}}}(\boldsymbol{\kappa})$ onto the closed convex QCQP feasible set
(`CL2024_FA.tex:289`, `351-363`). -/
@[expose] noncomputable def projQcqpFeasibleSet {M K : ℕ} (lam theta P_t D D0 : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde kappa : Fin M → ℝ) : Fin M → ℝ := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin M)) :=
    { t | (t : Fin M → ℝ) ∈ surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0 }
  let uE : EuclideanSpace ℝ (Fin M) := (WithLp.equiv 2 (Fin M → ℝ)).symm kappa
  exact if hne : S.Nonempty then
    ((Classical.choose (exists_norm_eq_iInf_of_complete_convex hne
      (isClosed_qcqpFeasibleSet lam theta P_t D D0 w tTilde).isComplete
      (by
        intro x hx y hy a b ha hb hab
        exact convex_qcqpFeasibleSet lam theta P_t D D0 w tTilde hx hy ha hb hab) uE) :
      EuclideanSpace ℝ (Fin M)) : Fin M → ℝ)
  else tTilde

/-- Feasibility and Euclidean best-approximation optimality of `projQcqpFeasibleSet` whenever
$\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$ is non-empty. -/
theorem projQcqpFeasibleSet_spec {M K : ℕ} (lam theta P_t D D0 : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (tTilde kappa : Fin M → ℝ)
    (hne : (surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0).Nonempty) :
    projQcqpFeasibleSet lam theta P_t D D0 w tTilde kappa ∈
        surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0 ∧
      ∀ y ∈ surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0,
        ∑ m : Fin M, (kappa m - projQcqpFeasibleSet lam theta P_t D D0 w tTilde kappa m) ^ 2 ≤
          ∑ m : Fin M, (kappa m - y m) ^ 2 := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin M)) :=
    { t | (t : Fin M → ℝ) ∈ surrogateProbingSet lam theta P_t w tTilde ∩ apvFeasibleSet D D0 }
  have hSne : S.Nonempty := by
    obtain ⟨t0, ht0⟩ := hne
    exact ⟨(WithLp.equiv 2 (Fin M → ℝ)).symm t0, ht0⟩
  let uE : EuclideanSpace ℝ (Fin M) := (WithLp.equiv 2 (Fin M → ℝ)).symm kappa
  have hEx := exists_norm_eq_iInf_of_complete_convex hSne
    (isClosed_qcqpFeasibleSet lam theta P_t D D0 w tTilde).isComplete
    (fun x hx y hy a b ha hb hab ↦
      convex_qcqpFeasibleSet lam theta P_t D D0 w tTilde hx hy ha hb hab) uE
  have hspec := Classical.choose_spec hEx
  have hproj_eq : projQcqpFeasibleSet lam theta P_t D D0 w tTilde kappa =
      ((Classical.choose hEx : EuclideanSpace ℝ (Fin M)) : Fin M → ℝ) := by
    dsimp [projQcqpFeasibleSet]
    exact dite_eq_left hSne
  rw [hproj_eq]
  refine ⟨hspec.1, fun y hy ↦ ?_⟩
  let yE : EuclideanSpace ℝ (Fin M) := (WithLp.equiv 2 (Fin M → ℝ)).symm y
  have hyS : yE ∈ S := hy
  let vE : EuclideanSpace ℝ (Fin M) := Classical.choose hEx
  have hbdd : BddBelow (Set.range fun z : S ↦ ‖uE - (z : EuclideanSpace ℝ (Fin M))‖) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
  have hv_le : ‖uE - vE‖ ≤ ‖uE - yE‖ := by
    rw [hspec.2]
    exact ciInf_le hbdd ⟨yE, hyS⟩
  have hsq : ‖uE - vE‖ ^ 2 ≤ ‖uE - yE‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv_le 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hsq
  exact hsq

/-- One iteration of the Extrapolated Projected Gradient (EPG) update for APV optimization
(`CL2024_FA.tex:289-290`, `gradient_method`):
$$\mathbf{t}^{i+1} = \Pi_{\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap
\mathcal{C}_{\mathsf{AC}}}\left(\mathbf{z}^i - \eta \nabla_{\mathbf{t}}
\mathcal{F}(\mathbf{z}^i)\right), \qquad
\mathbf{z}^{i+1} = \mathbf{t}^{i+1} + \zeta_{i+1}(\mathbf{t}^{i+1} - \mathbf{t}^i).$$ -/
@[expose] noncomputable def epgStep {M K : ℕ} (lam theta P_t D D0 : ℝ)
    (thetaU : Fin K → ℝ) (delta : Fin K → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ)
    (eta : ℝ) (i : ℕ) (tCurr zCurr : Fin M → ℝ) : (Fin M → ℝ) × (Fin M → ℝ) :=
  let grad : Fin M → ℝ := epgGradWmmse lam thetaU delta w u rho zCurr
  let kappa : Fin M → ℝ := fun m ↦ zCurr m - eta * grad m
  let tNext : Fin M → ℝ := projQcqpFeasibleSet lam theta P_t D D0 w tCurr kappa
  let zeta := epgZeta i
  let zNext : Fin M → ℝ := fun m ↦ tNext m + zeta * (tNext m - tCurr m)
  (tNext, zNext)

/-- Any primal-feasible pair $(\mathbf{w}, \mathbf{t})$ satisfying
$\mathbf{w} \in \mathcal{C}_t$ and $\mathbf{t} \in \mathcal{C}_{\mathsf{FR}} \cap
\mathcal{C}_{\mathsf{AC}}$ witnesses non-emptiness of the QCQP surrogate feasible set
$\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$
anchored at $\tilde{\mathbf{t}} = \mathbf{t}$. -/
theorem qcqpFeasibleSet_nonempty_of_feasible {M K : ℕ} {lam theta P_t D D0 : ℝ}
    {w : Fin K → EuclideanSpace ℂ (Fin M)} {t : Fin M → ℝ}
    (hprobe : w ∈ probingSet lam theta P_t t) (hapv : t ∈ apvFeasibleSet D D0) :
    (surrogateProbingSet lam theta P_t w t ∩ apvFeasibleSet D D0).Nonempty := by
  refine ⟨t, ?_, hapv⟩
  dsimp [surrogateProbingSet]
  rw [probingMinorizer_self_eq]
  exact hprobe

/-- Feasibility preservation of the EPG update (`CL2024_FA.tex:289`, `352-361`):
whenever $(\mathbf{w}, \mathbf{t}^i)$ is feasible ($\mathbf{w} \in \mathcal{C}_{t^i}$ and
$\mathbf{t}^i \in \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$), the projected
iterate $\mathbf{t}^{i+1} = (\mathrm{epgStep} \dots).1$ belongs to
$\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$ and hence
satisfies both $\mathbf{t}^{i+1} \in \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$
and the original non-convex probing constraint $\mathbf{w} \in \mathcal{C}_{t^{i+1}}$. -/
theorem epgStep_fst_mem {M K : ℕ} (lam theta P_t D D0 : ℝ)
    (thetaU : Fin K → ℝ) (delta : Fin K → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ)
    (eta : ℝ) (i : ℕ) {tCurr : Fin M → ℝ} (zCurr : Fin M → ℝ)
    (hprobe : w ∈ probingSet lam theta P_t tCurr) (hapv : tCurr ∈ apvFeasibleSet D D0) :
    let tNext := (epgStep lam theta P_t D D0 thetaU delta w u rho eta i tCurr zCurr).1
    tNext ∈ surrogateProbingSet lam theta P_t w tCurr ∩ apvFeasibleSet D D0 ∧
      w ∈ probingSet lam theta P_t tNext := by
  intro tNext
  have hne := qcqpFeasibleSet_nonempty_of_feasible hprobe hapv
  have hspec := (projQcqpFeasibleSet_spec lam theta P_t D D0 w tCurr
    (fun m ↦ zCurr m - eta * epgGradWmmse lam thetaU delta w u rho zCurr m) hne).1
  refine ⟨hspec, ?_⟩
  exact surrogateProbingSet_subset_probingSet lam theta P_t w tCurr hspec.1

/-- Euclidean projection optimality of `(epgStep ...).1` onto the convex QCQP feasible set
$\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$. -/
theorem epgStep_fst_isBestApprox {M K : ℕ} (lam theta P_t D D0 : ℝ)
    (thetaU : Fin K → ℝ) (delta : Fin K → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ)
    (eta : ℝ) (i : ℕ) {tCurr : Fin M → ℝ} (zCurr : Fin M → ℝ)
    (hprobe : w ∈ probingSet lam theta P_t tCurr) (hapv : tCurr ∈ apvFeasibleSet D D0)
    {y : Fin M → ℝ}
    (hy : y ∈ surrogateProbingSet lam theta P_t w tCurr ∩ apvFeasibleSet D D0) :
    let kappa : Fin M → ℝ := fun m ↦ zCurr m - eta * epgGradWmmse lam thetaU delta w u rho zCurr m
    let tNext := (epgStep lam theta P_t D D0 thetaU delta w u rho eta i tCurr zCurr).1
    ∑ m : Fin M, (kappa m - tNext m) ^ 2 ≤ ∑ m : Fin M, (kappa m - y m) ^ 2 := by
  have hne := qcqpFeasibleSet_nonempty_of_feasible hprobe hapv
  exact (projQcqpFeasibleSet_spec lam theta P_t D D0 w tCurr _ hne).2 y hy

end Papers.arxiv_2405_06516
