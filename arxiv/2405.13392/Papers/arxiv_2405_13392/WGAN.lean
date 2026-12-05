module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v1), https://arxiv.org/abs/2405.13392v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.Stiefel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthogonal Wasserstein GAN Models, Smooth Non-Linearities, and Stiefel Geometry

Formalizes Section 4 (`sec:wgans`, lines 901–1048) and Appendix M (`sec:gandiscdetail`,
lines 2952–3055) of `arXiv:2405.13392v1`:
* Smooth non-linearities (`smoothAbs`, `smoothReLU`, `smoothModulus`), `C^∞` regularity (`ε ≠ 0`),
  1st/2nd derivatives, `1`-Lipschitz bounds, and Appendix M.2 erratum counterexample + repair.
* Stiefel matrix-frame bridge (`stiefelRowMatrix`), Bessel contraction (`stiefelInnerFeature`),
  Manton's canonical metric (`stiefelCanonicalMetric`, eq. 20), and polar retraction bridge.
* Gaussian orthogonal WGAN discriminator and objective (`gaussianWGANDisc`,
  `empiricalGaussianWGANObj`, `gaussianWGANObj`), joint `C^∞` / `C^2` regularity, and `d=5, p=4`
  example (`gaussianWGAN_d5_p4_example`).
* Hybrid Scattering CNN (`conv2dLin`, `scatteringWGANDisc`, `smoothSecondOrderScattering`),
  overlap-bounded `1`-Lipschitz convolution, MNIST example, and WGAN `angle` (`wganAngle`).

## Source correspondence
* `sec:wgans` (lines 901–1048), `app:nonlin` (2952–2973), `app:DCGANdisc` (2991–3045),
  Appendix M.4 (3047–3054).

## Formalization Notes
* `app:nonlin` (line 2967, `arXiv:2405.13392v1`): `σ''(a) = ε² / (a² + ε²)^{3/2}` without the
  spurious factor `2` in the denominator (`smoothAbs_paper_secondDeriv_counterexample`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Matrix Metric Real
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. Smooth Non-Linearities and Appendix M.2 Counterexample -/

section SmoothNonlinearities

/-- Smooth approximation `σ(a) = √(a² + ε²)` of the absolute value (`app:nonlin`). -/
def smoothAbs (ε a : ℝ) : ℝ := Real.sqrt (a ^ 2 + ε ^ 2)

theorem smoothAbs_def (ε a : ℝ) : smoothAbs ε a = Real.sqrt (a ^ 2 + ε ^ 2) := rfl

private lemma sq_add_sq_pos {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) : 0 < a ^ 2 + ε ^ 2 := by positivity

/-- For `ε ≠ 0`, `smoothAbs ε a > 0` everywhere. -/
theorem smoothAbs_pos {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) : 0 < smoothAbs ε a :=
  Real.sqrt_pos.mpr (sq_add_sq_pos hε a)

/-- For `ε ≠ 0`, `smoothAbs ε` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothAbs {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (smoothAbs ε) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun a ↦ (sq_add_sq_pos hε a).ne'

/-- First derivative relation `HasDerivAt` for `smoothAbs ε` when `ε ≠ 0`. -/
theorem hasDerivAt_smoothAbs {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    HasDerivAt (smoothAbs ε) (a / Real.sqrt (a ^ 2 + ε ^ 2)) a := by
  refine (((hasDerivAt_pow 2 a).add_const (ε ^ 2)).sqrt
    (sq_add_sq_pos hε a).ne').congr_deriv ?_
  have hne : Real.sqrt (a ^ 2 + ε ^ 2) ≠ 0 := (smoothAbs_pos hε a).ne'
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hne]

/-- Exact first derivative `deriv (smoothAbs ε) a = a / √(a² + ε²)` for `ε ≠ 0`. -/
theorem deriv_smoothAbs {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    deriv (smoothAbs ε) a = a / Real.sqrt (a ^ 2 + ε ^ 2) := (hasDerivAt_smoothAbs hε a).deriv

/-- Bound `|deriv (smoothAbs ε) a| ≤ 1` for `ε ≠ 0`. -/
theorem abs_deriv_smoothAbs_le_one {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    |deriv (smoothAbs ε) a| ≤ 1 := by
  have hpos : 0 < Real.sqrt (a ^ 2 + ε ^ 2) := smoothAbs_pos hε a
  rw [deriv_smoothAbs hε a, abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- Second derivative relation `HasDerivAt` for `deriv (smoothAbs ε)` when `ε ≠ 0`. -/
theorem hasDerivAt_deriv_smoothAbs {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    HasDerivAt (deriv (smoothAbs ε)) (ε ^ 2 / (Real.sqrt (a ^ 2 + ε ^ 2)) ^ 3) a := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / smoothAbs ε x)
      ((1 * smoothAbs ε a - a * (a / Real.sqrt (a ^ 2 + ε ^ 2))) / smoothAbs ε a ^ 2) a :=
    (hasDerivAt_id a).div (hasDerivAt_smoothAbs hε a) (smoothAbs_pos hε a).ne'
  rw [show (fun x : ℝ ↦ x / smoothAbs ε x) = deriv (smoothAbs ε) from
    funext fun x ↦ (deriv_smoothAbs hε x).symm] at hdiv
  refine hdiv.congr_deriv ?_
  have hpos := sq_add_sq_pos hε a
  rw [smoothAbs_def]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  nlinarith [Real.sq_sqrt hpos.le]

/-- Exact second derivative `σ''(a) = ε² / (√(a² + ε²))³` for `ε ≠ 0`. -/
theorem secondDeriv_smoothAbs {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    deriv (deriv (smoothAbs ε)) a = ε ^ 2 / (Real.sqrt (a ^ 2 + ε ^ 2)) ^ 3 :=
  (hasDerivAt_deriv_smoothAbs hε a).deriv

private lemma sqrt_pow_three_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x) ^ 3 = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hx]; norm_num

/-- Power form of the exact second derivative: `σ''(a) = ε² / (a² + ε²)^{3/2}`. -/
theorem secondDeriv_smoothAbs_rpow {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    deriv (deriv (smoothAbs ε)) a = ε ^ 2 / (a ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [secondDeriv_smoothAbs hε a, sqrt_pow_three_eq_rpow (sq_add_sq_pos hε a).le]

/-- Global second-derivative bound `|σ''(a)| ≤ |ε|⁻¹` for `ε ≠ 0`. -/
theorem abs_secondDeriv_smoothAbs_le {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    |deriv (deriv (smoothAbs ε)) a| ≤ |ε|⁻¹ := by
  have hpos : 0 < Real.sqrt (a ^ 2 + ε ^ 2) := smoothAbs_pos hε a
  have hε_pos : 0 < |ε| := abs_pos.mpr hε
  have hge : |ε| ≤ Real.sqrt (a ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
  rw [secondDeriv_smoothAbs hε a, abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos hpos 3)]
  calc ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
    _ = |ε|⁻¹ * |ε| ^ 3 := by field_simp [hε_pos.ne']
    _ ≤ |ε|⁻¹ * (Real.sqrt (a ^ 2 + ε ^ 2)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε_pos.le hge 3) (inv_nonneg.mpr hε_pos.le)

/-- **Appendix M.2 erratum counterexample** (`app:nonlin`, line 2967): the printed formula
`ε² / (2 (a² + ε²)^{3/2})` differs from `σ''(a)` by a factor of `1 / 2` (at `ε = 1, a = 0`,
where `σ''(0) = 1 ≠ 1 / 2`). -/
theorem smoothAbs_paper_secondDeriv_counterexample :
    deriv (deriv (smoothAbs 1)) 0 ≠
      (1 : ℝ) ^ 2 / (2 * ((0 : ℝ) ^ 2 + 1 ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [secondDeriv_smoothAbs_rpow one_ne_zero 0]; norm_num

/-- General discrepancy for Appendix M.2 (`app:nonlin`, line 2967): for every `ε ≠ 0` and
every `a : ℝ`, `σ''(a) ≠ ε² / (2 (a² + ε²)^{3/2})`. -/
theorem smoothAbs_paper_secondDeriv_ne {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    deriv (deriv (smoothAbs ε)) a ≠ ε ^ 2 / (2 * (a ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [secondDeriv_smoothAbs_rpow hε a]
  have hpos : 0 < (a ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (sq_add_sq_pos hε a) _
  intro heq; linarith [mul_left_cancel₀ (pow_ne_zero 2 hε)
    ((div_eq_div_iff hpos.ne' (mul_ne_zero two_ne_zero hpos.ne')).mp heq)]

/-- `smoothAbs ε` is globally `1`-Lipschitz for every `ε : ℝ`. -/
theorem lipschitzWith_smoothAbs (ε : ℝ) : LipschitzWith 1 (smoothAbs ε) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  have hnorm (x : ℝ) : ‖(!₂[x, ε] : EuclideanSpace ℝ (Fin 2))‖ = smoothAbs ε x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, smoothAbs, Real.norm_eq_abs, sq_abs]
  have huv : ‖(!₂[a, ε] : EuclideanSpace ℝ (Fin 2)) - !₂[b, ε]‖ = |a - b| := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← hnorm a, ← hnorm b, ← huv]
  exact abs_norm_sub_norm_le _ _

/-- Smooth ReLU approximation `σ(a) = (a + √(a² + ε²)) / 2` (`app:nonlin`). -/
def smoothReLU (ε a : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + ε ^ 2)) / 2

theorem smoothReLU_def (ε a : ℝ) : smoothReLU ε a = (a + Real.sqrt (a ^ 2 + ε ^ 2)) / 2 := rfl

/-- For `ε ≠ 0`, `smoothReLU ε` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothReLU {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (smoothReLU ε) :=
  (contDiff_id.add (contDiff_smoothAbs hε)).div_const 2

/-- First derivative relation `HasDerivAt` for `smoothReLU ε` when `ε ≠ 0`. -/
theorem hasDerivAt_smoothReLU {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    HasDerivAt (smoothReLU ε) ((1 + a / Real.sqrt (a ^ 2 + ε ^ 2)) / 2) a :=
  ((hasDerivAt_id a).add (hasDerivAt_smoothAbs hε a)).div_const 2

/-- Exact first derivative of `smoothReLU ε` for `ε ≠ 0`. -/
theorem deriv_smoothReLU {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    deriv (smoothReLU ε) a = (1 + a / Real.sqrt (a ^ 2 + ε ^ 2)) / 2 :=
  (hasDerivAt_smoothReLU hε a).deriv

/-- Exact second derivative of `smoothReLU ε`: `ε² / (2 (√(a² + ε²))³)` for `ε ≠ 0`. -/
theorem secondDeriv_smoothReLU {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    deriv (deriv (smoothReLU ε)) a = ε ^ 2 / (2 * (Real.sqrt (a ^ 2 + ε ^ 2)) ^ 3) := by
  have hfun : deriv (smoothReLU ε) = fun x : ℝ ↦ (1 + deriv (smoothAbs ε) x) / 2 :=
    funext fun x ↦ by rw [deriv_smoothReLU hε x, deriv_smoothAbs hε x]
  have hd : HasDerivAt (fun x : ℝ ↦ (1 + deriv (smoothAbs ε) x) / 2)
      ((0 + ε ^ 2 / (Real.sqrt (a ^ 2 + ε ^ 2)) ^ 3) / 2) a :=
    ((hasDerivAt_const a (1 : ℝ)).add (hasDerivAt_deriv_smoothAbs hε a)).div_const 2
  rw [hfun, hd.deriv, zero_add, div_div, mul_comm _ 2]

/-- Power form of the second derivative of `smoothReLU ε`: `ε² / (2 (a² + ε²)^{3/2})`. -/
theorem secondDeriv_smoothReLU_rpow {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    deriv (deriv (smoothReLU ε)) a = ε ^ 2 / (2 * (a ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [secondDeriv_smoothReLU hε a, sqrt_pow_three_eq_rpow (sq_add_sq_pos hε a).le]

/-- `smoothReLU ε` is globally `1`-Lipschitz for every `ε : ℝ`. -/
theorem lipschitzWith_smoothReLU (ε : ℝ) : LipschitzWith 1 (smoothReLU ε) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  have hlip : |smoothAbs ε a - smoothAbs ε b| ≤ |a - b| := by
    simpa [Real.dist_eq] using (lipschitzWith_smoothAbs ε).dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, smoothReLU_def, smoothReLU_def,
    show (a + Real.sqrt (a ^ 2 + ε ^ 2)) / 2 - (b + Real.sqrt (b ^ 2 + ε ^ 2)) / 2 =
      ((a - b) + (smoothAbs ε a - smoothAbs ε b)) / 2 by rw [smoothAbs_def, smoothAbs_def]; ring,
    abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  linarith [abs_add_le (a - b) (smoothAbs ε a - smoothAbs ε b)]

/-- Smooth complex modulus `z ↦ √(re(z)² + im(z)² + ε²)` (`app:DCGANdisc`, line 3006). -/
def smoothModulus (ε : ℝ) (z : ℂ) : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2 + ε ^ 2)

theorem smoothModulus_def (ε : ℝ) (z : ℂ) :
    smoothModulus ε z = Real.sqrt (z.re ^ 2 + z.im ^ 2 + ε ^ 2) := rfl

/-- For `ε ≠ 0`, `smoothModulus ε : ℂ → ℝ` is real-`C^∞`. -/
theorem contDiff_smoothModulus {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (smoothModulus ε) :=
  (((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).add
    contDiff_const).sqrt fun z ↦ by positivity

/-- `smoothModulus ε` is globally `1`-Lipschitz for every `ε : ℝ`. -/
theorem lipschitzWith_smoothModulus (ε : ℝ) : LipschitzWith 1 (smoothModulus ε) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have hnorm (c : ℂ) : ‖(!₂[c.re, c.im, ε] : EuclideanSpace ℝ (Fin 3))‖ = smoothModulus ε c := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [smoothModulus, Real.norm_eq_abs, sq_abs]
  have huv : ‖(!₂[z.re, z.im, ε] : EuclideanSpace ℝ (Fin 3)) - !₂[w.re, w.im, ε]‖ = ‖z - w‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_def, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq_abs, Complex.sub_re, Complex.sub_im]; ring_nf
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← hnorm z, ← hnorm w, ← huv]
  exact abs_norm_sub_norm_le _ _

/-- Coordinatewise application of a `K`-Lipschitz map `α → β` on `EuclideanSpace` is
`K`-Lipschitz. -/
theorem lipschitzWith_euclideanSpace_map {ι α β : Type*} [Fintype ι] [RCLike α] [RCLike β]
    {K : NNReal} {f : α → β} (hf : LipschitzWith K f) :
    LipschitzWith K (fun x : EuclideanSpace α ι ↦ WithLp.toLp 2 (fun i ↦ f (x i))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦
    (sq_le_sq₀ dist_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).mp ?_
  rw [EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [WithLp.ofLp_toLp, mul_pow] using
    (sq_le_sq₀ dist_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).mpr (hf.dist_le_mul (x i) (y i))

end SmoothNonlinearities

/-! ### 2. Canonical Stiefel Geometry, Matrix Bridge, and Parseval/Bessel Bounds -/

section StiefelGeometry

/-- Converts a frame `W : Fin k → EuclideanSpace ℝ (Fin d)` into the `k × d` matrix whose rows
are the frame vectors `W i`. Its transpose `(stiefelRowMatrix W)ᵀ` lies in
`Matrix.stiefelMatrixSet (Fin d) (Fin k)` iff `W ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k`. -/
def stiefelRowMatrix {d k : ℕ} (W : Fin k → EuclideanSpace ℝ (Fin d)) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun i j ↦ W i j

theorem stiefelRowMatrix_def {d k : ℕ} (W : Fin k → EuclideanSpace ℝ (Fin d)) :
    stiefelRowMatrix W = Matrix.of fun i j ↦ W i j := rfl

/-- Action of `stiefelRowMatrix W` on `ϕ : EuclideanSpace ℝ (Fin d)` computes the frame inner
products `i ↦ ⟪W i, ϕ⟫_ℝ`. -/
theorem stiefelRowMatrix_toEuclideanLin {d k : ℕ} (W : Fin k → EuclideanSpace ℝ (Fin d))
    (ϕ : EuclideanSpace ℝ (Fin d)) :
    (stiefelRowMatrix W).toEuclideanLin ϕ = WithLp.toLp 2 (fun i ↦ ⟪W i, ϕ⟫_ℝ) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, stiefelRowMatrix,
    mul_comm]

/-- Bridge between `TauCeti.stiefel` and `Matrix.stiefelMatrixSet`: a frame `W` lies in
`TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k` iff `(stiefelRowMatrix W)ᵀ` has orthonormal
columns. -/
theorem mem_stiefel_iff_transpose_mem_stiefelMatrixSet {d k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin d)) :
    W ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ↔
      (stiefelRowMatrix W)ᵀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
  classical
  rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite, Matrix.mem_stiefelMatrixSet_iff,
    Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  have hmul : ∀ i j : Fin k, ∑ r : Fin d, stiefelRowMatrix W i r * (stiefelRowMatrix W)ᵀ r j =
      ⟪W i, W j⟫_ℝ := fun i j ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by simp [stiefelRowMatrix, mul_comm]
  constructor
  · intro h; ext i j; rw [Matrix.mul_apply, Matrix.one_apply, hmul, h i j]
  · intro h i j; have hij := congr_fun (congr_fun h i) j
    rw [Matrix.mul_apply, Matrix.one_apply, hmul] at hij; exact hij

/-- For `W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k`, `(stiefelRowMatrix W.1)ᵀ` lies in
`Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem transpose_stiefelRowMatrix_mem_stiefelMatrixSet {d k : ℕ}
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :
    (stiefelRowMatrix W.1)ᵀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) :=
  (mem_stiefel_iff_transpose_mem_stiefelMatrixSet W.1).mp W.2

/-- Converse bridge: the columns of `Q : Matrix (Fin d) (Fin k) ℝ` form a point of
`TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k` iff `Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem colFrame_mem_stiefel_iff {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ) :
    (fun i ↦ WithLp.toLp 2 (Q.col i)) ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ↔
      Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
  rw [mem_stiefel_iff_transpose_mem_stiefelMatrixSet,
    show (stiefelRowMatrix (fun i ↦ WithLp.toLp 2 (Q.col i)))ᵀ = Q from by
      ext r c; simp [stiefelRowMatrix]]

/-- Orthogonal projection feature map `ϕ ↦ WithLp.toLp 2 (fun i ↦ ⟪W.1 i, ϕ⟫_ℝ)` associated
to `W : TauCeti.stiefel E k`, bundled as a continuous linear map. -/
def stiefelInnerFeature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (W : TauCeti.stiefel E k) : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (W.1 i))

@[simp]
theorem stiefelInnerFeature_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (W : TauCeti.stiefel E k) (ϕ : E) :
    stiefelInnerFeature W ϕ = WithLp.toLp 2 (fun i ↦ ⟪W.1 i, ϕ⟫_ℝ) := rfl

/-- **Bessel/Parseval contraction**: for any orthonormal `k`-frame `W : TauCeti.stiefel E k`,
`‖stiefelInnerFeature W ϕ‖ ≤ ‖ϕ‖`. -/
theorem norm_stiefelInnerFeature_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (W : TauCeti.stiefel E k) (ϕ : E) :
    ‖stiefelInnerFeature W ϕ‖ ≤ ‖ϕ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [stiefelInnerFeature_apply, EuclideanSpace.real_norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (TauCeti.mem_stiefel_iff.mp W.2).sum_inner_products_le ϕ (s := Finset.univ)

/-- Operator norm bound `‖stiefelInnerFeature W‖ ≤ 1`. -/
theorem opNorm_stiefelInnerFeature_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (W : TauCeti.stiefel E k) :
    ‖stiefelInnerFeature W‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ϕ ↦ by
    simpa only [one_mul] using norm_stiefelInnerFeature_le W ϕ

/-- `stiefelInnerFeature W` is `1`-Lipschitz. -/
theorem lipschitzWith_stiefelInnerFeature {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (W : TauCeti.stiefel E k) :
    LipschitzWith 1 (stiefelInnerFeature W) :=
  (stiefelInnerFeature W).lipschitzWith.weaken
    (by exact_mod_cast opNorm_stiefelInnerFeature_le_one W)

/-- `(stiefelRowMatrix W.1).toEuclideanLin` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_stiefelRowMatrix_toEuclideanLin {d k : ℕ}
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :
    LipschitzWith 1 (stiefelRowMatrix W.1).toEuclideanLin := by
  rw [show ⇑(stiefelRowMatrix W.1).toEuclideanLin = ⇑(stiefelInnerFeature W) from
    funext fun ϕ ↦ stiefelRowMatrix_toEuclideanLin W.1 ϕ]
  exact lipschitzWith_stiefelInnerFeature W

/-- Manton's canonical Riemannian metric on the real Stiefel manifold (`Manton2002`, eq. 20,
cited in lines 3050–3051): `g_X(Δ₁, Δ₂) = tr(Δ₁ᵀ (I - (1 / 2) X Xᵀ) Δ₂)`. -/
def stiefelCanonicalMetric {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (X Δ₁ Δ₂ : Matrix n r ℝ) : ℝ :=
  Matrix.trace (Δ₁ᵀ * ((1 - (1 / 2 : ℝ) • (X * Xᵀ)) * Δ₂))

theorem stiefelCanonicalMetric_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (X Δ₁ Δ₂ : Matrix n r ℝ) :
    stiefelCanonicalMetric X Δ₁ Δ₂ = Matrix.trace (Δ₁ᵀ * ((1 - (1 / 2 : ℝ) • (X * Xᵀ)) * Δ₂)) :=
  rfl

/-- Manton's canonical metric is strictly positive definite on `Matrix n r ℝ` (in particular on
`Matrix.stiefelTangentSubspace X`) at every `X ∈ Matrix.stiefelMatrixSet n r`. -/
theorem stiefelCanonicalMetric_pos {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    [DecidableEq r] {X Δ : Matrix n r ℝ} (hX : X ∈ Matrix.stiefelMatrixSet n r)
    (hΔ0 : Δ ≠ 0) : 0 < stiefelCanonicalMetric X Δ Δ := by
  have hsplit := Matrix.norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hX Δ
  have hhalf : Δᵀ * ((1 - (1 / 2 : ℝ) • (X * Xᵀ)) * Δ) =
      Δᵀ * Δ - (1 / 2 : ℝ) • ((Xᵀ * Δ)ᵀ * (Xᵀ * Δ)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h1 : (Δᵀ * Δ).trace = ‖Δ‖ ^ 2 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq] using
      (Matrix.frobenius_inner_eq_trace_conjTranspose_mul Δ Δ).symm
  have h2 : ((Xᵀ * Δ)ᵀ * (Xᵀ * Δ)).trace = ‖Xᵀ * Δ‖ ^ 2 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq] using
      (Matrix.frobenius_inner_eq_trace_conjTranspose_mul (Xᵀ * Δ) (Xᵀ * Δ)).symm
  have hmet : stiefelCanonicalMetric X Δ Δ = ‖Δ‖ ^ 2 - (1 / 2 : ℝ) * ‖Xᵀ * Δ‖ ^ 2 := by
    rw [stiefelCanonicalMetric_def, hhalf, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, h1, h2]
  nlinarith [sq_nonneg ‖((1 : Matrix n n ℝ) - X * Xᵀ) * Δ‖, pow_pos (norm_pos_iff.mpr hΔ0) 2]

/-- **Manton canonical metric compatibility** (`Manton2002`, eq. 20): for `X ∈ stiefelMatrixSet`
and `Δ ∈ stiefelTangentSubspace X`, `g_X(Δ, stiefelCanonicalGrad X G) = ⟪Δ, G⟫_F`. -/
theorem stiefelCanonicalMetric_stiefelCanonicalGrad {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ Matrix.stiefelMatrixSet n r)
    {Δ : Matrix n r ℝ} (hΔ : Δ ∈ Matrix.stiefelTangentSubspace X) (G : Matrix n r ℝ) :
    stiefelCanonicalMetric X Δ (Matrix.stiefelCanonicalGrad X G) = ⟪Δ, G⟫ := by
  have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hX)
  have h1 : X * Xᵀ * (X * Gᵀ * X) = X * Gᵀ * X := by
    rw [Matrix.mul_assoc X Xᵀ (X * Gᵀ * X), ← Matrix.mul_assoc Xᵀ (X * Gᵀ) X,
      ← Matrix.mul_assoc Xᵀ X Gᵀ, hXtX, Matrix.one_mul, ← Matrix.mul_assoc]
  have halg : (1 - (1 / 2 : ℝ) • (X * Xᵀ)) * Matrix.stiefelCanonicalGrad X G =
      G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)) := by
    rw [Matrix.stiefelCanonicalGrad_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_sub, h1, smul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc X Xᵀ G, ← Matrix.mul_assoc X Gᵀ X]; module
  have hnorm_mem : X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)) ∈ Matrix.stiefelNormalSubspace X := by
    refine Matrix.mul_mem_stiefelNormalSubspace_of_isSymm X ?_
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]
  have horth := Matrix.inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace
    hΔ hnorm_mem
  have htr : Matrix.trace (Δᵀ * (G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)))) =
      ⟪Δ, G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X))⟫ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.frobenius_inner_eq_trace_conjTranspose_mul Δ
        (G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)))).symm
  rw [stiefelCanonicalMetric_def, halg, htr, inner_sub_right, horth, sub_zero]

/-- Smooth Stiefel manifold structure and polar retraction bridge (`Manton2002`, Prop. 12,
lines 3052–3053): `TauCeti.stiefel` is `C^∞` and `Matrix.stiefelPolarFactor (X + Δ)` satisfies
`Matrix.IsStiefelRetraction` and `Matrix.HasStiefelRetractionBounds _ 1 1`. -/
theorem stiefel_manifold_and_polar_retraction (d k : ℕ) :
    IsManifold 𝓘(ℝ, Fin (k * Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - (k + 1).choose 2) → ℝ)
        ∞ (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) ∧
      Matrix.IsStiefelRetraction
        (fun X Δ : Matrix (Fin d) (Fin k) ℝ ↦ Matrix.stiefelPolarFactor (X + Δ)) ∧
      Matrix.HasStiefelRetractionBounds
        (fun X Δ : Matrix (Fin d) (Fin k) ℝ ↦ Matrix.stiefelPolarFactor (X + Δ)) 1 1 :=
  ⟨TauCeti.stiefel.instIsManifold (EuclideanSpace ℝ (Fin d)) k ∞,
    Matrix.isStiefelRetraction_polar, Matrix.hasStiefelRetractionBounds_polar⟩

end StiefelGeometry

/-! ### 3. Gaussian Orthogonal WGAN Discriminator and Objective -/

section GaussianWGAN

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Model coordinate space dimension of `TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k`. -/
abbrev stiefelTangentDim (d k : ℕ) : ℕ :=
  k * Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - (k + 1).choose 2

/-- Model coordinate space of `TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k`. -/
abbrev stiefelCoordSpace (d k : ℕ) : Type := Fin (stiefelTangentDim d k) → ℝ

theorem finrank_stiefelCoordSpace (d k : ℕ) :
    Module.finrank ℝ (stiefelCoordSpace d k) = k * d - (k + 1).choose 2 := by
  rw [Module.finrank_fin_fun, stiefelTangentDim, finrank_euclideanSpace_fin]

private lemma norm_innerSL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
    simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm x y

private lemma contDiff_euclideanSpace_coord (m : ℕ) (i : Fin m) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) :=
  (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).contDiff

/-- Gaussian orthogonal WGAN discriminator (`sec:wgans`, lines 974–978):
`D_y(φ) = ⟨v_y, σ(W_y φ)⟩` where `σ = smoothAbs ε`, `W_y ∈ St(k, d)`, and `v_y ∈ S^{k-1}`. -/
def gaussianWGANDisc {d k : ℕ} (ε : ℝ) (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ϕ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪(v : EuclideanSpace ℝ (Fin k)), WithLp.toLp 2 fun i ↦ smoothAbs ε ⟪W.1 i, ϕ⟫_ℝ⟫_ℝ

theorem gaussianWGANDisc_def {d k : ℕ} (ε : ℝ) (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ϕ : EuclideanSpace ℝ (Fin d)) :
    gaussianWGANDisc ε W v ϕ =
      ⟪(v : EuclideanSpace ℝ (Fin k)), WithLp.toLp 2 fun i ↦ smoothAbs ε ⟪W.1 i, ϕ⟫_ℝ⟫_ℝ := rfl

/-- `gaussianWGANDisc ε W v` is `1`-Lipschitz for all `ε`, `W`, and `v`. -/
theorem lipschitzWith_gaussianWGANDisc {d k : ℕ} (ε : ℝ)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    LipschitzWith 1 (gaussianWGANDisc ε W v) := by
  refine LipschitzWith.of_dist_le_mul fun ϕ₁ ϕ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, gaussianWGANDisc_def, gaussianWGANDisc_def,
    ← inner_sub_right]
  let u (ϕ : EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 fun i ↦ smoothAbs ε ⟪W.1 i, ϕ⟫_ℝ
  have h1 := abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin k)) (u ϕ₁ - u ϕ₂)
  rw [norm_eq_of_mem_sphere v, one_mul] at h1
  have h2 := (lipschitzWith_euclideanSpace_map (lipschitzWith_smoothAbs ε)).dist_le_mul
    (stiefelInnerFeature W ϕ₁) (stiefelInnerFeature W ϕ₂)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h2
  exact h1.trans (h2.trans (by
    simpa only [dist_eq_norm, map_sub] using norm_stiefelInnerFeature_le W (ϕ₁ - ϕ₂)))

/-- Smoothness of `ϕ ↦ gaussianWGANDisc ε W v ϕ` on `EuclideanSpace ℝ (Fin d)` when `ε ≠ 0`. -/
theorem contDiff_gaussianWGANDisc_phi {d k : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ContDiff ℝ ∞ (gaussianWGANDisc ε W v) :=
  contDiff_const.inner ℝ (contDiff_euclidean.2 fun _ ↦
    (contDiff_smoothAbs hε).comp (contDiff_const.inner ℝ contDiff_id))

private lemma contMDiff_apply_funMatrix {M EM HM : Type*} [TopologicalSpace M]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] {d p : ℕ} {f : M → Fin d → Fin p → ℝ}
    {g : M → EuclideanSpace ℝ (Fin p)} (hf : ContMDiff IM 𝓘(ℝ, Fin d → Fin p → ℝ) ∞ f)
    (hg : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ g) :
    ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun x ↦ (Matrix.of (f x)).toEuclideanLin (g x)) := by
  have hpi : ContMDiff IM 𝓘(ℝ, Fin d → ℝ) ∞ (fun x i ↦ ∑ j : Fin p, f x i j * g x j) := by
    refine contMDiff_pi_module_iff.2 fun i ↦ ContMDiff.sum fun j _ ↦ ?_
    have hfij : ContMDiff IM 𝓘(ℝ) ∞ (fun x ↦ f x i j) :=
      ((contDiff_apply ℝ (fun _ : Fin p ↦ ℝ) j).comp
        (contDiff_apply ℝ (fun _ : Fin d ↦ Fin p → ℝ) i)).contMDiff.comp hf
    exact (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ p.1 * p.2).contMDiff.comp
      (hfij.prodMk_space ((contDiff_euclideanSpace_coord p j).contMDiff.comp hg))
  refine ((PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).contMDiff.comp hpi).congr fun x ↦ ?_
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma contMDiff_gaussianWGANDisc_of {M EM HM : Type*} [TopologicalSpace M]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] {d k₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {W : M → TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1)}
    {v : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k₀ + 1))) 1}
    {ϕ : M → EuclideanSpace ℝ (Fin d)}
    (hW : ContMDiff IM 𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)) ∞ W)
    (hv : ContMDiff IM (𝓡 k₀) ∞ v)
    (hϕ : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ ϕ) :
    ContMDiff IM 𝓘(ℝ) ∞ (fun q ↦ gaussianWGANDisc ε (W q) (v q) (ϕ q)) := by
  have hW' := (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1)).comp hW
  have hfeat : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (k₀ + 1))) ∞
      (fun q ↦ WithLp.toLp 2 fun i ↦ smoothAbs ε ⟪(W q).1 i, ϕ q⟫_ℝ) :=
    (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).contMDiff.comp
      (contMDiff_pi_module_iff.2 fun i ↦ (contDiff_smoothAbs hε).contMDiff.comp
        (contDiff_inner.contMDiff.comp
          (((contDiff_apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin d)) i).contMDiff.comp
            hW').prodMk_space hϕ)))
  exact contDiff_inner.contMDiff.comp ((contMDiff_coe_sphere.comp hv).prodMk_space hfeat)

/-- **Joint `C^∞` smoothness of the Gaussian orthogonal WGAN discriminator composed with the
linear generator** `((A, (W, v)), z) ↦ gaussianWGANDisc ε W v ((Matrix.of A) z)` when `ε ≠ 0`. -/
theorem contMDiff_gaussianWGANDisc {d k₀ p : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    ContMDiff
      ((𝓘(ℝ, Fin d → Fin p → ℝ).prod
        (𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)).prod (𝓡 k₀))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin p)))
      𝓘(ℝ) ∞
      (fun q : ((Fin d → Fin p → ℝ) ×
          (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1) ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (k₀ + 1))) 1)) ×
          EuclideanSpace ℝ (Fin p) ↦
        gaussianWGANDisc ε q.1.2.1 q.1.2.2 ((Matrix.of q.1.1).toEuclideanLin q.2)) :=
  contMDiff_gaussianWGANDisc_of hε (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst))
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst))
    (contMDiff_apply_funMatrix (contMDiff_fst.comp contMDiff_fst) contMDiff_snd)

/-- Joint `C^∞` smoothness of `(W, v) ↦ gaussianWGANDisc ε W v ϕ` for fixed `ϕ`. -/
theorem contMDiff_gaussianWGANDisc_param {d k₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (ϕ : EuclideanSpace ℝ (Fin d)) :
    ContMDiff (𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)).prod (𝓡 k₀)) 𝓘(ℝ) ∞
      (fun y : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (k₀ + 1))) 1 ↦
        gaussianWGANDisc ε y.1 y.2 ϕ) :=
  contMDiff_gaussianWGANDisc_of hε contMDiff_fst contMDiff_snd contMDiff_const

/-- Finite-sample empirical Gaussian WGAN min-max objective
`f(x, y) = (1 / m₁) ∑ D_y(φ_i) - (1 / m₂) ∑ D_y(A_x Z_j)`. -/
def empiricalGaussianWGANObj {d k p m₁ m₂ : ℕ} (ε : ℝ)
    (phiSample : Fin m₁ → EuclideanSpace ℝ (Fin d))
    (zSample : Fin m₂ → EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin d) (Fin p) ℝ)
    (y : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : ℝ :=
  (∑ i : Fin m₁, gaussianWGANDisc ε y.1 y.2 (phiSample i)) / (m₁ : ℝ) -
    (∑ j : Fin m₂, gaussianWGANDisc ε y.1 y.2 (A.toEuclideanLin (zSample j))) / (m₂ : ℝ)

/-- For `ε ≠ 0`, `empiricalGaussianWGANObj` is `C^∞` (hence `C^2`) on `M₁ × M₂`. -/
theorem contMDiff_empiricalGaussianWGANObj {d k₀ p m₁ m₂ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (phiSample : Fin m₁ → EuclideanSpace ℝ (Fin d))
    (zSample : Fin m₂ → EuclideanSpace ℝ (Fin p)) :
    ContMDiff
      (𝓘(ℝ, Fin d → Fin p → ℝ).prod (𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)).prod (𝓡 k₀))) 𝓘(ℝ) ∞
      (fun q : (Fin d → Fin p → ℝ) ×
          (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1) ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (k₀ + 1))) 1) ↦
        empiricalGaussianWGANObj ε phiSample zSample (Matrix.of q.1) q.2) := by
  let Q := (Fin d → Fin p → ℝ) × (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k₀ + 1))) 1)
  let Iall := 𝓘(ℝ, Fin d → Fin p → ℝ).prod (𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)).prod (𝓡 k₀))
  have hW : ContMDiff Iall 𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)) ∞ (fun q : Q ↦ q.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hv : ContMDiff Iall (𝓡 k₀) ∞ (fun q : Q ↦ q.2.2) := contMDiff_snd.comp contMDiff_snd
  exact ((contDiff_id.div_const (m₁ : ℝ)).contMDiff.comp (ContMDiff.sum fun i _ ↦
    contMDiff_gaussianWGANDisc_of hε hW hv contMDiff_const)).sub
    ((contDiff_id.div_const (m₂ : ℝ)).contMDiff.comp (ContMDiff.sum fun j _ ↦
      contMDiff_gaussianWGANDisc_of hε hW hv
        (contMDiff_apply_funMatrix contMDiff_fst (contMDiff_const (c := zSample j)))))

private lemma integrable_of_norm_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) : Integrable (fun x : E ↦ ‖x‖) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hμ2)
    continuous_norm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  nlinarith [sq_nonneg (‖x‖ - 1)]

private lemma abs_smoothAbs_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (u x : E) : |smoothAbs ε ⟪u, x⟫_ℝ| ≤ ‖u‖ * ‖x‖ + |ε| := by
  have h0val : smoothAbs ε 0 = |ε| := by simp [smoothAbs, Real.sqrt_sq_eq_abs]
  have hlip : |smoothAbs ε ⟪u, x⟫_ℝ - (|ε|)| ≤ |⟪u, x⟫_ℝ| := by
    simpa [Real.dist_eq, h0val] using (lipschitzWith_smoothAbs ε).dist_le_mul ⟪u, x⟫_ℝ 0
  have htri : |smoothAbs ε ⟪u, x⟫_ℝ| ≤ |smoothAbs ε ⟪u, x⟫_ℝ - (|ε|)| + |ε| := by
    simpa [sub_add_cancel] using abs_add_le (smoothAbs ε ⟪u, x⟫_ℝ - (|ε|)) |ε|
  linarith [abs_real_inner_le_norm u x]

private lemma integrable_smoothAbs_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ1 : Integrable (fun x : E ↦ ‖x‖) μ) (ε : ℝ) (u : E) :
    Integrable (fun x : E ↦ smoothAbs ε ⟪u, x⟫_ℝ) μ :=
  Integrable.mono' ((hμ1.const_mul ‖u‖).add (integrable_const |ε|))
    ((lipschitzWith_smoothAbs ε).continuous.comp
      (continuous_const.inner continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_smoothAbs_inner_le ε u x)

/-- Measure-theoretic smoothness of `u ↦ ∫ x, smoothAbs ε ⟪u, x⟫_ℝ ∂μ` as a `C^2` map on
any separable inner product space `E` under finite measure and finite second moment. -/
theorem contDiff_integral_smoothAbs_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ 2 (fun u : E ↦ ∫ x : E, smoothAbs ε ⟪u, x⟫_ℝ ∂μ) := by
  have hμ1 := integrable_of_norm_sq hμ2
  rw [contDiff_iff_contDiffAt]; intro u₀
  set R : ℝ := ‖u₀‖ + 1
  let F : E → E → ℝ := fun u x ↦ smoothAbs ε ⟪x, u⟫_ℝ
  let p : E → E → FormalMultilinearSeries ℝ E ℝ := fun u x ↦ ftaylorSeries ℝ (F · x) u
  have hp_eq : ∀ u x (i : ℕ), p u x i = (iteratedFDeriv ℝ i (smoothAbs ε)
      (innerSL ℝ x u)).compContinuousLinearMap fun _ ↦ innerSL ℝ x := fun u x i ↦
    (innerSL ℝ x).iteratedFDeriv_comp_right (contDiff_smoothAbs hε) u
      (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
  let bound : ℕ → E → ℝ := fun i x ↦
    match i with | 0 => R * ‖x‖ + |ε| | 1 => ‖x‖ | _ => |ε|⁻¹ * ‖x‖ ^ 2
  have hp_meas : ∀ u ∈ Metric.ball (0 : E) R, ∀ i : ℕ, (i : ℕ∞ω) ≤ 2 →
      AEStronglyMeasurable (p u · i) μ := fun u _ i _ ↦ by
    simp_rw [hp_eq]
    let Φ := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin i ↦ E) (fun _ : Fin i ↦ ℝ) ℝ
    exact ((Φ.cont.comp (continuous_pi fun _ ↦ (innerSL ℝ).continuous)).clm_apply
      (((contDiff_smoothAbs hε).continuous_iteratedFDeriv
        (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
  have hp_bound : ∀ᵐ x ∂μ, ∀ u ∈ Metric.ball (0 : E) R, ∀ i : ℕ, (i : ℕ∞ω) ≤ 2 →
      ‖p u x i‖ ≤ bound i x := by
    refine Filter.Eventually.of_forall fun x u hu i hi ↦ ?_; rw [hp_eq]
    have hinner_norm : ∏ _ : Fin i, ‖innerSL ℝ x‖ ≤ ‖x‖ ^ i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_innerSL_le x) i
    have hle : ‖(iteratedFDeriv ℝ i (smoothAbs ε) (innerSL ℝ x u)).compContinuousLinearMap
          fun _ ↦ innerSL ℝ x‖ ≤ ‖iteratedDeriv i (smoothAbs ε) ⟪x, u⟫_ℝ‖ * ‖x‖ ^ i :=
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans <| by
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact mul_le_mul_of_nonneg_left hinner_norm (norm_nonneg _)
    rcases i with _ | _ | _ | i
    · have h0 : |smoothAbs ε ⟪x, u⟫_ℝ| ≤ R * ‖x‖ + |ε| := by
        have h1 := abs_smoothAbs_inner_le ε u x; rw [real_inner_comm] at h1
        nlinarith [(mem_ball_zero_iff.mp hu).le, norm_nonneg x]
      simpa [bound, iteratedDeriv_zero, Real.norm_eq_abs] using hle.trans (by simpa using h0)
    · rw [pow_one, iteratedDeriv_one, Real.norm_eq_abs] at hle
      exact hle.trans (by simpa [bound] using
        mul_le_mul_of_nonneg_right (abs_deriv_smoothAbs_le_one hε ⟪x, u⟫_ℝ) (norm_nonneg x))
    · rw [show iteratedDeriv 2 (smoothAbs ε) ⟪x, u⟫_ℝ = deriv (deriv (smoothAbs ε)) ⟪x, u⟫_ℝ
        from by simp [iteratedDeriv_succ], Real.norm_eq_abs] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (abs_secondDeriv_smoothAbs_le hε ⟪x, u⟫_ℝ)
        (sq_nonneg ‖x‖))
    · have hlt : i + 3 ≤ 2 := mod_cast hi; omega
  have hbound_int : ∀ i : ℕ, (i : ℕ∞ω) ≤ 2 → Integrable (bound i) μ := fun i _ ↦ by
    rcases i with _ | _ | _ | i <;> [exact (hμ1.const_mul R).add (integrable_const |ε|);
      exact hμ1; exact hμ2.const_mul |ε|⁻¹; exact hμ2.const_mul |ε|⁻¹]
  have hp_taylor : ∀ᵐ x ∂μ, HasFTaylorSeriesUpToOn (2 : ℕ∞) (F · x) (p · x) (Metric.ball 0 R) :=
    Filter.Eventually.of_forall fun x ↦ (((contDiff_smoothAbs hε).comp (innerSL ℝ x).contDiff).of_le
      (mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))).ftaylorSeries.hasFTaylorSeriesUpToOn _
  have hint_taylor := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := (2 : ℕ∞))
    Metric.isOpen_ball (by simpa using hp_meas) (by simpa using hp_bound)
    (by simpa using hbound_int) hp_taylor
  rw [show (fun u : E ↦ ∫ x : E, smoothAbs ε ⟪u, x⟫_ℝ ∂μ) = fun u : E ↦ ∫ x : E, F u x ∂μ
    from funext fun u ↦ by simp only [F, real_inner_comm]]
  exact hint_taylor.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

private lemma inner_matrix_toEuclideanLin_eq_transpose {d p : ℕ} (A : Matrix (Fin d) (Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin p)) :
    ⟪w, A.toEuclideanLin z⟫_ℝ = ⟪Aᵀ.toEuclideanLin w, z⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Population Gaussian orthogonal WGAN objective (`sec:wgans`, eq. in lines 946–948):
`f(x, y) = E[D_y(φ_data)] - E[D_y(A_x Z)]`. -/
def gaussianWGANObj {d k p : ℕ} (ε : ℝ) (muData : Measure (EuclideanSpace ℝ (Fin d)))
    (muZ : Measure (EuclideanSpace ℝ (Fin p))) (A : Matrix (Fin d) (Fin p) ℝ)
    (y : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : ℝ :=
  (∫ ϕ : EuclideanSpace ℝ (Fin d), gaussianWGANDisc ε y.1 y.2 ϕ ∂muData) -
    (∫ z : EuclideanSpace ℝ (Fin p), gaussianWGANDisc ε y.1 y.2 (A.toEuclideanLin z) ∂muZ)

theorem gaussianWGANObj_def {d k p : ℕ} (ε : ℝ) (muData : Measure (EuclideanSpace ℝ (Fin d)))
    (muZ : Measure (EuclideanSpace ℝ (Fin p))) (A : Matrix (Fin d) (Fin p) ℝ)
    (y : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    gaussianWGANObj ε muData muZ A y =
      (∫ ϕ : EuclideanSpace ℝ (Fin d), gaussianWGANDisc ε y.1 y.2 ϕ ∂muData) -
        (∫ z : EuclideanSpace ℝ (Fin p), gaussianWGANDisc ε y.1 y.2 (A.toEuclideanLin z) ∂muZ) :=
  rfl

/-- **Joint `C^2` smoothness of the population Gaussian orthogonal WGAN objective** (`sec:wgans`,
line 949): when `ε ≠ 0` and both `muData` and `muZ` are finite measures with finite second
moments, `(A, (W, v)) ↦ gaussianWGANObj ε muData muZ (Matrix.of A) (W, v)` is `C^2` on `M₁ × M₂`. -/
theorem contMDiff_gaussianWGANObj {d k₀ p : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {muData : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure muData]
    (hData2 : Integrable (fun ϕ : EuclideanSpace ℝ (Fin d) ↦ ‖ϕ‖ ^ 2) muData)
    {muZ : Measure (EuclideanSpace ℝ (Fin p))} [IsFiniteMeasure muZ]
    (hZ2 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖ ^ 2) muZ) :
    ContMDiff
      (𝓘(ℝ, Fin d → Fin p → ℝ).prod (𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)).prod (𝓡 k₀))) 𝓘(ℝ) 2
      (fun q : (Fin d → Fin p → ℝ) ×
          (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1) ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (k₀ + 1))) 1) ↦
        gaussianWGANObj ε muData muZ (Matrix.of q.1) q.2) := by
  let Q := (Fin d → Fin p → ℝ) × (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k₀ + 1))) 1)
  have hData1 := integrable_of_norm_sq hData2; have hZ1 := integrable_of_norm_sq hZ2
  have hrewrite : ∀ q : Q, gaussianWGANObj ε muData muZ (Matrix.of q.1) q.2 =
      (∑ i : Fin (k₀ + 1),
        (∫ ϕ : EuclideanSpace ℝ (Fin d), smoothAbs ε ⟪q.2.1.1 i, ϕ⟫_ℝ ∂muData) *
          (q.2.2 : EuclideanSpace ℝ (Fin (k₀ + 1))) i) -
      (∑ i : Fin (k₀ + 1),
        (∫ z : EuclideanSpace ℝ (Fin p),
          smoothAbs ε ⟪(Matrix.of fun j i ↦ q.1 i j).toEuclideanLin (q.2.1.1 i), z⟫_ℝ ∂muZ) *
          (q.2.2 : EuclideanSpace ℝ (Fin (k₀ + 1))) i) := by
    intro ⟨A, W, v⟩; rw [gaussianWGANObj_def]; congr 1
    · rw [show (fun ϕ ↦ gaussianWGANDisc ε W v ϕ) = fun ϕ ↦ ∑ i : Fin (k₀ + 1),
          smoothAbs ε ⟪W.1 i, ϕ⟫_ℝ * (v : EuclideanSpace ℝ (Fin (k₀ + 1))) i by
          ext ϕ; simp [gaussianWGANDisc, PiLp.inner_apply, mul_comm],
        integral_finsetSum _ fun i _ ↦ (integrable_smoothAbs_inner hData1 ε (W.1 i)).mul_const _]
      exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
    · rw [show (fun z ↦ gaussianWGANDisc ε W v ((Matrix.of A).toEuclideanLin z)) =
          fun z ↦ ∑ i : Fin (k₀ + 1),
            smoothAbs ε ⟪(Matrix.of fun j i ↦ A i j).toEuclideanLin (W.1 i), z⟫_ℝ *
              (v : EuclideanSpace ℝ (Fin (k₀ + 1))) i by
          ext z; rw [gaussianWGANDisc_def, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply,
            starRingEnd_apply, star_trivial, inner_matrix_toEuclideanLin_eq_transpose]; rfl,
        integral_finsetSum _ fun i _ ↦ (integrable_smoothAbs_inner hZ1 ε
          ((Matrix.of fun j i ↦ A i j).toEuclideanLin (W.1 i))).mul_const _]
      exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
  simp_rw [hrewrite]
  let Iall := 𝓘(ℝ, Fin d → Fin p → ℝ).prod (𝓘(ℝ, stiefelCoordSpace d (k₀ + 1)).prod (𝓡 k₀))
  have hW : ContMDiff Iall 𝓘(ℝ, Fin (k₀ + 1) → EuclideanSpace ℝ (Fin d)) ∞
      (fun q : Q ↦ (q.2.1 : Fin (k₀ + 1) → EuclideanSpace ℝ (Fin d))) :=
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin d)) (k₀ + 1)).comp
      (contMDiff_fst.comp contMDiff_snd)
  have hv : ContMDiff Iall 𝓘(ℝ, EuclideanSpace ℝ (Fin (k₀ + 1))) ∞
      (fun q : Q ↦ (q.2.2 : EuclideanSpace ℝ (Fin (k₀ + 1)))) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_snd)
  have hAt : ContMDiff Iall 𝓘(ℝ, Fin p → Fin d → ℝ) ∞ (fun q : Q ↦ fun j i ↦ q.1 i j) :=
    (contDiff_pi.2 fun j ↦ contDiff_pi.2 fun i ↦ (contDiff_apply ℝ (fun _ : Fin p ↦ ℝ) j).comp
      (contDiff_apply ℝ (fun _ : Fin d ↦ Fin p → ℝ) i)).contMDiff.comp contMDiff_fst
  have h2le : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hmul : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  have hIdata := (contDiff_integral_smoothAbs_inner hData2 hε).contMDiff
  have hIz := (contDiff_integral_smoothAbs_inner hZ2 hε).contMDiff
  have hWi (i : Fin (k₀ + 1)) : ContMDiff Iall 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun q : Q ↦ q.2.1.1 i) :=
    (contDiff_apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin d)) i).contMDiff.comp hW
  have hvi (i : Fin (k₀ + 1)) : ContMDiff Iall 𝓘(ℝ) ∞
      (fun q : Q ↦ (q.2.2 : EuclideanSpace ℝ (Fin (k₀ + 1))) i) :=
    (contDiff_euclideanSpace_coord (k₀ + 1) i).contMDiff.comp hv
  exact ContMDiff.sub
    (ContMDiff.sum fun i _ ↦ hmul.comp
      ((hIdata.comp ((hWi i).of_le h2le)).prodMk_space ((hvi i).of_le h2le)))
    (ContMDiff.sum fun i _ ↦ hmul.comp
      ((hIz.comp ((contMDiff_apply_funMatrix hAt (hWi i)).of_le h2le)).prodMk_space
        ((hvi i).of_le h2le)))

/-- Standard orthonormal `k`-frame embedded in `EuclideanSpace ℝ (Fin d)` for `k ≤ d`. -/
def stiefelStandardFrame {d k : ℕ} (hkd : k ≤ d) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k :=
  ⟨fun i ↦ EuclideanSpace.single (Fin.castLE hkd i) (1 : ℝ), TauCeti.mem_stiefel_iff.mpr
    (EuclideanSpace.orthonormal_single.comp (Fin.castLE hkd) (Fin.castLE_injective hkd))⟩

/-- Covariance matrix `Σ = diag(1, 2², 3², 4², 0.01)` of the Gaussian WGAN experiment
(`sec:wgans`, lines 970–971). -/
def gaussianWGAN_sigma : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![1, (2 : ℝ) ^ 2, (3 : ℝ) ^ 2, (4 : ℝ) ^ 2, (1 / 100 : ℝ)]

theorem gaussianWGAN_sigma_posDef : gaussianWGAN_sigma.PosDef := by
  rw [gaussianWGAN_sigma, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

theorem gaussianWGAN_sigma_isHermitian : gaussianWGAN_sigma.IsHermitian :=
  gaussianWGAN_sigma_posDef.isHermitian

theorem gaussianWGAN_sigma_eigenvalues :
    Set.range gaussianWGAN_sigma_isHermitian.eigenvalues = {1 / 100, 1, 4, 9, 16} := by
  rw [← gaussianWGAN_sigma_isHermitian.spectrum_real_eq_range_eigenvalues, gaussianWGAN_sigma,
    spectrum_diagonal]
  ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num; tauto

/-- **Concrete domain example for the Gaussian WGAN experiment** (`sec:wgans`, lines 970–979,
`d = 5, p = 4, k = 5, ε = 10⁻⁶`): inhabits `St(5, 5)` and `S⁴`, certifies `Σ.PosDef` with
eigenvalues `{0.01, 1, 4, 9, 16}`, `1`-Lipschitzness, smoothness, and nontrivial evaluation. -/
theorem gaussianWGAN_d5_p4_example :
    let ε : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let W₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 5)) 5 := stiefelStandardFrame le_rfl
    let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let A₀ : Matrix (Fin 5) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    gaussianWGAN_sigma.PosDef ∧
      Set.range gaussianWGAN_sigma_isHermitian.eigenvalues = {1 / 100, 1, 4, 9, 16} ∧
      LipschitzWith 1 (gaussianWGANDisc ε W₀ v₀) ∧ ContDiff ℝ ∞ (gaussianWGANDisc ε W₀ v₀) ∧
      1 < gaussianWGANDisc ε W₀ v₀ (A₀.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))) := by
  intro ε W₀ v₀ A₀; have hε : ε ≠ 0 := by norm_num
  refine ⟨gaussianWGAN_sigma_posDef, gaussianWGAN_sigma_eigenvalues,
    lipschitzWith_gaussianWGANDisc _ W₀ v₀, contDiff_gaussianWGANDisc_phi hε W₀ v₀, ?_⟩
  have hA₀ : A₀.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ)) =
      EuclideanSpace.single 0 (1 : ℝ) := by ext i; fin_cases i <;> simp [A₀, Matrix.toLpLin_apply]
  rw [hA₀, gaussianWGANDisc_def, EuclideanSpace.inner_single_left]
  simp only [W₀, stiefelStandardFrame, Fin.castLE_rfl, EuclideanSpace.inner_single_left,
    PiLp.single_apply, starRingEnd_apply, star_one, one_mul, smoothAbs_def]
  exact Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))

end GaussianWGAN

/-! ### 4. Hybrid Scattering CNN Discriminator, Smooth Scattering, and WGAN Angle -/

section ScatteringCNN

/-- Canonical product equivalence `Fin a × Fin b × Fin c ≃ Fin (a * b * c)` for tensor
reshaping (`I × n × n`, `I × k × k`, `J × N × N`). -/
def tripleEquiv (a b c : ℕ) : Fin a × Fin b × Fin c ≃ Fin (a * b * c) :=
  (Equiv.prodAssoc (Fin a) (Fin b) (Fin c)).symm.trans
    (((finProdFinEquiv (m := a) (n := b)).prodCongr (Equiv.refl (Fin c))).trans finProdFinEquiv)

/-- 1D zero-padded strided convolution source index lookup. -/
def conv1dIndex? (n stride pad r dr : ℕ) : Option (Fin n) :=
  let s := r * stride + dr
  if h : pad ≤ s ∧ s - pad < n then some ⟨s - pad, h.2⟩ else none

/-- Spatial overlap multiplier `⌈k / stride⌉ = (k + stride - 1) / stride` per 1D axis. -/
def conv2dOverlapFactor (k stride : ℕ) : ℕ := (k + stride - 1) / stride

private lemma le_conv2dOverlapFactor_mul {k stride : ℕ} (hstride : 0 < stride) :
    k ≤ conv2dOverlapFactor k stride * stride := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · have hlt := Nat.lt_div_mul_add hstride (a := k + stride - 1)
    change k + stride - 1 < conv2dOverlapFactor k stride * stride + stride at hlt; omega

private lemma conv1d_fiber_card_le (n N k stride pad : ℕ) (hstride : 0 < stride) (ir : Fin n) :
    (Finset.univ.filter (fun p : Fin N × Fin k ↦
      conv1dIndex? n stride pad p.1.1 p.2.1 = some ir)).card ≤ conv2dOverlapFactor k stride := by
  let S := Finset.univ.filter fun p : Fin N × Fin k ↦
    conv1dIndex? n stride pad p.1.1 p.2.1 = some ir
  have hmem : ∀ {p : Fin N × Fin k}, p ∈ S → p.1.1 * stride + p.2.1 = pad + ir.1 := fun hp ↦ by
    have h2 := (Finset.mem_filter.mp hp).2; dsimp only [conv1dIndex?] at h2
    split_ifs at h2; simp only [Option.some.injEq, Fin.ext_iff] at h2; omega
  change S.card ≤ conv2dOverlapFactor k stride
  rcases S.eq_empty_or_nonempty with hne | hne
  · simp [hne]
  · have hinj : Set.InjOn (fun p : Fin N × Fin k ↦ p.1.1) S := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := hmem hp₁; have h2 := hmem hp₂; dsimp only at heq
      ext <;> [exact heq; (rw [heq] at h1; omega)]
    let T := S.image fun p : Fin N × Fin k ↦ p.1.1; have hTne : T.Nonempty := hne.image _
    obtain ⟨p₀, hp₀S, hp₀r⟩ := Finset.mem_image.mp (T.min'_mem hTne)
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card (t := Finset.Ico (T.min' hTne)
        (T.min' hTne + conv2dOverlapFactor k stride)) fun r hr ↦ ?_).trans (by simp)
    obtain ⟨p, hpS, hpr⟩ := Finset.mem_image.mp hr
    refine Finset.mem_Ico.mpr ⟨T.min'_le r hr, by_contra fun hge ↦ ?_⟩
    rw [not_lt] at hge
    have hmul := Nat.mul_le_mul_right stride (hpr ▸ hge)
    have hk := le_conv2dOverlapFactor_mul (k := k) hstride
    have := hmem hp₀S; have := hmem hpS; have := p₀.2.2; nlinarith

/-- Extracted `I × k × k` spatial patch centered at output pixel `(r, c)` with stride `stride`
and zero padding `pad`. -/
def conv2dPatch {I n k : ℕ} (stride pad r c : ℕ)
    (x : EuclideanSpace ℝ (Fin (I * n * n))) : EuclideanSpace ℝ (Fin (I * k * k)) :=
  WithLp.toLp 2 fun idx ↦
    let ⟨ch, dr, dc⟩ := (tripleEquiv I k k).symm idx
    match conv1dIndex? n stride pad r dr.1, conv1dIndex? n stride pad c dc.1 with
    | some ir, some ic => x (tripleEquiv I n n (ch, ir, ic))
    | _, _ => 0

/-- Continuous linear map extracting the `(r, c)` spatial patch. -/
def conv2dPatchLin {I n k : ℕ} (stride pad r c : ℕ) :
    EuclideanSpace ℝ (Fin (I * n * n)) →L[ℝ] EuclideanSpace ℝ (Fin (I * k * k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := conv2dPatch stride pad r c
      map_add' := fun x y ↦ by
        ext idx; simp only [conv2dPatch, PiLp.add_apply, WithLp.ofLp_toLp]
        cases conv1dIndex? n stride pad r ((tripleEquiv I k k).symm idx).2.1.1 <;>
          cases conv1dIndex? n stride pad c ((tripleEquiv I k k).symm idx).2.2.1 <;> simp
      map_smul' := fun a x ↦ by
        ext idx; simp only [conv2dPatch, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]
        cases conv1dIndex? n stride pad r ((tripleEquiv I k k).symm idx).2.1.1 <;>
          cases conv1dIndex? n stride pad c ((tripleEquiv I k k).symm idx).2.2.1 <;> simp }

private lemma conv2d_sum_factor {I n N k : ℕ} (a b : Fin N × Fin k → Fin n → ℝ)
    (w : Fin I → Fin n → Fin n → ℝ) :
    (∑ r : Fin N, ∑ c : Fin N, ∑ ch : Fin I, ∑ dr : Fin k, ∑ dc : Fin k,
      ∑ ir : Fin n, ∑ ic : Fin n, a (r, dr) ir * b (c, dc) ic * w ch ir ic) =
      ∑ ch : Fin I, ∑ ir : Fin n, ∑ ic : Fin n,
        (∑ p : Fin N × Fin k, a p ir) * (∑ q : Fin N × Fin k, b q ic) * w ch ir ic := by
  have hrhs : (∑ ch : Fin I, ∑ ir : Fin n, ∑ ic : Fin n,
      (∑ p : Fin N × Fin k, a p ir) * (∑ q : Fin N × Fin k, b q ic) * w ch ir ic) =
      ∑ ch : Fin I, ∑ ir : Fin n, ∑ ic : Fin n, ∑ c : Fin N, ∑ dc : Fin k,
        ∑ r : Fin N, ∑ dr : Fin k, a (r, dr) ir * b (c, dc) ic * w ch ir ic := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [hrhs]
  let e : Fin N × Fin N × Fin I × Fin k × Fin k × Fin n × Fin n ≃
      Fin I × Fin n × Fin n × Fin N × Fin k × Fin N × Fin k :=
    { toFun := fun ⟨r, c, ch, dr, dc, ir, ic⟩ ↦ ⟨ch, ir, ic, c, dc, r, dr⟩
      invFun := fun ⟨ch, ir, ic, c, dc, r, dr⟩ ↦ ⟨r, c, ch, dr, dc, ir, ic⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl }
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
    (fun x ↦ a (x.1, x.2.2.2.1) x.2.2.2.2.2.1 * b (x.2.1, x.2.2.2.2.1) x.2.2.2.2.2.2 *
      w x.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun y ↦ a (y.2.2.2.2.2.1, y.2.2.2.2.2.2) y.2.1 * b (y.2.2.2.1, y.2.2.2.2.1) y.2.2.1 *
      w y.1 y.2.1 y.2.2.1)
    fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl

private lemma sum_norm_conv2dPatch_sq_le {I n N k stride pad : ℕ} (hstride : 0 < stride)
    (x : EuclideanSpace ℝ (Fin (I * n * n))) :
    ∑ r : Fin N, ∑ c : Fin N, ‖conv2dPatch (I := I) (n := n) (k := k) stride pad r.1 c.1 x‖ ^ 2 ≤
      (conv2dOverlapFactor k stride : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  classical
  let a : Fin N × Fin k → Fin n → ℝ := fun p ir ↦
    if conv1dIndex? n stride pad p.1.1 p.2.1 = some ir then 1 else 0
  have hterm : ∀ r c : Fin N,
      ‖conv2dPatch (I := I) (n := n) (k := k) stride pad r.1 c.1 x‖ ^ 2 =
        ∑ ch : Fin I, ∑ dr : Fin k, ∑ dc : Fin k, ∑ ir : Fin n, ∑ ic : Fin n,
          a (r, dr) ir * a (c, dc) ic * x (tripleEquiv I n n (ch, ir, ic)) ^ 2 := by
    intro r c; rw [EuclideanSpace.real_norm_sq_eq,
      ← Equiv.sum_comp (tripleEquiv I k k) (fun idx ↦ conv2dPatch stride pad r.1 c.1 x idx ^ 2)]
    simp only [conv2dPatch, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ch _ ↦ Finset.sum_congr rfl fun dr _ ↦
      Finset.sum_congr rfl fun dc _ ↦ ?_
    cases h₁ : conv1dIndex? n stride pad r.1 dr.1 <;>
      cases h₂ : conv1dIndex? n stride pad c.1 dc.1 <;> simp [a, h₁, h₂]
  simp_rw [hterm]
  rw [conv2d_sum_factor a a (fun ch ir ic ↦ x (tripleEquiv I n n (ch, ir, ic)) ^ 2)]
  have hle_M : ∀ z : Fin n, ∑ p : Fin N × Fin k, a p z ≤ (conv2dOverlapFactor k stride : ℝ) := by
    intro z
    rw [show (∑ p : Fin N × Fin k, a p z) = ((Finset.univ.filter (fun p : Fin N × Fin k ↦
      conv1dIndex? n stride pad p.1.1 p.2.1 = some z)).card : ℝ) from by simp [a]]
    exact_mod_cast conv1d_fiber_card_le n N k stride pad hstride z
  calc ∑ ch : Fin I, ∑ ir : Fin n, ∑ ic : Fin n, _
      ≤ ∑ ch : Fin I, ∑ ir : Fin n, ∑ ic : Fin n,
          (conv2dOverlapFactor k stride : ℝ) ^ 2 * x (tripleEquiv I n n (ch, ir, ic)) ^ 2 := by
        refine Finset.sum_le_sum fun ch _ ↦ Finset.sum_le_sum fun ir _ ↦
          Finset.sum_le_sum fun ic _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [sq]; exact mul_le_mul (hle_M ir) (hle_M ic)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
    _ = (conv2dOverlapFactor k stride : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]; rw [EuclideanSpace.real_norm_sq_eq,
          ← Equiv.sum_comp (tripleEquiv I n n) (fun idx ↦ x idx ^ 2), Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]

/-- **Strided 2D orthogonal convolution layer** (`sec:wgans`, lines 995–1000; `app:DCGANdisc`,
lines 3038–3044): maps `I × n × n` features to `J × N × N` features using a kernel
`W : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J`. -/
def conv2dLin {I J : ℕ} (n N k stride pad : ℕ)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J) :
    EuclideanSpace ℝ (Fin (I * n * n)) →L[ℝ] EuclideanSpace ℝ (Fin (J * N * N)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun idx ↦
        let ⟨j, r, c⟩ := (tripleEquiv J N N).symm idx
        ⟪W.1 j, conv2dPatchLin stride pad r.1 c.1 x⟫_ℝ
      map_add' := fun x y ↦ by ext idx; simp [map_add, inner_add_right]
      map_smul' := fun a x ↦ by ext idx; simp [map_smul, inner_smul_right] }

@[simp]
theorem conv2dLin_apply {I J : ℕ} (n N k stride pad : ℕ)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J)
    (x : EuclideanSpace ℝ (Fin (I * n * n))) (idx : Fin (J * N * N)) :
    conv2dLin n N k stride pad W x idx =
      let ⟨j, r, c⟩ := (tripleEquiv J N N).symm idx
      ⟪W.1 j, conv2dPatch stride pad r.1 c.1 x⟫_ℝ := rfl

/-- **Norm and overlap Lipschitz bound for orthogonal 2D convolution**: for `0 < stride`,
`‖conv2dLin n N k stride pad W x‖ ≤ ⌈k / stride⌉ * ‖x‖`. -/
theorem norm_conv2dLin_le {I J : ℕ} (n N k stride pad : ℕ) (hstride : 0 < stride)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J)
    (x : EuclideanSpace ℝ (Fin (I * n * n))) :
    ‖conv2dLin n N k stride pad W x‖ ≤ (conv2dOverlapFactor k stride : ℝ) * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Equiv.sum_comp (tripleEquiv J N N) (fun idx ↦ conv2dLin n N k stride pad W x idx ^ 2),
    Fintype.sum_prod_type]
  simp only [conv2dLin_apply, Equiv.symm_apply_apply]
  have hswap : (∑ j : Fin J, ∑ p : Fin N × Fin N,
      ⟪W.1 j, conv2dPatch stride pad p.1.1 p.2.1 x⟫_ℝ ^ 2) =
      ∑ r : Fin N, ∑ c : Fin N, ‖stiefelInnerFeature W (conv2dPatch stride pad r.1 c.1 x)‖ ^ 2 := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]; simp [stiefelInnerFeature_apply]
  rw [hswap, mul_pow]
  exact (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_stiefelInnerFeature_le W _) 2).trans
    (sum_norm_conv2dPatch_sq_le hstride x)

theorem opNorm_conv2dLin_le {I J : ℕ} (n N k stride pad : ℕ) (hstride : 0 < stride)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J) :
    ‖conv2dLin (I := I) n N k stride pad W‖ ≤ (conv2dOverlapFactor k stride : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x ↦
    norm_conv2dLin_le n N k stride pad hstride W x

theorem lipschitzWith_conv2dLin {I J : ℕ} (n N k stride pad : ℕ) (hstride : 0 < stride)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J) :
    LipschitzWith (conv2dOverlapFactor k stride : NNReal) (conv2dLin (I := I) n N k stride pad W) :=
  (conv2dLin n N k stride pad W).lipschitzWith.weaken
    (by exact_mod_cast opNorm_conv2dLin_le n N k stride pad hstride W)

/-- Joint `C^∞` smoothness of `(W, x) ↦ conv2dLin n N k stride pad W x`. -/
theorem contMDiff_conv2dLin {I J : ℕ} (n N k stride pad : ℕ) :
    ContMDiff
      (𝓘(ℝ, stiefelCoordSpace (I * k * k) J).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (I * n * n))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (J * N * N))) ∞
      (fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J ×
          EuclideanSpace ℝ (Fin (I * n * n)) ↦ conv2dLin n N k stride pad p.1 p.2) := by
  let P := TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J ×
      EuclideanSpace ℝ (Fin (I * n * n))
  let Iall := 𝓘(ℝ, stiefelCoordSpace (I * k * k) J).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (I * n * n)))
  have hW : ContMDiff Iall 𝓘(ℝ, Fin J → EuclideanSpace ℝ (Fin (I * k * k))) ∞
      (fun p : P ↦ (p.1 : Fin J → EuclideanSpace ℝ (Fin (I * k * k)))) :=
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J).comp contMDiff_fst
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).contMDiff.comp
    (contMDiff_pi_module_iff.2 fun idx ↦ ?_)
  let t := (tripleEquiv J N N).symm idx
  exact contDiff_inner.contMDiff.comp
    (((contDiff_apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin (I * k * k))) t.1).contMDiff.comp
      hW).prodMk_space
      ((conv2dPatchLin stride pad t.2.1.1 t.2.2.1).contDiff.contMDiff.comp contMDiff_snd))

/-- Output channel index `j : Fin J` of a flattened `J × N × N` convolutional feature index. -/
def scatteringOutChannel {J N : ℕ} (idx : Fin (J * N * N)) : Fin J :=
  ((tripleEquiv J N N).symm idx).1

/-- **Hybrid Scattering CNN Discriminator** (`sec:wgans`, line 990; `app:DCGANdisc`, line 2997):
`D_y(φ) = ⟨v_y, σ(T(W_y)(P(φ)) + b_y)⟩` where `σ = smoothReLU ε`, `P` is the scattering
transform, `T(W_y)` is the orthogonal convolutional layer, `b_y ∈ ℝ^J` is the per-channel bias
broadcast across `N × N` spatial sites, and `v_y ∈ S^{J N² - 1}`. -/
def scatteringWGANDisc {d featDim kerDim J N : ℕ} (ε : ℝ)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin featDim))
    (T : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J →
      EuclideanSpace ℝ (Fin featDim) →L[ℝ] EuclideanSpace ℝ (Fin (J * N * N)))
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J) (b : EuclideanSpace ℝ (Fin J))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (J * N * N))) 1)
    (ϕ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪(v : EuclideanSpace ℝ (Fin (J * N * N))),
    WithLp.toLp 2 fun idx ↦ smoothReLU ε ((T W (P ϕ)) idx + b (scatteringOutChannel idx))⟫_ℝ

theorem scatteringWGANDisc_def {d featDim kerDim J N : ℕ} (ε : ℝ)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin featDim))
    (T : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J →
      EuclideanSpace ℝ (Fin featDim) →L[ℝ] EuclideanSpace ℝ (Fin (J * N * N)))
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J) (b : EuclideanSpace ℝ (Fin J))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (J * N * N))) 1)
    (ϕ : EuclideanSpace ℝ (Fin d)) :
    scatteringWGANDisc ε P T W b v ϕ = ⟪(v : EuclideanSpace ℝ (Fin (J * N * N))),
      WithLp.toLp 2 fun idx ↦
        smoothReLU ε ((T W (P ϕ)) idx + b (scatteringOutChannel idx))⟫_ℝ := rfl

/-- General Lipschitz bound for `scatteringWGANDisc`: when `P` is `L_P`-Lipschitz and `‖T W‖ ≤ L_T`,
`scatteringWGANDisc ε P T W b v` is `(L_T * L_P)`-Lipschitz. -/
theorem lipschitzWith_scatteringWGANDisc {d featDim kerDim J N : ℕ} (ε : ℝ)
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin featDim)} {L_P L_T : NNReal}
    (hP : LipschitzWith L_P P)
    (T : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J →
      EuclideanSpace ℝ (Fin featDim) →L[ℝ] EuclideanSpace ℝ (Fin (J * N * N)))
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J)
    (hT : ‖T W‖ ≤ (L_T : ℝ)) (b : EuclideanSpace ℝ (Fin J))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (J * N * N))) 1) :
    LipschitzWith (L_T * L_P) (scatteringWGANDisc ε P T W b v) := by
  refine LipschitzWith.of_dist_le_mul fun ϕ₁ ϕ₂ ↦ ?_
  let u₁ := T W (P ϕ₁) + WithLp.toLp 2 fun idx ↦ b (scatteringOutChannel idx)
  let u₂ := T W (P ϕ₂) + WithLp.toLp 2 fun idx ↦ b (scatteringOutChannel idx)
  rw [Real.dist_eq, scatteringWGANDisc_def, scatteringWGANDisc_def, ← inner_sub_right]
  have h1 := abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin (J * N * N)))
    ((WithLp.toLp 2 fun idx ↦ smoothReLU ε (u₁ idx)) -
      WithLp.toLp 2 fun idx ↦ smoothReLU ε (u₂ idx))
  rw [norm_eq_of_mem_sphere v, one_mul] at h1
  have hσ := (lipschitzWith_euclideanSpace_map (lipschitzWith_smoothReLU ε)).dist_le_mul u₁ u₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, show u₁ - u₂ = T W (P ϕ₁ - P ϕ₂) from
    by simp only [u₁, u₂, add_sub_add_right_eq_sub, map_sub]] at hσ
  calc _ ≤ _ := h1.trans hσ
    _ ≤ (L_T : ℝ) * ‖P ϕ₁ - P ϕ₂‖ :=
      ((T W).le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    _ ≤ ((L_T * L_P : NNReal) : ℝ) * dist ϕ₁ ϕ₂ := by
      rw [NNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hP.dist_le_mul ϕ₁ ϕ₂)
        L_T.coe_nonneg

/-- Concrete overlap-bounded Lipschitz constant `⌈k / stride⌉` for the Scattering-Conv2D WGAN
discriminator when `P` is `1`-Lipschitz. -/
theorem lipschitzWith_scatteringWGANDisc_conv2d {d I n N k stride pad J : ℕ} (ε : ℝ)
    (hstride : 0 < stride)
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (I * n * n))} (hP : LipschitzWith 1 P)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J) (b : EuclideanSpace ℝ (Fin J))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (J * N * N))) 1) :
    LipschitzWith (conv2dOverlapFactor k stride : NNReal)
      (scatteringWGANDisc ε P (conv2dLin n N k stride pad) W b v) := by
  simpa using lipschitzWith_scatteringWGANDisc ε hP (conv2dLin n N k stride pad) W
    (L_T := (conv2dOverlapFactor k stride : NNReal))
    (by simpa using opNorm_conv2dLin_le n N k stride pad hstride W) b v

/-- **Joint `C^∞` smoothness of `scatteringWGANDisc`** in `(W, b, v, ϕ)` when `ε ≠ 0`, `P` is
`C^∞`, and `(W, u) ↦ T W u` is jointly `C^∞`. -/
theorem contMDiff_scatteringWGANDisc {d featDim kerDim J N m₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (J * N * N))) = m₀ + 1)]
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin featDim)} (hP : ContDiff ℝ ∞ P)
    {T : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J →
      EuclideanSpace ℝ (Fin featDim) →L[ℝ] EuclideanSpace ℝ (Fin (J * N * N))}
    (hT : ContMDiff
      (𝓘(ℝ, stiefelCoordSpace kerDim J).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin featDim)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (J * N * N))) ∞
      (fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J ×
          EuclideanSpace ℝ (Fin featDim) ↦ T p.1 p.2)) :
    ContMDiff
      (((𝓘(ℝ, stiefelCoordSpace kerDim J).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin J))).prod
        (𝓡 m₀)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 𝓘(ℝ) ∞
      (fun q : ((TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J ×
          EuclideanSpace ℝ (Fin J)) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (J * N * N))) 1) ×
          EuclideanSpace ℝ (Fin d) ↦
        scatteringWGANDisc ε P T q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let Q := ((TauCeti.stiefel (EuclideanSpace ℝ (Fin kerDim)) J × EuclideanSpace ℝ (Fin J)) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (J * N * N))) 1) × EuclideanSpace ℝ (Fin d)
  let Iall := ((𝓘(ℝ, stiefelCoordSpace kerDim J).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin J))).prod
    (𝓡 m₀)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  have hTW : ContMDiff Iall 𝓘(ℝ, EuclideanSpace ℝ (Fin (J * N * N))) ∞
      (fun q : Q ↦ T q.1.1.1 (P q.2)) :=
    hT.comp ((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
      (hP.contMDiff.comp contMDiff_snd))
  have hbias : ContMDiff Iall 𝓘(ℝ, EuclideanSpace ℝ (Fin (J * N * N))) ∞
      (fun q : Q ↦ WithLp.toLp 2 fun idx ↦ q.1.1.2 (scatteringOutChannel idx)) :=
    (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).contMDiff.comp (contMDiff_pi_module_iff.2 fun idx ↦
      (contDiff_euclideanSpace_coord J (scatteringOutChannel idx)).contMDiff.comp
        (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst)))
  have hσ : ContMDiff Iall 𝓘(ℝ, EuclideanSpace ℝ (Fin (J * N * N))) ∞
      (fun q : Q ↦ WithLp.toLp 2 fun idx ↦
        smoothReLU ε ((T q.1.1.1 (P q.2)) idx + q.1.1.2 (scatteringOutChannel idx))) :=
    (PiLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).contMDiff.comp (contMDiff_pi_module_iff.2 fun idx ↦
      (contDiff_smoothReLU hε).contMDiff.comp
        ((contDiff_euclideanSpace_coord (J * N * N) idx).contMDiff.comp (hTW.add hbias)))
  exact contDiff_inner.contMDiff.comp
    ((contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)).prodMk_space hσ)

/-- Joint `C^∞` smoothness of the Scattering-Conv2D discriminator in `(W, b, v, ϕ)`. -/
theorem contMDiff_scatteringWGANDisc_conv2d {d I n N k stride pad J m₀ : ℕ} {ε : ℝ}
    (hε : ε ≠ 0) [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (J * N * N))) = m₀ + 1)]
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (I * n * n))} (hP : ContDiff ℝ ∞ P) :
    ContMDiff
      (((𝓘(ℝ, stiefelCoordSpace (I * k * k) J).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin J))).prod
        (𝓡 m₀)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 𝓘(ℝ) ∞
      (fun q : ((TauCeti.stiefel (EuclideanSpace ℝ (Fin (I * k * k))) J ×
          EuclideanSpace ℝ (Fin J)) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (J * N * N))) 1) ×
          EuclideanSpace ℝ (Fin d) ↦
        scatteringWGANDisc ε P (conv2dLin n N k stride pad) q.1.1.1 q.1.1.2 q.1.2 q.2) :=
  contMDiff_scatteringWGANDisc hε hP (contMDiff_conv2dLin n N k stride pad)

/-- Isometric concatenation of two Euclidean vectors along `Fin (d₁ + d₂)`. -/
def concat2 {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) := WithLp.toLp 2 (Fin.addCases x y)

theorem concat2_norm_sq {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) : ‖concat2 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [concat2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

private lemma concat2_sub {d₁ d₂ : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d₁))
    (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    concat2 x₁ y₁ - concat2 x₂ y₂ = concat2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [concat2]

theorem contDiff_concat2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d₁ d₂ : ℕ}
    {f : E → EuclideanSpace ℝ (Fin d₁)} {g : E → EuclideanSpace ℝ (Fin d₂)}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ concat2 (f x) (g x)) := by
  refine (contDiff_piLp 2).2 fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa [concat2] using (contDiff_piLp 2).1 hf j
  · simpa [concat2] using (contDiff_piLp 2).1 hg j

/-- Single smooth complex-modulus wavelet scattering layer (`app:DCGANdisc`, lines 3005–3008):
`x ↦ (√(re(L x)_i² + im(L x)_i² + ε²))_i`. -/
def smoothScatteringBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (ε : ℝ) (L : E →L[ℝ] EuclideanSpace ℂ (Fin m)) (x : E) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ smoothModulus ε (L x i))

theorem contDiff_smoothScatteringBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {ε : ℝ} (hε : ε ≠ 0) (L : E →L[ℝ] EuclideanSpace ℂ (Fin m)) :
    ContDiff ℝ ∞ (smoothScatteringBlock ε L) :=
  (contDiff_piLp 2).2 fun i ↦
    (contDiff_smoothModulus hε).comp ((contDiff_piLp 2 (𝕜 := ℝ)).1 L.contDiff i)

theorem norm_smoothScatteringBlock_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ε : ℝ) (L : E →L[ℝ] EuclideanSpace ℂ (Fin m)) (x y : E) :
    ‖smoothScatteringBlock ε L x - smoothScatteringBlock ε L y‖ ≤ ‖L (x - y)‖ := by
  simpa only [smoothScatteringBlock, NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using
    (lipschitzWith_euclideanSpace_map (lipschitzWith_smoothModulus ε)).dist_le_mul (L x) (L y)

theorem lipschitzWith_smoothScatteringBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ε : ℝ) (L : E →L[ℝ] EuclideanSpace ℂ (Fin m)) :
    LipschitzWith ‖L‖₊ (smoothScatteringBlock ε L) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
    exact (norm_smoothScatteringBlock_sub_le ε L x y).trans
      (by simpa only [map_sub] using L.le_opNorm (x - y))

/-- **Smooth second-order complex-modulus wavelet scattering transform** (`app:DCGANdisc`,
lines 3005–3035): combines 0th-order low-pass `A₀`, 1st-order smooth-modulus features `A₁(U₁ x)`,
and 2nd-order smooth-modulus features `A₂(U₂(U₁ x))` into `Fin (d₀ + d₁ + d₂)`. -/
def smoothSecondOrderScattering {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {m₁ m₂ d₀ d₁ d₂ : ℕ} (ε : ℝ)
    (A₀ : E₀ →L[ℝ] EuclideanSpace ℝ (Fin d₀)) (L₁ : E₀ →L[ℝ] EuclideanSpace ℂ (Fin m₁))
    (A₁ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁))
    (L₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℂ (Fin m₂))
    (A₂ : EuclideanSpace ℝ (Fin m₂) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) (x : E₀) :
    EuclideanSpace ℝ (Fin (d₀ + d₁ + d₂)) :=
  let u₁ := smoothScatteringBlock ε L₁ x
  concat2 (concat2 (A₀ x) (A₁ u₁)) (A₂ (smoothScatteringBlock ε L₂ u₁))

theorem contDiff_smoothSecondOrderScattering {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {m₁ m₂ d₀ d₁ d₂ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (A₀ : E₀ →L[ℝ] EuclideanSpace ℝ (Fin d₀)) (L₁ : E₀ →L[ℝ] EuclideanSpace ℂ (Fin m₁))
    (A₁ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁))
    (L₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℂ (Fin m₂))
    (A₂ : EuclideanSpace ℝ (Fin m₂) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    ContDiff ℝ ∞ (smoothSecondOrderScattering ε A₀ L₁ A₁ L₂ A₂) :=
  let hu₁ := contDiff_smoothScatteringBlock hε L₁
  contDiff_concat2 (contDiff_concat2 A₀.contDiff (A₁.contDiff.comp hu₁))
    (A₂.contDiff.comp ((contDiff_smoothScatteringBlock hε L₂).comp hu₁))

/-- **Mallat energy-telescoping `1`-Lipschitz theorem for smooth second-order scattering**:
under Parseval/Littlewood-Paley frame energy bounds, `smoothSecondOrderScattering` is globally
`1`-Lipschitz. -/
theorem lipschitzWith_smoothSecondOrderScattering {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {m₁ m₂ d₀ d₁ d₂ : ℕ} (ε : ℝ)
    (A₀ : E₀ →L[ℝ] EuclideanSpace ℝ (Fin d₀)) (L₁ : E₀ →L[ℝ] EuclideanSpace ℂ (Fin m₁))
    (A₁ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁))
    (L₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℂ (Fin m₂))
    (A₂ : EuclideanSpace ℝ (Fin m₂) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (hE1 : ∀ x : E₀, ‖A₀ x‖ ^ 2 + ‖L₁ x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hE2 : ∀ u : EuclideanSpace ℝ (Fin m₁), ‖A₁ u‖ ^ 2 + ‖L₂ u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hE3 : ∀ w : EuclideanSpace ℝ (Fin m₂), ‖A₂ w‖ ^ 2 ≤ ‖w‖ ^ 2) :
    LipschitzWith 1 (smoothSecondOrderScattering ε A₀ L₁ A₁ L₂ A₂) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let u₁x := smoothScatteringBlock ε L₁ x; let u₁y := smoothScatteringBlock ε L₁ y
  have hsub : smoothSecondOrderScattering ε A₀ L₁ A₁ L₂ A₂ x -
      smoothSecondOrderScattering ε A₀ L₁ A₁ L₂ A₂ y =
      concat2 (concat2 (A₀ (x - y)) (A₁ (u₁x - u₁y)))
        (A₂ (smoothScatteringBlock ε L₂ u₁x - smoothScatteringBlock ε L₂ u₁y)) := by
    simp only [smoothSecondOrderScattering, concat2_sub, map_sub]; rfl
  rw [hsub, concat2_norm_sq, concat2_norm_sq]
  linarith [hE1 (x - y), hE2 (u₁x - u₁y),
    hE3 (smoothScatteringBlock ε L₂ u₁x - smoothScatteringBlock ε L₂ u₁y),
    pow_le_pow_left₀ (norm_nonneg _) (norm_smoothScatteringBlock_sub_le ε L₁ x y) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_smoothScatteringBlock_sub_le ε L₂ u₁x u₁y) 2]

private lemma smoothReLU_pos {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) : 0 < smoothReLU ε a := by
  have hlt : |a| < Real.sqrt (a ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right _ (sq_pos_of_ne_zero hε))
  rw [smoothReLU]; linarith [neg_abs_le a]

/-- Zeroth-order scattering linear projection (`81` channels) for `28 × 28` MNIST inputs. -/
def mnistA0 : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 81) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x ⟨i.1, by omega⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- First-order wavelet filter bank (`648` complex channels) for `28 × 28` MNIST inputs. -/
def mnistL1 : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℂ (Fin 648) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ (x ⟨81 + j.1, by omega⟩ : ℂ)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- First-order low-pass projection (`648` channels) for MNIST scattering. -/
def mnistA1 : EuclideanSpace ℝ (Fin 648) →L[ℝ] EuclideanSpace ℝ (Fin 648) :=
  (1 / Real.sqrt 2) • ContinuousLinearMap.id ℝ _

/-- Second-order wavelet filter bank (`1296` complex channels) for MNIST scattering. -/
def mnistL2 : EuclideanSpace ℝ (Fin 648) →L[ℝ] EuclideanSpace ℂ (Fin (648 + 648)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun j ↦
        if h : j.1 < 648 then (((1 / Real.sqrt 2) * u ⟨j.1, h⟩ : ℝ) : ℂ) else 0
      map_add' := fun _ _ ↦ by ext; simp only [PiLp.add_apply]; split_ifs <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by
        ext; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_left_comm] }

/-- Second-order low-pass projection (`1296` channels) for MNIST scattering. -/
def mnistA2 : EuclideanSpace ℝ (Fin (648 + 648)) →L[ℝ] EuclideanSpace ℝ (Fin 1296) :=
  ContinuousLinearMap.id ℝ _

private theorem fact_finrank_mnist_sphere :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (256 * 5 * 5))) = 6399 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

section MNISTExample

attribute [local instance] fact_finrank_mnist_sphere

/-- **Concrete MNIST / Fashion-MNIST Hybrid Scattering-CNN domain example** (`sec:wgans`,
lines 982–1001; `app:DCGANdisc`, lines 3017–3044): `d = 784` (`28 × 28`), `I = 25, n = 9`,
`k = 5, N = 5, stride = 2, pad = 2, J = 256, J N² = 6400`, with `LipschitzWith 3`, joint `C^∞`
smoothness, and positive non-degenerate evaluation. -/
theorem scatteringWGAN_mnist_example :
    let ε : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let P : EuclideanSpace ℝ (Fin 784) → EuclideanSpace ℝ (Fin (25 * 9 * 9)) :=
      smoothSecondOrderScattering (d₀ := 81) (d₁ := 648) (d₂ := 1296)
        ε mnistA0 mnistL1 mnistA1 mnistL2 mnistA2
    let W₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin (25 * 5 * 5))) 256 :=
      stiefelStandardFrame (by norm_num)
    let b₀ : EuclideanSpace ℝ (Fin 256) := 0
    let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (256 * 5 * 5))) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    LipschitzWith 1 P ∧ ContDiff ℝ ∞ P ∧
      LipschitzWith 3 (scatteringWGANDisc ε P (conv2dLin 9 5 5 2 2) W₀ b₀ v₀) ∧
      0 < scatteringWGANDisc ε P (conv2dLin 9 5 5 2 2) W₀ b₀ v₀
        (EuclideanSpace.single 0 (1 : ℝ)) ∧
      ContMDiff
        (((𝓘(ℝ, stiefelCoordSpace (25 * 5 * 5) 256).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 256))).prod
          (𝓡 6399)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 784))) 𝓘(ℝ) ∞
        (fun q : ((TauCeti.stiefel (EuclideanSpace ℝ (Fin (25 * 5 * 5))) 256 ×
            EuclideanSpace ℝ (Fin 256)) ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (256 * 5 * 5))) 1) ×
            EuclideanSpace ℝ (Fin 784) ↦
          scatteringWGANDisc ε P (conv2dLin 9 5 5 2 2) q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  intro ε P W₀ b₀ v₀; have hε : ε ≠ 0 := by norm_num
  have hE1 : ∀ x : EuclideanSpace ℝ (Fin 784), ‖mnistA0 x‖ ^ 2 + ‖mnistL1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x; rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl fun j _ ↦
        show ‖mnistL1 x j‖ ^ 2 = x ⟨81 + j.1, by omega⟩ ^ 2 by simp [mnistL1, Complex.norm_real]]
    let f : Fin (81 + 648) ↪ Fin 784 :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    rw [show ∑ i : Fin 81, mnistA0 x i ^ 2 + ∑ j : Fin 648, x ⟨81 + j.1, by omega⟩ ^ 2 =
        ∑ i : Fin (81 + 648), x (f i) ^ 2 from by rw [Fin.sum_univ_add]; rfl,
      ← Finset.sum_map Finset.univ f fun k ↦ x k ^ 2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hE2 : ∀ u : EuclideanSpace ℝ (Fin 648), ‖mnistA1 u‖ ^ 2 + ‖mnistL2 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro u
    have hA₁ : ‖mnistA1 u‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      simp [mnistA1, norm_smul, mul_pow, inv_pow, sq_abs, Real.sq_sqrt zero_le_two]
    have hL₂ : ‖mnistL2 u‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
      simp [mnistL2, Complex.norm_real, mul_pow, Real.sq_sqrt zero_le_two, ← Finset.mul_sum]
    linarith
  have hPlip : LipschitzWith 1 P := lipschitzWith_smoothSecondOrderScattering
    ε mnistA0 mnistL1 mnistA1 mnistL2 mnistA2 hE1 hE2 fun _ ↦ le_rfl
  have hPcd : ContDiff ℝ ∞ P :=
    contDiff_smoothSecondOrderScattering hε mnistA0 mnistL1 mnistA1 mnistL2 mnistA2
  have h3 : (conv2dOverlapFactor 5 2 : NNReal) = 3 := by rw [conv2dOverlapFactor]; norm_num
  refine ⟨hPlip, hPcd, h3 ▸ lipschitzWith_scatteringWGANDisc_conv2d ε (n := 9) (N := 5) (k := 5)
    (stride := 2) (pad := 2) (J := 256) (by omega) hPlip W₀ b₀ v₀, ?_,
    contMDiff_scatteringWGANDisc_conv2d hε hPcd⟩
  rw [scatteringWGANDisc_def, EuclideanSpace.inner_single_left]
  simpa only [v₀, PiLp.single_apply, starRingEnd_apply, star_one, one_mul] using smoothReLU_pos hε _

end MNISTExample

/-- **WGAN `angle` quantity** (`sec:wgans`, lines 1021–1024):
`angle(v, δ) = ⟨v, δ⟩ / ‖δ‖` (totalized to `0` when `δ = 0`). -/
def wganAngle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v δ : E) : ℝ :=
  ⟪v, δ⟫_ℝ / ‖δ‖

theorem wganAngle_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v δ : E) :
    wganAngle v δ = ⟪v, δ⟫_ℝ / ‖δ‖ := rfl

/-- Universal bound `|wganAngle v δ| ≤ 1` when `‖v‖ = 1` (including `δ = 0`). -/
theorem abs_wganAngle_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v δ : E} (hv : ‖v‖ = 1) : |wganAngle v δ| ≤ 1 := by
  by_cases hδ : δ = 0
  · simp [wganAngle, hδ]
  · rw [wganAngle_def, abs_div, abs_of_pos (norm_pos_iff.mpr hδ), div_le_one (norm_pos_iff.mpr hδ)]
    simpa [hv] using abs_real_inner_le_norm v δ

/-- Alignment characterization (`line 1025`): for `‖v‖ = 1` and `δ ≠ 0`, `wganAngle v δ = 1` iff
`δ = ‖δ‖ • v`. -/
theorem wganAngle_eq_one_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v δ : E} (hv : ‖v‖ = 1) (hδ : δ ≠ 0) : wganAngle v δ = 1 ↔ δ = ‖δ‖ • v := by
  have hnorm_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
  rw [wganAngle_def, div_eq_one_iff_eq hnorm_pos.ne']
  refine ⟨fun hinner ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)), fun h ↦ by
    rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
      norm_smul, Real.norm_of_nonneg hnorm_pos.le, hv, mul_one]⟩
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hnorm_pos.le, hv, mul_one,
    real_inner_smul_right, real_inner_comm, hinner]; ring

/-- Feature gap vector `δ(x, y) = E[σ(W_y φ_data)] - E[σ(W_y A_x Z)]` (`lines 1023–1024`). -/
def wganGapVec {d k p : ℕ} (ε : ℝ) (muData : Measure (EuclideanSpace ℝ (Fin d)))
    (muZ : Measure (EuclideanSpace ℝ (Fin p))) (A : Matrix (Fin d) (Fin p) ℝ)
    (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) : EuclideanSpace ℝ (Fin k) :=
  (∫ ϕ : EuclideanSpace ℝ (Fin d), WithLp.toLp 2 (fun i ↦ smoothAbs ε ⟪W.1 i, ϕ⟫_ℝ) ∂muData) -
    (∫ z : EuclideanSpace ℝ (Fin p),
      WithLp.toLp 2 (fun i ↦ smoothAbs ε ⟪W.1 i, A.toEuclideanLin z⟫_ℝ) ∂muZ)

private lemma integrable_toLp_smoothAbs_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ1 : Integrable (fun x : E ↦ ‖x‖) μ)
    (ε : ℝ) {k : ℕ} (u : Fin k → E) :
    Integrable (fun x : E ↦ WithLp.toLp 2 (fun i ↦ smoothAbs ε ⟪u i, x⟫_ℝ)) μ := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ ↦
      (hμ1.const_mul ‖u i‖).add (integrable_const |ε|))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (lipschitzWith_smoothAbs ε).continuous.comp
        (continuous_const.inner continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnorm : ‖WithLp.toLp 2 (fun i ↦ smoothAbs ε ⟪u i, x⟫_ℝ)‖ ≤
      ∑ i : Fin k, |smoothAbs ε ⟪u i, x⟫_ℝ| :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq]; simpa [WithLp.ofLp_toLp] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i : Fin k ↦ |smoothAbs ε ⟪u i, x⟫_ℝ|) (fun _ _ ↦ abs_nonneg _)
  simpa only [Finset.sum_apply, Pi.add_apply] using
    hnorm.trans (Finset.sum_le_sum fun i _ ↦ abs_smoothAbs_inner_le ε (u i) x)

theorem gaussianWGANObj_eq_inner_wganGapVec {d k p : ℕ} (ε : ℝ)
    {muData : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure muData]
    (hData1 : Integrable (fun ϕ : EuclideanSpace ℝ (Fin d) ↦ ‖ϕ‖) muData)
    {muZ : Measure (EuclideanSpace ℝ (Fin p))} [IsFiniteMeasure muZ]
    (hZ1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖) muZ)
    (A : Matrix (Fin d) (Fin p) ℝ) (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    gaussianWGANObj ε muData muZ A (W, v) =
      ⟪(v : EuclideanSpace ℝ (Fin k)), wganGapVec ε muData muZ A W⟫_ℝ := by
  rw [gaussianWGANObj_def, wganGapVec, inner_sub_right]; congr 1
  · simpa [gaussianWGANDisc_def] using (innerSL ℝ (v : EuclideanSpace ℝ (Fin k))).integral_comp_comm
      (integrable_toLp_smoothAbs_inner hData1 ε W.1)
  · simpa [gaussianWGANDisc_def] using (innerSL ℝ (v : EuclideanSpace ℝ (Fin k))).integral_comp_comm
      (by simpa only [inner_matrix_toEuclideanLin_eq_transpose] using
        integrable_toLp_smoothAbs_inner hZ1 ε (fun i ↦ Aᵀ.toEuclideanLin (W.1 i)))

theorem gaussianWGANObj_eq_norm_mul_wganAngle {d k p : ℕ} (ε : ℝ)
    {muData : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure muData]
    (hData1 : Integrable (fun ϕ : EuclideanSpace ℝ (Fin d) ↦ ‖ϕ‖) muData)
    {muZ : Measure (EuclideanSpace ℝ (Fin p))} [IsFiniteMeasure muZ]
    (hZ1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖) muZ)
    (A : Matrix (Fin d) (Fin p) ℝ) (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    gaussianWGANObj ε muData muZ A (W, v) =
      ‖wganGapVec ε muData muZ A W‖ *
        wganAngle (v : EuclideanSpace ℝ (Fin k)) (wganGapVec ε muData muZ A W) := by
  rw [gaussianWGANObj_eq_inner_wganGapVec ε hData1 hZ1 A W v, wganAngle_def]
  by_cases hδ : wganGapVec ε muData muZ A W = 0 <;>
    [simp [hδ]; rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hδ)]]

end ScatteringCNN

end Papers.arxiv_2405_13392

end
