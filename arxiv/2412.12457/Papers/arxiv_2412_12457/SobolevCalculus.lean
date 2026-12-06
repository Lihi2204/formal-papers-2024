module

/- Source paper attribution (adapted work):
Sultan Aitzhan, David M. Ambrose, "Local well-posedness of the Benjamin-Ono equation with
spatially quasiperiodic data", arXiv:2412.12457v1 (2024-12-16), https://arxiv.org/abs/2412.12457.
Copyright © 2024 Sultan Aitzhan, David M. Ambrose. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2412_12457.Operators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sobolev Calculus, Lattice Convolution, and Banach Algebra Structure

This module establishes the harmonic analysis toolkit for the quasiperiodic Sobolev spaces
`QPSobolev N s` ($H^s_{qp}$): the Sobolev embedding into $\ell^1(\mathbb{Z}^N)$ and continuous
bounded functions, Young's $\ell^1 * \ell^2 \to \ell^2$ lattice
convolution inequality, the mixed product `l1L2Mul` ($H^{s_0}_{qp} \times L^2_{qp} \to L^2_{qp}$),
and the Banach algebra product `algebraMul` / `mulCLM` on $H^s_{qp}$ for $s > N/2$.

## Main declarations

* `Papers.arxiv_2412_12457.sobolevConst`,
  `Papers.arxiv_2412_12457.QPSobolev.summable_norm_coeff`,
  `Papers.arxiv_2412_12457.QPSobolev.tsum_norm_coeff_le`,
  `Papers.arxiv_2412_12457.QPSobolev.abs_eval_le`,
  `Papers.arxiv_2412_12457.QPSobolev.continuous_eval`,
  `Papers.arxiv_2412_12457.QPSobolev.hasDerivAt_eval`:
  Sobolev inequality, uniform boundedness, continuity, and
  termwise differentiability of quasiperiodic Fourier series.
* `Papers.arxiv_2412_12457.summable_conv_term`,
  `Papers.arxiv_2412_12457.young_l1_l2_convolution`,
  `Papers.arxiv_2412_12457.young_l1_l2_convolution_complex`,
  `Papers.arxiv_2412_12457.algebraConst`,
  `Papers.arxiv_2412_12457.QPSobolev.l1L2Mul`,
  `Papers.arxiv_2412_12457.QPSobolev.algebraMul`,
  `Papers.arxiv_2412_12457.QPSobolev.mulCLM`,
  `Papers.arxiv_2412_12457.QPSobolev.constOne`,
  `Papers.arxiv_2412_12457.QPSobolev.algebraPow`:
  Young's $\ell^1 * \ell^2 \to \ell^2$ lattice convolution inequality, mixed
  $H^{s_0}_{qp} \times L^2_{qp} \to L^2_{qp}$ product, and the Banach algebra structure on
  $H^s_{qp}$ for $s > N/2$.

## Source correspondence

Formalizes Section 2 (Proposition 5, Algebra property, lines 360–379) of
Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Sobolev Inequality -/

section SobolevInequality

/-- The Sobolev embedding constant
$C_{N, s} = \left(\sum_{k \in \mathbb{Z}^N} \langle k \rangle^{-2s}\right)^{1/2}$
for $s > N/2$. -/
def sobolevConst (N : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (∑' k : Fin N → ℤ, jpBracket k ^ (-2 * s))

lemma sobolevConst_def (N : ℕ) (s : ℝ) :
    sobolevConst N s = Real.sqrt (∑' k : Fin N → ℤ, jpBracket k ^ (-2 * s)) := by rfl

lemma sobolevConst_nonneg (N : ℕ) (s : ℝ) : 0 ≤ sobolevConst N s := Real.sqrt_nonneg _

lemma sobolevConst_sq {N : ℕ} {s : ℝ} :
    sobolevConst N s ^ 2 = ∑' k : Fin N → ℤ, jpBracket k ^ (-2 * s) :=
  Real.sq_sqrt (tsum_nonneg fun k ↦ (jpBracket_rpow_pos k (-2 * s)).le)

lemma one_le_sobolevConst {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) : 1 ≤ sobolevConst N s := by
  have hsum : Summable (fun k : Fin N → ℤ ↦ jpBracket k ^ (-2 * s)) := by
    simpa [neg_mul] using summable_jpBracket_rpow_neg (N := N) (r := 2 * s) (by linarith)
  have h1 : (1 : ℝ) ≤ ∑' k : Fin N → ℤ, jpBracket k ^ (-2 * s) := by
    have h0 := hsum.le_tsum (0 : Fin N → ℤ) fun k _ ↦ (jpBracket_rpow_pos k (-2 * s)).le
    simpa [jpBracket_zero] using h0
  rw [sobolevConst_def]
  exact Real.le_sqrt_of_sq_le (by simpa using h1)

lemma sobolevConst_pos {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) : 0 < sobolevConst N s :=
  lt_of_lt_of_le zero_lt_one (one_le_sobolevConst hs)

namespace QPSobolev

variable {N : ℕ}

/-- Sobolev $\ell^1$-summability of Fourier coefficients:
for $s > N/2$ and $u \in H^s_{qp}$, $\sum_{k \in \mathbb{Z}^N} |\hat{u}(k)| < \infty$. -/
theorem summable_norm_coeff {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦ ‖u.coeff k‖) := by
  have hjp : Summable (fun k : Fin N → ℤ ↦ jpBracket k ^ (-2 * s)) := by
    simpa [neg_mul] using summable_jpBracket_rpow_neg (N := N) (r := 2 * s) (by linarith)
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    ((hjp.add u.summable_sq).mul_left (1 / 2 : ℝ))
  have hmul : jpBracket k ^ (-s) * jpBracket k ^ s = 1 := by
    rw [← Real.rpow_add (jpBracket_pos k), neg_add_cancel, Real.rpow_zero]
  have ha : ‖u.coeff k‖ = jpBracket k ^ (-s) * (jpBracket k ^ s * ‖u.coeff k‖) := by
    rw [← mul_assoc, hmul, one_mul]
  have hab : jpBracket k ^ (-s) * (jpBracket k ^ s * ‖u.coeff k‖) ≤
      (1 / 2 : ℝ) * ((jpBracket k ^ (-s)) ^ 2 + (jpBracket k ^ s * ‖u.coeff k‖) ^ 2) := by
    nlinarith [sq_nonneg (jpBracket k ^ (-s) - jpBracket k ^ s * ‖u.coeff k‖)]
  calc ‖u.coeff k‖ = jpBracket k ^ (-s) * (jpBracket k ^ s * ‖u.coeff k‖) := ha
    _ ≤ (1 / 2 : ℝ) * ((jpBracket k ^ (-s)) ^ 2 + (jpBracket k ^ s * ‖u.coeff k‖) ^ 2) := hab
    _ = (1 / 2 : ℝ) * (jpBracket k ^ (-2 * s) + jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2) := by
        rw [mul_pow, ← jpBracket_rpow_two_mul, ← jpBracket_rpow_two_mul]
        have hneg : 2 * (-s) = -2 * s := by ring
        rw [hneg]

/-- Sobolev inequality: for $s > N/2$ and $u \in H^s_{qp}$,
$\sum_{k \in \mathbb{Z}^N} |\hat{u}(k)| \le C_{N, s} \|u\|_{H^s_{qp}}$. -/
theorem tsum_norm_coeff_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    (∑' k : Fin N → ℤ, ‖u.coeff k‖) ≤ sobolevConst N s * ‖u‖ := by
  have hjp : Summable (fun k : Fin N → ℤ ↦ jpBracket k ^ (-2 * s)) := by
    simpa [neg_mul] using summable_jpBracket_rpow_neg (N := N) (r := 2 * s) (by linarith)
  refine (summable_norm_coeff hs u).tsum_le_of_sum_le fun F ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun k ↦ jpBracket k ^ (-s)) (fun k ↦ jpBracket k ^ s * ‖u.coeff k‖)
  have hrewrite : ∑ k ∈ F, ‖u.coeff k‖ =
      ∑ k ∈ F, jpBracket k ^ (-s) * (jpBracket k ^ s * ‖u.coeff k‖) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add (jpBracket_pos k), neg_add_cancel, Real.rpow_zero, one_mul]
  have hsq1 : ∑ k ∈ F, (jpBracket k ^ (-s)) ^ 2 ≤ sobolevConst N s ^ 2 := by
    rw [sobolevConst_sq]
    have hcongr : ∑ k ∈ F, (jpBracket k ^ (-s)) ^ 2 = ∑ k ∈ F, jpBracket k ^ (-2 * s) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← jpBracket_rpow_two_mul]; ring_nf
    rw [hcongr]
    exact hjp.sum_le_tsum F fun k _ ↦ (jpBracket_rpow_pos k (-2 * s)).le
  have hsq2 : ∑ k ∈ F, (jpBracket k ^ s * ‖u.coeff k‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]
    have hcongr : ∑ k ∈ F, (jpBracket k ^ s * ‖u.coeff k‖) ^ 2 =
        ∑ k ∈ F, jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← jpBracket_rpow_two_mul]
    rw [hcongr]
    exact u.summable_sq.sum_le_tsum F fun k _ ↦
      mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _)
  have hsq : (∑ k ∈ F, ‖u.coeff k‖) ^ 2 ≤ (sobolevConst N s * ‖u‖) ^ 2 := by
    rw [hrewrite, mul_pow]
    exact hcs.trans (mul_le_mul hsq1 hsq2
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (sq_nonneg _))
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (sobolevConst_nonneg N s) (norm_nonneg u))
    (by simpa [sq] using hsq)

private lemma norm_fourierExp (α : Fin N → ℝ) (k : Fin N → ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))‖ = 1 := by
  have h : Complex.I * (freqDot α k : ℂ) * (x : ℂ) = ((freqDot α k * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Uniform $L^\infty$ bound: for $s > N/2$,
$\alpha \in \mathbb{R}^N$, and $u \in H^s_{qp}$,
$|u(x)| \le C_{N, s} \|u\|_{H^s_{qp}}$ for all $x \in \mathbb{R}$. -/
theorem abs_eval_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) :
    |u.eval α x| ≤ sobolevConst N s * ‖u‖ := by
  have h1 : |u.eval α x| ≤ ‖u.evalComplex α x‖ := by
    rw [eval_def]; exact Complex.abs_re_le_norm _
  have hterm : ∀ k : Fin N → ℤ,
      ‖u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))‖ =
        ‖u.coeff k‖ := by
    intro k; rw [norm_mul, norm_fourierExp, mul_one]
  have hsum_norm : Summable (fun k : Fin N → ℤ ↦
      ‖u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))‖) := by
    simpa only [hterm] using summable_norm_coeff hs u
  have h2 : ‖u.evalComplex α x‖ ≤ ∑' k : Fin N → ℤ, ‖u.coeff k‖ := by
    rw [evalComplex_def]
    simpa only [hterm] using norm_tsum_le_tsum_norm hsum_norm
  exact (h1.trans h2).trans (tsum_norm_coeff_le hs u)

/-- Continuity of pointwise evaluation: for $s > N/2$,
$\alpha \in \mathbb{R}^N$, and $u \in H^s_{qp}$, $x \mapsto u(x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_eval {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (u : QPSobolev N s) :
    Continuous (u.eval α) := by
  have hc : Continuous (u.evalComplex α) := by
    have heq : u.evalComplex α = fun x : ℝ ↦
        ∑' k : Fin N → ℤ, u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)) :=
      funext (evalComplex_def α u)
    rw [heq]
    refine continuous_tsum (fun k ↦ ?_) (summable_norm_coeff hs u) (fun k x ↦ ?_)
    · exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    · rw [norm_mul, norm_fourierExp, mul_one]
  have hre : u.eval α = fun x : ℝ ↦ (u.evalComplex α x).re := funext (eval_def α u)
  rw [hre]
  exact Complex.continuous_re.comp hc

/-- Termwise differentiability of quasiperiodic Fourier series: for $s > N/2 + 1$,
$\alpha \in \mathbb{R}^N$, and $u \in H^s_{qp}$, $u$ is differentiable at every $x \in \mathbb{R}$
with derivative $(\partial_x u)(x)$. -/
theorem hasDerivAt_eval {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u : QPSobolev N s)
    (x : ℝ) :
    HasDerivAt (u.eval α) ((derivOp α u).eval α x) x := by
  have hs1 : (N : ℝ) / 2 < s - 1 := by linarith
  have hs0 : (N : ℝ) / 2 < s := by linarith
  have hderiv_c : HasDerivAt (u.evalComplex α) ((derivOp α u).evalComplex α x) x := by
    let g : (Fin N → ℤ) → ℝ → ℂ := fun k y ↦
      u.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (y : ℂ))
    let g' : (Fin N → ℤ) → ℝ → ℂ := fun k y ↦
      (derivOp α u).coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (y : ℂ))
    have hg : ∀ k y, HasDerivAt (g k) (g' k y) y := by
      intro k y
      have hlin : HasDerivAt (fun z : ℝ ↦ Complex.I * (freqDot α k : ℂ) * (z : ℂ))
          (Complex.I * (freqDot α k : ℂ)) y := by
        have hof : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y :=
          Complex.ofRealCLM.hasFDerivAt.hasDerivAt
        simpa using hof.const_mul (Complex.I * (freqDot α k : ℂ))
      have hexp : HasDerivAt
          (fun z : ℝ ↦ Complex.exp (Complex.I * (freqDot α k : ℂ) * (z : ℂ)))
          (Complex.exp (Complex.I * (freqDot α k : ℂ) * (y : ℂ)) *
            (Complex.I * (freqDot α k : ℂ))) y := hlin.cexp
      have hmul := hexp.const_mul (u.coeff k)
      convert hmul using 1
      simp only [g', derivOp_coeff]; ring
    have hg' : ∀ k y, ‖g' k y‖ ≤ ‖(derivOp α u).coeff k‖ := by
      intro k y; simp only [g', norm_mul, norm_fourierExp, mul_one, le_rfl]
    have hg0 : Summable fun k ↦ g k 0 := by
      refine Summable.of_norm_bounded (summable_norm_coeff hs0 u) fun k ↦ ?_
      simp only [g, norm_mul, norm_fourierExp, mul_one, le_rfl]
    have hts := hasDerivAt_tsum (summable_norm_coeff hs1 (derivOp α u)) hg hg' hg0 x
    have hfun : (fun z ↦ ∑' k, g k z) = u.evalComplex α :=
      funext fun z ↦ (evalComplex_def α u z).symm
    have hval : ∑' k, g' k x = (derivOp α u).evalComplex α x :=
      (evalComplex_def α (derivOp α u) x).symm
    rwa [hfun, hval] at hts
  have hre : HasDerivAt (fun z : ℝ ↦ Complex.reCLM (u.evalComplex α z))
      (Complex.reCLM ((derivOp α u).evalComplex α x)) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hderiv_c
  have hfun : (fun z : ℝ ↦ Complex.reCLM (u.evalComplex α z)) = u.eval α :=
    funext fun z ↦ (eval_def α u z).symm
  have hval : Complex.reCLM ((derivOp α u).evalComplex α x) = (derivOp α u).eval α x :=
    (eval_def α (derivOp α u) x).symm
  rwa [hfun, hval] at hre

end QPSobolev

end SobolevInequality

/-! ### Young's Lattice Convolution Inequality and Algebra Constant -/

section LatticeConvolution

/-- Pointwise summability of $\sum_j |a(j)| |b(k - j)|$ for $a \in \ell^1(\mathbb{Z}^N)$ and
$b \in \ell^2(\mathbb{Z}^N)$. -/
lemma summable_abs_mul_sub {N : ℕ} (a b : (Fin N → ℤ) → ℝ)
    (ha : Summable (fun j ↦ |a j|)) (hb : Summable (fun k ↦ b k ^ 2)) (k : Fin N → ℤ) :
    Summable (fun j : Fin N → ℤ ↦ |a j| * |b (k - j)|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (ha.mul_right (Real.sqrt (∑' m : Fin N → ℤ, b m ^ 2)))
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hb.le_tsum (k - j) fun _ _ ↦ sq_nonneg _)

/-- Young's $\ell^1 * \ell^2 \to \ell^2$ convolution inequality on $\mathbb{Z}^N$:
for $a \in \ell^1(\mathbb{Z}^N)$ and $b \in \ell^2(\mathbb{Z}^N)$,
$\sum_k \left(\sum_j |a(j)| |b(k - j)|\right)^2 \le \left(\sum_j |a(j)|\right)^2 \sum_k b(k)^2$. -/
theorem young_l1_l2_convolution {N : ℕ} (a b : (Fin N → ℤ) → ℝ)
    (ha : Summable (fun j ↦ |a j|)) (hb : Summable (fun k ↦ b k ^ 2)) :
    Summable (fun k : Fin N → ℤ ↦ (∑' j : Fin N → ℤ, |a j| * |b (k - j)|) ^ 2) ∧
      ∑' k : Fin N → ℤ, (∑' j : Fin N → ℤ, |a j| * |b (k - j)|) ^ 2 ≤
        (∑' j : Fin N → ℤ, |a j|) ^ 2 * ∑' k : Fin N → ℤ, b k ^ 2 := by
  have hsum_j := summable_abs_mul_sub a b ha hb
  have hsum_sq_j : ∀ k, Summable (fun j : Fin N → ℤ ↦ |a j| * b (k - j) ^ 2) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ mul_le_mul_of_nonneg_left
      (hb.le_tsum (k - j) fun _ _ ↦ sq_nonneg _) (abs_nonneg _))
      (ha.mul_right (∑' m : Fin N → ℤ, b m ^ 2))
  have hc_sq : ∀ k : Fin N → ℤ,
      (∑' j : Fin N → ℤ, |a j| * |b (k - j)|) ^ 2 ≤
        (∑' j : Fin N → ℤ, |a j|) * ∑' j : Fin N → ℤ, |a j| * b (k - j) ^ 2 := fun k ↦ by
    have hsqrt : ∑' j : Fin N → ℤ, |a j| * |b (k - j)| ≤
        Real.sqrt ((∑' j : Fin N → ℤ, |a j|) * ∑' j : Fin N → ℤ, |a j| * b (k - j) ^ 2) := by
      refine (hsum_j k).tsum_le_of_sum_le fun F ↦ Real.le_sqrt_of_sq_le ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun j ↦ Real.sqrt |a j|) (fun j ↦ Real.sqrt |a j| * |b (k - j)|)
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]]
        at hcs
      have hR1 : ∑ j ∈ F, Real.sqrt |a j| ^ 2 ≤ ∑' j : Fin N → ℤ, |a j| := by
        rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)]
        exact ha.sum_le_tsum F fun _ _ ↦ abs_nonneg _
      have hR2 : ∑ j ∈ F, (Real.sqrt |a j| * |b (k - j)|) ^ 2 ≤
          ∑' j : Fin N → ℤ, |a j| * b (k - j) ^ 2 := by
        rw [Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]]
        exact (hsum_sq_j k).sum_le_tsum F fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
      exact hcs.trans (mul_le_mul hR1 hR2 (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _))
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity) hsqrt 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let F : (Fin N → ℤ) × (Fin N → ℤ) → ℝ := fun p ↦ |a p.1| * b (p.2 - p.1) ^ 2
  have hF_nn : 0 ≤ F := fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hF_in : ∀ j, Summable (fun k ↦ F (j, k)) := fun j ↦
    ((Equiv.subRight j).summable_iff.mpr hb).mul_left |a j|
  have hF_t : ∀ j, (∑' k, F (j, k)) = |a j| * ∑' k, b k ^ 2 := fun j ↦ by
    simp only [F, tsum_mul_left]; congr 1; exact (Equiv.subRight j).tsum_eq fun m ↦ b m ^ 2
  have hF_p : Summable F := (summable_prod_of_nonneg hF_nn).mpr
    ⟨hF_in, by simpa only [hF_t] using ha.mul_right (∑' k, b k ^ 2)⟩
  have hF_k : Summable (fun k ↦ ∑' j, |a j| * b (k - j) ^ 2) :=
    ((summable_prod_of_nonneg fun p ↦ hF_nn (p.2, p.1)).mp
      ((Equiv.prodComm _ _).summable_iff.mpr hF_p)).2
  have hton : ∑' k, ∑' j, |a j| * b (k - j) ^ 2 = (∑' j, |a j|) * ∑' k, b k ^ 2 := by
    rw [Summable.tsum_comm' hF_p hF_in hsum_sq_j]; simp only [hF_t, tsum_mul_right]
  have hcsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hc_sq (hF_k.mul_left (∑' j, |a j|))
  refine ⟨hcsum, (Summable.tsum_le_tsum hc_sq hcsum (hF_k.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left, hton, sq, mul_assoc]

/-- Pointwise summability of $\sum_j f(j) g(k - j)$ for $f \in \ell^1(\mathbb{Z}^N, \mathbb{C})$
and $g \in \ell^2(\mathbb{Z}^N, \mathbb{C})$. -/
lemma summable_conv_term {N : ℕ} (f g : (Fin N → ℤ) → ℂ)
    (hf : Summable (fun j ↦ ‖f j‖)) (hg : Summable (fun k ↦ ‖g k‖ ^ 2)) (k : Fin N → ℤ) :
    Summable (fun j : Fin N → ℤ ↦ f j * g (k - j)) :=
  Summable.of_norm_bounded (summable_abs_mul_sub (fun j ↦ ‖f j‖) (fun m ↦ ‖g m‖)
    (by simpa [abs_norm] using hf) hg k) fun j ↦ by simp [abs_norm]

/-- Complex variant of Young's $\ell^1 * \ell^2 \to \ell^2$ convolution inequality on
$\mathbb{Z}^N$. -/
theorem young_l1_l2_convolution_complex {N : ℕ} (f g : (Fin N → ℤ) → ℂ)
    (hf : Summable (fun j ↦ ‖f j‖)) (hg : Summable (fun k ↦ ‖g k‖ ^ 2)) :
    Summable (fun k : Fin N → ℤ ↦ ‖∑' j : Fin N → ℤ, f j * g (k - j)‖ ^ 2) ∧
      ∑' k : Fin N → ℤ, ‖∑' j : Fin N → ℤ, f j * g (k - j)‖ ^ 2 ≤
        (∑' j : Fin N → ℤ, ‖f j‖) ^ 2 * ∑' k : Fin N → ℤ, ‖g k‖ ^ 2 := by
  have hreal := young_l1_l2_convolution (fun j ↦ ‖f j‖) (fun m ↦ ‖g m‖)
    (by simpa [abs_norm] using hf) hg
  have hpt : ∀ k, ‖∑' j : Fin N → ℤ, f j * g (k - j)‖ ^ 2 ≤
      (∑' j : Fin N → ℤ, |‖f j‖| * |‖g (k - j)‖|) ^ 2 := fun k ↦ pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [norm_mul, abs_norm] using
      norm_tsum_le_tsum_norm (summable_conv_term f g hf hg k).norm) 2
  have hcsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hreal.1
  refine ⟨hcsum, (Summable.tsum_le_tsum hpt hcsum hreal.1).trans ?_⟩
  simpa only [abs_norm] using hreal.2

/-- The Sobolev Banach algebra constant $2 \cdot 2^s C_{N, s}$ for $s > N / 2$. -/
def algebraConst (N : ℕ) (s : ℝ) : ℝ := 2 * (2 : ℝ) ^ s * sobolevConst N s

lemma algebraConst_def (N : ℕ) (s : ℝ) :
    algebraConst N s = 2 * (2 : ℝ) ^ s * sobolevConst N s := by rfl
lemma algebraConst_nonneg (N : ℕ) (s : ℝ) : 0 ≤ algebraConst N s := by
  rw [algebraConst_def]; exact mul_nonneg (by positivity) (sobolevConst_nonneg N s)
lemma algebraConst_pos {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) : 0 < algebraConst N s := by
  rw [algebraConst_def]; exact mul_pos (by positivity) (sobolevConst_pos hs)

/-- Submultiplicative weight bound $\langle j + m \rangle^s \le
2^s (\langle j \rangle^s + \langle m \rangle^s)$ for $s \ge 0$. -/
lemma jpBracket_add_rpow_le {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (j m : Fin N → ℤ) :
    jpBracket (j + m) ^ s ≤ (2 : ℝ) ^ s * (jpBracket j ^ s + jpBracket m ^ s) := by
  have hsq : jpBracket (j + m) ^ 2 ≤ (2 * max (jpBracket j) (jpBracket m)) ^ 2 := by
    rw [jpBracket_sq]
    have hlat : latticeNormSq (j + m) ≤ 2 * (latticeNormSq j + latticeNormSq m) := by
      have h1 : latticeNormSq (j + m) ≤ (latticeNorm j + latticeNorm m) ^ 2 := by
        rw [← latticeNorm_sq]
        exact pow_le_pow_left₀ (latticeNorm_nonneg _) (latticeNorm_add_le j m) 2
      nlinarith [sq_nonneg (latticeNorm j - latticeNorm m), latticeNorm_sq j, latticeNorm_sq m]
    have hm1 := pow_le_pow_left₀ (jpBracket_pos j).le (le_max_left (jpBracket j) (jpBracket m)) 2
    have hm2 := pow_le_pow_left₀ (jpBracket_pos m).le (le_max_right (jpBracket j) (jpBracket m)) 2
    rw [jpBracket_sq] at hm1 hm2; nlinarith
  have hlin := nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg zero_le_two (le_max_of_le_left (jpBracket_pos j).le)) (by simpa [sq] using hsq)
  have hrpow := Real.rpow_le_rpow (jpBracket_pos (j + m)).le hlin hs
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (jpBracket_pos j).le)] at hrpow
  have hmax : max (jpBracket j) (jpBracket m) ^ s ≤ jpBracket j ^ s + jpBracket m ^ s := by
    rcases le_total (jpBracket j) (jpBracket m) with h | h <;> simp [h, (jpBracket_rpow_pos _ s).le]
  exact hrpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two s))

end LatticeConvolution

/-! ### Mixed Product, Banach Algebra Structure, Unit, and Powers on `QPSobolev` -/

namespace QPSobolev

section ProductAndAlgebra

variable {N : ℕ}

lemma nonneg_of_div_two_lt {s : ℝ} (hs : (N : ℝ) / 2 < s) : 0 ≤ s :=
  ((div_nonneg (Nat.cast_nonneg N) zero_le_two).trans_lt hs).le

lemma summable_norm_sq_of_nonneg {s : ℝ} (hs : 0 ≤ s) (v : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦ ‖v.coeff k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) v.summable_sq
  have h1 : (1 : ℝ) ≤ jpBracket k ^ (2 * s) := Real.one_le_rpow (one_le_jpBracket k) (by linarith)
  simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v.coeff k‖)

private lemma conv_hermitian {u₁ u₂ : (Fin N → ℤ) → ℂ}
    (hu₁ : ∀ k, u₁ (-k) = star (u₁ k)) (hu₂ : ∀ k, u₂ (-k) = star (u₂ k)) (k : Fin N → ℤ) :
    ∑' j : Fin N → ℤ, u₁ j * u₂ (-k - j) = star (∑' j : Fin N → ℤ, u₁ j * u₂ (k - j)) := by
  rw [Complex.star_def, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum,
    ← (Equiv.neg (Fin N → ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hsub : -k - -j = -(k - j) := by abel
  simp only [Equiv.neg_apply, hsub, hu₁, hu₂, Complex.conjCLE_apply, map_mul, Complex.star_def]

/-- Mixed $H^{s_0}_{qp} \times L^2_{qp} \to L^2_{qp}$ pointwise product for $s_0 > N / 2$,
defined via Fourier convolution
$\widehat{uv}(k) = \sum_{j \in \mathbb{Z}^N} \hat{u}(j) \hat{v}(k - j)$. -/
def l1L2Mul {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀) (v : QPSobolev N 0) :
    QPSobolev N 0 where
  coeff k := ∑' j : Fin N → ℤ, u.coeff j * v.coeff (k - j)
  hermitian := conv_hermitian u.hermitian v.hermitian
  summable_sq := by
    have hy := (young_l1_l2_convolution_complex u.coeff v.coeff
      (summable_norm_coeff hs₀ u) (summable_norm_sq_of_nonneg le_rfl v)).1
    simpa only [mul_zero, Real.rpow_zero, one_mul] using hy

@[simp] lemma l1L2Mul_coeff {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀)
    (v : QPSobolev N 0) (k : Fin N → ℤ) :
    (l1L2Mul hs₀ u v).coeff k = ∑' j : Fin N → ℤ, u.coeff j * v.coeff (k - j) := by rfl

/-- Boundedness of `l1L2Mul`:
$\|u v\|_{L^2_{qp}} \le C_{N, s_0} \|u\|_{H^{s_0}_{qp}} \|v\|_{L^2_{qp}}$ for $s_0 > N / 2$. -/
theorem norm_l1L2Mul_le {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀)
    (v : QPSobolev N 0) : ‖l1L2Mul hs₀ u v‖ ≤ sobolevConst N s₀ * ‖u‖ * ‖v‖ := by
  have hy := (young_l1_l2_convolution_complex u.coeff v.coeff
    (summable_norm_coeff hs₀ u) (summable_norm_sq_of_nonneg le_rfl v)).2
  have hL2 : ∑' k : Fin N → ℤ, ‖v.coeff k‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_sq_eq]; simp
  have hL1 : (∑' j : Fin N → ℤ, ‖u.coeff j‖) ^ 2 ≤ (sobolevConst N s₀ * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_norm_coeff_le hs₀ u) 2
  have hsq : ‖l1L2Mul hs₀ u v‖ ^ 2 ≤ (sobolevConst N s₀ * ‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq]
    refine (le_of_eq_of_le (by simp) hy).trans ?_
    rw [hL2]; exact (mul_le_mul_of_nonneg_right hL1 (sq_nonneg _)).trans_eq (by ring)
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (mul_nonneg (sobolevConst_nonneg N s₀) (norm_nonneg u)) (norm_nonneg v))
    (by simpa [sq] using hsq)

lemma add_l1L2Mul {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u₁ u₂ : QPSobolev N s₀)
    (v : QPSobolev N 0) : l1L2Mul hs₀ (u₁ + u₂) v = l1L2Mul hs₀ u₁ v + l1L2Mul hs₀ u₂ v := by
  ext k; simp only [l1L2Mul_coeff, add_coeff]
  have hv := summable_norm_sq_of_nonneg le_rfl v
  rw [← (summable_conv_term u₁.coeff v.coeff (summable_norm_coeff hs₀ u₁) hv k).tsum_add
    (summable_conv_term u₂.coeff v.coeff (summable_norm_coeff hs₀ u₂) hv k)]
  exact tsum_congr fun j ↦ add_mul _ _ _
lemma l1L2Mul_add {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀)
    (v₁ v₂ : QPSobolev N 0) : l1L2Mul hs₀ u (v₁ + v₂) = l1L2Mul hs₀ u v₁ + l1L2Mul hs₀ u v₂ := by
  ext k; simp only [l1L2Mul_coeff, add_coeff]
  have hu := summable_norm_coeff hs₀ u
  rw [← (summable_conv_term u.coeff v₁.coeff hu (summable_norm_sq_of_nonneg le_rfl v₁) k).tsum_add
    (summable_conv_term u.coeff v₂.coeff hu (summable_norm_sq_of_nonneg le_rfl v₂) k)]
  exact tsum_congr fun j ↦ mul_add _ _ _
lemma smul_l1L2Mul {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (c : ℝ) (u : QPSobolev N s₀)
    (v : QPSobolev N 0) : l1L2Mul hs₀ (c • u) v = c • l1L2Mul hs₀ u v := by
  ext k; simp only [l1L2Mul_coeff, smul_coeff, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
lemma l1L2Mul_smul {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀) (c : ℝ)
    (v : QPSobolev N 0) : l1L2Mul hs₀ u (c • v) = c • l1L2Mul hs₀ u v := by
  ext k; simp only [l1L2Mul_coeff, smul_coeff, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
lemma neg_l1L2Mul {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀) (v : QPSobolev N 0) :
    l1L2Mul hs₀ (-u) v = -l1L2Mul hs₀ u v := by
  rw [← neg_one_smul ℝ u, smul_l1L2Mul hs₀ (-1) u v, neg_one_smul]
lemma l1L2Mul_neg {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀) (v : QPSobolev N 0) :
    l1L2Mul hs₀ u (-v) = -l1L2Mul hs₀ u v := by
  rw [← neg_one_smul ℝ v, l1L2Mul_smul hs₀ u (-1) v, neg_one_smul]
lemma sub_l1L2Mul {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u₁ u₂ : QPSobolev N s₀)
    (v : QPSobolev N 0) : l1L2Mul hs₀ (u₁ - u₂) v = l1L2Mul hs₀ u₁ v - l1L2Mul hs₀ u₂ v := by
  rw [sub_eq_add_neg, add_l1L2Mul hs₀ u₁ (-u₂) v, neg_l1L2Mul hs₀ u₂ v, sub_eq_add_neg]
lemma l1L2Mul_sub {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀)
    (v₁ v₂ : QPSobolev N 0) : l1L2Mul hs₀ u (v₁ - v₂) = l1L2Mul hs₀ u v₁ - l1L2Mul hs₀ u v₂ := by
  rw [sub_eq_add_neg, l1L2Mul_add hs₀ u v₁ (-v₂), l1L2Mul_neg hs₀ u v₂, sub_eq_add_neg]
@[simp] lemma zero_l1L2Mul {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (v : QPSobolev N 0) :
    l1L2Mul hs₀ 0 v = 0 := by ext k; simp [zero_coeff]
@[simp] lemma l1L2Mul_zero {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u : QPSobolev N s₀) :
    l1L2Mul hs₀ u 0 = 0 := by ext k; simp [zero_coeff]
lemma l1L2Mul_comm_toL2 {s₀ : ℝ} (hs₀ : (N : ℝ) / 2 < s₀) (u v : QPSobolev N s₀) :
    l1L2Mul hs₀ u (toL2 (nonneg_of_div_two_lt hs₀) v) =
      l1L2Mul hs₀ v (toL2 (nonneg_of_div_two_lt hs₀) u) := by
  ext k; simp only [l1L2Mul_coeff, toL2_coeff]; rw [← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun j ↦ by simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

private lemma conv_weight_bound {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    (∀ k : Fin N → ℤ,
      Summable (fun j ↦ ‖u.coeff j‖ * (jpBracket (k - j) ^ s * ‖v.coeff (k - j)‖))) ∧
    Summable (fun k : Fin N → ℤ ↦
      (∑' j, ‖u.coeff j‖ * (jpBracket (k - j) ^ s * ‖v.coeff (k - j)‖)) ^ 2) ∧
    ∑' k : Fin N → ℤ,
      (∑' j, ‖u.coeff j‖ * (jpBracket (k - j) ^ s * ‖v.coeff (k - j)‖)) ^ 2 ≤
        (sobolevConst N s * ‖u‖ * ‖v‖) ^ 2 := by
  let a : (Fin N → ℤ) → ℝ := fun j ↦ ‖u.coeff j‖
  let b : (Fin N → ℤ) → ℝ := fun m ↦ jpBracket m ^ s * ‖v.coeff m‖
  have ha : Summable (fun j ↦ |a j|) := by simpa [a, abs_norm] using summable_norm_coeff hs u
  have hb : Summable (fun m ↦ b m ^ 2) :=
    v.summable_sq.congr fun m ↦ by simp [b, mul_pow, jpBracket_rpow_two_mul]
  have hy := young_l1_l2_convolution a b ha hb
  have hab : ∀ k j, |a j| * |b (k - j)| = a j * b (k - j) := fun k j ↦ by
    simp [a, b, abs_of_nonneg (jpBracket_rpow_pos _ s).le]
  refine ⟨fun k ↦ (summable_abs_mul_sub a b ha hb k).congr fun j ↦ hab k j,
    hy.1.congr fun k ↦ by simp_rw [hab k]; rfl, ?_⟩
  have h1 : (∑' j, |a j|) ^ 2 ≤ (sobolevConst N s * ‖u‖) ^ 2 := pow_le_pow_left₀
    (tsum_nonneg fun _ ↦ abs_nonneg _) (by simpa [a, abs_norm] using tsum_norm_coeff_le hs u) 2
  have h2 : ∑' m, b m ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq]; exact tsum_congr fun m ↦ by simp [b, mul_pow, jpBracket_rpow_two_mul]
  refine (tsum_congr fun k ↦ by simp_rw [hab k]; rfl).symm.trans_le (hy.2.trans ?_)
  rw [h2]; exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)

private lemma algebraMul_bound_aux {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦
      jpBracket k ^ (2 * s) * ‖∑' j : Fin N → ℤ, u.coeff j * v.coeff (k - j)‖ ^ 2) ∧
    ∑' k : Fin N → ℤ,
      jpBracket k ^ (2 * s) * ‖∑' j : Fin N → ℤ, u.coeff j * v.coeff (k - j)‖ ^ 2 ≤
        (algebraConst N s * ‖u‖ * ‖v‖) ^ 2 := by
  have hs_nn : 0 ≤ s := nonneg_of_div_two_lt hs
  have hW1 := conv_weight_bound hs v u
  have hW2 := conv_weight_bound hs u v
  let T₁ : (Fin N → ℤ) → ℝ :=
    fun k ↦ ∑' m, ‖v.coeff m‖ * (jpBracket (k - m) ^ s * ‖u.coeff (k - m)‖)
  let T₂ : (Fin N → ℤ) → ℝ :=
    fun k ↦ ∑' j, ‖u.coeff j‖ * (jpBracket (k - j) ^ s * ‖v.coeff (k - j)‖)
  have hT₁_eq : ∀ k, T₁ k = ∑' j, (jpBracket j ^ s * ‖u.coeff j‖) * ‖v.coeff (k - j)‖ :=
    fun k ↦ by rw [← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun j ↦ by simp [mul_comm]
  have hsum_T₁ : ∀ k, Summable (fun j ↦ (jpBracket j ^ s * ‖u.coeff j‖) * ‖v.coeff (k - j)‖) :=
    fun k ↦ ((Equiv.subLeft k).summable_iff.mpr (hW1.1 k)).congr fun j ↦ by
      simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
  have hsum_uv := summable_conv_term u.coeff v.coeff (summable_norm_coeff hs u)
    (summable_norm_sq_of_nonneg hs_nn v)
  have hpt : ∀ k, jpBracket k ^ s * ‖∑' j, u.coeff j * v.coeff (k - j)‖ ≤
      (2 : ℝ) ^ s * (T₁ k + T₂ k) := fun k ↦ by
    have hhm := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum_uv k).norm)
      (jpBracket_rpow_pos k s).le
    rw [← tsum_mul_left] at hhm
    have hpt_j : ∀ j, jpBracket k ^ s * ‖u.coeff j * v.coeff (k - j)‖ ≤
        (2 : ℝ) ^ s * ((jpBracket j ^ s * ‖u.coeff j‖) * ‖v.coeff (k - j)‖ +
          ‖u.coeff j‖ * (jpBracket (k - j) ^ s * ‖v.coeff (k - j)‖)) := fun j ↦ by
      have hjp := jpBracket_add_rpow_le hs_nn j (k - j)
      rw [add_sub_cancel] at hjp; rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hjp (by positivity)).trans_eq (by ring)
    refine hhm.trans ((Summable.tsum_le_tsum hpt_j ((hsum_uv k).norm.mul_left _)
      (((hsum_T₁ k).add (hW2.1 k)).mul_left ((2 : ℝ) ^ s))).trans_eq ?_)
    rw [tsum_mul_left, (hsum_T₁ k).tsum_add (hW2.1 k), hT₁_eq k]
  have h2s : ((2 : ℝ) ^ s) ^ 2 = (2 : ℝ) ^ (2 * s) := by
    rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_two]
  have hpt_sq : ∀ k, jpBracket k ^ (2 * s) * ‖∑' j, u.coeff j * v.coeff (k - j)‖ ^ 2 ≤
      2 * (2 : ℝ) ^ (2 * s) * (T₁ k ^ 2 + T₂ k ^ 2) := fun k ↦ by
    have hsq := pow_le_pow_left₀ (mul_nonneg (jpBracket_rpow_pos k s).le (norm_nonneg _)) (hpt k) 2
    rw [mul_pow, ← jpBracket_rpow_two_mul, mul_pow, h2s] at hsq
    have h2 : (T₁ k + T₂ k) ^ 2 ≤ 2 * (T₁ k ^ 2 + T₂ k ^ 2) := by
      nlinarith [sq_nonneg (T₁ k - T₂ k)]
    exact hsq.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have hsum_rhs := (hW1.2.1.add hW2.2.1).mul_left (2 * (2 : ℝ) ^ (2 * s))
  have hsum_prod := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _)) hpt_sq hsum_rhs
  refine ⟨hsum_prod, (Summable.tsum_le_tsum hpt_sq hsum_prod hsum_rhs).trans ?_⟩
  rw [tsum_mul_left, hW1.2.1.tsum_add hW2.2.1]
  have hT1_le : ∑' k, T₁ k ^ 2 ≤ (sobolevConst N s * ‖u‖ * ‖v‖) ^ 2 :=
    hW1.2.2.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (add_le_add hT1_le hW2.2.2) (by positivity)).trans_eq ?_
  rw [← h2s, algebraConst_def]; ring

/-- Banach algebra pointwise product on `QPSobolev N s` ($H^s_{qp}$) for $s > N / 2$,
defined via Fourier convolution
$\widehat{uv}(k) = \sum_{j \in \mathbb{Z}^N} \hat{u}(j) \hat{v}(k - j)$. -/
def algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) : QPSobolev N s where
  coeff k := ∑' j : Fin N → ℤ, u.coeff j * v.coeff (k - j)
  hermitian := conv_hermitian u.hermitian v.hermitian
  summable_sq := (algebraMul_bound_aux hs u v).1

@[simp] lemma algebraMul_coeff {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s)
    (k : Fin N → ℤ) :
    (algebraMul hs u v).coeff k = ∑' j : Fin N → ℤ, u.coeff j * v.coeff (k - j) := by rfl

/-- Banach algebra norm estimate: for $s > N / 2$ and $u, v \in H^s_{qp}$,
$\|u v\|_{H^s_{qp}} \le C_{N, s}^{\mathrm{alg}} \|u\|_{H^s_{qp}} \|v\|_{H^s_{qp}}$. -/
theorem norm_algebraMul_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    ‖algebraMul hs u v‖ ≤ algebraConst N s * ‖u‖ * ‖v‖ := by
  have hsq : ‖algebraMul hs u v‖ ^ 2 ≤ (algebraConst N s * ‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq]; simpa only [algebraMul_coeff] using (algebraMul_bound_aux hs u v).2
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (mul_nonneg (algebraConst_nonneg N s) (norm_nonneg u)) (norm_nonneg v))
    (by simpa [sq] using hsq)

lemma algebraMul_comm {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    algebraMul hs u v = algebraMul hs v u := by
  ext k; simp only [algebraMul_coeff]; rw [← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun j ↦ by simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

private lemma tsum_conv_assoc (u v w : (Fin N → ℤ) → ℂ)
    (hu : Summable (fun j ↦ ‖u j‖)) (hv : Summable (fun j ↦ ‖v j‖))
    (hw : Summable (fun j ↦ ‖w j‖)) (k : Fin N → ℤ) :
    ∑' m : Fin N → ℤ, (∑' j : Fin N → ℤ, u j * v (m - j)) * w (k - m) =
      ∑' j : Fin N → ℤ, u j * ∑' n : Fin N → ℤ, v n * w (k - j - n) := by
  have hG : Summable (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦ u p.1 * v p.2 * w (k - p.1 - p.2)) :=
    Summable.of_norm_bounded
      ((hu.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right _)
      fun p ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hw.le_tsum (k - p.1 - p.2) fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let e : (Fin N → ℤ) × (Fin N → ℤ) ≃ (Fin N → ℤ) × (Fin N → ℤ) :=
    ⟨fun p ↦ (p.1, p.1 + p.2), fun p ↦ (p.1, p.2 - p.1),
     fun p ↦ Prod.ext rfl (add_sub_cancel_left _ _), fun p ↦ Prod.ext rfl (add_sub_cancel _ _)⟩
  have hHe : ∀ p, u (e p).1 * v ((e p).2 - (e p).1) * w (k - (e p).2) =
      u p.1 * v p.2 * w (k - p.1 - p.2) := fun p ↦ by
    dsimp [e]; rw [add_sub_cancel_left, sub_add_eq_sub_sub]
  have hH : Summable (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦ u p.1 * v (p.2 - p.1) * w (k - p.2)) :=
    (e.summable_iff).mp (hG.congr fun p ↦ (hHe p).symm)
  calc ∑' m, (∑' j, u j * v (m - j)) * w (k - m)
      = ∑' m, ∑' j, u j * v (m - j) * w (k - m) := tsum_congr fun _ ↦ tsum_mul_right.symm
    _ = ∑' j, ∑' m, u j * v (m - j) * w (k - m) := Summable.tsum_comm' hH
        (fun j ↦ hH.comp_injective (Prod.mk_right_injective j))
        (fun m ↦ hH.comp_injective (Prod.mk_left_injective m))
    _ = ∑' p : (Fin N → ℤ) × (Fin N → ℤ), u p.1 * v (p.2 - p.1) * w (k - p.2) :=
        (hH.tsum_prod' fun j ↦ hH.comp_injective (Prod.mk_right_injective j)).symm
    _ = ∑' p : (Fin N → ℤ) × (Fin N → ℤ), u (e p).1 * v ((e p).2 - (e p).1) * w (k - (e p).2) :=
        (e.tsum_eq _).symm
    _ = ∑' p : (Fin N → ℤ) × (Fin N → ℤ), u p.1 * v p.2 * w (k - p.1 - p.2) := tsum_congr hHe
    _ = ∑' j, u j * ∑' n, v n * w (k - j - n) := by
        rw [hG.tsum_prod' fun j ↦ hG.comp_injective (Prod.mk_right_injective j)]
        exact tsum_congr fun j ↦ by simp only [mul_assoc, tsum_mul_left]

theorem algebraMul_assoc {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v w : QPSobolev N s) :
    algebraMul hs (algebraMul hs u v) w = algebraMul hs u (algebraMul hs v w) := by
  ext k; simp only [algebraMul_coeff]
  exact tsum_conv_assoc u.coeff v.coeff w.coeff
    (summable_norm_coeff hs u) (summable_norm_coeff hs v) (summable_norm_coeff hs w) k

lemma add_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (u₁ u₂ v : QPSobolev N s) :
    algebraMul hs (u₁ + u₂) v = algebraMul hs u₁ v + algebraMul hs u₂ v := by
  ext k; simp only [algebraMul_coeff, add_coeff]
  have hv := summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs) v
  rw [← (summable_conv_term u₁.coeff v.coeff (summable_norm_coeff hs u₁) hv k).tsum_add
    (summable_conv_term u₂.coeff v.coeff (summable_norm_coeff hs u₂) hv k)]
  exact tsum_congr fun j ↦ add_mul _ _ _
lemma algebraMul_add {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v₁ v₂ : QPSobolev N s) :
    algebraMul hs u (v₁ + v₂) = algebraMul hs u v₁ + algebraMul hs u v₂ := by
  ext k; simp only [algebraMul_coeff, add_coeff]
  have hu := summable_norm_coeff hs u
  rw [← (summable_conv_term u.coeff v₁.coeff hu
      (summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs) v₁) k).tsum_add
    (summable_conv_term u.coeff v₂.coeff hu
      (summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs) v₂) k)]
  exact tsum_congr fun j ↦ mul_add _ _ _
lemma smul_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (c : ℝ) (u v : QPSobolev N s) :
    algebraMul hs (c • u) v = c • algebraMul hs u v := by
  ext k; simp only [algebraMul_coeff, smul_coeff, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
lemma algebraMul_smul {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) (c : ℝ)
    (v : QPSobolev N s) : algebraMul hs u (c • v) = c • algebraMul hs u v := by
  ext k; simp only [algebraMul_coeff, smul_coeff, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
lemma neg_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    algebraMul hs (-u) v = -algebraMul hs u v := by
  rw [← neg_one_smul ℝ u, smul_algebraMul, neg_one_smul]
lemma algebraMul_neg {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    algebraMul hs u (-v) = -algebraMul hs u v := by
  rw [← neg_one_smul ℝ v, algebraMul_smul, neg_one_smul]
lemma sub_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (u₁ u₂ v : QPSobolev N s) :
    algebraMul hs (u₁ - u₂) v = algebraMul hs u₁ v - algebraMul hs u₂ v := by
  rw [sub_eq_add_neg, add_algebraMul, neg_algebraMul, sub_eq_add_neg]
lemma algebraMul_sub {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v₁ v₂ : QPSobolev N s) :
    algebraMul hs u (v₁ - v₂) = algebraMul hs u v₁ - algebraMul hs u v₂ := by
  rw [sub_eq_add_neg, algebraMul_add, algebraMul_neg, sub_eq_add_neg]
@[simp] lemma zero_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (v : QPSobolev N s) :
    algebraMul hs 0 v = 0 := by ext k; simp [zero_coeff]
@[simp] lemma algebraMul_zero {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    algebraMul hs u 0 = 0 := by ext k; simp [zero_coeff]

/-- Continuous bilinear multiplication map `QPSobolev N s →L[ℝ] QPSobolev N s →L[ℝ] QPSobolev N s`
for $s > N / 2$. -/
def mulCLM {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    QPSobolev N s →L[ℝ] QPSobolev N s →L[ℝ] QPSobolev N s :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ algebraMul hs u v
          map_add' := algebraMul_add hs u
          map_smul' := fun c v ↦ algebraMul_smul hs u c v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext (add_algebraMul hs u₁ u₂)
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by simpa using smul_algebraMul hs c u v }
    (algebraConst N s) (norm_algebraMul_le hs)

@[simp] lemma mulCLM_apply {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    mulCLM hs u v = algebraMul hs u v := by rw [mulCLM, LinearMap.mkContinuous₂_apply]; rfl
lemma opNorm_mulCLM_le {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    ‖mulCLM (N := N) hs‖ ≤ algebraConst N s := by
  rw [mulCLM]; exact LinearMap.mkContinuous₂_norm_le _ (algebraConst_nonneg N s) _
lemma castLE_algebraMul {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 < s₁) (hs₂ : (N : ℝ) / 2 < s₂)
    (h : s₁ ≤ s₂) (u v : QPSobolev N s₂) :
    castLE h (algebraMul hs₂ u v) = algebraMul hs₁ (castLE h u) (castLE h v) := by ext k; simp
lemma toL2_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    toL2 (nonneg_of_div_two_lt hs) (algebraMul hs u v) =
      l1L2Mul hs u (toL2 (nonneg_of_div_two_lt hs) v) := by ext k; simp

private lemma evalComplex_conv_eq_mul (α : Fin N → ℝ) (u v : (Fin N → ℤ) → ℂ)
    (hu : Summable (fun j ↦ ‖u j‖)) (hv : Summable (fun m ↦ ‖v m‖)) (x : ℝ) :
    (∑' k : Fin N → ℤ, (∑' j : Fin N → ℤ, u j * v (k - j)) *
        Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) =
      (∑' j : Fin N → ℤ, u j * Complex.exp (Complex.I * (freqDot α j : ℂ) * (x : ℂ))) *
        (∑' m : Fin N → ℤ, v m * Complex.exp (Complex.I * (freqDot α m : ℂ) * (x : ℂ))) := by
  let f : (Fin N → ℤ) → ℂ := fun j ↦ u j * Complex.exp (Complex.I * (freqDot α j : ℂ) * (x : ℂ))
  let g : (Fin N → ℤ) → ℂ := fun m ↦ v m * Complex.exp (Complex.I * (freqDot α m : ℂ) * (x : ℂ))
  have hf : Summable (fun j ↦ ‖f j‖) := hu.congr fun j ↦ by simp [f, norm_fourierExp]
  have hg : Summable (fun m ↦ ‖g m‖) := hv.congr fun m ↦ by simp [g, norm_fourierExp]
  have hprod : Summable (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦ f p.1 * g p.2) :=
    Summable.of_norm_bounded (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      fun p ↦ by rw [norm_mul]
  let e : (Fin N → ℤ) × (Fin N → ℤ) ≃ (Fin N → ℤ) × (Fin N → ℤ) :=
    ⟨fun p ↦ (p.2, p.1 - p.2), fun p ↦ (p.1 + p.2, p.1),
     fun p ↦ Prod.ext (add_sub_cancel _ _) rfl, fun p ↦ Prod.ext rfl (add_sub_cancel_left _ _)⟩
  have he_sum : Summable (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦ f p.2 * g (p.1 - p.2)) :=
    e.summable_iff.mpr hprod
  change _ = (∑' j, f j) * ∑' m, g m
  rw [tsum_mul_tsum_of_summable_norm hf hg,
    ← e.tsum_eq (fun p : (Fin N → ℤ) × (Fin N → ℤ) ↦ f p.1 * g p.2)]
  simp only [e, Equiv.coe_fn_mk]
  rw [he_sum.tsum_prod' fun k ↦ he_sum.comp_injective (Prod.mk_right_injective k)]
  refine tsum_congr fun k ↦ ?_
  have hterm : ∀ j, f j * g (k - j) =
      u j * v (k - j) * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)) := fun j ↦ by
    have hexp : Complex.exp (Complex.I * (freqDot α j : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (freqDot α (k - j) : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [freqDot_sub, Complex.ofReal_sub]; ring
    simp only [f, g]; rw [mul_mul_mul_comm, hexp]
  rw [tsum_congr hterm, tsum_mul_right]

/-- Complex evaluation of the algebra product equals the pointwise product of complex
evaluations. -/
theorem evalComplex_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    (u v : QPSobolev N s) (x : ℝ) :
    (algebraMul hs u v).evalComplex α x = u.evalComplex α x * v.evalComplex α x := by
  simp only [evalComplex_def, algebraMul_coeff]
  exact evalComplex_conv_eq_mul α u.coeff v.coeff
    (summable_norm_coeff hs u) (summable_norm_coeff hs v) x

/-- Pointwise evaluation of the algebra product equals the pointwise product of evaluations:
$(uv)(x) = u(x) v(x)$ for $s > N / 2$. -/
theorem eval_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    (u v : QPSobolev N s) (x : ℝ) :
    (algebraMul hs u v).eval α x = u.eval α x * v.eval α x := by
  have heq := evalComplex_algebraMul hs α u v x
  rw [evalComplex_eq_ofReal α (algebraMul hs u v) x (summable_norm_coeff hs _),
    evalComplex_eq_ofReal α u x (summable_norm_coeff hs u),
    evalComplex_eq_ofReal α v x (summable_norm_coeff hs v), ← Complex.ofReal_mul] at heq
  exact Complex.ofReal_injective heq

/-- Product rule for the spatial derivative $\partial_x$: for $s > N / 2 + 1$ and
$u, v \in H^s_{qp}$, $\partial_x (uv) = (\partial_x u) v + u (\partial_x v)$ in $H^{s - 1}_{qp}$. -/
theorem derivOp_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u v : QPSobolev N s) :
    derivOp α (algebraMul (lt_trans (lt_add_one _) hs) u v) =
      algebraMul (lt_sub_iff_add_lt.mpr hs) (derivOp α u)
        (castLE (sub_le_self s zero_le_one) v) +
      algebraMul (lt_sub_iff_add_lt.mpr hs)
        (castLE (sub_le_self s zero_le_one) u) (derivOp α v) := by
  have hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  ext k; simp only [derivOp_coeff, algebraMul_coeff, add_coeff, castLE_coeff]
  have h1 := summable_conv_term (derivOp α u).coeff (castLE hle v).coeff
    (summable_norm_coeff hs₁ _) (summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs₁) _) k
  have h2 := summable_conv_term (castLE hle u).coeff (derivOp α v).coeff
    (summable_norm_coeff hs₁ _) (summable_norm_sq_of_nonneg (nonneg_of_div_two_lt hs₁) _) k
  simp only [derivOp_coeff, castLE_coeff] at h1 h2
  rw [← h1.tsum_add h2, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [show freqDot α k = freqDot α j + freqDot α (k - j) by rw [← freqDot_add, add_sub_cancel],
    Complex.ofReal_add]; ring

/-- The constant unit function $1 \in H^s_{qp}$, whose zeroth Fourier coefficient is $1$ and all
other Fourier coefficients vanish. -/
def constOne (s : ℝ) : QPSobolev N s :=
  ofFinset {0} (fun k ↦ if k = 0 then (1 : ℂ) else 0)
    (fun k hk ↦ by simp only [Finset.mem_singleton] at hk; exact ite_eq_right_iff.mpr (by tauto))
    (fun k ↦ by simp only [neg_eq_zero]; split_ifs <;> simp)

@[simp] lemma constOne_coeff (s : ℝ) (k : Fin N → ℤ) :
    (constOne (N := N) s).coeff k = if k = 0 then 1 else 0 := by rw [constOne, ofFinset_coeff]
lemma norm_constOne (N : ℕ) (s : ℝ) : ‖constOne (N := N) s‖ = 1 := by
  have hsq : ‖constOne (N := N) s‖ ^ 2 = 1 := by
    rw [norm_sq_eq, tsum_eq_single (0 : Fin N → ℤ) (fun k hk ↦ by simp [constOne_coeff, hk])]
    simp [constOne_coeff, jpBracket_zero]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (constOne (N := N) s)])
@[simp] lemma eval_constOne (α : Fin N → ℝ) (s : ℝ) (x : ℝ) :
    (constOne (N := N) s).eval α x = 1 := by
  rw [eval_def, evalComplex_def, tsum_eq_single (0 : Fin N → ℤ)
    (fun k hk ↦ by simp [constOne_coeff, hk])]; simp [constOne_coeff]
@[simp] lemma algebraMul_constOne {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    algebraMul hs u (constOne s) = u := by
  ext k; simp only [algebraMul_coeff, constOne_coeff]
  rw [tsum_eq_single k (fun j hj ↦ by simp [sub_ne_zero.mpr hj.symm])]; simp
@[simp] lemma constOne_algebraMul {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    algebraMul hs (constOne s) u = u := by
  rw [algebraMul_comm hs (constOne s) u, algebraMul_constOne]
@[simp] lemma castLE_constOne {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    castLE h (constOne (N := N) s₂) = constOne s₁ := by ext k; simp
@[simp] lemma derivOp_constOne (α : Fin N → ℝ) (s : ℝ) :
    derivOp α (constOne (N := N) s) = 0 := by
  ext k; simp only [derivOp_coeff, constOne_coeff, zero_coeff]; split_ifs with hk <;> simp [hk]

/-- Recursive $n$-th power $u^n$ in the Banach algebra $H^s_{qp}$ ($s > N / 2$). -/
def algebraPow {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) : ℕ → QPSobolev N s
  | 0 => constOne s
  | n + 1 => algebraMul hs (algebraPow hs u n) u

@[simp] lemma algebraPow_zero {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    algebraPow hs u 0 = constOne s := by
  show algebraPow hs u 0 = constOne s
  rfl
@[simp] lemma algebraPow_succ {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) (n : ℕ) :
    algebraPow hs u (n + 1) = algebraMul hs (algebraPow hs u n) u := by
  show algebraPow hs u (n + 1) = algebraMul hs (algebraPow hs u n) u
  rfl
lemma eval_algebraPow {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (u : QPSobolev N s)
    (n : ℕ) (x : ℝ) : (algebraPow hs u n).eval α x = u.eval α x ^ n := by
  show (algebraPow hs u n).eval α x = u.eval α x ^ n
  induction n with | zero => simp | succ n ih => simp [eval_algebraMul, ih, pow_succ]
lemma castLE_algebraPow {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 < s₁) (hs₂ : (N : ℝ) / 2 < s₂)
    (h : s₁ ≤ s₂) (u : QPSobolev N s₂) (n : ℕ) :
    castLE h (algebraPow hs₂ u n) = algebraPow hs₁ (castLE h u) n := by
  show castLE h (algebraPow hs₂ u n) = algebraPow hs₁ (castLE h u) n
  induction n with
  | zero => simp
  | succ n ih => simp only [algebraPow_succ, castLE_algebraMul hs₁ hs₂ h, ih]

/-- Derivative of the $(n + 1)$-st power in $H^s_{qp}$ for $s > N / 2 + 1$:
$\partial_x (u^{n + 1}) = (n + 1) u^n \partial_x u$. -/
theorem derivOp_algebraPow {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) (n : ℕ) :
    derivOp α (algebraPow (lt_trans (lt_add_one _) hs) u (n + 1)) =
      ((n : ℝ) + 1) • algebraMul (lt_sub_iff_add_lt.mpr hs)
        (castLE (sub_le_self s zero_le_one) (algebraPow (lt_trans (lt_add_one _) hs) u n))
        (derivOp α u) := by
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  induction n with
  | zero => simp
  | succ n ih =>
    rw [algebraPow_succ, derivOp_algebraMul hs α (algebraPow hs₀ u (n + 1)) u, ih]
    have hterm : algebraMul hs₁
        (((n : ℝ) + 1) • algebraMul hs₁ (castLE hle (algebraPow hs₀ u n)) (derivOp α u))
        (castLE hle u) =
        ((n : ℝ) + 1) • algebraMul hs₁ (castLE hle (algebraPow hs₀ u (n + 1))) (derivOp α u) := by
      rw [smul_algebraMul, algebraMul_assoc, algebraMul_comm hs₁ (derivOp α u) (castLE hle u),
        ← algebraMul_assoc, ← castLE_algebraMul hs₁ hs₀ hle, algebraPow_succ]
    rw [hterm]
    nth_rw 2 [← one_smul ℝ (algebraMul hs₁ (castLE hle (algebraPow hs₀ u (n + 1))) (derivOp α u))]
    rw [← add_smul]; simp [Nat.cast_add]

end ProductAndAlgebra

end QPSobolev

end Papers.arxiv_2412_12457
