module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hypergeometric Fundamental Solution for $T_\alpha$

This module formalizes under standard Lean axioms the Euler hypergeometric differential equation
around $z = 1$, the contiguous derivative identity and Euler transformation, the radial reduction
of the weighted Laplacian $T_\alpha$, the fundamental solution $G_\alpha(x)$, its radial
derivative $R G_\alpha$, and its origin asymptotics from M. Mateljević, N. Mutavdžić, and
B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`).

## Main declarations

* `Papers.«arxiv-2410.01271».eulerHypergeomOp`, `Papers.«arxiv-2410.01271».frobeniusSolOne`,
  `Papers.«arxiv-2410.01271».frobeniusSolTwo`: Euler's hypergeometric operator $H_{a,b,c}$ and
  its two Frobenius branches around $z = 1$, with ODE verifications, linear independence, and
  coincidence at $c = a + b$.
* `Papers.«arxiv-2410.01271».hasDerivAt_rpow_mul_ordinaryHypergeometric`,
  `Papers.«arxiv-2410.01271».frobeniusSolTwo_eq_euler_transform`,
  `Papers.«arxiv-2410.01271».tendsto_ordinaryHypergeometric_at_one`,
  `Papers.«arxiv-2410.01271».tendsto_ordinaryHypergeometric_div_one_sub_rpow`: contiguous
  derivative identity, Euler transformation, and Gauss summation limits as $z \to 1^-$.
* `Papers.«arxiv-2410.01271».tAlphaOp_radial_eq_eulerHypergeomOp`: radial reduction of $T_\alpha$
  to $H_{-\alpha/2, (n-2-\alpha)/2, n/2}$.
* `Papers.«arxiv-2410.01271».tAlphaPoissonConst`, `Papers.«arxiv-2410.01271».tAlphaGreenConst`,
  `Papers.«arxiv-2410.01271».tAlphaFundProfile`, `Papers.«arxiv-2410.01271».tAlphaFundSol`:
  normalization constants $c_{\alpha,n} > 0$, $d_{\alpha,n} < 0$, and fundamental solution
  $G_\alpha(x)$ satisfying $T_\alpha G_\alpha = 0$ on $\mathbb{B}^n \setminus \{0\}$, with
  strict negativity, explicit radial derivative `radialDeriv_tAlphaFundSol`, and origin
  asymptotics `tendsto_kAlpha_at_zero`, `tendsto_tAlphaFundSol_mul_norm_pow`, and
  `tendsto_radialDeriv_tAlphaFundSol_mul_norm_pow`.

## Source correspondence

* Euler hypergeometric ODE and Frobenius branches around $z = 1$ (Claim 1, `\label{sol1}`):
  `eulerHypergeomOp`, `frobeniusSolOne`, `frobeniusSolTwo`,
  `eulerHypergeomOp_frobeniusSolOne_eq_zero`, `eulerHypergeomOp_frobeniusSolTwo_eq_zero`,
  `linearIndependent_frobeniusSolOne_frobeniusSolTwo`, `frobenius_solutions_independent_around_one`,
  `frobeniusSolOne_eq_frobeniusSolTwo_of_eq_add`.
* Contiguous derivative, Euler transform (`\label{u_6}`), and Gauss summation:
  `hasDerivAt_rpow_mul_ordinaryHypergeometric`, `frobeniusSolTwo_eq_euler_transform`,
  `tendsto_ordinaryHypergeometric_at_one`, `tendsto_ordinaryHypergeometric_div_one_sub_rpow`.
* Radial $T_\alpha$-ODE and fundamental solution $G_\alpha$:
  `tAlphaOp_radial_eq_eulerHypergeomOp`, `tAlphaPoissonConst`, `tAlphaGreenConst`,
  `tAlphaFundProfile`, `tAlphaFundSol`, `tAlphaOp_tAlphaFundSol_eq_zero`,
  `radialDeriv_tAlphaFundSol`, `tendsto_kAlpha_at_zero`, `tendsto_tAlphaFundSol_mul_norm_pow`,
  `tendsto_radialDeriv_tAlphaFundSol_mul_norm_pow`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2410_01271

/-! ### 1. Euler Hypergeometric ODE and Frobenius Branches Around $z = 1$ -/

section EulerHypergeometric

/-- Euler's hypergeometric differential operator
$H_{a,b,c} w(z) = z(1 - z) w''(z) + (c - (a + b + 1) z) w'(z) - a b w(z)$. -/
def eulerHypergeomOp (a b c : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z - a * b * w z

/-- Definitional unfolding of `eulerHypergeomOp` as a function. -/
theorem eulerHypergeomOp_def (a b c : ℝ) (w : ℝ → ℝ) :
    eulerHypergeomOp a b c w = fun z ↦
      z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z - a * b * w z := by
  ext z; rw [eulerHypergeomOp]

/-- Pointwise evaluation of `eulerHypergeomOp`. -/
@[simp] theorem eulerHypergeomOp_apply (a b c : ℝ) (w : ℝ → ℝ) (z : ℝ) :
    eulerHypergeomOp a b c w z =
      z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z - a * b * w z := by
  rw [eulerHypergeomOp]

/-- First Frobenius branch $X_1(z) = {}_2F_1(a, b; 1 + a + b - c; 1 - z)$ around $z = 1$. -/
def frobeniusSolOne (a b c z : ℝ) : ℝ :=
  ordinaryHypergeometric a b (1 + a + b - c) (1 - z)

/-- Definitional unfolding of `frobeniusSolOne` as a function. -/
theorem frobeniusSolOne_def (a b c : ℝ) :
    frobeniusSolOne a b c = fun z ↦ ordinaryHypergeometric a b (1 + a + b - c) (1 - z) := by
  ext z; rw [frobeniusSolOne]

/-- Pointwise evaluation of `frobeniusSolOne`. -/
@[simp] theorem frobeniusSolOne_apply (a b c z : ℝ) :
    frobeniusSolOne a b c z = ordinaryHypergeometric a b (1 + a + b - c) (1 - z) := by
  rw [frobeniusSolOne]

/-- Second Frobenius branch
$X_2(z) = (1 - z)^{c - a - b} {}_2F_1(c - a, c - b; 1 + c - a - b; 1 - z)$ around $z = 1$. -/
def frobeniusSolTwo (a b c z : ℝ) : ℝ :=
  (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z)

/-- Definitional unfolding of `frobeniusSolTwo` as a function. -/
theorem frobeniusSolTwo_def (a b c : ℝ) :
    frobeniusSolTwo a b c = fun z ↦
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z) := by
  ext z; rw [frobeniusSolTwo]

/-- Pointwise evaluation of `frobeniusSolTwo`. -/
@[simp] theorem frobeniusSolTwo_apply (a b c z : ℝ) :
    frobeniusSolTwo a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z) := by
  rw [frobeniusSolTwo]

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma eulerHypergeomOp_const_mul (a b c s : ℝ) {w : ℝ → ℝ} {z : ℝ} :
    eulerHypergeomOp a b c (fun t ↦ s * w t) z = s * eulerHypergeomOp a b c w z := by
  have hd1 : deriv (fun t ↦ s * w t) = fun t ↦ s * deriv w t := by
    ext t; exact deriv_const_mul_field s
  have hd2 : deriv (deriv (fun t ↦ s * w t)) z = s * deriv (deriv w) z := by
    rw [hd1]; exact deriv_const_mul_field s
  rw [eulerHypergeomOp_apply, eulerHypergeomOp_apply, hd2, congrFun hd1 z]
  ring

private lemma eulerHypergeomOp_comp_one_sub (a b c : ℝ) {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f (1 - z)) :
    eulerHypergeomOp a b c (fun t ↦ f (1 - t)) z =
      eulerHypergeomOp a b (1 + a + b - c) f (1 - z) := by
  have hf_nhds : ∀ᶠ s in 𝓝 (1 - z), ContDiffAt ℝ 2 f s := hf.eventually (by decide)
  have hcont_sub : ContinuousAt (fun t : ℝ ↦ 1 - t) z :=
    (continuous_const.sub continuous_id).continuousAt
  have hd1_ev : (deriv fun s ↦ f (1 - s)) =ᶠ[𝓝 z] fun t ↦ -deriv f (1 - t) := by
    filter_upwards [hcont_sub.eventually hf_nhds] with t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt f (deriv f (1 - t)) (1 - t) :=
      (ht.differentiableAt (by norm_num)).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (1 - s)) (deriv f (1 - t) * -1) t :=
      HasDerivAt.comp (h₂ := f) (h := fun s : ℝ ↦ 1 - s) t h2 h1
    simpa using hcomp.deriv
  have hd1 : deriv (fun s ↦ f (1 - s)) z = -deriv f (1 - z) := hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun s ↦ f (1 - s))) z = deriv (deriv f) (1 - z) := by
    rw [hd1_ev.deriv_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) (1 - z)) (1 - z) :=
      (differentiableAt_deriv_of_contDiffAt hf).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ -deriv f (1 - s)) (-(deriv (deriv f) (1 - z) * -1)) z :=
      (HasDerivAt.comp (h₂ := deriv f) (h := fun s : ℝ ↦ 1 - s) z h2 h1).neg
    simpa using hcomp.deriv
  rw [eulerHypergeomOp_apply, eulerHypergeomOp_apply, hd1, hd2]
  ring

private lemma eulerHypergeomOp_rpow_mul (a b γ : ℝ) {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hf : ContDiffAt ℝ 2 f s) :
    eulerHypergeomOp a b (1 - γ) (fun t ↦ t ^ γ * f t) s =
      s ^ γ * eulerHypergeomOp (a + γ) (b + γ) (1 + γ) f s := by
  have hf_nhds : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 f t := hf.eventually (by decide)
  have hd1_ev : (deriv fun u ↦ u ^ γ * f u) =ᶠ[𝓝 s]
      fun t ↦ γ * t ^ (γ - 1) * f t + t ^ γ * deriv f t := by
    filter_upwards [Ioi_mem_nhds hs, hf_nhds] with t ht hft
    have hrp : HasDerivAt (fun u : ℝ ↦ u ^ γ) (γ * t ^ (γ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    have hfd : HasDerivAt f (deriv f t) t := (hft.differentiableAt (by norm_num)).hasDerivAt
    have hmul : HasDerivAt (fun u : ℝ ↦ u ^ γ * f u)
        (γ * t ^ (γ - 1) * f t + t ^ γ * deriv f t) t := hrp.mul hfd
    exact hmul.deriv
  have hd1 : deriv (fun u ↦ u ^ γ * f u) s = γ * s ^ (γ - 1) * f s + s ^ γ * deriv f s :=
    hd1_ev.self_of_nhds
  have hd2 : deriv (deriv (fun u ↦ u ^ γ * f u)) s =
      γ * (γ - 1) * s ^ (γ - 2) * f s + 2 * γ * s ^ (γ - 1) * deriv f s +
        s ^ γ * deriv (deriv f) s := by
    rw [hd1_ev.deriv_eq]
    have hrp1 : HasDerivAt (fun u : ℝ ↦ u ^ (γ - 1)) ((γ - 1) * s ^ (γ - 1 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hrp0 : HasDerivAt (fun u : ℝ ↦ u ^ γ) (γ * s ^ (γ - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hfd : HasDerivAt f (deriv f s) s := (hf.differentiableAt (by norm_num)).hasDerivAt
    have hfd2 : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
      (differentiableAt_deriv_of_contDiffAt hf).hasDerivAt
    have hsum : HasDerivAt (fun u ↦ γ * u ^ (γ - 1) * f u + u ^ γ * deriv f u)
        (((γ * ((γ - 1) * s ^ (γ - 1 - 1))) * f s + γ * s ^ (γ - 1) * deriv f s) +
          (γ * s ^ (γ - 1) * deriv f s + s ^ γ * deriv (deriv f) s)) s :=
      ((hrp1.const_mul γ).mul hfd).add (hrp0.mul hfd2)
    rw [hsum.deriv, show γ - 1 - 1 = γ - 2 by ring]
    ring
  have hs1 : s * s ^ (γ - 1) = s ^ γ := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne' (γ - 1), sub_add_cancel]
  have hs2 : s * s ^ (γ - 2) = s ^ (γ - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne' (γ - 2), show γ - 2 + 1 = γ - 1 by ring]
  have hs2' : s * (s * s ^ (γ - 2)) = s ^ γ := by rw [hs2, hs1]
  rw [eulerHypergeomOp_apply, eulerHypergeomOp_apply, hd1, hd2]
  linear_combination
    (γ * (γ - 1) * f s) * (hs2 - hs2') +
    (2 * γ * deriv f s - (a + b + 1) * γ * f s - 2 * γ * s * deriv f s) * hs1

private lemma one_sub_mem_ball_zero_one {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    1 - z ∈ ball (0 : ℝ) 1 := by
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz.2)]
  linarith [hz.1]

private lemma tendsto_one_sub_at_one :
    Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hc : ContinuousAt (fun z : ℝ ↦ 1 - z) (1 : ℝ) := continuousAt_const.sub continuousAt_id
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_ordinaryHypergeometric_one_sub_at_one (a b c : ℝ) :
    Tendsto (fun z : ℝ ↦ ordinaryHypergeometric a b c (1 - z)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) (0 : ℝ) :=
    (Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 0) a b
      c).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  simpa [Function.comp_def, ordinaryHypergeometric_zero] using
    hcont.tendsto.comp tendsto_one_sub_at_one

private lemma tendsto_one_sub_rpow_at_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun z : ℝ ↦ (1 - z) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto.comp tendsto_one_sub_at_one

/-- The first Frobenius branch $X_1(z) = {}_2F_1(a, b; 1 + a + b - c; 1 - z)$ solves Euler's
hypergeometric equation $H_{a,b,c} X_1 = 0$ on $(0, 1)$ whenever
$1 + a + b - c \notin \mathbb{Z}_{\le 0}$. -/
theorem eulerHypergeomOp_frobeniusSolOne_eq_zero (a b c : ℝ)
    (hc : ∀ k : ℕ, 1 + a + b - c + k ≠ 0) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    eulerHypergeomOp a b c (frobeniusSolOne a b c) z = 0 := by
  have h1z : 1 - z ∈ ball (0 : ℝ) 1 := one_sub_mem_ball_zero_one hz
  have hcd : ContDiffAt ℝ 2 (ordinaryHypergeometric a b (1 + a + b - c)) (1 - z) :=
    (Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 2) a b
      (1 + a + b - c)).contDiffAt (isOpen_ball.mem_nhds h1z)
  rw [frobeniusSolOne_def, eulerHypergeomOp_comp_one_sub a b c hcd, eulerHypergeomOp_apply]
  exact ordinaryHypergeometric_ode a b hc (mem_ball_zero_iff.mp h1z)

/-- The second Frobenius branch
$X_2(z) = (1 - z)^{c - a - b} {}_2F_1(c - a, c - b; 1 + c - a - b; 1 - z)$ solves Euler's
hypergeometric equation $H_{a,b,c} X_2 = 0$ on $(0, 1)$ whenever
$1 + c - a - b \notin \mathbb{Z}_{\le 0}$. -/
theorem eulerHypergeomOp_frobeniusSolTwo_eq_zero (a b c : ℝ)
    (hc : ∀ k : ℕ, 1 + c - a - b + k ≠ 0) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    eulerHypergeomOp a b c (frobeniusSolTwo a b c) z = 0 := by
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have h1z : 1 - z ∈ ball (0 : ℝ) 1 := one_sub_mem_ball_zero_one hz
  have hF_cd : ContDiffAt ℝ 2 (ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b)) (1 - z) :=
    (Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 2) (c - a) (c - b)
      (1 + c - a - b)).contDiffAt (isOpen_ball.mem_nhds h1z)
  have hg_cd : ContDiffAt ℝ 2
      (fun s : ℝ ↦ s ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) s)
      (1 - z) :=
    (Real.contDiffAt_rpow_const_of_ne h1z_pos.ne').mul hF_cd
  rw [frobeniusSolTwo_def, eulerHypergeomOp_comp_one_sub a b c hg_cd,
    show 1 + a + b - c = 1 - (c - a - b) by ring,
    eulerHypergeomOp_rpow_mul a b (c - a - b) h1z_pos hF_cd,
    show a + (c - a - b) = c - b by ring, show b + (c - a - b) = c - a by ring,
    show 1 + (c - a - b) = 1 + c - a - b by ring, eulerHypergeomOp_apply]
  have hode := ordinaryHypergeometric_ode (c - a) (c - b) hc (mem_ball_zero_iff.mp h1z)
  have hcomm : (1 - z) * (1 - (1 - z)) *
        deriv (deriv (ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b))) (1 - z) +
      (1 + c - a - b - (c - b + (c - a) + 1) * (1 - z)) *
        deriv (ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b)) (1 - z) -
      (c - b) * (c - a) * ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z) = 0 := by
    linear_combination hode
  rw [hcomm, mul_zero]

/-- Linear independence of the two Frobenius branches around $z = 1$ on $(0, 1)$ whenever
$c - a - b \ne 0$. -/
theorem linearIndependent_frobeniusSolOne_frobeniusSolTwo {a b c : ℝ} (hcab : c - a - b ≠ 0) :
    LinearIndependent ℝ
      ![fun z : Ioo (0 : ℝ) 1 ↦ frobeniusSolOne a b c z,
        fun z : Ioo (0 : ℝ) 1 ↦ frobeniusSolTwo a b c z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hpt : ∀ z ∈ Ioo (0 : ℝ) 1,
      g 0 * frobeniusSolOne a b c z + g 1 * frobeniusSolTwo a b c z = 0 := fun z hz ↦ by
    simpa [Fin.sum_univ_two] using congrFun hg ⟨z, hz⟩
  have hF1 := tendsto_ordinaryHypergeometric_one_sub_at_one a b (1 + a + b - c)
  have hF2 := tendsto_ordinaryHypergeometric_one_sub_at_one (c - a) (c - b) (1 + c - a - b)
  have h1z_ev : ∀ᶠ z in 𝓝[<] (1 : ℝ), z ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hg01 : g 0 = 0 ∧ g 1 = 0 := by
    rcases lt_or_gt_of_ne hcab with hneg | hpos
    · have h0_sc : Tendsto (fun z : ℝ ↦
          g 0 * ((1 - z) ^ (-(c - a - b)) * ordinaryHypergeometric a b (1 + a + b - c) (1 - z)) +
            g 1 * ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z))
          (𝓝[<] 1) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1z_ev] with z hz
        have hrp : (1 - z) ^ (-(c - a - b)) * (1 - z) ^ (c - a - b) = 1 := by
          rw [← Real.rpow_add (sub_pos.mpr hz.2), neg_add_cancel, Real.rpow_zero]
        have h := congrArg (fun t ↦ (1 - z) ^ (-(c - a - b)) * t) (hpt z hz)
        simp only [mul_zero, frobeniusSolOne_apply, frobeniusSolTwo_apply] at h
        rw [mul_add, mul_left_comm ((1 - z) ^ (-(c - a - b))) (g 0),
          mul_left_comm ((1 - z) ^ (-(c - a - b))) (g 1), ← mul_assoc _ ((1 - z) ^ (c - a - b)),
          hrp, one_mul] at h
        exact h.symm
      have hg1 : g 1 = 0 := tendsto_nhds_unique
        (by simpa using (((tendsto_one_sub_rpow_at_one (neg_pos.mpr hneg)).mul hF1).const_mul
          (g 0)).add (hF2.const_mul (g 1))) h0_sc
      have hg0 : g 0 = 0 := tendsto_nhds_unique (by simpa using hF1.const_mul (g 0)) <|
        tendsto_const_nhds.congr' (by
          filter_upwards [h1z_ev] with z hz
          have h := hpt z hz
          simp only [hg1, zero_mul, add_zero, frobeniusSolOne_apply] at h
          exact h.symm)
      exact ⟨hg0, hg1⟩
    · have h0_lin : Tendsto (fun z : ℝ ↦
          g 0 * ordinaryHypergeometric a b (1 + a + b - c) (1 - z) +
            g 1 * ((1 - z) ^ (c - a - b) *
              ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z)))
          (𝓝[<] 1) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1z_ev] with z hz
        simpa [frobeniusSolOne_apply, frobeniusSolTwo_apply] using (hpt z hz).symm
      have hg0 : g 0 = 0 := tendsto_nhds_unique
        (by
          simpa using (hF1.const_mul (g 0)).add
            (((tendsto_one_sub_rpow_at_one hpos).mul hF2).const_mul (g 1)))
        h0_lin
      have hg1 : g 1 = 0 := tendsto_nhds_unique (by simpa using hF2.const_mul (g 1)) <|
        tendsto_const_nhds.congr' (by
          filter_upwards [h1z_ev] with z hz
          have h := hpt z hz
          simp only [hg0, zero_mul, zero_add, frobeniusSolTwo_apply] at h
          have hrp_ne : (1 - z) ^ (c - a - b) ≠ 0 :=
            (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _).ne'
          have h' : (1 - z) ^ (c - a - b) *
              (g 1 * ordinaryHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z)) = 0 := by
            linear_combination h
          exact ((mul_eq_zero.mp h').resolve_left hrp_ne).symm)
      exact ⟨hg0, hg1⟩
  intro i; fin_cases i
  · exact hg01.1
  · exact hg01.2

/-- Combined Frobenius theorem around $z = 1$: when $c - a - b \notin \mathbb{Z}$, both branches
$X_1$ and $X_2$ solve Euler's hypergeometric ODE on $(0, 1)$ and are linearly independent. -/
theorem frobenius_solutions_independent_around_one {a b c : ℝ} (hcab : ∀ k : ℤ, c - a - b ≠ k) :
    (∀ z ∈ Ioo (0 : ℝ) 1, eulerHypergeomOp a b c (frobeniusSolOne a b c) z = 0) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, eulerHypergeomOp a b c (frobeniusSolTwo a b c) z = 0) ∧
      LinearIndependent ℝ
        ![fun z : Ioo (0 : ℝ) 1 ↦ frobeniusSolOne a b c z,
          fun z : Ioo (0 : ℝ) 1 ↦ frobeniusSolTwo a b c z] := by
  refine ⟨fun z hz ↦ eulerHypergeomOp_frobeniusSolOne_eq_zero a b c (fun k h ↦ ?_) hz,
    fun z hz ↦ eulerHypergeomOp_frobeniusSolTwo_eq_zero a b c (fun k h ↦ ?_) hz,
    linearIndependent_frobeniusSolOne_frobeniusSolTwo (by simpa using hcab 0)⟩
  · exact hcab (k + 1 : ℕ) (by push_cast; linarith)
  · exact hcab (-((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)

/-- Coincidence of the two Frobenius branches when $c = a + b$. -/
theorem frobeniusSolOne_eq_frobeniusSolTwo_of_eq_add {a b c : ℝ} (hc : c = a + b) (z : ℝ) :
    frobeniusSolOne a b c z = frobeniusSolTwo a b c z ∧
      frobeniusSolOne a b c z = ordinaryHypergeometric a b 1 (1 - z) := by
  subst hc
  have h1 : frobeniusSolOne a b (a + b) z = ordinaryHypergeometric a b 1 (1 - z) := by
    rw [frobeniusSolOne_apply, show 1 + a + b - (a + b) = 1 by ring]
  have h2 : frobeniusSolTwo a b (a + b) z = ordinaryHypergeometric a b 1 (1 - z) := by
    rw [frobeniusSolTwo_apply, show a + b - a - b = 0 by ring, Real.rpow_zero, one_mul,
      show a + b - a = b by ring, show a + b - b = a by ring,
      show 1 + (a + b) - a - b = 1 by ring]
    exact ordinaryHypergeometric_symm b a 1 (1 - z)
  exact ⟨h1.trans h2.symm, h1⟩

end EulerHypergeometric

/-! ### 2. Contiguous Derivative, Euler Transformation, and Gauss Summation -/

section ContiguousAndTransform

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hc k)

private lemma contiguous_coeff_shift (a b c : ℝ) (hc : ∀ k : ℕ, c - 1 + k ≠ 0) (k : ℕ) :
    (c - 1) * ordinaryHypergeometricCoefficient a b c (k + 1) +
        (a * b / c) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) k =
      (c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1) := by
  have hc_sub : ∀ j : ℕ, c + j ≠ 0 := fun j ↦ by
    rw [show c + (j : ℝ) = c - 1 + ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact hc (j + 1)
  have hc0 : c ≠ 0 := by simpa using hc_sub 0
  have hcm1 : c - 1 ≠ 0 := by simpa using hc 0
  have hck : c + k ≠ 0 := hc_sub k
  have hpc_k : (ascPochhammer ℝ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hc_sub k
  have hp_left : ∀ u : ℝ, (ascPochhammer ℝ (k + 1)).eval u = u * (ascPochhammer ℝ k).eval (u + 1) :=
    fun u ↦ by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hpc_right : (ascPochhammer ℝ (k + 1)).eval c = (ascPochhammer ℝ k).eval c * (c + k) :=
    ascPochhammer_succ_eval k c
  have hpc_eq : c * (ascPochhammer ℝ k).eval (c + 1) = (ascPochhammer ℝ k).eval c * (c + k) :=
    (hp_left c).symm.trans hpc_right
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hkfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hpc1_eq : (ascPochhammer ℝ k).eval (c + 1) = (ascPochhammer ℝ k).eval c * (c + k) / c := by
    rw [← hpc_eq, mul_div_cancel_left₀ _ hc0]
  simp only [ordinaryHypergeometricCoefficient]
  rw [hfac, hp_left a, hp_left b, hp_left (c - 1), sub_add_cancel, hpc_right, hpc1_eq]
  field_simp [hc0, hcm1, hck, hpc_k, hkfac, hk1]
  ring

private lemma contiguous_ordinaryHypergeometric_sub_one (a b c x : ℝ)
    (hc : ∀ k : ℕ, c - 1 + k ≠ 0) (hx : ‖x‖ < 1) :
    (c - 1) * ordinaryHypergeometric a b c x +
        (a * b / c) * x * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x =
      (c - 1) * ordinaryHypergeometric a b (c - 1) x := by
  have hs1 := (hasSum_ordinaryHypergeometric a b c hx).mul_left (c - 1)
  have hs2_raw := (hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hx).mul_left
    ((a * b / c) * x)
  let g : ℕ → ℝ
    | 0 => 0
    | k + 1 => (a * b / c) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) k *
        x ^ (k + 1)
  have hs2 : HasSum g ((a * b / c) * x * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, g, sub_zero]
    exact hs2_raw.congr_fun fun k ↦ by rw [pow_succ]; ring
  have hs3 := (hasSum_ordinaryHypergeometric a b (c - 1) hx).mul_left (c - 1)
  have hsum_eq : (fun k : ℕ ↦
      (c - 1) * (ordinaryHypergeometricCoefficient a b c k * x ^ k) + g k) =
      fun k : ℕ ↦ (c - 1) * (ordinaryHypergeometricCoefficient a b (c - 1) k * x ^ k) := by
    funext k
    cases k with
    | zero => simp [g, ordinaryHypergeometricCoefficient]
    | succ k =>
      dsimp only [g]
      linear_combination (x ^ (k + 1)) * contiguous_coeff_shift a b c hc k
  exact (hs1.add hs2).unique (hsum_eq ▸ hs3)

/-- Contiguous derivative formula
$\frac{d}{dx}\bigl[x^{c-1} {}_2F_1(a, b; c; x)\bigr] = (c - 1) x^{c - 2} {}_2F_1(a, b; c - 1; x)$
for $x \in (0, 1)$ and $c - 1 \notin \mathbb{Z}_{\le 0}$. -/
theorem hasDerivAt_rpow_mul_ordinaryHypergeometric (a b c : ℝ)
    (hc : ∀ k : ℕ, c - 1 + k ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ (c - 1) * ordinaryHypergeometric a b c t)
      ((c - 1) * x ^ (c - 2) * ordinaryHypergeometric a b (c - 1) x) x := by
  have hc_sub : ∀ k : ℕ, c + k ≠ 0 := fun k ↦ by
    rw [show c + (k : ℝ) = c - 1 + ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    exact hc (k + 1)
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (c - 1)) ((c - 1) * x ^ (c - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
  have h2 := hasDerivAt_ordinaryHypergeometric a b hc_sub hx_norm
  refine (h1.mul h2).congr_deriv ?_
  have hxp : x ^ (c - 1) = x ^ (c - 2) * x := by
    rw [← Real.rpow_add_one hx.1.ne' (c - 2), show c - 2 + 1 = c - 1 by ring]
  rw [show c - 1 - 1 = c - 2 by ring, hxp]
  linear_combination x ^ (c - 2) * contiguous_ordinaryHypergeometric_sub_one a b c x hc hx_norm

/-- Euler transformation identity for the second Frobenius branch around $z = 1$:
$X_2(x) = x^{1 - c} (1 - x)^{c - a - b} {}_2F_1(1 - a, 1 - b; 1 + c - a - b; 1 - x)$ on $(0, 1)$. -/
theorem frobeniusSolTwo_eq_euler_transform (a b c : ℝ)
    (hc : ∀ k : ℕ, 1 + c - a - b + k ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    frobeniusSolTwo a b c x =
      x ^ (1 - c) * (1 - x) ^ (c - a - b) *
        ordinaryHypergeometric (1 - a) (1 - b) (1 + c - a - b) (1 - x) := by
  have h1x_abs : |1 - x| < 1 := by rw [abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
  rw [frobeniusSolTwo_apply,
    Real.ordinaryHypergeometric_euler_transform (c - a) (c - b) hc h1x_abs,
    show 1 - (1 - x) = x by ring, show 1 + c - a - b - (c - a) - (c - b) = 1 - c by ring,
    show 1 + c - a - b - (c - a) = 1 - b by ring, show 1 + c - a - b - (c - b) = 1 - a by ring,
    ordinaryHypergeometric_symm (1 - b) (1 - a)]
  ring

/-- Gauss's summation theorem as $z \to 1^-$ when $c \notin \mathbb{Z}_{\le 0}$ and $c > a + b$. -/
theorem tendsto_ordinaryHypergeometric_at_one {a b c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hcab : 0 < c - a - b) :
    Tendsto (ordinaryHypergeometric a b c) (𝓝[<] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)))) :=
  Real.tendsto_ordinaryHypergeometric_one_left hc hcab

/-- Power-law blow-up limit as $z \to 1^-$ when $c \notin \mathbb{Z}_{\le 0}$ and $c < a + b$:
$\lim_{z \to 1^-} (1 - z)^{a + b - c} {}_2F_1(a, b; c; z) =
\frac{\Gamma(c)\Gamma(a + b - c)}{\Gamma(a)\Gamma(b)}$. -/
theorem tendsto_ordinaryHypergeometric_div_one_sub_rpow {a b c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hcab : c < a + b) :
    Tendsto (fun z : ℝ ↦ ordinaryHypergeometric a b c z / (1 - z) ^ (c - a - b)) (𝓝[<] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b))) := by
  have hlim := Real.tendsto_ordinaryHypergeometric_one_left (a := c - a) (b := c - b) hc
    (by linarith)
  rw [show c - (c - a) - (c - b) = a + b - c by ring,
    show c - (c - a) = a by ring, show c - (c - b) = b by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hne : (1 - z) ^ (c - a - b) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _).ne'
  rw [Real.ordinaryHypergeometric_euler_transform a b hc hz_abs, mul_div_cancel_left₀ _ hne]

end ContiguousAndTransform

/-! ### 3. Radial $T_\alpha$-ODE, Normalization Constants, and Fundamental Solution $G_\alpha$ -/

section FundamentalSolution

variable {n : ℕ}

/-- Reduction of $T_\alpha$ on a radial profile $y \mapsto g(\|y\|^2)$ to Euler's hypergeometric
operator with parameters $a = -\alpha/2$, $b = (n - 2 - \alpha)/2$, $c = n/2$. -/
theorem tAlphaOp_radial_eq_eulerHypergeomOp (α : ℝ) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2)) :
    tAlphaOp α (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2)) x =
      4 * eulerHypergeomOp (-α / 2) (((n : ℝ) - 2 - α) / 2) ((n : ℝ) / 2) g (‖x‖ ^ 2) := by
  rw [tAlphaOp_comp_norm_sq α hg, eulerHypergeomOp_apply]
  ring

/-- Positive Poisson normalization constant
$c_{\alpha,n} = \omega_{n-1}^{-1} \frac{\Gamma(\frac{\alpha+n}{2})\Gamma(\frac{\alpha+2}{2})}
{\Gamma(\alpha+1)\Gamma(\frac{n}{2})}$ relative to Euclidean surface measure `volume.toSphere`. -/
def tAlphaPoissonConst (n : ℕ) (α : ℝ) : ℝ :=
  (TauCeti.roundSphereVolume (n - 1))⁻¹ *
    (Real.Gamma ((α + n) / 2) * Real.Gamma ((α + 2) / 2) /
      (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) / 2)))

/-- Definitional unfolding of `tAlphaPoissonConst`. -/
theorem tAlphaPoissonConst_def (n : ℕ) (α : ℝ) :
    tAlphaPoissonConst n α =
      (TauCeti.roundSphereVolume (n - 1))⁻¹ *
        (Real.Gamma ((α + n) / 2) * Real.Gamma ((α + 2) / 2) /
          (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) / 2))) := by
  rw [tAlphaPoissonConst]

/-- Negative fundamental-solution normalization constant
$d_{\alpha,n} = -\omega_{n-1}^{-1} \frac{\Gamma(\frac{\alpha+n}{2})\Gamma(\frac{\alpha+2}{2})}
{2\,\Gamma(\alpha+2)\Gamma(\frac{n}{2})}$ relative to Lebesgue measure and `volume.toSphere`. -/
def tAlphaGreenConst (n : ℕ) (α : ℝ) : ℝ :=
  -(TauCeti.roundSphereVolume (n - 1))⁻¹ *
    (Real.Gamma ((α + n) / 2) * Real.Gamma ((α + 2) / 2) /
      (2 * Real.Gamma (α + 2) * Real.Gamma ((n : ℝ) / 2)))

/-- Definitional unfolding of `tAlphaGreenConst`. -/
theorem tAlphaGreenConst_def (n : ℕ) (α : ℝ) :
    tAlphaGreenConst n α =
      -(TauCeti.roundSphereVolume (n - 1))⁻¹ *
        (Real.Gamma ((α + n) / 2) * Real.Gamma ((α + 2) / 2) /
          (2 * Real.Gamma (α + 2) * Real.Gamma ((n : ℝ) / 2))) := by
  rw [tAlphaGreenConst]

/-- Positivity of $c_{\alpha,n}$ for $n \ge 1$ and $\alpha > -1$. -/
theorem tAlphaPoissonConst_pos (hn : 1 ≤ n) {α : ℝ} (hα : -1 < α) :
    0 < tAlphaPoissonConst n α := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [tAlphaPoissonConst_def]
  exact mul_pos (inv_pos.mpr (TauCeti.roundSphereVolume_pos (n - 1)))
    (div_pos
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))

/-- Negativity of $d_{\alpha,n}$ for $n \ge 1$ and $\alpha > -1$. -/
theorem tAlphaGreenConst_neg (hn : 1 ≤ n) {α : ℝ} (hα : -1 < α) :
    tAlphaGreenConst n α < 0 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [tAlphaGreenConst_def, neg_mul]
  exact neg_lt_zero.mpr <|
    mul_pos (inv_pos.mpr (TauCeti.roundSphereVolume_pos (n - 1)))
      (div_pos
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
        (mul_pos (mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith)))
          (Real.Gamma_pos_of_pos (by linarith))))

/-- Exact identity $-2(\alpha + 1) d_{\alpha,n} = c_{\alpha,n}$ for $\alpha > -1$. -/
theorem neg_two_mul_add_one_mul_tAlphaGreenConst (n : ℕ) {α : ℝ} (hα : -1 < α) :
    -2 * (α + 1) * tAlphaGreenConst n α = tAlphaPoissonConst n α := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have hG : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1]
  rw [tAlphaGreenConst_def, tAlphaPoissonConst_def, hG]
  field_simp [hα1]

/-- Euclidean specialization $c_{0,n} = \omega_{n-1}^{-1}$ for $n \ge 1$. -/
theorem tAlphaPoissonConst_zero (hn : 1 ≤ n) :
    tAlphaPoissonConst n 0 = (TauCeti.roundSphereVolume (n - 1))⁻¹ := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hGn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [tAlphaPoissonConst_def, zero_add, zero_add, zero_add, show (2 : ℝ) / 2 = 1 by norm_num,
    Real.Gamma_one, mul_one, one_mul, div_self hGn, mul_one]

/-- Euclidean specialization $d_{0,n} = -(2 \omega_{n-1})^{-1}$ for $n \ge 1$. -/
theorem tAlphaGreenConst_zero (hn : 1 ≤ n) :
    tAlphaGreenConst n 0 = -(2 * TauCeti.roundSphereVolume (n - 1))⁻¹ := by
  have h := neg_two_mul_add_one_mul_tAlphaGreenConst n (show (-1 : ℝ) < 0 by norm_num)
  rw [tAlphaPoissonConst_zero hn] at h
  have hω : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos _).ne'
  field_simp [hω] at h ⊢
  linarith

/-- Hyperbolic specialization $c_{n-2,n} = \omega_{n-1}^{-1}$ for $n \ge 2$. -/
theorem tAlphaPoissonConst_sub_two (hn : 2 ≤ n) :
    tAlphaPoissonConst n ((n : ℝ) - 2) = (TauCeti.roundSphereVolume (n - 1))⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hGn1 : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn2 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [tAlphaPoissonConst_def, show ((n : ℝ) - 2 + (n : ℝ)) / 2 = (n : ℝ) - 1 by ring,
    show ((n : ℝ) - 2 + 2) / 2 = (n : ℝ) / 2 by ring, show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring]
  field_simp [hGn1, hGn2]

/-- Radial profile $t \mapsto d_{\alpha,n} (1 - t)^{\alpha + 1}
{}_2F_1(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha + 2; 1 - t)$ of the fundamental solution. -/
def tAlphaFundProfile (n : ℕ) (α t : ℝ) : ℝ :=
  tAlphaGreenConst n α * (1 - t) ^ (α + 1) *
    ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - t)

/-- Definitional unfolding of `tAlphaFundProfile` as a function. -/
theorem tAlphaFundProfile_def (n : ℕ) (α : ℝ) :
    tAlphaFundProfile n α = fun t ↦
      tAlphaGreenConst n α * (1 - t) ^ (α + 1) *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - t) := by
  ext t; rw [tAlphaFundProfile]

/-- Pointwise evaluation of `tAlphaFundProfile`. -/
@[simp] theorem tAlphaFundProfile_apply (n : ℕ) (α t : ℝ) :
    tAlphaFundProfile n α t =
      tAlphaGreenConst n α * (1 - t) ^ (α + 1) *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - t) := by
  rw [tAlphaFundProfile]

/-- Fundamental solution $G_\alpha(x) = d_{\alpha,n} (1 - \|x\|^2)^{\alpha + 1}
{}_2F_1(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha + 2; 1 - \|x\|^2)$ for $T_\alpha$. -/
def tAlphaFundSol (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tAlphaGreenConst n α * (1 - ‖x‖ ^ 2) ^ (α + 1) *
    ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - ‖x‖ ^ 2)

/-- Definitional unfolding of `tAlphaFundSol` as a function. -/
theorem tAlphaFundSol_def (n : ℕ) (α : ℝ) :
    tAlphaFundSol n α = fun x ↦
      tAlphaGreenConst n α * (1 - ‖x‖ ^ 2) ^ (α + 1) *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - ‖x‖ ^ 2) := by
  ext x; rw [tAlphaFundSol]

/-- Pointwise evaluation of `tAlphaFundSol`. -/
@[simp] theorem tAlphaFundSol_apply (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaFundSol n α x =
      tAlphaGreenConst n α * (1 - ‖x‖ ^ 2) ^ (α + 1) *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - ‖x‖ ^ 2) := by
  rw [tAlphaFundSol]

/-- Radial profile factorization $G_\alpha(x) = g_{\alpha,n}(\|x\|^2)$. -/
theorem tAlphaFundSol_eq_profile (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaFundSol n α x = tAlphaFundProfile n α (‖x‖ ^ 2) := by
  rw [tAlphaFundSol_apply, tAlphaFundProfile_apply]

private lemma tAlphaFundProfile_eq_mul_frobeniusSolTwo (n : ℕ) (α t : ℝ) :
    tAlphaFundProfile n α t =
      tAlphaGreenConst n α *
        frobeniusSolTwo (-α / 2) (((n : ℝ) - 2 - α) / 2) ((n : ℝ) / 2) t := by
  rw [tAlphaFundProfile_apply, frobeniusSolTwo_apply,
    show (n : ℝ) / 2 - -α / 2 - ((n : ℝ) - 2 - α) / 2 = α + 1 by ring,
    show (n : ℝ) / 2 - -α / 2 = (α + n) / 2 by ring,
    show (n : ℝ) / 2 - ((n : ℝ) - 2 - α) / 2 = (α + 2) / 2 by ring,
    show 1 + (n : ℝ) / 2 - -α / 2 - ((n : ℝ) - 2 - α) / 2 = α + 2 by ring]
  ring

/-- Lower bound $1 \le {}_2F_1(a, b; c; s)$ for positive parameters $a, b, c > 0$ and
$s \in [0, 1)$. -/
theorem one_le_ordinaryHypergeometric_of_pos {a b c s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 ≤ ordinaryHypergeometric a b c s := by
  have hs_norm : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
  have hsum := hasSum_ordinaryHypergeometric a b c hs_norm
  have hnonneg : ∀ k : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c k * s ^ k := fun k ↦ by
    apply mul_nonneg _ (pow_nonneg hs0 k)
    simp only [ordinaryHypergeometricCoefficient]
    have ha_p : 0 < (ascPochhammer ℝ k).eval a := ascPochhammer_pos k a ha
    have hb_p : 0 < (ascPochhammer ℝ k).eval b := ascPochhammer_pos k b hb
    have hc_p : 0 < (ascPochhammer ℝ k).eval c := ascPochhammer_pos k c hc
    have hf_p : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  simpa [ordinaryHypergeometricCoefficient] using
    le_hasSum hsum (0 : ℕ) fun k _ ↦ hnonneg k

/-- Strict negativity $G_\alpha(x) < 0$ on the punctured unit ball for $n \ge 2$ and
$\alpha > -1$. -/
theorem tAlphaFundSol_neg (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ < 1) :
    tAlphaFundSol n α x < 0 := by
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [tAlphaFundSol_apply]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (tAlphaGreenConst_neg (by omega) hα) (Real.rpow_pos_of_pos h1x_pos _))
    (zero_lt_one.trans_le <| one_le_ordinaryHypergeometric_of_pos
      (by linarith) (by linarith) (by linarith) h1x_pos.le (by nlinarith))

/-- Cancellation of the weight $(1 - \|x\|^2)^{-\alpha - 1}$ in $G_\alpha(x)$ on $\mathbb{B}^n$. -/
theorem tAlphaFundSol_mul_weight (n : ℕ) (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tAlphaFundSol n α x * (1 - ‖x‖ ^ 2) ^ (-α - 1) =
      tAlphaGreenConst n α *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - ‖x‖ ^ 2) := by
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
  have hrp : (1 - ‖x‖ ^ 2) ^ (α + 1) * (1 - ‖x‖ ^ 2) ^ (-α - 1) = 1 := by
    rw [← Real.rpow_add hpos, show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero]
  rw [tAlphaFundSol_apply]
  linear_combination
    (tAlphaGreenConst n α *
      ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - ‖x‖ ^ 2)) * hrp

/-- Smoothness of the radial profile `tAlphaFundProfile` on $(0, 1)$. -/
theorem contDiffAt_tAlphaFundProfile (n : ℕ) (α : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (tAlphaFundProfile n α) t := by
  have hsub : ContDiffAt ℝ ∞ (fun s : ℝ ↦ 1 - s) t := contDiffAt_const.sub contDiffAt_id
  have hF : ContDiffAt ℝ ∞
      (fun s : ℝ ↦ ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - s)) t :=
    ((Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := ∞)
      ((α + n) / 2) ((α + 2) / 2) (α + 2)).contDiffAt
      (isOpen_ball.mem_nhds (one_sub_mem_ball_zero_one ht))).comp t hsub
  rw [tAlphaFundProfile_def]
  exact (contDiffAt_const.mul (hsub.rpow_const_of_ne (sub_pos.mpr ht.2).ne')).mul hF

/-- Smoothness of the fundamental solution $G_\alpha$ at every point of the punctured unit ball. -/
theorem contDiffAt_tAlphaFundSol (n : ℕ) (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) :
    ContDiffAt ℝ ∞ (tAlphaFundSol n α) x := by
  have ht : ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos (norm_pos_iff.mpr hx.2), by nlinarith [mem_ball_zero_iff.mp hx.1, norm_nonneg x]⟩
  have heq : tAlphaFundSol n α = fun y ↦ tAlphaFundProfile n α (‖y‖ ^ 2) := by
    ext y; exact tAlphaFundSol_eq_profile n α y
  rw [heq]
  exact (contDiffAt_tAlphaFundProfile n α ht).comp x (contDiff_norm_sq ℝ).contDiffAt

/-- $C^2$ regularity of $G_\alpha$ on $\mathbb{B}^n \setminus \{0\}$. -/
theorem contDiffOn_tAlphaFundSol (n : ℕ) (α : ℝ) :
    ContDiffOn ℝ 2 (tAlphaFundSol n α) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) :=
  fun _ hx ↦ ((contDiffAt_tAlphaFundSol n α hx).of_le (by simp)).contDiffWithinAt

/-- Fundamental PDE property: $T_\alpha G_\alpha(x) = 0$ on $\mathbb{B}^n \setminus \{0\}$
for every $\alpha > -1$. -/
theorem tAlphaOp_tAlphaFundSol_eq_zero {α : ℝ} (hα : -1 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) :
    tAlphaOp α (tAlphaFundSol n α) x = 0 := by
  have ht : ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos (norm_pos_iff.mpr hx.2), by nlinarith [mem_ball_zero_iff.mp hx.1, norm_nonneg x]⟩
  have heq : tAlphaFundSol n α = fun y ↦ tAlphaFundProfile n α (‖y‖ ^ 2) := by
    ext y; exact tAlphaFundSol_eq_profile n α y
  have hprof : tAlphaFundProfile n α = fun t ↦
      tAlphaGreenConst n α * frobeniusSolTwo (-α / 2) (((n : ℝ) - 2 - α) / 2) ((n : ℝ) / 2) t := by
    ext t; exact tAlphaFundProfile_eq_mul_frobeniusSolTwo n α t
  rw [heq, tAlphaOp_radial_eq_eulerHypergeomOp α
    ((contDiffAt_tAlphaFundProfile n α ht).of_le (by simp)), hprof, eulerHypergeomOp_const_mul]
  have hc : ∀ k : ℕ, 1 + (n : ℝ) / 2 - -α / 2 - ((n : ℝ) - 2 - α) / 2 + k ≠ 0 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  rw [eulerHypergeomOp_frobeniusSolTwo_eq_zero _ _ _ hc ht, mul_zero, mul_zero]

/-- Derivative of the radial profile `tAlphaFundProfile` on $(0, 1)$ for $\alpha > -1$. -/
theorem hasDerivAt_tAlphaFundProfile (n : ℕ) {α : ℝ} (hα : -1 < α)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (tAlphaFundProfile n α)
      (-tAlphaGreenConst n α * (α + 1) * (1 - t) ^ α *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - t)) t := by
  have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  have hc : ∀ k : ℕ, (α + 2) - 1 + k ≠ 0 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hd_raw := hasDerivAt_rpow_mul_ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2)
    hc h1t
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ tAlphaGreenConst n α * ((1 - s) ^ (α + 2 - 1) *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - s)))
      (tAlphaGreenConst n α *
        ((α + 2 - 1) * (1 - t) ^ (α + 2 - 2) *
          ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2 - 1) (1 - t) * -1)) t := by
    simpa [Function.comp_def] using (hd_raw.comp t hsub).const_mul (tAlphaGreenConst n α)
  have heq : (fun s : ℝ ↦ tAlphaGreenConst n α * ((1 - s) ^ (α + 2 - 1) *
      ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - s))) =
      tAlphaFundProfile n α := by
    ext s; rw [tAlphaFundProfile_apply, show α + 2 - 1 = α + 1 by ring]; ring
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  rw [show α + 2 - 1 = α + 1 by ring, show α + 2 - 2 = α by ring]; ring

/-- Explicit radial derivative of $G_\alpha$ on $\mathbb{B}^n \setminus \{0\}$:
$R G_\alpha(x) = -2 d_{\alpha,n} (\alpha + 1) \|x\|^2 (1 - \|x\|^2)^\alpha
{}_2F_1(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha + 1; 1 - \|x\|^2)$. -/
theorem radialDeriv_tAlphaFundSol {α : ℝ} (hα : -1 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) :
    radialDeriv (tAlphaFundSol n α) x =
      -2 * tAlphaGreenConst n α * (α + 1) * ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ α *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - ‖x‖ ^ 2) := by
  have ht : ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos (norm_pos_iff.mpr hx.2), by nlinarith [mem_ball_zero_iff.mp hx.1, norm_nonneg x]⟩
  have hd := hasDerivAt_tAlphaFundProfile n hα ht
  have heq : tAlphaFundSol n α = fun y ↦ tAlphaFundProfile n α (‖y‖ ^ 2) := by
    ext y; exact tAlphaFundSol_eq_profile n α y
  rw [heq, radialDeriv_comp_norm_sq hd.differentiableAt, hd.deriv]
  ring

/-- Radial derivative of $G_\alpha$ expressed via the positive constant $c_{\alpha,n}$. -/
theorem radialDeriv_tAlphaFundSol_eq_poissonConst {α : ℝ} (hα : -1 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) :
    radialDeriv (tAlphaFundSol n α) x =
      tAlphaPoissonConst n α * ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ α *
        ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - ‖x‖ ^ 2) := by
  rw [radialDeriv_tAlphaFundSol hα hx]
  linear_combination
    ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ α *
      ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 1) (1 - ‖x‖ ^ 2) *
      neg_two_mul_add_one_mul_tAlphaGreenConst n hα

private lemma rpow_sq_mul_pow_cancel {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r ^ k * (r ^ 2) ^ (-((k : ℝ) / 2)) = 1 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat,
    show (2 : ℝ) * -((k : ℝ) / 2) = -(k : ℝ) by ring, ← Real.rpow_natCast r k,
    ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]

private lemma rpow_sq_mul_pow_sub_two_cancel {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) :
    r ^ (n - 2) * (r ^ 2) ^ (1 - (n : ℝ) / 2) = 1 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat,
    show (2 : ℝ) * (1 - (n : ℝ) / 2) = -((n - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; ring,
    ← Real.rpow_natCast r (n - 2), ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]

/-- Asymptotic limit of the desingularized hypergeometric factor
$k_\alpha(r) = r^{n-2} {}_2F_1(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha + 2; 1 - r^2)$ as
$r \to 0^+$ for $n \ge 3$ and $\alpha > -1$. -/
theorem tendsto_kAlpha_at_zero (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α) :
    Tendsto
      (fun r : ℝ ↦
        r ^ (n - 2) *
          ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - r ^ 2))
      (𝓝[>] 0)
      (𝓝 (Real.Gamma (α + 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
        (Real.Gamma ((α + n) / 2) * Real.Gamma ((α + 2) / 2)))) := by
  have hc : ∀ k : ℕ, (α + 2) + k ≠ 0 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hn_r : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[>] 0) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc_sub : Continuous (fun r : ℝ ↦ 1 - r ^ 2) := continuous_const.sub (continuous_pow 2)
      simpa using (hc_sub.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      change 1 - r ^ 2 < 1; nlinarith
  have hcomp := (tendsto_ordinaryHypergeometric_div_one_sub_rpow (a := (α + n) / 2)
    (b := (α + 2) / 2) hc (by linarith)).comp hsub
  rw [show (α + n) / 2 + (α + 2) / 2 - (α + 2) = ((n : ℝ) - 2) / 2 by ring] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hcancel := rpow_sq_mul_pow_sub_two_cancel hr.1 (by omega : 2 ≤ n)
  have hne : (r ^ 2) ^ (1 - (n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (sq_pos_of_pos hr.1) _).ne'
  dsimp only [Function.comp_apply]
  rw [show 1 - (1 - r ^ 2) = r ^ 2 by ring,
    show α + 2 - (α + n) / 2 - (α + 2) / 2 = 1 - (n : ℝ) / 2 by ring, div_eq_iff hne]
  linear_combination
    -ordinaryHypergeometric ((α + n) / 2) ((α + 2) / 2) (α + 2) (1 - r ^ 2) * hcancel

/-- Exact Newtonian singularity of $G_\alpha$ at the origin for $n \ge 3$ and $\alpha > -1$:
$\lim_{x \to 0} \|x\|^{n-2} G_\alpha(x) = -\frac{1}{(n - 2)\,\omega_{n-1}}$,
independent of $\alpha$. -/
theorem tendsto_tAlphaFundSol_mul_norm_pow (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α) :
    Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (n - 2) * tAlphaFundSol n α x)
      (𝓝[≠] 0)
      (𝓝 (-(((n : ℝ) - 2) * TauCeti.roundSphereVolume (n - 1))⁻¹)) := by
  have hnorm_lim : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_norm.continuousAt
      (x := (0 : EuclideanSpace ℝ (Fin n)))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0); exact norm_pos_iff.mpr hx
  have h1x_lim : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖x‖ ^ 2) ^ (α + 1))
      (𝓝[≠] 0) (𝓝 1) := by
    have hc_sub : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ ^ 2) :=
      continuous_const.sub (continuous_norm.pow 2)
    have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖x‖ ^ 2) ^ (α + 1)) 0 :=
      hc_sub.continuousAt.rpow_const (Or.inl (by simp))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (h1x_lim.mul ((tendsto_kAlpha_at_zero hn hα).comp hnorm_lim)).const_mul
    (tAlphaGreenConst n α)
  have hconst : tAlphaGreenConst n α * (1 *
        (Real.Gamma (α + 2) * Real.Gamma (((n : ℝ) - 2) / 2) /
          (Real.Gamma ((α + n) / 2) * Real.Gamma ((α + 2) / 2)))) =
      -(((n : ℝ) - 2) * TauCeti.roundSphereVolume (n - 1))⁻¹ := by
    have hn_r : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hGn_rel : Real.Gamma ((n : ℝ) / 2) =
        (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) := by
      rw [show (n : ℝ) / 2 = ((n : ℝ) - 2) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hG1 : Real.Gamma ((α + n) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma ((α + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG4 : Real.Gamma (((n : ℝ) - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hω : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos _).ne'
    rw [tAlphaGreenConst_def, hGn_rel]
    field_simp [hG1, hG2, hG3, hG4, hω, (show (n : ℝ) - 2 ≠ 0 by linarith)]
  rw [hconst] at hprod
  refine hprod.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]; rw [tAlphaFundSol_apply]; ring

/-- Flux normalization at the origin: for $n \ge 2$ and $\alpha > -1$,
$\lim_{x \to 0} \|x\|^{n - 2} (1 - \|x\|^2)^{-\alpha} R G_\alpha(x) = \omega_{n - 1}^{-1}$. -/
theorem tendsto_radialDeriv_tAlphaFundSol_mul_norm_pow (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) :
    Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ (n - 2) * (1 - ‖x‖ ^ 2) ^ (-α) * radialDeriv (tAlphaFundSol n α) x)
      (𝓝[≠] 0)
      (𝓝 (TauCeti.roundSphereVolume (n - 1))⁻¹) := by
  have hc : ∀ k : ℕ, (α + 1) + k ≠ 0 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hsub : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ ^ 2) (𝓝[≠] 0) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc_sub : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ ^ 2) :=
        continuous_const.sub (continuous_norm.pow 2)
      simpa using (hc_sub.continuousAt
        (x := (0 : EuclideanSpace ℝ (Fin n)))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      change 1 - ‖x‖ ^ 2 < 1; nlinarith [norm_pos_iff.mpr hx]
  have hcomp := ((Real.tendsto_ordinaryHypergeometric_one_left (a := α / 2)
    (b := (α + 2 - n) / 2) hc (by linarith)).comp hsub).const_mul (tAlphaPoissonConst n α)
  have hconst : tAlphaPoissonConst n α *
        (Real.Gamma (α + 1) * Real.Gamma (α + 1 - α / 2 - (α + 2 - n) / 2) /
          (Real.Gamma (α + 1 - α / 2) * Real.Gamma (α + 1 - (α + 2 - n) / 2))) =
      (TauCeti.roundSphereVolume (n - 1))⁻¹ := by
    have hG1 : Real.Gamma ((α + n) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma ((α + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG4 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hω : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos _).ne'
    rw [tAlphaPoissonConst_def, show α + 1 - α / 2 - (α + 2 - n) / 2 = (n : ℝ) / 2 by ring,
      show α + 1 - α / 2 = (α + 2) / 2 by ring,
      show α + 1 - (α + 2 - n) / 2 = (α + n) / 2 by ring]
    field_simp [hG1, hG2, hG3, hG4, hω]
  rw [hconst] at hcomp
  refine hcomp.congr' ?_
  have hmem : ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} ∈ 𝓝[≠] (0 : EuclideanSpace ℝ (Fin n)) :=
    mem_nhdsWithin.mpr ⟨ball 0 1, isOpen_ball, mem_ball_self zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  filter_upwards [hmem] with x hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx.1]
  have heuler := Real.ordinaryHypergeometric_euler_transform ((α + n) / 2) ((α + 2) / 2) hc
    (by rw [abs_of_pos h1x_pos]; nlinarith)
  rw [show 1 - (1 - ‖x‖ ^ 2) = ‖x‖ ^ 2 by ring,
    show α + 1 - (α + n) / 2 - (α + 2) / 2 = -((n : ℝ) / 2) by ring,
    show α + 1 - (α + n) / 2 = (α + 2 - n) / 2 by ring,
    show α + 1 - (α + 2) / 2 = α / 2 by ring,
    ordinaryHypergeometric_symm ((α + 2 - n) / 2) (α / 2)] at heuler
  dsimp only [Function.comp_apply]
  rw [radialDeriv_tAlphaFundSol_eq_poissonConst hα hx, heuler]
  have hrp_α : (1 - ‖x‖ ^ 2) ^ (-α) * (1 - ‖x‖ ^ 2) ^ α = 1 := by
    rw [← Real.rpow_add h1x_pos, neg_add_cancel, Real.rpow_zero]
  have hpow_n : ‖x‖ ^ (n - 2) * ‖x‖ ^ 2 = ‖x‖ ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
  have hrp_n := rpow_sq_mul_pow_cancel hx_pos n
  calc tAlphaPoissonConst n α *
          ordinaryHypergeometric (α / 2) ((α + 2 - n) / 2) (α + 1) (1 - ‖x‖ ^ 2)
      = tAlphaPoissonConst n α * (‖x‖ ^ n * (‖x‖ ^ 2) ^ (-((n : ℝ) / 2))) *
          ((1 - ‖x‖ ^ 2) ^ (-α) * (1 - ‖x‖ ^ 2) ^ α) *
          ordinaryHypergeometric (α / 2) ((α + 2 - n) / 2) (α + 1) (1 - ‖x‖ ^ 2) := by
        rw [hrp_n, hrp_α, mul_one, mul_one]
    _ = _ := by rw [← hpow_n]; ring

end FundamentalSolution

end Papers.arxiv_2410_01271
