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
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2410_01271.HypergeometricGreen
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.MvPolynomial.Sphere
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Boundary Regularity, Non-Existence for $\alpha \le -1$, and Liu–Peng Theorem 1.1

This module formalizes under standard Lean axioms the boundary-regularity theory and Dirichlet
non-existence results from M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for
$T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`):

* Hypergeometric blow-up at $t \to 1^-$ when $a, b, c > 0$ and $c \le a + b$, together with
  non-existence of a continuous $T_\alpha$-harmonic Dirichlet solution with nonzero spherical mean
  (in particular, boundary data $1$) for $\alpha \le -1$.
* Radial spherical-harmonic mode profiles `liuPengModeProfile` and boundary values
  `liuPengModeBoundary`, their positivity and Gauss limits, the spherical-harmonic mode projection
  identity for $\Delta_\gamma$-harmonic functions, and uniqueness of the $\Delta_\gamma$ Dirichlet
  problem for $\gamma > -1/2$.
* A concrete counterexample (`liu_peng_printed_H2_counterexample`) showing that the printed
  condition `(H2)` in the introduction (stating merely that $f$ has a finite spherical-harmonic
  expansion) is not sufficient for $C^2(\overline{\mathbb{B}^n})$ regularity when $\gamma = 1/2$,
  $n = 3$, and $f(x) = x_0$.

## Main declarations

* `Papers.arxiv_2410_01271.tendsto_ordinaryHypergeometric_atTop_of_le_add`: divergence to
  $+\infty$ of ${}_2F_1(a, b; c; t)$ as $t \to 1^-$ for $a, b, c > 0$ with $c \le a + b$.
* `Papers.arxiv_2410_01271.not_exists_dirichlet_nonzero_mean_of_le_neg_one`,
  `Papers.arxiv_2410_01271.not_exists_dirichlet_const_one_of_le_neg_one`: non-existence of
  Dirichlet solutions with nonzero mean / constant data $1$ when $\alpha \le -1$.
* `Papers.arxiv_2410_01271.liuPengModeProfile`,
  `Papers.arxiv_2410_01271.liuPengModeBoundary`,
  `Papers.arxiv_2410_01271.integral_sphere_mul_harmonic_of_isLiuPengHarmonic`,
  `Papers.arxiv_2410_01271.eq_zero_of_isLiuPengHarmonic_eq_zero_sphere`: radial modes, mode
  projection identity, and Dirichlet uniqueness for $\Delta_\gamma$ ($\gamma > -1/2$).
* `Papers.arxiv_2410_01271.liu_peng_printed_H2_counterexample`: $n = 3, \gamma = 1/2, f(x)=x_0$
  counterexample to printed `(H2)`.

## Source correspondence

* Non-existence of the Dirichlet solution for constant $1$ when $\alpha \le -1$:
  `not_exists_dirichlet_nonzero_mean_of_le_neg_one`,
  `not_exists_dirichlet_const_one_of_le_neg_one`.
* Liu–Peng boundary-regularity mode setup and `(H2)` counterexample (Introduction):
  `integral_sphere_mul_harmonic_of_isLiuPengHarmonic`, `liu_peng_printed_H2_counterexample`
  (completed to the full `iff` characterization in `LiuPengBoundaryRegularity.lean`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient MvPolynomial RealInnerProductSpace

namespace Papers.arxiv_2410_01271

/-! ### 1. Hypergeometric Blow-up at $t \to 1^-$ and Non-Existence for $\alpha \le -1$ -/

section HypergeometricBlowupAndNonexistence

private lemma ordinaryHypergeometricCoefficient_nonneg {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient a b c k := by
  simp only [ordinaryHypergeometricCoefficient]
  have ha_p : 0 < (ascPochhammer ℝ k).eval a := ascPochhammer_pos k a ha
  have hb_p : 0 < (ascPochhammer ℝ k).eval b := ascPochhammer_pos k b hb
  have hc_p : 0 < (ascPochhammer ℝ k).eval c := ascPochhammer_pos k c hc
  have hf_p : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

private lemma ordinaryHypergeometricCoefficient_succ_eq {a b c : ℝ}
    (hc : 0 < c) (k : ℕ) :
    ordinaryHypergeometricCoefficient a b c (k + 1) =
      (a + k) * (b + k) / ((c + k) * ((k : ℝ) + 1)) *
        ordinaryHypergeometricCoefficient a b c k := by
  have hc_p : (ascPochhammer ℝ k).eval c ≠ 0 := (ascPochhammer_pos k c hc).ne'
  have hck : c + (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hc_p, hck, hk1, hfac]

private lemma mul_ordinaryHypergeometricCoefficient_ge {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : c ≤ a + b) :
    ∀ k : ℕ, 1 ≤ k → a * b / c ≤ (k : ℝ) * ordinaryHypergeometricCoefficient a b c k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.cast_one, one_mul, ordinaryHypergeometricCoefficient,
        ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one]
      exact le_of_eq (by ring)
    | succ j =>
      have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have ihm := ih hj1
      set m := j + 1
      have hcm_pos : 0 < c + (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hcoeff_nn : 0 ≤ ordinaryHypergeometricCoefficient a b c m :=
        ordinaryHypergeometricCoefficient_nonneg ha hb hc m
      have hnum : (m : ℝ) * (c + (m : ℝ)) ≤ (a + (m : ℝ)) * (b + (m : ℝ)) := by
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hrat : (m : ℝ) ≤ (a + (m : ℝ)) * (b + (m : ℝ)) / (c + (m : ℝ)) :=
        (le_div_iff₀ hcm_pos).mpr hnum
      rw [ordinaryHypergeometricCoefficient_succ_eq hc m, Nat.cast_add, Nat.cast_one]
      have hsimp : ((m : ℝ) + 1) * ((a + (m : ℝ)) * (b + (m : ℝ)) / ((c + (m : ℝ)) *
          ((m : ℝ) + 1)) * ordinaryHypergeometricCoefficient a b c m) =
          (a + (m : ℝ)) * (b + (m : ℝ)) / (c + (m : ℝ)) *
            ordinaryHypergeometricCoefficient a b c m := by
        field_simp [hm1_pos.ne']
      rw [hsimp]
      exact ihm.trans (mul_le_mul_of_nonneg_right hrat hcoeff_nn)

/-- Divergence to $+\infty$ of ${}_2F_1(a, b; c; t)$ as $t \to 1^-$ whenever $a, b, c > 0$ and
$c \le a + b$. -/
theorem tendsto_ordinaryHypergeometric_atTop_of_le_add {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : c ≤ a + b) :
    Tendsto (ordinaryHypergeometric a b c : ℝ → ℝ) (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have habc_pos : 0 < a * b / c := by positivity
  have hharm : Tendsto (fun N : ℕ ↦ (a * b / c) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))
      atTop atTop :=
    Tendsto.const_mul_atTop habc_pos <| by
      simpa [Nat.cast_add, Nat.cast_one] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hharm (M + 1)).exists
  let S : ℝ → ℝ := fun t ↦ (a * b / c) * ∑ k ∈ Finset.range N, t ^ (k + 1) / ((k : ℝ) + 1)
  have hS_cont : ContinuousAt S 1 := by
    refine Continuous.continuousAt ?_
    exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (continuous_pow (k + 1)).div_const _)
  have hS_at_one : M < S 1 := by
    have h1 : S 1 = (a * b / c) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
      simp [S]
    linarith [hN]
  have hS_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), M < S t :=
    (hS_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hS_at_one)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hS_ev] with t ht hSt
  have ht_norm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have hsum := hasSum_ordinaryHypergeometric a b c ht_norm
  have hnonneg : ∀ k : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c k * t ^ k := fun k ↦
    mul_nonneg (ordinaryHypergeometricCoefficient_nonneg ha hb hc k) (pow_nonneg ht.1.le k)
  let I : Finset ℕ := (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩
  have hle_sum : S t ≤ ∑ k ∈ I, ordinaryHypergeometricCoefficient a b c k * t ^ k := by
    rw [Finset.sum_map]
    dsimp only [S, Function.Embedding.coeFn_mk]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcoeff := mul_ordinaryHypergeometricCoefficient_ge ha hb hc hcab (k + 1) (Nat.succ_pos k)
    rw [Nat.cast_add, Nat.cast_one] at hcoeff
    have hdiv : a * b / c / ((k : ℝ) + 1) ≤ ordinaryHypergeometricCoefficient a b c (k + 1) :=
      (div_le_iff₀' hk1_pos).mpr hcoeff
    calc a * b / c * (t ^ (k + 1) / ((k : ℝ) + 1))
        = a * b / c / ((k : ℝ) + 1) * t ^ (k + 1) := by ring
      _ ≤ ordinaryHypergeometricCoefficient a b c (k + 1) * t ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hdiv (pow_nonneg ht.1.le (k + 1))
  exact hSt.le.trans (hle_sum.trans (sum_le_hasSum I (fun k _ ↦ hnonneg k) hsum))

private lemma tendsto_sq_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun r : ℝ ↦ r ^ 2) 1 := (continuous_pow 2).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    change r ^ 2 < 1
    nlinarith [hr.1, hr.2]

private lemma nhdsLT_one_le_nhdsWithin_Icc : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
  nhdsWithin_le_iff.mpr <| by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact ⟨ht.1.le, ht.2.le⟩

private lemma toSphere_real_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hpos : 0 < 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) :=
    div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by linarith))
  rw [ENNReal.toReal_ofReal hpos.le]
  exact hpos

/-- For $n \ge 2$ and $\alpha \le -1$, every $T_\alpha$-harmonic function on $\mathbb{B}^n$ that
extends continuously to $\overline{\mathbb{B}^n}$ has vanishing spherical mean on
$\mathbb{S}^{n-1}$. -/
theorem not_exists_dirichlet_nonzero_mean_of_le_neg_one {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ≤ -1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsTAlphaHarmonic α u) (hu_cont : ContinuousOn u (closedBall 0 1)) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let a : ℝ := -α / 2
  let b : ℝ := ((n : ℝ) - 2 - α) / 2
  let c : ℝ := (n : ℝ) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hcab : c ≤ a + b := by dsimp [a, b, c]; linarith
  have hc_ne : ∀ k : ℕ, c + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  let φ : ℝ → ℝ := ordinaryHypergeometric a b c
  have hφ_cd : ContDiffOn ℝ 2 φ (ball (0 : ℝ) 1) :=
    Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 2) a b c
  have hφ_harm : IsTAlphaHarmonic α (fun x : X ↦ φ (‖x‖ ^ 2)) := by
    rw [isTAlphaHarmonic_iff]
    refine ⟨hφ_cd.comp (contDiff_norm_sq ℝ).contDiffOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
    · have hnorm : ‖‖x‖ ^ 2‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
      rw [tAlphaOp_radial_eq_eulerHypergeomOp α
        (hφ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hnorm))),
        eulerHypergeomOp_apply]
      have hode := ordinaryHypergeometric_ode a b hc_ne hnorm
      dsimp only [φ, a, b, c] at hode ⊢
      rw [hode, mul_zero]
  have hφ_diff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ φ t := fun t ht ↦
    (hφ_cd.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr
        (by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)))).differentiableAt (by norm_num)
  have hφ_cont : ContinuousOn φ (Ico 0 1) :=
    hφ_cd.continuousOn.mono fun t ht ↦
      mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
  have hmean : ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ ζ : sphere (0 : X) 1, u (r • ζ.1) ∂μS = φ (r ^ 2) * ∫ _ : sphere (0 : X) 1, u 0 ∂μS :=
    fun r hr ↦ sphericalMean_eq_mul_of_isTAlphaHarmonic_radial hn hu hφ_harm hφ_diff hφ_cont
      (ordinaryHypergeometric_zero a b c)
      (fun t ht ↦ (zero_lt_one.trans_le
        (one_le_ordinaryHypergeometric_of_pos ha hb hc ht.1 ht.2)).ne') hr
  have hM_tendsto : Tendsto (fun r : ℝ ↦ ∫ ζ : sphere (0 : X) 1, u (r • ζ.1) ∂μS)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ ζ : sphere (0 : X) 1, u ζ.1 ∂μS)) := by
    have hc1 :=
      (hu_cont.integral_toSphere_smul (μ := (volume : Measure X)) (R := 1)) 1 ⟨zero_le_one, le_rfl⟩
    simpa [one_smul, μS] using hc1.tendsto.mono_left nhdsLT_one_le_nhdsWithin_Icc
  have hφ_top : Tendsto (fun r : ℝ ↦ φ (r ^ 2)) (𝓝[<] (1 : ℝ)) atTop :=
    (tendsto_ordinaryHypergeometric_atTop_of_le_add ha hb hc hcab).comp tendsto_sq_nhdsLT_one
  set L : ℝ := ∫ _ : sphere (0 : X) 1, u 0 ∂μS
  have hM_eq : Tendsto (fun r : ℝ ↦ φ (r ^ 2) * L) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ ζ : sphere (0 : X) 1, u ζ.1 ∂μS)) := by
    refine hM_tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hmean r ⟨hr.1.le, hr.2⟩
  have hL0 : L = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hbot : Tendsto (fun r : ℝ ↦ (-L) * φ (r ^ 2)) (𝓝[<] (1 : ℝ)) atTop :=
        Tendsto.const_mul_atTop (neg_pos.mpr hneg) hφ_top
      have hconv : Tendsto (fun r : ℝ ↦ (-L) * φ (r ^ 2)) (𝓝[<] (1 : ℝ))
          (𝓝 (-(∫ ζ : sphere (0 : X) 1, u ζ.1 ∂μS))) := by
        simpa [mul_comm, neg_mul] using hM_eq.neg
      exact not_tendsto_nhds_of_tendsto_atTop hbot _ hconv
    · have htop : Tendsto (fun r : ℝ ↦ L * φ (r ^ 2)) (𝓝[<] (1 : ℝ)) atTop :=
        Tendsto.const_mul_atTop hpos hφ_top
      have hconv : Tendsto (fun r : ℝ ↦ L * φ (r ^ 2)) (𝓝[<] (1 : ℝ))
          (𝓝 (∫ ζ : sphere (0 : X) 1, u ζ.1 ∂μS)) := by
        simpa [mul_comm] using hM_eq
      exact not_tendsto_nhds_of_tendsto_atTop htop _ hconv
  have h0_tendsto : Tendsto (fun r : ℝ ↦ φ (r ^ 2) * L) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simp [hL0]
  exact tendsto_nhds_unique hM_eq h0_tendsto

/-- For $n \ge 2$ and $\alpha \le -1$, the Dirichlet problem for $T_\alpha$ with constant boundary
datum $1$ on $\mathbb{S}^{n-1}$ admits no solution continuous on $\overline{\mathbb{B}^n}$. -/
theorem not_exists_dirichlet_const_one_of_le_neg_one {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ≤ -1) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsTAlphaHarmonic α u ∧ ContinuousOn u (closedBall 0 1) ∧
        ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = 1 := by
  rintro ⟨u, hu, hu_cont, hu_one⟩
  have hzero := not_exists_dirichlet_nonzero_mean_of_le_neg_one hn hα hu hu_cont
  have hone : ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ := by
    calc ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        = ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
          integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ hu_one ζ.1 ζ.2)
      _ = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ := by simp
  linarith [toSphere_real_univ_pos (n := n) (by omega), hzero, hone]

end HypergeometricBlowupAndNonexistence

/-! ### 2. Spherical Harmonic Mode Profiles, Mode Identity, and $\Delta_\gamma$ Uniqueness -/

section ModeIdentityAndUniqueness

/-- Radial hypergeometric mode profile
$g_{n,\gamma,k}(t) = {}_2F_1(-\gamma, \frac{n}{2} - 1 - \gamma + k; \frac{n}{2} + k; t)$
associated with a degree-$k$ spherical harmonic for the Liu–Peng operator $\Delta_\gamma$. -/
def liuPengModeProfile (n : ℕ) (γ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ordinaryHypergeometric (-γ) ((n : ℝ) / 2 - 1 - γ + k) ((n : ℝ) / 2 + k) t

/-- Definitional unfolding of `liuPengModeProfile` as a function. -/
theorem liuPengModeProfile_def (n : ℕ) (γ : ℝ) (k : ℕ) :
    liuPengModeProfile n γ k =
      fun t ↦ ordinaryHypergeometric (-γ) ((n : ℝ) / 2 - 1 - γ + k) ((n : ℝ) / 2 + k) t := by
  ext t; rw [liuPengModeProfile]

/-- Pointwise evaluation of `liuPengModeProfile`. -/
@[simp] theorem liuPengModeProfile_apply (n : ℕ) (γ : ℝ) (k : ℕ) (t : ℝ) :
    liuPengModeProfile n γ k t =
      ordinaryHypergeometric (-γ) ((n : ℝ) / 2 - 1 - γ + k) ((n : ℝ) / 2 + k) t := by
  rw [liuPengModeProfile]

/-- Boundary value
$\lim_{t \to 1^-} g_{n,\gamma,k}(t) =
\frac{\Gamma(\frac{n}{2} + k)\Gamma(2\gamma + 1)}
{\Gamma(\frac{n}{2} + k + \gamma)\Gamma(\gamma + 1)}$
of the radial mode profile for $\gamma > -1/2$. -/
def liuPengModeBoundary (n : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + k) * Real.Gamma (2 * γ + 1) /
    (Real.Gamma ((n : ℝ) / 2 + k + γ) * Real.Gamma (γ + 1))

/-- Definitional unfolding of `liuPengModeBoundary`. -/
theorem liuPengModeBoundary_def (n : ℕ) (γ : ℝ) (k : ℕ) :
    liuPengModeBoundary n γ k =
      Real.Gamma ((n : ℝ) / 2 + k) * Real.Gamma (2 * γ + 1) /
        (Real.Gamma ((n : ℝ) / 2 + k + γ) * Real.Gamma (γ + 1)) := by
  rw [liuPengModeBoundary]

/-- Strict positivity of `liuPengModeProfile n γ k t` on $[0, 1)$ for $n \ge 2$ and
$\gamma > -1/2$. -/
theorem liuPengModeProfile_pos {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < liuPengModeProfile n γ k t := by
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc_ne : ∀ j : ℕ, ((n : ℝ) / 2 + k) + (j : ℝ) ≠ 0 := fun j ↦ by positivity
  have ht_abs : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  rw [liuPengModeProfile_apply, Real.ordinaryHypergeometric_euler_transform _ _ hc_ne ht_abs,
    show (n : ℝ) / 2 + k - -γ - ((n : ℝ) / 2 - 1 - γ + k) = 2 * γ + 1 by ring,
    show (n : ℝ) / 2 + k - -γ = (n : ℝ) / 2 + k + γ by ring,
    show (n : ℝ) / 2 + k - ((n : ℝ) / 2 - 1 - γ + k) = γ + 1 by ring]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
    (zero_lt_one.trans_le <| one_le_ordinaryHypergeometric_of_pos
      (by linarith) (by linarith) (by linarith) ht.1 ht.2)

/-- Strict positivity of the boundary value `liuPengModeBoundary n γ k` for $n \ge 2$ and
$\gamma > -1/2$. -/
theorem liuPengModeBoundary_pos {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ) (k : ℕ) :
    0 < liuPengModeBoundary n γ k := by
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [liuPengModeBoundary_def]
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Gauss boundary limit
$\lim_{t \to 1^-} g_{n,\gamma,k}(t) = \mathrm{liuPengModeBoundary}(n,\gamma,k)$
for $n \ge 2$ and $\gamma > -1/2$. -/
theorem tendsto_liuPengModeProfile_at_one {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ)
    (k : ℕ) :
    Tendsto (liuPengModeProfile n γ k) (𝓝[<] 1) (𝓝 (liuPengModeBoundary n γ k)) := by
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc_ne : ∀ j : ℕ, ((n : ℝ) / 2 + k) + (j : ℝ) ≠ 0 := fun j ↦ by positivity
  have hcab : 0 < ((n : ℝ) / 2 + k) - (-γ) - ((n : ℝ) / 2 - 1 - γ + k) := by linarith
  have hlim := Real.tendsto_ordinaryHypergeometric_one_left hc_ne hcab
  rw [show (n : ℝ) / 2 + k - -γ - ((n : ℝ) / 2 - 1 - γ + k) = 2 * γ + 1 by ring,
    show (n : ℝ) / 2 + k - -γ = (n : ℝ) / 2 + k + γ by ring,
    show (n : ℝ) / 2 + k - ((n : ℝ) / 2 - 1 - γ + k) = γ + 1 by ring] at hlim
  rw [liuPengModeProfile_def, liuPengModeBoundary_def]
  exact hlim

/-- Every spherical-harmonic radial mode $x \mapsto g_{n,\gamma,k}(\|x\|^2)\,p(x)$ with
$p \in \mathcal{H}_k(\mathbb{R}^n)$ is $\Delta_\gamma$-harmonic on $\mathbb{B}^n$. -/
theorem isLiuPengHarmonic_mode_mul_harmonic {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k) :
    IsLiuPengHarmonic γ (fun x : EuclideanSpace ℝ (Fin n) ↦
      liuPengModeProfile n γ k (‖x‖ ^ 2) * MvPolynomial.eval x p) := by
  rw [isLiuPengHarmonic_iff_isTAlphaHarmonic, isTAlphaHarmonic_iff]
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc_ne : ∀ j : ℕ, ((n : ℝ) / 2 + k) + (j : ℝ) ≠ 0 := fun j ↦ by positivity
  have hg_cd : ContDiffOn ℝ 2 (liuPengModeProfile n γ k) (ball (0 : ℝ) 1) := by
    rw [liuPengModeProfile_def]
    exact Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 2) _ _ _
  have hp_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap p).contDiff
  refine ⟨(hg_cd.comp (contDiff_norm_sq ℝ).contDiffOn fun x hx ↦ ?_).mul hp_cd.contDiffOn,
    fun x hx ↦ ?_⟩
  · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
  · have hnorm : ‖‖x‖ ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
    have hg_at : ContDiffAt ℝ 2 (liuPengModeProfile n γ k) (‖x‖ ^ 2) :=
      hg_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hnorm))
    rw [tAlphaOp_comp_norm_sq_mul_harmonic (2 * γ) hp hg_at, liuPengModeProfile_def]
    have hode := ordinaryHypergeometric_ode (-γ) ((n : ℝ) / 2 - 1 - γ + k) hc_ne hnorm
    have hzero : ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) *
          deriv (deriv (ordinaryHypergeometric (-γ) ((n : ℝ) / 2 - 1 - γ + k) ((n : ℝ) / 2 + k)))
            (‖x‖ ^ 2) +
        (((n : ℝ) / 2 + k) - ((n : ℝ) / 2 + k - 2 * γ) * ‖x‖ ^ 2) *
          deriv (ordinaryHypergeometric (-γ) ((n : ℝ) / 2 - 1 - γ + k) ((n : ℝ) / 2 + k))
            (‖x‖ ^ 2) +
        2 * γ * (2 * (k : ℝ) + (n : ℝ) - 2 - 2 * γ) / 4 *
          ordinaryHypergeometric (-γ) ((n : ℝ) / 2 - 1 - γ + k) ((n : ℝ) / 2 + k)
            (‖x‖ ^ 2) = 0 := by
      linear_combination hode
    rw [hzero, mul_zero]

private lemma continuousOn_integral_toSphere_smul_mul {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ}
    (hu : ContinuousOn u (closedBall 0 R)) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContinuousOn w (sphere 0 1)) :
    ContinuousOn (fun r : ℝ ↦ ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      u (r • ζ.1) * w ζ.1 ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (Icc 0 R) := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  obtain ⟨Bu, hBu⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hu
  obtain ⟨Bw, hBw⟩ := (isCompact_sphere (0 : X) 1).exists_bound_of_continuousOn hw
  have hbound_int : Integrable (fun _ : sphere (0 : X) 1 ↦ |Bu| * |Bw|) μS := integrable_const _
  intro r₀ hr₀
  rw [ContinuousWithinAt]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |Bu| * |Bw|) ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hcont : Continuous (fun ζ : sphere (0 : X) 1 ↦ u (r • ζ.1) * w ζ.1) := by
      refine (hu.comp_continuous ((continuous_const_smul r).comp continuous_subtype_val)
        fun ζ ↦ ?_).mul (hw.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2)
      dsimp only [Function.comp_apply]
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
        Real.norm_of_nonneg hr.1]
      exact hr.2
    exact hcont.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine Filter.Eventually.of_forall fun ζ ↦ ?_
    have hrζ : r • ζ.1 ∈ closedBall (0 : X) R := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
        Real.norm_of_nonneg hr.1]
      exact hr.2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Real.norm_eq_abs _ ▸ hBu _ hrζ).trans (le_abs_self _))
      ((Real.norm_eq_abs _ ▸ hBw _ ζ.2).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun ζ ↦ ?_
    have hmap : ContinuousOn (fun r : ℝ ↦ r • ζ.1) (Icc 0 R) :=
      (continuous_id.smul continuous_const).continuousOn
    have hmaps : MapsTo (fun r : ℝ ↦ r • ζ.1) (Icc 0 R) (closedBall 0 R) := fun r hr ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
        Real.norm_of_nonneg hr.1]
      exact hr.2
    exact ((hu.comp hmap hmaps r₀ hr₀).mul continuousWithinAt_const).tendsto

private lemma hasDerivAt_sphericalModeIntegral {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (ball 0 1)) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContinuousOn w (sphere 0 1)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (t • ζ.1) * w ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (s⁻¹ * ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, radialDeriv u (s • ζ.1) * w ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) s := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  let W : Set (ℝ × X) := {p : ℝ × X | p.1 • p.2 ∈ ball (0 : X) 1}
  have hW_open : IsOpen W := isOpen_ball.preimage (continuous_fst.smul continuous_snd)
  have hF_cd : ContDiffOn ℝ 1 (fun p : ℝ × X ↦ u (p.1 • p.2)) W :=
    (hu_cd.of_le (by norm_num)).comp (contDiff_fst.smul contDiff_snd).contDiffOn fun _ hp ↦ hp
  have hsW : ∀ ζ : sphere (0 : X) 1, (s, ζ.1) ∈ W := fun ζ ↦ by
    change s • ζ.1 ∈ ball (0 : X) 1
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
      Real.norm_of_nonneg hs.1.le]
    exact hs.2
  have hw_int : Integrable (fun ζ : sphere (0 : X) 1 ↦ w ζ.1) μS :=
    (hw.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μS)
    (g := fun ζ : sphere (0 : X) 1 ↦ w ζ.1) (ι := Subtype.val)
    hw_int continuous_subtype_val hW_open hF_cd hsW
  have heq : (fun t : ℝ ↦ ∫ ζ : sphere (0 : X) 1, w ζ.1 • u (t • ζ.1) ∂μS) =
      fun t : ℝ ↦ ∫ ζ : sphere (0 : X) 1, u (t • ζ.1) * w ζ.1 ∂μS := by
    ext t; exact integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by simp [mul_comm])
  rw [heq] at hfd
  refine hfd.hasDerivAt.congr_deriv ?_
  set D : ℝ × X → ℝ →L[ℝ] ℝ := fun p ↦ fderiv ℝ (fun t : ℝ ↦ u (t • p.2)) p.1
  have hD_cont : ContinuousOn D W := by
    let inl : ℝ →L[ℝ] ℝ × X := ContinuousLinearMap.inl ℝ ℝ X
    have hD_eq : ∀ p ∈ W, D p = (fderiv ℝ (fun q : ℝ × X ↦ u (q.1 • q.2)) p).comp inl :=
      fun p hp ↦ by
        have hFp : DifferentiableAt ℝ (fun q : ℝ × X ↦ u (q.1 • q.2)) p :=
          (hF_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt one_ne_zero
        have harg : HasFDerivAt (fun t : ℝ ↦ (t, p.2)) inl p.1 :=
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv
            (by ext <;> simp [inl])
        exact (hFp.hasFDerivAt.comp p.1 harg).fderiv
    exact ((hF_cd.continuousOn_fderiv_of_isOpen hW_open le_rfl).clm_comp
      continuousOn_const).congr hD_eq
  have hint_D : Integrable (fun ζ : sphere (0 : X) 1 ↦ w ζ.1 • D (s, ζ.1)) μS :=
    TauCeti.integrable_smul_of_continuousOn hw_int continuous_subtype_val hD_cont hsW
  rw [ContinuousLinearMap.integral_apply hint_D, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  have hu_at : DifferentiableAt ℝ u (s • ζ.1) :=
    (hu_cd.contDiffAt (isOpen_ball.mem_nhds (hsW ζ))).differentiableAt (by norm_num)
  have hray : HasFDerivAt (fun t : ℝ ↦ u (t • ζ.1))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ u (s • ζ.1) ζ.1)) s :=
    (hu_at.hasFDerivAt.comp s ((hasFDerivAt_id s).smul_const ζ.1)).congr_fderiv (by ext; simp)
  change w ζ.1 * fderiv ℝ (fun t : ℝ ↦ u (t • ζ.1)) s 1 = s⁻¹ * (radialDeriv u (s • ζ.1) * w ζ.1)
  rw [hray.fderiv, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    radialDeriv_eq_fderiv_self, map_smul, smul_eq_mul]
  field_simp [hs.1.ne']

/-- **Spherical Harmonic Mode Projection Identity for $\Delta_\gamma$-Harmonic Functions.**
For $n \ge 2$, $\gamma > -1/2$, $u$ $\Delta_\gamma$-harmonic on $\mathbb{B}^n$ and continuous on
$\overline{\mathbb{B}^n}$, $p \in \mathcal{H}_k(\mathbb{R}^n)$, and $r \in [0, 1)$,
$$\int_{\mathbb{S}^{n-1}} u(r\zeta)\,p(\zeta)\,d\sigma(\zeta)
  = \frac{r^k\,g_{n,\gamma,k}(r^2)}{\mathrm{liuPengModeBoundary}(n,\gamma,k)}
    \int_{\mathbb{S}^{n-1}} u(\zeta)\,p(\zeta)\,d\sigma(\zeta).$$ -/
theorem integral_sphere_mul_harmonic_of_isLiuPengHarmonic {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsLiuPengHarmonic γ u) (hu_cont : ContinuousOn u (closedBall 0 1))
    {k : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (r • ζ.1) * MvPolynomial.eval ζ.1 p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      r ^ k * liuPengModeProfile n γ k (r ^ 2) / liuPengModeBoundary n γ k *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          u ζ.1 * MvPolynomial.eval ζ.1 p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hu_t : IsTAlphaHarmonic (2 * γ) u := (isLiuPengHarmonic_iff_isTAlphaHarmonic γ u).mp hu
  have hu_cd : ContDiffOn ℝ 2 u (ball 0 1) := ((isTAlphaHarmonic_iff (2 * γ) u).mp hu_t).1
  obtain ⟨hp_hom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  let g : ℝ → ℝ := liuPengModeProfile n γ k
  let h : ℝ → ℝ := fun s ↦ s ^ k * g (s ^ 2)
  let v : X → ℝ := fun x ↦ g (‖x‖ ^ 2) * MvPolynomial.eval x p
  have hv_t : IsTAlphaHarmonic (2 * γ) v :=
    (isLiuPengHarmonic_iff_isTAlphaHarmonic γ v).mp (isLiuPengHarmonic_mode_mul_harmonic hn γ hp)
  have hg_cd : ContDiffOn ℝ 2 g (ball (0 : ℝ) 1) := by
    change ContDiffOn ℝ 2 (liuPengModeProfile n γ k) (ball (0 : ℝ) 1)
    rw [liuPengModeProfile_def]
    exact Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 2) _ _ _
  have hp_cd : ContDiff ℝ 2 (fun x : X ↦ MvPolynomial.eval x p) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap p).contDiff
  have hp_cont_sph : ContinuousOn (fun x : X ↦ MvPolynomial.eval x p) (sphere 0 1) :=
    hp_cd.continuous.continuousOn
  let M : ℝ → ℝ := fun s ↦ ∫ ζ : sphere (0 : X) 1, u (s • ζ.1) * MvPolynomial.eval ζ.1 p ∂μS
  have hM_cont : ContinuousOn M (Icc 0 1) :=
    continuousOn_integral_toSphere_smul_mul hu_cont _ hp_cont_sph
  have h_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < h s := fun s hs ↦
    mul_pos (pow_pos hs.1 k)
      (liuPengModeProfile_pos hn hγ k ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩)
  have hh_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt h ((k : ℝ) * s ^ (k - 1) * g (s ^ 2) + s ^ k * (deriv g (s ^ 2) * (2 * s))) s := by
    intro s hs
    have hs2 : s ^ 2 ∈ ball (0 : ℝ) 1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
      nlinarith [hs.1, hs.2]
    have hg_d : HasDerivAt g (deriv g (s ^ 2)) (s ^ 2) :=
      ((hg_cd.contDiffAt (isOpen_ball.mem_nhds hs2)).differentiableAt (by norm_num)).hasDerivAt
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (t ^ 2)) (deriv g (s ^ 2) * (2 * s)) s :=
      HasDerivAt.comp (h₂ := g) (h := fun t : ℝ ↦ t ^ 2) s hg_d hsq
    exact (hasDerivAt_pow k s).mul hcomp
  have hode : ∀ s ∈ Ioo (0 : ℝ) 1,
      deriv h s * M s = h s * deriv M s := by
    intro s hs
    have hs2 : s ^ 2 ∈ ball (0 : ℝ) 1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
      nlinarith [hs.1, hs.2]
    have hg_diff : DifferentiableAt ℝ g (s ^ 2) :=
      (hg_cd.contDiffAt (isOpen_ball.mem_nhds hs2)).differentiableAt (by norm_num)
    have hwron := weighted_green_second_identity_of_isTAlphaHarmonic hn hu_t hv_t hs.1 hs.2
    have hs_mul_dh : s * deriv h s =
        (k : ℝ) * s ^ k * g (s ^ 2) + 2 * s ^ (k + 2) * deriv g (s ^ 2) := by
      rw [(hh_deriv s hs).deriv]
      cases k with
      | zero => simp; ring
      | succ j => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hpt : ∀ ζ : sphere (0 : X) 1,
        u (s • ζ.1) * radialDeriv v (s • ζ.1) - v (s • ζ.1) * radialDeriv u (s • ζ.1) =
          (s * deriv h s) * (u (s • ζ.1) * MvPolynomial.eval ζ.1 p) -
            h s * (radialDeriv u (s • ζ.1) * MvPolynomial.eval ζ.1 p) := by
      intro ζ
      have hnorms : ‖s • ζ.1‖ ^ 2 = s ^ 2 := by
        rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hs.1.le]
      have hpeval : MvPolynomial.eval (s • ζ.1) p = s ^ k * MvPolynomial.eval ζ.1 p := by
        have hsm : (s • ζ.1).ofLp = s • (ζ.1).ofLp := rfl
        rw [hsm]
        simpa [smul_eq_mul] using hp_hom.eval_smul s (ζ.1).ofLp
      have hv_val : v (s • ζ.1) = h s * MvPolynomial.eval ζ.1 p := by
        dsimp only [v, h]; rw [hnorms, hpeval]; ring
      have hg_comp_diff : DifferentiableAt ℝ (fun y : X ↦ g (‖y‖ ^ 2)) (s • ζ.1) :=
        (hnorms ▸ hg_diff).comp (s • ζ.1) (hasStrictFDerivAt_norm_sq _).differentiableAt
      have hp_diff : DifferentiableAt ℝ (fun y : X ↦ MvPolynomial.eval y p) (s • ζ.1) :=
        hp_cd.differentiable (by norm_num) _
      have hrv : radialDeriv v (s • ζ.1) = (s * deriv h s) * MvPolynomial.eval ζ.1 p := by
        dsimp only [v]
        rw [radialDeriv_mul hg_comp_diff hp_diff, radialDeriv_eval_homogeneous hp_hom,
          radialDeriv_comp_norm_sq (hnorms ▸ hg_diff), hnorms, hpeval, hs_mul_dh]
        ring
      rw [hv_val, hrv]; ring
    have hwron' : ∫ ζ : sphere (0 : X) 1,
        ((s * deriv h s) * (u (s • ζ.1) * MvPolynomial.eval ζ.1 p) -
          h s * (radialDeriv u (s • ζ.1) * MvPolynomial.eval ζ.1 p)) ∂μS = 0 :=
      (integral_congr_ae (Filter.Eventually.of_forall hpt)).symm.trans hwron
    let W : Set (ℝ × X) := {q : ℝ × X | q.1 • q.2 ∈ ball (0 : X) 1}
    have hsW : ∀ ζ : sphere (0 : X) 1, (s, ζ.1) ∈ W := fun ζ ↦ by
      change s • ζ.1 ∈ ball (0 : X) 1
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
        Real.norm_of_nonneg hs.1.le]
      exact hs.2
    have hp_int : Integrable (fun ζ : sphere (0 : X) 1 ↦ MvPolynomial.eval ζ.1 p) μS :=
      (hp_cont_sph.comp_continuous continuous_subtype_val
        fun ζ ↦ ζ.2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hu_int : Integrable (fun ζ : sphere (0 : X) 1 ↦
        u (s • ζ.1) * MvPolynomial.eval ζ.1 p) μS := by
      have hc : ContinuousOn (fun q : ℝ × X ↦ u (q.1 • q.2)) W :=
        hu_cd.continuousOn.comp (continuous_fst.smul continuous_snd).continuousOn fun _ hq ↦ hq
      simpa [smul_eq_mul, mul_comm] using
        TauCeti.integrable_smul_of_continuousOn hp_int continuous_subtype_val hc hsW
    have hRu_int : Integrable (fun ζ : sphere (0 : X) 1 ↦
        radialDeriv u (s • ζ.1) * MvPolynomial.eval ζ.1 p) μS := by
      have hc : ContinuousOn (fun q : ℝ × X ↦ radialDeriv u (q.1 • q.2)) W :=
        (continuousOn_radialDeriv (hu_cd.of_le (by norm_num)) isOpen_ball).comp
          (continuous_fst.smul continuous_snd).continuousOn fun _ hq ↦ hq
      simpa [smul_eq_mul, mul_comm] using
        TauCeti.integrable_smul_of_continuousOn hp_int continuous_subtype_val hc hsW
    rw [integral_sub (hu_int.const_mul _) (hRu_int.const_mul _), integral_const_mul,
      integral_const_mul, sub_eq_zero] at hwron'
    rw [(hasDerivAt_sphericalModeIntegral hu_cd _ hp_cont_sph hs).deriv]
    calc deriv h s * M s
        = s⁻¹ * ((s * deriv h s) * M s) := by field_simp [hs.1.ne']
      _ = s⁻¹ * (h s * ∫ ζ : sphere (0 : X) 1,
            radialDeriv u (s • ζ.1) * MvPolynomial.eval ζ.1 p ∂μS) := by rw [hwron']
      _ = h s * (s⁻¹ * ∫ ζ : sphere (0 : X) 1,
            radialDeriv u (s • ζ.1) * MvPolynomial.eval ζ.1 p ∂μS) := by ring
  let Q : ℝ → ℝ := fun s ↦ M s / h s
  have hQ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Q 0 s := by
    intro s hs
    have hdM := hasDerivAt_sphericalModeIntegral hu_cd _ hp_cont_sph hs
    have hdh := hh_deriv s hs
    refine (hdM.div hdh (h_pos s hs).ne').congr_deriv ?_
    rw [← hdM.deriv, ← hdh.deriv]
    have h0 : deriv M s * h s - M s * deriv h s = 0 := by linarith [hode s hs]
    rw [h0, zero_div]
  have hQ_const : ∀ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r₂ ∈ Ioo (0 : ℝ) 1, Q r₁ = Q r₂ := by
    have hQ_diff : DifferentiableOn ℝ Q (Ioo 0 1) := fun s hs ↦
      (hQ_deriv s hs).differentiableAt.differentiableWithinAt
    have hQ_cont : ContinuousOn Q (Ioo 0 1) := hQ_diff.continuousOn
    have hmono : MonotoneOn Q (Ioo 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) hQ_cont (by simpa [interior_Ioo] using hQ_diff)
        fun s hs ↦ by rw [interior_Ioo] at hs; rw [(hQ_deriv s hs).deriv]
    have hanti : AntitoneOn Q (Ioo 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) hQ_cont (by simpa [interior_Ioo] using hQ_diff)
        fun s hs ↦ by rw [interior_Ioo] at hs; rw [(hQ_deriv s hs).deriv]
    intro r₁ hr₁ r₂ hr₂
    rcases le_total r₁ r₂ with hle | hle
    · exact le_antisymm (hmono hr₁ hr₂ hle) (hanti hr₁ hr₂ hle)
    · exact (le_antisymm (hmono hr₂ hr₁ hle) (hanti hr₂ hr₁ hle)).symm
  have hM_tendsto_one : Tendsto M (𝓝[<] (1 : ℝ)) (𝓝 (M 1)) := by
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
      nhdsWithin_le_iff.mpr <| by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact ⟨ht.1.le, ht.2.le⟩
    exact (hM_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hle
  have hh_tendsto_one : Tendsto h (𝓝[<] (1 : ℝ)) (𝓝 (liuPengModeBoundary n γ k)) := by
    have hpow : Tendsto (fun s : ℝ ↦ s ^ k) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using ((continuous_pow k).continuousAt (x := (1 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hg1 : Tendsto (fun s : ℝ ↦ g (s ^ 2)) (𝓝[<] (1 : ℝ)) (𝓝 (liuPengModeBoundary n γ k)) :=
      (tendsto_liuPengModeProfile_at_one hn hγ k).comp tendsto_sq_nhdsLT_one
    simpa [h] using hpow.mul hg1
  have hQ_tendsto_one : Tendsto Q (𝓝[<] (1 : ℝ)) (𝓝 (M 1 / liuPengModeBoundary n γ k)) :=
    hM_tendsto_one.div hh_tendsto_one (liuPengModeBoundary_pos hn hγ k).ne'
  have hIoo_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      M s = s ^ k * g (s ^ 2) / liuPengModeBoundary n γ k * M 1 := by
    intro s hs
    have hQ_eq : Q s = M 1 / liuPengModeBoundary n γ k := by
      have hconst_lim : Tendsto Q (𝓝[<] (1 : ℝ)) (𝓝 (Q s)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact hQ_const s hs t ht
      exact tendsto_nhds_unique hconst_lim hQ_tendsto_one
    have hMs : M s = h s * (M 1 / liuPengModeBoundary n γ k) := by
      rw [← hQ_eq, mul_div_cancel₀ _ (h_pos s hs).ne']
    rw [hMs]
    dsimp only [h]; ring
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · have hle0 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
      nhdsWithin_le_iff.mpr <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact ⟨ht.1.le, ht.2.le⟩
    have hL : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 (M 0)) :=
      (hM_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hle0
    have hR : Tendsto (fun s : ℝ ↦ s ^ k * g (s ^ 2) / liuPengModeBoundary n γ k * M 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ k * g (0 ^ 2) / liuPengModeBoundary n γ k * M 1)) := by
      have hg0 : ContinuousAt (fun s : ℝ ↦ g (s ^ 2)) 0 :=
        (hg_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simp))).comp
          (continuous_pow 2).continuousAt
      have hcont : ContinuousAt (fun s : ℝ ↦ s ^ k * g (s ^ 2) / liuPengModeBoundary n γ k * M 1)
          0 :=
        ((((continuous_pow k).continuousAt.mul hg0).div_const _).mul continuousAt_const)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hR' : Tendsto M (𝓝[>] (0 : ℝ))
        (𝓝 (0 ^ k * g (0 ^ 2) / liuPengModeBoundary n γ k * M 1)) := by
      refine hR.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (hIoo_eq s hs).symm
    have h0 := tendsto_nhds_unique hL hR'
    simpa [M, g, one_smul] using h0
  · simpa [M, g, one_smul] using hIoo_eq r ⟨hr0, hr.2⟩

private lemma inner_toLp_toSphere_eq_integral {n : ℕ}
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ g⟫_ℝ =
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ * g ζ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
    g.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere] with ζ h1 h2
  simp [h1, h2, mul_comm]

private lemma continuousMap_eq_zero_of_forall_integral_harmonic_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))
    (h : ∀ k : ℕ, ∀ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g ζ * MvPolynomial.eval ζ.1 p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) :
    g = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let G : Lp ℝ 2 μS := ContinuousMap.toLp 2 μS ℝ g
  have hG_orth : G ∈ (⨆ k : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) k)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hle : (⨆ k : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) k) ≤
        (Submodule.span ℝ {G})ᗮ := by
      refine iSup_le fun k u hu ↦ ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      obtain ⟨Y, hY, rfl⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hu
      obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
      rw [inner_toLp_toSphere_eq_integral]
      simpa [MvPolynomial.sphereEval_apply, mul_comm] using h k p hp
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hw))
  rw [MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot,
    Submodule.mem_bot] at hG_orth
  have hG0 : ContinuousMap.toLp 2 μS ℝ g = ContinuousMap.toLp 2 μS ℝ 0 := by
    simpa [G] using hG_orth
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μS hG0

/-- **Uniqueness for the $\Delta_\gamma$ Dirichlet Problem ($n \ge 2$, $\gamma > -1/2$).**
If $u$ is $\Delta_\gamma$-harmonic on $\mathbb{B}^n$, continuous on $\overline{\mathbb{B}^n}$,
and vanishes identically on $\mathbb{S}^{n-1}$, then $u \equiv 0$ on $\overline{\mathbb{B}^n}$. -/
theorem eq_zero_of_isLiuPengHarmonic_eq_zero_sphere {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsLiuPengHarmonic γ u) (hu_cont : ContinuousOn u (closedBall 0 1))
    (hzero : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = 0) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, u x = 0 := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  intro x hx
  by_cases hx1 : ‖x‖ = 1
  · exact hzero x (mem_sphere_zero_iff_norm.mpr hx1)
  · have hx_lt : ‖x‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) hx1
    by_cases hx0 : x = 0
    · subst hx0
      have h1_harm : (1 : MvPolynomial (Fin n) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ 0 := by
        rw [MvPolynomial.mem_harmonicSubmodule_iff]
        exact ⟨MvPolynomial.isHomogeneous_one (Fin n) ℝ, by simp [MvPolynomial.laplacian_apply]⟩
      have hmode := integral_sphere_mul_harmonic_of_isLiuPengHarmonic hn hγ hu hu_cont h1_harm
        ⟨le_rfl, zero_lt_one⟩
      have hbdry0 : ∫ ζ : sphere (0 : X) 1,
          u ζ.1 * MvPolynomial.eval ζ.1 (1 : MvPolynomial (Fin n) ℝ) ∂μS = 0 :=
        integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ζ ↦ by simp [hzero ζ.1 ζ.2])
      rw [hbdry0, mul_zero] at hmode
      have hlhs : ∫ ζ : sphere (0 : X) 1,
          u ((0 : ℝ) • ζ.1) * MvPolynomial.eval ζ.1 (1 : MvPolynomial (Fin n) ℝ) ∂μS =
          μS.real univ * u 0 := by
        simp [zero_smul, integral_const, smul_eq_mul]
      rw [hlhs] at hmode
      exact (mul_eq_zero.mp hmode).resolve_left (toSphere_real_univ_pos (n := n) (by omega)).ne'
    · set r : ℝ := ‖x‖
      have hr0 : 0 < r := norm_pos_iff.mpr hx0
      let g_r : C(sphere (0 : X) 1, ℝ) :=
        ⟨fun ζ ↦ u (r • ζ.1), hu_cont.comp_continuous
          ((continuous_const_smul r).comp continuous_subtype_val) fun ζ ↦ by
            rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
              Real.norm_of_nonneg hr0.le]
            exact hx_lt.le⟩
      have hg_zero : g_r = 0 :=
        continuousMap_eq_zero_of_forall_integral_harmonic_eq_zero (by omega) g_r fun k p hp ↦ by
          have hmode := integral_sphere_mul_harmonic_of_isLiuPengHarmonic hn hγ hu hu_cont hp
            ⟨hr0.le, hx_lt⟩
          have hbdry0 : ∫ ζ : sphere (0 : X) 1, u ζ.1 * MvPolynomial.eval ζ.1 p ∂μS = 0 :=
            integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ζ ↦ by simp [hzero ζ.1 ζ.2])
          change ∫ ζ : sphere (0 : X) 1, u (r • ζ.1) * MvPolynomial.eval ζ.1 p ∂μS = 0
          rw [hmode, hbdry0, mul_zero]
      let ζx : sphere (0 : X) 1 := ⟨r⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
      have hval := congrArg (fun φ : C(sphere (0 : X) 1, ℝ) ↦ φ ζx) hg_zero
      simpa [g_r, ζx, smul_inv_smul₀ hr0.ne'] using hval

end ModeIdentityAndUniqueness

/-! ### 3. Counterexample to Printed `(H2)` -/

section CounterexampleH2

/-- Concrete counterexample on $n = 3$, $\gamma = 1/2 > -1/2$ ($\gamma \notin \mathbb{N}$), and
degree-$1$ spherical harmonic boundary datum $f(x) = x_0$: the unique continuous
$\Delta_{1/2}$-harmonic extension $u$ on $\overline{\mathbb{B}^3}$ fails to belong to
$C^2(\overline{\mathbb{B}^3})$ (and hence fails to belong to $C^\infty(\overline{\mathbb{B}^3})$),
refuting the unquantized printed condition `(H2)` in the introduction. -/
theorem liu_peng_printed_H2_counterexample :
    let C : ℝ := (liuPengModeBoundary 3 (1 / 2) 1)⁻¹
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      if ‖x‖ < 1 then C * liuPengModeProfile 3 (1 / 2) 1 (‖x‖ ^ 2) * x 0 else x 0
    IsLiuPengHarmonic (1 / 2) u ∧
      ContinuousOn u (closedBall 0 1) ∧
      (∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u ζ = ζ 0) ∧
      ¬ ContDiffOn ℝ 2 u (closedBall 0 1) ∧
      ¬ ContDiffOn ℝ ∞ u (closedBall 0 1) := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 3)
  let C : ℝ := (liuPengModeBoundary 3 (1 / 2) 1)⁻¹
  let g : ℝ → ℝ := liuPengModeProfile 3 (1 / 2) 1
  let u : X → ℝ := fun x ↦ if ‖x‖ < 1 then C * g (‖x‖ ^ 2) * x 0 else x 0
  have hγ : -(1 / 2 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hC_pos : 0 < C := inv_pos.mpr (liuPengModeBoundary_pos (by decide) hγ 1)
  have hX0_harm : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨MvPolynomial.isHomogeneous_X ℝ 0, ?_⟩
    rw [MvPolynomial.laplacian_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have hv_harm : IsLiuPengHarmonic (1 / 2) (fun x : X ↦ C * g (‖x‖ ^ 2) * x 0) := by
    have hmode := isLiuPengHarmonic_mode_mul_harmonic (by decide) (1 / 2 : ℝ) hX0_harm
    rw [isLiuPengHarmonic_iff_isTAlphaHarmonic] at hmode ⊢
    have hsmul := hmode.smul C
    have heq : (C • fun x : X ↦ g (‖x‖ ^ 2) * MvPolynomial.eval x (MvPolynomial.X 0)) =
        fun x : X ↦ C * g (‖x‖ ^ 2) * x 0 := by
      ext x; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rwa [heq] at hsmul
  have hu_harm : IsLiuPengHarmonic (1 / 2) u := by
    rw [isLiuPengHarmonic_iff] at hv_harm ⊢
    have heq : EqOn u (fun x : X ↦ C * g (‖x‖ ^ 2) * x 0) (ball 0 1) := fun x hx ↦ by
      simp [u, mem_ball_zero_iff.mp hx]
    refine ⟨hv_harm.1.congr heq, fun x hx ↦ ?_⟩
    have hev : u =ᶠ[𝓝 x] fun y : X ↦ C * g (‖y‖ ^ 2) * y 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact heq hy
    rw [liuPengOp_congr_nhds (1 / 2) hev]
    exact hv_harm.2 x hx
  have hu_cont : ContinuousOn u (closedBall 0 1) := by
    let ψ : ℝ → ℝ := fun t ↦ if t < 1 then C * g t else 1
    have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hlim : Tendsto (fun s : ℝ ↦ C * g s) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
          have h1 := (tendsto_liuPengModeProfile_at_one (n := 3) (by decide) hγ 1).const_mul C
          have hC1 : C * liuPengModeBoundary 3 (1 / 2) 1 = 1 :=
            inv_mul_cancel₀ (liuPengModeBoundary_pos (by decide) hγ 1).ne'
          rw [hC1] at h1
          exact h1
        rw [ContinuousWithinAt, show ψ 1 = 1 by simp [ψ], Metric.tendsto_nhds]
        intro ε hε
        have hev := Metric.tendsto_nhds.mp hlim ε hε
        rw [eventually_nhdsWithin_iff] at hev ⊢
        filter_upwards [hev] with s hs hs_mem
        rcases eq_or_lt_of_le hs_mem.2 with rfl | hs1
        · simpa [ψ] using hε
        · simpa [ψ, hs1] using hs hs1
      · have hg_at : ContinuousAt (fun s : ℝ ↦ C * g s) t := by
          have hg_cd : ContDiffOn ℝ 2 g (ball (0 : ℝ) 1) := by
            change ContDiffOn ℝ 2 (liuPengModeProfile 3 (1 / 2) 1) (ball (0 : ℝ) 1)
            rw [liuPengModeProfile_def]
            exact Hypergeometric.contDiffOn_ordinaryHypergeometric (𝕂 := ℝ) (n := 2) _ _ _
          have ht_ball : t ∈ ball (0 : ℝ) 1 :=
            mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht1)
          exact continuousAt_const.mul
            (hg_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds ht_ball))
        have hev : ψ =ᶠ[𝓝 t] fun s : ℝ ↦ C * g s := by
          filter_upwards [Iio_mem_nhds ht1] with s hs
          have hs1 : s < 1 := hs
          simp [ψ, hs1]
        exact (hg_at.congr hev.symm).continuousWithinAt
    have hψ_comp : ContinuousOn (fun x : X ↦ ψ (‖x‖ ^ 2) * x 0) (closedBall 0 1) :=
      (hψ_cont.comp (contDiff_norm_sq (n := 0) ℝ).continuous.continuousOn fun x hx ↦
        ⟨sq_nonneg _, by nlinarith [mem_closedBall_zero_iff.mp hx, norm_nonneg x]⟩).mul
        ((EuclideanSpace.proj (0 : Fin 3)).continuous.continuousOn)
    refine hψ_comp.congr fun x hx ↦ ?_
    have hiff : ‖x‖ < 1 ↔ ‖x‖ ^ 2 < 1 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
    by_cases hx1 : ‖x‖ < 1
    · simp [u, ψ, hx1, hiff.mp hx1]
    · simp [u, ψ, hx1, mt hiff.mpr hx1]
  have hu_bdry : ∀ ζ ∈ sphere (0 : X) 1, u ζ = ζ 0 := fun ζ hζ ↦ by
    simp [u, mem_sphere_zero_iff_norm.mp hζ]
  have hu_not_c2 : ¬ ContDiffOn ℝ 2 u (closedBall 0 1) := by
    intro hcd2
    let e0 : X := EuclideanSpace.basisFun (Fin 3) ℝ 0
    have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    let h : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ)) * u ((t ^ (1 / 2 : ℝ)) • e0)
    have hrpow_pos : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Icc (1 / 4 : ℝ) 1) :=
      fun t ht ↦ (contDiffAt_id.rpow_const_of_ne (by linarith [ht.1] : t ≠ 0)).contDiffWithinAt
    have hrpow_neg : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Icc (1 / 4 : ℝ) 1) :=
      fun t ht ↦ (contDiffAt_id.rpow_const_of_ne (by linarith [ht.1] : t ≠ 0)).contDiffWithinAt
    have hh_cd2 : ContDiffOn ℝ 2 h (Icc (1 / 4 : ℝ) 1) :=
      hrpow_neg.mul <| hcd2.comp (hrpow_pos.smul contDiffOn_const) fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have htp : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0 _
        rw [mem_closedBall_zero_iff, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg htp]
        exact Real.rpow_le_one ht0 ht.2 (by norm_num)
    have hcont_d2 : ContinuousOn (iteratedDerivWithin 2 h (Icc (1 / 4 : ℝ) 1)) (Icc (1 / 4) 1) :=
      hh_cd2.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc (by norm_num))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d2
    have hg_eq : g = ordinaryHypergeometric (-(1 / 2 : ℝ)) (1 : ℝ) (5 / 2 : ℝ) := by
      ext t; dsimp [g]; rw [liuPengModeProfile_apply]; norm_num
    have hc_ne : ∀ j : ℕ, (5 / 2 : ℝ) + (j : ℝ) ≠ 0 := fun j ↦ by positivity
    have hd2_eq : ∀ t ∈ Ioo (1 / 4 : ℝ) 1,
        iteratedDerivWithin 2 h (Icc (1 / 4 : ℝ) 1) t =
          -(C * (2 / 35 : ℝ)) * ordinaryHypergeometric (3 / 2 : ℝ) (3 : ℝ) (9 / 2 : ℝ) t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hh_ev : h =ᶠ[𝓝 t] fun s : ℝ ↦ C * g s := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        have hsp_pos : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs_pos _
        have hsp_lt : s ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hs_pos.le hs.2 (by norm_num)
        have hsn : ‖(s ^ (1 / 2 : ℝ)) • e0‖ = s ^ (1 / 2 : ℝ) := by
          rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hsp_pos.le]
        have hsq : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
        have hs0 : ((s ^ (1 / 2 : ℝ)) • e0) 0 = s ^ (1 / 2 : ℝ) := by
          change s ^ (1 / 2 : ℝ) * (e0 0) = s ^ (1 / 2 : ℝ)
          simp [e0, EuclideanSpace.basisFun_apply]
        have hinv : s ^ (-(1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
        dsimp only [h, u]
        rw [hsn, ite_eq_left_iff.mpr (fun hn ↦ absurd hsp_lt hn), hsq, hs0]
        linear_combination (C * g s) * hinv
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        (hh_cd2.contDiffAt (Icc_mem_nhds ht.1 ht.2)) ⟨ht.1.le, ht.2.le⟩,
        hh_ev.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field]
      have ht_norm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht_pos]; exact ht.2
      rw [hg_eq, Hypergeometric.iteratedDeriv_ordinaryHypergeometric _ _ hc_ne 2 ht_norm]
      norm_num [ascPochhammer_succ_eval]
      ring
    have hF2_top : Tendsto (ordinaryHypergeometric (3 / 2 : ℝ) (3 : ℝ) (9 / 2 : ℝ) : ℝ → ℝ)
        (𝓝[<] 1) atTop :=
      tendsto_ordinaryHypergeometric_atTop_of_le_add (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hneg_top : Tendsto (fun t : ℝ ↦ -(iteratedDerivWithin 2 h (Icc (1 / 4 : ℝ) 1) t))
        (𝓝[<] 1) atTop := by
      refine (Tendsto.const_mul_atTop (show 0 < C * (2 / 35 : ℝ) by positivity) hF2_top).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 4 : ℝ) < 1 by norm_num)] with t ht
      rw [hd2_eq t ht]; ring
    obtain ⟨t, ht_gt, ht_mem⟩ :=
      ((Filter.tendsto_atTop.mp hneg_top (|B| + 1)).and
        (Ioo_mem_nhdsLT (show (1 / 4 : ℝ) < 1 by norm_num))).exists
    have hle : |iteratedDerivWithin 2 h (Icc (1 / 4 : ℝ) 1) t| ≤ B := by
      simpa [Real.norm_eq_abs] using hB t ⟨ht_mem.1.le, ht_mem.2.le⟩
    linarith [neg_le_abs (iteratedDerivWithin 2 h (Icc (1 / 4 : ℝ) 1) t), le_abs_self B]
  exact ⟨hu_harm, hu_cont, hu_bdry, hu_not_c2, fun hinf ↦ hu_not_c2 (hinf.of_le (by simp))⟩

end CounterexampleH2

end Papers.arxiv_2410_01271
