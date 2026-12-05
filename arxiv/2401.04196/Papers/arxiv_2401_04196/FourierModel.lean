module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fourier Spectral Model, Subproblem Propagator, and Benchmark Potentials

Formalization of the concrete partial differential equation model problems, periodic Fourier
basis representations, diffusive/dispersive subproblem propagators, multiplier stability and
instability regimes, confining and inverted harmonic-oscillator Gaussian evolutions, and quartic
test potential from Sergio Blanes, Fernando Casas, Cesáreo González, and Mechthild Thalhammer,
*Symmetric-conjugate splitting methods for evolution equations of parabolic type*
(`arXiv:2401.04196v1`), proved under standard Lean axioms. (The 1D Fourier spectral collocation
discretization and quartic double-well matrices reside in `FourierDiscretization.lean`.)

## Main declarations

- **Periodic box domain, Gaussian initial states, Fourier modes, and Euclidean Laplacian**:
  - `periodicBox`, `periodicBox_def`, `mem_periodicBox_iff`.
  - `gaussianInitialState`, `gaussianInitialState_def`, `gaussianInitialState_apply`,
    `gaussianInitialState_boundary_eq_of_zero`.
  - `fourierMode`, `fourierMode_def`, `fourierMode_apply`, `fourierMode_neg`,
    `fourierMode_periodic`.
  - `laplaceEigenvalue`, `laplaceEigenvalue_def`, `laplaceEigenvalue_zero`,
    `laplaceEigenvalue_neg`, `laplaceEigenvalue_neg_of_ne_zero`, `laplaceEigenvalue_nonpos`,
    `laplaceEigenvalue_eq_zero_iff`.
  - `laplacian_fourierMode`, `integral_fourierMode_mul_neg`.
  - `fourierSeriesTrunc`, `fourierSeriesTrunc_def`, `fourierSeriesTrunc_apply`,
    `integral_fourierSeriesTrunc_coeff`, `laplacian_fourierSeriesTrunc`.
- **Subproblem `A` and `B` exact propagators and multiplier stability**:
  - `subproblemAFourierSol`, `subproblemAFourierSol_def`, `subproblemAFourierSol_initial`,
    `hasDerivAt_subproblemAFourierSol`.
  - `subproblemBPotentialSol`, `subproblemBPotentialSol_def`, `subproblemBPotentialSol_initial`,
    `hasDerivAt_subproblemBPotentialSol`, `norm_subproblemBParabolicMultiplier_le_one`,
    `norm_subproblemBSchrodingerMultiplier_eq_one`,
    `subproblemB_pos_beta_harmonic_gt_one_and_unbounded`.
  - `norm_parabolicMultiplier_le_one_iff`, `exists_lt_norm_parabolicMultiplier_of_re_neg`,
    `norm_schrodingerMultiplier_eq_one`.
- **Unifying PDE operator, harmonic Gaussian evolutions, and quartic test potential**:
  - `unifyingSpatialOp`, `unifyingSpatialOp_def`, `unifyingSpatialOp_parabolic`,
    `unifyingSpatialOp_schrodinger`, `unifyingSpatialOp_schrodinger_eq_I_mul_parabolic`.
  - `harmonicGaussianSol`, `harmonicGaussianSol_def`, `harmonicGaussianSol_zero`,
    `iteratedDeriv_two_harmonicGaussianSol`, `laplacian_harmonicGaussianSol`,
    `hasDerivAt_harmonicGaussianSol`, `hasDerivAt_harmonicGaussianSol_unifyingSpatialOp`.
  - `invertedHarmonicGaussianSol`, `invertedHarmonicGaussianSol_def`,
    `invertedHarmonicGaussianSol_zero`, `hasDerivAt_invertedHarmonicGaussianSol_unifyingSpatialOp`,
    `invertedHarmonicGaussianSol_pi_div_four`,
    `tendsto_invertedHarmonicGaussianSol_pi_div_four_atTop`,
    `tendsto_invertedHarmonicGaussianSol_blowup`.
  - `quarticTestPotential`, `quarticTestPotential_def`, `quarticTestPotential_nonneg`.

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`):
  - Section 2, Model problems (`\label{eq:ParabolicLinear}`,
    lines 374–388): `unifyingSpatialOp`, `unifyingSpatialOp_parabolic`,
    `unifyingSpatialOp_schrodinger`, `unifyingSpatialOp_schrodinger_eq_I_mul_parabolic`.
  - Section 2, Practicable presumptions and Fourier series representations (`\label{eq:Fourier}`,
    lines 398–430): `periodicBox`, `gaussianInitialState`,
    `gaussianInitialState_boundary_eq_of_zero`, `fourierMode`, `laplaceEigenvalue`,
    `laplacian_fourierMode`, `integral_fourierMode_mul_neg`, `fourierSeriesTrunc`,
    `integral_fourierSeriesTrunc_coeff`, `laplacian_fourierSeriesTrunc`.
  - Section 2, Stiff and nonstiff subproblems (`\label{eq:SubproblemASolution}`, lines 443–464) and
    Table 1: `subproblemAFourierSol`, `subproblemAFourierSol_initial`,
    `hasDerivAt_subproblemAFourierSol`, `subproblemBPotentialSol`,
    `subproblemBPotentialSol_initial`, `hasDerivAt_subproblemBPotentialSol`,
    `norm_subproblemBParabolicMultiplier_le_one`, `norm_subproblemBSchrodingerMultiplier_eq_one`,
    `norm_parabolicMultiplier_le_one_iff`, `exists_lt_norm_parabolicMultiplier_of_re_neg`,
    `norm_schrodingerMultiplier_eq_one`.
  - Section 4, Local and global errors (1D quadratic and quartic test potentials, lines 916–932):
    `harmonicGaussianSol`, `harmonicGaussianSol_zero`, `laplacian_harmonicGaussianSol`,
    `hasDerivAt_harmonicGaussianSol`, `hasDerivAt_harmonicGaussianSol_unifyingSpatialOp`,
    `invertedHarmonicGaussianSol`, `invertedHarmonicGaussianSol_zero`,
    `hasDerivAt_invertedHarmonicGaussianSol_unifyingSpatialOp`,
    `invertedHarmonicGaussianSol_pi_div_four`,
    `tendsto_invertedHarmonicGaussianSol_pi_div_four_atTop`,
    `tendsto_invertedHarmonicGaussianSol_blowup`,
    `subproblemB_pos_beta_harmonic_gt_one_and_unbounded`,
    `quarticTestPotential`, `quarticTestPotential_nonneg`.

## Formalization Notes

- Section 4, *Local and global errors* (`CCParabolic.tex`, lines 916–932, `arXiv:2401.04196v1`,
  referencing `\eqref{eq:PDE}` on lines 374–379 and `\eqref{eq:LinearP}` on lines 383–384):
  line 917 sets $\alpha = 1 = \beta$ in $\partial_t U = \alpha \Delta U + \beta V U$ for the
  quadratic potential $V(x) = x^2$ on $\Omega = [-10, 10]$ over $t \in [0, T]$ with
  $T \in \{1, 10\}$ and initial state $U_0(x) = \mathrm{e}^{-x^2/2}$ (line 929), asserting that
  on the whole real line the exact solution makes domain-truncation and periodic-boundary errors
  on $[-10, 10]$ insignificant (lines 927–932). Under the literal sign $\alpha = 1 = \beta$
  ($\partial_t U = \Delta U + x^2 U$, inverted harmonic potential), the exact whole-line evolution
  from $U_0(x) = \mathrm{e}^{-x^2/2}$ is
  $U(t, x) = (\sqrt{2}\cos(\frac{\pi}{4} - 2t))^{-1/2}\exp(-\frac{1}{2}\tan(\frac{\pi}{4} - 2t)x^2)$
  (`invertedHarmonicGaussianSol`, `invertedHarmonicGaussianSol_zero`,
  `hasDerivAt_invertedHarmonicGaussianSol_unifyingSpatialOp`), which turns into the unbounded
  anti-Gaussian $\mathrm{e}^{x^2/2}$ at $t = \frac{\pi}{4} \in (0, 1)$
  (`invertedHarmonicGaussianSol_pi_div_four`,
  `tendsto_invertedHarmonicGaussianSol_pi_div_four_atTop`), blows up to $+\infty$ at
  $t_* = \frac{3\pi}{8} < 10$ (`tendsto_invertedHarmonicGaussianSol_blowup`), and yields an
  amplifying, spatially unbounded potential subproblem multiplier for $\mathrm{Re}(b) > 0, h > 0$
  (`subproblemB_pos_beta_harmonic_gt_one_and_unbounded`). Adopting the confining parabolic sign
  convention $\beta < 0$ of `\eqref{eq:LinearP}` (lines 383–384), i.e. $\alpha = 1, \beta = -1$
  ($\partial_t U = \Delta U - x^2 U$), restores global spatial localization and exponential time
  decay via `harmonicGaussianSol` (`hasDerivAt_harmonicGaussianSol`,
  `hasDerivAt_harmonicGaussianSol_unifyingSpatialOp`).
-/

public section

namespace Papers.arxiv_2401_04196

open InnerProductSpace Laplacian MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Periodic box domain, Fourier modes, and Laplacian orthonormality -/

/-- The symmetric $d$-dimensional periodic box $[-a, a]^d \subseteq \mathbb{R}^d$. -/
@[expose] def periodicBox (d : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc (-a) a}

/-- Unfolding identity for `periodicBox`. -/
theorem periodicBox_def (d : ℕ) (a : ℝ) :
    periodicBox d a = {x | ∀ k : Fin d, x k ∈ Set.Icc (-a) a} := rfl

@[simp, grind =]
theorem mem_periodicBox_iff {d : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ periodicBox d a ↔ ∀ k : Fin d, -a ≤ x k ∧ x k ≤ a := by
  simp [periodicBox]

/-- The $L^2([-a, a]^d)$-normalized $d$-dimensional Fourier basis function
$\mathcal{F}_m(x) = (2a)^{-d/2} \prod_{k=1}^d \exp(i \pi m_k (x_k / a + 1))$. -/
@[expose] noncomputable def fourierMode (d : ℕ) (a : ℝ) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    ∏ k : Fin d, Complex.exp (Complex.I * (Real.pi : ℂ) * (m k : ℂ) * ((x k : ℂ) / (a : ℂ) + 1))

/-- Function-level unfolding identity for `fourierMode`. -/
theorem fourierMode_def (d : ℕ) (a : ℝ) (m : Fin d → ℤ) :
    fourierMode d a m = fun x ↦
      (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∏ k : Fin d,
          Complex.exp (Complex.I * (Real.pi : ℂ) * (m k : ℂ) * ((x k : ℂ) / (a : ℂ) + 1)) := rfl

@[simp, grind =]
theorem fourierMode_apply (d : ℕ) (a : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode d a m x =
      (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∏ k : Fin d,
          Complex.exp (Complex.I * (Real.pi : ℂ) * (m k : ℂ) * ((x k : ℂ) / (a : ℂ) + 1)) := rfl

/-- Real eigenvalue $\lambda_m = -\pi^2 |m|^2 / a^2$ of the Euclidean Laplacian associated with
multi-index $m \in \mathbb{Z}^d$ on $[-a, a]^d$. -/
@[expose] noncomputable def laplaceEigenvalue (d : ℕ) (a : ℝ) (m : Fin d → ℤ) : ℝ :=
  -(Real.pi ^ 2 * ∑ k : Fin d, (m k : ℝ) ^ 2) / a ^ 2

/-- Unfolding identity for `laplaceEigenvalue`. -/
theorem laplaceEigenvalue_def (d : ℕ) (a : ℝ) (m : Fin d → ℤ) :
    laplaceEigenvalue d a m = -(Real.pi ^ 2 * ∑ k : Fin d, (m k : ℝ) ^ 2) / a ^ 2 := rfl

@[simp, grind =]
theorem laplaceEigenvalue_zero (d : ℕ) (a : ℝ) : laplaceEigenvalue d a 0 = 0 := by
  simp [laplaceEigenvalue]

@[simp, grind =]
theorem laplaceEigenvalue_neg (d : ℕ) (a : ℝ) (m : Fin d → ℤ) :
    laplaceEigenvalue d a (-m) = laplaceEigenvalue d a m := by
  simp [laplaceEigenvalue]

/-- Every nonzero Fourier multi-index $m \neq 0$ yields a strictly negative Laplace eigenvalue
$\lambda_m < 0$ when $a > 0$. -/
theorem laplaceEigenvalue_neg_of_ne_zero {d : ℕ} {a : ℝ} {m : Fin d → ℤ}
    (ha : 0 < a) (hm : m ≠ 0) : laplaceEigenvalue d a m < 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hm
  have hsum_pos : 0 < ∑ j : Fin d, (m j : ℝ) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)⟩
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (pow_pos Real.pi_pos 2) hsum_pos)) (pow_pos ha 2)

/-- Every Laplace eigenvalue $\lambda_m$ on $[-a, a]^d$ is non-positive when $a > 0$. -/
theorem laplaceEigenvalue_nonpos {d : ℕ} {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    laplaceEigenvalue d a m ≤ 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · exact (laplaceEigenvalue_neg_of_ne_zero ha hm).le

/-- On $[-a, a]^d$ with $a > 0$, the Laplace eigenvalue $\lambda_m$ vanishes if and only if
$m = 0$. -/
theorem laplaceEigenvalue_eq_zero_iff {d : ℕ} {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    laplaceEigenvalue d a m = 0 ↔ m = 0 :=
  ⟨fun h ↦ by by_contra hm; exact (laplaceEigenvalue_neg_of_ne_zero ha hm).ne h,
    fun h ↦ by simp [h]⟩

/-- Reversing the multi-index $m \mapsto -m$ conjugates the Fourier basis mode
$\mathcal{F}_{-m}(x) = \overline{\mathcal{F}_m(x)}$. -/
theorem fourierMode_neg (d : ℕ) (a : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode d a (-m) x = star (fourierMode d a m x) := by
  simp only [fourierMode_apply, Pi.neg_apply, Int.cast_neg, star_mul', star_prod]
  congr 1
  · exact (Complex.conj_ofReal _).symm
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_add, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal,
      map_intCast]
    ring

/-- Each Fourier mode $\mathcal{F}_m$ is $2a$-periodic along every coordinate basis vector
$e_k \in \mathbb{R}^d$ when $a > 0$. -/
theorem fourierMode_periodic {d : ℕ} {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fourierMode d a m (x + (2 * a) • EuclideanSpace.single k 1) = fourierMode d a m x := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp only [fourierMode_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      add_div, mul_div_cancel_right₀ 2 ha_ne]
    have hexp :
        Complex.I * (Real.pi : ℂ) * (m j : ℂ) * ((x j : ℂ) / (a : ℂ) + 2 + 1) =
          Complex.I * (Real.pi : ℂ) * (m j : ℂ) * ((x j : ℂ) / (a : ℂ) + 1) +
            (m j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [hjk]

private lemma iteratedDeriv_two_of_hasDerivAt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g g' g'' : 𝕜 → E}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : ∀ s, HasDerivAt g' (g'' s) s) (s₀ : 𝕜) :
    iteratedDeriv 2 g s₀ = g'' s₀ := by
  have h1 : deriv g = g' := funext fun s ↦ (hg s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, h1, (hg' s₀).deriv]

private lemma hasDerivAt_coord_exp (a : ℝ) (z : ℤ) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((r : ℂ) / (a : ℂ) + 1)))
      ((Complex.I * (Real.pi : ℂ) * (z : ℂ) / (a : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((s : ℂ) / (a : ℂ) + 1))) s := by
  have h_ofReal : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := by
    simpa using (hasDerivAt_id s).ofReal_comp
  have h_div : HasDerivAt (fun r : ℝ ↦ (r : ℂ) / (a : ℂ) + 1) ((1 : ℂ) / (a : ℂ)) s :=
    (h_ofReal.div_const (a : ℂ)).add_const 1
  have h_lin :
      HasDerivAt
        (fun r : ℝ ↦ Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((r : ℂ) / (a : ℂ) + 1))
        (Complex.I * (Real.pi : ℂ) * (z : ℂ) / (a : ℂ)) s :=
    (h_div.const_mul (Complex.I * (Real.pi : ℂ) * (z : ℂ))).congr_deriv (by ring)
  simpa [mul_comm] using h_lin.cexp

private noncomputable def fourierPhaseCLM (d : ℕ) (a : ℝ) (m : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  ∑ k : Fin d, (Complex.I * (Real.pi : ℂ) * (m k : ℂ) / (a : ℂ)) •
    (Complex.ofRealCLM ∘L (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))

private lemma fourierMode_eq_const_mul_exp_clm (d : ℕ) (a : ℝ) (m : Fin d → ℤ) :
    fourierMode d a m = fun x ↦
      ((((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (∑ k : Fin d, Complex.I * (Real.pi : ℂ) * (m k : ℂ))) *
        Complex.exp (fourierPhaseCLM d a m x) := by
  ext x
  rw [fourierMode_apply, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add]
  congr 2
  have hL : fourierPhaseCLM d a m x =
      ∑ k : Fin d, (Complex.I * (Real.pi : ℂ) * (m k : ℂ) / (a : ℂ)) * (x k : ℂ) := by
    simp [fourierPhaseCLM]
  rw [hL, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma contDiff_fourierMode {n : WithTop ℕ∞} (d : ℕ) (a : ℝ) (m : Fin d → ℤ) :
    ContDiff ℝ n (fourierMode d a m) := by
  rw [fourierMode_eq_const_mul_exp_clm]
  exact contDiff_const.mul (fourierPhaseCLM d a m).contDiff.cexp

/-- Each Fourier mode $\mathcal{F}_m$ is an eigenfunction of the canonical $d$-dimensional
Laplacian $\Delta$ on `EuclideanSpace ℝ (Fin d)` with eigenvalue
$\lambda_m = -\pi^2 |m|^2 / a^2$ when $a > 0$. -/
theorem laplacian_fourierMode {d : ℕ} {a : ℝ} (ha : 0 < a)
    (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fourierMode d a m) x =
      (laplaceEigenvalue d a m : ℂ) * fourierMode d a m x := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let L := fourierPhaseCLM d a m
  let C₀ : ℂ := (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (∑ k : Fin d, Complex.I * (Real.pi : ℂ) * (m k : ℂ))
  have hφ : ∀ y, fourierMode d a m y = C₀ * Complex.exp (L y) :=
    congrFun (fourierMode_eq_const_mul_exp_clm d a m)
  have h1 : ∀ y, HasFDerivAt (fourierMode d a m) (fourierMode d a m y • L) y := fun y ↦ by
    have hd := L.hasFDerivAt (x := y) |>.cexp.const_smul C₀
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.smul_apply, smul_eq_mul, hφ z]
    · rw [smul_smul, ← hφ y]
  have hf1 : fderiv ℝ (fourierMode d a m) = fun y ↦ fourierMode d a m y • L :=
    funext fun y ↦ (h1 y).fderiv
  let S : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :=
    (ContinuousLinearMap.lsmul ℝ ℂ).flip L
  have hf2 : fderiv ℝ (fderiv ℝ (fourierMode d a m)) x =
      S.comp (fourierMode d a m x • L) := by
    rw [hf1]
    exact (S.hasFDerivAt.comp x (h1 x)).fderiv
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fourierMode d a m)
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  have hterm : ∀ k : Fin d,
      iteratedFDeriv ℝ 2 (fourierMode d a m) x
        ![EuclideanSpace.basisFun (Fin d) ℝ k, EuclideanSpace.basisFun (Fin d) ℝ k] =
        (Complex.I * (Real.pi : ℂ) * (m k : ℂ) / (a : ℂ)) ^ 2 * fourierMode d a m x := fun k ↦ by
    rw [iteratedFDeriv_two_apply, hf2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.comp_apply, smul_apply, S,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hLk : L (EuclideanSpace.single k 1) =
        Complex.I * (Real.pi : ℂ) * (m k : ℂ) / (a : ℂ) := by
      simp [L, fourierPhaseCLM, PiLp.single_apply, apply_ite Complex.ofReal]
    rw [hLk]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  rw [laplaceEigenvalue_def]
  push_cast
  rw [eq_div_iff (pow_ne_zero 2 ha_ne), Finset.sum_mul]
  have hsum :
      ∑ k : Fin d, (Complex.I * (Real.pi : ℂ) * (m k : ℂ) / (a : ℂ)) ^ 2 * (a : ℂ) ^ 2 =
        ∑ k : Fin d, -((Real.pi : ℂ) ^ 2 * (m k : ℂ) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha_ne), mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [hsum, Finset.sum_neg_distrib, ← Finset.mul_sum]

private lemma integral_oneDim_fourierFactor {a : ℝ} (ha : 0 < a) (z : ℤ) :
    (∫ s in Set.Icc (-a) a, (2 * (a : ℂ))⁻¹ *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((s : ℂ) / (a : ℂ) + 1))) =
      if z = 0 then 1 else 0 := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h2a_ne : 2 * (a : ℂ) ≠ 0 := mul_ne_zero two_ne_zero ha_ne
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  split_ifs with hz
  · subst hz
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul]
    push_cast
    rw [show (a + a : ℂ) = 2 * (a : ℂ) by ring, mul_inv_cancel₀ h2a_ne]
  · let ω : ℂ := Complex.I * (Real.pi : ℂ) * (z : ℂ) / (a : ℂ)
    have hω_ne : ω ≠ 0 := div_ne_zero (mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Int.cast_ne_zero.mpr hz)) ha_ne
    let F : ℝ → ℂ := fun s ↦ ((2 * (a : ℂ))⁻¹ / ω) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((s : ℂ) / (a : ℂ) + 1))
    have hderiv : ∀ s ∈ Set.uIcc (-a) a, HasDerivAt F ((2 * (a : ℂ))⁻¹ *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((s : ℂ) / (a : ℂ) + 1))) s := by
      intro s _
      exact ((hasDerivAt_coord_exp a z s).const_mul ((2 * (a : ℂ))⁻¹ / ω)).congr_deriv
        (by dsimp [ω]; rw [← mul_assoc, div_mul_cancel₀ _ hω_ne])
    have hcont : Continuous (fun s : ℝ ↦ (2 * (a : ℂ))⁻¹ *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((s : ℂ) / (a : ℂ) + 1))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp [F]
    have h_up : Complex.I * (Real.pi : ℂ) * (z : ℂ) * ((a : ℂ) / (a : ℂ) + 1) =
        (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [div_self ha_ne]; ring
    have h_low : Complex.I * (Real.pi : ℂ) * (z : ℂ) * (((-a : ℝ) : ℂ) / (a : ℂ) + 1) = 0 := by
      rw [Complex.ofReal_neg, neg_div, div_self ha_ne, neg_add_cancel, mul_zero]
    rw [h_up, h_low, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_zero, sub_self]

/-- The Fourier modes $(\mathcal{F}_m)_{m \in \mathbb{Z}^d}$ are orthonormal in $L^2([-a, a]^d)$
under the pairing $\int_{[-a, a]^d} \mathcal{F}_m(x) \mathcal{F}_{-n}(x) \, \mathrm{d}x =
\delta_{m, n}$ for $a > 0$. -/
theorem integral_fourierMode_mul_neg {d : ℕ} {a : ℝ} (ha : 0 < a) (m n : Fin d → ℤ) :
    (∫ x in periodicBox d a, fourierMode d a m x * fourierMode d a (-n) x) =
      if m = n then 1 else 0 := by
  classical
  have h2a_pos : 0 < 2 * a := by positivity
  have hpref : (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      ∏ _k : Fin d, (2 * (a : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2a_pos,
      show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring,
      Real.rpow_neg h2a_pos.le, Real.rpow_natCast, Finset.prod_const, Finset.card_fin]
    push_cast; rw [inv_pow]
  let g : Fin d → ℝ → ℂ := fun k s ↦ (2 * (a : ℂ))⁻¹ *
    Complex.exp (Complex.I * (Real.pi : ℂ) * ((m k - n k : ℤ) : ℂ) * ((s : ℂ) / (a : ℂ) + 1))
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hbox : periodicBox d a = e ⁻¹' (Set.pi Set.univ fun _ ↦ Set.Icc (-a) a) := by
    ext x; simp [periodicBox, e, Pi.le_def, forall_and]
  have hintegrand : ∀ x : EuclideanSpace ℝ (Fin d),
      fourierMode d a m x * fourierMode d a (-n) x = (fun y : Fin d → ℝ ↦ ∏ k : Fin d, g k (y k))
        (e x) := by
    intro x
    rw [fourierMode_apply, fourierMode_apply, mul_mul_mul_comm, hpref,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp [g, e]
    rw [← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hintegrand]
  rw [hbox, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y : Fin d → ℝ ↦ ∏ k : Fin d, g k (y k)) (Set.pi Set.univ fun _ ↦ Set.Icc (-a) a),
    MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod g]
  simp_rw [g, integral_oneDim_fourierFactor ha, sub_eq_zero]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hmn
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Finite Fourier series truncation $\sum_{m \in \mathcal{M}} c_m \mathcal{F}_m(x)$ over a finite
multi-index set $\mathcal{M} \subseteq \mathbb{Z}^d$. -/
@[expose] noncomputable def fourierSeriesTrunc {d : ℕ} (a : ℝ) (𝓜 : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ m ∈ 𝓜, c m * fourierMode d a m x

/-- Function-level unfolding identity for `fourierSeriesTrunc`. -/
theorem fourierSeriesTrunc_def {d : ℕ} (a : ℝ) (𝓜 : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    fourierSeriesTrunc a 𝓜 c = fun x ↦ ∑ m ∈ 𝓜, c m * fourierMode d a m x := rfl

@[simp, grind =]
theorem fourierSeriesTrunc_apply {d : ℕ} (a : ℝ) (𝓜 : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierSeriesTrunc a 𝓜 c x = ∑ m ∈ 𝓜, c m * fourierMode d a m x := rfl

/-- Orthonormality recovers each Fourier coefficient $c_m$ of a finite Fourier series truncation
for $m \in \mathcal{M}$ when $a > 0$. -/
theorem integral_fourierSeriesTrunc_coeff {d : ℕ} {a : ℝ} {𝓜 : Finset (Fin d → ℤ)}
    {c : (Fin d → ℤ) → ℂ} {m : Fin d → ℤ} (ha : 0 < a) (hm : m ∈ 𝓜) :
    (∫ x in periodicBox d a, fourierSeriesTrunc a 𝓜 c x * fourierMode d a (-m) x) = c m := by
  classical
  have h_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      fourierSeriesTrunc a 𝓜 c x * fourierMode d a (-m) x =
        ∑ n ∈ 𝓜, c n * (fourierMode d a n x * fourierMode d a (-m) x) := fun x ↦ by
    rw [fourierSeriesTrunc_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [h_eq]
  have hbox_img : periodicBox d a =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' (Set.pi Set.univ fun _ ↦ Set.Icc (-a) a) := by
    ext x
    constructor
    · intro hx
      exact ⟨(EuclideanSpace.equiv (Fin d) ℝ) x, fun k _ ↦ hx k, by simp⟩
    · rintro ⟨y, hy, rfl⟩ k
      exact hy k (Set.mem_univ k)
  have hcomp : IsCompact (periodicBox d a) := by
    rw [hbox_img]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, integral_fourierMode_mul_neg ha, mul_ite, mul_one,
      mul_zero]
    simp [hm]
  · intro n _
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        c n * (fourierMode d a n x * fourierMode d a (-m) x)) :=
      continuous_const.mul ((contDiff_fourierMode (n := 0) d a n).continuous.mul
        (contDiff_fourierMode (n := 0) d a (-m)).continuous)
    exact hcont.continuousOn.integrableOn_compact hcomp

/-- Termwise action of the canonical Laplacian $\Delta$ on a finite Fourier series truncation
for $a > 0$. -/
theorem laplacian_fourierSeriesTrunc {d : ℕ} {a : ℝ} (ha : 0 < a)
    (𝓜 : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fourierSeriesTrunc a 𝓜 c) x =
      ∑ m ∈ 𝓜, (laplaceEigenvalue d a m : ℂ) * c m * fourierMode d a m x := by
  classical
  induction 𝓜 using Finset.induction with
  | empty =>
    change Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) x = 0
    simp
  | insert m₀ s hm₀ ih =>
    have hsplit : fourierSeriesTrunc a (insert m₀ s) c =
        c m₀ • fourierMode d a m₀ + fourierSeriesTrunc a s c := by
      ext y
      simp [fourierSeriesTrunc_apply, Finset.sum_insert hm₀]
    have hcd1 : ContDiffAt ℝ 2 (c m₀ • fourierMode d a m₀) x :=
      ((contDiff_fourierMode d a m₀).const_smul (c m₀)).contDiffAt
    have hcd2 : ContDiffAt ℝ 2 (fourierSeriesTrunc a s c) x := by
      have hcd_sum : ContDiff ℝ 2 (fun y ↦ ∑ m ∈ s, c m * fourierMode d a m y) :=
        ContDiff.sum fun m _ ↦ (contDiff_fourierMode d a m).const_smul (c m)
      exact hcd_sum.contDiffAt
    rw [hsplit, ContDiffAt.laplacian_add hcd1 hcd2,
      laplacian_smul (c m₀) (contDiff_fourierMode d a m₀).contDiffAt,
      laplacian_fourierMode ha, ih, Finset.sum_insert hm₀]
    simp only [smul_eq_mul]
    congr 1; ring

/-! ### 2. Subproblem `A` exact Fourier propagator and multiplier stability -/

/-- Exact Fourier-series solution propagator
$\sum_{m \in \mathcal{M}} \exp(a_{\mathrm{coeff}} (t - t_0) \alpha \lambda_m) c_m \mathcal{F}_m(x)$
for the Laplacian subproblem $v'(t) = a_{\mathrm{coeff}} \alpha \Delta v(t)$. -/
@[expose] noncomputable def subproblemAFourierSol (d : ℕ) (a : ℝ) (𝓜 : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (aCoeff : ℂ) (α t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ m ∈ 𝓜,
    Complex.exp (aCoeff * ((t - t₀ : ℝ) : ℂ) * (α : ℂ) * (laplaceEigenvalue d a m : ℂ)) *
      c m * fourierMode d a m x

/-- Unfolding identity for `subproblemAFourierSol`. -/
theorem subproblemAFourierSol_def (d : ℕ) (a : ℝ) (𝓜 : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (aCoeff : ℂ) (α t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    subproblemAFourierSol d a 𝓜 c aCoeff α t₀ t x =
      ∑ m ∈ 𝓜,
        Complex.exp (aCoeff * ((t - t₀ : ℝ) : ℂ) * (α : ℂ) * (laplaceEigenvalue d a m : ℂ)) *
          c m * fourierMode d a m x := rfl

/-- At the initial time $t = t_0$, `subproblemAFourierSol` reproduces the initial truncated
Fourier series `fourierSeriesTrunc a 𝓜 c`. -/
theorem subproblemAFourierSol_initial (d : ℕ) (a : ℝ) (𝓜 : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (aCoeff : ℂ) (α t₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    subproblemAFourierSol d a 𝓜 c aCoeff α t₀ t₀ x = fourierSeriesTrunc a 𝓜 c x := by
  simp [subproblemAFourierSol, fourierSeriesTrunc]

/-- The Fourier-series propagator `subproblemAFourierSol` satisfies the exact evolution equation
$\partial_t v(t, x) = a_{\mathrm{coeff}} \alpha (\Delta v(t, \cdot))(x)$ when $a > 0$. -/
theorem hasDerivAt_subproblemAFourierSol {d : ℕ} {a : ℝ} (ha : 0 < a)
    (𝓜 : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (aCoeff : ℂ) (α t₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ subproblemAFourierSol d a 𝓜 c aCoeff α t₀ s x)
      (aCoeff * (α : ℂ) *
        Δ (subproblemAFourierSol d a 𝓜 c aCoeff α t₀ t) x) t := by
  have h_as_trunc : subproblemAFourierSol d a 𝓜 c aCoeff α t₀ t =
      fourierSeriesTrunc a 𝓜 (fun m ↦
        Complex.exp (aCoeff * ((t - t₀ : ℝ) : ℂ) * (α : ℂ) * (laplaceEigenvalue d a m : ℂ)) *
          c m) := rfl
  rw [h_as_trunc, laplacian_fourierSeriesTrunc ha, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have h_sub : HasDerivAt (fun s : ℝ ↦ ((s - t₀ : ℝ) : ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).ofReal_comp
  have h_lin : HasDerivAt
      (fun s : ℝ ↦ aCoeff * ((s - t₀ : ℝ) : ℂ) * (α : ℂ) * (laplaceEigenvalue d a m : ℂ))
      (aCoeff * (α : ℂ) * (laplaceEigenvalue d a m : ℂ)) t := by
    have hmul := (h_sub.const_mul aCoeff).mul_const ((α : ℂ) * (laplaceEigenvalue d a m : ℂ))
    exact (hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)
  exact ((h_lin.cexp.mul_const (c m)).mul_const (fourierMode d a m x)).congr_deriv (by ring)

/-- In dimension $d > 0$ with $a, \alpha, h > 0$, the parabolic Fourier mode multipliers
$\exp(a_{\mathrm{coeff}} h \alpha \lambda_m)$ are contractive across all $m \in \mathbb{Z}^d$
if and only if $\mathrm{Re}(a_{\mathrm{coeff}}) \geq 0$. -/
theorem norm_parabolicMultiplier_le_one_iff {d : ℕ} {a α h : ℝ} {aCoeff : ℂ}
    (hd : 0 < d) (ha : 0 < a) (hα : 0 < α) (hh : 0 < h) :
    (∀ m : Fin d → ℤ,
      ‖Complex.exp (aCoeff * (h : ℂ) * (α : ℂ) * (laplaceEigenvalue d a m : ℂ))‖ ≤ 1) ↔
      0 ≤ aCoeff.re := by
  have hre : ∀ m : Fin d → ℤ,
      (aCoeff * (h : ℂ) * (α : ℂ) * (laplaceEigenvalue d a m : ℂ)).re =
        aCoeff.re * h * α * laplaceEigenvalue d a m := fun m ↦ by simp [Complex.mul_re]
  simp_rw [Complex.norm_exp, Real.exp_le_one_iff, hre]
  refine ⟨fun hbound ↦ ?_, fun hre_nonneg m ↦ ?_⟩
  · let m₀ : Fin d → ℤ := fun _ ↦ 1
    have hm₀_ne : m₀ ≠ 0 := fun hzero ↦ by
      have hk := congr_fun hzero ⟨0, hd⟩; norm_num [m₀] at hk
    have heig_neg : laplaceEigenvalue d a m₀ < 0 := laplaceEigenvalue_neg_of_ne_zero ha hm₀_ne
    have hprod_pos : 0 < h * α * (-laplaceEigenvalue d a m₀) :=
      mul_pos (mul_pos hh hα) (neg_pos.mpr heig_neg)
    exact nonneg_of_mul_nonneg_left (by linarith [hbound m₀]) hprod_pos
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hre_nonneg hh.le) hα.le) (laplaceEigenvalue_nonpos ha m)

/-- When $\mathrm{Re}(a_{\mathrm{coeff}}) < 0$ in dimension $d > 0$ with $a, \alpha, h > 0$,
the parabolic Fourier multipliers $\exp(a_{\mathrm{coeff}} h \alpha \lambda_m)$ are unbounded
above across $m \in \mathbb{Z}^d$. -/
theorem exists_lt_norm_parabolicMultiplier_of_re_neg {d : ℕ} {a α h : ℝ} {aCoeff : ℂ}
    (hd : 0 < d) (ha : 0 < a) (hα : 0 < α) (hh : 0 < h) (hneg : aCoeff.re < 0) (B : ℝ) :
    ∃ m : Fin d → ℤ,
      B < ‖Complex.exp (aCoeff * (h : ℂ) * (α : ℂ) * (laplaceEigenvalue d a m : ℂ))‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let c : ℝ := (-aCoeff.re) * h * α * Real.pi ^ 2 * (d : ℝ) / a ^ 2
  have hc_pos : 0 < c := by
    dsimp [c]; have : 0 < -aCoeff.re := neg_pos.mpr hneg; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (B / c))
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_gt_div : B / c < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨fun _ ↦ (N : ℤ), ?_⟩
  rw [Complex.norm_exp]
  have hre_eq :
      (aCoeff * (h : ℂ) * (α : ℂ) * (laplaceEigenvalue d a (fun _ ↦ (N : ℤ)) : ℂ)).re =
        c * (N : ℝ) ^ 2 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      laplaceEigenvalue_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Int.cast_natCast]
    dsimp [c]; ring
  rw [hre_eq]
  have hB_lt_cN : B < c * (N : ℝ) := (div_lt_iff₀' hc_pos).mp hN_gt_div
  have hcN_le : c * (N : ℝ) ≤ c * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hc_pos.le
  linarith [Real.add_one_le_exp (c * (N : ℝ) ^ 2)]

/-- For any real splitting coefficient ($\mathrm{Im}(a_{\mathrm{coeff}}) = 0$), the Schrödinger
kinetic Fourier multiplier $\exp(a_{\mathrm{coeff}} h (i / 2) \lambda_m)$ has unit modulus. -/
theorem norm_schrodingerMultiplier_eq_one {d : ℕ} (a h : ℝ) {aCoeff : ℂ}
    (ha_real : aCoeff.im = 0) (m : Fin d → ℤ) :
    ‖Complex.exp (aCoeff * (h : ℂ) * (Complex.I / 2) * (laplaceEigenvalue d a m : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (aCoeff * (h : ℂ) * (Complex.I / 2) * (laplaceEigenvalue d a m : ℂ)).re = 0 := by
    rw [show Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp [Complex.mul_re, Complex.mul_im, ha_real]
  rw [hre, Real.exp_zero]

/-! ### 3. Unifying PDE operator, harmonic Gaussians, and spectral benchmark matrices -/

/-- Unifying linear spatial operator
$(\mathcal{L}_{\alpha,\beta,V} U)(x) = \alpha \Delta U(x) + \beta V(x) U(x)$ encompassing linear
parabolic and linear Schrödinger equations on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def unifyingSpatialOp {d : ℕ} (α β : ℂ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  α * (Δ U x) + β * (V x : ℂ) * U x

/-- Unfolding identity for `unifyingSpatialOp`. -/
theorem unifyingSpatialOp_def {d : ℕ} (α β : ℂ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    unifyingSpatialOp α β V U x = α * (Δ U x) + β * (V x : ℂ) * U x := rfl

/-- Linear parabolic specialization $\alpha = 1/2$, $\beta = -1$ of `unifyingSpatialOp`. -/
theorem unifyingSpatialOp_parabolic {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    unifyingSpatialOp (1 / 2) (-1) V U x =
      (1 / 2 : ℂ) * (Δ U x) - (V x : ℂ) * U x := by
  rw [unifyingSpatialOp_def]; ring

/-- Linear Schrödinger specialization $\alpha = i/2$, $\beta = -i$ of `unifyingSpatialOp`. -/
theorem unifyingSpatialOp_schrodinger {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    unifyingSpatialOp (Complex.I / 2) (-Complex.I) V U x =
      (Complex.I / 2) * (Δ U x) - Complex.I * (V x : ℂ) * U x := by
  rw [unifyingSpatialOp_def]; ring

/-- Imaginary-time relation connecting the linear Schrödinger spatial operator at
$(\alpha, \beta) = (i/2, -i)$ to $i$ times the linear parabolic spatial operator at
$(\alpha, \beta) = (1/2, -1)$. -/
theorem unifyingSpatialOp_schrodinger_eq_I_mul_parabolic {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    unifyingSpatialOp (Complex.I / 2) (-Complex.I) V U x =
      Complex.I * unifyingSpatialOp (1 / 2) (-1) V U x := by
  rw [unifyingSpatialOp_def, unifyingSpatialOp_def]; ring

/-- Exact decaying Gaussian solution $U(t, x) = \exp(-t) \exp(-x^2 / 2)$ for the one-dimensional
parabolic harmonic oscillator $\partial_t U = \partial_x^2 U - x^2 U$. -/
@[expose] noncomputable def harmonicGaussianSol (t x : ℝ) : ℝ :=
  Real.exp (-t) * Real.exp (-(x ^ 2) / 2)

/-- Unfolding identity for `harmonicGaussianSol`. -/
theorem harmonicGaussianSol_def (t x : ℝ) :
    harmonicGaussianSol t x = Real.exp (-t) * Real.exp (-(x ^ 2) / 2) := rfl

/-- At $t = 0$, `harmonicGaussianSol` equals the Gaussian initial profile $\exp(-x^2 / 2)$. -/
@[simp, grind =]
theorem harmonicGaussianSol_zero (x : ℝ) :
    harmonicGaussianSol 0 x = Real.exp (-(x ^ 2) / 2) := by
  simp [harmonicGaussianSol]

/-- Second spatial derivative identity $\partial_x^2 U(t, x) = (x^2 - 1) U(t, x)$ for
`harmonicGaussianSol`. -/
theorem iteratedDeriv_two_harmonicGaussianSol (t x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ harmonicGaussianSol t y) x =
      (x ^ 2 - 1) * harmonicGaussianSol t x := by
  have hg_quad : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ -(z ^ 2) / 2) (-y) y := fun y ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact (hp.neg.div_const 2).congr_deriv (by ring)
  have hg1 : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ harmonicGaussianSol t z) (-y * harmonicGaussianSol t y) y :=
    fun y ↦ ((hg_quad y).exp.const_mul (Real.exp (-t))).congr_deriv
      (by rw [harmonicGaussianSol_def]; ring)
  have hg2 : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ -z * harmonicGaussianSol t z)
        ((y ^ 2 - 1) * harmonicGaussianSol t y) y := fun y ↦ by
    have hid : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
    exact ((hid.neg.mul (hg1 y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by dsimp)).congr_deriv (by dsimp; ring)
  exact iteratedDeriv_two_of_hasDerivAt hg1 hg2 x

/-- Canonical 1D Laplacian identity $(\Delta (U(t, \cdot)))(x) = (x^2 - 1) U(t, x)$ for
`harmonicGaussianSol`. -/
theorem laplacian_harmonicGaussianSol (t x : ℝ) :
    (Δ (harmonicGaussianSol t)) x = (x ^ 2 - 1) * harmonicGaussianSol t x := by
  rw [laplacian_eq_iteratedDeriv_real]
  exact iteratedDeriv_two_harmonicGaussianSol t x

/-- The Gaussian profile `harmonicGaussianSol` is an exact classical solution to the
one-dimensional parabolic harmonic-potential equation
$\partial_t U(t, x) = \Delta U(t, x) - x^2 U(t, x)$ ($\alpha = 1$, $\beta = -1$). -/
theorem hasDerivAt_harmonicGaussianSol (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ harmonicGaussianSol s x)
      ((Δ (harmonicGaussianSol t)) x - x ^ 2 * harmonicGaussianSol t x) t := by
  rw [laplacian_harmonicGaussianSol]
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  exact ((hid.neg.exp.mul_const (Real.exp (-(x ^ 2) / 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp [harmonicGaussianSol])).congr_deriv
    (by dsimp; rw [harmonicGaussianSol_def]; ring)

/-- Lifted to `EuclideanSpace ℝ (Fin 1)` and `ℂ`, `harmonicGaussianSol` satisfies the unifying
linear evolution equation $\partial_t U = \mathcal{L}_{1, -1, V} U$ with $V(y) = y_0^2$. -/
theorem hasDerivAt_harmonicGaussianSol_unifyingSpatialOp (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun s : ℝ ↦ (harmonicGaussianSol s (x 0) : ℂ))
      (unifyingSpatialOp 1 (-1) (fun y ↦ (y 0) ^ 2)
        (fun y ↦ (harmonicGaussianSol t (y 0) : ℂ)) x) t := by
  let l : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  have hl : ∀ y : EuclideanSpace ℝ (Fin 1), l y = y 0 := fun y ↦ by
    rw [← OrthonormalBasis.singleton_repr (l y) (0 : Fin 1)]
    exact congr_fun (congr_arg WithLp.ofLp
      ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.apply_symm_apply y)) 0
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (harmonicGaussianSol t (y 0) : ℂ)) =
      (Complex.ofRealCLM ∘ harmonicGaussianSol t) ∘ l := by
    ext y; simp [hl]
  have hcd : ContDiffAt ℝ 2 (harmonicGaussianSol t) (x 0) := by
    have h : ContDiff ℝ 2 (harmonicGaussianSol t) := by
      rw [show harmonicGaussianSol t = fun z ↦ Real.exp (-t) * Real.exp (-(z ^ 2) / 2) from rfl]
      fun_prop
    exact h.contDiffAt
  have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (harmonicGaussianSol t (y 0) : ℂ)) x =
      (((Δ (harmonicGaussianSol t)) (x 0) : ℝ) : ℂ) := by
    rw [hfun, congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l
      (Complex.ofRealCLM ∘ harmonicGaussianSol t)) x, Function.comp_apply, hl x,
      hcd.laplacian_CLM_comp_left]
    rfl
  rw [unifyingSpatialOp_def, hlap]
  refine (hasDerivAt_harmonicGaussianSol t (x 0)).ofReal_comp.congr_deriv ?_
  push_cast; ring

/-- Exact whole-line inverted-harmonic-oscillator evolution
$U(t, x) = (\sqrt{2} \cos(\pi / 4 - 2 t))^{-1/2} \exp(-\frac{1}{2} \tan(\pi / 4 - 2 t) x^2)$
for $\partial_t U = \Delta U + x^2 U$ with initial profile $U(0, x) = \exp(-x^2 / 2)$ on
$t \in (-\pi / 8, 3 \pi / 8)$. -/
@[expose] noncomputable def invertedHarmonicGaussianSol (t x : ℝ) : ℝ :=
  (Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * t)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * Real.tan (Real.pi / 4 - 2 * t) * x ^ 2)

/-- Unfolding identity for `invertedHarmonicGaussianSol`. -/
theorem invertedHarmonicGaussianSol_def (t x : ℝ) :
    invertedHarmonicGaussianSol t x =
      (Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * t)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * Real.tan (Real.pi / 4 - 2 * t) * x ^ 2) := rfl

/-- At $t = 0$, `invertedHarmonicGaussianSol` reproduces the Gaussian initial datum
$\exp(-x^2 / 2)$. -/
@[simp, grind =]
theorem invertedHarmonicGaussianSol_zero (x : ℝ) :
    invertedHarmonicGaussianSol 0 x = Real.exp (-(x ^ 2) / 2) := by
  rw [invertedHarmonicGaussianSol_def]
  have hangle : Real.pi / 4 - 2 * (0 : ℝ) = Real.pi / 4 := by ring
  rw [hangle, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have hbase : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self two_ne_zero]
  rw [hbase, Real.one_rpow, one_mul]
  congr 1; ring

private lemma laplacian_invertedHarmonicGaussianSol (t x : ℝ) :
    (Δ (invertedHarmonicGaussianSol t)) x =
      (Real.tan (Real.pi / 4 - 2 * t) ^ 2 * x ^ 2 - Real.tan (Real.pi / 4 - 2 * t)) *
        invertedHarmonicGaussianSol t x := by
  let A : ℝ := (Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * t)) ^ (-(1 / 2 : ℝ))
  let B : ℝ := Real.tan (Real.pi / 4 - 2 * t)
  have hq : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * B * z ^ 2) (-B * y) y := fun y ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact (hp.const_mul (-(1 / 2 : ℝ) * B)).congr_deriv (by ring)
  have hg1 : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ invertedHarmonicGaussianSol t z)
        (-B * y * invertedHarmonicGaussianSol t y) y :=
    fun y ↦ ((hq y).exp.const_mul A).congr_deriv (by rw [invertedHarmonicGaussianSol_def]; ring)
  have hg2 : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ -B * z * invertedHarmonicGaussianSol t z)
        ((B ^ 2 * y ^ 2 - B) * invertedHarmonicGaussianSol t y) y := fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ -B * z) (-B) y :=
      ((hasDerivAt_id y).const_mul (-B)).congr_deriv (by ring)
    exact (hlin.mul (hg1 y)).congr_deriv (by ring)
  rw [laplacian_eq_iteratedDeriv_real]
  exact iteratedDeriv_two_of_hasDerivAt hg1 hg2 x

private lemma hasDerivAt_invertedHarmonicGaussianSol {t : ℝ}
    (ht1 : -Real.pi / 8 < t) (ht2 : t < 3 * Real.pi / 8) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ invertedHarmonicGaussianSol s x)
      ((Δ (invertedHarmonicGaussianSol t)) x + x ^ 2 * invertedHarmonicGaussianSol t x) t := by
  let θ : ℝ := Real.pi / 4 - 2 * t
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hg_pos : 0 < Real.sqrt 2 * Real.cos θ := mul_pos hsqrt2_pos hcos_pos
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.pi / 4 - 2 * s) (-2) t :=
    (((hasDerivAt_id t).const_mul 2).const_sub (Real.pi / 4)).congr_deriv (by ring)
  have hcos_d : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi / 4 - 2 * s)) (2 * Real.sin θ) t := by
    have hcomp := (Real.hasDerivAt_cos (Real.pi / 4 - 2 * t)).comp t hθ
    exact hcomp.congr_deriv (by dsimp [θ]; ring)
  have hg : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * s))
      (2 * Real.sqrt 2 * Real.sin θ) t :=
    (hcos_d.const_mul (Real.sqrt 2)).congr_deriv (by ring)
  let A : ℝ := (Real.sqrt 2 * Real.cos θ) ^ (-(1 / 2 : ℝ))
  have hA : HasDerivAt
      (fun s : ℝ ↦ (Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * s)) ^ (-(1 / 2 : ℝ)))
      (-Real.tan θ * A) t := by
    refine ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hg_pos.ne')).comp t
      hg).congr_deriv ?_
    rw [Real.rpow_sub hg_pos, Real.rpow_one, Real.tan_eq_sin_div_cos]
    dsimp [A]
    field_simp [hsqrt2_pos.ne', hcos_pos.ne']
  have hB : HasDerivAt
      (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.tan (Real.pi / 4 - 2 * s) * x ^ 2)
      (x ^ 2 / Real.cos θ ^ 2) t :=
    ((((Real.hasDerivAt_tan hcos_pos.ne').comp t hθ).const_mul
      (-(1 / 2 : ℝ))).mul_const (x ^ 2)).congr_deriv (by ring)
  have htan_sq : 1 / Real.cos θ ^ 2 = 1 + Real.tan θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
      Real.cos_sq_add_sin_sq]
  rw [laplacian_invertedHarmonicGaussianSol]
  refine (hA.mul hB.exp).congr_deriv ?_
  dsimp [A, θ] at htan_sq ⊢
  rw [invertedHarmonicGaussianSol_def]
  have hcoeff : x ^ 2 / Real.cos (Real.pi / 4 - 2 * t) ^ 2 =
      (1 + Real.tan (Real.pi / 4 - 2 * t) ^ 2) * x ^ 2 := by
    rw [div_eq_mul_one_div, mul_comm, htan_sq]
  linarith [congrArg (· * ((Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * t)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * Real.tan (Real.pi / 4 - 2 * t) * x ^ 2))) hcoeff]

/-- For every $t \in (-\pi / 8, 3 \pi / 8)$, `invertedHarmonicGaussianSol` satisfies the literal
$\alpha = 1 = \beta$ evolution equation $\partial_t U = \mathcal{L}_{1, 1, V} U$ with
$V(y) = y_0^2$ on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasDerivAt_invertedHarmonicGaussianSol_unifyingSpatialOp {t : ℝ}
    (ht1 : -Real.pi / 8 < t) (ht2 : t < 3 * Real.pi / 8)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun s : ℝ ↦ (invertedHarmonicGaussianSol s (x 0) : ℂ))
      (unifyingSpatialOp 1 1 (fun y ↦ (y 0) ^ 2)
        (fun y ↦ (invertedHarmonicGaussianSol t (y 0) : ℂ)) x) t := by
  let l : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  have hl : ∀ y : EuclideanSpace ℝ (Fin 1), l y = y 0 := fun y ↦ by
    rw [← OrthonormalBasis.singleton_repr (l y) (0 : Fin 1)]
    exact congr_fun (congr_arg WithLp.ofLp
      ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.apply_symm_apply y)) 0
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (invertedHarmonicGaussianSol t (y 0) : ℂ)) =
      (Complex.ofRealCLM ∘ invertedHarmonicGaussianSol t) ∘ l := by
    ext y; simp [hl]
  have hcd : ContDiffAt ℝ 2 (invertedHarmonicGaussianSol t) (x 0) := by
    have h : ContDiff ℝ 2 (invertedHarmonicGaussianSol t) := by
      rw [show invertedHarmonicGaussianSol t = fun z ↦
        (Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * t)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * Real.tan (Real.pi / 4 - 2 * t) * z ^ 2) from rfl]
      fun_prop
    exact h.contDiffAt
  have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (invertedHarmonicGaussianSol t (y 0) : ℂ)) x =
      (((Δ (invertedHarmonicGaussianSol t)) (x 0) : ℝ) : ℂ) := by
    rw [hfun, congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l
      (Complex.ofRealCLM ∘ invertedHarmonicGaussianSol t)) x, Function.comp_apply, hl x,
      hcd.laplacian_CLM_comp_left]
    rfl
  rw [unifyingSpatialOp_def, hlap]
  refine (hasDerivAt_invertedHarmonicGaussianSol ht1 ht2 (x 0)).ofReal_comp.congr_deriv ?_
  push_cast; ring

/-- At $t = \pi / 4 \in (0, 1)$, `invertedHarmonicGaussianSol` equals the anti-Gaussian profile
$\exp(x^2 / 2)$ everywhere on $\mathbb{R}$. -/
theorem invertedHarmonicGaussianSol_pi_div_four (x : ℝ) :
    0 < Real.pi / 4 ∧ Real.pi / 4 < 1 ∧
      invertedHarmonicGaussianSol (Real.pi / 4) x = Real.exp (x ^ 2 / 2) := by
  refine ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_lt_four], ?_⟩
  rw [invertedHarmonicGaussianSol_def]
  have hangle : Real.pi / 4 - 2 * (Real.pi / 4) = -(Real.pi / 4) := by ring
  rw [hangle, Real.cos_neg, Real.cos_pi_div_four, Real.tan_neg, Real.tan_pi_div_four]
  have hbase : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self two_ne_zero]
  rw [hbase, Real.one_rpow, one_mul]; congr 1; ring

/-- At $t = \pi / 4 \in (0, 1)$, `invertedHarmonicGaussianSol` attains $\exp(50)$ at $x = 10$
and diverges to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_invertedHarmonicGaussianSol_pi_div_four_atTop :
    invertedHarmonicGaussianSol (Real.pi / 4) 10 = Real.exp 50 ∧
      Filter.Tendsto (invertedHarmonicGaussianSol (Real.pi / 4)) Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_⟩
  · rw [(invertedHarmonicGaussianSol_pi_div_four 10).2.2]; norm_num
  · have heq : invertedHarmonicGaussianSol (Real.pi / 4) = fun x : ℝ ↦ Real.exp (x ^ 2 / 2) :=
      funext fun x ↦ (invertedHarmonicGaussianSol_pi_div_four x).2.2
    rw [heq]
    exact Real.tendsto_exp_atTop.comp
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))

/-- Finite-time blowup of `invertedHarmonicGaussianSol` at $x = 0$ as $t \to (3 \pi / 8)^-$
with $3 \pi / 8 < 10$. -/
theorem tendsto_invertedHarmonicGaussianSol_blowup :
    3 * Real.pi / 8 < 10 ∧
      Filter.Tendsto (fun t : ℝ ↦ invertedHarmonicGaussianSol t 0)
        (nhdsWithin (3 * Real.pi / 8) (Set.Iio (3 * Real.pi / 8))) Filter.atTop := by
  refine ⟨by linarith [Real.pi_lt_four], ?_⟩
  have hfun : (fun t : ℝ ↦ invertedHarmonicGaussianSol t 0) =
      (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) ∘
        (fun t : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * t)) := by
    ext t; simp [invertedHarmonicGaussianSol_def]
  rw [hfun]
  refine (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * t)) := by
      fun_prop
    have hval : Real.sqrt 2 * Real.cos (Real.pi / 4 - 2 * (3 * Real.pi / 8)) = 0 := by
      rw [show Real.pi / 4 - 2 * (3 * Real.pi / 8) = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hcont.tendsto (3 * Real.pi / 8))
  · have hmem1 : Set.Iio (3 * Real.pi / 8) ∈
        nhdsWithin (3 * Real.pi / 8) (Set.Iio (3 * Real.pi / 8)) := self_mem_nhdsWithin
    have hmem2 : Set.Ioi (-Real.pi / 8) ∈
        nhdsWithin (3 * Real.pi / 8) (Set.Iio (3 * Real.pi / 8)) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [Real.pi_pos]))
    filter_upwards [hmem1, hmem2] with t ht_lt ht_gt
    exact mul_pos (Real.sqrt_pos.mpr zero_lt_two)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Set.mem_Iio.mp ht_lt],
        by linarith [Set.mem_Ioi.mp ht_gt]⟩)

/-! ### 4. Multidimensional Gaussian Initial States, Subproblem `B` Propagator, and Quartic Test -/

/-- Localized $d$-dimensional Gaussian-like initial profile
$U(x, t_0) = c_1 \exp(-c_2 \|x - c_3\|^2)$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def gaussianInitialState {d : ℕ} (c₁ : ℂ) (c₂ : ℝ)
    (c₃ x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  c₁ * Complex.exp (-(c₂ : ℂ) * ((‖x - c₃‖ ^ 2 : ℝ) : ℂ))

/-- Function-level unfolding identity for `gaussianInitialState`. -/
theorem gaussianInitialState_def {d : ℕ} (c₁ : ℂ) (c₂ : ℝ) (c₃ : EuclideanSpace ℝ (Fin d)) :
    gaussianInitialState c₁ c₂ c₃ = fun x ↦
      c₁ * Complex.exp (-(c₂ : ℂ) * ((‖x - c₃‖ ^ 2 : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem gaussianInitialState_apply {d : ℕ} (c₁ : ℂ) (c₂ : ℝ)
    (c₃ x : EuclideanSpace ℝ (Fin d)) :
    gaussianInitialState c₁ c₂ c₃ x =
      c₁ * Complex.exp (-(c₂ : ℂ) * ((‖x - c₃‖ ^ 2 : ℝ) : ℂ)) := rfl

/-- When centered at the origin ($c_3 = 0$), `gaussianInitialState` takes identical values at the
opposite periodic box endpoints $-a$ and $a$ along every coordinate axis $k$. -/
theorem gaussianInitialState_boundary_eq_of_zero {d : ℕ} (c₁ : ℂ) (c₂ a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    gaussianInitialState c₁ c₂ 0 (WithLp.toLp 2 (Function.update x.ofLp k (-a))) =
      gaussianInitialState c₁ c₂ 0 (WithLp.toLp 2 (Function.update x.ofLp k a)) := by
  simp only [gaussianInitialState_apply, sub_zero, EuclideanSpace.real_norm_sq_eq]
  congr 4
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Function.update_of_ne hjk]

/-- Pointwise multiplication propagator
$w(t, x) = \exp(b_{\mathrm{coeff}} (t - t_0) \beta V(x)) w_0(x)$ resolving the nonstiff potential
subproblem $\partial_t w(t, x) = b_{\mathrm{coeff}} \beta V(x) w(t, x)$. -/
@[expose] noncomputable def subproblemBPotentialSol {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d) → ℂ) (bCoeff β : ℂ) (t₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (bCoeff * ((t - t₀ : ℝ) : ℂ) * β * (V x : ℂ)) * w₀ x

/-- Unfolding identity for `subproblemBPotentialSol`. -/
theorem subproblemBPotentialSol_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d) → ℂ) (bCoeff β : ℂ) (t₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    subproblemBPotentialSol V w₀ bCoeff β t₀ t x =
      Complex.exp (bCoeff * ((t - t₀ : ℝ) : ℂ) * β * (V x : ℂ)) * w₀ x := rfl

/-- At the initial time $t = t_0$, `subproblemBPotentialSol` reproduces $w_0(x)$. -/
@[simp, grind =]
theorem subproblemBPotentialSol_initial {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d) → ℂ) (bCoeff β : ℂ) (t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    subproblemBPotentialSol V w₀ bCoeff β t₀ t₀ x = w₀ x := by
  simp [subproblemBPotentialSol]

/-- Pointwise time-derivative law $\partial_t w(t, x) = b_{\mathrm{coeff}} \beta V(x) w(t, x)$ for
`subproblemBPotentialSol`. -/
theorem hasDerivAt_subproblemBPotentialSol {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d) → ℂ) (bCoeff β : ℂ) (t₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ subproblemBPotentialSol V w₀ bCoeff β t₀ s x)
      (bCoeff * β * (V x : ℂ) * subproblemBPotentialSol V w₀ bCoeff β t₀ t x) t := by
  have h_sub : HasDerivAt (fun s : ℝ ↦ ((s - t₀ : ℝ) : ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).ofReal_comp
  have h_lin : HasDerivAt (fun s : ℝ ↦ bCoeff * ((s - t₀ : ℝ) : ℂ) * β * (V x : ℂ))
      (bCoeff * β * (V x : ℂ)) t :=
    (((h_sub.const_mul bCoeff).mul_const β).mul_const (V x : ℂ)).congr_deriv (by ring)
  exact (h_lin.cexp.mul_const (w₀ x)).congr_deriv (by rw [subproblemBPotentialSol_def]; ring)

/-- For the parabolic potential coupling $\beta = -1$, nonnegative potential value $V(x) \ge 0$,
step $h \ge 0$, and $\mathrm{Re}(b_{\mathrm{coeff}}) \ge 0$, the pointwise potential multiplier is
contractive: $\|\exp(b_{\mathrm{coeff}} h (-1) V(x))\| \le 1$. -/
theorem norm_subproblemBParabolicMultiplier_le_one {bCoeff : ℂ} {h Vx : ℝ}
    (hb : 0 ≤ bCoeff.re) (hh : 0 ≤ h) (hV : 0 ≤ Vx) :
    ‖Complex.exp (bCoeff * (h : ℂ) * (-1 : ℂ) * (Vx : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (bCoeff * (h : ℂ) * (-1 : ℂ) * (Vx : ℂ)).re = -(bCoeff.re * h * Vx) := by
    simp [Complex.mul_re]
  rw [hre]; exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hb hh) hV)

/-- For the Schrödinger potential coupling $\beta = -\mathrm{i}$ and any real stage weight
($\mathrm{Im}(b_{\mathrm{coeff}}) = 0$), the pointwise potential multiplier has unit modulus. -/
theorem norm_subproblemBSchrodingerMultiplier_eq_one {bCoeff : ℂ} (hb : bCoeff.im = 0)
    (h Vx : ℝ) :
    ‖Complex.exp (bCoeff * (h : ℂ) * (-Complex.I) * (Vx : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (bCoeff * (h : ℂ) * (-Complex.I) * (Vx : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, hb]
  rw [hre, Real.exp_zero]

/-- For the positive potential sign $\beta = +1$, quadratic potential $V(x) = x^2$, step $h > 0$,
and stage weight $\mathrm{Re}(b) > 0$, the subproblem `B` multiplier strictly amplifies every
nonzero point $x \ne 0$ and diverges to $+\infty$ as $x \to +\infty$. -/
theorem subproblemB_pos_beta_harmonic_gt_one_and_unbounded {b : ℂ} (hb : 0 < b.re)
    {h : ℝ} (hh : 0 < h) :
    (∀ x : ℝ, x ≠ 0 → 1 < ‖Complex.exp (b * (h : ℂ) * (1 : ℂ) * ((x ^ 2 : ℝ) : ℂ))‖) ∧
      Filter.Tendsto (fun x : ℝ ↦ ‖Complex.exp (b * (h : ℂ) * (1 : ℂ) * ((x ^ 2 : ℝ) : ℂ))‖)
        Filter.atTop Filter.atTop := by
  have hnorm : ∀ x : ℝ,
      ‖Complex.exp (b * (h : ℂ) * (1 : ℂ) * ((x ^ 2 : ℝ) : ℂ))‖ =
        Real.exp ((b.re * h) * x ^ 2) := fun x ↦ by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
    norm_cast
    simp
  simp_rw [hnorm]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · exact Real.one_lt_exp_iff.mpr (mul_pos (mul_pos hb hh) (sq_pos_of_ne_zero hx))
  · exact Real.tendsto_exp_atTop.comp
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (mul_pos hb hh))

/-- Quartic test potential $V(x) = \frac{1}{24} x^4$ for one-dimensional local and global error
benchmarks. -/
@[expose] noncomputable def quarticTestPotential (x : ℝ) : ℝ := (1 / 24 : ℝ) * x ^ 4

/-- Unfolding identity for `quarticTestPotential`. -/
theorem quarticTestPotential_def (x : ℝ) : quarticTestPotential x = (1 / 24 : ℝ) * x ^ 4 := rfl

/-- `quarticTestPotential` is non-negative everywhere on $\mathbb{R}$. -/
theorem quarticTestPotential_nonneg (x : ℝ) : 0 ≤ quarticTestPotential x := by
  rw [quarticTestPotential_def]; positivity

end Papers.arxiv_2401_04196

end
