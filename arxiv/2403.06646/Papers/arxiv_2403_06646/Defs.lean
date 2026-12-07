module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Unisolvence of random Kansa collocation by Thin-Plate Splines for the
   Poisson equation", arXiv:2403.06646 (v2), https://arxiv.org/abs/2403.06646v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Analysis.Analytic.Logarithmic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Definitions, Kansa Collocation System, and Random Sampling Measures for TPS-Kansa

This module provides the foundational definitions and structural lemmas for Thin-Plate Spline
(TPS) unsymmetric Kansa collocation on planar domains with real-analytic boundary:

1. **Thin-Plate Spline kernel and its Euclidean Laplacian**:
   - `tpsKernel`: the 2D Thin-Plate Spline radial kernel
     $\Phi_\nu(P, A) = \|P - A\|^{2\nu} \log \|P - A\|$ for $\nu \in \mathbb{N}$ ($\nu \ge 1$).
   - `tpsLaplacianKernel`: the radial Laplacian kernel
     $\Delta \Phi_\nu(P, A) = 4\nu \|P - A\|^{2(\nu - 1)}(\nu \log \|P - A\| + 1)$ for $P \neq A$
     and $0$ on the diagonal $P = A$.
   - Regularity, measurability, off-diagonal real-analyticity, global $C^2$ regularity for
     $\nu \ge 2$, and identification with the Euclidean Laplacian `Δ`.
2. **Kansa collocation ansatz and block matrix**:
   - `tpsAnsatz`: the TPS expansion
     $u_N(x) = \sum_j c_j \Phi_\nu(x, P_j) + \sum_k d_k \Phi_\nu(x, Q_k)$.
   - `kansaMatrix`: the $(n + m) \times (n + m)$ block collocation matrix for interior points
     $P_1, \dots, P_n$ and boundary points $Q_1, \dots, Q_m$.
   - Matrix-vector equivalence `kansaMatrix_mulVec_iff` and unique solvability
     `kansaCollocation_existsUnique_of_det_ne_zero` when $\det(K_N) \neq 0$ and $\nu \ge 2$.
3. **Domains with real-analytic boundary and probability measures**:
   - `AnalyticBoundaryDomain`: bounded connected open sets $\Omega \subset \mathbb{R}^2$ whose
     boundary $\partial \Omega = \gamma([a, b])$ is parametrized by a closed regular real-analytic
     curve $\gamma : [a, b] \to \mathbb{R}^2$.
   - Uniform interior probability measure `uniformDomainMeasure`, boundary arclength probability
     measure `arclengthMeasure`, absolute continuity with respect to restricted Lebesgue measures,
     and measurability of the singular configuration locus `singularConfigSet`.

## Main declarations

* `Papers.arxiv_2403_06646.tpsKernel`, `Papers.arxiv_2403_06646.tpsLaplacianKernel`,
  `Papers.arxiv_2403_06646.laplacian_tpsKernel_of_ne`,
  `Papers.arxiv_2403_06646.contDiff_tpsKernel_of_two_le`,
  `Papers.arxiv_2403_06646.laplacian_tpsKernel_eq`
* `Papers.arxiv_2403_06646.tpsAnsatz`, `Papers.arxiv_2403_06646.kansaMatrix`,
  `Papers.arxiv_2403_06646.kansaMatrix_mulVec_iff`,
  `Papers.arxiv_2403_06646.kansaCollocation_existsUnique_of_det_ne_zero`
* `Papers.arxiv_2403_06646.AnalyticBoundaryDomain`,
  `Papers.arxiv_2403_06646.AnalyticBoundaryDomain.uniformDomainMeasure`,
  `Papers.arxiv_2403_06646.AnalyticBoundaryDomain.arclength`,
  `Papers.arxiv_2403_06646.AnalyticBoundaryDomain.arclengthMeasure`,
  `Papers.arxiv_2403_06646.singularConfigSet`,
  `Papers.arxiv_2403_06646.measurableSet_singularConfigSet`

## Source correspondence

`main.tex` (`arXiv:2403.06646v2`, Section 1 & Section 2):
* Equations `\eqref{TPS}` and `\eqref{lapl}`: `tpsKernel`, `tpsLaplacianKernel`,
  `laplacian_tpsKernel_of_ne`, `laplacian_tpsKernel_eq`.
* Equations `\eqref{poisson_eq}`–`\eqref{Kansa-system}`: `AnalyticBoundaryDomain`, `tpsAnsatz`,
  `kansaMatrix`, `kansaMatrix_mulVec_iff`, `kansaCollocation_existsUnique_of_det_ne_zero`.
* Random point sampling setup (Section 2, Theorem 1 & Theorem 2): `uniformDomainMeasure`,
  `arclength`, `arclengthMeasure`, `singularConfigSet`, `measurableSet_singularConfigSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Laplacian Matrix

namespace Papers.arxiv_2403_06646

/-! ### 1. Thin-Plate Spline Kernel and Euclidean Laplacian -/

/-- The 2D Thin-Plate Spline (TPS) radial kernel of order $\nu$,
$\Phi_\nu(P, A) = \|P - A\|^{2\nu} \log \|P - A\|$. -/
noncomputable def tpsKernel (ν : ℕ) (P A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  RadialBasis.polyharmonicKernel (2 * ν) P A

/-- Definitional formula for `tpsKernel` in terms of `RadialBasis.polyharmonicKernel`. -/
theorem tpsKernel_def (ν : ℕ) (P A : EuclideanSpace ℝ (Fin 2)) :
    tpsKernel ν P A = RadialBasis.polyharmonicKernel (2 * ν) P A := rfl

/-- Explicit radial logarithmic formula for `tpsKernel`. -/
@[simp, grind =]
theorem tpsKernel_apply (ν : ℕ) (P A : EuclideanSpace ℝ (Fin 2)) :
    tpsKernel ν P A = ‖P - A‖ ^ (2 * ν) * Real.log ‖P - A‖ := by
  rw [tpsKernel_def, RadialBasis.polyharmonicKernel_def,
    RadialBasis.polyharmonicProfile_of_even (even_two_mul ν)]

/-- Symmetry of `tpsKernel` in its two arguments. -/
theorem tpsKernel_symm (ν : ℕ) (A B : EuclideanSpace ℝ (Fin 2)) :
    tpsKernel ν A B = tpsKernel ν B A :=
  RadialBasis.polyharmonicKernel_symm (2 * ν) A B

/-- Diagonal vanishing of `tpsKernel` for $\nu \ge 1$. -/
theorem tpsKernel_self {ν : ℕ} (hν : 1 ≤ ν) (A : EuclideanSpace ℝ (Fin 2)) :
    tpsKernel ν A A = 0 :=
  RadialBasis.polyharmonicKernel_self (by omega : 0 < 2 * ν) A

/-- Joint continuity of `tpsKernel ν` on $\mathbb{R}^2 \times \mathbb{R}^2$ for $\nu \ge 1$. -/
theorem continuous_tpsKernel {ν : ℕ} (hν : 1 ≤ ν) :
    Continuous (Function.uncurry (tpsKernel ν)) :=
  RadialBasis.continuous_polyharmonicKernel (by omega : 0 < 2 * ν)

/-- Off-center real-analyticity of $P \mapsto \Phi_\nu(P, A)$ on $\mathbb{R}^2 \setminus \{A\}$
for $\nu \ge 1$. -/
theorem analyticOnNhd_tpsKernel {ν : ℕ} (hν : 1 ≤ ν) (A : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun P ↦ tpsKernel ν P A) {P | P ≠ A} :=
  analyticOnNhd_polyharmonicKernel_even hν A

/-- The radial Laplacian kernel of the order-$\nu$ Thin-Plate Spline, equal to
$4\nu \|P - A\|^{2(\nu - 1)}(\nu \log \|P - A\| + 1)$ for $P \neq A$ and $0$ for $P = A$. -/
noncomputable def tpsLaplacianKernel (ν : ℕ) (P A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if P = A then 0
  else 4 * (ν : ℝ) * ‖P - A‖ ^ (2 * (ν - 1)) * ((ν : ℝ) * Real.log ‖P - A‖ + 1)

/-- Definitional formula for `tpsLaplacianKernel`. -/
theorem tpsLaplacianKernel_def (ν : ℕ) (P A : EuclideanSpace ℝ (Fin 2)) :
    tpsLaplacianKernel ν P A =
      if P = A then 0
      else 4 * (ν : ℝ) * ‖P - A‖ ^ (2 * (ν - 1)) * ((ν : ℝ) * Real.log ‖P - A‖ + 1) := rfl

/-- Diagonal vanishing of `tpsLaplacianKernel`. -/
@[simp, grind =]
theorem tpsLaplacianKernel_self (ν : ℕ) (A : EuclideanSpace ℝ (Fin 2)) :
    tpsLaplacianKernel ν A A = 0 := by
  simp [tpsLaplacianKernel_def]

/-- Off-diagonal evaluation of `tpsLaplacianKernel`. -/
theorem tpsLaplacianKernel_of_ne (ν : ℕ) {P A : EuclideanSpace ℝ (Fin 2)} (hPA : P ≠ A) :
    tpsLaplacianKernel ν P A =
      4 * (ν : ℝ) * ‖P - A‖ ^ (2 * (ν - 1)) * ((ν : ℝ) * Real.log ‖P - A‖ + 1) := by
  simp [tpsLaplacianKernel_def, hPA]

/-- Symmetry of `tpsLaplacianKernel` in its two arguments. -/
theorem tpsLaplacianKernel_symm (ν : ℕ) (A B : EuclideanSpace ℝ (Fin 2)) :
    tpsLaplacianKernel ν A B = tpsLaplacianKernel ν B A := by
  by_cases hAB : A = B
  · subst hAB; rfl
  · rw [tpsLaplacianKernel_of_ne ν hAB, tpsLaplacianKernel_of_ne ν (Ne.symm hAB), norm_sub_rev]

/-- Joint Borel measurability of `tpsLaplacianKernel ν` on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem measurable_tpsLaplacianKernel (ν : ℕ) :
    Measurable (Function.uncurry (tpsLaplacianKernel ν)) := by
  classical
  have hdiag : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.1 = p.2} := isClosed_diagonal.measurableSet
  have hoff : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      4 * (ν : ℝ) * ‖p.1 - p.2‖ ^ (2 * (ν - 1)) * ((ν : ℝ) * Real.log ‖p.1 - p.2‖ + 1)) := by
    fun_prop
  refine Measurable.ite hdiag measurable_const hoff

/-- Off-center real-analyticity of $P \mapsto \Delta \Phi_\nu(P, A)$ on
$\mathbb{R}^2 \setminus \{A\}$ for $\nu \ge 1$. -/
theorem analyticOnNhd_tpsLaplacianKernel {ν : ℕ} (hν : 1 ≤ ν) (A : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun P ↦ tpsLaplacianKernel ν P A) {P | P ≠ A} := by
  refine (analyticOnNhd_tpsLaplacian hν A).congr isOpen_ne fun P hPA ↦ ?_
  exact (tpsLaplacianKernel_of_ne ν hPA).symm

/-- Off-diagonal identity equating the Euclidean Laplacian of $z \mapsto \Phi_\nu(z, A)$ at
$P \neq A$ to `tpsLaplacianKernel ν P A` for $\nu \ge 1$. -/
theorem laplacian_tpsKernel_of_ne {ν : ℕ} (hν : 1 ≤ ν) {P A : EuclideanSpace ℝ (Fin 2)}
    (hPA : P ≠ A) :
    Δ (fun z ↦ tpsKernel ν z A) P = tpsLaplacianKernel ν P A := by
  let F : ℝ → ℝ := fun r ↦ r ^ (2 * ν) * Real.log r
  let F₁ : ℝ → ℝ := fun r ↦ (2 * ν : ℕ) * r ^ (2 * ν - 1) * Real.log r + r ^ (2 * ν - 1)
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ tpsKernel ν z A) =
      fun z ↦ (fun y : EuclideanSpace ℝ (Fin 2) ↦ F ‖y‖) (z + -A) := by
    ext z
    simp [F, sub_eq_add_neg]
  rw [hfun, congrFun (TauCeti.laplacian_comp_add_right
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ F ‖y‖) (-A)) P]
  have hx : P + -A ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hPA
  set r : ℝ := ‖P + -A‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hr0 : r ≠ 0 := hr.ne'
  have hF : ContDiffAt ℝ 2 F r :=
    (contDiffAt_id.pow (2 * ν)).mul (contDiffAt_id.log hr0)
  rw [hF.laplacian_comp_norm hx]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    simp
  have hd1 : ∀ t ≠ 0, HasDerivAt F (F₁ t) t := by
    intro t ht
    refine ((hasDerivAt_pow (2 * ν) t).mul (Real.hasDerivAt_log ht)).congr_deriv ?_
    dsimp only [F₁]
    have hexp : 2 * ν = (2 * ν - 1) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [ht]
    have hexp2 : 2 * ν - 1 + 1 - 1 = 2 * ν - 1 := by omega
    rw [hexp2]
    ring
  have hderiv1 : deriv F r = F₁ r := (hd1 r hr0).deriv
  have hev : deriv F =ᶠ[𝓝 r] F₁ := by
    filter_upwards [isOpen_ne.mem_nhds hr0] with t ht
    exact (hd1 t ht).deriv
  have hderiv2 : deriv (deriv F) r =
      (2 * ν : ℕ) * ((2 * ν - 1 : ℕ) : ℝ) * r ^ (2 * ν - 2) * Real.log r +
        (2 * ν : ℕ) * r ^ (2 * ν - 2) + ((2 * ν - 1 : ℕ) : ℝ) * r ^ (2 * ν - 2) := by
    rw [hev.deriv_eq]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * ν - 1))
        (((2 * ν - 1 : ℕ) : ℝ) * r ^ (2 * ν - 1 - 1)) r :=
      hasDerivAt_pow (2 * ν - 1) r
    have hterm1 : HasDerivAt (fun t : ℝ ↦ (2 * ν : ℕ) * t ^ (2 * ν - 1) * Real.log t)
        ((2 * ν : ℕ) * (((2 * ν - 1 : ℕ) : ℝ) * r ^ (2 * ν - 1 - 1)) * Real.log r +
          (2 * ν : ℕ) * r ^ (2 * ν - 1) * r⁻¹) r :=
      ((hpow.const_mul ((2 * ν : ℕ) : ℝ)).mul (Real.hasDerivAt_log hr0)).congr_deriv
        (by ring)
    rw [(hterm1.fun_add hpow).deriv]
    have hexp1 : 2 * ν - 1 - 1 = 2 * ν - 2 := by omega
    have hexp2 : 2 * ν - 1 = (2 * ν - 2) + 1 := by omega
    rw [hexp1, hexp2, pow_succ]
    field_simp [hr0]
  rw [hdim, hderiv1, hderiv2, tpsLaplacianKernel_of_ne ν hPA]
  have hr_eq : r = ‖P - A‖ := by simp [r, sub_eq_add_neg]
  rw [← hr_eq]
  have hcast1 : ((2 * ν : ℕ) : ℝ) = 2 * (ν : ℝ) := by push_cast; ring
  have hcast2 : ((2 * ν - 1 : ℕ) : ℝ) = 2 * (ν : ℝ) - 1 := by
    have hle : 1 ≤ 2 * ν := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hexp_pow : r ^ (2 * ν - 1) = r ^ (2 * (ν - 1)) * r := by
    have hexp : 2 * ν - 1 = 2 * (ν - 1) + 1 := by omega
    rw [hexp, pow_succ]
  have hexp_pow2 : 2 * ν - 2 = 2 * (ν - 1) := by omega
  dsimp only [F₁]
  rw [hexp_pow2, hexp_pow, hcast1, hcast2]
  field_simp [hr0]
  ring

private noncomputable def tpsRadial (ν : ℕ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖y‖ ^ (2 * ν) * Real.log ‖y‖

private noncomputable def tpsRadialFDeriv (ν : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (‖y‖ ^ (2 * (ν - 1)) * (2 * (ν : ℝ) * Real.log ‖y‖ + 1)) • innerSL ℝ y

private lemma hasFDerivAt_tpsRadial {ν : ℕ} (hν : 1 ≤ ν) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (tpsRadial ν) (tpsRadialFDeriv ν y) y := by
  by_cases hy : y = 0
  · subst hy
    have hd0 : tpsRadialFDeriv ν 0 = 0 := by simp [tpsRadialFDeriv]
    rw [hd0, hasFDerivAt_iff_tendsto]
    have hcongr : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖z - 0‖⁻¹ * ‖tpsRadial ν z - tpsRadial ν 0 - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (z - 0)‖) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦
          ‖z‖ ^ (2 * (ν - 1)) * |‖z‖ * Real.log ‖z‖| := by
      ext z
      simp only [sub_zero, zero_apply, norm_zero, Real.log_zero, mul_zero,
        Real.norm_eq_abs, tpsRadial]
      by_cases hz : ‖z‖ = 0
      · simp [hz]
      · have hexp : 2 * ν = 2 * (ν - 1) + 2 := by omega
        rw [hexp, pow_add, sq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg z) _),
          abs_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg z)),
          abs_mul, abs_of_nonneg (norm_nonneg z)]
        field_simp [hz]
    rw [hcongr]
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖z‖ ^ (2 * (ν - 1)) * |‖z‖ * Real.log ‖z‖|) :=
      (continuous_norm.pow _).mul (Real.continuous_mul_log.comp continuous_norm).abs
    simpa using hcont.tendsto 0
  · have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.pow ν
    have h2 := TauCeti.hasFDerivAt_log_norm_of_ne hy
    have hfun : tpsRadial ν =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2) ^ ν) * fun z ↦ Real.log ‖z‖ := by
      ext z
      simp [tpsRadial, ← pow_mul, mul_comm 2 ν]
    rw [hfun]
    refine (h1.mul h2).congr_fderiv ?_
    ext v
    have hn0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hexp : (‖y‖ ^ 2) ^ ν = ‖y‖ ^ (2 * (ν - 1)) * ‖y‖ ^ 2 := by
      have hν1 : ν = (ν - 1) + 1 := by omega
      conv_lhs => rw [hν1, pow_succ, ← pow_mul]
    have hexp2 : (‖y‖ ^ 2) ^ (ν - 1) = ‖y‖ ^ (2 * (ν - 1)) := by
      rw [← pow_mul]
    simp only [tpsRadialFDeriv, add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat]
    rw [hexp, hexp2]
    field_simp [hn0]
    ring

private lemma continuous_tpsRadialFDeriv {ν : ℕ} (hν : 1 ≤ ν) :
    Continuous (tpsRadialFDeriv ν) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hd0 : tpsRadialFDeriv ν 0 = 0 := by simp [tpsRadialFDeriv]
    rw [ContinuousAt, hd0, tendsto_zero_iff_norm_tendsto_zero]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      ‖z‖ ^ (2 * (ν - 1)) * (2 * (ν : ℝ) * |‖z‖ * Real.log ‖z‖| + ‖z‖)
    have hg_cont : Continuous g :=
      (continuous_norm.pow _).mul
        ((continuous_const.mul (Real.continuous_mul_log.comp continuous_norm).abs).add
          continuous_norm)
    have hg_lim : Tendsto g (𝓝 0) (𝓝 0) := by
      simpa [g] using hg_cont.tendsto 0
    refine squeeze_zero (fun z ↦ norm_nonneg _) (fun z ↦ ?_) hg_lim
    rw [tpsRadialFDeriv, norm_smul, Real.norm_eq_abs, innerSL_apply_norm,
      abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)]
    calc ‖z‖ ^ (2 * (ν - 1)) * |2 * (ν : ℝ) * Real.log ‖z‖ + 1| * ‖z‖
        = ‖z‖ ^ (2 * (ν - 1)) * (|2 * (ν : ℝ) * Real.log ‖z‖ + 1| * ‖z‖) := by ring
      _ ≤ ‖z‖ ^ (2 * (ν - 1)) * ((|2 * (ν : ℝ) * Real.log ‖z‖| + 1) * ‖z‖) := by
          gcongr
          simpa using abs_add_le (2 * (ν : ℝ) * Real.log ‖z‖) 1
      _ = g z := by
          dsimp only [g]
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (ν : ℝ))]
          have habs : |Real.log ‖z‖| * ‖z‖ = |‖z‖ * Real.log ‖z‖| := by
            rw [abs_mul, abs_of_nonneg (norm_nonneg z), mul_comm]
          linear_combination ‖z‖ ^ (2 * (ν - 1)) * (2 * (ν : ℝ)) * habs
  · have hlog : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖z‖) y :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hy)).comp continuous_norm.continuousAt
    have hcoeff : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖z‖ ^ (2 * (ν - 1)) * (2 * (ν : ℝ) * Real.log ‖z‖ + 1)) y :=
      (continuous_norm.pow _).continuousAt.mul
        ((continuousAt_const.mul hlog).add continuousAt_const)
    exact hcoeff.smul (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).continuous.continuousAt

private lemma contDiff_one_tpsRadial {ν : ℕ} (hν : 1 ≤ ν) :
    ContDiff ℝ 1 (tpsRadial ν) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_tpsRadial hν y).differentiableAt, ?_⟩
  rw [show fderiv ℝ (tpsRadial ν) = tpsRadialFDeriv ν from
    funext fun y ↦ (hasFDerivAt_tpsRadial hν y).fderiv]
  exact continuous_tpsRadialFDeriv hν

private lemma tpsRadialFDeriv_eq (ν : ℕ) :
    tpsRadialFDeriv ν = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (2 * (ν : ℝ) * tpsRadial (ν - 1) y + (‖y‖ ^ 2) ^ (ν - 1)) • innerSL ℝ y := by
  ext y v
  by_cases hy : y = 0
  · subst hy
    simp [tpsRadialFDeriv]
  · simp only [tpsRadialFDeriv, tpsRadial, smul_apply, smul_eq_mul]
    rw [← pow_mul, mul_comm 2 (ν - 1)]
    ring

private lemma contDiff_two_tpsRadial {ν : ℕ} (hν : 2 ≤ ν) :
    ContDiff ℝ 2 (tpsRadial ν) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_tpsRadial (by omega) y).differentiableAt,
    fun h ↦ by simp at h, ?_⟩
  rw [show fderiv ℝ (tpsRadial ν) = tpsRadialFDeriv ν from
    funext fun y ↦ (hasFDerivAt_tpsRadial (by omega) y).fderiv,
    tpsRadialFDeriv_eq ν]
  have h1 : ContDiff ℝ 1 (tpsRadial (ν - 1)) := contDiff_one_tpsRadial (by omega)
  have h2 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2) ^ (ν - 1)) :=
    ((contDiff_norm_sq ℝ).pow (ν - 1)).of_le le_top
  have h3 : ContDiff ℝ 1 (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (innerSL ℝ).contDiff.of_le le_top
  exact ((contDiff_const (c := 2 * (ν : ℝ)).mul h1).add h2).smul h3

/-- Global $C^2$ regularity of $z \mapsto \Phi_\nu(z, A)$ on $\mathbb{R}^2$ (including at the
center $A$) for $\nu \ge 2$. -/
theorem contDiff_tpsKernel_of_two_le {ν : ℕ} (hν : 2 ≤ ν) (A : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 2 (fun z ↦ tpsKernel ν z A) := by
  have hcomp : (fun z : EuclideanSpace ℝ (Fin 2) ↦ tpsKernel ν z A) =
      (tpsRadial ν) ∘ (fun z ↦ z - A) := by
    ext z
    simp [tpsRadial]
  rw [hcomp]
  exact (contDiff_two_tpsRadial hν).comp (contDiff_id.sub contDiff_const)

/-- Global identity equating the Euclidean Laplacian of $z \mapsto \Phi_\nu(z, A)$ at every
$P \in \mathbb{R}^2$ (including $P = A$) to `tpsLaplacianKernel ν P A` for $\nu \ge 2$. -/
theorem laplacian_tpsKernel_eq {ν : ℕ} (hν : 2 ≤ ν) (P A : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun z ↦ tpsKernel ν z A) P = tpsLaplacianKernel ν P A := by
  by_cases hPA : P = A
  · subst hPA
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ tpsKernel ν z P) =
        fun z ↦ tpsRadial ν (z + -P) := by
      ext z
      simp [tpsRadial, sub_eq_add_neg]
    rw [hfun, congrFun (TauCeti.laplacian_comp_add_right (tpsRadial ν) (-P)) P, add_neg_cancel,
      TauCeti.laplacian_eq_traceL, tpsLaplacianKernel_self]
    have hν1 : 1 ≤ ν := by omega
    have hν2 : 1 ≤ ν - 1 := by omega
    have hfd : fderiv ℝ (tpsRadial ν) = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 * (ν : ℝ) * tpsRadial (ν - 1) y + (‖y‖ ^ 2) ^ (ν - 1)) • innerSL ℝ y := by
      have hfd0 : fderiv ℝ (tpsRadial ν) = tpsRadialFDeriv ν :=
        funext fun y ↦ (hasFDerivAt_tpsRadial hν1 y).fderiv
      rw [hfd0, tpsRadialFDeriv_eq ν]
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      2 * (ν : ℝ) * tpsRadial (ν - 1) y + (‖y‖ ^ 2) ^ (ν - 1)
    have hφ_diff : DifferentiableAt ℝ φ 0 :=
      ((hasFDerivAt_tpsRadial hν2 0).differentiableAt.const_mul _).add
        (((contDiff_norm_sq ℝ).pow (ν - 1)).differentiable
          (by simp : (⊤ : WithTop ℕ∞) ≠ 0) 0)
    have hφ0 : φ 0 = 0 := by
      have hne1 : 2 * (ν - 1) ≠ 0 := by omega
      have hne2 : ν - 1 ≠ 0 := by omega
      simp [φ, tpsRadial, hne1, hne2]
    have hi_diff : DifferentiableAt ℝ (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
      (innerSL ℝ).differentiableAt
    have hi0 : (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 = 0 := by
      simp
    rw [hfd, fderiv_fun_smul hφ_diff hi_diff, hφ0, hi0]
    simp
  · exact laplacian_tpsKernel_of_ne (by omega) hPA

/-! ### 2. Kansa Collocation Ansatz and Block Matrix -/

/-- The Thin-Plate Spline Kansa collocation ansatz
$u_N(x) = \sum_{j=1}^n c_j \Phi_\nu(x, P_j) + \sum_{k=1}^m d_k \Phi_\nu(x, Q_k)$. -/
noncomputable def tpsAnsatz (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (c : Fin n → ℝ) (d : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ j : Fin n, c j * tpsKernel ν x (P j)) + (∑ k : Fin m, d k * tpsKernel ν x (Q k))

/-- Definitional formula for `tpsAnsatz`. -/
theorem tpsAnsatz_def (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (c : Fin n → ℝ) (d : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tpsAnsatz ν P Q c d x =
      (∑ j : Fin n, c j * tpsKernel ν x (P j)) +
        (∑ k : Fin m, d k * tpsKernel ν x (Q k)) := rfl

/-- The $(n + m) \times (n + m)$ unsymmetric Kansa collocation block matrix
$K_N(\{P_i\}, \{Q_h\})$ for the 2D Poisson Dirichlet problem. -/
noncomputable def kansaMatrix (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ tpsLaplacianKernel ν (P i) (P j))
    (Matrix.of fun i k ↦ tpsLaplacianKernel ν (P i) (Q k))
    (Matrix.of fun h j ↦ tpsKernel ν (Q h) (P j))
    (Matrix.of fun h k ↦ tpsKernel ν (Q h) (Q k))

/-- Definitional block formula for `kansaMatrix`. -/
theorem kansaMatrix_def (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2)) :
    kansaMatrix ν P Q =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ tpsLaplacianKernel ν (P i) (P j))
        (Matrix.of fun i k ↦ tpsLaplacianKernel ν (P i) (Q k))
        (Matrix.of fun h j ↦ tpsKernel ν (Q h) (P j))
        (Matrix.of fun h k ↦ tpsKernel ν (Q h) (Q k)) := rfl

/-- Top-left (interior-interior) block entry of `kansaMatrix`. -/
@[simp]
theorem kansaMatrix_inl_inl (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (i j : Fin n) :
    kansaMatrix ν P Q (Sum.inl i) (Sum.inl j) = tpsLaplacianKernel ν (P i) (P j) := rfl

/-- Top-right (interior-boundary) block entry of `kansaMatrix`. -/
@[simp]
theorem kansaMatrix_inl_inr (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (k : Fin m) :
    kansaMatrix ν P Q (Sum.inl i) (Sum.inr k) = tpsLaplacianKernel ν (P i) (Q k) := rfl

/-- Bottom-left (boundary-interior) block entry of `kansaMatrix`. -/
@[simp]
theorem kansaMatrix_inr_inl (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (h : Fin m) (j : Fin n) :
    kansaMatrix ν P Q (Sum.inr h) (Sum.inl j) = tpsKernel ν (Q h) (P j) := rfl

/-- Bottom-right (boundary-boundary) block entry of `kansaMatrix`. -/
@[simp]
theorem kansaMatrix_inr_inr (ν : ℕ) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (h k : Fin m) :
    kansaMatrix ν P Q (Sum.inr h) (Sum.inr k) = tpsKernel ν (Q h) (Q k) := rfl

private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Δ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 : ContDiffAt ℝ 2 (f i) x := hf i (Finset.mem_insert_self i s)
    have h2 : ContDiffAt ℝ 2 (fun y ↦ ∑ j ∈ s, f j y) x :=
      ContDiffAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.laplacian_add h2).trans
      (congrArg _ (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma laplacian_tpsAnsatz {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (c : Fin n → ℝ) (d : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (tpsAnsatz ν P Q c d) x =
      (∑ j : Fin n, c j * tpsLaplacianKernel ν x (P j)) +
        (∑ k : Fin m, d k * tpsLaplacianKernel ν x (Q k)) := by
  have hP : ∀ j : Fin n, ContDiffAt ℝ 2 (fun z ↦ c j * tpsKernel ν z (P j)) x :=
    fun j ↦ contDiffAt_const.mul (contDiff_tpsKernel_of_two_le hν (P j)).contDiffAt
  have hQ : ∀ k : Fin m, ContDiffAt ℝ 2 (fun z ↦ d k * tpsKernel ν z (Q k)) x :=
    fun k ↦ contDiffAt_const.mul (contDiff_tpsKernel_of_two_le hν (Q k)).contDiffAt
  have hsumP : ContDiffAt ℝ 2 (fun z ↦ ∑ j : Fin n, c j * tpsKernel ν z (P j)) x :=
    ContDiffAt.sum fun j _ ↦ hP j
  have hsumQ : ContDiffAt ℝ 2 (fun z ↦ ∑ k : Fin m, d k * tpsKernel ν z (Q k)) x :=
    ContDiffAt.sum fun k _ ↦ hQ k
  change Δ ((fun z ↦ ∑ j : Fin n, c j * tpsKernel ν z (P j)) +
      (fun z ↦ ∑ k : Fin m, d k * tpsKernel ν z (Q k))) x = _
  rw [hsumP.laplacian_add hsumQ, laplacian_finset_sum Finset.univ fun j _ ↦ hP j,
    laplacian_finset_sum Finset.univ fun k _ ↦ hQ k]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun z ↦ c j * tpsKernel ν z (P j)) = c j • (fun z ↦ tpsKernel ν z (P j)) from rfl,
      InnerProductSpace.laplacian_smul (c j) (contDiff_tpsKernel_of_two_le hν (P j)).contDiffAt,
      smul_eq_mul, laplacian_tpsKernel_eq hν x (P j)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun z ↦ d k * tpsKernel ν z (Q k)) = d k • (fun z ↦ tpsKernel ν z (Q k)) from rfl,
      InnerProductSpace.laplacian_smul (d k) (contDiff_tpsKernel_of_two_le hν (Q k)).contDiffAt,
      smul_eq_mul, laplacian_tpsKernel_eq hν x (Q k)]

/-- Equivalence between the pointwise Kansa collocation PDE/boundary equations and the block
matrix-vector equation `kansaMatrix ν P Q *ᵥ Sum.elim c d = Sum.elim f g` for $\nu \ge 2$. -/
theorem kansaMatrix_mulVec_iff {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q : Fin m → EuclideanSpace ℝ (Fin 2))
    (c : Fin n → ℝ) (d : Fin m → ℝ) (f : Fin n → ℝ) (g : Fin m → ℝ) :
    ((∀ i, Δ (tpsAnsatz ν P Q c d) (P i) = f i) ∧
      (∀ h, tpsAnsatz ν P Q c d (Q h) = g h)) ↔
      (kansaMatrix ν P Q) *ᵥ Sum.elim c d = Sum.elim f g := by
  rw [funext_iff, Sum.forall]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun h ↦ ?_)
  · rw [laplacian_tpsAnsatz hν]
    rw [show (kansaMatrix ν P Q *ᵥ Sum.elim c d) (Sum.inl i) =
        ∑ v : Fin n ⊕ Fin m, kansaMatrix ν P Q (Sum.inl i) v * Sum.elim c d v from rfl]
    rw [Fintype.sum_sum_type]
    simp only [kansaMatrix_inl_inl, kansaMatrix_inl_inr, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_comm (c _), mul_comm (d _)]
  · rw [tpsAnsatz_def]
    rw [show (kansaMatrix ν P Q *ᵥ Sum.elim c d) (Sum.inr h) =
        ∑ v : Fin n ⊕ Fin m, kansaMatrix ν P Q (Sum.inr h) v * Sum.elim c d v from rfl]
    rw [Fintype.sum_sum_type]
    simp only [kansaMatrix_inr_inl, kansaMatrix_inr_inr, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_comm (c _), mul_comm (d _)]

/-- Unique solvability of the Kansa collocation system whenever $\det(K_N) \neq 0$ and
$\nu \ge 2$. -/
theorem kansaCollocation_existsUnique_of_det_ne_zero {ν : ℕ} (hν : 2 ≤ ν) {n m : ℕ}
    {P : Fin n → EuclideanSpace ℝ (Fin 2)} {Q : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hdet : (kansaMatrix ν P Q).det ≠ 0) (f : Fin n → ℝ) (g : Fin m → ℝ) :
    ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
      (∀ i, Δ (tpsAnsatz ν P Q cd.1 cd.2) (P i) = f i) ∧
        (∀ h, tpsAnsatz ν P Q cd.1 cd.2 (Q h) = g h) := by
  let M := kansaMatrix ν P Q
  let w : Fin n ⊕ Fin m → ℝ := M⁻¹ *ᵥ Sum.elim f g
  refine ⟨(w ∘ Sum.inl, w ∘ Sum.inr), ?_, ?_⟩
  · dsimp only
    rw [kansaMatrix_mulVec_iff hν]
    have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet.isUnit
    rw [Sum.elim_comp_inl_inr]
    change M *ᵥ w = Sum.elim f g
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  · rintro ⟨c, d⟩ hcd
    dsimp only at hcd
    rw [kansaMatrix_mulVec_iff hν] at hcd
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet.isUnit
    have hvec : Sum.elim c d = w := by
      calc Sum.elim c d = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ Sum.elim c d :=
            (Matrix.one_mulVec _).symm
        _ = (M⁻¹ * M) *ᵥ Sum.elim c d := by rw [hinv]
        _ = M⁻¹ *ᵥ (M *ᵥ Sum.elim c d) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = w := by rw [hcd]
    ext x
    · exact congrFun hvec (Sum.inl x)
    · exact congrFun hvec (Sum.inr x)

/-! ### 3. Domains with Real-Analytic Boundary and Probability Measures -/

/-- A bounded connected open planar domain $\Omega \subset \mathbb{R}^2$ whose topological
boundary $\partial \Omega = \gamma([a, b])$ is parametrized by a closed regular real-analytic
curve $\gamma : [a, b] \to \mathbb{R}^2$. -/
@[ext]
structure AnalyticBoundaryDomain where
  /-- The open planar domain $\Omega \subset \mathbb{R}^2$. -/
  Ω : Set (EuclideanSpace ℝ (Fin 2))
  /-- Openness of $\Omega$. -/
  isOpen_Ω : IsOpen Ω
  /-- Connectedness (and nonemptiness) of $\Omega$. -/
  isConnected_Ω : IsConnected Ω
  /-- Boundedness of $\Omega$. -/
  isBounded_Ω : Bornology.IsBounded Ω
  /-- Left endpoint of the boundary parameter interval $[a, b]$. -/
  a : ℝ
  /-- Right endpoint of the boundary parameter interval $[a, b]$. -/
  b : ℝ
  /-- Strict ordering $a < b$ of the parameter interval endpoints. -/
  a_lt_b : a < b
  /-- Boundary parametrization curve $\gamma : \mathbb{R} \to \mathbb{R}^2$. -/
  γ : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Real-analyticity of $\gamma$ on a neighborhood of $[a, b]$. -/
  analyticOnNhd_γ : AnalyticOnNhd ℝ γ (Set.Icc a b)
  /-- Closure condition $\gamma(a) = \gamma(b)$. -/
  closed_γ : γ a = γ b
  /-- Regularity condition $\gamma'(t) \neq 0$ for all $t \in [a, b]$. -/
  regular_γ : ∀ t ∈ Set.Icc a b, deriv γ t ≠ 0
  /-- Identification of the topological frontier $\partial \Omega$ with $\gamma([a, b])$. -/
  frontier_Ω_eq : frontier Ω = γ '' Set.Icc a b

/-- Every interior point $P \in \Omega$ is distinct from every boundary point
$\gamma(t)$ ($t \in [a, b]$). -/
theorem AnalyticBoundaryDomain.ne_of_mem_Ω_of_mem_Icc (D : AnalyticBoundaryDomain)
    {P : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hP : P ∈ D.Ω) (ht : t ∈ Set.Icc D.a D.b) :
    P ≠ D.γ t := by
  rintro rfl
  have hmem : D.γ t ∈ frontier D.Ω := D.frontier_Ω_eq ▸ ⟨t, ht, rfl⟩
  rw [D.isOpen_Ω.frontier_eq] at hmem
  exact hmem.2 hP

/-- Strict positivity of the 2D Lebesgue volume of $D.\Omega$. -/
theorem AnalyticBoundaryDomain.volume_Ω_pos (D : AnalyticBoundaryDomain) :
    0 < MeasureTheory.volume D.Ω :=
  D.isOpen_Ω.measure_pos MeasureTheory.volume D.isConnected_Ω.nonempty

/-- Finiteness of the 2D Lebesgue volume of $D.\Omega$. -/
theorem AnalyticBoundaryDomain.volume_Ω_lt_top (D : AnalyticBoundaryDomain) :
    MeasureTheory.volume D.Ω < ⊤ :=
  D.isBounded_Ω.measure_lt_top

/-- Uniform probability measure on $D.\Omega$, obtained by normalizing the restricted 2D Lebesgue
measure by $\mathrm{vol}(D.\Omega)^{-1}$. -/
noncomputable def AnalyticBoundaryDomain.uniformDomainMeasure (D : AnalyticBoundaryDomain) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
  (MeasureTheory.volume D.Ω)⁻¹ • MeasureTheory.volume.restrict D.Ω

/-- Probability measure instance for `D.uniformDomainMeasure`. -/
instance (D : AnalyticBoundaryDomain) :
    MeasureTheory.IsProbabilityMeasure D.uniformDomainMeasure where
  measure_univ := by
    rw [AnalyticBoundaryDomain.uniformDomainMeasure, smul_apply,
      MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel D.volume_Ω_pos.ne' D.volume_Ω_lt_top.ne

/-- Absolute continuity of `D.uniformDomainMeasure` with respect to the restricted 2D Lebesgue
measure on $D.\Omega$. -/
theorem AnalyticBoundaryDomain.uniformDomainMeasure_absolutelyContinuous
    (D : AnalyticBoundaryDomain) :
    D.uniformDomainMeasure ≪ MeasureTheory.volume.restrict D.Ω :=
  MeasureTheory.Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [AnalyticBoundaryDomain.uniformDomainMeasure, smul_apply, hs, smul_zero]

/-- Total arclength $L = \int_a^b \|\gamma'(t)\|_2 \, dt$ of the boundary curve $D.\gamma$. -/
noncomputable def AnalyticBoundaryDomain.arclength (D : AnalyticBoundaryDomain) : ℝ :=
  ∫ t in D.a..D.b, ‖deriv D.γ t‖

private lemma continuousOn_norm_deriv_γ (D : AnalyticBoundaryDomain) :
    ContinuousOn (fun t ↦ ‖deriv D.γ t‖) (Set.Icc D.a D.b) :=
  D.analyticOnNhd_γ.deriv.continuousOn.norm

/-- Strict positivity of the total boundary arclength $D.\mathrm{arclength}$. -/
theorem AnalyticBoundaryDomain.arclength_pos (D : AnalyticBoundaryDomain) :
    0 < D.arclength := by
  refine intervalIntegral.integral_pos D.a_lt_b (continuousOn_norm_deriv_γ D)
    (fun t _ ↦ norm_nonneg _) ⟨D.a, Set.left_mem_Icc.mpr D.a_lt_b.le, ?_⟩
  exact norm_pos_iff.mpr (D.regular_γ D.a (Set.left_mem_Icc.mpr D.a_lt_b.le))

/-- Probability measure on $\mathbb{R}$ supported on $(a, b)$ with arclength density
$t \mapsto \|\gamma'(t)\|_2 / L$. -/
noncomputable def AnalyticBoundaryDomain.arclengthMeasure (D : AnalyticBoundaryDomain) :
    MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)).withDensity
    (fun t ↦ ENNReal.ofReal (‖deriv D.γ t‖ / D.arclength))

/-- Probability measure instance for `D.arclengthMeasure`. -/
instance (D : AnalyticBoundaryDomain) :
    MeasureTheory.IsProbabilityMeasure D.arclengthMeasure where
  measure_univ := by
    rw [AnalyticBoundaryDomain.arclengthMeasure,
      MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      MeasureTheory.Measure.restrict_univ]
    have hcont : ContinuousOn (fun t ↦ ‖deriv D.γ t‖ / D.arclength) (Set.Icc D.a D.b) :=
      (continuousOn_norm_deriv_γ D).div_const D.arclength
    have hint : IntegrableOn (fun t ↦ ‖deriv D.γ t‖ / D.arclength) (Set.Ioo D.a D.b) :=
      hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnonneg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo D.a D.b)),
        0 ≤ ‖deriv D.γ t‖ / D.arclength :=
      ae_of_all _ fun t ↦ div_nonneg (norm_nonneg _) D.arclength_pos.le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le D.a_lt_b.le,
      intervalIntegral.integral_div, ← AnalyticBoundaryDomain.arclength,
      div_self D.arclength_pos.ne', ENNReal.ofReal_one]

/-- Absolute continuity of `D.arclengthMeasure` with respect to the restricted 1D Lebesgue measure
on $(a, b)$. -/
theorem AnalyticBoundaryDomain.arclengthMeasure_absolutelyContinuous
    (D : AnalyticBoundaryDomain) :
    D.arclengthMeasure ≪ MeasureTheory.volume.restrict (Set.Ioo D.a D.b) :=
  MeasureTheory.withDensity_absolutelyContinuous _ _

/-- The set of interior-boundary node configurations
$(\{P_i\}_{i=1}^n, \{t_h\}_{h=1}^m) \in \Omega^n \times (a, b)^m$ at which the Kansa
collocation matrix $K_N(\{P_i\}, \{\gamma(t_h)\})$ is singular. -/
def singularConfigSet (D : AnalyticBoundaryDomain) (ν n m : ℕ) :
    Set ((Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ)) :=
  {pt | (∀ i, pt.1 i ∈ D.Ω) ∧ (∀ h, pt.2 h ∈ Set.Ioo D.a D.b) ∧
    (kansaMatrix ν pt.1 (fun h ↦ D.γ (pt.2 h))).det = 0}

/-- Borel measurability of the singular configuration locus `singularConfigSet D ν n m`. -/
theorem measurableSet_singularConfigSet (D : AnalyticBoundaryDomain) (ν n m : ℕ) :
    MeasurableSet (singularConfigSet D ν n m) := by
  classical
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := Set.piecewise (Set.Icc D.a D.b) D.γ 0
  have hγ₀_meas : Measurable γ₀ :=
    D.analyticOnNhd_γ.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hS1 : MeasurableSet
      {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | ∀ i, pt.1 i ∈ D.Ω} := by
    rw [show {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | ∀ i, pt.1 i ∈ D.Ω} =
        ⋂ i : Fin n, (fun pt ↦ pt.1 i) ⁻¹' D.Ω by ext pt; simp]
    exact MeasurableSet.iInter fun i ↦
      D.isOpen_Ω.measurableSet.preimage ((measurable_pi_apply i).comp measurable_fst)
  have hS2 : MeasurableSet
      {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | ∀ h, pt.2 h ∈ Set.Ioo D.a D.b} := by
    rw [show {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) |
        ∀ h, pt.2 h ∈ Set.Ioo D.a D.b} =
        ⋂ h : Fin m, (fun pt ↦ pt.2 h) ⁻¹' Set.Ioo D.a D.b by ext pt; simp]
    exact MeasurableSet.iInter fun h ↦
      measurableSet_Ioo.preimage ((measurable_pi_apply h).comp measurable_snd)
  have htpsLap_meas : ∀ (f₁ f₂ : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) →
      EuclideanSpace ℝ (Fin 2)), Measurable f₁ → Measurable f₂ →
      Measurable (fun pt ↦ tpsLaplacianKernel ν (f₁ pt) (f₂ pt)) :=
    fun f₁ f₂ hf₁ hf₂ ↦ (measurable_tpsLaplacianKernel ν).comp (hf₁.prodMk hf₂)
  have htps_meas : ∀ (f₁ f₂ : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) →
      EuclideanSpace ℝ (Fin 2)), Measurable f₁ → Measurable f₂ →
      Measurable (fun pt ↦ tpsKernel ν (f₁ pt) (f₂ pt)) := by
    intro f₁ f₂ hf₁ hf₂
    have hfun : (fun pt ↦ tpsKernel ν (f₁ pt) (f₂ pt)) =
        fun pt ↦ ‖f₁ pt - f₂ pt‖ ^ (2 * ν) * Real.log ‖f₁ pt - f₂ pt‖ := by
      ext pt
      exact tpsKernel_apply ν (f₁ pt) (f₂ pt)
    rw [hfun]
    fun_prop
  have hentry : ∀ u v : Fin n ⊕ Fin m,
      Measurable (fun pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) ↦
        kansaMatrix ν pt.1 (fun h ↦ γ₀ (pt.2 h)) u v) := by
    intro u v
    rcases u with i | h <;> rcases v with j | k
    · simp only [kansaMatrix_inl_inl]
      exact htpsLap_meas _ _ ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_fst)
    · simp only [kansaMatrix_inl_inr]
      exact htpsLap_meas _ _ ((measurable_pi_apply i).comp measurable_fst)
        (hγ₀_meas.comp ((measurable_pi_apply k).comp measurable_snd))
    · simp only [kansaMatrix_inr_inl]
      exact htps_meas _ _ (hγ₀_meas.comp ((measurable_pi_apply h).comp measurable_snd))
        ((measurable_pi_apply j).comp measurable_fst)
    · simp only [kansaMatrix_inr_inr]
      exact htps_meas _ _ (hγ₀_meas.comp ((measurable_pi_apply h).comp measurable_snd))
        (hγ₀_meas.comp ((measurable_pi_apply k).comp measurable_snd))
  have hdet_meas : Measurable
      (fun pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) ↦
        (kansaMatrix ν pt.1 (fun h ↦ γ₀ (pt.2 h))).det) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.const_smul ?_ _
    exact Finset.measurable_prod Finset.univ fun u _ ↦ hentry (σ u) u
  have hS3 : MeasurableSet
      {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) |
        (kansaMatrix ν pt.1 (fun h ↦ γ₀ (pt.2 h))).det = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage hdet_meas
  have heq : singularConfigSet D ν n m =
      {pt | ∀ i, pt.1 i ∈ D.Ω} ∩
      ({pt | ∀ h, pt.2 h ∈ Set.Ioo D.a D.b} ∩
       {pt | (kansaMatrix ν pt.1 (fun h ↦ γ₀ (pt.2 h))).det = 0}) := by
    ext pt
    simp only [singularConfigSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
    · have hγeq : (fun h ↦ γ₀ (pt.2 h)) = (fun h ↦ D.γ (pt.2 h)) :=
        funext fun h ↦ Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (h2 h))
      rwa [hγeq]
    · have hγeq : (fun h ↦ γ₀ (pt.2 h)) = (fun h ↦ D.γ (pt.2 h)) :=
        funext fun h ↦ Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (h2 h))
      rwa [← hγeq]
  rw [heq]
  exact hS1.inter (hS2.inter hS3)

end Papers.arxiv_2403_06646
