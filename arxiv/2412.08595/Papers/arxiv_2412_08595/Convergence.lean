module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesung R. Park, Jaewook J. Suh, Youngjoon
   Hong, Ernest K. Ryu, "Numerical Analysis of HiPPO-LegS ODE for Deep State Space Models",
   arXiv:2412.08595 (v2, 2025-06-09), https://arxiv.org/abs/2412.08595v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2412_08595.Discretization
public import Papers.arxiv_2412_08595.RiemannQuadrature
public import Papers.arxiv_2412_08595.WellPosed

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# HiPPO-LegS Discretization Convergence, Rates, and Sharpness

Establishes the convergence and convergence-rate theory (Sections 4.3 and 5 of `arXiv:2412.08595v2`)
for all five numerical discretizations of the HiPPO-LegS ODE under standard Lean axioms:

1. **Uniform polynomial limit and differential equation**: uniform convergence on $[0, 1]$ of
   `legsInterpCompPoly` to `legsSpectralPolyVec`, together with the ODE
   $x F'(x) = (A - I) F(x)$.
2. **Convergence for Riemann integrable inputs**: `IsConvergentLegSMethod` holds for every
   Riemann integrable $f : [0, T] \to \mathbb{R}$, dimension $N \ge 1$, and discretization scheme
   `m : LegSMethod`, initialized at $c^0 = f(0) e_1$ (and agreeing with any `IsLegSSolution` when
   $f$ has a right Lebesgue point at $0$).
3. **Convergence rates**: $O(1/n)$ convergence order for all five methods when $f$ has bounded
   variation on $[0, T]$, and $O(1/n^2)$ convergence order for the bilinear method when
   $f \in C^2([0, T])$.
4. **Sharpness and matrix-singularity witnesses**: $\Omega(1/n)$ lower bounds on $f(t) = t^2$
   for forward Euler, backward Euler, approximate bilinear, and zero-order hold; $\Omega(1/n^2)$
   lower bound on $f(t) = t^3$ for bilinear; non-invertibility witnesses for the prefix products
   $Q_n$ ($n \ge 2$) and $\tilde{Q}_n$ ($n \ge 1$) when $N \ge 2$; and concrete $N = 2$
   intended-domain examples ($f(t) = \sqrt{t}$ and $f(t) = 1 + t^3$).

## Main declarations

* `Papers.arxiv_2412_08595.tendstoUniformlyOn_legsInterpCompPoly`,
  `Papers.arxiv_2412_08595.smul_deriv_legsSpectralPolyVec`,
  `Papers.arxiv_2412_08595.tendsto_legsMethodIterate_quadrature`.
* `Papers.arxiv_2412_08595.tendsto_legsMethodIterate_of_isRiemannIntegrableOn`,
  `Papers.arxiv_2412_08595.isConvergentLegSMethod_of_isRiemannIntegrableOn`,
  `Papers.arxiv_2412_08595.isConvergentLegSMethod_of_isLegSSolution`.
* `Papers.arxiv_2412_08595.hasLegSConvergenceOrder_one_of_boundedVariationOn`,
  `Papers.arxiv_2412_08595.hasLegSConvergenceOrder_one_of_isLegSSolution`,
  `Papers.arxiv_2412_08595.hasLegSConvergenceOrder_two_bilinear_of_contDiffOn`,
  `Papers.arxiv_2412_08595.hasLegSConvergenceOrder_two_bilinear_of_isLegSSolution`.
* `Papers.arxiv_2412_08595.abs_one_div_le_legsMethodGlobalError_sq`,
  `Papers.arxiv_2412_08595.isBigO_one_div_legsMethodGlobalError_sq`,
  `Papers.arxiv_2412_08595.abs_one_div_sq_le_legsMethodGlobalError_bilinear_cube`,
  `Papers.arxiv_2412_08595.isBigO_one_div_sq_legsMethodGlobalError_bilinear_cube`.
* `Papers.arxiv_2412_08595.not_isUnit_legsForwardEulerPrefix`,
  `Papers.arxiv_2412_08595.not_isUnit_legsBilinearPrefix`,
  `Papers.arxiv_2412_08595.hasLegSConvergenceOrder_one_sqrt_two_dim`,
  `Papers.arxiv_2412_08595.hasLegSConvergenceOrder_two_bilinear_one_add_cube_two_dim`.

## Source correspondence

`template.tex` (`arXiv:2412.08595v2`):
* Section 4.3 (`\label{cor:conv_to_quad}` instantiation):
  `tendsto_legsMethodIterate_quadrature`.
* Section 4.3:
  `tendstoUniformlyOn_legsInterpCompPoly`, `smul_deriv_legsSpectralPolyVec`,
  `tendsto_legsMethodIterate_of_isRiemannIntegrableOn`,
  `isConvergentLegSMethod_of_isRiemannIntegrableOn`, `isConvergentLegSMethod_of_isLegSSolution`.
* Section 5:
  `hasLegSConvergenceOrder_one_of_boundedVariationOn`,
  `hasLegSConvergenceOrder_one_of_isLegSSolution`,
  `hasLegSConvergenceOrder_two_bilinear_of_contDiffOn`,
  `hasLegSConvergenceOrder_two_bilinear_of_isLegSSolution`.
* Section 5 sharpness remark (`lines 1972-1976`):
  `abs_one_div_le_legsMethodGlobalError_sq`, `isBigO_one_div_legsMethodGlobalError_sq`,
  `abs_one_div_sq_le_legsMethodGlobalError_bilinear_cube`,
  `isBigO_one_div_sq_legsMethodGlobalError_bilinear_cube`.
* Section 4.2 (`\label{lem:numsol_linear}` proof invertibility claim, `line 1192`):
  `not_isUnit_legsForwardEulerPrefix`, `not_isUnit_legsBilinearPrefix`.

## Formalization Notes

In `arXiv:2412.08595v2`, Section 4.2 (`template.tex:1192`), the proof of `\label{lem:numsol_linear}`
states that all prefix products $Q_n = \prod_{j=1}^{n-1}(I - \frac{1}{j+1}A)$ and
$\tilde{Q}_n = \prod_{j=1}^n(I - \frac{1}{2j}A)$ are invertible; for every $N \ge 2$, both $Q_n$
($n \ge 2$) and $\tilde{Q}_n$ ($n \ge 1$) are singular (`not_isUnit_legsForwardEulerPrefix`,
`not_isUnit_legsBilinearPrefix`), because the factor $I - \frac{1}{2}A$ has eigenvalue
$1 - \frac{2}{2} = 0$. Lemma `\label{lem:numsol_linear}` itself remains valid without matrix
inversion (`legsMethodIterate_eq_quadrature`).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped BigOperators Interval NNReal Topology

namespace Papers.arxiv_2412_08595

/-! ### 1. Uniform Convergence of `legsInterpCompPoly` and ODE for `F` -/

section UniformPolyAndODE

/-- Uniform convergence on `[0, 1]` of the fixed-degree interpolating component polynomials
`legsInterpCompPoly N m n j` toward `fun x ↦ legsSpectralPolyVec N x j`. -/
theorem tendstoUniformlyOn_legsInterpCompPoly (N : ℕ) [NeZero N] (m : LegSMethod) (j : Fin N) :
    TendstoUniformlyOn (fun n x ↦ (legsInterpCompPoly N m n j).eval x)
      (fun x ↦ legsSpectralPolyVec N x j) Filter.atTop (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, _, h⟩ := tendstoUniformlyOn_Icc_of_natDegree_le_of_tendsto
    (fun n ↦ natDegree_legsInterpCompPoly_le N m n j)
    (fun _ hx ↦ tendsto_eval_legsInterpCompPoly N m j hx)
  exact h

/-- Differential equation $x F'(x) = (A - I) F(x)$ satisfied by the spectral generating vector
$F(x) = V \mathrm{diag}(1, 2x, \dots, N x^{N-1}) V^{-1} e_1$. -/
theorem smul_deriv_legsSpectralPolyVec (N : ℕ) [NeZero N] (x : ℝ) :
    x • deriv (legsSpectralPolyVec N) x =
      Matrix.toEuclideanLin (legsMatrixA N - 1) (legsSpectralPolyVec N x) := by
  let e : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap
  have hhas : HasDerivAt (legsSpectralPolyVec N)
      (WithLp.toLp 2 fun j : Fin N ↦
        Real.sqrt (2 * (j.1 : ℝ) + 1) * (Polynomial.derivative (legsShiftedLegendre j.1)).eval x)
      x := by
    have hfun : legsSpectralPolyVec N = fun t : ℝ ↦
        e (fun j : Fin N ↦ Real.sqrt (2 * (j.1 : ℝ) + 1) * (legsShiftedLegendre j.1).eval t) := by
      ext t j
      exact legsSpectralPolyVec_apply N t j
    rw [hfun]
    refine e.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.mpr fun j ↦ ?_)
    exact ((legsShiftedLegendre j.1).hasDerivAt x).const_mul _
  rw [hhas.deriv]
  ext j
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct]
  have hmul_deriv :
      x * (Real.sqrt (2 * (j.1 : ℝ) + 1) *
          (Polynomial.derivative (legsShiftedLegendre j.1)).eval x) =
        (j.1 : ℝ) * legsSpectralPolyVec N x j +
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k < j),
            Real.sqrt (2 * (j.1 : ℝ) + 1) * Real.sqrt (2 * (k.1 : ℝ) + 1) *
              legsSpectralPolyVec N x k := by
    rw [show x * (Real.sqrt (2 * (j.1 : ℝ) + 1) *
          (Polynomial.derivative (legsShiftedLegendre j.1)).eval x) =
        Real.sqrt (2 * (j.1 : ℝ) + 1) *
          (x * (Polynomial.derivative (legsShiftedLegendre j.1)).eval x) by ring,
      mul_deriv_eval_legsShiftedLegendre, mul_add, legsSpectralPolyVec_apply,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) ?_
    have hsum_fin : ∑ k ∈ Finset.range j.1,
        Real.sqrt (2 * (j.1 : ℝ) + 1) * ((2 * (k : ℝ) + 1) * (legsShiftedLegendre k).eval x) =
        ∑ k : Fin j.1, Real.sqrt (2 * (j.1 : ℝ) + 1) *
          ((2 * (k.1 : ℝ) + 1) * (legsShiftedLegendre k.1).eval x) :=
      (Fin.sum_univ_eq_sum_range _ j.1).symm
    rw [hsum_fin]
    refine Finset.sum_bij (fun k _ ↦ ⟨k.1, lt_trans k.2 j.2⟩)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    rw [legsSpectralPolyVec_apply]
    have hsq : Real.sqrt (2 * (k.1 : ℝ) + 1) * Real.sqrt (2 * (k.1 : ℝ) + 1) =
        2 * (k.1 : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    calc
      Real.sqrt (2 * (j.1 : ℝ) + 1) * ((2 * (k.1 : ℝ) + 1) * (legsShiftedLegendre k.1).eval x)
        = Real.sqrt (2 * (j.1 : ℝ) + 1) *
            ((Real.sqrt (2 * (k.1 : ℝ) + 1) * Real.sqrt (2 * (k.1 : ℝ) + 1)) *
              (legsShiftedLegendre k.1).eval x) := by rw [hsq]
      _ = Real.sqrt (2 * (j.1 : ℝ) + 1) * Real.sqrt (2 * (k.1 : ℝ) + 1) *
            (Real.sqrt (2 * (k.1 : ℝ) + 1) * (legsShiftedLegendre k.1).eval x) := by ring
  have hrhs :
      ∑ k : Fin N, (legsMatrixA N - 1) j k * WithLp.ofLp (legsSpectralPolyVec N x) k =
        (j.1 : ℝ) * legsSpectralPolyVec N x j +
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k < j),
            Real.sqrt (2 * (j.1 : ℝ) + 1) * Real.sqrt (2 * (k.1 : ℝ) + 1) *
              legsSpectralPolyVec N x k := by
    have hsplit : ∑ k : Fin N, (legsMatrixA N - 1) j k * legsSpectralPolyVec N x k =
        ∑ k : Fin N, ((if k = j then (j.1 : ℝ) * legsSpectralPolyVec N x k else 0) +
          (if k < j then Real.sqrt (2 * (j.1 : ℝ) + 1) * Real.sqrt (2 * (k.1 : ℝ) + 1) *
            legsSpectralPolyVec N x k else 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_apply, legsMatrixA_apply]
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · rw [ite_eq_left hkj, Matrix.one_apply_ne hkj.ne', sub_zero, ite_eq_right hkj.ne,
          ite_eq_left hkj, zero_add]
      · rw [ite_eq_right (lt_irrefl k), ite_eq_left rfl, Matrix.one_apply_eq, ite_eq_left rfl,
          ite_eq_right (lt_irrefl k), add_zero]
        ring
      · rw [ite_eq_right hjk.not_gt, ite_eq_right hjk.ne, Matrix.one_apply_ne hjk.ne, sub_zero,
          zero_mul, ite_eq_right hjk.ne', ite_eq_right hjk.not_gt, add_zero]
    change ∑ k : Fin N, (legsMatrixA N - 1) j k * legsSpectralPolyVec N x k = _
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [Finset.sum_filter]
  rw [hmul_deriv, hrhs]

/-- Instantiation of the repaired quadrature reduction theorem on the HiPPO-LegS weights
`legsMethodWeight` and fixed-degree interpolating polynomials `legsInterpCompPoly`. -/
theorem tendsto_legsMethodIterate_quadrature {N : ℕ} [NeZero N] (m : LegSMethod) {T : ℝ}
    (hT : 0 < T) {f : ℝ → ℝ} (hf : MeasureTheory.IsRiemannIntegrableOn f 0 T) :
    Filter.Tendsto (fun n : ℕ ↦ legsMethodIterate N m T f (f 0 • legsBasisE1 N) n n)
      Filter.atTop
      (nhds (WithLp.toLp 2 fun j : Fin N ↦
        (1 / T) * ∫ s in (0 : ℝ)..T, legsSpectralPolyVec N (s / T) j * f s)) := by
  have hcSeq : ∀ n ≥ 1, ∀ j : Fin N,
      legsMethodIterate N m T f (f 0 • legsBasisE1 N) n n j =
        (1 / (n : ℝ)) * ∑ l ∈ Finset.range (n + 1),
          legsMethodWeight N m n l j * f ((l : ℝ) * (T / (n : ℝ))) := by
    intro n hn j
    rw [legsMethodIterate_eq_quadrature N m T f hn, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hG_cont : ∀ j : Fin N, ContinuousOn (fun x ↦ legsSpectralPolyVec N x j) (Set.Icc 0 1) :=
    fun j ↦ ((continuous_const.mul (legsShiftedLegendre j.1).continuous).congr fun x ↦
      (legsSpectralPolyVec_apply N x j).symm).continuousOn
  exact tendsto_euclidean_quadrature_of_tendstoUniformlyOn hT hf hcSeq
    (fun _ _ l hl j ↦ eval_legsInterpCompPoly_eq_legsMethodWeight N m (by omega) hl j)
    hG_cont (fun j ↦ tendstoUniformlyOn_legsInterpCompPoly N m j)
    (fun j ↦ exists_bound_legsMethodWeight_endpoints N m j)

end UniformPolyAndODE

/-! ### 2. Convergence for Riemann Integrable Inputs -/

section RiemannConvergence

/-- For every dimension $N \ge 1$, scheme `m`, terminal time $T > 0$, and Riemann integrable input
`f` on $[0, T]$, the numerical iterates initialized at $f(0) e_1$ converge in
`EuclideanSpace ℝ (Fin N)` to `legsSolution N f T`. -/
theorem tendsto_legsMethodIterate_of_isRiemannIntegrableOn {N : ℕ} [NeZero N] (m : LegSMethod)
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : MeasureTheory.IsRiemannIntegrableOn f 0 T) :
    Filter.Tendsto (fun n : ℕ ↦ legsMethodIterate N m T f (f 0 • legsBasisE1 N) n n)
      Filter.atTop (nhds (legsSolution N f T)) := by
  have hf_int : IntervalIntegrable f volume 0 T := hf.intervalIntegrable hT.le
  have hsol : legsSolution N f T = WithLp.toLp 2 fun j : Fin N ↦
      (1 / T) * ∫ s in (0 : ℝ)..T, legsSpectralPolyVec N (s / T) j * f s := by
    ext j
    rw [legsSolution_apply_eq_shiftedLegendre hT.ne' hf_int j, PiLp.toLp_apply,
      ← intervalIntegral.integral_const_mul]
    rw [show (1 / T) * ∫ s in (0 : ℝ)..T, legsSpectralPolyVec N (s / T) j * f s =
        ∫ s in (0 : ℝ)..T, (1 / T) * (legsSpectralPolyVec N (s / T) j * f s) from
      (intervalIntegral.integral_const_mul _ _).symm]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
    rw [legsSpectralPolyVec_apply]
    ring
  rw [hsol]
  exact tendsto_legsMethodIterate_quadrature m hT hf

/-- Convergence of all five HiPPO-LegS discretizations in the sense of `IsConvergentLegSMethod`
toward `legsSolution N f` for any Riemann integrable `f` on $[0, T]$. -/
theorem isConvergentLegSMethod_of_isRiemannIntegrableOn {N : ℕ} [NeZero N] (m : LegSMethod)
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : MeasureTheory.IsRiemannIntegrableOn f 0 T) :
    IsConvergentLegSMethod N m T f (f 0 • legsBasisE1 N) (legsSolution N f) :=
  (isConvergentLegSMethod_iff_tendsto N m T f (f 0 • legsBasisE1 N) (legsSolution N f)).mpr
    (tendsto_legsMethodIterate_of_isRiemannIntegrableOn m hT hf)

/-- Convergence along any extended-sense solution `c` satisfying `IsLegSSolution` when `f` is
Riemann integrable on $[0, T]$ and has a right Lebesgue point at $0$. -/
theorem isConvergentLegSMethod_of_isLegSSolution {N : ℕ} [NeZero N] (m : LegSMethod)
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : MeasureTheory.IsRiemannIntegrableOn f 0 T)
    (hf_leb : HasRightLebesguePointAtZero f) {c : ℝ → EuclideanSpace ℝ (Fin N)}
    (hc : IsLegSSolution N T f (f 0 • legsBasisE1 N) c) :
    IsConvergentLegSMethod N m T f (f 0 • legsBasisE1 N) c := by
  have hf_int : IntegrableOn f (Set.Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp (hf.intervalIntegrable hT.le)
  have heq : c T = legsSolution N f T :=
    (eqOn_legsSolution_of_isLegSSolution hT hf_int hf_leb hc).2 ⟨hT.le, le_rfl⟩
  rw [isConvergentLegSMethod_iff_tendsto, heq]
  exact tendsto_legsMethodIterate_of_isRiemannIntegrableOn m hT hf

end RiemannConvergence

/-! ### 3. Convergence Rates: $O(1/n)$ for Bounded Variation and $O(1/n^2)$ for Bilinear on $C^2$ -/

section ConvergenceRates

private lemma isBigO_euclidean_of_coord {N : ℕ} {g : ℕ → EuclideanSpace ℝ (Fin N)} {r : ℕ → ℝ}
    (hcoord : ∀ j : Fin N, (fun n ↦ g n j) =O[Filter.atTop] r) :
    g =O[Filter.atTop] r := by
  choose C hC using fun j : Fin N ↦ hcoord j |>.bound
  have hev : ∀ᶠ n in Filter.atTop, ∀ j : Fin N, ‖g n j‖ ≤ C j * ‖r n‖ :=
    Filter.eventually_all.mpr hC
  refine Asymptotics.IsBigO.of_bound (∑ j : Fin N, max (C j) 0) ?_
  filter_upwards [hev] with n hn
  have hdecomp : g n = ∑ j : Fin N, g n j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  calc
    ‖g n‖ = ‖∑ j : Fin N, g n j • EuclideanSpace.single j (1 : ℝ)‖ := congrArg norm hdecomp
    _ ≤ ∑ j : Fin N, ‖g n j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, ‖g n j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ j : Fin N, max (C j) 0 * ‖r n‖ := by
        refine Finset.sum_le_sum fun j _ ↦ (hn j).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = (∑ j : Fin N, max (C j) 0) * ‖r n‖ := (Finset.sum_mul _ _ _).symm

private lemma coordinate_error_decomp {N : ℕ} [NeZero N] (m : LegSMethod) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume 0 T) (j : Fin N) {n : ℕ} (hn2 : 2 ≤ n) :
    let g := fun s : ℝ ↦ (legsShiftedLegendre j.1).eval (s / T) * f s
    legsMethodGlobalError N m T f (f 0 • legsBasisE1 N) (legsSolution N f) n j =
      Real.sqrt (2 * (j.1 : ℝ) + 1) *
          ((1 / T) * (∫ s in (0 : ℝ)..T, g s) - aveTrapezoidal g T n) -
        ((1 / (n : ℝ)) * ∑ l ∈ Finset.Icc 1 (n - 1),
          ((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
            legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ)))) -
        ((1 / (n : ℝ)) *
          ((legsMethodWeight N m n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j) * f 0 +
            (legsMethodWeight N m n n j - (1 / 2) * legsSpectralPolyVec N 1 j) * f T)) := by
  intro g
  have hn1 : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [legsMethodGlobalError_def, PiLp.sub_apply,
    legsSolution_apply_eq_shiftedLegendre hT.ne' hf_int j,
    legsMethodIterate_eq_quadrature N m T f hn1, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  have hsum_iter :
      ∑ l ∈ Finset.range (n + 1), (f ((l : ℝ) * (T / (n : ℝ))) • legsMethodWeight N m n l) j =
        legsMethodWeight N m n 0 j * f 0 +
          (∑ l ∈ Finset.Icc 1 (n - 1),
            (legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (T / (n : ℝ)))) +
          legsMethodWeight N m n n j * f T := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), Nat.cast_zero, zero_mul,
      show ((n : ℝ) * (T / (n : ℝ))) = T by field_simp, ← Finset.Ico_add_one_right_eq_Icc,
      show n - 1 + 1 = n by omega]
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) ?_) (by ring)
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [eval_legsInterpCompPoly_eq_legsMethodWeight N m hn1 hl j, mul_comm]
  have htrap_scaled :
      Real.sqrt (2 * (j.1 : ℝ) + 1) * aveTrapezoidal g T n =
        (1 / (n : ℝ)) * ((1 / 2) * legsSpectralPolyVec N 0 j * f 0 +
          (∑ l ∈ Finset.Icc 1 (n - 1),
            legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j * f ((l : ℝ) * (T / (n : ℝ)))) +
          (1 / 2) * legsSpectralPolyVec N 1 j * f T) := by
    have hico : Finset.Ico (0 + 1) n = Finset.Icc 1 (n - 1) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [aveTrapezoidal_def, Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), hico, Nat.cast_zero, zero_mul,
      show ((n : ℝ) * (T / (n : ℝ))) = T by field_simp]
    dsimp only [g]
    rw [show (0 : ℝ) / T = 0 by ring, div_self hT.ne']
    have hsum_poly :
        Real.sqrt (2 * (j.1 : ℝ) + 1) *
            ∑ l ∈ Finset.Icc 1 (n - 1),
              (legsShiftedLegendre j.1).eval (((l : ℝ) * (T / (n : ℝ))) / T) *
                f ((l : ℝ) * (T / (n : ℝ))) =
          ∑ l ∈ Finset.Icc 1 (n - 1),
            legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j * f ((l : ℝ) * (T / (n : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show ((l : ℝ) * (T / (n : ℝ))) / T = (l : ℝ) / (n : ℝ) by field_simp [hT.ne'],
        legsSpectralPolyVec_apply]
      ring
    have hf0_eq : Real.sqrt (2 * (j.1 : ℝ) + 1) * ((legsShiftedLegendre j.1).eval 0 * f 0) =
        legsSpectralPolyVec N 0 j * f 0 := by rw [legsSpectralPolyVec_apply]; ring
    have hfT_eq : Real.sqrt (2 * (j.1 : ℝ) + 1) * ((legsShiftedLegendre j.1).eval 1 * f T) =
        legsSpectralPolyVec N 1 j * f T := by rw [legsSpectralPolyVec_apply]; ring
    have hlhs :
        Real.sqrt (2 * (j.1 : ℝ) + 1) *
            ((1 / (n : ℝ)) * ((legsShiftedLegendre j.1).eval 0 * f 0 +
              ∑ l ∈ Finset.Icc 1 (n - 1),
                (legsShiftedLegendre j.1).eval (((l : ℝ) * (T / (n : ℝ))) / T) *
                  f ((l : ℝ) * (T / (n : ℝ))) +
              (legsShiftedLegendre j.1).eval 1 * f T) -
              (1 / (2 * (n : ℝ))) *
                ((legsShiftedLegendre j.1).eval 0 * f 0 +
                  (legsShiftedLegendre j.1).eval 1 * f T)) =
          (1 / (n : ℝ)) * (Real.sqrt (2 * (j.1 : ℝ) + 1) *
              ((legsShiftedLegendre j.1).eval 0 * f 0) +
            Real.sqrt (2 * (j.1 : ℝ) + 1) *
              ∑ l ∈ Finset.Icc 1 (n - 1),
                (legsShiftedLegendre j.1).eval (((l : ℝ) * (T / (n : ℝ))) / T) *
                  f ((l : ℝ) * (T / (n : ℝ))) +
            Real.sqrt (2 * (j.1 : ℝ) + 1) * ((legsShiftedLegendre j.1).eval 1 * f T)) -
          (1 / (2 * (n : ℝ))) *
            (Real.sqrt (2 * (j.1 : ℝ) + 1) * ((legsShiftedLegendre j.1).eval 0 * f 0) +
              Real.sqrt (2 * (j.1 : ℝ) + 1) * ((legsShiftedLegendre j.1).eval 1 * f T)) := by
      ring
    rw [hlhs, hsum_poly, hf0_eq, hfT_eq]
    ring
  have hint_eq :
      (Real.sqrt (2 * (j.1 : ℝ) + 1) / T) *
          ∫ s in (0 : ℝ)..T, f s * (legsShiftedLegendre j.1).eval (s / T) =
        Real.sqrt (2 * (j.1 : ℝ) + 1) * ((1 / T) * ∫ s in (0 : ℝ)..T, g s) := by
    have hcongr : ∫ s in (0 : ℝ)..T, f s * (legsShiftedLegendre j.1).eval (s / T) =
        ∫ s in (0 : ℝ)..T, g s :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ by dsimp [g]; ring)
    rw [hcongr]; ring
  rw [hsum_iter, hint_eq]
  have hid :
      Real.sqrt (2 * (j.1 : ℝ) + 1) * ((1 / T) * ∫ s in (0 : ℝ)..T, g s) -
          (1 / (n : ℝ)) * (legsMethodWeight N m n 0 j * f 0 +
            (∑ l ∈ Finset.Icc 1 (n - 1),
              (legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (T / (n : ℝ)))) +
            legsMethodWeight N m n n j * f T) =
        Real.sqrt (2 * (j.1 : ℝ) + 1) *
            ((1 / T) * (∫ s in (0 : ℝ)..T, g s) - aveTrapezoidal g T n) +
          Real.sqrt (2 * (j.1 : ℝ) + 1) * aveTrapezoidal g T n -
          (1 / (n : ℝ)) * (legsMethodWeight N m n 0 j * f 0 +
            (∑ l ∈ Finset.Icc 1 (n - 1),
              (legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (T / (n : ℝ)))) +
            legsMethodWeight N m n n j * f T) := by ring
  rw [hid, htrap_scaled]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

private lemma isBigO_interior_poly_rate {N : ℕ} [NeZero N] (m : LegSMethod) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_bdd : ∃ M ≥ 0, ∀ x ∈ Set.Icc 0 T, |f x| ≤ M) (j : Fin N) (p : ℕ)
    (hpoly : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpCompPoly N m n j).eval x - legsSpectralPolyVec N x j| ≤ C / (n : ℝ) ^ p) :
    (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ l ∈ Finset.Icc 1 (n - 1),
      ((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
        legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ))))
      =O[Filter.atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ p := by
  obtain ⟨M, hM0, hM⟩ := hf_bdd
  obtain ⟨C, hC⟩ := hpoly
  refine Asymptotics.IsBigO.of_bound (max C 0 * M) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ p)]
  have hterm : ∀ l ∈ Finset.Icc 1 (n - 1),
      |((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
        legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ)))| ≤
        (max C 0 / (n : ℝ) ^ p) * M := by
    intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
    have hx_mem : (l : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
    have hs_mem : (l : ℝ) * (T / (n : ℝ)) ∈ Set.Icc (0 : ℝ) T := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hT.le hn_pos.le), ?_⟩
      rw [mul_div_assoc', div_le_iff₀ hn_pos, mul_comm T (n : ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hT.le
    rw [abs_mul]
    exact mul_le_mul ((hC n hn1 _ hx_mem).trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (by positivity))) (hM _ hs_mem) (abs_nonneg _) (by positivity)
  have hsum :
      |∑ l ∈ Finset.Icc 1 (n - 1),
        ((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
          legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ)))| ≤
        (n : ℝ) * ((max C 0 / (n : ℝ) ^ p) * M) := by
    calc
      |∑ l ∈ Finset.Icc 1 (n - 1),
          ((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
            legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ)))|
        ≤ ∑ l ∈ Finset.Icc 1 (n - 1),
            |((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
              legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Icc 1 (n - 1), ((max C 0 / (n : ℝ) ^ p) * M) := Finset.sum_le_sum hterm
      _ ≤ (n : ℝ) * ((max C 0 / (n : ℝ) ^ p) * M) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : n - 1 + 1 - 1 ≤ n)
  calc
    (1 / (n : ℝ)) * |∑ l ∈ Finset.Icc 1 (n - 1),
        ((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
          legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ)))|
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((max C 0 / (n : ℝ) ^ p) * M)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (max C 0 * M) * (1 / (n : ℝ) ^ p) := by field_simp [hn_pos.ne']

private lemma boundedVariationOn_shiftedLegendre_comp_div (k : ℕ) {T : ℝ} (hT : 0 < T) :
    BoundedVariationOn (fun s : ℝ ↦ (legsShiftedLegendre k).eval (s / T)) (Set.Icc 0 T) := by
  have hcont : ContinuousOn (fun s : ℝ ↦
      (1 / T) * (Polynomial.derivative (legsShiftedLegendre k)).eval (s / T)) (Set.Icc 0 T) :=
    (continuous_const.mul ((Polynomial.derivative (legsShiftedLegendre k)).continuous.comp
      (continuous_id.div_const T))).continuousOn
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hcont.abs
  let K : ℝ≥0 := ⟨|(1 / T) * (Polynomial.derivative (legsShiftedLegendre k)).eval (x₀ / T)|,
    abs_nonneg _⟩
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (legsShiftedLegendre k).eval (t / T))
      ((1 / T) * (Polynomial.derivative (legsShiftedLegendre k)).eval (s / T)) s := fun s ↦ by
    have hcomp := ((legsShiftedLegendre k).hasDerivAt (s / T)).comp s
      ((hasDerivAt_id s).div_const T)
    refine hcomp.congr_deriv ?_
    ring
  have hLip : LipschitzOnWith K (fun s : ℝ ↦ (legsShiftedLegendre k).eval (s / T)) (Set.Icc 0 T) :=
    (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
        exact hx₀ hs
  exact hLip.comp_boundedVariationOn (Set.mapsTo_id _) (BoundedVariationOn.id_Icc 0 T)

/-- For every dimension $N \ge 1$, discretization method `m`, terminal time $T > 0$, and input
`f` of bounded variation on $[0, T]$, the method initialized at $f(0) e_1$ converges at order `1`
($O(1/n)$) to `legsSolution N f`. -/
theorem hasLegSConvergenceOrder_one_of_boundedVariationOn {N : ℕ} [NeZero N] (m : LegSMethod)
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc 0 T)) :
    HasLegSConvergenceOrder N m T f (f 0 • legsBasisE1 N) (legsSolution N f) 1 := by
  rw [hasLegSConvergenceOrder_def]
  simp_rw [Real.rpow_one]
  have hf_riem : MeasureTheory.IsRiemannIntegrableOn f 0 T :=
    isRiemannIntegrableOn_of_boundedVariationOn hf
  have hf_int : IntervalIntegrable f volume 0 T := hf_riem.intervalIntegrable hT.le
  have hf_bdd := hf_riem.exists_bound_Icc hT
  refine isBigO_euclidean_of_coord fun j ↦ ?_
  let g : ℝ → ℝ := fun s ↦ (legsShiftedLegendre j.1).eval (s / T) * f s
  have hg_bv : BoundedVariationOn g (Set.Icc 0 T) :=
    (boundedVariationOn_shiftedLegendre_comp_div j.1 hT).mul hf
  have htrap : (fun n : ℕ ↦ Real.sqrt (2 * (j.1 : ℝ) + 1) *
      ((1 / T) * (∫ s in (0 : ℝ)..T, g s) - aveTrapezoidal g T n)) =O[Filter.atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) := by
    have h1 := (isBigO_aveTrapezoidal_sub_ave_integral_of_boundedVariationOn hT hg_bv).neg_left
    have h2 :
        (fun n : ℕ ↦ (1 / T) * (∫ s in (0 : ℝ)..T, g s) - aveTrapezoidal g T n) =O[Filter.atTop]
          fun n : ℕ ↦ 1 / (n : ℝ) :=
      h1.congr' (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    exact h2.const_mul_left _
  have hinterior : (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ l ∈ Finset.Icc 1 (n - 1),
      ((legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) -
        legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ))))
      =O[Filter.atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
    simpa only [pow_one] using isBigO_interior_poly_rate m hT hf_bdd j 1
      (by simpa only [pow_one] using exists_bound_eval_legsInterpCompPoly_sub N m j)
  have hend : (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ((legsMethodWeight N m n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j) * f 0 +
        (legsMethodWeight N m n n j - (1 / 2) * legsSpectralPolyVec N 1 j) * f T))
      =O[Filter.atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
    obtain ⟨M, hM0, hM⟩ := hf_bdd
    obtain ⟨Cw, hCw⟩ := exists_bound_legsMethodWeight_endpoints N m j
    let B : ℝ := ((max Cw 0 + |legsSpectralPolyVec N 0 j|) +
      (max Cw 0 + |legsSpectralPolyVec N 1 j|)) * M
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos),
      mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hf0 := hM 0 ⟨le_rfl, hT.le⟩
    have hfT := hM T ⟨hT.le, le_rfl⟩
    have hw0 : |legsMethodWeight N m n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j| ≤
        max Cw 0 + |legsSpectralPolyVec N 0 j| := by
      refine (abs_sub _ _).trans (add_le_add ((hCw n hn1).1.trans (le_max_left _ _)) ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [abs_nonneg (legsSpectralPolyVec N 0 j)]
    have hwn : |legsMethodWeight N m n n j - (1 / 2) * legsSpectralPolyVec N 1 j| ≤
        max Cw 0 + |legsSpectralPolyVec N 1 j| := by
      refine (abs_sub _ _).trans (add_le_add ((hCw n hn1).2.trans (le_max_left _ _)) ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [abs_nonneg (legsSpectralPolyVec N 1 j)]
    calc
      |(legsMethodWeight N m n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j) * f 0 +
          (legsMethodWeight N m n n j - (1 / 2) * legsSpectralPolyVec N 1 j) * f T|
        ≤ |(legsMethodWeight N m n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j) * f 0| +
            |(legsMethodWeight N m n n j - (1 / 2) * legsSpectralPolyVec N 1 j) * f T| :=
          abs_add_le _ _
      _ ≤ (max Cw 0 + |legsSpectralPolyVec N 0 j|) * M +
            (max Cw 0 + |legsSpectralPolyVec N 1 j|) * M := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hw0 hf0 (abs_nonneg _) (by positivity))
            (mul_le_mul hwn hfT (abs_nonneg _) (by positivity))
      _ = B := by dsimp [B]; ring
  refine ((htrap.sub hinterior).sub hend).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  exact (coordinate_error_decomp m hT hf_int j hn2).symm

/-- Order-`1` convergence along any extended-sense solution `c` when `f` has bounded variation on
$[0, T]$ and a right Lebesgue point at $0$. -/
theorem hasLegSConvergenceOrder_one_of_isLegSSolution {N : ℕ} [NeZero N] (m : LegSMethod)
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) {c : ℝ → EuclideanSpace ℝ (Fin N)}
    (hc : IsLegSSolution N T f (f 0 • legsBasisE1 N) c) :
    HasLegSConvergenceOrder N m T f (f 0 • legsBasisE1 N) c 1 := by
  have hf_int : IntegrableOn f (Set.Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      ((isRiemannIntegrableOn_of_boundedVariationOn hf).intervalIntegrable hT.le)
  have heq : c T = legsSolution N f T :=
    (eqOn_legsSolution_of_isLegSSolution hT hf_int hf_leb hc).2 ⟨hT.le, le_rfl⟩
  have hord := hasLegSConvergenceOrder_one_of_boundedVariationOn (N := N) m hT hf
  rw [hasLegSConvergenceOrder_def] at hord ⊢
  refine hord.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with n
  simp only [legsMethodGlobalError_def, heq]

private lemma prod_sub_one_div_add_one_telescope (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ r ∈ Finset.Icc a b, ((r : ℝ) - 1) / ((r : ℝ) + 1) =
      (((a : ℝ) - 1) * (a : ℝ)) / ((b : ℝ) * ((b : ℝ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.Icc_self, Finset.prod_singleton]
      field_simp [ha0, (by positivity : (a : ℝ) + 1 ≠ 0)]
  | succ k hk ih =>
      have hk1 : 1 ≤ k := ha.trans hk
      have hcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hcc, Finset.prod_insert (by simp), ih, mul_comm]
      push_cast
      field_simp [(by positivity : (k : ℝ) ≠ 0), (by positivity : (k : ℝ) + 1 ≠ 0),
        (by positivity : (k : ℝ) + 2 ≠ 0)]
      ring

private lemma prod_half_sub_half_telescope (n : ℕ) (hn : 1 ≤ n) :
    ∏ r ∈ Finset.Icc 1 (n - 1), ((r : ℝ) - 1 / 2) / ((r : ℝ) + 1 / 2) =
      (1 / 2 : ℝ) / ((n : ℝ) - 1 / 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num
      · have hcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hcc, Finset.prod_insert (by simp; omega), ih, mul_comm]
        push_cast
        have hk12 : (k : ℝ) - 1 / 2 ≠ 0 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
        rw [div_mul_div_cancel₀ hk12, show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring]

private lemma abs_bilinear_zero_diag_sub_le (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |legsMethodDiagWeight .bilinear n 0 k - (if k = 0 then (1 / 2 : ℝ) else 0)| ≤
        C / (n : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, fun n hn ↦ ?_⟩
    rw [ite_eq_left rfl, legsMethodDiagWeight_def]; dsimp only
    rw [ite_eq_left rfl, Nat.cast_zero, zero_add]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hprod_split :
        (∏ r ∈ Finset.Icc 1 (n - 1), (1 - (1 : ℝ) / (2 * (r : ℝ)))) *
          (∏ r ∈ Finset.Icc 1 n, (1 + (1 : ℝ) / (2 * (r : ℝ)))⁻¹) =
          (∏ r ∈ Finset.Icc 1 (n - 1), ((r : ℝ) - 1 / 2) / ((r : ℝ) + 1 / 2)) *
            (1 + 1 / (2 * (n : ℝ)))⁻¹ := by
      have hcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hcc, Finset.prod_insert (by simp; omega), mul_comm (1 + _ : ℝ)⁻¹, ← mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
      field_simp [hr0, (by positivity : (r : ℝ) + 1 / 2 ≠ 0)]
    have hden_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 - 1 := by
      nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have h2n_ne1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hval :
        (n : ℝ) * (∏ r ∈ Finset.Icc 1 (n - 1), (1 - (1 : ℝ) / (2 * (r : ℝ)))) *
          (∏ r ∈ Finset.Icc 1 n, (1 + (1 : ℝ) / (2 * (r : ℝ)))⁻¹) - 1 / 2 =
          1 / (2 * (4 * (n : ℝ) ^ 2 - 1)) := by
      set u : ℝ := 2 * (n : ℝ) - 1
      have hu_ne : u ≠ 0 := h2n_ne1
      have hn_eq : (n : ℝ) = (u + 1) / 2 := by dsimp [u]; ring
      have h4_eq : 4 * (n : ℝ) ^ 2 - 1 = u * (u + 2) := by dsimp [u]; ring
      have h2n1_eq : 2 * (n : ℝ) + 1 = u + 2 := by dsimp [u]; ring
      rw [mul_assoc, hprod_split, prod_half_sub_half_telescope n hn,
        show (n : ℝ) - 1 / 2 = u / 2 by dsimp [u]; ring,
        show 1 + 1 / (2 * (n : ℝ)) = (u + 2) / (2 * (n : ℝ)) by
          rw [← h2n1_eq]; field_simp [hn_pos.ne'],
        h4_eq, hn_eq]
      have hu1_ne : u + 1 ≠ 0 := by dsimp [u]; linarith
      have hu2_ne : u + 2 ≠ 0 := by dsimp [u]; linarith
      field_simp [hu_ne, hu1_ne, hu2_ne]
      ring
    rw [hval, abs_of_pos (div_pos one_pos (by positivity))]
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let d : ℝ := (k : ℝ) + 1
    let Ctail : ℝ := 2 * (k : ℝ) * ((k : ℝ) + 1)
    let N₀ : ℕ := k + 3
    have htail : ∀ n : ℕ, N₀ ≤ n →
        |legsMethodDiagWeight .bilinear n 0 k| ≤ Ctail / (n : ℝ) := by
      intro n hnN
      have hn : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [legsMethodDiagWeight_def]; dsimp only; rw [ite_eq_left rfl]
      have hcc_n : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hcc_split : Finset.Icc 1 (n - 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (n - 1) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (n - 1)) :=
        Finset.disjoint_left.mpr fun r h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
      have hrearr : ∀ a b c e : ℝ, a * b * (e * c) = a * (b * c) * e := fun _ _ _ _ ↦ by ring
      rw [hcc_n, Finset.prod_insert (by simp; omega), hrearr, ← Finset.prod_mul_distrib,
        hcc_split, Finset.prod_union hdisj, abs_mul, abs_mul, abs_mul, abs_of_pos hn_pos]
      have hlast : |(1 + d / (2 * (n : ℝ)))⁻¹| ≤ 1 := by
        rw [abs_inv, abs_of_pos (by positivity)]
        have h_nonneg : 0 ≤ d / (2 * (n : ℝ)) := by positivity
        exact inv_le_one_of_one_le₀ (by linarith)
      have hprefix : |∏ r ∈ Finset.Icc 1 k,
          (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹| ≤ 1 := by
        refine (Finset.abs_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
          fun r hr ↦ ?_)
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
        have hden : 0 < 1 + d / (2 * (r : ℝ)) := by positivity
        rw [abs_mul, abs_inv, abs_of_pos hden, ← div_eq_mul_inv, div_le_one hden, abs_le]
        have hdr_nonneg : 0 ≤ d / (2 * (r : ℝ)) := by positivity
        exact ⟨by linarith, by linarith⟩
      have htail_prod : |∏ r ∈ Finset.Icc (k + 1) (n - 1),
          (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹| ≤
          ((k : ℝ) * ((k : ℝ) + 1)) / (((n : ℝ) - 1) * (n : ℝ)) := by
        have hnonneg : ∀ r ∈ Finset.Icc (k + 1) (n - 1),
            0 ≤ (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹ := fun r hr ↦ by
          have hr_pos : 0 < (r : ℝ) :=
            Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
          have hdr : d ≤ 2 * (r : ℝ) := by
            have : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
            dsimp [d]; linarith
          exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hdr)) (by positivity)
        rw [abs_of_nonneg (Finset.prod_nonneg hnonneg),
          show ((k : ℝ) * ((k : ℝ) + 1)) / (((n : ℝ) - 1) * (n : ℝ)) =
            ((((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ)) /
              (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) + 1)) by
            rw [Nat.cast_sub hn]; push_cast; ring,
          ← prod_sub_one_div_add_one_telescope (k + 1) (n - 1) (by omega) (by omega)]
        refine Finset.prod_le_prod₀ hnonneg fun r hr ↦ ?_
        have hr_pos : 0 < (r : ℝ) :=
          Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
        have hd2 : 2 ≤ d := by dsimp [d]; exact_mod_cast Nat.succ_le_succ hk1
        have hdiv_r : (1 - d / (2 * (r : ℝ))) / (1 + d / (2 * (r : ℝ))) =
            (2 * (r : ℝ) - d) / (2 * (r : ℝ) + d) := by
          field_simp [hr_pos.ne']
        rw [← div_eq_mul_inv, hdiv_r]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hmid_le :
          (n : ℝ) * (|∏ r ∈ Finset.Icc 1 k, (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹| *
            |∏ r ∈ Finset.Icc (k + 1) (n - 1),
              (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹|) ≤
            (n : ℝ) * (1 * (((k : ℝ) * ((k : ℝ) + 1)) / (((n : ℝ) - 1) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hprefix htail_prod (abs_nonneg _) zero_le_one)
          hn_pos.le
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hfin : (n : ℝ) * (1 * (((k : ℝ) * ((k : ℝ) + 1)) / (((n : ℝ) - 1) * (n : ℝ)))) ≤
          Ctail / (n : ℝ) := by
        have hcancel : (n : ℝ) * (((k : ℝ) * ((k : ℝ) + 1)) / (((n : ℝ) - 1) * (n : ℝ))) =
            ((k : ℝ) * ((k : ℝ) + 1)) / ((n : ℝ) - 1) := by
          field_simp [hn_pos.ne']
        rw [one_mul, hcancel, div_le_div_iff₀ (by linarith) hn_pos]
        dsimp [Ctail]
        nlinarith [show 0 ≤ (k : ℝ) * ((k : ℝ) + 1) by positivity]
      exact (mul_le_of_le_one_right (by positivity) hlast).trans (hmid_le.trans hfin)
    refine ⟨Ctail + ∑ r ∈ Finset.Ico 1 N₀, |legsMethodDiagWeight .bilinear r 0 k| * (r : ℝ),
      fun n hn ↦ ?_⟩
    rw [ite_eq_right hk0, sub_zero]
    by_cases hN : N₀ ≤ n
    · exact (htail n hN).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity))
    · have hle : |legsMethodDiagWeight .bilinear n 0 k| * (n : ℝ) ≤
          ∑ r ∈ Finset.Ico 1 N₀, |legsMethodDiagWeight .bilinear r 0 k| * (r : ℝ) :=
        Finset.single_le_sum (f := fun r ↦ |legsMethodDiagWeight .bilinear r 0 k| * (r : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_Ico.mpr ⟨hn, by omega⟩)
      have hCtail : 0 ≤ Ctail := by positivity
      refine (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_
      linarith

private lemma abs_bilinear_endpoints_sub_le (N : ℕ) [NeZero N] (j : Fin N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |legsMethodWeight N .bilinear n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j| ≤ C / (n : ℝ) ∧
      |legsMethodWeight N .bilinear n n j - (1 / 2) * legsSpectralPolyVec N 1 j| ≤ C / (n : ℝ) := by
  choose C0 hC0 using fun k : Fin N ↦ abs_bilinear_zero_diag_sub_le k.1
  let Cn : Fin N → ℝ := fun k ↦ (((k.1 : ℝ) + 1) ^ 2) / 4
  refine ⟨∑ k : Fin N, |legsEigenV N j k| * (max (C0 k) 0 + Cn k / ((k.1 : ℝ) + 1)),
    fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hwt_apply : ∀ l : ℕ, legsMethodWeight N .bilinear n l j = ∑ k : Fin N,
      legsEigenV N j k * (1 / ((k.1 : ℝ) + 1)) * legsMethodDiagWeight .bilinear n l k.1 := by
    intro l
    rw [legsMethodWeight_def, legsSpectralMap_def, Matrix.mul_assoc, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(show (Matrix.toEuclideanLin (Matrix.diagonal (fun k : Fin N ↦
        legsMethodDiagWeight .bilinear n l k.1) * legsEigenVInv N) (legsBasisE1 N)) k =
        legsMethodDiagWeight .bilinear n l k.1 * (1 / ((k.1 : ℝ) + 1)) by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
        Matrix.mulVec_diagonal, legsEigenVInv_mulVec_e1])]
    ring
  have hpoly0 : (1 / 2) * legsSpectralPolyVec N 0 j = ∑ k : Fin N,
      legsEigenV N j k * (1 / ((k.1 : ℝ) + 1)) * (if k.1 = 0 then (1 / 2 : ℝ) else 0) := by
    rw [legsSpectralPolyVec_apply, ← sum_legsEigenV_pow_eq_shiftedLegendre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 = 0
    · simp [hk]; ring
    · simp [hk, zero_pow hk]
  have hpoly1 : (1 / 2) * legsSpectralPolyVec N 1 j = ∑ k : Fin N,
      legsEigenV N j k * (1 / ((k.1 : ℝ) + 1)) * (((k.1 : ℝ) + 1) / 2) := by
    rw [legsSpectralPolyVec_apply, ← sum_legsEigenV_pow_eq_shiftedLegendre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
    rw [one_pow]; field_simp [hk]
  have h0 : |legsMethodWeight N .bilinear n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j| ≤
      (∑ k : Fin N, |legsEigenV N j k| * (max (C0 k) 0 + Cn k / ((k.1 : ℝ) + 1))) / (n : ℝ) := by
    rw [hwt_apply 0, hpoly0, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_mul, one_div, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < (k.1 : ℝ) + 1)]
    have hk_le : |legsMethodDiagWeight .bilinear n 0 k.1 - (if k.1 = 0 then (1 / 2 : ℝ) else 0)| ≤
        ((k.1 : ℝ) + 1) * (max (C0 k) 0 / (n : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.1]
      refine (hC0 k n hn).trans ?_
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      nlinarith [le_max_left (C0 k) 0, le_max_right (C0 k) 0]
    have hmul := mul_le_mul_of_nonneg_left hk_le (by positivity :
      0 ≤ |legsEigenV N j k| * ((k.1 : ℝ) + 1)⁻¹)
    refine hmul.trans ?_
    have hdiv : |legsEigenV N j k| * ((k.1 : ℝ) + 1)⁻¹ *
        (((k.1 : ℝ) + 1) * (max (C0 k) 0 / (n : ℝ))) =
        (|legsEigenV N j k| * max (C0 k) 0) / (n : ℝ) := by
      field_simp [(by positivity : (k.1 : ℝ) + 1 ≠ 0), hn_pos.ne']
    rw [hdiv]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rw [mul_add]
    exact le_add_of_nonneg_right (by positivity)
  have hn_err : |legsMethodWeight N .bilinear n n j - (1 / 2) * legsSpectralPolyVec N 1 j| ≤
      (∑ k : Fin N, |legsEigenV N j k| * (max (C0 k) 0 + Cn k / ((k.1 : ℝ) + 1))) / (n : ℝ) := by
    rw [hwt_apply n, hpoly1, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_mul, one_div, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < (k.1 : ℝ) + 1)]
    have hk_diag : |legsMethodDiagWeight .bilinear n n k.1 - ((k.1 : ℝ) + 1) / 2| ≤
        Cn k / (n : ℝ) := by
      rw [legsMethodDiagWeight_def]; dsimp only
      rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hn), ite_eq_right (lt_irrefl n), ite_eq_left rfl]
      let d : ℝ := (k.1 : ℝ) + 1
      have hden : 1 ≤ 1 + d / (2 * (n : ℝ)) :=
        le_add_of_nonneg_right (div_nonneg (by positivity) (by positivity))
      have heq : (d / 2) * (1 + d / (2 * (n : ℝ)))⁻¹ - d / 2 =
          -(d ^ 2 / (4 * (n : ℝ))) * (1 + d / (2 * (n : ℝ)))⁻¹ := by
        rw [show 1 + d / (2 * (n : ℝ)) = (d + 2 * (n : ℝ)) / (2 * (n : ℝ)) by
          field_simp [hn_pos.ne']; ring]
        field_simp [(by positivity : d + 2 * (n : ℝ) ≠ 0), hn_pos.ne']
        ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg d) (by positivity)),
        abs_inv, abs_of_pos (by linarith)]
      refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hden)).trans_eq ?_
      dsimp [Cn, d]; ring
    have hmul := mul_le_mul_of_nonneg_left hk_diag (by positivity :
      0 ≤ |legsEigenV N j k| * ((k.1 : ℝ) + 1)⁻¹)
    refine hmul.trans ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rw [mul_add, mul_assoc, mul_comm ((k.1 : ℝ) + 1)⁻¹, ← div_eq_mul_inv]
    exact le_add_of_nonneg_left (by positivity)
  exact ⟨h0, hn_err⟩

/-- For every dimension $N \ge 1$, terminal time $T > 0$, and $C^2$ input `f` on $[0, T]$,
the bilinear discretization initialized at $f(0) e_1$ converges at order `2` ($O(1/n^2)$) to
`legsSolution N f`. -/
theorem hasLegSConvergenceOrder_two_bilinear_of_contDiffOn {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T)) :
    HasLegSConvergenceOrder N .bilinear T f (f 0 • legsBasisE1 N) (legsSolution N f) 2 := by
  rw [hasLegSConvergenceOrder_def]
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hf_riem : MeasureTheory.IsRiemannIntegrableOn f 0 T :=
    MeasureTheory.isRiemannIntegrableOn_of_continuousOn hf.continuousOn
  have hf_int : IntervalIntegrable f volume 0 T := hf_riem.intervalIntegrable hT.le
  have hf_bdd := hf_riem.exists_bound_Icc hT
  refine isBigO_euclidean_of_coord fun j ↦ ?_
  let g : ℝ → ℝ := fun s ↦ (legsShiftedLegendre j.1).eval (s / T) * f s
  have hg_c2 : ContDiffOn ℝ 2 g (Set.Icc 0 T) := by
    have hleg_c2 : ContDiff ℝ 2 (fun s : ℝ ↦ (legsShiftedLegendre j.1).eval s) := by
      induction legsShiftedLegendre j.1 using Polynomial.induction_on' with
      | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
      | monomial k a =>
          have hpow : ContDiff ℝ 2 (fun s : ℝ ↦ a * s ^ k) :=
            contDiff_const.mul (contDiff_id.pow k)
          simpa only [Polynomial.eval_monomial] using hpow
    exact (hleg_c2.comp (contDiff_id.div_const T)).contDiffOn.mul hf
  have htrap : (fun n : ℕ ↦ Real.sqrt (2 * (j.1 : ℝ) + 1) *
      ((1 / T) * (∫ s in (0 : ℝ)..T, g s) - aveTrapezoidal g T n)) =O[Filter.atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := by
    have h1 := (isBigO_aveTrapezoidal_sub_ave_integral_of_contDiffOn_two hT hg_c2).neg_left
    have h2 :
        (fun n : ℕ ↦ (1 / T) * (∫ s in (0 : ℝ)..T, g s) - aveTrapezoidal g T n) =O[Filter.atTop]
          fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
      h1.congr' (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    exact h2.const_mul_left _
  have hinterior : (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ l ∈ Finset.Icc 1 (n - 1),
      ((legsInterpCompPoly N .bilinear n j).eval ((l : ℝ) / (n : ℝ)) -
        legsSpectralPolyVec N ((l : ℝ) / (n : ℝ)) j) * f ((l : ℝ) * (T / (n : ℝ))))
      =O[Filter.atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
    isBigO_interior_poly_rate .bilinear hT hf_bdd j 2
      (exists_bound_eval_legsInterpCompPoly_bilinear_sub N j)
  have hend : (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ((legsMethodWeight N .bilinear n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j) * f 0 +
        (legsMethodWeight N .bilinear n n j - (1 / 2) * legsSpectralPolyVec N 1 j) * f T))
      =O[Filter.atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := by
    obtain ⟨M, hM0, hM⟩ := hf_bdd
    obtain ⟨C, hC⟩ := abs_bilinear_endpoints_sub_le N j
    refine Asymptotics.IsBigO.of_bound (2 * max C 0 * M) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ 2)]
    have hf0 := hM 0 ⟨le_rfl, hT.le⟩
    have hfT := hM T ⟨hT.le, le_rfl⟩
    have hc0 : |legsMethodWeight N .bilinear n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j| ≤
        max C 0 / (n : ℝ) := (hC n hn1).1.trans (div_le_div_of_nonneg_right (le_max_left _ _)
          hn_pos.le)
    have hcn : |legsMethodWeight N .bilinear n n j - (1 / 2) * legsSpectralPolyVec N 1 j| ≤
        max C 0 / (n : ℝ) := (hC n hn1).2.trans (div_le_div_of_nonneg_right (le_max_left _ _)
          hn_pos.le)
    calc
      (1 / (n : ℝ)) *
          |(legsMethodWeight N .bilinear n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j) * f 0 +
            (legsMethodWeight N .bilinear n n j - (1 / 2) * legsSpectralPolyVec N 1 j) * f T|
        ≤ (1 / (n : ℝ)) *
            (|(legsMethodWeight N .bilinear n 0 j - (1 / 2) * legsSpectralPolyVec N 0 j) * f 0| +
              |(legsMethodWeight N .bilinear n n j - (1 / 2) * legsSpectralPolyVec N 1 j) * f T|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ((max C 0 / (n : ℝ)) * M + (max C 0 / (n : ℝ)) * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hc0 hf0 (abs_nonneg _) (by positivity))
            (mul_le_mul hcn hfT (abs_nonneg _) (by positivity))
      _ = (2 * max C 0 * M) * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
  refine ((htrap.sub hinterior).sub hend).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  exact (coordinate_error_decomp .bilinear hT hf_int j hn2).symm

/-- Order-`2` convergence of the bilinear scheme along any `IsLegSSolution` when
$f \in C^2([0, T])$. -/
theorem hasLegSConvergenceOrder_two_bilinear_of_isLegSSolution {N : ℕ} [NeZero N] {T : ℝ}
    (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : IsLegSSolution N T f (f 0 • legsBasisE1 N) c) :
    HasLegSConvergenceOrder N .bilinear T f (f 0 • legsBasisE1 N) c 2 := by
  have hf_int : IntegrableOn f (Set.Icc 0 T) := hf.continuousOn.integrableOn_Icc
  have hf_cont0 : ContinuousWithinAt f (Set.Ici 0) 0 := by
    have h0 := hf.continuousOn 0 ⟨le_rfl, hT.le⟩
    exact h0.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds hT)] with s hs1 hs2
      exact ⟨hs1, hs2⟩)))
  have hf_leb : HasRightLebesguePointAtZero f :=
    hasRightLebesguePointAtZero_of_continuousWithinAt hf_cont0
      ⟨T, hT, (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf_int⟩
  have heq : c T = legsSolution N f T :=
    (eqOn_legsSolution_of_isLegSSolution hT hf_int hf_leb hc).2 ⟨hT.le, le_rfl⟩
  have hord := hasLegSConvergenceOrder_two_bilinear_of_contDiffOn (N := N) hT hf
  rw [hasLegSConvergenceOrder_def] at hord ⊢
  refine hord.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with n
  simp only [legsMethodGlobalError_def, heq]

end ConvergenceRates

/-! ### 4. Sharpness Witnesses ($f(t) = t^2, t^3$), Singular Matrices, and Non-Vacuity -/

section SharpnessAndWitnesses

private lemma legsMethodWeight_zero_coord {N : ℕ} [NeZero N] (m : LegSMethod) (n l : ℕ) :
    legsMethodWeight N m n l ⟨0, NeZero.pos N⟩ = legsMethodDiagWeight m n l 0 := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  rw [legsMethodWeight_def, legsSpectralMap_def, Matrix.mul_assoc, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ k : Fin N, legsEigenV N i₀ k * (WithLp.ofLp (Matrix.toEuclideanLin
      (Matrix.diagonal (fun k : Fin N ↦ legsMethodDiagWeight m n l k.1) * legsEigenVInv N)
      (legsBasisE1 N)) k) =
      legsEigenV N i₀ i₀ * (Matrix.toEuclideanLin
        (Matrix.diagonal (fun k : Fin N ↦ legsMethodDiagWeight m n l k.1) * legsEigenVInv N)
        (legsBasisE1 N) i₀) := by
    refine Finset.sum_eq_single i₀ (fun k _ hk ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
    have hlt : i₀ < k := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h))
    rw [legsEigenV_of_lt hlt, zero_mul]
  have hV00 : legsEigenV N i₀ i₀ = 1 := by
    rw [legsEigenV_apply]
    simp [i₀, legsShiftedLegendre_def]
  have hdiag0 : Matrix.toEuclideanLin
      (Matrix.diagonal (fun k : Fin N ↦ legsMethodDiagWeight m n l k.1) * legsEigenVInv N)
      (legsBasisE1 N) i₀ = legsMethodDiagWeight m n l 0 := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec_diagonal, legsEigenVInv_mulVec_e1]
    simp [i₀]
  rw [hsum, hV00, one_mul, hdiag0]

private lemma sum_range_sq_real (n : ℕ) :
    6 * ∑ l ∈ Finset.range n, ((l : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma sum_range_cube_real (n : ℕ) :
    4 * ∑ l ∈ Finset.range n, ((l : ℝ) ^ 3) = ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma legsMethodDiagWeight_forwardEuler_zero {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    legsMethodDiagWeight .forwardEuler n l 0 = (n : ℝ) / ((n : ℝ) - 1) := by
  have hprod : ∀ m : ℕ, l + 1 ≤ m →
      ∏ r ∈ Finset.Icc (l + 1) (m - 1), (1 - (1 : ℝ) / (r : ℝ)) =
        (l : ℝ) / ((m : ℝ) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        rw [Nat.add_sub_cancel, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
        push_cast
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hl0]
        ring
    | succ m hm ih =>
        have hcc : Finset.Icc (l + 1) m = insert m (Finset.Icc (l + 1) (m - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hcc, Finset.prod_insert (by simp; omega), ih]
        push_cast
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1 : (m : ℝ) - 1 ≠ 0 := by
          linarith [show (2 : ℝ) ≤ m by exact_mod_cast (by omega : 2 ≤ m)]
        field_simp [hm0, hm1]
        ring
  rw [legsMethodDiagWeight_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hln, Nat.cast_zero, zero_add, hprod n (by omega)]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast (by omega : 2 ≤ n)]
  field_simp [hl0, hn1]

private lemma legsMethodDiagWeight_backwardEuler_zero {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    legsMethodDiagWeight .backwardEuler n l 0 = (n : ℝ) / ((n : ℝ) + 1) := by
  have hprod : ∀ m : ℕ, l ≤ m →
      ∏ r ∈ Finset.Icc l m, (1 + (1 : ℝ) / (r : ℝ))⁻¹ = (l : ℝ) / ((m : ℝ) + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        rw [Finset.Icc_self, Finset.prod_singleton]
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hl0, (by positivity : (l : ℝ) + 1 ≠ 0)]
    | succ m hm ih =>
        have hcc : Finset.Icc l (m + 1) = insert (m + 1) (Finset.Icc l m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hcc, Finset.prod_insert (by simp), ih]
        push_cast
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]
  rw [legsMethodDiagWeight_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hln, Nat.cast_zero, zero_add, hprod n hln]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hl0, (by positivity : (n : ℝ) + 1 ≠ 0)]

private lemma legsMethodDiagWeight_approxBilinear_zero {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    legsMethodDiagWeight .approxBilinear n l 0 = 2 * (n : ℝ) / (2 * (n : ℝ) + 1) := by
  have hprod : ∀ m : ℕ, l ≤ m →
      (∏ r ∈ Finset.Icc (l + 1) m, (1 - (1 : ℝ) / (2 * (r : ℝ)))) *
        (∏ r ∈ Finset.Icc l m, (1 + (1 : ℝ) / (2 * (r : ℝ)))⁻¹) =
          (2 * (l : ℝ)) / (2 * (m : ℝ) + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, one_mul, Finset.Icc_self,
          Finset.prod_singleton]
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hl0, (by positivity : 2 * (l : ℝ) + 1 ≠ 0)]
    | succ m hm ih =>
        have hcc1 : Finset.Icc (l + 1) (m + 1) = insert (m + 1) (Finset.Icc (l + 1) m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hcc2 : Finset.Icc l (m + 1) = insert (m + 1) (Finset.Icc l m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hcc1, hcc2, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          show ∀ a b c d : ℝ, (a * b) * (c * d) = (b * d) * (a * c) from fun _ _ _ _ ↦ by ring,
          ih]
        push_cast
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : 2 * (m : ℝ) + 1 ≠ 0),
          (by positivity : 2 * (m : ℝ) + 3 ≠ 0)]
        ring
  rw [legsMethodDiagWeight_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hln, Nat.cast_zero, zero_add, mul_assoc, hprod n hln]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hl0, (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]

private lemma legsMethodDiagWeight_bilinear_zero {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    legsMethodDiagWeight .bilinear n l 0 = 4 * (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2 - 1) := by
  have hprod : ∀ m : ℕ, l + 1 ≤ m →
      (∏ r ∈ Finset.Icc (l + 1) (m - 1), (1 - (1 : ℝ) / (2 * (r : ℝ)))) *
        (∏ r ∈ Finset.Icc (l + 1) m, (1 + (1 : ℝ) / (2 * (r : ℝ)))⁻¹) =
          (2 * (l : ℝ) + 1) * (2 * (m : ℝ)) / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        rw [Nat.add_sub_cancel, Finset.Icc_eq_empty (by omega), Finset.prod_empty, one_mul,
          Finset.Icc_self, Finset.prod_singleton]
        push_cast
        have hden : 2 * ((l : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) l]
        field_simp [(by positivity : (l : ℝ) + 1 ≠ 0), (by positivity : 2 * (l : ℝ) + 3 ≠ 0), hden]
        ring
    | succ m hm ih =>
        have hcc1 : Finset.Icc (l + 1) m = insert m (Finset.Icc (l + 1) (m - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hcc2 : Finset.Icc (l + 1) (m + 1) = insert (m + 1) (Finset.Icc (l + 1) m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hcc1, hcc2, Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp),
          show ∀ a b c d : ℝ, (a * b) * (c * d) = (b * d) * (a * c) from fun _ _ _ _ ↦ by ring,
          ih]
        push_cast
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        rw [show 1 - (1 : ℝ) / (2 * (m : ℝ)) = (2 * (m : ℝ) - 1) / (2 * (m : ℝ)) by
            field_simp [(by positivity : (m : ℝ) ≠ 0)],
          show 1 + (1 : ℝ) / (2 * ((m : ℝ) + 1)) = (2 * (m : ℝ) + 3) / (2 * ((m : ℝ) + 1)) by
            field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring,
          show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring,
          show 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 by ring]
        field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0),
          (by linarith : 2 * (m : ℝ) - 1 ≠ 0), (by positivity : 2 * (m : ℝ) + 1 ≠ 0),
          (by positivity : 2 * (m : ℝ) + 3 ≠ 0)]
  rw [legsMethodDiagWeight_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hln, Nat.cast_zero, zero_add, mul_assoc,
    hprod n (by omega)]
  have h2n_ne : 2 * (n : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ n by exact_mod_cast (by omega : 2 ≤ n)]
  rw [show (l : ℝ) + 1 / 2 = (2 * (l : ℝ) + 1) / 2 by ring,
    show 4 * (n : ℝ) ^ 2 - 1 = (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) by ring]
  field_simp [(by positivity : 2 * (l : ℝ) + 1 ≠ 0), h2n_ne, (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]
  norm_num

private lemma legsSolution_sq_zero_coord {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T) :
    legsSolution N (fun t ↦ t ^ 2) T ⟨0, NeZero.pos N⟩ = T ^ 2 / 3 := by
  rw [legsSolution_apply_zero_coord, legsDiagSolution_of_ne_zero N _ _ hT.ne']
  simp only [pow_zero, one_mul, zero_add, pow_one, integral_pow,
    zero_pow (by norm_num : 3 ≠ 0), sub_zero]
  push_cast; field_simp [hT.ne']; ring

private lemma legsSolution_cube_zero_coord {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T) :
    legsSolution N (fun t ↦ t ^ 3) T ⟨0, NeZero.pos N⟩ = T ^ 3 / 4 := by
  rw [legsSolution_apply_zero_coord, legsDiagSolution_of_ne_zero N _ _ hT.ne']
  simp only [pow_zero, one_mul, zero_add, pow_one, integral_pow,
    zero_pow (by norm_num : 4 ≠ 0), sub_zero]
  push_cast; field_simp [hT.ne']; ring

/-- Sharpness lower bound for `f(t) = t^2` (Section 5 remark): for every dimension $N \ge 1$,
terminal time $T > 0$, `m ≠ .bilinear`, and $n \ge 2$, the global error norm satisfies
$\frac{T^2}{6n} \le \|e_n\|$. -/
theorem abs_one_div_le_legsMethodGlobalError_sq {N : ℕ} [NeZero N] {m : LegSMethod}
    (hm : m ≠ .bilinear) {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    T ^ 2 / (6 * (n : ℝ)) ≤
      ‖legsMethodGlobalError N m T (fun t : ℝ ↦ t ^ 2)
        ((0 : ℝ) ^ 2 • legsBasisE1 N) (legsSolution N (fun t : ℝ ↦ t ^ 2)) n‖ := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  have hn1 : 1 ≤ n := by omega
  have hnne : (n : ℝ) ≠ 0 := by positivity
  have hcoord_le :
      |legsMethodGlobalError N m T f (f 0 • legsBasisE1 N) (legsSolution N f) n i₀| ≤
        ‖legsMethodGlobalError N m T f (f 0 • legsBasisE1 N) (legsSolution N f) n‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (legsMethodGlobalError N m T f (f 0 • legsBasisE1 N) (legsSolution N f) n)
        i₀
  refine le_trans ?_ hcoord_le
  rw [legsMethodGlobalError_def, PiLp.sub_apply, legsSolution_sq_zero_coord hT,
    legsMethodIterate_eq_quadrature N m T f hn1, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  have hsum_eq :
      ∑ l ∈ Finset.range (n + 1), (f ((l : ℝ) * (T / (n : ℝ))) • legsMethodWeight N m n l) i₀ =
        (T ^ 2 / (n : ℝ) ^ 2) * ∑ l ∈ Finset.range (n + 1),
          (l : ℝ) ^ 2 * legsMethodDiagWeight m n l 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, legsMethodWeight_zero_coord]
    dsimp only [f]
    ring
  rw [hsum_eq]
  cases m with
  | bilinear => exact (hm rfl).elim
  | forwardEuler =>
      have hsum_w :
          ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 * legsMethodDiagWeight .forwardEuler n l 0 =
            ((n : ℝ) / ((n : ℝ) - 1)) * ∑ l ∈ Finset.range n, (l : ℝ) ^ 2 := by
        have hIco : Finset.Ico (0 + 1) n = Finset.Icc 1 (n - 1) := by
          ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [Finset.sum_range_succ, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n),
          show legsMethodDiagWeight .forwardEuler n n 0 = 0 by
            simp [legsMethodDiagWeight_def, Nat.pos_iff_ne_zero.mp hn1],
          mul_zero, add_zero, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
        simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add, hIco]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [legsMethodDiagWeight_forwardEuler_zero (Finset.mem_Icc.mp hl).1
          (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hl).2 (Nat.sub_lt hn1 zero_lt_one))]; ring
      have hsq6 := sum_range_sq_real n
      have hdiff : T ^ 2 / 3 - (1 / (n : ℝ)) * ((T ^ 2 / (n : ℝ) ^ 2) *
          (((n : ℝ) / ((n : ℝ) - 1)) * ∑ l ∈ Finset.range n, (l : ℝ) ^ 2)) =
          T ^ 2 / (6 * (n : ℝ)) := by
        have h_n1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
        have hsum_v : ∑ l ∈ Finset.range n, (l : ℝ) ^ 2 =
            (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by linarith
        rw [hsum_v]; field_simp [hnne, h_n1]; ring
      rw [hsum_w, hdiff, abs_of_pos (by positivity)]
  | backwardEuler =>
      have hsum_w :
          ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 * legsMethodDiagWeight .backwardEuler n l 0 =
            ((n : ℝ) / ((n : ℝ) + 1)) * ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
        simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hI := Finset.mem_Ico.mp hl
        rw [legsMethodDiagWeight_backwardEuler_zero hI.1 (Nat.lt_succ_iff.mp hI.2)]; ring
      have hsq6 := sum_range_sq_real (n + 1)
      have hdiff : T ^ 2 / 3 - (1 / (n : ℝ)) * ((T ^ 2 / (n : ℝ) ^ 2) *
          (((n : ℝ) / ((n : ℝ) + 1)) * ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2)) =
          -(T ^ 2 / (6 * (n : ℝ))) := by
        have hsum_v : ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 =
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
              (2 * ((n + 1 : ℕ) : ℝ) - 1) / 6 := by linarith
        rw [hsum_v]; push_cast; field_simp [hnne, (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      rw [hsum_w, hdiff, abs_neg, abs_of_pos (by positivity)]
  | approxBilinear =>
      have hsum_w :
          ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 * legsMethodDiagWeight .approxBilinear n l 0 =
            (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) * ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
        simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hI := Finset.mem_Ico.mp hl
        rw [legsMethodDiagWeight_approxBilinear_zero hI.1 (Nat.lt_succ_iff.mp hI.2)]; ring
      have hsq6 := sum_range_sq_real (n + 1)
      have hdiff : T ^ 2 / 3 - (1 / (n : ℝ)) * ((T ^ 2 / (n : ℝ) ^ 2) *
          ((2 * (n : ℝ) / (2 * (n : ℝ) + 1)) * ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2)) =
          -(T ^ 2 / (3 * (n : ℝ))) := by
        have hsum_v : ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 =
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
              (2 * ((n + 1 : ℕ) : ℝ) - 1) / 6 := by linarith
        rw [hsum_v]; push_cast; field_simp [hnne, (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]; ring
      rw [hsum_w, hdiff, abs_neg, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hT, show (0 : ℝ) < (n : ℝ) by positivity]
  | zoh =>
      have hsum_w :
          ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 2 * legsMethodDiagWeight .zoh n l 0 =
            ∑ l ∈ Finset.range n, (l : ℝ) ^ 2 := by
        rw [Finset.sum_range_succ, show legsMethodDiagWeight .zoh n n 0 = 0 by
          simp [legsMethodDiagWeight_def], mul_zero, add_zero]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [legsMethodDiagWeight_def]; dsimp only
        rw [ite_eq_left (Finset.mem_range.mp hl), pow_one, pow_one]
        have h1 : (n : ℝ) * (((l : ℝ) + 1) / (n : ℝ) - (l : ℝ) / (n : ℝ)) = 1 := by
          field_simp [hnne]; ring
        rw [h1, mul_one]
      have hsq6 := sum_range_sq_real n
      have hdiff : T ^ 2 / 3 - (1 / (n : ℝ)) * ((T ^ 2 / (n : ℝ) ^ 2) *
          ∑ l ∈ Finset.range n, (l : ℝ) ^ 2) = T ^ 2 * (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2) := by
        have hsum_v : ∑ l ∈ Finset.range n, (l : ℝ) ^ 2 =
            (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by linarith
        rw [hsum_v]; field_simp [hnne]; ring
      have hzoh_pos : 0 < T ^ 2 * (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2) :=
        div_pos (mul_pos (sq_pos_of_pos hT) (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]))
          (by positivity)
      rw [hsum_w, hdiff, abs_of_pos hzoh_pos]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : 6 * (n : ℝ) ^ 2 ≤ (3 * (n : ℝ) - 1) * (6 * (n : ℝ)) := by
        nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
      nlinarith [sq_pos_of_pos hT]

/-- Asymptotic $\Omega(1/n)$ lower bound for `f(t) = t^2` when `m ≠ .bilinear`. -/
theorem isBigO_one_div_legsMethodGlobalError_sq {N : ℕ} [NeZero N] {m : LegSMethod}
    (hm : m ≠ .bilinear) {T : ℝ} (hT : 0 < T) :
    (fun n : ℕ ↦ 1 / (n : ℝ)) =O[Filter.atTop]
      legsMethodGlobalError N m T (fun t : ℝ ↦ t ^ 2) ((0 : ℝ) ^ 2 • legsBasisE1 N)
        (legsSolution N (fun t : ℝ ↦ t ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound (6 / T ^ 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hle := abs_one_div_le_legsMethodGlobalError_sq (N := N) hm hT hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 6 / T ^ 2)
  refine le_trans ?_ hmul
  field_simp [hT.ne']
  exact le_rfl

/-- Sharpness lower bound for the bilinear method on `f(t) = t^3` (Section 5 remark): for every
dimension $N \ge 1$, terminal time $T > 0$, and $n \ge 1$, $\frac{T^3}{16n^2} \le \|e_n\|$. -/
theorem abs_one_div_sq_le_legsMethodGlobalError_bilinear_cube {N : ℕ} [NeZero N] {T : ℝ}
    (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) :
    T ^ 3 / (16 * (n : ℝ) ^ 2) ≤
      ‖legsMethodGlobalError N .bilinear T (fun t : ℝ ↦ t ^ 3)
        ((0 : ℝ) ^ 3 • legsBasisE1 N) (legsSolution N (fun t : ℝ ↦ t ^ 3)) n‖ := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  let f : ℝ → ℝ := fun t ↦ t ^ 3
  have hnne : (n : ℝ) ≠ 0 := by positivity
  have hcoord_le :
      |legsMethodGlobalError N .bilinear T f (f 0 • legsBasisE1 N) (legsSolution N f) n i₀| ≤
        ‖legsMethodGlobalError N .bilinear T f (f 0 • legsBasisE1 N) (legsSolution N f) n‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (legsMethodGlobalError N .bilinear T f (f 0 • legsBasisE1 N)
        (legsSolution N f) n) i₀
  refine le_trans ?_ hcoord_le
  rw [legsMethodGlobalError_def, PiLp.sub_apply, legsSolution_cube_zero_coord hT,
    legsMethodIterate_eq_quadrature N .bilinear T f hn, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hsum_eq :
      ∑ l ∈ Finset.range (n + 1),
          (f ((l : ℝ) * (T / (n : ℝ))) • legsMethodWeight N .bilinear n l) i₀ =
        (T ^ 3 / (n : ℝ) ^ 3) * ∑ l ∈ Finset.range (n + 1),
          (l : ℝ) ^ 3 * legsMethodDiagWeight .bilinear n l 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, legsMethodWeight_zero_coord]
    dsimp only [f]
    ring
  have hsum_w :
      ∑ l ∈ Finset.range (n + 1), (l : ℝ) ^ 3 * legsMethodDiagWeight .bilinear n l 0 =
        (4 * (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2 - 1)) * (∑ l ∈ Finset.range n, (l : ℝ) ^ 3) +
          (n : ℝ) ^ 3 * ((n : ℝ) / (2 * (n : ℝ) + 1)) := by
    rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hIco : Finset.Ico (0 + 1) n = Finset.Icc 1 (n - 1) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn,
        Finset.sum_eq_sum_Ico_succ_bot hn]
      simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_add, hIco]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [legsMethodDiagWeight_bilinear_zero (Finset.mem_Icc.mp hl).1
        (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hl).2 (Nat.sub_lt hn zero_lt_one))]; ring
    · rw [legsMethodDiagWeight_def]; dsimp only
      rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hn), ite_eq_right (lt_irrefl n), ite_eq_left rfl]
      congr 1
      field_simp [hnne, (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]
      ring
  have hcube4 := sum_range_cube_real n
  have hden_ne : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hdiff : T ^ 3 / 4 - (1 / (n : ℝ)) * ((T ^ 3 / (n : ℝ) ^ 3) *
      ((4 * (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2 - 1)) * (∑ l ∈ Finset.range n, (l : ℝ) ^ 3) +
        (n : ℝ) ^ 3 * ((n : ℝ) / (2 * (n : ℝ) + 1)))) =
      -(T ^ 3 / (4 * (4 * (n : ℝ) ^ 2 - 1))) := by
    have hsum_v : ∑ l ∈ Finset.range n, (l : ℝ) ^ 3 = ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 / 4 := by
      linarith
    rw [hsum_v]
    field_simp [hnne, hden_ne, (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]
    ring
  rw [hsum_eq, hsum_w, hdiff, abs_neg,
    abs_of_pos (div_pos (pow_pos hT 3) (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]))]
  rw [div_le_div_iff₀ (by positivity) (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])]
  nlinarith [pow_pos hT 3, show (1 : ℝ) ≤ n by exact_mod_cast hn]

/-- Asymptotic $\Omega(1/n^2)$ lower bound for the bilinear method on `f(t) = t^3`. -/
theorem isBigO_one_div_sq_legsMethodGlobalError_bilinear_cube {N : ℕ} [NeZero N] {T : ℝ}
    (hT : 0 < T) :
    (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) =O[Filter.atTop]
      legsMethodGlobalError N .bilinear T (fun t : ℝ ↦ t ^ 3) ((0 : ℝ) ^ 3 • legsBasisE1 N)
        (legsSolution N (fun t : ℝ ↦ t ^ 3)) := by
  refine Asymptotics.IsBigO.of_bound (16 / T ^ 3) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hle := abs_one_div_sq_le_legsMethodGlobalError_bilinear_cube (N := N) hT hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 16 / T ^ 3)
  refine le_trans ?_ hmul
  field_simp [hT.ne']
  exact le_rfl

/-- Counterexample witness for the matrix invertibility remark in `\label{lem:numsol_linear}`
(`template.tex:1192`): for every dimension `N ≥ 2` and `n ≥ 2`, the forward Euler matrix product
$Q_n = \prod_{j=1}^{n-1} (I - \frac{1}{j+1} A)$ is singular (`¬ IsUnit`). -/
theorem not_isUnit_legsForwardEulerPrefix {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUnit (((List.range' 1 (n - 1)).map fun (j : ℕ) ↦
      (1 - (1 / ((j : ℝ) + 1)) • legsMatrixA N)).prod) := by
  have hsing : ¬ IsUnit (1 - (1 / ((1 : ℝ) + 1)) • legsMatrixA N) := by
    rw [one_sub_smul_legsMatrixA_eq_legsSpectralMap, isUnit_legsSpectralMap_iff, not_forall]
    refine ⟨⟨1, hN⟩, ?_⟩
    norm_num
  have hlen : n - 1 = (n - 2) + 1 := by omega
  rw [hlen, List.range'_succ, List.map_cons, List.prod_cons, Nat.cast_one,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff]
  intro hunit
  exact hsing ((Matrix.isUnit_iff_isUnit_det _).mpr hunit.1)

/-- Counterexample witness for the matrix invertibility remark in `\label{lem:numsol_linear}`
(`template.tex:1192`): for every dimension `N ≥ 2` and `n ≥ 1`, the bilinear matrix product
$\tilde{Q}_n = \prod_{j=1}^{n} (I - \frac{1}{2j} A)$ is singular (`¬ IsUnit`). -/
theorem not_isUnit_legsBilinearPrefix {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsUnit (((List.range' 1 n).map fun (j : ℕ) ↦
      (1 - (1 / (2 * (j : ℝ))) • legsMatrixA N)).prod) := by
  have hsing : ¬ IsUnit (1 - (1 / (2 * (1 : ℝ))) • legsMatrixA N) := by
    rw [one_sub_smul_legsMatrixA_eq_legsSpectralMap, isUnit_legsSpectralMap_iff, not_forall]
    refine ⟨⟨1, hN⟩, ?_⟩
    norm_num
  have hlen : n = (n - 1) + 1 := by omega
  rw [hlen, List.range'_succ, List.map_cons, List.prod_cons, Nat.cast_one,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff]
  intro hunit
  exact hsing ((Matrix.isUnit_iff_isUnit_det _).mpr hunit.1)

/-- Non-vacuous $N = 2$ non-smooth bounded-variation benchmark (Figure 1c, $f(t) = \sqrt{t}$ on
$[0, 2]$): `IsLegSSolution` and `HasLegSConvergenceOrder ... 1` both hold for every method `m`. -/
theorem hasLegSConvergenceOrder_one_sqrt_two_dim (m : LegSMethod) :
    IsLegSSolution 2 2 Real.sqrt (Real.sqrt 0 • legsBasisE1 2) (legsSolution 2 Real.sqrt) ∧
      HasLegSConvergenceOrder 2 m 2 Real.sqrt (Real.sqrt 0 • legsBasisE1 2)
        (legsSolution 2 Real.sqrt) 1 := by
  have hmono : MonotoneOn Real.sqrt (Set.Icc 0 2) := fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h
  have hbdd : ∀ x ∈ Set.Icc (0 : ℝ) 2, |Real.sqrt x| ≤ Real.sqrt 2 := fun _ hx ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hx.2
  have hbv : BoundedVariationOn Real.sqrt (Set.Icc 0 2) := hmono.boundedVariationOn hbdd
  have hf_int : IntegrableOn Real.sqrt (Set.Icc 0 2) :=
    Real.continuous_sqrt.continuousOn.integrableOn_Icc
  have hf_leb : HasRightLebesguePointAtZero Real.sqrt :=
    hasRightLebesguePointAtZero_of_continuousWithinAt Real.continuous_sqrt.continuousWithinAt
      ⟨2, by norm_num, Real.continuous_sqrt.intervalIntegrable 0 2⟩
  exact ⟨legsSolution_isLegSSolution (N := 2) (T := 2) (by norm_num) hf_int hf_leb,
    hasLegSConvergenceOrder_one_of_boundedVariationOn (N := 2) m (by norm_num) hbv⟩

/-- Non-vacuous $N = 2$ smooth benchmark ($f(t) = 1 + t^3$ on $[0, 2]$, nonzero initial state
$c_0 = e_1$): `IsLegSSolution` and order-`2` bilinear convergence both hold. -/
theorem hasLegSConvergenceOrder_two_bilinear_one_add_cube_two_dim :
    let f : ℝ → ℝ := fun t ↦ 1 + t ^ 3
    IsLegSSolution 2 2 f (f 0 • legsBasisE1 2) (legsSolution 2 f) ∧
      HasLegSConvergenceOrder 2 .bilinear 2 f (f 0 • legsBasisE1 2) (legsSolution 2 f) 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 + t ^ 3
  have hf_c2 : ContDiffOn ℝ 2 f (Set.Icc 0 2) :=
    (contDiff_const.add (contDiff_id.pow 3)).contDiffOn
  have hf_int : IntegrableOn f (Set.Icc 0 2) := hf_c2.continuousOn.integrableOn_Icc
  have hf_leb : HasRightLebesguePointAtZero f :=
    hasRightLebesguePointAtZero_of_continuousWithinAt
      (continuous_const.add (continuous_pow 3)).continuousWithinAt
      ⟨2, by norm_num, hf_c2.continuousOn.intervalIntegrable_of_Icc (by norm_num)⟩
  exact ⟨legsSolution_isLegSSolution (N := 2) (T := 2) (by norm_num) hf_int hf_leb,
    hasLegSConvergenceOrder_two_bilinear_of_contDiffOn (N := 2) (by norm_num) hf_c2⟩

end SharpnessAndWitnesses

end Papers.arxiv_2412_08595
