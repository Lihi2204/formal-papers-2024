module

/- Source paper attribution (adapted work):
   Adapted from: Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   "Numerical Analysis of HiPPO-LegS ODE for Deep State Space Models",
   arXiv:2412.08595 (v2, 2025-06-09), https://arxiv.org/abs/2412.08595v2.
   Copyright (c) 2025 Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2412_08595.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# HiPPO-LegS Discretizations, Quadrature Representation, and Polynomial Bounds

Defines the five HiPPO-LegS discretization schemes from Section 2 of `arXiv:2412.08595v2`,
local/global errors, convergence order predicates, the $N = 1$ non-vanishing LTE example, the
exact quadrature representation and endpoint bounds, and fixed-degree polynomial interpolation with
$O(1/n)$ and $O(1/n^2)$ bounds on $[0, 1]$ under standard Lean axioms.

## Main declarations

* **Methods & error**: `LegSMethod`, `legsMethodStep`, `legsMethodStep_def`,
  `legsMethodIterate`, `legsMethodIterate_zero`, `legsMethodIterate_succ`, `legsMethodLTE`,
  `legsMethodLTE_def`, `legsMethodGlobalError`, `legsMethodGlobalError_def`,
  `IsConvergentLegSMethod`, `HasLegSConvergenceOrder`.
* **1D approximate bilinear LTE**: `legsMethodStep_approxBilinear_oneDim`,
  `approxBilinear_oneDim_step`, `isLegSSolution_linear_oneDim`, `approxBilinear_oneDim_lte_linear`,
  `approxBilinear_oneDim_lte_linear_ne_zero`.
* **Quadrature & interpolation**: `legsMethodDiagWeight`, `legsMethodDiagWeight_def`,
  `legsMethodWeight`, `legsMethodWeight_def`, `legsMethodIterate_eq_quadrature`,
  `exists_bound_legsMethodWeight_endpoints`, `legsInterpPoly`, `legsInterpPoly_def`,
  `natDegree_legsInterpPoly_le`, `legsInterpCompPoly`, `legsInterpCompPoly_def`,
  `legsInterpVecPoly`, `legsInterpVecPoly_def`, `legsInterpVecPoly_apply`,
  `natDegree_legsInterpCompPoly_le`, `eval_legsInterpCompPoly_eq_legsMethodWeight`,
  `exists_bound_eval_legsInterpCompPoly_sub`, `exists_bound_eval_legsInterpCompPoly_bilinear_sub`,
  `tendsto_eval_legsInterpCompPoly`, `tendsto_legsInterpVecPoly`.

## Source correspondence

`template.tex` (`arXiv:2412.08595v2`):
* Section 2: `LegSMethod`–`HasLegSConvergenceOrder`.
* Section 4.1: `approxBilinear_oneDim_*`.
* Section 4.2:
  `legsMethodDiagWeight`–`exists_bound_legsMethodWeight_endpoints`.
* Section 4.3 & Section 5:
  `legsInterpPoly`–`tendsto_legsInterpVecPoly`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Polynomial
open scoped BigOperators Interval NNReal

namespace Papers.arxiv_2412_08595

/-! ### 1. Discretization Methods, Local Truncation Error, and Global Convergence -/

section DiscretizationDefs

/-- The five numerical discretization schemes for the HiPPO-LegS ODE. -/
inductive LegSMethod
  | forwardEuler | backwardEuler | bilinear | approxBilinear | zoh
  deriving DecidableEq, Repr

/-- Exact one-step update map `c^k ↦ c^{k+1}` on a uniform mesh of `n` steps over `[0, T]`
(`h = T / n`, `f^k = f (k * h)`). Singular `1 / 0` terms at `k = 0` are zeroed out. -/
noncomputable def legsMethodStep (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ) (n k : ℕ)
    (c : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let h : ℝ := T / (n : ℝ)
  match m with
  | .backwardEuler => Matrix.toEuclideanLin (1 + (1 / ((k : ℝ) + 1)) • legsMatrixA N)⁻¹
      (c + (1 / ((k : ℝ) + 1)) • (f (((k + 1 : ℕ) : ℝ) * h) • legsVecB N))
  | .forwardEuler => if k = 0 then c else Matrix.toEuclideanLin
      (1 - (1 / (k : ℝ)) • legsMatrixA N) c + (1 / (k : ℝ)) • (f ((k : ℝ) * h) • legsVecB N)
  | .bilinear => if k = 0 then Matrix.toEuclideanLin (1 + (1 / 2 : ℝ) • legsMatrixA N)⁻¹
        (c + (1 / 2 : ℝ) • (f (((1 : ℕ) : ℝ) * h) • legsVecB N))
      else Matrix.toEuclideanLin (1 + (1 / (2 * ((k : ℝ) + 1))) • legsMatrixA N)⁻¹
        (Matrix.toEuclideanLin (1 - (1 / (2 * (k : ℝ))) • legsMatrixA N) c +
          ((1 / (2 * (k : ℝ))) * f ((k : ℝ) * h) +
            (1 / (2 * ((k : ℝ) + 1))) * f (((k + 1 : ℕ) : ℝ) * h)) • legsVecB N)
  | .approxBilinear => Matrix.toEuclideanLin (1 + (1 / (2 * ((k : ℝ) + 1))) • legsMatrixA N)⁻¹
      (Matrix.toEuclideanLin (1 - (1 / (2 * ((k : ℝ) + 1))) • legsMatrixA N) c +
        (1 / ((k : ℝ) + 1)) • (f (((k + 1 : ℕ) : ℝ) * h) • legsVecB N))
  | .zoh => if k = 0 then Matrix.toEuclideanLin (legsMatrixA N)⁻¹ (f 0 • legsVecB N)
      else let E := NormedSpace.exp (Real.log ((k : ℝ) / ((k : ℝ) + 1)) • legsMatrixA N)
        Matrix.toEuclideanLin E c +
          Matrix.toEuclideanLin ((legsMatrixA N)⁻¹ * (1 - E)) (f ((k : ℝ) * h) • legsVecB N)

/-- Definitional equation for `legsMethodStep`. -/
theorem legsMethodStep_def (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ) (n k : ℕ)
    (c : EuclideanSpace ℝ (Fin N)) :
    legsMethodStep N m T f n k c = let h : ℝ := T / (n : ℝ)
      match m with
      | .backwardEuler => Matrix.toEuclideanLin (1 + (1 / ((k : ℝ) + 1)) • legsMatrixA N)⁻¹
          (c + (1 / ((k : ℝ) + 1)) • (f (((k + 1 : ℕ) : ℝ) * h) • legsVecB N))
      | .forwardEuler => if k = 0 then c else Matrix.toEuclideanLin
          (1 - (1 / (k : ℝ)) • legsMatrixA N) c + (1 / (k : ℝ)) • (f ((k : ℝ) * h) • legsVecB N)
      | .bilinear => if k = 0 then Matrix.toEuclideanLin (1 + (1 / 2 : ℝ) • legsMatrixA N)⁻¹
            (c + (1 / 2 : ℝ) • (f (((1 : ℕ) : ℝ) * h) • legsVecB N))
          else Matrix.toEuclideanLin (1 + (1 / (2 * ((k : ℝ) + 1))) • legsMatrixA N)⁻¹
            (Matrix.toEuclideanLin (1 - (1 / (2 * (k : ℝ))) • legsMatrixA N) c +
              ((1 / (2 * (k : ℝ))) * f ((k : ℝ) * h) +
                (1 / (2 * ((k : ℝ) + 1))) * f (((k + 1 : ℕ) : ℝ) * h)) • legsVecB N)
      | .approxBilinear =>
          Matrix.toEuclideanLin (1 + (1 / (2 * ((k : ℝ) + 1))) • legsMatrixA N)⁻¹
            (Matrix.toEuclideanLin (1 - (1 / (2 * ((k : ℝ) + 1))) • legsMatrixA N) c +
              (1 / ((k : ℝ) + 1)) • (f (((k + 1 : ℕ) : ℝ) * h) • legsVecB N))
      | .zoh => if k = 0 then Matrix.toEuclideanLin (legsMatrixA N)⁻¹ (f 0 • legsVecB N)
          else let E := NormedSpace.exp (Real.log ((k : ℝ) / ((k : ℝ) + 1)) • legsMatrixA N)
            Matrix.toEuclideanLin E c +
              Matrix.toEuclideanLin ((legsMatrixA N)⁻¹ * (1 - E))
                (f ((k : ℝ) * h) • legsVecB N) := rfl

/-- `k`-th iterate `c^k` of discretization method `m` starting from `c₀` with `h = T / n`. -/
noncomputable def legsMethodIterate (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => c₀
  | k + 1 => legsMethodStep N m T f n k (legsMethodIterate N m T f c₀ n k)

/-- At step `0`, `legsMethodIterate` returns `c₀`. -/
@[simp, grind =] theorem legsMethodIterate_zero (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) : legsMethodIterate N m T f c₀ n 0 = c₀ := rfl

/-- Successor step of `legsMethodIterate`. -/
@[simp, grind =] theorem legsMethodIterate_succ (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (n k : ℕ) : legsMethodIterate N m T f c₀ n (k + 1) =
      legsMethodStep N m T f n k (legsMethodIterate N m T f c₀ n k) := rfl

/-- Local truncation error $T_k = \frac{c(t_{k+1}) - c_{\mathrm{step}}(c(t_k))}{h}$. -/
noncomputable def legsMethodLTE (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (n k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (T / (n : ℝ))⁻¹ • (c (((k + 1 : ℕ) : ℝ) * (T / (n : ℝ))) -
    legsMethodStep N m T f n k (c ((k : ℝ) * (T / (n : ℝ)))))

/-- Definitional equation for `legsMethodLTE`. -/
theorem legsMethodLTE_def (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (n k : ℕ) : legsMethodLTE N m T f c n k =
      let h : ℝ := T / (n : ℝ)
      h⁻¹ • (c (((k + 1 : ℕ) : ℝ) * h) - legsMethodStep N m T f n k (c ((k : ℝ) * h))) := rfl

/-- Global error $e_n = c(T) - c^n$ at terminal time `T` after `n` discretization steps. -/
noncomputable def legsMethodGlobalError (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (c : ℝ → EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    EuclideanSpace ℝ (Fin N) := c T - legsMethodIterate N m T f c₀ n n

/-- Definitional equation for `legsMethodGlobalError`. -/
theorem legsMethodGlobalError_def (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (c : ℝ → EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    legsMethodGlobalError N m T f c₀ c n = c T - legsMethodIterate N m T f c₀ n n := rfl

/-- A method `m` is convergent along `c` with initialization `c₀` if $\|c(T) - c^n\| \to 0$. -/
def IsConvergentLegSMethod (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (c : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ ‖legsMethodGlobalError N m T f c₀ c n‖) Filter.atTop (nhds 0)

/-- Definitional characterization of `IsConvergentLegSMethod`. -/
theorem isConvergentLegSMethod_def (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (c : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsConvergentLegSMethod N m T f c₀ c ↔ Filter.Tendsto (fun n : ℕ ↦
      ‖legsMethodGlobalError N m T f c₀ c n‖) Filter.atTop (nhds 0) := Iff.rfl

/-- `IsConvergentLegSMethod` holds iff the endpoint iterates converge to `c T`. -/
theorem isConvergentLegSMethod_iff_tendsto (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin N)) (c : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsConvergentLegSMethod N m T f c₀ c ↔ Filter.Tendsto
      (fun n : ℕ ↦ legsMethodIterate N m T f c₀ n n) Filter.atTop (nhds (c T)) := by
  rw [isConvergentLegSMethod_def]; conv_rhs => rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [legsMethodGlobalError_def, norm_sub_rev]

/-- A method `m` has convergence order `p` if $\|c(T) - c^n\| = O(1 / n^p)$. -/
def HasLegSConvergenceOrder (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ) (c₀ :
    EuclideanSpace ℝ (Fin N)) (c : ℝ → EuclideanSpace ℝ (Fin N)) (p : ℝ) : Prop :=
  legsMethodGlobalError N m T f c₀ c =O[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p

/-- Definitional characterization of `HasLegSConvergenceOrder`. -/
theorem hasLegSConvergenceOrder_def (N : ℕ) (m : LegSMethod) (T : ℝ) (f : ℝ → ℝ) (c₀ :
    EuclideanSpace ℝ (Fin N)) (c : ℝ → EuclideanSpace ℝ (Fin N)) (p : ℝ) :
    HasLegSConvergenceOrder N m T f c₀ c p ↔ legsMethodGlobalError N m T f c₀ c =O[Filter.atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p := Iff.rfl

/-- Any positive convergence order `0 < p` implies `IsConvergentLegSMethod`. -/
theorem HasLegSConvergenceOrder.isConvergentLegSMethod {N : ℕ} {m : LegSMethod} {T : ℝ}
    {f : ℝ → ℝ} {c₀ : EuclideanSpace ℝ (Fin N)} {c : ℝ → EuclideanSpace ℝ (Fin N)} {p : ℝ}
    (hp : 0 < p) (hord : HasLegSConvergenceOrder N m T f c₀ c p) :
    IsConvergentLegSMethod N m T f c₀ c := tendsto_zero_iff_norm_tendsto_zero.mp
  (hord.trans_tendsto (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp
    tendsto_natCast_atTop_atTop)))

end DiscretizationDefs

/-! ### 2. Section 4.1: One-Dimensional Approximate Bilinear Non-Vanishing LTE -/

section OneDimApproxBilinear

/-- For `N = 1`, the approximate bilinear one-step update simplifies to the scalar recurrence
$c^{k+1}_0 = \frac{2k+1}{2k+3} c^k_0 + \frac{2}{2k+3} f((k+1)h)$. -/
theorem legsMethodStep_approxBilinear_oneDim (T : ℝ) (f : ℝ → ℝ) (n k : ℕ)
    (c : EuclideanSpace ℝ (Fin 1)) : legsMethodStep 1 .approxBilinear T f n k c 0 =
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 3)) * c 0 +
        (2 / (2 * (k : ℝ) + 3)) * f (((k + 1 : ℕ) : ℝ) * (T / (n : ℝ))) := by
  have hsp : ∀ (φ : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      Matrix.toEuclideanLin (legsSpectralMap 1 φ) x 0 = φ 0 * x 0 := fun φ x ↦ by
    have hVInv : (legsEigenV 1 * legsEigenVInv 1) 0 0 = 1 := by
      rw [legsEigenV_mul_legsEigenVInv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_one] at hVInv
    rw [legsSpectralMap_def, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq]; linear_combination (φ 0 * x 0) * hVInv
  rw [legsMethodStep_def]; dsimp only
  rw [one_add_smul_legsMatrixA_inv_eq_legsSpectralMap (N := 1) (fun _ ↦ by positivity),
    one_sub_smul_legsMatrixA_eq_legsSpectralMap, hsp, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hsp, legsVecB_apply]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add, mul_zero,
    Real.sqrt_one, mul_one]
  field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : 2 * (k : ℝ) + 3 ≠ 0)]; ring

/-- Explicit scalar recurrence for `N = 1` approximate bilinear iterates. -/
theorem approxBilinear_oneDim_step (T : ℝ) (f : ℝ → ℝ) (c₀ : EuclideanSpace ℝ (Fin 1)) (n k : ℕ) :
    legsMethodIterate 1 .approxBilinear T f c₀ n (k + 1) 0 =
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 3)) * legsMethodIterate 1 .approxBilinear T f c₀ n k 0 +
        (2 / (2 * (k : ℝ) + 3)) * f (((k + 1 : ℕ) : ℝ) * (T / (n : ℝ))) :=
  legsMethodStep_approxBilinear_oneDim T f n k _

/-- For `N = 1` and linear input `f(x) = a * x`, `c(t) = (a / 2) * t` is an `IsLegSSolution`. -/
theorem isLegSSolution_linear_oneDim (T a : ℝ) :
    let c : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (a / 2) * t
    IsLegSSolution 1 T (fun x ↦ a * x) 0 c := by
  intro c; rw [isLegSSolution_iff]
  refine ⟨((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_const.mul continuous_id)).continuousOn, ?_, ?_,
    by ext j; simp [c]⟩
  · rw [isAbsolutelyContinuousOnIoc_def]; intro ε _
    exact (LipschitzWith.of_dist_le_mul (K := ⟨|a / 2|, abs_nonneg _⟩) fun t₁ t₂ ↦ by
      rw [PiLp.dist_eq_of_L2]; simp only [Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.dist_eq]; dsimp only [c, PiLp.toLp_apply]
      rw [sq_abs, Real.sqrt_sq_eq_abs, ← mul_sub, abs_mul]; exact le_rfl
      ).lipschitzOnWith.absolutelyContinuousOnInterval
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hc_smul : c = fun s : ℝ ↦ s • (WithLp.toLp 2 fun _ : Fin 1 ↦ a / 2) :=
      by ext s j; simp [c, mul_comm]
    rw [hc_smul, show deriv (fun s : ℝ ↦ s • (WithLp.toLp 2 fun _ : Fin 1 ↦ a / 2)) t =
        WithLp.toLp 2 fun _ : Fin 1 ↦ a / 2 by simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const (WithLp.toLp 2 fun _ : Fin 1 ↦ a / 2)).deriv]
    ext j; rw [Fin.eq_zero j]
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, legsMatrixA_apply, lt_irrefl, ↓reduceIte,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add, legsVecB_apply, mul_zero,
      Real.sqrt_one, mul_one, mul_comm t]; field_simp [ht.1.ne']; ring

/-- For `N = 1`, `T > 0`, `n ≥ 1`, and `f(x) = a * x`, the step-`0` local truncation error of
`approxBilinear` along `c(t) 0 = (a / 2) * t` equals `-a / 6`. -/
theorem approxBilinear_oneDim_lte_linear {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    let c : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (a / 2) * t
    legsMethodLTE 1 .approxBilinear T (fun x ↦ a * x) c n 0 0 = -a / 6 := by
  intro c; rw [legsMethodLTE_def]; dsimp only; rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    legsMethodStep_approxBilinear_oneDim]
  simp only [c, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_one, one_mul]
  field_simp [(div_pos hT (Nat.cast_pos.mpr hn)).ne']; ring

/-- Whenever `a ≠ 0`, the step-`0` LTE of `approxBilinear` on `f(x) = a * x` is nonzero. -/
theorem approxBilinear_oneDim_lte_linear_ne_zero {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≠ 0) :
    let c : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (a / 2) * t
    legsMethodLTE 1 .approxBilinear T (fun x ↦ a * x) c n 0 0 ≠ 0 := by
  intro c; rw [approxBilinear_oneDim_lte_linear hT hn a]; exact div_ne_zero (neg_ne_zero.mpr ha)
    (by norm_num)

end OneDimApproxBilinear

/-! ### 3. Section 4.2 (Lemma 3): Exact Quadrature Representation and Endpoint Bounds -/

section QuadratureWeights

/-- Diagonal spectral weights $\tilde{\alpha}^{(n)}_{l, k}$ (`0`-based `k : ℕ`, eigenvalue
$d = k + 1$) such that `legsMethodWeight N m n l = V * diag(w) * V⁻¹ e₁`. -/
noncomputable def legsMethodDiagWeight (m : LegSMethod) (n l k : ℕ) : ℝ :=
  let d : ℝ := (k : ℝ) + 1
  match m with
  | .forwardEuler => if l = 0 then (n : ℝ) * ∏ r ∈ Finset.Icc 1 (n - 1), (1 - d / (r : ℝ))
      else if l < n then ((n : ℝ) / (l : ℝ)) * d *
        ∏ r ∈ Finset.Icc (l + 1) (n - 1), (1 - d / (r : ℝ)) else 0
  | .backwardEuler => if l = 0 then (n : ℝ) * ∏ r ∈ Finset.Icc 1 n, (1 + d / (r : ℝ))⁻¹
      else if l ≤ n then ((n : ℝ) / (l : ℝ)) * d * ∏ r ∈ Finset.Icc l n, (1 + d / (r : ℝ))⁻¹
      else 0
  | .bilinear => if l = 0 then (n : ℝ) * (∏ r ∈ Finset.Icc 1 (n - 1), (1 - d / (2 * (r : ℝ)))) *
        (∏ r ∈ Finset.Icc 1 n, (1 + d / (2 * (r : ℝ)))⁻¹)
      else if l < n then ((n : ℝ) * d / ((l : ℝ) + d / 2)) * (∏ r ∈ Finset.Icc (l + 1) (n - 1),
        (1 - d / (2 * (r : ℝ)))) * (∏ r ∈ Finset.Icc (l + 1) n, (1 + d / (2 * (r : ℝ)))⁻¹)
      else if l = n then (d / 2) * (1 + d / (2 * (n : ℝ)))⁻¹ else 0
  | .approxBilinear => if l = 0 then (n : ℝ) * ∏ r ∈ Finset.Icc 1 n,
        (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹
      else if l ≤ n then ((n : ℝ) / (l : ℝ)) * d * (∏ r ∈ Finset.Icc (l + 1) n,
        (1 - d / (2 * (r : ℝ)))) * (∏ r ∈ Finset.Icc l n, (1 + d / (2 * (r : ℝ)))⁻¹) else 0
  | .zoh => if l < n then
      (n : ℝ) * ((((l : ℝ) + 1) / (n : ℝ)) ^ (k + 1) - ((l : ℝ) / (n : ℝ)) ^ (k + 1)) else 0

/-- Definitional equation for `legsMethodDiagWeight`. -/
theorem legsMethodDiagWeight_def (m : LegSMethod) (n l k : ℕ) :
    legsMethodDiagWeight m n l k = let d : ℝ := (k : ℝ) + 1
      match m with
      | .forwardEuler => if l = 0 then (n : ℝ) * ∏ r ∈ Finset.Icc 1 (n - 1), (1 - d / (r : ℝ))
          else if l < n then ((n : ℝ) / (l : ℝ)) * d *
            ∏ r ∈ Finset.Icc (l + 1) (n - 1), (1 - d / (r : ℝ)) else 0
      | .backwardEuler => if l = 0 then (n : ℝ) * ∏ r ∈ Finset.Icc 1 n, (1 + d / (r : ℝ))⁻¹
          else if l ≤ n then ((n : ℝ) / (l : ℝ)) * d *
            ∏ r ∈ Finset.Icc l n, (1 + d / (r : ℝ))⁻¹ else 0
      | .bilinear => if l = 0 then (n : ℝ) * (∏ r ∈ Finset.Icc 1 (n - 1),
            (1 - d / (2 * (r : ℝ)))) * (∏ r ∈ Finset.Icc 1 n, (1 + d / (2 * (r : ℝ)))⁻¹)
          else if l < n then ((n : ℝ) * d / ((l : ℝ) + d / 2)) * (∏ r ∈ Finset.Icc (l + 1) (n - 1),
            (1 - d / (2 * (r : ℝ)))) * (∏ r ∈ Finset.Icc (l + 1) n, (1 + d / (2 * (r : ℝ)))⁻¹)
          else if l = n then (d / 2) * (1 + d / (2 * (n : ℝ)))⁻¹ else 0
      | .approxBilinear => if l = 0 then (n : ℝ) * ∏ r ∈ Finset.Icc 1 n,
            (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹
          else if l ≤ n then ((n : ℝ) / (l : ℝ)) * d * (∏ r ∈ Finset.Icc (l + 1) n,
            (1 - d / (2 * (r : ℝ)))) * (∏ r ∈ Finset.Icc l n, (1 + d / (2 * (r : ℝ)))⁻¹) else 0
      | .zoh => if l < n then (n : ℝ) *
          ((((l : ℝ) + 1) / (n : ℝ)) ^ (k + 1) - ((l : ℝ) / (n : ℝ)) ^ (k + 1)) else 0 := rfl

/-- Exact quadrature weight vector $\alpha^{(n)}_l \in \mathbb{R}^N$. -/
noncomputable def legsMethodWeight (N : ℕ) [NeZero N] (m : LegSMethod) (n l : ℕ) :
    EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanLin
  (legsSpectralMap N (fun k : Fin N ↦ legsMethodDiagWeight m n l k.1)) (legsBasisE1 N)

/-- Definitional equation for `legsMethodWeight`. -/
theorem legsMethodWeight_def (N : ℕ) [NeZero N] (m : LegSMethod) (n l : ℕ) :
    legsMethodWeight N m n l = Matrix.toEuclideanLin
      (legsSpectralMap N (fun k : Fin N ↦ legsMethodDiagWeight m n l k.1)) (legsBasisE1 N) := rfl

private noncomputable def legsSpectralVec (N : ℕ) [NeZero N] (φ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanLin (legsSpectralMap N φ) (legsBasisE1 N)

private lemma legsSpectralVec_add (N : ℕ) [NeZero N] (φ ψ : Fin N → ℝ) :
    legsSpectralVec N (φ + ψ) = legsSpectralVec N φ + legsSpectralVec N ψ := by
  ext j; simp only [legsSpectralVec, legsSpectralMap_add, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.add_mulVec, Pi.add_apply, PiLp.add_apply]

private lemma legsSpectralVec_smul (N : ℕ) [NeZero N] (c : ℝ) (φ : Fin N → ℝ) :
    legsSpectralVec N (c • φ) = c • legsSpectralVec N φ := by
  ext j; simp only [legsSpectralVec, legsSpectralMap_smul, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.smul_mulVec, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]

private lemma legsSpectralVec_sum {ι : Type*} (N : ℕ) [NeZero N] (s : Finset ι)
    (φ : ι → Fin N → ℝ) : legsSpectralVec N (∑ l ∈ s, φ l) = ∑ l ∈ s, legsSpectralVec N (φ l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [legsSpectralVec]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, legsSpectralVec_add, ih]

private lemma legsSpectralMap_comp_legsSpectralVec (N : ℕ) [NeZero N] (φ ψ : Fin N → ℝ) :
    Matrix.toEuclideanLin (legsSpectralMap N φ) (legsSpectralVec N ψ) =
      legsSpectralVec N (φ * ψ) := by rw [legsSpectralVec, ← LinearMap.comp_apply,
  ← Matrix.toLpLin_mul_same, ← legsSpectralMap_mul]; rfl

private lemma legsVecB_eq_legsSpectralVec (N : ℕ) [NeZero N] : legsVecB N = legsSpectralVec N
    (fun k : Fin N ↦ (k.1 : ℝ) + 1) := by
  rw [legsSpectralVec, ← legsMatrixA_eq_legsSpectralMap, legsMatrixA_mulVec_e1]

private lemma legsBasisE1_eq_legsSpectralVec (N : ℕ) [NeZero N] :
    legsBasisE1 N = legsSpectralVec N 1 := by simp [legsSpectralVec]

private lemma prod_Icc_succ_top_nat {α : Type*} [CommMonoid α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) (hb : 1 ≤ b) : ∏ r ∈ Finset.Icc a b, f r = (∏ r ∈ Finset.Icc a (b - 1),
      f r) * f b := by
  cases b with
  | zero => omega
  | succ b => rw [Nat.succ_sub_one, (show Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b)
      by ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega), Finset.prod_insert
      (by simp), mul_comm]

private lemma legsMethodStep_spectral_base (N : ℕ) [NeZero N] (m : LegSMethod) (T : ℝ)
    (f : ℝ → ℝ) (n : ℕ) : legsMethodStep N m T f n 0 (f 0 • legsBasisE1 N) =
      legsSpectralVec N (fun i : Fin N ↦ ∑ l ∈ Finset.range 2,
        (f ((l : ℝ) * (T / (n : ℝ))) / 1) * legsMethodDiagWeight m 1 l i.1) := by
  cases m <;> rw [legsMethodStep_def] <;> dsimp only
  · rw [ite_eq_left rfl, legsBasisE1_eq_legsSpectralVec, ← legsSpectralVec_smul]; congr 1; ext i
    simp [Finset.sum_range_succ, legsMethodDiagWeight_def]
  · rw [Nat.cast_zero, one_add_smul_legsMatrixA_inv_eq_legsSpectralMap (fun _ ↦ by positivity),
      legsBasisE1_eq_legsSpectralVec, legsVecB_eq_legsSpectralVec, ← legsSpectralVec_smul,
      ← legsSpectralVec_smul, ← legsSpectralVec_smul, ← legsSpectralVec_add,
      legsSpectralMap_comp_legsSpectralVec]; congr 1; ext i
    simp [Finset.sum_range_succ, legsMethodDiagWeight_def]; ring
  · rw [ite_eq_left rfl, one_add_smul_legsMatrixA_inv_eq_legsSpectralMap (fun _ ↦ by positivity),
      legsBasisE1_eq_legsSpectralVec, legsVecB_eq_legsSpectralVec, ← legsSpectralVec_smul,
      ← legsSpectralVec_smul, ← legsSpectralVec_smul, ← legsSpectralVec_add,
      legsSpectralMap_comp_legsSpectralVec]; congr 1; ext i
    simp [Finset.sum_range_succ, legsMethodDiagWeight_def]; ring
  · rw [Nat.cast_zero, one_add_smul_legsMatrixA_inv_eq_legsSpectralMap (fun _ ↦ by positivity),
      one_sub_smul_legsMatrixA_eq_legsSpectralMap, legsBasisE1_eq_legsSpectralVec,
      legsVecB_eq_legsSpectralVec, ← legsSpectralVec_smul, legsSpectralMap_comp_legsSpectralVec,
      ← legsSpectralVec_smul, ← legsSpectralVec_smul, ← legsSpectralVec_add,
      legsSpectralMap_comp_legsSpectralVec]; congr 1; ext i
    simp [Finset.sum_range_succ, legsMethodDiagWeight_def]; ring
  · rw [ite_eq_left rfl, map_smul, legsMatrixA_inv_mulVec_vecB, legsBasisE1_eq_legsSpectralVec,
      ← legsSpectralVec_smul]; congr 1; ext i; simp [legsMethodDiagWeight_def]

private lemma legsMethodStep_spectral_succ (N : ℕ) [NeZero N] (m : LegSMethod) (T : ℝ)
    (f : ℝ → ℝ) (n k : ℕ) (hk : 1 ≤ k) (φ : Fin N → ℝ) : let h : ℝ := T / (n : ℝ)
    legsMethodStep N m T f n k (legsSpectralVec N φ) = legsSpectralVec N fun i : Fin N ↦
      let d : ℝ := (i.1 : ℝ) + 1
      match m with
      | .forwardEuler => (1 - 1 / (k : ℝ) * d) * φ i + (1 / (k : ℝ)) * (f ((k : ℝ) * h) * d)
      | .backwardEuler => (1 + 1 / ((k : ℝ) + 1) * d)⁻¹ *
          (φ i + (1 / ((k : ℝ) + 1)) * (f (((k + 1 : ℕ) : ℝ) * h) * d))
      | .bilinear => (1 + 1 / (2 * ((k : ℝ) + 1)) * d)⁻¹ * ((1 - 1 / (2 * (k : ℝ)) * d) * φ i +
          ((1 / (2 * (k : ℝ)) * f ((k : ℝ) * h) +
            1 / (2 * ((k : ℝ) + 1)) * f (((k + 1 : ℕ) : ℝ) * h)) * d))
      | .approxBilinear => (1 + 1 / (2 * ((k : ℝ) + 1)) * d)⁻¹ * ((1 - 1 / (2 * ((k : ℝ) + 1)) * d)
          * φ i + (1 / ((k : ℝ) + 1)) * (f (((k + 1 : ℕ) : ℝ) * h) * d))
      | .zoh => ((k : ℝ) / ((k : ℝ) + 1)) ^ (i.1 + 1) * φ i +
          (1 / d * (1 - ((k : ℝ) / ((k : ℝ) + 1)) ^ (i.1 + 1))) * (f ((k : ℝ) * h) * d) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  cases m <;> rw [legsMethodStep_def] <;> dsimp only
  · rw [ite_eq_right hk0, one_sub_smul_legsMatrixA_eq_legsSpectralMap,
      legsSpectralMap_comp_legsSpectralVec, legsVecB_eq_legsSpectralVec,
      ← legsSpectralVec_smul, ← legsSpectralVec_smul, ← legsSpectralVec_add]; rfl
  · rw [one_add_smul_legsMatrixA_inv_eq_legsSpectralMap (fun _ ↦ by positivity),
      legsVecB_eq_legsSpectralVec, ← legsSpectralVec_smul, ← legsSpectralVec_smul,
      ← legsSpectralVec_add, legsSpectralMap_comp_legsSpectralVec]; rfl
  · rw [ite_eq_right hk0, one_add_smul_legsMatrixA_inv_eq_legsSpectralMap (fun _ ↦ by positivity),
      one_sub_smul_legsMatrixA_eq_legsSpectralMap, legsSpectralMap_comp_legsSpectralVec,
      legsVecB_eq_legsSpectralVec, ← legsSpectralVec_smul, ← legsSpectralVec_add,
      legsSpectralMap_comp_legsSpectralVec]; rfl
  · rw [one_add_smul_legsMatrixA_inv_eq_legsSpectralMap (fun _ ↦ by positivity),
      one_sub_smul_legsMatrixA_eq_legsSpectralMap, legsSpectralMap_comp_legsSpectralVec,
      legsVecB_eq_legsSpectralVec, ← legsSpectralVec_smul, ← legsSpectralVec_smul,
      ← legsSpectralVec_add, legsSpectralMap_comp_legsSpectralVec]; rfl
  · have hexp : NormedSpace.exp (Real.log ((k : ℝ) / ((k : ℝ) + 1)) • legsMatrixA N) =
        legsSpectralMap N (fun j : Fin N ↦ ((k : ℝ) / ((k : ℝ) + 1)) ^ (j.1 + 1)) := by
      rw [exp_smul_legsMatrixA_eq_legsSpectralMap]; congr 1; ext j
      rw [mul_comm, ← Nat.cast_succ j.1, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [ite_eq_right hk0, hexp, legsMatrixA_inv_eq_legsSpectralMap, ← legsSpectralMap_one,
      ← legsSpectralMap_sub, ← legsSpectralMap_mul, legsSpectralMap_comp_legsSpectralVec,
      legsVecB_eq_legsSpectralVec, ← legsSpectralVec_smul, legsSpectralMap_comp_legsSpectralVec,
      ← legsSpectralVec_add]; congr 1; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      one_div]

private lemma legsMethodIterate_eq_quadrature_aux (N : ℕ) [NeZero N] (m : LegSMethod) (T : ℝ)
    (f : ℝ → ℝ) (n : ℕ) : ∀ k : ℕ, 1 ≤ k → legsMethodIterate N m T f (f 0 • legsBasisE1 N) n k =
      (1 / (k : ℝ)) • ∑ l ∈ Finset.range (k + 1), f ((l : ℝ) * (T / (n : ℝ))) •
        legsMethodWeight N m k l := by
  let h : ℝ := T / (n : ℝ)
  have h_quad_eq : ∀ k : ℕ, (1 / (k : ℝ)) • ∑ l ∈ Finset.range (k + 1),
      f ((l : ℝ) * h) • legsMethodWeight N m k l = legsSpectralVec N (fun i : Fin N ↦
        ∑ l ∈ Finset.range (k + 1), (f ((l : ℝ) * h) / (k : ℝ)) * legsMethodDiagWeight m k l i.1) :=
    fun k ↦ by
      rw [show (fun i : Fin N ↦ ∑ l ∈ Finset.range (k + 1), (f ((l : ℝ) * h) / (k : ℝ)) *
          legsMethodDiagWeight m k l i.1) = ∑ l ∈ Finset.range (k + 1), fun i : Fin N ↦
            (f ((l : ℝ) * h) / (k : ℝ)) * legsMethodDiagWeight m k l i.1 by
        ext i; simp only [Finset.sum_apply], legsSpectralVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, legsMethodWeight_def, ← legsSpectralVec, ← legsSpectralVec_smul]
      congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  intro k hk; induction k, hk using Nat.le_induction with
  | base =>
      rw [h_quad_eq 1, legsMethodIterate_succ, legsMethodIterate_zero]
      simpa using legsMethodStep_spectral_base N m T f n
  | succ k hk ih =>
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
      rw [legsMethodIterate_succ, ih, h_quad_eq k, h_quad_eq (k + 1),
        legsMethodStep_spectral_succ N m T f n k hk]; congr 1; ext i
      have hp1 : ∀ c : ℝ, 1 + 1 / c * ((i.1 : ℝ) + 1) = 1 + ((i.1 : ℝ) + 1) / c := fun _ ↦ by ring
      have hm1 : ∀ c : ℝ, 1 - 1 / c * ((i.1 : ℝ) + 1) = 1 - ((i.1 : ℝ) + 1) / c := fun _ ↦ by ring
      cases m <;> dsimp only
      · rw [Finset.mul_sum, Finset.sum_range_succ, (show (1 - 1 / (k : ℝ) * ((i.1 : ℝ) + 1)) * (f
            ((k : ℝ) * h) / (k : ℝ) * legsMethodDiagWeight .forwardEuler k k i.1) = 0 by
            simp [legsMethodDiagWeight_def, hk0]), add_zero]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, (show (f (((k + 1 : ℕ) : ℝ)
            * h) / ((k + 1 : ℕ) : ℝ)) * legsMethodDiagWeight .forwardEuler (k + 1) (k + 1) i.1 = 0
            by simp [legsMethodDiagWeight_def]), add_zero]
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_) ?_
        · rw [hm1, legsMethodDiagWeight_def, legsMethodDiagWeight_def]; dsimp only
          rcases Nat.eq_zero_or_pos l with rfl | hl_pos
          · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_sub_cancel,
              prod_Icc_succ_top_nat _ hk hk]; field_simp [hk_ne, hk1_ne]
          · have hl0 := Nat.pos_iff_ne_zero.mp hl_pos
            rw [ite_eq_right hl0, ite_eq_right hl0, ite_eq_left (Finset.mem_range.mp hl),
              ite_eq_left (Nat.lt_succ_of_lt (Finset.mem_range.mp hl)), Nat.add_sub_cancel,
              prod_Icc_succ_top_nat _ (Nat.succ_le_of_lt (Finset.mem_range.mp hl)) hk]
            field_simp [hk_ne, hk1_ne, Nat.cast_ne_zero.mpr hl0]
        · rw [legsMethodDiagWeight_def]; dsimp only; rw [ite_eq_right hk0, ite_eq_left
            (Nat.lt_succ_self k), Nat.add_sub_cancel, Finset.Icc_eq_empty (by omega),
            Finset.prod_empty, mul_one]; dsimp only [h]; field_simp [hk_ne, hk1_ne]
      · rw [mul_add (1 + 1 / ((k : ℝ) + 1) * ((i.1 : ℝ) + 1))⁻¹, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ]
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_) ?_
        · rw [hp1, legsMethodDiagWeight_def, legsMethodDiagWeight_def]; dsimp only
          rcases Nat.eq_zero_or_pos l with rfl | hl_pos
          · rw [ite_eq_left rfl, ite_eq_left rfl, prod_Icc_succ_top_nat _ (by omega : 1 ≤ k + 1)
              (by omega), Nat.add_sub_cancel]; push_cast; field_simp [hk_ne, hk1_ne]
          · have hl0 := Nat.pos_iff_ne_zero.mp hl_pos
            have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [ite_eq_right hl0, ite_eq_right hl0, ite_eq_left hlk, ite_eq_left (by omega :
              l ≤ k + 1), prod_Icc_succ_top_nat _ (by omega : l ≤ k + 1) (by omega),
              Nat.add_sub_cancel]; push_cast; field_simp [hk_ne, hk1_ne, Nat.cast_ne_zero.mpr hl0]
        · rw [legsMethodDiagWeight_def]; dsimp only; rw [ite_eq_right (Nat.succ_ne_zero k),
            ite_eq_left le_rfl, Finset.Icc_self, Finset.prod_singleton, hp1]
          dsimp only [h]; push_cast; field_simp [hk1_ne]
      · rw [mul_add (1 + 1 / (2 * ((k : ℝ) + 1)) * ((i.1 : ℝ) + 1))⁻¹, Finset.mul_sum,
          Finset.mul_sum, Finset.sum_range_succ, add_assoc]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_) ?_
        · rw [hm1, hp1, legsMethodDiagWeight_def, legsMethodDiagWeight_def]; dsimp only
          rcases Nat.eq_zero_or_pos l with rfl | hl_pos
          · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_sub_cancel]
            conv_rhs => rw [prod_Icc_succ_top_nat _ hk hk, prod_Icc_succ_top_nat _ (by omega :
              1 ≤ k + 1) (by omega), Nat.add_sub_cancel]
            push_cast; field_simp [hk_ne, hk1_ne]
          · have hl0 := Nat.pos_iff_ne_zero.mp hl_pos
            have hlk : l < k := Finset.mem_range.mp hl
            rw [ite_eq_right hl0, ite_eq_right hl0, ite_eq_left hlk, ite_eq_left (by omega :
              l < k + 1), Nat.add_sub_cancel]
            conv_rhs => rw [prod_Icc_succ_top_nat _ (by omega : l + 1 ≤ k) hk,
              prod_Icc_succ_top_nat _ (by omega : l + 1 ≤ k + 1) (by omega), Nat.add_sub_cancel]
            push_cast; field_simp [hk_ne, hk1_ne, (by positivity :
              (l : ℝ) + ((i.1 : ℝ) + 1) / 2 ≠ 0)]
        · rw [legsMethodDiagWeight_def, legsMethodDiagWeight_def, legsMethodDiagWeight_def]
          dsimp only; rw [ite_eq_right hk0, ite_eq_right (lt_irrefl k), ite_eq_left rfl,
            ite_eq_right hk0, ite_eq_left (Nat.lt_succ_self k), ite_eq_right (Nat.succ_ne_zero k),
            ite_eq_right (lt_irrefl (k + 1)), ite_eq_left rfl, Nat.add_sub_cancel,
            Finset.Icc_eq_empty (by omega), Finset.prod_empty, Finset.Icc_self,
            Finset.prod_singleton, mul_one, hp1]; dsimp only [h]; push_cast
          field_simp [hk_ne, hk1_ne, (by positivity : 1 + ((i.1 : ℝ) + 1) / (2 * (k : ℝ)) ≠ 0),
            (by positivity : 1 + ((i.1 : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≠ 0),
            (by positivity : (k : ℝ) + ((i.1 : ℝ) + 1) / 2 ≠ 0)]; ring
      · rw [mul_add (1 + 1 / (2 * ((k : ℝ) + 1)) * ((i.1 : ℝ) + 1))⁻¹, Finset.mul_sum,
          Finset.mul_sum]; conv_rhs => rw [Finset.sum_range_succ]
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_) ?_
        · rw [hm1, hp1, legsMethodDiagWeight_def, legsMethodDiagWeight_def]; dsimp only
          rcases Nat.eq_zero_or_pos l with rfl | hl_pos
          · rw [ite_eq_left rfl, ite_eq_left rfl, prod_Icc_succ_top_nat _ (by omega : 1 ≤ k + 1)
              (by omega), Nat.add_sub_cancel]; push_cast; field_simp [hk_ne, hk1_ne]
          · have hl0 := Nat.pos_iff_ne_zero.mp hl_pos
            have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [ite_eq_right hl0, ite_eq_right hl0, ite_eq_left hlk, ite_eq_left (by omega :
              l ≤ k + 1), prod_Icc_succ_top_nat _ (by omega : l + 1 ≤ k + 1) (by omega),
              prod_Icc_succ_top_nat _ (by omega : l ≤ k + 1) (by omega), Nat.add_sub_cancel]
            push_cast; field_simp [hk_ne, hk1_ne, Nat.cast_ne_zero.mpr hl0]
        · rw [legsMethodDiagWeight_def]; dsimp only; rw [ite_eq_right (Nat.succ_ne_zero k),
            ite_eq_left le_rfl, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one,
            Finset.Icc_self, Finset.prod_singleton, hp1]; dsimp only [h]; push_cast
          field_simp [hk1_ne]
      · rw [Finset.mul_sum, Finset.sum_range_succ, (show ((k : ℝ) / ((k : ℝ) + 1)) ^ (i.1 + 1) *
            (f ((k : ℝ) * h) / (k : ℝ) * legsMethodDiagWeight .zoh k k i.1) = 0 by
            simp [legsMethodDiagWeight_def]), add_zero]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, (show (f (((k + 1 : ℕ) : ℝ) *
            h) / ((k + 1 : ℕ) : ℝ)) * legsMethodDiagWeight .zoh (k + 1) (k + 1) i.1 = 0 by
            simp [legsMethodDiagWeight_def]), add_zero]
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_) ?_
        · rw [legsMethodDiagWeight_def, legsMethodDiagWeight_def, ite_eq_left (Finset.mem_range.mp
            hl), ite_eq_left (Nat.lt_succ_of_lt (Finset.mem_range.mp hl))]; push_cast; simp only
            [div_pow, mul_sub]; field_simp [hk_ne, hk1_ne, pow_ne_zero (i.1 + 1) hk_ne,
              pow_ne_zero (i.1 + 1) hk1_ne]
        · rw [legsMethodDiagWeight_def, ite_eq_left (Nat.lt_succ_self k)]; dsimp only [h]; push_cast
          rw [div_self hk1_ne, one_pow, div_pow]; field_simp [hk1_ne,
            (by positivity : ((i.1 : ℝ) + 1) ≠ 0)]

/-- Exact quadrature representation for all five discretization methods with initialization
$c^0 = f(0) e_1$ and `n ≥ 1`. -/
theorem legsMethodIterate_eq_quadrature (N : ℕ) [NeZero N] (m : LegSMethod) (T : ℝ)
    (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    legsMethodIterate N m T f (f 0 • legsBasisE1 N) n n =
      (1 / (n : ℝ)) • ∑ l ∈ Finset.range (n + 1),
        f ((l : ℝ) * (T / (n : ℝ))) • legsMethodWeight N m n l :=
  legsMethodIterate_eq_quadrature_aux N m T f n n hn

private lemma prod_one_add_inv_le_one_div_succ (n : ℕ) (hn : 1 ≤ n) :
    ∏ r ∈ Finset.Icc 1 n, (1 + 1 / (r : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      rw [prod_Icc_succ_top_nat _ (by omega) (by omega), Nat.add_sub_cancel, ih]; push_cast
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]

private lemma prod_half_shift_telescope (a b : ℕ) (hab : a ≤ b) :
    ∏ r ∈ Finset.Icc a b, ((r : ℝ) - 1 / 2) / ((r : ℝ) + 1 / 2) =
      ((a : ℝ) - 1 / 2) / ((b : ℝ) + 1 / 2) := by
  induction b, hab using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.prod_singleton]
  | succ k _ ih =>
      rw [prod_Icc_succ_top_nat _ (by omega) (by omega), Nat.add_sub_cancel, ih]; push_cast
      field_simp [(by positivity : (k : ℝ) + 1 / 2 ≠ 0), (by positivity : (k : ℝ) + 3 / 2 ≠ 0)]
      ring

private lemma abs_mul_inv_one_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a * (1 + b)⁻¹| ≤ a := by
  rw [abs_mul, abs_inv, abs_of_nonneg ha, abs_of_pos (by linarith)]
  exact mul_le_of_le_one_right ha (inv_le_one_of_one_le₀ (by linarith))

private lemma abs_prod_one_sub_div_one_add_le (d : ℝ) (hd : 0 ≤ d) (a b : ℕ) :
    |∏ r ∈ Finset.Icc a b, (1 - d / (2 * (r : ℝ))) * (1 + d / (2 * (r : ℝ)))⁻¹| ≤ 1 := by
  refine (Finset.abs_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
    fun r _ ↦ ?_)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hden_pos : 0 < 1 + d / (2 * (r : ℝ)) := by positivity
    rw [abs_mul, abs_inv, abs_of_pos hden_pos, ← div_eq_mul_inv, div_le_one hden_pos, abs_le]
    exact ⟨by linarith, by linarith [div_nonneg hd (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))]⟩

private lemma abs_bilinear_zero_diag_bound (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let d : ℝ := (k : ℝ) + 1
    |(n : ℝ) * (∏ r ∈ Finset.Icc 1 (n - 1), (1 - d / (2 * (r : ℝ)))) *
      (∏ r ∈ Finset.Icc 1 n, (1 + d / (2 * (r : ℝ)))⁻¹)| ≤ 2 * ((k : ℝ) + 1) := by
  intro d; have hd_pos : 0 < d := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrearr : ∀ a b c e : ℝ, a * b * (c * e) = a * (b * c) * e := fun _ _ _ _ ↦ by ring
  rw [prod_Icc_succ_top_nat (fun r ↦ (1 + d / (2 * (r : ℝ)))⁻¹) hn hn, hrearr,
    ← Finset.prod_mul_distrib, abs_mul]
  have hb : |(1 + d / (2 * (n : ℝ)))⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [div_nonneg hd_pos.le (by positivity :
      (0 : ℝ) ≤ 2 * (n : ℝ))])
  refine (mul_le_of_le_one_right (abs_nonneg _) hb).trans ?_
  rw [abs_mul, abs_of_pos hn_pos]; by_cases hnk : n - 1 ≤ k
  · exact (mul_le_of_le_one_right hn_pos.le (abs_prod_one_sub_div_one_add_le d hd_pos.le 1
      (n - 1))).trans ((by exact_mod_cast (by omega : n ≤ k + 1) : (n : ℝ) ≤ (k : ℝ) + 1).trans
      (by linarith))
  · have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (n - 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (n - 1)) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj, abs_mul]
    have hright_le : |∏ r ∈ Finset.Icc (k + 1) (n - 1), (1 - d / (2 * (r : ℝ))) *
        (1 + d / (2 * (r : ℝ)))⁻¹| ≤ (d - 1 / 2) / ((n : ℝ) - 1 / 2) := by
      rw [(show d - 1 / 2 = (((k + 1 : ℕ) : ℝ) - 1 / 2) by dsimp [d]; push_cast; ring),
        (show (n : ℝ) - 1 / 2 = (((n - 1 : ℕ) : ℝ) + 1 / 2) by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring),
        ← prod_half_shift_telescope (k + 1) (n - 1) (Nat.lt_of_not_ge hnk), Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r hr ↦ ?_
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr
        (by have := (Finset.mem_Icc.mp hr).1; omega)
      have hd_le_2r : d ≤ 2 * (r : ℝ) := by
        have : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        linarith
      have hfrac : (1 - d / (2 * (r : ℝ))) / (1 + d / (2 * (r : ℝ))) =
          (2 * (r : ℝ) - d) / (2 * (r : ℝ) + d) := by field_simp [hr_pos.ne']
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd_le_2r))
        (by positivity)), ← div_eq_mul_inv, hfrac, div_le_div_iff₀ (by linarith) (by linarith)]
      have hd1 : (1 : ℝ) ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hbound_tail : (n : ℝ) * ((d - 1 / 2) / ((n : ℝ) - 1 / 2)) ≤ 2 * d := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < (n : ℝ) - 1 / 2)]; nlinarith
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_prod_one_sub_div_one_add_le d hd_pos.le 1 k)
      hright_le (abs_nonneg _) zero_le_one) hn_pos.le).trans (by rw [one_mul]; exact hbound_tail)

private lemma abs_legsMethodDiagWeight_endpoint_le (m : LegSMethod) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |legsMethodDiagWeight m n 0 k| ≤ C ∧ |legsMethodDiagWeight m n n k| ≤ C := by
  cases m with
  | forwardEuler =>
      refine ⟨((k : ℝ) + 1) ^ (k + 1), fun n hn ↦ ⟨?_, by
        simp only [legsMethodDiagWeight_def, Nat.pos_iff_ne_zero.mp hn, ite_false, lt_irrefl,
          abs_zero]; positivity⟩⟩
      rw [legsMethodDiagWeight_def]; dsimp only; rw [ite_eq_left rfl]; by_cases hnk : n ≤ k + 1
      · have hprod : |∏ r ∈ Finset.Icc 1 (n - 1), (1 - ((k : ℝ) + 1) / (r : ℝ))| ≤
            ((k : ℝ) + 1) ^ (Finset.Icc 1 (n - 1)).card := by
          rw [Finset.abs_prod, ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r hr ↦ ?_
          have h1 := div_le_self (by positivity : 0 ≤ (k : ℝ) + 1)
            (by exact_mod_cast (Finset.mem_Icc.mp hr).1 : (1 : ℝ) ≤ (r : ℝ))
          have h0 : 0 ≤ ((k : ℝ) + 1) / (r : ℝ) := by positivity
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), pow_succ']
        exact mul_le_mul (by exact_mod_cast hnk) (hprod.trans (pow_le_pow_right₀ (by linarith)
          (by rw [Nat.card_Icc]; omega))) (abs_nonneg _) (by positivity)
      · have hzero : (1 : ℝ) - ((k : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) = 0 := by
          push_cast; rw [div_self (by positivity), sub_self]
        rw [Finset.prod_eq_zero (i := k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
          Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hnk)⟩) hzero, mul_zero, abs_zero]; positivity
  | backwardEuler =>
      refine ⟨(k : ℝ) + 1, fun n hn ↦ ⟨?_, ?_⟩⟩
      · rw [legsMethodDiagWeight_def]; dsimp only; rw [ite_eq_left rfl, abs_of_nonneg (mul_nonneg
          (Nat.cast_nonneg n) (Finset.prod_nonneg fun _ _ ↦ by positivity))]
        have hprod_le : ∏ r ∈ Finset.Icc 1 n, (1 + ((k : ℝ) + 1) / (r : ℝ))⁻¹ ≤
            1 / ((n : ℝ) + 1) := by
          rw [← prod_one_add_inv_le_one_div_succ n hn]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦ ?_
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
          rw [inv_le_inv₀ (by positivity) (by positivity)]; gcongr; linarith
        have hn_div : (n : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg n)).trans (by linarith)
      · have hn0 := Nat.pos_iff_ne_zero.mp hn
        simp only [legsMethodDiagWeight_def, hn0, ite_false, le_rfl, ite_true,
          div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hn0), one_mul, Finset.Icc_self,
          Finset.prod_singleton]
        exact abs_mul_inv_one_add_le _ _ (by positivity) (by positivity)
  | bilinear =>
      refine ⟨2 * ((k : ℝ) + 1), fun n hn ↦ ⟨by
        simpa [legsMethodDiagWeight_def] using abs_bilinear_zero_diag_bound k hn, ?_⟩⟩
      simp only [legsMethodDiagWeight_def, Nat.pos_iff_ne_zero.mp hn, ite_false, lt_irrefl,
        ite_true]
      exact (abs_mul_inv_one_add_le _ _ (by positivity) (by positivity)).trans (by linarith)
  | approxBilinear =>
      refine ⟨2 * ((k : ℝ) + 1), fun n hn ↦ ⟨?_, ?_⟩⟩
      · rw [legsMethodDiagWeight_def]; dsimp only; rw [ite_eq_left rfl]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        by_cases hnk : n ≤ k + 1
        · rw [abs_mul, abs_of_pos hn_pos]; exact (mul_le_of_le_one_right hn_pos.le
            (abs_prod_one_sub_div_one_add_le ((k : ℝ) + 1) (by positivity) 1 n)).trans
            ((by exact_mod_cast hnk : (n : ℝ) ≤ (k : ℝ) + 1).trans (by linarith))
        · have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hnk).le
          have hlast : |1 - ((k : ℝ) + 1) / (2 * (n : ℝ))| ≤ 1 := by
            have h1 : ((k : ℝ) + 1) / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr
              (by linarith)
            have h0 : 0 ≤ ((k : ℝ) + 1) / (2 * (n : ℝ)) := by positivity
            rw [abs_le]; exact ⟨by linarith, by linarith⟩
          have hrearr : ∀ a b c d : ℝ, a * (b * c * d) = (a * b * d) * c := fun _ _ _ _ ↦ by ring
          rw [Finset.prod_mul_distrib, prod_Icc_succ_top_nat
              (fun r ↦ 1 - ((k : ℝ) + 1) / (2 * (r : ℝ))) hn hn, hrearr, abs_mul]
          exact (mul_le_mul (abs_bilinear_zero_diag_bound k hn) hlast (abs_nonneg _)
            (by positivity)).trans (by rw [mul_one])
      · have hn0 := Nat.pos_iff_ne_zero.mp hn
        simp only [legsMethodDiagWeight_def, hn0, ite_false, le_rfl, ite_true,
          div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hn0), one_mul,
          Finset.Icc_eq_empty (Nat.not_succ_le_self n), Finset.prod_empty, mul_one, Finset.Icc_self,
          Finset.prod_singleton]
        exact (abs_mul_inv_one_add_le _ _ (by positivity) (by positivity)).trans (by linarith)
  | zoh =>
      refine ⟨1, fun n hn ↦ ⟨?_, by simp [legsMethodDiagWeight_def]⟩⟩
      rw [legsMethodDiagWeight_def]; dsimp only
      rw [ite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hn), Nat.cast_zero, zero_add, zero_div,
        zero_pow (Nat.succ_ne_zero k), sub_zero, one_div, pow_succ', inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)), one_mul, abs_inv,
        abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn))

private lemma legsMethodWeight_apply (N : ℕ) [NeZero N] (m : LegSMethod) (n l : ℕ) (j : Fin N) :
    legsMethodWeight N m n l j = ∑ k : Fin N,
      legsEigenV N j k * (1 / ((k.1 : ℝ) + 1)) * legsMethodDiagWeight m n l k.1 := by
  rw [legsMethodWeight_def, legsSpectralMap_def, Matrix.mul_assoc, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(show (Matrix.toEuclideanLin (Matrix.diagonal (fun k : Fin N ↦
      legsMethodDiagWeight m n l k.1) * legsEigenVInv N) (legsBasisE1 N)) k =
      legsMethodDiagWeight m n l k.1 * (1 / ((k.1 : ℝ) + 1)) by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec_diagonal, legsEigenVInv_mulVec_e1])]; ring

/-- **Uniform endpoint weight bounds**: for every `N [NeZero N]`, method `m`, and coordinate
`j : Fin N`, the endpoint quadrature weights `legsMethodWeight N m n 0 j` and
`legsMethodWeight N m n n j` are uniformly bounded for all `n ≥ 1`. -/
theorem exists_bound_legsMethodWeight_endpoints (N : ℕ) [NeZero N] (m : LegSMethod) (j : Fin N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |legsMethodWeight N m n 0 j| ≤ C ∧ |legsMethodWeight N m n n j| ≤ C := by
  choose Ck hCk using fun k : Fin N ↦ abs_legsMethodDiagWeight_endpoint_le m k.1
  refine ⟨∑ k : Fin N, |legsEigenV N j k| * (Ck k / ((k.1 : ℝ) + 1)), fun n hn ↦ ?_⟩
  have hle : ∀ l : ℕ, (∀ k : Fin N, |legsMethodDiagWeight m n l k.1| ≤ Ck k) →
      |legsMethodWeight N m n l j| ≤
        ∑ k : Fin N, |legsEigenV N j k| * (Ck k / ((k.1 : ℝ) + 1)) := fun l hl ↦ by
    rw [legsMethodWeight_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, one_div, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (k.1 : ℝ) + 1),
      div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left (hl k) (by positivity)).trans_eq (by ring)
  exact ⟨hle 0 (fun k ↦ (hCk k n hn).1), hle n (fun k ↦ (hCk k n hn).2)⟩

end QuadratureWeights

/-! ### 4. Section 4.3 (Lemma 4): Fixed-Degree Polynomial Interpolation & Rate Bounds -/

section PolynomialInterpolation

/-- Scalar `k`-th diagonal interpolating polynomial $p^{(n)}_k(x)$ (`0`-based `k : ℕ`,
eigenvalue $d = k + 1$), of degree `≤ k`, interpolating the interior nodes
$\{(l/n, \tilde{\alpha}^{(n)}_{l,k}) : 1 \le l \le n - 1\}$. -/
noncomputable def legsInterpPoly (m : LegSMethod) (n k : ℕ) : ℝ[X] :=
  let d : ℝ := (k : ℝ) + 1
  match m with
  | .forwardEuler => if n ≤ k + 1 then Lagrange.interpolate (Finset.Icc 1 (n - 1))
      (fun l ↦ (l : ℝ) / (n : ℝ)) (fun l ↦ legsMethodDiagWeight .forwardEuler n l k)
    else Polynomial.C ((n : ℝ) * d / ∏ r ∈ Finset.Icc 1 (k + 1), ((n : ℝ) - (r : ℝ))) *
      ∏ r ∈ Finset.Icc 1 k, (Polynomial.C (n : ℝ) * Polynomial.X - Polynomial.C (r : ℝ))
  | .backwardEuler => if n = 0 then 0 else Polynomial.C ((n : ℝ) * d /
      ∏ r ∈ Finset.Icc 1 (k + 1), ((n : ℝ) + (r : ℝ))) *
        ∏ r ∈ Finset.Icc 1 k, (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C (r : ℝ))
  | .bilinear => if n ≤ k + 1 then Lagrange.interpolate (Finset.Icc 1 (n - 1))
      (fun l ↦ (l : ℝ) / (n : ℝ)) (fun l ↦ legsMethodDiagWeight .bilinear n l k)
    else Polynomial.C ((n : ℝ) ^ 2 * d / ∏ j ∈ Finset.range (k + 2),
        ((n : ℝ) + (j : ℝ) - d / 2)) * ∏ j ∈ Finset.range k,
          (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C ((j : ℝ) + 1 - d / 2))
  | .approxBilinear => if n ≤ k + 1 then Lagrange.interpolate (Finset.Icc 1 (n - 1))
      (fun l ↦ (l : ℝ) / (n : ℝ)) (fun l ↦ legsMethodDiagWeight .approxBilinear n l k)
    else Polynomial.C ((n : ℝ) * d / ∏ j ∈ Finset.range (k + 1),
        ((n : ℝ) + (j : ℝ) + 1 - d / 2)) * ∏ j ∈ Finset.range k,
          (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C ((j : ℝ) + 1 - d / 2))
  | .zoh => if n = 0 then 0 else Polynomial.C (1 / (n : ℝ) ^ k) *
      ((Polynomial.C (n : ℝ) * Polynomial.X + 1) ^ (k + 1) -
        (Polynomial.C (n : ℝ) * Polynomial.X) ^ (k + 1))

/-- Definitional equation for `legsInterpPoly`. -/
theorem legsInterpPoly_def (m : LegSMethod) (n k : ℕ) :
    legsInterpPoly m n k = let d : ℝ := (k : ℝ) + 1
      match m with
      | .forwardEuler => if n ≤ k + 1 then Lagrange.interpolate (Finset.Icc 1 (n - 1))
          (fun l ↦ (l : ℝ) / (n : ℝ)) (fun l ↦ legsMethodDiagWeight .forwardEuler n l k)
        else Polynomial.C ((n : ℝ) * d / ∏ r ∈ Finset.Icc 1 (k + 1), ((n : ℝ) - (r : ℝ))) *
          ∏ r ∈ Finset.Icc 1 k, (Polynomial.C (n : ℝ) * Polynomial.X - Polynomial.C (r : ℝ))
      | .backwardEuler => if n = 0 then 0 else Polynomial.C ((n : ℝ) * d /
          ∏ r ∈ Finset.Icc 1 (k + 1), ((n : ℝ) + (r : ℝ))) *
            ∏ r ∈ Finset.Icc 1 k, (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C (r : ℝ))
      | .bilinear => if n ≤ k + 1 then Lagrange.interpolate (Finset.Icc 1 (n - 1))
          (fun l ↦ (l : ℝ) / (n : ℝ)) (fun l ↦ legsMethodDiagWeight .bilinear n l k)
        else Polynomial.C ((n : ℝ) ^ 2 * d / ∏ j ∈ Finset.range (k + 2),
            ((n : ℝ) + (j : ℝ) - d / 2)) * ∏ j ∈ Finset.range k,
              (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C ((j : ℝ) + 1 - d / 2))
      | .approxBilinear => if n ≤ k + 1 then Lagrange.interpolate (Finset.Icc 1 (n - 1))
          (fun l ↦ (l : ℝ) / (n : ℝ)) (fun l ↦ legsMethodDiagWeight .approxBilinear n l k)
        else Polynomial.C ((n : ℝ) * d / ∏ j ∈ Finset.range (k + 1),
            ((n : ℝ) + (j : ℝ) + 1 - d / 2)) * ∏ j ∈ Finset.range k,
              (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C ((j : ℝ) + 1 - d / 2))
      | .zoh => if n = 0 then 0 else Polynomial.C (1 / (n : ℝ) ^ k) *
          ((Polynomial.C (n : ℝ) * Polynomial.X + 1) ^ (k + 1) -
            (Polynomial.C (n : ℝ) * Polynomial.X) ^ (k + 1)) := rfl

private lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (d : ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d) : (∑ i ∈ s, p i).natDegree ≤ d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
      simp only [Finset.mem_cons, forall_eq_or_imp] at h; rw [Finset.sum_cons]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h.1 (ih h.2))

private lemma natDegree_lagrange_Icc_le (n k : ℕ) (hn : n ≤ k + 1) (val : ℕ → ℝ) :
    (Lagrange.interpolate (Finset.Icc 1 (n - 1)) (fun l ↦ (l : ℝ) / (n : ℝ)) val).natDegree ≤
      k := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hinj : Set.InjOn (fun l : ℕ ↦ (l : ℝ) / (n : ℝ)) (Finset.Icc 1 (n - 1)) :=
      fun _ _ _ _ hab ↦ Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.mpr hn0)).mp hab)
    have hcard : (Finset.Icc 1 (n - 1)).card - 1 ≤ k := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0; rw [Nat.card_Icc]; omega
    rw [Polynomial.natDegree_le_iff_degree_le]
    exact (Lagrange.degree_interpolate_le val hinj).trans
      (WithBot.coe_le_coe.mpr (by simpa only [Nat.cast_id] using hcard))

private lemma natDegree_C_mul_prod_linear_le {ι : Type*} (s : Finset ι) (c a : ℝ) (b : ι → ℝ) :
    (Polynomial.C c * ∏ i ∈ s, (Polynomial.C a * Polynomial.X + Polynomial.C (b i))).natDegree ≤
      s.card := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
      rw [Finset.prod_cons, Finset.card_cons]
      refine (Polynomial.natDegree_mul_le).trans (add_le_add ?_ ih |>.trans_eq (add_comm 1 s.card))
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))

/-- Degree bound for the scalar interpolating polynomial: `(legsInterpPoly m n k).natDegree ≤ k`. -/
theorem natDegree_legsInterpPoly_le (m : LegSMethod) (n k : ℕ) :
    (legsInterpPoly m n k).natDegree ≤ k := by
  cases m <;> rw [legsInterpPoly_def] <;> dsimp only
  · split_ifs with hn
    · exact natDegree_lagrange_Icc_le n k hn _
    · rw [(show (∏ r ∈ Finset.Icc 1 k, (Polynomial.C (n : ℝ) * Polynomial.X - Polynomial.C (r : ℝ)))
          = ∏ r ∈ Finset.Icc 1 k, (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C (-(r : ℝ)))
          from Finset.prod_congr rfl fun _ _ ↦ by rw [Polynomial.C_neg, sub_eq_add_neg])]
      exact (natDegree_C_mul_prod_linear_le _ _ _ _).trans (by rw [Nat.card_Icc]; omega)
  · split_ifs
    · simp
    · exact (natDegree_C_mul_prod_linear_le _ _ _ _).trans (by rw [Nat.card_Icc]; omega)
  · split_ifs with hn
    · exact natDegree_lagrange_Icc_le n k hn _
    · exact (natDegree_C_mul_prod_linear_le _ _ _ _).trans (by rw [Finset.card_range])
  · split_ifs with hn
    · exact natDegree_lagrange_Icc_le n k hn _
    · exact (natDegree_C_mul_prod_linear_le _ _ _ _).trans (by rw [Finset.card_range])
  · split_ifs
    · simp
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [(show (Polynomial.C (n : ℝ) * Polynomial.X + 1) ^ (k + 1) - (Polynomial.C (n : ℝ) *
          Polynomial.X) ^ (k + 1) = ∑ r ∈ Finset.range (k + 1), (Polynomial.C (n : ℝ) *
            Polynomial.X) ^ r * ((Nat.choose (k + 1) r : ℕ) : ℝ[X]) by
        rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
          Nat.cast_one, mul_one, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one])]
      refine natDegree_sum_le_of_forall _ _ k fun r hr ↦ (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_natCast, add_zero]
      exact ((Polynomial.natDegree_pow_le (p := Polynomial.C (n : ℝ) * Polynomial.X)).trans
        (Nat.mul_le_mul_left r ((Polynomial.natDegree_C_mul_le (n : ℝ) Polynomial.X).trans_eq
          Polynomial.natDegree_X))).trans ((mul_one r).le.trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))

private lemma prod_Icc_shift_add {α : Type*} [CommMonoid α] (f : ℕ → α) (a b c : ℕ) :
    ∏ r ∈ Finset.Icc (a + c) (b + c), f r = ∏ r ∈ Finset.Icc a b, f (r + c) :=
  Finset.prod_bij (fun r _ ↦ r - c) (fun _ hr ↦ Finset.mem_Icc.mpr (by
    have := Finset.mem_Icc.mp hr; omega)) (fun _ h1 _ h2 h ↦ by
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
    (fun r hr ↦ ⟨r + c, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega),
      Nat.add_sub_cancel r c⟩) (fun _ hr ↦ by have := Finset.mem_Icc.mp hr; congr 1; omega)

private lemma prod_Icc_insert_left {α : Type*} [CommMonoid α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) : ∏ r ∈ Finset.Icc a b, f r = f a * ∏ r ∈ Finset.Icc (a + 1) b, f r := by
  rw [show Finset.Icc a b = insert a (Finset.Icc (a + 1) b) by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]

private lemma prod_Icc_nat_ne_zero {a b : ℕ} (ha : 1 ≤ a) : ∏ r ∈ Finset.Icc a b, (r : ℝ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hr ↦ Nat.cast_ne_zero.mpr (by
    have := (Finset.mem_Icc.mp hr).1; omega)

private lemma prod_Icc_rev (m a : ℕ) (hm : 1 ≤ m) (hma : a ≤ m) :
    ∏ r ∈ Finset.Icc 1 a, ((m : ℝ) - (r : ℝ)) = ∏ r ∈ Finset.Icc (m - a) (m - 1), (r : ℝ) :=
  Finset.prod_bij (fun r _ ↦ m - r) (fun _ hr ↦ Finset.mem_Icc.mpr (by
    have := Finset.mem_Icc.mp hr; omega)) (fun _ h1 _ h2 h ↦ by
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
    (fun r hr ↦ ⟨m - r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega), by
      have := Finset.mem_Icc.mp hr; omega⟩) fun _ hr ↦ (Nat.cast_sub (by
      have := Finset.mem_Icc.mp hr; omega)).symm

private lemma prod_Icc_split {α : Type*} [CommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) : (∏ r ∈ Finset.Icc a b, f r) *
      (∏ r ∈ Finset.Icc (b + 1) c, f r) = ∏ r ∈ Finset.Icc a c, f r := by
  rw [← (show Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]

private lemma prod_Icc_mul_ratio_eq (g : ℕ → ℝ) (C : ℝ) {a b d c k0 b1 : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) (had : a ≤ d) (hdc : d ≤ c + 1) (hk0 : k0 = d - 1)
    (hb1 : b1 = b + 1) (hd1 : 1 ≤ d) (hne1 : ∏ r ∈ Finset.Icc d c, g r ≠ 0)
    (hne2 : ∏ r ∈ Finset.Icc b1 c, g r ≠ 0) :
    (C / ∏ r ∈ Finset.Icc b1 c, g r) * ∏ r ∈ Finset.Icc a k0, g r =
      C * ((∏ r ∈ Finset.Icc a b, g r) / ∏ r ∈ Finset.Icc d c, g r) := by
  subst hk0 hb1; rw [div_mul_eq_mul_div, mul_div_assoc]; congr 1
  rw [div_eq_div_iff hne2 hne1, prod_Icc_split g hab hbc]
  have h2 := prod_Icc_split g (a := a) (b := d - 1) (c := c) (by omega) (by omega)
  rw [show (d - 1) + 1 = d by omega] at h2; rw [h2]

private lemma prod_Icc_one_sub_mul_one_add_half (k a b : ℕ) (ha : 1 ≤ a) :
    (∏ r ∈ Finset.Icc a b, (1 - ((k : ℝ) + 1) / (2 * (r : ℝ)))) *
      (∏ r ∈ Finset.Icc a b, (1 + ((k : ℝ) + 1) / (2 * (r : ℝ)))⁻¹) =
        (∏ r ∈ Finset.Icc a b, ((r : ℝ) - ((k : ℝ) + 1) / 2)) /
          ∏ s ∈ Finset.Icc (a + k + 1) (b + k + 1), ((s : ℝ) - ((k : ℝ) + 1) / 2) := by
  have hf : ∀ r ∈ Finset.Icc a b, (1 - ((k : ℝ) + 1) / (2 * (r : ℝ))) * (1 + ((k : ℝ) + 1) / (2 *
      (r : ℝ)))⁻¹ = ((r : ℝ) - ((k : ℝ) + 1) / 2) / (((r + k + 1 : ℕ) : ℝ) - ((k : ℝ) + 1) / 2) :=
    fun r hr ↦ by
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
      have hden2 : ((r + k + 1 : ℕ) : ℝ) - ((k : ℝ) + 1) / 2 ≠ 0 := by push_cast; linarith
      rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) hden2]; push_cast; field_simp [hr0]
      ring
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hf, Finset.prod_div_distrib]; congr 1
  rw [show Finset.Icc (a + k + 1) (b + k + 1) = Finset.Icc (a + (k + 1)) (b + (k + 1)) by congr 1,
    prod_Icc_shift_add]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.add_assoc]

private lemma prod_Icc_cast_add (a b : ℕ) :
    ∏ r ∈ Finset.Icc 1 b, ((a : ℝ) + (r : ℝ)) = ∏ s ∈ Finset.Icc (a + 1) (a + b), (s : ℝ) := by
  rw [show Finset.Icc (a + 1) (a + b) = Finset.Icc (1 + a) (b + a) by congr 1 <;> omega,
    prod_Icc_shift_add]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring

private lemma prod_range_sub_half (a m k : ℕ) :
    ∏ j ∈ Finset.range m, ((a : ℝ) + ((j : ℝ) + (1 - ((k : ℝ) + 1) / 2))) =
      ∏ r ∈ Finset.Icc (a + 1) (a + m), ((r : ℝ) - ((k : ℝ) + 1) / 2) :=
  Finset.prod_bij (fun j _ ↦ a + 1 + j) (fun _ hj ↦ Finset.mem_Icc.mpr (by
    have := Finset.mem_range.mp hj; omega)) (fun _ _ _ _ h ↦ Nat.add_left_cancel h) (fun r hr ↦
      ⟨r - (a + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega), by
        have := Finset.mem_Icc.mp hr; omega⟩) fun _ _ ↦ by push_cast; ring

private lemma eval_legsInterpPoly_at_grid (m : LegSMethod) {n k l : ℕ} (hn : 1 ≤ n)
    (hl : l ∈ Finset.Icc 1 (n - 1)) :
    (legsInterpPoly m n k).eval ((l : ℝ) / (n : ℝ)) = legsMethodDiagWeight m n l k := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn; have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1; have hln : l ≤ n - 1 := (Finset.mem_Icc.mp hl).2
  have hl0 : l ≠ 0 := Nat.pos_iff_ne_zero.mp hl1
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
  have hinj : Set.InjOn (fun r : ℕ ↦ (r : ℝ) / (n : ℝ)) (Finset.Icc 1 (n - 1)) :=
    fun _ _ _ _ hab ↦ Nat.cast_injective ((div_left_inj₀ hnne).mp hab)
  let g : ℕ → ℝ := fun r ↦ (r : ℝ) - ((k : ℝ) + 1) / 2
  have hg_ne : ∀ a b : ℕ, k + 2 ≤ a → ∏ r ∈ Finset.Icc a b, g r ≠ 0 := fun a b ha ↦
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ ne_of_gt <| by
      have : ((k : ℝ) + 2) ≤ (r : ℝ) := by exact_mod_cast ha.trans (Finset.mem_Icc.mp hr).1
      dsimp [g]; linarith
  have hg_half : ∀ r : ℕ, 1 ≤ r →
      (1 + ((k : ℝ) + 1) / (2 * (r : ℝ)))⁻¹ = (r : ℝ) / g (r + k + 1) := fun r hr ↦ by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg : g (r + k + 1) ≠ 0 := by dsimp [g]; push_cast; linarith
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) hg]; dsimp [g]; push_cast; field_simp [hr0]
    ring
  have hfg : ∀ a b : ℕ, ∏ x ∈ Finset.Icc a b, ((x : ℝ) * 2 - ((k : ℝ) + 1)) / 2 =
      ∏ r ∈ Finset.Icc a b, g r := fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by dsimp [g]; ring
  cases m with
  | forwardEuler =>
      rw [legsInterpPoly_def]; dsimp only; split_ifs with hnk
      · exact Lagrange.eval_interpolate_at_node _ hinj hl
      · have hnk' : k + 1 < n := Nat.lt_of_not_ge hnk
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, legsMethodDiagWeight_def]
        dsimp only; rw [ite_eq_right hl0, ite_eq_left (by omega : l < n)]
        simp_rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          mul_div_cancel₀ _ hnne]
        by_cases hlk : l ≤ k
        · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hl1, hlk⟩) (sub_self _), mul_zero,
            Finset.prod_eq_zero (i := k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (by push_cast; rw [div_self (by positivity), sub_self]), mul_zero]
        · have hdiv : ∀ r ∈ Finset.Icc (l + 1) (n - 1),
              1 - ((k : ℝ) + 1) / (r : ℝ) = ((r : ℝ) - ((k : ℝ) + 1)) / (r : ℝ) := fun r hr ↦ by
            have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
              (by have := (Finset.mem_Icc.mp hr).1; omega)
            field_simp [hr0]
          have hR : ∏ r ∈ Finset.Icc (l + 1) (n - 1), (1 - ((k : ℝ) + 1) / (r : ℝ)) =
              (∏ r ∈ Finset.Icc (l - k) (n - k - 2), (r : ℝ)) /
                ∏ r ∈ Finset.Icc (l + 1) (n - 1), (r : ℝ) := by
            rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib]; congr 1
            rw [show Finset.Icc (l + 1) (n - 1) = Finset.Icc ((l - k) + (k + 1))
                ((n - k - 2) + (k + 1)) by congr 1 <;> omega, prod_Icc_shift_add]
            exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
          rw [prod_Icc_rev l k (by omega) (by omega), prod_Icc_rev n (k + 1) hn hnk'.le,
            show n - (k + 1) = n - k - 1 by omega, hR, (show ∀ a b c d : ℝ, a / (l : ℝ) * b *
              (c / d) = a * b * (c / ((l : ℝ) * d)) from fun _ _ _ _ ↦ by field_simp [hlne]),
            ← prod_Icc_insert_left (fun r : ℕ ↦ (r : ℝ)) hln]
          exact prod_Icc_mul_ratio_eq (fun r ↦ (r : ℝ)) ((n : ℝ) * ((k : ℝ) + 1)) (by omega)
            (by omega) (by omega) (by omega) rfl (by omega) hl1 (prod_Icc_nat_ne_zero hl1)
            (prod_Icc_nat_ne_zero (by omega))
  | backwardEuler =>
      rw [legsInterpPoly_def]; dsimp only; rw [ite_eq_right hn0, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, legsMethodDiagWeight_def]; dsimp only
      rw [ite_eq_right hl0, ite_eq_left (by omega : l ≤ n)]
      simp_rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_div_cancel₀ _ hnne]
      have hinv : ∀ r ∈ Finset.Icc l n, (1 + ((k : ℝ) + 1) / (r : ℝ))⁻¹ =
          (r : ℝ) / ((r : ℝ) + (k : ℝ) + 1) := fun r hr ↦ by
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
          (by have := (Finset.mem_Icc.mp hr).1; omega)
        field_simp [hr0, (by positivity : 1 + ((k : ℝ) + 1) / (r : ℝ) ≠ 0)]; ring
      have h_prod : ∏ r ∈ Finset.Icc l n, (1 + ((k : ℝ) + 1) / (r : ℝ))⁻¹ =
          ((l : ℝ) * ∏ r ∈ Finset.Icc (l + 1) n, (r : ℝ)) /
            ∏ s ∈ Finset.Icc (l + k + 1) (n + k + 1), (s : ℝ) := by
        rw [Finset.prod_congr rfl hinv, Finset.prod_div_distrib,
          ← prod_Icc_insert_left (fun r : ℕ ↦ (r : ℝ)) (by omega : l ≤ n)]
        congr 1; rw [show Finset.Icc (l + k + 1) (n + k + 1) = Finset.Icc (l + (k + 1))
            (n + (k + 1)) by congr 1, prod_Icc_shift_add]
        exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
      rw [prod_Icc_cast_add l k, prod_Icc_cast_add n (k + 1), ← Nat.add_assoc, h_prod,
        (show ∀ a b c d : ℝ, a / (l : ℝ) * b * ((l : ℝ) * c / d) = a * b * (c / d) from
          fun _ _ _ _ ↦ by field_simp [hlne])]
      exact prod_Icc_mul_ratio_eq (fun r ↦ (r : ℝ)) ((n : ℝ) * ((k : ℝ) + 1)) (by omega) (by omega)
        (by omega) (by omega) (by omega) rfl (by omega) (prod_Icc_nat_ne_zero (by omega))
        (prod_Icc_nat_ne_zero (by omega))
  | bilinear =>
      rw [legsInterpPoly_def]; dsimp only; split_ifs with hnk
      · exact Lagrange.eval_interpolate_at_node _ hinj hl
      · have hnk' : k + 1 < n := Nat.lt_of_not_ge hnk
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, legsMethodDiagWeight_def]
        dsimp only; rw [ite_eq_right hl0, ite_eq_left (by omega : l < n)]
        simp_rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          mul_div_cancel₀ _ hnne, add_sub_assoc]
        have h_den : ∏ j ∈ Finset.range (k + 2), ((n : ℝ) + ((j : ℝ) - ((k : ℝ) + 1) / 2)) =
            ∏ r ∈ Finset.Icc n (n + k + 1), g r := by
          rw [show ∏ j ∈ Finset.range (k + 2), ((n : ℝ) + ((j : ℝ) - ((k : ℝ) + 1) / 2)) =
              ∏ j ∈ Finset.range (k + 2), (((n - 1 : ℕ) : ℝ) + ((j : ℝ) + (1 - ((k : ℝ) + 1) /
                2))) from Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_sub hn]; push_cast; ring]
          simpa [g, show n - 1 + 1 = n by omega, show n - 1 + (k + 2) = n + k + 1 by omega]
            using prod_range_sub_half (n - 1) (k + 2) k
        have h_R : ((n : ℝ) * ((k : ℝ) + 1) / ((l : ℝ) + ((k : ℝ) + 1) / 2)) * (∏ r ∈ Finset.Icc
            (l + 1) (n - 1), (1 - ((k : ℝ) + 1) / (2 * (r : ℝ)))) * (∏ r ∈ Finset.Icc (l + 1) n,
            (1 + ((k : ℝ) + 1) / (2 * (r : ℝ)))⁻¹) = ((n : ℝ) ^ 2 * ((k : ℝ) + 1)) *
            ((∏ r ∈ Finset.Icc (l + 1) (n - 1), g r) / ∏ s ∈ Finset.Icc (l + k + 1)
              (n + k + 1), g s) := by
          have hlk : (l : ℝ) + ((k : ℝ) + 1) / 2 = g (l + k + 1) := by dsimp [g]; push_cast; ring
          rw [prod_Icc_succ_top_nat (fun r ↦ (1 + ((k : ℝ) + 1) / (2 * (r : ℝ)))⁻¹) (by omega) hn,
            show ∀ a b c d : ℝ, a * b * (c * d) = a * (b * c) * d from fun _ _ _ _ ↦ by ring, hlk,
            prod_Icc_one_sub_mul_one_add_half k (l + 1) (n - 1) (by omega), hg_half n hn,
            prod_Icc_insert_left g (by omega : l + k + 1 ≤ n + k + 1),
            prod_Icc_succ_top_nat g (by omega : l + k + 1 + 1 ≤ n + k + 1) (by omega)]
          simp only [show l + 1 + k + 1 = l + k + 1 + 1 by omega,
            show n - 1 + k + 1 = n + k + 1 - 1 by omega]
          have h1 : g (l + k + 1) ≠ 0 := by dsimp [g]; push_cast; linarith
          have h2 : g (n + k + 1) ≠ 0 := by dsimp [g]; push_cast; linarith
          have h3 := hg_ne (l + k + 1 + 1) (n + k + 1 - 1) (by omega)
          rw [show ∏ r ∈ Finset.Icc (l + 1) (n - 1), ((r : ℝ) - ((k : ℝ) + 1) / 2) =
              ∏ r ∈ Finset.Icc (l + 1) (n - 1), g r from rfl]
          field_simp [h1, h2, h3]; rw [hfg, mul_div_cancel_right₀ _ h3]
        rw [prod_range_sub_half l k k, h_den, h_R]
        exact prod_Icc_mul_ratio_eq g ((n : ℝ) ^ 2 * ((k : ℝ) + 1)) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (hg_ne _ _ (by omega)) (hg_ne _ _ (by omega))
  | approxBilinear =>
      rw [legsInterpPoly_def]; dsimp only; split_ifs with hnk
      · exact Lagrange.eval_interpolate_at_node _ hinj hl
      · have hnk' : k + 1 < n := Nat.lt_of_not_ge hnk
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, legsMethodDiagWeight_def]
        dsimp only; rw [ite_eq_right hl0, ite_eq_left (by omega : l ≤ n)]
        simp_rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          mul_div_cancel₀ _ hnne, add_sub_assoc]
        have h_den : ∏ j ∈ Finset.range (k + 1), ((n : ℝ) + (j : ℝ) + (1 - ((k : ℝ) + 1) / 2)) =
            ∏ r ∈ Finset.Icc (n + 1) (n + k + 1), g r :=
          (Finset.prod_congr rfl fun _ _ ↦ add_assoc _ _ _).trans (prod_range_sub_half n (k + 1) k)
        have h_R : ((n : ℝ) / (l : ℝ) * ((k : ℝ) + 1)) * (∏ r ∈ Finset.Icc (l + 1) n,
            (1 - ((k : ℝ) + 1) / (2 * (r : ℝ)))) * (∏ r ∈ Finset.Icc l n, (1 + ((k : ℝ) + 1) /
            (2 * (r : ℝ)))⁻¹) = ((n : ℝ) * ((k : ℝ) + 1)) * ((∏ r ∈ Finset.Icc (l + 1) n, g r) /
              ∏ s ∈ Finset.Icc (l + k + 1) (n + k + 1), g s) := by
          rw [prod_Icc_insert_left (fun r ↦ (1 + ((k : ℝ) + 1) / (2 * (r : ℝ)))⁻¹)
              (by omega : l ≤ n), show ∀ a b c d : ℝ, a * b * (c * d) = a * c * (b * d) from
              fun _ _ _ _ ↦ by ring, prod_Icc_one_sub_mul_one_add_half k (l + 1) n (by omega),
            hg_half l hl1, prod_Icc_insert_left g (by omega : l + k + 1 ≤ n + k + 1)]
          simp only [show l + 1 + k + 1 = l + k + 1 + 1 by omega]
          have h1 : g (l + k + 1) ≠ 0 := by dsimp [g]; push_cast; linarith
          have h2 := hg_ne (l + k + 1 + 1) (n + k + 1) (by omega)
          rw [show ∏ r ∈ Finset.Icc (l + 1) n, ((r : ℝ) - ((k : ℝ) + 1) / 2) =
              ∏ r ∈ Finset.Icc (l + 1) n, g r from rfl]
          field_simp [hlne, h1, h2]; rw [hfg, mul_div_cancel_right₀ _ h2]
        rw [prod_range_sub_half l k k, h_den, h_R]
        exact prod_Icc_mul_ratio_eq g ((n : ℝ) * ((k : ℝ) + 1)) (by omega) (by omega) (by omega)
          (by omega) (by omega) rfl (by omega) (hg_ne _ _ (by omega)) (hg_ne _ _ (by omega))
  | zoh =>
      rw [legsInterpPoly_def]; dsimp only; rw [ite_eq_right hn0, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, mul_div_cancel₀ _ hnne, legsMethodDiagWeight_def]; dsimp only
      rw [ite_eq_left (by omega : l < n), div_pow, div_pow]
      field_simp [pow_ne_zero k hnne, hnne]; rw [pow_succ]; ring

/-- Component polynomial $F^{(n)}_j \in \mathbb{R}[X]$ (`0`-based `j : Fin N`). -/
noncomputable def legsInterpCompPoly (N : ℕ) (m : LegSMethod) (n : ℕ)
    (j : Fin N) : ℝ[X] :=
  ∑ k : Fin N, Polynomial.C (legsEigenV N j k * (1 / ((k.1 : ℝ) + 1))) * legsInterpPoly m n k.1

/-- Definitional equation for `legsInterpCompPoly`. -/
theorem legsInterpCompPoly_def (N : ℕ) (m : LegSMethod) (n : ℕ) (j : Fin N) :
    legsInterpCompPoly N m n j = ∑ k : Fin N,
      Polynomial.C (legsEigenV N j k * (1 / ((k.1 : ℝ) + 1))) * legsInterpPoly m n k.1 := rfl

/-- Vector-valued interpolating polynomial `F^{(n)}(x) : ℝ → EuclideanSpace ℝ (Fin N)`. -/
noncomputable def legsInterpVecPoly (N : ℕ) (m : LegSMethod) (n : ℕ) (x : ℝ) :
    EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j : Fin N ↦ (legsInterpCompPoly N m n j).eval x

/-- Definitional equation for `legsInterpVecPoly`. -/
theorem legsInterpVecPoly_def (N : ℕ) (m : LegSMethod) (n : ℕ) (x : ℝ) :
    legsInterpVecPoly N m n x =
      WithLp.toLp 2 fun j : Fin N ↦ (legsInterpCompPoly N m n j).eval x := rfl

/-- Coordinate projection of `legsInterpVecPoly`. -/
@[simp, grind =]
theorem legsInterpVecPoly_apply (N : ℕ) (m : LegSMethod) (n : ℕ) (x : ℝ) (j : Fin N) :
    legsInterpVecPoly N m n x j = (legsInterpCompPoly N m n j).eval x := rfl

/-- Fixed degree bound for `legsInterpCompPoly`: `(legsInterpCompPoly N m n j).natDegree ≤ j.1`. -/
theorem natDegree_legsInterpCompPoly_le (N : ℕ) (m : LegSMethod) (n : ℕ) (j : Fin N) :
    (legsInterpCompPoly N m n j).natDegree ≤ j.1 := by
  rw [legsInterpCompPoly_def]; refine natDegree_sum_le_of_forall _ _ j.1 fun k _ ↦ ?_
  by_cases hjk : j < k
  · rw [legsEigenV_of_lt hjk, zero_mul, Polynomial.C_0, zero_mul, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · exact (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_legsInterpPoly_le m n k.1).trans
      (Nat.le_of_not_lt fun h ↦ hjk (Fin.mk_lt_mk.mpr h)))

/-- Exact interior-node interpolation: for `n ≥ 1` and `1 ≤ l ≤ n - 1`,
`F^{(n)}_j(l/n) = (α^{(n)}_l)_j`. -/
theorem eval_legsInterpCompPoly_eq_legsMethodWeight (N : ℕ) [NeZero N] (m : LegSMethod)
    {n l : ℕ} (hn : 1 ≤ n) (hl : l ∈ Finset.Icc 1 (n - 1)) (j : Fin N) :
    (legsInterpCompPoly N m n j).eval ((l : ℝ) / (n : ℝ)) = legsMethodWeight N m n l j := by
  rw [legsInterpCompPoly_def, Polynomial.eval_finsetSum, legsMethodWeight_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C,
    eval_legsInterpPoly_at_grid m hn hl]

private lemma abs_poly_eval_sub_le_on_Icc (P : ℝ[X]) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - ((k : ℝ) + 1) * x ^ k| ≤ B := by
  let Q : ℝ[X] := P - Polynomial.C ((k : ℝ) + 1) * Polynomial.X ^ k
  refine ⟨∑ r ∈ Q.support, |Q.coeff r|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx ↦ ?_⟩
  rw [show P.eval x - ((k : ℝ) + 1) * x ^ k = Q.eval x by simp [Q], Polynomial.eval_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg hx.1]; exact hx.2))

private lemma prod_eval_C_mul_X_add {ι : Type*} (s : Finset ι) {n : ℕ} (hn : (n : ℝ) ≠ 0)
    (c : ι → ℝ) (x : ℝ) : (∏ i ∈ s, Polynomial.eval x
      (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C (c i))) =
      (n : ℝ) ^ s.card * ∏ i ∈ s, (x + c i / (n : ℝ)) := by
  rw [Finset.prod_congr rfl fun i _ ↦ (by simp; field_simp [hn] : Polynomial.eval x
      (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C (c i)) =
        (n : ℝ) * (x + c i / (n : ℝ))), Finset.prod_mul_distrib, Finset.prod_const]

private lemma prod_add_div_eq {ι : Type*} (s : Finset ι) {n : ℕ} (hn : (n : ℝ) ≠ 0) (c : ι → ℝ) :
    (∏ i ∈ s, ((n : ℝ) + c i)) = (n : ℝ) ^ s.card * ∏ i ∈ s, (1 + c i / (n : ℝ)) := by
  rw [Finset.prod_congr rfl fun i _ ↦ (by field_simp [hn] :
      (n : ℝ) + c i = (n : ℝ) * (1 + c i / (n : ℝ))), Finset.prod_mul_distrib, Finset.prod_const]

private lemma prod_linear_sub_pow_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) {M : ℝ}
    (hM : ∀ i ∈ s, |c i| ≤ M) (hM0 : 0 ≤ M) {x u : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1) :
    |∏ i ∈ s, (x + c i * u) - x ^ s.card| ≤ (s.card : ℝ) * (1 + M) ^ s.card * |u| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
      simp only [Finset.mem_cons, forall_eq_or_imp] at hM; rw [Finset.prod_cons, Finset.card_cons,
        pow_succ', show (x + c a * u) * (∏ i ∈ s, (x + c i * u)) - x * x ^ s.card =
          (x + c a * u) * ((∏ i ∈ s, (x + c i * u)) - x ^ s.card) + c a * u * x ^ s.card by ring]
      have hxa : |x + c a * u| ≤ 1 + M := (abs_add_le _ _).trans
        (by rw [abs_mul]; linarith [mul_le_mul hM.1 hu (abs_nonneg _) hM0])
      have hM_le : M ≤ (1 + M) ^ (s.card + 1) := by
        nlinarith [one_le_pow₀ (by linarith : 1 ≤ 1 + M) (n := s.card), pow_succ' (1 + M) s.card]
      have h1 := mul_le_mul hxa (ih hM.2) (abs_nonneg _) (by linarith)
      have hxk : |x ^ s.card| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hM.1 (abs_nonneg u)) hxk (abs_nonneg _)
        (by positivity)
      have h3 : (1 + M) * ((s.card : ℝ) * (1 + M) ^ s.card * |u|) + (1 + M) ^ (s.card + 1) * |u| =
          ((s.card + 1 : ℕ) : ℝ) * (1 + M) ^ (s.card + 1) * |u| :=
        by rw [pow_succ' (1 + M) s.card]; push_cast; ring
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul]
      linarith [mul_le_mul_of_nonneg_right hM_le (abs_nonneg u)]

private lemma symProd_sub_pow_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x u : ℝ}, |x| ≤ 1 → |u| ≤ 1 →
      |∏ j ∈ Finset.range k, (x + ((j : ℝ) + 1 - ((k : ℝ) + 1) / 2) * u) - x ^ k| ≤ C * u ^ 2 := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | one => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | more k ih =>
      rcases ih with ⟨Ck, _, hCk⟩; let c : ℝ := ((k : ℝ) + 1) / 2
      refine ⟨(1 + c ^ 2) * Ck + c ^ 2, by positivity, fun {x u} hx hu ↦ ?_⟩
      have hc_u : |(c * u) ^ 2| ≤ c ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), mul_pow]; exact mul_le_of_le_one_right (sq_nonneg c)
          (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu)
      have hfac : |x ^ 2 - (c * u) ^ 2| ≤ 1 + c ^ 2 := (abs_sub _ _).trans (add_le_add
        (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx) hc_u)
      have hxk : |x ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
      have h1 := mul_le_mul hfac (hCk hx hu) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hxk (by positivity : 0 ≤ c ^ 2 * u ^ 2)
      have hadd2 : (∏ j ∈ Finset.range (k + 2), (x + ((j : ℝ) + 1 - (((k + 2 : ℕ) : ℝ) + 1) / 2) *
          u)) = (x ^ 2 - (c * u) ^ 2) * ∏ j ∈ Finset.range k, (x + ((j : ℝ) + 1 - ((k : ℝ) + 1) /
            2) * u) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ', Nat.cast_zero, (show ∏ j ∈
            Finset.range k, (x + (((j + 1 : ℕ) : ℝ) + 1 - (((k + 2 : ℕ) : ℝ) + 1) / 2) * u) =
              ∏ j ∈ Finset.range k, (x + ((j : ℝ) + 1 - ((k : ℝ) + 1) / 2) * u) from
          Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)]; dsimp [c]; push_cast; ring
      rw [hadd2, (show (x ^ 2 - (c * u) ^ 2) * (∏ j ∈ Finset.range k,
          (x + ((j : ℝ) + 1 - ((k : ℝ) + 1) / 2) * u)) - x ^ (k + 2) = (x ^ 2 - (c * u) ^ 2) *
            ((∏ j ∈ Finset.range k, (x + ((j : ℝ) + 1 - ((k : ℝ) + 1) / 2) * u)) - x ^ k) -
          c ^ 2 * u ^ 2 * x ^ k by rw [pow_add]; ring)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg u))]; linarith

private lemma exists_bound_from_cutoff (m : LegSMethod) (k N₀ : ℕ) (Ctail : ℝ) (_ : 0 ≤ Ctail)
    (p : ℕ) (htail : ∀ n : ℕ, N₀ ≤ n → 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpPoly m n k).eval x - ((k : ℝ) + 1) * x ^ k| ≤ Ctail / (n : ℝ) ^ p) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpPoly m n k).eval x - ((k : ℝ) + 1) * x ^ k| ≤ C / (n : ℝ) ^ p := by
  choose Bn hBn0 hBn using fun n ↦ abs_poly_eval_sub_le_on_Icc (legsInterpPoly m n k) k
  refine ⟨Ctail + ∑ n ∈ Finset.Ico 1 N₀, Bn n * (n : ℝ) ^ p, fun n hn x hx ↦ ?_⟩
  by_cases hN : N₀ ≤ n
  · exact (htail n hN hn x hx).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hBn0 r) (by positivity))) (by positivity))
  · have hle : Bn n * (n : ℝ) ^ p ≤ ∑ r ∈ Finset.Ico 1 N₀, Bn r * (r : ℝ) ^ p :=
      Finset.single_le_sum (f := fun r ↦ Bn r * (r : ℝ) ^ p)
        (fun r _ ↦ mul_nonneg (hBn0 r) (by positivity)) (Finset.mem_Ico.mpr ⟨hn, by omega⟩)
    refine (hBn n x hx).trans ((le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) p)).mpr ?_); linarith

private lemma prod_ratio_sub_le (num den : ℝ) (k : ℕ) {C1 C2 u x : ℝ} (_ : 0 ≤ u)
    (hx : |x| ≤ 1) (h1 : |num - x ^ k| ≤ C1 * u) (h2 : |den - 1| ≤ C2 * u) (hden_ge : 1 / 2 ≤ den) :
    |((k : ℝ) + 1) * num / den - ((k : ℝ) + 1) * x ^ k| ≤ (2 * ((k : ℝ) + 1) * (C1 + C2)) * u := by
  have hden_pos : 0 < den := by linarith
  have hnum_bd : |((k : ℝ) + 1) * ((num - x ^ k) + x ^ k * (1 - den))| ≤ ((k : ℝ) + 1) * (C1 * u +
      C2 * u) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 ?_)) (by positivity)
    have hxk : |x ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul hxk h2 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  rw [(show ((k : ℝ) + 1) * num / den - ((k : ℝ) + 1) * x ^ k = ((k : ℝ) + 1) *
      ((num - x ^ k) + x ^ k * (1 - den)) / den by field_simp [hden_pos.ne']; ring),
    abs_div, abs_of_pos hden_pos]
  exact (div_le_div₀ (mul_nonneg (by positivity) (add_nonneg ((abs_nonneg _).trans h1)
    ((abs_nonneg _).trans h2))) hnum_bd (by norm_num) hden_ge).trans_eq (by ring)

private lemma eval_legsInterpPoly_bilinear_eq {n k : ℕ} (hn1 : 1 ≤ n) (hk : k + 1 < n) (x : ℝ) :
    (legsInterpPoly .bilinear n k).eval x =
      ((k : ℝ) + 1) * (∏ j ∈ Finset.range k, (x + ((j : ℝ) + 1 - ((k : ℝ) + 1) / 2) / (n : ℝ))) /
        ∏ j ∈ Finset.range (k + 2), (1 + ((j : ℝ) - ((k : ℝ) + 1) / 2) / (n : ℝ)) := by
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn1)
  have hden : ∏ j ∈ Finset.range (k + 2), ((n : ℝ) + (j : ℝ) - ((k : ℝ) + 1) / 2) =
      (n : ℝ) ^ (k + 2) * ∏ j ∈ Finset.range (k + 2), (1 + ((j : ℝ) - ((k : ℝ) + 1) / 2) /
        (n : ℝ)) := by simpa only [add_sub_assoc, Finset.card_range] using
          prod_add_div_eq (Finset.range (k + 2)) hnne (fun j ↦ (j : ℝ) - ((k : ℝ) + 1) / 2)
  rw [legsInterpPoly_def]; dsimp only; rw [ite_eq_right (by omega : ¬n ≤ k + 1),
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, prod_eval_C_mul_X_add
    (Finset.range k) hnne, hden, Finset.card_range, pow_add (n : ℝ) k 2]
  field_simp [hnne]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring

private lemma exists_bound_eval_legsInterpPoly_sub (m : LegSMethod) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpPoly m n k).eval x - ((k : ℝ) + 1) * x ^ k| ≤ C / (n : ℝ) := by
  have hcancel1 : ∀ (n : ℕ), (n : ℝ) ≠ 0 → ∀ d A B : ℝ,
      ((n : ℝ) * d / ((n : ℝ) ^ (k + 1) * B)) * ((n : ℝ) ^ k * A) = d * A / B :=
    fun n hn d A B ↦ by rw [pow_succ]; field_simp [hn]
  have hprod_eval : ∀ (s₁ s₂ : Finset ℕ) (a b : ℕ → ℝ) (M : ℝ) (_ : 0 ≤ M)
      (_ : ∀ i ∈ s₁, |a i| ≤ M) (_ : ∀ i ∈ s₂, |b i| ≤ M) (_ : s₁.card = k) (N₁ : ℕ)
      (_ : ∀ n : ℕ, N₁ ≤ n → 1 ≤ n → ∀ x : ℝ, (legsInterpPoly m n k).eval x =
        ((k : ℝ) + 1) * (∏ i ∈ s₁, (x + a i / (n : ℝ))) / ∏ i ∈ s₂, (1 + b i / (n : ℝ))),
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |(legsInterpPoly m n k).eval x - ((k : ℝ) + 1) * x ^ k| ≤ C / (n : ℝ) := by
    intro s₁ s₂ a b M hM0 ha hb hc N₁ heval
    let C1 : ℝ := (k : ℝ) * (1 + M) ^ k; let C2 : ℝ := (s₂.card : ℝ) * (1 + M) ^ s₂.card
    let N₀ : ℕ := max N₁ (Nat.ceil (2 * C2) + 1)
    simpa only [pow_one] using exists_bound_from_cutoff m k N₀ (2 * ((k : ℝ) + 1) * (C1 + C2))
      (by positivity) 1 fun n hnN hn1 x hx ↦ by
      have hu : |1 / (n : ℝ)| ≤ 1 :=
        (abs_of_pos (by positivity)).trans_le ((one_div (n : ℝ)).symm ▸ inv_le_one_of_one_le₀ (by
          exact_mod_cast hn1))
      have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
      have hnum := prod_linear_sub_pow_le s₁ a ha hM0 hx1 hu
      have hden := prod_linear_sub_pow_le s₂ b hb hM0 (x := 1) (by norm_num) hu
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      simp only [mul_one_div, one_pow, hc, abs_of_pos hpos] at hnum hden
      have hC2_le : (s₂.card : ℝ) * (1 + M) ^ s₂.card / (n : ℝ) ≤ 1 / 2 := by
        have hN : (Nat.ceil (2 * C2) : ℝ) + 1 ≤ (N₀ : ℝ) := by
          exact_mod_cast le_max_right N₁ (Nat.ceil (2 * C2) + 1)
        have hnN' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn1)]; change C2 ≤ 1 / 2 * (n : ℝ)
        linarith [Nat.le_ceil (2 * C2)]
      rw [heval n (le_trans (le_max_left _ _) hnN) hn1 x, pow_one]
      exact (prod_ratio_sub_le _ _ k (by positivity) hx1 hnum hden
        (by linarith [(abs_le.mp hden).1])).trans_eq (by ring)
  have hhalf_bd : ∀ j : ℕ, (j : ℝ) ≤ (k : ℝ) + 1 → |(j : ℝ) - ((k : ℝ) + 1) / 2| ≤ (k : ℝ) + 2 :=
    fun j hj ↦ by rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have hhalf_bd1 : ∀ j : ℕ, j ≤ k → |(j : ℝ) + 1 - ((k : ℝ) + 1) / 2| ≤ (k : ℝ) + 2 := fun j hj ↦ by
    have : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have hr_bd : ∀ b : ℕ, b ≤ k + 1 → ∀ r ∈ Finset.Icc 1 b, |(r : ℝ)| ≤ (k : ℝ) + 1 :=
    fun _ hb r hr ↦ (abs_of_nonneg (Nat.cast_nonneg _)).trans_le
      (by exact_mod_cast (Finset.mem_Icc.mp hr).2.trans hb)
  cases m with
  | forwardEuler =>
      refine hprod_eval (Finset.Icc 1 k) (Finset.Icc 1 (k + 1)) (fun r ↦ -(r : ℝ)) (fun r ↦
        -(r : ℝ)) ((k : ℝ) + 1) (by positivity) (fun r hr ↦ (abs_neg (r : ℝ)).symm ▸
        hr_bd k (Nat.le_succ k) r hr) (fun r hr ↦ (abs_neg (r : ℝ)).symm ▸ hr_bd (k + 1)
        le_rfl r hr) (by rw [Nat.card_Icc]; omega) (k + 2) fun n _ hn1 x ↦ ?_
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn1)
      have hnum : (∏ r ∈ Finset.Icc 1 k, Polynomial.eval x (Polynomial.C (n : ℝ) * Polynomial.X -
          Polynomial.C (r : ℝ))) = ∏ r ∈ Finset.Icc 1 k, Polynomial.eval x
          (Polynomial.C (n : ℝ) * Polynomial.X + Polynomial.C (-(r : ℝ))) :=
        Finset.prod_congr rfl fun _ _ ↦ by rw [Polynomial.C_neg, sub_eq_add_neg]
      have hden : ∏ r ∈ Finset.Icc 1 (k + 1), ((n : ℝ) - (r : ℝ)) = (n : ℝ) ^ (k + 1) *
          ∏ r ∈ Finset.Icc 1 (k + 1), (1 + (-(r : ℝ)) / (n : ℝ)) := by
        simpa only [sub_eq_add_neg, Nat.card_Icc, Nat.add_sub_cancel] using
          prod_add_div_eq (Finset.Icc 1 (k + 1)) hnne (fun r ↦ -(r : ℝ))
      rw [legsInterpPoly_def]; dsimp only; rw [ite_eq_right (by omega : ¬n ≤ k + 1),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hnum,
        prod_eval_C_mul_X_add (Finset.Icc 1 k) hnne, hden, Nat.card_Icc, Nat.add_sub_cancel]
      exact hcancel1 n hnne _ _ _
  | backwardEuler =>
      refine hprod_eval (Finset.Icc 1 k) (Finset.Icc 1 (k + 1)) (fun r ↦ (r : ℝ)) (fun r ↦ (r : ℝ))
        ((k : ℝ) + 1) (by positivity) (hr_bd k (Nat.le_succ k)) (hr_bd (k + 1) le_rfl)
        (by rw [Nat.card_Icc]; omega) 1 fun n _ hn1 x ↦ ?_
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn1)
      rw [legsInterpPoly_def]; dsimp only; rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hn1),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, prod_eval_C_mul_X_add
        (Finset.Icc 1 k) hnne, prod_add_div_eq (Finset.Icc 1 (k + 1)) hnne, Nat.card_Icc,
        Nat.add_sub_cancel, Nat.card_Icc, Nat.add_sub_cancel]; exact hcancel1 n hnne _ _ _
  | bilinear =>
      have hbd2 : ∀ j ∈ Finset.range (k + 2), |(j : ℝ) - ((k : ℝ) + 1) / 2| ≤ (k : ℝ) + 2 :=
        fun j hj ↦ hhalf_bd j (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      refine hprod_eval (Finset.range k) (Finset.range (k + 2)) (fun j ↦ (j : ℝ) + 1 - ((k : ℝ) +
        1) / 2) (fun j ↦ (j : ℝ) - ((k : ℝ) + 1) / 2) ((k : ℝ) + 2) (by positivity) (fun j hj ↦
        hhalf_bd1 j (Finset.mem_range.mp hj).le) hbd2 (Finset.card_range k) (k + 2) fun n _ hn1
        x ↦ eval_legsInterpPoly_bilinear_eq hn1 (by omega) x
  | approxBilinear =>
      refine hprod_eval (Finset.range k) (Finset.range (k + 1)) (fun j ↦ (j : ℝ) + 1 - ((k : ℝ) +
        1) / 2) (fun j ↦ (j : ℝ) + 1 - ((k : ℝ) + 1) / 2) ((k : ℝ) + 2) (by positivity) (fun j hj ↦
        hhalf_bd1 j (Finset.mem_range.mp hj).le) (fun j hj ↦ hhalf_bd1 j (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hj))) (Finset.card_range k) (k + 2) fun n _ hn1 x ↦ ?_
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn1)
      have hden : ∏ j ∈ Finset.range (k + 1), ((n : ℝ) + (j : ℝ) + 1 - ((k : ℝ) + 1) / 2) =
          (n : ℝ) ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (1 + ((j : ℝ) + 1 - ((k : ℝ) + 1) / 2) /
            (n : ℝ)) := by
        simpa only [add_sub_assoc, add_assoc, Finset.card_range] using
          prod_add_div_eq (Finset.range (k + 1)) hnne (fun j ↦ (j : ℝ) + 1 - ((k : ℝ) + 1) / 2)
      rw [legsInterpPoly_def]; dsimp only; rw [ite_eq_right (by omega : ¬n ≤ k + 1),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, prod_eval_C_mul_X_add
        (Finset.range k) hnne, hden, Finset.card_range]; exact hcancel1 n hnne _ _ _
  | zoh =>
      refine ⟨∑ r ∈ Finset.range k, (Nat.choose (k + 1) r : ℝ), fun n hn1 x hx ↦ ?_⟩
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn1)
      have heval : (legsInterpPoly .zoh n k).eval x = ((k : ℝ) + 1) * x ^ k +
          ∑ r ∈ Finset.range k, (Nat.choose (k + 1) r : ℝ) * x ^ r / (n : ℝ) ^ (k - r) := by
        rw [legsInterpPoly_def]; dsimp only; rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hn1),
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, add_pow, Finset.sum_range_succ, Nat.choose_self,
          Nat.sub_self, pow_zero, mul_one, Nat.cast_one, mul_one, add_sub_cancel_right,
          Finset.sum_range_succ, mul_add, Finset.mul_sum, add_comm]; congr 1
        · rw [Nat.add_sub_cancel_left, one_pow, mul_one, Nat.choose_succ_self_right, mul_pow,
            ← mul_assoc, one_div, inv_mul_cancel_left₀ (pow_ne_zero k hnne)]; push_cast; ring
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [one_pow, mul_one, mul_pow, one_div, (show (n : ℝ) ^ k = (n : ℝ) ^ (k - r) *
            (n : ℝ) ^ r by rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hr).le]),
            mul_inv]; field_simp [pow_ne_zero (k - r) hnne, pow_ne_zero r hnne]
      rw [heval, add_sub_cancel_left]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_div]; refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow, abs_of_nonneg
        hx.1, abs_of_nonneg (Nat.cast_nonneg n)]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2)
        (Nat.cast_nonneg _)) (Nat.cast_pos.mpr hn1) (le_self_pow₀ (by exact_mod_cast hn1)
        (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt (Finset.mem_range.mp hr))))).trans_eq
        (by rw [mul_one])

private lemma exists_bound_eval_legsInterpPoly_bilinear_sub (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpPoly .bilinear n k).eval x - ((k : ℝ) + 1) * x ^ k| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C1, _, hC1⟩ := symProd_sub_pow_le k; obtain ⟨C2, _, hC2⟩ := symProd_sub_pow_le (k + 2)
  let N₀ : ℕ := max (k + 2) (Nat.ceil (Real.sqrt (2 * C2)) + 1)
  refine exists_bound_from_cutoff .bilinear k N₀ (2 * ((k : ℝ) + 1) * (C1 + C2)) (by positivity) 2
    fun n hnN hn1 x hx ↦ ?_
  have hu : |(n : ℝ)⁻¹| ≤ 1 := (abs_of_pos (by positivity)).trans_le (inv_le_one_of_one_le₀ (by
    exact_mod_cast hn1))
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hnum := hC1 hx1 hu; have hden := hC2 (x := 1) (by norm_num) hu; simp only [one_pow] at hden
  have h_u2 : C2 * (n : ℝ)⁻¹ ^ 2 ≤ 1 / 2 := by
    by_cases hC20 : C2 = 0
    · simp [hC20]
    · have hN2 : (Nat.ceil (Real.sqrt (2 * C2)) : ℝ) + 1 ≤ (N₀ : ℝ) := by
        exact_mod_cast le_max_right (k + 2) (Nat.ceil (Real.sqrt (2 * C2)) + 1)
      have hN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      have hceil : Real.sqrt (2 * C2) ≤ (n : ℝ) := by linarith [Nat.le_ceil (Real.sqrt (2 * C2))]
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [(Real.sqrt_le_iff.mp hceil).2]
  have h_eq := eval_legsInterpPoly_bilinear_eq hn1 (by omega : k + 1 < n) x
  simp_rw [fun a : ℝ ↦ div_eq_mul_inv a (n : ℝ)] at h_eq
  rw [h_eq, (show (∏ j ∈ Finset.range (k + 2), (1 + ((j : ℝ) - ((k : ℝ) + 1) / 2) * (n : ℝ)⁻¹)) =
      ∏ j ∈ Finset.range (k + 2), (1 + ((j : ℝ) + 1 - (((k + 2 : ℕ) : ℝ) + 1) / 2) * (n : ℝ)⁻¹)
      from Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)]
  exact (prod_ratio_sub_le _ _ k (by positivity) hx1 hnum hden
    (by linarith [(abs_le.mp hden).1])).trans_eq (by ring)

private lemma exists_bound_eval_legsInterpCompPoly_rate (N : ℕ) [NeZero N] (m : LegSMethod)
    (j : Fin N) (p : ℕ) (hp : ∀ k : Fin N, ∃ Ck : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpPoly m n k.1).eval x - ((k.1 : ℝ) + 1) * x ^ k.1| ≤ Ck / (n : ℝ) ^ p) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpCompPoly N m n j).eval x - legsSpectralPolyVec N x j| ≤ C / (n : ℝ) ^ p := by
  choose Ck hCk using hp
  refine ⟨∑ k : Fin N, |legsEigenV N j k| * (Ck k / ((k.1 : ℝ) + 1)), fun n hn x hx ↦ ?_⟩
  rw [legsInterpCompPoly_def, Polynomial.eval_finsetSum, (show legsSpectralPolyVec N x j =
      ∑ k : Fin N, legsEigenV N j k * (1 / ((k.1 : ℝ) + 1)) * (((k.1 : ℝ) + 1) * x ^ k.1) by
    rw [legsSpectralPolyVec_apply, ← sum_legsEigenV_pow_eq_shiftedLegendre]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(by positivity : ((k.1 : ℝ) + 1) ≠ 0)]),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, abs_mul, abs_mul, one_div, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < (k.1 : ℝ) + 1)]
  exact (mul_le_mul_of_nonneg_left (hCk k n hn x hx) (by positivity)).trans_eq (by ring)

/-- Uniform $O(1/n)$ convergence rate on $[0, 1]$ for `legsInterpCompPoly` toward
`legsSpectralPolyVec`. -/
theorem exists_bound_eval_legsInterpCompPoly_sub (N : ℕ) [NeZero N] (m : LegSMethod) (j : Fin N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpCompPoly N m n j).eval x - legsSpectralPolyVec N x j| ≤ C / (n : ℝ) := by
  simpa using exists_bound_eval_legsInterpCompPoly_rate N m j 1 fun k ↦ by
    simpa using exists_bound_eval_legsInterpPoly_sub m k.1

/-- Uniform $O(1/n^2)$ convergence rate on $[0, 1]$ for the bilinear interpolating polynomial. -/
theorem exists_bound_eval_legsInterpCompPoly_bilinear_sub (N : ℕ) [NeZero N] (j : Fin N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(legsInterpCompPoly N .bilinear n j).eval x - legsSpectralPolyVec N x j| ≤ C / (n : ℝ) ^ 2 :=
  exists_bound_eval_legsInterpCompPoly_rate N .bilinear j 2 fun k ↦
    exists_bound_eval_legsInterpPoly_bilinear_sub k.1

/-- Pointwise convergence of `legsInterpCompPoly` on $[0, 1]$ toward `legsSpectralPolyVec`. -/
theorem tendsto_eval_legsInterpCompPoly (N : ℕ) [NeZero N] (m : LegSMethod) (j : Fin N)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Filter.Tendsto (fun n : ℕ ↦
      (legsInterpCompPoly N m n j).eval x) Filter.atTop (nhds (legsSpectralPolyVec N x j)) := by
  obtain ⟨C, hC⟩ := exists_bound_eval_legsInterpCompPoly_sub N m j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun n : ℕ ↦ C / (n : ℝ)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs] using hC n hn x hx

/-- Vector-valued pointwise convergence of `legsInterpVecPoly` toward `legsSpectralPolyVec`. -/
theorem tendsto_legsInterpVecPoly (N : ℕ) [NeZero N] (m : LegSMethod)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Filter.Tendsto (fun n : ℕ ↦ legsInterpVecPoly N m n x)
      Filter.atTop (nhds (legsSpectralPolyVec N x)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun j ↦ tendsto_eval_legsInterpCompPoly N m j hx)).congr fun _ ↦ rfl

end PolynomialInterpolation

end Papers.arxiv_2412_08595
