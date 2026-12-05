module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Jain, Puneet Singla, Roshan Eapen,
   "Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation", arXiv:2411.10900,
   https://arxiv.org/abs/2411.10900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import Papers.arxiv_2411_10900.CollocationSparse
public import Papers.arxiv_2411_10900.FokkerPlanck

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Covariance

/-!
# Liouville PDF Transport, Two-Body Hamiltonian Dynamics, and Orbit Maneuvers

This module formalizes the Liouville determinant formula, the method of characteristics for
probability density propagation, the departure-PDF log-collocation factorization, the
volume-preserving two-body orbital dynamics, and the post-maneuver mean and covariance propagation
for impulsive orbit transfer maneuvers from Jain, Singla, and Eapen (`arXiv:2411.10900`).

## Main declarations

* `hasDerivAt_det`, `hasDerivAt_det_matrixODE`, `det_matrixODE_eq_exp_integral_trace`:
  Jacobi's derivative formula for `Matrix.det` and Liouville's exponential-trace formula for linear
  matrix ODEs.
* `vecDivergence`, `flowJacobian_hasDerivAt`, `det_flowJacobian_eq_exp_integral_div`,
  `eq_statepdf_method_of_characteristics`, `eq_statepdf_method_of_characteristics_univ`,
  `method_of_characteristics_nonlinear_witness`:
  Variational ODE for a `C^2` flow via Clairaut symmetry of mixed second derivatives, positivity
  and exponential-divergence formula for the flow Jacobian determinant, exact pushforward PDF
  evolution by the method of characteristics, and an explicit nonlinear non-vacuity witness.
* `twoBodyHamiltonian`, `twoBodyDrift`, `twoBodyHamiltonian_contDiffAt`,
  `twoBodyDrift_eq_phaseHamiltonianDrift`, `twoBodyDrift_div_eq_zero`, `twoBodyFlow_det_eq_one`,
  `twoBodyFlow_pdf_transport`, `twoBodyFlow_local_hypotheses_witness`:
  Three-dimensional two-body Hamiltonian and drift on `PhaseSpace 3`, `C^2` smoothness away from
  collision (`q ≠ 0`), vanishing phase-space divergence, volume/density preservation along any
  local collision-free two-body flow, and a LEO non-vacuity witness.
* `departurePdfFactor`, `log_departurePdfFactor`, `departureCollocationRhs`,
  `departure_collocation_iff`:
  Multiplicative departure PDF factorization `p_{k+1} = δp * p_k` and exact equivalence with the
  collocation linear system `A *ᵥ δc = b`.
* `ntwControlInput`, `ntwControlInput_norm_sq`, `postManeuverVelocity`, `postManeuver_mean`,
  `postManeuver_covarianceBilin`:
  Earth-centered inertial NTW impulsive burn input vector, Euclidean magnitude `‖u‖² = Δv²`, and
  exact mean and centered covariance propagation under independent initial velocity and burn errors.
* `erratum_uncentered_second_moment_maneuver`:
  Explicit counterexample showing that the uncentered second-moment propagation formula fails for
  nonzero-mean velocities whereas the centered covariance formula `postManeuver_covarianceBilin`
  holds identically.

## Source correspondence

* Liouville determinant formula, method of characteristics, and state PDF evolution:
  `src/03_numeric.tex` (lines 105–124).
* Departure PDF factorization and collocation linear system: `src/03_numeric.tex`
  (lines 125–169).
* Two-body equations of motion, NTW impulsive control input, and post-maneuver mean/covariance
  propagation: `src/03_numeric.tex` (lines 191–264).

## Formalization notes

* In `src/03_numeric.tex` (line 260), the post-maneuver covariance equation defines
  `Σ_{v₁} = E[v₁ v₁ᵀ]` (the uncentered second moment) and omits the cross-mean terms
  `E[v₀] (T E[u₀])ᵀ + T E[u₀] E[v₀]ᵀ` when equating it to
  `E[v₀ v₀ᵀ] + T E[u₀ u₀ᵀ] Tᵀ`. For independent random vectors with nonzero means, the uncentered
  equality fails (`erratum_uncentered_second_moment_maneuver`), whereas the centered covariance
  identity (`postManeuver_covarianceBilin`) holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2411_10900

open MeasureTheory Filter Matrix ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace ENNReal

noncomputable section

/-! ### Jacobi's Formula and Liouville's Matrix ODE Identity -/

/-- Jacobi's formula for the derivative of `Matrix.det` along a differentiable matrix path `M`,
expressed via the row-replacement determinants. -/
theorem hasDerivAt_det_sum_updateRow {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).det)
      (∑ i : Fin n, ((M t).updateRow i (M' i)).det) t := by
  have hentry : ∀ i j : Fin n, HasDerivAt (fun s ↦ M s i j) (M' i j) t := fun i j ↦
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun s ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M s i (σ i))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M t j (σ j)) * M' i (σ i)) t := by
    intro σ
    have hprod : HasDerivAt (fun s ↦ ∏ i : Fin n, M s i (σ i))
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M t j (σ j)) * M' i (σ i)) t := by
      simpa [smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := Finset.univ)
          (f := fun i s ↦ M s i (σ i)) (f' := fun i ↦ M' i (σ i))
          (fun i _ ↦ hentry i (σ i))
    exact hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℝ))
  have hsum : HasDerivAt
      (fun s ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M s i (σ i))
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M t j (σ j)) * M' i (σ i)) t :=
    HasDerivAt.fun_sum fun σ _ ↦ hterm σ
  have hfun : (fun s ↦ (M s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M s i (σ i) := by
    ext s
    rw [← Matrix.det_transpose (M s), Matrix.det_apply']
    rfl
  have hval :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M t j (σ j)) * M' i (σ i)) =
      ∑ i : Fin n, ((M t).updateRow i (M' i)).det := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.det_transpose ((M t).updateRow i (M' i)), Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hupd :
        ∏ j : Fin n, (((M t).updateRow i (M' i))ᵀ) (σ j) j =
          ∏ j : Fin n, Function.update (fun r ↦ M t r (σ r)) i (M' i (σ i)) j := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij]
    rw [hupd, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ j ∈ Finset.univ.erase i, M t j (σ j)) * M' i (σ i)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (M' i (σ i) * ∏ j ∈ Finset.univ.erase i, M t j (σ j))
    rw [mul_comm (∏ j ∈ Finset.univ.erase i, M t j (σ j)) (M' i (σ i))]
  rw [hfun]
  exact hval ▸ hsum

/-- Jacobi's formula for the derivative of `Matrix.det`:
`d/dt det(M(t)) = Tr(adjugate(M(t)) * M'(t))`. -/
theorem hasDerivAt_det {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).det) (((M t).adjugate * M').trace) t := by
  have hrow := hasDerivAt_det_sum_updateRow hM
  have htr : (((M t).adjugate * M').trace) = ∑ i : Fin n, ((M t).updateRow i (M' i)).det := by
    calc
      ((M t).adjugate * M').trace
        = ∑ j : Fin n, ∑ i : Fin n, (M t).adjugate j i * M' i j := by
            simp [Matrix.trace, Matrix.mul_apply]
      _ = ∑ i : Fin n, ∑ j : Fin n, (M t).adjugate j i * M' i j := Finset.sum_comm
      _ = ∑ i : Fin n, ((M t).updateRow i (M' i)).det := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcol :
                ((M t).updateRow i (M' i)).det =
                  ∑ j : Fin n, (M t).adjugate j i * M' i j := by
              have hc : ((M t)ᵀ).cramer (M' i) i = (((M t)ᵀ).adjugate *ᵥ M' i) i :=
                congr_fun (Matrix.cramer_eq_adjugate_mulVec (M t)ᵀ (M' i)) i
              rw [Matrix.cramer_transpose_apply, ← Matrix.adjugate_transpose] at hc
              rw [hc]
              rfl
            exact hcol.symm
  exact htr ▸ hrow

/-- Liouville's differential equation for the determinant of a matrix ODE `M' = A * M`:
`d/dt det(M(t)) = Tr(A(t)) * det(M(t))`. -/
theorem hasDerivAt_det_matrixODE {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hM : HasDerivAt M (A * M t) t) :
    HasDerivAt (fun s ↦ (M s).det) (A.trace * (M t).det) t := by
  have hrow := hasDerivAt_det_sum_updateRow hM
  have hval : (∑ i : Fin n, ((M t).updateRow i ((A * M t) i)).det) = A.trace * (M t).det := by
    have hterm : ∀ i : Fin n,
        ((M t).updateRow i ((A * M t) i)).det = A i i * (M t).det := by
      intro i
      have hrow_eq : (A * M t) i = ∑ k : Fin n, A i k • M t k := by
        ext j
        simp [Matrix.mul_apply, smul_eq_mul]
      rw [hrow_eq, Matrix.det_updateRow_sum, smul_eq_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    rfl
  exact hval ▸ hrow

/-- Liouville's exponential-trace formula: if `M 0 = 1` and `M'(s) = A(s) * M(s)` on `uIcc 0 t`
with `A` continuous on `uIcc 0 t`, then `det(M(t)) = exp(∫ s in 0..t, Tr(A(s)))`. -/
theorem det_matrixODE_eq_exp_integral_trace {n : ℕ} {M A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (hM0 : M 0 = 1) (hA : ContinuousOn A (Set.uIcc 0 t))
    (hM : ∀ s ∈ Set.uIcc 0 t, HasDerivAt M (A s * M s) s) :
    (M t).det = Real.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  let trA : ℝ → ℝ := fun s ↦ (A s).trace
  have htr_cont : ContinuousOn trA (Set.uIcc 0 t) :=
    continuousOn_finsetSum _ fun i _ ↦
      (continuous_apply_apply i i).continuousOn.comp hA (fun _ _ ↦ Set.mem_univ _)
  have htr_int : IntervalIntegrable trA volume 0 t := htr_cont.intervalIntegrable
  let g : ℝ → ℝ := fun s ↦ (M s).det * Real.exp (- ∫ u in (0 : ℝ)..s, trA u)
  have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
    have hM_cont : ContinuousOn (fun s ↦ (M s).det) (Set.uIcc 0 t) :=
      HasDerivAt.continuousOn fun s hs ↦ hasDerivAt_det_matrixODE (hM s hs)
    have hint_cont : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, trA u) (Set.uIcc 0 t) := by
      rcases le_total 0 t with ht | ht
      · rw [Set.uIcc_of_le ht]
        exact (intervalIntegral.continuousOn_primitive_interval' htr_int
          (Set.left_mem_uIcc)).mono (by rw [Set.uIcc_of_le ht])
      · rw [Set.uIcc_of_ge ht]
        exact (intervalIntegral.continuousOn_primitive_interval' htr_int
          (Set.left_mem_uIcc)).mono (by rw [Set.uIcc_of_ge ht])
    exact hM_cont.mul (hint_cont.neg.rexp)
  have hg_deriv : ∀ s ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivAt g 0 s := by
    intro s hs
    have hs_mem : s ∈ Set.uIcc 0 t := Set.Ioo_subset_Icc_self hs
    have hopen : Set.Ioo (min 0 t) (max 0 t) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have htr_cont_oo : ContinuousOn trA (Set.Ioo (min 0 t) (max 0 t)) :=
      htr_cont.mono Set.Ioo_subset_Icc_self
    have htr_cont_at : ContinuousAt trA s := htr_cont_oo.continuousAt hopen
    have hmeas : StronglyMeasurableAtFilter trA (𝓝 s) :=
      htr_cont_oo.stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hint_s : IntervalIntegrable trA volume 0 s :=
      htr_int.mono_set (Set.uIcc_subset_uIcc_left hs_mem)
    have hint_deriv : HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, trA v) (trA s) s :=
      intervalIntegral.integral_hasDerivAt_right hint_s hmeas htr_cont_at
    have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (- ∫ v in (0 : ℝ)..u, trA v))
        (Real.exp (- ∫ v in (0 : ℝ)..s, trA v) * (- trA s)) s :=
      hint_deriv.neg.exp
    have hM_s : HasDerivAt (fun u ↦ (M u).det) (trA s * (M s).det) s :=
      hasDerivAt_det_matrixODE (hM s hs_mem)
    have hmul := hM_s.mul hexp_deriv
    have hzero : (trA s * (M s).det) * Real.exp (- ∫ v in (0 : ℝ)..s, trA v) +
        (M s).det * (Real.exp (- ∫ v in (0 : ℝ)..s, trA v) * (- trA s)) = 0 := by
      ring
    exact hzero ▸ hmul
  have hint_g : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t := intervalIntegrable_const
  have hg_eq : ∫ s in (0 : ℝ)..t, (0 : ℝ) = g t - g 0 := by
    rcases le_total 0 t with ht | ht
    · rw [Set.uIcc_of_le ht] at hg_cont
      rw [min_eq_left ht, max_eq_right ht] at hg_deriv
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv hint_g
    · rw [Set.uIcc_of_ge ht] at hg_cont
      rw [min_eq_right ht, max_eq_left ht] at hg_deriv
      rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv hint_g.symm,
        neg_sub]
  simp only [intervalIntegral.integral_zero] at hg_eq
  have hg0 : g 0 = 1 := by
    simp [g, hM0]
  have hgt : (M t).det * Real.exp (- ∫ u in (0 : ℝ)..t, trA u) = 1 := by
    linarith
  calc
    (M t).det = (M t).det * (Real.exp (- ∫ u in (0 : ℝ)..t, trA u) *
        Real.exp (∫ u in (0 : ℝ)..t, trA u)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = ((M t).det * Real.exp (- ∫ u in (0 : ℝ)..t, trA u)) *
        Real.exp (∫ u in (0 : ℝ)..t, trA u) := by ring
    _ = Real.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
          rw [hgt, one_mul]

/-! ### Method of Characteristics and Liouville PDF Transport -/

/-- Divergence `∇ · f(x) = Tr(Df(x))` of a vector field `f : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def vecDivergence {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  (LinearMap.toMatrix' (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).trace

@[simp]
theorem vecDivergence_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecDivergence f x =
      (LinearMap.toMatrix' (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).trace := rfl

theorem vecDivergence_eq_sum_partialDeriv {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (hf : DifferentiableAt ℝ f x) :
    vecDivergence f x = ∑ i : Fin n, partialDeriv i (fun y ↦ f y i) x := by
  rw [vecDivergence_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  have hcomp : fderiv ℝ (fun y ↦ f y i) x =
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).comp
        (fderiv ℝ f x) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp x
      hf.hasFDerivAt |>.fderiv
  rw [partialDeriv_def, hcomp]
  rfl

/-- Variational matrix ODE `d/ds D_x F(s, x₀) = D f(F(s, x₀), s) * D_x F(s, x₀)` along a `C^2`
flow `F` driven by a `C^1` vector field `f`. -/
theorem flowJacobian_hasDerivAt {n : ℕ}
    {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {s : ℝ} {x₀ : Fin n → ℝ}
    (hF_cd : ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y s) (F s x₀))
    (hode : ∀ᶠ y in 𝓝 x₀, HasDerivAt (fun u ↦ F u y) (f (F s y) s) s) :
    HasDerivAt
      (fun u ↦ LinearMap.toMatrix' (fderiv ℝ (F u) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      (LinearMap.toMatrix' (fderiv ℝ (fun y ↦ f y s) (F s x₀) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) *
        LinearMap.toMatrix' (fderiv ℝ (F s) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) s := by
  let U : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := Function.uncurry F
  have hU_symm : IsSymmSndFDerivAt ℝ U (s, x₀) := hF_cd.isSymmSndFDerivAt (by simp)
  have hU_cd1 : ContDiffAt ℝ 1 (fderiv ℝ U) (s, x₀) := hF_cd.fderiv_right_succ
  have hU_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ U) (s, x₀) :=
    hU_cd1.differentiableAt one_ne_zero
  obtain ⟨W, hW_nhds, hW_cd⟩ := hF_cd.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hW_nhds with ⟨V, hVW, hVopen, hsV⟩
  have hU_ev_diff : ∀ᶠ p in 𝓝 (s, x₀), DifferentiableAt ℝ U p := by
    filter_upwards [hVopen.mem_nhds hsV] with p hp
    exact (hW_cd.contDiffAt (mem_of_superset (hVopen.mem_nhds hp) hVW)).differentiableAt
      two_ne_zero
  have h_slice_ev : ∀ᶠ p in 𝓝 (s, x₀),
      DifferentiableAt ℝ (F p.1) p.2 ∧
        fderiv ℝ (F p.1) p.2 =
          (fderiv ℝ U p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) := by
    filter_upwards [hU_ev_diff] with p hp
    have hinr : HasFDerivAt (fun y : Fin n → ℝ ↦ (p.1, y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp : HasFDerivAt (fun y ↦ U (p.1, y))
        ((fderiv ℝ U p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) p.2 :=
      hp.hasFDerivAt.comp (f := fun y : Fin n → ℝ ↦ (p.1, y)) p.2 hinr
    change HasFDerivAt (F p.1)
      ((fderiv ℝ U p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) p.2 at hcomp
    exact ⟨hcomp.differentiableAt, hcomp.fderiv⟩
  have h_slice_here :
      DifferentiableAt ℝ (F s) x₀ ∧
        fderiv ℝ (F s) x₀ =
          (fderiv ℝ U (s, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) :=
    h_slice_ev.self_of_nhds
  have h_time_ev : ∀ᶠ y in 𝓝 x₀,
      fderiv ℝ U (s, y) ((1 : ℝ), (0 : Fin n → ℝ)) = f (F s y) s := by
    have hcont : ContinuousAt (fun y : Fin n → ℝ ↦ (s, y)) x₀ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hU_ev_diff, hode] with y hy hy_ode
    have hinl : HasDerivAt (fun u : ℝ ↦ (u, y)) ((1 : ℝ), (0 : Fin n → ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have h1 : HasDerivAt (U ∘ fun u : ℝ ↦ (u, y))
        (fderiv ℝ U (s, y) ((1 : ℝ), (0 : Fin n → ℝ))) s :=
      hy.hasFDerivAt.comp_hasDerivAt s hinl
    exact h1.unique hy_ode
  have h_dt_dx : HasDerivAt (fun u ↦ fderiv ℝ (F u) x₀)
      ((fderiv ℝ (fderiv ℝ U) (s, x₀) ((1 : ℝ), (0 : Fin n → ℝ))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) s := by
    have hpath : HasDerivAt (fun u : ℝ ↦ (u, x₀)) ((1 : ℝ), (0 : Fin n → ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x₀)
    have hfd_U : HasDerivAt (fun u ↦ fderiv ℝ U (u, x₀))
        (fderiv ℝ (fderiv ℝ U) (s, x₀) ((1 : ℝ), (0 : Fin n → ℝ))) s :=
      hU_fderiv_diff.hasFDerivAt.comp_hasDerivAt s hpath
    let post : (ℝ × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ]
        ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
      (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ)) (Fin n → ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))
    have hcomp : HasDerivAt (fun u ↦ (fderiv ℝ U (u, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)))
        ((fderiv ℝ (fderiv ℝ U) (s, x₀) ((1 : ℝ), (0 : Fin n → ℝ))).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) s :=
      post.hasFDerivAt.comp_hasDerivAt s hfd_U
    have hev : (fun u ↦ fderiv ℝ (F u) x₀) =ᶠ[𝓝 s]
        fun u ↦ (fderiv ℝ U (u, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ (u, x₀)) s := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hcont.preimage_mem_nhds h_slice_ev] with u hu
      exact hu.2
    exact hcomp.congr_of_eventuallyEq hev
  have h_rhs_eq :
      (fderiv ℝ (fderiv ℝ U) (s, x₀) ((1 : ℝ), (0 : Fin n → ℝ))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) =
        (fderiv ℝ (fun y ↦ f y s) (F s x₀)).comp (fderiv ℝ (F s) x₀) := by
    have hinr : HasFDerivAt (fun y : Fin n → ℝ ↦ (s, y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) x₀ :=
      (hasFDerivAt_const s x₀).prodMk (hasFDerivAt_id x₀)
    have hfd_s : HasFDerivAt (fun y : Fin n → ℝ ↦ fderiv ℝ U (s, y))
        ((fderiv ℝ (fderiv ℝ U) (s, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) x₀ :=
      hU_fderiv_diff.hasFDerivAt.comp x₀ hinr
    have hev_lin : HasFDerivAt (fun y : Fin n → ℝ ↦ fderiv ℝ U (s, y) ((1 : ℝ), (0 : Fin n → ℝ)))
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) ((1 : ℝ), (0 : Fin n → ℝ))).comp
          ((fderiv ℝ (fderiv ℝ U) (s, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)))) x₀ :=
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) ((1 : ℝ), (0 : Fin n → ℝ))).hasFDerivAt.comp
        x₀ hfd_s
    have hcomp_f : HasFDerivAt (fun y : Fin n → ℝ ↦ f (F s y) s)
        ((fderiv ℝ (fun y ↦ f y s) (F s x₀)).comp (fderiv ℝ (F s) x₀)) x₀ :=
      hf_diff.hasFDerivAt.comp x₀ h_slice_here.1.hasFDerivAt
    have h_ev_symm : (fun y : Fin n → ℝ ↦ f (F s y) s) =ᶠ[𝓝 x₀]
        fun y : Fin n → ℝ ↦ fderiv ℝ U (s, y) ((1 : ℝ), (0 : Fin n → ℝ)) :=
      h_time_ev.mono fun y hy ↦ hy.symm
    have heq_fd :
        (ContinuousLinearMap.apply ℝ (Fin n → ℝ) ((1 : ℝ), (0 : Fin n → ℝ))).comp
          ((fderiv ℝ (fderiv ℝ U) (s, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) =
          (fderiv ℝ (fun y ↦ f y s) (F s x₀)).comp (fderiv ℝ (F s) x₀) :=
      (hev_lin.congr_of_eventuallyEq h_ev_symm).unique hcomp_f
    ext v i
    have h1 := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ L v i) heq_fd
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      hU_symm ((1 : ℝ), (0 : Fin n → ℝ)) ((0 : ℝ), v)] using h1
  let toMatL : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun L ↦ LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      map_add' := fun L₁ L₂ ↦ by
        ext i j
        simp [LinearMap.toMatrix'_apply]
      map_smul' := fun c L ↦ by
        ext i j
        simp [LinearMap.toMatrix'_apply]
      cont := by
        refine continuous_matrix fun i j ↦ ?_
        change Continuous (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ L (Pi.single j 1) i)
        exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (Fin n → ℝ)
          (Pi.single j 1)).continuous }
  have hmat := toMatL.hasFDerivAt.comp_hasDerivAt s (h_rhs_eq ▸ h_dt_dx)
  have hmul_eq : toMatL ((fderiv ℝ (fun y ↦ f y s) (F s x₀)).comp (fderiv ℝ (F s) x₀)) =
      LinearMap.toMatrix' (fderiv ℝ (fun y ↦ f y s) (F s x₀) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) *
        LinearMap.toMatrix' (fderiv ℝ (F s) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    change LinearMap.toMatrix'
        (((fderiv ℝ (fun y ↦ f y s) (F s x₀) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).comp
          (fderiv ℝ (F s) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = _
    exact LinearMap.toMatrix'_comp _ _
  exact hmul_eq ▸ hmat

/-- Liouville's Jacobian determinant formula along characteristics of a `C^2` flow `F` generated
by a `C^1` vector field `f`:
`det D_x F(t, x₀) = exp (∫ s in 0..t, ∇ · f(F(s, x₀), s))`. -/
theorem det_flowJacobian_eq_exp_integral_div {n : ℕ}
    {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {t : ℝ} {x₀ : Fin n → ℝ}
    (hF0 : F 0 = id)
    (hF_cd : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀))
    (hf_diff : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ (fun y ↦ f y s) (F s x₀))
    (hf_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ f y s) (F s x₀)) (Set.uIcc 0 t))
    (hode : ∀ s ∈ Set.uIcc 0 t, ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun u ↦ F u x) (f (F s x) s) s) :
    LinearMap.det (fderiv ℝ (F t) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      Real.exp (∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀)) := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    LinearMap.toMatrix' (fderiv ℝ (F s) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    LinearMap.toMatrix' (fderiv ℝ (fun y ↦ f y s) (F s x₀) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hM0 : M 0 = 1 := by
    simp only [M, hF0]
    have hfd : fderiv ℝ (id : (Fin n → ℝ) → (Fin n → ℝ)) x₀ = ContinuousLinearMap.id ℝ _ :=
      fderiv_fun_id
    rw [hfd]
    exact LinearMap.toMatrix'_id
  have hA_cont : ContinuousOn A (Set.uIcc 0 t) := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    change ContinuousOn (fun s ↦ (fderiv ℝ (fun y ↦ f y s) (F s x₀)) (Pi.single j 1) i)
      (Set.uIcc 0 t)
    have hev : ContinuousOn (fun s ↦ (fderiv ℝ (fun y ↦ f y s) (F s x₀)) (Pi.single j 1))
        (Set.uIcc 0 t) :=
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1)).continuous.comp_continuousOn
        hf_cont
    exact (continuous_apply i).continuousOn.comp hev (fun _ _ ↦ Set.mem_univ _)
  have hM_ode : ∀ s ∈ Set.uIcc 0 t, HasDerivAt M (A s * M s) s := fun s hs ↦
    flowJacobian_hasDerivAt (hF_cd s hs) (hf_diff s hs) (hode s hs)
  have hdet := det_matrixODE_eq_exp_integral_trace hM0 hA_cont hM_ode
  rw [← LinearMap.det_toMatrix']
  exact hdet

/-- Positivity of the flow Jacobian determinant along a `C^2` characteristic flow. -/
theorem det_flowJacobian_pos {n : ℕ}
    {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {t : ℝ} {x₀ : Fin n → ℝ}
    (hF0 : F 0 = id)
    (hF_cd : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀))
    (hf_diff : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ (fun y ↦ f y s) (F s x₀))
    (hf_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ f y s) (F s x₀)) (Set.uIcc 0 t))
    (hode : ∀ s ∈ Set.uIcc 0 t, ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun u ↦ F u x) (f (F s x) s) s) :
    0 < LinearMap.det (fderiv ℝ (F t) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  rw [det_flowJacobian_eq_exp_integral_div hF0 hF_cd hf_diff hf_cont hode]
  exact Real.exp_pos _

/-- Method of characteristics for PDF evolution on a domain `U`: pushing forward an initial
density `p₀` along an invertible `C^2` flow `F t` yields the transformed measure with density
`p₀(F_inv x) * exp (- ∫ s in 0..t, ∇ · f(F s (F_inv x), s))` on `F t '' U`. -/
theorem eq_statepdf_method_of_characteristics {n : ℕ}
    {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {t : ℝ} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U)
    (hF0 : F 0 = id)
    (hF_cd : ∀ x₀ ∈ U, ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀))
    (hf_diff : ∀ x₀ ∈ U, ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ (fun y ↦ f y s) (F s x₀))
    (hf_cont : ∀ x₀ ∈ U,
      ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ f y s) (F s x₀)) (Set.uIcc 0 t))
    (hode : ∀ x₀ ∈ U, ∀ s ∈ Set.uIcc 0 t,
      ∀ᶠ y in 𝓝 x₀, HasDerivAt (fun u ↦ F u y) (f (F s y) s) s)
    (hF_diff_t : ∀ x₀ ∈ U, DifferentiableAt ℝ (F t) x₀)
    (hF_inj : Set.InjOn (F t) U)
    {F_inv : (Fin n → ℝ) → (Fin n → ℝ)}
    (h_left_inv : ∀ x₀ ∈ U, F_inv (F t x₀) = x₀)
    (p₀ : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in (F t '' U),
        ENNReal.ofReal (p₀ (F_inv x) *
          Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s (F_inv x)))) *
          g x ∂volume =
      ∫⁻ x₀ in U, ENNReal.ofReal (p₀ x₀) * g (F t x₀) ∂volume := by
  have hfderiv_within : ∀ x₀ ∈ U,
      HasFDerivWithinAt (F t) (fderiv ℝ (F t) x₀) U x₀ :=
    fun x₀ hx₀ ↦ (hF_diff_t x₀ hx₀).hasFDerivAt.hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) hU hfderiv_within hF_inj
    (fun x ↦ ENNReal.ofReal (p₀ (F_inv x) *
      Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s (F_inv x)))) * g x)
  rw [hcov]
  refine setLIntegral_congr_fun hU fun x₀ hx₀ ↦ ?_
  have hdet_eq :
      LinearMap.det (fderiv ℝ (F t) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        Real.exp (∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀)) :=
    det_flowJacobian_eq_exp_integral_div hF0 (hF_cd x₀ hx₀) (hf_diff x₀ hx₀)
      (hf_cont x₀ hx₀) (hode x₀ hx₀)
  have hdet_pos :
      0 < LinearMap.det (fderiv ℝ (F t) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    rw [hdet_eq]
    exact Real.exp_pos _
  have habs :
      |(fderiv ℝ (F t) x₀).det| =
        Real.exp (∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀)) := by
    change |LinearMap.det (fderiv ℝ (F t) x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = _
    rw [abs_of_pos hdet_pos, hdet_eq]
  rw [habs, h_left_inv x₀ hx₀, ← mul_assoc]
  congr 1
  by_cases hp : 0 ≤ p₀ x₀
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    calc
      Real.exp (∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀)) *
          (p₀ x₀ * Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀)))
        = p₀ x₀ * (Real.exp (∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀)) *
            Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀))) := by ring
      _ = p₀ x₀ * 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = p₀ x₀ := mul_one _
  · have hple : p₀ x₀ ≤ 0 := le_of_not_ge hp
    have hprod_le : p₀ x₀ *
        Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s x₀)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hple (Real.exp_pos _).le
    rw [ENNReal.ofReal_of_nonpos hprod_le, ENNReal.ofReal_of_nonpos hple, mul_zero]

/-- Global pushforward density identity for the method of characteristics when `F t` is a
bijective diffeomorphism on `Fin n → ℝ`. -/
theorem eq_statepdf_method_of_characteristics_univ {n : ℕ}
    {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {t : ℝ}
    (hF0 : F 0 = id)
    (hF_cd : ∀ x₀ : Fin n → ℝ, ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀))
    (hf_diff : ∀ x₀ : Fin n → ℝ, ∀ s ∈ Set.uIcc 0 t,
      DifferentiableAt ℝ (fun y ↦ f y s) (F s x₀))
    (hf_cont : ∀ x₀ : Fin n → ℝ,
      ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ f y s) (F s x₀)) (Set.uIcc 0 t))
    (hode : ∀ s ∈ Set.uIcc 0 t, ∀ x, HasDerivAt (fun u ↦ F u x) (f (F s x) s) s)
    (hF_diff_t : Differentiable ℝ (F t))
    (hF_bij : Function.Bijective (F t))
    {F_inv : (Fin n → ℝ) → (Fin n → ℝ)}
    (h_left_inv : ∀ x₀, F_inv (F t x₀) = x₀)
    (p₀ : (Fin n → ℝ) → ℝ) :
    (volume.withDensity (fun x₀ ↦ ENNReal.ofReal (p₀ x₀))).map (F t) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ (F_inv x) *
        Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s (F_inv x))))) := by
  ext s hs
  have hmeas_Ft : Measurable (F t) := hF_diff_t.continuous.measurable
  rw [Measure.map_apply hmeas_Ft hs,
    withDensity_apply _ (hmeas_Ft hs),
    withDensity_apply _ hs]
  have hcov := eq_statepdf_method_of_characteristics (U := Set.univ) MeasurableSet.univ hF0
    (fun x₀ _ ↦ hF_cd x₀) (fun x₀ _ ↦ hf_diff x₀) (fun x₀ _ ↦ hf_cont x₀)
    (fun _ _ s hs ↦ Eventually.of_forall (hode s hs))
    (fun x₀ _ ↦ hF_diff_t x₀) hF_bij.injective.injOn (fun x₀ _ ↦ h_left_inv x₀)
    p₀ (s.indicator 1)
  have himg : F t '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact hF_bij.surjective.range_eq
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
  have hlhs :
      ∫⁻ x, ENNReal.ofReal (p₀ (F_inv x) *
          Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s (F_inv x)))) *
          s.indicator 1 x =
        ∫⁻ x in s, ENNReal.ofReal (p₀ (F_inv x) *
          Real.exp (- ∫ s in (0 : ℝ)..t, vecDivergence (fun y ↦ f y s) (F s (F_inv x)))) := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  have hrhs :
      ∫⁻ x₀, ENNReal.ofReal (p₀ x₀) * s.indicator 1 (F t x₀) =
        ∫⁻ x₀ in F t ⁻¹' s, ENNReal.ofReal (p₀ x₀) := by
    rw [← lintegral_indicator (hmeas_Ft hs)]
    refine lintegral_congr fun x₀ ↦ ?_
    by_cases hx : F t x₀ ∈ s <;> simp [hx]
  rw [hlhs, hrhs] at hcov
  exact hcov.symm

/-- Non-vacuity witness for `det_flowJacobian_eq_exp_integral_div` and
`eq_statepdf_method_of_characteristics_univ` on a nonlinear flow with unit divergence
`f(y, s) = (y₀, y₀²)` over `[0, 1]`. -/
theorem method_of_characteristics_nonlinear_witness :
    let f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun y _ ↦ ![y 0, (y 0) ^ 2]
    let F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun s x ↦
      ![Real.exp s * x 0, x 1 + ((Real.exp (2 * s) - 1) / 2) * (x 0) ^ 2]
    let F_inv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦
      ![Real.exp (-1) * y 0, y 1 - ((Real.exp 2 - 1) / 2) * (Real.exp (-1) * y 0) ^ 2]
    (∀ s x, vecDivergence (fun y ↦ f y s) x = 1) ∧
      (∀ x₀, LinearMap.det (fderiv ℝ (F 1) x₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = Real.exp 1) ∧
      (∀ p₀ : (Fin 2 → ℝ) → ℝ,
        (volume.withDensity (fun x₀ ↦ ENNReal.ofReal (p₀ x₀))).map (F 1) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ (F_inv x) *
            Real.exp (- ∫ s in (0 : ℝ)..(1 : ℝ),
              vecDivergence (fun y ↦ f y s) (F s (F_inv x)))))) := by
  intro f F F_inv
  have hF0 : F 0 = id := by ext x i; fin_cases i <;> simp [F]
  have hF_cd : ContDiff ℝ 2 (Function.uncurry F) :=
    contDiff_pi.2 fun i ↦ by fin_cases i <;> dsimp [Function.uncurry, F] <;> fun_prop
  have hf0_cd : ContDiff ℝ 2 (fun y : Fin 2 → ℝ ↦ ![y 0, (y 0) ^ 2]) :=
    contDiff_pi.2 fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  have hf_diff : ∀ s x, DifferentiableAt ℝ (fun y ↦ f y s) x :=
    fun _ x ↦ hf0_cd.contDiffAt.differentiableAt two_ne_zero
  have hf_cont : ∀ x₀ : Fin 2 → ℝ,
      ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ f y s) (F s x₀)) (Set.uIcc 0 1) := fun x₀ ↦
    ((hf0_cd.fderiv_right (m := 0) (by decide)).continuous.comp
      (hF_cd.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
  have hode : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ x, HasDerivAt (fun u ↦ F u x) (f (F s x) s) s := by
    intro s _ x
    refine hasDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · simpa [F, f] using (Real.hasDerivAt_exp s).mul_const (x 0)
    · have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (Real.exp (2 * s) * 2) s := by
        simpa using ((hasDerivAt_id s).const_mul 2).exp
      have hval : Real.exp (2 * s) * (x 0) ^ 2 = (Real.exp s * x 0) ^ 2 := by
        rw [two_mul, Real.exp_add]; ring
      simpa [F, f, ← hval] using
        (((hexp.sub_const 1).div_const 2).mul_const ((x 0) ^ 2)).const_add (x 1)
  have hdiv : ∀ s x, vecDivergence (fun y ↦ f y s) x = 1 := fun s x ↦ by
    rw [vecDivergence_eq_sum_partialDeriv _ x (hf_diff s x), Fin.sum_univ_two]
    have h0 : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single 0 (1 : ℝ)) s 0) 1 0 := by
      have : (fun t : ℝ ↦ f (x + t • Pi.single 0 (1 : ℝ)) s 0) = fun t ↦ x 0 + t := by
        ext t; simp [f]
      simpa [this] using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have h1 : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single 1 (1 : ℝ)) s 1) 0 0 := by
      have : (fun t : ℝ ↦ f (x + t • Pi.single 1 (1 : ℝ)) s 1) = fun _ ↦ (x 0) ^ 2 := by
        ext t; simp [f]
      simpa [this] using hasDerivAt_const (0 : ℝ) ((x 0) ^ 2)
    rw [partialDeriv_eq_deriv_line ((differentiableAt_pi.mp (hf_diff s x)) 0),
      partialDeriv_eq_deriv_line ((differentiableAt_pi.mp (hf_diff s x)) 1),
      h0.deriv, h1.deriv, add_zero]
  have hdet : ∀ x₀,
      LinearMap.det (fderiv ℝ (F 1) x₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = Real.exp 1 := fun x₀ ↦ by
    have h := det_flowJacobian_eq_exp_integral_div hF0 (fun _ _ ↦ hF_cd.contDiffAt)
      (fun s _ ↦ hf_diff s (F s x₀)) (hf_cont x₀) (fun s hs ↦ Eventually.of_forall (hode s hs))
    simpa only [hdiv, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] using h
  have hF_diff_1 : Differentiable ℝ (F 1) :=
    (hF_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have h_left_inv : ∀ x₀, F_inv (F 1 x₀) = x₀ := fun x₀ ↦ by
    ext i; fin_cases i
    · change Real.exp (-1) * (Real.exp 1 * x₀ 0) = x₀ 0
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · change x₀ 1 + ((Real.exp (2 * 1) - 1) / 2) * (x₀ 0) ^ 2 -
          ((Real.exp 2 - 1) / 2) * (Real.exp (-1) * (Real.exp 1 * x₀ 0)) ^ 2 = x₀ 1
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one,
        add_sub_cancel_right]
  have h_right_inv : ∀ y, F 1 (F_inv y) = y := fun y ↦ by
    ext i; fin_cases i
    · change Real.exp 1 * (Real.exp (-1) * y 0) = y 0
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    · change y 1 - ((Real.exp 2 - 1) / 2) * (Real.exp (-1) * y 0) ^ 2 +
          ((Real.exp (2 * 1) - 1) / 2) * (Real.exp (-1) * y 0) ^ 2 = y 1
      rw [mul_one, sub_add_cancel]
  have hF_bij : Function.Bijective (F 1) :=
    Function.bijective_iff_has_inverse.mpr ⟨F_inv, h_left_inv, h_right_inv⟩
  exact ⟨hdiv, hdet, fun p₀ ↦
    eq_statepdf_method_of_characteristics_univ hF0 (fun _ _ _ ↦ hF_cd.contDiffAt)
      (fun x₀ s _ ↦ hf_diff s (F s x₀)) hf_cont hode hF_diff_1 hF_bij h_left_inv p₀⟩

/-! ### Two-Body Hamiltonian Dynamics and Volume Preservation -/

/-- Three-dimensional two-body orbital Hamiltonian
`H(r, v) = (1/2) ‖v‖² - μ / ‖r‖` on `PhaseSpace 3`. -/
noncomputable def twoBodyHamiltonian (μ : ℝ) (z : PhaseSpace 3) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin 3, (z.2 i) ^ 2) - μ / Real.sqrt (∑ i : Fin 3, (z.1 i) ^ 2)

@[simp]
theorem twoBodyHamiltonian_def (μ : ℝ) (z : PhaseSpace 3) :
    twoBodyHamiltonian μ z =
      (1 / 2 : ℝ) * (∑ i : Fin 3, (z.2 i) ^ 2) -
        μ / Real.sqrt (∑ i : Fin 3, (z.1 i) ^ 2) := rfl

/-- Three-dimensional two-body orbital equations of motion
`ṙ = v`, `v̇ = - (μ / ‖r‖³) r`. -/
noncomputable def twoBodyDrift (μ : ℝ) (z : PhaseSpace 3) : PhaseSpace 3 :=
  (z.2, fun i ↦ - (μ / (Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2)) ^ 3) * z.1 i)

@[simp]
theorem twoBodyDrift_def (μ : ℝ) (z : PhaseSpace 3) :
    twoBodyDrift μ z =
      (z.2, fun i ↦ - (μ / (Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2)) ^ 3) * z.1 i) := rfl

private lemma sum_sq_pos_of_ne_zero {r : Fin 3 → ℝ} (hr : r ≠ 0) :
    0 < ∑ i : Fin 3, (r i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin 3, (r i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (r i)
  refine lt_of_le_of_ne hnn ?_
  intro heq
  apply hr
  ext i
  have hi : (r i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (r j)).mp heq.symm i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

/-- Away from collision (`z.1 ≠ 0`), the two-body Hamiltonian is `C²`. -/
theorem twoBodyHamiltonian_contDiffAt (μ : ℝ) {z : PhaseSpace 3} (hz : z.1 ≠ 0) :
    ContDiffAt ℝ 2 (twoBodyHamiltonian μ) z := by
  have hr2_pos : 0 < ∑ i : Fin 3, (z.1 i) ^ 2 := sum_sq_pos_of_ne_zero hz
  have hsqrt_ne : Real.sqrt (∑ i : Fin 3, (z.1 i) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hr2_pos).ne'
  have hkin : ContDiffAt ℝ 2 (fun w : PhaseSpace 3 ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, (w.2 i) ^ 2) z :=
    by fun_prop
  have hr2_cd : ContDiffAt ℝ 2 (fun w : PhaseSpace 3 ↦ ∑ i : Fin 3, (w.1 i) ^ 2) z := by
    fun_prop
  have hsqrt_cd :
      ContDiffAt ℝ 2 (fun w : PhaseSpace 3 ↦ Real.sqrt (∑ i : Fin 3, (w.1 i) ^ 2)) z :=
    hr2_cd.sqrt hr2_pos.ne'
  have hpot : ContDiffAt ℝ 2
      (fun w : PhaseSpace 3 ↦ μ / Real.sqrt (∑ i : Fin 3, (w.1 i) ^ 2)) z :=
    contDiffAt_const.div hsqrt_cd hsqrt_ne
  exact hkin.sub hpot

/-- Away from collision (`z.1 ≠ 0`), the two-body drift coincides with the canonical
Hamiltonian vector field `phaseHamiltonianDrift (twoBodyHamiltonian μ) z`. -/
theorem twoBodyDrift_eq_phaseHamiltonianDrift (μ : ℝ) {z : PhaseSpace 3} (hz : z.1 ≠ 0) :
    twoBodyDrift μ z = phaseHamiltonianDrift (twoBodyHamiltonian μ) z := by
  have hr2_pos : 0 < ∑ i : Fin 3, (z.1 i) ^ 2 := sum_sq_pos_of_ne_zero hz
  have hr_pos : 0 < Real.sqrt (∑ i : Fin 3, (z.1 i) ^ 2) := Real.sqrt_pos.mpr hr2_pos
  have hr_ne : Real.sqrt (∑ i : Fin 3, (z.1 i) ^ 2) ≠ 0 := hr_pos.ne'
  have hH_diff : DifferentiableAt ℝ (twoBodyHamiltonian μ) z :=
    (twoBodyHamiltonian_contDiffAt μ hz).differentiableAt two_ne_zero
  rw [twoBodyDrift_def, phaseHamiltonianDrift_def]
  ext i
  · have hline :
        (fun t : ℝ ↦ twoBodyHamiltonian μ (z + t • ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ)))) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * ((z.2 i + t) ^ 2 +
            ∑ j ∈ Finset.univ.erase i, (z.2 j) ^ 2) -
            μ / Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2) := by
      ext t
      simp only [twoBodyHamiltonian_def, Prod.fst_add, Prod.snd_add,
        Prod.smul_mk, smul_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hother : ∑ j ∈ Finset.univ.erase i,
            (z.2 j + t * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) ^ 2 =
            ∑ j ∈ Finset.univ.erase i, (z.2 j) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [Pi.single_eq_of_ne hji]
        rw [Pi.single_eq_same, mul_one, hother]
      · simp
    have hlin : HasDerivAt (fun t : ℝ ↦ z.2 i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.2 i)
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ (1 / 2 : ℝ) * ((z.2 i + t) ^ 2 +
          ∑ j ∈ Finset.univ.erase i, (z.2 j) ^ 2) -
          μ / Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2))
        ((1 / 2 : ℝ) * (2 * (z.2 i + 0) ^ 1 * 1)) 0 :=
      (((hlin.pow 2).add_const _).const_mul (1 / 2 : ℝ)).sub_const _
    have hline_deriv :
        fderiv ℝ (twoBodyHamiltonian μ) z ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ)) = z.2 i := by
      have hpath : HasDerivAt
          (fun t : ℝ ↦ z + t • ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ)))
          ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ))).const_add z
      have hcomp : HasDerivAt
          (twoBodyHamiltonian μ ∘ fun t : ℝ ↦
            z + t • ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ)))
          ((fderiv ℝ (twoBodyHamiltonian μ) z) ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ))) 0 := by
        have h0 : z + (0 : ℝ) • ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ)) = z := by simp
        have hH' : HasFDerivAt (twoBodyHamiltonian μ) (fderiv ℝ (twoBodyHamiltonian μ) z)
            (z + (0 : ℝ) • ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ))) := by
          rw [h0]
          exact hH_diff.hasFDerivAt
        exact hH'.comp_hasDerivAt 0 hpath
      have hcomp' : HasDerivAt
          (fun t : ℝ ↦ (1 / 2 : ℝ) * ((z.2 i + t) ^ 2 +
            ∑ j ∈ Finset.univ.erase i, (z.2 j) ^ 2) -
            μ / Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2))
          ((fderiv ℝ (twoBodyHamiltonian μ) z) ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ))) 0 := by
        rwa [Function.comp_def, hline] at hcomp
      rw [hcomp'.unique hderiv]
      ring
    have hp : partialDerivP i (twoBodyHamiltonian μ) z = z.2 i := by
      rw [partialDerivP_def, hline_deriv]
    exact hp.symm
  · have hline :
        (fun t : ℝ ↦ twoBodyHamiltonian μ (z + t • (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ)))) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * (∑ j : Fin 3, (z.2 j) ^ 2) -
            μ / Real.sqrt ((z.1 i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2) := by
      ext t
      simp only [twoBodyHamiltonian_def, Prod.fst_add, Prod.snd_add,
        Prod.smul_mk, smul_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 3
      · simp
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hother : ∑ j ∈ Finset.univ.erase i,
            (z.1 j + t * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) ^ 2 =
            ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [Pi.single_eq_of_ne hji]
        rw [Pi.single_eq_same, mul_one, hother]
    have hsum0 : (z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2 =
        ∑ j : Fin 3, (z.1 j) ^ 2 := by
      rw [add_zero]
      exact Finset.add_sum_erase Finset.univ (fun j ↦ (z.1 j) ^ 2) (Finset.mem_univ i)
    have hsum_ne : (z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2 ≠ 0 := by
      rw [hsum0]
      exact hr2_pos.ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ z.1 i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.1 i)
    have hsq : HasDerivAt
        (fun t : ℝ ↦ (z.1 i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2)
        (2 * (z.1 i + 0) ^ 1 * 1) 0 :=
      (hlin.pow 2).add_const _
    have hsqrt : HasDerivAt
        (fun t : ℝ ↦ Real.sqrt ((z.1 i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2))
        ((2 * (z.1 i + 0) ^ 1 * 1) /
          (2 * Real.sqrt ((z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2))) 0 := by
      have hs := hsq.sqrt hsum_ne
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs
    have hsqrt0_ne : Real.sqrt ((z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2) ≠ 0 := by
      rw [hsum0]
      exact hr_ne
    have hdiv : HasDerivAt
        (fun t : ℝ ↦ μ /
          Real.sqrt ((z.1 i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2))
        ((- μ * ((2 * (z.1 i + 0) ^ 1 * 1) /
          (2 * Real.sqrt ((z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2)))) /
          (Real.sqrt ((z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2)) ^ 2) 0 := by
      have hd := (hasDerivAt_const 0 μ).div hsqrt hsqrt0_ne
      convert hd using 1
      ring
    have hfull : HasDerivAt
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (∑ j : Fin 3, (z.2 j) ^ 2) -
          μ / Real.sqrt ((z.1 i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2))
        (0 - (- μ * ((2 * (z.1 i + 0) ^ 1 * 1) /
          (2 * Real.sqrt ((z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2)))) /
          (Real.sqrt ((z.1 i + 0) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2)) ^ 2) 0 := by
      have hs := (hasDerivAt_const 0 ((1 / 2 : ℝ) * ∑ j : Fin 3, (z.2 j) ^ 2)).sub hdiv
      convert hs using 1
    have hline_deriv :
        fderiv ℝ (twoBodyHamiltonian μ) z (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ)) =
          (μ / (Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2)) ^ 3) * z.1 i := by
      have hpath : HasDerivAt
          (fun t : ℝ ↦ z + t • (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ)))
          (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ))).const_add z
      have hcomp : HasDerivAt
          (twoBodyHamiltonian μ ∘ fun t : ℝ ↦
            z + t • (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ)))
          ((fderiv ℝ (twoBodyHamiltonian μ) z) (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ))) 0 := by
        have h0 : z + (0 : ℝ) • (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ)) = z := by simp
        have hH' : HasFDerivAt (twoBodyHamiltonian μ) (fderiv ℝ (twoBodyHamiltonian μ) z)
            (z + (0 : ℝ) • (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ))) := by
          rw [h0]
          exact hH_diff.hasFDerivAt
        exact hH'.comp_hasDerivAt 0 hpath
      have hcomp' : HasDerivAt
          (fun t : ℝ ↦ (1 / 2 : ℝ) * (∑ j : Fin 3, (z.2 j) ^ 2) -
            μ / Real.sqrt ((z.1 i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (z.1 j) ^ 2))
          ((fderiv ℝ (twoBodyHamiltonian μ) z) (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ))) 0 := by
        rwa [Function.comp_def, hline] at hcomp
      rw [hcomp'.unique hfull, hsum0]
      field_simp [hr_ne]
      ring
    have hq : partialDerivQ i (twoBodyHamiltonian μ) z =
        (μ / (Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2)) ^ 3) * z.1 i := by
      rw [partialDerivQ_def, hline_deriv]
    change - (μ / (Real.sqrt (∑ j : Fin 3, (z.1 j) ^ 2)) ^ 3) * z.1 i =
      - partialDerivQ i (twoBodyHamiltonian μ) z
    rw [hq, neg_mul]

/-- The two-body vector field is divergence-free away from collision (`z.1 ≠ 0`). -/
theorem twoBodyDrift_div_eq_zero (μ : ℝ) {z : PhaseSpace 3} (hz : z.1 ≠ 0) :
    ∑ α : Fin 3 ⊕ Fin 3,
      phasePartialDeriv α (fun w ↦ phaseVecComp α (twoBodyDrift μ w)) z = 0 := by
  have hopen : IsOpen {w : PhaseSpace 3 | w.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst
  have hev : (fun w ↦ twoBodyDrift μ w) =ᶠ[𝓝 z]
      fun w ↦ phaseHamiltonianDrift (twoBodyHamiltonian μ) w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact twoBodyDrift_eq_phaseHamiltonianDrift μ hw
  have hterm : ∀ α : Fin 3 ⊕ Fin 3,
      phasePartialDeriv α (fun w ↦ phaseVecComp α (twoBodyDrift μ w)) z =
        phasePartialDeriv α (fun w ↦ phaseVecComp α (phaseHamiltonianDrift
          (twoBodyHamiltonian μ) w)) z := by
    intro α
    rw [phasePartialDeriv_def, phasePartialDeriv_def]
    have hev_comp : (fun w ↦ phaseVecComp α (twoBodyDrift μ w)) =ᶠ[𝓝 z]
        fun w ↦ phaseVecComp α (phaseHamiltonianDrift (twoBodyHamiltonian μ) w) := by
      filter_upwards [hev] with w hw
      exact congr_arg (phaseVecComp α) hw
    rw [hev_comp.fderiv_eq]
  simp_rw [hterm]
  exact hamiltonian_drift_div_eq_zero (twoBodyHamiltonian_contDiffAt μ hz)

/-- Coordinate identification between `PhaseSpace 3` and `Fin 6 → ℝ` for applying the divergence
and Jacobian-transport theorems. -/
def phase3EquivFin6 : PhaseSpace 3 ≃L[ℝ] (Fin 6 → ℝ) where
  toFun z := Fin.append z.1 z.2
  invFun x := (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨3 + i.1, by omega⟩)
  left_inv z := by
    ext i
    · simp [Fin.append, Fin.addCases]
    · simp [Fin.append, Fin.addCases]
  right_inv x := by
    ext k
    fin_cases k <;> simp [Fin.append, Fin.addCases]
  map_add' z w := by
    ext k
    fin_cases k <;> simp [Fin.append, Fin.addCases]
  map_smul' c z := by
    ext k
    fin_cases k <;> simp [Fin.append, Fin.addCases]
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    change Continuous (fun z : PhaseSpace 3 ↦ Fin.append z.1 z.2 k)
    fin_cases k
    · change Continuous (fun z : PhaseSpace 3 ↦ z.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun z : PhaseSpace 3 ↦ z.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun z : PhaseSpace 3 ↦ z.1 2)
      exact (continuous_apply 2).comp continuous_fst
    · change Continuous (fun z : PhaseSpace 3 ↦ z.2 0)
      exact (continuous_apply 0).comp continuous_snd
    · change Continuous (fun z : PhaseSpace 3 ↦ z.2 1)
      exact (continuous_apply 1).comp continuous_snd
    · change Continuous (fun z : PhaseSpace 3 ↦ z.2 2)
      exact (continuous_apply 2).comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_ <;> refine continuous_pi fun i ↦ (continuous_apply _).comp
      continuous_id

private lemma phase3EquivFin6_symm_single_fst (i : Fin 3) :
    phase3EquivFin6.symm (Pi.single ⟨i.1, by omega⟩ 1) = phaseBasisVec (Sum.inl i) := by
  ext j
  · change (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : ℝ) : Fin 6 → ℝ) ⟨j.1, by omega⟩ =
      (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j
    simp only [Pi.single_apply]
    fin_cases i <;> fin_cases j <;> simp
  · change (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : ℝ) : Fin 6 → ℝ) ⟨3 + j.1, by omega⟩ = (0 : ℝ)
    simp only [Pi.single_apply]
    fin_cases i <;> fin_cases j <;> simp

private lemma phase3EquivFin6_symm_single_snd (i : Fin 3) :
    phase3EquivFin6.symm (Pi.single ⟨3 + i.1, by omega⟩ 1) = phaseBasisVec (Sum.inr i) := by
  ext j
  · change (Pi.single (⟨3 + i.1, by omega⟩ : Fin 6) (1 : ℝ) : Fin 6 → ℝ) ⟨j.1, by omega⟩ = (0 : ℝ)
    simp only [Pi.single_apply]
    fin_cases i <;> fin_cases j <;> simp
  · change (Pi.single (⟨3 + i.1, by omega⟩ : Fin 6) (1 : ℝ) : Fin 6 → ℝ) ⟨3 + j.1, by omega⟩ =
      (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j
    simp only [Pi.single_apply]
    fin_cases i <;> fin_cases j <;> simp

private lemma twoBodyDrift_fin6_div_eq_zero (μ : ℝ) {x : Fin 6 → ℝ}
    (hx : (phase3EquivFin6.symm x).1 ≠ 0) :
    vecDivergence (fun y ↦ phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm y))) x = 0 := by
  let f6 : (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
    fun y ↦ phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm y))
  have hf_diff_z : DifferentiableAt ℝ (twoBodyDrift μ) (phase3EquivFin6.symm x) := by
    have hopen : IsOpen {w : PhaseSpace 3 | w.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hev : twoBodyDrift μ =ᶠ[𝓝 (phase3EquivFin6.symm x)]
        phaseHamiltonianDrift (twoBodyHamiltonian μ) := by
      filter_upwards [hopen.mem_nhds hx] with w hw
      exact twoBodyDrift_eq_phaseHamiltonianDrift μ hw
    have hH_cd := twoBodyHamiltonian_contDiffAt μ hx
    have hham_diff : DifferentiableAt ℝ (phaseHamiltonianDrift (twoBodyHamiltonian μ))
        (phase3EquivFin6.symm x) := by
      refine DifferentiableAt.prodMk ?_ ?_
      · refine differentiableAt_pi.2 fun i ↦ ?_
        exact phasePartialDeriv_differentiableAt (Sum.inr i) hH_cd
      · refine differentiableAt_pi.2 fun i ↦ ?_
        exact (phasePartialDeriv_differentiableAt (Sum.inl i) hH_cd).neg
    exact hev.differentiableAt_iff.mpr hham_diff
  have hf6_diff : DifferentiableAt ℝ f6 x :=
    phase3EquivFin6.differentiableAt.comp x
      (hf_diff_z.comp x phase3EquivFin6.symm.differentiableAt)
  rw [vecDivergence_eq_sum_partialDeriv f6 x hf6_diff]
  have hsum_eq :
      ∑ k : Fin 6, partialDeriv k (fun y ↦ f6 y k) x =
        ∑ α : Fin 3 ⊕ Fin 3,
          phasePartialDeriv α (fun w ↦ phaseVecComp α (twoBodyDrift μ w))
            (phase3EquivFin6.symm x) := by
    have hterm_l (i : Fin 3) :
        partialDeriv ⟨i.1, by omega⟩ (fun y ↦ f6 y ⟨i.1, by omega⟩) x =
          phasePartialDeriv (Sum.inl i)
            (fun w ↦ phaseVecComp (Sum.inl i) (twoBodyDrift μ w)) (phase3EquivFin6.symm x) := by
      rw [partialDeriv_def, phasePartialDeriv_def]
      have hg : (fun y ↦ f6 y ⟨i.1, by omega⟩) =
          (fun w ↦ phaseVecComp (Sum.inl i) (twoBodyDrift μ w)) ∘ phase3EquivFin6.symm := by
        ext y
        fin_cases i <;> rfl
      have hcomp_diff : DifferentiableAt ℝ
          (fun w ↦ phaseVecComp (Sum.inl i) (twoBodyDrift μ w))
          (phase3EquivFin6.symm x) :=
        (differentiableAt_pi.mp hf_diff_z.fst) i
      have hfd : fderiv ℝ (fun y ↦ f6 y ⟨i.1, by omega⟩) x =
          (fderiv ℝ (fun w ↦ phaseVecComp (Sum.inl i) (twoBodyDrift μ w))
            (phase3EquivFin6.symm x)).comp phase3EquivFin6.symm.toContinuousLinearMap := by
        rw [hg, fderiv_comp x hcomp_diff phase3EquivFin6.symm.differentiableAt,
          phase3EquivFin6.symm.fderiv]
      rw [hfd, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (fun w ↦ phaseVecComp (Sum.inl i) (twoBodyDrift μ w))
          (phase3EquivFin6.symm x) (phase3EquivFin6.symm (Pi.single ⟨i.1, by omega⟩ 1)) = _
      rw [phase3EquivFin6_symm_single_fst i]
    have hterm_r (i : Fin 3) :
        partialDeriv ⟨3 + i.1, by omega⟩ (fun y ↦ f6 y ⟨3 + i.1, by omega⟩) x =
          phasePartialDeriv (Sum.inr i)
            (fun w ↦ phaseVecComp (Sum.inr i) (twoBodyDrift μ w)) (phase3EquivFin6.symm x) := by
      rw [partialDeriv_def, phasePartialDeriv_def]
      have hg : (fun y ↦ f6 y ⟨3 + i.1, by omega⟩) =
          (fun w ↦ phaseVecComp (Sum.inr i) (twoBodyDrift μ w)) ∘ phase3EquivFin6.symm := by
        ext y
        fin_cases i <;> rfl
      have hcomp_diff : DifferentiableAt ℝ
          (fun w ↦ phaseVecComp (Sum.inr i) (twoBodyDrift μ w))
          (phase3EquivFin6.symm x) :=
        (differentiableAt_pi.mp hf_diff_z.snd) i
      have hfd : fderiv ℝ (fun y ↦ f6 y ⟨3 + i.1, by omega⟩) x =
          (fderiv ℝ (fun w ↦ phaseVecComp (Sum.inr i) (twoBodyDrift μ w))
            (phase3EquivFin6.symm x)).comp phase3EquivFin6.symm.toContinuousLinearMap := by
        rw [hg, fderiv_comp x hcomp_diff phase3EquivFin6.symm.differentiableAt,
          phase3EquivFin6.symm.fderiv]
      rw [hfd, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (fun w ↦ phaseVecComp (Sum.inr i) (twoBodyDrift μ w))
          (phase3EquivFin6.symm x) (phase3EquivFin6.symm (Pi.single ⟨3 + i.1, by omega⟩ 1)) = _
      rw [phase3EquivFin6_symm_single_snd i]
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_six]
    change partialDeriv ⟨(0 : Fin 3).1, by omega⟩ (fun y ↦ f6 y ⟨(0 : Fin 3).1, by omega⟩) x +
        partialDeriv ⟨(1 : Fin 3).1, by omega⟩ (fun y ↦ f6 y ⟨(1 : Fin 3).1, by omega⟩) x +
        partialDeriv ⟨(2 : Fin 3).1, by omega⟩ (fun y ↦ f6 y ⟨(2 : Fin 3).1, by omega⟩) x +
        partialDeriv ⟨3 + (0 : Fin 3).1, by omega⟩
          (fun y ↦ f6 y ⟨3 + (0 : Fin 3).1, by omega⟩) x +
        partialDeriv ⟨3 + (1 : Fin 3).1, by omega⟩
          (fun y ↦ f6 y ⟨3 + (1 : Fin 3).1, by omega⟩) x +
        partialDeriv ⟨3 + (2 : Fin 3).1, by omega⟩
          (fun y ↦ f6 y ⟨3 + (2 : Fin 3).1, by omega⟩) x = _
    rw [hterm_l 0, hterm_l 1, hterm_l 2, hterm_r 0, hterm_r 1, hterm_r 2]
    ring
  rw [hsum_eq]
  exact twoBodyDrift_div_eq_zero μ hx

/-- Any collision-free `C^2` two-body flow preserves phase-space volume: `det D F(t, x₀) = 1`. -/
theorem twoBodyFlow_det_eq_one (μ : ℝ)
    {F : ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {t : ℝ} {x₀ : Fin 6 → ℝ}
    (hF0 : F 0 = id)
    (hF_cd : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀))
    (h_nocol : ∀ s ∈ Set.uIcc 0 t, (phase3EquivFin6.symm (F s x₀)).1 ≠ 0)
    (hode : ∀ s ∈ Set.uIcc 0 t, ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun u ↦ F u x)
      (phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm (F s x)))) s) :
    LinearMap.det (fderiv ℝ (F t) x₀ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) = 1 := by
  let f6 : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ) :=
    fun y _ ↦ phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm y))
  have hf_cd : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ 1 (fun y ↦ f6 y s) (F s x₀) := by
    intro s hs
    have hH_cd := twoBodyHamiltonian_contDiffAt μ (h_nocol s hs)
    have hopen : IsOpen {w : PhaseSpace 3 | w.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hham_cd : ContDiffAt ℝ 1 (phaseHamiltonianDrift (twoBodyHamiltonian μ))
        (phase3EquivFin6.symm (F s x₀)) := by
      refine ContDiffAt.prodMk ?_ ?_
      · refine contDiffAt_pi.2 fun i ↦ ?_
        exact (hH_cd.fderiv_right_succ).clm_apply contDiffAt_const
      · refine contDiffAt_pi.2 fun i ↦ ?_
        exact ((hH_cd.fderiv_right_succ).clm_apply contDiffAt_const).neg
    have hcd_twoBody : ContDiffAt ℝ 1 (twoBodyDrift μ) (phase3EquivFin6.symm (F s x₀)) := by
      refine hham_cd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds (h_nocol s hs)] with w hw
      exact twoBodyDrift_eq_phaseHamiltonianDrift μ hw
    exact phase3EquivFin6.contDiff.contDiffAt.comp (F s x₀)
      (hcd_twoBody.comp (F s x₀) phase3EquivFin6.symm.contDiff.contDiffAt)
  have hf_diff : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ (fun y ↦ f6 y s) (F s x₀) :=
    fun s hs ↦ (hf_cd s hs).differentiableAt one_ne_zero
  have hf_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ f6 y s) (F s x₀)) (Set.uIcc 0 t) := by
    have hF_cont : ContinuousOn (fun s ↦ F s x₀) (Set.uIcc 0 t) :=
      HasDerivAt.continuousOn fun s hs ↦ (hode s hs).self_of_nhds
    intro s hs
    let g0 : (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
      fun z ↦ phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm z))
    have hcd0 : ContDiffAt ℝ (0 + 1) g0 (F s x₀) := hf_cd s hs
    have hf_fd_cont : ContinuousAt (fun y ↦ fderiv ℝ g0 y) (F s x₀) :=
      (hcd0.fderiv_right (m := 0) le_rfl).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := fun y ↦ fderiv ℝ g0 y)
      hf_fd_cont (hF_cont s hs)
  have hdet := det_flowJacobian_eq_exp_integral_div hF0 hF_cd hf_diff hf_cont hode
  have hdiv : ∀ s ∈ Set.uIcc 0 t, vecDivergence (fun y ↦ f6 y s) (F s x₀) = 0 :=
    fun s hs ↦ twoBodyDrift_fin6_div_eq_zero μ (h_nocol s hs)
  rw [hdet, intervalIntegral.integral_congr hdiv, intervalIntegral.integral_zero, Real.exp_zero]

/-- Liouville transport of probability densities under a collision-free two-body flow:
`p_t(x) = p₀(F_t⁻¹(x))` without Jacobian distortion. -/
theorem twoBodyFlow_pdf_transport (μ : ℝ)
    {F : ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {t : ℝ} {U : Set (Fin 6 → ℝ)}
    (hU : MeasurableSet U)
    (hF0 : F 0 = id)
    (hF_cd : ∀ x₀ ∈ U, ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀))
    (h_nocol : ∀ x₀ ∈ U, ∀ s ∈ Set.uIcc 0 t, (phase3EquivFin6.symm (F s x₀)).1 ≠ 0)
    (hode : ∀ x₀ ∈ U, ∀ s ∈ Set.uIcc 0 t, ∀ᶠ y in 𝓝 x₀, HasDerivAt (fun u ↦ F u y)
      (phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm (F s y)))) s)
    (hF_diff_t : ∀ x₀ ∈ U, DifferentiableAt ℝ (F t) x₀)
    (hF_inj : Set.InjOn (F t) U)
    {F_inv : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    (h_left_inv : ∀ x₀ ∈ U, F_inv (F t x₀) = x₀)
    (p₀ : (Fin 6 → ℝ) → ℝ) (g : (Fin 6 → ℝ) → ℝ≥0∞) :
    ∫⁻ x in (F t '' U), ENNReal.ofReal (p₀ (F_inv x)) * g x ∂volume =
      ∫⁻ x₀ in U, ENNReal.ofReal (p₀ x₀) * g (F t x₀) ∂volume := by
  have hfderiv_within : ∀ x₀ ∈ U, HasFDerivWithinAt (F t) (fderiv ℝ (F t) x₀) U x₀ :=
    fun x₀ hx₀ ↦ (hF_diff_t x₀ hx₀).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) hU hfderiv_within hF_inj (fun x ↦ ENNReal.ofReal (p₀ (F_inv x)) * g x)]
  refine setLIntegral_congr_fun hU fun x₀ hx₀ ↦ ?_
  have hdet1 : LinearMap.det (fderiv ℝ (F t) x₀ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) = 1 :=
    twoBodyFlow_det_eq_one μ hF0 (hF_cd x₀ hx₀) (h_nocol x₀ hx₀) (hode x₀ hx₀)
  have habs1 : |(fderiv ℝ (F t) x₀).det| = 1 := by
    change |LinearMap.det (fderiv ℝ (F t) x₀ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))| = 1
    rw [hdet1, abs_one]
  rw [habs1, ENNReal.ofReal_one, one_mul, h_left_inv x₀ hx₀]

/-- Non-vacuity witness showing that the localized hypotheses of `twoBodyFlow_det_eq_one` are
jointly satisfied for `μ = 398600` at LEO state `x₀ = ![7000, 0, 0, 0, 7.5, 0]` and `t = 0` by
the local first-order Euler flow
`F s x = x + s • phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm x))`. -/
theorem twoBodyFlow_local_hypotheses_witness :
    let μ : ℝ := 398600
    let x₀ : Fin 6 → ℝ := ![7000, 0, 0, 0, 7.5, 0]
    let F : ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun s x ↦
      x + s • phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm x))
    F 0 = id ∧
      ContDiffAt ℝ 2 (Function.uncurry F) (0, x₀) ∧
      (phase3EquivFin6.symm (F 0 x₀)).1 ≠ 0 ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) 0, ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun u ↦ F u x)
        (phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm (F s x)))) s) ∧
      LinearMap.det (fderiv ℝ (F 0) x₀ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) = 1 := by
  intro μ x₀ F
  have hF0 : F 0 = id := by ext x i; simp [F]
  have hx₀_nz : (phase3EquivFin6.symm x₀).1 ≠ 0 := fun h ↦ by
    have h0 : x₀ 0 = 0 := congr_fun h 0
    norm_num [x₀] at h0
  have hdrift_cd : ContDiffAt ℝ 2 (twoBodyDrift μ) (phase3EquivFin6.symm x₀) := by
    let z₀ : PhaseSpace 3 := phase3EquivFin6.symm x₀
    have hr2_pos : 0 < ∑ j : Fin 3, (z₀.1 j) ^ 2 := sum_sq_pos_of_ne_zero hx₀_nz
    have hsqrt_ne := (Real.sqrt_pos.mpr hr2_pos).ne'
    have hr2_cd : ContDiffAt ℝ 2 (fun w : PhaseSpace 3 ↦ ∑ j : Fin 3, (w.1 j) ^ 2) z₀ := by
      fun_prop
    refine contDiffAt_snd.prodMk (contDiffAt_pi.2 fun i ↦
      ((contDiffAt_const.div ((hr2_cd.sqrt hr2_pos.ne').pow 3)
        (pow_ne_zero 3 hsqrt_ne)).neg).mul ((contDiffAt_pi.mp contDiffAt_fst) i))
  have hF_cd0 : ContDiffAt ℝ 2 (Function.uncurry F) (0, x₀) :=
    contDiffAt_snd.add (contDiffAt_fst.smul (phase3EquivFin6.contDiff.comp_contDiffAt (0, x₀)
      (hdrift_cd.comp (0, x₀)
        (phase3EquivFin6.symm.contDiff.comp contDiff_snd).contDiffAt)))
  have hF_cd : ∀ s ∈ Set.uIcc (0 : ℝ) 0, ContDiffAt ℝ 2 (Function.uncurry F) (s, x₀) := by
    intro s hs; rw [Set.uIcc_self] at hs; rcases hs with rfl; exact hF_cd0
  have hnocol0 : (phase3EquivFin6.symm (F 0 x₀)).1 ≠ 0 := by simpa [hF0] using hx₀_nz
  have hnocol : ∀ s ∈ Set.uIcc (0 : ℝ) 0, (phase3EquivFin6.symm (F s x₀)).1 ≠ 0 := by
    intro s hs; rw [Set.uIcc_self] at hs; rcases hs with rfl; exact hnocol0
  have hode : ∀ s ∈ Set.uIcc (0 : ℝ) 0, ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun u ↦ F u x)
      (phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm (F s x)))) s := by
    intro s hs
    rw [Set.uIcc_self] at hs; rcases hs with rfl
    refine Eventually.of_forall fun x ↦ ?_
    simpa [F, hF0] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (phase3EquivFin6 (twoBodyDrift μ (phase3EquivFin6.symm x)))).const_add x
  exact ⟨hF0, hF_cd0, hnocol0, hode, twoBodyFlow_det_eq_one μ hF0 hF_cd hnocol hode⟩

/-! ### Departure PDF Factorization and Log-Collocation System -/

/-- Multiplicative departure PDF factorization `p_{k+1}(x) = δp(x) * p_k(x)`. -/
def departurePdfFactor {n : ℕ} (δp pPrev : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  δp x * pPrev x

@[simp]
theorem departurePdfFactor_def {n : ℕ} (δp pPrev : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    departurePdfFactor δp pPrev x = δp x * pPrev x := rfl

/-- Logarithmic additivity of the departure PDF factorization when both factors are positive. -/
theorem log_departurePdfFactor {n : ℕ} {δp pPrev : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hδ : 0 < δp x) (hp : 0 < pPrev x) :
    Real.log (departurePdfFactor δp pPrev x) = Real.log (δp x) + Real.log (pPrev x) :=
  Real.log_mul hδ.ne' hp.ne'

/-- Right-hand side `b_j = log(p_{k+1}(x_j)) - ∑_l Φ_l(x_j) c_k_l` of the departure collocation
linear system `A *ᵥ δc_{k+1} = b`. -/
def departureCollocationRhs {n N m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ)
    (pts : Fin N → (Fin n → ℝ)) (pNext : (Fin n → ℝ) → ℝ) (cPrev : Fin m → ℝ)
    (j : Fin N) : ℝ :=
  Real.log (pNext (pts j)) - ∑ l : Fin m, Φ l (pts j) * cPrev l

/-- Exact equivalence between log-PDF basis representation `p_{k+1} = exp(δcᵀ Φ + c_kᵀ Φ)` at
the collocation nodes, coefficient update `c_{k+1} = δc_{k+1} + c_k`, and the departure
collocation linear system `A *ᵥ δc_{k+1} = b`. -/
theorem departure_collocation_iff {n N m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ)
    (pts : Fin N → (Fin n → ℝ)) (pNext : (Fin n → ℝ) → ℝ)
    (cPrev δc : Fin m → ℝ) :
    collocationMatrix Φ pts *ᵥ δc = departureCollocationRhs Φ pts pNext cPrev ↔
      ∀ j : Fin N, ∑ l : Fin m, (δc l + cPrev l) * Φ l (pts j) = Real.log (pNext (pts j)) := by
  have hcm (j : Fin N) (l : Fin m) : collocationMatrix Φ pts j l = Φ l (pts j) := rfl
  constructor
  · intro h j
    have hj := congr_fun h j
    simp only [Matrix.mulVec, dotProduct, hcm, departureCollocationRhs] at hj
    have hsum : ∑ l : Fin m, (δc l + cPrev l) * Φ l (pts j) =
        (∑ l : Fin m, Φ l (pts j) * δc l) + ∑ l : Fin m, Φ l (pts j) * cPrev l := by
      simp_rw [add_mul, mul_comm _ (Φ _ _), Finset.sum_add_distrib]
    linarith
  · intro h
    ext j
    simp only [Matrix.mulVec, dotProduct, hcm, departureCollocationRhs]
    have hj := h j
    have hsum : ∑ l : Fin m, (δc l + cPrev l) * Φ l (pts j) =
        (∑ l : Fin m, Φ l (pts j) * δc l) + ∑ l : Fin m, Φ l (pts j) * cPrev l := by
      simp_rw [add_mul, mul_comm _ (Φ _ _), Finset.sum_add_distrib]
    linarith

/-! ### NTW Impulsive Control Input and Post-Maneuver Mean / Covariance Propagation -/

/-- Impulsive burn control vector in the ECI frame parametrized in satellite NTW coordinates by
velocity increment magnitude `dv`, yaw `θ`, and pitch `ψ`. -/
noncomputable def ntwControlInput (dv θ ψ : ℝ) : Fin 3 → ℝ :=
  ![dv * Real.sin θ * Real.cos ψ, dv * Real.cos θ * Real.cos ψ, -dv * Real.sin ψ]

@[simp]
theorem ntwControlInput_def (dv θ ψ : ℝ) :
    ntwControlInput dv θ ψ =
      ![dv * Real.sin θ * Real.cos ψ, dv * Real.cos θ * Real.cos ψ, -dv * Real.sin ψ] := rfl

/-- Squared Euclidean norm of the NTW impulsive control input equals `dv ^ 2`. -/
theorem ntwControlInput_norm_sq (dv θ ψ : ℝ) :
    ∑ i : Fin 3, (ntwControlInput dv θ ψ i) ^ 2 = dv ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [ntwControlInput_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  calc
    (dv * Real.sin θ * Real.cos ψ) ^ 2 + (dv * Real.cos θ * Real.cos ψ) ^ 2 +
        (-dv * Real.sin ψ) ^ 2
      = dv ^ 2 * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by
          ring
    _ = dv ^ 2 * (1 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by rw [h1]
    _ = dv ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
    _ = dv ^ 2 := by rw [h2, mul_one]

/-- Post-maneuver velocity random vector `v₁ = v₀ + T u₀`. -/
def postManeuverVelocity {Ω : Type*} (v₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (u₀ : Ω → EuclideanSpace ℝ (Fin 3)) (ω : Ω) : EuclideanSpace ℝ (Fin 3) :=
  v₀ ω + T (u₀ ω)

@[simp]
theorem postManeuverVelocity_def {Ω : Type*} (v₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (u₀ : Ω → EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    postManeuverVelocity v₀ T u₀ ω = v₀ ω + T (u₀ ω) := rfl

/-- Exact post-maneuver mean velocity `𝔼[v₁] = 𝔼[v₀] + T(𝔼[u₀])`. -/
theorem postManeuver_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v₀ u₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hv₀ : Integrable v₀ P) (hu₀ : Integrable u₀ P) :
    ∫ ω, postManeuverVelocity v₀ T u₀ ω ∂P = (∫ ω, v₀ ω ∂P) + T (∫ ω, u₀ ω ∂P) := by
  have hTu : Integrable (fun ω ↦ T (u₀ ω)) P := T.integrable_comp hu₀
  simp only [postManeuverVelocity_def]
  rw [integral_add hv₀ hTu, T.integral_comp_comm hu₀]

/-- Exact post-maneuver centered covariance bilinear form: when initial velocity `v₀` and
control uncertainty `u₀` are independent,
`Cov(v₁)(x, y) = Cov(v₀)(x, y) + Cov(u₀)(T* x, T* y)`. -/
theorem postManeuver_covarianceBilin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {v₀ u₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hind : IndepFun v₀ u₀ P) (hv₀ : MemLp v₀ 2 P) (hu₀ : MemLp u₀ 2 P)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    covarianceBilin (P.map (postManeuverVelocity v₀ T u₀)) x y =
      covarianceBilin (P.map v₀) x y + covarianceBilin (P.map u₀) (T.adjoint x) (T.adjoint y) := by
  have hTu_lp : MemLp (fun ω ↦ T (u₀ ω)) 2 P := T.comp_memLp' hu₀
  have hv₁_lp : MemLp (postManeuverVelocity v₀ T u₀) 2 P := hv₀.add hTu_lp
  have hmap_v₁ : MemLp id 2 (P.map (postManeuverVelocity v₀ T u₀)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hv₁_lp.aemeasurable).2 hv₁_lp
  have hmap_v₀ : MemLp id 2 (P.map v₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hv₀.aemeasurable).2 hv₀
  have hmap_u₀ : MemLp id 2 (P.map u₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hu₀.aemeasurable).2 hu₀
  rw [covarianceBilin_apply_eq_cov hmap_v₁, covarianceBilin_apply_eq_cov hmap_v₀,
    covarianceBilin_apply_eq_cov hmap_u₀]
  have hind_Tu : IndepFun v₀ (fun ω ↦ T (u₀ ω)) P :=
    hind.comp measurable_id T.continuous.measurable
  have hcov_v₁ :
      cov[fun u ↦ ⟪x, u⟫, fun u ↦ ⟪y, u⟫; P.map (postManeuverVelocity v₀ T u₀)] =
        cov[fun ω ↦ ⟪x, v₀ ω⟫ + ⟪x, T (u₀ ω)⟫, fun ω ↦ ⟪y, v₀ ω⟫ + ⟪y, T (u₀ ω)⟫; P] := by
    rw [covariance_map_fun (by fun_prop) (by fun_prop) hv₁_lp.aemeasurable]
    simp only [postManeuverVelocity_def, inner_add_right]
  have hcov_v₀ :
      cov[fun u ↦ ⟪x, u⟫, fun u ↦ ⟪y, u⟫; P.map v₀] =
        cov[fun ω ↦ ⟪x, v₀ ω⟫, fun ω ↦ ⟪y, v₀ ω⟫; P] :=
    covariance_map_fun (by fun_prop) (by fun_prop) hv₀.aemeasurable
  have hcov_u₀ :
      cov[fun u ↦ ⟪T.adjoint x, u⟫, fun u ↦ ⟪T.adjoint y, u⟫; P.map u₀] =
        cov[fun ω ↦ ⟪x, T (u₀ ω)⟫, fun ω ↦ ⟪y, T (u₀ ω)⟫; P] := by
    rw [covariance_map_fun (by fun_prop) (by fun_prop) hu₀.aemeasurable]
    simp_rw [← T.adjoint_inner_left]
  rw [hcov_v₁, hcov_v₀, hcov_u₀]
  have hxv₀_lp : MemLp (fun ω ↦ ⟪x, v₀ ω⟫) 2 P := hv₀.const_inner x
  have hyv₀_lp : MemLp (fun ω ↦ ⟪y, v₀ ω⟫) 2 P := hv₀.const_inner y
  have hxTu_lp : MemLp (fun ω ↦ ⟪x, T (u₀ ω)⟫) 2 P := hTu_lp.const_inner x
  have hyTu_lp : MemLp (fun ω ↦ ⟪y, T (u₀ ω)⟫) 2 P := hTu_lp.const_inner y
  change cov[(fun ω ↦ ⟪x, v₀ ω⟫) + (fun ω ↦ ⟪x, T (u₀ ω)⟫),
      (fun ω ↦ ⟪y, v₀ ω⟫) + (fun ω ↦ ⟪y, T (u₀ ω)⟫); P] = _
  rw [covariance_add_left hxv₀_lp hxTu_lp (hyv₀_lp.add hyTu_lp),
    covariance_add_right hxv₀_lp hyv₀_lp hyTu_lp,
    covariance_add_right hxTu_lp hyv₀_lp hyTu_lp]
  have hcross1 : cov[fun ω ↦ ⟪x, v₀ ω⟫, fun ω ↦ ⟪y, T (u₀ ω)⟫; P] = 0 :=
    (hind_Tu.comp ((continuous_const.inner continuous_id).measurable)
      ((continuous_const.inner continuous_id).measurable)).covariance_eq_zero hxv₀_lp hyTu_lp
  have hcross2 : cov[fun ω ↦ ⟪x, T (u₀ ω)⟫, fun ω ↦ ⟪y, v₀ ω⟫; P] = 0 :=
    (hind_Tu.symm.comp ((continuous_const.inner continuous_id).measurable)
      ((continuous_const.inner continuous_id).measurable)).covariance_eq_zero hxTu_lp hyv₀_lp
  rw [hcross1, hcross2, add_zero, zero_add]

/-! ### Source Erratum Counterexample: Uncentered Second Moment in Maneuver Propagation -/

/-- Counterexample showing that the uncentered second-moment formula
`𝔼[v₁ v₁ᵀ] = 𝔼[v₀ v₀ᵀ] + T 𝔼[u₀ u₀ᵀ] Tᵀ` fails for nonzero-mean independent random vectors:
for constant vectors `v₀ = u₀ = e₀` and `T = id`, the uncentered second moment evaluates to
`4 ≠ 1 + 1`, while the centered covariance `covarianceBilin` satisfies `0 = 0 + 0`. -/
theorem erratum_uncentered_second_moment_maneuver {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    let e₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]
    let v₀ : Ω → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀
    let u₀ : Ω → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀
    let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.id ℝ _
    IndepFun v₀ u₀ P ∧
      ⟪covarianceOperator (P.map (postManeuverVelocity v₀ T u₀)) e₀, e₀⟫ = 4 ∧
      ⟪covarianceOperator (P.map v₀) e₀, e₀⟫ +
        ⟪covarianceOperator (P.map u₀) (T.adjoint e₀), T.adjoint e₀⟫ = 2 ∧
      ⟪covarianceOperator (P.map (postManeuverVelocity v₀ T u₀)) e₀, e₀⟫ ≠
        ⟪covarianceOperator (P.map v₀) e₀, e₀⟫ +
          ⟪covarianceOperator (P.map u₀) (T.adjoint e₀), T.adjoint e₀⟫ ∧
      covarianceBilin (P.map (postManeuverVelocity v₀ T u₀)) e₀ e₀ =
        covarianceBilin (P.map v₀) e₀ e₀ +
          covarianceBilin (P.map u₀) (T.adjoint e₀) (T.adjoint e₀) := by
  intro e₀ v₀ u₀ T
  have hind : IndepFun v₀ u₀ P := indepFun_const_left e₀ u₀
  have hv₀_lp : MemLp v₀ 2 P := memLp_const e₀
  have hu₀_lp : MemLp u₀ 2 P := memLp_const e₀
  have hv₁_eq : postManeuverVelocity v₀ T u₀ = fun _ ↦ (2 : ℝ) • e₀ := by
    ext ω
    simp [postManeuverVelocity, v₀, u₀, T, two_smul]
  have hv₁_lp : MemLp (postManeuverVelocity v₀ T u₀) 2 P := by
    rw [hv₁_eq]
    exact memLp_const _
  have hmap_v₁ : MemLp id 2 (P.map (postManeuverVelocity v₀ T u₀)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hv₁_lp.aemeasurable).2 hv₁_lp
  have hmap_v₀ : MemLp id 2 (P.map v₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hv₀_lp.aemeasurable).2 hv₀_lp
  have hmap_u₀ : MemLp id 2 (P.map u₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hu₀_lp.aemeasurable).2 hu₀_lp
  have he0_inner : ⟪e₀, e₀⟫ = 1 := by
    change ∑ i : Fin 3, (e₀ i) * (e₀ i) = 1
    rw [Fin.sum_univ_three]
    change (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1
    norm_num
  have hcov_v₁ :
      ⟪covarianceOperator (P.map (postManeuverVelocity v₀ T u₀)) e₀, e₀⟫ = 4 := by
    rw [covarianceOperator_inner hmap_v₁,
      integral_map hv₁_lp.aemeasurable (by fun_prop)]
    simp only [hv₁_eq, inner_smul_right, he0_inner, mul_one]
    simp [integral_const, probReal_univ]
    norm_num
  have hcov_v₀ : ⟪covarianceOperator (P.map v₀) e₀, e₀⟫ = 1 := by
    rw [covarianceOperator_inner hmap_v₀, integral_map hv₀_lp.aemeasurable (by fun_prop)]
    have he0_sq : ⟪e₀, e₀⟫ * ⟪e₀, e₀⟫ = 1 := by rw [he0_inner, mul_one]
    simp only [v₀]
    rw [integral_const, probReal_univ, one_smul]
    exact he0_sq
  have hcov_u₀ : ⟪covarianceOperator (P.map u₀) (T.adjoint e₀), T.adjoint e₀⟫ = 1 := by
    have hTadj : T.adjoint = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ContinuousLinearMap.adjoint_id
    rw [hTadj, ContinuousLinearMap.id_apply, covarianceOperator_inner hmap_u₀,
      integral_map hu₀_lp.aemeasurable (by fun_prop)]
    have he0_sq : ⟪e₀, e₀⟫ * ⟪e₀, e₀⟫ = 1 := by rw [he0_inner, mul_one]
    simp only [u₀]
    rw [integral_const, probReal_univ, one_smul]
    exact he0_sq
  refine ⟨hind, hcov_v₁, ?_, ?_,
    postManeuver_covarianceBilin T hind hv₀_lp hu₀_lp e₀ e₀⟩
  · rw [hcov_v₀, hcov_u₀]
    norm_num
  · rw [hcov_v₁, hcov_v₀, hcov_u₀]
    norm_num

end

end Papers.arxiv_2411_10900
