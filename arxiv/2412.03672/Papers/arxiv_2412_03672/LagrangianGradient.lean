module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_03672.AdjointRecursion
public import Papers.arxiv_2412_03672.AdjointState
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteLagrangian
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.ParameterSensitivities
public import Papers.arxiv_2412_03672.PropagatorSensitivity
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.Matrix.Exponential.Derivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differentiability and Parameter Gradients of the Discrete-Time Lagrangian

This module proves joint Fréchet differentiability of the discrete-time TDHF Lagrangian
`L(P, Λ, θ)`, establishes its exact Hilbert-space parameter gradient `∇_θ L(P, Λ, θ)` (Eq. 26 of
Bhat, Bassi, and Isborn, 2024), and proves state stationarity of the running-cost weighted
Lagrangian along `weightedRepairedAdjointSeq`.

## Main declarations

* `Papers.arxiv_2412_03672.differentiableAt_weightedLagrangian_joint`: joint Fréchet
  differentiability of `weightedLagrangian` in `(P, θ)`.
* `Papers.arxiv_2412_03672.hasGradientAt_weightedLagrangian_param`,
  `Papers.arxiv_2412_03672.hasGradientAt_lagrangian_param`: exact parameter gradient
  `HasGradientAt (fun φ ↦ lagrangian ... P Λ φ) (lagrangianParamGrad ... P Λ θ) θ`.
* `Papers.arxiv_2412_03672.hasDerivAt_weightedLagrangian_state_stationary`: vanishing state first
  variation of the running-cost weighted Lagrangian along `weightedRepairedAdjointSeq`.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section LagrangianDifferentiabilityAndGradient

variable {N M K : ℕ}

private def conjTransposeCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by simp }

private def reFrobeniusInnerCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (frobeniusInner A M).re
      map_add' := fun M₁ M₂ ↦ by rw [frobeniusInner_add_right, Complex.add_re]
      map_smul' := fun r M ↦ by
        rw [re_frobeniusInner_real_smul_right, RingHom.id_apply, smul_eq_mul] }

private def traceReCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.trace.re
      map_add' := fun A B ↦ by rw [Matrix.trace_add, Complex.add_re]
      map_smul' := fun r A ↦ by
        rw [Matrix.trace_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul,
          RingHom.id_apply, smul_eq_mul] }

private def unvecCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] EuclideanSpace ℝ (Fin (N * N)) :=
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
  LinearMap.toContinuousLinearMap
    { toFun := unvecEuclidean
      map_add' := fun P Q ↦ by ext m; simp [unvecEuclidean_apply, unvecMatrix_add]
      map_smul' := fun c P ↦ by
        ext m
        have hsmul : (c : ℝ) • P = (c : ℂ) • P := Complex.coe_smul c P
        rw [unvecEuclidean_apply, hsmul, unvecMatrix_smul_real]
        simp [unvecEuclidean_apply] }

private def dipoleCombCLM {N M : ℕ} (model : DipoleControlModel N M) :
    (Fin 3 → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  have : FiniteDimensional ℝ (Fin 3 → ℝ) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦
        ∑ j ∈ model.active, (a j : ℂ) • (model.dipole j : Matrix (Fin N) (Fin N) ℂ)
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.coe_smul, smul_smul] }

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P Y : E) :
    HasDerivAt (fun ε : ℝ ↦ P + ε • Y) Y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add P

private theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P Y : E}
    (hf : DifferentiableAt ℝ f P) :
    HasDerivAt (fun ε : ℝ ↦ f (P + ε • Y)) (fderiv ℝ f P Y) 0 :=
  (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f P) (P + (0 : ℝ) • Y)).comp_hasDerivAt
    0 (hasDerivAt_line P Y)

private theorem hasDerivAt_re_frobeniusInner (A : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ → Matrix (Fin N) (Fin N) ℂ} {M' : Matrix (Fin N) (Fin N) ℂ}
    (hM : HasDerivAt M M' 0) :
    HasDerivAt (fun ε : ℝ ↦ (frobeniusInner A (M ε)).re) (frobeniusInner A M').re 0 :=
  (reFrobeniusInnerCLM A).hasFDerivAt.comp_hasDerivAt 0 hM

private theorem frobeniusInner_sum_right {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobeniusInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobeniusInner A (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [frobeniusInner_add_right, ih]

private theorem hasDerivAt_half_norm_sq {V : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {V' : Matrix (Fin N) (Fin N) ℂ} (hV : HasDerivAt V V' 0) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * ‖V ε‖ ^ 2) (frobeniusInner (V 0) V').re 0 := by
  have hgram :=
    hasDerivAt_re_frobeniusInner 1
      (((conjTransposeCLM N).hasFDerivAt.comp_hasDerivAt 0 hV).fun_mul hV)
  change HasDerivAt (fun ε : ℝ ↦ (frobeniusInner (1 : Matrix (Fin N) (Fin N) ℂ) ((V ε)ᴴ * V ε)).re)
    (frobeniusInner (1 : Matrix (Fin N) (Fin N) ℂ) ((V')ᴴ * V 0 + (V 0)ᴴ * V')).re 0 at hgram
  rw [show (fun ε : ℝ ↦ (frobeniusInner (1 : Matrix (Fin N) (Fin N) ℂ) ((V ε)ᴴ * V ε)).re) =
      fun ε : ℝ ↦ ‖V ε‖ ^ 2 by
    funext ε
    rw [frobeniusInner_def, Matrix.conjTranspose_one, Matrix.one_mul, ← frobeniusInner_def,
      frobeniusInner_self_eq_norm_sq, Complex.ofReal_re]] at hgram
  refine (hgram.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [frobeniusInner_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_add,
    Complex.add_re]
  rw [← frobeniusInner_def, ← frobeniusInner_def, re_frobeniusInner_swap V']
  exact (fun x : ℝ ↦ by ring : ∀ x : ℝ, (1 / 2 : ℝ) * (x + x) = x) _

private theorem hasGradientAt_of_differentiableAt_of_directional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g x : E} (hf : DifferentiableAt ℝ f x)
    (hdir : ∀ v : E, HasDerivAt (fun ε : ℝ ↦ f (x + ε • v)) (inner ℝ g v) 0) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf.hasFDerivAt
  ext v
  rw [InnerProductSpace.toDual_apply_apply]
  exact (hdir v).unique (hasDerivAt_comp_line (Y := v) hf)

private theorem differentiableAt_norm_sq_mat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Matrix (Fin N) (Fin N) ℂ} {x : X} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ ‖f y‖ ^ 2) x := by
  have heq : (fun y ↦ ‖f y‖ ^ 2) = fun y ↦ traceReCLM N ((conjTransposeCLM N (f y)) * f y) := by
    funext y
    change ‖f y‖ ^ 2 = (frobeniusInner (f y) (f y)).re
    rw [frobeniusInner_self_eq_norm_sq, Complex.ofReal_re]
  rw [heq]
  exact (traceReCLM N).differentiableAt.comp x
    (((conjTransposeCLM N).differentiableAt.comp x hf).mul hf)

private theorem differentiableAt_fidelity_mat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Matrix (Fin N) (Fin N) ℂ} (PT : Matrix (Fin N) (Fin N) ℂ) {x : X}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ fidelity (f y) PT) x :=
  (traceReCLM N).differentiableAt.comp x ((hf.mul_const PT).mul hf)

private theorem differentiableAt_re_frobeniusInner_mat {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (A : Matrix (Fin N) (Fin N) ℂ)
    {f : X → Matrix (Fin N) (Fin N) ℂ} {x : X} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (frobeniusInner A (f y)).re) x :=
  (reFrobeniusInnerCLM A).differentiableAt.comp x hf

private theorem differentiableAt_exp_mat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Matrix (Fin N) (Fin N) ℂ} {x : X} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ NormedSpace.exp (f y)) x :=
  ((TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (f x)).restrictScalars ℝ).differentiableAt.comp x hf

private theorem differentiableAt_conjTranspose_mat {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → Matrix (Fin N) (Fin N) ℂ} {x : X} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (f y)ᴴ) x :=
  (conjTransposeCLM N).differentiableAt.comp x hf

private theorem differentiableAt_stateSeq_fst (P0 : Matrix (Fin N) (Fin N) ℂ) (K k : ℕ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    DifferentiableAt ℝ
      (fun q : (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M) ↦
        stateSeq P0 q.1 k) (P, θ) := by
  cases k with
  | zero =>
      have heq :
          (fun q : (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M) ↦
            stateSeq P0 q.1 0) = fun _ ↦ P0 := funext fun q ↦ stateSeq_zero P0 q.1
      rw [heq]
      exact differentiableAt_const P0
  | succ m =>
      by_cases hm : m < K
      · have heq :
            (fun q : (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M) ↦
              stateSeq P0 q.1 (m + 1)) = fun q ↦ q.1 ⟨m, hm⟩ :=
          funext fun q ↦ stateSeq_succ_of_lt P0 q.1 hm
        rw [heq]
        exact ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin K ↦ Matrix (Fin N) (Fin N) ℂ) ⟨m, hm⟩).differentiableAt).comp
          (P, θ) differentiableAt_fst
      · have heq :
            (fun q : (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M) ↦
              stateSeq P0 q.1 (m + 1)) = fun _ ↦ 0 := funext fun q ↦ by
          rw [stateSeq_def]
          dsimp only
          rw [dite_eq_right hm]
        rw [heq]
        exact differentiableAt_const 0

/-- Joint Fréchet differentiability of `weightedLagrangian` with respect to `(P, θ)`. -/
theorem differentiableAt_weightedLagrangian_joint
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (w ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2) (unvecEuclidean (P k), θ)) :
    DifferentiableAt ℝ
      (fun q : (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M) ↦
        weightedLagrangian H0 model dt P0 PT K w ρ q.1 Λ q.2) (P, θ) := by
  let QSpace := (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M)
  have hpseq : ∀ k : ℕ, DifferentiableAt ℝ (fun q : QSpace ↦ stateSeq P0 q.1 k) (P, θ) :=
    fun k ↦ differentiableAt_stateSeq_fst P0 K k P θ
  have hext : ∀ k : ℕ, k < K →
      DifferentiableAt ℝ (fun q : QSpace ↦ externalPotential model (stateSeq P0 q.1 k) q.2)
        (P, θ) := by
    intro k hk
    simp_rw [externalPotential_def]
    change DifferentiableAt ℝ
      (⇑(dipoleCombCLM model) ∘ fun q : QSpace ↦
        model.control (unvecCLM N (stateSeq P0 q.1 k)) q.2) (P, θ)
    refine (dipoleCombCLM model).differentiableAt.comp (P, θ) ?_
    cases k with
    | zero =>
        simp only [stateSeq_zero, unvecCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
        exact hctrl0.comp (P, θ) differentiableAt_snd
    | succ m =>
        have hm : m < K := Nat.lt_of_succ_lt hk
        have hun : unvecCLM N (stateSeq P0 P (m + 1)) = unvecEuclidean (P ⟨m, hm⟩) := by
          change unvecEuclidean (stateSeq P0 P (m + 1)) = unvecEuclidean (P ⟨m, hm⟩)
          rw [stateSeq_succ_of_lt P0 P hm]
        have hc' : DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
              model.control q.1 q.2)
            ((⇑(unvecCLM N) ∘ fun q : QSpace ↦ stateSeq P0 q.1 (m + 1)) (P, θ), (P, θ).2) := by
          change DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
              model.control q.1 q.2)
            (unvecCLM N (stateSeq P0 P (m + 1)), θ)
          rw [hun]
          exact hctrl_joint ⟨m, hm⟩
        exact hc'.comp (P, θ)
          (((unvecCLM N).differentiableAt.comp (P, θ) (hpseq (m + 1))).prodMk
            differentiableAt_snd)
  have hprop : ∀ k : ℕ, k < K →
      DifferentiableAt ℝ (fun q : QSpace ↦
        mmutPropagator (totalHamiltonian H0 model q.2) dt (stateSeq P0 q.1) k) (P, θ) := by
    intro k hk
    have hH0k : DifferentiableAt ℝ (fun q : QSpace ↦ H0 (stateSeq P0 q.1 k)) (P, θ) := by
      cases k with
      | zero => simp [differentiableAt_const]
      | succ m =>
          have hm : m < K := Nat.lt_of_succ_lt hk
          have hP' : DifferentiableAt ℝ H0 (stateSeq P0 (P, θ).1 (m + 1)) := by
            simpa [stateSeq_succ_of_lt P0 P hm] using hH0_diff ⟨m, hm⟩
          exact hP'.comp (P, θ) (hpseq (m + 1))
    have hH : DifferentiableAt ℝ (fun q : QSpace ↦
        totalHamiltonian H0 model q.2 (stateSeq P0 q.1 k) 0) (P, θ) :=
      hH0k.add (hext k hk)
    cases k with
    | zero =>
        simp_rw [mmutPropagator_zero]
        exact differentiableAt_exp_mat (hH.const_smul (-Complex.I * (dt : ℂ)))
    | succ j =>
        simp_rw [mmutPropagator_succ]
        have heq : (fun q : QSpace ↦
            NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) •
              totalHamiltonian H0 model q.2 (stateSeq P0 q.1 (j + 1))
                (((j + 1 : ℕ) : ℝ) * dt))) =
            fun q : QSpace ↦ NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) •
              totalHamiltonian H0 model q.2 (stateSeq P0 q.1 (j + 1)) 0) := rfl
        rw [heq]
        exact differentiableAt_exp_mat (hH.const_smul (-2 * Complex.I * (dt : ℂ)))
  have hrun : DifferentiableAt ℝ (fun q : QSpace ↦
      (w / 2 : ℝ) * ∑ k ∈ Finset.range K,
        ‖externalPotential model (stateSeq P0 q.1 k) q.2‖ ^ 2) (P, θ) :=
    (DifferentiableAt.fun_sum fun k hk ↦
      differentiableAt_norm_sq_mat (hext k (Finset.mem_range.mp hk))).const_mul (w / 2)
  have hfid : DifferentiableAt ℝ (fun q : QSpace ↦
      (ρ / 2) * (fidelity (stateSeq P0 q.1 K) PT) ^ 2) (P, θ) :=
    ((differentiableAt_fidelity_mat PT (hpseq K)).pow 2).const_mul (ρ / 2)
  have h0term : DifferentiableAt ℝ (fun q : QSpace ↦
      if 0 < K then (frobeniusInner (adjointSeq Λ 1)
        (stateSeq P0 q.1 1 -
          mmutPropagator (totalHamiltonian H0 model q.2) dt (stateSeq P0 q.1) 0 * P0 *
            (mmutPropagator (totalHamiltonian H0 model q.2) dt (stateSeq P0 q.1) 0)ᴴ)).re
      else 0) (P, θ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [differentiableAt_const]
    · simp only [ite_eq_left hK]
      have hU0 := hprop 0 hK
      exact differentiableAt_re_frobeniusInner_mat (adjointSeq Λ 1)
        ((hpseq 1).sub ((hU0.mul_const P0).mul (differentiableAt_conjTranspose_mat hU0)))
  have hico : DifferentiableAt ℝ (fun q : QSpace ↦
      ∑ k ∈ Finset.Ico 1 K, (frobeniusInner (adjointSeq Λ (k + 1))
        (stateSeq P0 q.1 (k + 1) -
          mmutPropagator (totalHamiltonian H0 model q.2) dt (stateSeq P0 q.1) k *
            stateSeq P0 q.1 (k - 1) *
            (mmutPropagator (totalHamiltonian H0 model q.2) dt (stateSeq P0 q.1) k)ᴴ)).re)
      (P, θ) := by
    refine DifferentiableAt.fun_sum fun k hk ↦ ?_
    have hkK : k < K := (Finset.mem_Ico.mp hk).2
    have hUk := hprop k hkK
    exact differentiableAt_re_frobeniusInner_mat (adjointSeq Λ (k + 1))
      ((hpseq (k + 1)).sub
        ((hUk.mul (hpseq (k - 1))).mul (differentiableAt_conjTranspose_mat hUk)))
  exact ((hrun.sub hfid).sub h0term).sub hico

private theorem hasDerivAt_propagator_conj_param_term
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (dt : ℝ) (Pseq : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (Q A : Matrix (Fin N) (Fin N) ℂ) (θ δθ : EuclideanSpace ℝ (Fin M)) (k : ℕ)
    (hPk : (Pseq k).IsHermitian)
    (hctrl : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean (Pseq k)) φ) θ) :
    let U : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℂ :=
      fun φ ↦ mmutPropagator (totalHamiltonian H0 model φ) dt Pseq k
    HasDerivAt (fun ε : ℝ ↦ (frobeniusInner A (U (θ + ε • δθ) * Q * (U (θ + ε • δθ))ᴴ)).re)
      (∑ m : Fin M, δθ m *
        ((frobeniusInner A
            (propagatorParamPartial H0 model dt (Pseq k) θ k m * Q * (U θ)ᴴ)).re +
          (frobeniusInner A
            (U θ * Q * conjTransposePropagatorParamPartial H0 model dt (Pseq k) θ k m)).re))
      0 := by
  dsimp only
  have hU := hasDerivAt_propagator_param H0 model dt Pseq θ δθ k hctrl
  have hUconj :=
    hasDerivAt_conjTranspose_propagator_param hH0 model dt Pseq θ δθ k hPk hctrl
  have hprod := (hU.mul_const Q).fun_mul hUconj
  refine (hasDerivAt_re_frobeniusInner A hprod).congr_deriv ?_
  simp only [zero_smul, add_zero, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  rw [frobeniusInner_add_right, Complex.add_re, frobeniusInner_sum_right,
    frobeniusInner_sum_right, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [frobeniusInner_smul_right, frobeniusInner_smul_right, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_add]

/-- Gradient of `weightedLagrangian` with respect to the parameter vector `θ`. -/
theorem hasGradientAt_weightedLagrangian_param
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (w ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2) (unvecEuclidean (P k), θ)) :
    HasGradientAt (fun φ ↦ weightedLagrangian H0 model dt P0 PT K w ρ P Λ φ)
      (WithLp.toLp 2 (fun m : Fin M ↦ weightedLagrangianParamPartial H0 model dt P0 w P Λ θ m))
      θ := by
  let Pseq := stateSeq P0 P
  let Λseq := adjointSeq Λ
  have hPseq : ∀ k : ℕ, k < K → (Pseq k).IsHermitian := by
    intro k hk
    cases k with
    | zero => simpa [Pseq] using hP0
    | succ j =>
        rw [show Pseq (j + 1) = P ⟨j, Nat.lt_of_succ_lt hk⟩ from
          stateSeq_succ_of_lt P0 P (Nat.lt_of_succ_lt hk)]
        exact hP _
  have hctrlSeq : ∀ k : ℕ, k < K →
      DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean (Pseq k)) φ) θ := by
    intro k hk
    cases k with
    | zero => simpa [Pseq] using hctrl0
    | succ j =>
        have hj : j < K := Nat.lt_of_succ_lt hk
        rw [show Pseq (j + 1) = P ⟨j, hj⟩ from stateSeq_succ_of_lt P0 P hj]
        exact (hctrl_joint ⟨j, hj⟩).comp θ
          ((differentiableAt_const (unvecEuclidean (P ⟨j, hj⟩))).prodMk
            (differentiableAt_id (𝕜 := ℝ)))
  let gradW : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 (fun m : Fin M ↦ weightedLagrangianParamPartial H0 model dt P0 w P Λ θ m)
  have hf_diff : DifferentiableAt ℝ
      (fun φ ↦ weightedLagrangian H0 model dt P0 PT K w ρ P Λ φ) θ :=
    (differentiableAt_weightedLagrangian_joint model dt P0 PT K w ρ P Λ θ
      hH0_diff hctrl0 hctrl_joint).comp θ
      ((differentiableAt_const P).prodMk (differentiableAt_id (𝕜 := ℝ)))
  refine hasGradientAt_of_differentiableAt_of_directional hf_diff fun δθ ↦ ?_
  have hrun : HasDerivAt
      (fun ε : ℝ ↦ (w / 2 : ℝ) * ∑ k ∈ Finset.range K,
        ‖externalPotential model (Pseq k) (θ + ε • δθ)‖ ^ 2)
      (∑ m : Fin M, δθ m * (w * ∑ k ∈ Finset.range K,
        (frobeniusInner (externalPotential model (Pseq k) θ)
          (externalPotentialParamPartial model (Pseq k) θ m)).re)) 0 := by
    rw [show (fun ε : ℝ ↦ (w / 2 : ℝ) * ∑ k ∈ Finset.range K,
          ‖externalPotential model (Pseq k) (θ + ε • δθ)‖ ^ 2) =
        fun ε : ℝ ↦ w * ∑ k ∈ Finset.range K,
          (1 / 2 : ℝ) * ‖externalPotential model (Pseq k) (θ + ε • δθ)‖ ^ 2 by
      funext ε; rw [← Finset.mul_sum]; ring]
    have hsum := HasDerivAt.fun_sum fun k (hk : k ∈ Finset.range K) ↦
      hasDerivAt_half_norm_sq
        (hasDerivAt_externalPotential_param model (Pseq k) θ δθ
          (hctrlSeq k (Finset.mem_range.mp hk)))
    refine (hsum.const_mul w).congr_deriv ?_
    simp only [zero_smul, add_zero, frobeniusInner_sum_right, Complex.re_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frobeniusInner_smul_right, Complex.re_ofReal_mul]
    ring
  have h0term : HasDerivAt
      (fun ε : ℝ ↦ if 0 < K then (frobeniusInner (Λseq 1)
        (Pseq 1 - mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq 0 * P0 *
          (mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq 0)ᴴ)).re else 0)
      (-(∑ m : Fin M, δθ m * (if 0 < K then
        (frobeniusInner (Λseq 1)
          (propagatorParamPartial H0 model dt P0 θ 0 m * P0 *
            (mmutPropagator (totalHamiltonian H0 model θ) dt Pseq 0)ᴴ)).re +
        (frobeniusInner (Λseq 1)
          (mmutPropagator (totalHamiltonian H0 model θ) dt Pseq 0 * P0 *
            conjTransposePropagatorParamPartial H0 model dt P0 θ 0 m)).re else 0))) 0 := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [hasDerivAt_const]
    · simp only [ite_eq_left hK]
      have hd := hasDerivAt_propagator_conj_param_term hH0 model dt Pseq P0 (Λseq 1) θ δθ 0
        (hPseq 0 hK) (hctrlSeq 0 hK)
      refine ((hasDerivAt_re_frobeniusInner (Λseq 1)
        (hasDerivAt_const 0 (Pseq 1))).sub hd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ε ↦ by
          rw [frobeniusInner_sub_right, Complex.sub_re]
          rfl) |>.congr_deriv ?_
      simp [Pseq]
  have hico : HasDerivAt
      (fun ε : ℝ ↦ ∑ k ∈ Finset.Ico 1 K, (frobeniusInner (Λseq (k + 1))
        (Pseq (k + 1) -
          mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k * Pseq (k - 1) *
            (mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k)ᴴ)).re)
      (-(∑ m : Fin M, δθ m * ∑ k ∈ Finset.Ico 1 K,
        ((frobeniusInner (Λseq (k + 1))
            (propagatorParamPartial H0 model dt (Pseq k) θ k m * Pseq (k - 1) *
              (mmutPropagator (totalHamiltonian H0 model θ) dt Pseq k)ᴴ)).re +
          (frobeniusInner (Λseq (k + 1))
            (mmutPropagator (totalHamiltonian H0 model θ) dt Pseq k * Pseq (k - 1) *
              conjTransposePropagatorParamPartial H0 model dt (Pseq k) θ k m)).re))) 0 := by
    have hterm : ∀ k ∈ Finset.Ico 1 K, HasDerivAt
        (fun ε : ℝ ↦ (frobeniusInner (Λseq (k + 1))
          (Pseq (k + 1) -
            mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k * Pseq (k - 1) *
              (mmutPropagator (totalHamiltonian H0 model (θ + ε • δθ)) dt Pseq k)ᴴ)).re)
        (-(∑ m : Fin M, δθ m *
          ((frobeniusInner (Λseq (k + 1))
              (propagatorParamPartial H0 model dt (Pseq k) θ k m * Pseq (k - 1) *
                (mmutPropagator (totalHamiltonian H0 model θ) dt Pseq k)ᴴ)).re +
            (frobeniusInner (Λseq (k + 1))
              (mmutPropagator (totalHamiltonian H0 model θ) dt Pseq k * Pseq (k - 1) *
                conjTransposePropagatorParamPartial H0 model dt (Pseq k) θ k m)).re))) 0 := by
      intro k hk
      have hkK : k < K := (Finset.mem_Ico.mp hk).2
      have hd := hasDerivAt_propagator_conj_param_term hH0 model dt Pseq (Pseq (k - 1))
        (Λseq (k + 1)) θ δθ k (hPseq k hkK) (hctrlSeq k hkK)
      refine ((hasDerivAt_re_frobeniusInner (Λseq (k + 1))
        (hasDerivAt_const 0 (Pseq (k + 1)))).sub hd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ε ↦ by
          rw [frobeniusInner_sub_right, Complex.sub_re]
          rfl) |>.congr_deriv ?_
      simp
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
  refine ((((hrun.sub (hasDerivAt_const 0 ((ρ / 2) * (fidelity (Pseq K) PT) ^ 2))).sub
      h0term).sub hico).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ rfl)).congr_deriv ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [weightedLagrangianParamPartial_def, Pseq, Λseq]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [sub_zero, sub_neg_eq_add]

/-- Hilbert-space gradient theorem for the discrete-time TDHF Lagrangian `L(P, Λ, θ)` with respect
to the control parameters `θ` (Eq. 26 of Bhat, Bassi, and Isborn, 2024). -/
theorem hasGradientAt_lagrangian_param
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2) (unvecEuclidean (P k), θ)) :
    HasGradientAt (fun φ ↦ lagrangian H0 model dt P0 PT K ρ P Λ φ)
      (lagrangianParamGrad H0 model dt P0 P Λ θ) θ :=
  hasGradientAt_weightedLagrangian_param hH0 model dt P0 PT K 1 ρ P Λ θ
    hP0 hP hH0_diff hctrl0 hctrl_joint

private theorem weightedRepairedAdjointSeqVal_lt
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    {m : ℕ} (hm1 : m + 1 < K) :
    weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (K - m) =
      weightedAdjointStep H0 H0Jac model dt P0 w P θ m
        (weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (K - (m + 1)))
        (weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (K - (m + 2))) := by
  rw [show K - m = (K - (m + 2)) + 2 by omega, weightedRepairedAdjointSeqAux_succ_succ]
  rw [show K - ((K - (m + 2)) + 2) = m by omega,
    ← show K - (m + 1) = (K - (m + 2)) + 1 by omega]

private theorem isHermitian_weightedRepairedAdjointSeq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → fderiv ℝ H0 (P k) Y = leftContract (H0Jac (P k)) Y) :
    ∀ k : Fin K,
      (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ k).IsHermitian := by
  have isHerm_extJac : ∀ Q : Matrix (Fin N) (Fin N) ℂ, ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → (leftContract (externalPotentialJac model Q θ) Y).IsHermitian := by
    intro Q Y hY
    by_cases hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean Q)
    · rw [leftContract_def, ← fderiv_externalPotential_hermitian_eq model Q θ hp hY]
      exact isHermitian_fderiv_of_isHermitian (fun R ↦ isHermitian_externalPotential model R θ)
        (differentiableAt_externalPotential model Q θ hp) Y
    · rw [show externalPotentialJac model Q θ = 0 by
        ext i j r s; simp [externalPotentialJac_apply, fderiv_zero_of_not_differentiableAt hp],
        leftContract_zero_left]
      exact Matrix.isHermitian_zero
  have isHerm_rcExt : ∀ Q : Matrix (Fin N) (Fin N) ℂ,
      (rightContract (externalPotential model Q θ)
        (conjTensor4 (externalPotentialJac model Q θ))).IsHermitian := by
    intro Q
    refine isHermitian_of_forall_im_frobeniusInner_eq_zero fun Y hY ↦ ?_
    rw [← frobeniusInner_leftContract]
    exact im_frobeniusInner_of_isHermitian (isHermitian_externalPotential model Q θ)
      (isHerm_extJac Q Y hY)
  have hΛ_aux : ∀ d m : ℕ, K - m ≤ d →
      (weightedRepairedAdjointSeqAux H0 H0Jac model dt P0 PT w ρ P θ (K - m)).IsHermitian := by
    intro d
    induction d with
    | zero =>
        intro m hd
        rw [show K - m = 0 by omega, weightedRepairedAdjointSeqAux_zero]
        exact Matrix.isHermitian_zero
    | succ d ih =>
        intro m hd
        by_cases hm : m < K
        · by_cases hm1 : m + 1 = K
          · rw [show K - m = 1 by omega, weightedRepairedAdjointSeqAux_one]
            rw [show stateSeq P0 P K = P ⟨K - 1, by omega⟩ by
              conv_lhs => arg 3; rw [← Nat.sub_add_cancel (by omega : 1 ≤ K)]
              exact stateSeq_succ_of_lt P0 P (by omega)]
            exact (isHermitian_fidelityGrad (hP _) hPT ρ).neg
          · have hm1_lt : m + 1 < K := by omega
            rw [weightedRepairedAdjointSeqVal_lt H0 H0Jac model dt P0 PT w ρ P θ hm1_lt,
              weightedAdjointStep_def, stateSeq_succ_of_lt P0 P hm]
            exact (isHermitian_adjointStep H0Jac model dt P0 P θ hm1_lt hP0 hP hH0_herm
              (fun Y hY ↦ hH0_jac_herm _ Y hY ▸ isHermitian_fderiv_of_hermitian_preserving
                hH0_herm (hP _) (hH0_diff _) hY)
              (ih (m + 1) (by omega)) (ih (m + 2) (by omega))).add
              ((isHerm_rcExt (P ⟨m, hm⟩)).smul (by simp [IsSelfAdjoint]))
        · rw [show K - m = 0 by omega, weightedRepairedAdjointSeqAux_zero]
          exact Matrix.isHermitian_zero
  exact fun k ↦ hΛ_aux K k.1 (by omega)

private theorem hasDerivAt_weightedLagrangian_state_stationary_aux
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P δP : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k)))
    (hL : HasDerivAt
      (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ (P + ε • δP)
        (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ) θ)
      (∑ k : Fin K, (frobeniusInner (lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P
        (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ) θ k) (δP k)).re) 0) :
    HasDerivAt
      (fun ε : ℝ ↦ weightedLagrangian H0 model dt P0 PT K w ρ (P + ε • δP)
        (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ) θ) 0 0 := by
  set Λ := weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ
  have hrun : HasDerivAt
      (fun ε : ℝ ↦ (w - 1) * ((1 / 2 : ℝ) *
        ∑ k ∈ Finset.range K, ‖externalPotential model (stateSeq P0 (P + ε • δP) k) θ‖ ^ 2))
      (∑ k : Fin K, if k.1 + 1 < K then
        (w - 1) * (frobeniusInner (rightContract (externalPotential model (P k) θ)
          (conjTensor4 (externalPotentialJac model (P k) θ))) (δP k)).re else 0) 0 := by
    simp_rw [Finset.mul_sum]
    have hsum : HasDerivAt
        (fun ε : ℝ ↦ ∑ k ∈ Finset.range K, (w - 1) *
          ((1 / 2 : ℝ) * ‖externalPotential model (stateSeq P0 (P + ε • δP) k) θ‖ ^ 2))
        (∑ j ∈ Finset.range K, if hj0 : 0 < j then
          if hj1 : j - 1 < K then
            (w - 1) * (frobeniusInner (rightContract
              (externalPotential model (P ⟨j - 1, hj1⟩) θ)
              (conjTensor4 (externalPotentialJac model (P ⟨j - 1, hj1⟩) θ)))
              (δP ⟨j - 1, hj1⟩)).re
          else 0 else 0) 0 := by
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      cases k with
      | zero =>
          simp only [stateSeq_zero, lt_irrefl, ↓reduceDIte]
          exact hasDerivAt_const 0 ((w - 1) * (1 / 2 * ‖externalPotential model P0 θ‖ ^ 2))
      | succ m =>
          have hmK : m < K := Nat.lt_of_succ_lt (Finset.mem_range.mp hk)
          simp only [Nat.succ_pos m, ↓reduceDIte, Nat.add_sub_cancel, hmK]
          have hd := (hasDerivAt_half_norm_sq_externalPotential model (P ⟨m, hmK⟩) (δP ⟨m, hmK⟩) θ
            (hctrl ⟨m, hmK⟩)).const_mul (w - 1)
          exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
            dsimp only
            rw [stateSeq_succ_of_lt P0 (P + ε • δP) hmK, Pi.add_apply, Pi.smul_apply])
    refine hsum.congr_deriv ?_
    cases K with
    | zero => simp
    | succ K' =>
        rw [Finset.sum_range_succ']
        have hR : (∑ k : Fin (K' + 1), if k.1 + 1 < K' + 1 then
              (w - 1) * (frobeniusInner (rightContract (externalPotential model (P k) θ)
                (conjTensor4 (externalPotentialJac model (P k) θ))) (δP k)).re else 0) =
            ∑ k ∈ Finset.range (K' + 1), if hk : k + 1 < K' + 1 then
              (w - 1) * (frobeniusInner (rightContract
                (externalPotential model (P ⟨k, Nat.lt_of_succ_lt hk⟩) θ)
                (conjTensor4 (externalPotentialJac model
                  (P ⟨k, Nat.lt_of_succ_lt hk⟩) θ)))
                (δP ⟨k, Nat.lt_of_succ_lt hk⟩)).re else 0 := by
          let g : ℕ → ℝ := fun j ↦ if hj : j < K' + 1 then
            (if j + 1 < K' + 1 then
              (w - 1) * (frobeniusInner (rightContract
                (externalPotential model (P ⟨j, hj⟩) θ)
                (conjTensor4 (externalPotentialJac model (P ⟨j, hj⟩) θ)))
                (δP ⟨j, hj⟩)).re
            else 0) else 0
          have hfin : (∑ k : Fin (K' + 1), if k.1 + 1 < K' + 1 then
              (w - 1) * (frobeniusInner (rightContract (externalPotential model (P k) θ)
                (conjTensor4 (externalPotentialJac model (P k) θ))) (δP k)).re else 0) =
              ∑ k : Fin (K' + 1), g k.1 :=
            Finset.sum_congr rfl fun k _ ↦ by simp only [g, k.2, ↓reduceDIte]
          rw [hfin, Fin.sum_univ_eq_sum_range g]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [g, Finset.mem_range.mp hj, ↓reduceDIte]
          split_ifs with h1 <;> rfl
        rw [hR, Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceDIte, add_zero]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : x + 1 < K' + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hx)
        rw [dite_eq_left (Nat.succ_pos x), dite_eq_left (show x + 1 - 1 < K' + 1 by omega),
          dite_eq_left hx1]
        simp
  simp_rw [weightedLagrangian_eq_lagrangian_add]
  refine (hL.add hrun).congr_deriv ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [lagrangianStateGrad_def]
  by_cases hk1 : k.1 + 1 = K
  · have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    have hK1 : K - 1 < K := Nat.sub_lt hKpos Nat.zero_lt_one
    have hk_eq : k = ⟨K - 1, hK1⟩ := Fin.ext (Nat.eq_sub_of_add_eq hk1)
    have hΛk1 : Λ ⟨K - 1, hK1⟩ = - fidelityGrad (stateSeq P0 P K) PT ρ := by
      simp only [Λ]
      rw [weightedRepairedAdjointSeq_def, Nat.sub_sub_self hKpos, weightedRepairedAdjointSeqAux_one]
    rw [ite_eq_left hk1, ite_eq_right (by omega : ¬ (k.1 + 1 < K)), add_zero, hk_eq, hΛk1]
    simp
  · have hk1_lt : k.1 + 1 < K := by omega
    rw [ite_eq_right hk1, ite_eq_left hk1_lt]
    have hΛk : Λ k = weightedAdjointStep H0 H0Jac model dt P0 w P θ k.1
        (adjointSeq Λ (k.1 + 2)) (adjointSeq Λ (k.1 + 3)) := by
      change weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ k = _
      rw [weightedRepairedAdjointSeq_def,
        weightedRepairedAdjointSeqVal_lt H0 H0Jac model dt P0 PT w ρ P θ hk1_lt]
      congr 1
      · rw [adjointSeq_succ_of_lt _ hk1_lt]
        exact (weightedRepairedAdjointSeq_def
          H0 H0Jac model dt P0 PT w ρ P θ ⟨k.1 + 1, hk1_lt⟩).symm
      · by_cases hk2 : k.1 + 2 < K
        · rw [adjointSeq_succ_of_lt _ hk2]
          exact (weightedRepairedAdjointSeq_def
            H0 H0Jac model dt P0 PT w ρ P θ ⟨k.1 + 2, hk2⟩).symm
        · rw [adjointSeq_def]
          dsimp only
          rw [dite_eq_right hk2, show K - (k.1 + 2) = 0 by omega,
            weightedRepairedAdjointSeqAux_zero]
    set R := rightContract (externalPotential model (P k) θ)
      (conjTensor4 (externalPotentialJac model (P k) θ))
    have hsub : adjointStep H0 H0Jac model dt P0 P θ k.1 (adjointSeq Λ (k.1 + 2))
          (adjointSeq Λ (k.1 + 3)) -
        weightedAdjointStep H0 H0Jac model dt P0 w P θ k.1 (adjointSeq Λ (k.1 + 2))
          (adjointSeq Λ (k.1 + 3)) = ((-(w - 1) : ℝ) : ℂ) • R := by
      rw [weightedAdjointStep_def, stateSeq_castSucc P0 P k, Complex.ofReal_neg, neg_smul]
      abel
    rw [hΛk, hsub, Complex.coe_smul, re_frobeniusInner_real_smul_left]
    ring

/-- Vanishing of the state first variation of `weightedLagrangian` when `Λ` equals
`weightedRepairedAdjointSeq`. -/
theorem hasDerivAt_weightedLagrangian_state_stationary
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P δP : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → fderiv ℝ H0 (P k) Y = leftContract (H0Jac (P k)) Y)
    (hH0_jac_re : ∀ k : Fin K, ∀ A Y : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian →
      (frobeniusInner A (fderiv ℝ H0 (P k) Y)).re =
        (frobeniusInner A (leftContract (H0Jac (P k)) Y)).re)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    HasDerivAt
      (fun ε : ℝ ↦ weightedLagrangian H0 model dt P0 PT K w ρ (P + ε • δP)
        (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ) θ) 0 0 :=
  hasDerivAt_weightedLagrangian_state_stationary_aux H0Jac model dt P0 PT w ρ P δP θ hctrl
    (hasDerivAt_lagrangian_state H0Jac model dt P0 PT ρ P
      (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ) δP θ hP0 hP hPT
      (isHermitian_weightedRepairedAdjointSeq H0Jac model dt P0 PT w ρ P θ hP0 hP hPT
        (fun Q _ ↦ hH0_herm Q) hH0_diff hH0_jac_herm)
      hH0_herm hH0_diff hH0_jac_re hctrl)

/-- Vanishing of the Hermitian state first variation of `weightedLagrangian` when `Λ` equals
`weightedRepairedAdjointSeq`, requiring `H0` to preserve Hermiticity only on Hermitian inputs. -/
theorem hasDerivAt_weightedLagrangian_state_stationary_hermitian
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (w ρ : ℝ)
    (P δP : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hδP : ∀ k : Fin K, (δP k).IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → fderiv ℝ H0 (P k) Y = leftContract (H0Jac (P k)) Y)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    HasDerivAt
      (fun ε : ℝ ↦ weightedLagrangian H0 model dt P0 PT K w ρ (P + ε • δP)
        (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ) θ) 0 0 :=
  hasDerivAt_weightedLagrangian_state_stationary_aux H0Jac model dt P0 PT w ρ P δP θ hctrl
    (hasDerivAt_lagrangian_state_hermitian H0Jac model dt P0 PT ρ P
      (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ) δP θ hP0 hP hPT
      (isHermitian_weightedRepairedAdjointSeq H0Jac model dt P0 PT w ρ P θ hP0 hP hPT
        hH0_herm hH0_diff hH0_jac_herm)
      hδP hH0_herm hH0_diff (fun k A Y _ hY ↦ by rw [hH0_jac_herm k Y hY]) hctrl)

end LagrangianDifferentiabilityAndGradient

end Papers.arxiv_2412_03672
