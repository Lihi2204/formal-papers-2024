module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilara Yapışkan, Cristiana J. Silva, Delfim
   F. M. Torres, "Optimal Control of Microcephaly Under Vertical Transmission of Zika",
   arXiv:2411.05843 (v1), https://arxiv.org/abs/2411.05843, DOI:
   https://doi.org/10.3390/axioms13110772. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2411_05843.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Hamiltonian Differentiation, Adjoint Identification, and Pointwise Minimization

This module establishes the calculus, pointwise minimization, and continuity properties of the
Pontryagin Hamiltonian `zikaHamiltonian` for the eight-compartment vertical-transmission Zika
optimal control problem (`arXiv:2411.05843v1`, Section 3, equations (10)–(12), repaired equations
(6) and (8)).

## Main declarations

- `hasFDerivAt_zikaHamiltonian_costate`, `gradient_zikaHamiltonian_costate`: Fréchet derivative
  and gradient of `zikaHamiltonian` with respect to the costate variable `λ`, recovering
  `controlledField`.
- `hasFDerivAt_zikaHamiltonian_state`, `neg_gradient_zikaHamiltonian_state`: Fréchet derivative
  and negative gradient of `zikaHamiltonian` with respect to the state variable `x`, recovering
  `adjointField`.
- `differentiableAt_controlledField`, `differentiableAt_runningCost`, `gradient_runningCost`,
  `adjoint_fderiv_controlledField_add_grad`: differentiability and Hilbert-space adjoint bridge
  connecting `fderiv ℝ (controlledField r · u) x` and `gradient (runningCost ... · u) x` to
  `-adjointField`.
- `zikaHamiltonian_eq_quadControlObjectives`, `isMinOn_zikaHamiltonian_iff`: separable quadratic
  decomposition of `zikaHamiltonian` in `(u₁, u₂)` and exact characterization of pointwise
  minimizers on `ControlBox uMax` via `optimalControl₁` and `optimalControl₂`.
- `continuousOn_controlledField`, `continuousOn_adjointField`, `continuousOn_optimalControl₁`,
  `continuous_optimalControl₂`: joint continuity of the state dynamics, adjoint dynamics, and
  optimal feedback control laws on the domain `totalWomen x ≠ 0`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2411_05843

/-! ### Private Calculus and Basis Helpers -/

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      ((g x)⁻¹ • f' + (-(f x / g x ^ 2)) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x := by
    have h1 := (hasDerivAt_inv hgx).hasFDerivAt.comp x hg
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g' =
        (-(g x ^ 2)⁻¹) • g' := by
      ext v
      simp [mul_comm]
    rw [hL] at h1
    exact h1
  have hmul := hf.mul hinv
  have hL : f x • (-(g x ^ 2)⁻¹) • g' + (g x)⁻¹ • f' =
      (g x)⁻¹ • f' + (-(f x / g x ^ 2)) • g' := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    field_simp [hgx]
    ring
  rw [hL] at hmul
  exact hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv (f y) (g y))

private lemma differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hgx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x :=
  (hasFDerivAt_div_real hf.hasFDerivAt hg.hasFDerivAt hgx).differentiableAt

private lemma eq_sum_single (v : EuclideanSpace ℝ (Fin 8)) :
    v = ∑ j : Fin 8, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma clm_ext_single {L₁ L₂ : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ}
    (h : ∀ j : Fin 8,
      L₁ (EuclideanSpace.single j (1 : ℝ)) = L₂ (EuclideanSpace.single j (1 : ℝ))) :
    L₁ = L₂ := by
  ext v
  conv_lhs => rw [eq_sum_single v]
  conv_rhs => rw [eq_sum_single v]
  simp only [map_sum, map_smul, h]

private lemma hasFDerivAt_totalWomen (x : EuclideanSpace ℝ (Fin 8)) :
    HasFDerivAt totalWomen
      ((EuclideanSpace.proj (0 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) +
        (EuclideanSpace.proj (1 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) +
        (EuclideanSpace.proj (2 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) +
        (EuclideanSpace.proj (3 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)) x := by
  rw [totalWomen_def]
  exact (((((EuclideanSpace.proj (0 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ).hasFDerivAt).add
    (EuclideanSpace.proj (1 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ).hasFDerivAt).add
    (EuclideanSpace.proj (2 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ).hasFDerivAt).add
    (EuclideanSpace.proj (3 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ).hasFDerivAt)

private lemma runningCost_eq_toDual_add_const (w₁ w₂ w₃ w₄ : ℝ)
    (y : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    runningCost w₁ w₂ w₃ w₄ y u =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
        (WithLp.toLp 2 ![0, w₁, 0, 0, 0, w₂, w₂, w₂]) y +
      (w₃ * u.1 ^ 2 + w₄ * u.2 ^ 2) := by
  rw [runningCost_apply, totalAdultMosquitoes_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_eight]
  simp [RCLike.inner_apply]
  ring

private lemma hasFDerivAt_runningCost (w₁ w₂ w₃ w₄ : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    HasFDerivAt (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
        (WithLp.toLp 2 ![0, w₁, 0, 0, 0, w₂, w₂, w₂])) x := by
  have hfun : (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u) =
      fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
        (WithLp.toLp 2 ![0, w₁, 0, 0, 0, w₂, w₂, w₂]) y +
        (w₃ * u.1 ^ 2 + w₄ * u.2 ^ 2) := by
    ext y
    exact runningCost_eq_toDual_add_const w₁ w₂ w₃ w₄ y u
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
    (WithLp.toLp 2 ![0, w₁, 0, 0, 0, w₂, w₂, w₂])).hasFDerivAt.add_const _

private lemma continuousOn_euclideanSpace_iff {α : Type*} [TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin 8)} {s : Set α} :
    ContinuousOn f s ↔ ∀ i : Fin 8, ContinuousOn (fun p ↦ f p i) s := by
  constructor
  · intro hf i
    exact (EuclideanSpace.proj i).continuous.comp_continuousOn hf
  · intro h
    have heq : f = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 ↦ ℝ)).symm ∘
        fun p i ↦ f p i := by
      ext p i
      rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 ↦ ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr h)

/-! ### Hamiltonian Differentiation with Respect to the Costate -/

/-- The Fréchet derivative of `zikaHamiltonian` with respect to the costate vector `lam` is the
dual functional paired with `controlledField r x u`. -/
theorem hasFDerivAt_zikaHamiltonian_costate (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    HasFDerivAt (fun p ↦ zikaHamiltonian r w₁ w₂ w₃ w₄ x p u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8)) (controlledField r x u)) lam := by
  have hfun : (fun p ↦ zikaHamiltonian r w₁ w₂ w₃ w₄ x p u) =
      fun p ↦ runningCost w₁ w₂ w₃ w₄ x u +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8)) (controlledField r x u) p := by
    ext p
    rw [zikaHamiltonian_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
    (controlledField r x u)).hasFDerivAt.const_add _

/-- The gradient of `zikaHamiltonian` with respect to the costate vector `lam` equals
`controlledField r x u`. -/
theorem gradient_zikaHamiltonian_costate (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    gradient (fun p ↦ zikaHamiltonian r w₁ w₂ w₃ w₄ x p u) lam = controlledField r x u :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_zikaHamiltonian_costate r w₁ w₂ w₃ w₄ x lam u)).gradient

/-! ### Hamiltonian Differentiation with Respect to the State -/

/-- The Fréchet derivative of `zikaHamiltonian` with respect to the state vector `x` equals the
dual functional paired with `-adjointField r w₁ w₂ x u lam` whenever `totalWomen x ≠ 0` and
`r.K ≠ 0`. -/
theorem hasFDerivAt_zikaHamiltonian_state (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hN : totalWomen x ≠ 0) (hK : r.K ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    HasFDerivAt (fun y ↦ zikaHamiltonian r w₁ w₂ w₃ w₄ y lam u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
        (-adjointField r w₁ w₂ x u lam)) x := by
  let p : Fin 8 → (EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hp : ∀ i : Fin 8, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 8) ↦ y i) (p i) x :=
    fun i ↦ (p i).hasFDerivAt
  have hN' := hasFDerivAt_totalWomen x
  have h7N := hasFDerivAt_div_real (hp 7) hN' hN
  have h1N := hasFDerivAt_div_real (hp 1) hN' hN
  have h4K := hasFDerivAt_div_real (hp 4) (hasFDerivAt_const r.K x) hK
  have hqmh := h7N.mul (hp 0)
  have hqhm := h1N.mul (hp 5)
  have hqlarv := ((hasFDerivAt_const (1 : ℝ) x).sub h4K).mul
    (((hp 5).add (hp 6)).add (hp 7))
  have hf0 := (((hasFDerivAt_const r.Λ x).sub
    (hqmh.const_mul ((1 - u.1) * r.φ * r.B * r.βmh))).sub
    ((hp 0).const_mul ((1 - r.φ) * r.τ₁))).sub ((hp 0).const_mul r.μh)
  have hf1 := (hqmh.const_mul ((1 - u.1) * r.φ * r.B * r.βmh)).sub
    ((hp 1).const_mul (r.τ₂ + r.μh))
  have hf2 := (((hp 0).const_mul ((1 - r.φ) * r.τ₁)).add
    ((hp 1).const_mul ((1 - r.ψ) * r.τ₂))).sub ((hp 2).const_mul r.μh)
  have hf3 := ((hp 1).const_mul (r.ψ * r.τ₂)).sub ((hp 3).const_mul r.μh)
  have hf4 := (hqlarv.const_mul r.μb).sub ((hp 4).const_mul (r.μA + r.ηA))
  have hf5 := ((((hp 4).const_mul r.ηA).sub (hqhm.const_mul (r.B * r.βhm))).sub
    ((hp 5).const_mul r.μm)).sub ((hp 5).const_mul u.2)
  have hf6 := ((hqhm.const_mul (r.B * r.βhm)).sub
    ((hp 6).const_mul (r.ηm + r.μm))).sub ((hp 6).const_mul u.2)
  have hf7 := (((hp 6).const_mul r.ηm).sub ((hp 7).const_mul r.μm)).sub
    ((hp 7).const_mul u.2)
  have hsum := (((((((hasFDerivAt_runningCost w₁ w₂ w₃ w₄ x u).add
    (hf0.const_mul (lam 0))).add (hf1.const_mul (lam 1))).add
    (hf2.const_mul (lam 2))).add (hf3.const_mul (lam 3))).add
    (hf4.const_mul (lam 4))).add (hf5.const_mul (lam 5))).add
    ((hf6.const_mul (lam 6)).add (hf7.const_mul (lam 7)))
  have hH := hsum.congr_of_eventuallyEq
    (f₁ := fun y ↦ zikaHamiltonian r w₁ w₂ w₃ w₄ y lam u)
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [zikaHamiltonian_apply, PiLp.inner_apply, Fin.sum_univ_eight]
      simp only [Fin.isValue, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        controlledField_apply_0, controlledField_apply_1, controlledField_apply_2,
        controlledField_apply_3, controlledField_apply_4, controlledField_apply_5,
        controlledField_apply_6, controlledField_apply_7]
      ring)
  suffices hL : _ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
      (-adjointField r w₁ w₂ x u lam) by
    exact hL ▸ hH
  refine clm_ext_single fun j ↦ ?_
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul, PiLp.neg_apply]
  have hN'val : x 0 + x 1 + x 2 + x 3 ≠ 0 := by simpa only [totalWomen_apply] using hN
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      adjointField_apply_0, adjointField_apply_1, adjointField_apply_2, adjointField_apply_3,
      adjointField_apply_4, adjointField_apply_5, adjointField_apply_6, adjointField_apply_7,
      totalWomen_apply, add_apply, sub_apply, smul_apply, zero_apply,
      Pi.add_apply, Pi.sub_apply,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, smul_eq_mul, p, EuclideanSpace.coe_proj,
      PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
      zero_add, sub_zero, mul_one, one_mul] <;>
    field_simp [hN'val, hK] <;>
    ring

/-- The negative state gradient `-∇_x H(x, λ, u)` equals `adjointField r w₁ w₂ x u lam` whenever
`totalWomen x ≠ 0` and `r.K ≠ 0`. -/
theorem neg_gradient_zikaHamiltonian_state (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hN : totalWomen x ≠ 0) (hK : r.K ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    -gradient (fun y ↦ zikaHamiltonian r w₁ w₂ w₃ w₄ y lam u) x =
      adjointField r w₁ w₂ x u lam := by
  have hgrad := (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_zikaHamiltonian_state r w₁ w₂ w₃ w₄ hN hK lam u)).gradient
  rw [hgrad, neg_neg]

/-! ### Differentiability and Adjoint Bridge for Pontryagin's Maximum Principle -/

/-- The controlled Zika vector field `controlledField r · u` is Fréchet differentiable at any
state `x` with `totalWomen x ≠ 0` when `r.K ≠ 0`. -/
theorem differentiableAt_controlledField (r : ZikaRates)
    {x : EuclideanSpace ℝ (Fin 8)} (hN : totalWomen x ≠ 0) (hK : r.K ≠ 0) (u : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ controlledField r y u) x := by
  rw [differentiableAt_piLp]
  have hp : ∀ i : Fin 8, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 8) ↦ y i) x :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ).differentiableAt
  have hNdiff : DifferentiableAt ℝ totalWomen x := (hasFDerivAt_totalWomen x).differentiableAt
  have h7N : DifferentiableAt ℝ (fun y ↦ y 7 / totalWomen y) x :=
    differentiableAt_div_real (hp 7) hNdiff hN
  have h1N : DifferentiableAt ℝ (fun y ↦ y 1 / totalWomen y) x :=
    differentiableAt_div_real (hp 1) hNdiff hN
  have h4K : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 8) ↦ y 4 / r.K) x :=
    differentiableAt_div_real (hp 4) (differentiableAt_const r.K) hK
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, controlledField_apply_0]
    exact ((((differentiableAt_const r.Λ).sub
      ((h7N.const_mul ((1 - u.1) * r.φ * r.B * r.βmh)).mul (hp 0))).sub
      ((hp 0).const_mul ((1 - r.φ) * r.τ₁))).sub ((hp 0).const_mul r.μh))
  · simp only [Fin.mk_one, controlledField_apply_1]
    exact ((h7N.const_mul ((1 - u.1) * r.φ * r.B * r.βmh)).mul (hp 0)).sub
      ((hp 1).const_mul (r.τ₂ + r.μh))
  · simp only [Fin.reduceFinMk, controlledField_apply_2]
    exact (((hp 0).const_mul ((1 - r.φ) * r.τ₁)).add
      ((hp 1).const_mul ((1 - r.ψ) * r.τ₂))).sub ((hp 2).const_mul r.μh)
  · simp only [Fin.reduceFinMk, controlledField_apply_3]
    exact ((hp 1).const_mul (r.ψ * r.τ₂)).sub ((hp 3).const_mul r.μh)
  · simp only [Fin.reduceFinMk, controlledField_apply_4]
    exact ((((differentiableAt_const (1 : ℝ)).sub h4K).const_mul r.μb).mul
      (((hp 5).add (hp 6)).add (hp 7))).sub ((hp 4).const_mul (r.μA + r.ηA))
  · simp only [Fin.reduceFinMk, controlledField_apply_5]
    exact ((((hp 4).const_mul r.ηA).sub
      ((h1N.const_mul (r.B * r.βhm)).mul (hp 5))).sub
      ((hp 5).const_mul r.μm)).sub ((hp 5).const_mul u.2)
  · simp only [Fin.reduceFinMk, controlledField_apply_6]
    exact (((h1N.const_mul (r.B * r.βhm)).mul (hp 5)).sub
      ((hp 6).const_mul (r.ηm + r.μm))).sub ((hp 6).const_mul u.2)
  · simp only [Fin.reduceFinMk, controlledField_apply_7]
    exact (((hp 6).const_mul r.ηm).sub ((hp 7).const_mul r.μm)).sub ((hp 7).const_mul u.2)

/-- The running cost `runningCost w₁ w₂ w₃ w₄ · u` is Fréchet differentiable at every state `x`.
-/
theorem differentiableAt_runningCost (w₁ w₂ w₃ w₄ : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u) x :=
  (hasFDerivAt_runningCost w₁ w₂ w₃ w₄ x u).differentiableAt

/-- The state gradient of `runningCost w₁ w₂ w₃ w₄ · u` is the constant weight vector
`(0, w₁, 0, 0, 0, w₂, w₂, w₂)`. -/
theorem gradient_runningCost (w₁ w₂ w₃ w₄ : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u) x =
      WithLp.toLp 2 ![0, w₁, 0, 0, 0, w₂, w₂, w₂] :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_runningCost w₁ w₂ w₃ w₄ x u)).gradient

/-- The Hilbert-space adjoint of the state Jacobian of `controlledField` plus the state gradient
of `runningCost` equals `-adjointField r w₁ w₂ x u lam`. -/
theorem adjoint_fderiv_controlledField_add_grad (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hN : totalWomen x ≠ 0) (hK : r.K ≠ 0)
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    (fderiv ℝ (fun y ↦ controlledField r y u) x).adjoint lam +
        gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u) x =
      -adjointField r w₁ w₂ x u lam := by
  have hinner : HasFDerivAt (fun y ↦ inner ℝ lam (controlledField r y u))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8)) lam).comp
        (fderiv ℝ (fun y ↦ controlledField r y u) x)) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8)) lam).hasFDerivAt.comp x
      (differentiableAt_controlledField r hN hK u).hasFDerivAt
  have hL : HasFDerivAt (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
        (gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u) x)) x := by
    rw [gradient_runningCost]
    exact hasFDerivAt_runningCost w₁ w₂ w₃ w₄ x u
  have hH : HasFDerivAt (fun y ↦ zikaHamiltonian r w₁ w₂ w₃ w₄ y lam u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8))
        (gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y u) x) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 8)) lam).comp
          (fderiv ℝ (fun y ↦ controlledField r y u) x)) x := by
    convert hL.add hinner using 1
    ext y
    exact zikaHamiltonian_apply r w₁ w₂ w₃ w₄ y lam u
  have huniq := hH.unique (hasFDerivAt_zikaHamiltonian_state r w₁ w₂ w₃ w₄ hN hK lam u)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv := congrArg (fun L ↦ L v) huniq
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply] at hv
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, add_comm]
  exact hv

/-! ### Pointwise Hamiltonian Minimization on `ControlBox uMax` -/

/-- Exact separable decomposition of `zikaHamiltonian` as the sum of two scalar quadratic control
objectives in `u.1` and `u.2` plus a control-independent remainder. -/
theorem zikaHamiltonian_eq_quadControlObjectives (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    zikaHamiltonian r w₁ w₂ w₃ w₄ x lam u =
      Dynamics.quadControlObjective w₃
          ((lam 1 - lam 0) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0) 0 u.1 +
        Dynamics.quadControlObjective w₄ (lam 5 * x 5 + lam 6 * x 6 + lam 7 * x 7) 0 u.2 +
        (w₁ * x 1 + w₂ * totalAdultMosquitoes x + inner ℝ lam (driftField r x)) := by
  rw [zikaHamiltonian_apply, runningCost_apply, controlledField_eq_affine,
    inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    Dynamics.quadControlObjective_apply, Dynamics.quadControlObjective_apply]
  have h1 : inner ℝ lam (controlField₁ r x) =
      -((lam 1 - lam 0) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0) := by
    rw [PiLp.inner_apply, Fin.sum_univ_eight]
    simp only [Fin.isValue, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      controlField₁_apply_0, controlField₁_apply_1, controlField₁_apply_2, controlField₁_apply_3,
      controlField₁_apply_4, controlField₁_apply_5, controlField₁_apply_6, controlField₁_apply_7]
    ring
  have h2 : inner ℝ lam (controlField₂ x) = -(lam 5 * x 5 + lam 6 * x 6 + lam 7 * x 7) := by
    rw [PiLp.inner_apply, Fin.sum_univ_eight]
    simp only [Fin.isValue, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      controlField₂_apply_0, controlField₂_apply_1, controlField₂_apply_2, controlField₂_apply_3,
      controlField₂_apply_4, controlField₂_apply_5, controlField₂_apply_6, controlField₂_apply_7]
    ring
  rw [h1, h2]
  ring

/-- Complete characterization of pointwise minimizers of `zikaHamiltonian` over `ControlBox uMax`
when the quadratic control weights `w₃` and `w₄` are strictly positive and `0 ≤ uMax`. -/
theorem isMinOn_zikaHamiltonian_iff (r : ZikaRates) (w₁ w₂ : ℝ) {w₃ w₄ uMax : ℝ}
    (hw₃ : 0 < w₃) (hw₄ : 0 < w₄) (huMax : 0 ≤ uMax)
    (x lam : EuclideanSpace ℝ (Fin 8)) {u : ℝ × ℝ} (hu : u ∈ ControlBox uMax) :
    IsMinOn (zikaHamiltonian r w₁ w₂ w₃ w₄ x lam) (ControlBox uMax) u ↔
      u.1 = optimalControl₁ r w₃ uMax x lam ∧ u.2 = optimalControl₂ w₄ uMax x lam := by
  let a₁ : ℝ := (lam 1 - lam 0) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0
  let a₂ : ℝ := lam 5 * x 5 + lam 6 * x 6 + lam 7 * x 7
  let C : ℝ := w₁ * x 1 + w₂ * totalAdultMosquitoes x + inner ℝ lam (driftField r x)
  have hH : ∀ v : ℝ × ℝ, zikaHamiltonian r w₁ w₂ w₃ w₄ x lam v =
      Dynamics.quadControlObjective w₃ a₁ 0 v.1 +
        Dynamics.quadControlObjective w₄ a₂ 0 v.2 + C :=
    fun v ↦ zikaHamiltonian_eq_quadControlObjectives r w₁ w₂ w₃ w₄ x lam v
  have hopt₁ : optimalControl₁ r w₃ uMax x lam = Dynamics.quadControlMinimizer huMax w₃ a₁ :=
    optimalControl₁_eq_quadControlMinimizer r w₃ huMax x lam
  have hopt₂ : optimalControl₂ w₄ uMax x lam = Dynamics.quadControlMinimizer huMax w₄ a₂ :=
    optimalControl₂_eq_quadControlMinimizer w₄ huMax x lam
  have hu₁ : u.1 ∈ Icc (0 : ℝ) uMax := (mem_controlBox_iff uMax u).mp hu |>.1
  have hu₂ : u.2 ∈ Icc (0 : ℝ) uMax := (mem_controlBox_iff uMax u).mp hu |>.2
  constructor
  · intro hmin
    have hmin₁ : IsMinOn (Dynamics.quadControlObjective w₃ a₁ 0) (Icc (0 : ℝ) uMax) u.1 := by
      rw [isMinOn_iff]
      intro v₁ hv₁
      have hv : (v₁, u.2) ∈ ControlBox uMax := (mem_controlBox_iff uMax (v₁, u.2)).mpr ⟨hv₁, hu₂⟩
      have hle := isMinOn_iff.mp hmin (v₁, u.2) hv
      rw [hH u, hH (v₁, u.2)] at hle
      linarith
    have hmin₂ : IsMinOn (Dynamics.quadControlObjective w₄ a₂ 0) (Icc (0 : ℝ) uMax) u.2 := by
      rw [isMinOn_iff]
      intro v₂ hv₂
      have hv : (u.1, v₂) ∈ ControlBox uMax := (mem_controlBox_iff uMax (u.1, v₂)).mpr ⟨hu₁, hv₂⟩
      have hle := isMinOn_iff.mp hmin (u.1, v₂) hv
      rw [hH u, hH (u.1, v₂)] at hle
      linarith
    refine ⟨?_, ?_⟩
    · rw [hopt₁]
      exact Dynamics.eq_quadControlMinimizer_of_isMinOn huMax hw₃ hu₁ hmin₁
    · rw [hopt₂]
      exact Dynamics.eq_quadControlMinimizer_of_isMinOn huMax hw₄ hu₂ hmin₂
  · rintro ⟨h1, h2⟩
    rw [isMinOn_iff]
    intro v hv
    have hv₁ : v.1 ∈ Icc (0 : ℝ) uMax := (mem_controlBox_iff uMax v).mp hv |>.1
    have hv₂ : v.2 ∈ Icc (0 : ℝ) uMax := (mem_controlBox_iff uMax v).mp hv |>.2
    have hle₁ := isMinOn_iff.mp
      (Dynamics.isMinOn_quadControlObjective huMax hw₃ a₁ 0) v.1 hv₁
    have hle₂ := isMinOn_iff.mp
      (Dynamics.isMinOn_quadControlObjective huMax hw₄ a₂ 0) v.2 hv₂
    rw [hH u, hH v, h1, h2, hopt₁, hopt₂]
    linarith

/-! ### Joint Continuity of Dynamics, Adjoint Field, and Optimal Controls -/

/-- Joint continuity of `controlledField` on `{x | totalWomen x ≠ 0} ×ˢ Set.univ` when `r.K ≠ 0`.
-/
theorem continuousOn_controlledField (r : ZikaRates) (hK : r.K ≠ 0) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × (ℝ × ℝ) ↦ controlledField r p.1 p.2)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) := by
  rw [continuousOn_euclideanSpace_iff]
  have hx : ∀ i : Fin 8, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × (ℝ × ℝ) ↦ p.1 i)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    fun i ↦ ((EuclideanSpace.proj i).continuous.comp continuous_fst).continuousOn
  have hu₁ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × (ℝ × ℝ) ↦ p.2.1)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hu₂ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × (ℝ × ℝ) ↦ p.2.2)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hN : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × (ℝ × ℝ) ↦ totalWomen p.1)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    (continuous_totalWomen.comp continuous_fst).continuousOn
  have hN_ne : ∀ p ∈ ({x | totalWomen x ≠ 0} ×ˢ (Set.univ : Set (ℝ × ℝ))), totalWomen p.1 ≠ 0 :=
    fun _ hp ↦ hp.1
  have h7N := (hx 7).div hN hN_ne
  have h1N := (hx 1).div hN hN_ne
  have h4K := (hx 4).div continuousOn_const (fun _ _ ↦ hK)
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, controlledField_apply_0]
    exact (((continuousOn_const.sub
      (((((continuousOn_const.sub hu₁).mul continuousOn_const).mul continuousOn_const).mul
        continuousOn_const).mul h7N |>.mul (hx 0))).sub
      (continuousOn_const.mul (hx 0))).sub (continuousOn_const.mul (hx 0)))
  · simp only [Fin.mk_one, controlledField_apply_1]
    exact (((((continuousOn_const.sub hu₁).mul continuousOn_const).mul continuousOn_const).mul
      continuousOn_const).mul h7N |>.mul (hx 0)).sub (continuousOn_const.mul (hx 1))
  · simp only [Fin.reduceFinMk, controlledField_apply_2]
    exact ((continuousOn_const.mul (hx 0)).add (continuousOn_const.mul (hx 1))).sub
      (continuousOn_const.mul (hx 2))
  · simp only [Fin.reduceFinMk, controlledField_apply_3]
    exact (continuousOn_const.mul (hx 1)).sub (continuousOn_const.mul (hx 3))
  · simp only [Fin.reduceFinMk, controlledField_apply_4]
    exact ((continuousOn_const.mul (continuousOn_const.sub h4K)).mul
      (((hx 5).add (hx 6)).add (hx 7))).sub (continuousOn_const.mul (hx 4))
  · simp only [Fin.reduceFinMk, controlledField_apply_5]
    exact ((((continuousOn_const.mul (hx 4)).sub
      (((continuousOn_const.mul continuousOn_const).mul h1N).mul (hx 5))).sub
      (continuousOn_const.mul (hx 5))).sub (hu₂.mul (hx 5)))
  · simp only [Fin.reduceFinMk, controlledField_apply_6]
    exact ((((continuousOn_const.mul continuousOn_const).mul h1N).mul (hx 5)).sub
      (continuousOn_const.mul (hx 6))).sub (hu₂.mul (hx 6))
  · simp only [Fin.reduceFinMk, controlledField_apply_7]
    exact ((continuousOn_const.mul (hx 6)).sub (continuousOn_const.mul (hx 7))).sub
      (hu₂.mul (hx 7))

/-- Joint continuity of `adjointField` on `(({x | totalWomen x ≠ 0} ×ˢ Set.univ) ×ˢ Set.univ)`
when `r.K ≠ 0`. -/
theorem continuousOn_adjointField (r : ZikaRates) (w₁ w₂ : ℝ) (hK : r.K ≠ 0) :
    ContinuousOn
      (fun p : (EuclideanSpace ℝ (Fin 8) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 8) ↦
        adjointField r w₁ w₂ p.1.1 p.1.2 p.2)
      (({x | totalWomen x ≠ 0} ×ˢ Set.univ) ×ˢ Set.univ) := by
  rw [continuousOn_euclideanSpace_iff]
  let S : Set ((EuclideanSpace ℝ (Fin 8) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 8)) :=
    ({x | totalWomen x ≠ 0} ×ˢ Set.univ) ×ˢ Set.univ
  have hx : ∀ i : Fin 8, ContinuousOn (fun p ↦ p.1.1 i) S := fun i ↦
    ((EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_fst)).continuousOn
  have hl : ∀ i : Fin 8, ContinuousOn (fun p ↦ p.2 i) S := fun i ↦
    ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
  have hu₁ : ContinuousOn (fun p ↦ p.1.2.1) S :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn
  have hu₂ : ContinuousOn (fun p ↦ p.1.2.2) S :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn
  have hN : ContinuousOn (fun p ↦ totalWomen p.1.1) S :=
    (continuous_totalWomen.comp (continuous_fst.comp continuous_fst)).continuousOn
  have hN_ne : ∀ p ∈ S, totalWomen p.1.1 ≠ 0 := fun _ hp ↦ hp.1.1
  have hNsq : ContinuousOn (fun p ↦ totalWomen p.1.1 ^ 2) S := hN.pow 2
  have hNsq_ne : ∀ p ∈ S, totalWomen p.1.1 ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hN_ne p hp)
  have h7Nsq := (hx 7).div hNsq hNsq_ne
  have h1Nsq := (hx 1).div hNsq hNsq_ne
  have h1N := (hx 1).div hN hN_ne
  have h0N := (hx 0).div hN hN_ne
  have h023Nsq := (((hx 0).add (hx 2)).add (hx 3)).div hNsq hNsq_ne
  have h4K := (hx 4).div continuousOn_const (fun _ _ ↦ hK)
  have h1K : ContinuousOn (fun _ ↦ (1 : ℝ) / r.K) S :=
    continuousOn_const.div continuousOn_const (fun _ _ ↦ hK)
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, adjointField_apply_0]
    exact (((((((((hl 0).sub (hl 1)).mul (continuousOn_const.sub hu₁)).mul
      continuousOn_const).mul continuousOn_const).mul continuousOn_const).mul
      h7Nsq).mul (((hx 1).add (hx 2)).add (hx 3))).add
      ((((hl 0).sub (hl 2)).mul continuousOn_const).mul continuousOn_const)).add
      ((hl 0).mul continuousOn_const) |>.sub
      (((((hl 5).sub (hl 6)).mul continuousOn_const).mul continuousOn_const).mul
        h1Nsq |>.mul (hx 5))
  · simp only [Fin.mk_one, adjointField_apply_1]
    exact (((((continuousOn_const.add
      (((((((hl 1).sub (hl 0)).mul (continuousOn_const.sub hu₁)).mul
        continuousOn_const).mul continuousOn_const).mul continuousOn_const).mul
        h7Nsq |>.mul (hx 0))).add ((hl 1).mul continuousOn_const)).sub
      (((hl 2).mul continuousOn_const).mul continuousOn_const)).sub
      (((hl 3).mul continuousOn_const).mul continuousOn_const)).add
      (((((hl 5).sub (hl 6)).mul continuousOn_const).mul continuousOn_const).mul
        h023Nsq |>.mul (hx 5)))
  · simp only [Fin.reduceFinMk, adjointField_apply_2]
    exact (((((((((hl 1).sub (hl 0)).mul (continuousOn_const.sub hu₁)).mul
      continuousOn_const).mul continuousOn_const).mul continuousOn_const).mul
      h7Nsq).mul (hx 0)).add ((hl 2).mul continuousOn_const)).sub
      (((((hl 5).sub (hl 6)).mul continuousOn_const).mul continuousOn_const).mul
        h1Nsq |>.mul (hx 5))
  · simp only [Fin.reduceFinMk, adjointField_apply_3]
    exact (((((((((hl 1).sub (hl 0)).mul (continuousOn_const.sub hu₁)).mul
      continuousOn_const).mul continuousOn_const).mul continuousOn_const).mul
      h7Nsq).mul (hx 0)).add ((hl 3).mul continuousOn_const)).sub
      (((((hl 5).sub (hl 6)).mul continuousOn_const).mul continuousOn_const).mul
        h1Nsq |>.mul (hx 5))
  · simp only [Fin.reduceFinMk, adjointField_apply_4]
    exact ((hl 4).mul (((continuousOn_const.mul h1K).mul
      (((hx 5).add (hx 6)).add (hx 7))).add continuousOn_const)).sub
      ((hl 5).mul continuousOn_const)
  · simp only [Fin.reduceFinMk, adjointField_apply_5]
    exact (((continuousOn_const.sub (((hl 4).mul continuousOn_const).mul
      (continuousOn_const.sub h4K))).add
      (((((hl 5).sub (hl 6)).mul continuousOn_const).mul continuousOn_const).mul h1N)).add
      ((hl 5).mul (continuousOn_const.add hu₂)))
  · simp only [Fin.reduceFinMk, adjointField_apply_6]
    exact (((continuousOn_const.sub (((hl 4).mul continuousOn_const).mul
      (continuousOn_const.sub h4K))).add
      ((hl 6).mul (continuousOn_const.add hu₂))).sub ((hl 7).mul continuousOn_const))
  · simp only [Fin.reduceFinMk, adjointField_apply_7]
    exact (((continuousOn_const.add
      (((((((hl 0).sub (hl 1)).mul (continuousOn_const.sub hu₁)).mul
        continuousOn_const).mul continuousOn_const).mul continuousOn_const).mul h0N)).sub
      (((hl 4).mul continuousOn_const).mul (continuousOn_const.sub h4K))).add
      ((hl 7).mul (continuousOn_const.add hu₂)))

/-- Joint continuity of the personal-protection feedback law `optimalControl₁` on
`{x | totalWomen x ≠ 0} ×ˢ Set.univ`. -/
theorem continuousOn_optimalControl₁ (r : ZikaRates) (w₃ uMax : ℝ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦
        optimalControl₁ r w₃ uMax p.1 p.2)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) := by
  have hx : ∀ i : Fin 8, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦ p.1 i)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    fun i ↦ ((EuclideanSpace.proj i).continuous.comp continuous_fst).continuousOn
  have hl : ∀ i : Fin 8, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦ p.2 i)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    fun i ↦ ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
  have hN : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦ totalWomen p.1)
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    (continuous_totalWomen.comp continuous_fst).continuousOn
  have h7N := (hx 7).div hN (fun _ hp ↦ hp.1)
  simp only [optimalControl₁_apply]
  have hq : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦
        (p.2 1 - p.2 0) * r.φ * r.B * r.βmh * (p.1 7 / totalWomen p.1) * p.1 0 / (2 * w₃))
      ({x | totalWomen x ≠ 0} ×ˢ Set.univ) :=
    (((((((hl 1).sub (hl 0)).mul continuousOn_const).mul continuousOn_const).mul
      continuousOn_const).mul h7N).mul (hx 0)).div_const (2 * w₃)
  exact ((continuous_id.max continuous_const).min continuous_const).comp_continuousOn hq

/-- Global joint continuity of the insecticide-spraying feedback law `optimalControl₂`. -/
theorem continuous_optimalControl₂ (w₄ uMax : ℝ) :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦
        optimalControl₂ w₄ uMax p.1 p.2) := by
  have hx : ∀ i : Fin 8, Continuous
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦ p.1 i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous.comp continuous_fst
  have hl : ∀ i : Fin 8, Continuous
      (fun p : EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin 8) ↦ p.2 i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous.comp continuous_snd
  simp only [optimalControl₂_apply]
  exact ((((((hl 5).mul (hx 5)).add ((hl 6).mul (hx 6))).add
    ((hl 7).mul (hx 7))).div_const (2 * w₄)).max continuous_const).min continuous_const

end Papers.arxiv_2411_05843

end
