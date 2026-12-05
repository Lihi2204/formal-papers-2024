module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v1), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Scalar 1D Integrability Model and Conserved Currents

Formalization of the one-scalar effective 1D model (`f(φ) = 2 exp(2 φ)`), its `(A, B, C)` map,
Legendre transform and Hamilton's equations via `TauCeti`, conserved currents `J` and `Π`,
`h₀ = 0` Liouville integrability (`{P_C, Π_integrand} = 0` and linear independence), and
non-commutativity `{J_asymp, Π_reg} ≠ 0` on the `Q₀ = h₁ = 0` sector, under standard Lean
axioms.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v1`):
  Section `\ref{sec:onescalarfield}`.
-/

public section

namespace Papers.arxiv_2404_18247

open InnerProductSpace Matrix TauCeti
open scoped Real

/-! ### 0. Configuration, Diagonal 3-DOF, and Block-Diagonal Helpers -/

section ConfigHelpers

/-- Construct a `Config3` point from three real coordinates. -/
noncomputable def mkConfig3 (x₀ x₁ x₂ : ℝ) : Config3 := WithLp.toLp 2 ![x₀, x₁, x₂]
theorem mkConfig3_def (x₀ x₁ x₂ : ℝ) :
    mkConfig3 x₀ x₁ x₂ = WithLp.toLp 2 ![x₀, x₁, x₂] := by rfl
@[simp] theorem mkConfig3_zero (x₀ x₁ x₂ : ℝ) : mkConfig3 x₀ x₁ x₂ 0 = x₀ := by rfl
@[simp] theorem mkConfig3_one (x₀ x₁ x₂ : ℝ) : mkConfig3 x₀ x₁ x₂ 1 = x₁ := by rfl
@[simp] theorem mkConfig3_two (x₀ x₁ x₂ : ℝ) : mkConfig3 x₀ x₁ x₂ 2 = x₂ := by rfl

private theorem cfg3_ext {a b : Config3} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) (h₂ : a 2 = b 2) :
    a = b := by ext i; fin_cases i <;> assumption
private theorem neg_mkConfig3 (a b c : ℝ) :
    -mkConfig3 a b c = mkConfig3 (-a) (-b) (-c) := cfg3_ext (by rfl) (by rfl) (by rfl)
private theorem inner_eq_sum (u v : Config3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring
private noncomputable def coordProj (i : Fin 3) : Config3 →L[ℝ] ℝ := EuclideanSpace.proj i
private theorem coordProj_apply (i : Fin 3) (v : Config3) : coordProj i v = v i := by rfl
private theorem hfd_coord (i : Fin 3) (x : Config3) :
    HasFDerivAt (fun v : Config3 ↦ v i) (coordProj i) x := (coordProj i).hasFDerivAt
private theorem hfd_fst (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.1 i)
      ((coordProj i).comp (.fst ℝ Config3 Config3)) z :=
  ((coordProj i).comp (.fst ℝ Config3 Config3)).hasFDerivAt
private theorem hfd_snd (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.2 i)
      ((coordProj i).comp (.snd ℝ Config3 Config3)) z :=
  ((coordProj i).comp (.snd ℝ Config3 Config3)).hasFDerivAt
private theorem clm_eq_innerSL {D : Config3 →L[ℝ] ℝ} {a₀ a₁ a₂ : ℝ}
    (h : ∀ v : Config3, D v = a₀ * v 0 + a₁ * v 1 + a₂ * v 2) :
    D = innerSL ℝ (mkConfig3 a₀ a₁ a₂) :=
  ContinuousLinearMap.ext fun v ↦ by rw [h v, innerSL_apply_apply, inner_eq_sum]; simp
private theorem clm_pair_eq_coprod {D : Config3 × Config3 →L[ℝ] ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h : ∀ p q : Config3,
      D (p, q) = a₀ * p 0 + a₁ * p 1 + a₂ * p 2 + (b₀ * q 0 + b₁ * q 1 + b₂ * q 2)) :
    D = (innerSL ℝ (mkConfig3 a₀ a₁ a₂)).coprod (innerSL ℝ (mkConfig3 b₀ b₁ b₂)) :=
  ContinuousLinearMap.ext fun ⟨p, q⟩ ↦ by
    rw [h p q, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_eq_sum, inner_eq_sum]; simp
private theorem toDual_eq_innerSL (p : Config3) :
    (toDual ℝ Config3 p : StrongDual ℝ Config3) = innerSL ℝ p := by
  ext δ; simp [toDual_apply_apply, innerSL_apply_apply]
private noncomputable def basis3 : Fin 3 → Config3
  | 0 => mkConfig3 1 0 0 | 1 => mkConfig3 0 1 0 | 2 => mkConfig3 0 0 1
private theorem inner_basis3 (v : Config3) (i : Fin 3) : ⟪v, basis3 i⟫_ℝ = v i := by
  fin_cases i <;> simp [inner_eq_sum, basis3]
private theorem inner_basis3_left (i : Fin 3) (v : Config3) : ⟪basis3 i, v⟫_ℝ = v i := by
  rw [real_inner_comm, inner_basis3]
private theorem hfd_snd_proj (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.2 i)
      ((innerSL ℝ (0 : Config3)).coprod (innerSL ℝ (basis3 i))) z :=
  (hfd_snd i z).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, q⟩ ↦ by
    fin_cases i <;> simp [coordProj_apply, innerSL_apply_apply, inner_eq_sum, basis3])
private theorem hfd_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {Df Dg : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f Df x)
    (hg : HasFDerivAt g Dg x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • Df - (f x / (g x) ^ 2) • Dg) x := by
  rw [show (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ from funext fun y ↦ div_eq_mul_inv _ _]
  refine (hf.mul ((hasFDerivAt_inv hx).comp x hg)).congr_fderiv ?_
  ext δ; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
private theorem hasDerivAt_mkConfig3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ r : ℝ}
    (h₀ : HasDerivAt f₀ d₀ r) (h₁ : HasDerivAt f₁ d₁ r) (h₂ : HasDerivAt f₂ d₂ r) :
    HasDerivAt (fun s ↦ mkConfig3 (f₀ s) (f₁ s) (f₂ s)) (mkConfig3 d₀ d₁ d₂) r := by
  rw [show (fun s ↦ mkConfig3 (f₀ s) (f₁ s) (f₂ s)) = fun s ↦
      f₀ s • basis3 0 + f₁ s • basis3 1 + f₂ s • basis3 2
    from funext fun _ ↦ cfg3_ext (by simp [basis3]) (by simp [basis3]) (by simp [basis3]),
    show mkConfig3 d₀ d₁ d₂ = d₀ • basis3 0 + d₁ • basis3 1 + d₂ • basis3 2
    from cfg3_ext (by simp [basis3]) (by simp [basis3]) (by simp [basis3])]
  exact ((h₀.smul_const _).fun_add (h₁.smul_const _)).fun_add (h₂.smul_const _)
private theorem cont_fst {γ : ℝ → Config3 × Config3} {U : Set ℝ}
    (hγ : ContinuousOn γ U) (i : Fin 3) : ContinuousOn (fun s ↦ (γ s).1 i) U :=
  (coordProj i).continuous.comp_continuousOn (continuous_fst.comp_continuousOn hγ)
private theorem hasDerivAt_const_on_convex {f : ℝ → ℝ} {U : Set ℝ} (hconv : Convex ℝ U)
    (hf : ∀ t ∈ U, HasDerivAt f 0 t) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ U) (ht₁ : t₁ ∈ U) : f t₁ = f t₀ := by
  have hfd : ∀ t ∈ U, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) U t := fun t ht ↦ by
    rw [show (0 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 0 from by ext; simp]
    exact (hf t ht).hasFDerivAt.hasFDerivWithinAt
  have hle := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := (0 : ℝ)) hfd
    (fun _ _ ↦ by simp) ht₀ ht₁
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
private theorem hasDerivAt_sub_mul_integral (F : Config3 × Config3 → ℝ) (g : ℝ → ℝ)
    (γ : ℝ → Config3 × Config3) {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hg : ContinuousOn g U) {R₀ r : ℝ} (hR₀ : R₀ ∈ U) (hr : r ∈ U) (c : ℝ)
    (hF : ∀ t ∈ U, HasDerivAt (fun s ↦ F (γ s)) (c * g t) t) :
    HasDerivAt (fun s ↦ F (γ s) - c * ∫ u in R₀..s, g u) 0 r ∧
      F (γ r) - c * ∫ u in R₀..r, g u = F (γ R₀) := by
  have hd t (ht : t ∈ U) : HasDerivAt (fun s ↦ F (γ s) - c * ∫ u in R₀..s, g u) 0 t :=
    ((hF t ht).fun_sub ((intervalIntegral.integral_hasDerivAt_right
      (hg.mono (hconv.ordConnected.uIcc_subset hR₀ ht)).intervalIntegrable
      (hg.stronglyMeasurableAtFilter hU t ht)
      (hg.continuousAt (hU.mem_nhds ht))).const_mul c)).congr_deriv (sub_self _)
  exact ⟨hd r hr, by
    rw [hasDerivAt_const_on_convex hconv hd hR₀ hr, intervalIntegral.integral_same,
      mul_zero, sub_zero]⟩
private theorem hasDerivAt_comp_ham {F H : Config3 × Config3 → ℝ}
    {DF : Config3 × Config3 →L[ℝ] ℝ} {γ : ℝ → Config3 × Config3} {r d : ℝ}
    (hF : HasFDerivAt F DF (γ r)) (hγ : HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField H (γ r)) r)
    (hd : (stdSymplecticForm (V := Config3)).poissonBracket F H (γ r) = d) :
    HasDerivAt (fun s ↦ F (γ s)) d r :=
  (hF.comp_hasDerivAt r hγ).congr_deriv <| by
    rw [← hF.fderiv, ← SymplecticForm.poissonBracket_eq_fderiv, hd]
private theorem poissonBracket_momCoord_const_dir (i : Fin 3) (G : Config3 × Config3 → ℝ)
    (z : Config3 × Config3) (hG : ∀ t : ℝ, G (z + t • (basis3 i, 0)) = G z) :
    (stdSymplecticForm (V := Config3)).poissonBracket (fun w ↦ w.2 i) G z = 0 := by
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv,
    stdSymplecticForm_hamiltonianVectorField (hfd_snd_proj i z)]
  have hzero : fderiv ℝ G z (basis3 i, (0 : Config3)) = 0 := by
    by_cases hd : DifferentiableAt ℝ G z
    · have hline : HasDerivAt (fun t : ℝ ↦ z + t • (basis3 i, (0 : Config3)))
          (basis3 i, (0 : Config3)) 0 :=
        ((hasDerivAt_const (0 : ℝ) z).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (basis3 i, (0 : Config3)))).congr_deriv
          (by simp)
      have hdf : HasFDerivAt G (fderiv ℝ G z)
          (z + (0 : ℝ) • (basis3 i, (0 : Config3))) := by
        simpa only [zero_smul, add_zero] using hd.hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ G (z + t • (basis3 i, (0 : Config3))))
          (fderiv ℝ G z (basis3 i, (0 : Config3))) 0 :=
        hdf.comp_hasDerivAt 0 hline
      have h2 : HasDerivAt (fun t : ℝ ↦ G (z + t • (basis3 i, (0 : Config3)))) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (G z)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hG)
      exact h1.unique h2
    · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]
  rw [neg_zero, hzero, neg_zero]

end ConfigHelpers

/-! ### 1. One-Scalar Coordinate Transformation -/

section CoordinateTransform

/-- Scalar-gauge coupling `f(φ) = 2 * exp(2 * φ)` of the one-scalar model. -/
noncomputable def oneScalarCoupling (φ : ℝ) : ℝ := 2 * Real.exp (2 * φ)
theorem oneScalarCoupling_def (φ : ℝ) : oneScalarCoupling φ = 2 * Real.exp (2 * φ) := by rfl
/-- Scalar potential `V(φ) = -(h₀ * h₁ + (1/2) * (h₀ * exp φ + h₁ * exp(-φ))²)`. -/
noncomputable def oneScalarPotential (h₀ h₁ φ : ℝ) : ℝ :=
  -(h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp φ + h₁ * Real.exp (-φ)) ^ 2)
theorem oneScalarPotential_def (h₀ h₁ φ : ℝ) : oneScalarPotential h₀ h₁ φ =
    -(h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp φ + h₁ * Real.exp (-φ)) ^ 2) := by rfl
/-- Electric-magnetic potential `V_EM(φ) = (1/4) * f(φ) * Q₀²`. -/
noncomputable def oneScalarVEM (Q₀ φ : ℝ) : ℝ := (1 / 4 : ℝ) * oneScalarCoupling φ * Q₀ ^ 2
theorem oneScalarVEM_def (Q₀ φ : ℝ) :
    oneScalarVEM Q₀ φ = (1 / 4 : ℝ) * oneScalarCoupling φ * Q₀ ^ 2 := by rfl
/-- Effective 1D action density in `(U, φ, ψ)` variables before `dR = exp(-2ψ) dr` rescaling. -/
noncomputable def oneScalarEqonefLagrangian (Q₀ h₀ h₁ : ℝ) (x : Config3 × Config3) : ℝ :=
  Real.exp (2 * x.1 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 - (x.2 2) ^ 2 +
    (1 / 2 : ℝ) * Real.exp (2 * x.1 0 + 2 * x.1 1 - 4 * x.1 2) * Q₀ ^ 2 +
    Real.exp (-2 * x.1 0) * oneScalarPotential h₀ h₁ (x.1 1))
theorem oneScalarEqonefLagrangian_def (Q₀ h₀ h₁ : ℝ) (x : Config3 × Config3) :
    oneScalarEqonefLagrangian Q₀ h₀ h₁ x = Real.exp (2 * x.1 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 -
      (x.2 2) ^ 2 + (1 / 2 : ℝ) * Real.exp (2 * x.1 0 + 2 * x.1 1 - 4 * x.1 2) * Q₀ ^ 2 +
      Real.exp (-2 * x.1 0) * oneScalarPotential h₀ h₁ (x.1 1)) := by rfl
/-- Transformation from `(U, φ, ψ)` to `(A, B, C) = (exp(U+φ+ψ), exp(-U-φ+ψ), -U+φ+ψ)`. -/
noncomputable def oneScalarToABC (q : Config3) : Config3 :=
  mkConfig3 (Real.exp (q 0 + q 1 + q 2)) (Real.exp (-q 0 - q 1 + q 2)) (-q 0 + q 1 + q 2)
theorem oneScalarToABC_def (q : Config3) : oneScalarToABC q =
    mkConfig3 (Real.exp (q 0 + q 1 + q 2)) (Real.exp (-q 0 - q 1 + q 2))
      (-q 0 + q 1 + q 2) := by rfl
@[simp] theorem oneScalarToABC_zero (q : Config3) :
    oneScalarToABC q 0 = Real.exp (q 0 + q 1 + q 2) := by rfl
@[simp] theorem oneScalarToABC_one (q : Config3) :
    oneScalarToABC q 1 = Real.exp (-q 0 - q 1 + q 2) := by rfl
@[simp] theorem oneScalarToABC_two (q : Config3) : oneScalarToABC q 2 = -q 0 + q 1 + q 2 := by rfl
/-- Induced velocity pushforward of `oneScalarToABC` along `(q, v)`. -/
noncomputable def oneScalarToABCVelocity (q v : Config3) : Config3 :=
  mkConfig3 (Real.exp (q 0 + q 1 + q 2) * (v 0 + v 1 + v 2))
    (Real.exp (-q 0 - q 1 + q 2) * (-v 0 - v 1 + v 2)) (-v 0 + v 1 + v 2)
theorem oneScalarToABCVelocity_def (q v : Config3) : oneScalarToABCVelocity q v =
    mkConfig3 (Real.exp (q 0 + q 1 + q 2) * (v 0 + v 1 + v 2))
      (Real.exp (-q 0 - q 1 + q 2) * (-v 0 - v 1 + v 2)) (-v 0 + v 1 + v 2) := by rfl
@[simp] theorem oneScalarToABCVelocity_zero (q v : Config3) :
    oneScalarToABCVelocity q v 0 = Real.exp (q 0 + q 1 + q 2) * (v 0 + v 1 + v 2) := by rfl
@[simp] theorem oneScalarToABCVelocity_one (q v : Config3) :
    oneScalarToABCVelocity q v 1 = Real.exp (-q 0 - q 1 + q 2) * (-v 0 - v 1 + v 2) := by rfl
@[simp] theorem oneScalarToABCVelocity_two (q v : Config3) :
    oneScalarToABCVelocity q v 2 = -v 0 + v 1 + v 2 := by rfl
/-- Derivative of a curve `(U, φ, ψ) ↦ (A, B, C)` under `oneScalarToABC`. -/
theorem hasDerivAt_oneScalarToABC {q : ℝ → Config3} {v : Config3} {r : ℝ}
    (hq : HasDerivAt q v r) :
    HasDerivAt (fun s ↦ oneScalarToABC (q s)) (oneScalarToABCVelocity (q r) v) r := by
  have hc (i : Fin 3) := (hfd_coord i (q r)).comp_hasDerivAt r hq
  simpa only [← oneScalarToABC_def, ← oneScalarToABCVelocity_def, Function.comp_apply,
    coordProj_apply] using hasDerivAt_mkConfig3 (((hc 0).fun_add (hc 1)).fun_add (hc 2)).exp
      (((hc 0).fun_neg.fun_sub (hc 1)).fun_add (hc 2)).exp
      (((hc 0).fun_neg.fun_add (hc 1)).fun_add (hc 2))
/-- Coordinate equivalence between `oneScalarLagrangian` and `oneScalarEqonefLagrangian`. -/
theorem oneScalarLagrangian_comp_oneScalarToABC (Q₀ h₀ h₁ : ℝ) (q v : Config3) :
    oneScalarLagrangian Q₀ h₀ h₁ (oneScalarToABC q, oneScalarToABCVelocity q v) =
      oneScalarEqonefLagrangian Q₀ h₀ h₁ (q, v) := by
  rw [oneScalarLagrangian_def, oneScalarEqonefLagrangian_def, oneScalarPotential_def]
  simp only [oneScalarToABC_zero, oneScalarToABC_one, oneScalarToABC_two,
    oneScalarToABCVelocity_zero, oneScalarToABCVelocity_one, oneScalarToABCVelocity_two]
  set U := q 0; set φ := q 1; set ψ := q 2
  have hAB : Real.exp (U + φ + ψ) * Real.exp (-U - φ + ψ) = Real.exp (2 * ψ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hQ : (1 / 2 : ℝ) * Q₀ ^ 2 / Real.exp (-U - φ + ψ) ^ 2 =
      (1 / 2 : ℝ) * Q₀ ^ 2 * Real.exp (2 * ψ) * Real.exp (2 * U + 2 * φ - 4 * ψ) := by
    rw [div_eq_iff (pow_ne_zero 2 (Real.exp_ne_zero _))]
    have hz : Real.exp (2 * ψ) * Real.exp (2 * U + 2 * φ - 4 * ψ) *
        Real.exp (-U - φ + ψ) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      convert Real.exp_zero using 2; ring
    linear_combination -((1 / 2 : ℝ) * Q₀ ^ 2) * hz
  have hBeC : Real.exp (-U - φ + ψ) * Real.exp (-U + φ + ψ) =
      Real.exp (2 * ψ) * Real.exp (-2 * U) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2C : Real.exp (2 * (-U + φ + ψ)) =
      Real.exp (2 * ψ) * (Real.exp (-2 * U) * Real.exp φ ^ 2) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hB2 : Real.exp (-U - φ + ψ) ^ 2 =
      Real.exp (2 * ψ) * (Real.exp (-2 * U) * Real.exp (-φ) ^ 2) := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h1 : Real.exp φ * Real.exp (-φ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hQ, mul_assoc (2 * h₀ * h₁), hBeC, he2C, hB2]
  linear_combination (-(1 / 2 : ℝ) * (v 0 + v 1 + v 2) * (-v 0 - v 1 + v 2) -
    (1 / 2 : ℝ) * ((v 0 + v 1 + v 2) + (-v 0 - v 1 + v 2)) * (-v 0 + v 1 + v 2) +
    (1 / 2 : ℝ) * (-v 0 + v 1 + v 2) ^ 2) * hAB +
    (h₀ * h₁ * Real.exp (2 * ψ) * Real.exp (-2 * U)) * h1
/-- Equivalence between `oneScalarEqonefLagrangian` and `oneScalarRescaledLagrangian`. -/
theorem oneScalarEqonefLagrangian_eq_rescaled (Q₀ h₀ h₁ : ℝ) (q v : Config3) :
    oneScalarEqonefLagrangian Q₀ h₀ h₁ (q, v) = Real.exp (-2 * q 2) *
      oneScalarRescaledLagrangian Q₀ h₀ h₁ (q, Real.exp (2 * q 2) • v) := by
  rw [oneScalarEqonefLagrangian_def, oneScalarRescaledLagrangian_def, oneScalarPotential_def]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
  have h1 : Real.exp (-2 * q 2) * (Real.exp (2 * q 2)) ^ 2 = Real.exp (2 * q 2) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (2 * q 2) * Real.exp (2 * q 0 + 2 * q 1 - 4 * q 2) =
      Real.exp (-2 * q 2) * Real.exp (2 * q 0 + 2 * q 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (2 * q 2) * Real.exp (-2 * q 0) =
      Real.exp (-2 * q 2) * Real.exp (-2 * q 0 + 4 * q 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination -((v 0) ^ 2 + (v 1) ^ 2 - (v 2) ^ 2) * h1 + ((1 / 2 : ℝ) * Q₀ ^ 2) * h2 -
    (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (q 1) + h₁ * Real.exp (-(q 1))) ^ 2) * h3
/-- Rescaled `R`-coordinate link between `oneScalarRescaledLagrangian` and
`oneScalarLagrangian`. -/
theorem oneScalarRescaledLagrangian_eq_oneScalarLagrangian (Q₀ h₀ h₁ : ℝ) (q w : Config3) :
    oneScalarRescaledLagrangian Q₀ h₀ h₁ (q, w) = Real.exp (2 * q 2) *
      oneScalarLagrangian Q₀ h₀ h₁
        (oneScalarToABC q, Real.exp (-2 * q 2) • oneScalarToABCVelocity q w) := by
  have hpush : Real.exp (-2 * q 2) • oneScalarToABCVelocity q w =
      oneScalarToABCVelocity q (Real.exp (-2 * q 2) • w) := by
    apply cfg3_ext <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hpush, oneScalarLagrangian_comp_oneScalarToABC, oneScalarEqonefLagrangian_eq_rescaled,
    smul_smul, ← Real.exp_add, show 2 * q 2 + -2 * q 2 = 0 by ring, Real.exp_zero, one_smul,
    ← mul_assoc, ← Real.exp_add, show 2 * q 2 + -2 * q 2 = 0 by ring, Real.exp_zero, one_mul]

end CoordinateTransform

/-! ### 2. Legendre Transform and Hamilton's Equations -/

section LegendreAndHamilton

/-- Canonical momenta `(P_A, P_B, P_C)` of `oneScalarLagrangian` at `(q, v)`. -/
noncomputable def oneScalarMomentum (q v : Config3) : Config3 :=
  mkConfig3 (-(v 1 + q 1 * v 2) / 2) (-(v 0 + q 0 * v 2) / 2)
    (-(v 0 * q 1 + q 0 * v 1) / 2 + q 0 * q 1 * v 2)
theorem oneScalarMomentum_def (q v : Config3) : oneScalarMomentum q v =
    mkConfig3 (-(v 1 + q 1 * v 2) / 2) (-(v 0 + q 0 * v 2) / 2)
      (-(v 0 * q 1 + q 0 * v 1) / 2 + q 0 * q 1 * v 2) := by rfl
@[simp] theorem oneScalarMomentum_zero (q v : Config3) :
    oneScalarMomentum q v 0 = -(v 1 + q 1 * v 2) / 2 := by rfl
@[simp] theorem oneScalarMomentum_one (q v : Config3) :
    oneScalarMomentum q v 1 = -(v 0 + q 0 * v 2) / 2 := by rfl
@[simp] theorem oneScalarMomentum_two (q v : Config3) :
    oneScalarMomentum q v 2 = -(v 0 * q 1 + q 0 * v 1) / 2 + q 0 * q 1 * v 2 := by rfl
/-- Velocity inverse map `(q, p) ↦ v` solving `P = ∂_v L(q, v)` for `A ≠ 0` and `B ≠ 0`. -/
noncomputable def oneScalarVelocity (z : Config3 × Config3) : Config3 :=
  mkConfig3 (-(3 / 2 : ℝ) * z.2 1 + (z.1 0 * z.2 0 - z.2 2) / (2 * z.1 1))
    (-(3 / 2 : ℝ) * z.2 0 + (z.1 1 * z.2 1 - z.2 2) / (2 * z.1 0))
    ((z.2 2 - z.1 0 * z.2 0 - z.1 1 * z.2 1) / (2 * z.1 0 * z.1 1))
theorem oneScalarVelocity_def (z : Config3 × Config3) : oneScalarVelocity z =
    mkConfig3 (-(3 / 2 : ℝ) * z.2 1 + (z.1 0 * z.2 0 - z.2 2) / (2 * z.1 1))
      (-(3 / 2 : ℝ) * z.2 0 + (z.1 1 * z.2 1 - z.2 2) / (2 * z.1 0))
      ((z.2 2 - z.1 0 * z.2 0 - z.1 1 * z.2 1) / (2 * z.1 0 * z.1 1)) := by rfl
@[simp] theorem oneScalarVelocity_zero (z : Config3 × Config3) :
    oneScalarVelocity z 0 = -(3 / 2 : ℝ) * z.2 1 + (z.1 0 * z.2 0 - z.2 2) / (2 * z.1 1) := by rfl
@[simp] theorem oneScalarVelocity_one (z : Config3 × Config3) :
    oneScalarVelocity z 1 = -(3 / 2 : ℝ) * z.2 0 + (z.1 1 * z.2 1 - z.2 2) / (2 * z.1 0) := by rfl
@[simp] theorem oneScalarVelocity_two (z : Config3 × Config3) :
    oneScalarVelocity z 2 =
      (z.2 2 - z.1 0 * z.2 0 - z.1 1 * z.2 1) / (2 * z.1 0 * z.1 1) := by rfl
/-- Fibre derivative `∂_v L(q, v)` of `oneScalarLagrangian`. -/
theorem hasFDerivAt_oneScalarLagrangian_snd (Q₀ h₀ h₁ : ℝ) (q v : Config3) :
    HasFDerivAt (fun u ↦ oneScalarLagrangian Q₀ h₀ h₁ (q, u))
      (innerSL ℝ (oneScalarMomentum q v)) v := by
  have h0 := hfd_coord 0 v; have h1 := hfd_coord 1 v; have h2 := hfd_coord 2 v
  have hc := hasFDerivAt_const (𝕜 := ℝ) ((1 / 2 : ℝ) * Q₀ ^ 2 / (q 1) ^ 2 -
    (2 * h₀ * h₁ * q 1 * Real.exp (q 2) + (1 / 2 : ℝ) * h₀ ^ 2 * Real.exp (2 * q 2) +
      (1 / 2 : ℝ) * h₁ ^ 2 * (q 1) ^ 2)) v
  rw [show (fun u ↦ oneScalarLagrangian Q₀ h₀ h₁ (q, u)) = fun u ↦
      -(1 / 2 : ℝ) * u 0 * u 1 - (1 / 2 : ℝ) * (u 0 * q 1 + q 0 * u 1) * u 2 +
        (1 / 2 : ℝ) * q 0 * q 1 * (u 2) ^ 2 + ((1 / 2 : ℝ) * Q₀ ^ 2 / (q 1) ^ 2 -
          (2 * h₀ * h₁ * q 1 * Real.exp (q 2) + (1 / 2 : ℝ) * h₀ ^ 2 * Real.exp (2 * q 2) +
            (1 / 2 : ℝ) * h₁ ^ 2 * (q 1) ^ 2))
    from funext fun u ↦ by rw [oneScalarLagrangian_def]; ring]
  refine (((((h0.const_mul (-(1 / 2 : ℝ))).mul h1).sub ((((h0.mul_const (q 1)).add
    (h1.const_mul (q 0))).const_mul (1 / 2 : ℝ)).mul h2)).add
      ((h2.pow 2).const_mul ((1 / 2 : ℝ) * q 0 * q 1))).add hc).congr_fderiv ?_
  rw [oneScalarMomentum_def]; exact clm_eq_innerSL fun δ ↦ by simp [coordProj_apply]; ring
/-- `TauCeti.linearLegendreMap` computes the canonical momenta of `oneScalarLagrangian`. -/
theorem linearLegendreMap_oneScalarLagrangian (Q₀ h₀ h₁ : ℝ) (q v : Config3) :
    linearLegendreMap (oneScalarLagrangian Q₀ h₀ h₁) (q, v) =
      (q, toDual ℝ Config3 (oneScalarMomentum q v)) :=
  Prod.ext (linearLegendreMap_fst _ _) (by
    rw [linearLegendreMap_snd, (hasFDerivAt_oneScalarLagrangian_snd Q₀ h₀ h₁ q v).fderiv,
      toDual_eq_innerSL])
theorem oneScalarVelocity_oneScalarMomentum {q v : Config3} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    oneScalarVelocity (q, oneScalarMomentum q v) = v := by
  apply cfg3_ext <;> simp <;> field_simp [hq₀, hq₁] <;> ring
theorem oneScalarMomentum_oneScalarVelocity {q p : Config3} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    oneScalarMomentum q (oneScalarVelocity (q, p)) = p := by
  apply cfg3_ext <;> simp <;> field_simp [hq₀, hq₁] <;> ring
/-- Unique inversion of `linearLegendreMap` when `A ≠ 0` and `B ≠ 0`. -/
theorem linearLegendreMap_oneScalarLagrangian_eq_iff {Q₀ h₀ h₁ : ℝ} {q v p : Config3}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    linearLegendreMap (oneScalarLagrangian Q₀ h₀ h₁) (q, v) = (q, toDual ℝ Config3 p) ↔
      v = oneScalarVelocity (q, p) := by
  rw [linearLegendreMap_oneScalarLagrangian, Prod.mk.injEq, and_iff_right rfl,
    (toDual ℝ Config3).injective.eq_iff]
  exact ⟨fun h ↦ h ▸ (oneScalarVelocity_oneScalarMomentum hq₀ hq₁).symm,
    fun h ↦ h ▸ oneScalarMomentum_oneScalarVelocity hq₀ hq₁⟩
/-- `TauCeti.legendreHamiltonian` agrees with `oneScalarHamiltonian` on `A ≠ 0, B ≠ 0`. -/
theorem legendreHamiltonian_oneScalarLagrangian (Q₀ h₀ h₁ : ℝ) {z : Config3 × Config3}
    (hz₀ : z.1 0 ≠ 0) (hz₁ : z.1 1 ≠ 0) :
    legendreHamiltonian (oneScalarLagrangian Q₀ h₀ h₁)
        (fun w ↦ oneScalarVelocity (w.1, (toDual ℝ Config3).symm w.2))
        (z.1, toDual ℝ Config3 z.2) = oneScalarHamiltonian Q₀ h₀ h₁ z := by
  rw [legendreHamiltonian_apply, LinearIsometryEquiv.symm_apply_apply,
    toDual_apply_apply, inner_eq_sum, oneScalarLagrangian_def, oneScalarHamiltonian_def]
  simp only [oneScalarVelocity_zero, oneScalarVelocity_one, oneScalarVelocity_two]
  field_simp [hz₀, hz₁]; ring
/-- Time derivative of momenta `(P_A', P_B', P_C')` given by Hamilton's equations. -/
noncomputable def oneScalarMomentumDeriv (Q₀ h₀ h₁ : ℝ) (z : Config3 × Config3) : Config3 :=
  let v := oneScalarVelocity z
  mkConfig3 (-(v 1 * v 2 - z.1 1 * (v 2) ^ 2) / 2)
    (-(2 * h₀ * h₁ * Real.exp (z.1 2) + Q₀ ^ 2 / (z.1 1) ^ 3 + h₁ ^ 2 * z.1 1 +
      (v 0 * v 2 - z.1 0 * (v 2) ^ 2) / 2))
    (-(h₀ ^ 2 * Real.exp (2 * z.1 2) + 2 * h₀ * h₁ * z.1 1 * Real.exp (z.1 2)))
theorem oneScalarMomentumDeriv_def (Q₀ h₀ h₁ : ℝ) (z : Config3 × Config3) :
    oneScalarMomentumDeriv Q₀ h₀ h₁ z = let v := oneScalarVelocity z
      mkConfig3 (-(v 1 * v 2 - z.1 1 * (v 2) ^ 2) / 2)
        (-(2 * h₀ * h₁ * Real.exp (z.1 2) + Q₀ ^ 2 / (z.1 1) ^ 3 + h₁ ^ 2 * z.1 1 +
          (v 0 * v 2 - z.1 0 * (v 2) ^ 2) / 2)) (-(h₀ ^ 2 * Real.exp (2 * z.1 2) +
            2 * h₀ * h₁ * z.1 1 * Real.exp (z.1 2))) := by rfl
/-- Total Fréchet derivative of `oneScalarHamiltonian` on `A ≠ 0, B ≠ 0`. -/
theorem hasFDerivAt_oneScalarHamiltonian (Q₀ h₀ h₁ : ℝ) {z : Config3 × Config3}
    (hz₀ : z.1 0 ≠ 0) (hz₁ : z.1 1 ≠ 0) :
    HasFDerivAt (oneScalarHamiltonian Q₀ h₀ h₁)
      ((innerSL ℝ (-oneScalarMomentumDeriv Q₀ h₀ h₁ z)).coprod
        (innerSL ℝ (oneScalarVelocity z))) z := by
  have q0 := hfd_fst 0 z; have q1 := hfd_fst 1 z; have q2 := hfd_fst 2 z
  have p0 := hfd_snd 0 z; have p1 := hfd_snd 1 z; have p2 := hfd_snd 2 z
  have hK := ((p0.const_mul (-(3 / 2 : ℝ))).mul p1).add (hfd_div
    ((((q0.mul p0).mul ((q0.mul p0).sub (p2.const_mul 2))).add
      ((q1.mul p1).mul ((q1.mul p1).sub (p2.const_mul 2)))).add (p2.pow 2))
    ((q0.const_mul 4).mul q1) (mul_ne_zero (mul_ne_zero (by norm_num) hz₀) hz₁))
  have hP := (hfd_div (hasFDerivAt_const (Q₀ ^ 2) z) (q1.pow 2)
    (pow_ne_zero 2 hz₁) |>.const_mul (-(1 / 2 : ℝ))).add
      (((q1.const_mul (2 * h₀ * h₁)).mul q2.exp).add
        (((q2.const_mul 2).exp.const_mul ((1 / 2 : ℝ) * h₀ ^ 2)).add
          ((q1.pow 2).const_mul ((1 / 2 : ℝ) * h₁ ^ 2))))
  rw [oneScalarMomentumDeriv_def]; dsimp only; rw [neg_mkConfig3, oneScalarVelocity_def]
  refine ((hK.add hP).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
    simp only [oneScalarHamiltonian_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring)).congr_fderiv (clm_pair_eq_coprod fun δq δp ↦ by
      simp only [coordProj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, zero_apply, smul_eq_mul, mkConfig3_zero,
        mkConfig3_one, mkConfig3_two]
      field_simp [hz₀, hz₁]; ring)
/-- Hamiltonian vector field of `oneScalarHamiltonian` via `TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_oneScalarHamiltonian (Q₀ h₀ h₁ : ℝ) {z : Config3 × Config3}
    (hz₀ : z.1 0 ≠ 0) (hz₁ : z.1 1 ≠ 0) :
    (stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarHamiltonian Q₀ h₀ h₁) z =
      (oneScalarVelocity z, oneScalarMomentumDeriv Q₀ h₀ h₁ z) := by
  simpa only [neg_neg] using stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_oneScalarHamiltonian Q₀ h₀ h₁ hz₀ hz₁)
/-- Hamilton's equations in component form along a Hamiltonian trajectory. -/
theorem oneScalarHamiltonEqs_of_hasDerivAt (Q₀ h₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {r : ℝ}
    (hγ : HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarHamiltonian Q₀ h₀ h₁) (γ r)) r) (hA : (γ r).1 0 ≠ 0) (hB : (γ r).1 1 ≠ 0) :
    HasDerivAt (fun s ↦ (γ s).1) (oneScalarVelocity (γ r)) r ∧
      HasDerivAt (fun s ↦ (γ s).2) (oneScalarMomentumDeriv Q₀ h₀ h₁ (γ r)) r ∧
      (deriv (fun s ↦ (γ s).2 0) r + (oneScalarVelocity (γ r) 1 * oneScalarVelocity (γ r) 2 -
        (γ r).1 1 * (oneScalarVelocity (γ r) 2) ^ 2) / 2 = 0) ∧
      (deriv (fun s ↦ (γ s).2 1) r + 2 * h₀ * h₁ * Real.exp ((γ r).1 2) +
        Q₀ ^ 2 / ((γ r).1 1) ^ 3 + h₁ ^ 2 * (γ r).1 1 +
        (oneScalarVelocity (γ r) 0 * oneScalarVelocity (γ r) 2 -
          (γ r).1 0 * (oneScalarVelocity (γ r) 2) ^ 2) / 2 = 0) ∧
      (deriv (fun s ↦ (γ s).2 2) r + h₀ ^ 2 * Real.exp (2 * (γ r).1 2) +
        2 * h₀ * h₁ * (γ r).1 1 * Real.exp ((γ r).1 2) = 0) := by
  rw [hamiltonianVectorField_oneScalarHamiltonian Q₀ h₀ h₁ hA hB] at hγ
  have hd (i : Fin 3) :
      deriv (fun s ↦ (γ s).2 i) r = oneScalarMomentumDeriv Q₀ h₀ h₁ (γ r) i := by
    simpa only [Function.comp_def, coordProj_apply] using
      ((hfd_coord i (γ r).2).comp_hasDerivAt r hγ.snd).deriv
  refine ⟨hγ.fst, hγ.snd, ?_, ?_, ?_⟩ <;>
    simp only [hd, oneScalarMomentumDeriv_def, mkConfig3_zero, mkConfig3_one, mkConfig3_two] <;>
    ring
/-- Conservation of `oneScalarHamiltonian` along trajectories of its Hamiltonian vector field. -/
theorem hasDerivAt_oneScalarHamiltonian (Q₀ h₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {r : ℝ}
    (hγ : HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarHamiltonian Q₀ h₀ h₁) (γ r)) r) (hA : (γ r).1 0 ≠ 0) (hB : (γ r).1 1 ≠ 0) :
    HasDerivAt (fun s ↦ oneScalarHamiltonian Q₀ h₀ h₁ (γ s)) 0 r :=
  hasDerivAt_comp_ham (hasFDerivAt_oneScalarHamiltonian Q₀ h₀ h₁ hA hB) hγ
    (SymplecticForm.poissonBracket_self _ _ _)

end LegendreAndHamilton

/-! ### 3. Conserved Currents `J`, `Π`, and `h₀ = 0` Liouville Integrability -/

section ConservedCurrents

/-- Velocity-momentum identity `(A B)' + A P_A + B P_B + P_C = 0` along the Legendre map. -/
theorem deriv_mul_add_momenta_eq_zero (q v : Config3) :
    (v 0 * q 1 + q 0 * v 1) + q 0 * oneScalarMomentum q v 0 +
      q 1 * oneScalarMomentum q v 1 + oneScalarMomentum q v 2 = 0 := by
  simp only [oneScalarMomentum_zero, oneScalarMomentum_one, oneScalarMomentum_two]; ring
private theorem hasFDerivAt_AB (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.1 0 * w.1 1)
      ((innerSL ℝ (mkConfig3 (z.1 1) (z.1 0) 0)).coprod (innerSL ℝ (0 : Config3))) z :=
  ((hfd_fst 0 z).mul (hfd_fst 1 z)).congr_fderiv
    (clm_pair_eq_coprod fun p _ ↦ by simp [coordProj_apply]; ring)
/-- Phase-space Poisson bracket `{A * B, H} = -(A P_A + B P_B + P_C)` on `A ≠ 0, B ≠ 0`. -/
theorem poissonBracket_AB_oneScalarHamiltonian (Q₀ h₀ h₁ : ℝ) {z : Config3 × Config3}
    (hz₀ : z.1 0 ≠ 0) (hz₁ : z.1 1 ≠ 0) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.1 0 * w.1 1) (oneScalarHamiltonian Q₀ h₀ h₁) z =
      -(z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.2 2) := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_AB z)
    (hasFDerivAt_oneScalarHamiltonian Q₀ h₀ h₁ hz₀ hz₁), inner_eq_sum, inner_eq_sum]
  simp only [oneScalarVelocity_zero, oneScalarVelocity_one, mkConfig3_zero, mkConfig3_one,
    mkConfig3_two, PiLp.zero_apply, zero_mul, add_zero, sub_zero]
  field_simp [hz₀, hz₁]; ring
/-- Conserved current `J(r) = A(r) B(r) + ∫ s in R₀..r, (A P_A + B P_B + P_C)`. -/
noncomputable def oneScalarCurrentJ (γ : ℝ → Config3 × Config3) (R₀ r : ℝ) : ℝ :=
  (γ r).1 0 * (γ r).1 1 +
    ∫ s in R₀..r, ((γ s).1 0 * (γ s).2 0 + (γ s).1 1 * (γ s).2 1 + (γ s).2 2)
theorem oneScalarCurrentJ_def (γ : ℝ → Config3 × Config3) (R₀ r : ℝ) :
    oneScalarCurrentJ γ R₀ r = (γ r).1 0 * (γ r).1 1 +
      ∫ s in R₀..r, ((γ s).1 0 * (γ s).2 0 + (γ s).1 1 * (γ s).2 1 + (γ s).2 2) := by rfl
/-- Local phase-space piece `Π_loc = P_C + A P_A - B P_B`. -/
noncomputable def oneScalarPiLoc (z : Config3 × Config3) : ℝ :=
  z.2 2 + z.1 0 * z.2 0 - z.1 1 * z.2 1
theorem oneScalarPiLoc_def (z : Config3 × Config3) :
    oneScalarPiLoc z = z.2 2 + z.1 0 * z.2 0 - z.1 1 * z.2 1 := by rfl
/-- Integrand `Q₀² / B² - (h₀² exp(2 C) - h₁² B²)` of the current `Π`. -/
noncomputable def oneScalarPiIntegrand (Q₀ h₀ h₁ : ℝ) (q : Config3) : ℝ :=
  Q₀ ^ 2 / (q 1) ^ 2 - (h₀ ^ 2 * Real.exp (2 * q 2) - h₁ ^ 2 * (q 1) ^ 2)
theorem oneScalarPiIntegrand_def (Q₀ h₀ h₁ : ℝ) (q : Config3) : oneScalarPiIntegrand Q₀ h₀ h₁ q =
    Q₀ ^ 2 / (q 1) ^ 2 - (h₀ ^ 2 * Real.exp (2 * q 2) - h₁ ^ 2 * (q 1) ^ 2) := by rfl
/-- Conserved current `Π(r) = Π_loc(r) - ∫ s in R₀..r, oneScalarPiIntegrand Q₀ h₀ h₁ (γ s).1`. -/
noncomputable def oneScalarCurrentPi (Q₀ h₀ h₁ : ℝ) (γ : ℝ → Config3 × Config3)
    (R₀ r : ℝ) : ℝ :=
  oneScalarPiLoc (γ r) - ∫ s in R₀..r, oneScalarPiIntegrand Q₀ h₀ h₁ (γ s).1
theorem oneScalarCurrentPi_def (Q₀ h₀ h₁ : ℝ) (γ : ℝ → Config3 × Config3) (R₀ r : ℝ) :
    oneScalarCurrentPi Q₀ h₀ h₁ γ R₀ r =
      oneScalarPiLoc (γ r) - ∫ s in R₀..r, oneScalarPiIntegrand Q₀ h₀ h₁ (γ s).1 := by rfl
private theorem hasFDerivAt_oneScalarPiLoc (z : Config3 × Config3) :
    HasFDerivAt oneScalarPiLoc ((innerSL ℝ (mkConfig3 (z.2 0) (-z.2 1) 0)).coprod
      (innerSL ℝ (mkConfig3 (z.1 0) (-z.1 1) 1))) z := by
  rw [show oneScalarPiLoc = fun w : Config3 × Config3 ↦ w.2 2 + w.1 0 * w.2 0 - w.1 1 * w.2 1
    from funext oneScalarPiLoc_def]
  exact (((hfd_snd 2 z).add ((hfd_fst 0 z).mul (hfd_snd 0 z))).sub
    ((hfd_fst 1 z).mul (hfd_snd 1 z))).congr_fderiv
    (clm_pair_eq_coprod fun p q ↦ by simp [coordProj_apply]; ring)
/-- Conservation of `J` (`HasDerivAt J 0 r`) and constancy `J(r) = A(R₀) B(R₀)`. -/
theorem hasDerivAt_oneScalarCurrentJ (Q₀ h₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hγ : ∀ s ∈ U, HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarHamiltonian Q₀ h₀ h₁) (γ s)) s)
    (hA : ∀ s ∈ U, (γ s).1 0 ≠ 0) (hB : ∀ s ∈ U, (γ s).1 1 ≠ 0)
    {R₀ r : ℝ} (hR₀ : R₀ ∈ U) (hr : r ∈ U) :
    HasDerivAt (oneScalarCurrentJ γ R₀) 0 r ∧
      oneScalarCurrentJ γ R₀ r = (γ R₀).1 0 * (γ R₀).1 1 := by
  have hc : ContinuousOn γ U := fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  have hsc (i : Fin 3) : ContinuousOn (fun s ↦ (γ s).2 i) U :=
    (coordProj i).continuous.comp_continuousOn (continuous_snd.comp_continuousOn hc)
  have hcg : ContinuousOn (fun s ↦
      (γ s).1 0 * (γ s).2 0 + (γ s).1 1 * (γ s).2 1 + (γ s).2 2) U :=
    (((cont_fst hc 0).mul (hsc 0)).add ((cont_fst hc 1).mul (hsc 1))).add (hsc 2)
  rw [show oneScalarCurrentJ γ R₀ = fun s ↦ (γ s).1 0 * (γ s).1 1 - (-1) *
    ∫ u in R₀..s, ((γ u).1 0 * (γ u).2 0 + (γ u).1 1 * (γ u).2 1 + (γ u).2 2)
    from funext fun s ↦ by rw [oneScalarCurrentJ_def]; ring]
  exact hasDerivAt_sub_mul_integral (fun w ↦ w.1 0 * w.1 1) _ γ hU hconv hcg hR₀ hr (-1)
    fun t ht ↦ (hasDerivAt_comp_ham (hasFDerivAt_AB (γ t)) (hγ t ht)
      (poissonBracket_AB_oneScalarHamiltonian Q₀ h₀ h₁ (hA t ht) (hB t ht))).congr_deriv (by ring)
/-- Derivative of `Π_loc` along Hamilton's equations equals `oneScalarPiIntegrand`. -/
theorem hasDerivAt_oneScalarPiLoc (Q₀ h₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {r : ℝ}
    (hγ : HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarHamiltonian Q₀ h₀ h₁) (γ r)) r) (hA : (γ r).1 0 ≠ 0) (hB : (γ r).1 1 ≠ 0) :
    HasDerivAt (fun s ↦ oneScalarPiLoc (γ s)) (oneScalarPiIntegrand Q₀ h₀ h₁ (γ r).1) r := by
  refine hasDerivAt_comp_ham (hasFDerivAt_oneScalarPiLoc (γ r)) hγ ?_
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_oneScalarPiLoc (γ r))
    (hasFDerivAt_oneScalarHamiltonian Q₀ h₀ h₁ hA hB),
    inner_eq_sum, inner_eq_sum, oneScalarPiIntegrand_def, oneScalarMomentumDeriv_def]
  simp only [PiLp.neg_apply, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
    oneScalarVelocity_zero, oneScalarVelocity_one, oneScalarVelocity_two]
  field_simp [hA, hB]; ring
/-- Conservation of `Π` (`HasDerivAt Π 0 r`) and constancy `Π(r) = Π_loc(R₀)`. -/
theorem hasDerivAt_oneScalarCurrentPi (Q₀ h₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hγ : ∀ s ∈ U, HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarHamiltonian Q₀ h₀ h₁) (γ s)) s)
    (hA : ∀ s ∈ U, (γ s).1 0 ≠ 0) (hB : ∀ s ∈ U, (γ s).1 1 ≠ 0)
    {R₀ r : ℝ} (hR₀ : R₀ ∈ U) (hr : r ∈ U) :
    HasDerivAt (oneScalarCurrentPi Q₀ h₀ h₁ γ R₀) 0 r ∧
      oneScalarCurrentPi Q₀ h₀ h₁ γ R₀ r = oneScalarPiLoc (γ R₀) := by
  have hc : ContinuousOn γ U := fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  have hcg : ContinuousOn (fun s ↦ oneScalarPiIntegrand Q₀ h₀ h₁ (γ s).1) U := by
    rw [show (fun s ↦ oneScalarPiIntegrand Q₀ h₀ h₁ (γ s).1) = fun s ↦ Q₀ ^ 2 / ((γ s).1 1) ^ 2 -
      (h₀ ^ 2 * Real.exp (2 * (γ s).1 2) - h₁ ^ 2 * ((γ s).1 1) ^ 2)
      from funext fun s ↦ oneScalarPiIntegrand_def Q₀ h₀ h₁ (γ s).1]
    exact (continuousOn_const.div ((cont_fst hc 1).pow 2)
        (fun s hs ↦ pow_ne_zero 2 (hB s hs))).sub
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((cont_fst hc 2).const_mul 2))).sub (continuousOn_const.mul ((cont_fst hc 1).pow 2)))
  rw [show oneScalarCurrentPi Q₀ h₀ h₁ γ R₀ = fun s ↦ oneScalarPiLoc (γ s) -
    1 * ∫ u in R₀..s, oneScalarPiIntegrand Q₀ h₀ h₁ (γ u).1
    from funext fun s ↦ by rw [oneScalarCurrentPi_def, one_mul]]
  exact hasDerivAt_sub_mul_integral oneScalarPiLoc
    (fun s ↦ oneScalarPiIntegrand Q₀ h₀ h₁ (γ s).1) γ hU hconv hcg hR₀ hr 1 fun t ht ↦
      (hasDerivAt_oneScalarPiLoc Q₀ h₀ h₁ (hγ t ht) (hA t ht) (hB t ht)).congr_deriv
        (one_mul _).symm
/-- Equivalence of `Π_loc` with the general scalar momentum `P_φ = 2 * exp(2 * ψ) * φ'`. -/
theorem oneScalarPiLoc_eq_scalarMomentum (q v : Config3) :
    oneScalarPiLoc (oneScalarToABC q, oneScalarMomentum (oneScalarToABC q)
        (oneScalarToABCVelocity q v)) = 2 * Real.exp (2 * q 2) * v 1 := by
  rw [oneScalarPiLoc_def]
  simp only [oneScalarToABC_zero, oneScalarToABC_one, oneScalarMomentum_zero,
    oneScalarMomentum_one, oneScalarMomentum_two, oneScalarToABCVelocity_zero,
    oneScalarToABCVelocity_one, oneScalarToABCVelocity_two]
  have hA' : Real.exp (q 0 + q 1 + q 2) =
      Real.exp (2 * q 2) * (Real.exp (-q 0 - q 1 + q 2))⁻¹ :=
    eq_mul_inv_iff_mul_eq₀ (Real.exp_ne_zero _) |>.mpr (by rw [← Real.exp_add]; congr 1; ring)
  rw [hA']; field_simp [Real.exp_ne_zero (-q 0 - q 1 + q 2)]; ring
/-- Equivalence of `oneScalarPiIntegrand` with `∂_φ V_EM / b² + b² ∂_φ V`. -/
theorem oneScalarPiIntegrand_eq_general (Q₀ h₀ h₁ U φ ψ : ℝ) :
    deriv (oneScalarVEM Q₀) φ / Real.exp (2 * ψ - 2 * U) +
        Real.exp (2 * ψ - 2 * U) * deriv (oneScalarPotential h₀ h₁) φ =
      oneScalarPiIntegrand Q₀ h₀ h₁ (oneScalarToABC (mkConfig3 U φ ψ)) := by
  have hd1 : HasDerivAt (oneScalarVEM Q₀) (Q₀ ^ 2 * Real.exp (2 * φ)) φ := by
    rw [show oneScalarVEM Q₀ = fun x ↦ (1 / 4 : ℝ) * (2 * Real.exp (2 * x)) * Q₀ ^ 2
      from funext fun x ↦ by rw [oneScalarVEM_def, oneScalarCoupling_def]]
    exact (((((hasDerivAt_id φ).const_mul 2).exp.const_mul 2).const_mul (1 / 4 : ℝ)).mul_const
      (Q₀ ^ 2)).congr_deriv (by simp; ring)
  have hd2 : HasDerivAt (oneScalarPotential h₀ h₁)
      (-(h₀ ^ 2 * Real.exp (2 * φ) - h₁ ^ 2 * Real.exp (-2 * φ))) φ := by
    rw [show oneScalarPotential h₀ h₁ = fun x ↦
      -(h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp x + h₁ * Real.exp (-x)) ^ 2)
      from funext (oneScalarPotential_def h₀ h₁)]
    refine ((((((hasDerivAt_id φ).exp.const_mul h₀).fun_add
      ((hasDerivAt_id φ).neg.exp.const_mul h₁)).pow 2).const_mul
        (1 / 2 : ℝ)).const_add (h₀ * h₁)).neg.congr_deriv ?_
    have h2 : Real.exp φ ^ 2 = Real.exp (2 * φ) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-φ) ^ 2 = Real.exp (-2 * φ) := by rw [sq, ← Real.exp_add]; congr 1; ring
    simp only [id_eq, Pi.neg_apply, show (2 - 1 : ℕ) = 1 by rfl, pow_one, Nat.cast_ofNat]
    rw [← h2, ← h3]; ring
  rw [hd1.deriv, hd2.deriv, oneScalarPiIntegrand_def]
  simp only [oneScalarToABC_one, oneScalarToABC_two, mkConfig3_zero, mkConfig3_one, mkConfig3_two]
  have e1 : Q₀ ^ 2 * Real.exp (2 * φ) / Real.exp (2 * ψ - 2 * U) =
      Q₀ ^ 2 / (Real.exp (-U - φ + ψ)) ^ 2 := by
    rw [div_eq_div_iff (Real.exp_ne_zero _) (pow_ne_zero 2 (Real.exp_ne_zero _)),
      sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : Real.exp (2 * ψ - 2 * U) * Real.exp (2 * φ) = Real.exp (2 * (-U + φ + ψ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (2 * ψ - 2 * U) * Real.exp (-2 * φ) = (Real.exp (-U - φ + ψ)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination e1 - h₀ ^ 2 * e2 + h₁ ^ 2 * e3
/-- Vanishing Poisson bracket `{A * B, Π_loc} = 0`. -/
theorem poissonBracket_AB_piLoc (z : Config3 × Config3) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.1 0 * w.1 1) oneScalarPiLoc z = 0 := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_AB z) (hasFDerivAt_oneScalarPiLoc z),
    inner_eq_sum, inner_eq_sum]; simp; ring
/-- Vanishing Poisson bracket `{P_C, Π_loc} = 0`. -/
theorem poissonBracket_PC_piLoc (z : Config3 × Config3) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 2) oneScalarPiLoc z = 0 := by
  rw [stdSymplecticForm_poissonBracket (hfd_snd_proj 2 z) (hasFDerivAt_oneScalarPiLoc z),
    inner_zero_left, inner_eq_sum]; simp [basis3]
/-- When `h₀ = 0`, `P_C` Poisson commutes with `oneScalarHamiltonian Q₀ 0 h₁`. -/
theorem poissonBracket_PC_oneScalarHamiltonian_h0_zero (Q₀ h₁ : ℝ) {z : Config3 × Config3}
    (hz₀ : z.1 0 ≠ 0) (hz₁ : z.1 1 ≠ 0) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 2) (oneScalarHamiltonian Q₀ 0 h₁) z = 0 := by
  rw [stdSymplecticForm_poissonBracket (hfd_snd_proj 2 z)
    (hasFDerivAt_oneScalarHamiltonian Q₀ 0 h₁ hz₀ hz₁), inner_zero_left, inner_basis3_left]
  simp [oneScalarMomentumDeriv_def]
/-- When `h₀ = 0`, `P_C` is conserved along Hamilton's equations. -/
theorem hasDerivAt_PC_h0_zero (Q₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {r : ℝ}
    (hγ : HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarHamiltonian Q₀ 0 h₁) (γ r)) r) (hA : (γ r).1 0 ≠ 0) (hB : (γ r).1 1 ≠ 0) :
    HasDerivAt (fun s ↦ (γ s).2 2) 0 r :=
  hasDerivAt_comp_ham (hfd_snd_proj 2 (γ r)) hγ
    (poissonBracket_PC_oneScalarHamiltonian_h0_zero Q₀ h₁ hA hB)
/-- Commuting conserved currents `(H, P_C, Π)` for the `h₀ = 0` one-scalar model. -/
theorem oneScalar_h0_zero_commuting_currents (Q₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hγ : ∀ s ∈ U, HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarHamiltonian Q₀ 0 h₁) (γ s)) s)
    (hA : ∀ s ∈ U, (γ s).1 0 ≠ 0) (hB : ∀ s ∈ U, (γ s).1 1 ≠ 0)
    {R₀ r : ℝ} (hR₀ : R₀ ∈ U) (hr : r ∈ U) :
    HasDerivAt (fun s ↦ oneScalarHamiltonian Q₀ 0 h₁ (γ s)) 0 r ∧
      HasDerivAt (fun s ↦ (γ s).2 2) 0 r ∧ HasDerivAt (oneScalarCurrentPi Q₀ 0 h₁ γ R₀) 0 r ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 2) (oneScalarHamiltonian Q₀ 0 h₁) (γ r) = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 2) oneScalarPiLoc (γ r) = 0 :=
  ⟨hasDerivAt_oneScalarHamiltonian Q₀ 0 h₁ (hγ r hr) (hA r hr) (hB r hr),
    hasDerivAt_PC_h0_zero Q₀ h₁ (hγ r hr) (hA r hr) (hB r hr),
    (hasDerivAt_oneScalarCurrentPi Q₀ 0 h₁ hU hconv hγ hA hB hR₀ hr).1,
    poissonBracket_PC_oneScalarHamiltonian_h0_zero Q₀ h₁ (hA r hr) (hB r hr),
    poissonBracket_PC_piLoc (γ r)⟩

/-- Poisson bracket `{H, Π_loc} = -oneScalarPiIntegrand` away from `A = 0` and `B = 0`,
explaining both the integral correction in `Π` and on-shell conservation `{Π, H} = 0`. -/
theorem poissonBracket_oneScalarHamiltonian_piLoc (Q₀ h₀ h₁ : ℝ) {z : Config3 × Config3}
    (hz₀ : z.1 0 ≠ 0) (hz₁ : z.1 1 ≠ 0) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarHamiltonian Q₀ h₀ h₁) oneScalarPiLoc z =
      -oneScalarPiIntegrand Q₀ h₀ h₁ z.1 := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_oneScalarHamiltonian Q₀ h₀ h₁ hz₀ hz₁)
    (hasFDerivAt_oneScalarPiLoc z), inner_eq_sum, inner_eq_sum,
    oneScalarPiIntegrand_def, oneScalarMomentumDeriv_def]
  simp only [PiLp.neg_apply, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
    oneScalarVelocity_zero, oneScalarVelocity_one, oneScalarVelocity_two]
  field_simp [hz₀, hz₁]; ring

/-- At `h₀ = 0`, `oneScalarPiIntegrand` is independent of `C`, so `{P_C, Π_integrand} = 0`. -/
theorem poissonBracket_PC_piIntegrand_h0_zero (Q₀ h₁ : ℝ) (z : Config3 × Config3) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 2) (fun w ↦ oneScalarPiIntegrand Q₀ 0 h₁ w.1) z = 0 :=
  poissonBracket_momCoord_const_dir 2 _ z fun t ↦ by
    simp [oneScalarPiIntegrand_def, basis3]

/-- At `h₀ = 0`, the differentials of the three commuting conserved quantities
`(H, P_C, Π_loc + Φ(q))` are linearly independent whenever `A ≠ 0`, `B ≠ 0`, and
`A P_A + B P_B + P_C ≠ 0` (matching `(A B)' ≠ 0`). -/
theorem linearIndependent_oneScalar_h0_zero (Q₀ h₁ : ℝ) (Φ : Config3 → ℝ)
    {z : Config3 × Config3} (hz₀ : z.1 0 ≠ 0) (hz₁ : z.1 1 ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ z.1)
    (hAB' : z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.2 2 ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (oneScalarHamiltonian Q₀ 0 h₁) z,
        fderiv ℝ (fun w : Config3 × Config3 ↦ w.2 2) z,
        fderiv ℝ (fun w : Config3 × Config3 ↦ oneScalarPiLoc w + Φ w.1) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdH : fderiv ℝ (oneScalarHamiltonian Q₀ 0 h₁) z =
      (innerSL ℝ (-oneScalarMomentumDeriv Q₀ 0 h₁ z)).coprod
        (innerSL ℝ (oneScalarVelocity z)) :=
    (hasFDerivAt_oneScalarHamiltonian Q₀ 0 h₁ hz₀ hz₁).fderiv
  have hdPC : fderiv ℝ (fun w : Config3 × Config3 ↦ w.2 2) z =
      (innerSL ℝ (0 : Config3)).coprod (innerSL ℝ (basis3 2)) :=
    (hfd_snd_proj 2 z).fderiv
  have hPiSum : HasFDerivAt (fun w : Config3 × Config3 ↦ oneScalarPiLoc w + Φ w.1)
      (((innerSL ℝ (mkConfig3 (z.2 0) (-z.2 1) 0)).coprod
        (innerSL ℝ (mkConfig3 (z.1 0) (-z.1 1) 1))) +
        ((fderiv ℝ Φ z.1).comp (ContinuousLinearMap.fst ℝ Config3 Config3))) z :=
    (hasFDerivAt_oneScalarPiLoc z).add (hΦ.hasFDerivAt.comp z hasFDerivAt_fst)
  have hdPi := hPiSum.fderiv
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have eval_mom (v : Config3) :
      c 0 * ⟪oneScalarVelocity z, v⟫_ℝ + c 1 * v 2 +
        c 2 * (z.1 0 * v 0 - z.1 1 * v 1 + v 2) = 0 := by
    have h0 := DFunLike.congr_fun hc ((0 : Config3), v)
    rw [hdH, hdPC, hdPi] at h0
    simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      innerSL_apply_apply, inner_eq_sum, mkConfig3_zero, mkConfig3_one,
      mkConfig3_two, basis3, zero_mul, add_zero, zero_add,
      ContinuousLinearMap.map_zero] at h0
    rw [inner_eq_sum]; linarith
  have eq1 : c 0 * oneScalarVelocity z 0 + c 2 * z.1 0 = 0 := by
    have h1 := eval_mom (mkConfig3 1 0 0)
    simp only [inner_eq_sum, mkConfig3_zero, mkConfig3_one, mkConfig3_two] at h1
    linarith
  have eq2 : c 0 * oneScalarVelocity z 1 - c 2 * z.1 1 = 0 := by
    have h2 := eval_mom (mkConfig3 0 1 0)
    simp only [inner_eq_sum, mkConfig3_zero, mkConfig3_one, mkConfig3_two] at h2
    linarith
  have hvel : z.1 1 * oneScalarVelocity z 0 + z.1 0 * oneScalarVelocity z 1 =
      -(z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.2 2) := by
    simp only [oneScalarVelocity_zero, oneScalarVelocity_one]
    field_simp [hz₀, hz₁]; ring
  have hprod0 : c 0 * -(z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.2 2) = 0 := by
    linear_combination z.1 1 * eq1 + z.1 0 * eq2 - c 0 * hvel
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hprod0).resolve_right (neg_ne_zero.mpr hAB')
  have hc2 : c 2 = 0 := by
    rw [hc0, zero_mul, zero_add] at eq1
    exact (mul_eq_zero.mp eq1).resolve_right hz₀
  have hc1 : c 1 = 0 := by
    have eq3 := eval_mom (mkConfig3 0 0 1)
    simp only [hc0, hc2, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
      zero_mul, mul_one, zero_add, add_zero] at eq3
    exact eq3
  fin_cases i <;> assumption

end ConservedCurrents

/-! ### 4. Asymptotic Currents and `{J_asymp, Π_reg} ≠ 0` on `Q₀ = h₁ = 0` -/

section AsymptoticNoncommutativity

/-- Radial `R`-distance `R_*` to the asymptotic `r → +∞` boundary on the `Q₀ = h₁ = 0`
one-scalar sector, valid for `P_B_cal = -(A P_A + B P_B) > k > 0`. -/
noncomputable def oneScalarAsympDistance (h₀ : ℝ) (z : Config3 × Config3) : ℝ :=
  (1 / (2 * Real.sqrt ((z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 -
      h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2)))) *
    Real.log ((-(z.1 0 * z.2 0 + z.1 1 * z.2 1) +
        Real.sqrt ((z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 -
          h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2))) /
      (-(z.1 0 * z.2 0 + z.1 1 * z.2 1) -
        Real.sqrt ((z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 -
          h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2))))

theorem oneScalarAsympDistance_def (h₀ : ℝ) (z : Config3 × Config3) :
    oneScalarAsympDistance h₀ z =
      (1 / (2 * Real.sqrt ((z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 -
          h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2)))) *
        Real.log ((-(z.1 0 * z.2 0 + z.1 1 * z.2 1) +
            Real.sqrt ((z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 -
              h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2))) /
          (-(z.1 0 * z.2 0 + z.1 1 * z.2 1) -
            Real.sqrt ((z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 -
              h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2)))) := by rfl

/-- Asymptotic conserved current `J_asymp = exp(2 (C + (1 / 2) (P_C - A P_A - B P_B) R_*))`
on the `Q₀ = h₁ = 0` sector. -/
noncomputable def oneScalarJAsymp (h₀ : ℝ) (z : Config3 × Config3) : ℝ :=
  Real.exp (2 * (z.1 2 +
    (1 / 2 : ℝ) * (z.2 2 - z.1 0 * z.2 0 - z.1 1 * z.2 1) * oneScalarAsympDistance h₀ z))

theorem oneScalarJAsymp_def (h₀ : ℝ) (z : Config3 × Config3) :
    oneScalarJAsymp h₀ z =
      Real.exp (2 * (z.1 2 +
        (1 / 2 : ℝ) * (z.2 2 - z.1 0 * z.2 0 - z.1 1 * z.2 1) *
          oneScalarAsympDistance h₀ z)) := by rfl

/-- Regularized asymptotic constant piece `Π_reg = P_C - 2 B P_B` of `Π` on the
`Q₀ = h₁ = 0` sector. -/
noncomputable def oneScalarPiReg (z : Config3 × Config3) : ℝ :=
  z.2 2 - 2 * z.1 1 * z.2 1

theorem oneScalarPiReg_def (z : Config3 × Config3) :
    oneScalarPiReg z = z.2 2 - 2 * z.1 1 * z.2 1 := by rfl

private noncomputable def asympDist2 (P V : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (P ^ 2 - V))) *
    Real.log ((P + Real.sqrt (P ^ 2 - V)) / (P - Real.sqrt (P ^ 2 - V)))

private noncomputable def asympPB (z : Config3 × Config3) : ℝ :=
  -(z.1 0 * z.2 0 + z.1 1 * z.2 1)

private noncomputable def asympPC (z : Config3 × Config3) : ℝ :=
  z.2 2 - z.1 0 * z.2 0 - z.1 1 * z.2 1

private noncomputable def asympVB (h₀ : ℝ) (z : Config3 × Config3) : ℝ :=
  h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2)

private theorem oneScalarAsympDistance_eq_dist2 (h₀ : ℝ) (z : Config3 × Config3) :
    oneScalarAsympDistance h₀ z = asympDist2 (asympPB z) (asympVB h₀ z) := by
  rw [oneScalarAsympDistance_def, asympDist2, asympPB, asympVB]
  have hsq : (-(z.1 0 * z.2 0 + z.1 1 * z.2 1)) ^ 2 =
      (z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 := neg_sq _
  rw [hsq]

private theorem hasFDerivAt_asympDist2 {P V : ℝ} (hP : 0 < P) (hV : 0 < V) (hΔ : V < P ^ 2) :
    let k := Real.sqrt (P ^ 2 - V)
    let L := Real.log ((P + k) / (P - k))
    HasFDerivAt (fun u : ℝ × ℝ ↦ asympDist2 u.1 u.2)
      ((1 / k ^ 2 - P / (2 * k ^ 3) * L) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (L / (4 * k ^ 3) - P / (2 * k ^ 2 * V)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (P, V) := by
  intro k L
  have hΔ_pos : 0 < P ^ 2 - V := sub_pos.mpr hΔ
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hΔ_pos
  have hk_sq : k ^ 2 = P ^ 2 - V := Real.sq_sqrt hΔ_pos.le
  have hk_lt_P : k < P := by
    have hksq_lt : k ^ 2 < P ^ 2 := by linarith
    nlinarith [hk_pos, hP]
  have hPk_add : 0 < P + k := by linarith
  have hPk_sub : 0 < P - k := by linarith
  have hquot_ne : (P + k) / (P - k) ≠ 0 := (div_pos hPk_add hPk_sub).ne'
  have hfst : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (P, V) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (P, V) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hrad : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1 ^ 2 - u.2)
      ((2 * P) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (P, V) := by
    refine ((hfst.pow 2).sub hsnd).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  let Dk : ℝ × ℝ →L[ℝ] ℝ :=
    (1 / (2 * k)) • ((2 * P) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hk : HasFDerivAt (fun u : ℝ × ℝ ↦ Real.sqrt (u.1 ^ 2 - u.2)) Dk (P, V) :=
    hrad.sqrt hΔ_pos.ne'
  have hinv : HasFDerivAt (fun u : ℝ × ℝ ↦ 1 / (2 * Real.sqrt (u.1 ^ 2 - u.2)))
      (-((2 * k) ^ 2)⁻¹ • ((2 : ℝ) • Dk)) (P, V) := by
    simpa only [one_div, Function.comp_def] using
      (hasDerivAt_inv (mul_ne_zero two_ne_zero hk_pos.ne')).comp_hasFDerivAt (P, V)
        (hk.const_mul 2)
  have hlog := (hfd_div (hfst.add hk) (hfst.sub hk) hPk_sub.ne').log hquot_ne
  refine ((hinv.mul hlog).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ rfl)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Dk]
  change (1 / (2 * k)) * (((P + k) / (P - k))⁻¹ *
      ((P - k)⁻¹ * (a + 1 / (2 * k) * (2 * P * a - b)) -
        (P + k) / (P - k) ^ 2 * (a - 1 / (2 * k) * (2 * P * a - b)))) +
      L * (-((2 * k) ^ 2)⁻¹ * (2 * (1 / (2 * k) * (2 * P * a - b)))) =
    (1 / k ^ 2 - P / (2 * k ^ 3) * L) * a + (L / (4 * k ^ 3) - P / (2 * k ^ 2 * V)) * b
  have hV_eq : V = P ^ 2 - k ^ 2 := by linarith
  field_simp [hk_pos.ne', hV.ne', hPk_add.ne', hPk_sub.ne']
  rw [hV_eq]
  ring

private theorem hasFDerivAt_asympPB (z : Config3 × Config3) :
    HasFDerivAt asympPB
      ((innerSL ℝ (mkConfig3 (-z.2 0) (-z.2 1) 0)).coprod
        (innerSL ℝ (mkConfig3 (-z.1 0) (-z.1 1) 0))) z := by
  rw [show asympPB = fun w : Config3 × Config3 ↦ -(w.1 0 * w.2 0 + w.1 1 * w.2 1)
    from funext fun _ ↦ rfl]
  exact (((hfd_fst 0 z).mul (hfd_snd 0 z)).add
    ((hfd_fst 1 z).mul (hfd_snd 1 z))).neg.congr_fderiv
    (clm_pair_eq_coprod fun p q ↦ by simp [coordProj_apply]; ring)

private theorem hasFDerivAt_asympPC (z : Config3 × Config3) :
    HasFDerivAt asympPC
      ((innerSL ℝ (mkConfig3 (-z.2 0) (-z.2 1) 0)).coprod
        (innerSL ℝ (mkConfig3 (-z.1 0) (-z.1 1) 1))) z := by
  rw [show asympPC = fun w : Config3 × Config3 ↦ w.2 2 - w.1 0 * w.2 0 - w.1 1 * w.2 1
    from funext fun _ ↦ rfl]
  exact (((hfd_snd 2 z).sub ((hfd_fst 0 z).mul (hfd_snd 0 z))).sub
    ((hfd_fst 1 z).mul (hfd_snd 1 z))).congr_fderiv
    (clm_pair_eq_coprod fun p q ↦ by simp [coordProj_apply]; ring)

private theorem hasFDerivAt_asympVB (h₀ : ℝ) (z : Config3 × Config3) :
    HasFDerivAt (asympVB h₀)
      ((innerSL ℝ (mkConfig3 (h₀ ^ 2 * z.1 1 * Real.exp (2 * z.1 2))
          (h₀ ^ 2 * z.1 0 * Real.exp (2 * z.1 2)) (2 * asympVB h₀ z))).coprod
        (innerSL ℝ (0 : Config3))) z := by
  rw [show asympVB h₀ = fun w : Config3 × Config3 ↦
      h₀ ^ 2 * w.1 0 * w.1 1 * Real.exp (2 * w.1 2)
    from funext fun _ ↦ rfl]
  exact ((((hfd_fst 0 z).const_mul (h₀ ^ 2)).mul (hfd_fst 1 z)).mul
    ((hfd_fst 2 z).const_mul 2).exp).congr_fderiv
    (clm_pair_eq_coprod fun p q ↦ by simp [coordProj_apply]; ring)

private theorem hasFDerivAt_oneScalarPiReg (z : Config3 × Config3) :
    HasFDerivAt oneScalarPiReg
      ((innerSL ℝ (mkConfig3 0 (-2 * z.2 1) 0)).coprod
        (innerSL ℝ (mkConfig3 0 (-2 * z.1 1) 1))) z := by
  rw [show oneScalarPiReg = fun w : Config3 × Config3 ↦ w.2 2 - 2 * w.1 1 * w.2 1
    from funext oneScalarPiReg_def]
  exact ((hfd_snd 2 z).sub (((hfd_fst 1 z).const_mul 2).mul (hfd_snd 1 z))).congr_fderiv
    (clm_pair_eq_coprod fun p q ↦ by simp [coordProj_apply]; ring)

private theorem poissonBracket_comp2 {h : ℝ × ℝ → ℝ} {g₁ g₂ G : Config3 × Config3 → ℝ}
    {α β : ℝ} {D₁ D₂ : Config3 × Config3 →L[ℝ] ℝ} {z : Config3 × Config3}
    (hh : HasFDerivAt h (α • ContinuousLinearMap.fst ℝ ℝ ℝ +
      β • ContinuousLinearMap.snd ℝ ℝ ℝ) (g₁ z, g₂ z))
    (hg₁ : HasFDerivAt g₁ D₁ z) (hg₂ : HasFDerivAt g₂ D₂ z) :
    (stdSymplecticForm (V := Config3)).poissonBracket (fun w ↦ h (g₁ w, g₂ w)) G z =
      α * (stdSymplecticForm (V := Config3)).poissonBracket g₁ G z +
      β * (stdSymplecticForm (V := Config3)).poissonBracket g₂ G z := by
  have hcomp : HasFDerivAt (fun w ↦ h (g₁ w, g₂ w))
      ((α • ContinuousLinearMap.fst ℝ ℝ ℝ +
        β • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (D₁.prod D₂)) z :=
    hh.comp z (hg₁.prodMk hg₂)
  rw [SymplecticForm.poissonBracket_eq_fderiv, hcomp.fderiv,
    SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_eq_fderiv,
    hg₁.fderiv, hg₂.fderiv]
  simp [smul_eq_mul]

private theorem poissonBracket_oneScalarAsympDistance_hamiltonian (h₀ : ℝ)
    {z : Config3 × Config3} (hh₀ : h₀ ≠ 0) (hA : 0 < z.1 0) (hB : 0 < z.1 1)
    (hPB : 0 < asympPB z) (hΔ : asympVB h₀ z < (asympPB z) ^ 2)
    (hH : oneScalarHamiltonian 0 h₀ 0 z = 0) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarAsympDistance h₀) (oneScalarHamiltonian 0 h₀ 0) z =
      -(1 / (z.1 0 * z.1 1)) := by
  have hV_pos : 0 < asympVB h₀ z := by
    rw [asympVB]; positivity
  have hΔ_pos : 0 < (asympPB z) ^ 2 - asympVB h₀ z := sub_pos.mpr hΔ
  have hk_sq : Real.sqrt ((asympPB z) ^ 2 - asympVB h₀ z) ^ 2 =
      (asympPB z) ^ 2 - asympVB h₀ z := Real.sq_sqrt hΔ_pos.le
  have hk_ne : Real.sqrt ((asympPB z) ^ 2 - asympVB h₀ z) ≠ 0 :=
    (Real.sqrt_pos.mpr hΔ_pos).ne'
  rw [show oneScalarAsympDistance h₀ = fun w ↦ asympDist2 (asympPB w) (asympVB h₀ w)
    from funext (oneScalarAsympDistance_eq_dist2 h₀)]
  rw [poissonBracket_comp2 (hasFDerivAt_asympDist2 hPB hV_pos hΔ)
    (hasFDerivAt_asympPB z) (hasFDerivAt_asympVB h₀ z)]
  have hdH := hasFDerivAt_oneScalarHamiltonian 0 h₀ 0 hA.ne' hB.ne'
  have pbPB : (stdSymplecticForm (V := Config3)).poissonBracket
      asympPB (oneScalarHamiltonian 0 h₀ 0) z = asympVB h₀ z / (z.1 0 * z.1 1) := by
    have pb_off : (stdSymplecticForm (V := Config3)).poissonBracket
        asympPB (oneScalarHamiltonian 0 h₀ 0) z =
        asympVB h₀ z / (z.1 0 * z.1 1) - 2 * oneScalarHamiltonian 0 h₀ 0 z := by
      rw [stdSymplecticForm_poissonBracket (hasFDerivAt_asympPB z) hdH,
        inner_eq_sum, inner_eq_sum, oneScalarMomentumDeriv_def, oneScalarHamiltonian_def]
      simp only [PiLp.neg_apply, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
        oneScalarVelocity_zero, oneScalarVelocity_one, oneScalarVelocity_two, asympVB]
      field_simp [hA.ne', hB.ne']; ring
    rw [pb_off, hH, mul_zero, sub_zero]
  have pbVB : (stdSymplecticForm (V := Config3)).poissonBracket
      (asympVB h₀) (oneScalarHamiltonian 0 h₀ 0) z =
      2 * asympPB z * asympVB h₀ z / (z.1 0 * z.1 1) := by
    rw [stdSymplecticForm_poissonBracket (hasFDerivAt_asympVB h₀ z) hdH,
      inner_eq_sum, inner_eq_sum]
    simp only [mkConfig3_zero, mkConfig3_one, mkConfig3_two, PiLp.zero_apply,
      oneScalarVelocity_zero, oneScalarVelocity_one, oneScalarVelocity_two, asympPB, asympVB]
    field_simp [hA.ne', hB.ne']; ring
  rw [pbPB, pbVB]
  set k := Real.sqrt ((asympPB z) ^ 2 - asympVB h₀ z)
  have hV_eq : asympVB h₀ z = (asympPB z) ^ 2 - k ^ 2 := by linarith
  field_simp [hk_ne, hV_pos.ne', hA.ne', hB.ne']
  rw [hV_eq]
  ring

private theorem poissonBracket_oneScalarAsympDistance_piReg (h₀ : ℝ)
    {z : Config3 × Config3} (hh₀ : h₀ ≠ 0) (hA : 0 < z.1 0) (hB : 0 < z.1 1)
    (hPB : 0 < asympPB z) (hΔ : asympVB h₀ z < (asympPB z) ^ 2) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarAsympDistance h₀) oneScalarPiReg z = 0 := by
  have hV_pos : 0 < asympVB h₀ z := by
    rw [asympVB]; positivity
  rw [show oneScalarAsympDistance h₀ = fun w ↦ asympDist2 (asympPB w) (asympVB h₀ w)
    from funext (oneScalarAsympDistance_eq_dist2 h₀)]
  rw [poissonBracket_comp2 (hasFDerivAt_asympDist2 hPB hV_pos hΔ)
    (hasFDerivAt_asympPB z) (hasFDerivAt_asympVB h₀ z)]
  have pbPB : (stdSymplecticForm (V := Config3)).poissonBracket asympPB oneScalarPiReg z = 0 := by
    rw [stdSymplecticForm_poissonBracket (hasFDerivAt_asympPB z) (hasFDerivAt_oneScalarPiReg z),
      inner_eq_sum, inner_eq_sum]
    simp; ring
  have pbVB : (stdSymplecticForm (V := Config3)).poissonBracket
      (asympVB h₀) oneScalarPiReg z = 0 := by
    rw [stdSymplecticForm_poissonBracket (hasFDerivAt_asympVB h₀ z) (hasFDerivAt_oneScalarPiReg z),
      inner_eq_sum, inner_eq_sum]
    simp [asympVB]; ring
  rw [pbPB, pbVB, mul_zero, mul_zero, add_zero]

private theorem differentiableAt_oneScalarAsympDistance (h₀ : ℝ) {z : Config3 × Config3}
    (hh₀ : h₀ ≠ 0) (hA : 0 < z.1 0) (hB : 0 < z.1 1) (hPB : 0 < asympPB z)
    (hΔ : asympVB h₀ z < (asympPB z) ^ 2) :
    DifferentiableAt ℝ (oneScalarAsympDistance h₀) z := by
  have hV_pos : 0 < asympVB h₀ z := by
    rw [asympVB]; positivity
  rw [show oneScalarAsympDistance h₀ = fun w ↦ asympDist2 (asympPB w) (asympVB h₀ w)
    from funext (oneScalarAsympDistance_eq_dist2 h₀)]
  exact ((hasFDerivAt_asympDist2 hPB hV_pos hΔ).comp z
    ((hasFDerivAt_asympPB z).prodMk (hasFDerivAt_asympVB h₀ z))).differentiableAt

private theorem poissonBracket_oneScalarJAsymp_aux (h₀ : ℝ) {z : Config3 × Config3}
    (hR_diff : DifferentiableAt ℝ (oneScalarAsympDistance h₀) z) (G : Config3 × Config3 → ℝ) :
    (stdSymplecticForm (V := Config3)).poissonBracket (oneScalarJAsymp h₀) G z =
      2 * oneScalarJAsymp h₀ z *
        ((stdSymplecticForm (V := Config3)).poissonBracket (fun w ↦ w.1 2) G z +
          (1 / 2 : ℝ) * asympPC z *
            (stdSymplecticForm (V := Config3)).poissonBracket (oneScalarAsympDistance h₀) G z +
          (1 / 2 : ℝ) * oneScalarAsympDistance h₀ z *
            (stdSymplecticForm (V := Config3)).poissonBracket asympPC G z) := by
  have hC : HasFDerivAt (fun w : Config3 × Config3 ↦ w.1 2)
      ((coordProj 2).comp (.fst ℝ Config3 Config3)) z := hfd_fst 2 z
  have hProd := (hasFDerivAt_asympPC z).mul hR_diff.hasFDerivAt
  have hArg : HasFDerivAt
      (fun w ↦ 2 * (w.1 2 + (1 / 2 : ℝ) * (asympPC w * oneScalarAsympDistance h₀ w)))
      ((2 : ℝ) • (((coordProj 2).comp (.fst ℝ Config3 Config3)) +
        (1 / 2 : ℝ) • (asympPC z • fderiv ℝ (oneScalarAsympDistance h₀) z +
          oneScalarAsympDistance h₀ z •
            ((innerSL ℝ (mkConfig3 (-z.2 0) (-z.2 1) 0)).coprod
              (innerSL ℝ (mkConfig3 (-z.1 0) (-z.1 1) 1)))))) z :=
    (hC.add (hProd.const_mul (1 / 2 : ℝ))).const_mul (2 : ℝ)
  have hExp : HasFDerivAt (oneScalarJAsymp h₀)
      (oneScalarJAsymp h₀ z • ((2 : ℝ) • (((coordProj 2).comp (.fst ℝ Config3 Config3)) +
        (1 / 2 : ℝ) • (asympPC z • fderiv ℝ (oneScalarAsympDistance h₀) z +
          oneScalarAsympDistance h₀ z •
            ((innerSL ℝ (mkConfig3 (-z.2 0) (-z.2 1) 0)).coprod
              (innerSL ℝ (mkConfig3 (-z.1 0) (-z.1 1) 1))))))) z := by
    have hEq : (fun w ↦
        Real.exp (2 * (w.1 2 + (1 / 2 : ℝ) * (asympPC w * oneScalarAsympDistance h₀ w)))) =
        oneScalarJAsymp h₀ := funext fun w ↦ by rw [oneScalarJAsymp_def, asympPC, mul_assoc]
    simpa only [Function.comp_def, hEq, congrFun hEq z] using hArg.exp
  rw [SymplecticForm.poissonBracket_eq_fderiv, hExp.fderiv,
    SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_eq_fderiv,
    SymplecticForm.poissonBracket_eq_fderiv, hC.fderiv, (hasFDerivAt_asympPC z).fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

/-- On the zero-energy locus `oneScalarHamiltonian 0 h₀ 0 z = 0`, `oneScalarJAsymp h₀` has
vanishing Poisson bracket with `oneScalarHamiltonian 0 h₀ 0`. -/
theorem poissonBracket_oneScalarJAsymp_hamiltonian (h₀ : ℝ) {z : Config3 × Config3}
    (hh₀ : h₀ ≠ 0) (hA : 0 < z.1 0) (hB : 0 < z.1 1)
    (hPB : 0 < -(z.1 0 * z.2 0 + z.1 1 * z.2 1))
    (hΔ : h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2) <
      (z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2)
    (hH : oneScalarHamiltonian 0 h₀ 0 z = 0) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarJAsymp h₀) (oneScalarHamiltonian 0 h₀ 0) z = 0 := by
  have hPB' : 0 < asympPB z := hPB
  have hΔ' : asympVB h₀ z < (asympPB z) ^ 2 := by
    rw [asympVB, asympPB, neg_sq]; exact hΔ
  have hR_diff := differentiableAt_oneScalarAsympDistance h₀ hh₀ hA hB hPB' hΔ'
  rw [poissonBracket_oneScalarJAsymp_aux h₀ hR_diff]
  have hdH := hasFDerivAt_oneScalarHamiltonian 0 h₀ 0 hA.ne' hB.ne'
  have pbC : (stdSymplecticForm (V := Config3)).poissonBracket
      (fun w ↦ w.1 2) (oneScalarHamiltonian 0 h₀ 0) z = asympPC z / (2 * z.1 0 * z.1 1) := by
    have hC : HasFDerivAt (fun w : Config3 × Config3 ↦ w.1 2)
        ((innerSL ℝ (basis3 2)).coprod (innerSL ℝ (0 : Config3))) z :=
      (hfd_fst 2 z).congr_fderiv
        (clm_pair_eq_coprod fun p _ ↦ by simp [coordProj_apply])
    rw [stdSymplecticForm_poissonBracket hC hdH, inner_basis3_left, inner_zero_left, sub_zero,
      oneScalarVelocity_two, asympPC]
  have pbPC : (stdSymplecticForm (V := Config3)).poissonBracket
      asympPC (oneScalarHamiltonian 0 h₀ 0) z = 0 := by
    have pb_off : (stdSymplecticForm (V := Config3)).poissonBracket
        asympPC (oneScalarHamiltonian 0 h₀ 0) z = -2 * oneScalarHamiltonian 0 h₀ 0 z := by
      rw [stdSymplecticForm_poissonBracket (hasFDerivAt_asympPC z) hdH,
        inner_eq_sum, inner_eq_sum, oneScalarMomentumDeriv_def, oneScalarHamiltonian_def]
      simp only [PiLp.neg_apply, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
        oneScalarVelocity_zero, oneScalarVelocity_one, oneScalarVelocity_two]
      field_simp [hA.ne', hB.ne']; ring
    rw [pb_off, hH, mul_zero]
  have pbR := poissonBracket_oneScalarAsympDistance_hamiltonian h₀ hh₀ hA hB hPB' hΔ' hH
  rw [pbC, pbPC, pbR]
  field_simp [hA.ne', hB.ne']
  ring

/-- Poisson bracket `{Π_reg, H} = -2 H` on the `Q₀ = h₁ = 0` sector away from `A = 0` and
`B = 0`, showing `Π_reg` is conserved on the `H = 0` subspace. -/
theorem poissonBracket_oneScalarPiReg_hamiltonian (h₀ : ℝ) {z : Config3 × Config3}
    (hA : z.1 0 ≠ 0) (hB : z.1 1 ≠ 0) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        oneScalarPiReg (oneScalarHamiltonian 0 h₀ 0) z =
      -(2 * oneScalarHamiltonian 0 h₀ 0 z) := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_oneScalarPiReg z)
      (hasFDerivAt_oneScalarHamiltonian 0 h₀ 0 hA hB),
    inner_eq_sum, inner_eq_sum, oneScalarMomentumDeriv_def, oneScalarHamiltonian_def]
  simp only [PiLp.neg_apply, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
    oneScalarVelocity_zero, oneScalarVelocity_one, oneScalarVelocity_two]
  field_simp [hA, hB]; ring

/-- Antisymmetric form `{H, Π_reg} = 2 H` on the `Q₀ = h₁ = 0` sector away from `A = 0` and
`B = 0`. -/
theorem poissonBracket_oneScalarHamiltonian_piReg (h₀ : ℝ) {z : Config3 × Config3}
    (hA : z.1 0 ≠ 0) (hB : z.1 1 ≠ 0) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarHamiltonian 0 h₀ 0) oneScalarPiReg z =
      2 * oneScalarHamiltonian 0 h₀ 0 z := by
  rw [← SymplecticForm.neg_poissonBracket,
    poissonBracket_oneScalarPiReg_hamiltonian h₀ hA hB, neg_neg]

/-- Non-commutativity `{J_asymp, Π_reg} = 2 J_asymp ≠ 0` on the `Q₀ = h₁ = 0` asymptotic
domain. -/
theorem poissonBracket_oneScalarJAsymp_piReg (h₀ : ℝ) {z : Config3 × Config3}
    (hh₀ : h₀ ≠ 0) (hA : 0 < z.1 0) (hB : 0 < z.1 1)
    (hPB : 0 < -(z.1 0 * z.2 0 + z.1 1 * z.2 1))
    (hΔ : h₀ ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2) <
      (z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2) :
    (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarJAsymp h₀) oneScalarPiReg z = 2 * oneScalarJAsymp h₀ z ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarJAsymp h₀) oneScalarPiReg z ≠ 0 := by
  have hPB' : 0 < asympPB z := hPB
  have hΔ' : asympVB h₀ z < (asympPB z) ^ 2 := by
    rw [asympVB, asympPB, neg_sq]; exact hΔ
  have hR_diff := differentiableAt_oneScalarAsympDistance h₀ hh₀ hA hB hPB' hΔ'
  have pb_eq : (stdSymplecticForm (V := Config3)).poissonBracket
      (oneScalarJAsymp h₀) oneScalarPiReg z = 2 * oneScalarJAsymp h₀ z := by
    rw [poissonBracket_oneScalarJAsymp_aux h₀ hR_diff]
    have pbC : (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.1 2) oneScalarPiReg z = 1 := by
      have hC : HasFDerivAt (fun w : Config3 × Config3 ↦ w.1 2)
          ((innerSL ℝ (basis3 2)).coprod (innerSL ℝ (0 : Config3))) z :=
        (hfd_fst 2 z).congr_fderiv
          (clm_pair_eq_coprod fun p _ ↦ by simp [coordProj_apply])
      rw [stdSymplecticForm_poissonBracket hC (hasFDerivAt_oneScalarPiReg z),
        inner_basis3_left, inner_zero_left]
      simp
    have pbPC : (stdSymplecticForm (V := Config3)).poissonBracket
        asympPC oneScalarPiReg z = 0 := by
      rw [stdSymplecticForm_poissonBracket (hasFDerivAt_asympPC z) (hasFDerivAt_oneScalarPiReg z),
        inner_eq_sum, inner_eq_sum]
      simp; ring
    have pbR := poissonBracket_oneScalarAsympDistance_piReg h₀ hh₀ hA hB hPB' hΔ'
    rw [pbC, pbPC, pbR]
    ring
  refine ⟨pb_eq, ?_⟩
  rw [pb_eq, oneScalarJAsymp_def]
  exact mul_ne_zero two_ne_zero (Real.exp_ne_zero _)

/-- Joint non-vacuity witness on the `Q₀ = 0, h₁ = 0, h₀ = 1` asymptotic domain with `H = 0`:
`z = ((1, 1, 0), (-1/2, -3/2, 0))` satisfies `A > 0`, `B > 0`, `P_B_cal = 2 > √3 = k > 0`,
`H = 0`, `{J_asymp, H} = 0`, `{Π_reg, H} = 0`, and `{J_asymp, Π_reg} ≠ 0`. -/
theorem oneScalarJAsymp_domain_nonempty :
    let z : Config3 × Config3 :=
      (mkConfig3 1 1 0, mkConfig3 (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) 0)
    0 < z.1 0 ∧ 0 < z.1 1 ∧ 0 < -(z.1 0 * z.2 0 + z.1 1 * z.2 1) ∧
      (1 : ℝ) ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2) <
        (z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 ∧
      oneScalarHamiltonian 0 1 0 z = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarJAsymp 1) (oneScalarHamiltonian 0 1 0) z = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        oneScalarPiReg (oneScalarHamiltonian 0 1 0) z = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarJAsymp 1) oneScalarPiReg z ≠ 0 := by
  intro z
  have hA : 0 < z.1 0 := by simp [z]
  have hB : 0 < z.1 1 := by simp [z]
  have hPB : 0 < -(z.1 0 * z.2 0 + z.1 1 * z.2 1) := by simp [z]; norm_num
  have hΔ : (1 : ℝ) ^ 2 * z.1 0 * z.1 1 * Real.exp (2 * z.1 2) <
      (z.1 0 * z.2 0 + z.1 1 * z.2 1) ^ 2 := by simp [z]; norm_num
  have hH : oneScalarHamiltonian 0 1 0 z = 0 := by
    simp [z, oneScalarHamiltonian_def]; norm_num
  refine ⟨hA, hB, hPB, hΔ, hH,
    poissonBracket_oneScalarJAsymp_hamiltonian 1 one_ne_zero hA hB hPB hΔ hH, ?_,
    (poissonBracket_oneScalarJAsymp_piReg 1 one_ne_zero hA hB hPB hΔ).2⟩
  rw [poissonBracket_oneScalarPiReg_hamiltonian 1 hA.ne' hB.ne', hH, mul_zero, neg_zero]

end AsymptoticNoncommutativity

end Papers.arxiv_2404_18247
