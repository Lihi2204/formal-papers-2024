module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roussel Desmond Nzoyem, David A. W. Barton,
   Tom Deakin, "Neural Context Flows for Meta-Learning of Dynamical Systems", arXiv:2405.02154
   (v1), https://arxiv.org/abs/2405.02154v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Basic
public import Papers.arxiv_2405_02154.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Identifiability of Affine Systems (`arXiv:2405.02154v1`)

This module formalizes the system-identification theory and post-training ordinary least squares
regression for Neural Context Flows trained with first-order context Taylor expansion in Roussel
Desmond Nzoyem, David A. W. Barton, and Tom Deakin, *"Neural Context Flows for Meta-Learning of
Dynamical Systems"* (`arXiv:2405.02154v1`), together with non-vacuity witnesses and counterexamples
documenting the full-column-rank and open-neighborhood hypotheses, under standard Lean axioms.

## Main declarations

- `hasDerivAt_line_of_affine_on_open`, `differentiableAt_of_taylor1_on_open`,
  `fderiv_eq_of_taylor1_on_open`, `fderiv_eq_of_taylor1Field_on_open`,
  `affine_on_iInter_of_taylor1_on_open`: differentiability, directional-derivative uniqueness of
  context Jacobians, and affinity on the intersection `⋂ e, U e` of first-order Taylor
  neighborhoods.
- `mulVec_transpose_mul_self_injective`, `isUnit_det_transpose_mul_self_of_injective`,
  `leftPinverse`, `clmMatrix`, `closedFormQ`, `closedFormBias`, `proposition_linearsystems`,
  `le_context_dim_of_affine_recovery`: Gram-matrix invertibility, Moore–Penrose left inverse
  `(Pᵀ P)⁻¹ Pᵀ`, closed-form affine recovery `c_e = Q ξ_e + q` of underlying physical parameters,
  and the dimension bound `d_c ≤ d_ξ` when centered parameters span `ℝ^{d_c}`.
- `olsObjective`, `ols_zero_residual_isMin`, `olsObjective_zero_isMin`: global optimality and
  uniqueness of ordinary least squares parameter regression.
- `lotkaVolterraParamMatrix`, `lotkaVolterra_param_matrix_injective`,
  `lotkaVolterra_identifiability_witness`: instantiation on the Lotka–Volterra system at any state
  with nonzero prey and predator populations.
- `counterexample_row_full_rank_not_identifiable`, `counterexample_zero_loss_not_affine_on_open`:
  counterexamples refuting sufficiency of full row rank when `d < d_c` and sufficiency of finite
  pairwise zero training loss without open-neighborhood Taylor exactness.

## Source correspondence

- `prop:linearsystems`, `subsec:interpret`, `eq:eqA`, `eq:eqB`, `eq:rhs_proof`, `eq:closedform`
  (`main.tex`, lines 1031–1037 and 1220–1290):
  `fderiv_eq_of_taylor1_on_open`, `affine_on_iInter_of_taylor1_on_open`,
  `proposition_linearsystems`, `le_context_dim_of_affine_recovery`, `ols_zero_residual_isMin`,
  `lotkaVolterra_param_matrix_injective`.

## Formalization Notes

- In the proof of `prop:linearsystems` (line 1279), full rank of `P ∈ ℝ^{d × d_c}` is described as
  linear independence of rows, whereas `eq:closedform` uses the left inverse `(Pᵀ P)⁻¹ Pᵀ`, which
  requires full column rank (`Function.Injective P.mulVec`, forcing `d_c ≤ d`). When `d < d_c`,
  full row rank (`Function.Surjective P.mulVec`) does not suffice, as proved in
  `counterexample_row_full_rank_not_identifiable`.
- In `prop:linearsystems` (lines 1245–1248), zero empirical training loss over a finite pool of `m`
  contexts enforces first-order Taylor agreement only at the finite set `{ξ^e}_{e=1}^m`, not on open
  neighborhoods `U(ξ^e)`, as proved in `counterexample_zero_loss_not_affine_on_open`.
-/

public section
namespace Papers.arxiv_2405_02154
open scoped BigOperators Matrix

/-! ### Directional derivatives and Jacobian uniqueness on overlapping open neighborhoods -/

section OpenSetAffinity
variable {d d_ξ : ℕ}

/-- If `f_θ` satisfies `f_θ z = f_θ ξ_base + L (z - ξ_base)` on an open set `U` containing `ξ₀`,
then along every ray `t ↦ ξ₀ + t • v` the directional derivative at `0` equals `L v`. -/
theorem hasDerivAt_line_of_affine_on_open
    {f_θ : EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d_ξ))} {ξ₀ ξ_base : EuclideanSpace ℝ (Fin d_ξ)}
    (hU_open : IsOpen U) (hξ₀ : ξ₀ ∈ U)
    (haff : ∀ z ∈ U, f_θ z = f_θ ξ_base + L (z - ξ_base))
    (v : EuclideanSpace ℝ (Fin d_ξ)) :
    HasDerivAt (fun t : ℝ ↦ f_θ (ξ₀ + t • v)) (L v) 0 := by
  have hcont : Continuous fun t : ℝ ↦ ξ₀ + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_mem : ∀ᶠ t : ℝ in nhds 0, ξ₀ + t • v ∈ U := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hU_open.mem_nhds hξ₀
  have h0_eq : f_θ ξ₀ = f_θ ξ_base + L (ξ₀ - ξ_base) := haff ξ₀ hξ₀
  have hev_eq : (fun t : ℝ ↦ f_θ (ξ₀ + t • v)) =ᶠ[nhds 0]
      fun t : ℝ ↦ f_θ ξ₀ + t • L v := by
    filter_upwards [hev_mem] with t ht
    rw [haff (ξ₀ + t • v) ht, h0_eq]
    have hsub : ξ₀ + t • v - ξ_base = (ξ₀ - ξ_base) + t • v := by abel
    rw [hsub, map_add, map_smul, add_assoc]
  have hlin : HasDerivAt (fun t : ℝ ↦ f_θ ξ₀ + t • L v) (L v) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (L v)).const_add (f_θ ξ₀)
  exact hlin.congr_of_eventuallyEq hev_eq

/-- If `f_θ` agrees with an affine map `ξ ↦ f_θ ξ_e + L (ξ - ξ_e)` on an open set `U_e` containing
`ξ_e`, then `f_θ` is differentiable at `ξ_e`. -/
theorem differentiableAt_of_taylor1_on_open
    {f_θ : EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {U_e : Set (EuclideanSpace ℝ (Fin d_ξ))} {ξ_e : EuclideanSpace ℝ (Fin d_ξ)}
    (hU_open : IsOpen U_e) (he_Ue : ξ_e ∈ U_e)
    (hAe : ∀ ξ ∈ U_e, f_θ ξ = f_θ ξ_e + L (ξ - ξ_e)) :
    DifferentiableAt ℝ f_θ ξ_e := by
  have hlin : HasFDerivAt (fun ξ ↦ (f_θ ξ_e - L ξ_e) + L ξ) L ξ_e :=
    (L.hasFDerivAt (x := ξ_e)).const_add (f_θ ξ_e - L ξ_e)
  have hev : f_θ =ᶠ[nhds ξ_e] fun ξ ↦ (f_θ ξ_e - L ξ_e) + L ξ := by
    filter_upwards [hU_open.mem_nhds he_Ue] with ξ hξ
    rw [hAe ξ hξ, map_sub]
    abel
  exact (hlin.congr_of_eventuallyEq hev).differentiableAt

/-- Uniqueness of the context Fréchet derivative across two overlapping open neighborhoods `U_e`
and `U_j` both containing `ξ_e` on which `f_θ` coincides with its first-order Taylor expansions
around `ξ_e` and `ξ_j`. -/
theorem fderiv_eq_of_taylor1_on_open
    {f_θ : EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)}
    {U_e U_j : Set (EuclideanSpace ℝ (Fin d_ξ))}
    {ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)}
    (hUe_open : IsOpen U_e) (hUj_open : IsOpen U_j)
    (he_Ue : ξ_e ∈ U_e) (he_Uj : ξ_e ∈ U_j)
    (hAe : ∀ ξ ∈ U_e, f_θ ξ = f_θ ξ_e + fderiv ℝ f_θ ξ_e (ξ - ξ_e))
    (hAj : ∀ ξ ∈ U_j, f_θ ξ = f_θ ξ_j + fderiv ℝ f_θ ξ_j (ξ - ξ_j)) :
    fderiv ℝ f_θ ξ_e = fderiv ℝ f_θ ξ_j := by
  apply ContinuousLinearMap.ext
  intro v
  have hd_e : HasDerivAt (fun t : ℝ ↦ f_θ (ξ_e + t • v)) (fderiv ℝ f_θ ξ_e v) 0 :=
    hasDerivAt_line_of_affine_on_open hUe_open he_Ue hAe v
  have hd_j : HasDerivAt (fun t : ℝ ↦ f_θ (ξ_e + t • v)) (fderiv ℝ f_θ ξ_j v) 0 :=
    hasDerivAt_line_of_affine_on_open hUj_open he_Uj hAj v
  exact hd_e.unique hd_j

/-- Reformulation of `fderiv_eq_of_taylor1_on_open` directly in terms of `taylor1Field`. -/
theorem fderiv_eq_of_taylor1Field_on_open
    {f_θ : EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)}
    {U_e U_j : Set (EuclideanSpace ℝ (Fin d_ξ))}
    {ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)} (x₀ : EuclideanSpace ℝ (Fin d))
    (hUe_open : IsOpen U_e) (hUj_open : IsOpen U_j)
    (he_Ue : ξ_e ∈ U_e) (he_Uj : ξ_e ∈ U_j)
    (hAe : ∀ ξ ∈ U_e, f_θ ξ = taylor1Field (fun _ z ↦ f_θ z) x₀ ξ ξ_e)
    (hAj : ∀ ξ ∈ U_j, f_θ ξ = taylor1Field (fun _ z ↦ f_θ z) x₀ ξ ξ_j) :
    fderiv ℝ f_θ ξ_e = fderiv ℝ f_θ ξ_j := by
  refine fderiv_eq_of_taylor1_on_open hUe_open hUj_open he_Ue he_Uj
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · simpa [taylor1Field_apply] using hAe ξ hξ
  · simpa [taylor1Field_apply] using hAj ξ hξ

/-- Across `m > 0` environments with open sets `U e` each containing every `{ξ j}`, if `f_θ`
equals its first-order Taylor expansion around `ξ e` on `U e`, then `f_θ` is differentiable at
every `ξ e` and affine on the open intersection `⋂ e, U e` with common Jacobian `A` and constant
intercept `q_tilde = f_θ (ξ e) - A (ξ e)` across all environments. -/
theorem affine_on_iInter_of_taylor1_on_open {m : ℕ} (hm : 0 < m)
    {f_θ : EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)}
    {U : Fin m → Set (EuclideanSpace ℝ (Fin d_ξ))}
    {ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)}
    (hU_open : ∀ e : Fin m, IsOpen (U e))
    (hξ_mem : ∀ e j : Fin m, ξ j ∈ U e)
    (htaylor : ∀ e : Fin m, ∀ z ∈ U e, f_θ z = f_θ (ξ e) + fderiv ℝ f_θ (ξ e) (z - ξ e)) :
    (∀ e : Fin m, DifferentiableAt ℝ f_θ (ξ e)) ∧
      ∃ (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (q_tilde : EuclideanSpace ℝ (Fin d)),
        (∀ e : Fin m, fderiv ℝ f_θ (ξ e) = A) ∧
        (∀ z ∈ ⋂ e : Fin m, U e, f_θ z = A z + q_tilde) ∧
        (∀ e : Fin m, f_θ (ξ e) - A (ξ e) = q_tilde) := by
  have hdiff : ∀ e : Fin m, DifferentiableAt ℝ f_θ (ξ e) := fun e ↦
    differentiableAt_of_taylor1_on_open (hU_open e) (hξ_mem e e) (htaylor e)
  let e₀ : Fin m := ⟨0, hm⟩
  let A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d) := fderiv ℝ f_θ (ξ e₀)
  let q_tilde : EuclideanSpace ℝ (Fin d) := f_θ (ξ e₀) - A (ξ e₀)
  have hA_eq : ∀ e : Fin m, fderiv ℝ f_θ (ξ e) = A := fun e ↦
    fderiv_eq_of_taylor1_on_open (hU_open e) (hU_open e₀)
      (hξ_mem e e) (hξ_mem e₀ e) (htaylor e) (htaylor e₀)
  have haff : ∀ z ∈ ⋂ e : Fin m, U e, f_θ z = A z + q_tilde := by
    intro z hz
    have hz₀ : z ∈ U e₀ := Set.mem_iInter.mp hz e₀
    rw [htaylor e₀ z hz₀, map_sub]
    dsimp only [A, q_tilde]
    abel
  refine ⟨hdiff, A, q_tilde, hA_eq, haff, fun e ↦ ?_⟩
  have he_inter : ξ e ∈ ⋂ k : Fin m, U k := Set.mem_iInter.mpr fun k ↦ hξ_mem k e
  rw [haff (ξ e) he_inter]
  abel

end OpenSetAffinity

/-! ### Gram-matrix invertibility, Moore–Penrose left inverse, and closed-form recovery -/

section ClosedFormIdentifiability
variable {d d_c d_ξ : ℕ}

/-- Full column rank (`Function.Injective P.mulVec`) implies that the Gram matrix `Pᵀ * P` also
has injective `mulVec`. -/
theorem mulVec_transpose_mul_self_injective {P : Matrix (Fin d) (Fin d_c) ℝ}
    (hP : Function.Injective P.mulVec) : Function.Injective (Pᵀ * P).mulVec := by
  intro x y hxy
  have hsub : (Pᵀ * P) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact hxy
  have hdot : dotProduct (P *ᵥ (x - y)) (P *ᵥ (x - y)) = 0 := by
    calc
      dotProduct (P *ᵥ (x - y)) (P *ᵥ (x - y))
          = dotProduct (x - y) (Pᵀ *ᵥ (P *ᵥ (x - y))) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct (x - y) ((Pᵀ * P) *ᵥ (x - y)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [hsub]
  have hPv : P *ᵥ (x - y) = 0 := by
    ext i
    have hsum0 : ∑ k : Fin d, (P *ᵥ (x - y)) k * (P *ᵥ (x - y)) k = 0 := hdot
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).mp
      hsum0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi0
  have hxy0 : x - y = 0 := hP (by simpa using hPv)
  exact sub_eq_zero.mp hxy0

/-- Full column rank (`Function.Injective P.mulVec`) implies `IsUnit (Pᵀ * P).det`. -/
theorem isUnit_det_transpose_mul_self_of_injective {P : Matrix (Fin d) (Fin d_c) ℝ}
    (hP : Function.Injective P.mulVec) : IsUnit (Pᵀ * P).det :=
  (Matrix.isUnit_iff_isUnit_det (Pᵀ * P)).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (mulVec_transpose_mul_self_injective hP))

/-- The Moore–Penrose left pseudo-inverse `(Pᵀ * P)⁻¹ * Pᵀ` of a parameter matrix `P`. -/
noncomputable def leftPinverse (P : Matrix (Fin d) (Fin d_c) ℝ) : Matrix (Fin d_c) (Fin d) ℝ :=
  (Pᵀ * P)⁻¹ * Pᵀ
theorem leftPinverse_def :
    leftPinverse = fun P : Matrix (Fin d) (Fin d_c) ℝ ↦ (Pᵀ * P)⁻¹ * Pᵀ := by rfl
@[simp, grind =] theorem leftPinverse_apply (P : Matrix (Fin d) (Fin d_c) ℝ) :
    leftPinverse P = (Pᵀ * P)⁻¹ * Pᵀ := by rfl

/-- Left-inverse identity `((Pᵀ * P)⁻¹ * Pᵀ) * P = 1` when `P.mulVec` is injective. -/
theorem leftPinverse_mul_self {P : Matrix (Fin d) (Fin d_c) ℝ}
    (hP : Function.Injective P.mulVec) : leftPinverse P * P = 1 := by
  rw [leftPinverse_apply, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Pᵀ * P) (isUnit_det_transpose_mul_self_of_injective hP)

/-- Vector recovery identity `((Pᵀ * P)⁻¹ * Pᵀ) *ᵥ (P *ᵥ v) = v` when `P.mulVec` is injective. -/
theorem leftPinverse_mulVec_mulVec {P : Matrix (Fin d) (Fin d_c) ℝ}
    (hP : Function.Injective P.mulVec) (v : Fin d_c → ℝ) :
    leftPinverse P *ᵥ (P *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, leftPinverse_mul_self hP, Matrix.one_mulVec]

/-- Standard-basis matrix representation of a continuous linear map between Euclidean spaces. -/
noncomputable def clmMatrix
    (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d_ξ) ℝ :=
  Matrix.of fun i j ↦ A (EuclideanSpace.single j 1) i
theorem clmMatrix_def :
    clmMatrix = fun A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      Matrix.of fun i j ↦ A (EuclideanSpace.single j 1) i := by rfl
@[simp, grind =] theorem clmMatrix_apply
    (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin d_ξ) :
    clmMatrix A i j = A (EuclideanSpace.single j 1) i := by rfl

/-- Matrix-vector multiplication by `clmMatrix A` agrees with applying `A`. -/
theorem toLp_clmMatrix_mulVec
    (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d_ξ)) :
    WithLp.toLp 2 (clmMatrix A *ᵥ z.ofLp) = A z := by
  have hz : z = ∑ j : Fin d_ξ, z j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  ext i
  conv_rhs => rw [hz]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Closed-form linear map matrix `Q = (Pᵀ * P)⁻¹ * Pᵀ * A` recovering physical parameters from
latent contexts. -/
noncomputable def closedFormQ (P : Matrix (Fin d) (Fin d_c) ℝ)
    (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d_c) (Fin d_ξ) ℝ :=
  (Pᵀ * P)⁻¹ * Pᵀ * clmMatrix A
theorem closedFormQ_def :
    closedFormQ = fun (P : Matrix (Fin d) (Fin d_c) ℝ)
      (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d)) ↦
      (Pᵀ * P)⁻¹ * Pᵀ * clmMatrix A := by rfl
@[simp, grind =] theorem closedFormQ_apply (P : Matrix (Fin d) (Fin d_c) ℝ)
    (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    closedFormQ P A = (Pᵀ * P)⁻¹ * Pᵀ * clmMatrix A := by rfl

/-- Closed-form bias vector `q = (Pᵀ * P)⁻¹ * Pᵀ * (q_tilde - p)` recovering physical parameters
from latent contexts. -/
noncomputable def closedFormBias (P : Matrix (Fin d) (Fin d_c) ℝ)
    (p q_tilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d_c) :=
  WithLp.toLp 2 (((Pᵀ * P)⁻¹ * Pᵀ) *ᵥ (q_tilde - p).ofLp)
theorem closedFormBias_def :
    closedFormBias = fun (P : Matrix (Fin d) (Fin d_c) ℝ)
      (p q_tilde : EuclideanSpace ℝ (Fin d)) ↦
      WithLp.toLp 2 (((Pᵀ * P)⁻¹ * Pᵀ) *ᵥ (q_tilde - p).ofLp) := by rfl
@[grind =] theorem closedFormBias_ofLp (P : Matrix (Fin d) (Fin d_c) ℝ)
    (p q_tilde : EuclideanSpace ℝ (Fin d)) :
    (closedFormBias P p q_tilde).ofLp = ((Pᵀ * P)⁻¹ * Pᵀ) *ᵥ (q_tilde - p).ofLp := by rfl

/-- Pointwise closed-form recovery: whenever `P *ᵥ c + p = A ξ + q_tilde` and `P.mulVec` is
injective, `c = Q *ᵥ ξ + q` holds with `Q = closedFormQ P A` and `q = closedFormBias P p q_tilde`.
-/
theorem closedForm_recover_param {P : Matrix (Fin d) (Fin d_c) ℝ}
    (hP : Function.Injective P.mulVec) (p : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (q_tilde : EuclideanSpace ℝ (Fin d))
    (ξ_e : EuclideanSpace ℝ (Fin d_ξ)) (c_e : EuclideanSpace ℝ (Fin d_c))
    (heq : A ξ_e + q_tilde = WithLp.toLp 2 (P *ᵥ c_e.ofLp) + p) :
    c_e = WithLp.toLp 2 (closedFormQ P A *ᵥ ξ_e.ofLp) + closedFormBias P p q_tilde := by
  have hvec : P *ᵥ c_e.ofLp = clmMatrix A *ᵥ ξ_e.ofLp + (q_tilde - p).ofLp := by
    rw [← toLp_clmMatrix_mulVec A ξ_e] at heq
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
    dsimp at hi ⊢
    linarith
  have hmul := congrArg (leftPinverse P).mulVec hvec
  rw [leftPinverse_mulVec_mulVec hP, Matrix.mulVec_add, leftPinverse_apply,
    Matrix.mulVec_mulVec] at hmul
  ext k
  simpa [closedFormQ_apply, closedFormBias_ofLp] using congrFun hmul k

/-- Identifiability of affine systems under first-order context Taylor expansion: if `m > 0`
environments admit open neighborhoods `U e` each containing all `{ξ j}` on which `f_θ` coincides
with its first-order Taylor expansion around `ξ e`, `P` has full column rank
(`Function.Injective P.mulVec`), `f_true c = P c + p`, and `f_θ (ξ e) = f_true (c e)` for all
`e : Fin m`, then `f_θ` is differentiable at every `ξ e`, affine on the open region `⋂ e, U e`,
and the closed-form pair `(Q, q)` satisfies `c e = Q (ξ e) + q` for every environment `e`. -/
theorem proposition_linearsystems {m : ℕ} (hm : 0 < m)
    {P : Matrix (Fin d) (Fin d_c) ℝ} (hP : Function.Injective P.mulVec)
    (p : EuclideanSpace ℝ (Fin d))
    {f_true : EuclideanSpace ℝ (Fin d_c) → EuclideanSpace ℝ (Fin d)}
    (hf_true : ∀ c : EuclideanSpace ℝ (Fin d_c), f_true c = WithLp.toLp 2 (P *ᵥ c.ofLp) + p)
    {f_θ : EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)}
    {U : Fin m → Set (EuclideanSpace ℝ (Fin d_ξ))}
    {ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)}
    {c : Fin m → EuclideanSpace ℝ (Fin d_c)}
    (hU_open : ∀ e : Fin m, IsOpen (U e))
    (hξ_mem : ∀ e j : Fin m, ξ j ∈ U e)
    (htaylor : ∀ e : Fin m, ∀ z ∈ U e, f_θ z = f_θ (ξ e) + fderiv ℝ f_θ (ξ e) (z - ξ e))
    (hzero_loss : ∀ e : Fin m, f_θ (ξ e) = f_true (c e)) :
    (∀ e : Fin m, DifferentiableAt ℝ f_θ (ξ e)) ∧
      IsOpen (⋂ e : Fin m, U e) ∧
      (∃ (A : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d))
         (q_tilde : EuclideanSpace ℝ (Fin d)),
         (∀ z ∈ ⋂ e : Fin m, U e, f_θ z = A z + q_tilde) ∧
         (∀ e : Fin m, c e =
           WithLp.toLp 2 (closedFormQ P A *ᵥ (ξ e).ofLp) + closedFormBias P p q_tilde)) ∧
      (∃ (Q : Matrix (Fin d_c) (Fin d_ξ) ℝ) (q : EuclideanSpace ℝ (Fin d_c)),
         ∀ e : Fin m, c e = WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q) := by
  obtain ⟨hdiff, A, q_tilde, _, haff, _⟩ :=
    affine_on_iInter_of_taylor1_on_open hm hU_open hξ_mem htaylor
  have hrec : ∀ e : Fin m,
      c e = WithLp.toLp 2 (closedFormQ P A *ᵥ (ξ e).ofLp) + closedFormBias P p q_tilde := by
    intro e
    apply closedForm_recover_param hP p A q_tilde (ξ e) (c e)
    have he_inter : ξ e ∈ ⋂ k : Fin m, U k := Set.mem_iInter.mpr fun k ↦ hξ_mem k e
    rw [← haff (ξ e) he_inter, hzero_loss e, hf_true (c e)]
  exact ⟨hdiff, isOpen_iInter_of_finite hU_open, ⟨A, q_tilde, haff, hrec⟩,
    ⟨closedFormQ P A, closedFormBias P p q_tilde, hrec⟩⟩

/-- Dimension necessity for affine parameter recovery: if `c e = Q (ξ e) + q` across `m > 0`
environments whose centered parameters `(c e).ofLp - (c 0).ofLp` span `ℝ^{d_c}`, then `d_c ≤ d_ξ`.
-/
theorem le_context_dim_of_affine_recovery {m : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin d_c) (Fin d_ξ) ℝ} {q : EuclideanSpace ℝ (Fin d_c)}
    {ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)} {c : Fin m → EuclideanSpace ℝ (Fin d_c)}
    (hrec : ∀ e : Fin m, c e = WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q)
    (hspan : Submodule.span ℝ (Set.range fun e : Fin m ↦ (c e).ofLp - (c ⟨0, hm⟩).ofLp) = ⊤) :
    d_c ≤ d_ξ := by
  let e₀ : Fin m := ⟨0, hm⟩
  have hrange : Set.range (fun e : Fin m ↦ (c e).ofLp - (c e₀).ofLp) ⊆
      (LinearMap.range Q.mulVecLin : Set (Fin d_c → ℝ)) := by
    rintro _ ⟨e, rfl⟩
    refine ⟨(ξ e).ofLp - (ξ e₀).ofLp, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub]
    ext k
    have hk := congrFun (congrArg WithLp.ofLp (hrec e)) k
    have hk₀ := congrFun (congrArg WithLp.ofLp (hrec e₀)) k
    simp only [WithLp.ofLp_add, Pi.add_apply, Pi.sub_apply] at hk hk₀ ⊢
    linarith
  have htop_le : (⊤ : Submodule ℝ (Fin d_c → ℝ)) ≤ LinearMap.range Q.mulVecLin := by
    rw [← hspan]
    exact Submodule.span_le.mpr hrange
  have h1 : Module.finrank ℝ (Fin d_c → ℝ) ≤ Module.finrank ℝ (LinearMap.range Q.mulVecLin) := by
    rw [← finrank_top ℝ (Fin d_c → ℝ)]
    exact Submodule.finrank_mono htop_le
  have h2 : Module.finrank ℝ (LinearMap.range Q.mulVecLin) ≤ Module.finrank ℝ (Fin d_ξ → ℝ) :=
    LinearMap.finrank_range_le Q.mulVecLin
  simpa only [Module.finrank_fin_fun] using h1.trans h2

end ClosedFormIdentifiability

/-! ### Post-training ordinary least squares parameter regression -/

section OLSRegression
variable {m' d_c d_ξ : ℕ}

/-- Post-training ordinary least squares objective `(1 / 2) * ∑ e, ‖Q ξ^e + q - c^e‖²`. -/
noncomputable def olsObjective (ξ : Fin m' → EuclideanSpace ℝ (Fin d_ξ))
    (c : Fin m' → EuclideanSpace ℝ (Fin d_c))
    (Q : Matrix (Fin d_c) (Fin d_ξ) ℝ) (q : EuclideanSpace ℝ (Fin d_c)) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : Fin m', ‖WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q - c e‖ ^ 2
theorem olsObjective_def :
    olsObjective = fun (ξ : Fin m' → EuclideanSpace ℝ (Fin d_ξ))
      (c : Fin m' → EuclideanSpace ℝ (Fin d_c))
      (Q : Matrix (Fin d_c) (Fin d_ξ) ℝ) (q : EuclideanSpace ℝ (Fin d_c)) ↦
      (1 / 2 : ℝ) * ∑ e : Fin m', ‖WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q - c e‖ ^ 2 := by rfl
@[simp, grind =] theorem olsObjective_apply (ξ : Fin m' → EuclideanSpace ℝ (Fin d_ξ))
    (c : Fin m' → EuclideanSpace ℝ (Fin d_c))
    (Q : Matrix (Fin d_c) (Fin d_ξ) ℝ) (q : EuclideanSpace ℝ (Fin d_c)) :
    olsObjective ξ c Q q =
      (1 / 2 : ℝ) * ∑ e : Fin m', ‖WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q - c e‖ ^ 2 := by rfl

/-- Any affine pair `(Q, q)` achieving exact recovery `Q ξ_e + q = c_e` across `Fin m'` achieves
the global minimum `0` of the squared-residual sum, and is the unique global minimizer whenever
`m' > 0` and the centered contexts `(ξ e).ofLp - (ξ 0).ofLp` span `ℝ^{d_ξ}`. -/
theorem ols_zero_residual_isMin
    {ξ : Fin m' → EuclideanSpace ℝ (Fin d_ξ)}
    {c : Fin m' → EuclideanSpace ℝ (Fin d_c)}
    {Q : Matrix (Fin d_c) (Fin d_ξ) ℝ} {q : EuclideanSpace ℝ (Fin d_c)}
    (hsol : ∀ e : Fin m', WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q = c e) :
    (∑ e : Fin m', ‖WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q - c e‖ ^ 2 = 0) ∧
    (∀ (Q' : Matrix (Fin d_c) (Fin d_ξ) ℝ) (q' : EuclideanSpace ℝ (Fin d_c)),
      ∑ e : Fin m', ‖WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q - c e‖ ^ 2 ≤
        ∑ e : Fin m', ‖WithLp.toLp 2 (Q' *ᵥ (ξ e).ofLp) + q' - c e‖ ^ 2) ∧
    (∀ (hm' : 0 < m'),
      Submodule.span ℝ (Set.range fun e : Fin m' ↦ (ξ e).ofLp - (ξ ⟨0, hm'⟩).ofLp) = ⊤ →
      ∀ (Q' : Matrix (Fin d_c) (Fin d_ξ) ℝ) (q' : EuclideanSpace ℝ (Fin d_c)),
        ∑ e : Fin m', ‖WithLp.toLp 2 (Q' *ᵥ (ξ e).ofLp) + q' - c e‖ ^ 2 ≤
          ∑ e : Fin m', ‖WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q - c e‖ ^ 2 →
        Q' = Q ∧ q' = q) := by
  have hzero : ∑ e : Fin m', ‖WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q - c e‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp [hsol e]
  refine ⟨hzero, fun Q' q' ↦ ?_, fun hm' hspan Q' q' hle ↦ ?_⟩
  · rw [hzero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [hzero] at hle
    have hnn : 0 ≤ ∑ e : Fin m', ‖WithLp.toLp 2 (Q' *ᵥ (ξ e).ofLp) + q' - c e‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum0 : ∑ e : Fin m', ‖WithLp.toLp 2 (Q' *ᵥ (ξ e).ofLp) + q' - c e‖ ^ 2 = 0 :=
      le_antisymm hle hnn
    have hsol' : ∀ e : Fin m', WithLp.toLp 2 (Q' *ᵥ (ξ e).ofLp) + q' = c e := by
      intro e
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 e (Finset.mem_univ e)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he0))
    let e₀ : Fin m' := ⟨0, hm'⟩
    have hker_gen : Set.range (fun e : Fin m' ↦ (ξ e).ofLp - (ξ e₀).ofLp) ⊆
        (LinearMap.ker (Q' - Q).mulVecLin : Set (Fin d_ξ → ℝ)) := by
      rintro _ ⟨e, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have he := congrArg WithLp.ofLp (hsol' e |>.trans (hsol e).symm)
      have he₀ := congrArg WithLp.ofLp (hsol' e₀ |>.trans (hsol e₀).symm)
      ext k
      have hk := congrFun he k
      have hk₀ := congrFun he₀ k
      have hsub : ((Q' - Q) *ᵥ ((ξ e).ofLp - (ξ e₀).ofLp)) k =
          (Q' *ᵥ (ξ e).ofLp) k - (Q *ᵥ (ξ e).ofLp) k -
            ((Q' *ᵥ (ξ e₀).ofLp) k - (Q *ᵥ (ξ e₀).ofLp) k) := by
        have h1 : (Q' - Q) *ᵥ ((ξ e).ofLp - (ξ e₀).ofLp) =
            Q' *ᵥ (ξ e).ofLp - Q *ᵥ (ξ e).ofLp - (Q' *ᵥ (ξ e₀).ofLp - Q *ᵥ (ξ e₀).ofLp) := by
          rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.sub_mulVec]
        exact congrFun h1 k
      rw [hsub]
      simp only [WithLp.ofLp_add, Pi.add_apply, Pi.zero_apply] at hk hk₀ ⊢
      linarith
    have hspan_le : (⊤ : Submodule ℝ (Fin d_ξ → ℝ)) ≤ LinearMap.ker (Q' - Q).mulVecLin := by
      rw [← hspan]
      exact Submodule.span_le.mpr hker_gen
    have hQ_eq : Q' = Q := by
      apply sub_eq_zero.mp
      apply Matrix.mulVec_injective
      ext v k
      have hv : v ∈ LinearMap.ker (Q' - Q).mulVecLin := hspan_le Submodule.mem_top
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      simpa using congrFun hv k
    refine ⟨hQ_eq, ?_⟩
    have he₀_eq := hsol' e₀ |>.trans (hsol e₀).symm
    rw [hQ_eq] at he₀_eq
    exact add_left_cancel he₀_eq

/-- Corollary for `olsObjective`: exact recovery achieves `olsObjective ξ c Q q = 0` and globally
minimizes `olsObjective ξ c`. -/
theorem olsObjective_zero_isMin
    {ξ : Fin m' → EuclideanSpace ℝ (Fin d_ξ)}
    {c : Fin m' → EuclideanSpace ℝ (Fin d_c)}
    {Q : Matrix (Fin d_c) (Fin d_ξ) ℝ} {q : EuclideanSpace ℝ (Fin d_c)}
    (hsol : ∀ e : Fin m', WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q = c e) :
    olsObjective ξ c Q q = 0 ∧
      ∀ Q' q', olsObjective ξ c Q q ≤ olsObjective ξ c Q' q' := by
  obtain ⟨h0, hle, _⟩ := ols_zero_residual_isMin hsol
  refine ⟨by simp [olsObjective_apply, h0], fun Q' q' ↦ ?_⟩
  rw [olsObjective_apply, olsObjective_apply]
  exact mul_le_mul_of_nonneg_left (hle Q' q') (by norm_num)

end OLSRegression

/-! ### Lotka–Volterra parameter-matrix non-vacuity and errata counterexamples -/

/-- Parameter matrix `Matrix.of ![![-(x * y), 0], ![0, x * y]]` mapping Lotka–Volterra physical
parameters `(β, δ)` into the vector field `(α x - β x y, δ x y - γ y)` at fixed state `(x, y)`. -/
def lotkaVolterraParamMatrix (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(x * y), 0], ![0, x * y]]
theorem lotkaVolterraParamMatrix_def :
    lotkaVolterraParamMatrix = fun x y : ℝ ↦ Matrix.of ![![-(x * y), 0], ![0, x * y]] := by rfl
@[simp, grind =] theorem lotkaVolterraParamMatrix_zero_zero (x y : ℝ) :
    lotkaVolterraParamMatrix x y 0 0 = -(x * y) := by rfl
@[simp, grind =] theorem lotkaVolterraParamMatrix_zero_one (x y : ℝ) :
    lotkaVolterraParamMatrix x y 0 1 = 0 := by rfl
@[simp, grind =] theorem lotkaVolterraParamMatrix_one_zero (x y : ℝ) :
    lotkaVolterraParamMatrix x y 1 0 = 0 := by rfl
@[simp, grind =] theorem lotkaVolterraParamMatrix_one_one (x y : ℝ) :
    lotkaVolterraParamMatrix x y 1 1 = x * y := by rfl

/-- At any state `(x, y)` with `x ≠ 0` and `y ≠ 0`, the Lotka–Volterra parameter matrix
`Matrix.of ![![-(x * y), 0], ![0, x * y]]` has full column rank (`Function.Injective P.mulVec`). -/
theorem lotkaVolterra_param_matrix_injective {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Function.Injective (lotkaVolterraParamMatrix x y).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rw [Matrix.det_fin_two]
  simp [hx, hy]

/-- Non-vacuous instantiation of `proposition_linearsystems` on the Lotka–Volterra system at
`(x, y) = (1, 1)` with fixed `(α, γ) = (1 / 2, 1 / 2)`, recovering two distinct parameter pairs
`c_0 = (1 / 2, 1 / 2)` and `c_1 = (1, 3 / 4)` from meta-trained contexts. -/
theorem lotkaVolterra_identifiability_witness :
    let P := lotkaVolterraParamMatrix 1 1
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 2)]
    let f_true : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun c ↦ WithLp.toLp 2 (P *ᵥ c.ofLp) + p
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 3 / 4]]
    let ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) := c
    let f_θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := f_true
    c 0 ≠ c 1 ∧ Function.Injective P.mulVec ∧
      (∀ e : Fin 2, f_θ (ξ e) = f_true (c e)) ∧
      ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (q : EuclideanSpace ℝ (Fin 2)),
        ∀ e : Fin 2, c e = WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q := by
  dsimp only
  have hc_ne : (WithLp.toLp 2 ![1 / 2, (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ≠
      WithLp.toLp 2 ![1, 3 / 4] := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  have hP : Function.Injective (lotkaVolterraParamMatrix 1 1).mulVec :=
    lotkaVolterra_param_matrix_injective one_ne_zero one_ne_zero
  let P := lotkaVolterraParamMatrix 1 1
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 2)]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (P.mulVecLin.toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)
  let f_true : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 (P *ᵥ v.ofLp) + p
  have hf_eq : f_true = fun v ↦ A v + p := by
    ext v i
    rfl
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin 2), HasFDerivAt f_true A v := by
    intro v
    rw [hf_eq]
    exact (A.hasFDerivAt (x := v)).add_const p
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 3 / 4]]
  obtain ⟨_, _, _, hex⟩ := proposition_linearsystems (by decide : 0 < 2) hP p
    (fun _ ↦ rfl) (U := fun _ ↦ Set.univ) (ξ := c) (c := c)
    (fun _ ↦ isOpen_univ) (fun _ _ ↦ trivial)
    (fun e z _ ↦ by
      rw [(hdiff (c e)).fderiv, hf_eq]
      simp only [map_sub]
      abel)
    (fun _ ↦ rfl)
  exact ⟨hc_ne, hP, fun _ ↦ rfl, hex⟩

/-- Counterexample refuting row-rank sufficiency when `d = 1 < 2 = d_c = d_ξ`: the matrix
`P = Matrix.of ![![1, 0]]` has full row rank (`Function.Surjective P.mulVec`) and `d_c ≤ d_ξ`, yet
distinct parameters `c_0 = (0, 0)` and `c_1 = (0, 1)` produce identical vector fields
`f_true (c_e) = 0` so no affine map `(Q, q)` can recover `c_e = Q ξ_e + q` from `ξ_0 = ξ_1 = 0`. -/
theorem counterexample_row_full_rank_not_identifiable :
    let P : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let f_true : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun c ↦ WithLp.toLp 2 (P *ᵥ c.ofLp)
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1]]
    let ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let f_θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    Function.Surjective P.mulVec ∧
      (∀ e : Fin 2, f_θ (ξ e) = f_true (c e)) ∧
      (∀ (e : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
        f_θ z = f_θ (ξ e) + fderiv ℝ f_θ (ξ e) (z - ξ e)) ∧
      ¬ ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (q : EuclideanSpace ℝ (Fin 2)),
          ∀ e : Fin 2, c e = WithLp.toLp 2 (Q *ᵥ (ξ e).ofLp) + q := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    refine ⟨![w 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  · intro e
    ext i
    fin_cases i
    fin_cases e <;> simp [Matrix.mulVec, dotProduct]
  · intro _ _
    simp
  · rintro ⟨Q, q, hrec⟩
    have h0 := hrec 0
    have h1 := hrec 1
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero] at h0 h1
    have heq : (WithLp.toLp 2 ![0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![0, 1] := h0.trans h1.symm
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    norm_num at hcoord

/-- Scalar helper for `counterexample_zero_loss_not_affine_on_open`: the smooth perturbation
`s ↦ s + sin(π s)²` has derivative `1 + π sin(2π s)` everywhere. -/
private theorem hasDerivAt_id_add_sin_pi_sq (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t + Real.sin (Real.pi * t) ^ 2)
      (1 + Real.pi * Real.sin (2 * Real.pi * s)) s := by
  have hmul : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul Real.pi
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * s) * Real.pi) s :=
    ((Real.hasDerivAt_sin (Real.pi * s)).comp s hmul).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have htot := (hasDerivAt_id s).add (hsin.pow 2)
  refine (htot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv ?_
  have h2 : Real.sin (2 * Real.pi * s) =
      2 * Real.sin (Real.pi * s) * Real.cos (Real.pi * s) := by
    rw [show 2 * Real.pi * s = 2 * (Real.pi * s) by ring, Real.sin_two_mul]
  rw [h2]
  simp only [Nat.cast_ofNat]
  ring

/-- `s ↦ s + sin(π s)²` is not affine on any nonempty open interval `(s₀ - r, s₀ + r)`. -/
private theorem not_affine_id_add_sin_pi_sq_on_Ioo (s₀ : ℝ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    ¬ ∀ s ∈ Set.Ioo (s₀ - r) (s₀ + r), s + Real.sin (Real.pi * s) ^ 2 = a * s + b := by
  intro haff
  have hd1 : ∀ s ∈ Set.Ioo (s₀ - r) (s₀ + r), 1 + Real.pi * Real.sin (2 * Real.pi * s) = a := by
    intro s hs
    have hev : (fun t : ℝ ↦ t + Real.sin (Real.pi * t) ^ 2) =ᶠ[nhds s]
        fun t : ℝ ↦ a * t + b := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using haff t ht
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul a).add_const b
    exact ((hasDerivAt_id_add_sin_pi_sq s).congr_of_eventuallyEq hev.symm).unique hlin
  have hd2 : ∀ s ∈ Set.Ioo (s₀ - r) (s₀ + r),
      2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s) = 0 := by
    intro s hs
    have hev : (fun t : ℝ ↦ 1 + Real.pi * Real.sin (2 * Real.pi * t)) =ᶠ[nhds s]
        fun _ : ℝ ↦ a := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hd1 t ht
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have hsin : HasDerivAt (fun t : ℝ ↦ 1 + Real.pi * Real.sin (2 * Real.pi * t))
        (2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s)) s := by
      have h1 := (((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s hmul).const_mul
        Real.pi).const_add 1
      exact (h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (hsin.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s a)
  have hs₀ : s₀ ∈ Set.Ioo (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have hcos_deriv : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * t))
      (-(4 * Real.pi ^ 3 * Real.sin (2 * Real.pi * s₀))) s₀ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) s₀ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s₀).const_mul (2 * Real.pi)
    have h1 := ((Real.hasDerivAt_cos (2 * Real.pi * s₀)).comp s₀ hmul).const_mul
      (2 * Real.pi ^ 2)
    exact (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hev2 : (fun t : ℝ ↦ 2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * t)) =ᶠ[nhds s₀]
      fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀] with t ht using hd2 t ht
  have hd3 : -(4 * Real.pi ^ 3 * Real.sin (2 * Real.pi * s₀)) = 0 :=
    (hcos_deriv.congr_of_eventuallyEq hev2.symm).unique (hasDerivAt_const s₀ 0)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcos0 : Real.cos (2 * Real.pi * s₀) = 0 := by
    have hc := hd2 s₀ hs₀
    have h2pi : 2 * Real.pi ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)
    exact (mul_eq_zero.mp hc).resolve_left h2pi
  have hsin0 : Real.sin (2 * Real.pi * s₀) = 0 := by
    have h4pi : 4 * Real.pi ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hpi)
    exact (mul_eq_zero.mp (neg_eq_zero.mp hd3)).resolve_left h4pi
  have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * s₀)
  rw [hsin0, hcos0] at hpyth
  norm_num at hpyth

/-- Counterexample showing that zero empirical meta-training loss over all pairs in a finite pool
does not make `f_θ` affine on any nonempty open set: for `d = d_c = d_ξ = 1`,
`P = Matrix.of ![![1]]`, `p = 0`, `m = 2`, `ξ_0 = 0`, `ξ_1 = 1`, `c_0 = 0`, `c_1 = 1`, the smooth
field `f_θ(z) = z + sin(π z)²` satisfies
`taylor1Field (fun _ z ↦ f_θ z) x (ξ e) (ξ j) = f_true (c e)` for all `x : ℝ¹` and `e, j ∈ Fin 2`,
the integral-form ODE trajectories `x_sol e t := t • c e` simultaneously solve both
`IsTrueTrajectory` and `IsCandidateTrajectory` for every `T : ℝ` and achieve zero unregularized
`metaLoss` (as well as zero `metaLossOnDataset` on a concrete `N = 2` `TrajectoryDataset`), yet
`f_θ` is not affine on any nonempty open subset `U ⊆ ℝ¹`. -/
theorem counterexample_zero_loss_not_affine_on_open :
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let f_true : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun c ↦ WithLp.toLp 2 (P *ᵥ c.ofLp)
    let ξ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let f_θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 ![z 0 + Real.sin (Real.pi * z 0) ^ 2]
    let x_sol : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun e t ↦ t • c e
    Function.Injective P.mulVec ∧
      (∀ (x : EuclideanSpace ℝ (Fin 1)) (e j : Fin 2),
        taylor1Field (fun _ z ↦ f_θ z) x (ξ e) (ξ j) = f_true (c e)) ∧
      (∀ T : ℝ, ∀ e : Fin 2, IsTrueTrajectory (fun _ c' ↦ f_true c') T 0 (c e) (x_sol e)) ∧
      (∀ T : ℝ, ∀ e j : Fin 2,
        IsCandidateTrajectory (fun _ z ↦ f_θ z) .first T 0 (ξ e) (ξ j) (x_sol e)) ∧
      (∀ (N : ℕ) (t_grid : Fin N → ℝ),
        metaLoss 2 1 2 N 1 1 1 0 0 t_grid (fun e _ _ ↦ x_sol e) (fun e _ ↦ x_sol e) ξ 0 = 0) ∧
      (∃ D : TrajectoryDataset 2 1 2 1,
        (∀ e n, D.trajectories e 0 n = x_sol e (D.timeGrid n)) ∧
        metaLossOnDataset D 2 1 1 0 0 (fun e _ _ ↦ x_sol e) ξ 0 = 0) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → U.Nonempty →
        ¬ ∃ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
            (b : EuclideanSpace ℝ (Fin 1)), ∀ z ∈ U, f_θ z = A z + b := by
  dsimp only
  let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let f_true : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun c ↦ WithLp.toLp 2 (P *ᵥ c.ofLp)
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
  let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
  let f_θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ WithLp.toLp 2 ![z 0 + Real.sin (Real.pi * z 0) ^ 2]
  let x_sol : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun e t ↦ t • c e
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ f_θ z = (1 + Real.pi * Real.sin (2 * Real.pi * z 0)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    intro z
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hf_comp : f_θ = fun w ↦
        (w 0 + Real.sin (Real.pi * w 0) ^ 2) • (WithLp.toLp 2 ![(1 : ℝ)] :
          EuclideanSpace ℝ (Fin 1)) := by
      ext w i; fin_cases i; simp [f_θ]
    have hscalar : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦
        w 0 + Real.sin (Real.pi * w 0) ^ 2)
        ((1 + Real.pi * Real.sin (2 * Real.pi * z 0)) • proj0) z := by
      have hcomp := (hasDerivAt_id_add_sin_pi_sq (z 0)).comp_hasFDerivAt z proj0.hasFDerivAt
      exact (hcomp.congr_fderiv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [proj0])
    have htot := hscalar.smul_const (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
    rw [← hf_comp] at htot; rw [htot.fderiv]; ext v i; fin_cases i; simp [proj0, mul_comm]
  have htay : ∀ (x : EuclideanSpace ℝ (Fin 1)) (e j : Fin 2),
      taylor1Field (fun _ z ↦ f_θ z) x (ξ e) (ξ j) = f_true (c e) := by
    intro _ e j; rw [taylor1Field_apply, hfderiv]; ext i; fin_cases i
    fin_cases e <;> fin_cases j <;>
      simp [f_θ, P, f_true, ξ, c, Matrix.mulVec, dotProduct, Real.sin_two_pi]
  have hf_true_ce : ∀ e : Fin 2, f_true (c e) = c e := fun e ↦ by
    ext i; fin_cases i; fin_cases e <;> simp [f_true, P, c, Matrix.mulVec, dotProduct]
  refine ⟨by apply Matrix.mulVec_injective_of_det_ne_zero; simp, htay, ?_, ?_, ?_, ?_, ?_⟩
  · intro T e; rw [isTrueTrajectory_iff]
    refine ⟨(continuous_id.smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
    change x_sol e t = 0 + ∫ _ in (0 : ℝ)..t, f_true (c e)
    rw [hf_true_ce e, intervalIntegral.integral_const, sub_zero, zero_add]
  · intro T e j; rw [isCandidateTrajectory_iff]
    refine ⟨(continuous_id.smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
    change x_sol e t = 0 +
      ∫ τ in (0 : ℝ)..t, taylorSurrogate (fun _ z ↦ f_θ z) .first (x_sol e τ) (ξ e) (ξ j)
    simp_rw [taylorSurrogate_first, htay _ e j, hf_true_ce e]
    rw [intervalIntegral.integral_const, sub_zero, zero_add]
  · intro N t_grid; simp [metaLoss_apply, innerLoss_apply]
  · refine ⟨⟨fun e _ n ↦ x_sol e (n : ℝ), fun n : Fin 2 ↦ (n : ℝ), 1, le_rfl, zero_lt_one,
        by simp, by simp, fun a b hab ↦ Nat.cast_le.mpr hab⟩, fun _ _ ↦ rfl, ?_⟩
    rw [metaLossOnDataset_eq_metaLoss (x_true := fun e _ ↦ x_sol e)
      (htraj := fun _ _ _ ↦ rfl)]
    simp [metaLoss_apply, innerLoss_apply, x_sol, c]
  · rintro U hU_open ⟨z₀, hz₀⟩ ⟨A, b, haff⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    refine not_affine_id_add_sin_pi_sq_on_Ioo (z₀ 0) hr (A (WithLp.toLp 2 ![1]) 0) (b 0) ?_
    intro s hs; let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![s]
    have hz_mem : z ∈ U := by
      apply hball; rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      have hsq : ∑ i : Fin 1, dist (z i) (z₀ i) ^ 2 = |s - z₀ 0| ^ 2 := by simp [z, Real.dist_eq]
      rw [hsq, Real.sqrt_sq_eq_abs, abs_abs, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hz_eq : z = s • (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) := by
      ext i; fin_cases i; simp [z]
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (haff z hz_mem)
    conv_rhs at hcoord => rw [hz_eq]
    simpa only [f_θ, z, WithLp.ofLp_toLp, Matrix.cons_val_zero, WithLp.ofLp_add,
      Pi.add_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm s] using hcoord

end Papers.arxiv_2405_02154
end
