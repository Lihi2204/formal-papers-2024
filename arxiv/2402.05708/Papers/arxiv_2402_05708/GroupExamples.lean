module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.GroupSymmetry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Group Symmetry Examples and Counterexample (§1.3)

This module formalizes the transformation-group examples of Section 1.3 of Battey and Reid (2024),
*"On the role of parametrization in models with a misspecified nuisance component"*
(`arXiv:2402.05708`), together with a three-dimensional rotation counterexample showing that the
converse of Proposition 1.4 fails for a fixed radially symmetric baseline density unless one
quantifies over baseline densities.

## Main declarations

- `instMulActionSOEuclideanSpace`, `so_equiv_smul`, `so_smul_apply`, `so_norm_smul`, `so_smul_sub`,
  `so_smul_zero`, `so_norm_inv_smul_sub`, `so_smul_differentiable`: canonical orthogonal action of
  `Matrix.specialOrthogonalGroup n ℝ` on `EuclideanSpace ℝ n`.
- `rotX`, `rotZ`, `rotXSO`, `rotZSO`, `gSO3`, `gauss3`,
  `propGroup_fixed_fU_converse_counterexample`: non-abelian `SO(3)` counterexample to the
  fixed-`f_U` converse of `propGroup`.
- `gLoc`, `alpha₁_loc`, `alpha₀_loc`, `groupSymmA_loc`, `eqSymmPairLocation_iff`,
  `exLocScale_location`, `exLocScale_location_gaussian_witness`: location-model verification of
  Proposition 1.4.
- `instMulActionUnitsReal`, `gScale`, `alpha₁_scale`, `alpha₀_scale`, `groupSymmA_scale`,
  `groupSymmC_scale`, `eqSymmPairScale_iff`, `exLocScale_scale`, `exLocScale_scale_exp_witness`:
  scale-model verification of Proposition 1.4.
- `rot2`, `rot2_mem_specialOrthogonalGroup`, `rot2SO`, `rot2SO_mul`, `rot2SO_inv`,
  `rot2SO_two_pi_sub`, `alpha₁_rot2SO`, `alpha₀_rot2SO`, `groupSymmA_rot2SO`, `exCircle2`,
  `exCircle2_vonMises_witness`: planar `SO(2)` rotation-model verification of Proposition 1.4.

## Source correspondence

- `main.tex:308-320`:
  `eqSymmPairLocation_iff`, `eqSymmPairScale_iff`.
- `main.tex:355-367`: fixed-`f_U` converse counterexample via `gSO3`.
- `main.tex:369-379`: `exLocScale_location`, `exLocScale_scale`.
- `main.tex:382-419`: `rot2SO`, `exCircle2`, `exCircle2_vonMises_witness`.

## Source notes

Proposition 1.4 (`\label{propGroup}`, `main.tex:355-365`) states that a `ψ`-symmetric
parametrization induces antisymmetry on the log-likelihood derivative if and only if
`a(u₁, u₀) = -a(u₀, u₁)` and `c(u₁, u₀) = -c(u₀, u₁)`. For a *fixed* baseline density `f_U`
whose score covector `b(u; γ) = ∇_u log f_U(u; γ)` fails to span the dual space (for instance, an
isotropic Gaussian `gauss3` on `ℝ³` under `gSO3 ψ = rotZSO (ψ ^ 2) * rotXSO ψ`), score
antisymmetry holds identically while `a(1, e₃, e₃) ≠ -a(1, e₃, e₃)`; see
`propGroup_fixed_fU_converse_counterexample` and `Papers/arxiv_2402_05708/README.md`.
-/

namespace Papers.arxiv_2402_05708

open scoped Matrix

public section

section SpecialOrthogonalAction

/-- Scalar multiplication by `SO(n)` on `EuclideanSpace ℝ n` via matrix-vector multiplication in
standard coordinates. -/
noncomputable scoped instance instSMulSOEuclideanSpace {n : Type*} [Fintype n]
    [DecidableEq n] : SMul (Matrix.specialOrthogonalGroup n ℝ) (EuclideanSpace ℝ n) where
  smul g u := (EuclideanSpace.equiv n ℝ).symm (g.1 *ᵥ EuclideanSpace.equiv n ℝ u)

/-- Left action of the special orthogonal group `SO(n)` on `EuclideanSpace ℝ n`. -/
noncomputable scoped instance instMulActionSOEuclideanSpace {n : Type*} [Fintype n]
    [DecidableEq n] : MulAction (Matrix.specialOrthogonalGroup n ℝ) (EuclideanSpace ℝ n) where
  one_smul u := by
    change (EuclideanSpace.equiv n ℝ).symm ((1 : Matrix n n ℝ) *ᵥ EuclideanSpace.equiv n ℝ u) = u
    rw [Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply]
  mul_smul g₁ g₂ u := by
    change (EuclideanSpace.equiv n ℝ).symm ((g₁.1 * g₂.1) *ᵥ EuclideanSpace.equiv n ℝ u) =
      (EuclideanSpace.equiv n ℝ).symm
        (g₁.1 *ᵥ EuclideanSpace.equiv n ℝ
          ((EuclideanSpace.equiv n ℝ).symm (g₂.1 *ᵥ EuclideanSpace.equiv n ℝ u)))
    rw [ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]

/-- Coordinate vector of `g • u` under `EuclideanSpace.equiv`. -/
@[simp]
theorem so_equiv_smul {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) (u : EuclideanSpace ℝ n) :
    EuclideanSpace.equiv n ℝ (g • u) = g.1 *ᵥ EuclideanSpace.equiv n ℝ u :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- Componentwise formula for the `SO(n)` action on `EuclideanSpace ℝ n`. -/
@[simp]
theorem so_smul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) (u : EuclideanSpace ℝ n) (i : n) :
    (g • u) i = ∑ j, g.1 i j * u j := by
  change (EuclideanSpace.equiv n ℝ (g • u)) i = ∑ j, g.1 i j * u j; rw [so_equiv_smul]; rfl

private lemma so_coe_inv {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) :
    (g⁻¹ : Matrix.specialOrthogonalGroup n ℝ).1 = g.1ᵀ := by
  ext i j; exact star_trivial _

/-- The `SO(n)` action preserves the Euclidean norm on `EuclideanSpace ℝ n`. -/
@[simp]
theorem so_norm_smul {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) (u : EuclideanSpace ℝ n) :
    ‖g • u‖ = ‖u‖ := by
  have horth : g.1ᵀ * g.1 = 1 := by
    ext i j; simpa [Matrix.mul_apply] using congrArg (fun M : Matrix n n ℝ ↦ M i j) g.2.1.1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    ∑ i : n, ((g • u) i) ^ 2
        = ∑ i : n, (∑ j : n, g.1 i j * u j) * (∑ k : n, g.1 i k * u k) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [so_smul_apply, sq]
    _ = ∑ i : n, ∑ j : n, ∑ k : n, (g.1 i j * g.1 i k) * (u j * u k) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : n, ∑ k : n, (∑ i : n, g.1ᵀ j i * g.1 i k) * (u j * u k) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]; rfl
    _ = ∑ j : n, ∑ k : n, (1 : Matrix n n ℝ) j k * (u j * u k) := by
          change ∑ j : n, ∑ k : n, (g.1ᵀ * g.1) j k * (u j * u k) = _; rw [horth]
    _ = ∑ j : n, (u j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.one_apply, sq]

/-- `SO(n)` acts linearly on differences in `EuclideanSpace ℝ n`. -/
theorem so_smul_sub {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) (u v : EuclideanSpace ℝ n) :
    g • (u - v) = g • u - g • v := by
  ext i; simp [mul_sub, Finset.sum_sub_distrib]

/-- `SO(n)` fixes the origin in `EuclideanSpace ℝ n`. -/
@[simp]
theorem so_smul_zero {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) :
    g • (0 : EuclideanSpace ℝ n) = 0 := by
  ext i; simp

/-- Equivariance of Euclidean distance under `SO(n)`: `‖g⁻¹ • u - v‖ = ‖u - g • v‖`. -/
theorem so_norm_inv_smul_sub {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) (u v : EuclideanSpace ℝ n) :
    ‖g⁻¹ • u - v‖ = ‖u - g • v‖ := by
  calc
    ‖g⁻¹ • u - v‖ = ‖g⁻¹ • u - g⁻¹ • (g • v)‖ := by rw [inv_smul_smul]
    _ = ‖g⁻¹ • (u - g • v)‖ := by rw [← so_smul_sub]
    _ = ‖u - g • v‖ := so_norm_smul g⁻¹ (u - g • v)

/-- For fixed `g ∈ SO(n)`, the action `u ↦ g • u` on `EuclideanSpace ℝ n` is differentiable
everywhere. -/
theorem so_smul_differentiable {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.specialOrthogonalGroup n ℝ) :
    Differentiable ℝ (fun u : EuclideanSpace ℝ n ↦ g • u) := by
  let Lpi : (n → ℝ) →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ∑ j : n, g.1 i j • ContinuousLinearMap.proj j
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    ((EuclideanSpace.equiv n ℝ).symm : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n).comp
      (Lpi.comp (EuclideanSpace.equiv n ℝ : EuclideanSpace ℝ n →L[ℝ] (n → ℝ)))
  have hL : (fun u : EuclideanSpace ℝ n ↦ g • u) = L := by ext u i; simp [L, Lpi]
  rw [hL]; exact L.differentiable

private lemma equiv_symm_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℝ) :
    (EuclideanSpace.equiv n ℝ).symm w = ∑ i : n, w i • EuclideanSpace.single i (1 : ℝ) := by
  apply (EuclideanSpace.equiv n ℝ).injective; ext k; simp [Pi.single_apply]

private lemma hasDerivAt_equiv_symm_mulVec {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {ψ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun ψ' ↦ M ψ' i j) (M' i j) ψ) (v : n → ℝ) :
    HasDerivAt (fun ψ' ↦ (EuclideanSpace.equiv n ℝ).symm (M ψ' *ᵥ v))
      ((EuclideanSpace.equiv n ℝ).symm (M' *ᵥ v)) ψ := by
  classical
  have hfun : (fun ψ' ↦ (EuclideanSpace.equiv n ℝ).symm (M ψ' *ᵥ v)) =
      fun ψ' ↦ ∑ i : n, (∑ j : n, M ψ' i j * v j) • EuclideanSpace.single i (1 : ℝ) := by
    ext ψ' : 1
    exact equiv_symm_eq_sum_single (M ψ' *ᵥ v)
  rw [hfun, equiv_symm_eq_sum_single (M' *ᵥ v)]
  exact HasDerivAt.fun_sum fun i _ ↦
    (HasDerivAt.fun_sum fun j _ ↦ (hM i j).mul_const (v j)).smul_const
      (EuclideanSpace.single i (1 : ℝ))

private lemma differentiableAt_equiv_symm_mulVec {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {ψ : ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun ψ' ↦ M ψ' i j) ψ) (v : n → ℝ) :
    DifferentiableAt ℝ (fun ψ' ↦ (EuclideanSpace.equiv n ℝ).symm (M ψ' *ᵥ v)) ψ :=
  (hasDerivAt_equiv_symm_mulVec (fun i j ↦ (hM i j).hasDerivAt) v).differentiableAt

end SpecialOrthogonalAction

section SO3Counterexample

/-- Three-dimensional rotation matrix around the first coordinate axis by angle `θ`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

/-- Definition lemma for `rotX`. -/
theorem rotX_def (θ : ℝ) :
    rotX θ = !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] := by rfl

/-- Three-dimensional rotation matrix around the third coordinate axis by angle `θ`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- Definition lemma for `rotZ`. -/
theorem rotZ_def (θ : ℝ) :
    rotZ θ = !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] := by rfl

/-- `rotX θ` belongs to `SO(3)`. -/
theorem rotX_mem_specialOrthogonalGroup (θ : ℝ) :
    rotX θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith [Real.cos_sq_add_sin_sq θ]
  · rw [Matrix.det_fin_three]
    simp [rotX]
    linarith [Real.cos_sq_add_sin_sq θ]

/-- `rotZ θ` belongs to `SO(3)`. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith [Real.cos_sq_add_sin_sq θ]
  · rw [Matrix.det_fin_three]
    simp [rotZ]
    linarith [Real.cos_sq_add_sin_sq θ]

/-- `rotX θ` packaged as an element of `SO(3)`. -/
noncomputable def rotXSO (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotX θ, rotX_mem_specialOrthogonalGroup θ⟩

/-- Underlying matrix of `rotXSO θ`. -/
@[simp]
theorem rotXSO_coe (θ : ℝ) : (rotXSO θ).1 = rotX θ := by rfl

/-- `rotZ θ` packaged as an element of `SO(3)`. -/
noncomputable def rotZSO (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotZ θ, rotZ_mem_specialOrthogonalGroup θ⟩

/-- Underlying matrix of `rotZSO θ`. -/
@[simp]
theorem rotZSO_coe (θ : ℝ) : (rotZSO θ).1 = rotZ θ := by rfl

/-- Smooth non-commuting curve `ψ ↦ rotZSO (ψ ^ 2) * rotXSO ψ` in `SO(3)`. -/
noncomputable def gSO3 (ψ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZSO (ψ ^ 2) * rotXSO ψ

/-- Definition lemma for `gSO3`. -/
theorem gSO3_def (ψ : ℝ) : gSO3 ψ = rotZSO (ψ ^ 2) * rotXSO ψ := by rfl

/-- Standard three-dimensional isotropic Gaussian density `(2π)^(-3/2) exp(-‖u‖² / 2)` on
`EuclideanSpace ℝ (Fin 3)`, indexed by `Unit`. -/
noncomputable def gauss3 (_ : Unit) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-‖u‖ ^ 2 / 2)

/-- Definition lemma for `gauss3`. -/
theorem gauss3_def (γ : Unit) (u : EuclideanSpace ℝ (Fin 3)) :
    gauss3 γ u = (2 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-‖u‖ ^ 2 / 2) := by rfl

/-- Positivity of the isotropic three-dimensional Gaussian density `gauss3`. -/
theorem gauss3_pos (γ : Unit) (u : EuclideanSpace ℝ (Fin 3)) : 0 < gauss3 γ u :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.exp_pos _)

private lemma differentiable_rotX_entry (i j : Fin 3) :
    Differentiable ℝ (fun θ ↦ rotX θ i j) := by
  fin_cases i <;> fin_cases j <;> simp [rotX]

private lemma differentiable_rotZ_entry (i j : Fin 3) :
    Differentiable ℝ (fun θ ↦ rotZ θ i j) := by
  fin_cases i <;> fin_cases j <;> simp [rotZ]

private lemma differentiable_gSO3_entry (i j : Fin 3) :
    Differentiable ℝ (fun ψ' ↦ (gSO3 ψ').1 i j) := by
  have hsq : Differentiable ℝ (fun ψ' : ℝ ↦ ψ' ^ 2) := differentiable_id.pow 2
  have hfun : (fun ψ' ↦ (gSO3 ψ').1 i j) =
      fun ψ' ↦ ∑ k : Fin 3, rotZ (ψ' ^ 2) i k * rotX ψ' k j := by
    ext ψ'
    simp [gSO3, Matrix.mul_apply]
  rw [hfun]
  intro ψ
  exact DifferentiableAt.fun_sum fun k _ ↦ by
    have hc : DifferentiableAt ℝ (fun ψ' ↦ rotZ (ψ' ^ 2) i k) ψ :=
      ((differentiable_rotZ_entry i k).comp hsq) ψ
    exact (hc.hasDerivAt.mul (differentiable_rotX_entry k j ψ).hasDerivAt).differentiableAt

private noncomputable def proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 3)).comp
    (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))

private lemma proj0_apply (u : EuclideanSpace ℝ (Fin 3)) : proj0 u = u 0 := by
  simp [proj0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private noncomputable def e₃ : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]

private lemma e₃_apply (i : Fin 3) : e₃ i = ![0, 0, 1] i :=
  congrFun (ContinuousLinearEquiv.apply_symm_apply (EuclideanSpace.equiv (Fin 3) ℝ) ![0, 0, 1]) i

private lemma proj0_alpha₁_gSO3_one_e₃ :
    proj0 (alpha₁ gSO3 1 e₃) = -2 * Real.sin 1 := by
  let f₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun ψ' ↦ (gSO3 ψ')⁻¹ • (gSO3 1 • e₃)
  have hf₁_diff : DifferentiableAt ℝ f₁ 1 :=
    differentiableAt_equiv_symm_mulVec
      (fun i j ↦ by
        have h : (fun ψ' ↦ ((gSO3 ψ')⁻¹).1 i j) = fun ψ' ↦ (gSO3 ψ').1 j i := by
          ext ψ'
          simp [so_coe_inv]
        rw [h]
        exact differentiable_gSO3_entry j i 1)
      (EuclideanSpace.equiv (Fin 3) ℝ (gSO3 1 • e₃))
  rw [alpha₁_def]
  change proj0 (deriv f₁ 1) = -2 * Real.sin 1
  have hcomp : HasDerivAt (fun ψ' ↦ proj0 (f₁ ψ')) (proj0 (deriv f₁ 1)) 1 :=
    proj0.hasFDerivAt.comp_hasDerivAt 1 hf₁_diff.hasDerivAt
  have hscalar_eq : (fun ψ' ↦ proj0 (f₁ ψ')) =
      fun ψ' ↦ Real.cos (ψ' ^ 2) * Real.sin 1 ^ 2 -
        Real.sin (ψ' ^ 2) * (Real.sin 1 * Real.cos 1) := by
    ext ψ'
    simp [proj0_apply, f₁, gSO3_def, rotZ_def, rotX_def, e₃_apply,
      Fin.sum_univ_three, Matrix.mul_apply, so_coe_inv]
    ring
  have hsq : HasDerivAt (fun ψ' : ℝ ↦ ψ' ^ 2) 2 1 := by
    convert hasDerivAt_pow 2 (1 : ℝ) using 1
    ring
  have hscalar_deriv := ((hsq.cos).mul_const (Real.sin 1 ^ 2)).sub
    ((hsq.sin).mul_const (Real.sin 1 * Real.cos 1))
  rw [hscalar_eq] at hcomp
  rw [hcomp.unique hscalar_deriv, one_pow]
  calc
    -Real.sin 1 * 2 * Real.sin 1 ^ 2 - Real.cos 1 * 2 * (Real.sin 1 * Real.cos 1)
        = -2 * Real.sin 1 * (Real.cos 1 ^ 2 + Real.sin 1 ^ 2) := by ring
    _ = -2 * Real.sin 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma proj0_alpha₀_gSO3_one_e₃ :
    proj0 (alpha₀ gSO3 1 e₃) = Real.sin 1 := by
  let f₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun ψ' ↦ gSO3 ψ' • ((gSO3 1)⁻¹ • e₃)
  have hf₀_diff : DifferentiableAt ℝ f₀ 1 :=
    differentiableAt_equiv_symm_mulVec (fun i j ↦ differentiable_gSO3_entry i j 1)
      (EuclideanSpace.equiv (Fin 3) ℝ ((gSO3 1)⁻¹ • e₃))
  rw [alpha₀_def]
  change proj0 (deriv f₀ 1) = Real.sin 1
  have hcomp : HasDerivAt (fun ψ' ↦ proj0 (f₀ ψ')) (proj0 (deriv f₀ 1)) 1 :=
    proj0.hasFDerivAt.comp_hasDerivAt 1 hf₀_diff.hasDerivAt
  have hscalar_eq : (fun ψ' ↦ proj0 (f₀ ψ')) =
      fun ψ' ↦ -Real.sin (ψ' ^ 2) * (Real.cos ψ' * Real.sin 1 - Real.sin ψ' * Real.cos 1) := by
    ext ψ'
    simp [proj0_apply, f₀, gSO3_def, rotZ_def, rotX_def, e₃_apply,
      Fin.sum_univ_three, Matrix.mul_apply, so_coe_inv]
    ring
  have hsq : HasDerivAt (fun ψ' : ℝ ↦ ψ' ^ 2) 2 1 := by
    convert hasDerivAt_pow 2 (1 : ℝ) using 1
    ring
  have h1 := hsq.sin.fun_neg
  have h2 : HasDerivAt (fun ψ' : ℝ ↦ Real.cos ψ' * Real.sin 1 - Real.sin ψ' * Real.cos 1)
      ((-Real.sin 1) * Real.sin 1 - Real.cos 1 * Real.cos 1) 1 :=
    ((Real.hasDerivAt_cos 1).mul_const (Real.sin 1)).sub
      ((Real.hasDerivAt_sin 1).mul_const (Real.cos 1))
  have hscalar_deriv := h1.mul h2
  rw [hscalar_eq] at hcomp
  rw [hcomp.unique hscalar_deriv, one_pow]
  calc
    -(Real.cos 1 * 2) * (Real.cos 1 * Real.sin 1 - Real.sin 1 * Real.cos 1) +
        -Real.sin 1 * (-Real.sin 1 * Real.sin 1 - Real.cos 1 * Real.cos 1)
        = Real.sin 1 * (Real.cos 1 ^ 2 + Real.sin 1 ^ 2) := by ring
    _ = Real.sin 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Counterexample to the fixed-baseline converse of `propGroup`: for the isotropic Gaussian
`gauss3` on `ℝ³` (`Γ = Unit`) and the `SO(3)` curve `gSO3`, the parametrization is `ψ`-symmetric,
`groupSymmC = 0`, `logLikDeriv = 0`, and `IsAntisymmetricScore` holds universally across all
`γ : Unit`, yet `groupSymmA gSO3 1 u₁ u₀ ≠ -groupSymmA gSO3 1 u₀ u₁` at `u₁ = u₀ = e₃`. -/
theorem propGroup_fixed_fU_converse_counterexample :
    IsPsiSymmetricParam gSO3 gauss3 gauss3 gauss3 (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
    (∀ (ψ : ℝ) (u₁ u₀ : EuclideanSpace ℝ (Fin 3)),
      groupSymmC gSO3 (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₁ u₀ = 0) ∧
    (∀ (ψ : ℝ) (γ : Unit) (y₁ y₀ : EuclideanSpace ℝ (Fin 3)),
      logLikDeriv gSO3 gauss3 gauss3 ψ γ y₁ y₀ = 0) ∧
    IsAntisymmetricScore gSO3 (logLikDeriv gSO3 gauss3 gauss3) ∧
    (∃ u₁ u₀ : EuclideanSpace ℝ (Fin 3),
      groupSymmA gSO3 1 u₁ u₀ ≠ -groupSymmA gSO3 1 u₀ u₁) := by
  have hsym : IsPsiSymmetricParam gSO3 gauss3 gauss3 gauss3 (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    rw [isPsiSymmetricParam_iff]
    refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ mul_one 1,
      fun _ _ _ ↦ by simp [gauss3, so_norm_smul], fun _ _ _ ↦ by simp [gauss3, so_norm_smul]⟩
  have hc : ∀ (ψ : ℝ) (u₁ u₀ : EuclideanSpace ℝ (Fin 3)),
      groupSymmC gSO3 (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₁ u₀ = 0 := fun _ _ _ ↦ by
    simp [groupSymmC_def]
  have hdl : ∀ (ψ : ℝ) (γ : Unit) (y₁ y₀ : EuclideanSpace ℝ (Fin 3)),
      logLikDeriv gSO3 gauss3 gauss3 ψ γ y₁ y₀ = 0 := fun ψ γ y₁ y₀ ↦ by
    rw [logLikDeriv_def]
    have hconst : (fun ψ' ↦ logLik gSO3 gauss3 gauss3 ψ' γ y₁ y₀) =
        fun _ ↦ Real.log (gauss3 () y₁ * gauss3 () y₀) := funext fun _ ↦ by simp [logLik_def]
    rw [hconst, deriv_const]
  have hanti : IsAntisymmetricScore gSO3 (logLikDeriv gSO3 gauss3 gauss3) := by
    rw [isAntisymmetricScore_iff]; intro ψ γ u₁ u₀; simp [hdl]
  refine ⟨hsym, hc, hdl, hanti, e₃, e₃, fun h_eq ↦ ?_⟩
  have hproj := congrArg proj0 h_eq
  rw [map_neg, groupSymmA_def, map_add, proj0_alpha₁_gSO3_one_e₃,
    proj0_alpha₀_gSO3_one_e₃] at hproj
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

end SO3Counterexample

section LocationAndScaleExamples

/-- Additive location shift `ψ ↦ ofAdd ψ` in `Multiplicative ℝ`. -/
def gLoc (ψ : ℝ) : Multiplicative ℝ := Multiplicative.ofAdd ψ

/-- Definition lemma for `gLoc`. -/
theorem gLoc_def (ψ : ℝ) : gLoc ψ = Multiplicative.ofAdd ψ := by rfl

/-- Action of `gLoc ψ` on `ℝ` by translation `y ↦ ψ + y`. -/
@[simp]
theorem gLoc_smul (ψ y : ℝ) : gLoc ψ • y = ψ + y := by rfl

/-- Action of `(gLoc ψ)⁻¹` on `ℝ` by inverse translation `y ↦ -ψ + y`. -/
@[simp]
theorem gLoc_inv_smul (ψ y : ℝ) : (gLoc ψ)⁻¹ • y = -ψ + y := by rfl

private lemma hasDerivAt_gLoc_inv_smul (ψ u₁ : ℝ) :
    HasDerivAt (fun ψ' ↦ (gLoc ψ')⁻¹ • (gLoc ψ • u₁)) (-1) ψ := by
  simpa using (hasDerivAt_id ψ).neg.add_const (ψ + u₁)

private lemma hasDerivAt_gLoc_smul (ψ u₀ : ℝ) :
    HasDerivAt (fun ψ' ↦ gLoc ψ' • ((gLoc ψ)⁻¹ • u₀)) 1 ψ := by
  simpa using (hasDerivAt_id ψ).add_const (-ψ + u₀)

/-- Standardized derivative `∂u₁/∂ψ = -1` in the location model. -/
theorem alpha₁_loc (ψ u₁ : ℝ) : alpha₁ gLoc ψ u₁ = -1 := by
  rw [alpha₁_def]; exact (hasDerivAt_gLoc_inv_smul ψ u₁).deriv

/-- Standardized derivative `∂u₀/∂ψ = 1` in the location model. -/
theorem alpha₀_loc (ψ u₀ : ℝ) : alpha₀ gLoc ψ u₀ = 1 := by
  rw [alpha₀_def]; exact (hasDerivAt_gLoc_smul ψ u₀).deriv

/-- In the location model, `a(ψ, u₁, u₀) = 0 = -a(ψ, u₀, u₁)`. -/
theorem groupSymmA_loc (ψ u₁ u₀ : ℝ) :
    groupSymmA gLoc ψ u₁ u₀ = 0 ∧
    groupSymmA gLoc ψ u₁ u₀ = -groupSymmA gLoc ψ u₀ u₁ := by
  have h0 : ∀ a b : ℝ, groupSymmA gLoc ψ a b = 0 := fun a b ↦ by
    rw [groupSymmA_def, alpha₁_loc, alpha₀_loc]; ring
  exact ⟨h0 u₁ u₀, by rw [h0 u₁ u₀, h0 u₀ u₁, neg_zero]⟩

/-- In the location model with unit Jacobians, `c(ψ, u₁, u₀) = 0 = -c(ψ, u₀, u₁)`. -/
theorem groupSymmC_loc (ψ u₁ u₀ : ℝ) :
    groupSymmC gLoc (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₁ u₀ = 0 ∧
    groupSymmC gLoc (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₁ u₀ =
      -groupSymmC gLoc (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₀ u₁ := by
  simp [groupSymmC_def]

/-- Characterization of `ψ`-symmetric parametrization (`eqSymmPairLocation`, `main.tex:308-311`)
in a location model on `ℝ`: `IsPsiSymmetricParam gLoc f₁ f₀ fU (fun _ _ ↦ 1) (fun _ _ ↦ 1)`
holds if and only if `f₁ (γ + ψ) y₁ = fU γ (y₁ - ψ)` and `f₀ (γ - ψ) y₀ = fU γ (y₀ + ψ)` for
all `ψ, γ, y₁, y₀ : ℝ`. -/
theorem eqSymmPairLocation_iff (f₁ f₀ fU : ℝ → ℝ → ℝ) :
    IsPsiSymmetricParam gLoc f₁ f₀ fU (fun _ _ ↦ 1) (fun _ _ ↦ 1) ↔
      (∀ ψ γ y₁, f₁ (γ + ψ) y₁ = fU γ (y₁ - ψ)) ∧
      (∀ ψ γ y₀, f₀ (γ - ψ) y₀ = fU γ (y₀ + ψ)) := by
  rw [isPsiSymmetricParam_iff]
  simp only [gLoc_smul, gLoc_inv_smul, mul_one]
  constructor
  · rintro ⟨_, _, _, h1, h0⟩
    refine ⟨fun ψ γ y₁ ↦ ?_, fun ψ γ y₀ ↦ ?_⟩
    · simpa [add_comm, sub_eq_neg_add] using h1 ψ γ y₁
    · simpa [sub_eq_neg_add, add_comm] using h0 ψ γ y₀
  · rintro ⟨h1, h0⟩
    refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ trivial, ?_, ?_⟩
    · intro ψ γ y₁
      simpa [add_comm, sub_eq_neg_add] using h1 ψ γ y₁
    · intro ψ γ y₀
      simpa [sub_eq_neg_add, add_comm] using h0 ψ γ y₀

/-- Location-model instance of `exLocScale`: every `ψ`-symmetric location model with positive
differentiable baseline density `fU` induces an antisymmetric log-likelihood score derivative. -/
theorem exLocScale_location {Γ : Type*} [MulAction (Multiplicative ℝ) Γ]
    {f₁ f₀ fU : Γ → ℝ → ℝ}
    (hsym : IsPsiSymmetricParam gLoc f₁ f₀ fU (fun _ _ ↦ 1) (fun _ _ ↦ 1))
    (hfU_pos : ∀ γ u, 0 < fU γ u)
    (hfU_diff : ∀ γ u, DifferentiableAt ℝ (fU γ) u) :
    IsAntisymmetricScore gLoc (logLikDeriv gLoc f₁ f₀) :=
  propGroup_sufficient hsym hfU_pos hfU_diff
    (fun ψ u ↦ (hasDerivAt_gLoc_inv_smul ψ u).differentiableAt)
    (fun ψ u ↦ (hasDerivAt_gLoc_smul ψ u).differentiableAt)
    (fun _ _ ↦ differentiableAt_const 1) (fun _ _ ↦ differentiableAt_const 1)
    (fun ψ u₁ u₀ ↦ (groupSymmA_loc ψ u₁ u₀).2) (fun ψ u₁ u₀ ↦ (groupSymmC_loc ψ u₁ u₀).2)

/-- Standard Gaussian location family `(2π)^(-1/2) exp(-(u - γ)² / 2)` on `ℝ`. -/
noncomputable def gaussLoc (γ u : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(u - γ) ^ 2 / 2)

/-- Definition lemma for `gaussLoc`. -/
theorem gaussLoc_def (γ u : ℝ) :
    gaussLoc γ u = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(u - γ) ^ 2 / 2) := by rfl

/-- Concrete Gaussian witness for `exLocScale_location` on `Γ = ℝ`. -/
theorem exLocScale_location_gaussian_witness :
    (∀ γ u, 0 < gaussLoc γ u) ∧
    (∀ γ u, DifferentiableAt ℝ (gaussLoc γ) u) ∧
    IsPsiSymmetricParam gLoc gaussLoc gaussLoc gaussLoc (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
    IsAntisymmetricScore gLoc (logLikDeriv gLoc gaussLoc gaussLoc) := by
  have hpos : ∀ γ u, 0 < gaussLoc γ u := fun _ _ ↦
    mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.exp_pos _)
  have hdiff : ∀ γ u, DifferentiableAt ℝ (gaussLoc γ) u := fun γ u ↦ by
    unfold gaussLoc
    have hquad : DifferentiableAt ℝ (fun x : ℝ ↦ -((x - γ) ^ 2) / 2) u :=
      (((differentiableAt_id.sub_const γ).pow 2).neg).div_const 2
    exact (Real.differentiable_exp.differentiableAt.comp u hquad).const_mul _
  have hsym : IsPsiSymmetricParam gLoc gaussLoc gaussLoc gaussLoc
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    rw [isPsiSymmetricParam_iff]
    refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ mul_one 1, ?_, ?_⟩
    · intro ψ γ y₁; simp only [gaussLoc, gLoc_smul, gLoc_inv_smul, mul_one]; congr 2; ring
    · intro ψ γ y₀; simp only [gaussLoc, gLoc_smul, gLoc_inv_smul, mul_one]; congr 2; ring
  exact ⟨hpos, hdiff, hsym, exLocScale_location hsym hpos hdiff⟩

/-- Multiplicative scaling action of `ℝˣ` on `ℝ`. -/
scoped instance instMulActionUnitsReal : MulAction ℝˣ ℝ := Units.instMulAction

/-- Scale group path `ψ ↦ Units.mk0 ψ _` for `ψ ≠ 0` (defaulting to `1` at `0`). -/
noncomputable def gScale (ψ : ℝ) : ℝˣ := if h : ψ ≠ 0 then Units.mk0 ψ h else 1

/-- Definition lemma for `gScale`. -/
theorem gScale_def (ψ : ℝ) : gScale ψ = if h : ψ ≠ 0 then Units.mk0 ψ h else 1 := by rfl

/-- Underlying real value of `gScale ψ` when `ψ ≠ 0`. -/
@[simp]
theorem gScale_coe {ψ : ℝ} (hψ : ψ ≠ 0) : (gScale ψ : ℝ) = ψ := by simp [gScale, hψ]

/-- Underlying real value of `(gScale ψ)⁻¹` when `ψ ≠ 0`. -/
theorem gScale_inv_coe {ψ : ℝ} (hψ : ψ ≠ 0) : ((gScale ψ)⁻¹ : ℝ) = ψ⁻¹ := by simp [gScale, hψ]

/-- Action of `gScale ψ` on `ℝ` for `ψ ≠ 0`. -/
theorem gScale_smul {ψ : ℝ} (hψ : ψ ≠ 0) (y : ℝ) : gScale ψ • y = ψ * y := by
  rw [Units.smul_def, smul_eq_mul, gScale_coe hψ]

/-- Action of `(gScale ψ)⁻¹` on `ℝ` for `ψ ≠ 0`. -/
theorem gScale_inv_smul {ψ : ℝ} (hψ : ψ ≠ 0) (y : ℝ) : (gScale ψ)⁻¹ • y = ψ⁻¹ * y := by
  rw [Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val, gScale_coe hψ]

private lemma hasDerivAt_gScale_inv_smul {ψ : ℝ} (hψ : ψ ≠ 0) (u₁ : ℝ) :
    HasDerivAt (fun ψ' ↦ (gScale ψ')⁻¹ • (gScale ψ • u₁)) (-u₁ / ψ) ψ := by
  have hraw : HasDerivAt (fun ψ' : ℝ ↦ (ψ')⁻¹ * (ψ * u₁)) (-u₁ / ψ) ψ := by
    convert (hasDerivAt_inv hψ).mul_const (ψ * u₁) using 1; field_simp
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hψ] with ψ' hψ'
  rw [gScale_inv_smul hψ', gScale_smul hψ]

private lemma hasDerivAt_gScale_smul {ψ : ℝ} (hψ : ψ ≠ 0) (u₀ : ℝ) :
    HasDerivAt (fun ψ' ↦ gScale ψ' • ((gScale ψ)⁻¹ • u₀)) (u₀ / ψ) ψ := by
  have hraw : HasDerivAt (fun ψ' : ℝ ↦ ψ' * (ψ⁻¹ * u₀)) (1 * (ψ⁻¹ * u₀)) ψ :=
    (hasDerivAt_id ψ).mul_const (ψ⁻¹ * u₀)
  rw [show 1 * (ψ⁻¹ * u₀) = u₀ / ψ by ring] at hraw
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hψ] with ψ' hψ'
  rw [gScale_smul hψ', gScale_inv_smul hψ]

/-- Standardized derivative `∂u₁/∂ψ = -u₁ / ψ` in the scale model for `ψ ≠ 0`. -/
theorem alpha₁_scale {ψ : ℝ} (hψ : ψ ≠ 0) (u₁ : ℝ) : alpha₁ gScale ψ u₁ = -u₁ / ψ := by
  rw [alpha₁_def]; exact (hasDerivAt_gScale_inv_smul hψ u₁).deriv

/-- Standardized derivative `∂u₀/∂ψ = u₀ / ψ` in the scale model for `ψ ≠ 0`. -/
theorem alpha₀_scale {ψ : ℝ} (hψ : ψ ≠ 0) (u₀ : ℝ) : alpha₀ gScale ψ u₀ = u₀ / ψ := by
  rw [alpha₀_def]; exact (hasDerivAt_gScale_smul hψ u₀).deriv

/-- Antisymmetry `a(ψ, u₁, u₀) = -a(ψ, u₀, u₁)` in the scale model for `ψ ≠ 0`. -/
theorem groupSymmA_scale {ψ : ℝ} (hψ : ψ ≠ 0) (u₁ u₀ : ℝ) :
    groupSymmA gScale ψ u₁ u₀ = -groupSymmA gScale ψ u₀ u₁ := by
  rw [groupSymmA_def, groupSymmA_def, alpha₁_scale hψ, alpha₀_scale hψ,
    alpha₁_scale hψ, alpha₀_scale hψ]
  ring

/-- Jacobian derivative identities `(∂/∂ψ |∂u₁/∂y₁|) |∂u₀/∂y₀| = -1 / ψ = -(∂/∂ψ |∂u₀/∂y₀|)
|∂u₁/∂y₁|` and `c(ψ, u₁, u₀) = 0 = -c(ψ, u₀, u₁)` in the scale model for `ψ > 0`. -/
theorem groupSymmC_scale {ψ : ℝ} (hψ : 0 < ψ) (u₁ u₀ : ℝ) :
    deriv (fun ψ' : ℝ ↦ 1 / ψ') ψ * ψ = -1 / ψ ∧
    deriv (fun ψ' : ℝ ↦ ψ') ψ * (1 / ψ) = 1 / ψ ∧
    groupSymmC gScale (fun ψ' _ ↦ 1 / ψ') (fun ψ' _ ↦ ψ') ψ u₁ u₀ = 0 ∧
    groupSymmC gScale (fun ψ' _ ↦ 1 / ψ') (fun ψ' _ ↦ ψ') ψ u₁ u₀ =
      -groupSymmC gScale (fun ψ' _ ↦ 1 / ψ') (fun ψ' _ ↦ ψ') ψ u₀ u₁ := by
  have hne : ψ ≠ 0 := hψ.ne'
  have hd1 : deriv (fun ψ' : ℝ ↦ 1 / ψ') ψ = -(ψ ^ 2)⁻¹ := by
    rw [show (fun ψ' : ℝ ↦ 1 / ψ') = Inv.inv from funext one_div, (hasDerivAt_inv hne).deriv]
  have hp1 : deriv (fun ψ' : ℝ ↦ 1 / ψ') ψ * ψ = -1 / ψ := by rw [hd1]; field_simp
  have hp0 : deriv (fun ψ' : ℝ ↦ ψ') ψ * (1 / ψ) = 1 / ψ := by
    have hd0 : deriv (fun ψ' : ℝ ↦ ψ') ψ = 1 := (hasDerivAt_id ψ).deriv
    rw [hd0, one_mul]
  have hc0 : ∀ a b : ℝ,
      groupSymmC gScale (fun ψ' _ ↦ 1 / ψ') (fun ψ' _ ↦ ψ') ψ a b = 0 := fun a b ↦ by
    rw [groupSymmC_def, hp1, hp0]; ring
  exact ⟨hp1, hp0, hc0 u₁ u₀, by rw [hc0 u₁ u₀, hc0 u₀ u₁, neg_zero]⟩

/-- Characterization of `ψ`-symmetric parametrization (`eqSymmPairScale`, `main.tex:317-320`)
in a positive scale model (`ψ > 0`): `IsPsiSymmetricParam` under `ψ ↦ gScale ψ.1` with
Jacobians `1 / ψ.1` and `ψ.1` holds if and only if
`f₁ (γ * ψ) y₁ = fU γ (y₁ / ψ) * (1 / ψ)` and `f₀ (γ / ψ) y₀ = fU γ (y₀ * ψ) * ψ` for all
`ψ > 0` and `γ, y₁, y₀ : ℝ`. -/
theorem eqSymmPairScale_iff (f₁ f₀ fU : ℝ → ℝ → ℝ) :
    IsPsiSymmetricParam (fun ψ : {ψ : ℝ | 0 < ψ} ↦ gScale ψ.1) f₁ f₀ fU
        (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ 1 / ψ.1)
        (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ ψ.1) ↔
      (∀ ψ : ℝ, 0 < ψ → ∀ γ y₁ : ℝ, f₁ (γ * ψ) y₁ = fU γ (y₁ / ψ) * (1 / ψ)) ∧
      (∀ ψ : ℝ, 0 < ψ → ∀ γ y₀ : ℝ, f₀ (γ / ψ) y₀ = fU γ (y₀ * ψ) * ψ) := by
  rw [isPsiSymmetricParam_iff]
  constructor
  · rintro ⟨_, _, _, h1, h0⟩
    refine ⟨fun ψ hψ γ y₁ ↦ ?_, fun ψ hψ γ y₀ ↦ ?_⟩
    · have h := h1 ⟨ψ, hψ⟩ γ y₁
      rwa [gScale_smul hψ.ne', gScale_inv_smul hψ.ne', mul_comm ψ γ, ← div_eq_inv_mul] at h
    · have h := h0 ⟨ψ, hψ⟩ γ y₀
      rwa [gScale_inv_smul hψ.ne', gScale_smul hψ.ne', ← div_eq_inv_mul, mul_comm ψ y₀] at h
  · rintro ⟨h1, h0⟩
    refine ⟨fun ψ _ ↦ one_div_pos.mpr ψ.2, fun ψ _ ↦ ψ.2,
      fun ψ _ _ ↦ div_mul_cancel₀ 1 ψ.2.ne', ?_, ?_⟩
    · intro ψ γ y₁
      have hψ : 0 < ψ.1 := ψ.2
      rw [gScale_smul hψ.ne', gScale_inv_smul hψ.ne', mul_comm ψ.1 γ, ← div_eq_inv_mul]
      exact h1 ψ.1 hψ γ y₁
    · intro ψ γ y₀
      have hψ : 0 < ψ.1 := ψ.2
      rw [gScale_inv_smul hψ.ne', gScale_smul hψ.ne', ← div_eq_inv_mul, mul_comm ψ.1 y₀]
      exact h0 ψ.1 hψ γ y₀

/-- Scale-model instance of `exLocScale` on `{ψ : ℝ | 0 < ψ}`: every `ψ`-symmetric scale model
with positive differentiable baseline density `fU` induces an antisymmetric score derivative. -/
theorem exLocScale_scale {Γ : Type*} [MulAction ℝˣ Γ]
    {f₁ f₀ fU : Γ → ℝ → ℝ} {𝒴s : Set ℝ}
    (hsym : IsPsiSymmetricParam (fun ψ : {ψ : ℝ | 0 < ψ} ↦ gScale ψ.1) f₁ f₀ fU
      (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ 1 / ψ.1)
      (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ ψ.1))
    (hfU_pos : ∀ γ : Γ, ∀ u ∈ 𝒴s, 0 < fU γ u)
    (hfU_diff : ∀ γ : Γ, ∀ u ∈ 𝒴s, DifferentiableAt ℝ (fU γ) u) :
    ∀ ψ ∈ ({ψ : ℝ | 0 < ψ} : Set ℝ), ∀ γ : Γ, ∀ u₁ ∈ 𝒴s, ∀ u₀ ∈ 𝒴s,
      logLikDeriv gScale f₁ f₀ ψ γ (gScale ψ • u₁) ((gScale ψ)⁻¹ • u₀) =
        -logLikDeriv gScale f₁ f₀ ψ γ (gScale ψ • u₀) ((gScale ψ)⁻¹ • u₁) :=
  propGroup_sufficient_on isOpen_Ioi hsym hfU_pos hfU_diff
    (fun ψ hψ u _ ↦ (hasDerivAt_gScale_inv_smul hψ.ne' u).differentiableAt)
    (fun ψ hψ u _ ↦ (hasDerivAt_gScale_smul hψ.ne' u).differentiableAt)
    (fun ψ hψ _ _ ↦ by
      rw [show (fun ψ' : ℝ ↦ 1 / ψ') = Inv.inv from funext one_div]
      exact (hasDerivAt_inv hψ.ne').differentiableAt)
    (fun _ _ _ _ ↦ differentiableAt_id)
    (fun _ hψ u₁ _ u₀ _ ↦ groupSymmA_scale hψ.ne' u₁ u₀)
    (fun _ hψ u₁ _ u₀ _ ↦ (groupSymmC_scale hψ u₁ u₀).2.2.2)

/-- Exponential scale family `|(γ⁻¹ : ℝ)| * exp(-(γ⁻¹ • u))` generated by the standard exponential
baseline `exp(-u)` at `γ = 1`. -/
noncomputable def expScale (γ : ℝˣ) (u : ℝ) : ℝ := |(γ⁻¹ : ℝ)| * Real.exp (-(γ⁻¹ • u))

/-- Definition lemma for `expScale`. -/
theorem expScale_def (γ : ℝˣ) (u : ℝ) :
    expScale γ u = |(γ⁻¹ : ℝ)| * Real.exp (-(γ⁻¹ • u)) := by rfl

/-- At unit scale `γ = 1`, `expScale 1 u` coincides with `exp(-u)`. -/
@[simp]
theorem expScale_one (u : ℝ) : expScale 1 u = Real.exp (-u) := by simp [expScale]

/-- Concrete exponential scale-family witness for `exLocScale_scale` on `𝒴s = {u : ℝ | 0 < u}`. -/
theorem exLocScale_scale_exp_witness :
    (∀ (γ : ℝˣ) (u : ℝ), 0 < expScale γ u) ∧
    (∀ (γ : ℝˣ) (u : ℝ), DifferentiableAt ℝ (expScale γ) u) ∧
    IsPsiSymmetricParam (fun ψ : {ψ : ℝ | 0 < ψ} ↦ gScale ψ.1)
      expScale expScale expScale
      (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ 1 / ψ.1)
      (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ ψ.1) ∧
    (∀ ψ ∈ ({ψ : ℝ | 0 < ψ} : Set ℝ), ∀ γ : ℝˣ,
      ∀ u₁ ∈ ({u : ℝ | 0 < u} : Set ℝ), ∀ u₀ ∈ ({u : ℝ | 0 < u} : Set ℝ),
        logLikDeriv gScale expScale expScale ψ γ (gScale ψ • u₁) ((gScale ψ)⁻¹ • u₀) =
          -logLikDeriv gScale expScale expScale ψ γ (gScale ψ • u₀) ((gScale ψ)⁻¹ • u₁)) := by
  have hpos : ∀ (γ : ℝˣ) (u : ℝ), 0 < expScale γ u := fun γ u ↦
    mul_pos (abs_pos.mpr (inv_ne_zero (Units.ne_zero γ))) (Real.exp_pos _)
  have hdiff : ∀ (γ : ℝˣ) (u : ℝ), DifferentiableAt ℝ (expScale γ) u := fun γ u ↦ by
    unfold expScale; simp only [Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul]
    exact (Real.differentiable_exp.differentiableAt.comp u
      ((differentiableAt_id.const_mul (γ : ℝ)⁻¹).neg)).const_mul _
  have hsym : IsPsiSymmetricParam (fun ψ : {ψ : ℝ | 0 < ψ} ↦ gScale ψ.1)
      expScale expScale expScale
      (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ 1 / ψ.1)
      (fun ψ : {ψ : ℝ | 0 < ψ} ↦ fun _ ↦ ψ.1) := by
    rw [isPsiSymmetricParam_iff]
    refine ⟨fun ψ _ ↦ one_div_pos.mpr ψ.2, fun ψ _ ↦ ψ.2,
      fun ψ _ _ ↦ div_mul_cancel₀ 1 ψ.2.ne', ?_, ?_⟩
    · intro ψ γ y₁
      have hψ : (0 : ℝ) < ψ.1 := ψ.2
      change expScale (gScale ψ.1 * γ) y₁ = expScale γ ((gScale ψ.1)⁻¹ • y₁) * (1 / ψ.1)
      simp only [expScale, Units.smul_def, smul_eq_mul, Units.val_mul,
        Units.val_inv_eq_inv_val, mul_inv_rev, gScale_coe hψ.ne', abs_mul,
        abs_of_pos (inv_pos.mpr hψ), one_div, mul_assoc]
      ring
    · intro ψ γ y₀
      have hψ : (0 : ℝ) < ψ.1 := ψ.2
      change expScale ((gScale ψ.1)⁻¹ * γ) y₀ = expScale γ (gScale ψ.1 • y₀) * ψ.1
      simp only [expScale, Units.smul_def, smul_eq_mul, Units.val_mul,
        Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv, gScale_coe hψ.ne', abs_mul,
        abs_of_pos hψ, mul_assoc]
      ring
  exact ⟨hpos, hdiff, hsym,
    exLocScale_scale hsym (fun γ u _ ↦ hpos γ u) (fun γ u _ ↦ hdiff γ u)⟩

end LocationAndScaleExamples

section CircleRotationExample

/-- Planar counterclockwise rotation matrix by angle `ψ`. -/
noncomputable def rot2 (ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ]

/-- Definition lemma for `rot2`. -/
theorem rot2_def (ψ : ℝ) :
    rot2 ψ = !![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ] := by rfl

/-- `rot2 ψ` belongs to `SO(2)`. -/
theorem rot2_mem_specialOrthogonalGroup (ψ : ℝ) :
    rot2 ψ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [rot2_def, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  exact ⟨rfl, by ring, by linarith [Real.cos_sq_add_sin_sq ψ]⟩

/-- Planar rotation by angle `ψ` as an element of `SO(2)`. -/
noncomputable def rot2SO (ψ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨rot2 ψ, rot2_mem_specialOrthogonalGroup ψ⟩

/-- Underlying matrix of `rot2SO ψ`. -/
@[simp]
theorem rot2SO_coe (ψ : ℝ) : (rot2SO ψ).1 = rot2 ψ := by rfl

/-- Addition law `rot2SO ψ * rot2SO γ = rot2SO (ψ + γ)` in `SO(2)`. -/
theorem rot2SO_mul (ψ γ : ℝ) : rot2SO ψ * rot2SO γ = rot2SO (ψ + γ) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse law `(rot2SO ψ)⁻¹ = rot2SO (-ψ)` in `SO(2)`. -/
theorem rot2SO_inv (ψ : ℝ) : (rot2SO ψ)⁻¹ = rot2SO (-ψ) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2_def, Real.cos_neg, Real.sin_neg, so_coe_inv]

/-- `2π`-periodicity representation `(rot2SO ψ)⁻¹ = rot2SO (-ψ + 2π)` in `SO(2)`. -/
theorem rot2SO_two_pi_sub (ψ : ℝ) : (rot2SO ψ)⁻¹ = rot2SO (-ψ + 2 * Real.pi) := by
  rw [rot2SO_inv]; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Explicit coordinates of `u₁ = (rot2SO ψ)⁻¹ • y₁` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem rot2SO_inv_smul_coords (ψ : ℝ) (y₁ : EuclideanSpace ℝ (Fin 2)) :
    ((rot2SO ψ)⁻¹ • y₁) 0 = y₁ 0 * Real.cos ψ + y₁ 1 * Real.sin ψ ∧
    ((rot2SO ψ)⁻¹ • y₁) 1 = -y₁ 0 * Real.sin ψ + y₁ 1 * Real.cos ψ := by
  rw [rot2SO_inv]
  constructor <;> simp [rot2_def, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg] <;> ring

/-- Explicit coordinates of `u₀ = rot2SO ψ • y₀` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem rot2SO_smul_coords (ψ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    (rot2SO ψ • y₀) 0 = y₀ 0 * Real.cos ψ - y₀ 1 * Real.sin ψ ∧
    (rot2SO ψ • y₀) 1 = y₀ 0 * Real.sin ψ + y₀ 1 * Real.cos ψ := by
  constructor <;> simp [rot2_def, Fin.sum_univ_two] <;> ring

/-- Unit Jacobian determinant `|cos² ψ + sin² ψ| = 1` for `rot2 ψ` and `(rot2 ψ)ᵀ`. -/
theorem rot2_abs_det (ψ : ℝ) :
    |Real.cos ψ ^ 2 + Real.sin ψ ^ 2| = 1 ∧
    |(rot2 ψ).det| = 1 ∧
    |(rot2 ψ)ᵀ.det| = 1 := by
  have hcs : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hdet : (rot2 ψ).det = 1 := by
    rw [rot2_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hcs]
  exact ⟨by rw [hcs, abs_one], by rw [hdet, abs_one], by rw [Matrix.det_transpose, hdet, abs_one]⟩

/-- Vanishing and antisymmetry of `groupSymmC` in the `SO(2)` rotation model. -/
theorem groupSymmC_rot2SO (ψ : ℝ) (u₁ u₀ : EuclideanSpace ℝ (Fin 2)) :
    groupSymmC rot2SO (fun ψ' _ ↦ |(rot2 ψ')ᵀ.det|) (fun ψ' _ ↦ |(rot2 ψ').det|) ψ u₁ u₀ = 0 ∧
    groupSymmC rot2SO (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₁ u₀ = 0 ∧
    groupSymmC rot2SO (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₁ u₀ =
      -groupSymmC rot2SO (fun _ _ ↦ 1) (fun _ _ ↦ 1) ψ u₀ u₁ := by
  have h0 : (fun ψ' : ℝ ↦ |(rot2 ψ').det|) = fun _ ↦ 1 :=
    funext fun ψ' ↦ (rot2_abs_det ψ').2.1
  simp [groupSymmC_def, Matrix.det_transpose, h0]

private lemma hasDerivAt_rot2SO_inv_smul (ψ : ℝ) (u₁ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun ψ' ↦ (rot2SO ψ')⁻¹ • (rot2SO ψ • u₁))
      ((rot2SO (Real.pi / 2))⁻¹ • u₁) ψ := by
  have hfun : (fun ψ' ↦ (rot2SO ψ')⁻¹ • (rot2SO ψ • u₁)) =
      fun ψ' ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (rot2 (ψ - ψ') *ᵥ EuclideanSpace.equiv (Fin 2) ℝ u₁) := by
    ext ψ' : 1
    rw [← mul_smul, rot2SO_inv, rot2SO_mul, show -ψ' + ψ = ψ - ψ' by ring]
    rfl
  have htarget : (rot2SO (Real.pi / 2))⁻¹ • u₁ =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (rot2 (-(Real.pi / 2)) *ᵥ EuclideanSpace.equiv (Fin 2) ℝ u₁) := by
    rw [rot2SO_inv]
    rfl
  rw [hfun, htarget]
  refine hasDerivAt_equiv_symm_mulVec (fun i j ↦ ?_) (EuclideanSpace.equiv (Fin 2) ℝ u₁)
  have hsub : HasDerivAt (fun ψ' : ℝ ↦ ψ - ψ') (-1) ψ := by
    simpa using (hasDerivAt_const ψ ψ).fun_sub (hasDerivAt_id ψ)
  fin_cases i <;> fin_cases j
  · simpa [rot2_def, sub_self, Real.cos_pi_div_two] using hsub.cos
  · simpa [rot2_def, sub_self, Real.sin_pi_div_two] using hsub.sin.fun_neg
  · simpa [rot2_def, sub_self, Real.sin_pi_div_two] using hsub.sin
  · simpa [rot2_def, sub_self, Real.cos_pi_div_two] using hsub.cos

private lemma hasDerivAt_rot2SO_smul (ψ : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun ψ' ↦ rot2SO ψ' • ((rot2SO ψ)⁻¹ • u₀))
      (rot2SO (Real.pi / 2) • u₀) ψ := by
  have hfun : (fun ψ' ↦ rot2SO ψ' • ((rot2SO ψ)⁻¹ • u₀)) =
      fun ψ' ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (rot2 (ψ' - ψ) *ᵥ EuclideanSpace.equiv (Fin 2) ℝ u₀) := by
    ext ψ' : 1
    rw [← mul_smul, rot2SO_inv, rot2SO_mul, show ψ' + -ψ = ψ' - ψ by ring]
    rfl
  rw [hfun]
  refine hasDerivAt_equiv_symm_mulVec (fun i j ↦ ?_) (EuclideanSpace.equiv (Fin 2) ℝ u₀)
  have hsub : HasDerivAt (fun ψ' : ℝ ↦ ψ' - ψ) 1 ψ := by
    simpa using (hasDerivAt_id ψ).sub_const ψ
  fin_cases i <;> fin_cases j
  · simpa [rot2_def, sub_self, Real.cos_pi_div_two] using hsub.cos
  · simpa [rot2_def, sub_self, Real.sin_pi_div_two] using hsub.sin.fun_neg
  · simpa [rot2_def, sub_self, Real.sin_pi_div_two] using hsub.sin
  · simpa [rot2_def, sub_self, Real.cos_pi_div_two] using hsub.cos

/-- Exact derivative `∂u₁/∂ψ = (rot2SO (π / 2))⁻¹ • u₁` in the `SO(2)` rotation model. -/
theorem alpha₁_rot2SO (ψ : ℝ) (u₁ : EuclideanSpace ℝ (Fin 2)) :
    alpha₁ rot2SO ψ u₁ = (rot2SO (Real.pi / 2))⁻¹ • u₁ := by
  rw [alpha₁_def]; exact (hasDerivAt_rot2SO_inv_smul ψ u₁).deriv

/-- Explicit `y₁`-coordinate form of `∂u₁/∂ψ` when `u₁ = (rot2SO ψ)⁻¹ • y₁`. -/
theorem alpha₁_rot2SO_coords (ψ : ℝ) (y₁ : EuclideanSpace ℝ (Fin 2)) :
    (alpha₁ rot2SO ψ ((rot2SO ψ)⁻¹ • y₁)) 0 = -y₁ 0 * Real.sin ψ + y₁ 1 * Real.cos ψ ∧
    (alpha₁ rot2SO ψ ((rot2SO ψ)⁻¹ • y₁)) 1 = -y₁ 0 * Real.cos ψ - y₁ 1 * Real.sin ψ := by
  rw [alpha₁_rot2SO]
  have hc := rot2SO_inv_smul_coords ψ y₁
  have hp := rot2SO_inv_smul_coords (Real.pi / 2) ((rot2SO ψ)⁻¹ • y₁)
  rw [hp.1, hp.2, hc.1, hc.2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  constructor <;> ring

/-- Exact derivative `∂u₀/∂ψ = rot2SO (π / 2) • u₀` in the `SO(2)` rotation model. -/
theorem alpha₀_rot2SO (ψ : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) :
    alpha₀ rot2SO ψ u₀ = rot2SO (Real.pi / 2) • u₀ := by
  rw [alpha₀_def]; exact (hasDerivAt_rot2SO_smul ψ u₀).deriv

/-- Explicit `y₀`-coordinate form of `∂u₀/∂ψ` when `u₀ = rot2SO ψ • y₀`. -/
theorem alpha₀_rot2SO_coords (ψ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    (alpha₀ rot2SO ψ (rot2SO ψ • y₀)) 0 = -y₀ 0 * Real.sin ψ - y₀ 1 * Real.cos ψ ∧
    (alpha₀ rot2SO ψ (rot2SO ψ • y₀)) 1 = y₀ 0 * Real.cos ψ - y₀ 1 * Real.sin ψ := by
  rw [alpha₀_rot2SO]
  have hc := rot2SO_smul_coords ψ y₀
  have hp := rot2SO_smul_coords (Real.pi / 2) (rot2SO ψ • y₀)
  rw [hp.1, hp.2, hc.1, hc.2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  constructor <;> ring

/-- Antisymmetry `a(ψ, u₁, u₀) = -a(ψ, u₀, u₁)` in the `SO(2)` rotation model. -/
theorem groupSymmA_rot2SO (ψ : ℝ) (u₁ u₀ : EuclideanSpace ℝ (Fin 2)) :
    groupSymmA rot2SO ψ u₁ u₀ = -groupSymmA rot2SO ψ u₀ u₁ := by
  have hcancel : ∀ u : EuclideanSpace ℝ (Fin 2),
      (rot2SO (Real.pi / 2))⁻¹ • u + rot2SO (Real.pi / 2) • u = 0 := fun u ↦ by
    ext i; rw [rot2SO_inv]
    fin_cases i <;> simp [rot2_def, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [groupSymmA_def, groupSymmA_def, alpha₁_rot2SO, alpha₀_rot2SO, alpha₁_rot2SO,
    alpha₀_rot2SO, eq_neg_of_add_eq_zero_left (hcancel u₁),
    eq_neg_of_add_eq_zero_left (hcancel u₀)]
  abel

/-- `SO(2)` rotation-model theorem (`exCircle2`): every `ψ`-symmetric planar rotation model with
positive differentiable baseline density `fU` induces an antisymmetric score derivative. -/
theorem exCircle2 {Γ : Type*} [MulAction (Matrix.specialOrthogonalGroup (Fin 2) ℝ) Γ]
    {f₁ f₀ fU : Γ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsym : IsPsiSymmetricParam rot2SO f₁ f₀ fU (fun _ _ ↦ 1) (fun _ _ ↦ 1))
    (hfU_pos : ∀ γ u, 0 < fU γ u)
    (hfU_diff : ∀ γ u, DifferentiableAt ℝ (fU γ) u) :
    IsAntisymmetricScore rot2SO (logLikDeriv rot2SO f₁ f₀) :=
  propGroup_sufficient hsym hfU_pos hfU_diff
    (fun ψ u ↦ (hasDerivAt_rot2SO_inv_smul ψ u).differentiableAt)
    (fun ψ u ↦ (hasDerivAt_rot2SO_smul ψ u).differentiableAt)
    (fun _ _ ↦ differentiableAt_const 1)
    (fun _ _ ↦ differentiableAt_const 1)
    groupSymmA_rot2SO
    (fun ψ u₁ u₀ ↦ (groupSymmC_rot2SO ψ u₁ u₀).2.2)

/-- Unnormalized von Mises–Fisher kernel `exp(κ (u₀ γ₀ + u₁ γ₁))` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vonMises2 (κ : ℝ) (γ u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (κ * (u 0 * γ 0 + u 1 * γ 1))

/-- Definition lemma for `vonMises2`. -/
theorem vonMises2_def (κ : ℝ) (γ u : EuclideanSpace ℝ (Fin 2)) :
    vonMises2 κ γ u = Real.exp (κ * (u 0 * γ 0 + u 1 * γ 1)) := by rfl

/-- Concrete von Mises–Fisher witness for `exCircle2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exCircle2_vonMises_witness (κ : ℝ) :
    (∀ γ u, 0 < vonMises2 κ γ u) ∧
    (∀ γ u, DifferentiableAt ℝ (vonMises2 κ γ) u) ∧
    IsPsiSymmetricParam rot2SO (vonMises2 κ) (vonMises2 κ) (vonMises2 κ)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
    IsAntisymmetricScore rot2SO (logLikDeriv rot2SO (vonMises2 κ) (vonMises2 κ)) := by
  have hpos : ∀ γ u, 0 < vonMises2 κ γ u := fun _ _ ↦ Real.exp_pos _
  have hdiff : ∀ γ u, DifferentiableAt ℝ (vonMises2 κ γ) u := fun γ u ↦ by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hlin : DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ κ * (p0 x * γ 0 + p1 x * γ 1)) u :=
      (((p0.differentiableAt.mul_const (γ 0)).add
        (p1.differentiableAt.mul_const (γ 1))).const_mul κ)
    exact Real.differentiable_exp.differentiableAt.comp u hlin
  have hsym : IsPsiSymmetricParam rot2SO (vonMises2 κ) (vonMises2 κ) (vonMises2 κ)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    rw [isPsiSymmetricParam_iff]
    refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ mul_one 1, ?_, ?_⟩
    · intro ψ γ y₁
      have hcγ := rot2SO_smul_coords ψ γ; have hcy := rot2SO_inv_smul_coords ψ y₁
      rw [vonMises2_def, vonMises2_def, mul_one, hcγ.1, hcγ.2, hcy.1, hcy.2]
      congr 1; ring
    · intro ψ γ y₀
      have hcγ := rot2SO_inv_smul_coords ψ γ; have hcy := rot2SO_smul_coords ψ y₀
      rw [vonMises2_def, vonMises2_def, mul_one, hcγ.1, hcγ.2, hcy.1, hcy.2]
      congr 1; ring
  exact ⟨hpos, hdiff, hsym, exCircle2 hsym hpos hdiff⟩

end CircleRotationExample

end

end Papers.arxiv_2402_05708
