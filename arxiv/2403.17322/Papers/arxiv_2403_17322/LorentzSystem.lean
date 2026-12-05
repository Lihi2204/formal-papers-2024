module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yexin Li, Ping Jiang, Haochen Li, "A novel
   directly energy-preserving method for charged particle dynamics", arXiv:2403.17322 (v1),
   https://arxiv.org/abs/2403.17322, DOI: https://doi.org/10.1016/j.cam.2024.115869. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Non-Canonical Hamiltonian Formulation of the Lorentz Force System

Coordinate-space and phase-space formulations of the Newton–Lorentz equation on
$\mathbb{R}^3 \times \mathbb{R}^3 \cong \mathbb{R}^6$: skew-symmetry of the Lorentz Poisson matrix,
equivalence of second-order, first-order, and non-canonical Hamiltonian ODEs, energy conservation
along trajectories and globally Lipschitz flows, $C^k$ regularity and ball-bound transfer lemmas,
and a uniform-field harmonic oscillator witness.

## Main declarations

- **Magnetic matrix**: `lorentzMagMatrix`, `lorentzMagMatrix_eq_neg_crossProductMatrix`,
  `lorentzMagMatrix_transpose`, `lorentzMagMatrix_mulVec`.
- **Phase space**: `phasePos`, `phaseVel`, `phaseEquiv`, `phasePos_phaseEquiv`,
  `phaseVel_phaseEquiv`, `phaseEquiv_phasePos_phaseVel`, `phaseEquiv_symm_apply`,
  `norm_phaseEquiv_eq`, `contDiff_phaseEquiv`, `contDiff_phasePos`, `contDiff_phaseVel`.
- **Skew matrix & Hamiltonian**: `lorentzSkewMatrix`, `lorentzSkewMatrix_mulVec`,
  `isSkewSymmetricOperatorField_lorentzSkewMatrix`, `lorentzHamiltonian`,
  `grad_lorentzHamiltonian`, `noncanonicalHamiltonianVec_lorentzSkewMatrix`.
- **ODEs & conservation**: `hasDerivAt_lorentzSecondOrder_iff_firstOrder`,
  `hasDerivAt_deriv_lorentz_iff`, `forall_hasDerivAt_deriv_lorentz_iff_exists`,
  `hasDerivAt_firstOrder_iff_hamiltonian`, `hasDerivWithinAt_lorentzHamiltonian_eq_zero`,
  `lorentzHamiltonian_eq_of_isPreconnected`, `lorentzHamiltonian_eq_initial_of_isPreconnected`,
  `lorentzHamiltonian_flowOfLipschitz`.
- **Regularity & ball bounds**: `contDiffOn_lorentzSkewMatrix`,
  `contDiffOn_lorentzHamiltonian`, `contDiffOn_grad_lorentzHamiltonian`,
  `contDiffOn_noncanonicalHamiltonianVec_lorentzSkewMatrix`,
  `norm_lorentzSkewMatrix_mulVec_le`, `norm_lorentzSkewMatrix_mulVec_sub_le`,
  `norm_grad_lorentzHamiltonian`, `norm_grad_lorentzHamiltonian_sub`,
  `norm_lorentzSkewMatrix_mulVec_le_of_ball`,
  `norm_lorentzSkewMatrix_mulVec_sub_le_of_ball`,
  `norm_grad_lorentzHamiltonian_le_of_ball`,
  `lipschitzOnWith_grad_lorentzHamiltonian_ball`,
  `norm_noncanonicalHamiltonianVec_lorentzSkewMatrix_le_of_ball`,
  `lipschitzOnWith_noncanonicalHamiltonianVec_lorentzSkewMatrix_ball`.
- **Witness**: `uniformMagField`, `harmonicPotential`, `grad_harmonicPotential`,
  `lipschitzWith_lorentzVec_uniformHarmonic`, `uniformHarmonic_flowOfLipschitz_conserves`,
  `uniformHarmonic_flowOfLipschitz_nontrivial`.

## Source correspondence

From `arXiv:2403.17322v1`, `DG-20240228.tex`, Section 2:
- `\eqref{eq:3s1}`: `hasDerivAt_lorentzSecondOrder_iff_firstOrder`,
  `hasDerivAt_deriv_lorentz_iff`, `forall_hasDerivAt_deriv_lorentz_iff_exists`.
- `\eqref{eq:3s2}`–`\eqref{eq:3s4}`: `lorentzMagMatrix` ($\mathbf{S}(\mathbf{x})$),
  `lorentzHamiltonian_eq_initial_of_isPreconnected`.
- `\eqref{eq:3s5}`: `lorentzSkewMatrix` ($K(\mathbf{z})$), `lorentzHamiltonian` ($H(\mathbf{z})$),
  and `hasDerivAt_firstOrder_iff_hamiltonian`.
- `\eqref{eq:3s6}`: `hasDerivWithinAt_lorentzHamiltonian_eq_zero`,
  `lorentzHamiltonian_eq_of_isPreconnected`, `lorentzHamiltonian_flowOfLipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17322

open PaperLib
open Dynamics
open scoped ContDiff Matrix NNReal Topology

/-! ### Magnetic skew-symmetric matrix -/

section MagneticMatrix

variable (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- The $3 \times 3$ skew-symmetric magnetic matrix $\mathbf{S}(\mathbf{x})$ satisfying
$\mathbf{S}(\mathbf{x})\mathbf{v} = \mathbf{v} \times \mathbf{B}(\mathbf{x})$. -/
def lorentzMagMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => B x 2 | 0, 2 => -B x 1 | 1, 0 => -B x 2
    | 1, 2 => B x 0 | 2, 0 => B x 1  | 2, 1 => -B x 0 | _, _ => 0
theorem lorentzMagMatrix_def :
    lorentzMagMatrix B x = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => B x 2 | 0, 2 => -B x 1 | 1, 0 => -B x 2
      | 1, 2 => B x 0 | 2, 0 => B x 1  | 2, 1 => -B x 0 | _, _ => 0 := rfl
@[simp, grind =] theorem lorentzMagMatrix_apply (i j : Fin 3) :
    lorentzMagMatrix B x i j = match i, j with
      | 0, 1 => B x 2 | 0, 2 => -B x 1 | 1, 0 => -B x 2
      | 1, 2 => B x 0 | 2, 0 => B x 1  | 2, 1 => -B x 0 | _, _ => 0 := rfl

/-- `lorentzMagMatrix B x` equals `-TauCeti.crossProductMatrix ℝ (B x)`. -/
theorem lorentzMagMatrix_eq_neg_crossProductMatrix :
    lorentzMagMatrix B x = -TauCeti.crossProductMatrix ℝ (B x) := by
  ext i j; rw [Matrix.neg_apply, TauCeti.crossProductMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `lorentzMagMatrix B x` is skew-symmetric: $\mathbf{S}(\mathbf{x})^\top =
-\mathbf{S}(\mathbf{x})$. -/
@[simp] theorem lorentzMagMatrix_transpose : (lorentzMagMatrix B x)ᵀ = -lorentzMagMatrix B x := by
  rw [lorentzMagMatrix_eq_neg_crossProductMatrix, Matrix.transpose_neg,
    TauCeti.transpose_crossProductMatrix]

/-- Multiplying `lorentzMagMatrix B x` by `v` yields `v ⨯₃ B x`. -/
@[simp] theorem lorentzMagMatrix_mulVec (v : Fin 3 → ℝ) :
    (lorentzMagMatrix B x).mulVec v = v ⨯₃ B x := by
  rw [lorentzMagMatrix_eq_neg_crossProductMatrix, Matrix.neg_mulVec,
    TauCeti.crossProductMatrix_mulVec, cross_anticomm]

end MagneticMatrix

/-! ### Phase-space splitting and linear isometry -/

section PhaseSpace

/-- Position projection $\mathbf{z} \mapsto \mathbf{x} \in \mathbb{R}^3$ on `Fin 6 → ℝ`. -/
def phasePos (z : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ z ⟨i.1, by omega⟩
theorem phasePos_def (z : Fin 6 → ℝ) : phasePos z = fun i ↦ z ⟨i.1, by omega⟩ := rfl
@[simp, grind =] theorem phasePos_apply (z : Fin 6 → ℝ) (i : Fin 3) :
    phasePos z i = z ⟨i.1, by omega⟩ := rfl

/-- Velocity projection $\mathbf{z} \mapsto \mathbf{v} \in \mathbb{R}^3$ on `Fin 6 → ℝ`. -/
def phaseVel (z : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ z ⟨i.1 + 3, by omega⟩
theorem phaseVel_def (z : Fin 6 → ℝ) : phaseVel z = fun i ↦ z ⟨i.1 + 3, by omega⟩ := rfl
@[simp, grind =] theorem phaseVel_apply (z : Fin 6 → ℝ) (i : Fin 3) :
    phaseVel z i = z ⟨i.1 + 3, by omega⟩ := rfl

/-- Canonical linear equivalence `((Fin 3 → ℝ) × (Fin 3 → ℝ)) ≃ₗ[ℝ] (Fin 6 → ℝ)` sending
$(\mathbf{x}, \mathbf{v})$ to $(x_0, x_1, x_2, v_0, v_1, v_2)$. -/
def phaseEquiv : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun p k := if hk : k.1 < 3 then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - 3, by omega⟩
  invFun z := (phasePos z, phaseVel z)
  left_inv p := by
    ext i
    · simp only [phasePos_apply, Fin.is_lt, ↓reduceDIte]
    · simp only [phaseVel_apply, show ¬(i.1 + 3 < 3) by omega, ↓reduceDIte, Nat.add_sub_cancel]
  right_inv z := by
    ext k; dsimp only; split_ifs with hk
    · rfl
    · simp only [phaseVel_apply]; congr 1; exact Fin.ext (by dsimp; omega)
  map_add' p q := by ext k; by_cases hk : k.1 < 3 <;> simp [hk]
  map_smul' c p := by ext k; by_cases hk : k.1 < 3 <;> simp [hk]

theorem phaseEquiv_apply (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (k : Fin 6) :
    phaseEquiv p k = if hk : k.1 < 3 then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - 3, by omega⟩ := rfl
@[simp, grind =] theorem phasePos_phaseEquiv (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    phasePos (phaseEquiv p) = p.1 := by
  ext i; simp only [phasePos_apply, phaseEquiv_apply, Fin.is_lt, ↓reduceDIte]
@[simp, grind =] theorem phaseVel_phaseEquiv (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    phaseVel (phaseEquiv p) = p.2 := by
  ext i; simp only [phaseVel_apply, phaseEquiv_apply, show ¬(i.1 + 3 < 3) by omega, ↓reduceDIte,
    Nat.add_sub_cancel]
@[simp, grind =] theorem phaseEquiv_phasePos_phaseVel (z : Fin 6 → ℝ) :
    phaseEquiv (phasePos z, phaseVel z) = z := phaseEquiv.right_inv z
@[simp, grind =] theorem phaseEquiv_symm_apply (z : Fin 6 → ℝ) :
    phaseEquiv.symm z = (phasePos z, phaseVel z) := rfl

/-- `phasePos` is norm-nonincreasing under the $\ell^\infty$ norm. -/
theorem norm_phasePos_le (z : Fin 6 → ℝ) : ‖phasePos z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ norm_le_pi_norm z ⟨i.1, by omega⟩

/-- `phaseVel` is norm-nonincreasing under the $\ell^\infty$ norm. -/
theorem norm_phaseVel_le (z : Fin 6 → ℝ) : ‖phaseVel z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ norm_le_pi_norm z ⟨i.1 + 3, by omega⟩

/-- `phaseEquiv` is an isometry for the $\ell^\infty$ product and vector norms. -/
@[simp, grind =] theorem norm_phaseEquiv_eq (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ‖phaseEquiv p‖ = ‖p‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun k ↦ ?_) ?_
  · rw [phaseEquiv_apply]; split_ifs with hk
    · exact (norm_le_pi_norm p.1 ⟨k.1, hk⟩).trans (le_max_left _ _)
    · exact (norm_le_pi_norm p.2 ⟨k.1 - 3, by omega⟩).trans (le_max_right _ _)
  · rw [Prod.norm_def, max_le_iff]
    exact ⟨by simpa only [phasePos_phaseEquiv] using norm_phasePos_le (phaseEquiv p),
      by simpa only [phaseVel_phaseEquiv] using norm_phaseVel_le (phaseEquiv p)⟩

private noncomputable def boundedCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    E →L[ℝ] F :=
  IsBoundedLinearMap.toContinuousLinearMap L
    (L.isLinear.with_bound 1 fun x ↦ by rw [one_mul]; exact hL x)

private noncomputable def phaseEquivCLM :=
  boundedCLM phaseEquiv.toLinearMap fun p ↦ (norm_phaseEquiv_eq p).le
private lemma phaseEquivCLM_apply (p) : phaseEquivCLM p = phaseEquiv p := rfl
private noncomputable def phasePosCLM :=
  boundedCLM ⟨⟨phasePos, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ norm_phasePos_le
private lemma phasePosCLM_apply (z) : phasePosCLM z = phasePos z := rfl
private noncomputable def phaseVelCLM :=
  boundedCLM ⟨⟨phaseVel, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ norm_phaseVel_le
private lemma phaseVelCLM_apply (z) : phaseVelCLM z = phaseVel z := rfl

/-- `phaseEquiv`, `phasePos`, and `phaseVel` are `C^n` for every `n : ℕ∞ω`. -/
@[fun_prop] theorem contDiff_phaseEquiv {n : ℕ∞ω} :
    ContDiff ℝ n (phaseEquiv : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → (Fin 6 → ℝ)) :=
  phaseEquivCLM.contDiff
@[fun_prop] theorem contDiff_phasePos {n : ℕ∞ω} : ContDiff ℝ n phasePos := phasePosCLM.contDiff
@[fun_prop] theorem contDiff_phaseVel {n : ℕ∞ω} : ContDiff ℝ n phaseVel := phaseVelCLM.contDiff

/-- Derivative equivalence for `t ↦ phaseEquiv (x t, v t)` in terms of `x` and `v`. -/
theorem hasDerivAt_phaseEquiv_iff {x v : ℝ → Fin 3 → ℝ} {w : Fin 6 → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ phaseEquiv (x s, v s)) w t ↔
      HasDerivAt x (phasePos w) t ∧ HasDerivAt v (phaseVel w) t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hv⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, phasePosCLM_apply, phasePos_phaseEquiv] using
      phasePosCLM.hasFDerivAt.comp_hasDerivAt t h
  · simpa only [Function.comp_def, phaseVelCLM_apply, phaseVel_phaseEquiv] using
      phaseVelCLM.hasFDerivAt.comp_hasDerivAt t h
  · simpa only [Function.comp_def, phaseEquivCLM_apply, phaseEquiv_phasePos_phaseVel] using
      phaseEquivCLM.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hv)

end PhaseSpace

/-! ### Lorentz skew-symmetric matrix and Hamiltonian -/

section SkewMatrixAndHamiltonian

/-- The $6 \times 6$ block skew-symmetric operator field
$K(\mathbf{z}) = \begin{pmatrix} 0 & I_3 \\ -I_3 & \mathbf{S}(\mathbf{x}) \end{pmatrix}$
on `Fin 6 → ℝ`. -/
def lorentzSkewMatrix (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (z : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if _ : i.1 < 3 then (if _ : j.1 < 3 then 0 else if i.1 = j.1 - 3 then 1 else 0)
    else if _ : j.1 < 3 then (if i.1 - 3 = j.1 then -1 else 0)
    else lorentzMagMatrix B (phasePos z) ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩
theorem lorentzSkewMatrix_def (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (z : Fin 6 → ℝ) :
    lorentzSkewMatrix B z = Matrix.of fun i j ↦
      if _ : i.1 < 3 then (if _ : j.1 < 3 then 0 else if i.1 = j.1 - 3 then 1 else 0)
      else if _ : j.1 < 3 then (if i.1 - 3 = j.1 then -1 else 0)
      else lorentzMagMatrix B (phasePos z) ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ := rfl
@[simp, grind =] theorem lorentzSkewMatrix_apply (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (z : Fin 6 → ℝ) (i j : Fin 6) :
    lorentzSkewMatrix B z i j =
      if _ : i.1 < 3 then (if _ : j.1 < 3 then 0 else if i.1 = j.1 - 3 then 1 else 0)
      else if _ : j.1 < 3 then (if i.1 - 3 = j.1 then -1 else 0)
      else lorentzMagMatrix B (phasePos z) ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ := rfl

/-- Action of `lorentzSkewMatrix B z` on `phaseEquiv (a, b)`. -/
@[simp] theorem lorentzSkewMatrix_mulVec (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (z : Fin 6 → ℝ)
    (a b : Fin 3 → ℝ) :
    (lorentzSkewMatrix B z).mulVec (phaseEquiv (a, b)) =
      phaseEquiv (b, -a + (lorentzMagMatrix B (phasePos z)).mulVec b) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six,
    lorentzSkewMatrix_apply, phaseEquiv_apply, lorentzMagMatrix_apply] <;> ring

/-- Pointwise skew-symmetry of `lorentzSkewMatrix B z`. -/
@[simp] theorem lorentzSkewMatrix_transpose (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (z : Fin 6 → ℝ) :
    (lorentzSkewMatrix B z)ᵀ = -lorentzSkewMatrix B z := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, lorentzSkewMatrix_apply, lorentzSkewMatrix_apply]
  by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte]; split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp only [hi, hj, ↓reduceDIte]; split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp only [hi, hj, ↓reduceDIte]
    have htr := congrFun (congrFun (lorentzMagMatrix_transpose B (phasePos z))
      ⟨i.1 - 3, by omega⟩) ⟨j.1 - 3, by omega⟩
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using htr

/-- `lorentzSkewMatrix B` is pointwise skew-symmetric on `Fin 6 → ℝ`. -/
theorem isSkewSymmetricOperatorField_lorentzSkewMatrix (B : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsSkewSymmetricOperatorField (lorentzSkewMatrix B) :=
  (isSkewSymmetricOperatorField_iff (J := lorentzSkewMatrix B)).mpr (lorentzSkewMatrix_transpose B)

/-- The Lorentz Hamiltonian $H(\mathbf{z}) = \frac{1}{2}\mathbf{v} \cdot \mathbf{v} +
U(\mathbf{x})$ on `Fin 6 → ℝ`. -/
noncomputable def lorentzHamiltonian (U : (Fin 3 → ℝ) → ℝ) (z : Fin 6 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (phaseVel z) (phaseVel z) + U (phasePos z)
theorem lorentzHamiltonian_def (U : (Fin 3 → ℝ) → ℝ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U z =
      (1 / 2 : ℝ) * dotProduct (phaseVel z) (phaseVel z) + U (phasePos z) := rfl
@[simp, grind =] theorem lorentzHamiltonian_apply (U : (Fin 3 → ℝ) → ℝ) (z : Fin 6 → ℝ) :
    lorentzHamiltonian U z =
      (1 / 2 : ℝ) * dotProduct (phaseVel z) (phaseVel z) + U (phasePos z) := rfl

private lemma lorentzHamiltonian_eq_kinetic_add_potential (U : (Fin 3 → ℝ) → ℝ) :
    lorentzHamiltonian U =
      fun y ↦ (1 / 2 : ℝ) * (∑ k : Fin 3, y ⟨k.1 + 3, by omega⟩ * y ⟨k.1 + 3, by omega⟩) +
        (U ∘ phasePos) y :=
  funext fun y ↦ by simp [lorentzHamiltonian_apply, dotProduct, Fin.sum_univ_three]

/-- If `U` is differentiable at `phasePos z`, then `lorentzHamiltonian U` is differentiable at
`z`. -/
theorem differentiableAt_lorentzHamiltonian {U : (Fin 3 → ℝ) → ℝ} {z : Fin 6 → ℝ}
    (hU : DifferentiableAt ℝ U (phasePos z)) : DifferentiableAt ℝ (lorentzHamiltonian U) z := by
  rw [lorentzHamiltonian_eq_kinetic_add_potential]
  exact (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_apply _ z).fun_mul (differentiableAt_apply _ z)) _).fun_add
      (hU.comp z phasePosCLM.differentiableAt)

/-- Gradient of `lorentzHamiltonian U` at `z`: $\nabla H(\mathbf{z}) =
(\nabla U(\mathbf{x}), \mathbf{v})$. -/
theorem grad_lorentzHamiltonian {U : (Fin 3 → ℝ) → ℝ} {z : Fin 6 → ℝ}
    (hU : DifferentiableAt ℝ U (phasePos z)) :
    grad (lorentzHamiltonian U) z = phaseEquiv (grad U (phasePos z), phaseVel z) := by
  have hk : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun y : Fin 6 → ℝ ↦ y ⟨k.1 + 3, by omega⟩ * y ⟨k.1 + 3, by omega⟩) z :=
    fun k ↦ (differentiableAt_apply _ z).fun_mul (differentiableAt_apply _ z)
  ext i
  rw [grad_apply, lorentzHamiltonian_eq_kinetic_add_potential,
    partialDeriv_add i ((DifferentiableAt.fun_sum fun k _ ↦ hk k).const_mul _)
      (hU.comp z phasePosCLM.differentiableAt),
    partialDeriv_const_mul, partialDeriv_finset_sum Finset.univ i fun k _ ↦ hk k,
    partialDeriv_comp_vec hU phasePosCLM.differentiableAt i]
  have hsq : ∀ k : Fin 3,
      partialDeriv i (fun y : Fin 6 → ℝ ↦ y ⟨k.1 + 3, by omega⟩ * y ⟨k.1 + 3, by omega⟩) z =
        if i.1 = k.1 + 3 then 2 * z ⟨k.1 + 3, by omega⟩ else 0 := fun k ↦ by
    rw [partialDeriv_mul i (differentiableAt_apply _ z) (differentiableAt_apply _ z)]
    by_cases hik : i = ⟨k.1 + 3, by omega⟩
    · subst hik; rw [partialDeriv_coord_self]; simp; ring
    · rw [partialDeriv_coord_of_ne hik, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hik]; ring
  have hpos : ∀ k : Fin 3,
      partialDeriv i (fun y : Fin 6 → ℝ ↦ phasePos y k) z = if i.1 = k.1 then 1 else 0 :=
    fun k ↦ by
      by_cases hik : i = ⟨k.1, by omega⟩
      · subst hik; simpa [phasePos_apply] using partialDeriv_coord_self (⟨k.1, by omega⟩ : Fin 6) z
      · simpa [phasePos_apply, show i.1 ≠ k.1 from fun h ↦ hik (Fin.ext h)] using
          partialDeriv_coord_of_ne hik z
  simp_rw [hsq, hpos]
  fin_cases i <;> simp [grad_apply, phaseEquiv_apply, phaseVel_apply, Fin.sum_univ_three]

/-- Explicit form of the Lorentz non-canonical Hamiltonian vector field:
$K(\mathbf{z})\nabla H(\mathbf{z}) = (\mathbf{v}, \mathbf{S}(\mathbf{x})\mathbf{v} -
\nabla U(\mathbf{x}))$. -/
theorem noncanonicalHamiltonianVec_lorentzSkewMatrix
    (B : (Fin 3 → ℝ) → Fin 3 → ℝ) {U : (Fin 3 → ℝ) → ℝ} {z : Fin 6 → ℝ}
    (hU : DifferentiableAt ℝ U (phasePos z)) :
    noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U) z =
      phaseEquiv (phaseVel z, (lorentzMagMatrix B (phasePos z)).mulVec (phaseVel z) -
        grad U (phasePos z)) := by
  rw [noncanonicalHamiltonianVec_def, grad_lorentzHamiltonian hU, lorentzSkewMatrix_mulVec]
  simp only [neg_add_eq_sub]

end SkewMatrixAndHamiltonian

/-! ### Equivalence of ODE forms and continuous energy conservation -/

section ODEAndConservation

variable (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ)

/-- Equivalence between the cross-product Lorentz ODE and its matrix form. -/
theorem hasDerivAt_lorentzSecondOrder_iff_firstOrder (x v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    (HasDerivAt x (v t) t ∧ HasDerivAt v (v t ⨯₃ B (x t) - grad U (x t)) t) ↔
      (HasDerivAt x (v t) t ∧
        HasDerivAt v ((lorentzMagMatrix B (x t)).mulVec (v t) - grad U (x t)) t) := by
  rw [lorentzMagMatrix_mulVec]

/-- Pointwise equivalence between the second-order `HasDerivAt (deriv x)` Lorentz equation and
its `lorentzMagMatrix` form. -/
theorem hasDerivAt_deriv_lorentz_iff (x : ℝ → Fin 3 → ℝ) (t : ℝ) :
    (DifferentiableAt ℝ x t ∧
        HasDerivAt (deriv x) (deriv x t ⨯₃ B (x t) - grad U (x t)) t) ↔
      (DifferentiableAt ℝ x t ∧
        HasDerivAt (deriv x) ((lorentzMagMatrix B (x t)).mulVec (deriv x t) - grad U (x t)) t) := by
  rw [lorentzMagMatrix_mulVec]

/-- Global equivalence between the second-order Newton–Lorentz ODE for a differentiable
trajectory `x` and a velocity trajectory `v` solving the first-order Lorentz system. -/
theorem forall_hasDerivAt_deriv_lorentz_iff_exists {x : ℝ → Fin 3 → ℝ} (hx : Differentiable ℝ x) :
    (∀ t, HasDerivAt (deriv x) (deriv x t ⨯₃ B (x t) - grad U (x t)) t) ↔
      ∃ v : ℝ → Fin 3 → ℝ, ∀ t, HasDerivAt x (v t) t ∧
        HasDerivAt v ((lorentzMagMatrix B (x t)).mulVec (v t) - grad U (x t)) t := by
  refine ⟨fun h ↦ ⟨deriv x, fun t ↦ ⟨(hx t).hasDerivAt, ?_⟩⟩, fun ⟨v, hv⟩ t ↦ ?_⟩
  · rw [lorentzMagMatrix_mulVec]; exact h t
  · rw [show deriv x = v from funext fun s ↦ (hv s).1.deriv, ← lorentzMagMatrix_mulVec]
    exact (hv t).2

/-- Equivalence between the first-order Lorentz ODE and the non-canonical Hamiltonian ODE on
`Fin 6 → ℝ`. -/
theorem hasDerivAt_firstOrder_iff_hamiltonian {x v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hU : DifferentiableAt ℝ U (x t)) :
    (HasDerivAt x (v t) t ∧
        HasDerivAt v ((lorentzMagMatrix B (x t)).mulVec (v t) - grad U (x t)) t) ↔
      HasDerivAt (fun s ↦ phaseEquiv (x s, v s))
        (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U)
          (phaseEquiv (x t, v t))) t := by
  have hU' : DifferentiableAt ℝ U (phasePos (phaseEquiv (x t, v t))) := by
    simpa only [phasePos_phaseEquiv] using hU
  rw [noncanonicalHamiltonianVec_lorentzSkewMatrix B hU', phasePos_phaseEquiv, phaseVel_phaseEquiv,
    hasDerivAt_phaseEquiv_iff, phasePos_phaseEquiv, phaseVel_phaseEquiv]

/-- Along a Lorentz non-canonical Hamiltonian trajectory within `s` at `t` where `U` is
differentiable at `phasePos (z t)`, the energy derivative vanishes. -/
theorem hasDerivWithinAt_lorentzHamiltonian_eq_zero {z : ℝ → Fin 6 → ℝ} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z
      (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U) (z t)) s t)
    (hU : DifferentiableAt ℝ U (phasePos (z t))) :
    HasDerivWithinAt (lorentzHamiltonian U ∘ z) 0 s t := by
  have hzero : fderiv ℝ (lorentzHamiltonian U) (z t)
      (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U) (z t)) = 0 := by
    rw [fderiv_apply_eq_dotProduct_grad, ← hamiltonianLieDeriv_apply]
    exact (isSkewSymmetricOperatorField_lorentzSkewMatrix B).hamiltonianLieDeriv_self_eq_zero
      (lorentzHamiltonian U) (z t)
  exact ((differentiableAt_lorentzHamiltonian hU).hasFDerivAt.comp_hasDerivWithinAt t
    hz).congr_deriv hzero

/-- Energy conservation along any Lorentz Hamiltonian trajectory on a preconnected time set `s`. -/
theorem lorentzHamiltonian_eq_of_isPreconnected {z : ℝ → Fin 6 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U) (z τ)) s τ)
    (hU : ∀ τ ∈ s, DifferentiableAt ℝ U (phasePos (z τ)))
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    lorentzHamiltonian U (z t) = lorentzHamiltonian U (z t₀) := by
  have hbound := hs.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ hasDerivWithinAt_lorentzHamiltonian_eq_zero B U (hz τ hτ) (hU τ hτ))
    (fun _ _ ↦ by rw [norm_zero]) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound; exact hbound

/-- Energy conservation relative to initial data $(\mathbf{x}_0, \mathbf{v}_0) \in \Omega$ along a
first-order Lorentz ODE trajectory on a preconnected time set `s` containing `0`. -/
theorem lorentzHamiltonian_eq_initial_of_isPreconnected {x v : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    {Ω : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))} {x₀ v₀ : Fin 3 → ℝ}
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀)
    (hdom : ∀ τ ∈ s, (x τ, v τ) ∈ Ω)
    (hx : ∀ τ ∈ s, HasDerivWithinAt x (v τ) s τ)
    (hv : ∀ τ ∈ s, HasDerivWithinAt v
      ((lorentzMagMatrix B (x τ)).mulVec (v τ) - grad U (x τ)) s τ)
    (hU : ∀ p ∈ Ω, DifferentiableAt ℝ U p.1)
    {t : ℝ} (ht : t ∈ s) :
    lorentzHamiltonian U (phaseEquiv (x t, v t)) =
      (1 / 2 : ℝ) * dotProduct v₀ v₀ + U x₀ := by
  have hz : ∀ τ ∈ s, HasDerivWithinAt (fun σ ↦ phaseEquiv (x σ, v σ))
      (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U)
        (phaseEquiv (x τ, v τ))) s τ := fun τ hτ ↦ by
    have hUτ := hU (x τ, v τ) (hdom τ hτ)
    have hUτ' : DifferentiableAt ℝ U (phasePos (phaseEquiv (x τ, v τ))) := by
      simpa only [phasePos_phaseEquiv] using hUτ
    rw [noncanonicalHamiltonianVec_lorentzSkewMatrix B hUτ', phasePos_phaseEquiv,
      phaseVel_phaseEquiv]
    simpa only [Function.comp_def, phaseEquivCLM_apply, phasePos_phaseEquiv,
      phaseVel_phaseEquiv] using
      phaseEquivCLM.hasFDerivAt.comp_hasDerivWithinAt τ ((hx τ hτ).prodMk (hv τ hτ))
  have heq := lorentzHamiltonian_eq_of_isPreconnected B U hs hz
    (fun τ hτ ↦ by simpa only [phasePos_phaseEquiv] using hU _ (hdom τ hτ)) ht h0
  simpa only [hx0, hv0, lorentzHamiltonian_apply, phasePos_phaseEquiv, phaseVel_phaseEquiv] using
    heq

/-- Energy conservation along `TauCeti.flowOfLipschitz` for any globally Lipschitz Lorentz
Hamiltonian vector field. -/
theorem lorentzHamiltonian_flowOfLipschitz {K : ℝ≥0}
    (hLip : LipschitzWith K
      (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U)))
    (z₀ : Fin 6 → ℝ) (t : ℝ) :
    lorentzHamiltonian U (TauCeti.flowOfLipschitz
      (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U)) hLip t z₀) =
      lorentzHamiltonian U z₀ := by
  let v := noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U)
  by_cases hrest : ∃ s : ℝ, v (TauCeti.flowOfLipschitz v hLip s z₀) = 0
  · obtain ⟨s, hs⟩ := hrest
    exact congrArg (lorentzHamiltonian U)
      (TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero hLip hs t)
  · push Not at hrest
    have hdiff : ∀ s : ℝ,
        DifferentiableAt ℝ (lorentzHamiltonian U) (TauCeti.flowOfLipschitz v hLip s z₀) := by
      intro s; by_contra hnd; apply hrest s
      have hgrad0 : grad (lorentzHamiltonian U) (TauCeti.flowOfLipschitz v hLip s z₀) = 0 := by
        ext i; rw [grad_apply, partialDeriv_apply, fderiv_zero_of_not_differentiableAt hnd,
          zero_apply, Pi.zero_apply]
      dsimp only [v]; rw [noncanonicalHamiltonianVec_def, hgrad0, Matrix.mulVec_zero]
    have hd : ∀ s : ℝ,
        HasDerivAt (fun τ ↦ lorentzHamiltonian U (TauCeti.flowOfLipschitz v hLip τ z₀)) 0 s := by
      intro s
      have hzero : fderiv ℝ (lorentzHamiltonian U) (TauCeti.flowOfLipschitz v hLip s z₀)
          (v (TauCeti.flowOfLipschitz v hLip s z₀)) = 0 := by
        rw [fderiv_apply_eq_dotProduct_grad, ← hamiltonianLieDeriv_apply]
        exact (isSkewSymmetricOperatorField_lorentzSkewMatrix B).hamiltonianLieDeriv_self_eq_zero
          (lorentzHamiltonian U) _
      exact ((hdiff s).hasFDerivAt.comp_hasDerivAt s
        (TauCeti.hasDerivAt_flowOfLipschitz hLip z₀ s)).congr_deriv hzero
    simpa only [Flow.map_zero_apply] using is_const_of_deriv_eq_zero
      (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end ODEAndConservation

/-! ### Smoothness and ball-bound transfer lemmas -/

section Smoothness

open scoped Matrix.Norms.Elementwise in
/-- If `B` is `C^k` on `Ωx`, then `lorentzSkewMatrix B` is `C^k` on `phasePos ⁻¹' Ωx`. -/
theorem contDiffOn_lorentzSkewMatrix {k : ℕ∞ω} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {Ωx : Set (Fin 3 → ℝ)} (hB : ContDiffOn ℝ k B Ωx) :
    ContDiffOn ℝ k (lorentzSkewMatrix B) (phasePos ⁻¹' Ωx) := by
  have hexp : lorentzSkewMatrix B = fun z ↦
      ∑ i : Fin 6, ∑ j : Fin 6, (lorentzSkewMatrix B z i j) • Matrix.single i j (1 : ℝ) :=
    funext fun z ↦ (Matrix.matrix_eq_sum_single _).trans <|
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hBcoord : ∀ m : Fin 3, ContDiffOn ℝ k (fun z ↦ B (phasePos z) m) (phasePos ⁻¹' Ωx) :=
    fun m ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) m).comp_contDiffOn
      (hB.comp contDiff_phasePos.contDiffOn (Set.mapsTo_preimage _ _))
  have hentry : ∀ i j : Fin 6,
      ContDiffOn ℝ k (fun z ↦ lorentzSkewMatrix B z i j) (phasePos ⁻¹' Ωx) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact contDiffOn_const | exact hBcoord _ | exact (hBcoord _).neg
  rw [hexp]; exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (hentry i j).smul_const (Matrix.single i j (1 : ℝ))

/-- If `U` is `C^(k+1)` on `Ωx`, then `lorentzHamiltonian U` is `C^(k+1)` on `phasePos ⁻¹' Ωx`. -/
theorem contDiffOn_lorentzHamiltonian {k : ℕ∞ω} {U : (Fin 3 → ℝ) → ℝ}
    {Ωx : Set (Fin 3 → ℝ)} (hU : ContDiffOn ℝ (k + 1) U Ωx) :
    ContDiffOn ℝ (k + 1) (lorentzHamiltonian U) (phasePos ⁻¹' Ωx) := by
  have hdot : ContDiff ℝ (k + 1) (fun z : Fin 6 → ℝ ↦ dotProduct (phaseVel z) (phaseVel z)) := by
    simp_rw [dotProduct]
    exact ContDiff.sum fun i _ ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_phaseVel).mul
        ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_phaseVel)
  exact (contDiff_const.mul hdot).contDiffOn.add
    (hU.comp contDiff_phasePos.contDiffOn (Set.mapsTo_preimage _ _))

/-- On an open domain `Ω`, if `f : (Fin d → ℝ) → ℝ` is `C^(k+1)`, then `grad f` is `C^k`. -/
theorem contDiffOn_grad_of_isOpen {d : ℕ} {k : ℕ∞ω} {f : (Fin d → ℝ) → ℝ}
    {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (k + 1) f Ω) :
    ContDiffOn ℝ k (grad f) Ω := by
  rw [contDiffOn_pi]; intro i
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hΩ le_rfl) : _)

/-- On an open domain `Ωx`, if `U` is `C^(k+1)`, then `grad (lorentzHamiltonian U)` is `C^k` on
`phasePos ⁻¹' Ωx`. -/
theorem contDiffOn_grad_lorentzHamiltonian {k : ℕ∞ω} {U : (Fin 3 → ℝ) → ℝ}
    {Ωx : Set (Fin 3 → ℝ)} (hΩx : IsOpen Ωx) (hU : ContDiffOn ℝ (k + 1) U Ωx) :
    ContDiffOn ℝ k (grad (lorentzHamiltonian U)) (phasePos ⁻¹' Ωx) :=
  contDiffOn_grad_of_isOpen (hΩx.preimage (contDiff_phasePos (n := 0)).continuous)
    (contDiffOn_lorentzHamiltonian hU)

/-- On an open domain `Ωx`, if `B` is `C^k` and `U` is `C^(k+1)`, then the Lorentz Hamiltonian
vector field is `C^k` on `phasePos ⁻¹' Ωx`. -/
theorem contDiffOn_noncanonicalHamiltonianVec_lorentzSkewMatrix {k : ℕ∞ω}
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ} {Ωx : Set (Fin 3 → ℝ)}
    (hΩx : IsOpen Ωx) (hB : ContDiffOn ℝ k B Ωx) (hU : ContDiffOn ℝ (k + 1) U Ωx) :
    ContDiffOn ℝ k (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U))
      (phasePos ⁻¹' Ωx) := by
  have hUdiff : ∀ z ∈ phasePos ⁻¹' Ωx, DifferentiableAt ℝ U (phasePos z) := fun z hz ↦
    ((hU.of_le (add_le_add_left (bot_le : (0 : ℕ∞ω) ≤ k) 1)).differentiableOn
      one_ne_zero).differentiableAt (hΩx.mem_nhds hz)
  have hcross : ContDiffOn ℝ k (fun z ↦ phaseVel z ⨯₃ B (phasePos z)) (phasePos ⁻¹' Ωx) := by
    rw [contDiffOn_pi]; intro i
    have hv := fun j : Fin 3 ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp_contDiffOn
      (contDiff_phaseVel (n := k)).contDiffOn (s := phasePos ⁻¹' Ωx)
    have hb := fun j : Fin 3 ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp_contDiffOn
      (hB.comp contDiff_phasePos.contDiffOn (Set.mapsTo_preimage _ _))
    fin_cases i <;> [exact ((hv 1).mul (hb 2)).sub ((hv 2).mul (hb 1));
      exact ((hv 2).mul (hb 0)).sub ((hv 0).mul (hb 2));
      exact ((hv 0).mul (hb 1)).sub ((hv 1).mul (hb 0))]
  refine (contDiff_phaseEquiv.comp_contDiffOn (contDiff_phaseVel.contDiffOn.prodMk
    (hcross.sub ((contDiffOn_grad_of_isOpen hΩx hU).comp contDiff_phasePos.contDiffOn
      (Set.mapsTo_preimage _ _))))).congr fun z hz ↦ ?_
  rw [noncanonicalHamiltonianVec_lorentzSkewMatrix B (hUdiff z hz), lorentzMagMatrix_mulVec]; rfl

end Smoothness

section BallBounds

/-- Pointwise $\ell^\infty$ norm bound for the 3D cross product: `‖a ⨯₃ b‖ ≤ 2 * ‖a‖ * ‖b‖`. -/
theorem norm_crossProduct_le (a b : Fin 3 → ℝ) : ‖a ⨯₃ b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  have hpair : ∀ i j : Fin 3, ‖a i * b j - a j * b i‖ ≤ 2 * ‖a‖ * ‖b‖ := fun i j ↦ by
    have ha := fun m ↦ norm_le_pi_norm a m; have hb := fun m ↦ norm_le_pi_norm b m
    calc ‖a i * b j - a j * b i‖ ≤ ‖a i‖ * ‖b j‖ + ‖a j‖ * ‖b i‖ :=
          (norm_sub_le _ _).trans (by simp [norm_mul])
      _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by gcongr <;> [exact ha i; exact hb j; exact ha j; exact hb i]
      _ = 2 * ‖a‖ * ‖b‖ := by ring
  intro k; fin_cases k <;> [exact hpair 1 2; exact hpair 2 0; exact hpair 0 1]

/-- Pointwise $\ell^\infty$ operator bound for `(lorentzSkewMatrix B z).mulVec`. -/
theorem norm_lorentzSkewMatrix_mulVec_le (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (z w : Fin 6 → ℝ) :
    ‖(lorentzSkewMatrix B z).mulVec w‖ ≤ (1 + 2 * ‖B (phasePos z)‖) * ‖w‖ := by
  nth_rw 1 [← phaseEquiv_phasePos_phaseVel w]
  rw [lorentzSkewMatrix_mulVec, norm_phaseEquiv_eq, Prod.norm_def, max_le_iff,
    lorentzMagMatrix_mulVec]
  refine ⟨(norm_phaseVel_le w).trans (le_mul_of_one_le_left (norm_nonneg w)
    (by linarith [norm_nonneg (B (phasePos z))])), ?_⟩
  calc ‖-phasePos w + phaseVel w ⨯₃ B (phasePos z)‖
      ≤ ‖phasePos w‖ + ‖phaseVel w ⨯₃ B (phasePos z)‖ :=
        (norm_add_le _ _).trans (by simp only [norm_neg, le_rfl])
    _ ≤ ‖w‖ + 2 * ‖w‖ * ‖B (phasePos z)‖ := add_le_add (norm_phasePos_le w)
        ((norm_crossProduct_le _ _).trans (by gcongr; exact norm_phaseVel_le w))
    _ = (1 + 2 * ‖B (phasePos z)‖) * ‖w‖ := by ring

/-- Pointwise difference bound for `(lorentzSkewMatrix B z).mulVec`. -/
theorem norm_lorentzSkewMatrix_mulVec_sub_le (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (z₁ z₂ w₁ w₂ : Fin 6 → ℝ) :
    ‖(lorentzSkewMatrix B z₁).mulVec w₁ - (lorentzSkewMatrix B z₂).mulVec w₂‖ ≤
      (1 + 2 * ‖B (phasePos z₁)‖) * ‖w₁ - w₂‖ +
        2 * ‖w₂‖ * ‖B (phasePos z₁) - B (phasePos z₂)‖ := by
  nth_rw 1 [← phaseEquiv_phasePos_phaseVel w₁, ← phaseEquiv_phasePos_phaseVel w₂]
  rw [lorentzSkewMatrix_mulVec, lorentzSkewMatrix_mulVec, ← map_sub, norm_phaseEquiv_eq,
    Prod.norm_def, max_le_iff, lorentzMagMatrix_mulVec, lorentzMagMatrix_mulVec]
  have hBnn : 0 ≤ ‖B (phasePos z₁)‖ := norm_nonneg _
  have hDnn : 0 ≤ 2 * ‖w₂‖ * ‖B (phasePos z₁) - B (phasePos z₂)‖ := by positivity
  refine ⟨(norm_phaseVel_le (w₁ - w₂)).trans ((le_mul_of_one_le_left (norm_nonneg _)
    (by linarith)).trans (le_add_of_nonneg_right hDnn)), ?_⟩
  have hsplit : (-phasePos w₁ + phaseVel w₁ ⨯₃ B (phasePos z₁)) -
        (-phasePos w₂ + phaseVel w₂ ⨯₃ B (phasePos z₂)) =
      -(phasePos (w₁ - w₂)) + (phaseVel (w₁ - w₂) ⨯₃ B (phasePos z₁) +
        phaseVel w₂ ⨯₃ (B (phasePos z₁) - B (phasePos z₂))) := by
    ext i; fin_cases i <;> simp [crossProduct_apply_zero, crossProduct_apply_one,
      crossProduct_apply_two] <;> ring
  simp only [Prod.snd_sub]; rw [hsplit]
  calc ‖-(phasePos (w₁ - w₂)) + (phaseVel (w₁ - w₂) ⨯₃ B (phasePos z₁) +
          phaseVel w₂ ⨯₃ (B (phasePos z₁) - B (phasePos z₂)))‖
      ≤ ‖phasePos (w₁ - w₂)‖ + (‖phaseVel (w₁ - w₂) ⨯₃ B (phasePos z₁)‖ +
          ‖phaseVel w₂ ⨯₃ (B (phasePos z₁) - B (phasePos z₂))‖) :=
        (norm_add_le _ _).trans (add_le_add (by simp) (norm_add_le _ _))
    _ ≤ ‖w₁ - w₂‖ + (2 * ‖w₁ - w₂‖ * ‖B (phasePos z₁)‖ +
          2 * ‖w₂‖ * ‖B (phasePos z₁) - B (phasePos z₂)‖) := add_le_add (norm_phasePos_le _)
        (add_le_add ((norm_crossProduct_le _ _).trans (by gcongr; exact norm_phaseVel_le _))
          ((norm_crossProduct_le _ _).trans (by gcongr; exact norm_phaseVel_le _)))
    _ = (1 + 2 * ‖B (phasePos z₁)‖) * ‖w₁ - w₂‖ +
          2 * ‖w₂‖ * ‖B (phasePos z₁) - B (phasePos z₂)‖ := by ring

/-- Exact norm formula for `grad (lorentzHamiltonian U) z`. -/
theorem norm_grad_lorentzHamiltonian {U : (Fin 3 → ℝ) → ℝ} {z : Fin 6 → ℝ}
    (hU : DifferentiableAt ℝ U (phasePos z)) :
    ‖grad (lorentzHamiltonian U) z‖ = max ‖grad U (phasePos z)‖ ‖phaseVel z‖ := by
  rw [grad_lorentzHamiltonian hU, norm_phaseEquiv_eq, Prod.norm_def]

/-- Exact difference norm formula for `grad (lorentzHamiltonian U)`. -/
theorem norm_grad_lorentzHamiltonian_sub {U : (Fin 3 → ℝ) → ℝ} {z₁ z₂ : Fin 6 → ℝ}
    (hU₁ : DifferentiableAt ℝ U (phasePos z₁)) (hU₂ : DifferentiableAt ℝ U (phasePos z₂)) :
    ‖grad (lorentzHamiltonian U) z₁ - grad (lorentzHamiltonian U) z₂‖ =
      max ‖grad U (phasePos z₁) - grad U (phasePos z₂)‖ ‖phaseVel z₁ - phaseVel z₂‖ := by
  rw [grad_lorentzHamiltonian hU₁, grad_lorentzHamiltonian hU₂, ← map_sub, norm_phaseEquiv_eq,
    Prod.norm_def]; rfl

private lemma mapsTo_phasePos_ball (z₀ : Fin 6 → ℝ) (r : ℝ) :
    Set.MapsTo phasePos (Metric.ball z₀ r) (Metric.ball (phasePos z₀) r) := fun z hz ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢; exact (norm_phasePos_le (z - z₀)).trans_lt hz

private lemma norm_phaseVel_le_of_ball {z₀ z : Fin 6 → ℝ} {r : ℝ}
    (hz : z ∈ Metric.ball z₀ r) : ‖phaseVel z‖ ≤ ‖phaseVel z₀‖ + r := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hsub : phaseVel z - phaseVel z₀ = phaseVel (z - z₀) := rfl
  have hle : ‖phaseVel z - phaseVel z₀‖ < r := hsub ▸ (norm_phaseVel_le (z - z₀)).trans_lt hz
  linarith [norm_sub_norm_le (phaseVel z) (phaseVel z₀)]

private lemma norm_sub_le_of_lipschitzOn_ball {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {z₀ z₁ z₂ : Fin 6 → ℝ}
    {r : ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f (Metric.ball (phasePos z₀) r))
    (hz₁ : z₁ ∈ Metric.ball z₀ r) (hz₂ : z₂ ∈ Metric.ball z₀ r) :
    ‖f (phasePos z₁) - f (phasePos z₂)‖ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by
  have hd := hf.dist_le_mul _ (mapsTo_phasePos_ball z₀ r hz₁) _ (mapsTo_phasePos_ball z₀ r hz₂)
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (norm_phasePos_le (z₁ - z₂)) L.2)

/-- On `Metric.ball z₀ r`, a bound `‖B x‖ ≤ C_B` yields an operator bound for
`(lorentzSkewMatrix B z).mulVec`. -/
theorem norm_lorentzSkewMatrix_mulVec_le_of_ball {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {z₀ : Fin 6 → ℝ} {r C_B : ℝ} (hB : ∀ x ∈ Metric.ball (phasePos z₀) r, ‖B x‖ ≤ C_B)
    {z : Fin 6 → ℝ} (hz : z ∈ Metric.ball z₀ r) (w : Fin 6 → ℝ) :
    ‖(lorentzSkewMatrix B z).mulVec w‖ ≤ (1 + 2 * C_B) * ‖w‖ :=
  (norm_lorentzSkewMatrix_mulVec_le B z w).trans <| by
    gcongr; exact hB _ (mapsTo_phasePos_ball z₀ r hz)

/-- On `Metric.ball z₀ r`, norm and Lipschitz bounds on `B` transfer to
`(lorentzSkewMatrix B z).mulVec`. -/
theorem norm_lorentzSkewMatrix_mulVec_sub_le_of_ball {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {z₀ : Fin 6 → ℝ} {r C_B : ℝ} {L_B : ℝ≥0}
    (hB : ∀ x ∈ Metric.ball (phasePos z₀) r, ‖B x‖ ≤ C_B)
    (hBLip : LipschitzOnWith L_B B (Metric.ball (phasePos z₀) r))
    {z₁ z₂ : Fin 6 → ℝ} (hz₁ : z₁ ∈ Metric.ball z₀ r) (hz₂ : z₂ ∈ Metric.ball z₀ r)
    (w₁ w₂ : Fin 6 → ℝ) :
    ‖(lorentzSkewMatrix B z₁).mulVec w₁ - (lorentzSkewMatrix B z₂).mulVec w₂‖ ≤
      (1 + 2 * C_B) * ‖w₁ - w₂‖ + 2 * (L_B : ℝ) * ‖w₂‖ * ‖z₁ - z₂‖ := by
  have h1 := hB _ (mapsTo_phasePos_ball z₀ r hz₁)
  have h2 := norm_sub_le_of_lipschitzOn_ball hBLip hz₁ hz₂
  refine (norm_lorentzSkewMatrix_mulVec_sub_le B z₁ z₂ w₁ w₂).trans ?_
  calc (1 + 2 * ‖B (phasePos z₁)‖) * ‖w₁ - w₂‖ + 2 * ‖w₂‖ * ‖B (phasePos z₁) - B (phasePos z₂)‖
      ≤ (1 + 2 * C_B) * ‖w₁ - w₂‖ + 2 * ‖w₂‖ * ((L_B : ℝ) * ‖z₁ - z₂‖) := by gcongr
    _ = (1 + 2 * C_B) * ‖w₁ - w₂‖ + 2 * (L_B : ℝ) * ‖w₂‖ * ‖z₁ - z₂‖ := by ring

/-- Norm bound for `grad (lorentzHamiltonian U)` on `Metric.ball z₀ r`. -/
theorem norm_grad_lorentzHamiltonian_le_of_ball {U : (Fin 3 → ℝ) → ℝ} {z₀ : Fin 6 → ℝ} {r C_U : ℝ}
    (hU : ∀ x ∈ Metric.ball (phasePos z₀) r, DifferentiableAt ℝ U x ∧ ‖grad U x‖ ≤ C_U)
    {z : Fin 6 → ℝ} (hz : z ∈ Metric.ball z₀ r) :
    ‖grad (lorentzHamiltonian U) z‖ ≤ max C_U (‖phaseVel z₀‖ + r) := by
  have hx := hU _ (mapsTo_phasePos_ball z₀ r hz)
  rw [norm_grad_lorentzHamiltonian hx.1]; exact max_le_max hx.2 (norm_phaseVel_le_of_ball hz)

/-- Lipschitz bound for `grad (lorentzHamiltonian U)` on `Metric.ball z₀ r`. -/
theorem lipschitzOnWith_grad_lorentzHamiltonian_ball {U : (Fin 3 → ℝ) → ℝ} {z₀ : Fin 6 → ℝ}
    {r : ℝ} {L_U : ℝ≥0} (hU : ∀ x ∈ Metric.ball (phasePos z₀) r, DifferentiableAt ℝ U x)
    (hULip : LipschitzOnWith L_U (grad U) (Metric.ball (phasePos z₀) r)) :
    LipschitzOnWith (max L_U 1) (grad (lorentzHamiltonian U)) (Metric.ball z₀ r) := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm,
    norm_grad_lorentzHamiltonian_sub (hU _ (mapsTo_phasePos_ball z₀ r hz₁))
      (hU _ (mapsTo_phasePos_ball z₀ r hz₂))]
  push_cast
  exact max_le
    ((norm_sub_le_of_lipschitzOn_ball hULip hz₁ hz₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((norm_phaseVel_le (z₁ - z₂)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (L_U : ℝ) 1)
        (norm_nonneg (z₁ - z₂))))

/-- Norm bound for the Lorentz Hamiltonian vector field on `Metric.ball z₀ r`. -/
theorem norm_noncanonicalHamiltonianVec_lorentzSkewMatrix_le_of_ball
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ} {z₀ : Fin 6 → ℝ} {r C_B C_U : ℝ}
    (hB : ∀ x ∈ Metric.ball (phasePos z₀) r, ‖B x‖ ≤ C_B)
    (hU : ∀ x ∈ Metric.ball (phasePos z₀) r, DifferentiableAt ℝ U x ∧ ‖grad U x‖ ≤ C_U)
    {z : Fin 6 → ℝ} (hz : z ∈ Metric.ball z₀ r) :
    ‖noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U) z‖ ≤
      (1 + 2 * C_B) * max C_U (‖phaseVel z₀‖ + r) := by
  have hBnn : 0 ≤ 1 + 2 * C_B := by
    linarith [norm_nonneg (B (phasePos z)), hB _ (mapsTo_phasePos_ball z₀ r hz)]
  rw [noncanonicalHamiltonianVec_def]
  exact (norm_lorentzSkewMatrix_mulVec_le_of_ball hB hz _).trans
    (mul_le_mul_of_nonneg_left (norm_grad_lorentzHamiltonian_le_of_ball hU hz) hBnn)

/-- Lipschitz bound for the Lorentz Hamiltonian vector field on `Metric.ball z₀ r`. -/
theorem lipschitzOnWith_noncanonicalHamiltonianVec_lorentzSkewMatrix_ball
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ} {z₀ : Fin 6 → ℝ} {r : ℝ}
    {C_B C_U L_B L_U : ℝ≥0} (hB : ∀ x ∈ Metric.ball (phasePos z₀) r, ‖B x‖ ≤ C_B)
    (hBLip : LipschitzOnWith L_B B (Metric.ball (phasePos z₀) r))
    (hU : ∀ x ∈ Metric.ball (phasePos z₀) r, DifferentiableAt ℝ U x ∧ ‖grad U x‖ ≤ C_U)
    (hULip : LipschitzOnWith L_U (grad U) (Metric.ball (phasePos z₀) r)) :
    LipschitzOnWith ((1 + 2 * C_B) * max L_U 1 + 2 * L_B * max C_U (‖phaseVel z₀‖₊ + r.toNNReal))
      (noncanonicalHamiltonianVec (lorentzSkewMatrix B) (lorentzHamiltonian U))
      (Metric.ball z₀ r) := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, noncanonicalHamiltonianVec_def, noncanonicalHamiltonianVec_def]
  have hgradLip := (lipschitzOnWith_grad_lorentzHamiltonian_ball (fun x hx ↦ (hU x hx).1)
    hULip).dist_le_mul z₁ hz₁ z₂ hz₂
  rw [dist_eq_norm, dist_eq_norm] at hgradLip
  have hgradNorm : ‖grad (lorentzHamiltonian U) z₂‖ ≤
      ((max C_U (‖phaseVel z₀‖₊ + r.toNNReal) : ℝ≥0) : ℝ) := by
    refine (norm_grad_lorentzHamiltonian_le_of_ball hU hz₂).trans ?_
    rw [NNReal.coe_max, NNReal.coe_add, coe_nnNorm]
    exact max_le_max le_rfl (add_le_add le_rfl (Real.le_coe_toNNReal r))
  refine (norm_lorentzSkewMatrix_mulVec_sub_le_of_ball hB hBLip hz₁ hz₂ _ _).trans ?_
  calc (1 + 2 * (C_B : ℝ)) * ‖grad (lorentzHamiltonian U) z₁ - grad (lorentzHamiltonian U) z₂‖ +
        2 * (L_B : ℝ) * ‖grad (lorentzHamiltonian U) z₂‖ * ‖z₁ - z₂‖
      ≤ (1 + 2 * (C_B : ℝ)) * (((max L_U 1 : ℝ≥0) : ℝ) * ‖z₁ - z₂‖) +
          2 * (L_B : ℝ) * ((max C_U (‖phaseVel z₀‖₊ + r.toNNReal) : ℝ≥0) : ℝ) * ‖z₁ - z₂‖ := by
        gcongr
    _ = (((1 + 2 * C_B) * max L_U 1 +
          2 * L_B * max C_U (‖phaseVel z₀‖₊ + r.toNNReal) : ℝ≥0) : ℝ) * ‖z₁ - z₂‖ := by
        push_cast; ring

end BallBounds

/-! ### Non-vacuity witness: uniform magnetic field and harmonic potential -/

section Witness

/-- The constant unit magnetic field $\mathbf{B}_0(\mathbf{x}) = (0, 0, 1)^\top$. -/
def uniformMagField : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]

/-- The isotropic harmonic electric potential $U(\mathbf{x}) = \frac{1}{2}\mathbf{x} \cdot
\mathbf{x}$. -/
noncomputable def harmonicPotential (x : Fin 3 → ℝ) : ℝ := (1 / 2 : ℝ) * dotProduct x x

private lemma harmonicPotential_eq_rigidBodyCasimir : harmonicPotential = rigidBodyCasimir :=
  funext fun x ↦ by
    rw [harmonicPotential, rigidBodyCasimir_def, dotProduct, Fin.sum_univ_three]; ring

/-- The gradient of `harmonicPotential` at `x` is `x`. -/
theorem grad_harmonicPotential (x : Fin 3 → ℝ) : grad harmonicPotential x = x := by
  rw [harmonicPotential_eq_rigidBodyCasimir, grad_rigidBodyCasimir]; rfl

private lemma differentiable_harmonicPotential : Differentiable ℝ harmonicPotential := by
  have h : harmonicPotential = fun y : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) :=
    funext fun y ↦ by simp [harmonicPotential, dotProduct, Fin.sum_univ_three]
  rw [h]
  fun_prop

/-- The Lorentz Hamiltonian vector field for `uniformMagField` and `harmonicPotential` is
globally `2`-Lipschitz on `Fin 6 → ℝ`. -/
theorem lipschitzWith_lorentzVec_uniformHarmonic :
    LipschitzWith 2 (noncanonicalHamiltonianVec (lorentzSkewMatrix uniformMagField)
      (lorentzHamiltonian harmonicPotential)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm,
    noncanonicalHamiltonianVec_lorentzSkewMatrix uniformMagField
      (differentiable_harmonicPotential (phasePos z₁)),
    noncanonicalHamiltonianVec_lorentzSkewMatrix uniformMagField
      (differentiable_harmonicPotential (phasePos z₂)),
    grad_harmonicPotential, grad_harmonicPotential, lorentzMagMatrix_mulVec,
    lorentzMagMatrix_mulVec, ← map_sub, norm_phaseEquiv_eq, Prod.norm_def]
  push_cast
  have hdiff : (phaseVel z₁ ⨯₃ uniformMagField (phasePos z₁) - phasePos z₁) -
        (phaseVel z₂ ⨯₃ uniformMagField (phasePos z₂) - phasePos z₂) =
      phaseVel (z₁ - z₂) ⨯₃ ![0, 0, 1] - phasePos (z₁ - z₂) := by
    ext i; fin_cases i <;> simp [uniformMagField, crossProduct_apply_zero, crossProduct_apply_one,
      crossProduct_apply_two] <;> ring
  have hcross : ‖phaseVel (z₁ - z₂) ⨯₃ ![0, 0, 1]‖ ≤ ‖z₁ - z₂‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i; fin_cases i
    · simpa [crossProduct_apply_zero] using
        (norm_le_pi_norm (phaseVel (z₁ - z₂)) 1).trans (norm_phaseVel_le _)
    · simpa [crossProduct_apply_one, abs_sub_comm] using
        (norm_le_pi_norm (phaseVel (z₁ - z₂)) 0).trans (norm_phaseVel_le _)
    · simp [crossProduct_apply_two]
  refine max_le ((norm_phaseVel_le (z₁ - z₂)).trans (by linarith [norm_nonneg (z₁ - z₂)])) ?_
  simp only [Prod.snd_sub]; rw [hdiff]
  linarith [norm_sub_le (phaseVel (z₁ - z₂) ⨯₃ ![0, 0, 1]) (phasePos (z₁ - z₂)),
    norm_phasePos_le (z₁ - z₂)]

/-- The global Lipschitz flow for `uniformMagField` and `harmonicPotential` conserves
`lorentzHamiltonian harmonicPotential` for all time. -/
theorem uniformHarmonic_flowOfLipschitz_conserves (z₀ : Fin 6 → ℝ) (t : ℝ) :
    lorentzHamiltonian harmonicPotential (TauCeti.flowOfLipschitz
      (noncanonicalHamiltonianVec (lorentzSkewMatrix uniformMagField)
        (lorentzHamiltonian harmonicPotential)) lipschitzWith_lorentzVec_uniformHarmonic t z₀) =
      lorentzHamiltonian harmonicPotential z₀ :=
  lorentzHamiltonian_flowOfLipschitz uniformMagField harmonicPotential
    lipschitzWith_lorentzVec_uniformHarmonic z₀ t

/-- Non-triviality witness: the Lorentz Hamiltonian vector field for `uniformMagField` and
`harmonicPotential` is nonzero at `phaseEquiv (![1, 0, 0], ![0, 0, 0])`. -/
theorem uniformHarmonic_flowOfLipschitz_nontrivial :
    ∃ z₀ : Fin 6 → ℝ, noncanonicalHamiltonianVec (lorentzSkewMatrix uniformMagField)
      (lorentzHamiltonian harmonicPotential) z₀ ≠ 0 := by
  refine ⟨phaseEquiv (![1, 0, 0], ![0, 0, 0]), fun h ↦ ?_⟩
  rw [noncanonicalHamiltonianVec_lorentzSkewMatrix uniformMagField
      (differentiable_harmonicPotential _),
    phasePos_phaseEquiv, phaseVel_phaseEquiv, grad_harmonicPotential, lorentzMagMatrix_mulVec] at h
  have hv := congrArg phaseVel h; simp only [phaseVel_phaseEquiv] at hv
  have hv0 := congrFun hv 0; simp [uniformMagField, crossProduct_apply_zero] at hv0

end Witness

end Papers.arxiv_2403_17322
