module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Montaldo, Andrea Ratto,
   "Triharmonic curves in the 3-dimensional Sol space", arXiv:2404.01963,
   https://arxiv.org/abs/2404.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01963.SolIsometries

import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Lie Brackets, Levi-Civita Connection, Curvature, and Along-Curve Calculus on Sol

This module formalizes the Lie brackets, Levi-Civita connection coefficients, Riemann curvature
identities, and along-curve velocity and covariant derivative equations in the global orthonormal
frame $\{E_1, E_2, E_3\}$ of $\mathrm{Sol}$ for `arXiv:2404.01963` (v1).

## Main declarations

* **Lie brackets and Levi-Civita connection**: `mlieBracket_e1_e2`, `mlieBracket_e2_e3`,
  `mlieBracket_e1_e3`, and the nine evaluations `leviCivita_e1_e1` through `leviCivita_e3_e3`.
* **Riemann curvature tensor and $(0, 4)$-pairing**: `curvatureTensor_sol_eq`,
  `curvatureTensor_e1_e2_e1` through `curvatureTensor_e2_e3_e3`, `riemannFour`,
  `riemannFour_sol_eq`, `riemannFour_e1_e2_e1_e2`, `riemannFour_e1_e3_e1_e3`,
  `riemannFour_e2_e3_e2_e3`, and the orthonormal-frame identities `riemannFour_T_N_T_N` through
  `riemannFour_B_N_B_T`.
* **Along-curve velocity and covariant derivative**: `curveVelocityWithin_sol_eq`,
  `curveVelocity_sol_eq`, `differentiableWithinAt_sectionCoord_sol_iff`,
  `differentiableAt_sectionCoord_sol_iff`, `alongCurveWithin_sol_eq`,
  `alongCurveWithin_sol_eq_of_isOpen`, and `alongCurve_sol_eq`.

## Source correspondence

* `\label{sec-preliminaries}` (`main.tex`, Section 2):
  - Lie brackets (`main.tex`, line 195): `mlieBracket_e1_e2`, `mlieBracket_e2_e3`,
    `mlieBracket_e1_e3`.
  - `\label{Derivate-Ei-Ej}`: `leviCivita_e1_e1` through `leviCivita_e3_e3`.
  - `\label{curv-1}` and `\label{curv-2}`: `curvatureTensor_e1_e2_e1` through
    `curvatureTensor_e2_e3_e3`, `curvatureTensor_sol_eq`, `riemannFour`,
    `riemannFour_e1_e2_e1_e2`, `riemannFour_e1_e3_e1_e3`, `riemannFour_e2_e3_e2_e3`.
  - `\label{T}` and `\label{nablaTV}`: `curveVelocityWithin_sol_eq`, `curveVelocity_sol_eq`,
    `alongCurveWithin_sol_eq`, `alongCurve_sol_eq`.
* `\label{Sec-proofs}` (`main.tex`, Section 4):
  - `\label{curv-3}`: `riemannFour_T_N_T_N`, `riemannFour_T_N_T_B`, `riemannFour_B_T_B_T`,
    `riemannFour_B_N_N_T`, `riemannFour_B_N_B_T`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Real TauCeti TauCeti.Sol VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01963

/-! ### 1. Lie brackets, Levi-Civita connection, and Riemann curvature -/

private theorem leviCivita_exp_smul_const (c : ℝ) (v : SolModel) (p : Sol) (u : SolModel) :
    tangentSpaceCastModel solModelWithCorners p
      (solLeviCivita ((fun q : Sol ↦ exp (c * q.z)) • constantField v) p
        ((tangentSpaceCastModel solModelWithCorners p).symm u)) =
      exp (c * p.z) •
        (u.2.2 * v.1 + v.2.2 * u.1, -(u.2.2 * v.2.1 + v.2.2 * u.2.1),
          -exp (2 * p.z) * u.1 * v.1 + exp (-2 * p.z) * u.2.1 * v.2.1) +
        (exp (c * p.z) * c * u.2.2) • v := by
  rw [solLeviCivita.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_constantField v p)
    (mdifferentiableAt_exp_height c p)]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, map_add, map_smul]
  rw [← constantField_apply, mvfderiv_exp_height]
  simp [constantField_apply, leviCivitaConnection_const_apply]

/-- $\nabla_{E_1} E_1 = -E_3$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e1_e1 (p : Sol) : solLeviCivita e1 p (e1 p) = -e3 p := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  conv_lhs => enter [2, 1]; rw [e1_eq_smul_constantField]
  rw [e1_def, leviCivita_exp_smul_const, map_neg, tangentSpaceCastModel_e3]
  ext
  · simp
  · simp
  · simp only [Prod.smul_mk, Prod.snd_add, smul_eq_mul, mul_zero, add_zero, Prod.neg_mk, neg_mul,
      one_mul, mul_one, mul_neg, neg_inj]
    rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero

/-- $\nabla_{E_1} E_2 = 0$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e1_e2 (p : Sol) : solLeviCivita e2 p (e1 p) = 0 := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  conv_lhs => enter [2, 1]; rw [e2_eq_smul_constantField]
  rw [e1_def, leviCivita_exp_smul_const, map_zero]; simp

/-- $\nabla_{E_1} E_3 = E_1$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e1_e3 (p : Sol) : solLeviCivita e3 p (e1 p) = e1 p := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  rw [e3_eq_constantField, e1_def, leviCivitaConnection_const_apply]; simp

/-- $\nabla_{E_2} E_1 = 0$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e2_e1 (p : Sol) : solLeviCivita e1 p (e2 p) = 0 := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  conv_lhs => enter [2, 1]; rw [e1_eq_smul_constantField]
  rw [e2_def, leviCivita_exp_smul_const, map_zero]; simp

/-- $\nabla_{E_2} E_2 = E_3$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e2_e2 (p : Sol) : solLeviCivita e2 p (e2 p) = e3 p := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  conv_lhs => enter [2, 1]; rw [e2_eq_smul_constantField]
  rw [e2_def, leviCivita_exp_smul_const, tangentSpaceCastModel_e3]
  ext
  · simp
  · simp
  · simp only [Prod.smul_mk, Prod.snd_add, smul_eq_mul, mul_zero, zero_add, add_zero, one_mul,
      mul_one]
    rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero

/-- $\nabla_{E_2} E_3 = -E_2$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e2_e3 (p : Sol) : solLeviCivita e3 p (e2 p) = -e2 p := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  rw [e3_eq_constantField, e2_def, leviCivitaConnection_const_apply, map_neg,
    ContinuousLinearEquiv.apply_symm_apply]; simp

/-- $\nabla_{E_3} E_1 = 0$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e3_e1 (p : Sol) : solLeviCivita e1 p (e3 p) = 0 := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  conv_lhs => enter [2, 1]; rw [e1_eq_smul_constantField]
  rw [e3_def, leviCivita_exp_smul_const, map_zero]; simp

/-- $\nabla_{E_3} E_2 = 0$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e3_e2 (p : Sol) : solLeviCivita e2 p (e3 p) = 0 := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  conv_lhs => enter [2, 1]; rw [e2_eq_smul_constantField]
  rw [e3_def, leviCivita_exp_smul_const, map_zero]; simp

/-- $\nabla_{E_3} E_3 = 0$ on `Sol`. -/
@[simp, grind =] theorem leviCivita_e3_e3 (p : Sol) : solLeviCivita e3 p (e3 p) = 0 := by
  conv_lhs => enter [1]; rw [e3_eq_constantField]
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  rw [e3_def, leviCivitaConnection_const_apply, map_zero]; simp

private theorem mlieBracket_eq_leviCivita_sub
    {X Y : ∀ q : Sol, TangentSpace solModelWithCorners q} (p : Sol)
    (hX : MDifferentiableAt solModelWithCorners
      (solModelWithCorners.prod solModelWithCorners) (T% X) p)
    (hY : MDifferentiableAt solModelWithCorners
      (solModelWithCorners.prod solModelWithCorners) (T% Y) p) :
    mlieBracket solModelWithCorners X Y p = solLeviCivita Y p (X p) - solLeviCivita X p (Y p) :=
  ((solLeviCivita.torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := solModelWithCorners) (M := Sol)).2)
    hX hY).symm

/-- $[E_1, E_2] = 0$ on `Sol`. -/
@[simp, grind =] theorem mlieBracket_e1_e2 (p : Sol) :
    mlieBracket solModelWithCorners e1 e2 p = 0 := by
  rw [mlieBracket_eq_leviCivita_sub p (mdifferentiableAt_e1 p) (mdifferentiableAt_e2 p)]; simp

/-- $[E_2, E_3] = -E_2$ on `Sol`. -/
@[simp, grind =] theorem mlieBracket_e2_e3 (p : Sol) :
    mlieBracket solModelWithCorners e2 e3 p = -e2 p := by
  rw [mlieBracket_eq_leviCivita_sub p (mdifferentiableAt_e2 p) (mdifferentiableAt_e3 p)]; simp

/-- $[E_1, E_3] = E_1$ on `Sol`. -/
@[simp, grind =] theorem mlieBracket_e1_e3 (p : Sol) :
    mlieBracket solModelWithCorners e1 e3 p = e1 p := by
  rw [mlieBracket_eq_leviCivita_sub p (mdifferentiableAt_e1 p) (mdifferentiableAt_e3 p)]; simp

@[simp, grind =] theorem mlieBracket_e2_e1 (p : Sol) :
    mlieBracket solModelWithCorners e2 e1 p = 0 := by
  rw [mlieBracket_swap_apply, mlieBracket_e1_e2, neg_zero]
@[simp, grind =] theorem mlieBracket_e3_e2 (p : Sol) :
    mlieBracket solModelWithCorners e3 e2 p = e2 p := by
  rw [mlieBracket_swap_apply, mlieBracket_e2_e3, neg_neg]
@[simp, grind =] theorem mlieBracket_e3_e1 (p : Sol) :
    mlieBracket solModelWithCorners e3 e1 p = -e1 p := by
  rw [mlieBracket_swap_apply, mlieBracket_e1_e3]

/-- Decomposition of the Riemann curvature endomorphism `R(u, v) w` on `Sol` in the global
orthonormal frame `{e1 p, e2 p, e3 p}`. -/
theorem curvatureTensor_sol_eq (p : Sol) (u v w : TangentSpace solModelWithCorners p) :
    solLeviCivita.curvatureTensor p u v w =
      (frameCoord3 p w * (frameCoord3 p u * frameCoord1 p v - frameCoord3 p v * frameCoord1 p u) +
          frameCoord2 p w *
            (frameCoord1 p u * frameCoord2 p v - frameCoord1 p v * frameCoord2 p u)) • e1 p +
        (frameCoord3 p w * (frameCoord3 p u * frameCoord2 p v - frameCoord3 p v * frameCoord2 p u) +
            frameCoord1 p w *
              (frameCoord1 p v * frameCoord2 p u - frameCoord1 p u * frameCoord2 p v)) • e2 p +
        (-frameCoord1 p w *
            (frameCoord3 p u * frameCoord1 p v - frameCoord3 p v * frameCoord1 p u) -
          frameCoord2 p w *
            (frameCoord3 p u * frameCoord2 p v - frameCoord3 p v * frameCoord2 p u)) • e3 p := by
  apply (tangentSpaceCastModel solModelWithCorners p).injective
  rw [curvatureTensor_eq]
  simp only [tangentSpaceCastModel_eq_frameCoord, frameCoord1_add, frameCoord2_add,
    frameCoord3_add, frameCoord1_smul, frameCoord2_smul, frameCoord3_smul, frameCoord1_e1,
    frameCoord1_e2, frameCoord1_e3, frameCoord2_e1, frameCoord2_e2, frameCoord2_e3,
    frameCoord3_e1, frameCoord3_e2, frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add]
  have hp1 : exp (-2 * p.z) * (exp p.z * (exp p.z * exp (-p.z))) = exp (-p.z) := by
    rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
  have hp2 : exp (2 * p.z) * (exp (-p.z) * (exp (-p.z) * exp p.z)) = exp p.z := by
    rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
  have hp3 : exp (2 * p.z) * exp (-p.z) * exp (-p.z) = 1 := by
    rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
  have hp4 : exp (-2 * p.z) * exp p.z * exp p.z = 1 := by
    rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
  ext
  · dsimp only
    linear_combination
      frameCoord2 p w * (frameCoord1 p u * frameCoord2 p v - frameCoord1 p v * frameCoord2 p u) *
        hp1
  · dsimp only
    linear_combination
      frameCoord1 p w * (frameCoord1 p v * frameCoord2 p u - frameCoord1 p u * frameCoord2 p v) *
        hp2
  · dsimp only
    linear_combination
      -frameCoord1 p w * (frameCoord3 p u * frameCoord1 p v - frameCoord3 p v * frameCoord1 p u) *
          hp3 -
        frameCoord2 p w * (frameCoord3 p u * frameCoord2 p v - frameCoord3 p v * frameCoord2 p u) *
          hp4

/-- $R(E_1, E_2) E_1 = -E_2$ on `Sol`. -/
@[simp, grind =] theorem curvatureTensor_e1_e2_e1 (p : Sol) :
    solLeviCivita.curvatureTensor p (e1 p) (e2 p) (e1 p) = -e2 p := by
  rw [curvatureTensor_sol_eq]; simp

/-- $R(E_1, E_3) E_1 = E_3$ on `Sol`. -/
@[simp, grind =] theorem curvatureTensor_e1_e3_e1 (p : Sol) :
    solLeviCivita.curvatureTensor p (e1 p) (e3 p) (e1 p) = e3 p := by
  rw [curvatureTensor_sol_eq]; simp

/-- $R(E_1, E_2) E_2 = E_1$ on `Sol`. -/
@[simp, grind =] theorem curvatureTensor_e1_e2_e2 (p : Sol) :
    solLeviCivita.curvatureTensor p (e1 p) (e2 p) (e2 p) = e1 p := by
  rw [curvatureTensor_sol_eq]; simp

/-- $R(E_2, E_3) E_2 = E_3$ on `Sol`. -/
@[simp, grind =] theorem curvatureTensor_e2_e3_e2 (p : Sol) :
    solLeviCivita.curvatureTensor p (e2 p) (e3 p) (e2 p) = e3 p := by
  rw [curvatureTensor_sol_eq]; simp

/-- $R(E_1, E_3) E_3 = -E_1$ on `Sol`. -/
@[simp, grind =] theorem curvatureTensor_e1_e3_e3 (p : Sol) :
    solLeviCivita.curvatureTensor p (e1 p) (e3 p) (e3 p) = -e1 p := by
  rw [curvatureTensor_sol_eq]; simp

/-- $R(E_2, E_3) E_3 = -E_2$ on `Sol`. -/
@[simp, grind =] theorem curvatureTensor_e2_e3_e3 (p : Sol) :
    solLeviCivita.curvatureTensor p (e2 p) (e3 p) (e3 p) = -e2 p := by
  rw [curvatureTensor_sol_eq]; simp

@[simp, grind =] theorem curvatureTensor_e1_e2_e3 (p : Sol) :
    solLeviCivita.curvatureTensor p (e1 p) (e2 p) (e3 p) = 0 := by
  rw [curvatureTensor_sol_eq]; simp
@[simp, grind =] theorem curvatureTensor_e1_e3_e2 (p : Sol) :
    solLeviCivita.curvatureTensor p (e1 p) (e3 p) (e2 p) = 0 := by
  rw [curvatureTensor_sol_eq]; simp
@[simp, grind =] theorem curvatureTensor_e2_e3_e1 (p : Sol) :
    solLeviCivita.curvatureTensor p (e2 p) (e3 p) (e1 p) = 0 := by
  rw [curvatureTensor_sol_eq]; simp

/-- The $(0, 4)$-Riemann curvature pairing $R(X, Y, Z, W) = \langle R(X, Y) W, Z \rangle$ on
`Sol`. -/
def riemannFour (p : Sol) (X Y Z W : TangentSpace solModelWithCorners p) : ℝ :=
  ⟪solLeviCivita.curvatureTensor p X Y W, Z⟫

theorem riemannFour_def (p : Sol) (X Y Z W : TangentSpace solModelWithCorners p) :
    riemannFour p X Y Z W = ⟪solLeviCivita.curvatureTensor p X Y W, Z⟫ := (rfl)

/-- Explicit frame-coordinate formula for `riemannFour` on `Sol`. -/
theorem riemannFour_sol_eq (p : Sol) (X Y Z W : TangentSpace solModelWithCorners p) :
    riemannFour p X Y Z W =
      2 * (frameCoord1 p X * frameCoord2 p Y - frameCoord2 p X * frameCoord1 p Y) *
          (frameCoord1 p Z * frameCoord2 p W - frameCoord2 p Z * frameCoord1 p W) -
        (⟪X, Z⟫ * ⟪Y, W⟫ - ⟪X, W⟫ * ⟪Y, Z⟫) := by
  rw [riemannFour_def, curvatureTensor_sol_eq, inner_eq_frameCoord, inner_eq_frameCoord,
    inner_eq_frameCoord, inner_eq_frameCoord, inner_eq_frameCoord]
  simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
    frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
    frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
    frameCoord3_e3]
  ring

/-- $R_{1212} = R(E_1, E_2, E_1, E_2) = 1$ on `Sol`. -/
@[simp, grind =] theorem riemannFour_e1_e2_e1_e2 (p : Sol) :
    riemannFour p (e1 p) (e2 p) (e1 p) (e2 p) = 1 := by simp [riemannFour_def]

/-- $R_{1313} = R(E_1, E_3, E_1, E_3) = -1$ on `Sol`. -/
@[simp, grind =] theorem riemannFour_e1_e3_e1_e3 (p : Sol) :
    riemannFour p (e1 p) (e3 p) (e1 p) (e3 p) = -1 := by simp [riemannFour_def]

/-- $R_{2323} = R(E_2, E_3, E_2, E_3) = -1$ on `Sol`. -/
@[simp, grind =] theorem riemannFour_e2_e3_e2_e3 (p : Sol) :
    riemannFour p (e2 p) (e3 p) (e2 p) (e3 p) = -1 := by simp [riemannFour_def]

/-- For any orthonormal triple `{T, N, B}` in `TangentSpace solModelWithCorners p`, the squares
of their vertical components `frameCoord3` sum to `1`. -/
theorem frameCoord3_sq_sum_of_orthonormal (p : Sol) {T N B : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![T, N, B]) :
    frameCoord3 p T ^ 2 + frameCoord3 p N ^ 2 + frameCoord3 p B ^ 2 = 1 := by
  let _ : FiniteDimensional ℝ (TangentSpace solModelWithCorners p) :=
    LinearEquiv.finiteDimensional (tangentSpaceCastModel solModelWithCorners p).symm.toLinearEquiv
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace solModelWithCorners p) :=
    OrthonormalBasis.mk h (h.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace_sol p])).ge
  have hparseval := b.sum_sq_inner_right (e3 p)
  rw [Fin.sum_univ_three, norm_e3, one_pow] at hparseval
  simpa only [b, OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, frameCoord3_def] using hparseval

private theorem horiz_minor_sq_of_orthonormal (p : Sol) {X Y Z : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![X, Y, Z]) :
    (frameCoord1 p X * frameCoord2 p Y - frameCoord2 p X * frameCoord1 p Y) ^ 2 =
      frameCoord3 p Z ^ 2 := by
  have hX0 : ‖X‖ = 1 := h.1 0
  have hY0 : ‖Y‖ = 1 := h.1 1
  have hX : frameCoord1 p X ^ 2 + frameCoord2 p X ^ 2 + frameCoord3 p X ^ 2 = 1 := by
    rw [← norm_sq_eq_frameCoord_sq, hX0, one_pow]
  have hY : frameCoord1 p Y ^ 2 + frameCoord2 p Y ^ 2 + frameCoord3 p Y ^ 2 = 1 := by
    rw [← norm_sq_eq_frameCoord_sq, hY0, one_pow]
  have hXY : frameCoord1 p X * frameCoord1 p Y + frameCoord2 p X * frameCoord2 p Y +
      frameCoord3 p X * frameCoord3 p Y = 0 := by
    rw [← inner_eq_frameCoord]; exact h.2 (by decide : (0 : Fin 3) ≠ 1)
  have h3 := frameCoord3_sq_sum_of_orthonormal p h
  linear_combination
    (1 - frameCoord3 p Y ^ 2) * hX + (frameCoord1 p X ^ 2 + frameCoord2 p X ^ 2) * hY -
      (frameCoord1 p X * frameCoord1 p Y + frameCoord2 p X * frameCoord2 p Y -
          frameCoord3 p X * frameCoord3 p Y) * hXY - h3

private theorem horiz_minor_mul_of_orthonormal (p : Sol)
    {X Y Z : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![X, Y, Z]) :
    (frameCoord1 p X * frameCoord2 p Y - frameCoord2 p X * frameCoord1 p Y) *
        (frameCoord1 p X * frameCoord2 p Z - frameCoord2 p X * frameCoord1 p Z) =
      -frameCoord3 p Y * frameCoord3 p Z := by
  have hX0 : ‖X‖ = 1 := h.1 0
  have hX : frameCoord1 p X ^ 2 + frameCoord2 p X ^ 2 + frameCoord3 p X ^ 2 = 1 := by
    rw [← norm_sq_eq_frameCoord_sq, hX0, one_pow]
  have hXY : frameCoord1 p X * frameCoord1 p Y + frameCoord2 p X * frameCoord2 p Y +
      frameCoord3 p X * frameCoord3 p Y = 0 := by
    rw [← inner_eq_frameCoord]; exact h.2 (by decide : (0 : Fin 3) ≠ 1)
  have hXZ : frameCoord1 p X * frameCoord1 p Z + frameCoord2 p X * frameCoord2 p Z +
      frameCoord3 p X * frameCoord3 p Z = 0 := by
    rw [← inner_eq_frameCoord]; exact h.2 (by decide : (0 : Fin 3) ≠ 2)
  have hYZ : frameCoord1 p Y * frameCoord1 p Z + frameCoord2 p Y * frameCoord2 p Z +
      frameCoord3 p Y * frameCoord3 p Z = 0 := by
    rw [← inner_eq_frameCoord]; exact h.2 (by decide : (1 : Fin 3) ≠ 2)
  linear_combination
    (frameCoord1 p X ^ 2 + frameCoord2 p X ^ 2) * hYZ -
      (frameCoord1 p X * frameCoord1 p Z + frameCoord2 p X * frameCoord2 p Z) * hXY +
      frameCoord3 p X * frameCoord3 p Y * hXZ - frameCoord3 p Y * frameCoord3 p Z * hX

/-- First orthonormal-frame curvature identity on `Sol`:
$R(T, N, T, N) = -1 + 2 B_3^2$. -/
theorem riemannFour_T_N_T_N (p : Sol) {T N B : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![T, N, B]) :
    riemannFour p T N T N = -1 + 2 * frameCoord3 p B ^ 2 := by
  rw [riemannFour_sol_eq, mul_assoc, ← sq, horiz_minor_sq_of_orthonormal p h]
  have hT0 : ‖T‖ = 1 := h.1 0
  have hN0 : ‖N‖ = 1 := h.1 1
  have hT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT0, one_pow]
  have hN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN0, one_pow]
  have hTN : ⟪T, N⟫ = 0 := h.2 (by decide : (0 : Fin 3) ≠ 1)
  have hNT : ⟪N, T⟫ = 0 := h.2 (by decide : (1 : Fin 3) ≠ 0)
  rw [hT, hN, hTN, hNT]; ring

/-- Second orthonormal-frame curvature identity on `Sol`:
$R(T, N, T, B) = -2 N_3 B_3$. -/
theorem riemannFour_T_N_T_B (p : Sol) {T N B : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![T, N, B]) :
    riemannFour p T N T B = -2 * frameCoord3 p N * frameCoord3 p B := by
  rw [riemannFour_sol_eq, mul_assoc, horiz_minor_mul_of_orthonormal p h]
  have hNB : ⟪N, B⟫ = 0 := h.2 (by decide : (1 : Fin 3) ≠ 2)
  have hTB : ⟪T, B⟫ = 0 := h.2 (by decide : (0 : Fin 3) ≠ 2)
  rw [hNB, hTB]; ring

/-- Third orthonormal-frame curvature identity on `Sol`:
$R(B, T, B, T) = -1 + 2 N_3^2$. -/
theorem riemannFour_B_T_B_T (p : Sol) {T N B : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![T, N, B]) :
    riemannFour p B T B T = -1 + 2 * frameCoord3 p N ^ 2 := by
  have h' : Orthonormal ℝ ![B, T, N] := by
    convert h.comp ![(2 : Fin 3), 0, 1]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢) using 1
    ext i; fin_cases i <;> rfl
  exact riemannFour_T_N_T_N p h'

/-- Fourth orthonormal-frame curvature identity on `Sol`:
$R(B, N, N, T) = 2 T_3 B_3$. -/
theorem riemannFour_B_N_N_T (p : Sol) {T N B : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![T, N, B]) :
    riemannFour p B N N T = 2 * frameCoord3 p T * frameCoord3 p B := by
  have h' : Orthonormal ℝ ![N, B, T] := by
    convert h.comp ![(1 : Fin 3), 2, 0]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢) using 1
    ext i; fin_cases i <;> rfl
  rw [riemannFour_sol_eq]
  have hminor := horiz_minor_mul_of_orthonormal p h'
  have hBN : ⟪B, N⟫ = 0 := h.2 (by decide : (2 : Fin 3) ≠ 1)
  have hBT : ⟪B, T⟫ = 0 := h.2 (by decide : (2 : Fin 3) ≠ 0)
  rw [hBN, hBT]; linear_combination -2 * hminor

/-- Fifth orthonormal-frame curvature identity on `Sol`:
$R(B, N, B, T) = -2 T_3 N_3$. -/
theorem riemannFour_B_N_B_T (p : Sol) {T N B : TangentSpace solModelWithCorners p}
    (h : Orthonormal ℝ ![T, N, B]) :
    riemannFour p B N B T = -2 * frameCoord3 p T * frameCoord3 p N := by
  have h' : Orthonormal ℝ ![B, N, T] := by
    convert h.comp ![(2 : Fin 3), 1, 0]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢) using 1
    ext i; fin_cases i <;> rfl
  linarith [riemannFour_T_N_T_B p h']

/-! ### 2. Along-curve velocity and covariant derivative in `{e1, e2, e3}` -/

private theorem tangentSpaceCastModel_curveVelocityWithin {γ : ℝ → Sol} {U : Set ℝ} {s : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) solModelWithCorners γ U s)
    (hU : UniqueDiffWithinAt ℝ U s) :
    tangentSpaceCastModel solModelWithCorners (γ s)
        (TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s) =
      (derivWithin (fun r ↦ (γ r).x) U s,
        derivWithin (fun r ↦ (γ r).y) U s,
        derivWithin (fun r ↦ (γ r).z) U s) := by
  have hf : MDifferentiableAt solModelWithCorners solModelWithCorners toProd (γ s) := by
    simpa only [coe_toProdDiffeomorph] using (toProdDiffeomorph.mdifferentiable (by simp)) (γ s)
  rw [← mfderiv_toProd_apply,
    ← TauCeti.Manifold.curveVelocityWithin_map hf hU hγ,
    TauCeti.Manifold.curveVelocityWithin_apply, mfderivWithin_eq_fderivWithin]
  have hcoord : toProd ∘ γ = fun r ↦ ((γ r).x, (γ r).y, (γ r).z) :=
    funext fun r ↦ Prod.ext (fst_toProd _) (Prod.ext (fst_snd_toProd _) (snd_snd_toProd _))
  have hd : DifferentiableWithinAt ℝ (fun r ↦ ((γ r).x, (γ r).y, (γ r).z)) U s := by
    rw [← hcoord]
    simpa only [mdifferentiableWithinAt_iff_differentiableWithinAt] using
      hf.comp_mdifferentiableWithinAt s hγ
  have hfd := hd.fst.hasDerivWithinAt.hasFDerivWithinAt.prodMk
    (hd.snd.fst.hasDerivWithinAt.hasFDerivWithinAt.prodMk
      hd.snd.snd.hasDerivWithinAt.hasFDerivWithinAt)
  change (fderivWithin ℝ (toProd ∘ γ) U s) 1 = _
  rw [hcoord, hfd.fderivWithin hU]
  simp [ContinuousLinearMap.prod_apply]

/-- Decomposition of the within-set velocity `curveVelocityWithin` of a differentiable curve in
`Sol` with respect to the global orthonormal frame `{e1, e2, e3}`. -/
theorem curveVelocityWithin_sol_eq {γ : ℝ → Sol} {U : Set ℝ} {s : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) solModelWithCorners γ U s)
    (hU : UniqueDiffWithinAt ℝ U s) :
    TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s =
      (derivWithin (fun r ↦ (γ r).x) U s * exp (γ s).z) • e1 (γ s) +
        (derivWithin (fun r ↦ (γ r).y) U s * exp (-(γ s).z)) • e2 (γ s) +
        derivWithin (fun r ↦ (γ r).z) U s • e3 (γ s) := by
  conv_lhs =>
    rw [eq_frameCoord_smul (γ s)
      (TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s)]
  rw [frameCoord1_eq, frameCoord2_eq, frameCoord3_eq,
    tangentSpaceCastModel_curveVelocityWithin hγ hU]
  simp [mul_comm]

/-- Decomposition of the velocity `curveVelocity` of a differentiable curve in `Sol` with respect
to the global orthonormal frame `{e1, e2, e3}`. -/
theorem curveVelocity_sol_eq {γ : ℝ → Sol} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners γ s) :
    TauCeti.Manifold.curveVelocity solModelWithCorners γ s =
      (deriv (fun r ↦ (γ r).x) s * exp (γ s).z) • e1 (γ s) +
        (deriv (fun r ↦ (γ r).y) s * exp (-(γ s).z)) • e2 (γ s) +
        deriv (fun r ↦ (γ r).z) s • e3 (γ s) := by
  simpa only [TauCeti.Manifold.curveVelocityWithin_univ, derivWithin_univ] using
    curveVelocityWithin_sol_eq hγ.mdifferentiableWithinAt uniqueDiffWithinAt_univ

private theorem differentiableWithinAt_sectionCoord_pullback_sol {γ : ℝ → Sol}
    {X : ∀ q : Sol, TangentSpace solModelWithCorners q} {U : Set ℝ} {s : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) solModelWithCorners γ U s)
    (hX : MDifferentiableAt solModelWithCorners
      (solModelWithCorners.prod solModelWithCorners) (T% X) (γ s)) :
    DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := SolModel) γ (fun r ↦ X (γ r)) (γ s)) U s :=
  TauCeti.Manifold.differentiableWithinAt_sectionCoord (I := solModelWithCorners) γ
    (fun r ↦ X (γ r)) (hX.comp_mdifferentiableWithinAt s hγ)
    (FiberBundle.mem_baseSet_trivializationAt SolModel (TangentSpace solModelWithCorners) (γ s))

/-- Along a curve `γ` differentiable within `U` at `s`, differentiability of the bundle-chart
coordinate reading `sectionCoord` at `γ s` is equivalent to differentiability of all three
orthonormal-frame coordinate functions. -/
theorem differentiableWithinAt_sectionCoord_sol_iff {γ : ℝ → Sol}
    {V : ∀ r, TangentSpace solModelWithCorners (γ r)} {U : Set ℝ} {s : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) solModelWithCorners γ U s) :
    DifferentiableWithinAt ℝ
        (TauCeti.Manifold.sectionCoord ℝ (F := SolModel) γ V (γ s)) U s ↔
      DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (V r)) U s ∧
        DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (V r)) U s ∧
        DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (V r)) U s := by
  let hx : γ s ∈
      (trivializationAt SolModel (TangentSpace solModelWithCorners) (γ s)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt SolModel (TangentSpace solModelWithCorners) (γ s)
  constructor
  · intro hsec
    let e := trivializationAt SolModel (TangentSpace solModelWithCorners) (γ s)
    have htot : MDifferentiableWithinAt 𝓘(ℝ, ℝ)
        (solModelWithCorners.prod solModelWithCorners)
        (fun r ↦ TotalSpace.mk' SolModel (γ r) (V r)) U s := by
      rw [e.mdifferentiableWithinAt_totalSpace_iff solModelWithCorners]
      · refine ⟨hγ, hsec.mdifferentiableWithinAt.congr_of_eventuallyEq ?_ ?_⟩
        · filter_upwards
            [hγ.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)] with r hr
          rw [TauCeti.Manifold.sectionCoord_apply]
          exact (e.continuousLinearMapAt_apply_of_mem ℝ hr (V r)).symm
        · rw [TauCeti.Manifold.sectionCoord_apply]
          exact (e.continuousLinearMapAt_apply_of_mem ℝ hx (V s)).symm
      · exact (e.coe_mem_source).2 hx
    have hinner {W : ∀ q : Sol, TangentSpace solModelWithCorners q}
        (hW : MDifferentiableAt solModelWithCorners
          (solModelWithCorners.prod solModelWithCorners) (T% W) (γ s)) :
        DifferentiableWithinAt ℝ (fun r ↦ ⟪V r, W (γ r)⟫) U s := by
      have hm := MDifferentiableWithinAt.inner_bundle (IB := solModelWithCorners)
        (F := SolModel) (E := fun q : Sol ↦ TangentSpace solModelWithCorners q) (b := γ) htot
        (hW.comp_mdifferentiableWithinAt s hγ)
      rwa [mdifferentiableWithinAt_iff_differentiableWithinAt] at hm
    simp only [frameCoord1_def, frameCoord2_def, frameCoord3_def]
    exact ⟨hinner (mdifferentiableAt_e1 (γ s)), hinner (mdifferentiableAt_e2 (γ s)),
      hinner (mdifferentiableAt_e3 (γ s))⟩
  · rintro ⟨h1, h2, h3⟩
    have hV : V = (fun r ↦ frameCoord1 (γ r) (V r)) • (fun r ↦ e1 (γ r)) +
        (fun r ↦ frameCoord2 (γ r) (V r)) • (fun r ↦ e2 (γ r)) +
        (fun r ↦ frameCoord3 (γ r) (V r)) • (fun r ↦ e3 (γ r)) :=
      funext fun r ↦ eq_frameCoord_smul (γ r) (V r)
    rw [hV, TauCeti.Manifold.sectionCoord_add, TauCeti.Manifold.sectionCoord_add,
      TauCeti.Manifold.sectionCoord_smul, TauCeti.Manifold.sectionCoord_smul,
      TauCeti.Manifold.sectionCoord_smul]
    exact ((h1.smul (differentiableWithinAt_sectionCoord_pullback_sol hγ
        (mdifferentiableAt_e1 (γ s)))).add
      (h2.smul (differentiableWithinAt_sectionCoord_pullback_sol hγ
        (mdifferentiableAt_e2 (γ s))))).add
      (h3.smul (differentiableWithinAt_sectionCoord_pullback_sol hγ
        (mdifferentiableAt_e3 (γ s))))

/-- Along a curve `γ` differentiable at `s`, differentiability of `sectionCoord` at `γ s` is
equivalent to differentiability of the three orthonormal-frame coordinate functions at `s`. -/
theorem differentiableAt_sectionCoord_sol_iff {γ : ℝ → Sol}
    {V : ∀ r, TangentSpace solModelWithCorners (γ r)} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners γ s) :
    DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ (F := SolModel) γ V (γ s)) s ↔
      DifferentiableAt ℝ (fun r ↦ frameCoord1 (γ r) (V r)) s ∧
        DifferentiableAt ℝ (fun r ↦ frameCoord2 (γ r) (V r)) s ∧
        DifferentiableAt ℝ (fun r ↦ frameCoord3 (γ r) (V r)) s := by
  simp only [← differentiableWithinAt_univ]
  exact differentiableWithinAt_sectionCoord_sol_iff hγ.mdifferentiableWithinAt

/-- Covariant derivative along a curve in `Sol` within a parameter set `U` having unique
derivatives at `s`, expressed in the global orthonormal frame `{e1, e2, e3}`. -/
theorem alongCurveWithin_sol_eq {γ : ℝ → Sol}
    {V : ∀ r, TangentSpace solModelWithCorners (γ r)} {U : Set ℝ} {s : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) solModelWithCorners γ U s)
    (hU : UniqueDiffWithinAt ℝ U s)
    (hV1 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (V r)) U s)
    (hV2 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (V r)) U s)
    (hV3 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (V r)) U s) :
    let V₁ := fun r ↦ frameCoord1 (γ r) (V r)
    let V₂ := fun r ↦ frameCoord2 (γ r) (V r)
    let V₃ := fun r ↦ frameCoord3 (γ r) (V r)
    let T₁ := frameCoord1 (γ s) (TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s)
    let T₂ := frameCoord2 (γ s) (TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s)
    alongCurveWithin solLeviCivita γ V U s =
      (derivWithin V₁ U s + T₁ * V₃ s) • e1 (γ s) +
        (derivWithin V₂ U s - T₂ * V₃ s) • e2 (γ s) +
        (derivWithin V₃ U s - T₁ * V₁ s + T₂ * V₂ s) • e3 (γ s) := by
  dsimp only
  set V₁ := fun r ↦ frameCoord1 (γ r) (V r)
  set V₂ := fun r ↦ frameCoord2 (γ r) (V r)
  set V₃ := fun r ↦ frameCoord3 (γ r) (V r)
  have he1 := differentiableWithinAt_sectionCoord_pullback_sol hγ (mdifferentiableAt_e1 (γ s))
  have he2 := differentiableWithinAt_sectionCoord_pullback_sol hγ (mdifferentiableAt_e2 (γ s))
  have he3 := differentiableWithinAt_sectionCoord_pullback_sol hγ (mdifferentiableAt_e3 (γ s))
  have hs1 : DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := SolModel) γ
        (fun r ↦ V₁ r • e1 (γ r)) (γ s)) U s := by
    rw [show (fun r ↦ V₁ r • e1 (γ r)) = V₁ • fun r ↦ e1 (γ r) from rfl,
      TauCeti.Manifold.sectionCoord_smul]
    exact hV1.smul he1
  have hs2 : DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := SolModel) γ
        (fun r ↦ V₂ r • e2 (γ r)) (γ s)) U s := by
    rw [show (fun r ↦ V₂ r • e2 (γ r)) = V₂ • fun r ↦ e2 (γ r) from rfl,
      TauCeti.Manifold.sectionCoord_smul]
    exact hV2.smul he2
  have hs3 : DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := SolModel) γ
        (fun r ↦ V₃ r • e3 (γ r)) (γ s)) U s := by
    rw [show (fun r ↦ V₃ r • e3 (γ r)) = V₃ • fun r ↦ e3 (γ r) from rfl,
      TauCeti.Manifold.sectionCoord_smul]
    exact hV3.smul he3
  have hs12 : DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := SolModel) γ
        (fun r ↦ V₁ r • e1 (γ r) + V₂ r • e2 (γ r)) (γ s)) U s := by
    rw [show (fun r ↦ V₁ r • e1 (γ r) + V₂ r • e2 (γ r)) =
        (fun r ↦ V₁ r • e1 (γ r)) + (fun r ↦ V₂ r • e2 (γ r)) from rfl,
      TauCeti.Manifold.sectionCoord_add]
    exact hs1.add hs2
  have hV : V = fun r ↦ (V₁ r • e1 (γ r) + V₂ r • e2 (γ r)) + V₃ r • e3 (γ r) :=
    funext fun r ↦ eq_frameCoord_smul (γ r) (V r)
  conv_lhs => rw [hV]
  rw [alongCurveWithin_add solLeviCivita γ _ _ U hs12 hs3,
    alongCurveWithin_add solLeviCivita γ _ _ U hs1 hs2,
    alongCurveWithin_smul solLeviCivita γ _ V₁ U hV1 he1,
    alongCurveWithin_smul solLeviCivita γ _ V₂ U hV2 he2,
    alongCurveWithin_smul solLeviCivita γ _ V₃ U hV3 he3,
    alongCurveWithin_pullback_curveVelocityWithin solLeviCivita γ e1 hU hγ
      (mdifferentiableAt_e1 (γ s)),
    alongCurveWithin_pullback_curveVelocityWithin solLeviCivita γ e2 hU hγ
      (mdifferentiableAt_e2 (γ s)),
    alongCurveWithin_pullback_curveVelocityWithin solLeviCivita γ e3 hU hγ
      (mdifferentiableAt_e3 (γ s))]
  rw [eq_frameCoord_smul (γ s)
    (TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s)]
  simp only [map_add, map_smul, leviCivita_e1_e1, leviCivita_e2_e1, leviCivita_e3_e1,
    leviCivita_e1_e2, leviCivita_e2_e2, leviCivita_e3_e2, leviCivita_e1_e3, leviCivita_e2_e3,
    leviCivita_e3_e3]
  apply ext_frameCoord <;> simp <;> ring

/-- Covariant derivative along a curve in `Sol` on an open parameter set `U` at `s ∈ U`, expressed
in the global orthonormal frame `{e1, e2, e3}`. -/
theorem alongCurveWithin_sol_eq_of_isOpen {γ : ℝ → Sol}
    {V : ∀ r, TangentSpace solModelWithCorners (γ r)} {U : Set ℝ} {s : ℝ}
    (hU : IsOpen U) (hs : s ∈ U)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) solModelWithCorners γ U s)
    (hV1 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (V r)) U s)
    (hV2 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (V r)) U s)
    (hV3 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (V r)) U s) :
    let V₁ := fun r ↦ frameCoord1 (γ r) (V r)
    let V₂ := fun r ↦ frameCoord2 (γ r) (V r)
    let V₃ := fun r ↦ frameCoord3 (γ r) (V r)
    let T₁ := frameCoord1 (γ s) (TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s)
    let T₂ := frameCoord2 (γ s) (TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s)
    alongCurveWithin solLeviCivita γ V U s =
      (derivWithin V₁ U s + T₁ * V₃ s) • e1 (γ s) +
        (derivWithin V₂ U s - T₂ * V₃ s) • e2 (γ s) +
        (derivWithin V₃ U s - T₁ * V₁ s + T₂ * V₂ s) • e3 (γ s) :=
  alongCurveWithin_sol_eq hγ (hU.uniqueDiffWithinAt hs) hV1 hV2 hV3

/-- Unrestricted covariant derivative `alongCurve` in `Sol` at `s`, expressed in the global
orthonormal frame `{e1, e2, e3}`. -/
theorem alongCurve_sol_eq {γ : ℝ → Sol}
    {V : ∀ r, TangentSpace solModelWithCorners (γ r)} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners γ s)
    (hV1 : DifferentiableAt ℝ (fun r ↦ frameCoord1 (γ r) (V r)) s)
    (hV2 : DifferentiableAt ℝ (fun r ↦ frameCoord2 (γ r) (V r)) s)
    (hV3 : DifferentiableAt ℝ (fun r ↦ frameCoord3 (γ r) (V r)) s) :
    let V₁ := fun r ↦ frameCoord1 (γ r) (V r)
    let V₂ := fun r ↦ frameCoord2 (γ r) (V r)
    let V₃ := fun r ↦ frameCoord3 (γ r) (V r)
    let T₁ := frameCoord1 (γ s) (TauCeti.Manifold.curveVelocity solModelWithCorners γ s)
    let T₂ := frameCoord2 (γ s) (TauCeti.Manifold.curveVelocity solModelWithCorners γ s)
    alongCurve solLeviCivita γ V s =
      (deriv V₁ s + T₁ * V₃ s) • e1 (γ s) +
        (deriv V₂ s - T₂ * V₃ s) • e2 (γ s) +
        (deriv V₃ s - T₁ * V₁ s + T₂ * V₂ s) • e3 (γ s) := by
  simpa only [alongCurveWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ,
    derivWithin_univ] using
    alongCurveWithin_sol_eq hγ.mdifferentiableWithinAt uniqueDiffWithinAt_univ
      hV1.differentiableWithinAt hV2.differentiableWithinAt hV3.differentiableWithinAt

end Papers.arxiv_2404_01963
