module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Yassine Karoui, Remco I. Leine,
   "Extended invariant cones as Nonlinear Normal Modes of inhomogeneous piecewise linear
   systems", arXiv:2407.16096, https://arxiv.org/abs/2407.16096, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2025.105072. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.PiecewiseLinearCone
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Continuous Two-Zone Piecewise Linear Mechanical Systems and Lur'e Normal Form

Formalization of Section 2 (Definition 1, Proposition 1, and Equations (1)–(11)) of
Karoui & Leine (`arXiv:2407.16096`):

- Continuous two-zone piecewise linear (`2CPL_n`) vector fields, switching hyperplanes, and
  rank-one jump characterization across the switching hyperplane.
- Reduction of general `2CPL_n` systems to Lur'e canonical normal form (`Proposition 1`).
- Coordinate transformation $V$ reducing a bilinear multi-DOF mechanical oscillator with a
  unilateral elastic contact law and harmonic forcing to first-order Lur'e state-space form.
-/

namespace Papers.arxiv_2407_16096

open scoped Matrix

section TwoZoneAndLure

variable {n : ℕ}

/-- Switching hyperplane $\Sigma = \{ x \in \mathbb{R}^n \mid v^\top x = \delta \}$
(Definition 1). -/
public def switchingHyperplane (v : Fin n → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  { x | dotProduct v x = δ }

/-- Negative linear subregion $\{ x \in \mathbb{R}^n \mid v^\top x < \delta \}$
(Definition 1). -/
public def subregionNeg (v : Fin n → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  { x | dotProduct v x < δ }

/-- Nonnegative linear subregion $\{ x \in \mathbb{R}^n \mid v^\top x \ge \delta \}$
(Definition 1). -/
public def subregionPos (v : Fin n → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  { x | δ ≤ dotProduct v x }

/-- A continuous two-zone piecewise linear (`2CPL_n`) system (Definition 1, Eq. (1)):
non-vanishing normal vector $v \neq 0$ and continuous two-zone affine vector field. -/
public def IsTwoZoneCPL (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (b_neg b_pos v : Fin n → ℝ) (δ : ℝ) : Prop :=
  v ≠ 0 ∧ Continuous (Dynamics.twoZonePWLField A_neg A_pos b_neg b_pos v δ)

/-- Global continuity of a `2CPL_n` vector field is equivalent to matching of the two affine
branches on the switching hyperplane $\Sigma$ (Definition 1). -/
public theorem isTwoZoneCPL_iff_hyperplane_eq {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} {δ : ℝ} :
    IsTwoZoneCPL A_neg A_pos b_neg b_pos v δ ↔
      v ≠ 0 ∧ ∀ x ∈ switchingHyperplane v δ, A_neg *ᵥ x + b_neg = A_pos *ᵥ x + b_pos := by
  constructor
  · rintro ⟨hv, hcont⟩
    exact ⟨hv, (Dynamics.continuous_twoZonePWLField_iff hv δ).mp hcont⟩
  · rintro ⟨hv, hmatch⟩
    exact ⟨hv, (Dynamics.continuous_twoZonePWLField_iff hv δ).mpr hmatch⟩

/-- Rank-one jump characterization of a `2CPL_n` system: $A^+ - A^- = c v^\top$ and
$b^+ - b^- = -\delta c$. -/
public theorem isTwoZoneCPL_iff_rankOne_jump {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} {δ : ℝ} :
    IsTwoZoneCPL A_neg A_pos b_neg b_pos v δ ↔
      v ≠ 0 ∧ ∃ c : Fin n → ℝ,
        A_pos - A_neg = Matrix.vecMulVec c v ∧ b_pos - b_neg = (-δ) • c := by
  rw [isTwoZoneCPL_iff_hyperplane_eq]
  constructor
  · rintro ⟨hv, hmatch⟩
    exact ⟨hv, (Dynamics.twoZonePWLField_hyperplane_jump_iff hv δ).mp hmatch⟩
  · rintro ⟨hv, hj⟩
    exact ⟨hv, (Dynamics.twoZonePWLField_hyperplane_jump_iff hv δ).mpr hj⟩

/-- Lur'e negative-zone matrix $A^- = A$ (Proposition 1, Eq. (2)). -/
public def lureNegMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A

/-- Lur'e nonnegative-zone matrix $A^+ = A + c e_1^\top$ (Proposition 1, Eq. (2)). -/
public def lurePosMatrix [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + Matrix.vecMulVec c (Pi.single (0 : Fin n) (1 : ℝ))

/-- In Lur'e canonical form, $A^+$ and $A^-$ differ only in their first column (`j = 0`). -/
public theorem lurePosMatrix_apply_of_ne_zero [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (i j : Fin n) (hj : j ≠ 0) :
    lurePosMatrix A c i j = lureNegMatrix A i j := by
  simp [lurePosMatrix, lureNegMatrix, Matrix.vecMulVec_apply, Ne.symm hj]

/-- On the Lur'e switching hyperplane $\{x \in \mathbb{R}^n \mid x_0 = 0\}$, the two Lur'e
branches take identical values (Proposition 1). -/
public theorem lurePosMatrix_mulVec_eq_of_zero [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x : Fin n → ℝ) (hx : x 0 = 0) :
    lurePosMatrix A c *ᵥ x + b = lureNegMatrix A *ᵥ x + b := by
  ext i
  simp only [lurePosMatrix, lureNegMatrix, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Pi.add_apply, Matrix.add_apply]
  refine congrArg (· + b i) (Finset.sum_congr rfl fun k _ ↦ ?_)
  by_cases hk : k = 0 <;> simp [hk, hx]

/-- **Proposition 1** (Karoui & Leine 2025 / Carmona et al. 2002, Eq. (2)):
Every `2CPL_n` system ($n \ge 1$) transforms via an invertible affine coordinate change
$z = T(x - x_0)$ to Lur'e canonical form $\dot{z} = A z + b + \max(z_0, 0) c$. -/
public theorem prop1_lure_normal_form [NeZero n] {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} {δ : ℝ} (hcpl : IsTwoZoneCPL A_neg A_pos b_neg b_pos v δ) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
      (b c : Fin n → ℝ),
      IsUnit T.det ∧
      (∀ x : Fin n → ℝ, (T *ᵥ (x - x₀)) 0 = dotProduct v x - δ) ∧
      (∀ x : Fin n → ℝ,
        T *ᵥ Dynamics.twoZonePWLField A_neg A_pos b_neg b_pos v δ x =
          Dynamics.lurePWLField A b c (T *ᵥ (x - x₀))) := by
  obtain ⟨hv, hmatch⟩ := isTwoZoneCPL_iff_hyperplane_eq.mp hcpl
  exact Dynamics.exists_lureNormalForm hv δ hmatch

end TwoZoneAndLure

section BilinearMultiDOF

variable {N : ℕ} [NeZero N]

/-- Contact displacement $g = w^\top q - \delta$ (Eq. (3)). -/
public def contactGap (w : Fin N → ℝ) (δ : ℝ) (q : Fin N → ℝ) : ℝ :=
  dotProduct w q - δ

/-- Unilateral elastic contact force $\lambda = -\max(k_n g, 0)$ (Eq. (3)). -/
public noncomputable def unilateralContactForce (k_n : ℝ) (w : Fin N → ℝ) (δ : ℝ)
    (q : Fin N → ℝ) : ℝ :=
  -max (k_n * contactGap w δ q) 0

/-- Second-order equations of motion residual of the harmonically forced bilinear multi-DOF
oscillator (Eq. (3)):
$M \ddot{q} + \alpha C \dot{q} + K q - w \lambda - f \cos(\Omega t) = 0$. -/
public noncomputable def secondOrderMechanicalResidual
    (M C K : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    (f : Fin N → ℝ) (Ω t : ℝ) (q qd qdd : Fin N → ℝ) : Fin N → ℝ :=
  M *ᵥ qdd + (α • C) *ᵥ qd + K *ᵥ q -
    unilateralContactForce k_n w δ q • w - Real.cos (Ω * t) • f

/-- Coordinate transformation matrix $V$ with first row $w^\top$ and lower $(N-1)\times(N-1)$
identity block (Eq. (5)). -/
public def coordTransformV (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then w j else if i = j then 1 else 0

/-- Explicit inverse matrix $V^{-1}$ for $w_0 \neq 0$ (Eq. (7)). -/
public noncomputable def coordTransformVInv (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (w 0)⁻¹ else -(w j * (w 0)⁻¹)
    else
      if i = j then 1 else 0

/-- Right-inverse identity $V V^{-1} = I$ whenever $w_0 \neq 0$. -/
public theorem coordTransformV_mul_coordTransformVInv {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    coordTransformV w * coordTransformVInv w = 1 := by
  ext i j
  simp only [Matrix.mul_apply, coordTransformV, coordTransformVInv, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin N),
        w k * (if k = 0 then (if j = 0 then (w 0)⁻¹ else -(w j * (w 0)⁻¹))
          else if k = j then 1 else 0) =
        ∑ k ∈ Finset.univ.erase (0 : Fin N), w k * (if k = j then 1 else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simp [hk0]
    rw [hrest]
    by_cases hj : j = 0
    · subst hj
      have hzero : ∑ k ∈ Finset.univ.erase (0 : Fin N), w k * (if k = (0 : Fin N) then 1 else 0) =
          0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp [hk0]
      rw [hzero]
      simp [mul_inv_cancel₀ hw0]
    · have hj_mem : j ∈ Finset.univ.erase (0 : Fin N) :=
        Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hval : ∑ k ∈ Finset.univ.erase (0 : Fin N), w k * (if k = j then 1 else 0) = w j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj]
        · intro hnot
          exact absurd hj_mem hnot
      rw [hval]
      simp only [hj, Ne.symm hj, ↓reduceIte]
      have hcancel : w 0 * -(w j * (w 0)⁻¹) = -w j := by
        calc
          w 0 * -(w j * (w 0)⁻¹) = -(w j * (w 0 * (w 0)⁻¹)) := by ring
          _ = -w j := by rw [mul_inv_cancel₀ hw0, mul_one]
      linarith
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      have hik : i ≠ k := Ne.symm hki
      simp [hik]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot

/-- Left-inverse identity $V^{-1} V = I$ whenever $w_0 \neq 0$. -/
public theorem coordTransformVInv_mul_coordTransformV {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    coordTransformVInv w * coordTransformV w = 1 := by
  ext i j
  simp only [Matrix.mul_apply, coordTransformV, coordTransformVInv, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    simp only [↓reduceIte]
    by_cases hj : j = 0
    · subst hj
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin N),
          (if k = 0 then (w 0)⁻¹ else -(w k * (w 0)⁻¹)) *
            (if k = 0 then w 0 else if k = (0 : Fin N) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp [hk0]
      rw [hrest, add_zero, inv_mul_cancel₀ hw0]
      simp
    · have hj_mem : j ∈ Finset.univ.erase (0 : Fin N) :=
        Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin N),
          (if k = 0 then (w 0)⁻¹ else -(w k * (w 0)⁻¹)) *
            (if k = 0 then w j else if k = j then 1 else 0) = -(w j * (w 0)⁻¹) := by
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro k hk hkj
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [hk0, hkj]
        · intro hnot
          exact absurd hj_mem hnot
      rw [hrest]
      simp only [Ne.symm hj, ↓reduceIte]
      ring
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      have hik : i ≠ k := Ne.symm hki
      simp [hik]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot

/-- Invertibility of $V$: $\det(V)$ is a unit whenever $w_0 \neq 0$. -/
public theorem isUnit_det_coordTransformV {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    IsUnit (coordTransformV w).det := by
  have hdet : (coordTransformV w).det * (coordTransformVInv w).det = 1 := by
    rw [← Matrix.det_mul, coordTransformV_mul_coordTransformVInv hw0, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hdet.symm ▸ one_ne_zero))

/-- Invertibility of $V^{-1}$: $\det(V^{-1})$ is a unit whenever $w_0 \neq 0$. -/
public theorem isUnit_det_coordTransformVInv {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    IsUnit (coordTransformVInv w).det := by
  have hdet : (coordTransformVInv w).det * (coordTransformV w).det = 1 := by
    rw [← Matrix.det_mul, coordTransformVInv_mul_coordTransformV hw0, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hdet.symm ▸ one_ne_zero))

/-- Matrix inverse equality $(V)^{-1} = V^{-1}$ for $w_0 \neq 0$. -/
public theorem inv_coordTransformV_eq {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    (coordTransformV w)⁻¹ = coordTransformVInv w :=
  Matrix.inv_eq_right_inv (coordTransformV_mul_coordTransformVInv hw0)

/-- Transformed generalized position $\tilde{q} = V q - \delta \tilde{e}_1$ (Eq. (4)). -/
public noncomputable def toTransformedPos (w : Fin N → ℝ) (δ : ℝ) (q : Fin N → ℝ) :
    Fin N → ℝ :=
  coordTransformV w *ᵥ q - δ • Pi.single 0 1

/-- Transformed generalized velocity $\dot{\tilde{q}} = V \dot{q}$ (Eq. (4)). -/
public noncomputable def toTransformedVel (w : Fin N → ℝ) (qd : Fin N → ℝ) : Fin N → ℝ :=
  coordTransformV w *ᵥ qd

/-- Physical generalized position recovery $q = V^{-1}(\tilde{q} + \delta \tilde{e}_1)$
(Eq. (7)). -/
public noncomputable def fromTransformedPos (w : Fin N → ℝ) (δ : ℝ) (qtilde : Fin N → ℝ) :
    Fin N → ℝ :=
  coordTransformVInv w *ᵥ (qtilde + δ • Pi.single 0 1)

/-- Physical generalized velocity recovery $\dot{q} = V^{-1} \dot{\tilde{q}}$ (Eq. (7)). -/
public noncomputable def fromTransformedVel (w : Fin N → ℝ) (qdtilde : Fin N → ℝ) :
    Fin N → ℝ :=
  coordTransformVInv w *ᵥ qdtilde

/-- First component of $\tilde{q}$ equals the contact displacement $g = w^\top q - \delta$
(Eq. (6)). -/
public theorem toTransformedPos_zero_eq_contactGap (w : Fin N → ℝ) (δ : ℝ) (q : Fin N → ℝ) :
    toTransformedPos w δ q 0 = contactGap w δ q := by
  simp [toTransformedPos, contactGap, coordTransformV, Matrix.mulVec, dotProduct]

/-- Left-inverse property of the position coordinate transformation (Eqs. (4), (7)). -/
public theorem fromTransformedPos_toTransformedPos {w : Fin N → ℝ} (hw0 : w 0 ≠ 0)
    (δ : ℝ) (q : Fin N → ℝ) :
    fromTransformedPos w δ (toTransformedPos w δ q) = q := by
  simp only [fromTransformedPos, toTransformedPos, sub_add_cancel, Matrix.mulVec_mulVec,
    coordTransformVInv_mul_coordTransformV hw0, Matrix.one_mulVec]

/-- Right-inverse property of the position coordinate transformation (Eqs. (4), (7)). -/
public theorem toTransformedPos_fromTransformedPos {w : Fin N → ℝ} (hw0 : w 0 ≠ 0)
    (δ : ℝ) (qtilde : Fin N → ℝ) :
    toTransformedPos w δ (fromTransformedPos w δ qtilde) = qtilde := by
  simp only [toTransformedPos, fromTransformedPos, Matrix.mulVec_mulVec,
    coordTransformV_mul_coordTransformVInv hw0, Matrix.one_mulVec, add_sub_cancel_right]

/-- Left-inverse property of the velocity coordinate transformation (Eqs. (4), (7)). -/
public theorem fromTransformedVel_toTransformedVel {w : Fin N → ℝ} (hw0 : w 0 ≠ 0)
    (qd : Fin N → ℝ) :
    fromTransformedVel w (toTransformedVel w qd) = qd := by
  simp only [fromTransformedVel, toTransformedVel, Matrix.mulVec_mulVec,
    coordTransformVInv_mul_coordTransformV hw0, Matrix.one_mulVec]

/-- Right-inverse property of the velocity coordinate transformation (Eqs. (4), (7)). -/
public theorem toTransformedVel_fromTransformedVel {w : Fin N → ℝ} (hw0 : w 0 ≠ 0)
    (qdtilde : Fin N → ℝ) :
    toTransformedVel w (fromTransformedVel w qdtilde) = qdtilde := by
  simp only [toTransformedVel, fromTransformedVel, Matrix.mulVec_mulVec,
    coordTransformV_mul_coordTransformVInv hw0, Matrix.one_mulVec]

/-- Transformed mass matrix $\tilde{M} = V^{-\top} M V^{-1}$ (Eq. (9)). -/
public noncomputable def tildeMass (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (coordTransformVInv w)ᵀ * M * coordTransformVInv w

/-- Transformed damping matrix $\tilde{C} = V^{-\top} C V^{-1}$ (Eq. (9)). -/
public noncomputable def tildeDamping (C : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (coordTransformVInv w)ᵀ * C * coordTransformVInv w

/-- Transformed stiffness matrix $\tilde{K} = V^{-\top} K V^{-1}$ (Eq. (9)). -/
public noncomputable def tildeStiffness (K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (coordTransformVInv w)ᵀ * K * coordTransformVInv w

/-- Transformed gap-induced static force vector $\tilde{f} = -\tilde{K} \tilde{e}_1$ (Eq. (9)). -/
public noncomputable def tildeGapForce (K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    Fin N → ℝ :=
  -(tildeStiffness K w *ᵥ Pi.single 0 1)

/-- Transformed external forcing vector $\tilde{f}_t = V^{-\top} f$ (Eq. (9)). -/
public noncomputable def tildeExtForce (f w : Fin N → ℝ) : Fin N → ℝ :=
  (coordTransformVInv w)ᵀ *ᵥ f

private lemma posDef_congr_inv {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    ((coordTransformVInv w)ᵀ * A * coordTransformVInv w).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hsymm : A l k = A k l := by simpa using hA.1.apply k l
    rw [hsymm]
    ring
  · intro x hx
    let yfun : Fin N → ℝ := coordTransformVInv w *ᵥ (x : Fin N → ℝ)
    let y : Fin N →₀ ℝ := Finsupp.equivFunOnFinite.symm yfun
    have hyfun : yfun ≠ 0 := by
      intro hy0
      have hx0 : (x : Fin N → ℝ) = 0 := by
        calc
          (x : Fin N → ℝ) = (coordTransformV w * coordTransformVInv w) *ᵥ (x : Fin N → ℝ) := by
            rw [coordTransformV_mul_coordTransformVInv hw0, Matrix.one_mulVec]
          _ = coordTransformV w *ᵥ yfun := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hy0, Matrix.mulVec_zero]
      exact hx (DFunLike.ext' hx0)
    have hy : y ≠ 0 := by
      intro hy0
      apply hyfun
      ext i
      have hi := DFunLike.congr_fun hy0 i
      simpa [y] using hi
    have hpos := hA.2 hy
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * ((coordTransformVInv w)ᵀ * A * coordTransformVInv w) i j * xj) =
        (y.sum fun k yk ↦ y.sum fun l yl ↦ star yk * A k l * yl) := by
      rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp), Finsupp.sum_fintype y _ (fun _ ↦ by simp)]
      have hL : ∀ i : Fin N,
          (x.sum fun j xj ↦
            star (x i) * ((coordTransformVInv w)ᵀ * A * coordTransformVInv w) i j * xj) =
          ∑ j : Fin N,
            star (x i) * ((coordTransformVInv w)ᵀ * A * coordTransformVInv w) i j * x j :=
        fun i ↦ Finsupp.sum_fintype x _ (fun _ ↦ by simp)
      have hR : ∀ k : Fin N,
          (y.sum fun l yl ↦ star (y k) * A k l * yl) =
          ∑ l : Fin N, star (y k) * A k l * y l :=
        fun k ↦ Finsupp.sum_fintype y _ (fun _ ↦ by simp)
      simp_rw [hL, hR]
      have hyk : ∀ k : Fin N, y k = yfun k := fun _ ↦ rfl
      simp only [hyk, yfun, star_trivial,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      calc
        (∑ i : Fin N, ∑ j : Fin N,
            x i * (∑ l : Fin N, (∑ k : Fin N, coordTransformVInv w k i * A k l) *
              coordTransformVInv w l j) * x j) =
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, ∑ k : Fin N,
            x i * coordTransformVInv w k i * A k l * coordTransformVInv w l j * x j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j : Fin N, ∑ l : Fin N, ∑ k : Fin N, ∑ i : Fin N,
              x i * coordTransformVInv w k i * A k l * coordTransformVInv w l j * x j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
        _ = ∑ k : Fin N, ∑ l : Fin N,
              (∑ i : Fin N, coordTransformVInv w k i * x i) * A k l *
                (∑ j : Fin N, coordTransformVInv w l j * x j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hsymm : A l k = A k l := by simpa using hA.1.apply k l
          rw [hsymm]
          ring
    rw [hquad]
    exact hpos

/-- Positive definiteness of $\tilde{M}$ inherited from $M \succ 0$ when $w_0 \neq 0$. -/
public theorem tildeMass_posDef {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    (tildeMass M w).PosDef :=
  posDef_congr_inv hM hw0

/-- Positive definiteness of $\tilde{K}$ inherited from $K \succ 0$ when $w_0 \neq 0$. -/
public theorem tildeStiffness_posDef {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef)
    {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    (tildeStiffness K w).PosDef :=
  posDef_congr_inv hK hw0

/-- Transformed second-order equations of motion residual (Eq. (8)):
$\tilde{M}\ddot{\tilde{q}} + \alpha \tilde{C}\dot{\tilde{q}} + \tilde{K}\tilde{q}
+ k_n \max(\tilde{e}_1^\top \tilde{q}, 0) \tilde{e}_1 - \tilde{f} \delta
- \tilde{f}_t \cos(\Omega t)$. -/
public noncomputable def transformedSecondOrderResidual
    (M C K : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    (f : Fin N → ℝ) (Ω t : ℝ) (qtilde qdtilde qddtilde : Fin N → ℝ) : Fin N → ℝ :=
  tildeMass M w *ᵥ qddtilde + (α • tildeDamping C w) *ᵥ qdtilde + tildeStiffness K w *ᵥ qtilde +
    (k_n * max (qtilde 0) 0) • Pi.single 0 1 -
    δ • tildeGapForce K w - Real.cos (Ω * t) • tildeExtForce f w

private lemma transpose_coordTransformVInv_mulVec_w {w : Fin N → ℝ} (hw0 : w 0 ≠ 0) :
    (coordTransformVInv w)ᵀ *ᵥ w = Pi.single 0 1 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coordTransformVInv,
    Matrix.of_apply, Pi.single_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
  simp only [↓reduceIte]
  by_cases hj : j = 0
  · have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin N),
        (if x = 0 then (if j = 0 then (w 0)⁻¹ else -(w j * (w 0)⁻¹))
          else if x = j then 1 else 0) * w x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp [hx0, hj]
    rw [hrest, add_zero]
    simp [hj, inv_mul_cancel₀ hw0]
  · have hj_mem : j ∈ Finset.univ.erase (0 : Fin N) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin N),
        (if x = 0 then (if j = 0 then (w 0)⁻¹ else -(w j * (w 0)⁻¹))
          else if x = j then 1 else 0) * w x = w j := by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro x hx hxj
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [hx0, hxj]
      · intro hnot
        exact absurd hj_mem hnot
    rw [hrest]
    simp only [hj, ↓reduceIte]
    have hcancel : -(w j * (w 0)⁻¹) * w 0 = -w j := by
      calc
        -(w j * (w 0)⁻¹) * w 0 = -(w j * ((w 0)⁻¹ * w 0)) := by ring
        _ = -w j := by rw [inv_mul_cancel₀ hw0, mul_one]
    linarith

/-- Equivalence of the transformed second-order equations of motion (Eq. (8)) and the
physical second-order equations of motion (Eq. (3)) under $V^{-\top}$ when $w_0 \neq 0$
and $k_n \ge 0$. -/
public theorem transformedSecondOrderResidual_eq_transpose_mulVec
    (M C K : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (w : Fin N → ℝ) (hw0 : w 0 ≠ 0)
    {k_n : ℝ} (hk_n : 0 ≤ k_n) (δ : ℝ) (f : Fin N → ℝ) (Ω t : ℝ)
    (q qd qdd : Fin N → ℝ) :
    transformedSecondOrderResidual M C K α w k_n δ f Ω t
        (toTransformedPos w δ q) (toTransformedVel w qd) (toTransformedVel w qdd) =
      (coordTransformVInv w)ᵀ *ᵥ
        secondOrderMechanicalResidual M C K α w k_n δ f Ω t q qd qdd := by
  have hq_rec : coordTransformVInv w *ᵥ toTransformedPos w δ q =
      q - δ • (coordTransformVInv w *ᵥ Pi.single 0 1) := by
    simp only [toTransformedPos, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      coordTransformVInv_mul_coordTransformV hw0, Matrix.one_mulVec]
  have hqd_rec : coordTransformVInv w *ᵥ toTransformedVel w qd = qd :=
    fromTransformedVel_toTransformedVel hw0 qd
  have hqdd_rec : coordTransformVInv w *ᵥ toTransformedVel w qdd = qdd :=
    fromTransformedVel_toTransformedVel hw0 qdd
  have hM : tildeMass M w *ᵥ toTransformedVel w qdd =
      (coordTransformVInv w)ᵀ *ᵥ (M *ᵥ qdd) := by
    simp [tildeMass, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hqdd_rec]
  have hC : (α • tildeDamping C w) *ᵥ toTransformedVel w qd =
      (coordTransformVInv w)ᵀ *ᵥ ((α • C) *ᵥ qd) := by
    simp [tildeDamping, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, hqd_rec]
  have hK : tildeStiffness K w *ᵥ toTransformedPos w δ q - δ • tildeGapForce K w =
      (coordTransformVInv w)ᵀ *ᵥ (K *ᵥ q) := by
    simp only [tildeStiffness, tildeGapForce, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hq_rec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, smul_neg, sub_neg_eq_add, sub_add_cancel]
  have hmax_kn : k_n * max (contactGap w δ q) 0 = max (k_n * contactGap w δ q) 0 := by
    rcases le_or_gt 0 (contactGap w δ q) with hg | hg
    · rw [max_eq_left hg, max_eq_left (mul_nonneg hk_n hg)]
    · rw [max_eq_right (le_of_lt hg),
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos hk_n (le_of_lt hg)), mul_zero]
  have hcontact : (k_n * max (toTransformedPos w δ q 0) 0) • Pi.single 0 1 =
      (coordTransformVInv w)ᵀ *ᵥ (-(unilateralContactForce k_n w δ q • w)) := by
    rw [toTransformedPos_zero_eq_contactGap, hmax_kn, unilateralContactForce, neg_smul, neg_neg,
      Matrix.mulVec_smul, transpose_coordTransformVInv_mulVec_w hw0]
  have hf : Real.cos (Ω * t) • tildeExtForce f w =
      (coordTransformVInv w)ᵀ *ᵥ (Real.cos (Ω * t) • f) := by
    simp [tildeExtForce, Matrix.mulVec_smul]
  simp only [transformedSecondOrderResidual, secondOrderMechanicalResidual,
    Matrix.mulVec_sub, Matrix.mulVec_add]
  rw [← hM, ← hC, ← hK, ← hf, hcontact, Matrix.mulVec_neg]
  abel

end BilinearMultiDOF

section FirstOrderLure

variable {N : ℕ} [NeZero N]

/-- System matrix $A(\alpha)$ of the first-order Lur'e state-space realization on
$\mathbb{R}^N \oplus \mathbb{R}^N$ (Eqs. (10)–(11)). -/
public noncomputable def lureStateMatrix (M C K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (α : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1
    (-(tildeMass M w)⁻¹ * tildeStiffness K w)
    (-(α • ((tildeMass M w)⁻¹ * tildeDamping C w)))

/-- Nonlinear contact jump vector $c$ in first-order Lur'e state space (Eq. (11)). -/
public noncomputable def lureJumpVec (M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n : ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim 0 ((-k_n) • ((tildeMass M w)⁻¹ *ᵥ Pi.single 0 1))

/-- Constant gap-induced vector $b$ in first-order Lur'e state space (Eq. (11)). -/
public noncomputable def lureGapVec (M K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim 0 ((tildeMass M w)⁻¹ *ᵥ tildeGapForce K w)

/-- External harmonic forcing vector $b_t$ in first-order Lur'e state space (Eq. (11)). -/
public noncomputable def lureForceVec (M : Matrix (Fin N) (Fin N) ℝ)
    (f w : Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim 0 ((tildeMass M w)⁻¹ *ᵥ tildeExtForce f w)

/-- First basis vector $e_1$ in $\mathbb{R}^N \oplus \mathbb{R}^N$ selecting $\tilde{q}_0$. -/
public def stateBasisOne : Fin N ⊕ Fin N → ℝ :=
  Pi.single (Sum.inl 0) 1

/-- Negative-subregion state matrix $A^-(\alpha) = A(\alpha)$ (Eq. (10)). -/
public noncomputable def lureStateMatrixNeg (M C K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (α : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  lureStateMatrix M C K w α

/-- Nonnegative-subregion state matrix $A^+(\alpha) = A(\alpha) + c e_1^\top$ (Eq. (10)). -/
public noncomputable def lureStateMatrixPos (M C K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n α : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  lureStateMatrix M C K w α + Matrix.vecMulVec (lureJumpVec M w k_n) stateBasisOne

/-- First-order Lur'e right-hand side
$A(\alpha) x + c \max(e_1^\top x, 0) + b \delta + b_t \cos(\Omega t)$ (Eq. (10)). -/
public noncomputable def lureFirstOrderRHS (M C K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n δ : ℝ) (f : Fin N → ℝ) (α Ω t : ℝ)
    (x : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  lureStateMatrix M C K w α *ᵥ x +
    max (dotProduct stateBasisOne x) 0 • lureJumpVec M w k_n +
    δ • lureGapVec M K w + Real.cos (Ω * t) • lureForceVec M f w

/-- Piecewise-affine expansion of `lureFirstOrderRHS` across $e_1^\top x < 0$ and
$e_1^\top x \ge 0$ (Eq. (10)). -/
public theorem lureFirstOrderRHS_eq_ite (M C K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n δ : ℝ) (f : Fin N → ℝ) (α Ω t : ℝ)
    (x : Fin N ⊕ Fin N → ℝ) :
    lureFirstOrderRHS M C K w k_n δ f α Ω t x =
      if dotProduct stateBasisOne x < 0 then
        lureStateMatrixNeg M C K w α *ᵥ x +
          δ • lureGapVec M K w + Real.cos (Ω * t) • lureForceVec M f w
      else
        lureStateMatrixPos M C K w k_n α *ᵥ x +
          δ • lureGapVec M K w + Real.cos (Ω * t) • lureForceVec M f w := by
  by_cases hlt : dotProduct stateBasisOne x < 0
  · simp [lureFirstOrderRHS, lureStateMatrixNeg, max_eq_right (le_of_lt hlt), hlt]
  · push Not at hlt
    simp only [lureFirstOrderRHS, lureStateMatrixPos, max_eq_left hlt, not_lt.mpr hlt, ↓reduceIte,
      Matrix.add_mulVec]
    have hrank : Matrix.vecMulVec (lureJumpVec M w k_n) stateBasisOne *ᵥ x =
        dotProduct stateBasisOne x • lureJumpVec M w k_n := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ j : Fin N ⊕ Fin N, lureJumpVec M w k_n i * stateBasisOne j * x j =
            ∑ j : Fin N ⊕ Fin N, lureJumpVec M w k_n i * (stateBasisOne j * x j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        _ = lureJumpVec M w k_n i * ∑ j : Fin N ⊕ Fin N, stateBasisOne j * x j :=
          (Finset.mul_sum _ _ _).symm
        _ = (∑ j : Fin N ⊕ Fin N, stateBasisOne j * x j) * lureJumpVec M w k_n i := by ring
    rw [hrank]

/-- Equivalence between the first-order Lur'e state-space ODE (Eq. (10)) and the transformed
second-order equation of motion (Eq. (8)) when $\det(\tilde{M})$ is invertible. -/
public theorem firstOrder_lure_equiv_secondOrder (M C K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (hM_unit : IsUnit (tildeMass M w).det)
    (k_n δ : ℝ) (f : Fin N → ℝ) (α Ω t : ℝ)
    (qtilde qdtilde qddtilde : Fin N → ℝ) :
    lureFirstOrderRHS M C K w k_n δ f α Ω t (Sum.elim qtilde qdtilde) =
      Sum.elim qdtilde qddtilde ↔
      transformedSecondOrderResidual M C K α w k_n δ f Ω t qtilde qdtilde qddtilde = 0 := by
  have hdot : dotProduct stateBasisOne (Sum.elim qtilde qdtilde) = qtilde 0 := by
    simp [stateBasisOne, dotProduct, Pi.single_apply]
  rw [lureFirstOrderRHS, hdot]
  have hblocks :
      lureStateMatrix M C K w α *ᵥ Sum.elim qtilde qdtilde =
        Sum.elim qdtilde
          ((-(tildeMass M w)⁻¹ * tildeStiffness K w) *ᵥ qtilde +
            (-(α • ((tildeMass M w)⁻¹ * tildeDamping C w))) *ᵥ qdtilde) := by
    ext i
    cases i with
    | inl i =>
      simp [lureStateMatrix, Matrix.fromBlocks_mulVec]
    | inr i =>
      simp [lureStateMatrix, Matrix.fromBlocks_mulVec]
  rw [hblocks]
  have hsplit :
      (Sum.elim qdtilde
          ((-(tildeMass M w)⁻¹ * tildeStiffness K w) *ᵥ qtilde +
            (-(α • ((tildeMass M w)⁻¹ * tildeDamping C w))) *ᵥ qdtilde) +
        max (qtilde 0) 0 • lureJumpVec M w k_n +
        δ • lureGapVec M K w + Real.cos (Ω * t) • lureForceVec M f w =
        Sum.elim qdtilde qddtilde) ↔
      ((-(tildeMass M w)⁻¹ * tildeStiffness K w) *ᵥ qtilde +
        (-(α • ((tildeMass M w)⁻¹ * tildeDamping C w))) *ᵥ qdtilde +
        max (qtilde 0) 0 • ((-k_n) • ((tildeMass M w)⁻¹ *ᵥ Pi.single 0 1)) +
        δ • ((tildeMass M w)⁻¹ *ᵥ tildeGapForce K w) +
        Real.cos (Ω * t) • ((tildeMass M w)⁻¹ *ᵥ tildeExtForce f w) = qddtilde) := by
    constructor
    · intro h
      ext i
      simpa [lureJumpVec, lureGapVec, lureForceVec] using congrFun h (Sum.inr i)
    · intro h
      ext i
      cases i with
      | inl i => simp [lureJumpVec, lureGapVec, lureForceVec]
      | inr i =>
        simpa [lureJumpVec, lureGapVec, lureForceVec] using congrFun h i
  rw [hsplit]
  have hMcancel : ((tildeMass M w)⁻¹ * tildeMass M w) *ᵥ qddtilde = qddtilde := by
    rw [Matrix.nonsing_inv_mul (tildeMass M w) hM_unit, Matrix.one_mulVec]
  have hrewrite :
      (-(tildeMass M w)⁻¹ * tildeStiffness K w) *ᵥ qtilde +
        (-(α • ((tildeMass M w)⁻¹ * tildeDamping C w))) *ᵥ qdtilde +
        max (qtilde 0) 0 • ((-k_n) • ((tildeMass M w)⁻¹ *ᵥ Pi.single 0 1)) +
        δ • ((tildeMass M w)⁻¹ *ᵥ tildeGapForce K w) +
        Real.cos (Ω * t) • ((tildeMass M w)⁻¹ *ᵥ tildeExtForce f w) - qddtilde =
      -((tildeMass M w)⁻¹ *ᵥ
        transformedSecondOrderResidual M C K α w k_n δ f Ω t qtilde qdtilde qddtilde) := by
    simp only [transformedSecondOrderResidual, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.neg_mul, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, smul_smul, hMcancel]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have hzero : (tildeMass M w)⁻¹ *ᵥ
        transformedSecondOrderResidual M C K α w k_n δ f Ω t qtilde qdtilde qddtilde = 0 := by
      have hsub := sub_eq_zero.mpr h
      rw [hrewrite, neg_eq_zero] at hsub
      exact hsub
    have hmul := congrArg (tildeMass M w *ᵥ ·) hzero
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (tildeMass M w) hM_unit,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  · intro hres
    apply sub_eq_zero.mp
    rw [hrewrite, hres, Matrix.mulVec_zero, neg_zero]

/-- Specialization of Eq. (10) to the conservative autonomous dynamics ($\alpha = 0$, $f = 0$)
governing Nonlinear Normal Modes (Eq. (11)). -/
public theorem conservative_autonomous_lure (M C K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n δ Ω t : ℝ) (x : Fin N ⊕ Fin N → ℝ) :
    lureFirstOrderRHS M C K w k_n δ 0 0 Ω t x =
      lureStateMatrix M C K w 0 *ᵥ x +
        max (dotProduct stateBasisOne x) 0 • lureJumpVec M w k_n +
        δ • lureGapVec M K w := by
  simp [lureFirstOrderRHS, lureForceVec, tildeExtForce]

end FirstOrderLure

end Papers.arxiv_2407_16096
