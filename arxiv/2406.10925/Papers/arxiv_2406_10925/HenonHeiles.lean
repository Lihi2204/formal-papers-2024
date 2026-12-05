module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Ru Lee, "Determination of the
   Hamiltonian from the Equations of Motion with Illustration from Examples", arXiv:2406.10925
   (v1), https://arxiv.org/abs/2406.10925. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_10925/README.md.
-/

public import Papers.arxiv_2406_10925.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hénon–Heiles System with Balanced Energy Loss–Gain

Formalization of Section 4.3 (`main.tex` lines 488–517) for Chung-Ru Lee, *Determination of the
Hamiltonian from the Equations of Motion with Illustration from Examples* (`arXiv:2406.10925v1`):

- **Non-canonical symplectic form**: `henonHeilesOmega γ` and `henonHeilesSymplecticForm γ` on
  `PhaseSpace 2` representing $\omega = dp \wedge dx + dq \wedge dy - \gamma\, dx \wedge dy$,
  with inverse matrix `henonHeilesOmegaInv γ`.
- **Nonlinear Hamiltonian and potential PDE**: for $H(p, q, x, y) = \frac{1}{2}(p^2 + q^2) +
  \frac{1}{2}(x^2 + y^2) + V(x, y)$, the Hamiltonian vector field $\mathbf{X}_H$ reproduces the
  evolutionary system if and only if $-\partial_x V = x^2 - y^2$ and
  $-\partial_y V = -2 x y$.
- **Explicit potential and uniqueness**: `henonHeilesV x y = y^2 * x - x^3 / 3` solves the PDE and
  is unique up to an additive constant among differentiable potentials; `henonHeilesH` generates
  both the first-order system via `hamiltonianVec` (and
  `TauCeti.SymplecticForm.hamiltonianVectorField`) and the second-order Hénon–Heiles equations
  with balanced loss–gain, while remaining conserved along every solution trajectory.

## Main declarations

- `Papers.arxiv_2406_10925.henonHeilesOmega`,
  `Papers.arxiv_2406_10925.henonHeilesSymplecticForm`
- `Papers.arxiv_2406_10925.henonHeilesV`, `Papers.arxiv_2406_10925.henonHeilesH`
- `Papers.arxiv_2406_10925.henonHeiles_potential_pde_iff`,
  `Papers.arxiv_2406_10925.eq_henonHeilesV_add_const_of_pde`
- `Papers.arxiv_2406_10925.hamiltonianVec_henonHeilesH`,
  `Papers.arxiv_2406_10925.henonHeiles_secondOrder_iff_firstOrder`,
  `Papers.arxiv_2406_10925.henonHeilesH_const_along_solution`

## Source correspondence

- `main.tex` lines 488–517.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix

/-! ### Symplectic form $\omega = dp \wedge dx + dq \wedge dy - \gamma\, dx \wedge dy$ -/

/-- The $2 \times 2$ skew-symmetric loss–gain gyroscopic matrix
$\begin{pmatrix} 0 & -\gamma \\ \gamma & 0 \end{pmatrix}$. -/
def henonHeilesGyro (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -γ else if i = 1 ∧ j = 0 then γ else 0

theorem henonHeilesGyro_def (γ : ℝ) :
    henonHeilesGyro γ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then -γ else if i = 1 ∧ j = 0 then γ else 0 := by rfl

@[simp]
theorem henonHeilesGyro_apply (γ : ℝ) (i j : Fin 2) :
    henonHeilesGyro γ i j =
      if i = 0 ∧ j = 1 then -γ else if i = 1 ∧ j = 0 then γ else 0 := by rfl

/-- The matrix of $\omega = dp \wedge dx + dq \wedge dy - \gamma\, dx \wedge dy$ on
`PhaseSpace 2` (`main.tex` line 499). -/
def henonHeilesOmega (γ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 0 1 (-1) (henonHeilesGyro γ)

theorem henonHeilesOmega_def (γ : ℝ) :
    henonHeilesOmega γ = fromBlocks 0 1 (-1) (henonHeilesGyro γ) := by rfl

/-- Explicit inverse $\underline{\omega}^{-1} = \begin{pmatrix} G & -I_2 \\ I_2 & 0 \end{pmatrix}$
where $G = \begin{pmatrix} 0 & -\gamma \\ \gamma & 0 \end{pmatrix}$. -/
def henonHeilesOmegaInv (γ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (henonHeilesGyro γ) (-1) 1 0

theorem henonHeilesOmegaInv_def (γ : ℝ) :
    henonHeilesOmegaInv γ = fromBlocks (henonHeilesGyro γ) (-1) 1 0 := by rfl

theorem henonHeilesOmega_mul_inv (γ : ℝ) :
    henonHeilesOmega γ * henonHeilesOmegaInv γ = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [henonHeilesOmega, henonHeilesOmegaInv, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]

theorem henonHeilesOmegaInv_mul (γ : ℝ) :
    henonHeilesOmegaInv γ * henonHeilesOmega γ = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [henonHeilesOmega, henonHeilesOmegaInv, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]

theorem isAlternating_henonHeilesOmega (γ : ℝ) : (henonHeilesOmega γ).IsAlternating := by
  rw [Matrix.isAlternating_iff_transpose_eq_neg (fun x hx ↦ by linarith)]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [henonHeilesOmega]

theorem isUnit_henonHeilesOmega (γ : ℝ) : IsUnit (henonHeilesOmega γ) :=
  ⟨⟨henonHeilesOmega γ, henonHeilesOmegaInv γ,
    henonHeilesOmega_mul_inv γ, henonHeilesOmegaInv_mul γ⟩, rfl⟩

@[simp]
theorem inv_henonHeilesOmega (γ : ℝ) : (henonHeilesOmega γ)⁻¹ = henonHeilesOmegaInv γ :=
  inv_eq_right_inv (henonHeilesOmega_mul_inv γ)

/-- The non-canonical symplectic $2$-form $\omega = dp \wedge dx + dq \wedge dy - \gamma\,
dx \wedge dy$ on `PhaseSpace 2` (`main.tex` line 499). -/
noncomputable def henonHeilesSymplecticForm (γ : ℝ) : TauCeti.SymplecticForm (PhaseSpace 2) :=
  symplecticFormOfMatrix (henonHeilesOmega γ)
    (isAlternating_henonHeilesOmega γ) (isUnit_henonHeilesOmega γ)

@[simp]
theorem symplecticMatrix_henonHeilesSymplecticForm (γ : ℝ) :
    symplecticMatrix (henonHeilesSymplecticForm γ) = henonHeilesOmega γ :=
  symplecticMatrix_symplecticFormOfMatrix _ _ _

/-- Coordinate evaluation of `henonHeilesSymplecticForm γ` on `(p₁, q₁, x₁, y₁)` and
`(p₂, q₂, x₂, y₂)`. -/
theorem henonHeilesSymplecticForm_apply (γ : ℝ) (u v : PhaseSpace 2) :
    henonHeilesSymplecticForm γ u v =
      (u (Sum.inl 0) * v (Sum.inr 0) - u (Sum.inr 0) * v (Sum.inl 0)) +
      (u (Sum.inl 1) * v (Sum.inr 1) - u (Sum.inr 1) * v (Sum.inl 1)) -
      γ * (u (Sum.inr 0) * v (Sum.inr 1) - u (Sum.inr 1) * v (Sum.inr 0)) := by
  rw [henonHeilesSymplecticForm, symplecticFormOfMatrix_apply, henonHeilesOmega_def]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, henonHeilesGyro_apply]
  norm_num
  ring

/-! ### General quadratic-plus-potential Hamiltonian and PDE derivation -/

/-- General Hénon–Heiles Hamiltonian ansatz $H(p, q, x, y) = \frac{1}{2}(p^2 + q^2) +
\frac{1}{2}(x^2 + y^2) + V(x, y)$ (`main.tex` line 497). -/
noncomputable def henonHeilesAnsatz (V : (Fin 2 → ℝ) → ℝ) (ξ : PhaseSpace 2) : ℝ :=
  (1 / 2 : ℝ) * (ξ (Sum.inl 0) ^ 2 + ξ (Sum.inl 1) ^ 2 +
    ξ (Sum.inr 0) ^ 2 + ξ (Sum.inr 1) ^ 2) + V (positionCoord ξ)

theorem henonHeilesAnsatz_def (V : (Fin 2 → ℝ) → ℝ) (ξ : PhaseSpace 2) :
    henonHeilesAnsatz V ξ =
      (1 / 2 : ℝ) * (ξ (Sum.inl 0) ^ 2 + ξ (Sum.inl 1) ^ 2 +
        ξ (Sum.inr 0) ^ 2 + ξ (Sum.inr 1) ^ 2) + V (positionCoord ξ) := by rfl

private lemma hasFDerivAt_henonHeilesAnsatz {V : (Fin 2 → ℝ) → ℝ} {ξ : PhaseSpace 2}
    {gx gy : ℝ}
    (hV : HasFDerivAt V
      (gx • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       gy • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      (positionCoord ξ)) :
    HasFDerivAt (henonHeilesAnsatz V)
      (quadGradCLM (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ξ +
        (gx • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 0) +
         gy • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 1)))
      ξ := by
  have hfn : henonHeilesAnsatz V = fun η : PhaseSpace 2 ↦
      quadraticHamiltonian (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) η +
        V (positionCoord η) := by
    ext η
    simp only [henonHeilesAnsatz_def, quadraticHamiltonian_def, one_mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  rw [hfn]
  have h1 : HasFDerivAt
      (quadraticHamiltonian (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
      (quadGradCLM (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ξ) ξ :=
    hasFDerivAt_quadraticHamiltonian isSymm_one ξ
  let Lpos : PhaseSpace 2 →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := positionCoord
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
  have h2 : HasFDerivAt (fun η : PhaseSpace 2 ↦ V (positionCoord η))
      (gx • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 0) +
       gy • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 1))
      ξ := by
    refine (hV.comp ξ Lpos.hasFDerivAt).congr_fderiv ?_
    ext v
    simp [Lpos]
  exact h1.add h2

/-- Target first-order Hénon–Heiles vector field with balanced loss–gain (`main.tex`
`\label{eq:higher}`, lines 502–507):
$(\dot{p}, \dot{q}, \dot{x}, \dot{y}) = (-\gamma q - x + x^2 - y^2,\, \gamma p - y - 2xy,\,
p,\, q)$. -/
def henonHeilesRHS (γ : ℝ) (ξ : PhaseSpace 2) : PhaseSpace 2 :=
  phaseVec
    (![-γ * ξ (Sum.inl 1) - ξ (Sum.inr 0) + ξ (Sum.inr 0) ^ 2 - ξ (Sum.inr 1) ^ 2,
       γ * ξ (Sum.inl 0) - ξ (Sum.inr 1) - 2 * ξ (Sum.inr 0) * ξ (Sum.inr 1)])
    (![ξ (Sum.inl 0), ξ (Sum.inl 1)])

theorem henonHeilesRHS_def (γ : ℝ) (ξ : PhaseSpace 2) :
    henonHeilesRHS γ ξ =
      phaseVec
        (![-γ * ξ (Sum.inl 1) - ξ (Sum.inr 0) + ξ (Sum.inr 0) ^ 2 - ξ (Sum.inr 1) ^ 2,
           γ * ξ (Sum.inl 0) - ξ (Sum.inr 1) - 2 * ξ (Sum.inr 0) * ξ (Sum.inr 1)])
        (![ξ (Sum.inl 0), ξ (Sum.inl 1)]) := by rfl

/-- PDE derivation (`main.tex` lines 509–513): for any differentiable potential $V(x, y)$, the
Hamiltonian ansatz `henonHeilesAnsatz V` under `henonHeilesSymplecticForm γ` yields the
evolutionary vector field `henonHeilesRHS γ` at $\xi = (p, q, x, y)$ if and only if
$-\partial_x V(x, y) = x^2 - y^2$ and $-\partial_y V(x, y) = -2 x y$. -/
theorem henonHeiles_potential_pde_iff (γ : ℝ) {V : (Fin 2 → ℝ) → ℝ} {ξ : PhaseSpace 2}
    (hV : DifferentiableAt ℝ V (positionCoord ξ)) :
    hamiltonianVec (henonHeilesSymplecticForm γ) (henonHeilesAnsatz V) ξ =
        henonHeilesRHS γ ξ ↔
      -fderiv ℝ V (positionCoord ξ) (Pi.single 0 1) =
          ξ (Sum.inr 0) ^ 2 - ξ (Sum.inr 1) ^ 2 ∧
      -fderiv ℝ V (positionCoord ξ) (Pi.single 1 1) =
          -2 * ξ (Sum.inr 0) * ξ (Sum.inr 1) := by
  let gx : ℝ := fderiv ℝ V (positionCoord ξ) (Pi.single 0 1)
  let gy : ℝ := fderiv ℝ V (positionCoord ξ) (Pi.single 1 1)
  have hV_deriv : HasFDerivAt V
      (gx • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       gy • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      (positionCoord ξ) := by
    refine hV.hasFDerivAt.congr_fderiv ?_
    ext w
    have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hw]
    simp only [map_add, map_smul, smul_eq_mul, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply]
    ring
  have hf := (hasFDerivAt_henonHeilesAnsatz hV_deriv).fderiv
  let g : PhaseSpace 2 :=
    phaseVec ![ξ (Sum.inl 0), ξ (Sum.inl 1)] ![ξ (Sum.inr 0) + gx, ξ (Sum.inr 1) + gy]
  have hg : ∀ v : PhaseSpace 2, fderiv ℝ (henonHeilesAnsatz V) ξ v = g ⬝ᵥ v := by
    intro v
    rw [hf]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      quadGradCLM_apply, one_mulVec, ContinuousLinearMap.proj_apply, smul_eq_mul,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, g, phaseVec_inl, phaseVec_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hamiltonianVec_eq_inv_mulVec (henonHeilesSymplecticForm γ) (henonHeilesAnsatz V) ξ g hg,
    symplecticMatrix_henonHeilesSymplecticForm, inv_henonHeilesOmega]
  have hmul : henonHeilesOmegaInv γ *ᵥ g =
      phaseVec
        ![-γ * ξ (Sum.inl 1) - (ξ (Sum.inr 0) + gx), γ * ξ (Sum.inl 0) - (ξ (Sum.inr 1) + gy)]
        ![ξ (Sum.inl 0), ξ (Sum.inl 1)] := by
    ext k
    rcases k with k | k <;> fin_cases k <;>
      simp [henonHeilesOmegaInv, henonHeilesGyro, mulVec, dotProduct, Fin.sum_univ_two,
        g, phaseVec_inl, phaseVec_inr] <;>
      ring
  rw [hmul, henonHeilesRHS_def, phaseVec_eq_iff]
  constructor
  · rintro ⟨h1, _⟩
    have h0 := congrFun h1 0
    have h1' := congrFun h1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨?_, rfl⟩
    ext i
    fin_cases i
    · change -γ * ξ (Sum.inl 1) - (ξ (Sum.inr 0) + gx) =
        -γ * ξ (Sum.inl 1) - ξ (Sum.inr 0) + ξ (Sum.inr 0) ^ 2 - ξ (Sum.inr 1) ^ 2
      linarith
    · change γ * ξ (Sum.inl 0) - (ξ (Sum.inr 1) + gy) =
        γ * ξ (Sum.inl 0) - ξ (Sum.inr 1) - 2 * ξ (Sum.inr 0) * ξ (Sum.inr 1)
      linarith

/-! ### Explicit Hénon–Heiles potential, uniqueness, and trajectory equivalence -/

/-- Explicit Hénon–Heiles cubic potential $V(x, y) = y^2 x - \frac{1}{3} x^3$ (`main.tex`
line 514). -/
noncomputable def henonHeilesV (x y : ℝ) : ℝ :=
  y ^ 2 * x - x ^ 3 / 3

theorem henonHeilesV_def (x y : ℝ) : henonHeilesV x y = y ^ 2 * x - x ^ 3 / 3 := by rfl

/-- Explicit Hénon–Heiles Hamiltonian
$H(p, q, x, y) = \frac{1}{2}(p^2 + q^2) + \frac{1}{2}(x^2 + y^2) + y^2 x - \frac{1}{3} x^3$
(`main.tex` lines 497, 514). -/
noncomputable def henonHeilesH (ξ : PhaseSpace 2) : ℝ :=
  henonHeilesAnsatz (fun z ↦ henonHeilesV (z 0) (z 1)) ξ

theorem henonHeilesH_def (ξ : PhaseSpace 2) :
    henonHeilesH ξ =
      (1 / 2 : ℝ) * (ξ (Sum.inl 0) ^ 2 + ξ (Sum.inl 1) ^ 2 +
        ξ (Sum.inr 0) ^ 2 + ξ (Sum.inr 1) ^ 2) +
      henonHeilesV (ξ (Sum.inr 0)) (ξ (Sum.inr 1)) := by
  simp only [henonHeilesH, henonHeilesAnsatz_def, positionCoord_apply]

theorem hasFDerivAt_henonHeilesV (z : Fin 2 → ℝ) :
    HasFDerivAt (fun w : Fin 2 → ℝ ↦ henonHeilesV (w 0) (w 1))
      ((z 1 ^ 2 - z 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       (2 * z 0 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
  have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsq : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 ^ 2)
      ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
    refine (h1.pow 2).congr_fderiv ?_
    ext v; simp
  have hprod : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 ^ 2 * w 0)
      ((z 1 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       (2 * z 0 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
    refine (hsq.mul h0).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hcube : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 3 / 3)
      ((z 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z := by
    have hfn : (fun w : Fin 2 → ℝ ↦ w 0 ^ 3 / 3) = fun w ↦ (1 / 3 : ℝ) * w 0 ^ 3 := by
      ext w; ring
    rw [hfn]
    refine ((h0.pow 3).const_mul (1 / 3 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  refine (hprod.sub hcube).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Uniqueness of the Hénon–Heiles potential up to an additive constant (`main.tex`
lines 510–514): any everywhere-differentiable $W : \mathbb{R}^2 \to \mathbb{R}$ solving
$-\partial_x W = x^2 - y^2$ and $-\partial_y W = -2xy$ satisfies $W(z) = V(z_0, z_1) + C$. -/
theorem eq_henonHeilesV_add_const_of_pde {W : (Fin 2 → ℝ) → ℝ} (hW : Differentiable ℝ W)
    (hx : ∀ z : Fin 2 → ℝ, -fderiv ℝ W z (Pi.single 0 1) = z 0 ^ 2 - z 1 ^ 2)
    (hy : ∀ z : Fin 2 → ℝ, -fderiv ℝ W z (Pi.single 1 1) = -2 * z 0 * z 1) :
    ∃ C : ℝ, ∀ z : Fin 2 → ℝ, W z = henonHeilesV (z 0) (z 1) + C := by
  let Vfn : (Fin 2 → ℝ) → ℝ := fun z ↦ henonHeilesV (z 0) (z 1)
  let D : (Fin 2 → ℝ) → ℝ := fun z ↦ W z - Vfn z
  have hD_zero : ∀ z : Fin 2 → ℝ, fderiv ℝ D z = 0 := by
    intro z
    have hV_deriv := hasFDerivAt_henonHeilesV z
    have hf : fderiv ℝ D z = fderiv ℝ W z - fderiv ℝ Vfn z :=
      fderiv_sub (hW z) hV_deriv.differentiableAt
    rw [hf]
    ext v
    have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [sub_apply, map_add, map_smul, smul_eq_mul, zero_apply]
    have hx' : fderiv ℝ W z (Pi.single 0 1) = z 1 ^ 2 - z 0 ^ 2 := by linarith [hx z]
    have hy' : fderiv ℝ W z (Pi.single 1 1) = 2 * z 0 * z 1 := by linarith [hy z]
    have hvx : fderiv ℝ Vfn z (Pi.single 0 1) = z 1 ^ 2 - z 0 ^ 2 := by
      rw [hV_deriv.fderiv]; simp
    have hvy : fderiv ℝ Vfn z (Pi.single 1 1) = 2 * z 0 * z 1 := by
      rw [hV_deriv.fderiv]; simp
    rw [hx', hy', hvx, hvy]
    ring
  have hconst := is_const_of_fderiv_eq_zero
    (fun z ↦ (hW z).sub (hasFDerivAt_henonHeilesV z).differentiableAt) hD_zero
  refine ⟨D 0, fun z ↦ ?_⟩
  have hz := hconst z 0
  change W z - Vfn z = W 0 - Vfn 0 at hz
  linarith

/-- The Hénon–Heiles Hamiltonian `henonHeilesH` under `henonHeilesSymplecticForm γ` produces
exactly the first-order evolutionary equations (`main.tex` `\label{eq:higher}`, lines 503–506). -/
@[simp]
theorem hamiltonianVec_henonHeilesH (γ : ℝ) (ξ : PhaseSpace 2) :
    hamiltonianVec (henonHeilesSymplecticForm γ) henonHeilesH ξ = henonHeilesRHS γ ξ := by
  have hV := hasFDerivAt_henonHeilesV (positionCoord ξ)
  change hamiltonianVec (henonHeilesSymplecticForm γ)
      (henonHeilesAnsatz (fun z ↦ henonHeilesV (z 0) (z 1))) ξ = henonHeilesRHS γ ξ
  rw [henonHeiles_potential_pde_iff γ hV.differentiableAt, hV.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, positionCoord_apply]
  norm_num

/-- Coordinate Poisson bracket form (`main.tex` `\label{eq:hamiltonian}`):
$\{\xi_i, H\}_\omega = (\mathbf{X}_H)_i$ reproduces eqs. (503–506). -/
theorem poissonBracket_coord_henonHeilesH (γ : ℝ) (ξ : PhaseSpace 2) (i : Fin 2 ⊕ Fin 2) :
    poissonBracket (henonHeilesSymplecticForm γ) (fun η ↦ η i) henonHeilesH ξ =
      henonHeilesRHS γ ξ i := by
  rw [poissonBracket_coord, hamiltonianVec_henonHeilesH]

/-- The second-order Hénon–Heiles system with balanced energy loss–gain (`main.tex` lines 491–494):
$\ddot{x} + \gamma \dot{y} + x = x^2 - y^2$, $\ddot{y} - \gamma \dot{x} + y = -2 x y$. -/
def SatisfiesHenonHeilesODE (γ : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∃ x' y' x'' y'' : ℝ → ℝ,
    (∀ t, HasDerivAt x (x' t) t) ∧ (∀ t, HasDerivAt y (y' t) t) ∧
    (∀ t, HasDerivAt x' (x'' t) t) ∧ (∀ t, HasDerivAt y' (y'' t) t) ∧
    ∀ t, x'' t + γ * y' t + x t = x t ^ 2 - y t ^ 2 ∧
         y'' t - γ * x' t + y t = -2 * x t * y t

/-- A smooth phase-space curve $\xi(t) = (p(t), q(t), x(t), y(t))$ is an integral curve of
`hamiltonianVec (henonHeilesSymplecticForm γ) henonHeilesH` if and only if $(x, y)$ solves the
second-order Hénon–Heiles equations with balanced loss–gain and $(p, q) = (\dot{x}, \dot{y})$
(`main.tex` lines 490–508). -/
theorem henonHeiles_secondOrder_iff_firstOrder (γ : ℝ) (x y : ℝ → ℝ) :
    SatisfiesHenonHeilesODE γ x y ↔
      ∃ p q : ℝ → ℝ, ∀ t,
        HasDerivAt (fun s ↦ phaseVec ![p s, q s] ![x s, y s])
          (hamiltonianVec (henonHeilesSymplecticForm γ) henonHeilesH
            (phaseVec ![p t, q t] ![x t, y t])) t := by
  constructor
  · rintro ⟨x', y', x'', y'', hx, hy, hx', hy', hode⟩
    refine ⟨x', y', fun t ↦ ?_⟩
    rw [hamiltonianVec_henonHeilesH, henonHeilesRHS_def]
    have hderiv : HasDerivAt (fun s ↦ phaseVec ![x' s, y' s] ![x s, y s])
        (phaseVec ![x'' t, y'' t] ![x' t, y' t]) t := by
      refine hasDerivAt_phaseVec ?_ ?_
      · rw [hasDerivAt_pi]; intro i; fin_cases i <;> simp [hx', hy']
      · rw [hasDerivAt_pi]; intro i; fin_cases i <;> simp [hx, hy]
    refine hderiv.congr_deriv ?_
    ext k
    rcases k with k | k <;> fin_cases k <;>
      simp only [phaseVec_inl, phaseVec_inr]
    · change x'' t = -γ * y' t - x t + x t ^ 2 - y t ^ 2
      linarith [(hode t).1]
    · change y'' t = γ * x' t - y t - 2 * x t * y t
      linarith [(hode t).2]
    · rfl
    · rfl
  · rintro ⟨p, q, hξ⟩
    have hx : ∀ t, HasDerivAt x (p t) t := fun t ↦ by
      have h := hξ t
      rw [hasDerivAt_pi] at h
      have hi := h (Sum.inr 0)
      rw [hamiltonianVec_henonHeilesH, henonHeilesRHS_def] at hi
      simpa [phaseVec_inr, phaseVec_inl] using hi
    have hy : ∀ t, HasDerivAt y (q t) t := fun t ↦ by
      have h := hξ t
      rw [hasDerivAt_pi] at h
      have hi := h (Sum.inr 1)
      rw [hamiltonianVec_henonHeilesH, henonHeilesRHS_def] at hi
      simpa [phaseVec_inr, phaseVec_inl] using hi
    have hp : ∀ t, HasDerivAt p
        (-γ * q t - x t + x t ^ 2 - y t ^ 2) t := fun t ↦ by
      have h := hξ t
      rw [hasDerivAt_pi] at h
      have hi := h (Sum.inl 0)
      rw [hamiltonianVec_henonHeilesH, henonHeilesRHS_def] at hi
      simpa [phaseVec_inr, phaseVec_inl] using hi
    have hq : ∀ t, HasDerivAt q
        (γ * p t - y t - 2 * x t * y t) t := fun t ↦ by
      have h := hξ t
      rw [hasDerivAt_pi] at h
      have hi := h (Sum.inl 1)
      rw [hamiltonianVec_henonHeilesH, henonHeilesRHS_def] at hi
      simpa [phaseVec_inr, phaseVec_inl] using hi
    refine ⟨p, q, fun t ↦ -γ * q t - x t + x t ^ 2 - y t ^ 2,
      fun t ↦ γ * p t - y t - 2 * x t * y t, hx, hy, hp, hq, fun t ↦ ?_⟩
    constructor <;> ring

/-- Energy conservation along any integral curve of the Hénon–Heiles vector field
(proved directly via `TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField`).
-/
theorem henonHeilesH_const_along_solution (γ : ℝ) {ξ : ℝ → PhaseSpace 2}
    (hξ : ∀ t, HasDerivAt ξ
      (hamiltonianVec (henonHeilesSymplecticForm γ) henonHeilesH (ξ t)) t)
    (t : ℝ) :
    henonHeilesH (ξ t) = henonHeilesH (ξ 0) := by
  have hV_diff : ∀ η : PhaseSpace 2, DifferentiableAt ℝ henonHeilesH η := by
    intro η
    have hq := (hasFDerivAt_quadraticHamiltonian
      (isSymm_one : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).IsSymm) η).differentiableAt
    let Lpos : PhaseSpace 2 →L[ℝ] (Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := positionCoord
          map_add' := fun _ _ ↦ by ext i; simp
          map_smul' := fun _ _ ↦ by ext i; simp }
    have hv : DifferentiableAt ℝ (fun u : PhaseSpace 2 ↦
        henonHeilesV (positionCoord u 0) (positionCoord u 1)) η :=
      ((hasFDerivAt_henonHeilesV (positionCoord η)).comp η Lpos.hasFDerivAt).differentiableAt
    have heq : henonHeilesH = fun u : PhaseSpace 2 ↦
        quadraticHamiltonian (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) u +
          henonHeilesV (positionCoord u 0) (positionCoord u 1) := by
      ext u
      simp only [henonHeilesH_def, quadraticHamiltonian_def, one_mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, positionCoord_apply]
      ring
    rw [heq]
    exact hq.add hv
  have hneg : ∀ s, HasDerivAt (fun τ ↦ ξ (-τ))
      ((henonHeilesSymplecticForm γ).hamiltonianVectorField henonHeilesH (ξ (-s))) s := by
    intro s
    have hcomp := (hξ (-s)).scomp s (hasDerivAt_neg s)
    simp only [hamiltonianVec_def, smul_neg, neg_smul, one_smul, neg_neg] at hcomp
    exact hcomp
  have hconst := (henonHeilesSymplecticForm γ).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    isPreconnected_univ
    (fun s _ ↦ (hneg s).hasDerivWithinAt)
    (fun s _ ↦ hV_diff (ξ (-s)))
    (Set.mem_univ (-t)) (Set.mem_univ (0 : ℝ))
  simpa using hconst.symm

/-- Non-degenerate critical-point witness at $(p, q, x, y) = (0, 0, 1, 0)$ where the equilibrium
equations hold (`henonHeilesRHS γ ξ = 0`) and `henonHeilesH ξ = 1 / 6`. -/
theorem henonHeiles_equilibrium_witness (γ : ℝ) :
    let ξ : PhaseSpace 2 := phaseVec ![0, 0] ![1, 0]
    hamiltonianVec (henonHeilesSymplecticForm γ) henonHeilesH ξ = 0 ∧
      henonHeilesH ξ = (1 / 6 : ℝ) := by
  intro ξ
  rw [hamiltonianVec_henonHeilesH, henonHeilesRHS_def]
  constructor
  · ext k; rcases k with k | k <;> fin_cases k <;> simp [ξ, phaseVec_inl, phaseVec_inr]
  · simp [ξ, henonHeilesH_def, henonHeilesV_def, phaseVec_inl, phaseVec_inr]
    norm_num

end Papers.arxiv_2406_10925
