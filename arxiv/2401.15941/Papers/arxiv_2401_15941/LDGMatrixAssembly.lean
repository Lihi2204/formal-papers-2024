module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2401_15941.LDGBilinearForms

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ Matrix Assembly, LDG Elimination, and Quadrature

Formalization under standard Lean axioms of the $\mathcal{Q}^0$ and general
$\mathcal{Q}^{\mathbf{k}}$ ($k = 0, 1, 2$) discrete LDG matrix assembly ($M_h, S_h, \Lambda_{h,T},
tensor-product Gauss–Legendre quadrature–based $\Lambda_{h,T}$ assembly from Section 3.4 of
Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- Assembled $\mathcal{Q}^0$ matrices:
  `massMatrixQ0`, `stiffnessQ0Periodic1D`, `stiffnessQ0Neumann1D`, `stiffnessQ0Periodic2D`,
  `stiffnessQ0Neumann2D`, `absorptionMatrixQ0`, `atomicMatrixQ0`, `atomicMatrixQ0Scaled`.
- Assembled general $\mathcal{Q}^{\mathbf{k}}$ (`k₁, k₂ : Fin 3`) matrices and `L²`/quadrature
  bridges:
  `massMatrixQk`, `l2InnerQk_eq_dotProduct_massMatrixQk`, `massMatrixQk_q0_apply`,
  `absorptionMatrixQk`, `sum_gaussQuadCell2D_qk_eq_dotProduct_absorptionMatrixQk`.
- $\mathcal{Q}^0$ LDG elimination theorems:
  `ldgLPeriodic1D_of_grad_eq_mulVec`, `ldgLNeumann1D_of_grad_eq_mulVec`,
  `ldgLPeriodic2D_of_grad_eq_mulVec`, `ldgLNeumann2D_of_grad_eq_mulVec`.
- Tensor-product Gauss quadrature and $\mathcal{Q}^0$ reaction assembly:
  `gaussQuadCell2D`, `gaussQuadCell2D_q0`, `gaussQuadCell2D_q0_exact_const`,
  `gaussQuadCell2D_q0_exact_bilinear`, `sum_gaussQuadCell2D_q0_eq_dotProduct_absorptionMatrixQ0`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 3.4, Eqs. (3.6)–(3.9) (lines 604–670).

## Formalization Notes

- Eq. (3.1b) and Eq. (3.4b) write $z^3(B - E)$ in the predictor `B`-equation instead of
  $4 z^3(E - B)$ from Eq. (2.1b), while Eq. (3.7b) writes $Z_h$ with entries corresponding to
  $z^3$. Both `atomicMatrixQ0` ($z^3$) and `atomicMatrixQ0Scaled` ($4 z^3$) are formalized.
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators Kronecker Matrix

/-! ### $\mathcal{Q}^0$ Matrix Definitions and LDG Elimination -/

section MatrixAssembly

/-- Assembled $\mathcal{Q}^0$ mass matrix `M_h = vol • 1` on cell index type `ι`. -/
def massMatrixQ0 (ι : Type*) [DecidableEq ι] (vol : ℝ) : Matrix ι ι ℝ :=
  vol • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `massMatrixQ0`. -/
theorem massMatrixQ0_def (ι : Type*) [DecidableEq ι] (vol : ℝ) :
    massMatrixQ0 ι vol = vol • (1 : Matrix ι ι ℝ) := by rfl

@[simp, grind =]
theorem massMatrixQ0_apply (ι : Type*) [DecidableEq ι] (vol : ℝ) (c c' : ι) :
    massMatrixQ0 ι vol c c' = if c = c' then vol else 0 := by
  simp [massMatrixQ0_def, Matrix.one_apply]

/-- Assembled 1D periodic $\mathcal{Q}^0$ stiffness matrix `S_h = -(1 / h) • L_N` on `ZMod N`. -/
noncomputable def stiffnessQ0Periodic1D (N : ℕ) [NeZero N] (h : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  -(1 / h) • Matrix.periodicLaplacian N

/-- Definitional unfolding of `stiffnessQ0Periodic1D`. -/
theorem stiffnessQ0Periodic1D_def (N : ℕ) [NeZero N] (h : ℝ) :
    stiffnessQ0Periodic1D N h = -(1 / h) • Matrix.periodicLaplacian N := by rfl

@[simp, grind =]
theorem stiffnessQ0Periodic1D_apply (N : ℕ) [NeZero N] (h : ℝ) (i j : ZMod N) :
    stiffnessQ0Periodic1D N h i j = -(1 / h) * Matrix.periodicLaplacian N i j := by rfl

/-- Assembled 1D homogeneous Neumann $\mathcal{Q}^0$ stiffness matrix `S_h = -(1 / h) • L_N^{Neu}`
on `Fin N`. -/
noncomputable def stiffnessQ0Neumann1D (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(1 / h) • Matrix.neumannLaplacian1D N

/-- Definitional unfolding of `stiffnessQ0Neumann1D`. -/
theorem stiffnessQ0Neumann1D_def (N : ℕ) (h : ℝ) :
    stiffnessQ0Neumann1D N h = -(1 / h) • Matrix.neumannLaplacian1D N := by rfl

@[simp, grind =]
theorem stiffnessQ0Neumann1D_apply (N : ℕ) (h : ℝ) (i j : Fin N) :
    stiffnessQ0Neumann1D N h i j = -(1 / h) * Matrix.neumannLaplacian1D N i j := by rfl

/-- Assembled 2D periodic $\mathcal{Q}^0$ stiffness matrix
`S_h = -((hy / hx) • (L_{Nx} ⊗ₖ 1) + (hx / hy) • (1 ⊗ₖ L_{Ny}))` on `ZMod Nx × ZMod Ny`. -/
noncomputable def stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  -((hy / hx) • (Matrix.periodicLaplacian Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) +
    (hx / hy) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ Matrix.periodicLaplacian Ny))

/-- Definitional unfolding of `stiffnessQ0Periodic2D`. -/
theorem stiffnessQ0Periodic2D_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ) :
    stiffnessQ0Periodic2D Nx Ny hx hy =
      -((hy / hx) • (Matrix.periodicLaplacian Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) +
        (hx / hy) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ Matrix.periodicLaplacian Ny)) := by
  rfl

@[simp, grind =]
theorem stiffnessQ0Periodic2D_apply (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) (p q : ZMod Nx × ZMod Ny) : stiffnessQ0Periodic2D Nx Ny hx hy p q =
    -((hy / hx) * (Matrix.periodicLaplacian Nx p.1 q.1 * (if p.2 = q.2 then 1 else 0)) +
      (hx / hy) * ((if p.1 = q.1 then 1 else 0) * Matrix.periodicLaplacian Ny p.2 q.2)) := by
  simp [stiffnessQ0Periodic2D_def, Matrix.one_apply]

/-- Assembled 2D homogeneous Neumann $\mathcal{Q}^0$ stiffness matrix
`S_h = -((hy / hx) • (L_{Nx}^{Neu} ⊗ₖ 1) + (hx / hy) • (1 ⊗ₖ L_{Ny}^{Neu}))` on
`Fin Nx × Fin Ny`. -/
noncomputable def stiffnessQ0Neumann2D (Nx Ny : ℕ) (hx hy : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  -((hy / hx) • (Matrix.neumannLaplacian1D Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
    (hx / hy) • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Matrix.neumannLaplacian1D Ny))

/-- Definitional unfolding of `stiffnessQ0Neumann2D`. -/
theorem stiffnessQ0Neumann2D_def (Nx Ny : ℕ) (hx hy : ℝ) : stiffnessQ0Neumann2D Nx Ny hx hy =
    -((hy / hx) • (Matrix.neumannLaplacian1D Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (hx / hy) • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Matrix.neumannLaplacian1D Ny)) := by
  rfl

@[simp, grind =]
theorem stiffnessQ0Neumann2D_apply (Nx Ny : ℕ) (hx hy : ℝ)
    (p q : Fin Nx × Fin Ny) : stiffnessQ0Neumann2D Nx Ny hx hy p q =
    -((hy / hx) * (Matrix.neumannLaplacian1D Nx p.1 q.1 * (if p.2 = q.2 then 1 else 0)) +
      (hx / hy) * ((if p.1 = q.1 then 1 else 0) * Matrix.neumannLaplacian1D Ny p.2 q.2)) := by
  simp [stiffnessQ0Neumann2D_def, Matrix.one_apply]

/-- Assembled $\mathcal{Q}^0$ absorption matrix `Λ_{h,T} = diagonal (fun c ↦ vol * σ c)`. -/
def absorptionMatrixQ0 {ι : Type*} [DecidableEq ι] (vol : ℝ) (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun c ↦ vol * σ c

/-- Definitional unfolding of `absorptionMatrixQ0`. -/
theorem absorptionMatrixQ0_def {ι : Type*} [DecidableEq ι] (vol : ℝ) (σ : ι → ℝ) :
    absorptionMatrixQ0 vol σ = Matrix.diagonal fun c ↦ vol * σ c := by rfl

@[simp, grind =]
theorem absorptionMatrixQ0_apply {ι : Type*} [DecidableEq ι] (vol : ℝ)
    (σ : ι → ℝ) (c c' : ι) :
    absorptionMatrixQ0 vol σ c c' = if c = c' then vol * σ c else 0 := by
  simp [absorptionMatrixQ0_def, Matrix.diagonal_apply]

/-- Assembled $\mathcal{Q}^0$ atomic-coupling matrix `Z_h = diagonal (fun c ↦ vol * (z c)^3)`
using the unscaled cubic atomic weight. -/
def atomicMatrixQ0 {ι : Type*} [DecidableEq ι] (vol : ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun c ↦ vol * (z c) ^ 3

/-- Definitional unfolding of `atomicMatrixQ0`. -/
theorem atomicMatrixQ0_def {ι : Type*} [DecidableEq ι] (vol : ℝ) (z : ι → ℝ) :
    atomicMatrixQ0 vol z = Matrix.diagonal fun c ↦ vol * (z c) ^ 3 := by rfl

@[simp, grind =]
theorem atomicMatrixQ0_apply {ι : Type*} [DecidableEq ι] (vol : ℝ)
    (z : ι → ℝ) (c c' : ι) :
    atomicMatrixQ0 vol z c c' = if c = c' then vol * (z c) ^ 3 else 0 := by
  simp [atomicMatrixQ0_def, Matrix.diagonal_apply]

/-- Assembled $\mathcal{Q}^0$ scaled atomic-coupling matrix `4 Z_h = diagonal (fun c ↦ 4 * vol *
(z c)^3)` matching the `4 z^3 (E - B)` source term in the predictor `B`-equation. -/
def atomicMatrixQ0Scaled {ι : Type*} [DecidableEq ι] (vol : ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun c ↦ 4 * vol * (z c) ^ 3

/-- Definitional unfolding of `atomicMatrixQ0Scaled`. -/
theorem atomicMatrixQ0Scaled_def {ι : Type*} [DecidableEq ι] (vol : ℝ) (z : ι → ℝ) :
    atomicMatrixQ0Scaled vol z = Matrix.diagonal fun c ↦ 4 * vol * (z c) ^ 3 := by rfl

@[simp, grind =]
theorem atomicMatrixQ0Scaled_apply {ι : Type*} [DecidableEq ι] (vol : ℝ)
    (z : ι → ℝ) (c c' : ι) :
    atomicMatrixQ0Scaled vol z c c' = if c = c' then 4 * vol * (z c) ^ 3 else 0 := by
  simp [atomicMatrixQ0Scaled_def, Matrix.diagonal_apply]

private lemma neumannLaplacian1D_mulVec_eq (N : ℕ) (u : Fin N → ℝ) (i : Fin N) :
    (Matrix.neumannLaplacian1D N *ᵥ u) i =
      (if h : 0 < i.1 then u i - u ⟨i.1 - 1, by omega⟩ else 0) -
      (if h : i.1 + 1 < N then u ⟨i.1 + 1, h⟩ - u i else 0) := by
  rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, ← Matrix.mulVec_mulVec]
  let w : Fin (N - 1) → ℝ := Matrix.neumannDiffMatrix N *ᵥ u
  have hpt : ∀ r : Fin (N - 1), Matrix.neumannDiffMatrix N r i * w r =
      (if i.1 = r.1 + 1 then w r else 0) - (if i.1 = r.1 then w r else 0) := fun r ↦ by
    rw [Matrix.neumannDiffMatrix_apply]
    by_cases h1 : i.1 = r.1 + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega)]; ring
    · by_cases h2 : i.1 = r.1
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
  have s1 : (∑ r : Fin (N - 1), if i.1 = r.1 + 1 then w r else 0) =
      if h : 0 < i.1 then u i - u ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases h : 0 < i.1
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · rw [ite_eq_left (by dsimp; omega)]
        dsimp only [w]
        rw [Matrix.neumannDiffMatrix_mulVec,
          show (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i from Fin.ext (by dsimp; omega)]
      · intro r _ hne; exact ite_eq_right (fun eq ↦ hne (Fin.ext (by dsimp; omega)))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right h]; exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
  have s2 : (∑ r : Fin (N - 1), if i.1 = r.1 then w r else 0) =
      if h : i.1 + 1 < N then u ⟨i.1 + 1, h⟩ - u i else 0 := by
    by_cases h : i.1 + 1 < N
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.1, by omega⟩]
      · rw [ite_eq_left rfl]; dsimp only [w]; rw [Matrix.neumannDiffMatrix_mulVec]
      · intro r _ hne; exact ite_eq_right (fun eq ↦ hne (Fin.ext eq.symm))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right h]; exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (fun eq ↦ h (by omega))
  change ((Matrix.neumannDiffMatrix N)ᵀ *ᵥ w) i = _
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hpt, Finset.sum_sub_distrib, s1, s2]

private lemma kronecker_one_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (u : m × n → ℝ) (i : m) (j : n) :
    ((A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ u) (i, j) = (A *ᵥ fun i' ↦ u (i', j)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp_rw [show ∀ j' : n, A i i' * (if j = j' then (1 : ℝ) else 0) * u (i', j') =
    if j' = j then A i i' * u (i', j') else 0 from fun j' ↦ by
      by_cases h : j' = j <;> simp [h, Ne.symm], Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma one_kronecker_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix n n ℝ) (u : m × n → ℝ) (i : m) (j : n) :
    (((1 : Matrix m m ℝ) ⊗ₖ B) *ᵥ u) (i, j) = (B *ᵥ fun j' ↦ u (i, j')) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  simp_rw [show ∀ i' : m, (if i = i' then (1 : ℝ) else 0) * B j j' * u (i', j') =
    if i' = i then B j j' * u (i', j') else 0 from fun i' ↦ by
      by_cases h : i' = i <;> simp [h, Ne.symm], Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **1D periodic $\mathcal{Q}^0$ LDG elimination and stiffness assembly**: if `0 < h` and
`h * p i = ldgKPeriodic1D u (Pi.single i 1)` for all `i`, then
`L_h(p, μ) = μ ⬝ᵥ (stiffnessQ0Periodic1D N h *ᵥ u)`. -/
theorem ldgLPeriodic1D_of_grad_eq_mulVec {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    {u p μ : ZMod N → ℝ} (hp : ∀ i : ZMod N, h * p i = ldgKPeriodic1D u (Pi.single i 1)) :
    ldgLPeriodic1D p μ = dotProduct μ (stiffnessQ0Periodic1D N h *ᵥ u) := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hp_val : ∀ i : ZMod N, p i = (u i - u (i - 1)) / h := fun i ↦ by
    have hi := hp i
    simp only [ldgKPeriodic1D_def, altScalarFlux_apply, mul_ite, mul_one, mul_zero,
      Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    rw [eq_div_iff hh_ne]
    linarith
  rw [ldgLPeriodic1D_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stiffnessQ0Periodic1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.periodicLaplacian_mulVec, altVectorNormalFlux_apply, altVectorNormalFlux_apply,
    hp_val (i + 1), hp_val i, add_sub_cancel_right]
  field_simp [hh_ne]
  ring

private lemma neumannGrad_succ_eq {N : ℕ} (f : Fin N → ℝ) (i : Fin N) (h' : i.1 + 1 < N) :
    (if h'' : 0 < (⟨i.1 + 1, h'⟩ : Fin N).1 then
      f ⟨i.1 + 1, h'⟩ - f ⟨(⟨i.1 + 1, h'⟩ : Fin N).1 - 1, by omega⟩ else 0) =
    f ⟨i.1 + 1, h'⟩ - f i := by
  rw [dite_eq_left (Nat.succ_pos _)]
  exact congrArg (f ⟨i.1 + 1, h'⟩ - f ·) (Fin.ext rfl)

/-- **1D homogeneous Neumann $\mathcal{Q}^0$ LDG elimination and stiffness assembly**: if `0 < h`
and `h * p i = ldgKNeumann1D u (Pi.single i 1)` for all `i`, then
`L_h(p, μ) = μ ⬝ᵥ (stiffnessQ0Neumann1D N h *ᵥ u)`. -/
theorem ldgLNeumann1D_of_grad_eq_mulVec {N : ℕ} {h : ℝ} (hh : 0 < h)
    {u p μ : Fin N → ℝ} (hp : ∀ i : Fin N, h * p i = ldgKNeumann1D u (Pi.single i 1)) :
    ldgLNeumann1D p μ = dotProduct μ (stiffnessQ0Neumann1D N h *ᵥ u) := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hp_val : ∀ i : Fin N,
      p i = (if h' : 0 < i.1 then u i - u ⟨i.1 - 1, by omega⟩ else 0) / h := fun i ↦ by
    have hi := hp i
    simp only [ldgKNeumann1D_def, altScalarFlux_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    have hif : ((if _ : i.1 + 1 < N then u i else u i) -
        if h' : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else u i) =
        if h' : 0 < i.1 then u i - u ⟨i.1 - 1, by omega⟩ else 0 := by
      by_cases h' : 0 < i.1 <;> simp [h']
    rw [hif] at hi
    rw [eq_div_iff hh_ne]
    linarith
  rw [ldgLNeumann1D_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stiffnessQ0Neumann1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    neumannLaplacian1D_mulVec_eq]
  simp only [altVectorNormalFlux_apply]
  have h1 : (if h' : i.1 + 1 < N then p ⟨i.1 + 1, h'⟩ else 0) =
      (if h' : i.1 + 1 < N then u ⟨i.1 + 1, h'⟩ - u i else 0) / h := by
    by_cases h' : i.1 + 1 < N
    · rw [dite_eq_left h', dite_eq_left h', hp_val _, neumannGrad_succ_eq]
    · simp [h']
  have h2 : (if _ : 0 < i.1 then p i else 0) =
      (if h' : 0 < i.1 then u i - u ⟨i.1 - 1, by omega⟩ else 0) / h := by
    by_cases h' : 0 < i.1 <;> simp [h', hp_val i]
  set dxR := if h' : i.1 + 1 < N then u ⟨i.1 + 1, h'⟩ - u i else 0
  set dxL := if h' : 0 < i.1 then u i - u ⟨i.1 - 1, by omega⟩ else 0
  rw [h1, h2]
  field_simp [hh_ne]
  ring

private lemma ldgKPeriodic2D_single {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (c : ZMod Nx × ZMod Ny) (v : ℝ × ℝ) :
    ldgKPeriodic2D hx hy u (Pi.single (M := fun _ ↦ ℝ × ℝ) c v) =
      hy * (u c - u (c.1 - 1, c.2)) * v.1 + hx * (u c - u (c.1, c.2 - 1)) * v.2 := by
  rw [ldgKPeriodic2D_def]
  have hsingle : ∀ k : ZMod Nx × ZMod Ny,
      (hy * (altScalarFlux (u (k.1 + 1, k.2)) (u k) -
          altScalarFlux (u k) (u (k.1 - 1, k.2))) * (Pi.single (M := fun _ ↦ ℝ × ℝ) c v k).1 +
       hx * (altScalarFlux (u (k.1, k.2 + 1)) (u k) -
          altScalarFlux (u k) (u (k.1, k.2 - 1))) * (Pi.single (M := fun _ ↦ ℝ × ℝ) c v k).2) =
      if k = c then hy * (u c - u (c.1 - 1, c.2)) * v.1 +
        hx * (u c - u (c.1, c.2 - 1)) * v.2 else 0 := fun k ↦ by
    by_cases hkc : k = c
    · subst hkc; simp
    · simp [hkc]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **2D periodic $\mathcal{Q}^0$ LDG elimination and stiffness assembly**: if `0 < hx, 0 < hy`,
`(hx * hy) * (p c).1 = ldgKPeriodic2D hx hy u (Pi.single c (1, 0))`, and
`(hx * hy) * (p c).2 = ldgKPeriodic2D hx hy u (Pi.single c (0, 1))`, then
`L_h(p, μ) = μ ⬝ᵥ (stiffnessQ0Periodic2D Nx Ny hx hy *ᵥ u)`. -/
theorem ldgLPeriodic2D_of_grad_eq_mulVec {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) {u μ : ZMod Nx × ZMod Ny → ℝ}
    {p : ZMod Nx × ZMod Ny → ℝ × ℝ}
    (hp1 : ∀ c : ZMod Nx × ZMod Ny,
      hx * hy * (p c).1 = ldgKPeriodic2D hx hy u (Pi.single (M := fun _ ↦ ℝ × ℝ) c (1, 0)))
    (hp2 : ∀ c : ZMod Nx × ZMod Ny,
      hx * hy * (p c).2 = ldgKPeriodic2D hx hy u (Pi.single (M := fun _ ↦ ℝ × ℝ) c (0, 1))) :
    ldgLPeriodic2D hx hy p μ = dotProduct μ (stiffnessQ0Periodic2D Nx Ny hx hy *ᵥ u) := by
  have hhx_ne : hx ≠ 0 := hhx.ne'
  have hhy_ne : hy ≠ 0 := hhy.ne'
  have hp1_val : ∀ c : ZMod Nx × ZMod Ny, (p c).1 = (u c - u (c.1 - 1, c.2)) / hx := fun c ↦ by
    have hc := hp1 c
    rw [ldgKPeriodic2D_single] at hc
    simp only [mul_one, mul_zero, add_zero] at hc
    rw [eq_div_iff hhx_ne]
    linarith [mul_left_cancel₀ hhy_ne (by linarith : hy * (hx * (p c).1) =
      hy * (u c - u (c.1 - 1, c.2)))]
  have hp2_val : ∀ c : ZMod Nx × ZMod Ny, (p c).2 = (u c - u (c.1, c.2 - 1)) / hy := fun c ↦ by
    have hc := hp2 c
    rw [ldgKPeriodic2D_single] at hc
    simp only [mul_zero, zero_add, mul_one] at hc
    rw [eq_div_iff hhy_ne]
    linarith [mul_left_cancel₀ hhx_ne (by linarith : hx * (hy * (p c).2) =
      hx * (u c - u (c.1, c.2 - 1)))]
  rw [ldgLPeriodic2D_def, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [stiffnessQ0Periodic2D_def, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  change _ = μ c * -((hy / hx) * ((Matrix.periodicLaplacian Nx ⊗ₖ 1) *ᵥ u) (c.1, c.2) +
      (hx / hy) * ((1 ⊗ₖ Matrix.periodicLaplacian Ny) *ᵥ u) (c.1, c.2))
  rw [kronecker_one_mulVec, one_kronecker_mulVec, Matrix.periodicLaplacian_mulVec,
    Matrix.periodicLaplacian_mulVec]
  simp only [altVectorNormalFlux_apply, hp1_val, hp2_val, add_sub_cancel_right]
  field_simp [hhx_ne, hhy_ne]
  ring

private lemma ldgKNeumann2D_single {Nx Ny : ℕ} (hx hy : ℝ) (u : Fin Nx × Fin Ny → ℝ)
    (c : Fin Nx × Fin Ny) (v : ℝ × ℝ) :
    ldgKNeumann2D hx hy u (Pi.single (M := fun _ ↦ ℝ × ℝ) c v) =
      hy * (if h' : 0 < c.1.1 then u c - u (⟨c.1.1 - 1, by omega⟩, c.2) else 0) * v.1 +
      hx * (if h' : 0 < c.2.1 then u c - u (c.1, ⟨c.2.1 - 1, by omega⟩) else 0) * v.2 := by
  rw [ldgKNeumann2D_def]
  have hsingle : ∀ k : Fin Nx × Fin Ny,
      (hy * ((if h : k.1.1 + 1 < Nx then altScalarFlux (u (⟨k.1.1 + 1, h⟩, k.2)) (u k) else u k) -
          (if h : 0 < k.1.1 then altScalarFlux (u k) (u (⟨k.1.1 - 1, by omega⟩, k.2)) else u k)) *
          (Pi.single (M := fun _ ↦ ℝ × ℝ) c v k).1 +
       hx * ((if h : k.2.1 + 1 < Ny then altScalarFlux (u (k.1, ⟨k.2.1 + 1, h⟩)) (u k) else u k) -
          (if h : 0 < k.2.1 then altScalarFlux (u k) (u (k.1, ⟨k.2.1 - 1, by omega⟩)) else u k)) *
          (Pi.single (M := fun _ ↦ ℝ × ℝ) c v k).2) =
      if k = c then hy * (if h' : 0 < c.1.1 then u c - u (⟨c.1.1 - 1, by omega⟩, c.2) else 0) *
          v.1 + hx * (if h' : 0 < c.2.1 then u c - u (c.1, ⟨c.2.1 - 1, by omega⟩) else 0) * v.2
      else 0 := fun k ↦ by
    by_cases hkc : k = c
    · subst hkc
      simp only [ite_true, Pi.single_eq_same, altScalarFlux_apply]
      by_cases h1 : k.1.1 + 1 < Nx <;> by_cases h2 : 0 < k.1.1 <;>
        by_cases h3 : k.2.1 + 1 < Ny <;> by_cases h4 : 0 < k.2.1 <;> simp [h1, h2, h3, h4]
    · simp [hkc]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **2D homogeneous Neumann $\mathcal{Q}^0$ LDG elimination and stiffness assembly**: if
`0 < hx, 0 < hy`, `(hx * hy) * (p c).1 = ldgKNeumann2D hx hy u (Pi.single c (1, 0))`, and
`(hx * hy) * (p c).2 = ldgKNeumann2D hx hy u (Pi.single c (0, 1))`, then
`L_h(p, μ) = μ ⬝ᵥ (stiffnessQ0Neumann2D Nx Ny hx hy *ᵥ u)`. -/
theorem ldgLNeumann2D_of_grad_eq_mulVec {Nx Ny : ℕ} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {u μ : Fin Nx × Fin Ny → ℝ} {p : Fin Nx × Fin Ny → ℝ × ℝ}
    (hp1 : ∀ c : Fin Nx × Fin Ny,
      hx * hy * (p c).1 = ldgKNeumann2D hx hy u (Pi.single (M := fun _ ↦ ℝ × ℝ) c (1, 0)))
    (hp2 : ∀ c : Fin Nx × Fin Ny,
      hx * hy * (p c).2 = ldgKNeumann2D hx hy u (Pi.single (M := fun _ ↦ ℝ × ℝ) c (0, 1))) :
    ldgLNeumann2D hx hy p μ = dotProduct μ (stiffnessQ0Neumann2D Nx Ny hx hy *ᵥ u) := by
  have hhx_ne : hx ≠ 0 := hhx.ne'
  have hhy_ne : hy ≠ 0 := hhy.ne'
  have hp1_val : ∀ c : Fin Nx × Fin Ny,
      (p c).1 = (if h' : 0 < c.1.1 then u c - u (⟨c.1.1 - 1, by omega⟩, c.2) else 0) / hx :=
    fun c ↦ by
      have hc := hp1 c
      rw [ldgKNeumann2D_single] at hc
      simp only [mul_one, mul_zero, add_zero] at hc
      have hmul : hy * (hx * (p c).1) =
          hy * (if h' : 0 < c.1.1 then u c - u (⟨c.1.1 - 1, by omega⟩, c.2) else 0) := by linarith
      rw [eq_div_iff hhx_ne]
      linarith [mul_left_cancel₀ hhy_ne hmul]
  have hp2_val : ∀ c : Fin Nx × Fin Ny,
      (p c).2 = (if h' : 0 < c.2.1 then u c - u (c.1, ⟨c.2.1 - 1, by omega⟩) else 0) / hy :=
    fun c ↦ by
      have hc := hp2 c
      rw [ldgKNeumann2D_single] at hc
      simp only [mul_zero, zero_add, mul_one] at hc
      have hmul : hx * (hy * (p c).2) =
          hx * (if h' : 0 < c.2.1 then u c - u (c.1, ⟨c.2.1 - 1, by omega⟩) else 0) := by linarith
      rw [eq_div_iff hhy_ne]
      linarith [mul_left_cancel₀ hhx_ne hmul]
  rw [ldgLNeumann2D_def, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [stiffnessQ0Neumann2D_def, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  change _ = μ c * -((hy / hx) * ((Matrix.neumannLaplacian1D Nx ⊗ₖ 1) *ᵥ u) (c.1, c.2) +
      (hx / hy) * ((1 ⊗ₖ Matrix.neumannLaplacian1D Ny) *ᵥ u) (c.1, c.2))
  rw [kronecker_one_mulVec, one_kronecker_mulVec, neumannLaplacian1D_mulVec_eq,
    neumannLaplacian1D_mulVec_eq]
  simp only [altVectorNormalFlux_apply]
  have hxr : (if h' : c.1.1 + 1 < Nx then (p (⟨c.1.1 + 1, h'⟩, c.2)).1 else 0) =
      (if h' : c.1.1 + 1 < Nx then u (⟨c.1.1 + 1, h'⟩, c.2) - u c else 0) / hx := by
    by_cases h' : c.1.1 + 1 < Nx
    · rw [dite_eq_left h', dite_eq_left h', hp1_val _, neumannGrad_succ_eq (fun x ↦ u (x, c.2))]
    · simp [h']
  have hxl : (if _ : 0 < c.1.1 then (p c).1 else 0) =
      (if h' : 0 < c.1.1 then u c - u (⟨c.1.1 - 1, by omega⟩, c.2) else 0) / hx := by
    by_cases h' : 0 < c.1.1 <;> simp [h', hp1_val c]
  have hyt : (if h' : c.2.1 + 1 < Ny then (p (c.1, ⟨c.2.1 + 1, h'⟩)).2 else 0) =
      (if h' : c.2.1 + 1 < Ny then u (c.1, ⟨c.2.1 + 1, h'⟩) - u c else 0) / hy := by
    by_cases h' : c.2.1 + 1 < Ny
    · rw [dite_eq_left h', dite_eq_left h', hp2_val _, neumannGrad_succ_eq (fun y ↦ u (c.1, y))]
    · simp [h']
  have hyb : (if _ : 0 < c.2.1 then (p c).2 else 0) =
      (if h' : 0 < c.2.1 then u c - u (c.1, ⟨c.2.1 - 1, by omega⟩) else 0) / hy := by
    by_cases h' : 0 < c.2.1 <;> simp [h', hp2_val c]
  set dxR := if h' : c.1.1 + 1 < Nx then u (⟨c.1.1 + 1, h'⟩, c.2) - u c else 0
  set dxL := if h' : 0 < c.1.1 then u c - u (⟨c.1.1 - 1, by omega⟩, c.2) else 0
  set dyT := if h' : c.2.1 + 1 < Ny then u (c.1, ⟨c.2.1 + 1, h'⟩) - u c else 0
  set dyB := if h' : 0 < c.2.1 then u c - u (c.1, ⟨c.2.1 - 1, by omega⟩) else 0
  rw [hxr, hxl, hyt, hyb]
  field_simp [hhx_ne, hhy_ne]
  ring

end MatrixAssembly

/-! ### Tensor-Product Gauss Quadrature and $\mathcal{Q}^0$ Exactness -/

section GaussQuadrature

/-- Tensor-product `(k₁ + 1) × (k₂ + 1)` Gauss–Legendre quadrature rule on
`[x_c - hx / 2, x_c + hx / 2] × [y_c - hy / 2, y_c + hy / 2]`. -/
noncomputable def gaussQuadCell2D (x_c y_c hx hy : ℝ) (k₁ k₂ : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  (hx * hy / 4) * ∑ g₁ : Fin (k₁ + 1), ∑ g₂ : Fin (k₂ + 1),
    (2 * (Quadrature.gaussLegendreUnitRule k₁).weights g₁) *
      (2 * (Quadrature.gaussLegendreUnitRule k₂).weights g₂) *
      f ((hx / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₁ g₁ - 1) + x_c,
         (hy / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₂ g₂ - 1) + y_c)

/-- Definitional unfolding of `gaussQuadCell2D`. -/
theorem gaussQuadCell2D_def (x_c y_c hx hy : ℝ) (k₁ k₂ : ℕ) (f : ℝ × ℝ → ℝ) :
    gaussQuadCell2D x_c y_c hx hy k₁ k₂ f = (hx * hy / 4) * ∑ g₁ : Fin (k₁ + 1),
      ∑ g₂ : Fin (k₂ + 1), (2 * (Quadrature.gaussLegendreUnitRule k₁).weights g₁) *
        (2 * (Quadrature.gaussLegendreUnitRule k₂).weights g₂) *
        f ((hx / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₁ g₁ - 1) + x_c,
           (hy / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₂ g₂ - 1) + y_c) := by rfl

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`), the 1-point Gauss–Legendre cell quadrature evaluates `f` at
the cell center `(x_c, y_c)` multiplied by `hx * hy`. -/
@[simp]
theorem gaussQuadCell2D_q0 (x_c y_c hx hy : ℝ) (f : ℝ × ℝ → ℝ) :
    gaussQuadCell2D x_c y_c hx hy 0 0 f = hx * hy * f (x_c, y_c) := by
  rw [gaussQuadCell2D_def, Fin.sum_univ_one, Fin.sum_univ_one,
    Quadrature.gaussLegendreUnitRule_zero_weights_zero,
    Quadrature.gaussLegendreUnitNodes_zero_zero]
  norm_num
  ring

/-- Exactness of 1-point Gauss quadrature on constant integrands over a cell rectangle
`[x_c - hx / 2, x_c + hx / 2] × [y_c - hy / 2, y_c + hy / 2]` for `0 < hx, 0 < hy`. -/
theorem gaussQuadCell2D_q0_exact_const (x_c y_c : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (c : ℝ) :
    ∫ _p in Set.Icc (x_c - hx / 2) (x_c + hx / 2) ×ˢ Set.Icc (y_c - hy / 2) (y_c + hy / 2), c =
      gaussQuadCell2D x_c y_c hx hy 0 0 (fun _ ↦ c) := by
  rw [gaussQuadCell2D_q0, show (fun _ : ℝ × ℝ ↦ c) =
      fun p : ℝ × ℝ ↦ (fun _ ↦ c) p.1 * (fun _ ↦ (1 : ℝ)) p.2 from by ext _; ring,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun _ ↦ c) (fun _ ↦ (1 : ℝ)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp
  ring

private lemma integral_Icc_affine (x_c : ℝ) {h : ℝ} (hh : 0 < h) (a₀ a₁ : ℝ) :
    ∫ x in Set.Icc (x_c - h / 2) (x_c + h / 2), (a₀ + a₁ * x) = h * (a₀ + a₁ * x_c) := by
  have hc : Continuous (fun x : ℝ ↦ a₀ + a₁ * x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  let F : ℝ → ℝ := fun x ↦ a₀ * x + a₁ * (x * x / 2)
  have hderiv : ∀ x ∈ Set.uIcc (x_c - h / 2) (x_c + h / 2), HasDerivAt F (a₀ + a₁ * x) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ a₀ * t) a₀ x := by
        simpa using (hasDerivAt_id x).const_mul a₀
      have h2 : HasDerivAt (fun t : ℝ ↦ a₁ * (t * t / 2)) (a₁ * x) x :=
        ((((hasDerivAt_id x).fun_mul (hasDerivAt_id x)).div_const 2).const_mul a₁).congr_deriv
          (by simp)
      exact h1.add h2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
  dsimp [F]
  ring

/-- Exactness of 1-point Gauss quadrature on bilinear separable affine integrands
`(a₀ + a₁ x)(b₀ + b₁ y)` over a cell rectangle for `0 < hx, 0 < hy`. -/
theorem gaussQuadCell2D_q0_exact_bilinear (x_c y_c : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (a₀ a₁ b₀ b₁ : ℝ) :
    ∫ p in Set.Icc (x_c - hx / 2) (x_c + hx / 2) ×ˢ Set.Icc (y_c - hy / 2) (y_c + hy / 2),
        (a₀ + a₁ * p.1) * (b₀ + b₁ * p.2) =
      gaussQuadCell2D x_c y_c hx hy 0 0 (fun p ↦ (a₀ + a₁ * p.1) * (b₀ + b₁ * p.2)) := by
  rw [gaussQuadCell2D_q0, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun x ↦ a₀ + a₁ * x) (fun y ↦ b₀ + b₁ * y),
    integral_Icc_affine x_c hhx a₀ a₁, integral_Icc_affine y_c hhy b₀ b₁]
  ring

/-- Global $\mathcal{Q}^0$ assembly of 1-point Gauss quadrature on cell-wise constant reaction
integrands `(σ E μ)` equals `μ ⬝ᵥ (absorptionMatrixQ0 (hx * hy) σ *ᵥ E)`. -/
theorem sum_gaussQuadCell2D_q0_eq_dotProduct_absorptionMatrixQ0 {ι : Type*} [Fintype ι]
    [DecidableEq ι] (xc yc : ι → ℝ) (hx hy : ℝ) (σ E μ : ι → ℝ) :
    ∑ c : ι, gaussQuadCell2D (xc c) (yc c) hx hy 0 0 (fun _ ↦ σ c * E c * μ c) =
      dotProduct μ (absorptionMatrixQ0 (hx * hy) σ *ᵥ E) := by
  simp only [gaussQuadCell2D_q0, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  have hsingle : ∀ j : ι, absorptionMatrixQ0 (hx * hy) σ c j * E j =
      if j = c then hx * hy * σ c * E c else 0 := fun j ↦ by
    rw [absorptionMatrixQ0_apply]
    by_cases hjc : j = c
    · subst hjc; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun heq ↦ hjc heq.symm), zero_mul, ite_eq_right hjc]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end GaussQuadrature

/-! ### General $\mathcal{Q}^{\mathbf{k}}$ Mass and Quadrature-Assembled Reaction Matrices -/

section GeneralQkMatrixAssembly

/-- Assembled diagonal modal mass matrix $M_h^{\mathbf{k}}$ on `ι × (Fin (k₁ + 1) × Fin (k₂ + 1))`
for the orthogonal $\mathcal{Q}^{(k_1, k_2)}$ basis, with diagonal entry
`cellNormSq1D hx m * cellNormSq1D hy n`. -/
noncomputable def massMatrixQk (ι : Type*) [DecidableEq ι] (k₁ k₂ : Fin 3) (hx hy : ℝ) :
    Matrix (ι × (Fin (k₁.1 + 1) × Fin (k₂.1 + 1)))
      (ι × (Fin (k₁.1 + 1) × Fin (k₂.1 + 1))) ℝ :=
  Matrix.diagonal fun cmn ↦
    cellNormSq1D hx ⟨cmn.2.1.1, by omega⟩ * cellNormSq1D hy ⟨cmn.2.2.1, by omega⟩

/-- Definitional unfolding of `massMatrixQk`. -/
theorem massMatrixQk_def (ι : Type*) [DecidableEq ι] (k₁ k₂ : Fin 3) (hx hy : ℝ) :
    massMatrixQk ι k₁ k₂ hx hy = Matrix.diagonal fun cmn ↦
      cellNormSq1D hx ⟨cmn.2.1.1, by omega⟩ * cellNormSq1D hy ⟨cmn.2.2.1, by omega⟩ := by rfl

@[simp, grind =]
theorem massMatrixQk_apply (ι : Type*) [DecidableEq ι] (k₁ k₂ : Fin 3) (hx hy : ℝ)
    (a b : ι × (Fin (k₁.1 + 1) × Fin (k₂.1 + 1))) :
    massMatrixQk ι k₁ k₂ hx hy a b =
      if a = b then
        cellNormSq1D hx ⟨a.2.1.1, by omega⟩ * cellNormSq1D hy ⟨a.2.2.1, by omega⟩
      else 0 := by
  simp [massMatrixQk_def, Matrix.diagonal_apply]

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`), the modal entries of `massMatrixQk` match `massMatrixQ0`
with `vol = hx * hy`. -/
theorem massMatrixQk_q0_apply (ι : Type*) [DecidableEq ι] (hx hy : ℝ) (c c' : ι) :
    massMatrixQk ι 0 0 hx hy (c, (0, 0)) (c', (0, 0)) = massMatrixQ0 ι (hx * hy) c c' := by
  by_cases hcc' : c = c'
  · subst hcc'; simp [cellNormSq1D_zero]
  · simp [hcc']

/-- Exact `L^2(Ω)` matrix-vector assembly identity for general $\mathcal{Q}^{\mathbf{k}}$:
for `0 < hx, 0 < hy`, `l2InnerQk hx hy u v = (uncurry v) ⬝ᵥ (massMatrixQk *ᵥ uncurry u)`. -/
theorem l2InnerQk_eq_dotProduct_massMatrixQk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ k₂ : Fin 3} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (u v : ι → QkCellCoeff k₁ k₂) :
    l2InnerQk hx hy u v =
      dotProduct (Function.uncurry v)
        (massMatrixQk ι k₁ k₂ hx hy *ᵥ Function.uncurry u) := by
  rw [l2InnerQk_eq_sum_coeff hhx hhy, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun mn _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  have hsingle : ∀ b : ι × (Fin (k₁.1 + 1) × Fin (k₂.1 + 1)),
      massMatrixQk ι k₁ k₂ hx hy (c, mn) b * Function.uncurry u b =
      if b = (c, mn) then
        u c mn *
          (cellNormSq1D hx ⟨mn.1.1, by omega⟩ * cellNormSq1D hy ⟨mn.2.1, by omega⟩)
      else 0 := fun b ↦ by
    rw [massMatrixQk_apply]
    by_cases hbc : b = (c, mn)
    · subst hbc
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [Function.uncurry_apply_pair]
      ring
    · rw [ite_eq_right (fun heq ↦ hbc heq.symm), zero_mul, ite_eq_right hbc]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Function.uncurry_apply_pair]
  ring

/-- Assembled cell-block-diagonal $\mathcal{Q}^{\mathbf{k}}$ absorption matrix $\Lambda_{h,T}$
obtained via `(k₁ + 1) × (k₂ + 1)` Gauss–Legendre cell quadrature (`gaussQuadCell2D`). -/
noncomputable def absorptionMatrixQk {ι : Type*} [DecidableEq ι] (k₁ k₂ : Fin 3)
    (hx hy : ℝ) (σ : ι → ℝ × ℝ → ℝ) :
    Matrix (ι × (Fin (k₁.1 + 1) × Fin (k₂.1 + 1)))
      (ι × (Fin (k₁.1 + 1) × Fin (k₂.1 + 1))) ℝ :=
  fun a b ↦ if a.1 = b.1 then
    gaussQuadCell2D 0 0 hx hy k₁.1 k₂.1 (fun q ↦
      σ a.1 q *
        cellBasis2D 0 0 hx hy ⟨b.2.1.1, by omega⟩ ⟨b.2.2.1, by omega⟩ q *
        cellBasis2D 0 0 hx hy ⟨a.2.1.1, by omega⟩ ⟨a.2.2.1, by omega⟩ q)
  else 0

/-- Definitional unfolding of `absorptionMatrixQk`. -/
theorem absorptionMatrixQk_apply {ι : Type*} [DecidableEq ι] (k₁ k₂ : Fin 3)
    (hx hy : ℝ) (σ : ι → ℝ × ℝ → ℝ) (a b : ι × (Fin (k₁.1 + 1) × Fin (k₂.1 + 1))) :
    absorptionMatrixQk k₁ k₂ hx hy σ a b = if a.1 = b.1 then
      gaussQuadCell2D 0 0 hx hy k₁.1 k₂.1 (fun q ↦
        σ a.1 q *
          cellBasis2D 0 0 hx hy ⟨b.2.1.1, by omega⟩ ⟨b.2.2.1, by omega⟩ q *
          cellBasis2D 0 0 hx hy ⟨a.2.1.1, by omega⟩ ⟨a.2.2.1, by omega⟩ q)
    else 0 := by rfl

private lemma gaussQuadCell2D_const_mul (x_c y_c hx hy : ℝ) (k₁ k₂ : ℕ) (a : ℝ)
    (f : ℝ × ℝ → ℝ) :
    gaussQuadCell2D x_c y_c hx hy k₁ k₂ (fun q ↦ a * f q) =
      a * gaussQuadCell2D x_c y_c hx hy k₁ k₂ f := by
  simp only [gaussQuadCell2D_def]
  have h1 : ∀ g₁ g₂,
      (2 * (Quadrature.gaussLegendreUnitRule k₁).weights g₁) *
          (2 * (Quadrature.gaussLegendreUnitRule k₂).weights g₂) *
          (a * f ((hx / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₁ g₁ - 1) + x_c,
            (hy / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₂ g₂ - 1) + y_c)) =
        a * ((2 * (Quadrature.gaussLegendreUnitRule k₁).weights g₁) *
          (2 * (Quadrature.gaussLegendreUnitRule k₂).weights g₂) *
          f ((hx / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₁ g₁ - 1) + x_c,
            (hy / 2) * (2 * Quadrature.gaussLegendreUnitNodes k₂ g₂ - 1) + y_c)) := fun g₁ g₂ ↦ by
    ring
  simp_rw [h1, ← Finset.mul_sum]
  ring

private lemma gaussQuadCell2D_zero (x_c y_c hx hy : ℝ) (k₁ k₂ : ℕ) :
    gaussQuadCell2D x_c y_c hx hy k₁ k₂ (fun _ ↦ 0) = 0 := by
  simp [gaussQuadCell2D_def]

private lemma gaussQuadCell2D_add (x_c y_c hx hy : ℝ) (k₁ k₂ : ℕ) (f g : ℝ × ℝ → ℝ) :
    gaussQuadCell2D x_c y_c hx hy k₁ k₂ (fun q ↦ f q + g q) =
      gaussQuadCell2D x_c y_c hx hy k₁ k₂ f + gaussQuadCell2D x_c y_c hx hy k₁ k₂ g := by
  simp only [gaussQuadCell2D_def, mul_add, Finset.sum_add_distrib]

private lemma gaussQuadCell2D_sum {α : Type*} (s : Finset α)
    (x_c y_c hx hy : ℝ) (k₁ k₂ : ℕ) (f : α → ℝ × ℝ → ℝ) :
    gaussQuadCell2D x_c y_c hx hy k₁ k₂ (fun q ↦ ∑ i ∈ s, f i q) =
      ∑ i ∈ s, gaussQuadCell2D x_c y_c hx hy k₁ k₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussQuadCell2D_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [gaussQuadCell2D_add, ih]

/-- Global $\mathcal{Q}^{\mathbf{k}}$ assembly of `(k₁ + 1) × (k₂ + 1)` Gauss quadrature on
`σ_h E_h μ` equals `(uncurry μ) ⬝ᵥ (absorptionMatrixQk *ᵥ uncurry E)`. -/
theorem sum_gaussQuadCell2D_qk_eq_dotProduct_absorptionMatrixQk {ι : Type*} [Fintype ι]
    [DecidableEq ι] (k₁ k₂ : Fin 3) (hx hy : ℝ) (σ : ι → ℝ × ℝ → ℝ)
    (E μ : ι → QkCellCoeff k₁ k₂) :
    ∑ c : ι, gaussQuadCell2D 0 0 hx hy k₁.1 k₂.1 (fun q ↦
        σ c q * evalLocalQk hx hy (E c) q * evalLocalQk hx hy (μ c) q) =
      dotProduct (Function.uncurry μ)
        (absorptionMatrixQk k₁ k₂ hx hy σ *ᵥ Function.uncurry E) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlhs : gaussQuadCell2D 0 0 hx hy k₁.1 k₂.1 (fun q ↦
        σ c q * evalLocalQk hx hy (E c) q * evalLocalQk hx hy (μ c) q) =
      ∑ mn₁ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
        μ c mn₁ * ∑ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
          gaussQuadCell2D 0 0 hx hy k₁.1 k₂.1 (fun q ↦
            σ c q * cellBasis2D 0 0 hx hy ⟨mn₂.1.1, by omega⟩ ⟨mn₂.2.1, by omega⟩ q *
              cellBasis2D 0 0 hx hy ⟨mn₁.1.1, by omega⟩ ⟨mn₁.2.1, by omega⟩ q) * E c mn₂ := by
    have hexp : ∀ q, σ c q * evalLocalQk hx hy (E c) q * evalLocalQk hx hy (μ c) q =
        ∑ mn₁ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), μ c mn₁ *
          ∑ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), E c mn₂ *
            (σ c q * cellBasis2D 0 0 hx hy ⟨mn₂.1.1, by omega⟩ ⟨mn₂.2.1, by omega⟩ q *
              cellBasis2D 0 0 hx hy ⟨mn₁.1.1, by omega⟩ ⟨mn₁.2.1, by omega⟩ q) := fun q ↦ by
      simp only [evalLocalQk_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mn₁ _ ↦ ?_
      calc (σ c q * ∑ mn₂, E c mn₂ *
              cellBasis2D 0 0 hx hy ⟨mn₂.1.1, by omega⟩ ⟨mn₂.2.1, by omega⟩ q) *
            (μ c mn₁ * cellBasis2D 0 0 hx hy ⟨mn₁.1.1, by omega⟩ ⟨mn₁.2.1, by omega⟩ q)
          = (μ c mn₁ * cellBasis2D 0 0 hx hy ⟨mn₁.1.1, by omega⟩ ⟨mn₁.2.1, by omega⟩ q) *
              (σ c q * ∑ mn₂, E c mn₂ *
                cellBasis2D 0 0 hx hy ⟨mn₂.1.1, by omega⟩ ⟨mn₂.2.1, by omega⟩ q) := by ring
        _ = μ c mn₁ * ∑ mn₂, E c mn₂ *
              (σ c q * cellBasis2D 0 0 hx hy ⟨mn₂.1.1, by omega⟩ ⟨mn₂.2.1, by omega⟩ q *
                cellBasis2D 0 0 hx hy ⟨mn₁.1.1, by omega⟩ ⟨mn₁.2.1, by omega⟩ q) := by
            rw [mul_assoc (μ c mn₁), Finset.mul_sum]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun mn₂ _ ↦ by ring
    simp_rw [hexp, gaussQuadCell2D_sum, gaussQuadCell2D_const_mul]
    refine Finset.sum_congr rfl fun mn₁ _ ↦ ?_
    congr 1
    rw [gaussQuadCell2D_sum]
    refine Finset.sum_congr rfl fun mn₂ _ ↦ ?_
    rw [gaussQuadCell2D_const_mul]
    ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun mn₁ _ ↦ ?_
  rw [Function.uncurry_apply_pair]
  congr 1
  conv_rhs => rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hc : ∀ c' : ι, (∑ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
      absorptionMatrixQk k₁ k₂ hx hy σ (c, mn₁) (c', mn₂) *
        Function.uncurry E (c', mn₂)) =
      if c' = c then ∑ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
        gaussQuadCell2D 0 0 hx hy k₁.1 k₂.1 (fun q ↦
          σ c q * cellBasis2D 0 0 hx hy ⟨mn₂.1.1, by omega⟩ ⟨mn₂.2.1, by omega⟩ q *
            cellBasis2D 0 0 hx hy ⟨mn₁.1.1, by omega⟩ ⟨mn₁.2.1, by omega⟩ q) * E c mn₂
      else 0 := fun c' ↦ by
    by_cases hcc' : c' = c
    · subst hcc'
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun mn₂ _ ↦ ?_
      rw [absorptionMatrixQk_apply, ite_eq_left rfl, Function.uncurry_apply_pair]
    · have hne : c ≠ c' := fun h ↦ hcc' h.symm
      rw [ite_eq_right hcc']
      refine Finset.sum_eq_zero fun mn₂ _ ↦ ?_
      rw [absorptionMatrixQk_apply, ite_eq_right hne, zero_mul]
  rw [Finset.sum_congr rfl fun c' _ ↦ hc c']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end GeneralQkMatrixAssembly

end Papers.arxiv_2401_15941
